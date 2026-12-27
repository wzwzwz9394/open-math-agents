import OMAReductions.R_oeis_a262669_R1
import Mathlib

namespace OMAA262669H3

open Finset BigOperators ArithmeticFunction

def tot (n : ℕ) : ℕ := ∑ k ∈ Icc 1 n, Nat.totient k

def pairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 n) ×ˢ (Icc 1 n)).filter fun p => p.1.Coprime p.2 ∧ n < p.1 + p.2

def long (n : ℕ) : Finset (ℕ × ℕ) :=
  (pairs n).filter fun p => p.1 * p.2 < tot n

def atLeastAverage (n : ℕ) : Finset (ℕ × ℕ) :=
  (pairs n).filter fun p => p.1 * p.2 ≤ tot n

def Hcop (n T : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 n) ×ˢ (Icc 1 n)).filter fun p => p.1.Coprime p.2 ∧ p.1 * p.2 ≤ T

def smallPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 n) ×ˢ (Icc 1 n)).filter fun p => p.1.Coprime p.2 ∧ p.1 + p.2 ≤ n

def Dset (m C : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 m) ×ˢ (Icc 1 m)).filter fun p => p.1 * p.2 ≤ C

def D (m C : ℕ) : ℕ := (Dset m C).card

lemma tot_pos (n : ℕ) (hn : 1 ≤ n) : 1 ≤ tot n := by
  unfold tot
  have h1 : (1 : ℕ) ∈ Icc 1 n := mem_Icc.mpr ⟨le_rfl, hn⟩
  have hle := Finset.single_le_sum (f := Nat.totient) (fun _ _ => Nat.zero_le _) h1
  simpa using hle

/-! ### Part 1: Exact combinatorial and Mobius identities -/

lemma smallPairs_card (n : ℕ) (hn : 1 ≤ n) : (smallPairs n).card = tot n - 1 := by
  have hfib : (smallPairs n).card =
      ∑ s ∈ Icc 2 n, ((smallPairs n).filter fun p => p.1 + p.2 = s).card := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := fun p : ℕ × ℕ => p.1 + p.2) (t := Icc 2 n)]
    rintro ⟨a, b⟩ hp
    change (a, b) ∈ smallPairs n at hp
    simp only [smallPairs, mem_filter, mem_product, mem_Icc] at hp
    dsimp only
    exact mem_Icc.mpr ⟨by omega, hp.2.2⟩
  have hfiber (s : ℕ) (hs : s ∈ Icc 2 n) :
      ((smallPairs n).filter fun p => p.1 + p.2 = s).card = s.totient := by
    have hs2 : 2 ≤ s ∧ s ≤ n := mem_Icc.mp hs
    have hbij : ((smallPairs n).filter fun p => p.1 + p.2 = s).card =
        ((Ico 1 (1 + s)).filter fun b => s.Coprime b).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · rintro ⟨a, b⟩ hp
        simp only [smallPairs, mem_filter, mem_product, mem_Icc, mem_Ico] at hp ⊢
        refine ⟨⟨hp.1.1.1.1, by omega⟩, ?_⟩
        rw [← hp.2, Nat.add_comm]
        exact Nat.coprime_add_self_left.mpr hp.1.2.1.symm
      · rintro ⟨a1, b1⟩ hp1 ⟨a2, b2⟩ hp2 hEq
        simp only [mem_filter] at hp1 hp2
        dsimp only at hEq
        ext
        · exact hEq
        · omega
      · intro b hb
        simp only [mem_filter, mem_Ico] at hb
        have hbs : b ≠ s := by
          intro hEq
          have h1 : s.Coprime s := hEq ▸ hb.2
          have h2 : s = 1 := by simpa using h1
          omega
        refine ⟨(b, s - b), ?_, rfl⟩
        simp only [smallPairs, mem_filter, mem_product, mem_Icc]
        have hcop : b.Coprime (s - b) := by
          have h1 : ((s - b) + b).Coprime b := by
            rw [Nat.sub_add_cancel (by omega)]
            exact hb.2
          exact (Nat.coprime_add_self_left.mp h1).symm
        exact ⟨⟨⟨⟨hb.1.1, by omega⟩, ⟨by omega, by omega⟩⟩, hcop, by omega⟩, by omega⟩
    rw [hbij, Nat.filter_coprime_Ico_eq_totient]
  rw [hfib, Finset.sum_congr rfl hfiber]
  unfold tot
  have h1 : Icc 1 n = insert 1 (Icc 2 n) := by
    ext x; simp only [mem_Icc, mem_insert]; omega
  rw [h1, Finset.sum_insert (by simp)]
  simp

lemma reduce_to_Hcop (n : ℕ) (hn : 1 ≤ n) (htot : n ^ 2 < 4 * tot n)
    (h : 3 * (Hcop n (tot n)).card + 3 ≤ 4 * tot n) :
    (long n).card + 2 * (atLeastAverage n).card ≤ tot n := by
  have hlong : (long n).card ≤ (atLeastAverage n).card := by
    apply Finset.card_le_card
    intro p hp
    simp only [long, atLeastAverage, mem_filter] at hp ⊢
    exact ⟨hp.1, le_of_lt hp.2⟩
  have hunion : Hcop n (tot n) = atLeastAverage n ∪ smallPairs n := by
    ext ⟨b, d⟩
    simp only [Hcop, atLeastAverage, pairs, smallPairs, mem_union, mem_filter, mem_product, mem_Icc]
    constructor
    · rintro ⟨hbd, hcop, hmul⟩
      by_cases hsum : n < b + d
      · exact Or.inl ⟨⟨hbd, hcop, hsum⟩, hmul⟩
      · exact Or.inr ⟨hbd, hcop, by omega⟩
    · rintro (⟨⟨hbd, hcop, _⟩, hmul⟩ | ⟨hbd, hcop, hsum⟩)
      · exact ⟨hbd, hcop, hmul⟩
      · refine ⟨hbd, hcop, ?_⟩
        have h4 : 4 * (b * d) ≤ (b + d) ^ 2 := by
          have hsq : (0 : ℤ) ≤ ((b : ℤ) - d) ^ 2 := sq_nonneg _
          have h4z : (4 : ℤ) * (b * d) ≤ ((b : ℤ) + d) ^ 2 := by linarith
          exact_mod_cast h4z
        have hle : (b + d) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hsum 2
        omega
  have hdisj : Disjoint (atLeastAverage n) (smallPairs n) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [atLeastAverage, pairs, smallPairs, mem_filter] at hp1 hp2
    omega
  have hcard : (Hcop n (tot n)).card = (atLeastAverage n).card + (smallPairs n).card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hsp := smallPairs_card n hn
  have htp := tot_pos n hn
  omega

lemma coprime_grid_card (n : ℕ) (hn : 1 ≤ n) :
    (((Icc 1 n) ×ˢ (Icc 1 n)).filter fun p => p.1.Coprime p.2).card = 2 * tot n - 1 := by
  let S := ((Icc 1 n) ×ˢ (Icc 1 n)).filter fun p => p.1.Coprime p.2
  let Slt := S.filter fun p => p.1 < p.2
  let Sgt := S.filter fun p => p.2 < p.1
  let Seq := S.filter fun p => p.1 = p.2
  have hpart : S = Slt ∪ Sgt ∪ Seq := by
    ext ⟨a, b⟩
    simp only [S, Slt, Sgt, Seq, mem_union, mem_filter]
    constructor
    · intro h
      rcases lt_trichotomy a b with hlt | heq | hgt
      · exact Or.inl (Or.inl ⟨h, hlt⟩)
      · exact Or.inr ⟨h, heq⟩
      · exact Or.inl (Or.inr ⟨h, hgt⟩)
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hd1 : Disjoint Slt Sgt := by
    rw [Finset.disjoint_left]; intro p h1 h2; simp only [Slt, Sgt, mem_filter] at h1 h2; omega
  have hd2 : Disjoint (Slt ∪ Sgt) Seq := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Slt, Sgt, Seq, mem_union, mem_filter] at h1 h2; omega
  have hcard : S.card = Slt.card + Sgt.card + Seq.card := by
    rw [hpart, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  have hsym : Sgt.card = Slt.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp
      simp only [Slt, Sgt, S, mem_filter, mem_product, mem_Icc] at hp ⊢
      exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, hp.1.2.symm⟩, hp.2⟩
    · intro p1 _ p2 _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · rintro ⟨a, b⟩ hp
      refine ⟨(b, a), ?_, rfl⟩
      simp only [Slt, Sgt, S, mem_filter, mem_product, mem_Icc] at hp ⊢
      exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, hp.1.2.symm⟩, hp.2⟩
  have heq_card : Seq.card = 1 := by
    have h1 : Seq = {(1, 1)} := by
      ext ⟨a, b⟩
      simp only [Seq, S, mem_filter, mem_product, mem_Icc, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨ha, hb⟩, hcop⟩, rfl⟩
        have h1 : a = 1 := by simpa using hcop
        exact ⟨h1, h1⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨⟨⟨⟨le_rfl, hn⟩, ⟨le_rfl, hn⟩⟩, Nat.coprime_one_left 1⟩, rfl⟩
    rw [h1, Finset.card_singleton]
  have hlt_card : Slt.card = tot n - 1 := by
    have hfib : Slt.card = ∑ d ∈ Icc 2 n, (Slt.filter fun p => p.2 = d).card := by
      rw [← Finset.card_eq_sum_card_fiberwise (f := fun p : ℕ × ℕ => p.2) (t := Icc 2 n)]
      rintro ⟨a, b⟩ hp
      change (a, b) ∈ Slt at hp
      simp only [Slt, S, mem_filter, mem_product, mem_Icc] at hp
      dsimp only
      exact mem_Icc.mpr ⟨by omega, hp.1.1.2.2⟩
    have hfiber (d : ℕ) (hd : d ∈ Icc 2 n) : (Slt.filter fun p => p.2 = d).card = d.totient := by
      have hd2 : 2 ≤ d ∧ d ≤ n := mem_Icc.mp hd
      have hbij : (Slt.filter fun p => p.2 = d).card =
          ((Ico 1 (1 + d)).filter fun b => d.Coprime b).card := by
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · rintro ⟨a, b⟩ hp
          simp only [Slt, S, mem_filter, mem_product, mem_Icc, mem_Ico] at hp ⊢
          refine ⟨⟨hp.1.1.1.1.1, by omega⟩, ?_⟩
          have hcop : a.Coprime b := hp.1.1.2
          rw [hp.2] at hcop
          exact hcop.symm
        · intro p1 hp1 p2 hp2 h
          simp only [mem_filter] at hp1 hp2
          exact Prod.ext h (hp1.2.trans hp2.2.symm)
        · intro b hb
          simp only [mem_filter, mem_Ico] at hb
          have hne : b ≠ d := by
            intro hEq
            have h1 : d.Coprime d := hEq ▸ hb.2
            have h2 : d = 1 := by simpa using h1
            omega
          refine ⟨(b, d), ?_, rfl⟩
          simp only [Slt, S, mem_filter, mem_product, mem_Icc]
          exact ⟨⟨⟨⟨⟨hb.1.1, by omega⟩, ⟨by omega, hd2.2⟩⟩, hb.2.symm⟩, by omega⟩, trivial⟩
      rw [hbij, Nat.filter_coprime_Ico_eq_totient]
    rw [hfib, Finset.sum_congr rfl hfiber]
    unfold tot
    have h1 : Icc 1 n = insert 1 (Icc 2 n) := by ext x; simp only [mem_Icc, mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp)]
    simp
  have htp := tot_pos n hn
  change S.card = 2 * tot n - 1
  omega

lemma sum_moebius_divisors_eq (k : ℕ) (hk : 1 ≤ k) :
    ∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℤ) = if k = 1 then 1 else 0 := by
  have h := ArithmeticFunction.moebius_mul_coe_zeta
  have hk0 : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) k =
      (1 : ArithmeticFunction ℤ) k := congrArg (fun f => f k) h
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at hk0
  have hsum : ∑ x ∈ k.divisorsAntidiagonal,
      (ArithmeticFunction.moebius x.1 : ℤ) * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2) =
      ∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℤ) := by
    rw [Nat.sum_divisorsAntidiagonal (f := fun d e =>
      (ArithmeticFunction.moebius d : ℤ) * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) e))]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdk : d ≤ k := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    have hne : k / d ≠ 0 := by
      have : 1 ≤ k / d := Nat.div_pos hdk hdpos
      omega
    simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hne]
  rw [hsum] at hk0
  exact hk0

lemma mobius_inv_grid (n : ℕ) (P : ℕ × ℕ → Prop) [DecidablePred P] :
    ((((Icc 1 n) ×ˢ (Icc 1 n)).filter fun p => p.1.Coprime p.2 ∧ P p).card : ℤ) =
    ∑ g ∈ Icc 1 n, (ArithmeticFunction.moebius g : ℤ) *
      ((((Icc 1 (n / g)) ×ˢ (Icc 1 (n / g))).filter fun q => P (g * q.1, g * q.2)).card : ℤ) := by
  let G := ((Icc 1 n) ×ˢ (Icc 1 n)).filter P
  have hlhs : ((((Icc 1 n) ×ˢ (Icc 1 n)).filter fun p => p.1.Coprime p.2 ∧ P p).card : ℤ) =
      ∑ p ∈ G, if Nat.gcd p.1 p.2 = 1 then (1 : ℤ) else 0 := by
    rw [Finset.sum_boole]
    congr 2
    ext p
    simp only [G, mem_filter, Nat.Coprime]
    tauto
  rw [hlhs]
  have hstep1 : ∑ p ∈ G, (if Nat.gcd p.1 p.2 = 1 then (1 : ℤ) else 0) =
      ∑ p ∈ G, ∑ g ∈ Icc 1 n, if g ∣ p.1 ∧ g ∣ p.2 then (ArithmeticFunction.moebius g : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [G, mem_filter, mem_product, mem_Icc] at hp
    have hgcd_pos : 1 ≤ Nat.gcd p.1 p.2 := Nat.gcd_pos_of_pos_left p.2 (by omega)
    rw [← sum_moebius_divisors_eq (Nat.gcd p.1 p.2) hgcd_pos]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext g
    simp only [Nat.mem_divisors, mem_filter, mem_Icc, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨hg1, hg2⟩, hne⟩
      have hgle : g ≤ p.1 := Nat.le_of_dvd (by omega) hg1
      have hgpos : 1 ≤ g := Nat.pos_of_dvd_of_pos hg1 (by omega)
      exact ⟨⟨hgpos, by omega⟩, hg1, hg2⟩
    · rintro ⟨⟨hg1, _⟩, hd1, hd2⟩
      exact ⟨⟨hd1, hd2⟩, by omega⟩
  rw [hstep1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun g hg => ?_
  have hg1 : 1 ≤ g ∧ g ≤ n := mem_Icc.mp hg
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 2
  refine Finset.card_bij (fun p _ => (p.1 / g, p.2 / g)) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    simp only [G, mem_filter, mem_product, mem_Icc] at hp ⊢
    obtain ⟨⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, hP⟩, hd1, hd2⟩ := hp
    have hq1 : g * (a / g) = a := Nat.mul_div_cancel' hd1
    have hq2 : g * (b / g) = b := Nat.mul_div_cancel' hd2
    have ha1' : 1 ≤ a / g := Nat.div_pos (Nat.le_of_dvd (by omega) hd1) (by omega)
    have hb1' : 1 ≤ b / g := Nat.div_pos (Nat.le_of_dvd (by omega) hd2) (by omega)
    exact ⟨⟨⟨ha1', Nat.div_le_div_right ha2⟩, ⟨hb1', Nat.div_le_div_right hb2⟩⟩,
      by rwa [hq1, hq2]⟩
  · intro p1 hp1 p2 hp2 hEq
    simp only [mem_filter] at hp1 hp2
    have h1 := congrArg Prod.fst hEq
    have h2 := congrArg Prod.snd hEq
    dsimp only at h1 h2
    ext
    · rw [← Nat.mul_div_cancel' hp1.2.1, ← Nat.mul_div_cancel' hp2.2.1, h1]
    · rw [← Nat.mul_div_cancel' hp1.2.2, ← Nat.mul_div_cancel' hp2.2.2, h2]
  · rintro ⟨a, b⟩ hq
    simp only [G, mem_filter, mem_product, mem_Icc] at hq ⊢
    obtain ⟨⟨⟨hq1a, hq1b⟩, ⟨hq2a, hq2b⟩⟩, hP⟩ := hq
    refine ⟨(g * a, g * b), ?_, ?_⟩
    · refine ⟨⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, hP⟩, dvd_mul_right g a, dvd_mul_right g b⟩
      · exact Nat.mul_pos (by omega) (by omega)
      · exact (Nat.mul_le_mul_left g hq1b).trans (Nat.mul_div_le n g)
      · exact Nat.mul_pos (by omega) (by omega)
      · exact (Nat.mul_le_mul_left g hq2b).trans (Nat.mul_div_le n g)
    · ext <;> exact Nat.mul_div_cancel_left _ (by omega)

lemma two_tot_sub_one_eq_mobius (n : ℕ) (hn : 1 ≤ n) :
    (2 * (tot n : ℤ) - 1) =
    ∑ g ∈ Icc 1 n, (ArithmeticFunction.moebius g : ℤ) * ((n / g : ℕ) : ℤ) ^ 2 := by
  have h1 := mobius_inv_grid n (fun _ => True)
  have hlhs : (((Icc 1 n) ×ˢ (Icc 1 n)).filter fun p => p.1.Coprime p.2 ∧ True).card =
      2 * tot n - 1 := by
    simpa using coprime_grid_card n hn
  have htp := tot_pos n hn
  rw [hlhs, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun g _ => ?_
  congr 1
  simp [Finset.card_product, sq]

lemma Hcop_card_eq_mobius (n T : ℕ) :
    ((Hcop n T).card : ℤ) =
    ∑ g ∈ Icc 1 n, (ArithmeticFunction.moebius g : ℤ) * (D (n / g) (T / g ^ 2) : ℤ) := by
  have h := mobius_inv_grid n (fun p => p.1 * p.2 ≤ T)
  change ((Hcop n T).card : ℤ) = _ at h
  rw [h]
  refine Finset.sum_congr rfl fun g hg => ?_
  have hg1 : 1 ≤ g := (mem_Icc.mp hg).1
  have hg2 : 0 < g ^ 2 := by positivity
  congr 2
  unfold D Dset
  congr 1
  ext ⟨a, b⟩
  simp only [mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨hab, hle⟩
    refine ⟨hab, (Nat.le_div_iff_mul_le hg2).mpr ?_⟩
    calc a * b * g ^ 2 = (g * a) * (g * b) := by ring
      _ ≤ T := hle
  · rintro ⟨hab, hle⟩
    refine ⟨hab, ?_⟩
    have hmul := (Nat.le_div_iff_mul_le hg2).mp hle
    calc (g * a) * (g * b) = a * b * g ^ 2 := by ring
      _ ≤ T := hmul

lemma main_comb_identity (n : ℕ) (hn : 1 ≤ n) :
    (4 * (tot n : ℤ) - 3 * ((Hcop n (tot n)).card : ℤ)) =
    2 * (tot n : ℤ) + 1 +
    ∑ g ∈ Icc 1 n, (ArithmeticFunction.moebius g : ℤ) *
      (((n / g : ℕ) : ℤ) ^ 2 - 3 * (D (n / g) (tot n / g ^ 2) : ℤ)) := by
  have htot := two_tot_sub_one_eq_mobius n hn
  have hH := Hcop_card_eq_mobius n (tot n)
  have hsum : ∑ g ∈ Icc 1 n, (ArithmeticFunction.moebius g : ℤ) *
      (((n / g : ℕ) : ℤ) ^ 2 - 3 * (D (n / g) (tot n / g ^ 2) : ℤ)) =
      (∑ g ∈ Icc 1 n, (ArithmeticFunction.moebius g : ℤ) * ((n / g : ℕ) : ℤ) ^ 2) -
      3 * (∑ g ∈ Icc 1 n, (ArithmeticFunction.moebius g : ℤ) * (D (n / g) (tot n / g ^ 2) : ℤ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g _ => by ring
  rw [hsum, ← htot, ← hH]
  ring

lemma D_eq_hyperbola (m C : ℕ) (hC : C ≤ m ^ 2) :
    D m C = 2 * m * (C / m) + 2 * (∑ a ∈ Icc (C / m + 1) (Nat.sqrt C), C / a) - (Nat.sqrt C) ^ 2 := by
  let s := Nat.sqrt C
  let r := C / m
  have hs_le_m : s ≤ m := by
    by_contra hlt
    have h1 : (m + 1) * (m + 1) ≤ s * s := Nat.mul_le_mul (by omega) (by omega)
    have h2 : s * s ≤ C := Nat.sqrt_le C
    nlinarith
  have hr_le_s : r ≤ s := by
    by_cases hm : m = 0
    · subst hm; simp [r]
    · have h1 : r * r ≤ C := by
        have hrm : r * m ≤ C := Nat.div_mul_le_self C m
        have hrs : r ≤ m := by
          by_contra hgt
          have hsq : m ^ 2 = m * m := sq m
          have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
          have : (m + 1) * m ≤ r * m := Nat.mul_le_mul_right m (by omega)
          nlinarith
        calc r * r ≤ r * m := Nat.mul_le_mul_left r hrs
          _ ≤ C := hrm
      exact Nat.le_sqrt.mpr h1
  let A := (Dset m C).filter fun p => p.1 ≤ s
  let B := (Dset m C).filter fun p => p.2 ≤ s
  have hunion : Dset m C = A ∪ B := by
    ext ⟨a, b⟩
    simp only [A, B, Dset, mem_union, mem_filter, mem_product, mem_Icc]
    constructor
    · intro h
      by_cases ha : a ≤ s
      · exact Or.inl ⟨h, ha⟩
      · right
        refine ⟨h, ?_⟩
        by_contra hb
        have h1 : (s + 1) * (s + 1) ≤ a * b := Nat.mul_le_mul (by omega) (by omega)
        have h2 : C < (s + 1) * (s + 1) := Nat.lt_succ_sqrt C
        omega
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hinter : A ∩ B = (Icc 1 s) ×ˢ (Icc 1 s) := by
    ext ⟨a, b⟩
    simp only [A, B, Dset, mem_inter, mem_filter, mem_product, mem_Icc]
    constructor
    · rintro ⟨⟨⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, _⟩, ha⟩, ⟨_, hb⟩⟩
      exact ⟨⟨ha1, ha⟩, ⟨hb1, hb⟩⟩
    · rintro ⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩
      have hmul : a * b ≤ C := (Nat.mul_le_mul ha2 hb2).trans (Nat.sqrt_le C)
      have hD : ((1 ≤ a ∧ a ≤ m) ∧ 1 ≤ b ∧ b ≤ m) ∧ a * b ≤ C :=
        ⟨⟨⟨ha1, ha2.trans hs_le_m⟩, ⟨hb1, hb2.trans hs_le_m⟩⟩, hmul⟩
      exact ⟨⟨hD, ha2⟩, ⟨hD, hb2⟩⟩
  have hB : B.card = A.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp
      simp only [A, B, Dset, mem_filter, mem_product, mem_Icc] at hp ⊢
      exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, by rw [Nat.mul_comm]; exact hp.1.2⟩, hp.2⟩
    · intro p1 _ p2 _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · rintro ⟨a, b⟩ hp
      refine ⟨(b, a), ?_, rfl⟩
      simp only [A, B, Dset, mem_filter, mem_product, mem_Icc] at hp ⊢
      exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, by rw [Nat.mul_comm]; exact hp.1.2⟩, hp.2⟩
  have hA : A.card = m * r + ∑ a ∈ Icc (r + 1) s, C / a := by
    have hfib : A.card = ∑ a ∈ Icc 1 s, (A.filter fun p => p.1 = a).card := by
      rw [← Finset.card_eq_sum_card_fiberwise (f := fun p : ℕ × ℕ => p.1) (t := Icc 1 s)]
      rintro ⟨a, b⟩ hp
      change (a, b) ∈ A at hp
      simp only [A, Dset, mem_filter, mem_product, mem_Icc] at hp
      exact mem_Icc.mpr ⟨hp.1.1.1.1, hp.2⟩
    have hfiber (a : ℕ) (ha : a ∈ Icc 1 s) :
        (A.filter fun p => p.1 = a).card = min m (C / a) := by
      have ha1 : 1 ≤ a ∧ a ≤ s := mem_Icc.mp ha
      have hbij : (A.filter fun p => p.1 = a).card = (Icc 1 (min m (C / a))).card := by
        refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · rintro ⟨x, b⟩ hp
          simp only [A, Dset, mem_filter, mem_product, mem_Icc] at hp ⊢
          refine ⟨hp.1.1.1.2.1, le_min hp.1.1.1.2.2 ?_⟩
          refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
          rw [Nat.mul_comm, ← hp.2]
          exact hp.1.1.2
        · intro p1 hp1 p2 hp2 h
          simp only [mem_filter] at hp1 hp2
          exact Prod.ext (hp1.2.trans hp2.2.symm) h
        · intro b hb
          simp only [mem_Icc] at hb
          refine ⟨(a, b), ?_, rfl⟩
          simp only [A, Dset, mem_filter, mem_product, mem_Icc]
          have hbm : b ≤ m := hb.2.trans (min_le_left _ _)
          have hbc : b ≤ C / a := hb.2.trans (min_le_right _ _)
          have hmul : a * b ≤ C := by
            rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le (by omega)).mp hbc
          exact ⟨⟨⟨⟨⟨ha1.1, ha1.2.trans hs_le_m⟩, ⟨hb.1, hbm⟩⟩, hmul⟩, ha1.2⟩, trivial⟩
      rw [hbij, Nat.card_Icc, Nat.add_sub_cancel]
    rw [hfib, Finset.sum_congr rfl hfiber]
    have hsplit : Icc 1 s = Icc 1 r ∪ Icc (r + 1) s := by
      ext a
      simp only [mem_Icc, mem_union]
      constructor
      · intro h
        by_cases hle : a ≤ r
        · exact Or.inl ⟨h.1, hle⟩
        · exact Or.inr ⟨Nat.succ_le_of_lt (Nat.lt_of_not_ge hle), h.2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2.trans hr_le_s⟩
        · exact ⟨le_trans (Nat.succ_le_succ (Nat.zero_le r)) h1, h2⟩
    have hdisj : Disjoint (Icc 1 r) (Icc (r + 1) s) := by
      rw [Finset.disjoint_left]; intro a h1 h2; simp only [mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hleft : ∑ a ∈ Icc 1 r, min m (C / a) = m * r := by
      have hcongr : ∑ a ∈ Icc 1 r, min m (C / a) = ∑ _a ∈ Icc 1 r, m := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha1 : 1 ≤ a ∧ a ≤ r := mem_Icc.mp ha
        apply min_eq_left
        refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
        calc m * a ≤ m * r := Nat.mul_le_mul_left m ha1.2
          _ ≤ C := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self C m
      rw [hcongr, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul, Nat.mul_comm]
    have hright : ∑ a ∈ Icc (r + 1) s, min m (C / a) = ∑ a ∈ Icc (r + 1) s, C / a := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha1 : r + 1 ≤ a ∧ a ≤ s := mem_Icc.mp ha
      apply min_eq_right
      by_cases hm : m = 0
      · subst hm
        have hC0 : C = 0 := by nlinarith
        subst hC0
        have hs0 : s = 0 := by simp [s]
        omega
      · have hgt : C < m * a := by
          have h1 : C < (r + 1) * m := by
            have := Nat.lt_div_mul_add (a := C) (b := m) (by omega)
            have hr1 : (r + 1) * m = C / m * m + m := by ring
            omega
          calc C < (r + 1) * m := h1
            _ = m * (r + 1) := Nat.mul_comm _ _
            _ ≤ m * a := Nat.mul_le_mul_left m ha1.1
        have hapos : 0 < a := Nat.lt_of_lt_of_le (Nat.succ_pos r) ha1.1
        have hlt : C / a < m := (Nat.div_lt_iff_lt_mul hapos).mpr hgt
        omega
    rw [hleft, hright]
  have hiu := Finset.card_union_add_card_inter A B
  rw [← hunion, hinter, hB, Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, ← sq, hA] at hiu
  change D m C + s ^ 2 = (m * r + ∑ a ∈ Icc (r + 1) s, C / a) +
    (m * r + ∑ a ∈ Icc (r + 1) s, C / a) at hiu
  have hdouble : (m * r + ∑ a ∈ Icc (r + 1) s, C / a) + (m * r + ∑ a ∈ Icc (r + 1) s, C / a) =
      2 * m * r + 2 * ∑ a ∈ Icc (r + 1) s, C / a := by ring
  exact Nat.eq_sub_of_add_eq (hiu.trans hdouble)

/-! ### Part 2: Elementary analytic bounds (zero PNT) -/

lemma moebius_abs_le_one (g : ℕ) : |(ArithmeticFunction.moebius g : ℤ)| ≤ 1 := by
  by_cases hsq : Squarefree g
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
    have hpow : |(-1 : ℤ) ^ (ArithmeticFunction.cardFactors g)| = 1 := by
      rw [abs_pow, abs_neg, abs_one, one_pow]
    omega
  · have hz : ArithmeticFunction.moebius g = 0 := by
      by_contra hne
      exact hsq ((ArithmeticFunction.moebius_ne_zero_iff_squarefree).mp hne)
    simp [hz]

lemma moebius_eq_zero_of_sq_dvd (g p : ℕ) (hp : 2 ≤ p) (hd : p ^ 2 ∣ g) :
    ArithmeticFunction.moebius g = 0 := by
  by_contra hne
  have hsq : Squarefree g := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hne
  have hunit : IsUnit p := hsq p (by simpa [sq] using hd)
  have hp1 : p = 1 := Nat.isUnit_iff.mp hunit
  omega

lemma tsum_moebius_div_sq :
    ∑' g : ℕ, ((ArithmeticFunction.moebius g : ℤ) : ℝ) / (g : ℝ) ^ 2 = 6 / Real.pi ^ 2 := by
  have hz : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) (Real.pi ^ 2 / 6) := hasSum_zeta_two
  have hsz : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := hz.summable
  have hsm_norm : Summable (fun g : ℕ =>
      ‖((ArithmeticFunction.moebius g : ℤ) : ℝ) / (g : ℝ) ^ 2‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun g => ?_) hsz
    rw [norm_div, norm_pow, Real.norm_natCast, Real.norm_eq_abs]
    have habs : |((ArithmeticFunction.moebius g : ℤ) : ℝ)| ≤ 1 := by
      exact_mod_cast moebius_abs_le_one g
    exact div_le_div_of_nonneg_right habs (sq_nonneg _)
  have hsz_norm : Summable (fun n : ℕ => ‖(1 : ℝ) / (n : ℝ) ^ 2‖) :=
    hsz.congr fun n => (Real.norm_of_nonneg (by positivity)).symm
  have hprod := tsum_mul_tsum_of_summable_norm hsm_norm hsz_norm
  have hprod_eq : (∑' z : ℕ × ℕ,
      (((ArithmeticFunction.moebius z.1 : ℤ) : ℝ) / (z.1 : ℝ) ^ 2) *
      ((1 : ℝ) / (z.2 : ℝ) ^ 2)) = 1 := by
    let f : ℕ × ℕ → ℝ := fun z =>
      (((ArithmeticFunction.moebius z.1 : ℤ) : ℝ) / (z.1 : ℝ) ^ 2) *
      ((1 : ℝ) / (z.2 : ℝ) ^ 2)
    have hsumm : Summable f := by
      refine Summable.of_norm ?_
      simpa only [f, norm_mul] using hsm_norm.mul_of_nonneg hsz_norm (fun _ => norm_nonneg _)
        (fun _ => norm_nonneg _)
    let e := Equiv.sigmaFiberEquiv (fun z : ℕ × ℕ => z.1 * z.2)
    have hsumm_sig : Summable (fun w : (m : ℕ) × {z : ℕ × ℕ // z.1 * z.2 = m} => f w.2.1) :=
      (e.summable_iff).mpr hsumm
    have hsumm_fib (m : ℕ) : Summable (fun z : {z : ℕ × ℕ // z.1 * z.2 = m} => f z.1) :=
      hsumm.comp_injective Subtype.val_injective
    have hreidx : ∑' z : ℕ × ℕ, f z =
        ∑' m : ℕ, ∑' z : {z : ℕ × ℕ // z.1 * z.2 = m}, f z.1 := by
      rw [← Equiv.tsum_eq e f]
      exact hsumm_sig.tsum_sigma' hsumm_fib
    change ∑' z : ℕ × ℕ, f z = 1
    rw [hreidx]
    have hfib (m : ℕ) : (∑' z : {z : ℕ × ℕ // z.1 * z.2 = m}, f z.1) =
        if m = 1 then (1 : ℝ) else 0 := by
      by_cases hm : m = 0
      · subst hm
        simp only [zero_ne_one, ↓reduceIte]
        have h0 : ∀ z : {z : ℕ × ℕ // z.1 * z.2 = 0}, f z.1 = 0 := fun z => by
          rcases mul_eq_zero.mp z.2 with h1 | h2
          · simp [f, h1]
          · simp [f, h2]
        simp [h0]
      · have hfin : ∀ z : ℕ × ℕ, z.1 * z.2 = m ↔ z ∈ m.divisorsAntidiagonal := fun ⟨a, b⟩ => by
          simp [Nat.mem_divisorsAntidiagonal, hm]
        let eqv : {z : ℕ × ℕ // z.1 * z.2 = m} ≃ {z : ℕ × ℕ // z ∈ m.divisorsAntidiagonal} :=
          Equiv.subtypeEquivRight hfin
        have htsum : (∑' z : {z : ℕ × ℕ // z.1 * z.2 = m}, f z.1) =
            ∑ z ∈ m.divisorsAntidiagonal, f z := by
          rw [← Finset.tsum_subtype' m.divisorsAntidiagonal f]
          exact Equiv.tsum_eq eqv (fun z => f z.1)
        rw [htsum]
        have hterm : ∑ z ∈ m.divisorsAntidiagonal, f z =
            ((∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℤ) : ℤ) : ℝ) / (m : ℝ) ^ 2 := by
          simp only [f]
          rw [Nat.sum_divisorsAntidiagonal (f := fun d e =>
            (((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ) ^ 2) * ((1 : ℝ) / (e : ℝ) ^ 2))]
          rw [Int.cast_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun d hd => ?_
          have hdm : d * (m / d) = m := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
          have hdmR : (d : ℝ) * ((m / d : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast hdm
          rw [div_mul_div_comm, mul_one, ← mul_pow, hdmR]
        rw [hterm, sum_moebius_divisors_eq m (Nat.pos_of_ne_zero hm)]
        split_ifs with h1
        · subst h1; norm_num
        · norm_num
    simp_rw [hfib]
    rw [tsum_ite_eq]
  rw [hprod_eq, hz.tsum_eq] at hprod
  have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  field_simp [hpi] at hprod ⊢
  linarith

lemma sum_one_div_sq_tail (n : ℕ) (hn : 1 ≤ n) :
    ∑' k : ℕ, (1 : ℝ) / ((n + 1 + k : ℕ) : ℝ) ^ 2 ≤ 1 / (n : ℝ) := by
  have hle : ∀ k : ℕ, (1 : ℝ) / ((n + 1 + k : ℕ) : ℝ) ^ 2 ≤
      (1 : ℝ) / ((n + k : ℕ) : ℝ) - (1 : ℝ) / ((n + k + 1 : ℕ) : ℝ) := by
    intro k
    have h1 : (0 : ℝ) < (n + k : ℕ) := by exact_mod_cast (show 0 < n + k by omega)
    have h2 : (0 : ℝ) < (n + k + 1 : ℕ) := by exact_mod_cast (show 0 < n + k + 1 by omega)
    have hEq : ((n + 1 + k : ℕ) : ℝ) = ((n + k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hEq, div_sub_div _ _ (ne_of_gt h1) (ne_of_gt h2)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith
  have htele : HasSum (fun k : ℕ =>
      (1 : ℝ) / ((n + k : ℕ) : ℝ) - (1 : ℝ) / ((n + k + 1 : ℕ) : ℝ)) (1 / (n : ℝ)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hsum (N : ℕ) : ∑ k ∈ range N,
          ((1 : ℝ) / ((n + k : ℕ) : ℝ) - (1 : ℝ) / ((n + k + 1 : ℕ) : ℝ)) =
          1 / (n : ℝ) - 1 / ((n + N : ℕ) : ℝ) := by
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih]
          push_cast; ring
      simp_rw [hsum]
      have htend : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / ((n + N : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun N : ℕ => ((n + N : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
          refine Filter.tendsto_atTop_mono (fun N => ?_) tendsto_natCast_atTop_atTop
          exact_mod_cast (Nat.le_add_left N n)
        exact tendsto_const_nhds.div_atTop h1
      simpa using tendsto_const_nhds.sub htend
    · intro k
      have h1 : (0 : ℝ) < (n + k : ℕ) := by exact_mod_cast (show 0 < n + k by omega)
      have h2 : ((n + k : ℕ) : ℝ) ≤ ((n + k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + k ≤ n + k + 1)
      have := one_div_le_one_div_of_le h1 h2
      linarith
  have hsum_lhs : Summable (fun k : ℕ => (1 : ℝ) / ((n + 1 + k : ℕ) : ℝ) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hle htele.summable
  exact (hsum_lhs.tsum_le_tsum hle htele.summable).trans_eq htele.tsum_eq

lemma moebius_sq_tail (n : ℕ) (hn : 1 ≤ n) :
    |(∑ g ∈ Icc 1 n, ((ArithmeticFunction.moebius g : ℤ) : ℝ) / (g : ℝ) ^ 2) - 6 / Real.pi ^ 2| ≤
    1 / (n : ℝ) := by
  let f : ℕ → ℝ := fun g => ((ArithmeticFunction.moebius g : ℤ) : ℝ) / (g : ℝ) ^ 2
  have hnorm_le : ∀ g : ℕ, ‖f g‖ ≤ (1 : ℝ) / (g : ℝ) ^ 2 := by
    intro g
    simp only [f, norm_div, norm_pow, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) g)]
    have habs : |((ArithmeticFunction.moebius g : ℤ) : ℝ)| ≤ (1 : ℝ) := by
      exact_mod_cast moebius_abs_le_one g
    exact div_le_div_of_nonneg_right habs (sq_nonneg (g : ℝ))
  have hsf_norm : Summable (fun g : ℕ => ‖f g‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_le hasSum_zeta_two.summable
  have hsf : Summable f := Summable.of_norm hsf_norm
  have hsplit := hsf.sum_add_tsum_nat_add (n + 1)
  have hrange : ∑ g ∈ range (n + 1), f g = ∑ g ∈ Icc 1 n, f g := by
    have h1 : range (n + 1) = insert 0 (Icc 1 n) := by
      ext g; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [h1, Finset.sum_insert (by simp)]
    simp [f]
  rw [hrange, tsum_moebius_div_sq] at hsplit
  have hdiff : (∑ g ∈ Icc 1 n, f g) - 6 / Real.pi ^ 2 = -(∑' k : ℕ, f (k + (n + 1))) := by linarith
  rw [hdiff, abs_neg]
  have hsf_shift : Summable (fun k : ℕ => ‖f (k + (n + 1))‖) :=
    hsf_norm.comp_injective (add_left_injective (n + 1))
  have habs_le : |∑' k : ℕ, f (k + (n + 1))| ≤ ∑' k : ℕ, ‖f (k + (n + 1))‖ := by
    simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsf_shift
  refine habs_le.trans ?_
  have hle : ∀ k : ℕ, ‖f (k + (n + 1))‖ ≤ (1 : ℝ) / ((n + 1 + k : ℕ) : ℝ) ^ 2 := by
    intro k
    have h1 := hnorm_le (k + (n + 1))
    have hEq : ((k + (n + 1) : ℕ) : ℝ) = ((n + 1 + k : ℕ) : ℝ) := by push_cast; ring
    rwa [hEq] at h1
  have hsum_rhs : Summable (fun k : ℕ => (1 : ℝ) / ((n + 1 + k : ℕ) : ℝ) ^ 2) :=
    hasSum_zeta_two.summable.comp_injective (add_right_injective (n + 1))
  exact (hsf_shift.tsum_le_tsum hle hsum_rhs).trans (sum_one_div_sq_tail n hn)

lemma landau_identity (n : ℕ) (hn : 1 ≤ n) :
    ∑ g ∈ Icc 1 n, (ArithmeticFunction.moebius g : ℤ) * ((n / g : ℕ) : ℤ) = 1 := by
  have h1 : (1 : ℤ) = ∑ m ∈ Icc 1 n, if m = 1 then (1 : ℤ) else 0 := by
    rw [Finset.sum_ite_eq']
    simp [mem_Icc.mpr ⟨le_rfl, hn⟩]
  rw [h1]
  have h2 : ∑ m ∈ Icc 1 n, (if m = 1 then (1 : ℤ) else 0) =
      ∑ m ∈ Icc 1 n, ∑ g ∈ Icc 1 n, if g ∣ m then (ArithmeticFunction.moebius g : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m ∧ m ≤ n := mem_Icc.mp hm
    rw [← sum_moebius_divisors_eq m hm1.1, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext g
    simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    constructor
    · rintro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans hm1.2⟩, hd⟩
    · rintro ⟨⟨hg1, _⟩, hd⟩
      exact ⟨hd, by omega⟩
  rw [h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun g hg => ?_
  have hg1 : 1 ≤ g := (mem_Icc.mp hg).1
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 2
  have hEq : (Icc 1 n).filter (fun m => g ∣ m) = (Ioc 0 n).filter (fun m => g ∣ m) := by
    ext m; simp only [mem_filter, mem_Icc, mem_Ioc]; omega
  rw [hEq, Nat.Ioc_filter_dvd_card_eq_div]

lemma count_not_dvd4_not_dvd9 (n : ℕ) :
    ((Icc 1 n).filter fun g => ¬ 4 ∣ g ∧ ¬ 9 ∣ g).card ≤ 2 * (n / 3) + 2 := by
  let S := (Icc 1 n).filter fun g => ¬ 4 ∣ g ∧ ¬ 9 ∣ g
  let A := (Icc 1 n).filter fun g => 4 ∣ g
  let B := (Icc 1 n).filter fun g => 9 ∣ g
  have hcardA : A.card = n / 4 := by
    have h : A = (Ioc 0 n).filter fun g => 4 ∣ g := by ext g; simp [A]; omega
    rw [h, Nat.Ioc_filter_dvd_card_eq_div]
  have hcardB : B.card = n / 9 := by
    have h : B = (Ioc 0 n).filter fun g => 9 ∣ g := by ext g; simp [B]; omega
    rw [h, Nat.Ioc_filter_dvd_card_eq_div]
  have hcardAB : (A ∩ B).card = n / 36 := by
    have h : A ∩ B = (Ioc 0 n).filter fun g => 36 ∣ g := by
      ext g
      simp only [A, B, mem_inter, mem_filter, mem_Icc, mem_Ioc]
      constructor
      · rintro ⟨⟨hg, h4⟩, ⟨_, h9⟩⟩
        exact ⟨by omega, (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 4 9) h4 h9)⟩
      · rintro ⟨hg, h36⟩
        exact ⟨⟨by omega, dvd_trans (by decide : 4 ∣ 36) h36⟩,
          ⟨by omega, dvd_trans (by decide : 9 ∣ 36) h36⟩⟩
    rw [h, Nat.Ioc_filter_dvd_card_eq_div]
  have hpart : S ∪ (A ∪ B) = Icc 1 n := by
    ext g; simp only [S, A, B, mem_union, mem_filter, mem_Icc]; tauto
  have hdisj : Disjoint S (A ∪ B) := by
    rw [Finset.disjoint_left]; intro g h1 h2; simp only [S, A, B, mem_union, mem_filter] at h1 h2; tauto
  have h1 : S.card + (A ∪ B).card = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hpart, Nat.card_Icc]; omega
  have h2 := Finset.card_union_add_card_inter A B
  rw [hcardA, hcardB, hcardAB] at h2
  have harith : n - (n / 4 + n / 9 - n / 36) ≤ 2 * (n / 3) + 2 := by omega
  change S.card ≤ 2 * (n / 3) + 2
  omega

lemma landau_moebius_bound (n : ℕ) (hn : 1 ≤ n) :
    |∑ g ∈ Icc 1 n, ((ArithmeticFunction.moebius g : ℤ) : ℝ) / (g : ℝ)| ≤
    2 / 3 + 3 / (n : ℝ) := by
  have hid : (∑ g ∈ Icc 1 n, ((ArithmeticFunction.moebius g : ℤ) : ℝ) * ((n / g : ℕ) : ℝ)) = 1 := by
    have h0 := congrArg (Int.cast (R := ℝ)) (landau_identity n hn)
    rw [Int.cast_sum, Int.cast_one] at h0
    refine (Finset.sum_congr rfl fun g _ => ?_).symm.trans h0
    simp only [Int.cast_mul, Int.cast_natCast]
  have hdiff : (n : ℝ) * (∑ g ∈ Icc 1 n, ((ArithmeticFunction.moebius g : ℤ) : ℝ) / (g : ℝ)) - 1 =
      ∑ g ∈ Icc 1 n, ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
        ((n : ℝ) / (g : ℝ) - ((n / g : ℕ) : ℝ)) := by
    rw [← hid, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g _ => by ring
  have hbound : |∑ g ∈ Icc 1 n, ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
      ((n : ℝ) / (g : ℝ) - ((n / g : ℕ) : ℝ))| ≤
      (((Icc 1 n).filter fun g => ¬ 4 ∣ g ∧ ¬ 9 ∣ g).card : ℝ) := by
    calc |∑ g ∈ Icc 1 n, ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
          ((n : ℝ) / (g : ℝ) - ((n / g : ℕ) : ℝ))|
        ≤ ∑ g ∈ Icc 1 n, |((ArithmeticFunction.moebius g : ℤ) : ℝ) *
            ((n : ℝ) / (g : ℝ) - ((n / g : ℕ) : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ g ∈ Icc 1 n, if ¬ 4 ∣ g ∧ ¬ 9 ∣ g then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun g hg => ?_
          have hg1 : 1 ≤ g := (mem_Icc.mp hg).1
          by_cases h49 : ¬ 4 ∣ g ∧ ¬ 9 ∣ g
          · rw [if_pos h49, abs_mul]
            have hm : |((ArithmeticFunction.moebius g : ℤ) : ℝ)| ≤ 1 := by
              exact_mod_cast moebius_abs_le_one g
            have hfrac0 : 0 ≤ (n : ℝ) / (g : ℝ) - ((n / g : ℕ) : ℝ) := by
              rw [sub_nonneg, le_div_iff₀ (by positivity)]
              exact_mod_cast Nat.div_mul_le_self n g
            have hfrac1 : (n : ℝ) / (g : ℝ) - ((n / g : ℕ) : ℝ) ≤ 1 := by
              have hlt : n < (n / g + 1) * g := by
                have := Nat.lt_div_mul_add (a := n) (b := g) (by omega)
                linarith [show (n / g + 1) * g = n / g * g + g by ring]
              have hltR : (n : ℝ) < (((n / g : ℕ) : ℝ) + 1) * (g : ℝ) := by exact_mod_cast hlt
              rw [sub_le_iff_le_add', div_le_iff₀ (by positivity)]
              linarith
            rw [abs_of_nonneg hfrac0]
            nlinarith
          · rw [if_neg h49]
            have hzero : ArithmeticFunction.moebius g = 0 := by
              by_cases h4 : 4 ∣ g
              · exact moebius_eq_zero_of_sq_dvd g 2 le_rfl (by simpa using h4)
              · have h9 : 9 ∣ g := by tauto
                exact moebius_eq_zero_of_sq_dvd g 3 (by decide) (by simpa using h9)
            simp [hzero]
      _ = (((Icc 1 n).filter fun g => ¬ 4 ∣ g ∧ ¬ 9 ∣ g).card : ℝ) := by
          rw [Finset.sum_boole]
  have hcnt : (((Icc 1 n).filter fun g => ¬ 4 ∣ g ∧ ¬ 9 ∣ g).card : ℝ) ≤ (2 / 3 : ℝ) * n + 2 := by
    have h1 : (((Icc 1 n).filter fun g => ¬ 4 ∣ g ∧ ¬ 9 ∣ g).card : ℝ) ≤
        2 * ((n / 3 : ℕ) : ℝ) + 2 := by exact_mod_cast count_not_dvd4_not_dvd9 n
    have h2 : 3 * ((n / 3 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 3
    linarith
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have htri : |(n : ℝ) * (∑ g ∈ Icc 1 n, ((ArithmeticFunction.moebius g : ℤ) : ℝ) / (g : ℝ))| ≤
      (2 / 3 : ℝ) * n + 3 := by
    have h1 : |(n : ℝ) * (∑ g ∈ Icc 1 n, ((ArithmeticFunction.moebius g : ℤ) : ℝ) / (g : ℝ)) - 1| ≤
        (2 / 3 : ℝ) * n + 2 := hdiff ▸ hbound.trans hcnt
    have h2 := abs_sub_abs_le_abs_sub
      ((n : ℝ) * (∑ g ∈ Icc 1 n, ((ArithmeticFunction.moebius g : ℤ) : ℝ) / (g : ℝ))) 1
    simp only [abs_one] at h2
    linarith
  rw [abs_mul, abs_of_pos hn_pos] at htri
  rw [← mul_le_mul_iff_right₀ hn_pos]
  calc (n : ℝ) * |∑ g ∈ Icc 1 n, ((ArithmeticFunction.moebius g : ℤ) : ℝ) / (g : ℝ)|
      ≤ (2 / 3 : ℝ) * n + 3 := htri
    _ = (n : ℝ) * (2 / 3 + 3 / (n : ℝ)) := by field_simp [ne_of_gt hn_pos]

/-! ### Elementary log and harmonic sum inequalities -/

private lemma hasDerivAt_log_ratio (t : ℝ) (h1 : 0 < 1 + t) (h2 : 0 < 1 - t) :
    HasDerivAt (fun x : ℝ => Real.log ((1 + x) / (1 - x))) (2 / (1 - t ^ 2)) t := by
  have hd1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t := by
    simpa using ((hasDerivAt_id t).const_add 1).log (ne_of_gt h1)
  have hd2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - t)) t := by
    have h := ((hasDerivAt_id t).const_sub 1).log (ne_of_gt h2)
    simpa [neg_div] using h
  have hEq : (fun x : ℝ => Real.log ((1 + x) / (1 - x))) =ᶠ[nhds t]
      (fun x : ℝ => Real.log (1 + x) - Real.log (1 - x)) := by
    filter_upwards [Ioo_mem_nhds (by linarith : -1 < t) (by linarith : t < 1)] with x hx
    exact Real.log_div (by linarith [hx.1]) (by linarith [hx.2])
  have hden : 1 - t ^ 2 ≠ 0 := by nlinarith
  refine ((hd1.sub hd2).congr_of_eventuallyEq hEq).congr_deriv ?_
  field_simp [ne_of_gt h1, ne_of_gt h2, hden]; ring

lemma inv_le_log_midpoint (a : ℕ) (ha : 1 ≤ a) :
    (1 : ℝ) / (a : ℝ) ≤ Real.log (((a : ℝ) + 1 / 2) / ((a : ℝ) - 1 / 2)) := by
  let g : ℝ → ℝ := fun t => Real.log ((1 + t) / (1 - t)) - 2 * t
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (2 * t ^ 2 / (1 - t ^ 2)) t := by
    intro t ht
    have h1 : 0 < 1 + t := by linarith [ht.1]
    have h2 : 0 < 1 - t := by linarith [ht.2]
    have hden : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    have hlin : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    refine ((hasDerivAt_log_ratio t h1 h2).sub hlin).congr_deriv ?_
    field_simp [hden]; ring
  have hmono : MonotoneOn g (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · refine ContinuousOn.sub ?_ (continuousOn_const.mul continuousOn_id)
      refine ContinuousOn.log ?_ ?_
      · exact (continuousOn_const.add continuousOn_id).div
          (continuousOn_const.sub continuousOn_id) (fun t ht => by linarith [ht.2])
      · intro t ht; exact ne_of_gt (div_pos (by linarith [ht.1]) (by linarith [ht.2]))
    · intro t ht; rw [interior_Ico] at ht
      exact (hderiv t ht).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Ico] at ht
      rw [(hderiv t ht).deriv]
      have hden : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      positivity
  have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  let t : ℝ := 1 / (2 * (a : ℝ))
  have ht0 : t ∈ Set.Ico (0 : ℝ) 1 := ⟨by positivity, by
    rw [div_lt_one (by positivity)]; linarith⟩
  have hge := hmono ⟨le_rfl, zero_lt_one⟩ ht0 ht0.1
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at hge
  have hrat : (1 + t) / (1 - t) = ((a : ℝ) + 1 / 2) / ((a : ℝ) - 1 / 2) := by
    simp only [t]
    have ha0 : (a : ℝ) ≠ 0 := by linarith
    have hden1 : 1 - 1 / (2 * (a : ℝ)) ≠ 0 := by have := ht0.2; linarith
    have hden2 : (a : ℝ) - 1 / 2 ≠ 0 := by linarith
    field_simp [ha0, hden1, hden2]
  have h2t : 2 * t = 1 / (a : ℝ) := by simp only [t]; field_simp [show (a : ℝ) ≠ 0 by linarith]
  simp only [g, hrat, h2t] at hge
  linarith

lemma log_le_trapezoid (a : ℕ) (ha : 1 ≤ a) :
    Real.log (((a : ℝ) + 1) / (a : ℝ)) ≤ (1 / 2 : ℝ) * (1 / (a : ℝ) + 1 / ((a : ℝ) + 1)) := by
  let h : ℝ → ℝ := fun u => 2 * u / (1 - u ^ 2) - Real.log ((1 + u) / (1 - u))
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt h (4 * u ^ 2 / (1 - u ^ 2) ^ 2) u := by
    intro u hu
    have h1 : 0 < 1 + u := by linarith [hu.1]
    have h2 : 0 < 1 - u := by linarith [hu.2]
    have hden : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
    have hnum : HasDerivAt (fun x : ℝ => 2 * x) 2 u := by
      simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
    have hden' : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * u)) u := by
      simpa using (hasDerivAt_pow 2 u).const_sub (1 : ℝ)
    have hd_rat := hnum.div hden' hden
    refine (hd_rat.sub (hasDerivAt_log_ratio u h1 h2)).congr_deriv ?_
    field_simp [hden]; ring
  have hmono : MonotoneOn h (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · refine ContinuousOn.sub ?_ ?_
      · exact (continuousOn_const.mul continuousOn_id).div
          (continuousOn_const.sub (continuousOn_id.pow 2))
          (fun u hu => by nlinarith [hu.1, hu.2])
      · refine ContinuousOn.log ?_ ?_
        · exact (continuousOn_const.add continuousOn_id).div
            (continuousOn_const.sub continuousOn_id) (fun u hu => by linarith [hu.2])
        · intro u hu; exact ne_of_gt (div_pos (by linarith [hu.1]) (by linarith [hu.2]))
    · intro u hu; rw [interior_Ico] at hu
      exact (hderiv u hu).differentiableAt.differentiableWithinAt
    · intro u hu; rw [interior_Ico] at hu
      rw [(hderiv u hu).deriv]
      have hden : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
      have hpos : 0 < (1 - u ^ 2) ^ 2 := sq_pos_of_ne_zero hden
      positivity
  have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  let u : ℝ := 1 / (2 * (a : ℝ) + 1)
  have hu0 : u ∈ Set.Ico (0 : ℝ) 1 := ⟨by positivity, by
    rw [div_lt_one (by linarith)]; linarith⟩
  have hge := hmono ⟨le_rfl, zero_lt_one⟩ hu0 hu0.1
  have hh0 : h 0 = 0 := by simp [h]
  rw [hh0] at hge
  have hrat : (1 + u) / (1 - u) = ((a : ℝ) + 1) / (a : ℝ) := by
    simp only [u]
    have h1 : 2 * (a : ℝ) + 1 ≠ 0 := by linarith
    have h2 : (a : ℝ) ≠ 0 := by linarith
    have h3 : 1 - 1 / (2 * (a : ℝ) + 1) ≠ 0 := by have := hu0.2; linarith
    field_simp [h1, h2, h3]; ring
  have hterm : 2 * u / (1 - u ^ 2) = (1 / 2 : ℝ) * (1 / (a : ℝ) + 1 / ((a : ℝ) + 1)) := by
    simp only [u]
    have h1 : 2 * (a : ℝ) + 1 ≠ 0 := by linarith
    have h2 : (a : ℝ) ≠ 0 := by linarith
    have h3 : (a : ℝ) + 1 ≠ 0 := by linarith
    have h4 : (2 * (a : ℝ) + 1) ^ 2 - 1 ≠ 0 := by nlinarith
    rw [div_pow, one_pow]
    field_simp [h1, h2, h3, h4]; ring
  simp only [h, hrat, hterm] at hge
  linarith

lemma sum_inv_Icc_le_midpoint (r s : ℕ) (hr : 1 ≤ r) (hrs : r ≤ s) :
    ∑ a ∈ Icc (r + 1) s, (1 : ℝ) / (a : ℝ) ≤ Real.log (((s : ℝ) + 1 / 2) / ((r : ℝ) + 1 / 2)) := by
  induction s with
  | zero => omega
  | succ k ih =>
    by_cases hkr : k < r
    · have hk : k + 1 = r := by omega
      subst hk
      simp
    · have hrk : r ≤ k := by omega
      have hsplit : Icc (r + 1) (k + 1) = insert (k + 1) (Icc (r + 1) k) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have h1 := inv_le_log_midpoint (k + 1) (by omega)
      have h2 := ih hrk
      have hlog : Real.log ((((k + 1 : ℕ) : ℝ) + 1 / 2) / (((k + 1 : ℕ) : ℝ) - 1 / 2)) +
          Real.log (((k : ℝ) + 1 / 2) / ((r : ℝ) + 1 / 2)) =
          Real.log ((((k + 1 : ℕ) : ℝ) + 1 / 2) / ((r : ℝ) + 1 / 2)) := by
        have ha : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 / 2 := by positivity
        have hb : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) - 1 / 2 := by push_cast; linarith
        have hc : (0 : ℝ) < (k : ℝ) + 1 / 2 := by positivity
        have hd : (0 : ℝ) < (r : ℝ) + 1 / 2 := by positivity
        rw [← Real.log_mul (ne_of_gt (div_pos ha hb)) (ne_of_gt (div_pos hc hd))]
        congr 1
        have hcancel : ((k + 1 : ℕ) : ℝ) - 1 / 2 = (k : ℝ) + 1 / 2 := by push_cast; ring
        rw [hcancel]
        field_simp [ne_of_gt hc, ne_of_gt hd]
      linarith

lemma sum_inv_Icc_ge_trapezoid (r s : ℕ) (hrs : r + 1 ≤ s) :
    Real.log ((s : ℝ) / ((r : ℝ) + 1)) + (1 / 2 : ℝ) / ((r : ℝ) + 1) + (1 / 2 : ℝ) / (s : ℝ) ≤
    ∑ a ∈ Icc (r + 1) s, (1 : ℝ) / (a : ℝ) := by
  induction s with
  | zero => omega
  | succ k ih =>
    by_cases hkr : k < r + 1
    · have hk : k + 1 = r + 1 := by omega
      have hkR : ((k + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := by exact_mod_cast hk
      have hsing : Icc (r + 1) (k + 1) = {r + 1} := by
        ext x; simp only [mem_Icc, mem_singleton]; omega
      rw [hsing, Finset.sum_singleton, hkR, div_self (by positivity), Real.log_one]
      push_cast
      ring_nf
      exact le_rfl
    · have hrk : r + 1 ≤ k := by omega
      have hsplit : Icc (r + 1) (k + 1) = insert (k + 1) (Icc (r + 1) k) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have h1 := log_le_trapezoid k (by omega)
      have h2 := ih hrk
      have hlog : Real.log ((((k + 1 : ℕ) : ℝ)) / ((r : ℝ) + 1)) =
          Real.log ((k : ℝ) / ((r : ℝ) + 1)) + Real.log (((k : ℝ) + 1) / (k : ℝ)) := by
        have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
        have hr0 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
        have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        rw [← Real.log_mul (ne_of_gt (div_pos hk0 hr0)) (ne_of_gt (div_pos hk1 hk0))]
        congr 1
        push_cast
        field_simp [ne_of_gt hk0, ne_of_gt hr0]
      have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hlog, hcast]
      have h1' : Real.log (((k : ℝ) + 1) / (k : ℝ)) ≤
          (1 / 2 : ℝ) / (k : ℝ) + (1 / 2 : ℝ) / ((k : ℝ) + 1) := by
        calc Real.log (((k : ℝ) + 1) / (k : ℝ))
            ≤ (1 / 2 : ℝ) * (1 / (k : ℝ) + 1 / ((k : ℝ) + 1)) := h1
          _ = (1 / 2 : ℝ) / (k : ℝ) + (1 / 2 : ℝ) / ((k : ℝ) + 1) := by ring
      have hstep_r : (1 / 2 : ℝ) / ((k : ℝ) + 1) + (1 / 2 : ℝ) / ((k : ℝ) + 1) =
          1 / ((k : ℝ) + 1) := by ring
      linarith

/-! ### Harmonic sum bounds and squarefree harmonic bound -/

noncomputable def Hsum (k : ℕ) : ℝ := ∑ j ∈ Icc 1 k, (1 : ℝ) / (j : ℝ)

lemma Hsum_ge_log_succ (k : ℕ) : Real.log ((k : ℝ) + 1) ≤ Hsum k := by
  induction k with
  | zero => simp [Hsum]
  | succ k ih =>
    have hsplit : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    unfold Hsum at ih ⊢
    rw [hsplit, Finset.sum_insert (by simp)]
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hlog : Real.log (((k + 1 : ℕ) : ℝ) + 1) - Real.log ((k : ℝ) + 1) ≤
        1 / ((k + 1 : ℕ) : ℝ) := by
      rw [← Real.log_div (by positivity) (ne_of_gt hpos)]
      have hle := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1) hpos)
      have hEq : (((k + 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1) - 1 = 1 / ((k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [ne_of_gt hpos]; ring
      linarith
    linarith

lemma Hsum_le_log_add_one (k : ℕ) (hk : 1 ≤ k) : Hsum k ≤ Real.log (k : ℝ) + 1 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; simp [Hsum]
    · have hk1 : 1 ≤ k := by omega
      have hsplit : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      unfold Hsum at ih ⊢
      rw [hsplit, Finset.sum_insert (by simp)]
      have h2 := ih hk1
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have hlog : 1 / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have h := Real.log_le_sub_one_of_pos (div_pos hkpos hk1pos)
        rw [Real.log_div (ne_of_gt hkpos) (ne_of_gt hk1pos)] at h
        have hEq : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
          have hne : (k : ℝ) + 1 ≠ 0 := by positivity
          push_cast; field_simp [hne]; ring
        linarith
      linarith

lemma Hsum_ge_log_of_ge10 (k : ℕ) (hk : 10 ≤ k) :
    Real.log (k : ℝ) + 53 / 100 ≤ Hsum k := by
  have hsplit : Icc 1 k = Icc 1 10 ∪ Icc 11 k := by
    ext x; simp only [mem_Icc, mem_union]; omega
  have hdisj : Disjoint (Icc 1 10) (Icc 11 k) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [mem_Icc] at h1 h2; omega
  unfold Hsum
  rw [hsplit, Finset.sum_union hdisj]
  have h10 : ∑ j ∈ Icc (1 : ℕ) 10, (1 : ℝ) / (j : ℝ) = 7381 / 2520 := by
    have : Icc (1 : ℕ) 10 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by decide
    rw [this]; norm_num
  have htail : Real.log (((k : ℝ) + 1) / 11) ≤ ∑ j ∈ Icc 11 k, (1 : ℝ) / (j : ℝ) := by
    clear hsplit hdisj h10
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm : m < 10
      · have hm9 : m = 9 := by omega
        subst hm9
        simp only [show Icc 11 10 = ∅ by decide, Finset.sum_empty]
        norm_num
      · have hsp : Icc 11 (m + 1) = insert (m + 1) (Icc 11 m) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        rw [hsp, Finset.sum_insert (by simp)]
        have h2 := ih (by omega)
        have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hstep : Real.log ((((m + 1 : ℕ) : ℝ) + 1) / 11) - Real.log (((m : ℝ) + 1) / 11) ≤
            1 / ((m + 1 : ℕ) : ℝ) := by
          rw [← Real.log_div (by positivity) (by positivity)]
          have h1 := Real.log_le_sub_one_of_pos
            (div_pos (by positivity : (0 : ℝ) < (((m + 1 : ℕ) : ℝ) + 1) / 11)
              (by positivity : (0 : ℝ) < ((m : ℝ) + 1) / 11))
          have hEq : ((((m + 1 : ℕ) : ℝ) + 1) / 11) / (((m : ℝ) + 1) / 11) - 1 =
              1 / ((m + 1 : ℕ) : ℝ) := by
            push_cast; field_simp [ne_of_gt hpos]; ring
          linarith
        linarith
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hlog_mono : Real.log ((k : ℝ) / 11) ≤ Real.log (((k : ℝ) + 1) / 11) :=
    Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_div (ne_of_gt hkpos) (by norm_num)] at hlog_mono
  have hlog11 : Real.log (11 : ℝ) ≤ 23985 / 10000 := by
    have hexp : (11 : ℝ) ≤ Real.exp (23985 / 10000 : ℝ) := by
      have h1 : ∀ y : ℝ, 0 ≤ y → 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 ≤ Real.exp y := by
        intro y hy
        have hsum := Real.sum_le_exp_of_nonneg hy 5
        simp [Finset.sum_range_succ, Nat.factorial] at hsum
        linarith
      have h8 := h1 (23985 / 80000 : ℝ) (by norm_num)
      have hpow : (1 + (23985 / 80000 : ℝ) + (23985 / 80000) ^ 2 / 2 +
          (23985 / 80000) ^ 3 / 6 + (23985 / 80000) ^ 4 / 24) ^ 8 ≤ (Real.exp (23985 / 80000 : ℝ)) ^ 8 :=
        pow_le_pow_left₀ (by norm_num) h8 8
      have he8 : (Real.exp (23985 / 80000 : ℝ)) ^ 8 = Real.exp (23985 / 10000 : ℝ) := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      rw [he8] at hpow
      have hnum : (11 : ℝ) ≤ (1 + (23985 / 80000 : ℝ) + (23985 / 80000) ^ 2 / 2 +
          (23985 / 80000) ^ 3 / 6 + (23985 / 80000) ^ 4 / 24) ^ 8 := by norm_num
      linarith
    rw [Real.log_le_iff_le_exp (by norm_num)]
    exact hexp
  linarith

lemma Hsum_le_log_of_ge10 (k : ℕ) (hk : 10 ≤ k) :
    Hsum k ≤ Real.log (k : ℝ) + 63 / 100 := by
  have hsplit : Icc 1 k = Icc 1 10 ∪ Icc 11 k := by
    ext x; simp only [mem_Icc, mem_union]; omega
  have hdisj : Disjoint (Icc 1 10) (Icc 11 k) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [mem_Icc] at h1 h2; omega
  unfold Hsum
  rw [hsplit, Finset.sum_union hdisj]
  have h10 : ∑ j ∈ Icc (1 : ℕ) 10, (1 : ℝ) / (j : ℝ) = 7381 / 2520 := by
    have : Icc (1 : ℕ) 10 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by decide
    rw [this]; norm_num
  have htail : ∑ j ∈ Icc 11 k, (1 : ℝ) / (j : ℝ) ≤ Real.log ((k : ℝ) / 10) := by
    clear hsplit hdisj h10
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm : m < 10
      · have hm9 : m = 9 := by omega
        subst hm9
        simp
      · have hsp : Icc 11 (m + 1) = insert (m + 1) (Icc 11 m) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        rw [hsp, Finset.sum_insert (by simp)]
        have h2 := ih (by omega)
        have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
        have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hstep : 1 / ((m + 1 : ℕ) : ℝ) ≤
            Real.log (((m + 1 : ℕ) : ℝ) / 10) - Real.log ((m : ℝ) / 10) := by
          have h1 := Real.log_le_sub_one_of_pos (div_pos (div_pos hmpos (by norm_num : (0 : ℝ) < 10))
            (div_pos hm1pos (by norm_num : (0 : ℝ) < 10)))
          rw [Real.log_div (ne_of_gt (div_pos hmpos (by norm_num)))
            (ne_of_gt (div_pos hm1pos (by norm_num)))] at h1
          have hEq : ((m : ℝ) / 10) / (((m + 1 : ℕ) : ℝ) / 10) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
            have hne : (m : ℝ) + 1 ≠ 0 := by positivity
            push_cast; field_simp [hne]; ring
          linarith
        linarith
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  rw [Real.log_div (ne_of_gt hkpos) (by norm_num)] at htail
  have hlog10 : (2300 / 1000 : ℝ) ≤ Real.log (10 : ℝ) := by
    have h2 : (693147 / 1000000 : ℝ) < Real.log (2 : ℝ) := by
      have h := Real.log_two_gt_d9
      have hnum : (693147 / 1000000 : ℝ) < 0.6931471803 := by norm_num
      linarith
    have hpow : Real.log ((10 : ℝ) ^ 3) = 3 * Real.log (10 : ℝ) := by
      rw [Real.log_pow]; norm_num
    have hpow2 : Real.log ((2 : ℝ) ^ 10) = 10 * Real.log (2 : ℝ) := by
      rw [Real.log_pow]; norm_num
    have hratio : Real.log ((2 : ℝ) ^ 10) - Real.log ((10 : ℝ) ^ 3) ≤ 24 / 1000 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ) ^ 10 / (10 : ℝ) ^ 3)
      have hnum : (2 : ℝ) ^ 10 / (10 : ℝ) ^ 3 - 1 = 24 / 1000 := by norm_num
      linarith
    rw [hpow, hpow2] at hratio
    linarith
  linarith

/-! ### Part 2b: Explicit log constants, squarefree harmonic, totient, term bounds, and H3 for n >= 9000 -/

lemma exp_ge_sum6 (y : ℝ) (hy : 0 ≤ y) :
    1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120 ≤ Real.exp y := by
  have h := Real.sum_le_exp_of_nonneg hy 6
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma exp_le_sum6_err (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    Real.exp y ≤ 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120 +
      y ^ 6 * (7 / 4320) := by
  have h := Real.exp_bound (x := y) (n := 6) (by rwa [abs_of_nonneg hy0]) (by norm_num)
  have h1 := (abs_sub_le_iff.mp h).1
  simp [Finset.sum_range_succ, Nat.factorial, abs_of_nonneg hy0] at h1
  linarith

lemma log_two_lt_694 : Real.log (2 : ℝ) < 694 / 1000 := by
  have h := Real.log_two_lt_d9
  have hnum : (0.6931471808 : ℝ) < 694 / 1000 := by norm_num
  linarith

lemma log_three_le : Real.log (3 : ℝ) ≤ 1099 / 1000 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h4 := exp_ge_sum6 (1099 / 4000 : ℝ) (by norm_num)
  have hpow := pow_le_pow_left₀ (by norm_num) h4 4
  have he4 : (Real.exp (1099 / 4000 : ℝ)) ^ 4 = Real.exp (1099 / 1000 : ℝ) := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [he4] at hpow
  have hnum : (3 : ℝ) ≤ (1 + (1099 / 4000 : ℝ) + (1099 / 4000) ^ 2 / 2 +
      (1099 / 4000) ^ 3 / 6 + (1099 / 4000) ^ 4 / 24 + (1099 / 4000) ^ 5 / 120) ^ 4 := by norm_num
  linarith

lemma log_five_le : Real.log (5 : ℝ) ≤ 1610 / 1000 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h4 := exp_ge_sum6 (1610 / 4000 : ℝ) (by norm_num)
  have hpow := pow_le_pow_left₀ (by norm_num) h4 4
  have he4 : (Real.exp (1610 / 4000 : ℝ)) ^ 4 = Real.exp (1610 / 1000 : ℝ) := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [he4] at hpow
  have hnum : (5 : ℝ) ≤ (1 + (1610 / 4000 : ℝ) + (1610 / 4000) ^ 2 / 2 +
      (1610 / 4000) ^ 3 / 6 + (1610 / 4000) ^ 4 / 24 + (1610 / 4000) ^ 5 / 120) ^ 4 := by norm_num
  linarith

lemma log_9000_le : Real.log (9000 : ℝ) ≤ 911 / 100 := by
  have hfac : (9000 : ℝ) = (2 : ℝ) ^ 3 * (3 : ℝ) ^ 2 * (5 : ℝ) ^ 3 := by norm_num
  rw [hfac, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow, Real.log_pow, Real.log_pow]
  have h2 := log_two_lt_694
  have h3 := log_three_le
  have h5 := log_five_le
  push_cast
  linarith

lemma log_1000_div_303_le : Real.log ((1000 : ℝ) / 303) ≤ 1195 / 1000 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h4 := exp_ge_sum6 (1195 / 4000 : ℝ) (by norm_num)
  have hpow := pow_le_pow_left₀ (by norm_num) h4 4
  have he4 : (Real.exp (1195 / 4000 : ℝ)) ^ 4 = Real.exp (1195 / 1000 : ℝ) := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [he4] at hpow
  have hnum : ((1000 : ℝ) / 303) ≤ (1 + (1195 / 4000 : ℝ) + (1195 / 4000) ^ 2 / 2 +
      (1195 / 4000) ^ 3 / 6 + (1195 / 4000) ^ 4 / 24 + (1195 / 4000) ^ 5 / 120) ^ 4 := by norm_num
  linarith

lemma log_125_div_38_le : Real.log ((125 : ℝ) / 38) ≤ 119074 / 100000 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h4 := exp_ge_sum6 (119074 / 400000 : ℝ) (by norm_num)
  have hpow := pow_le_pow_left₀ (by norm_num) h4 4
  have he4 : (Real.exp (119074 / 400000 : ℝ)) ^ 4 = Real.exp (119074 / 100000 : ℝ) := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [he4] at hpow
  have hnum : ((125 : ℝ) / 38) ≤ (1 + (119074 / 400000 : ℝ) + (119074 / 400000) ^ 2 / 2 +
      (119074 / 400000) ^ 3 / 6 + (119074 / 400000) ^ 4 / 24 +
      (119074 / 400000) ^ 5 / 120) ^ 4 := by norm_num
  linarith

lemma log_125_div_38_ge : (119072 / 100000 : ℝ) ≤ Real.log ((125 : ℝ) / 38) := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h4 := exp_le_sum6_err (119072 / 400000 : ℝ) (by norm_num) (by norm_num)
  have hpow := pow_le_pow_left₀ (Real.exp_nonneg _) h4 4
  have he4 : (Real.exp (119072 / 400000 : ℝ)) ^ 4 = Real.exp (119072 / 100000 : ℝ) := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [he4] at hpow
  have hnum : (1 + (119072 / 400000 : ℝ) + (119072 / 400000) ^ 2 / 2 +
      (119072 / 400000) ^ 3 / 6 + (119072 / 400000) ^ 4 / 24 +
      (119072 / 400000) ^ 5 / 120 + (119072 / 400000) ^ 6 * (7 / 4320)) ^ 4 ≤
      (125 : ℝ) / 38 := by norm_num
  linarith

lemma sum_inv_dvd (n d : ℕ) (hd : 1 ≤ d) :
    ∑ g ∈ Icc 1 n, (if d ∣ g then (1 : ℝ) / (g : ℝ) else 0) = (1 / (d : ℝ)) * Hsum (n / d) := by
  rw [← Finset.sum_filter, Hsum, Finset.mul_sum]
  refine Finset.sum_bij (fun g _ => g / d) ?_ ?_ ?_ ?_
  · intro g hg
    simp only [mem_filter, mem_Icc] at hg ⊢
    exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hg.2) (by omega), Nat.div_le_div_right hg.1.2⟩
  · intro g1 hg1 g2 hg2 hEq
    simp only [mem_filter] at hg1 hg2
    rw [← Nat.mul_div_cancel' hg1.2, ← Nat.mul_div_cancel' hg2.2, hEq]
  · intro q hq
    simp only [mem_Icc] at hq
    refine ⟨d * q, ?_, Nat.mul_div_cancel_left q (by omega)⟩
    simp only [mem_filter, mem_Icc]
    exact ⟨⟨Nat.mul_pos (by omega) (by omega),
      (Nat.mul_le_mul_left d hq.2).trans (Nat.mul_div_le n d)⟩, dvd_mul_right d q⟩
  · intro g hg
    simp only [mem_filter] at hg
    have hmul : (g : ℝ) = (d : ℝ) * ((g / d : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' hg.2).symm
    rw [hmul, one_div_mul_one_div]

lemma sqfree_harmonic_bound (n : ℕ) (hn : 9000 ≤ n) :
    ∑ g ∈ Icc 1 n, (|(ArithmeticFunction.moebius g : ℤ)| : ℝ) / (g : ℝ) ≤
    (16 / 25 : ℝ) * Real.log (n : ℝ) + 101 / 100 := by
  have hpoint : ∀ g ∈ Icc 1 n, (|(ArithmeticFunction.moebius g : ℤ)| : ℝ) / (g : ℝ) ≤
      (1 : ℝ) / (g : ℝ)
      - (if 4 ∣ g then (1 : ℝ) / (g : ℝ) else 0)
      - (if 9 ∣ g then (1 : ℝ) / (g : ℝ) else 0)
      - (if 25 ∣ g then (1 : ℝ) / (g : ℝ) else 0)
      + (if 36 ∣ g then (1 : ℝ) / (g : ℝ) else 0)
      + (if 100 ∣ g then (1 : ℝ) / (g : ℝ) else 0)
      + (if 225 ∣ g then (1 : ℝ) / (g : ℝ) else 0)
      - (if 900 ∣ g then (1 : ℝ) / (g : ℝ) else 0) := by
    intro g hg
    have hgpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (mem_Icc.mp hg).1
    have h36 : 36 ∣ g ↔ 4 ∣ g ∧ 9 ∣ g := by
      constructor
      · intro h; exact ⟨dvd_trans (by decide) h, dvd_trans (by decide) h⟩
      · rintro ⟨h4, h9⟩; exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h4 h9
    have h100 : 100 ∣ g ↔ 4 ∣ g ∧ 25 ∣ g := by
      constructor
      · intro h; exact ⟨dvd_trans (by decide) h, dvd_trans (by decide) h⟩
      · rintro ⟨h4, h25⟩; exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h4 h25
    have h225 : 225 ∣ g ↔ 9 ∣ g ∧ 25 ∣ g := by
      constructor
      · intro h; exact ⟨dvd_trans (by decide) h, dvd_trans (by decide) h⟩
      · rintro ⟨h9, h25⟩; exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h9 h25
    have h900 : 900 ∣ g ↔ 36 ∣ g ∧ 25 ∣ g := by
      constructor
      · intro h; exact ⟨dvd_trans (by decide) h, dvd_trans (by decide) h⟩
      · rintro ⟨h36', h25⟩; exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h36' h25
    by_cases h4 : 4 ∣ g
    · have hz : ArithmeticFunction.moebius g = 0 := moebius_eq_zero_of_sq_dvd g 2 le_rfl (by simpa using h4)
      by_cases h9 : 9 ∣ g <;> by_cases h25 : 25 ∣ g <;>
        simp [hz, h4, h9, h25, h36, h100, h225, h900]
    · by_cases h9 : 9 ∣ g
      · have hz : ArithmeticFunction.moebius g = 0 := moebius_eq_zero_of_sq_dvd g 3 (by decide) (by simpa using h9)
        by_cases h25 : 25 ∣ g <;> simp [hz, h4, h9, h25, h36, h100, h225, h900]
      · by_cases h25 : 25 ∣ g
        · have hz : ArithmeticFunction.moebius g = 0 := moebius_eq_zero_of_sq_dvd g 5 (by decide) (by simpa using h25)
          simp [hz, h4, h9, h25, h36, h100, h225, h900]
        · simp only [h4, h9, h25, h36, h100, h225, h900, and_false, false_and, ↓reduceIte, sub_zero, add_zero]
          have hm : (|(ArithmeticFunction.moebius g : ℤ)| : ℝ) ≤ 1 := by
            exact_mod_cast moebius_abs_le_one g
          exact div_le_div_of_nonneg_right hm (le_of_lt hgpos)
  have hsum_le := Finset.sum_le_sum hpoint
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum_le
  rw [show (∑ g ∈ Icc 1 n, (1 : ℝ) / (g : ℝ)) = Hsum n from rfl,
    sum_inv_dvd n 4 (by omega), sum_inv_dvd n 9 (by omega), sum_inv_dvd n 25 (by omega),
    sum_inv_dvd n 36 (by omega), sum_inv_dvd n 100 (by omega), sum_inv_dvd n 225 (by omega),
    sum_inv_dvd n 900 (by omega)] at hsum_le
  have hpos_b (d : ℕ) (hd : 1 ≤ d) (hnd : 10 ≤ n / d) :
      Hsum (n / d) ≤ Real.log (n : ℝ) - Real.log (d : ℝ) + 63 / 100 := by
    have h1 := Hsum_le_log_of_ge10 (n / d) hnd
    have hqpos : (0 : ℝ) < ((n / d : ℕ) : ℝ) := by exact_mod_cast (show 0 < n / d by omega)
    have hle : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self n d
    have hlog := Real.log_le_log hqpos hle
    rw [Real.log_div (by positivity) (by positivity)] at hlog
    linarith
  have hneg_b (d : ℕ) (hd : 1 ≤ d) (hnd : 10 ≤ n / d) (eps : ℝ) (heps0 : 0 < eps)
      (heps : (1 : ℝ) / ((n / d : ℕ) : ℝ) ≤ eps) :
      Real.log (n : ℝ) - Real.log (d : ℝ) - eps + 53 / 100 ≤ Hsum (n / d) := by
    have h1 := Hsum_ge_log_of_ge10 (n / d) hnd
    have hqpos : (0 : ℝ) < ((n / d : ℕ) : ℝ) := by exact_mod_cast (show 0 < n / d by omega)
    have hlt : (n : ℝ) / (d : ℝ) ≤ ((n / d : ℕ) : ℝ) + 1 := by
      have hnat : n < (n / d + 1) * d := by
        have := Nat.lt_div_mul_add (a := n) (b := d) (by omega)
        linarith [show (n / d + 1) * d = n / d * d + d by ring]
      have hR : (n : ℝ) < (((n / d : ℕ) : ℝ) + 1) * (d : ℝ) := by exact_mod_cast hnat
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hdiv : Real.log ((n : ℝ) / (d : ℝ)) - Real.log ((n / d : ℕ) : ℝ) ≤ eps := by
      rw [← Real.log_div (by positivity) (ne_of_gt hqpos)]
      have hlog := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (n : ℝ) / (d : ℝ)) hqpos)
      have hsub : ((n : ℝ) / (d : ℝ)) / ((n / d : ℕ) : ℝ) - 1 ≤ 1 / ((n / d : ℕ) : ℝ) := by
        rw [div_sub_one (ne_of_gt hqpos)]
        exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hqpos)
      linarith
    rw [Real.log_div (by positivity) (by positivity)] at hdiv
    linarith
  have hH1 := Hsum_le_log_of_ge10 n (by omega)
  have hH36 := hpos_b 36 (by omega) (by omega)
  have hH100 := hpos_b 100 (by omega) (by omega)
  have hH225 := hpos_b 225 (by omega) (by omega)
  have hH4 := hneg_b 4 (by omega) (by omega) (1 / 2000) (by norm_num) (by
    rw [one_div_le_one_div (by exact_mod_cast (show 0 < n / 4 by omega)) (by norm_num)]
    exact_mod_cast (show 2000 ≤ n / 4 by omega))
  have hH9 := hneg_b 9 (by omega) (by omega) (1 / 900) (by norm_num) (by
    rw [one_div_le_one_div (by exact_mod_cast (show 0 < n / 9 by omega)) (by norm_num)]
    exact_mod_cast (show 900 ≤ n / 9 by omega))
  have hH25 := hneg_b 25 (by omega) (by omega) (1 / 350) (by norm_num) (by
    rw [one_div_le_one_div (by exact_mod_cast (show 0 < n / 25 by omega)) (by norm_num)]
    exact_mod_cast (show 350 ≤ n / 25 by omega))
  have hH900 := hneg_b 900 (by omega) (by omega) (1 / 10) (by norm_num) (by
    rw [one_div_le_one_div (by exact_mod_cast (show 0 < n / 900 by omega)) (by norm_num)]
    exact_mod_cast (show 10 ≤ n / 900 by omega))
  have hl4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hl9 : Real.log (9 : ℝ) = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hl25 : Real.log (25 : ℝ) = 2 * Real.log 5 := by
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hl36 : Real.log (36 : ℝ) = 2 * Real.log 2 + 2 * Real.log 3 := by
    rw [show (36 : ℝ) = 4 * 9 by norm_num, Real.log_mul (by norm_num) (by norm_num), hl4, hl9]
  have hl100 : Real.log (100 : ℝ) = 2 * Real.log 2 + 2 * Real.log 5 := by
    rw [show (100 : ℝ) = 4 * 25 by norm_num, Real.log_mul (by norm_num) (by norm_num), hl4, hl25]
  have hl225 : Real.log (225 : ℝ) = 2 * Real.log 3 + 2 * Real.log 5 := by
    rw [show (225 : ℝ) = 9 * 25 by norm_num, Real.log_mul (by norm_num) (by norm_num), hl9, hl25]
  have hl900 : Real.log (900 : ℝ) = 2 * Real.log 2 + 2 * Real.log 3 + 2 * Real.log 5 := by
    rw [show (900 : ℝ) = 36 * 25 by norm_num, Real.log_mul (by norm_num) (by norm_num), hl36, hl25]
  have h2 := log_two_lt_694
  have h3 := log_three_le
  have h5 := log_five_le
  norm_num at hH4 hH9 hH25 hH36 hH100 hH225 hH900
  linarith

lemma tot_bounds (n : ℕ) (hn : 9000 ≤ n) :
    |(tot n : ℝ) - (3 / Real.pi ^ 2) * (n : ℝ) ^ 2| ≤
    (n : ℝ) * ((8 / 25 : ℝ) * Real.log (n : ℝ) + 135 / 100) := by
  have hcomb : 2 * (tot n : ℝ) - 1 =
      ∑ g ∈ Icc 1 n, ((ArithmeticFunction.moebius g : ℤ) : ℝ) * ((n / g : ℕ) : ℝ) ^ 2 := by
    have h0 := congrArg (Int.cast (R := ℝ)) (two_tot_sub_one_eq_mobius n (by omega))
    rw [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_one, Int.cast_sum] at h0
    refine h0.trans (Finset.sum_congr rfl fun g _ => ?_)
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  have hdecomp : (2 * (tot n : ℝ) - (6 / Real.pi ^ 2) * (n : ℝ) ^ 2) =
      1 + (n : ℝ) ^ 2 * ((∑ g ∈ Icc 1 n, ((ArithmeticFunction.moebius g : ℤ) : ℝ) / (g : ℝ) ^ 2) -
          6 / Real.pi ^ 2)
      - (n : ℝ) * (∑ g ∈ Icc 1 n, ((ArithmeticFunction.moebius g : ℤ) : ℝ) / (g : ℝ))
      + ∑ g ∈ Icc 1 n, ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
          (((n / g : ℕ) : ℝ) ^ 2 - ((n : ℝ) / (g : ℝ)) ^ 2 + (n : ℝ) / (g : ℝ)) := by
    have hrhs : (n : ℝ) ^ 2 * (∑ g ∈ Icc 1 n, ((ArithmeticFunction.moebius g : ℤ) : ℝ) / (g : ℝ) ^ 2)
        - (n : ℝ) * (∑ g ∈ Icc 1 n, ((ArithmeticFunction.moebius g : ℤ) : ℝ) / (g : ℝ))
        + ∑ g ∈ Icc 1 n, ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
            (((n / g : ℕ) : ℝ) ^ 2 - ((n : ℝ) / (g : ℝ)) ^ 2 + (n : ℝ) / (g : ℝ))
        = ∑ g ∈ Icc 1 n, ((ArithmeticFunction.moebius g : ℤ) : ℝ) * ((n / g : ℕ) : ℝ) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => by ring
    linarith
  have h1 := moebius_sq_tail n (by omega)
  have h2 := landau_moebius_bound n (by omega)
  have h3 := sqfree_harmonic_bound n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hterm3 : |∑ g ∈ Icc 1 n, ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
      (((n / g : ℕ) : ℝ) ^ 2 - ((n : ℝ) / (g : ℝ)) ^ 2 + (n : ℝ) / (g : ℝ))| ≤
      (n : ℝ) * (∑ g ∈ Icc 1 n, (|(ArithmeticFunction.moebius g : ℤ)| : ℝ) / (g : ℝ)) := by
    calc |∑ g ∈ Icc 1 n, ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
          (((n / g : ℕ) : ℝ) ^ 2 - ((n : ℝ) / (g : ℝ)) ^ 2 + (n : ℝ) / (g : ℝ))|
        ≤ ∑ g ∈ Icc 1 n, |((ArithmeticFunction.moebius g : ℤ) : ℝ) *
            (((n / g : ℕ) : ℝ) ^ 2 - ((n : ℝ) / (g : ℝ)) ^ 2 + (n : ℝ) / (g : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ g ∈ Icc 1 n, (n : ℝ) * ((|(ArithmeticFunction.moebius g : ℤ)| : ℝ) / (g : ℝ)) := by
          refine Finset.sum_le_sum fun g hg => ?_
          have hg1 : 1 ≤ g ∧ g ≤ n := mem_Icc.mp hg
          have hgpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1.1
          let u : ℝ := (n : ℝ) / (g : ℝ)
          let f : ℝ := u - ((n / g : ℕ) : ℝ)
          have hu1 : (1 : ℝ) ≤ u := by
            rw [one_le_div hgpos]; exact_mod_cast hg1.2
          have hf0 : 0 ≤ f := by
            simp only [f, u, sub_nonneg, le_div_iff₀ hgpos]
            exact_mod_cast Nat.div_mul_le_self n g
          have hf1 : f ≤ 1 := by
            have hlt : n < (n / g + 1) * g := by
              have := Nat.lt_div_mul_add (a := n) (b := g) (by omega)
              linarith [show (n / g + 1) * g = n / g * g + g by ring]
            have hR : (n : ℝ) < (((n / g : ℕ) : ℝ) + 1) * (g : ℝ) := by exact_mod_cast hlt
            simp only [f, u, sub_le_iff_le_add', div_le_iff₀ hgpos]
            linarith
          have hval : ((n / g : ℕ) : ℝ) ^ 2 - ((n : ℝ) / (g : ℝ)) ^ 2 + (n : ℝ) / (g : ℝ) =
              u * (1 - 2 * f) + f ^ 2 := by
            have hq : ((n / g : ℕ) : ℝ) = u - f := by simp only [f]; ring
            rw [hq]; change (u - f) ^ 2 - u ^ 2 + u = u * (1 - 2 * f) + f ^ 2; ring
          have habs_u : |u * (1 - 2 * f) + f ^ 2| ≤ u := by
            rw [abs_le]; constructor <;> nlinarith
          rw [abs_mul, hval]
          have hmul_le := mul_le_mul_of_nonneg_left habs_u
            (abs_nonneg ((ArithmeticFunction.moebius g : ℤ) : ℝ))
          calc |((ArithmeticFunction.moebius g : ℤ) : ℝ)| * |u * (1 - 2 * f) + f ^ 2|
              ≤ |((ArithmeticFunction.moebius g : ℤ) : ℝ)| * u := hmul_le
            _ = (n : ℝ) * ((|(ArithmeticFunction.moebius g : ℤ)| : ℝ) / (g : ℝ)) := by
                simp only [u, Int.cast_abs]; ring
      _ = (n : ℝ) * (∑ g ∈ Icc 1 n, (|(ArithmeticFunction.moebius g : ℤ)| : ℝ) / (g : ℝ)) := by
          rw [Finset.mul_sum]
  have habs1 : |(n : ℝ) ^ 2 * ((∑ g ∈ Icc 1 n, ((ArithmeticFunction.moebius g : ℤ) : ℝ) / (g : ℝ) ^ 2) -
      6 / Real.pi ^ 2)| ≤ (n : ℝ) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg (n : ℝ))
    have hcancel : (n : ℝ) ^ 2 * (1 / (n : ℝ)) = (n : ℝ) := by field_simp [ne_of_gt hn_pos]
    linarith
  have habs2 : |(n : ℝ) * (∑ g ∈ Icc 1 n, ((ArithmeticFunction.moebius g : ℤ) : ℝ) / (g : ℝ))| ≤
      (2 / 3 : ℝ) * (n : ℝ) + 3 := by
    rw [abs_mul, abs_of_pos hn_pos]
    have hmul := mul_le_mul_of_nonneg_left h2 (le_of_lt hn_pos)
    have hcancel : (n : ℝ) * (2 / 3 + 3 / (n : ℝ)) = (2 / 3 : ℝ) * (n : ℝ) + 3 := by
      field_simp [ne_of_gt hn_pos]
    linarith
  have htri : |2 * (tot n : ℝ) - (6 / Real.pi ^ 2) * (n : ℝ) ^ 2| ≤
      1 + (n : ℝ) + ((2 / 3 : ℝ) * (n : ℝ) + 3) +
      (n : ℝ) * ((16 / 25 : ℝ) * Real.log (n : ℝ) + 101 / 100) := by
    rw [hdecomp]
    have ht1 := abs_add_le
      (1 + (n : ℝ) ^ 2 * ((∑ g ∈ Icc 1 n, ((ArithmeticFunction.moebius g : ℤ) : ℝ) / (g : ℝ) ^ 2) -
          6 / Real.pi ^ 2)
        - (n : ℝ) * (∑ g ∈ Icc 1 n, ((ArithmeticFunction.moebius g : ℤ) : ℝ) / (g : ℝ)))
      (∑ g ∈ Icc 1 n, ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
          (((n / g : ℕ) : ℝ) ^ 2 - ((n : ℝ) / (g : ℝ)) ^ 2 + (n : ℝ) / (g : ℝ)))
    have ht2 := abs_sub
      (1 + (n : ℝ) ^ 2 * ((∑ g ∈ Icc 1 n, ((ArithmeticFunction.moebius g : ℤ) : ℝ) / (g : ℝ) ^ 2) -
          6 / Real.pi ^ 2))
      ((n : ℝ) * (∑ g ∈ Icc 1 n, ((ArithmeticFunction.moebius g : ℤ) : ℝ) / (g : ℝ)))
    have ht3 := abs_add_le (1 : ℝ)
      ((n : ℝ) ^ 2 * ((∑ g ∈ Icc 1 n, ((ArithmeticFunction.moebius g : ℤ) : ℝ) / (g : ℝ) ^ 2) -
          6 / Real.pi ^ 2))
    rw [abs_one] at ht3
    have hmul3 := mul_le_mul_of_nonneg_left h3 (le_of_lt hn_pos)
    linarith
  have hnR : (9000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2abs : |2 * ((tot n : ℝ) - (3 / Real.pi ^ 2) * (n : ℝ) ^ 2)| =
      2 * |(tot n : ℝ) - (3 / Real.pi ^ 2) * (n : ℝ) ^ 2| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hEq : 2 * ((tot n : ℝ) - (3 / Real.pi ^ 2) * (n : ℝ) ^ 2) =
      2 * (tot n : ℝ) - (6 / Real.pi ^ 2) * (n : ℝ) ^ 2 := by ring
  rw [hEq] at h2abs
  linarith

lemma log_le_linear_9000 (n : ℕ) (hn : 9000 ≤ n) :
    Real.log (n : ℝ) ≤ 811 / 100 + (n : ℝ) / 9000 := by
  have hnR : (9000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n : ℝ) / 9000)
  rw [Real.log_div (by positivity) (by norm_num)] at h
  have h9 := log_9000_le
  linarith

lemma c_in_interval_ge9000 (n : ℕ) (hn : 9000 ≤ n) :
    303 / 1000 ≤ (tot n : ℝ) / (n : ℝ) ^ 2 ∧ (tot n : ℝ) / (n : ℝ) ^ 2 ≤ 305 / 1000 ∧
    n ^ 2 < 4 * tot n := by
  have hnR : (9000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have htot := tot_bounds n hn
  have hlog := log_le_linear_9000 n hn
  have hpi1 : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi2 : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hpi1' : (3141592 / 1000000 : ℝ) < Real.pi := by
    have : (3141592 / 1000000 : ℝ) = 3.141592 := by norm_num
    linarith
  have hpi2' : Real.pi < (3141593 / 1000000 : ℝ) := by
    have : (3141593 / 1000000 : ℝ) = 3.141593 := by norm_num
    linarith
  have hc0_lo : (30396 / 100000 : ℝ) ≤ 3 / Real.pi ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos Real.pi_pos)]
    nlinarith
  have hc0_hi : 3 / Real.pi ^ 2 ≤ (30397 / 100000 : ℝ) := by
    rw [div_le_iff₀ (sq_pos_of_pos Real.pi_pos)]
    nlinarith
  have herr : (n : ℝ) * ((8 / 25 : ℝ) * Real.log (n : ℝ) + 135 / 100) ≤
      (5 / 10000 : ℝ) * (n : ℝ) ^ 2 := by
    nlinarith
  rw [abs_le] at htot
  have hlo : (303 / 1000 : ℝ) * (n : ℝ) ^ 2 ≤ (tot n : ℝ) := by nlinarith
  have hhi : (tot n : ℝ) ≤ (305 / 1000 : ℝ) * (n : ℝ) ^ 2 := by nlinarith
  refine ⟨(le_div_iff₀ (sq_pos_of_pos hn_pos)).mpr hlo,
    (div_le_iff₀ (sq_pos_of_pos hn_pos)).mpr hhi, ?_⟩
  have h4R : ((n : ℝ) ^ 2) < 4 * (tot n : ℝ) := by nlinarith
  exact_mod_cast h4R

noncomputable def Kc (c : ℝ) : ℝ := 1 - 3 * c * (1 + Real.log (1 / c))

lemma Kc_linear_bounds (c : ℝ) (hc1 : 303 / 1000 ≤ c) (hc2 : c ≤ 305 / 1000) :
    (88 / 1000 : ℝ) - (357222 / 100000 : ℝ) * c ≤ Kc c ∧
    Kc c ≤ (8801 / 100000 : ℝ) - (357216 / 100000 : ℝ) * c ∧
    -(1002 / 1000 : ℝ) ≤ Kc c ∧ Kc c ≤ -(994 / 1000 : ℝ) := by
  have hcpos : 0 < c := by linarith
  have hsplit : Real.log (1 / c) = Real.log ((125 : ℝ) / 38) - Real.log (c / (304 / 1000)) := by
    rw [← Real.log_div (by norm_num) (by positivity)]
    congr 1; field_simp [ne_of_gt hcpos]; norm_num
  have hKc : Kc c = 1 - 3 * c * (1 + Real.log ((125 : ℝ) / 38)) + 3 * c * Real.log (c / (304 / 1000)) := by
    unfold Kc; rw [hsplit]; ring
  have hlo_log : c - 304 / 1000 ≤ c * Real.log (c / (304 / 1000)) := by
    have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (304 / 1000 : ℝ) / c)
    have hneg : Real.log ((304 / 1000 : ℝ) / c) = -Real.log (c / (304 / 1000)) := by
      rw [Real.log_div (by norm_num) (ne_of_gt hcpos),
        Real.log_div (ne_of_gt hcpos) (by norm_num)]; ring
    rw [hneg] at h
    have hmul := mul_le_mul_of_nonneg_left (show 1 - (304 / 1000 : ℝ) / c ≤ Real.log (c / (304 / 1000)) by linarith)
      (le_of_lt hcpos)
    have hsimp : c * (1 - (304 / 1000 : ℝ) / c) = c - 304 / 1000 := by
      field_simp [ne_of_gt hcpos]
    linarith
  have hhi_log : c * Real.log (c / (304 / 1000)) ≤ c - 304 / 1000 + 1 / 300000 := by
    have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < c / (304 / 1000))
    have hmul := mul_le_mul_of_nonneg_left h (le_of_lt hcpos)
    have hquad : c * (c / (304 / 1000) - 1) ≤ c - 304 / 1000 + 1 / 300000 := by nlinarith
    linarith
  have hl_hi := log_125_div_38_le
  have hl_lo := log_125_div_38_ge
  have h1 : (88 / 1000 : ℝ) - (357222 / 100000 : ℝ) * c ≤ Kc c := by nlinarith
  have h2 : Kc c ≤ (8801 / 100000 : ℝ) - (357216 / 100000 : ℝ) * c := by nlinarith
  exact ⟨h1, h2, by linarith, by linarith⟩

set_option maxHeartbeats 800000 in
lemma term_bounds_ge25 (x c : ℝ) (m C : ℕ) (hx : 25 ≤ x)
    (hc1 : 303 / 1000 ≤ c) (hc2 : c ≤ 305 / 1000)
    (hm1 : (m : ℝ) ≤ x) (hm2 : x < (m : ℝ) + 1)
    (hC1 : (C : ℝ) ≤ c * x ^ 2) (hC2 : c * x ^ 2 < (C : ℝ) + 1) :
    (116 / 100 : ℝ) * x - 9 ≤ ((m : ℝ) ^ 2 - 3 * (D m C : ℝ)) - Kc c * x ^ 2 ∧
    -(284 / 100 : ℝ) * x - 32 ≤ Kc c * x ^ 2 - ((m : ℝ) ^ 2 - 3 * (D m C : ℝ)) := by
  have hm25 : 25 ≤ m := by
    have : (24 : ℝ) < (m : ℝ) := by linarith
    have : 24 < m := by exact_mod_cast this
    omega
  have hmR : (25 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm25
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hx_pos : (0 : ℝ) < x := by linarith
  have hc_pos : (0 : ℝ) < c := by linarith
  have hCm2_R : (C : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have hCm2 : C ≤ m ^ 2 := by exact_mod_cast hCm2_R
  have hC188 : (188 : ℝ) ≤ (C : ℝ) := by nlinarith
  have hC_pos : (0 : ℝ) < (C : ℝ) := by linarith
  let r : ℕ := C / m
  let s : ℕ := Nat.sqrt C
  have hsqrtC_pos : 0 < Real.sqrt (C : ℝ) := Real.sqrt_pos.mpr hC_pos
  have hsqrtC_sq : Real.sqrt (C : ℝ) ^ 2 = (C : ℝ) := Real.sq_sqrt (le_of_lt hC_pos)
  have hsqrtC_le_cx : Real.sqrt (C : ℝ) ≤ (5523 / 10000 : ℝ) * x := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (5523 / 10000 : ℝ) * x)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hs_le : (s : ℝ) ≤ Real.sqrt (C : ℝ) := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg s)]
    refine Real.sqrt_le_sqrt ?_
    rw [sq]
    exact_mod_cast Nat.sqrt_le C
  have hs_gt : Real.sqrt (C : ℝ) < (s : ℝ) + 1 := by
    have hlt : (C : ℝ) < ((s : ℝ) + 1) ^ 2 := by
      have hnat := Nat.lt_succ_sqrt C
      have hR : (C : ℝ) < ((s + 1 : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hR; nlinarith
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (s : ℝ) + 1)]
    exact Real.sqrt_lt_sqrt (le_of_lt hC_pos) hlt
  have hs13 : 13 ≤ s := by
    have h169 : 169 ≤ C := by
      have : (169 : ℝ) ≤ (C : ℝ) := by linarith
      exact_mod_cast this
    exact Nat.le_sqrt.mpr (by omega)
  have hsR : (13 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs13
  have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith
  have hr_le : (r : ℝ) ≤ (C : ℝ) / (m : ℝ) := by
    rw [le_div_iff₀ hm_pos]
    exact_mod_cast Nat.div_mul_le_self C m
  have hr_gt : (C : ℝ) / (m : ℝ) < (r : ℝ) + 1 := by
    have hnat : C < (r + 1) * m := by
      have := Nat.lt_div_mul_add (a := C) (b := m) (by omega)
      linarith [show (r + 1) * m = C / m * m + m by ring]
    have hR : (C : ℝ) < ((r : ℝ) + 1) * (m : ℝ) := by exact_mod_cast hnat
    rwa [div_lt_iff₀ hm_pos]
  have hr1 : 1 ≤ r := by
    have h1 : (7 : ℝ) < (C : ℝ) / (m : ℝ) := by
      rw [lt_div_iff₀ hm_pos]; nlinarith
    have h2 : (6 : ℝ) < (r : ℝ) := by linarith
    have : 6 < r := by exact_mod_cast h2
    omega
  have hrs : r + 1 ≤ s := by
    have hCm : (C : ℝ) / (m : ℝ) ≤ (33 / 100 : ℝ) * ((m : ℝ) + 1) := by
      rw [div_le_iff₀ hm_pos]; nlinarith
    have hsqrt_lo : (54 / 100 : ℝ) * (m : ℝ) ≤ Real.sqrt (C : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (54 / 100 : ℝ) * (m : ℝ))]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hlt : (r : ℝ) + 1 < (s : ℝ) + 1 := by nlinarith
    have : (r : ℝ) < (s : ℝ) := by linarith
    have : r < s := by exact_mod_cast this
    omega
  have hD_eq := D_eq_hyperbola m C hCm2
  have hD_R : (D m C : ℝ) =
      2 * (m : ℝ) * (r : ℝ) + 2 * (∑ a ∈ Icc (r + 1) s, ((C / a : ℕ) : ℝ)) - (s : ℝ) ^ 2 := by
    have hsub : (s ^ 2 : ℕ) ≤ 2 * m * r + 2 * ∑ a ∈ Icc (r + 1) s, C / a := by
      have hs2 : s ^ 2 ≤ C := by simpa [sq] using Nat.sqrt_le C
      have hC_lt : C < m * (r + 1) := by
        have := Nat.lt_div_mul_add (a := C) (b := m) (by omega)
        have heq : m * (r + 1) = C / m * m + m := by ring
        omega
      have hmr2 : m * (r + 1) ≤ 2 * m * r := by nlinarith only [hr1]
      omega
    rw [hD_eq, Nat.cast_sub hsub]
    push_cast
    rfl
  let fx : ℝ := x - (m : ℝ)
  let fr : ℝ := (C : ℝ) / (m : ℝ) - (r : ℝ)
  let fs : ℝ := Real.sqrt (C : ℝ) - (s : ℝ)
  have hfx0 : 0 ≤ fx := by simp only [fx]; linarith
  have hfx1 : fx < 1 := by simp only [fx]; linarith
  have hfr0 : 0 ≤ fr := by simp only [fr]; linarith
  have hfr1 : fr < 1 := by simp only [fr]; linarith
  have hfs0 : 0 ≤ fs := by simp only [fs]; linarith
  have hfs1 : fs < 1 := by simp only [fs]; linarith
  have hlog_main : 2 * (C : ℝ) * Real.log (Real.sqrt (C : ℝ) / ((C : ℝ) / (m : ℝ))) =
      (C : ℝ) * Real.log ((m : ℝ) ^ 2 / (C : ℝ)) := by
    have h1 : (Real.sqrt (C : ℝ) / ((C : ℝ) / (m : ℝ))) ^ 2 = (m : ℝ) ^ 2 / (C : ℝ) := by
      rw [div_pow, hsqrtC_sq]
      field_simp [ne_of_gt hm_pos, ne_of_gt hC_pos]
    rw [← h1, Real.log_pow]; push_cast; ring
  have hC_over_m_pos : 0 < (C : ℝ) / (m : ℝ) := div_pos hC_pos hm_pos
  constructor
  · -- Upper bound on D(m, C), giving lower bound on (m^2 - 3*D) - Kc*x^2
    have hsum_ub : ∑ a ∈ Icc (r + 1) s, ((C / a : ℕ) : ℝ) ≤
        (C : ℝ) * Real.log (((s : ℝ) + 1 / 2) / ((r : ℝ) + 1 / 2)) := by
      calc ∑ a ∈ Icc (r + 1) s, ((C / a : ℕ) : ℝ)
          ≤ ∑ a ∈ Icc (r + 1) s, (C : ℝ) * ((1 : ℝ) / (a : ℝ)) := by
            refine Finset.sum_le_sum fun a ha => ?_
            have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by have := (mem_Icc.mp ha).1; omega)
            rw [mul_one_div, le_div_iff₀ hapos]
            exact_mod_cast Nat.div_mul_le_self C a
        _ = (C : ℝ) * ∑ a ∈ Icc (r + 1) s, (1 : ℝ) / (a : ℝ) := by rw [← Finset.mul_sum]
        _ ≤ (C : ℝ) * Real.log (((s : ℝ) + 1 / 2) / ((r : ℝ) + 1 / 2)) :=
            mul_le_mul_of_nonneg_left (sum_inv_Icc_le_midpoint r s hr1 (by omega)) (le_of_lt hC_pos)
    have hlog_split : Real.log (((s : ℝ) + 1 / 2) / ((r : ℝ) + 1 / 2)) =
        Real.log (Real.sqrt (C : ℝ) / ((C : ℝ) / (m : ℝ))) +
        Real.log (((s : ℝ) + 1 / 2) / Real.sqrt (C : ℝ)) +
        Real.log (((C : ℝ) / (m : ℝ)) / ((r : ℝ) + 1 / 2)) := by
      rw [← Real.log_mul (ne_of_gt (div_pos hsqrtC_pos hC_over_m_pos))
          (ne_of_gt (div_pos (by positivity) hsqrtC_pos)),
        ← Real.log_mul (ne_of_gt (mul_pos (div_pos hsqrtC_pos hC_over_m_pos)
          (div_pos (by positivity) hsqrtC_pos)))
          (ne_of_gt (div_pos hC_over_m_pos (by positivity)))]
      congr 1
      field_simp [ne_of_gt hsqrtC_pos, ne_of_gt hC_over_m_pos,
        show (r : ℝ) + 1 / 2 ≠ 0 by positivity]
    have hA_log := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (s : ℝ) + 1 / 2) hsqrtC_pos)
    have hA_comb : -(s : ℝ) ^ 2 + 2 * (C : ℝ) * (((s : ℝ) + 1 / 2) / Real.sqrt (C : ℝ) - 1) ≤
        -(C : ℝ) + Real.sqrt (C : ℝ) := by
      have hs_eq : (s : ℝ) = Real.sqrt (C : ℝ) - fs := by simp only [fs]; ring
      have hmul : 2 * (C : ℝ) * (((s : ℝ) + 1 / 2) / Real.sqrt (C : ℝ) - 1) =
          2 * Real.sqrt (C : ℝ) * (1 / 2 - fs) := by
        rw [hs_eq]
        have hC_sq : (C : ℝ) = Real.sqrt (C : ℝ) ^ 2 := hsqrtC_sq.symm
        conv_lhs => arg 1; arg 2; rw [hC_sq]
        field_simp [ne_of_gt hsqrtC_pos]; ring
      rw [hmul, hs_eq]
      nlinarith only [hsqrtC_sq, sq_nonneg fs]
    have hB_log := Real.log_le_sub_one_of_pos (div_pos hC_over_m_pos (by positivity : (0 : ℝ) < (r : ℝ) + 1 / 2))
    have hm2_le_x2 : (m : ℝ) ^ 2 ≤ x ^ 2 := by nlinarith only [hm1, hm_pos]
    have hr_half_lo : (28 / 100 : ℝ) * (m : ℝ) ≤ (r : ℝ) + 1 / 2 := by
      have h1 : (303 / 1000 : ℝ) * (m : ℝ) - 1 / (m : ℝ) ≤ (C : ℝ) / (m : ℝ) := by
        rw [← mul_le_mul_iff_right₀ hm_pos]
        have hL : (m : ℝ) * ((303 / 1000 : ℝ) * (m : ℝ) - 1 / (m : ℝ)) = (303 / 1000 : ℝ) * (m : ℝ) ^ 2 - 1 := by
          field_simp [ne_of_gt hm_pos]
        have hR : (m : ℝ) * ((C : ℝ) / (m : ℝ)) = (C : ℝ) := by
          field_simp [ne_of_gt hm_pos]
        rw [hL, hR]
        nlinarith only [hc1, hm2_le_x2, hC2]
      have h2 : 1 / (m : ℝ) ≤ 1 / 25 := one_div_le_one_div_of_le (by norm_num) hmR
      linarith only [h1, h2, hr_gt, hmR]
    have hB_comb : 2 * (m : ℝ) * (r : ℝ) + 2 * (C : ℝ) * (((C : ℝ) / (m : ℝ)) / ((r : ℝ) + 1 / 2) - 1) ≤
        2 * (C : ℝ) - (m : ℝ) + 18 / 10 := by
      have hrp_pos : (0 : ℝ) < (r : ℝ) + 1 / 2 := by positivity
      have hid : 2 * (m : ℝ) * (r : ℝ) + 2 * (C : ℝ) * (((C : ℝ) / (m : ℝ)) / ((r : ℝ) + 1 / 2) - 1) -
          (2 * (C : ℝ) - (m : ℝ)) = 2 * (m : ℝ) * (fr - 1 / 2) ^ 2 / ((r : ℝ) + 1 / 2) := by
        have hC_eq : (C : ℝ) = (m : ℝ) * ((r : ℝ) + fr) := by
          simp only [fr]; field_simp [ne_of_gt hm_pos]; ring
        have hCm_eq : (C : ℝ) / (m : ℝ) = (r : ℝ) + fr := by simp only [fr]; ring
        rw [hCm_eq, hC_eq]
        field_simp [ne_of_gt hrp_pos]; ring
      have hfrac : 2 * (m : ℝ) * (fr - 1 / 2) ^ 2 / ((r : ℝ) + 1 / 2) ≤ 18 / 10 := by
        rw [div_le_iff₀ hrp_pos]
        have hsq : (fr - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith only [hfr0, hfr1]
        nlinarith only [hm_pos, hr_half_lo, hsq]
      linarith only [hid, hfrac]
    have hD_ub1 : (D m C : ℝ) ≤ (C : ℝ) * (1 + Real.log ((m : ℝ) ^ 2 / (C : ℝ))) -
        (m : ℝ) + Real.sqrt (C : ℝ) + 18 / 10 := by
      have h1 : 2 * (C : ℝ) * Real.log (((s : ℝ) + 1 / 2) / Real.sqrt (C : ℝ)) ≤
          2 * (C : ℝ) * (((s : ℝ) + 1 / 2) / Real.sqrt (C : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left hA_log (by positivity)
      have h2 : 2 * (C : ℝ) * Real.log (((C : ℝ) / (m : ℝ)) / ((r : ℝ) + 1 / 2)) ≤
          2 * (C : ℝ) * (((C : ℝ) / (m : ℝ)) / ((r : ℝ) + 1 / 2) - 1) :=
        mul_le_mul_of_nonneg_left hB_log (by positivity)
      have hlog_2C : 2 * (C : ℝ) * Real.log (((s : ℝ) + 1 / 2) / ((r : ℝ) + 1 / 2)) =
          (C : ℝ) * Real.log ((m : ℝ) ^ 2 / (C : ℝ)) +
          2 * (C : ℝ) * Real.log (((s : ℝ) + 1 / 2) / Real.sqrt (C : ℝ)) +
          2 * (C : ℝ) * Real.log (((C : ℝ) / (m : ℝ)) / ((r : ℝ) + 1 / 2)) := by
        rw [hlog_split]; linarith only [hlog_main]
      have hC_dist : (C : ℝ) * (1 + Real.log ((m : ℝ) ^ 2 / (C : ℝ))) =
          (C : ℝ) + (C : ℝ) * Real.log ((m : ℝ) ^ 2 / (C : ℝ)) := by ring
      linarith only [hD_R, hsum_ub, hlog_2C, h1, h2, hA_comb, hB_comb, hC_dist]
    have hcx2_pos : 0 < c * x ^ 2 := by positivity
    have hcx2_le_m2 : c * x ^ 2 ≤ (m : ℝ) ^ 2 := by nlinarith only [hc2, hmR, hm1, hm2]
    have hstep_C : (C : ℝ) * (1 + Real.log ((m : ℝ) ^ 2 / (C : ℝ))) ≤
        c * x ^ 2 * (1 + Real.log ((m : ℝ) ^ 2 / (c * x ^ 2))) := by
      have hlog1 : Real.log ((m : ℝ) ^ 2 / (C : ℝ)) =
          Real.log ((m : ℝ) ^ 2 / (c * x ^ 2)) + Real.log (c * x ^ 2 / (C : ℝ)) := by
        rw [← Real.log_mul (ne_of_gt (div_pos (sq_pos_of_pos hm_pos) hcx2_pos))
          (ne_of_gt (div_pos hcx2_pos hC_pos))]
        congr 1; field_simp [ne_of_gt hcx2_pos, ne_of_gt hC_pos]
      have hlog2 := Real.log_le_sub_one_of_pos (div_pos hcx2_pos hC_pos)
      have hmul := mul_le_mul_of_nonneg_left hlog2 (le_of_lt hC_pos)
      have hsimp : (C : ℝ) * (c * x ^ 2 / (C : ℝ) - 1) = c * x ^ 2 - (C : ℝ) := by
        field_simp [ne_of_gt hC_pos]
      have hlog_nn : 0 ≤ Real.log ((m : ℝ) ^ 2 / (c * x ^ 2)) :=
        Real.log_nonneg ((one_le_div hcx2_pos).mpr hcx2_le_m2)
      rw [hlog1]
      nlinarith only [hC1, hmul, hsimp, hlog_nn]
    have hstep_m : c * x ^ 2 * (1 + Real.log ((m : ℝ) ^ 2 / (c * x ^ 2))) ≤
        c * x ^ 2 * (1 + Real.log (1 / c)) - 2 * c * x * fx := by
      have hlog1 : Real.log ((m : ℝ) ^ 2 / (c * x ^ 2)) =
          Real.log (1 / c) + 2 * Real.log ((m : ℝ) / x) := by
        have hsq : (m : ℝ) ^ 2 / (c * x ^ 2) = (1 / c) * ((m : ℝ) / x) ^ 2 := by
          field_simp [ne_of_gt hc_pos, ne_of_gt hx_pos]
        rw [hsq, Real.log_mul (ne_of_gt (one_div_pos.mpr hc_pos))
          (ne_of_gt (sq_pos_of_pos (div_pos hm_pos hx_pos))), Real.log_pow]
        push_cast; ring
      have hlog2 := Real.log_le_sub_one_of_pos (div_pos hm_pos hx_pos)
      have hsub : (m : ℝ) / x - 1 = -fx / x := by
        simp only [fx]; field_simp [ne_of_gt hx_pos]; ring
      have hmul : 2 * (c * x ^ 2) * Real.log ((m : ℝ) / x) ≤ -2 * c * x * fx := by
        have h1 := mul_le_mul_of_nonneg_left (hsub ▸ hlog2) (by positivity : (0 : ℝ) ≤ 2 * (c * x ^ 2))
        have h2 : 2 * (c * x ^ 2) * (-fx / x) = -2 * c * x * fx := by
          field_simp [ne_of_gt hx_pos]
        linarith only [h1, h2]
      rw [hlog1]; linarith only [hmul]
    have hm2_lb : x ^ 2 - 2 * x * fx ≤ (m : ℝ) ^ 2 := by
      have : (m : ℝ) = x - fx := by simp only [fx]; ring
      rw [this]; nlinarith only [sq_nonneg fx]
    have hm_eq : (m : ℝ) = x - fx := by simp only [fx]; ring
    have hlin_ub : (116 / 100 : ℝ) * x - 9 ≤
        (x ^ 2 - 2 * x * fx) - 3 * (c * x ^ 2 * (1 + Real.log (1 / c)) - 2 * c * x * fx - (x - fx) +
          (5523 / 10000 : ℝ) * x + 18 / 10) - (1 - 3 * c * (1 + Real.log (1 / c))) * x ^ 2 := by
      have hcancel : (x ^ 2 - 2 * x * fx) - 3 * (c * x ^ 2 * (1 + Real.log (1 / c)) - 2 * c * x * fx - (x - fx) +
          (5523 / 10000 : ℝ) * x + 18 / 10) - (1 - 3 * c * (1 + Real.log (1 / c))) * x ^ 2 =
          (3 - 3 * (5523 / 10000 : ℝ) + (6 * c - 2) * fx) * x - 3 * fx - 54 / 10 := by ring
      rw [hcancel]
      have hslope : (116 / 100 : ℝ) ≤ 3 - 3 * (5523 / 10000 : ℝ) + (6 * c - 2) * fx := by
        nlinarith only [hc1, hc2, hfx0, hfx1]
      nlinarith only [hx, hslope, hfx0, hfx1]
    unfold Kc
    linarith only [hD_ub1, hstep_C, hstep_m, hm2_lb, hm_eq, hsqrtC_le_cx, hlin_ub]
  · -- Lower bound on D(m, C), giving lower bound on Kc*x^2 - (m^2 - 3*D)
    have hsum_lb : (C : ℝ) * (Real.log ((s : ℝ) / ((r : ℝ) + 1)) +
        (1 / 2 : ℝ) / ((r : ℝ) + 1) + (1 / 2 : ℝ) / (s : ℝ)) - ((s : ℝ) - (r : ℝ)) ≤
        ∑ a ∈ Icc (r + 1) s, ((C / a : ℕ) : ℝ) := by
      have hpt : ∀ a ∈ Icc (r + 1) s, (C : ℝ) * ((1 : ℝ) / (a : ℝ)) - 1 ≤ ((C / a : ℕ) : ℝ) := by
        intro a ha
        have hapos_n : 0 < a := by have := (mem_Icc.mp ha).1; omega
        have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast hapos_n
        have hlt : C < (C / a + 1) * a := by
          have := Nat.lt_div_mul_add (a := C) (b := a) hapos_n
          linarith [show (C / a + 1) * a = C / a * a + a by ring]
        have hR : (C : ℝ) < (((C / a : ℕ) : ℝ) + 1) * (a : ℝ) := by exact_mod_cast hlt
        rw [mul_one_div, sub_le_iff_le_add, div_le_iff₀ hapos]
        linarith
      have h1 := Finset.sum_le_sum hpt
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one] at h1
      have hcard : ((s + 1 - (r + 1) : ℕ) : ℝ) = (s : ℝ) - (r : ℝ) := by
        have hnat : s + 1 - (r + 1) = s - r := by omega
        rw [hnat, Nat.cast_sub (by omega)]
      rw [hcard] at h1
      have htrap := mul_le_mul_of_nonneg_left (sum_inv_Icc_ge_trapezoid r s hrs) (le_of_lt hC_pos)
      linarith
    have hlog_split : Real.log ((s : ℝ) / ((r : ℝ) + 1)) =
        Real.log (Real.sqrt (C : ℝ) / ((C : ℝ) / (m : ℝ))) -
        Real.log (Real.sqrt (C : ℝ) / (s : ℝ)) -
        Real.log (((r : ℝ) + 1) / ((C : ℝ) / (m : ℝ))) := by
      have h1 : Real.log (Real.sqrt (C : ℝ) / ((C : ℝ) / (m : ℝ))) =
          Real.log ((s : ℝ) / ((r : ℝ) + 1)) + Real.log (Real.sqrt (C : ℝ) / (s : ℝ)) +
          Real.log (((r : ℝ) + 1) / ((C : ℝ) / (m : ℝ))) := by
        rw [← Real.log_mul (ne_of_gt (div_pos hs_pos (by positivity)))
            (ne_of_gt (div_pos hsqrtC_pos hs_pos)),
          ← Real.log_mul (ne_of_gt (mul_pos (div_pos hs_pos (by positivity))
            (div_pos hsqrtC_pos hs_pos)))
            (ne_of_gt (div_pos (by positivity) hC_over_m_pos))]
        congr 1
        field_simp [ne_of_gt hs_pos, ne_of_gt hC_over_m_pos,
          show (r : ℝ) + 1 ≠ 0 by positivity]
      linarith
    have hA_log := Real.log_le_sub_one_of_pos (div_pos hsqrtC_pos hs_pos)
    have hA_comb : -(C : ℝ) - Real.sqrt (C : ℝ) - 1 / 10 ≤
        -(s : ℝ) ^ 2 - 2 * (C : ℝ) * (Real.sqrt (C : ℝ) / (s : ℝ) - 1) + (C : ℝ) / (s : ℝ) - 2 * (s : ℝ) := by
      have hC_eq : (C : ℝ) = ((s : ℝ) + fs) ^ 2 := by
        have : (s : ℝ) + fs = Real.sqrt (C : ℝ) := by simp only [fs]; ring
        rw [this, hsqrtC_sq]
      have hid : -(s : ℝ) ^ 2 - 2 * (C : ℝ) * (Real.sqrt (C : ℝ) / (s : ℝ) - 1) + (C : ℝ) / (s : ℝ) - 2 * (s : ℝ) -
          (-(C : ℝ) - Real.sqrt (C : ℝ)) =
          3 * fs * (1 - fs) + fs ^ 2 * (1 - 2 * fs) / (s : ℝ) := by
        have hsq_eq : Real.sqrt (C : ℝ) = (s : ℝ) + fs := by simp only [fs]; ring
        rw [hsq_eq, hC_eq]
        field_simp [ne_of_gt hs_pos]; ring
      have h1 : 0 ≤ 3 * fs * (1 - fs) := by nlinarith only [hfs0, hfs1]
      have h2 : -(1 / 10 : ℝ) ≤ fs ^ 2 * (1 - 2 * fs) / (s : ℝ) := by
        rw [le_div_iff₀ hs_pos]
        have hfs2 : fs ^ 2 ≤ 1 := by nlinarith only [hfs0, hfs1]
        have hfs3 : -1 ≤ 1 - 2 * fs := by linarith
        nlinarith only [hsR, hfs0, hfs1, hfs2, hfs3]
      linarith
    have hB_log := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (r : ℝ) + 1) hC_over_m_pos)
    have hm2_le_x2 : (m : ℝ) ^ 2 ≤ x ^ 2 := by nlinarith only [hm1, hm_pos]
    have hr1_lo : (30 / 100 : ℝ) * (m : ℝ) ≤ (r : ℝ) + 1 := by
      have h1 : (303 / 1000 : ℝ) * (m : ℝ) - 1 / (m : ℝ) ≤ (C : ℝ) / (m : ℝ) := by
        rw [← mul_le_mul_iff_right₀ hm_pos]
        have hL : (m : ℝ) * ((303 / 1000 : ℝ) * (m : ℝ) - 1 / (m : ℝ)) = (303 / 1000 : ℝ) * (m : ℝ) ^ 2 - 1 := by
          field_simp [ne_of_gt hm_pos]
        have hR : (m : ℝ) * ((C : ℝ) / (m : ℝ)) = (C : ℝ) := by
          field_simp [ne_of_gt hm_pos]
        rw [hL, hR]
        nlinarith only [hc1, hm2_le_x2, hC2]
      have h2 : 1 / (m : ℝ) ≤ 1 / 25 := one_div_le_one_div_of_le (by norm_num) hmR
      linarith only [h1, h2, hr_gt, hmR]
    have hB_comb : 2 * (C : ℝ) - (m : ℝ) + 2 * ((C : ℝ) / (m : ℝ)) - 534 / 100 ≤
        2 * (m : ℝ) * (r : ℝ) - 2 * (C : ℝ) * (((r : ℝ) + 1) / ((C : ℝ) / (m : ℝ)) - 1) +
        (C : ℝ) / ((r : ℝ) + 1) + 2 * (r : ℝ) := by
      have hC_eq : (C : ℝ) = (m : ℝ) * ((r : ℝ) + fr) := by
        simp only [fr]; field_simp [ne_of_gt hm_pos]; ring
      have hCm_eq : (C : ℝ) / (m : ℝ) = (r : ℝ) + fr := by simp only [fr]; ring
      have hrp_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
      have hrfr_pos : (0 : ℝ) < (r : ℝ) + fr := by
        have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
        linarith
      have hid : 2 * (m : ℝ) * (r : ℝ) - 2 * (C : ℝ) * (((r : ℝ) + 1) / ((C : ℝ) / (m : ℝ)) - 1) +
          (C : ℝ) / ((r : ℝ) + 1) + 2 * (r : ℝ) - (2 * (C : ℝ) - (m : ℝ) + 2 * ((C : ℝ) / (m : ℝ))) =
          -2 * fr - (m : ℝ) * (1 - fr) / ((r : ℝ) + 1) := by
        rw [hCm_eq, hC_eq]
        field_simp [ne_of_gt hrp_pos, ne_of_gt hrfr_pos]; ring
      have hfrac : (m : ℝ) * (1 - fr) / ((r : ℝ) + 1) ≤ 334 / 100 := by
        rw [div_le_iff₀ hrp_pos]; nlinarith only [hm_pos, hr1_lo, hfr0, hfr1]
      linarith only [hid, hfrac, hfr1]
    have hD_lb1 : (C : ℝ) * (1 + Real.log ((m : ℝ) ^ 2 / (C : ℝ))) - (m : ℝ) -
        Real.sqrt (C : ℝ) + 2 * ((C : ℝ) / (m : ℝ)) - 544 / 100 ≤ (D m C : ℝ) := by
      have h1 : 2 * (C : ℝ) * Real.log (Real.sqrt (C : ℝ) / (s : ℝ)) ≤
          2 * (C : ℝ) * (Real.sqrt (C : ℝ) / (s : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left hA_log (by positivity)
      have h2 : 2 * (C : ℝ) * Real.log (((r : ℝ) + 1) / ((C : ℝ) / (m : ℝ))) ≤
          2 * (C : ℝ) * (((r : ℝ) + 1) / ((C : ℝ) / (m : ℝ)) - 1) :=
        mul_le_mul_of_nonneg_left hB_log (by positivity)
      have hlog_2C : 2 * (C : ℝ) * Real.log ((s : ℝ) / ((r : ℝ) + 1)) =
          (C : ℝ) * Real.log ((m : ℝ) ^ 2 / (C : ℝ)) -
          2 * (C : ℝ) * Real.log (Real.sqrt (C : ℝ) / (s : ℝ)) -
          2 * (C : ℝ) * Real.log (((r : ℝ) + 1) / ((C : ℝ) / (m : ℝ))) := by
        rw [hlog_split]; linarith only [hlog_main]
      have hsum_2 : 2 * (C : ℝ) * Real.log ((s : ℝ) / ((r : ℝ) + 1)) +
          (C : ℝ) / ((r : ℝ) + 1) + (C : ℝ) / (s : ℝ) - 2 * (s : ℝ) + 2 * (r : ℝ) ≤
          2 * ∑ a ∈ Icc (r + 1) s, ((C / a : ℕ) : ℝ) := by
        have hdist : 2 * ((C : ℝ) * (Real.log ((s : ℝ) / ((r : ℝ) + 1)) +
            (1 / 2 : ℝ) / ((r : ℝ) + 1) + (1 / 2 : ℝ) / (s : ℝ)) - ((s : ℝ) - (r : ℝ))) =
            2 * (C : ℝ) * Real.log ((s : ℝ) / ((r : ℝ) + 1)) +
            (C : ℝ) / ((r : ℝ) + 1) + (C : ℝ) / (s : ℝ) - 2 * (s : ℝ) + 2 * (r : ℝ) := by ring
        linarith only [hsum_lb, hdist]
      have hC_dist : (C : ℝ) * (1 + Real.log ((m : ℝ) ^ 2 / (C : ℝ))) =
          (C : ℝ) + (C : ℝ) * Real.log ((m : ℝ) ^ 2 / (C : ℝ)) := by ring
      linarith only [hD_R, hsum_2, hlog_2C, h1, h2, hA_comb, hB_comb, hC_dist]
    have hcx2_pos : 0 < c * x ^ 2 := by positivity
    have hstep_C : c * x ^ 2 * (1 + Real.log ((m : ℝ) ^ 2 / (c * x ^ 2))) - 220 / 100 ≤
        (C : ℝ) * (1 + Real.log ((m : ℝ) ^ 2 / (C : ℝ))) := by
      have hlog1 : Real.log ((m : ℝ) ^ 2 / (C : ℝ)) =
          Real.log ((m : ℝ) ^ 2 / (c * x ^ 2)) + Real.log (c * x ^ 2 / (C : ℝ)) := by
        rw [← Real.log_mul (ne_of_gt (div_pos (sq_pos_of_pos hm_pos) hcx2_pos))
          (ne_of_gt (div_pos hcx2_pos hC_pos))]
        congr 1; field_simp [ne_of_gt hcx2_pos, ne_of_gt hC_pos]
      have hlog_nn : 0 ≤ Real.log (c * x ^ 2 / (C : ℝ)) :=
        Real.log_nonneg ((one_le_div hC_pos).mpr hC1)
      have hlog_ub : Real.log ((m : ℝ) ^ 2 / (c * x ^ 2)) ≤ 1195 / 1000 := by
        have hrat : (m : ℝ) ^ 2 / (c * x ^ 2) ≤ (1000 : ℝ) / 303 := by
          rw [div_le_div_iff₀ hcx2_pos (by norm_num)]; nlinarith only [hc1, hm2_le_x2, hx_pos]
        exact (Real.log_le_log (div_pos (sq_pos_of_pos hm_pos) hcx2_pos) hrat).trans log_1000_div_303_le
      rw [hlog1]
      nlinarith only [hC1, hC2, hC_pos, hlog_nn, hlog_ub]
    have hstep_m : c * x ^ 2 * (1 + Real.log (1 / c)) - 2 * c * x * fx - 64 / 100 ≤
        c * x ^ 2 * (1 + Real.log ((m : ℝ) ^ 2 / (c * x ^ 2))) := by
      have hlog1 : Real.log ((m : ℝ) ^ 2 / (c * x ^ 2)) =
          Real.log (1 / c) - 2 * Real.log (x / (m : ℝ)) := by
        have hsq : (m : ℝ) ^ 2 / (c * x ^ 2) = (1 / c) / (x / (m : ℝ)) ^ 2 := by
          field_simp [ne_of_gt hc_pos, ne_of_gt hx_pos, ne_of_gt hm_pos]
        rw [hsq, Real.log_div (ne_of_gt (one_div_pos.mpr hc_pos))
          (ne_of_gt (sq_pos_of_pos (div_pos hx_pos hm_pos))), Real.log_pow]
        push_cast; ring
      have hlog2 := Real.log_le_sub_one_of_pos (div_pos hx_pos hm_pos)
      have hsub : x / (m : ℝ) - 1 = fx / (m : ℝ) := by
        simp only [fx]; field_simp [ne_of_gt hm_pos]
      have hmul : 2 * (c * x ^ 2) * Real.log (x / (m : ℝ)) ≤ 2 * c * x * fx + 64 / 100 := by
        have h1 := mul_le_mul_of_nonneg_left (hsub ▸ hlog2) (by positivity : (0 : ℝ) ≤ 2 * (c * x ^ 2))
        have h2 : 2 * (c * x ^ 2) * (fx / (m : ℝ)) = 2 * c * x * fx + 2 * c * x * fx ^ 2 / (m : ℝ) := by
          have hx_eq : x = (m : ℝ) + fx := by simp only [fx]; ring
          conv_lhs => rw [show x ^ 2 = x * ((m : ℝ) + fx) by rw [← hx_eq]; ring]
          field_simp [ne_of_gt hm_pos]
        have h3 : 2 * c * x * fx ^ 2 / (m : ℝ) ≤ 64 / 100 := by
          rw [div_le_iff₀ hm_pos]
          have hfx2 : fx ^ 2 ≤ 1 := by nlinarith only [hfx0, hfx1]
          have hcx : 2 * c * x ≤ (64 / 100 : ℝ) * (m : ℝ) := by nlinarith only [hc2, hmR, hm1, hm2]
          nlinarith only [hcx, hfx2, hfx0, hc_pos, hx_pos]
        linarith only [h1, h2, h3]
      rw [hlog1]; linarith only [hmul]
    have h2Cm : 2 * c * x - 8 / 100 ≤ 2 * ((C : ℝ) / (m : ℝ)) := by
      have h1 : 2 * (c * x ^ 2 - 1) ≤ 2 * (C : ℝ) := by linarith only [hC2]
      have h2 : (2 * c * x - 8 / 100) * (m : ℝ) ≤ 2 * (c * x ^ 2 - 1) := by
        have hxm : (m : ℝ) ≤ x := hm1
        have hcx_ge : 0 ≤ 2 * c * x := by nlinarith only [hc1, hx]
        have hmul1 : 2 * c * x * (m : ℝ) ≤ 2 * c * x ^ 2 := by nlinarith only [hcx_ge, hxm]
        nlinarith only [hmul1, hmR]
      have h3 : (2 * c * x - 8 / 100) * (m : ℝ) ≤ 2 * (C : ℝ) := by linarith only [h1, h2]
      rw [← mul_div_assoc, le_div_iff₀ hm_pos]; exact h3
    have hm2_ub : (m : ℝ) ^ 2 ≤ x ^ 2 - 2 * x * fx + 1 := by
      have : (m : ℝ) = x - fx := by simp only [fx]; ring
      rw [this]; nlinarith only [hfx0, hfx1]
    have hlin_lb : -(284 / 100 : ℝ) * x - 32 ≤
        (1 - 3 * c * (1 + Real.log (1 / c))) * x ^ 2 - (x ^ 2 - 2 * x * fx + 1) +
        3 * (c * x ^ 2 * (1 + Real.log (1 / c)) - 2 * c * x * fx - 64 / 100 - 220 / 100 - x -
          (5523 / 10000 : ℝ) * x + (2 * c * x - 8 / 100) - 544 / 100) := by
      have hcancel : (1 - 3 * c * (1 + Real.log (1 / c))) * x ^ 2 - (x ^ 2 - 2 * x * fx + 1) +
          3 * (c * x ^ 2 * (1 + Real.log (1 / c)) - 2 * c * x * fx - 64 / 100 - 220 / 100 - x -
            (5523 / 10000 : ℝ) * x + (2 * c * x - 8 / 100) - 544 / 100) =
          (-3 - 3 * (5523 / 10000 : ℝ) + 6 * c + (2 - 6 * c) * fx) * x - 2608 / 100 := by ring
      rw [hcancel]
      have hslope : -(284 / 100 : ℝ) ≤ -3 - 3 * (5523 / 10000 : ℝ) + 6 * c + (2 - 6 * c) * fx := by
        nlinarith only [hc1, hc2, hfx0, hfx1]
      nlinarith only [hx, hslope]
    unfold Kc
    linarith only [hD_lb1, hstep_C, hstep_m, h2Cm, hm2_ub, hm1, hsqrtC_le_cx, hlin_lb]

/-! ### Pure-integer certificate for 1 <= m <= 24 -/

def sumDivNat : ℕ → ℕ → ℕ → ℕ
  | _, _, 0 => 0
  | C, a, k + 1 => C / a + sumDivNat C (a + 1) k

lemma sumDivNat_eq (C a k : ℕ) :
    sumDivNat C a k = ∑ j ∈ Icc a (a + k - 1), C / j := by
  induction k generalizing a with
  | zero =>
    simp only [sumDivNat, add_zero]
    by_cases ha : a = 0
    · subst ha; simp
    · have : Icc a (a - 1) = ∅ := by ext x; simp only [mem_Icc, notMem_empty, iff_false]; omega
      rw [this, Finset.sum_empty]
  | succ k ih =>
    simp only [sumDivNat]
    rw [ih (a + 1)]
    have hsplit : Icc a (a + (k + 1) - 1) = insert a (Icc (a + 1) (a + 1 + k - 1)) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]

def D_comp (m C : ℕ) : ℕ :=
  let r := C / m
  let s := Nat.sqrt C
  2 * m * r + 2 * sumDivNat C (r + 1) (s - r) - s ^ 2

lemma D_comp_eq (m C : ℕ) (hC : C ≤ m ^ 2) : D_comp m C = D m C := by
  unfold D_comp
  dsimp only
  rw [D_eq_hyperbola m C hC, sumDivNat_eq]
  have hr_le_s : C / m ≤ Nat.sqrt C := by
    by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
      have hsq : m ^ 2 = m * m := sq m
      have hrm : C / m * m ≤ C := Nat.div_mul_le_self C m
      have hle : C / m ≤ m := by
        by_contra hgt
        have : (m + 1) * m ≤ C / m * m := Nat.mul_le_mul_right m (by omega)
        nlinarith
      exact Nat.le_sqrt.mpr ((Nat.mul_le_mul_left (C / m) hle).trans hrm)
  have hEq : C / m + 1 + (Nat.sqrt C - C / m) - 1 = Nat.sqrt C := by omega
  rw [hEq]

def checkOneMC (m C : ℕ) : Bool :=
  let Ap : ℤ := if m ≤ 6 then 2 else 1
  let An : ℤ := if m ≤ 6 then 2 else 0
  let Lnum : ℤ := max (305 * (m : ℤ) * m) (1000 * (C : ℤ))
  let Unum : ℤ := min (303 * ((m : ℤ) + 1) * ((m : ℤ) + 1)) (1000 * ((C : ℤ) + 1))
  if Lnum * 303 > Unum * 305 then true
  else
    let B : ℤ := (m : ℤ) * m - 3 * (D_comp m C : ℤ)
    let lp : ℤ := 994 * Lnum + 305000 * (B + Ap)
    let p_ok : Bool := decide (0 ≤ lp ∧ 1160 * 1160 * 305 * Lnum ≤ lp * lp)
    let lnL : ℤ := 1002 * Lnum + 305000 * (B - An)
    let nL_ok : Bool := decide (lnL ≤ 0 ∨ lnL * lnL ≤ 2840 * 2840 * 305 * Lnum)
    let lnU : ℤ := 1002 * Unum + 303000 * (B - An)
    let nU_ok : Bool := decide (lnU ≤ 0 ∨ lnU * lnU ≤ 2840 * 2840 * 303 * Unum)
    p_ok && nL_ok && nU_ok

def checkRangeC (m C : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => checkOneMC m C && checkRangeC m (C + 1) k

def checkAllSmallM : ℕ → Bool
  | 0 => true
  | m + 1 =>
    let mm := m + 1
    let cLo := 303 * mm * mm / 1000
    let cHi := 305 * (mm + 1) * (mm + 1) / 1000
    checkRangeC mm cLo (cHi + 1 - cLo) && checkAllSmallM m

lemma checkAllSmallM_24 : checkAllSmallM 24 = true := by decide +kernel

lemma checkRangeC_true (m cLo k C : ℕ) (h : checkRangeC m cLo k = true)
    (h1 : cLo ≤ C) (h2 : C < cLo + k) : checkOneMC m C = true := by
  induction k generalizing cLo with
  | zero => omega
  | succ k ih =>
    simp only [checkRangeC, Bool.and_eq_true] at h
    by_cases hEq : C = cLo
    · exact hEq ▸ h.1
    · exact ih (cLo + 1) h.2 (by omega) (by omega)

lemma checkAllSmallM_true (N m C : ℕ) (h : checkAllSmallM N = true)
    (hm1 : 1 ≤ m) (hm2 : m ≤ N)
    (hC1 : 303 * m * m / 1000 ≤ C) (hC2 : C ≤ 305 * (m + 1) * (m + 1) / 1000) :
    checkOneMC m C = true := by
  induction N with
  | zero => omega
  | succ N ih =>
    simp only [checkAllSmallM, Bool.and_eq_true] at h
    by_cases hEq : m = N + 1
    · subst hEq
      exact checkRangeC_true (N + 1) _ _ C h.1 hC1 (by omega)
    · exact ih h.2 (by omega)

lemma term_bounds_lt25 (x c : ℝ) (m C : ℕ) (hm1_nat : 1 ≤ m) (hm24 : m ≤ 24)
    (hc1 : 303 / 1000 ≤ c) (hc2 : c ≤ 305 / 1000)
    (hm1 : (m : ℝ) ≤ x) (hm2 : x < (m : ℝ) + 1)
    (hC1 : (C : ℝ) ≤ c * x ^ 2) (hC2 : c * x ^ 2 < (C : ℝ) + 1) :
    (116 / 100 : ℝ) * x - (if m ≤ 6 then (2 : ℝ) else 1) ≤
      ((m : ℝ) ^ 2 - 3 * (D m C : ℝ)) - Kc c * x ^ 2 ∧
    -(284 / 100 : ℝ) * x - (if m ≤ 6 then (2 : ℝ) else 0) ≤
      Kc c * x ^ 2 - ((m : ℝ) ^ 2 - 3 * (D m C : ℝ)) := by
  have hx1 : (1 : ℝ) ≤ x := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1_nat
    linarith
  have hC_lo_nat : 303 * m * m / 1000 ≤ C := by
    have h1 : (303 : ℝ) * (m : ℝ) * (m : ℝ) < 1000 * ((C : ℝ) + 1) := by nlinarith
    have h2 : 303 * m * m < 1000 * (C + 1) := by exact_mod_cast h1
    omega
  have hC_hi_nat : C ≤ 305 * (m + 1) * (m + 1) / 1000 := by
    have h1 : 1000 * (C : ℝ) ≤ 305 * ((m : ℝ) + 1) * ((m : ℝ) + 1) := by nlinarith
    have h2 : 1000 * C ≤ 305 * (m + 1) * (m + 1) := by exact_mod_cast h1
    omega
  have hCm2 : C ≤ m ^ 2 := by
    by_cases hm_eq : m = 1
    · subst hm_eq; omega
    · have hm2' : 2 ≤ m := by omega
      have hsq : m ^ 2 = m * m := sq m
      have hmul : 305 * (m + 1) * (m + 1) ≤ 1000 * (m * m) := by nlinarith only [hm2']
      omega
  have hchk := checkAllSmallM_true 24 m C checkAllSmallM_24 hm1_nat hm24 hC_lo_nat hC_hi_nat
  unfold checkOneMC at hchk
  set Ap : ℤ := if m ≤ 6 then 2 else 1
  set An : ℤ := if m ≤ 6 then 2 else 0
  set Lnum : ℤ := max (305 * (m : ℤ) * m) (1000 * (C : ℤ))
  set Unum : ℤ := min (303 * ((m : ℤ) + 1) * ((m : ℤ) + 1)) (1000 * ((C : ℤ) + 1))
  have hL_le_x2 : (Lnum : ℝ) / 305 ≤ x ^ 2 := by
    rw [div_le_iff₀ (by norm_num)]
    have h1 : (((305 * (m : ℤ) * (m : ℤ) : ℤ)) : ℝ) ≤ x ^ 2 * 305 := by
      simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
      nlinarith only [hm1, hx1]
    have h2 : (((1000 * (C : ℤ) : ℤ)) : ℝ) ≤ x ^ 2 * 305 := by
      simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
      nlinarith only [hc2, hC1, hx1]
    simp only [Lnum, Int.cast_max]
    exact max_le h1 h2
  have hx2_le_U : x ^ 2 ≤ (Unum : ℝ) / 303 := by
    rw [le_div_iff₀ (by norm_num)]
    have h1 : x ^ 2 * 303 ≤ (((303 * ((m : ℤ) + 1) * ((m : ℤ) + 1) : ℤ)) : ℝ) := by
      simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_add, Int.cast_one]
      nlinarith only [hm2, hx1]
    have h2 : x ^ 2 * 303 ≤ (((1000 * ((C : ℤ) + 1) : ℤ)) : ℝ) := by
      simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_add, Int.cast_one]
      nlinarith only [hc1, hC2, hx1]
    simp only [Unum, Int.cast_min]
    exact le_min h1 h2
  have hLU : ¬ (Lnum * 303 > Unum * 305) := by
    intro hgt
    have hgtR : (Unum : ℝ) * 305 < (Lnum : ℝ) * 303 := by exact_mod_cast hgt
    linarith [hL_le_x2, hx2_le_U]
  dsimp only at hchk
  rw [if_neg hLU, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    decide_eq_true_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨hp_ok, hnL_ok⟩, hnU_ok⟩ := hchk
  have hD_eq : D_comp m C = D m C := D_comp_eq m C hCm2
  have hKc := Kc_linear_bounds c hc1 hc2
  have hApR : (Ap : ℝ) = if m ≤ 6 then (2 : ℝ) else 1 := by
    simp only [Ap]; split_ifs <;> norm_num
  have hAnR : (An : ℝ) = if m ≤ 6 then (2 : ℝ) else 0 := by
    simp only [An]; split_ifs <;> norm_num
  have hL_nn : (0 : ℝ) ≤ (Lnum : ℝ) / 305 := by
    have : (0 : ℤ) ≤ Lnum := le_trans (by positivity) (le_max_left _ _)
    have : (0 : ℝ) ≤ (Lnum : ℝ) := by exact_mod_cast this
    linarith
  have hU_nn : (0 : ℝ) ≤ (Unum : ℝ) / 303 := by linarith [sq_nonneg x]
  constructor
  · have hlp1 : (0 : ℝ) ≤ 994 * (Lnum : ℝ) + 305000 * (((m : ℝ) ^ 2 - 3 * (D m C : ℝ)) + (Ap : ℝ)) := by
      have h0 : (0 : ℝ) ≤ ((994 * Lnum + 305000 * (((m : ℤ) * m - 3 * (D_comp m C : ℤ)) + Ap) : ℤ) : ℝ) := by
        exact_mod_cast hp_ok.1
      simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_ofNat, Int.cast_natCast] at h0
      rw [hD_eq] at h0; nlinarith only [h0]
    have hlp2 : (1160 : ℝ) ^ 2 * (305 * (Lnum : ℝ)) ≤
        (994 * (Lnum : ℝ) + 305000 * (((m : ℝ) ^ 2 - 3 * (D m C : ℝ)) + (Ap : ℝ))) ^ 2 := by
      have h0 : ((1160 * 1160 * 305 * Lnum : ℤ) : ℝ) ≤
          (((994 * Lnum + 305000 * (((m : ℤ) * m - 3 * (D_comp m C : ℤ)) + Ap)) *
            (994 * Lnum + 305000 * (((m : ℤ) * m - 3 * (D_comp m C : ℤ)) + Ap)) : ℤ) : ℝ) := by
        exact_mod_cast hp_ok.2
      simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_ofNat, Int.cast_natCast] at h0
      rw [hD_eq] at h0; nlinarith only [h0]
    let sL := Real.sqrt ((Lnum : ℝ) / 305)
    have hsL_sq : sL ^ 2 = (Lnum : ℝ) / 305 := Real.sq_sqrt hL_nn
    have hsL_le_x : sL ≤ x := by
      rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ x)]
      exact Real.sqrt_le_sqrt hL_le_x2
    have hsL_ge1 : 1 ≤ sL := by
      rw [← Real.sqrt_one]
      refine Real.sqrt_le_sqrt ?_
      rw [one_le_div (by norm_num)]
      have hm1z : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm1_nat
      have h1 : (305 : ℤ) ≤ 305 * (m : ℤ) * m := by nlinarith only [hm1z]
      have h2 : (305 : ℤ) ≤ Lnum := h1.trans (le_max_left _ _)
      exact_mod_cast h2
    have hat_sL : 0 ≤ 994 * sL ^ 2 - 1160 * sL + 1000 * (((m : ℝ) ^ 2 - 3 * (D m C : ℝ)) + (Ap : ℝ)) := by
      have hsq : (1160 * sL) ^ 2 ≤ (994 * sL ^ 2 + 1000 * (((m : ℝ) ^ 2 - 3 * (D m C : ℝ)) + (Ap : ℝ))) ^ 2 := by
        rw [mul_pow, hsL_sq]
        nlinarith only [hlp2]
      have hnn : 0 ≤ 994 * sL ^ 2 + 1000 * (((m : ℝ) ^ 2 - 3 * (D m C : ℝ)) + (Ap : ℝ)) := by
        rw [hsL_sq]; linarith [hlp1]
      nlinarith only [hsq, hnn, hsL_ge1]
    have hmono : 994 * sL ^ 2 - 1160 * sL ≤ 994 * x ^ 2 - 1160 * x := by
      nlinarith only [hsL_ge1, hsL_le_x]
    rw [← hApR]
    nlinarith only [hat_sL, hmono, hKc.2.2.2, sq_nonneg x]
  · let sL := Real.sqrt ((Lnum : ℝ) / 305)
    let sU := Real.sqrt ((Unum : ℝ) / 303)
    have hsL_sq : sL ^ 2 = (Lnum : ℝ) / 305 := Real.sq_sqrt hL_nn
    have hsU_sq : sU ^ 2 = (Unum : ℝ) / 303 := Real.sq_sqrt hU_nn
    have hsL_le_x : sL ≤ x := by
      rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ x)]
      exact Real.sqrt_le_sqrt hL_le_x2
    have hx_le_sU : x ≤ sU := by
      rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ x)]
      exact Real.sqrt_le_sqrt hx2_le_U
    have hsL_nn : 0 ≤ sL := Real.sqrt_nonneg _
    have hsU_nn : 0 ≤ sU := Real.sqrt_nonneg _
    have hat_sL : 1002 * sL ^ 2 - 2840 * sL + 1000 * (((m : ℝ) ^ 2 - 3 * (D m C : ℝ)) - (An : ℝ)) ≤ 0 := by
      rcases hnL_ok with hle0 | hsq
      · have h0 : ((1002 * Lnum + 305000 * (((m : ℤ) * m - 3 * (D_comp m C : ℤ)) - An) : ℤ) : ℝ) ≤ 0 := by
          exact_mod_cast hle0
        simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_ofNat, Int.cast_natCast] at h0
        rw [hD_eq] at h0
        nlinarith only [h0, hsL_sq, hsL_nn]
      · have h0 : (((1002 * Lnum + 305000 * (((m : ℤ) * m - 3 * (D_comp m C : ℤ)) - An)) *
            (1002 * Lnum + 305000 * (((m : ℤ) * m - 3 * (D_comp m C : ℤ)) - An)) : ℤ) : ℝ) ≤
            ((2840 * 2840 * 305 * Lnum : ℤ) : ℝ) := by exact_mod_cast hsq
        simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_ofNat, Int.cast_natCast] at h0
        rw [hD_eq] at h0
        have hsq' : (1002 * sL ^ 2 + 1000 * (((m : ℝ) ^ 2 - 3 * (D m C : ℝ)) - (An : ℝ))) ^ 2 ≤
            (2840 * sL) ^ 2 := by
          rw [mul_pow, hsL_sq]; nlinarith only [h0]
        nlinarith only [hsq', hsL_nn]
    have hat_sU : 1002 * sU ^ 2 - 2840 * sU + 1000 * (((m : ℝ) ^ 2 - 3 * (D m C : ℝ)) - (An : ℝ)) ≤ 0 := by
      rcases hnU_ok with hle0 | hsq
      · have h0 : ((1002 * Unum + 303000 * (((m : ℤ) * m - 3 * (D_comp m C : ℤ)) - An) : ℤ) : ℝ) ≤ 0 := by
          exact_mod_cast hle0
        simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_ofNat, Int.cast_natCast] at h0
        rw [hD_eq] at h0
        nlinarith only [h0, hsU_sq, hsU_nn]
      · have h0 : (((1002 * Unum + 303000 * (((m : ℤ) * m - 3 * (D_comp m C : ℤ)) - An)) *
            (1002 * Unum + 303000 * (((m : ℤ) * m - 3 * (D_comp m C : ℤ)) - An)) : ℤ) : ℝ) ≤
            ((2840 * 2840 * 303 * Unum : ℤ) : ℝ) := by exact_mod_cast hsq
        simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_ofNat, Int.cast_natCast] at h0
        rw [hD_eq] at h0
        have hsq' : (1002 * sU ^ 2 + 1000 * (((m : ℝ) ^ 2 - 3 * (D m C : ℝ)) - (An : ℝ))) ^ 2 ≤
            (2840 * sU) ^ 2 := by
          rw [mul_pow, hsU_sq]; nlinarith only [h0]
        nlinarith only [hsq', hsU_nn]
    have hat_x : 1002 * x ^ 2 - 2840 * x + 1000 * (((m : ℝ) ^ 2 - 3 * (D m C : ℝ)) - (An : ℝ)) ≤ 0 := by
      have hquad_conv : ∀ aL aU y K : ℝ, aL ≤ y → y ≤ aU →
          1002 * aL ^ 2 - 2840 * aL + K ≤ 0 → 1002 * aU ^ 2 - 2840 * aU + K ≤ 0 →
          1002 * y ^ 2 - 2840 * y + K ≤ 0 := by
        intro aL aU y K h1 h2 hL hU
        by_cases hEq : aL = aU
        · have hy : y = aL := by linarith only [hEq, h1, h2]
          rwa [hy]
        · have hpos : 0 < aU - aL := lt_of_le_of_ne (by linarith only [h1, h2])
            (fun h => hEq (by linarith only [h]))
          have hnn : 0 ≤ 1002 * (aU - aL) * (y - aL) * (aU - y) := by
            have ha : 0 ≤ y - aL := by linarith only [h1]
            have hb : 0 ≤ aU - y := by linarith only [h2]
            positivity
          have h1' : (aU - y) * (1002 * aL ^ 2 - 2840 * aL + K) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by linarith only [h2]) hL
          have h2' : (y - aL) * (1002 * aU ^ 2 - 2840 * aU + K) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by linarith only [h1]) hU
          have hid : (aU - y) * (1002 * aL ^ 2 - 2840 * aL + K) +
              (y - aL) * (1002 * aU ^ 2 - 2840 * aU + K) -
              (aU - aL) * (1002 * y ^ 2 - 2840 * y + K) =
              1002 * (aU - aL) * (y - aL) * (aU - y) := by ring
          have hle0 : (aU - aL) * (1002 * y ^ 2 - 2840 * y + K) ≤ 0 := by linarith only [hid, hnn, h1', h2']
          exact nonpos_of_mul_nonpos_right hle0 hpos
      exact hquad_conv sL sU x (1000 * (((m : ℝ) ^ 2 - 3 * (D m C : ℝ)) - (An : ℝ)))
        hsL_le_x hx_le_sU hat_sL hat_sU
    rw [← hAnR]
    nlinarith only [hat_x, hKc.2.2.1, sq_nonneg x]

theorem H3_ge_9000 (n : ℕ) (hn : 9000 ≤ n) :
    (long n).card + 2 * (atLeastAverage n).card ≤ tot n := by
  have hc_all := c_in_interval_ge9000 n hn
  refine reduce_to_Hcop n (by omega) hc_all.2.2 ?_
  suffices hR : (3 : ℝ) ≤ 4 * (tot n : ℝ) - 3 * ((Hcop n (tot n)).card : ℝ) by
    have hZ : (3 : ℤ) ≤ 4 * (tot n : ℤ) - 3 * ((Hcop n (tot n)).card : ℤ) := by exact_mod_cast hR
    omega
  have hidR : 4 * (tot n : ℝ) - 3 * ((Hcop n (tot n)).card : ℝ) =
      2 * (tot n : ℝ) + 1 +
      ∑ g ∈ Icc 1 n, ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
        (((n / g : ℕ) : ℝ) ^ 2 - 3 * (D (n / g) (tot n / g ^ 2) : ℝ)) := by
    have h0 := congrArg (Int.cast (R := ℝ)) (main_comb_identity n (by omega))
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_add,
      Int.cast_one, Int.cast_sum, Int.cast_pow] at h0
    exact h0
  rw [hidR]
  let c : ℝ := (tot n : ℝ) / (n : ℝ) ^ 2
  have hnR : (9000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hc1 : 303 / 1000 ≤ c := hc_all.1
  have hc2 : c ≤ 305 / 1000 := hc_all.2.1
  -- Pointwise lower bound on each term g in Icc 1 n
  have hpoint : ∀ g ∈ Icc 1 n,
      Kc c * (n : ℝ) ^ 2 * (((ArithmeticFunction.moebius g : ℤ) : ℝ) / (g : ℝ) ^ 2) +
      2 * (n : ℝ) * (((ArithmeticFunction.moebius g : ℤ) : ℝ) / (g : ℝ)) -
      (84 / 100 : ℝ) * (n : ℝ) * ((|(ArithmeticFunction.moebius g : ℤ)| : ℝ) / (g : ℝ)) -
      2 * (if ¬ 4 ∣ g ∧ ¬ 9 ∣ g then (1 : ℝ) else 0) -
      (if g ≤ n / 25 then 30 * (if ¬ 4 ∣ g ∧ ¬ 9 ∣ g then (1 : ℝ) else 0) else 0) ≤
      ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
        (((n / g : ℕ) : ℝ) ^ 2 - 3 * (D (n / g) (tot n / g ^ 2) : ℝ)) := by
    intro g hg
    have hg1 : 1 ≤ g ∧ g ≤ n := mem_Icc.mp hg
    have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1.1
    by_cases hmu0 : ArithmeticFunction.moebius g = 0
    · simp only [hmu0, Int.cast_zero, abs_zero, zero_div, mul_zero, zero_mul, add_zero, sub_zero]
      have h1 : (0 : ℝ) ≤ 2 * (if ¬ 4 ∣ g ∧ ¬ 9 ∣ g then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      have h2 : (0 : ℝ) ≤ (if g ≤ n / 25 then 30 * (if ¬ 4 ∣ g ∧ ¬ 9 ∣ g then (1 : ℝ) else 0) else 0) := by
        split_ifs <;> norm_num
      linarith
    · have h49 : ¬ 4 ∣ g ∧ ¬ 9 ∣ g := by
        constructor
        · intro h4; exact hmu0 (moebius_eq_zero_of_sq_dvd g 2 le_rfl (by simpa using h4))
        · intro h9; exact hmu0 (moebius_eq_zero_of_sq_dvd g 3 (by decide) (by simpa using h9))
      have hmu_pm : ArithmeticFunction.moebius g = 1 ∨ ArithmeticFunction.moebius g = -1 := by
        have habs := moebius_abs_le_one g
        rw [abs_le] at habs
        omega
      let x : ℝ := (n : ℝ) / (g : ℝ)
      let m : ℕ := n / g
      let C : ℕ := tot n / g ^ 2
      have hm_le : (m : ℝ) ≤ x := by
        simp only [m, x, le_div_iff₀ hg_pos]; exact_mod_cast Nat.div_mul_le_self n g
      have hx_lt : x < (m : ℝ) + 1 := by
        have hnat : n < (m + 1) * g := by
          have := Nat.lt_div_mul_add (a := n) (b := g) (by omega)
          linarith [show (m + 1) * g = n / g * g + g by ring]
        have hR : (n : ℝ) < ((m : ℝ) + 1) * (g : ℝ) := by exact_mod_cast hnat
        simp only [x, div_lt_iff₀ hg_pos]; exact hR
      have hcx2_eq : c * x ^ 2 = (tot n : ℝ) / (g : ℝ) ^ 2 := by
        simp only [c, x]; field_simp [ne_of_gt hn_pos, ne_of_gt hg_pos]
      have hC_le : (C : ℝ) ≤ c * x ^ 2 := by
        rw [hcx2_eq, le_div_iff₀ (sq_pos_of_pos hg_pos)]
        exact_mod_cast Nat.div_mul_le_self (tot n) (g ^ 2)
      have hcx2_lt : c * x ^ 2 < (C : ℝ) + 1 := by
        have hg2pos : 0 < g ^ 2 := pow_pos (by omega) 2
        have hnat : tot n < (C + 1) * g ^ 2 := by
          have := Nat.lt_div_mul_add (a := tot n) (b := g ^ 2) hg2pos
          linarith [show (C + 1) * g ^ 2 = tot n / g ^ 2 * g ^ 2 + g ^ 2 by ring]
        have hR : (tot n : ℝ) < ((C : ℝ) + 1) * (g : ℝ) ^ 2 := by exact_mod_cast hnat
        rw [hcx2_eq, div_lt_iff₀ (sq_pos_of_pos hg_pos)]; exact hR
      have hm_pos : 1 ≤ m := Nat.div_pos hg1.2 hg1.1
      have hKc_x2 : Kc c * (n : ℝ) ^ 2 * (1 / (g : ℝ) ^ 2) = Kc c * x ^ 2 := by
        simp only [x]; field_simp [ne_of_gt hg_pos]
      by_cases hm25 : 25 ≤ m
      · have hg_le : g ≤ n / 25 := by
          have h1 : 25 * g ≤ m * g := Nat.mul_le_mul_right g hm25
          have h2 : m * g ≤ n := Nat.div_mul_le_self n g
          exact (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
        have hx25 : 25 ≤ x := by
          have : (25 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm25
          linarith
        have htb := term_bounds_ge25 x c m C hx25 hc1 hc2 hm_le hx_lt hC_le hcx2_lt
        rcases hmu_pm with h1 | hm1
        · simp only [h1, Int.cast_one, abs_one, h49, and_self, not_false_eq_true, ↓reduceIte,
            hg_le, one_mul, mul_one]
          have hkx : Kc c * (n : ℝ) ^ 2 * (1 / (g : ℝ) ^ 2) = Kc c * x ^ 2 := hKc_x2
          have h2x : 2 * (n : ℝ) * (1 / (g : ℝ)) = 2 * x := by simp only [x]; ring
          have h84x : (84 / 100 : ℝ) * (n : ℝ) * (1 / (g : ℝ)) = (84 / 100 : ℝ) * x := by simp only [x]; ring
          linarith only [htb.1, hkx, h2x, h84x]
        · simp only [hm1, Int.cast_neg, Int.cast_one, abs_neg, abs_one, h49, and_self,
            not_false_eq_true, ↓reduceIte, hg_le, neg_mul, one_mul, mul_one, neg_div]
          have hkx : Kc c * (n : ℝ) ^ 2 * -(1 / (g : ℝ) ^ 2) = -(Kc c * x ^ 2) := by
            rw [mul_neg, hKc_x2]
          have h2x : 2 * (n : ℝ) * -(1 / (g : ℝ)) = -(2 * x) := by simp only [x]; ring
          have h84x : (84 / 100 : ℝ) * (n : ℝ) * (1 / (g : ℝ)) = (84 / 100 : ℝ) * x := by simp only [x]; ring
          linarith only [htb.2, hkx, h2x, h84x]
      · have hm24 : m ≤ 24 := by omega
        have htb := term_bounds_lt25 x c m C hm_pos hm24 hc1 hc2 hm_le hx_lt hC_le hcx2_lt
        have hif_le2 : (if m ≤ 6 then (2 : ℝ) else 1) ≤ 2 := by split_ifs <;> norm_num
        have hif_le2' : (if m ≤ 6 then (2 : ℝ) else 0) ≤ 2 := by split_ifs <;> norm_num
        have h30_nn : (0 : ℝ) ≤ (if g ≤ n / 25 then (30 : ℝ) else 0) := by split_ifs <;> norm_num
        rcases hmu_pm with h1 | hm1
        · simp only [h1, Int.cast_one, abs_one, h49, and_self, not_false_eq_true, ↓reduceIte,
            one_mul, mul_one]
          have hkx : Kc c * (n : ℝ) ^ 2 * (1 / (g : ℝ) ^ 2) = Kc c * x ^ 2 := hKc_x2
          have h2x : 2 * (n : ℝ) * (1 / (g : ℝ)) = 2 * x := by simp only [x]; ring
          have h84x : (84 / 100 : ℝ) * (n : ℝ) * (1 / (g : ℝ)) = (84 / 100 : ℝ) * x := by simp only [x]; ring
          linarith only [htb.1, hkx, h2x, h84x, hif_le2, h30_nn]
        · simp only [hm1, Int.cast_neg, Int.cast_one, abs_neg, abs_one, h49, and_self,
            not_false_eq_true, ↓reduceIte, neg_mul, one_mul, mul_one, neg_div]
          have hkx : Kc c * (n : ℝ) ^ 2 * -(1 / (g : ℝ) ^ 2) = -(Kc c * x ^ 2) := by
            rw [mul_neg, hKc_x2]
          have h2x : 2 * (n : ℝ) * -(1 / (g : ℝ)) = -(2 * x) := by simp only [x]; ring
          have h84x : (84 / 100 : ℝ) * (n : ℝ) * (1 / (g : ℝ)) = (84 / 100 : ℝ) * x := by simp only [x]; ring
          linarith only [htb.2, hkx, h2x, h84x, hif_le2', h30_nn]
  have hsum_lb := Finset.sum_le_sum hpoint
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_lb
  -- Bound each of the 5 sums
  have hS1 : Kc c * (n : ℝ) ^ 2 * (6 / Real.pi ^ 2) - (1002 / 1000 : ℝ) * (n : ℝ) ≤
      Kc c * (n : ℝ) ^ 2 * (∑ g ∈ Icc 1 n, ((ArithmeticFunction.moebius g : ℤ) : ℝ) / (g : ℝ) ^ 2) := by
    have hK := Kc_linear_bounds c hc1 hc2
    have htail := moebius_sq_tail n (by omega)
    rw [abs_le] at htail
    have hKc_neg : Kc c ≤ 0 := by linarith [hK.2.2.2]
    have h1 : Kc c * (n : ℝ) ^ 2 * ((∑ g ∈ Icc 1 n, ((ArithmeticFunction.moebius g : ℤ) : ℝ) / (g : ℝ) ^ 2) -
        6 / Real.pi ^ 2) ≥ Kc c * (n : ℝ) ^ 2 * (1 / (n : ℝ)) := by
      have hnn : Kc c * (n : ℝ) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hKc_neg (sq_nonneg _)
      exact mul_le_mul_of_nonpos_left htail.2 hnn
    have h2 : Kc c * (n : ℝ) ^ 2 * (1 / (n : ℝ)) = Kc c * (n : ℝ) := by
      field_simp [ne_of_gt hn_pos]
    nlinarith [hK.2.2.1]
  have hS2 : -((4 / 3 : ℝ) * (n : ℝ) + 6) ≤
      2 * (n : ℝ) * (∑ g ∈ Icc 1 n, ((ArithmeticFunction.moebius g : ℤ) : ℝ) / (g : ℝ)) := by
    have hL := (abs_le.mp (landau_moebius_bound n (by omega))).1
    have hmul := mul_le_mul_of_nonneg_left hL (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))
    have hsimp : 2 * (n : ℝ) * -(2 / 3 + 3 / (n : ℝ)) = -((4 / 3 : ℝ) * (n : ℝ) + 6) := by
      field_simp [ne_of_gt hn_pos]; ring
    linarith
  have hS3 : (84 / 100 : ℝ) * (n : ℝ) *
      (∑ g ∈ Icc 1 n, (|(ArithmeticFunction.moebius g : ℤ)| : ℝ) / (g : ℝ)) ≤
      (84 / 100 : ℝ) * (n : ℝ) * ((16 / 25 : ℝ) * Real.log (n : ℝ) + 101 / 100) :=
    mul_le_mul_of_nonneg_left (sqfree_harmonic_bound n hn) (by positivity)
  have hS4 : 2 * (∑ g ∈ Icc 1 n, if ¬ 4 ∣ g ∧ ¬ 9 ∣ g then (1 : ℝ) else 0) ≤
      (4 / 3 : ℝ) * (n : ℝ) + 4 := by
    rw [Finset.sum_boole]
    have hcnt : (((Icc 1 n).filter fun g => ¬ 4 ∣ g ∧ ¬ 9 ∣ g).card : ℝ) ≤
        2 * ((n / 3 : ℕ) : ℝ) + 2 := by exact_mod_cast count_not_dvd4_not_dvd9 n
    have hdiv3 : 3 * ((n / 3 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 3
    linarith
  have hS5 : ∑ g ∈ Icc 1 n, (if g ≤ n / 25 then 30 * (if ¬ 4 ∣ g ∧ ¬ 9 ∣ g then (1 : ℝ) else 0) else 0) ≤
      (4 / 5 : ℝ) * (n : ℝ) + 60 := by
    have hEq : ∑ g ∈ Icc 1 n, (if g ≤ n / 25 then 30 * (if ¬ 4 ∣ g ∧ ¬ 9 ∣ g then (1 : ℝ) else 0) else 0) =
        30 * ∑ g ∈ Icc 1 (n / 25), (if ¬ 4 ∣ g ∧ ¬ 9 ∣ g then (1 : ℝ) else 0) := by
      rw [← Finset.sum_filter, ← Finset.mul_sum]
      congr 1
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext g; simp only [mem_filter, mem_Icc]; omega
    rw [hEq, Finset.sum_boole]
    have hcnt : (((Icc 1 (n / 25)).filter fun g => ¬ 4 ∣ g ∧ ¬ 9 ∣ g).card : ℝ) ≤
        2 * ((n / 25 / 3 : ℕ) : ℝ) + 2 := by exact_mod_cast count_not_dvd4_not_dvd9 (n / 25)
    have hdiv3 : 3 * ((n / 25 / 3 : ℕ) : ℝ) ≤ ((n / 25 : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_div_le (n / 25) 3
    have hdiv25 : 25 * ((n / 25 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 25
    linarith
  -- Main term: 2*tot(n) + Kc(c)*n^2*(6/pi^2) = n^2 * (2*c + 2*c0*Kc(c))
  have hmain : (132 / 100000 : ℝ) * (n : ℝ) ^ 2 - (20 / 100 : ℝ) * (n : ℝ) *
      ((8 / 25 : ℝ) * Real.log (n : ℝ) + 135 / 100) ≤
      2 * (tot n : ℝ) + Kc c * (n : ℝ) ^ 2 * (6 / Real.pi ^ 2) := by
    let c0 : ℝ := 3 / Real.pi ^ 2
    have hpi1 : (3141592 / 1000000 : ℝ) < Real.pi := by
      have hp1 := Real.pi_gt_d6
      have hnum : (3141592 / 1000000 : ℝ) = 3.141592 := by norm_num
      linarith
    have hpi2 : Real.pi < (3141593 / 1000000 : ℝ) := by
      have hp2 := Real.pi_lt_d6
      have hnum : (3141593 / 1000000 : ℝ) = 3.141593 := by norm_num
      linarith
    have hc0_lo : (303963 / 1000000 : ℝ) ≤ c0 := by
      simp only [c0, le_div_iff₀ (sq_pos_of_pos Real.pi_pos)]; nlinarith only [hpi2, Real.pi_pos]
    have hc0_hi : c0 ≤ (303964 / 1000000 : ℝ) := by
      simp only [c0, div_le_iff₀ (sq_pos_of_pos Real.pi_pos)]; nlinarith only [hpi1, Real.pi_pos]
    have hK := (Kc_linear_bounds c hc1 hc2).1
    have htot_eq : (tot n : ℝ) = c * (n : ℝ) ^ 2 := by
      simp only [c]; field_simp [ne_of_gt hn_pos]
    have htot_ub : (tot n : ℝ) - c0 * (n : ℝ) ^ 2 ≤
        (n : ℝ) * ((8 / 25 : ℝ) * Real.log (n : ℝ) + 135 / 100) := (abs_le.mp (tot_bounds n hn)).2
    have hc_ub : c - c0 ≤ ((8 / 25 : ℝ) * Real.log (n : ℝ) + 135 / 100) / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos]
      have hmul : (c - c0) * (n : ℝ) ^ 2 = (tot n : ℝ) - c0 * (n : ℝ) ^ 2 := by rw [htot_eq]; ring
      nlinarith only [hmul, htot_ub, hn_pos]
    have hcomb : 2 * (tot n : ℝ) + Kc c * (n : ℝ) ^ 2 * (6 / Real.pi ^ 2) =
        (n : ℝ) ^ 2 * (2 * c + 2 * c0 * Kc c) := by
      rw [htot_eq]; simp only [c0]; ring
    rw [hcomb]
    have hlin : (176 / 1000 : ℝ) * c0 + (2 - (714444 / 100000 : ℝ) * c0) * c ≤
        2 * c + 2 * c0 * Kc c := by nlinarith only [hK, hc0_lo]
    have hslope_neg : (2 - (714444 / 100000 : ℝ) * c0) ∈ Set.Icc (-(20 / 100 : ℝ)) 0 := by
      constructor <;> linarith only [hc0_lo, hc0_hi]
    have hval_c0 : (132 / 100000 : ℝ) ≤ (176 / 1000 : ℝ) * c0 + (2 - (714444 / 100000 : ℝ) * c0) * c0 := by
      have hprod : 0 ≤ (c0 - 303963 / 1000000) * (303964 / 1000000 - c0) :=
        mul_nonneg (sub_nonneg.mpr hc0_lo) (sub_nonneg.mpr hc0_hi)
      nlinarith only [hc0_lo, hc0_hi, hprod]
    have hdiff : (2 - (714444 / 100000 : ℝ) * c0) * (c - c0) ≥
        -(20 / 100 : ℝ) * (((8 / 25 : ℝ) * Real.log (n : ℝ) + 135 / 100) / (n : ℝ)) := by
      by_cases hcc : c ≤ c0
      · have h1 : 0 ≤ (2 - (714444 / 100000 : ℝ) * c0) * (c - c0) :=
          mul_nonneg_of_nonpos_of_nonpos hslope_neg.2 (by linarith only [hcc])
        have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith only [hnR])
        have h2 : 0 ≤ ((8 / 25 : ℝ) * Real.log (n : ℝ) + 135 / 100) / (n : ℝ) := by positivity
        linarith only [h1, h2]
      · have h1 : 0 ≤ c - c0 := by linarith only [hcc]
        have h2 : -(20 / 100 : ℝ) * (c - c0) ≤ (2 - (714444 / 100000 : ℝ) * c0) * (c - c0) :=
          mul_le_mul_of_nonneg_right hslope_neg.1 h1
        linarith only [h2, hc_ub]
    have hmult : (n : ℝ) ^ 2 * (((8 / 25 : ℝ) * Real.log (n : ℝ) + 135 / 100) / (n : ℝ)) =
        (n : ℝ) * ((8 / 25 : ℝ) * Real.log (n : ℝ) + 135 / 100) := by
      field_simp [ne_of_gt hn_pos]
    have hfin : (132 / 100000 : ℝ) - (20 / 100 : ℝ) * (((8 / 25 : ℝ) * Real.log (n : ℝ) + 135 / 100) / (n : ℝ)) ≤
        2 * c + 2 * c0 * Kc c := by
      have hsplit : (176 / 1000 : ℝ) * c0 + (2 - (714444 / 100000 : ℝ) * c0) * c =
          ((176 / 1000 : ℝ) * c0 + (2 - (714444 / 100000 : ℝ) * c0) * c0) +
          (2 - (714444 / 100000 : ℝ) * c0) * (c - c0) := by ring
      linarith only [hlin, hsplit, hval_c0, hdiff]
    have hmul_n2 := mul_le_mul_of_nonneg_left hfin (sq_nonneg (n : ℝ))
    linarith only [hmul_n2, hmult]
  have hlog := log_le_linear_9000 n hn
  have hlog_n : (n : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) * (811 / 100 + (n : ℝ) / 9000) :=
    mul_le_mul_of_nonneg_left hlog (le_of_lt hn_pos)
  nlinarith only [hnR, hsum_lb, hS1, hS2, hS3, hS4, hS5, hmain, hlog_n]

/-! ### Part 3: Depth-4 Nat Segment Tree (Node4), fast prime-factor Row table, hyperbola & Mertens-interval checker -/

structure Vec10 (α : Type) where
  v0 : α
  v1 : α
  v2 : α
  v3 : α
  v4 : α
  v5 : α
  v6 : α
  v7 : α
  v8 : α
  v9 : α

def Vec10.get {α : Type} (v : Vec10 α) (i : ℕ) : α :=
  match i with
  | 0 => v.v0
  | 1 => v.v1
  | 2 => v.v2
  | 3 => v.v3
  | 4 => v.v4
  | 5 => v.v5
  | 6 => v.v6
  | 7 => v.v7
  | 8 => v.v8
  | _ => v.v9

def SCALE : ℕ := 1000000000

def P_ALL : ℕ := 2305567963945518424753102147331756070

def findSpf (k : ℕ) : ℕ :=
  if k % 2 == 0 then 2
  else if k % 3 == 0 then 3
  else if k % 5 == 0 then 5
  else if k % 7 == 0 then 7
  else if Nat.gcd k P_ALL == 1 then k
  else if k % 11 == 0 then 11
  else if k % 13 == 0 then 13
  else if k % 17 == 0 then 17
  else if k % 19 == 0 then 19
  else if k % 23 == 0 then 23
  else if k % 29 == 0 then 29
  else if k % 31 == 0 then 31
  else if k % 37 == 0 then 37
  else if k % 41 == 0 then 41
  else if k % 43 == 0 then 43
  else if k % 47 == 0 then 47
  else if k % 53 == 0 then 53
  else if k % 59 == 0 then 59
  else if k % 61 == 0 then 61
  else if k % 67 == 0 then 67
  else if k % 71 == 0 then 71
  else if k % 73 == 0 then 73
  else if k % 79 == 0 then 79
  else if k % 83 == 0 then 83
  else if k % 89 == 0 then 89
  else if k % 97 == 0 then 97
  else k

lemma prime_le_97_dvd_P_ALL (q : ℕ) (hq : q ≤ 97) (hp : Nat.Prime q) : q ∣ P_ALL := by
  have hchk : ∀ n : Fin 98, Nat.Prime n.1 → n.1 ∣ P_ALL := by decide
  exact hchk ⟨q, by omega⟩ hp

lemma prime_le_97_cases (q : ℕ) (hq : q ≤ 97) (hp : Nat.Prime q) :
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 ∨ q = 23 ∨
    q = 29 ∨ q = 31 ∨ q = 37 ∨ q = 41 ∨ q = 43 ∨ q = 47 ∨ q = 53 ∨ q = 59 ∨ q = 61 ∨
    q = 67 ∨ q = 71 ∨ q = 73 ∨ q = 79 ∨ q = 83 ∨ q = 89 ∨ q = 97 := by
  have hchk : ∀ n : Fin 98, Nat.Prime n.1 →
      n.1 = 2 ∨ n.1 = 3 ∨ n.1 = 5 ∨ n.1 = 7 ∨ n.1 = 11 ∨ n.1 = 13 ∨ n.1 = 17 ∨ n.1 = 19 ∨
      n.1 = 23 ∨ n.1 = 29 ∨ n.1 = 31 ∨ n.1 = 37 ∨ n.1 = 41 ∨ n.1 = 43 ∨ n.1 = 47 ∨ n.1 = 53 ∨
      n.1 = 59 ∨ n.1 = 61 ∨ n.1 = 67 ∨ n.1 = 71 ∨ n.1 = 73 ∨ n.1 = 79 ∨ n.1 = 83 ∨ n.1 = 89 ∨
      n.1 = 97 := by decide
  exact hchk ⟨q, by omega⟩ hp

lemma if_mod_spec {p k e : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k)
    (he : k % p ≠ 0 → Nat.Prime e ∧ e ∣ k ∧ e ≤ k) :
    Nat.Prime (if k % p == 0 then p else e) ∧
    (if k % p == 0 then p else e) ∣ k ∧
    (if k % p == 0 then p else e) ≤ k := by
  by_cases hm : k % p = 0
  · rw [if_pos (beq_iff_eq.mpr hm)]
    have hd := Nat.dvd_of_mod_eq_zero hm
    exact ⟨hp, hd, Nat.le_of_dvd (by omega) hd⟩
  · rw [if_neg (by rw [beq_iff_eq]; exact hm)]
    exact he hm

lemma findSpf_spec (k : ℕ) (hk2 : 2 ≤ k) (hk9000 : k ≤ 9000) :
    Nat.Prime (findSpf k) ∧ findSpf k ∣ k ∧ findSpf k ≤ k := by
  unfold findSpf
  refine if_mod_spec (by norm_num) (by omega) fun h2 => ?_
  refine if_mod_spec (by norm_num) (by omega) fun h3 => ?_
  refine if_mod_spec (by norm_num) (by omega) fun h5 => ?_
  refine if_mod_spec (by norm_num) (by omega) fun h7 => ?_
  by_cases hg : Nat.gcd k P_ALL = 1
  · rw [if_pos (beq_iff_eq.mpr hg)]
    refine ⟨?_, dvd_rfl, le_rfl⟩
    by_contra hnp
    have hmf := Nat.minFac_prime (by omega : k ≠ 1)
    have hdvd : k.minFac ∣ k := Nat.minFac_dvd k
    have hsq : k.minFac ^ 2 ≤ k := Nat.minFac_sq_le_self (by omega) hnp
    have hle97 : k.minFac ≤ 97 := by nlinarith only [hsq, hk9000]
    have hdP : k.minFac ∣ P_ALL := prime_le_97_dvd_P_ALL k.minFac hle97 hmf
    have hdg : k.minFac ∣ Nat.gcd k P_ALL := Nat.dvd_gcd hdvd hdP
    rw [hg] at hdg
    exact hmf.not_dvd_one hdg
  · rw [if_neg (by rw [beq_iff_eq]; exact hg)]
    refine if_mod_spec (by norm_num) (by omega) fun h11 => ?_
    refine if_mod_spec (by norm_num) (by omega) fun h13 => ?_
    refine if_mod_spec (by norm_num) (by omega) fun h17 => ?_
    refine if_mod_spec (by norm_num) (by omega) fun h19 => ?_
    refine if_mod_spec (by norm_num) (by omega) fun h23 => ?_
    refine if_mod_spec (by norm_num) (by omega) fun h29 => ?_
    refine if_mod_spec (by norm_num) (by omega) fun h31 => ?_
    refine if_mod_spec (by norm_num) (by omega) fun h37 => ?_
    refine if_mod_spec (by norm_num) (by omega) fun h41 => ?_
    refine if_mod_spec (by norm_num) (by omega) fun h43 => ?_
    refine if_mod_spec (by norm_num) (by omega) fun h47 => ?_
    refine if_mod_spec (by norm_num) (by omega) fun h53 => ?_
    refine if_mod_spec (by norm_num) (by omega) fun h59 => ?_
    refine if_mod_spec (by norm_num) (by omega) fun h61 => ?_
    refine if_mod_spec (by norm_num) (by omega) fun h67 => ?_
    refine if_mod_spec (by norm_num) (by omega) fun h71 => ?_
    refine if_mod_spec (by norm_num) (by omega) fun h73 => ?_
    refine if_mod_spec (by norm_num) (by omega) fun h79 => ?_
    refine if_mod_spec (by norm_num) (by omega) fun h83 => ?_
    refine if_mod_spec (by norm_num) (by omega) fun h89 => ?_
    refine if_mod_spec (by norm_num) (by omega) fun h97 => ?_
    refine ⟨?_, dvd_rfl, le_rfl⟩
    by_contra hnp
    have hmf := Nat.minFac_prime (by omega : k ≠ 1)
    have hdvd : k.minFac ∣ k := Nat.minFac_dvd k
    have hsq : k.minFac ^ 2 ≤ k := Nat.minFac_sq_le_self (by omega) hnp
    have hle97 : k.minFac ≤ 97 := by nlinarith only [hsq, hk9000]
    have hmem := prime_le_97_cases k.minFac hle97 hmf
    have hmod : k % k.minFac = 0 := Nat.mod_eq_zero_of_dvd hdvd
    generalize k.minFac = q at hmem hmod
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction

def phiMuRec : ℕ → ℕ → ℕ
  | _, 0 => 0
  | _, 1 => 5
  | 0, _ => 0
  | fuel + 1, k =>
    let p := findSpf k
    if p == k then (k - 1) * 4 + 2
    else
      let q := k / p
      let cq := phiMuRec fuel q
      let phq := cq / 4
      let tq := cq % 4
      if q % p == 0 then (p * phq) * 4
      else ((p - 1) * phq) * 4 + (if tq == 0 then 0 else 3 - tq)

def muTag (m : ℤ) : ℕ :=
  if m = 1 then 1 else if m = -1 then 2 else 0

lemma muTag_lt_four (m : ℤ) : muTag m < 4 := by
  unfold muTag; split_ifs <;> omega

lemma phiMuRec_spec (fuel k : ℕ) (hk1 : 1 ≤ k) (hk9000 : k ≤ 9000) (hfuel : k < 2 ^ fuel) :
    phiMuRec fuel k = Nat.totient k * 4 + muTag (ArithmeticFunction.moebius k : ℤ) := by
  induction fuel generalizing k with
  | zero => simp at hfuel; omega
  | succ f ih =>
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · simp [phiMuRec, muTag, ArithmeticFunction.moebius_apply_one]
    · have hmatch : phiMuRec (f + 1) k =
          let p := findSpf k
          if p == k then (k - 1) * 4 + 2
          else
            let q := k / p
            let cq := phiMuRec f q
            let phq := cq / 4
            let tq := cq % 4
            if q % p == 0 then (p * phq) * 4
            else ((p - 1) * phq) * 4 + (if tq == 0 then 0 else 3 - tq) := by
        cases k with
        | zero => omega
        | succ k' =>
          cases k' with
          | zero => omega
          | succ k'' => rfl
      rw [hmatch]
      dsimp only
      have hspf := findSpf_spec k hk2 hk9000
      set p := findSpf k
      have hp_prime : Nat.Prime p := hspf.1
      have hp_dvd : p ∣ k := hspf.2.1
      have hp_le : p ≤ k := hspf.2.2
      have hp2 : 2 ≤ p := hp_prime.two_le
      by_cases hpk : p = k
      · rw [if_pos (beq_iff_eq.mpr hpk)]
        have hkp : Nat.Prime k := hpk ▸ hp_prime
        rw [Nat.totient_prime hkp, ArithmeticFunction.moebius_apply_prime hkp]
        simp [muTag]
      · rw [if_neg (by rw [beq_iff_eq]; exact hpk)]
        set q := k / p
        have hmul : p * q = k := Nat.mul_div_cancel' hp_dvd
        have hq1 : 1 ≤ q := Nat.div_pos hp_le (by omega)
        have hq_lt : q < 2 ^ f := by
          have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
          nlinarith only [hp2, hmul, hfuel, hpow]
        have hq9000 : q ≤ 9000 := by
          have : q ≤ k := Nat.div_le_self k p; omega
        have hcq := ih q hq1 hq9000 hq_lt
        have hlt4 := muTag_lt_four (ArithmeticFunction.moebius q : ℤ)
        have hphq : phiMuRec f q / 4 = Nat.totient q := by rw [hcq]; omega
        have htq : phiMuRec f q % 4 = muTag (ArithmeticFunction.moebius q : ℤ) := by rw [hcq]; omega
        rw [hphq, htq]
        by_cases hqp : q % p = 0
        · rw [if_pos (beq_iff_eq.mpr hqp)]
          have hdq : p ∣ q := Nat.dvd_of_mod_eq_zero hqp
          have hp2k : p ^ 2 ∣ k := by
            obtain ⟨c, hc⟩ := hdq
            refine ⟨c, ?_⟩
            calc k = p * q := hmul.symm
              _ = p * (p * c) := by rw [hc]
              _ = p ^ 2 * c := by ring
          rw [← hmul, Nat.totient_mul_of_prime_of_dvd hp_prime hdq, hmul,
            moebius_eq_zero_of_sq_dvd k p hp2 hp2k]
          simp [muTag]
        · rw [if_neg (by rw [beq_iff_eq]; exact hqp)]
          have hndq : ¬ p ∣ q := fun hd => hqp (Nat.mod_eq_zero_of_dvd hd)
          have hcop : p.Coprime q := hp_prime.coprime_iff_not_dvd.mpr hndq
          rw [← hmul, Nat.totient_mul hcop, Nat.totient_prime hp_prime,
            ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
            ArithmeticFunction.moebius_apply_prime hp_prime]
          have habs := moebius_abs_le_one q
          rw [abs_le] at habs
          have hcases : (ArithmeticFunction.moebius q : ℤ) = 1 ∨
              (ArithmeticFunction.moebius q : ℤ) = -1 ∨
              (ArithmeticFunction.moebius q : ℤ) = 0 := by omega
          rcases hcases with h1 | hm1 | h0
          · simp [h1, muTag]
          · simp [hm1, muTag]
          · simp [h0, muTag]

def muOf (k : ℕ) : ℤ :=
  let t := phiMuRec 14 k % 4
  if t == 1 then 1 else if t == 2 then -1 else 0

lemma muOf_eq (k : ℕ) (hk1 : 1 ≤ k) (hk9000 : k ≤ 9000) :
    muOf k = (ArithmeticFunction.moebius k : ℤ) := by
  unfold muOf
  have hspec := phiMuRec_spec 14 k hk1 hk9000 (by omega)
  have hlt4 := muTag_lt_four (ArithmeticFunction.moebius k : ℤ)
  have hmod : phiMuRec 14 k % 4 = muTag (ArithmeticFunction.moebius k : ℤ) := by rw [hspec]; omega
  rw [hmod]
  have habs := moebius_abs_le_one k
  rw [abs_le] at habs
  have hcases : (ArithmeticFunction.moebius k : ℤ) = 1 ∨
      (ArithmeticFunction.moebius k : ℤ) = -1 ∨
      (ArithmeticFunction.moebius k : ℤ) = 0 := by omega
  rcases hcases with h1 | hm1 | h0
  · simp [h1, muTag]
  · simp [hm1, muTag]
  · simp [h0, muTag]

abbrev NRow := ℕ

def B44 : ℕ := 17592186044416
def MASK44 : ℕ := 17592186044415
def L1 : ℕ := 17592186044416
def L2 : ℕ := 309485009821345068724781056
def L3 : ℕ := 5444517870735015415413993718908291383296
def L4 : ℕ := 95780971304118053647396689196894323976171195136475136
def L5 : ℕ := 1684996666696914987166688442938726917102321526408785780068975640576
def L6 : ℕ := 29642774844752946028434172162224104410437116074403984394101141506025761187823616
def L7 : ℕ := 521481209941628438084722096232800809229175908778479680162851955034721612739414196782949728256
def L8 : ℕ := 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218496
def L9 : ℕ := 161390617380431786853494948250188242145606612051826469551916209783790476376052574664352834580008614464743948248296718336
def L10 : ℕ := 2839213766779714416208296124562517712318911565184836172974571090549372219192960637992933791850638927971728600024477257552869537611776

def NRow.zero : NRow := 0
def NRow.add (a b : NRow) : NRow := a + b
def NRow.tot (r : NRow) : ℕ := r &&& MASK44
def NRow.pcp (r : NRow) : ℕ := (r >>> 44) &&& MASK44
def NRow.pcm (r : NRow) : ℕ := (r >>> 88) &&& MASK44
def NRow.p2pLo (r : NRow) : ℕ := (r >>> 132) &&& MASK44
def NRow.p2pHi (r : NRow) : ℕ := (r >>> 176) &&& MASK44
def NRow.p2mLo (r : NRow) : ℕ := (r >>> 220) &&& MASK44
def NRow.p2mHi (r : NRow) : ℕ := (r >>> 264) &&& MASK44
def NRow.pspLo (r : NRow) : ℕ := (r >>> 308) &&& MASK44
def NRow.pspHi (r : NRow) : ℕ := (r >>> 352) &&& MASK44
def NRow.psmLo (r : NRow) : ℕ := (r >>> 396) &&& MASK44
def NRow.psmHi (r : NRow) : ℕ := (r >>> 440) &&& MASK44

def pack11 (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 : ℕ) : ℕ :=
  f0 + B44 * (f1 + B44 * (f2 + B44 * (f3 + B44 * (f4 + B44 * (f5 + B44 * (f6 + B44 * (f7 + B44 * (f8 + B44 * (f9 + B44 * f10)))))))))

lemma pack11_add (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 : ℕ) :
    pack11 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 + pack11 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 =
    pack11 (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) (a4 + b4) (a5 + b5) (a6 + b6) (a7 + b7) (a8 + b8) (a9 + b9) (a10 + b10) := by
  unfold pack11; ring

lemma and_MASK44_eq_mod (x : ℕ) : x &&& MASK44 = x % B44 := by
  have h1 : MASK44 = 2 ^ 44 - 1 := by decide
  have h2 : B44 = 2 ^ 44 := by decide
  rw [h1, h2, Nat.and_two_pow_sub_one_eq_mod]

lemma shr_44_eq_div (x j : ℕ) : x >>> (44 * j) = x / B44 ^ j := by
  rw [Nat.shiftRight_eq_div_pow, show B44 = 2 ^ 44 by decide, ← pow_mul]

lemma div_B44_step {a b : ℕ} (ha : a < B44) :
    (a + B44 * b) % B44 = a ∧ (a + B44 * b) / B44 = b := by
  have hpos : 0 < B44 := by decide
  exact ⟨by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha],
    by rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt ha, zero_add]⟩

lemma pack11_lanes {f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 : ℕ}
    (h0 : f0 < B44) (h1 : f1 < B44) (h2 : f2 < B44) (h3 : f3 < B44) (h4 : f4 < B44)
    (h5 : f5 < B44) (h6 : f6 < B44) (h7 : f7 < B44) (h8 : f8 < B44) (h9 : f9 < B44) (h10 : f10 < B44) :
    let r : NRow := pack11 f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10
    NRow.tot r = f0 ∧ NRow.pcp r = f1 ∧ NRow.pcm r = f2 ∧ NRow.p2pLo r = f3 ∧ NRow.p2pHi r = f4 ∧
    NRow.p2mLo r = f5 ∧ NRow.p2mHi r = f6 ∧ NRow.pspLo r = f7 ∧ NRow.pspHi r = f8 ∧ NRow.psmLo r = f9 ∧ NRow.psmHi r = f10 := by
  intro r
  have s0 := div_B44_step h0 (b := f1 + B44 * (f2 + B44 * (f3 + B44 * (f4 + B44 * (f5 + B44 * (f6 + B44 * (f7 + B44 * (f8 + B44 * (f9 + B44 * f10)))))))))
  have s1 := div_B44_step h1 (b := f2 + B44 * (f3 + B44 * (f4 + B44 * (f5 + B44 * (f6 + B44 * (f7 + B44 * (f8 + B44 * (f9 + B44 * f10))))))))
  have s2 := div_B44_step h2 (b := f3 + B44 * (f4 + B44 * (f5 + B44 * (f6 + B44 * (f7 + B44 * (f8 + B44 * (f9 + B44 * f10)))))))
  have s3 := div_B44_step h3 (b := f4 + B44 * (f5 + B44 * (f6 + B44 * (f7 + B44 * (f8 + B44 * (f9 + B44 * f10))))))
  have s4 := div_B44_step h4 (b := f5 + B44 * (f6 + B44 * (f7 + B44 * (f8 + B44 * (f9 + B44 * f10)))))
  have s5 := div_B44_step h5 (b := f6 + B44 * (f7 + B44 * (f8 + B44 * (f9 + B44 * f10))))
  have s6 := div_B44_step h6 (b := f7 + B44 * (f8 + B44 * (f9 + B44 * f10)))
  have s7 := div_B44_step h7 (b := f8 + B44 * (f9 + B44 * f10))
  have s8 := div_B44_step h8 (b := f9 + B44 * f10)
  have s9 := div_B44_step h9 (b := f10)
  have hdiv : ∀ (x : ℕ) (k : ℕ), x / B44 ^ (k + 1) = (x / B44 ^ k) / B44 := fun x k => by
    rw [pow_succ, Nat.div_div_eq_div_mul]
  have d1 : r / B44 ^ 1 = f1 + B44 * (f2 + B44 * (f3 + B44 * (f4 + B44 * (f5 + B44 * (f6 + B44 * (f7 + B44 * (f8 + B44 * (f9 + B44 * f10)))))))) := by rw [pow_one]; exact s0.2
  have d2 : r / B44 ^ 2 = f2 + B44 * (f3 + B44 * (f4 + B44 * (f5 + B44 * (f6 + B44 * (f7 + B44 * (f8 + B44 * (f9 + B44 * f10))))))) := by rw [hdiv r 1, d1]; exact s1.2
  have d3 : r / B44 ^ 3 = f3 + B44 * (f4 + B44 * (f5 + B44 * (f6 + B44 * (f7 + B44 * (f8 + B44 * (f9 + B44 * f10)))))) := by rw [hdiv r 2, d2]; exact s2.2
  have d4 : r / B44 ^ 4 = f4 + B44 * (f5 + B44 * (f6 + B44 * (f7 + B44 * (f8 + B44 * (f9 + B44 * f10))))) := by rw [hdiv r 3, d3]; exact s3.2
  have d5 : r / B44 ^ 5 = f5 + B44 * (f6 + B44 * (f7 + B44 * (f8 + B44 * (f9 + B44 * f10)))) := by rw [hdiv r 4, d4]; exact s4.2
  have d6 : r / B44 ^ 6 = f6 + B44 * (f7 + B44 * (f8 + B44 * (f9 + B44 * f10))) := by rw [hdiv r 5, d5]; exact s5.2
  have d7 : r / B44 ^ 7 = f7 + B44 * (f8 + B44 * (f9 + B44 * f10)) := by rw [hdiv r 6, d6]; exact s6.2
  have d8 : r / B44 ^ 8 = f8 + B44 * (f9 + B44 * f10) := by rw [hdiv r 7, d7]; exact s7.2
  have d9 : r / B44 ^ 9 = f9 + B44 * f10 := by rw [hdiv r 8, d8]; exact s8.2
  have d10 : r / B44 ^ 10 = f10 := by rw [hdiv r 9, d9]; exact s9.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold NRow.tot; rw [and_MASK44_eq_mod]; exact s0.1
  · unfold NRow.pcp; rw [and_MASK44_eq_mod, show (44 : ℕ) = 44 * 1 by rfl, shr_44_eq_div, d1]; exact s1.1
  · unfold NRow.pcm; rw [and_MASK44_eq_mod, show (88 : ℕ) = 44 * 2 by rfl, shr_44_eq_div, d2]; exact s2.1
  · unfold NRow.p2pLo; rw [and_MASK44_eq_mod, show (132 : ℕ) = 44 * 3 by rfl, shr_44_eq_div, d3]; exact s3.1
  · unfold NRow.p2pHi; rw [and_MASK44_eq_mod, show (176 : ℕ) = 44 * 4 by rfl, shr_44_eq_div, d4]; exact s4.1
  · unfold NRow.p2mLo; rw [and_MASK44_eq_mod, show (220 : ℕ) = 44 * 5 by rfl, shr_44_eq_div, d5]; exact s5.1
  · unfold NRow.p2mHi; rw [and_MASK44_eq_mod, show (264 : ℕ) = 44 * 6 by rfl, shr_44_eq_div, d6]; exact s6.1
  · unfold NRow.pspLo; rw [and_MASK44_eq_mod, show (308 : ℕ) = 44 * 7 by rfl, shr_44_eq_div, d7]; exact s7.1
  · unfold NRow.pspHi; rw [and_MASK44_eq_mod, show (352 : ℕ) = 44 * 8 by rfl, shr_44_eq_div, d8]; exact s8.1
  · unfold NRow.psmLo; rw [and_MASK44_eq_mod, show (396 : ℕ) = 44 * 9 by rfl, shr_44_eq_div, d9]; exact s9.1
  · unfold NRow.psmHi; rw [and_MASK44_eq_mod, show (440 : ℕ) = 44 * 10 by rfl, shr_44_eq_div, d10, Nat.mod_eq_of_lt h10]

def leafRow (k : ℕ) : NRow :=
  if k == 0 then 0
  else
    let c := phiMuRec 14 k
    let ph := c / 4
    let tag := c % 4
    if tag == 1 then
      let q2 := SCALE / (k * k)
      let h2 := q2 + (if SCALE % (k * k) == 0 then 0 else 1)
      let q1 := SCALE / k
      let h1 := q1 + (if SCALE % k == 0 then 0 else 1)
      ph + L1 + q2 * L3 + h2 * L4 + q1 * L7 + h1 * L8
    else if tag == 2 then
      let q2 := SCALE / (k * k)
      let h2 := q2 + (if SCALE % (k * k) == 0 then 0 else 1)
      let q1 := SCALE / k
      let h1 := q1 + (if SCALE % k == 0 then 0 else 1)
      ph + L2 + q2 * L5 + h2 * L6 + q1 * L9 + h1 * L10
    else ph

def mkPrefix10V (v : Vec10 NRow) : Vec10 NRow :=
  let a0 := v.v0
  let a1 := a0.add v.v1
  let a2 := a1.add v.v2
  let a3 := a2.add v.v3
  let a4 := a3.add v.v4
  let a5 := a4.add v.v5
  let a6 := a5.add v.v6
  let a7 := a6.add v.v7
  let a8 := a7.add v.v8
  let a9 := a8.add v.v9
  ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩

structure Node1 where
  p : Vec10 NRow

def mkLeaf10 (f : ℕ → NRow) (base : ℕ) : Node1 :=
  ⟨mkPrefix10V ⟨f base, f (base + 1), f (base + 2), f (base + 3), f (base + 4),
    f (base + 5), f (base + 6), f (base + 7), f (base + 8), f (base + 9)⟩⟩

def makeNode1 (base : ℕ) : Node1 := mkLeaf10 leafRow base

structure Node (Ch : Type) where
  ch : Vec10 Ch
  p  : Vec10 NRow

def mkNode {Ch : Type} (mk : ℕ → Ch) (getTot : Ch → NRow) (step base : ℕ) : Node Ch :=
  let c0 := mk base
  let c1 := mk (base + step)
  let c2 := mk (base + 2 * step)
  let c3 := mk (base + 3 * step)
  let c4 := mk (base + 4 * step)
  let c5 := mk (base + 5 * step)
  let c6 := mk (base + 6 * step)
  let c7 := mk (base + 7 * step)
  let c8 := mk (base + 8 * step)
  let c9 := mk (base + 9 * step)
  ⟨⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩,
   mkPrefix10V ⟨getTot c0, getTot c1, getTot c2, getTot c3, getTot c4,
                getTot c5, getTot c6, getTot c7, getTot c8, getTot c9⟩⟩

def mkNode9 {Ch : Type} (mk : ℕ → Ch) (getTot : Ch → NRow) (step base : ℕ) : Node Ch :=
  let c0 := mk base
  let c1 := mk (base + step)
  let c2 := mk (base + 2 * step)
  let c3 := mk (base + 3 * step)
  let c4 := mk (base + 4 * step)
  let c5 := mk (base + 5 * step)
  let c6 := mk (base + 6 * step)
  let c7 := mk (base + 7 * step)
  let c8 := mk (base + 8 * step)
  ⟨⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c0⟩,
   mkPrefix10V ⟨getTot c0, getTot c1, getTot c2, getTot c3, getTot c4,
                getTot c5, getTot c6, getTot c7, getTot c8, getTot c0⟩⟩

abbrev Node2 := Node Node1
def makeNode2 (base : ℕ) : Node2 := mkNode makeNode1 (fun c => c.p.v9) 10 base

abbrev Node3 := Node Node2
def makeNode3 (base : ℕ) : Node3 := mkNode makeNode2 (fun c => c.p.v9) 100 base

abbrev Node4 := Node Node3
def makeNode4 (base : ℕ) : Node4 := mkNode9 makeNode3 (fun c => c.p.v9) 1000 base

def Node4.prefixRow (t : Node4) (k : ℕ) : NRow :=
  let d3 := k / 1000
  let d2 := (k / 100) % 10
  let d1 := (k / 10) % 10
  let d0 := k % 10
  let n3 := Vec10.get t.ch d3
  let n2 := Vec10.get n3.ch d2
  let n1 := Vec10.get n2.ch d1
  let r0 := Vec10.get n1.p d0
  let r1 := if d1 == 0 then r0 else (Vec10.get n2.p (d1 - 1)).add r0
  let r2 := if d2 == 0 then r1 else (Vec10.get n3.p (d2 - 1)).add r1
  if d3 == 0 then r2 else (Vec10.get t.p (d3 - 1)).add r2

def segTable : Node4 := makeNode4 0

structure Row where
  tot : ℕ
  mert : ℤ
  pmu2Lo : ℤ
  pmu2Hi : ℤ
  pspLo : ℤ
  pspHi : ℤ
  psmLo : ℤ
  psmHi : ℤ
  pcp : ℤ
  pcm : ℤ

def getRow (t : Node4) (k : ℕ) : Row :=
  let r := t.prefixRow k
  { tot := r.tot,
    mert := (r.pcp : ℤ) - (r.pcm : ℤ),
    pmu2Lo := (r.p2pLo : ℤ) - (r.p2mHi : ℤ),
    pmu2Hi := (r.p2pHi : ℤ) - (r.p2mLo : ℤ),
    pspLo := (r.pspLo : ℤ), pspHi := (r.pspHi : ℤ),
    psmLo := (r.psmLo : ℤ), psmHi := (r.psmHi : ℤ),
    pcp := (r.pcp : ℤ), pcm := (r.pcm : ℤ) }

def NRowSpec (lo hi : ℕ) (r : NRow) : Prop :=
  r.tot = ∑ g ∈ Ico lo hi, (if 1 ≤ g then Nat.totient g else 0) ∧
  r.pcp = ∑ g ∈ Ico lo hi, (if 1 ≤ g ∧ ArithmeticFunction.moebius g = 1 then 1 else 0) ∧
  r.pcm = ∑ g ∈ Ico lo hi, (if 1 ≤ g ∧ ArithmeticFunction.moebius g = -1 then 1 else 0) ∧
  (r.p2pLo : ℝ) / (SCALE : ℝ) ≤ ∑ g ∈ Ico lo hi, (if 1 ≤ g ∧ ArithmeticFunction.moebius g = 1 then (1 : ℝ) / (g : ℝ) ^ 2 else 0) ∧
  ∑ g ∈ Ico lo hi, (if 1 ≤ g ∧ ArithmeticFunction.moebius g = 1 then (1 : ℝ) / (g : ℝ) ^ 2 else 0) ≤ (r.p2pHi : ℝ) / (SCALE : ℝ) ∧
  (r.p2mLo : ℝ) / (SCALE : ℝ) ≤ ∑ g ∈ Ico lo hi, (if 1 ≤ g ∧ ArithmeticFunction.moebius g = -1 then (1 : ℝ) / (g : ℝ) ^ 2 else 0) ∧
  ∑ g ∈ Ico lo hi, (if 1 ≤ g ∧ ArithmeticFunction.moebius g = -1 then (1 : ℝ) / (g : ℝ) ^ 2 else 0) ≤ (r.p2mHi : ℝ) / (SCALE : ℝ) ∧
  (r.pspLo : ℝ) / (SCALE : ℝ) ≤ ∑ g ∈ Ico lo hi, (if 1 ≤ g ∧ ArithmeticFunction.moebius g = 1 then (1 : ℝ) / (g : ℝ) else 0) ∧
  ∑ g ∈ Ico lo hi, (if 1 ≤ g ∧ ArithmeticFunction.moebius g = 1 then (1 : ℝ) / (g : ℝ) else 0) ≤ (r.pspHi : ℝ) / (SCALE : ℝ) ∧
  (r.psmLo : ℝ) / (SCALE : ℝ) ≤ ∑ g ∈ Ico lo hi, (if 1 ≤ g ∧ ArithmeticFunction.moebius g = -1 then (1 : ℝ) / (g : ℝ) else 0) ∧
  ∑ g ∈ Ico lo hi, (if 1 ≤ g ∧ ArithmeticFunction.moebius g = -1 then (1 : ℝ) / (g : ℝ) else 0) ≤ (r.psmHi : ℝ) / (SCALE : ℝ) ∧
  r = pack11 r.tot r.pcp r.pcm r.p2pLo r.p2pHi r.p2mLo r.p2mHi r.pspLo r.pspHi r.psmLo r.psmHi ∧
  hi ≤ 9001 ∧
  r.tot ≤ (hi - lo) * (SCALE + 1) ∧ r.pcp ≤ (hi - lo) * (SCALE + 1) ∧ r.pcm ≤ (hi - lo) * (SCALE + 1) ∧
  r.p2pLo ≤ (hi - lo) * (SCALE + 1) ∧ r.p2pHi ≤ (hi - lo) * (SCALE + 1) ∧
  r.p2mLo ≤ (hi - lo) * (SCALE + 1) ∧ r.p2mHi ≤ (hi - lo) * (SCALE + 1) ∧
  r.pspLo ≤ (hi - lo) * (SCALE + 1) ∧ r.pspHi ≤ (hi - lo) * (SCALE + 1) ∧
  r.psmLo ≤ (hi - lo) * (SCALE + 1) ∧ r.psmHi ≤ (hi - lo) * (SCALE + 1)

lemma scale_div_bounds_nat (d : ℕ) (hd : 1 ≤ d) :
    ((SCALE / d : ℕ) : ℝ) / (SCALE : ℝ) ≤ (1 : ℝ) / (d : ℝ) ∧
    (1 : ℝ) / (d : ℝ) ≤ ((SCALE / d + (if SCALE % d == 0 then 0 else 1) : ℕ) : ℝ) / (SCALE : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hS_pos : (0 : ℝ) < (SCALE : ℝ) := by norm_num [SCALE]
  constructor
  · rw [div_le_div_iff₀ hS_pos hd_pos, one_mul]
    exact_mod_cast Nat.div_mul_le_self SCALE d
  · rw [div_le_div_iff₀ hd_pos hS_pos, one_mul]
    by_cases hrem : SCALE % d = 0
    · simp only [hrem, beq_self_eq_true, ↓reduceIte, add_zero]
      have hEq : SCALE / d * d = SCALE := by
        have := Nat.div_add_mod SCALE d
        rw [hrem, add_zero, Nat.mul_comm] at this
        exact this
      have hEqR : ((SCALE / d : ℕ) : ℝ) * (d : ℝ) = (SCALE : ℝ) := by exact_mod_cast hEq
      linarith
    · simp only [beq_iff_eq, hrem, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      have hlt : SCALE < (SCALE / d + 1) * d := by
        have := Nat.lt_div_mul_add (a := SCALE) (b := d) (by omega)
        linarith [show (SCALE / d + 1) * d = SCALE / d * d + d by ring]
      have hltR : (SCALE : ℝ) < (((SCALE / d : ℕ) : ℝ) + 1) * (d : ℝ) := by exact_mod_cast hlt
      linarith

lemma Ico_sum_split {α : Type} [AddCommMonoid α] (f : ℕ → α) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∑ g ∈ Ico a c, f g = (∑ g ∈ Ico a b, f g) + (∑ g ∈ Ico b c, f g) := by
  have hsp : Ico a c = Ico a b ∪ Ico b c := (Finset.Ico_union_Ico_eq_Ico hab hbc).symm
  have hdj : Disjoint (Ico a b) (Ico b c) := by
    rw [Finset.disjoint_left]; intro x h1 h2; simp only [mem_Ico] at h1 h2; omega
  rw [hsp, Finset.sum_union hdj]

lemma NRowSpec_add {a b c : ℕ} {r1 r2 : NRow}
    (h1 : NRowSpec a b r1) (h2 : NRowSpec b c r2) (hab : a ≤ b) (hbc : b ≤ c) :
    NRowSpec a c (r1.add r2) := by
  rcases h1 with ⟨ht1, hcp1, hcm1, h2pl1, h2ph1, h2ml1, h2mh1, hspl1, hsph1, hsml1, hsmh1, hp1, _,
    bt1, bcp1, bcm1, b2pl1, b2ph1, b2ml1, b2mh1, bspl1, bsph1, bsml1, bsmh1⟩
  rcases h2 with ⟨ht2, hcp2, hcm2, h2pl2, h2ph2, h2ml2, h2mh2, hspl2, hsph2, hsml2, hsmh2, hp2, hc9,
    bt2, bcp2, bcm2, b2pl2, b2ph2, b2ml2, b2mh2, bspl2, bsph2, bsml2, bsmh2⟩
  have hsum_eq : r1.add r2 = pack11 (r1.tot + r2.tot) (r1.pcp + r2.pcp) (r1.pcm + r2.pcm)
      (r1.p2pLo + r2.p2pLo) (r1.p2pHi + r2.p2pHi) (r1.p2mLo + r2.p2mLo) (r1.p2mHi + r2.p2mHi)
      (r1.pspLo + r2.pspLo) (r1.pspHi + r2.pspHi) (r1.psmLo + r2.psmLo) (r1.psmHi + r2.psmHi) := by
    unfold NRow.add; conv_lhs => rw [hp1, hp2]; exact pack11_add ..
  have hbd : (c - a) * (SCALE + 1) < B44 := by unfold SCALE B44; omega
  have hlen : (b - a) * (SCALE + 1) + (c - b) * (SCALE + 1) = (c - a) * (SCALE + 1) := by
    rw [← Nat.add_mul, show b - a + (c - b) = c - a by omega]
  have hl := pack11_lanes
    (by omega : r1.tot + r2.tot < B44) (by omega : r1.pcp + r2.pcp < B44)
    (by omega : r1.pcm + r2.pcm < B44) (by omega : r1.p2pLo + r2.p2pLo < B44)
    (by omega : r1.p2pHi + r2.p2pHi < B44) (by omega : r1.p2mLo + r2.p2mLo < B44)
    (by omega : r1.p2mHi + r2.p2mHi < B44) (by omega : r1.pspLo + r2.pspLo < B44)
    (by omega : r1.pspHi + r2.pspHi < B44) (by omega : r1.psmLo + r2.psmLo < B44)
    (by omega : r1.psmHi + r2.psmHi < B44)
  rw [← hsum_eq] at hl
  rcases hl with ⟨et, ecp, ecm, e2pl, e2ph, e2ml, e2mh, espl, esph, esml, esmh⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hc9, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [et, Ico_sum_split _ hab hbc, ht1, ht2]
  · rw [ecp, Ico_sum_split _ hab hbc, hcp1, hcp2]
  · rw [ecm, Ico_sum_split _ hab hbc, hcm1, hcm2]
  · rw [e2pl, Ico_sum_split _ hab hbc, Nat.cast_add, add_div]; linarith only [h2pl1, h2pl2]
  · rw [e2ph, Ico_sum_split _ hab hbc, Nat.cast_add, add_div]; linarith only [h2ph1, h2ph2]
  · rw [e2ml, Ico_sum_split _ hab hbc, Nat.cast_add, add_div]; linarith only [h2ml1, h2ml2]
  · rw [e2mh, Ico_sum_split _ hab hbc, Nat.cast_add, add_div]; linarith only [h2mh1, h2mh2]
  · rw [espl, Ico_sum_split _ hab hbc, Nat.cast_add, add_div]; linarith only [hspl1, hspl2]
  · rw [esph, Ico_sum_split _ hab hbc, Nat.cast_add, add_div]; linarith only [hsph1, hsph2]
  · rw [esml, Ico_sum_split _ hab hbc, Nat.cast_add, add_div]; linarith only [hsml1, hsml2]
  · rw [esmh, Ico_sum_split _ hab hbc, Nat.cast_add, add_div]; linarith only [hsmh1, hsmh2]
  · rw [et, ecp, ecm, e2pl, e2ph, e2ml, e2mh, espl, esph, esml, esmh]; exact hsum_eq
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

lemma NRowSpec_eq {a b a' b' : ℕ} {r : NRow}
    (h : NRowSpec a b r) (ha : a = a') (hb : b = b') : NRowSpec a' b' r := by
  subst ha; subst hb; exact h

lemma hL_steps :
    L1 = B44 ∧ L2 = B44 * L1 ∧ L3 = B44 * L2 ∧ L4 = B44 * L3 ∧ L5 = B44 * L4 ∧
    L6 = B44 * L5 ∧ L7 = B44 * L6 ∧ L8 = B44 * L7 ∧ L9 = B44 * L8 ∧ L10 = B44 * L9 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

lemma leafPack_pos_eq (ph q2 h2 q1 h1 : ℕ) :
    ph + L1 + q2 * L3 + h2 * L4 + q1 * L7 + h1 * L8 = pack11 ph 1 0 q2 h2 0 0 q1 h1 0 0 := by
  rcases hL_steps with ⟨e1, e2, e3, e4, e5, e6, e7, e8, _, _⟩
  rw [e8, e7, e6, e5, e4, e3, e2, e1]; unfold pack11; ring

lemma leafPack_neg_eq (ph q2 h2 q1 h1 : ℕ) :
    ph + L2 + q2 * L5 + h2 * L6 + q1 * L9 + h1 * L10 = pack11 ph 0 1 0 0 q2 h2 0 0 q1 h1 := by
  rcases hL_steps with ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩
  rw [e10, e9, e8, e7, e6, e5, e4, e3, e2, e1]; unfold pack11; ring

lemma leafPack_zero_eq (ph : ℕ) :
    ph = pack11 ph 0 0 0 0 0 0 0 0 0 0 := by
  unfold pack11; ring

lemma leafRow_spec (k : ℕ) (hk : k ≤ 9000) : NRowSpec k (k + 1) (leafRow k) := by
  have hsing : Ico k (k + 1) = {k} := by ext x; simp only [mem_Ico, mem_singleton]; omega
  have hB44 : SCALE + 1 < B44 := by decide
  by_cases hk0 : k = 0
  · subst hk0
    have hl0 : leafRow 0 = pack11 0 0 0 0 0 0 0 0 0 0 0 := by unfold leafRow pack11; rfl
    have hln := pack11_lanes (f0:=0) (f1:=0) (f2:=0) (f3:=0) (f4:=0) (f5:=0) (f6:=0) (f7:=0) (f8:=0) (f9:=0) (f10:=0)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [← hl0] at hln
    rcases hln with ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩
    unfold NRowSpec
    rw [hsing, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]
    simp [hl0, Finset.filter_singleton]
  · have hk1 : 1 ≤ k := by omega
    have hspec := phiMuRec_spec 14 k hk1 hk (by omega)
    have hlt4 := muTag_lt_four (ArithmeticFunction.moebius k : ℤ)
    have hph : phiMuRec 14 k / 4 = Nat.totient k := by rw [hspec]; omega
    have htag : phiMuRec 14 k % 4 = muTag (ArithmeticFunction.moebius k : ℤ) := by rw [hspec]; omega
    have hph_le : Nat.totient k ≤ SCALE + 1 := by
      have : Nat.totient k ≤ k := Nat.totient_le k
      unfold SCALE; omega
    have hd1 := scale_div_bounds_nat k hk1
    have hd2 := scale_div_bounds_nat (k * k) (by nlinarith only [hk1])
    have hk2_cast : ((k * k : ℕ) : ℝ) = (k : ℝ) ^ 2 := by push_cast; ring
    rw [hk2_cast] at hd2
    have hq1_le : SCALE / k ≤ SCALE := Nat.div_le_self SCALE k
    have hq2_le : SCALE / (k * k) ≤ SCALE := Nat.div_le_self SCALE (k * k)
    have hh1_le : SCALE / k + (if SCALE % k == 0 then 0 else 1) ≤ SCALE + 1 := by split_ifs <;> omega
    have hh2_le : SCALE / (k * k) + (if SCALE % (k * k) == 0 then 0 else 1) ≤ SCALE + 1 := by split_ifs <;> omega
    have habs := moebius_abs_le_one k
    rw [abs_le] at habs
    have hcases : (ArithmeticFunction.moebius k : ℤ) = 1 ∨
        (ArithmeticFunction.moebius k : ℤ) = -1 ∨
        (ArithmeticFunction.moebius k : ℤ) = 0 := by omega
    simp only [beq_iff_eq, one_div, Nat.cast_add, Nat.cast_ite, Nat.cast_zero, Nat.cast_one] at hd1 hd2
    rcases hcases with h1 | hm1 | h0
    · have hl : leafRow k = pack11 (Nat.totient k) 1 0 (SCALE / (k * k))
          (SCALE / (k * k) + (if SCALE % (k * k) == 0 then 0 else 1)) 0 0
          (SCALE / k) (SCALE / k + (if SCALE % k == 0 then 0 else 1)) 0 0 := by
        unfold leafRow
        simp only [beq_iff_eq, hk0, ↓reduceIte, hph, htag, h1, muTag, OfNat.one_ne_ofNat]
        exact leafPack_pos_eq ..
      have hln := pack11_lanes
        (f0 := Nat.totient k) (f1 := 1) (f2 := 0) (f3 := SCALE / (k * k))
        (f4 := SCALE / (k * k) + (if SCALE % (k * k) == 0 then 0 else 1))
        (f5 := 0) (f6 := 0) (f7 := SCALE / k)
        (f8 := SCALE / k + (if SCALE % k == 0 then 0 else 1)) (f9 := 0) (f10 := 0)
        (by omega) (by decide) (by decide) (by omega) (by omega) (by decide) (by decide)
        (by omega) (by omega) (by decide) (by decide)
      rw [← hl] at hln
      rcases hln with ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩
      unfold NRowSpec
      rw [hsing, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]
      refine ⟨by simp [hk1], by simp [Finset.filter_singleton, hk1, h1], by simp [Finset.filter_singleton, hk1, h1],
        by simpa [hk1, h1, one_div] using hd2.1, by simpa [hk1, h1, one_div] using hd2.2,
        by simp [hk1, h1], by simp [hk1, h1],
        by simpa [hk1, h1, one_div] using hd1.1, by simpa [hk1, h1, one_div] using hd1.2,
        by simp [hk1, h1], by simp [hk1, h1], hl, by omega,
        by rw [show k + 1 - k = 1 by omega, one_mul]; exact hph_le,
        by rw [show k + 1 - k = 1 by omega, one_mul]; unfold SCALE; omega,
        by omega,
        by rw [show k + 1 - k = 1 by omega, one_mul]; omega,
        by rw [show k + 1 - k = 1 by omega, one_mul]; exact hh2_le,
        by omega, by omega,
        by rw [show k + 1 - k = 1 by omega, one_mul]; omega,
        by rw [show k + 1 - k = 1 by omega, one_mul]; exact hh1_le,
        by omega, by omega⟩
    · have hl : leafRow k = pack11 (Nat.totient k) 0 1 0 0 (SCALE / (k * k))
          (SCALE / (k * k) + (if SCALE % (k * k) == 0 then 0 else 1)) 0 0
          (SCALE / k) (SCALE / k + (if SCALE % k == 0 then 0 else 1)) := by
        unfold leafRow
        simp only [beq_iff_eq, hk0, ↓reduceIte, hph, htag, hm1, muTag, show (-1 : ℤ) ≠ 1 by decide,
          show (2 : ℕ) ≠ 1 by decide]
        exact leafPack_neg_eq ..
      have hln := pack11_lanes
        (f0 := Nat.totient k) (f1 := 0) (f2 := 1) (f3 := 0) (f4 := 0) (f5 := SCALE / (k * k))
        (f6 := SCALE / (k * k) + (if SCALE % (k * k) == 0 then 0 else 1))
        (f7 := 0) (f8 := 0) (f9 := SCALE / k)
        (f10 := SCALE / k + (if SCALE % k == 0 then 0 else 1))
        (by omega) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
        (by decide) (by decide) (by omega) (by omega)
      rw [← hl] at hln
      rcases hln with ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩
      unfold NRowSpec
      rw [hsing, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]
      refine ⟨by simp [hk1], by simp [Finset.filter_singleton, hk1, hm1], by simp [Finset.filter_singleton, hk1, hm1],
        by simp [hk1, hm1], by simp [hk1, hm1],
        by simpa [hk1, hm1, one_div] using hd2.1, by simpa [hk1, hm1, one_div] using hd2.2,
        by simp [hk1, hm1], by simp [hk1, hm1],
        by simpa [hk1, hm1, one_div] using hd1.1, by simpa [hk1, hm1, one_div] using hd1.2,
        hl, by omega,
        by rw [show k + 1 - k = 1 by omega, one_mul]; exact hph_le,
        by omega,
        by rw [show k + 1 - k = 1 by omega, one_mul]; unfold SCALE; omega,
        by omega, by omega,
        by rw [show k + 1 - k = 1 by omega, one_mul]; omega,
        by rw [show k + 1 - k = 1 by omega, one_mul]; exact hh2_le,
        by omega, by omega,
        by rw [show k + 1 - k = 1 by omega, one_mul]; omega,
        by rw [show k + 1 - k = 1 by omega, one_mul]; exact hh1_le⟩
    · have hl : leafRow k = pack11 (Nat.totient k) 0 0 0 0 0 0 0 0 0 0 := by
        unfold leafRow
        simp only [beq_iff_eq, hk0, ↓reduceIte, hph, htag, h0, muTag, show (0 : ℤ) ≠ 1 by decide,
          show (0 : ℤ) ≠ -1 by decide, show (0 : ℕ) ≠ 1 by decide, show (0 : ℕ) ≠ 2 by decide]
        exact leafPack_zero_eq ..
      have hln := pack11_lanes
        (f0 := Nat.totient k) (f1 := 0) (f2 := 0) (f3 := 0) (f4 := 0) (f5 := 0) (f6 := 0)
        (f7 := 0) (f8 := 0) (f9 := 0) (f10 := 0)
        (by omega) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)
      rw [← hl] at hln
      rcases hln with ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩
      unfold NRowSpec
      rw [hsing, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]
      refine ⟨by simp [hk1], by simp [Finset.filter_singleton, hk1, h0], by simp [Finset.filter_singleton, hk1, h0],
        by simp [hk1, h0], by simp [hk1, h0], by simp [hk1, h0], by simp [hk1, h0],
        by simp [hk1, h0], by simp [hk1, h0], by simp [hk1, h0], by simp [hk1, h0],
        hl, by omega,
        by rw [show k + 1 - k = 1 by omega, one_mul]; exact hph_le,
        by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

lemma mkPrefix10V_spec (v : Vec10 NRow) (base step : ℕ)
    (hv : ∀ j < 10, NRowSpec (base + step * j) (base + step * (j + 1)) (Vec10.get v j))
    (i : ℕ) (hi : i < 10) :
    NRowSpec base (base + step * (i + 1)) (Vec10.get (mkPrefix10V v) i) := by
  have c0 : NRowSpec base (base + step) v.v0 := NRowSpec_eq (hv 0 (by omega)) (by omega) (by omega)
  have c1 : NRowSpec (base + step) (base + 2 * step) v.v1 := NRowSpec_eq (hv 1 (by omega)) (by omega) (by omega)
  have c2 : NRowSpec (base + 2 * step) (base + 3 * step) v.v2 := NRowSpec_eq (hv 2 (by omega)) (by omega) (by omega)
  have c3 : NRowSpec (base + 3 * step) (base + 4 * step) v.v3 := NRowSpec_eq (hv 3 (by omega)) (by omega) (by omega)
  have c4 : NRowSpec (base + 4 * step) (base + 5 * step) v.v4 := NRowSpec_eq (hv 4 (by omega)) (by omega) (by omega)
  have c5 : NRowSpec (base + 5 * step) (base + 6 * step) v.v5 := NRowSpec_eq (hv 5 (by omega)) (by omega) (by omega)
  have c6 : NRowSpec (base + 6 * step) (base + 7 * step) v.v6 := NRowSpec_eq (hv 6 (by omega)) (by omega) (by omega)
  have c7 : NRowSpec (base + 7 * step) (base + 8 * step) v.v7 := NRowSpec_eq (hv 7 (by omega)) (by omega) (by omega)
  have c8 : NRowSpec (base + 8 * step) (base + 9 * step) v.v8 := NRowSpec_eq (hv 8 (by omega)) (by omega) (by omega)
  have c9 : NRowSpec (base + 9 * step) (base + 10 * step) v.v9 := NRowSpec_eq (hv 9 (by omega)) (by omega) (by omega)
  have s0 := c0
  have s1 := NRowSpec_add s0 c1 (by omega) (by omega)
  have s2 := NRowSpec_add s1 c2 (by omega) (by omega)
  have s3 := NRowSpec_add s2 c3 (by omega) (by omega)
  have s4 := NRowSpec_add s3 c4 (by omega) (by omega)
  have s5 := NRowSpec_add s4 c5 (by omega) (by omega)
  have s6 := NRowSpec_add s5 c6 (by omega) (by omega)
  have s7 := NRowSpec_add s6 c7 (by omega) (by omega)
  have s8 := NRowSpec_add s7 c8 (by omega) (by omega)
  have s9 := NRowSpec_add s8 c9 (by omega) (by omega)
  interval_cases i
  · exact NRowSpec_eq s0 rfl (by omega)
  · exact NRowSpec_eq s1 rfl (by omega)
  · exact NRowSpec_eq s2 rfl (by omega)
  · exact NRowSpec_eq s3 rfl (by omega)
  · exact NRowSpec_eq s4 rfl (by omega)
  · exact NRowSpec_eq s5 rfl (by omega)
  · exact NRowSpec_eq s6 rfl (by omega)
  · exact NRowSpec_eq s7 rfl (by omega)
  · exact NRowSpec_eq s8 rfl (by omega)
  · exact NRowSpec_eq s9 rfl (by omega)

lemma mkPrefix10V_spec9 (v : Vec10 NRow) (base step : ℕ)
    (hv : ∀ j < 9, NRowSpec (base + step * j) (base + step * (j + 1)) (Vec10.get v j))
    (i : ℕ) (hi : i < 9) :
    NRowSpec base (base + step * (i + 1)) (Vec10.get (mkPrefix10V v) i) := by
  have c0 : NRowSpec base (base + step) v.v0 := NRowSpec_eq (hv 0 (by omega)) (by omega) (by omega)
  have c1 : NRowSpec (base + step) (base + 2 * step) v.v1 := NRowSpec_eq (hv 1 (by omega)) (by omega) (by omega)
  have c2 : NRowSpec (base + 2 * step) (base + 3 * step) v.v2 := NRowSpec_eq (hv 2 (by omega)) (by omega) (by omega)
  have c3 : NRowSpec (base + 3 * step) (base + 4 * step) v.v3 := NRowSpec_eq (hv 3 (by omega)) (by omega) (by omega)
  have c4 : NRowSpec (base + 4 * step) (base + 5 * step) v.v4 := NRowSpec_eq (hv 4 (by omega)) (by omega) (by omega)
  have c5 : NRowSpec (base + 5 * step) (base + 6 * step) v.v5 := NRowSpec_eq (hv 5 (by omega)) (by omega) (by omega)
  have c6 : NRowSpec (base + 6 * step) (base + 7 * step) v.v6 := NRowSpec_eq (hv 6 (by omega)) (by omega) (by omega)
  have c7 : NRowSpec (base + 7 * step) (base + 8 * step) v.v7 := NRowSpec_eq (hv 7 (by omega)) (by omega) (by omega)
  have c8 : NRowSpec (base + 8 * step) (base + 9 * step) v.v8 := NRowSpec_eq (hv 8 (by omega)) (by omega) (by omega)
  have s0 := c0
  have s1 := NRowSpec_add s0 c1 (by omega) (by omega)
  have s2 := NRowSpec_add s1 c2 (by omega) (by omega)
  have s3 := NRowSpec_add s2 c3 (by omega) (by omega)
  have s4 := NRowSpec_add s3 c4 (by omega) (by omega)
  have s5 := NRowSpec_add s4 c5 (by omega) (by omega)
  have s6 := NRowSpec_add s5 c6 (by omega) (by omega)
  have s7 := NRowSpec_add s6 c7 (by omega) (by omega)
  have s8 := NRowSpec_add s7 c8 (by omega) (by omega)
  interval_cases i
  · exact NRowSpec_eq s0 rfl (by omega)
  · exact NRowSpec_eq s1 rfl (by omega)
  · exact NRowSpec_eq s2 rfl (by omega)
  · exact NRowSpec_eq s3 rfl (by omega)
  · exact NRowSpec_eq s4 rfl (by omega)
  · exact NRowSpec_eq s5 rfl (by omega)
  · exact NRowSpec_eq s6 rfl (by omega)
  · exact NRowSpec_eq s7 rfl (by omega)
  · exact NRowSpec_eq s8 rfl (by omega)

lemma vec10_get_9 {α : Type} (v : Vec10 α) : Vec10.get v 9 = v.v9 := rfl

lemma mkLeaf10_spec (f : ℕ → NRow) (base : ℕ)
    (hf : ∀ j < 10, NRowSpec (base + j) (base + j + 1) (f (base + j)))
    (i : ℕ) (hi : i < 10) :
    NRowSpec base (base + i + 1) (Vec10.get (mkLeaf10 f base).p i) := by
  unfold mkLeaf10
  refine NRowSpec_eq (mkPrefix10V_spec _ base 1 (fun j hj => ?_) i hi) rfl (by omega)
  interval_cases j <;> dsimp only [Vec10.get]
  · exact NRowSpec_eq (hf 0 (by omega)) (by omega) (by omega)
  · exact NRowSpec_eq (hf 1 (by omega)) (by omega) (by omega)
  · exact NRowSpec_eq (hf 2 (by omega)) (by omega) (by omega)
  · exact NRowSpec_eq (hf 3 (by omega)) (by omega) (by omega)
  · exact NRowSpec_eq (hf 4 (by omega)) (by omega) (by omega)
  · exact NRowSpec_eq (hf 5 (by omega)) (by omega) (by omega)
  · exact NRowSpec_eq (hf 6 (by omega)) (by omega) (by omega)
  · exact NRowSpec_eq (hf 7 (by omega)) (by omega) (by omega)
  · exact NRowSpec_eq (hf 8 (by omega)) (by omega) (by omega)
  · exact NRowSpec_eq (hf 9 (by omega)) (by omega) (by omega)

lemma mkNode_ch {Ch : Type} (mk : ℕ → Ch) (getTot : Ch → NRow) (step base i : ℕ) (hi : i < 10) :
    Vec10.get (mkNode mk getTot step base).ch i = mk (base + step * i) := by
  interval_cases i <;> exact congrArg mk (by ring)

lemma mkNode_p {Ch : Type} (mk : ℕ → Ch) (getTot : Ch → NRow) (step base : ℕ)
    (h : ∀ j < 10, NRowSpec (base + step * j) (base + step * (j + 1)) (getTot (mk (base + j * step))))
    (i : ℕ) (hi : i < 10) :
    NRowSpec base (base + step * (i + 1)) (Vec10.get (mkNode mk getTot step base).p i) := by
  unfold mkNode
  refine mkPrefix10V_spec _ base step (fun j hj => ?_) i hi
  interval_cases j <;> dsimp only [Vec10.get]
  · simpa [zero_mul] using h 0 (by omega)
  · simpa [one_mul] using h 1 (by omega)
  · exact h 2 (by omega)
  · exact h 3 (by omega)
  · exact h 4 (by omega)
  · exact h 5 (by omega)
  · exact h 6 (by omega)
  · exact h 7 (by omega)
  · exact h 8 (by omega)
  · exact h 9 (by omega)

lemma mkNode9_ch {Ch : Type} (mk : ℕ → Ch) (getTot : Ch → NRow) (step base i : ℕ) (hi : i < 9) :
    Vec10.get (mkNode9 mk getTot step base).ch i = mk (base + step * i) := by
  interval_cases i <;> exact congrArg mk (by ring)

lemma mkNode9_p {Ch : Type} (mk : ℕ → Ch) (getTot : Ch → NRow) (step base : ℕ)
    (h : ∀ j < 9, NRowSpec (base + step * j) (base + step * (j + 1)) (getTot (mk (base + j * step))))
    (i : ℕ) (hi : i < 9) :
    NRowSpec base (base + step * (i + 1)) (Vec10.get (mkNode9 mk getTot step base).p i) := by
  unfold mkNode9
  refine mkPrefix10V_spec9 _ base step (fun j hj => ?_) i hi
  interval_cases j <;> dsimp only [Vec10.get]
  · simpa [zero_mul] using h 0 (by omega)
  · simpa [one_mul] using h 1 (by omega)
  · exact h 2 (by omega)
  · exact h 3 (by omega)
  · exact h 4 (by omega)
  · exact h 5 (by omega)
  · exact h 6 (by omega)
  · exact h 7 (by omega)
  · exact h 8 (by omega)

lemma makeNode1_spec (base : ℕ) (hb : base + 9 ≤ 9000) (i : ℕ) (hi : i < 10) :
    NRowSpec base (base + i + 1) (Vec10.get (makeNode1 base).p i) :=
  mkLeaf10_spec leafRow base (fun j hj => leafRow_spec (base + j) (by omega)) i hi

lemma makeNode2_ch (base i : ℕ) (hi : i < 10) :
    Vec10.get (makeNode2 base).ch i = makeNode1 (base + 10 * i) :=
  mkNode_ch makeNode1 (fun c => c.p.v9) 10 base i hi

lemma makeNode2_p (base : ℕ) (hb : base + 99 ≤ 9000) (i : ℕ) (hi : i < 10) :
    NRowSpec base (base + 10 * (i + 1)) (Vec10.get (makeNode2 base).p i) :=
  mkNode_p makeNode1 (fun c => c.p.v9) 10 base
    (fun j hj => by
      change NRowSpec _ _ (makeNode1 (base + j * 10)).p.v9
      rw [← vec10_get_9]
      exact NRowSpec_eq (makeNode1_spec (base + j * 10) (by omega) 9 (by omega)) (by omega) (by omega)) i hi

lemma makeNode3_ch (base i : ℕ) (hi : i < 10) :
    Vec10.get (makeNode3 base).ch i = makeNode2 (base + 100 * i) :=
  mkNode_ch makeNode2 (fun c => c.p.v9) 100 base i hi

lemma makeNode3_p (base : ℕ) (hb : base + 999 ≤ 9000) (i : ℕ) (hi : i < 10) :
    NRowSpec base (base + 100 * (i + 1)) (Vec10.get (makeNode3 base).p i) :=
  mkNode_p makeNode2 (fun c => c.p.v9) 100 base
    (fun j hj => by
      change NRowSpec _ _ (makeNode2 (base + j * 100)).p.v9
      rw [← vec10_get_9]
      exact NRowSpec_eq (makeNode2_p (base + j * 100) (by omega) 9 (by omega)) (by omega) (by omega)) i hi

lemma makeNode4_ch (base i : ℕ) (hi : i < 9) :
    Vec10.get (makeNode4 base).ch i = makeNode3 (base + 1000 * i) :=
  mkNode9_ch makeNode3 (fun c => c.p.v9) 1000 base i hi

lemma makeNode4_p (base : ℕ) (hb : base + 8999 ≤ 9000) (i : ℕ) (hi : i < 9) :
    NRowSpec base (base + 1000 * (i + 1)) (Vec10.get (makeNode4 base).p i) :=
  mkNode9_p makeNode3 (fun c => c.p.v9) 1000 base
    (fun j hj => by
      change NRowSpec _ _ (makeNode3 (base + j * 1000)).p.v9
      rw [← vec10_get_9]
      exact NRowSpec_eq (makeNode3_p (base + j * 1000) (by omega) 9 (by omega)) (by omega) (by omega)) i hi

lemma prefixRow_spec (k : ℕ) (hk : k ≤ 8999) :
    NRowSpec 0 (k + 1) (segTable.prefixRow k) := by
  unfold segTable Node4.prefixRow
  dsimp only
  set d3 := k / 1000
  set d2 := (k / 100) % 10
  set d1 := (k / 10) % 10
  set d0 := k % 10
  have hd3 : d3 < 9 := by omega
  have hd2 : d2 < 10 := by omega
  have hd1 : d1 < 10 := by omega
  have hd0 : d0 < 10 := by omega
  rw [makeNode4_ch 0 d3 hd3, zero_add, makeNode3_ch _ d2 hd2, makeNode2_ch _ d1 hd1]
  set r0 := Vec10.get (makeNode1 (1000 * d3 + 100 * d2 + 10 * d1)).p d0
  have hr0 : NRowSpec (1000 * d3 + 100 * d2 + 10 * d1) (k + 1) r0 :=
    NRowSpec_eq (makeNode1_spec (1000 * d3 + 100 * d2 + 10 * d1) (by omega) d0 hd0) rfl (by omega)
  set r1 := if d1 == 0 then r0 else (Vec10.get (makeNode2 (1000 * d3 + 100 * d2)).p (d1 - 1)).add r0
  have hr1 : NRowSpec (1000 * d3 + 100 * d2) (k + 1) r1 := by
    change NRowSpec _ _ (if d1 == 0 then r0 else _)
    by_cases h0 : d1 = 0
    · rw [if_pos (beq_iff_eq.mpr h0)]
      exact NRowSpec_eq hr0 (by omega) rfl
    · rw [if_neg (by rw [beq_iff_eq]; exact h0)]
      have hp := NRowSpec_eq (makeNode2_p (1000 * d3 + 100 * d2) (by omega) (d1 - 1) (by omega))
        rfl (by omega : 1000 * d3 + 100 * d2 + 10 * (d1 - 1 + 1) = 1000 * d3 + 100 * d2 + 10 * d1)
      exact NRowSpec_add hp hr0 (by omega) (by omega)
  set r2 := if d2 == 0 then r1 else (Vec10.get (makeNode3 (1000 * d3)).p (d2 - 1)).add r1
  have hr2 : NRowSpec (1000 * d3) (k + 1) r2 := by
    change NRowSpec _ _ (if d2 == 0 then r1 else _)
    by_cases h0 : d2 = 0
    · rw [if_pos (beq_iff_eq.mpr h0)]
      exact NRowSpec_eq hr1 (by omega) rfl
    · rw [if_neg (by rw [beq_iff_eq]; exact h0)]
      have hp := NRowSpec_eq (makeNode3_p (1000 * d3) (by omega) (d2 - 1) (by omega))
        rfl (by omega : 1000 * d3 + 100 * (d2 - 1 + 1) = 1000 * d3 + 100 * d2)
      exact NRowSpec_add hp hr1 (by omega) (by omega)
  change NRowSpec _ _ (if d3 == 0 then r2 else (Vec10.get (makeNode4 0).p (d3 - 1)).add r2)
  by_cases h0 : d3 = 0
  · rw [if_pos (beq_iff_eq.mpr h0)]
    exact NRowSpec_eq hr2 (by omega) rfl
  · rw [if_neg (by rw [beq_iff_eq]; exact h0)]
    have hp := NRowSpec_eq (makeNode4_p 0 (by omega) (d3 - 1) (by omega))
      rfl (by omega : 0 + 1000 * (d3 - 1 + 1) = 1000 * d3)
    exact NRowSpec_add hp hr2 (by omega) (by omega)

def RowSpec (k : ℕ) (r : Row) : Prop :=
  r.tot = tot k ∧
  r.mert = ∑ g ∈ Icc 1 k, (ArithmeticFunction.moebius g : ℤ) ∧
  (r.pmu2Lo : ℝ) / (SCALE : ℝ) ≤ ∑ g ∈ Icc 1 k, ((ArithmeticFunction.moebius g : ℤ) : ℝ) / (g : ℝ) ^ 2 ∧
  ∑ g ∈ Icc 1 k, ((ArithmeticFunction.moebius g : ℤ) : ℝ) / (g : ℝ) ^ 2 ≤ (r.pmu2Hi : ℝ) / (SCALE : ℝ) ∧
  (r.pspLo : ℝ) / (SCALE : ℝ) ≤ ∑ g ∈ Icc 1 k, (if ArithmeticFunction.moebius g = 1 then (1 : ℝ) / (g : ℝ) else 0) ∧
  ∑ g ∈ Icc 1 k, (if ArithmeticFunction.moebius g = 1 then (1 : ℝ) / (g : ℝ) else 0) ≤ (r.pspHi : ℝ) / (SCALE : ℝ) ∧
  (r.psmLo : ℝ) / (SCALE : ℝ) ≤ ∑ g ∈ Icc 1 k, (if ArithmeticFunction.moebius g = -1 then (1 : ℝ) / (g : ℝ) else 0) ∧
  ∑ g ∈ Icc 1 k, (if ArithmeticFunction.moebius g = -1 then (1 : ℝ) / (g : ℝ) else 0) ≤ (r.psmHi : ℝ) / (SCALE : ℝ) ∧
  r.pcp = ∑ g ∈ Icc 1 k, (if ArithmeticFunction.moebius g = 1 then (1 : ℤ) else 0) ∧
  r.pcm = ∑ g ∈ Icc 1 k, (if ArithmeticFunction.moebius g = -1 then (1 : ℤ) else 0)

lemma sum_Ico_zero_eq_Icc {α : Type} [AddCommMonoid α] (f : ℕ → α) (hf0 : f 0 = 0) (k : ℕ) :
    ∑ g ∈ Ico 0 (k + 1), f g = ∑ g ∈ Icc 1 k, f g := by
  have hsp : Ico 0 (k + 1) = insert 0 (Icc 1 k) := by
    ext x; simp only [mem_Ico, mem_insert, mem_Icc]; omega
  rw [hsp, Finset.sum_insert (by simp), hf0, zero_add]

lemma rowTable_spec (k : ℕ) (hk : k ≤ 8999) : RowSpec k (getRow segTable k) := by
  have hn := prefixRow_spec k hk
  rcases hn with ⟨ht, hcp, hcm, h2pl, h2ph, h2ml, h2mh, hspl, hsph, hsml, hsmh, _⟩
  have htot_eq : ∑ g ∈ Ico 0 (k + 1), (if 1 ≤ g then Nat.totient g else 0) = tot k := by
    rw [sum_Ico_zero_eq_Icc _ (by simp)]
    refine Finset.sum_congr rfl fun g hg => ?_
    have hg1 : 1 ≤ g := (mem_Icc.mp hg).1
    simp [hg1]
  have hpcp_eq : ((∑ g ∈ Ico 0 (k + 1), (if 1 ≤ g ∧ ArithmeticFunction.moebius g = 1 then 1 else 0) : ℕ) : ℤ) =
      ∑ g ∈ Icc 1 k, (if ArithmeticFunction.moebius g = 1 then (1 : ℤ) else 0) := by
    rw [sum_Ico_zero_eq_Icc _ (by simp), Nat.cast_sum]
    refine Finset.sum_congr rfl fun g hg => ?_
    have hg1 : 1 ≤ g := (mem_Icc.mp hg).1
    by_cases h1 : ArithmeticFunction.moebius g = 1 <;> simp [hg1, h1]
  have hpcm_eq : ((∑ g ∈ Ico 0 (k + 1), (if 1 ≤ g ∧ ArithmeticFunction.moebius g = -1 then 1 else 0) : ℕ) : ℤ) =
      ∑ g ∈ Icc 1 k, (if ArithmeticFunction.moebius g = -1 then (1 : ℤ) else 0) := by
    rw [sum_Ico_zero_eq_Icc _ (by simp), Nat.cast_sum]
    refine Finset.sum_congr rfl fun g hg => ?_
    have hg1 : 1 ≤ g := (mem_Icc.mp hg).1
    by_cases hm1 : ArithmeticFunction.moebius g = -1 <;> simp [hg1, hm1]
  have hmert_eq : (∑ g ∈ Icc 1 k, (if ArithmeticFunction.moebius g = 1 then (1 : ℤ) else 0)) -
      (∑ g ∈ Icc 1 k, (if ArithmeticFunction.moebius g = -1 then (1 : ℤ) else 0)) =
      ∑ g ∈ Icc 1 k, (ArithmeticFunction.moebius g : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    have habs := moebius_abs_le_one g; rw [abs_le] at habs
    have hcases : (ArithmeticFunction.moebius g : ℤ) = 1 ∨
        (ArithmeticFunction.moebius g : ℤ) = -1 ∨ (ArithmeticFunction.moebius g : ℤ) = 0 := by omega
    rcases hcases with h1 | hm1 | h0
    · simp [h1]
    · simp [hm1]
    · simp [h0]
  have hmu2_eq : (∑ g ∈ Ico 0 (k + 1), (if 1 ≤ g ∧ ArithmeticFunction.moebius g = 1 then (1 : ℝ) / (g : ℝ) ^ 2 else 0)) -
      (∑ g ∈ Ico 0 (k + 1), (if 1 ≤ g ∧ ArithmeticFunction.moebius g = -1 then (1 : ℝ) / (g : ℝ) ^ 2 else 0)) =
      ∑ g ∈ Icc 1 k, ((ArithmeticFunction.moebius g : ℤ) : ℝ) / (g : ℝ) ^ 2 := by
    rw [sum_Ico_zero_eq_Icc _ (by simp), sum_Ico_zero_eq_Icc _ (by simp), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g hg => ?_
    have hg1 : 1 ≤ g := (mem_Icc.mp hg).1
    have habs := moebius_abs_le_one g; rw [abs_le] at habs
    have hcases : (ArithmeticFunction.moebius g : ℤ) = 1 ∨
        (ArithmeticFunction.moebius g : ℤ) = -1 ∨ (ArithmeticFunction.moebius g : ℤ) = 0 := by omega
    rcases hcases with h1 | hm1 | h0
    · simp [hg1, h1]
    · simp [hg1, hm1, neg_div]
    · simp [hg1, h0]
  have hsp_eq : ∑ g ∈ Ico 0 (k + 1), (if 1 ≤ g ∧ ArithmeticFunction.moebius g = 1 then (1 : ℝ) / (g : ℝ) else 0) =
      ∑ g ∈ Icc 1 k, (if ArithmeticFunction.moebius g = 1 then (1 : ℝ) / (g : ℝ) else 0) := by
    rw [sum_Ico_zero_eq_Icc _ (by simp)]
    refine Finset.sum_congr rfl fun g hg => ?_
    have hg1 : 1 ≤ g := (mem_Icc.mp hg).1; simp [hg1]
  have hsm_eq : ∑ g ∈ Ico 0 (k + 1), (if 1 ≤ g ∧ ArithmeticFunction.moebius g = -1 then (1 : ℝ) / (g : ℝ) else 0) =
      ∑ g ∈ Icc 1 k, (if ArithmeticFunction.moebius g = -1 then (1 : ℝ) / (g : ℝ) else 0) := by
    rw [sum_Ico_zero_eq_Icc _ (by simp)]
    refine Finset.sum_congr rfl fun g hg => ?_
    have hg1 : 1 ≤ g := (mem_Icc.mp hg).1; simp [hg1]
  unfold getRow
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ht.trans htot_eq
  · dsimp only; rw [hcp, hcm, hpcp_eq, hpcm_eq, hmert_eq]
  · dsimp only; rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_div, ← hmu2_eq]
    linarith only [h2pl, h2mh]
  · dsimp only; rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_div, ← hmu2_eq]
    linarith only [h2ph, h2ml]
  · dsimp only; rw [Int.cast_natCast, ← hsp_eq]; exact hspl
  · dsimp only; rw [Int.cast_natCast, ← hsp_eq]; exact hsph
  · dsimp only; rw [Int.cast_natCast, ← hsm_eq]; exact hsml
  · dsimp only; rw [Int.cast_natCast, ← hsm_eq]; exact hsmh
  · dsimp only; rw [hcp, hpcp_eq]
  · dsimp only; rw [hcm, hpcm_eq]

def Node4.prefixTot (t : Node4) (k : ℕ) : ℕ := (t.prefixRow k).tot
def Node4.prefixPcp (t : Node4) (k : ℕ) : ℕ := (t.prefixRow k).pcp
def Node4.prefixPcm (t : Node4) (k : ℕ) : ℕ := (t.prefixRow k).pcm
def Node4.prefixMert (t : Node4) (k : ℕ) : ℤ :=
  let r := t.prefixRow k
  (r.pcp : ℤ) - (r.pcm : ℤ)

lemma prefixTot_eq (t : Node4) (k : ℕ) : t.prefixTot k = (getRow t k).tot := rfl
lemma prefixPcp_eq (t : Node4) (k : ℕ) : (t.prefixPcp k : ℤ) = (getRow t k).pcp := rfl
lemma prefixPcm_eq (t : Node4) (k : ℕ) : (t.prefixPcm k : ℤ) = (getRow t k).pcm := rfl
lemma prefixMert_eq (t : Node4) (k : ℕ) : t.prefixMert k = (getRow t k).mert := rfl

lemma prefixRow_zero : segTable.prefixRow 0 = NRow.zero := by
  unfold segTable Node4.prefixRow
  dsimp only
  rw [makeNode4_ch 0 0 (by omega), makeNode3_ch 0 0 (by omega), makeNode2_ch 0 0 (by omega)]
  rfl

/-! ### SWAR W=36, B=64 exact packed reciprocal sum, oracle square root, and exact/interval checkers -/

def TWO36 : ℕ := 68719476736
def TWO28 : ℕ := 268435456
def TWO64 : ℕ := 18446744073709551616

def packRecipRange : ℕ → ℕ → ℕ → ℕ
  | _, _, 0 => 0
  | _, a, 1 => if a == 0 then 0 else TWO36 / a + 1
  | 0, _, _ => 0
  | fuel + 1, a, len =>
    let h := len / 2
    let lo := packRecipRange fuel a h
    let hi := packRecipRange fuel (a + h) (len - h)
    lo + hi * (1 <<< (64 * h))

def recipPack : ℕ := packRecipRange 13 0 2500

def sumDivSwar (P C a k : ℕ) : ℕ :=
  if k == 0 then 0
  else if k == 1 then C / a
  else if k == 2 then C / a + C / (a + 1)
  else if k == 3 then C / a + C / (a + 1) + C / (a + 2)
  else if k == 4 then C / a + C / (a + 1) + C / (a + 2) + C / (a + 3)
  else
    let ones := ((1 <<< (64 * k)) - 1) / (TWO64 - 1)
    let Psub := (P >>> (64 * a)) % (1 <<< (64 * k))
    let M := C * Psub
    let H := (M >>> 36) &&& (ones * (TWO28 - 1))
    ((H * ones) >>> (64 * (k - 1))) % TWO28

def packVal (f : ℕ → ℕ) (k : ℕ) : ℕ := ∑ j ∈ range k, f j * 2 ^ (64 * j)

lemma packVal_lt (f : ℕ → ℕ) (k : ℕ) (hf : ∀ j < k, f j < 2 ^ 64) :
    packVal f k < 2 ^ (64 * k) := by
  induction k with
  | zero => simp [packVal]
  | succ n ih =>
    unfold packVal
    rw [Finset.sum_range_succ]
    have h1 := ih (fun j hj => hf j (by omega))
    have h2 : f n ≤ 2 ^ 64 - 1 := by have := hf n (by omega); omega
    have h3 : 2 ^ (64 * (n + 1)) = 2 ^ (64 * n) * 2 ^ 64 := by ring
    have h4 : f n * 2 ^ (64 * n) ≤ (2 ^ 64 - 1) * 2 ^ (64 * n) := Nat.mul_le_mul_right _ h2
    have h5 : (2 ^ 64 - 1) * 2 ^ (64 * n) + 2 ^ (64 * n) = 2 ^ (64 * n) * 2 ^ 64 := by
      have : 1 ≤ 2 ^ 64 := by norm_num
      zify [this]; ring
    change packVal f n + f n * 2 ^ (64 * n) < _
    omega

lemma packVal_append (f : ℕ → ℕ) (h m : ℕ) :
    packVal f (h + m) = packVal f h + packVal (fun j => f (h + j)) m * 2 ^ (64 * h) := by
  unfold packVal
  rw [Finset.sum_range_add, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, ← pow_add]
  congr 2; omega

lemma packRecipRange_eq (fuel a len : ℕ) (hlen : len ≤ 2 ^ fuel) :
    packRecipRange fuel a len =
      packVal (fun j => if a + j = 0 then 0 else TWO36 / (a + j) + 1) len := by
  induction fuel generalizing a len with
  | zero =>
    have h01 : len = 0 ∨ len = 1 := by simp at hlen; omega
    rcases h01 with rfl | rfl
    · simp [packRecipRange, packVal]
    · simp [packRecipRange, packVal, beq_iff_eq]
  | succ f ih =>
    match len with
    | 0 => simp [packRecipRange, packVal]
    | 1 => simp [packRecipRange, packVal, beq_iff_eq]
    | m + 2 =>
      set h := (m + 2) / 2
      have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by ring
      have hh1 : h ≤ 2 ^ f := by omega
      have hh2 : m + 2 - h ≤ 2 ^ f := by omega
      have hstep : packRecipRange (f + 1) a (m + 2) =
          packRecipRange f a h + packRecipRange f (a + h) (m + 2 - h) * (1 <<< (64 * h)) := rfl
      rw [hstep, ih a h hh1, ih (a + h) (m + 2 - h) hh2, Nat.shiftLeft_eq, one_mul]
      have hadd : h + (m + 2 - h) = m + 2 := by omega
      conv_rhs => rw [← hadd, packVal_append]
      congr 1; congr 1
      unfold packVal
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only
      rw [show a + h + j = a + (h + j) by omega]

lemma recipPack_eq :
    recipPack = packVal (fun x => if x = 0 then 0 else TWO36 / x + 1) 2500 := by
  unfold recipPack
  simpa using packRecipRange_eq 13 0 2500 (by norm_num)

lemma packVal_slice (f : ℕ → ℕ) (N a k : ℕ) (hf : ∀ j < N, f j < 2 ^ 64) (hak : a + k ≤ N) :
    (packVal f N / 2 ^ (64 * a)) % 2 ^ (64 * k) = packVal (fun j => f (a + j)) k := by
  have h1 : N = a + (k + (N - (a + k))) := by omega
  rw [h1, packVal_append, packVal_append]
  set L := packVal f a
  set M := packVal (fun j => f (a + j)) k
  set R := packVal (fun j => f (a + (k + j))) (N - (a + k))
  have hL : L < 2 ^ (64 * a) := packVal_lt f a (fun j hj => hf j (by omega))
  have hM : M < 2 ^ (64 * k) := packVal_lt _ k (fun j hj => hf (a + j) (by omega))
  have hposA : 0 < 2 ^ (64 * a) := pow_pos (by norm_num) _
  have hdiv : (L + (M + R * 2 ^ (64 * k)) * 2 ^ (64 * a)) / 2 ^ (64 * a) = M + R * 2 ^ (64 * k) := by
    rw [Nat.add_mul_div_right _ _ hposA, Nat.div_eq_of_lt hL, zero_add]
  rw [hdiv, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hM]

lemma onesK_mul (k : ℕ) : (∑ j ∈ range k, 2 ^ (64 * j)) * (2 ^ 64 - 1) = 2 ^ (64 * k) - 1 := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    have h1 : 1 ≤ 2 ^ (64 * n) := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 1 ≤ 2 ^ 64 := by norm_num
    have h3 : 2 ^ (64 * (n + 1)) = 2 ^ (64 * n) * 2 ^ 64 := by ring
    have h12 : 1 ≤ 2 ^ (64 * n) * 2 ^ 64 := by nlinarith only [h1, h2]
    rw [h3]
    zify [h1, h2, h12]; ring

lemma onesK_eq (k : ℕ) : (2 ^ (64 * k) - 1) / (2 ^ 64 - 1) = ∑ j ∈ range k, 2 ^ (64 * j) := by
  rw [← onesK_mul, Nat.mul_div_cancel _ (by norm_num)]

lemma testBit_add_mul_two_pow (a c m i : ℕ) (ha : a < 2 ^ m) :
    (a + c * 2 ^ m).testBit i = if i < m then a.testBit i else c.testBit (i - m) := by
  by_cases hi : i < m
  · rw [if_pos hi]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hm : m = i + (m - i) := by omega
    have h2m : 2 ^ m = 2 ^ i * 2 ^ (m - i) := by rw [← pow_add, ← hm]
    rw [h2m, ← mul_assoc, mul_comm c (2 ^ i), mul_assoc,
      Nat.add_mul_div_left _ _ (pow_pos (by norm_num) _)]
    have hdvd : 2 ∣ 2 ^ (m - i) := dvd_pow_self 2 (by omega)
    obtain ⟨t, ht⟩ := hdvd
    rw [ht, ← mul_assoc, mul_comm c 2, mul_assoc,
      show 1 = 2 ^ 1 - 1 by rfl,
      Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod,
      Nat.and_comm (2 ^ 1 - 1), Nat.and_two_pow_sub_one_eq_mod]
    simp only [pow_one, Nat.add_mul_mod_self_left]
  · rw [if_neg hi]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hi' : i = m + (i - m) := by omega
    have h2i : 2 ^ i = 2 ^ m * 2 ^ (i - m) := by rw [← pow_add, ← hi']
    rw [h2i, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_right _ _ (pow_pos (by norm_num) _), Nat.div_eq_of_lt ha, zero_add]

lemma and_add_mul_two_pow (a b c d m : ℕ) (ha : a < 2 ^ m) (hb : b < 2 ^ m) :
    (a + c * 2 ^ m) &&& (b + d * 2 ^ m) = (a &&& b) + (c &&& d) * 2 ^ m := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hab : a &&& b < 2 ^ m := lt_of_le_of_lt Nat.and_le_left ha
  rw [Nat.testBit_and, testBit_add_mul_two_pow a c m i ha,
    testBit_add_mul_two_pow b d m i hb, testBit_add_mul_two_pow (a &&& b) (c &&& d) m i hab]
  by_cases hi : i < m
  · simp [hi, Nat.testBit_and]
  · simp [hi, Nat.testBit_and]

lemma mask_lt (k : ℕ) (hk : 1 ≤ k) :
    (∑ j ∈ range k, 2 ^ (64 * j)) * (2 ^ 28 - 1) < 2 ^ (64 * k - 36) := by
  have hle : (∑ j ∈ range k, 2 ^ (64 * j)) * (2 ^ 64 - 1) = 2 ^ (64 * k) - 1 := onesK_mul k
  have h1 : (∑ j ∈ range k, 2 ^ (64 * j)) * (2 ^ 28 - 1) * 2 ^ 36 <
      (∑ j ∈ range k, 2 ^ (64 * j)) * (2 ^ 64 - 1) + 1 := by
    have hpos : 1 ≤ ∑ j ∈ range k, 2 ^ (64 * j) := by
      have : 0 ∈ range k := mem_range.mpr (by omega)
      have := Finset.single_le_sum (f := fun j => 2 ^ (64 * j)) (fun _ _ => Nat.zero_le _) this
      simpa using this
    have hc : (2 ^ 28 - 1) * 2 ^ 36 < 2 ^ 64 - 1 := by norm_num
    nlinarith only [hpos, hc]
  rw [hle] at h1
  have hpow : 2 ^ (64 * k) = 2 ^ (64 * k - 36) * 2 ^ 36 := by
    rw [← pow_add]; congr 1; omega
  have hpos1 : 1 ≤ 2 ^ (64 * k) := Nat.one_le_pow _ _ (by norm_num)
  have h2 : (∑ j ∈ range k, 2 ^ (64 * j)) * (2 ^ 28 - 1) * 2 ^ 36 < 2 ^ (64 * k - 36) * 2 ^ 36 := by
    omega
  exact Nat.lt_of_mul_lt_mul_right h2

lemma packVal_shift_mask (g : ℕ → ℕ) (k : ℕ) (hg : ∀ j < k, g j < 2 ^ 64) :
    (packVal g k / 2 ^ 36) &&& ((∑ j ∈ range k, 2 ^ (64 * j)) * (2 ^ 28 - 1)) =
      packVal (fun j => g j / 2 ^ 36) k := by
  induction k with
  | zero => simp [packVal]
  | succ n ih =>
    have hgn : g n < 2 ^ 64 := hg n (by omega)
    have hlo : packVal g n < 2 ^ (64 * n) := packVal_lt g n (fun j hj => hg j (by omega))
    unfold packVal
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, add_mul]
    change (packVal g n + g n * 2 ^ (64 * n)) / 2 ^ 36 &&& _ =
      packVal (fun j => g j / 2 ^ 36) n + (g n / 2 ^ 36) * 2 ^ (64 * n)
    cases n with
    | zero =>
      simp only [packVal, Finset.sum_range_zero, zero_add, mul_zero, pow_zero, mul_one, one_mul, zero_mul]
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt]
      exact (Nat.div_lt_iff_lt_mul (by norm_num)).mpr (by omega)
    | succ m =>
      set N := m + 1
      set qn := g N / 2 ^ 36
      set rn := g N % 2 ^ 36
      have hdiv_mod : g N = rn + qn * 2 ^ 36 := by
        have := Nat.div_add_mod (g N) (2 ^ 36); omega
      have hqn_lt : qn < 2 ^ 28 := (Nat.div_lt_iff_lt_mul (by norm_num)).mpr (by omega)
      have hrn_lt : rn < 2 ^ 36 := Nat.mod_lt _ (by norm_num)
      have h64N : 64 * N = (64 * N - 36) + 36 := by omega
      have hpow1 : 2 ^ (64 * N) = 2 ^ (64 * N - 36) * 2 ^ 36 := by rw [← pow_add, ← h64N]
      have hsplit : (packVal g N + g N * 2 ^ (64 * N)) / 2 ^ 36 =
          (packVal g N / 2 ^ 36 + rn * 2 ^ (64 * N - 36)) + qn * 2 ^ (64 * N) := by
        have hmul : g N * 2 ^ (64 * N) = (rn * 2 ^ (64 * N - 36) + qn * 2 ^ (64 * N)) * 2 ^ 36 := by
          rw [hdiv_mod, add_mul, mul_assoc qn, mul_comm (2 ^ 36) (2 ^ (64 * N)), ← mul_assoc qn]
          conv_lhs => lhs; rw [hpow1]
          ring
        rw [hmul, Nat.add_mul_div_right _ _ (by norm_num)]; omega
      have hA_lt : packVal g N / 2 ^ 36 < 2 ^ (64 * N - 36) := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num), ← hpow1]; exact hlo
      have hX_lt : packVal g N / 2 ^ 36 + rn * 2 ^ (64 * N - 36) < 2 ^ (64 * N) := by
        rw [hpow1]
        have : rn ≤ 2 ^ 36 - 1 := by omega
        have : rn * 2 ^ (64 * N - 36) ≤ (2 ^ 36 - 1) * 2 ^ (64 * N - 36) := Nat.mul_le_mul_right _ this
        have : (2 ^ 36 - 1) * 2 ^ (64 * N - 36) + 2 ^ (64 * N - 36) = 2 ^ (64 * N - 36) * 2 ^ 36 := by
          zify [show 1 ≤ 2 ^ 36 by norm_num]; ring
        omega
      have hmask_lt1 : (∑ j ∈ range N, 2 ^ (64 * j)) * (2 ^ 28 - 1) < 2 ^ (64 * N - 36) :=
        mask_lt N (by omega)
      have hmask_lt2 : (∑ j ∈ range N, 2 ^ (64 * j)) * (2 ^ 28 - 1) < 2 ^ (64 * N) :=
        lt_of_lt_of_le hmask_lt1 (Nat.pow_le_pow_right (by norm_num) (by omega))
      rw [hsplit, mul_comm (2 ^ (64 * N)) (2 ^ 28 - 1),
        and_add_mul_two_pow _ _ qn (2 ^ 28 - 1) (64 * N) hX_lt hmask_lt2,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hqn_lt]
      have hstep := and_add_mul_two_pow (packVal g N / 2 ^ 36)
        ((∑ j ∈ range N, 2 ^ (64 * j)) * (2 ^ 28 - 1)) rn 0 (64 * N - 36) hA_lt hmask_lt1
      simp only [zero_mul, add_zero, Nat.and_zero] at hstep
      exact congrArg (· + qn * 2 ^ (64 * N)) (hstep.trans (ih (fun j hj => hg j (by omega))))

lemma packVal_sum_lanes (q : ℕ → ℕ) (k : ℕ) (hk : 1 ≤ k)
    (hsum : ∑ j ∈ range k, q j < 2 ^ 28) :
    ((packVal q k * ∑ i ∈ range k, 2 ^ (64 * i)) / 2 ^ (64 * (k - 1))) % 2 ^ 28 =
      ∑ j ∈ range k, q j := by
  have hprod : packVal q k * ∑ i ∈ range k, 2 ^ (64 * i) =
      (∑ j ∈ range k, q j * ∑ i ∈ range (k - 1 - j), 2 ^ (64 * (j + i))) +
      (∑ j ∈ range k, q j) * 2 ^ (64 * (k - 1)) +
      (∑ j ∈ range k, q j * ∑ i ∈ Ico (k - j) k, 2 ^ (64 * (j + i - k))) * 2 ^ (64 * k) := by
    unfold packVal
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j < k := mem_range.mp hj
    have hsp1 : range k = range (k - 1 - j) ∪ ({k - 1 - j} ∪ Ico (k - j) k) := by
      ext i; simp only [mem_range, mem_union, mem_singleton, mem_Ico]; omega
    have hdj1 : Disjoint (range (k - 1 - j)) ({k - 1 - j} ∪ Ico (k - j) k) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [mem_range, mem_union, mem_singleton, mem_Ico] at h1 h2; omega
    have hdj2 : Disjoint ({k - 1 - j} : Finset ℕ) (Ico (k - j) k) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [mem_singleton, mem_Ico] at h1 h2; omega
    rw [Finset.mul_sum, hsp1, Finset.sum_union hdj1, Finset.sum_union hdj2, Finset.sum_singleton]
    have hA : ∑ i ∈ range (k - 1 - j), q j * 2 ^ (64 * j) * 2 ^ (64 * i) =
        q j * ∑ i ∈ range (k - 1 - j), 2 ^ (64 * (j + i)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc, ← pow_add]; congr 2; ring
    have hB : q j * 2 ^ (64 * j) * 2 ^ (64 * (k - 1 - j)) = q j * 2 ^ (64 * (k - 1)) := by
      rw [mul_assoc, ← pow_add]; congr 2; omega
    have hC : ∑ i ∈ Ico (k - j) k, q j * 2 ^ (64 * j) * 2 ^ (64 * i) =
        q j * (∑ i ∈ Ico (k - j) k, 2 ^ (64 * (j + i - k))) * 2 ^ (64 * k) := by
      rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi => ?_
      have hi1 := (mem_Ico.mp hi).1
      rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add]; congr 2; omega
    rw [hA, hB, hC]; ring
  set L := ∑ j ∈ range k, q j * ∑ i ∈ range (k - 1 - j), 2 ^ (64 * (j + i))
  set S := ∑ j ∈ range k, q j
  set H := ∑ j ∈ range k, q j * ∑ i ∈ Ico (k - j) k, 2 ^ (64 * (j + i - k))
  have hL_lt : L < 2 ^ (64 * (k - 1)) := by
    have hsub (j : ℕ) (hj : j ∈ range k) :
        ∑ i ∈ range (k - 1 - j), 2 ^ (64 * (j + i)) ≤ ∑ m ∈ range (k - 1), 2 ^ (64 * m) := by
      have hinj : ∑ i ∈ range (k - 1 - j), 2 ^ (64 * (j + i)) =
          ∑ m ∈ (range (k - 1 - j)).image (fun i => j + i), 2 ^ (64 * m) := by
        rw [Finset.sum_image]; intro x _ y _ h; dsimp only at h; omega
      rw [hinj]
      refine Finset.sum_le_sum_of_subset fun m hm => ?_
      rcases mem_image.mp hm with ⟨i, hi, rfl⟩
      exact mem_range.mpr (by have := mem_range.mp hi; omega)
    have h1 : L ≤ S * ∑ m ∈ range (k - 1), 2 ^ (64 * m) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j hj => Nat.mul_le_mul_left (q j) (hsub j hj)
    have h2 : (∑ m ∈ range (k - 1), 2 ^ (64 * m)) * (2 ^ 64 - 1) = 2 ^ (64 * (k - 1)) - 1 :=
      onesK_mul (k - 1)
    have hS : S < 2 ^ 64 - 1 := by omega
    have h3 : S * (∑ m ∈ range (k - 1), 2 ^ (64 * m)) ≤
        (2 ^ 64 - 1) * (∑ m ∈ range (k - 1), 2 ^ (64 * m)) := Nat.mul_le_mul_right _ (le_of_lt hS)
    have hpos : 1 ≤ 2 ^ (64 * (k - 1)) := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hpowk : 2 ^ (64 * k) = 2 ^ 64 * 2 ^ (64 * (k - 1)) := by
    rw [← pow_add]; congr 1; omega
  rw [hprod, hpowk, ← mul_assoc H (2 ^ 64), add_assoc, ← add_mul S (H * 2 ^ 64),
    Nat.add_mul_div_right _ _ (pow_pos (by norm_num) _), Nat.div_eq_of_lt hL_lt, zero_add]
  have h64 : H * 2 ^ 64 = (H * 2 ^ 36) * 2 ^ 28 := by ring
  rw [h64, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsum]

lemma recip_exact (C x : ℕ) (hx1 : 1 ≤ x) (hx : x ≤ 2500) (hC : C ≤ 6000000) :
    C * (TWO36 / x + 1) / 2 ^ 36 = C / x := by
  have h236 : TWO36 = 2 ^ 36 := by norm_num [TWO36]
  rw [h236]
  set q := C / x
  set r := C % x
  set u := 2 ^ 36 / x
  set v := 2 ^ 36 % x
  have hC_eq : x * q + r = C := Nat.div_add_mod C x
  have hr_lt : r < x := Nat.mod_lt C (by omega)
  have h2_eq : x * u + v = 2 ^ 36 := Nat.div_add_mod (2 ^ 36) x
  have hv_lt : v < x := Nat.mod_lt (2 ^ 36) (by omega)
  have hlo : q * 2 ^ 36 ≤ C * (u + 1) := by nlinarith only [hC_eq, h2_eq, hv_lt]
  have hhi : C * (u + 1) < (q + 1) * 2 ^ 36 := by
    have hmul : x * (C * (u + 1)) < x * ((q + 1) * 2 ^ 36) := by
      have h1 : x * C + x * x < 2 ^ 36 := by nlinarith only [hx, hC]
      have h2 : x * (C * (u + 1)) = C * (2 ^ 36 - v + x) := by
        zify [show v ≤ 2 ^ 36 by omega]; nlinarith only [h2_eq]
      have h3 : r * 2 ^ 36 ≤ (x - 1) * 2 ^ 36 := Nat.mul_le_mul_right _ (by omega)
      have h4 : x * (q * 2 ^ 36) + r * 2 ^ 36 = C * 2 ^ 36 := by nlinarith only [hC_eq]
      nlinarith only [h1, h2, h3, h4, hC_eq, h2_eq, hr_lt, hv_lt]
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hge := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2 ^ 36)).mpr hlo
  have hlt := (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 2 ^ 36)).mpr hhi
  omega

lemma sumDivSwar_eq (C a k : ℕ) (ha : 1 ≤ a) (hak : a + k ≤ 2500) (hC : C ≤ 6000000)
    (hsum_lt : sumDivNat C a k < 2 ^ 28) :
    sumDivSwar recipPack C a k = sumDivNat C a k := by
  have hadd : ∀ j : ℕ, a + j + 1 = a + (j + 1) := fun j => by omega
  unfold sumDivSwar
  by_cases h0 : k = 0
  · subst h0; simp [sumDivNat]
  · rw [if_neg (by rw [beq_iff_eq]; exact h0)]
    by_cases h1 : k = 1
    · subst h1; simp [sumDivNat]
    · rw [if_neg (by rw [beq_iff_eq]; exact h1)]
      by_cases h2 : k = 2
      · subst h2; simp [sumDivNat, add_assoc]
      · rw [if_neg (by rw [beq_iff_eq]; exact h2)]
        by_cases h3 : k = 3
        · subst h3; simp [sumDivNat, hadd, add_assoc]
        · rw [if_neg (by rw [beq_iff_eq]; exact h3)]
          by_cases h4 : k = 4
          · subst h4; simp [sumDivNat, hadd, add_assoc]
          · rw [if_neg (by rw [beq_iff_eq]; exact h4)]
            dsimp only
            have h264 : TWO64 = 2 ^ 64 := by norm_num [TWO64]
            have h228 : TWO28 = 2 ^ 28 := by norm_num [TWO28]
            have h236 : TWO36 = 2 ^ 36 := by norm_num [TWO36]
            rw [h264, h228, Nat.shiftLeft_eq, one_mul, Nat.shiftRight_eq_div_pow,
              Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, onesK_eq, recipPack_eq]
            have hf_lt : ∀ x < 2500, (if x = 0 then 0 else TWO36 / x + 1) < 2 ^ 64 := by
              intro x _
              split_ifs
              · norm_num
              · have : TWO36 / x ≤ TWO36 := Nat.div_le_self _ _
                norm_num [TWO36] at this ⊢; omega
            rw [packVal_slice _ 2500 a k hf_lt hak]
            have hmul_pack : C * packVal (fun j => if a + j = 0 then 0 else TWO36 / (a + j) + 1) k =
                packVal (fun j => C * (TWO36 / (a + j) + 1)) k := by
              unfold packVal
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              have hne : a + j ≠ 0 := by omega
              simp only [hne, ↓reduceIte, mul_assoc]
            rw [hmul_pack]
            have hg_lt : ∀ j < k, C * (TWO36 / (a + j) + 1) < 2 ^ 64 := by
              intro j _
              have : TWO36 / (a + j) ≤ TWO36 := Nat.div_le_self _ _
              norm_num [TWO36] at this ⊢; nlinarith only [this, hC]
            rw [packVal_shift_mask _ k hg_lt]
            have hq_eq : packVal (fun j => C * (TWO36 / (a + j) + 1) / 2 ^ 36) k =
                packVal (fun j => C / (a + j)) k := by
              unfold packVal
              refine Finset.sum_congr rfl fun j hj => ?_
              have hjk : j < k := mem_range.mp hj
              dsimp only
              rw [recip_exact C (a + j) (by omega) (by omega) hC]
            rw [hq_eq]
            have hsum_eq_all : ∀ (m b : ℕ), ∑ j ∈ range m, C / (b + j) = sumDivNat C b m := by
              intro m
              induction m with
              | zero => intro b; simp [sumDivNat]
              | succ m' ihm =>
                intro b
                rw [Finset.sum_range_succ']
                simp only [add_zero, sumDivNat]
                rw [add_comm, ← ihm (b + 1)]
                congr 1
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [show b + (j + 1) = b + 1 + j by omega]
            have hsum_eq : ∑ j ∈ range k, C / (a + j) = sumDivNat C a k := hsum_eq_all k a
            rw [packVal_sum_lanes (fun j => C / (a + j)) k (by omega) (by rw [hsum_eq]; exact hsum_lt),
              hsum_eq]

def newtonStep (target x : ℕ) : ℕ :=
  if x == 0 then 0 else (x + target / x) / 2

def fastSqrt4 (target guess : ℕ) : ℕ :=
  if target == 0 then 0
  else
    let x0 := if guess == 0 then 1 else guess
    let x1 := newtonStep target x0
    let x2 := newtonStep target x1
    let x3 := newtonStep target x2
    let x4 := newtonStep target x3
    if x4 * x4 > target then x4 - 1
    else if (x4 + 1) * (x4 + 1) <= target then x4 + 1
    else x4

def fastSqrt2 (target guess : ℕ) : ℕ :=
  if target == 0 then 0
  else
    let x0 := if guess == 0 then 1 else guess
    let x1 := newtonStep target x0
    let x2 := newtonStep target x1
    if x2 * x2 > target then x2 - 1
    else if (x2 + 1) * (x2 + 1) <= target then x2 + 1
    else x2

def smallSqrt (C : ℕ) : ℕ :=
  if C < 16 then
    if C < 4 then if C == 0 then 0 else 1
    else if C < 9 then 2 else 3
  else if C < 64 then
    if C < 25 then 4 else if C < 36 then 5 else if C < 49 then 6 else 7
  else
    if C < 81 then 8 else if C < 100 then 9 else if C < 121 then 10
    else if C < 144 then 11 else if C < 169 then 12 else fastSqrt4 C 13

def D_swar (P m C : ℕ) : Option ℕ :=
  if m == 0 || C == 0 then some 0
  else if C > m * m || C > 6000000 || m > 9000 then none
  else
    let s := if C < 169 then smallSqrt C else fastSqrt4 C (min C ((552 * m) / 1000 + 1))
    if s < 2500 && s * s <= C && C < (s + 1) * (s + 1) then
      let r := C / m
      some (2 * m * r + 2 * sumDivSwar P C (r + 1) (s - r) - s * s)
    else none

lemma sumDivNat_le_mul (C a k M : ℕ) (hM : ∀ j < k, C / (a + j) ≤ M) :
    sumDivNat C a k ≤ k * M := by
  induction k generalizing a with
  | zero => simp [sumDivNat]
  | succ n ih =>
    simp only [sumDivNat]
    have h0 : C / a ≤ M := by simpa using hM 0 (by omega)
    have hrest : sumDivNat C (a + 1) n ≤ n * M :=
      ih (a + 1) (fun j hj => by rw [show a + 1 + j = a + (j + 1) by omega]; exact hM (j + 1) (by omega))
    nlinarith only [h0, hrest]

lemma D_swar_sound (m C d : ℕ) (h : D_swar recipPack m C = some d) : d = D m C := by
  unfold D_swar at h
  by_cases h0 : m = 0 ∨ C = 0
  · have hbool : (m == 0 || C == 0) = true := by
      rcases h0 with rfl | rfl <;> simp
    rw [if_pos hbool] at h
    injection h with hd
    subst hd
    unfold D Dset
    have hemp : ((Icc 1 m) ×ˢ (Icc 1 m)).filter (fun p => p.1 * p.2 ≤ C) = ∅ := by
      ext ⟨a, b⟩
      simp only [mem_filter, mem_product, mem_Icc, notMem_empty, iff_false]
      rintro ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩, hmul⟩
      rcases h0 with rfl | rfl
      · omega
      · have : 1 ≤ a * b := Nat.mul_pos ha1 hb1; omega
    rw [hemp, Finset.card_empty]
  · have hbool : (m == 0 || C == 0) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; tauto
    rw [if_neg (by simp [hbool])] at h
    by_cases hgt : (decide (C > m * m) || decide (C > 6000000) || decide (m > 9000)) = true
    · rw [if_pos hgt] at h; simp at h
    · rw [if_neg hgt] at h
      have hbounds : C ≤ m * m ∧ C ≤ 6000000 ∧ m ≤ 9000 := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hgt; omega
      dsimp only at h
      set s := if C < 169 then smallSqrt C else fastSqrt4 C (min C ((552 * m) / 1000 + 1))
      by_cases hs_ok : (decide (s < 2500) && decide (s * s ≤ C) && decide (C < (s + 1) * (s + 1))) = true
      · rw [if_pos hs_ok] at h
        injection h with hd
        subst hd
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs_ok
        obtain ⟨⟨hs2500, hs1⟩, hs2⟩ := hs_ok
        have hs_eq : s = Nat.sqrt C := Nat.eq_sqrt.mpr ⟨hs1, hs2⟩
        have hCm2 : C ≤ m ^ 2 := by rw [sq]; exact hbounds.1
        have hmpos : 0 < m := by omega
        have hr_le_s : C / m ≤ s := by
          have hr1 : C / m * m ≤ C := Nat.div_mul_le_self C m
          have hsm : s ≤ m := by nlinarith only [hs1, hbounds.1]
          by_cases hEq : s = m
          · have hCeq : C = m * m := by nlinarith only [hs1, hbounds.1, hEq]
            rw [hCeq, Nat.mul_div_cancel _ hmpos, hEq]
          · have hlt_m : s + 1 ≤ m := by omega
            have hlt : C / m < s + 1 := by nlinarith only [hr1, hs2, hlt_m]
            omega
        have hsum_lt : sumDivNat C (C / m + 1) (s - C / m) < 2 ^ 28 := by
          have hle := sumDivNat_le_mul C (C / m + 1) (s - C / m) m (fun j _ => by
            have h1 := Nat.lt_div_mul_add (a := C) (b := m) hmpos
            have h2 : C / m * m + m ≤ (C / m + 1 + j) * m := by nlinarith only [hmpos]
            have hlt : C < (C / m + 1 + j) * m := lt_of_lt_of_le h1 h2
            have hpos_d : 0 < C / m + 1 + j := Nat.add_pos_left (Nat.succ_pos _) j
            exact le_of_lt ((Nat.div_lt_iff_lt_mul hpos_d).mpr (by rw [Nat.mul_comm]; exact hlt)))
          have hs_sub : s - C / m ≤ 2500 := Nat.le_trans (Nat.sub_le s (C / m)) (le_of_lt hs2500)
          have hmul_le : (s - C / m) * m ≤ 2500 * 9000 := Nat.mul_le_mul hs_sub hbounds.2.2
          have htot_le : sumDivNat C (C / m + 1) (s - C / m) ≤ 2500 * 9000 := hle.trans hmul_le
          linarith only [htot_le]
        have hak_le : C / m + 1 + (s - C / m) ≤ 2500 := by
          have hadd_sub := Nat.add_sub_of_le hr_le_s
          linarith only [hadd_sub, hs2500]
        rw [← D_comp_eq m C hCm2]
        unfold D_comp
        dsimp only
        rw [sumDivSwar_eq C (C / m + 1) (s - C / m) (Nat.succ_le_succ (Nat.zero_le _)) hak_le hbounds.2.1 hsum_lt, ← hs_eq, sq]
      · rw [if_neg hs_ok] at h; simp at h

def exactLowLoop (P b Tb : ℕ) : ℕ → ℤ → Option ℤ
  | 0, acc => some acc
  | g + 1, acc =>
    let mg := muOf (g + 1)
    if mg == 0 then exactLowLoop P b Tb g acc
    else
      let m := b / (g + 1)
      let C := Tb / ((g + 1) * (g + 1))
      match D_swar P m C with
      | none => none
      | some d =>
        let term : ℤ := (m : ℤ) * m - 3 * (d : ℤ)
        exactLowLoop P b Tb g (acc + mg * term)

lemma exactLowLoop_sound (b K : ℕ) (hb : b ≤ 8999) (hK : K ≤ b) (acc S : ℤ)
    (h : exactLowLoop recipPack b (tot b) K acc = some S) :
    S = acc + ∑ g ∈ Icc 1 K, (ArithmeticFunction.moebius g : ℤ) *
      (((b / g : ℕ) : ℤ) ^ 2 - 3 * (D (b / g) (tot b / g ^ 2) : ℤ)) := by
  induction K generalizing acc with
  | zero =>
    simp only [exactLowLoop, Option.some.injEq] at h
    subst h
    simp
  | succ k ih =>
    have hsplit : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hmu := muOf_eq (k + 1) (by omega) (by omega)
    unfold exactLowLoop at h
    dsimp only at h
    rw [hmu] at h
    by_cases hmu0 : (ArithmeticFunction.moebius (k + 1) : ℤ) = 0
    · simp only [hmu0, beq_self_eq_true, ↓reduceIte] at h
      rw [ih (by omega) acc h, hmu0, zero_mul, zero_add]
    · simp only [beq_iff_eq, hmu0, ↓reduceIte] at h
      cases hD : D_swar recipPack (b / (k + 1)) (tot b / ((k + 1) * (k + 1))) with
      | none => rw [hD] at h; simp at h
      | some d =>
        rw [hD] at h
        have hd := D_swar_sound _ _ d hD
        rw [ih (by omega) _ h, hd]
        have hsq : (k + 1) * (k + 1) = (k + 1) ^ 2 := (sq (k + 1)).symm
        rw [hsq]; ring

def exactHighMLoop (t : Node4) (P b Tb m a g : ℕ) : ℕ → ℤ → Option ℤ
  | 0, acc => if g == a then some acc else none
  | fuel + 1, acc =>
    if g <= a then
      if g == a then some acc else none
    else
      let C := Tb / (g * g)
      let gp := max a (fastSqrt2 (Tb / (C + 1)) (g - g / (2 * C + 2)))
      if a <= gp && gp < g && C * g * g <= Tb && Tb < (C + 1) * (gp + 1) * (gp + 1) then
        match D_swar P m C with
        | none => none
        | some d =>
          let dm : ℤ := t.prefixMert g - t.prefixMert gp
          let term : ℤ := (m : ℤ) * m - 3 * (d : ℤ)
          exactHighMLoop t P b Tb m a gp fuel (acc + dm * term)
      else none

lemma sum_Ioc_eq_mert_sub (a g : ℕ) (hag : a ≤ g) (hg : g ≤ 8999) :
    ∑ x ∈ Ioc a g, (ArithmeticFunction.moebius x : ℤ) =
    (getRow segTable g).mert - (getRow segTable a).mert := by
  have h1 := (rowTable_spec g hg).2.1
  have h2 := (rowTable_spec a (by omega)).2.1
  have hsplit : Icc 1 g = Icc 1 a ∪ Ioc a g := by
    ext x; simp only [mem_Icc, mem_Ioc, mem_union]; omega
  have hdisj : Disjoint (Icc 1 a) (Ioc a g) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [mem_Icc, mem_Ioc] at hx1 hx2; omega
  rw [h1, h2, hsplit, Finset.sum_union hdisj]
  ring

lemma exactHighMLoop_sound (b m a g fuel : ℕ) (hb : b ≤ 8999) (hm : 1 ≤ m)
    (ha : b / (m + 1) ≤ a) (hg_le : g ≤ b / m) (hag : a ≤ g) (acc S : ℤ)
    (h : exactHighMLoop segTable recipPack b (tot b) m a g fuel acc = some S) :
    S = acc + ∑ x ∈ Ioc a g, (ArithmeticFunction.moebius x : ℤ) *
      (((b / x : ℕ) : ℤ) ^ 2 - 3 * (D (b / x) (tot b / x ^ 2) : ℤ)) := by
  induction fuel generalizing g acc with
  | zero =>
    unfold exactHighMLoop at h
    by_cases heq : (g == a) = true
    · rw [if_pos heq] at h
      have hga : g = a := beq_iff_eq.mp heq
      subst hga; injection h with hEq; subst hEq; simp
    · rw [if_neg heq] at h; simp at h
  | succ f ih =>
    unfold exactHighMLoop at h
    by_cases hle : g ≤ a
    · rw [if_pos hle] at h
      by_cases heq : (g == a) = true
      · rw [if_pos heq] at h
        have hga : g = a := beq_iff_eq.mp heq
        subst hga; injection h with hEq; subst hEq; simp
      · rw [if_neg heq] at h; simp at h
    · rw [if_neg hle] at h
      dsimp only at h
      set C := tot b / (g * g)
      set gp := max a (fastSqrt2 (tot b / (C + 1)) (g - g / (2 * C + 2)))
      by_cases hchk : (decide (a ≤ gp) && decide (gp < g) && decide (C * g * g ≤ tot b) &&
          decide (tot b < (C + 1) * (gp + 1) * (gp + 1))) = true
      · rw [if_pos hchk] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
        obtain ⟨⟨⟨hagp, hgpg⟩, hC1⟩, hC2⟩ := hchk
        cases hD : D_swar recipPack m C with
        | none => rw [hD] at h; simp at h
        | some d =>
          rw [hD, prefixMert_eq, prefixMert_eq] at h
          have hd := D_swar_sound m C d hD
          have hgb : g ≤ b := hg_le.trans (Nat.div_le_self b m)
          have hrec := ih gp (by omega) (by omega) _ h
          have hsplit : Ioc a g = Ioc a gp ∪ Ioc gp g := by
            ext x; simp only [mem_Ioc, mem_union]; omega
          have hdisj : Disjoint (Ioc a gp) (Ioc gp g) := by
            rw [Finset.disjoint_left]; intro x h1 h2; simp only [mem_Ioc] at h1 h2; omega
          have hconst : ∑ x ∈ Ioc gp g, (ArithmeticFunction.moebius x : ℤ) *
              (((b / x : ℕ) : ℤ) ^ 2 - 3 * (D (b / x) (tot b / x ^ 2) : ℤ)) =
              ((getRow segTable g).mert - (getRow segTable gp).mert) * ((m : ℤ) * m - 3 * (d : ℤ)) := by
            have hcongr : ∑ x ∈ Ioc gp g, (ArithmeticFunction.moebius x : ℤ) *
                (((b / x : ℕ) : ℤ) ^ 2 - 3 * (D (b / x) (tot b / x ^ 2) : ℤ)) =
                ∑ x ∈ Ioc gp g, (ArithmeticFunction.moebius x : ℤ) * ((m : ℤ) * m - 3 * (d : ℤ)) := by
              refine Finset.sum_congr rfl fun x hx => ?_
              have hx1 : gp < x ∧ x ≤ g := mem_Ioc.mp hx
              have hx_pos : 0 < x := by omega
              have hbx : b / x = m := by
                have hlo : m ≤ b / x := (Nat.le_div_iff_mul_le hx_pos).mpr
                  ((Nat.mul_le_mul_left m (hx1.2.trans hg_le)).trans (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self b m))
                have hhi : b / x < m + 1 := (Nat.div_lt_iff_lt_mul hx_pos).mpr (by
                  have h1 : b < (b / (m + 1) + 1) * (m + 1) := by
                    have := Nat.lt_div_mul_add (a := b) (b := m + 1) (by omega)
                    linarith [show (b / (m + 1) + 1) * (m + 1) = b / (m + 1) * (m + 1) + (m + 1) by ring]
                  have h2 : b / (m + 1) + 1 ≤ x := by omega
                  have h3 : (b / (m + 1) + 1) * (m + 1) ≤ x * (m + 1) := Nat.mul_le_mul_right (m + 1) h2
                  linarith)
                omega
              have hCx : tot b / x ^ 2 = C := by
                have hx2_pos : 0 < x ^ 2 := pow_pos hx_pos 2
                have hlo : C * x ^ 2 ≤ tot b := by
                  have hle_sq : x ^ 2 ≤ g * g := by rw [sq]; exact Nat.mul_le_mul hx1.2 hx1.2
                  have h1 : C * x ^ 2 ≤ C * (g * g) := Nat.mul_le_mul_left C hle_sq
                  linarith [show C * (g * g) = C * g * g by ring]
                have hhi : tot b < (C + 1) * x ^ 2 := by
                  have hge_sq : (gp + 1) * (gp + 1) ≤ x ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
                  have h1 : (C + 1) * ((gp + 1) * (gp + 1)) ≤ (C + 1) * x ^ 2 := Nat.mul_le_mul_left (C + 1) hge_sq
                  linarith [show (C + 1) * (gp + 1) * (gp + 1) = (C + 1) * ((gp + 1) * (gp + 1)) by ring]
                have hge_C : C ≤ tot b / x ^ 2 := (Nat.le_div_iff_mul_le hx2_pos).mpr hlo
                have hlt_C : tot b / x ^ 2 < C + 1 := (Nat.div_lt_iff_lt_mul hx2_pos).mpr hhi
                omega
              rw [hbx, hCx, hd, sq]
            rw [hcongr, ← Finset.sum_mul, sum_Ioc_eq_mert_sub gp g (by omega) (by omega)]
          rw [hrec, hsplit, Finset.sum_union hdisj, hconst]
          ring
      · rw [if_neg hchk] at h; simp at h

def exactHighLoop (t : Node4) (P b Tb : ℕ) : ℕ → ℤ → Option ℤ
  | 0, acc => some acc
  | m + 1, acc =>
    let mm := m + 1
    let a := b / (mm + 1)
    let hi := b / mm
    match exactHighMLoop t P b Tb mm a hi 25 acc with
    | none => none
    | some acc' => exactHighLoop t P b Tb m acc'

lemma exactHighLoop_sound (b k : ℕ) (hb : b ≤ 8999) (acc S : ℤ)
    (h : exactHighLoop segTable recipPack b (tot b) k acc = some S) :
    S = acc + ∑ x ∈ Ioc (b / (k + 1)) b, (ArithmeticFunction.moebius x : ℤ) *
      (((b / x : ℕ) : ℤ) ^ 2 - 3 * (D (b / x) (tot b / x ^ 2) : ℤ)) := by
  induction k generalizing acc with
  | zero =>
    simp only [exactHighLoop, Option.some.injEq] at h
    subst h
    simp [Nat.div_one]
  | succ m ih =>
    unfold exactHighLoop at h
    dsimp only at h
    cases hM : exactHighMLoop segTable recipPack b (tot b) (m + 1) (b / (m + 2)) (b / (m + 1)) 25 acc with
    | none => rw [hM] at h; simp at h
    | some acc' =>
      rw [hM] at h
      have hmono : b / (m + 2) ≤ b / (m + 1) := Nat.div_le_div_left (by omega) (by omega)
      have hmono2 : b / (m + 1) ≤ b := Nat.div_le_self b (m + 1)
      have hm_eq := exactHighMLoop_sound b (m + 1) (b / (m + 2)) (b / (m + 1)) 25 hb (by omega)
        le_rfl le_rfl hmono acc acc' hM
      have hrec := ih acc' h
      have hsplit : Ioc (b / (m + 2)) b = Ioc (b / (m + 2)) (b / (m + 1)) ∪ Ioc (b / (m + 1)) b := by
        ext x; simp only [mem_Ioc, mem_union]; omega
      have hdisj : Disjoint (Ioc (b / (m + 2)) (b / (m + 1))) (Ioc (b / (m + 1)) b) := by
        rw [Finset.disjoint_left]; intro x h1 h2; simp only [mem_Ioc] at h1 h2; omega
      rw [hrec, hm_eq, hsplit, Finset.sum_union hdisj]
      ring

def tailLbInt (t : Node4) (b Tb K g_hi : ℕ) : ℤ :=
  if g_hi <= K then 0
  else
    let rHi := getRow t g_hi
    let rK := getRow t K
    let d2_hi : ℤ := rHi.pmu2Hi - rK.pmu2Lo
    let M_lo : ℤ := 8800 * (b : ℤ) * b - 357222 * (Tb : ℤ)
    let M_hi : ℤ := 8801 * (b : ℤ) * b - 357216 * (Tb : ℤ)
    let prod : ℤ := if 0 <= d2_hi then M_lo * d2_hi else M_hi * d2_hi
    let t_M : ℤ := prod / (100000 * (SCALE : ℤ))
    let d_sp : ℤ := rHi.pspLo - rK.pspHi
    let d_sm : ℤ := rHi.psmHi - rK.psmLo
    let lin : ℤ := ((116 * d_sp - 284 * d_sm) * (b : ℤ)) / (100 * (SCALE : ℤ))
    let c25 := min g_hi (max K (b / 25))
    let c7 := min g_hi (max K (b / 7))
    let r25 := getRow t c25
    let r7 := getRow t c7
    let const_loss : ℤ :=
      9 * (r25.pcp - rK.pcp) + 32 * (r25.pcm - rK.pcm) +
      (r7.pcp - r25.pcp) +
      2 * (rHi.pcp - r7.pcp) + 2 * (rHi.pcm - r7.pcm)
    t_M + lin - const_loss

lemma int_ediv_le_real_div (a : ℤ) (d : ℤ) (hd : 0 < d) :
    ((a / d : ℤ) : ℝ) ≤ (a : ℝ) / (d : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [le_div_iff₀ hdR]
  have hmul : (a / d) * d ≤ a := by
    have h := Int.mul_ediv_add_emod a d
    have hr := Int.emod_nonneg a (ne_of_gt hd)
    linarith [show d * (a / d) = (a / d) * d by ring]
  exact_mod_cast hmul

set_option maxHeartbeats 800000 in
lemma tailLbInt_sound (b K g_hi : ℕ) (hb1 : 1 ≤ b) (hb : b ≤ 8999) (hKg : K ≤ g_hi) (hgb : g_hi ≤ b)
    (hc1_nat : 303 * b * b ≤ 1000 * tot b) (hc2_nat : 1000 * tot b ≤ 305 * b * b) :
    (tailLbInt segTable b (tot b) K g_hi : ℝ) ≤
    ∑ g ∈ Ioc K g_hi, ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
      (((b / g : ℕ) : ℝ) ^ 2 - 3 * (D (b / g) (tot b / g ^ 2) : ℝ)) := by
  by_cases hEq : g_hi ≤ K
  · have hEq' : g_hi = K := by omega
    subst hEq'
    simp [tailLbInt]
  · unfold tailLbInt
    rw [if_neg hEq]
    dsimp only
    let c : ℝ := (tot b : ℝ) / (b : ℝ) ^ 2
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
    have hc1 : 303 / 1000 ≤ c := by
      simp only [c, le_div_iff₀ (sq_pos_of_pos hb_pos)]
      have h1 : (303 : ℝ) * (b : ℝ) * (b : ℝ) ≤ 1000 * (tot b : ℝ) := by exact_mod_cast hc1_nat
      nlinarith only [h1]
    have hc2 : c ≤ 305 / 1000 := by
      simp only [c, div_le_iff₀ (sq_pos_of_pos hb_pos)]
      have h1 : 1000 * (tot b : ℝ) ≤ (305 : ℝ) * (b : ℝ) * (b : ℝ) := by exact_mod_cast hc2_nat
      nlinarith only [h1]
    have hKc := Kc_linear_bounds c hc1 hc2
    let c25 := min g_hi (max K (b / 25))
    let c7 := min g_hi (max K (b / 7))
    have hc_ord : K ≤ c25 ∧ c25 ≤ c7 ∧ c7 ≤ g_hi := by
      have h25_7 : b / 25 ≤ b / 7 := Nat.div_le_div_left (by omega) (by omega)
      omega
    have hpoint : ∀ g ∈ Ioc K g_hi,
        Kc c * (b : ℝ) ^ 2 * (((ArithmeticFunction.moebius g : ℤ) : ℝ) / (g : ℝ) ^ 2) +
        (116 / 100 : ℝ) * (b : ℝ) * (if ArithmeticFunction.moebius g = 1 then (1 : ℝ) / (g : ℝ) else 0) -
        (284 / 100 : ℝ) * (b : ℝ) * (if ArithmeticFunction.moebius g = -1 then (1 : ℝ) / (g : ℝ) else 0) -
        (if g ≤ c25 then
            (if ArithmeticFunction.moebius g = 1 then (9 : ℝ) else if ArithmeticFunction.moebius g = -1 then 32 else 0)
          else if g ≤ c7 then
            (if ArithmeticFunction.moebius g = 1 then (1 : ℝ) else 0)
          else
            (if ArithmeticFunction.moebius g = 1 then (2 : ℝ) else if ArithmeticFunction.moebius g = -1 then 2 else 0)) ≤
        ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
          (((b / g : ℕ) : ℝ) ^ 2 - 3 * (D (b / g) (tot b / g ^ 2) : ℝ)) := by
      intro g hg
      have hg1 : K < g ∧ g ≤ g_hi := mem_Ioc.mp hg
      have hg_pos_n : 1 ≤ g := by omega
      have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos_n
      by_cases hmu0 : ArithmeticFunction.moebius g = 0
      · simp [hmu0]
      · have hmu_pm : ArithmeticFunction.moebius g = 1 ∨ ArithmeticFunction.moebius g = -1 := by
          have habs := moebius_abs_le_one g; rw [abs_le] at habs; omega
        let x : ℝ := (b : ℝ) / (g : ℝ)
        let m : ℕ := b / g
        let C : ℕ := tot b / g ^ 2
        have hm_le : (m : ℝ) ≤ x := by
          simp only [m, x, le_div_iff₀ hg_pos]; exact_mod_cast Nat.div_mul_le_self b g
        have hx_lt : x < (m : ℝ) + 1 := by
          have hnat : b < (m + 1) * g := by
            have := Nat.lt_div_mul_add (a := b) (b := g) (by omega)
            linarith [show (m + 1) * g = b / g * g + g by ring]
          have hR : (b : ℝ) < ((m : ℝ) + 1) * (g : ℝ) := by exact_mod_cast hnat
          simp only [x, div_lt_iff₀ hg_pos]; exact hR
        have hcx2_eq : c * x ^ 2 = (tot b : ℝ) / (g : ℝ) ^ 2 := by
          simp only [c, x]; field_simp [ne_of_gt hb_pos, ne_of_gt hg_pos]
        have hC_le : (C : ℝ) ≤ c * x ^ 2 := by
          rw [hcx2_eq, le_div_iff₀ (sq_pos_of_pos hg_pos)]
          exact_mod_cast Nat.div_mul_le_self (tot b) (g ^ 2)
        have hcx2_lt : c * x ^ 2 < (C : ℝ) + 1 := by
          have hg2pos : 0 < g ^ 2 := pow_pos (by omega) 2
          have hnat : tot b < (C + 1) * g ^ 2 := by
            have := Nat.lt_div_mul_add (a := tot b) (b := g ^ 2) hg2pos
            linarith [show (C + 1) * g ^ 2 = tot b / g ^ 2 * g ^ 2 + g ^ 2 by ring]
          have hR : (tot b : ℝ) < ((C : ℝ) + 1) * (g : ℝ) ^ 2 := by exact_mod_cast hnat
          rw [hcx2_eq, div_lt_iff₀ (sq_pos_of_pos hg_pos)]; exact hR
        have hm_pos : 1 ≤ m := Nat.div_pos (by omega) hg_pos_n
        have hKc_x2 : Kc c * (b : ℝ) ^ 2 * (1 / (g : ℝ) ^ 2) = Kc c * x ^ 2 := by
          simp only [x]; field_simp [ne_of_gt hg_pos]
        have hbx : (b : ℝ) * (1 / (g : ℝ)) = x := by simp only [x]; ring
        have h_ge25_iff : g ≤ c25 ↔ 25 ≤ m := by
          constructor
          · intro hle
            have hle25 : g ≤ b / 25 := by omega
            have h1 : g * 25 ≤ b := (Nat.le_div_iff_mul_le (by omega)).mp hle25
            exact (Nat.le_div_iff_mul_le hg_pos_n).mpr (by linarith)
          · intro hm25
            have h1 : 25 * g ≤ m * g := Nat.mul_le_mul_right g hm25
            have h2 : m * g ≤ b := Nat.div_mul_le_self b g
            have hle25 : g ≤ b / 25 := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
            omega
        have h_ge7_iff : g ≤ c7 ↔ 7 ≤ m := by
          constructor
          · intro hle
            have hle7 : g ≤ b / 7 := by omega
            have h1 : g * 7 ≤ b := (Nat.le_div_iff_mul_le (by omega)).mp hle7
            exact (Nat.le_div_iff_mul_le hg_pos_n).mpr (by linarith)
          · intro hm7
            have h1 : 7 * g ≤ m * g := Nat.mul_le_mul_right g hm7
            have h2 : m * g ≤ b := Nat.div_mul_le_self b g
            have hle7 : g ≤ b / 7 := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
            omega
        by_cases hle25 : g ≤ c25
        · have hm25 : 25 ≤ m := h_ge25_iff.mp hle25
          have hx25 : 25 ≤ x := by
            have h25m : (25 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm25
            linarith only [h25m, hm_le]
          have htb := term_bounds_ge25 x c m C hx25 hc1 hc2 hm_le hx_lt hC_le hcx2_lt
          rcases hmu_pm with h1 | hm1
          · simp only [h1, hle25, ↓reduceIte, Int.cast_one, one_mul, show (1 : ℤ) ≠ -1 by decide,
              mul_zero, sub_zero]
            have h116 : (116 / 100 : ℝ) * (b : ℝ) * (1 / (g : ℝ)) = (116 / 100 : ℝ) * x := by
              rw [mul_assoc, hbx]
            linarith only [htb.1, hKc_x2, h116]
          · simp only [hm1, hle25, ↓reduceIte, Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_div,
              show (-1 : ℤ) ≠ 1 by decide, mul_zero, add_zero]
            have hkx : Kc c * (b : ℝ) ^ 2 * -(1 / (g : ℝ) ^ 2) = -(Kc c * x ^ 2) := by
              rw [mul_neg, hKc_x2]
            have h284 : (284 / 100 : ℝ) * (b : ℝ) * (1 / (g : ℝ)) = (284 / 100 : ℝ) * x := by
              rw [mul_assoc, hbx]
            linarith only [htb.2, hkx, h284]
        · have hm24 : m ≤ 24 := by
            have : ¬ 25 ≤ m := fun h => hle25 (h_ge25_iff.mpr h); omega
          have htb := term_bounds_lt25 x c m C hm_pos hm24 hc1 hc2 hm_le hx_lt hC_le hcx2_lt
          by_cases hle7 : g ≤ c7
          · have hm7 : 7 ≤ m := h_ge7_iff.mp hle7
            have hnot6 : ¬ m ≤ 6 := by omega
            simp only [hnot6, ↓reduceIte] at htb
            rcases hmu_pm with h1 | hm1
            · simp only [h1, hle25, hle7, ↓reduceIte, Int.cast_one, one_mul,
                show (1 : ℤ) ≠ -1 by decide, mul_zero, sub_zero]
              have h116 : (116 / 100 : ℝ) * (b : ℝ) * (1 / (g : ℝ)) = (116 / 100 : ℝ) * x := by
                rw [mul_assoc, hbx]
              linarith only [htb.1, hKc_x2, h116]
            · simp only [hm1, hle25, hle7, ↓reduceIte, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
                neg_div, show (-1 : ℤ) ≠ 1 by decide, mul_zero, add_zero, sub_zero]
              have hkx : Kc c * (b : ℝ) ^ 2 * -(1 / (g : ℝ) ^ 2) = -(Kc c * x ^ 2) := by
                rw [mul_neg, hKc_x2]
              have h284 : (284 / 100 : ℝ) * (b : ℝ) * (1 / (g : ℝ)) = (284 / 100 : ℝ) * x := by
                rw [mul_assoc, hbx]
              linarith only [htb.2, hkx, h284]
          · have hm6 : m ≤ 6 := by
              have : ¬ 7 ≤ m := fun h => hle7 (h_ge7_iff.mpr h); omega
            simp only [hm6, ↓reduceIte] at htb
            rcases hmu_pm with h1 | hm1
            · simp only [h1, hle25, hle7, ↓reduceIte, Int.cast_one, one_mul,
                show (1 : ℤ) ≠ -1 by decide, mul_zero, sub_zero]
              have h116 : (116 / 100 : ℝ) * (b : ℝ) * (1 / (g : ℝ)) = (116 / 100 : ℝ) * x := by
                rw [mul_assoc, hbx]
              linarith only [htb.1, hKc_x2, h116]
            · simp only [hm1, hle25, hle7, ↓reduceIte, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
                neg_div, show (-1 : ℤ) ≠ 1 by decide, mul_zero, add_zero]
              have hkx : Kc c * (b : ℝ) ^ 2 * -(1 / (g : ℝ) ^ 2) = -(Kc c * x ^ 2) := by
                rw [mul_neg, hKc_x2]
              have h284 : (284 / 100 : ℝ) * (b : ℝ) * (1 / (g : ℝ)) = (284 / 100 : ℝ) * x := by
                rw [mul_assoc, hbx]
              linarith only [htb.2, hkx, h284]
    have hsum_lb := Finset.sum_le_sum hpoint
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_lb
    have hS_pos : (0 : ℝ) < (SCALE : ℝ) := by norm_num [SCALE]
    have hrHi := rowTable_spec g_hi (by omega)
    have hrK := rowTable_spec K (by omega)
    have hr25 := rowTable_spec c25 (by omega)
    have hr7 := rowTable_spec c7 (by omega)
    have hIoc_split : ∀ (f : ℕ → ℝ) (u v : ℕ), u ≤ v →
        ∑ g ∈ Ioc u v, f g = (∑ g ∈ Icc 1 v, f g) - (∑ g ∈ Icc 1 u, f g) := by
      intro f u v huv
      have hsp : Icc 1 v = Icc 1 u ∪ Ioc u v := by ext x; simp only [mem_Icc, mem_Ioc, mem_union]; omega
      have hdj : Disjoint (Icc 1 u) (Ioc u v) := by
        rw [Finset.disjoint_left]; intro x h1 h2; simp only [mem_Icc, mem_Ioc] at h1 h2; omega
      rw [hsp, Finset.sum_union hdj]; ring
    have hIoc_splitZ : ∀ (f : ℕ → ℤ) (u v : ℕ), u ≤ v →
        ∑ g ∈ Ioc u v, f g = (∑ g ∈ Icc 1 v, f g) - (∑ g ∈ Icc 1 u, f g) := by
      intro f u v huv
      have hsp : Icc 1 v = Icc 1 u ∪ Ioc u v := by ext x; simp only [mem_Icc, mem_Ioc, mem_union]; omega
      have hdj : Disjoint (Icc 1 u) (Ioc u v) := by
        rw [Finset.disjoint_left]; intro x h1 h2; simp only [mem_Icc, mem_Ioc] at h1 h2; omega
      rw [hsp, Finset.sum_union hdj]; ring
    have htM_le : (((if 0 ≤ (getRow segTable g_hi).pmu2Hi - (getRow segTable K).pmu2Lo then
            (8800 * (b : ℤ) * b - 357222 * (tot b : ℤ)) * ((getRow segTable g_hi).pmu2Hi - (getRow segTable K).pmu2Lo)
          else
            (8801 * (b : ℤ) * b - 357216 * (tot b : ℤ)) * ((getRow segTable g_hi).pmu2Hi - (getRow segTable K).pmu2Lo)) /
          (100000 * (SCALE : ℤ)) : ℤ) : ℝ) ≤
        Kc c * (b : ℝ) ^ 2 * ∑ g ∈ Ioc K g_hi, ((ArithmeticFunction.moebius g : ℤ) : ℝ) / (g : ℝ) ^ 2 := by
      refine (int_ediv_le_real_div _ (100000 * (SCALE : ℤ)) (by norm_num [SCALE])).trans ?_
      have hd2_ub : ∑ g ∈ Ioc K g_hi, ((ArithmeticFunction.moebius g : ℤ) : ℝ) / (g : ℝ) ^ 2 ≤
          (((getRow segTable g_hi).pmu2Hi - (getRow segTable K).pmu2Lo : ℤ) : ℝ) / (SCALE : ℝ) := by
        rw [hIoc_split _ K g_hi hKg, Int.cast_sub, sub_div]
        linarith only [hrHi.2.2.2.1, hrK.2.2.1]
      have hM_lo : ((8800 * (b : ℤ) * b - 357222 * (tot b : ℤ) : ℤ) : ℝ) / 100000 ≤ Kc c * (b : ℝ) ^ 2 := by
        have htot_c : (tot b : ℝ) = c * (b : ℝ) ^ 2 := by simp only [c]; field_simp [ne_of_gt hb_pos]
        simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
        rw [htot_c]; nlinarith only [hKc.1, sq_nonneg (b : ℝ)]
      have hM_hi : Kc c * (b : ℝ) ^ 2 ≤ ((8801 * (b : ℤ) * b - 357216 * (tot b : ℤ) : ℤ) : ℝ) / 100000 := by
        have htot_c : (tot b : ℝ) = c * (b : ℝ) ^ 2 := by simp only [c]; field_simp [ne_of_gt hb_pos]
        simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
        rw [htot_c]; nlinarith only [hKc.2.1, sq_nonneg (b : ℝ)]
      have hKc_neg : Kc c * (b : ℝ) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith only [hKc.2.2.2]) (sq_nonneg _)
      by_cases hd2_nn : 0 ≤ (getRow segTable g_hi).pmu2Hi - (getRow segTable K).pmu2Lo
      · rw [if_pos hd2_nn]
        have hd2_nnR : (0 : ℝ) ≤ (((getRow segTable g_hi).pmu2Hi - (getRow segTable K).pmu2Lo : ℤ) : ℝ) / (SCALE : ℝ) := by
          have : (0 : ℝ) ≤ (((getRow segTable g_hi).pmu2Hi - (getRow segTable K).pmu2Lo : ℤ) : ℝ) := by exact_mod_cast hd2_nn
          positivity
        have h1 : Kc c * (b : ℝ) ^ 2 * ((((getRow segTable g_hi).pmu2Hi - (getRow segTable K).pmu2Lo : ℤ) : ℝ) / (SCALE : ℝ)) ≤
            Kc c * (b : ℝ) ^ 2 * ∑ g ∈ Ioc K g_hi, ((ArithmeticFunction.moebius g : ℤ) : ℝ) / (g : ℝ) ^ 2 :=
          mul_le_mul_of_nonpos_left hd2_ub hKc_neg
        have h2 : (((8800 * (b : ℤ) * b - 357222 * (tot b : ℤ) : ℤ) : ℝ) / 100000) *
            ((((getRow segTable g_hi).pmu2Hi - (getRow segTable K).pmu2Lo : ℤ) : ℝ) / (SCALE : ℝ)) ≤
            Kc c * (b : ℝ) ^ 2 * ((((getRow segTable g_hi).pmu2Hi - (getRow segTable K).pmu2Lo : ℤ) : ℝ) / (SCALE : ℝ)) :=
          mul_le_mul_of_nonneg_right hM_lo hd2_nnR
        have hcast : (((8800 * (b : ℤ) * b - 357222 * (tot b : ℤ)) *
            ((getRow segTable g_hi).pmu2Hi - (getRow segTable K).pmu2Lo) : ℤ) : ℝ) /
            ((100000 * (SCALE : ℤ) : ℤ) : ℝ) =
            (((8800 * (b : ℤ) * b - 357222 * (tot b : ℤ) : ℤ) : ℝ) / 100000) *
            ((((getRow segTable g_hi).pmu2Hi - (getRow segTable K).pmu2Lo : ℤ) : ℝ) / (SCALE : ℝ)) := by
          push_cast; ring
        linarith only [h1, h2, hcast]
      · rw [if_neg hd2_nn]
        have hd2_negR : (((getRow segTable g_hi).pmu2Hi - (getRow segTable K).pmu2Lo : ℤ) : ℝ) / (SCALE : ℝ) ≤ 0 := by
          have : (((getRow segTable g_hi).pmu2Hi - (getRow segTable K).pmu2Lo : ℤ) : ℝ) ≤ 0 := by
            have : (getRow segTable g_hi).pmu2Hi - (getRow segTable K).pmu2Lo ≤ 0 := by omega
            exact_mod_cast this
          exact div_nonpos_of_nonpos_of_nonneg this (le_of_lt hS_pos)
        have h1 : Kc c * (b : ℝ) ^ 2 * ((((getRow segTable g_hi).pmu2Hi - (getRow segTable K).pmu2Lo : ℤ) : ℝ) / (SCALE : ℝ)) ≤
            Kc c * (b : ℝ) ^ 2 * ∑ g ∈ Ioc K g_hi, ((ArithmeticFunction.moebius g : ℤ) : ℝ) / (g : ℝ) ^ 2 :=
          mul_le_mul_of_nonpos_left hd2_ub hKc_neg
        have h2 : (((8801 * (b : ℤ) * b - 357216 * (tot b : ℤ) : ℤ) : ℝ) / 100000) *
            ((((getRow segTable g_hi).pmu2Hi - (getRow segTable K).pmu2Lo : ℤ) : ℝ) / (SCALE : ℝ)) ≤
            Kc c * (b : ℝ) ^ 2 * ((((getRow segTable g_hi).pmu2Hi - (getRow segTable K).pmu2Lo : ℤ) : ℝ) / (SCALE : ℝ)) :=
          mul_le_mul_of_nonpos_right hM_hi hd2_negR
        have hcast : (((8801 * (b : ℤ) * b - 357216 * (tot b : ℤ)) *
            ((getRow segTable g_hi).pmu2Hi - (getRow segTable K).pmu2Lo) : ℤ) : ℝ) /
            ((100000 * (SCALE : ℤ) : ℤ) : ℝ) =
            (((8801 * (b : ℤ) * b - 357216 * (tot b : ℤ) : ℤ) : ℝ) / 100000) *
            ((((getRow segTable g_hi).pmu2Hi - (getRow segTable K).pmu2Lo : ℤ) : ℝ) / (SCALE : ℝ)) := by
          push_cast; ring
        linarith only [h1, h2, hcast]
    have hlin_le : ((((116 * ((getRow segTable g_hi).pspLo - (getRow segTable K).pspHi) -
            284 * ((getRow segTable g_hi).psmHi - (getRow segTable K).psmLo)) * (b : ℤ)) /
          (100 * (SCALE : ℤ)) : ℤ) : ℝ) ≤
        (116 / 100 : ℝ) * (b : ℝ) * ∑ g ∈ Ioc K g_hi, (if ArithmeticFunction.moebius g = 1 then (1 : ℝ) / (g : ℝ) else 0) -
        (284 / 100 : ℝ) * (b : ℝ) * ∑ g ∈ Ioc K g_hi, (if ArithmeticFunction.moebius g = -1 then (1 : ℝ) / (g : ℝ) else 0) := by
      refine (int_ediv_le_real_div _ (100 * (SCALE : ℤ)) (by norm_num [SCALE])).trans ?_
      have hsp_lb : (((getRow segTable g_hi).pspLo - (getRow segTable K).pspHi : ℤ) : ℝ) / (SCALE : ℝ) ≤
          ∑ g ∈ Ioc K g_hi, (if ArithmeticFunction.moebius g = 1 then (1 : ℝ) / (g : ℝ) else 0) := by
        rw [hIoc_split _ K g_hi hKg, Int.cast_sub, sub_div]
        linarith only [hrHi.2.2.2.2.1, hrK.2.2.2.2.2.1]
      have hsm_ub : ∑ g ∈ Ioc K g_hi, (if ArithmeticFunction.moebius g = -1 then (1 : ℝ) / (g : ℝ) else 0) ≤
          (((getRow segTable g_hi).psmHi - (getRow segTable K).psmLo : ℤ) : ℝ) / (SCALE : ℝ) := by
        rw [hIoc_split _ K g_hi hKg, Int.cast_sub, sub_div]
        linarith only [hrHi.2.2.2.2.2.2.2.1, hrK.2.2.2.2.2.2.1]
      have hcast : ((((116 * ((getRow segTable g_hi).pspLo - (getRow segTable K).pspHi) -
            284 * ((getRow segTable g_hi).psmHi - (getRow segTable K).psmLo)) * (b : ℤ) : ℤ) : ℝ) /
          ((100 * (SCALE : ℤ) : ℤ) : ℝ)) =
          (116 / 100 : ℝ) * (b : ℝ) * ((((getRow segTable g_hi).pspLo - (getRow segTable K).pspHi : ℤ) : ℝ) / (SCALE : ℝ)) -
          (284 / 100 : ℝ) * (b : ℝ) * ((((getRow segTable g_hi).psmHi - (getRow segTable K).psmLo : ℤ) : ℝ) / (SCALE : ℝ)) := by
        push_cast; ring
      rw [hcast]
      have h1 := mul_le_mul_of_nonneg_left hsp_lb (by positivity : (0 : ℝ) ≤ (116 / 100 : ℝ) * (b : ℝ))
      have h2 := mul_le_mul_of_nonneg_left hsm_ub (by positivity : (0 : ℝ) ≤ (284 / 100 : ℝ) * (b : ℝ))
      linarith only [h1, h2]
    have hconst_eq : ∑ g ∈ Ioc K g_hi,
        (if g ≤ c25 then
            (if ArithmeticFunction.moebius g = 1 then (9 : ℝ) else if ArithmeticFunction.moebius g = -1 then 32 else 0)
          else if g ≤ c7 then
            (if ArithmeticFunction.moebius g = 1 then (1 : ℝ) else 0)
          else
            (if ArithmeticFunction.moebius g = 1 then (2 : ℝ) else if ArithmeticFunction.moebius g = -1 then 2 else 0)) =
        ((9 * ((getRow segTable c25).pcp - (getRow segTable K).pcp) + 32 * ((getRow segTable c25).pcm - (getRow segTable K).pcm) +
          ((getRow segTable c7).pcp - (getRow segTable c25).pcp) +
          2 * ((getRow segTable g_hi).pcp - (getRow segTable c7).pcp) + 2 * ((getRow segTable g_hi).pcm - (getRow segTable c7).pcm) : ℤ) : ℝ) := by
      have hsp1 : Ioc K g_hi = Ioc K c25 ∪ (Ioc c25 c7 ∪ Ioc c7 g_hi) := by
        ext x; simp only [mem_Ioc, mem_union]; omega
      have hdj1 : Disjoint (Ioc K c25) (Ioc c25 c7 ∪ Ioc c7 g_hi) := by
        rw [Finset.disjoint_left]; intro x h1 h2; simp only [mem_Ioc, mem_union] at h1 h2; omega
      have hdj2 : Disjoint (Ioc c25 c7) (Ioc c7 g_hi) := by
        rw [Finset.disjoint_left]; intro x h1 h2; simp only [mem_Ioc] at h1 h2; omega
      rw [hsp1, Finset.sum_union hdj1, Finset.sum_union hdj2]
      have hA : ∑ g ∈ Ioc K c25, (if g ≤ c25 then
            (if ArithmeticFunction.moebius g = 1 then (9 : ℝ) else if ArithmeticFunction.moebius g = -1 then 32 else 0)
          else if g ≤ c7 then (if ArithmeticFunction.moebius g = 1 then (1 : ℝ) else 0)
          else (if ArithmeticFunction.moebius g = 1 then (2 : ℝ) else if ArithmeticFunction.moebius g = -1 then 2 else 0)) =
          9 * (((getRow segTable c25).pcp - (getRow segTable K).pcp : ℤ) : ℝ) +
          32 * (((getRow segTable c25).pcm - (getRow segTable K).pcm : ℤ) : ℝ) := by
        have h1 : ∀ g ∈ Ioc K c25,
            (if g ≤ c25 then
              (if ArithmeticFunction.moebius g = 1 then (9 : ℝ) else if ArithmeticFunction.moebius g = -1 then 32 else 0)
            else if g ≤ c7 then (if ArithmeticFunction.moebius g = 1 then (1 : ℝ) else 0)
            else (if ArithmeticFunction.moebius g = 1 then (2 : ℝ) else if ArithmeticFunction.moebius g = -1 then 2 else 0)) =
            9 * ((if ArithmeticFunction.moebius g = 1 then (1 : ℤ) else 0 : ℤ) : ℝ) +
            32 * ((if ArithmeticFunction.moebius g = -1 then (1 : ℤ) else 0 : ℤ) : ℝ) := by
          intro g hg; have hg' := (mem_Ioc.mp hg).2
          rw [if_pos hg']
          by_cases h1 : ArithmeticFunction.moebius g = 1
          · simp [h1]
          · by_cases hm1 : ArithmeticFunction.moebius g = -1 <;> simp [h1, hm1]
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Int.cast_sum, ← Int.cast_sum, hIoc_splitZ _ K c25 hc_ord.1, hIoc_splitZ _ K c25 hc_ord.1,
          ← hr25.2.2.2.2.2.2.2.2.1, ← hrK.2.2.2.2.2.2.2.2.1,
          ← hr25.2.2.2.2.2.2.2.2.2, ← hrK.2.2.2.2.2.2.2.2.2]
      have hB : ∑ g ∈ Ioc c25 c7, (if g ≤ c25 then
            (if ArithmeticFunction.moebius g = 1 then (9 : ℝ) else if ArithmeticFunction.moebius g = -1 then 32 else 0)
          else if g ≤ c7 then (if ArithmeticFunction.moebius g = 1 then (1 : ℝ) else 0)
          else (if ArithmeticFunction.moebius g = 1 then (2 : ℝ) else if ArithmeticFunction.moebius g = -1 then 2 else 0)) =
          (((getRow segTable c7).pcp - (getRow segTable c25).pcp : ℤ) : ℝ) := by
        have h1 : ∀ g ∈ Ioc c25 c7,
            (if g ≤ c25 then
              (if ArithmeticFunction.moebius g = 1 then (9 : ℝ) else if ArithmeticFunction.moebius g = -1 then 32 else 0)
            else if g ≤ c7 then (if ArithmeticFunction.moebius g = 1 then (1 : ℝ) else 0)
            else (if ArithmeticFunction.moebius g = 1 then (2 : ℝ) else if ArithmeticFunction.moebius g = -1 then 2 else 0)) =
            ((if ArithmeticFunction.moebius g = 1 then (1 : ℤ) else 0 : ℤ) : ℝ) := by
          intro g hg; have hg' := mem_Ioc.mp hg
          rw [if_neg (by omega), if_pos hg'.2]
          by_cases h1 : ArithmeticFunction.moebius g = 1 <;> simp [h1]
        rw [Finset.sum_congr rfl h1, ← Int.cast_sum, hIoc_splitZ _ c25 c7 hc_ord.2.1,
          ← hr7.2.2.2.2.2.2.2.2.1, ← hr25.2.2.2.2.2.2.2.2.1]
      have hC : ∑ g ∈ Ioc c7 g_hi, (if g ≤ c25 then
            (if ArithmeticFunction.moebius g = 1 then (9 : ℝ) else if ArithmeticFunction.moebius g = -1 then 32 else 0)
          else if g ≤ c7 then (if ArithmeticFunction.moebius g = 1 then (1 : ℝ) else 0)
          else (if ArithmeticFunction.moebius g = 1 then (2 : ℝ) else if ArithmeticFunction.moebius g = -1 then 2 else 0)) =
          2 * (((getRow segTable g_hi).pcp - (getRow segTable c7).pcp : ℤ) : ℝ) +
          2 * (((getRow segTable g_hi).pcm - (getRow segTable c7).pcm : ℤ) : ℝ) := by
        have h1 : ∀ g ∈ Ioc c7 g_hi,
            (if g ≤ c25 then
              (if ArithmeticFunction.moebius g = 1 then (9 : ℝ) else if ArithmeticFunction.moebius g = -1 then 32 else 0)
            else if g ≤ c7 then (if ArithmeticFunction.moebius g = 1 then (1 : ℝ) else 0)
            else (if ArithmeticFunction.moebius g = 1 then (2 : ℝ) else if ArithmeticFunction.moebius g = -1 then 2 else 0)) =
            2 * ((if ArithmeticFunction.moebius g = 1 then (1 : ℤ) else 0 : ℤ) : ℝ) +
            2 * ((if ArithmeticFunction.moebius g = -1 then (1 : ℤ) else 0 : ℤ) : ℝ) := by
          intro g hg; have hg' := mem_Ioc.mp hg
          rw [if_neg (by omega), if_neg (by omega)]
          by_cases h1 : ArithmeticFunction.moebius g = 1
          · simp [h1]
          · by_cases hm1 : ArithmeticFunction.moebius g = -1 <;> simp [h1, hm1]
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Int.cast_sum, ← Int.cast_sum, hIoc_splitZ _ c7 g_hi hc_ord.2.2, hIoc_splitZ _ c7 g_hi hc_ord.2.2,
          ← hrHi.2.2.2.2.2.2.2.2.1, ← hr7.2.2.2.2.2.2.2.2.1,
          ← hrHi.2.2.2.2.2.2.2.2.2, ← hr7.2.2.2.2.2.2.2.2.2]
      rw [hA, hB, hC]
      push_cast; ring
    rw [Int.cast_sub, Int.cast_add]
    linarith only [hsum_lb, htM_le, hlin_le, hconst_eq]

def tailLbIntFast (t : Node4) (b Tb K g_hi : ℕ) : ℤ :=
  if g_hi <= K then 0
  else
    let rHi := t.prefixRow g_hi
    let rK := if K == 0 then NRow.zero else t.prefixRow K
    let d2_hi : ℤ := ((rHi.p2pHi : ℤ) - rHi.p2mLo) - ((rK.p2pLo : ℤ) - rK.p2mHi)
    let M_lo : ℤ := 8800 * (b : ℤ) * b - 357222 * (Tb : ℤ)
    let M_hi : ℤ := 8801 * (b : ℤ) * b - 357216 * (Tb : ℤ)
    let prod : ℤ := if 0 <= d2_hi then M_lo * d2_hi else M_hi * d2_hi
    let t_M : ℤ := prod / (100000 * (SCALE : ℤ))
    let d_sp : ℤ := (rHi.pspLo : ℤ) - rK.pspHi
    let d_sm : ℤ := (rHi.psmHi : ℤ) - rK.psmLo
    let lin : ℤ := ((116 * d_sp - 284 * d_sm) * (b : ℤ)) / (100 * (SCALE : ℤ))
    let c25 := min g_hi (max K (b / 25))
    let c7 := min g_hi (max K (b / 7))
    let cp25 : ℤ := t.prefixPcp c25
    let cm25 : ℤ := t.prefixPcm c25
    let cp7 : ℤ := t.prefixPcp c7
    let cm7 : ℤ := t.prefixPcm c7
    let const_loss : ℤ :=
      9 * (cp25 - rK.pcp) + 32 * (cm25 - rK.pcm) +
      (cp7 - cp25) +
      2 * ((rHi.pcp : ℤ) - cp7) + 2 * ((rHi.pcm : ℤ) - cm7)
    t_M + lin - const_loss

lemma tailLbIntFast_eq (b Tb K g_hi : ℕ) :
    tailLbIntFast segTable b Tb K g_hi = tailLbInt segTable b Tb K g_hi := by
  unfold tailLbIntFast tailLbInt
  by_cases hle : g_hi ≤ K
  · simp [hle]
  · rw [if_neg hle, if_neg hle]
    dsimp only
    have hrK : (if K == 0 then NRow.zero else segTable.prefixRow K) = segTable.prefixRow K := by
      by_cases hK : K = 0
      · subst hK; simp [prefixRow_zero]
      · simp [beq_iff_eq, hK]
    rw [hrK, prefixPcp_eq, prefixPcm_eq, prefixPcp_eq, prefixPcm_eq]
    rfl

def checkBlock (t : Node4) (P a b K m_cut : ℕ) : Bool :=
  if !(1 <= a && a <= b && b <= 8999 && 1 <= m_cut) then false
  else
    let g_hi := b / m_cut
    if K > g_hi then false
    else
      let Ta := t.prefixTot a
      let Tb := if a == b then Ta else t.prefixTot b
      if !(b * b < 4 * Ta) then false
      else if K < g_hi && !(303 * b * b <= 1000 * Tb && 1000 * Tb <= 305 * b * b) then false
      else
        match exactLowLoop P b Tb K 0, exactHighLoop t P b Tb (m_cut - 1) 0 with
        | some exLow, some exHi =>
          let tl := if K < g_hi then tailLbIntFast t b Tb K g_hi else 0
          decide (3 + 4 * ((Tb : ℤ) - (Ta : ℤ)) <= 2 * (Tb : ℤ) + 1 + exLow + tl + exHi)
        | _, _ => false

lemma tot_mono {a b : ℕ} (hab : a ≤ b) : tot a ≤ tot b :=
  Finset.sum_le_sum_of_subset fun x hx => by simp only [mem_Icc] at hx ⊢; omega

lemma checkBlock_sound (a b K m_cut : ℕ) (h : checkBlock segTable recipPack a b K m_cut = true) :
    ∀ n, a ≤ n → n ≤ b → (long n).card + 2 * (atLeastAverage n).card ≤ tot n := by
  unfold checkBlock at h
  dsimp only at h
  by_cases h1 : (!(decide (1 ≤ a) && decide (a ≤ b) && decide (b ≤ 8999) && decide (1 ≤ m_cut))) = true
  · rw [if_pos h1] at h; simp at h
  · rw [if_neg h1] at h
    have h1' : (decide (1 ≤ a) && decide (a ≤ b) && decide (b ≤ 8999) && decide (1 ≤ m_cut)) = true := by
      cases hb1 : (decide (1 ≤ a) && decide (a ≤ b) && decide (b ≤ 8999) && decide (1 ≤ m_cut)) <;> simp_all
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1'
    obtain ⟨⟨⟨ha1, hab⟩, hb8999⟩, hmcut1⟩ := h1'
    by_cases h2 : K > b / m_cut
    · rw [if_pos h2] at h; simp at h
    · rw [if_neg h2] at h
      have hK_le : K ≤ b / m_cut := by omega
      have hTa_eq : segTable.prefixTot a = tot a := by
        rw [prefixTot_eq]; exact (rowTable_spec a (by omega)).1
      have hTb_eq : (if a == b then segTable.prefixTot a else segTable.prefixTot b) = tot b := by
        by_cases heq : a = b
        · subst heq; simp [hTa_eq]
        · simp only [beq_iff_eq, heq, ↓reduceIte, prefixTot_eq]; exact (rowTable_spec b hb8999).1
      rw [hTb_eq, hTa_eq] at h
      by_cases h3 : (!(decide (b * b < 4 * tot a))) = true
      · rw [if_pos h3] at h; simp at h
      · rw [if_neg h3] at h
        have hb2_lt : b * b < 4 * tot a := by
          have h3' : decide (b * b < 4 * tot a) = true := by
            cases hb3 : decide (b * b < 4 * tot a) <;> simp_all
          exact decide_eq_true_eq.mp h3'
        by_cases h4 : (decide (K < b / m_cut) && !(decide (303 * b * b ≤ 1000 * tot b) && decide (1000 * tot b ≤ 305 * b * b))) = true
        · rw [if_pos h4] at h; simp at h
        · rw [if_neg h4] at h
          cases hLow : exactLowLoop recipPack b (tot b) K 0 with
          | none => rw [hLow] at h; simp at h
          | some exLow =>
            cases hHi : exactHighLoop segTable recipPack b (tot b) (m_cut - 1) 0 with
            | none => rw [hLow, hHi] at h; simp at h
            | some exHi =>
              rw [hLow, hHi] at h
              simp only [decide_eq_true_eq, tailLbIntFast_eq] at h
              have hgb : b / m_cut ≤ b := Nat.div_le_self b m_cut
              have hLow_eq := exactLowLoop_sound b K hb8999 (hK_le.trans hgb) 0 exLow hLow
              have hHi_eq := exactHighLoop_sound b (m_cut - 1) hb8999 0 exHi hHi
              rw [show m_cut - 1 + 1 = m_cut by omega, zero_add] at hHi_eq
              rw [zero_add] at hLow_eq
              have htl_le : ((if K < b / m_cut then tailLbInt segTable b (tot b) K (b / m_cut) else 0 : ℤ) : ℝ) ≤
                  ∑ g ∈ Ioc K (b / m_cut), ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
                    (((b / g : ℕ) : ℝ) ^ 2 - 3 * (D (b / g) (tot b / g ^ 2) : ℝ)) := by
                by_cases hKlt : K < b / m_cut
                · rw [if_pos hKlt]
                  have hc12 : 303 * b * b ≤ 1000 * tot b ∧ 1000 * tot b ≤ 305 * b * b := by
                    have h4' : (decide (303 * b * b ≤ 1000 * tot b) && decide (1000 * tot b ≤ 305 * b * b)) = true := by
                      cases hb4 : (decide (303 * b * b ≤ 1000 * tot b) && decide (1000 * tot b ≤ 305 * b * b)) <;> simp_all
                    simpa only [Bool.and_eq_true, decide_eq_true_eq] using h4'
                  exact tailLbInt_sound b K (b / m_cut) (by omega) hb8999 hK_le hgb hc12.1 hc12.2
                · have hEq : K = b / m_cut := by omega
                  subst hEq
                  simp
              have hsp1 : Icc 1 b = Icc 1 K ∪ (Ioc K (b / m_cut) ∪ Ioc (b / m_cut) b) := by
                ext g; simp only [mem_Icc, mem_Ioc, mem_union]; omega
              have hdj1 : Disjoint (Icc 1 K) (Ioc K (b / m_cut) ∪ Ioc (b / m_cut) b) := by
                rw [Finset.disjoint_left]; intro g x1 x2; simp only [mem_Icc, mem_Ioc, mem_union] at x1 x2; omega
              have hdj2 : Disjoint (Ioc K (b / m_cut)) (Ioc (b / m_cut) b) := by
                rw [Finset.disjoint_left]; intro g x1 x2; simp only [mem_Ioc] at x1 x2; omega
              have hsum_R : ((exLow + (if K < b / m_cut then tailLbInt segTable b (tot b) K (b / m_cut) else 0) + exHi : ℤ) : ℝ) ≤
                  ∑ g ∈ Icc 1 b, ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
                    (((b / g : ℕ) : ℝ) ^ 2 - 3 * (D (b / g) (tot b / g ^ 2) : ℝ)) := by
                rw [hsp1, Finset.sum_union hdj1, Finset.sum_union hdj2, Int.cast_add, Int.cast_add]
                have hLowR : (exLow : ℝ) = ∑ g ∈ Icc 1 K, ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
                    (((b / g : ℕ) : ℝ) ^ 2 - 3 * (D (b / g) (tot b / g ^ 2) : ℝ)) := by
                  have h0 := congrArg (Int.cast (R := ℝ)) hLow_eq
                  simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
                    Int.cast_sum, Int.cast_pow] at h0
                  exact h0
                have hHiR : (exHi : ℝ) = ∑ g ∈ Ioc (b / m_cut) b, ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
                    (((b / g : ℕ) : ℝ) ^ 2 - 3 * (D (b / g) (tot b / g ^ 2) : ℝ)) := by
                  have h0 := congrArg (Int.cast (R := ℝ)) hHi_eq
                  simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
                    Int.cast_sum, Int.cast_pow] at h0
                  exact h0
                linarith only [hLowR, hHiR, htl_le]
              have hcombR : 4 * (tot b : ℝ) - 3 * ((Hcop b (tot b)).card : ℝ) =
                  2 * (tot b : ℝ) + 1 +
                  ∑ g ∈ Icc 1 b, ((ArithmeticFunction.moebius g : ℤ) : ℝ) *
                    (((b / g : ℕ) : ℝ) ^ 2 - 3 * (D (b / g) (tot b / g ^ 2) : ℝ)) := by
                have h0 := congrArg (Int.cast (R := ℝ)) (main_comb_identity b (by omega))
                simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
                  Int.cast_add, Int.cast_one, Int.cast_sum, Int.cast_pow] at h0
                exact h0
              have hR : (3 : ℝ) + 4 * ((tot b : ℝ) - (tot a : ℝ)) ≤
                  4 * (tot b : ℝ) - 3 * ((Hcop b (tot b)).card : ℝ) := by
                have hZ : ((3 + 4 * ((tot b : ℤ) - (tot a : ℤ)) : ℤ) : ℝ) ≤
                    ((2 * (tot b : ℤ) + 1 + exLow +
                      (if K < b / m_cut then tailLbInt segTable b (tot b) K (b / m_cut) else 0) + exHi : ℤ) : ℝ) := by
                  exact_mod_cast h
                push_cast at hZ hsum_R
                linarith only [hZ, hsum_R, hcombR]
              have hHcop_b : 3 * (Hcop b (tot b)).card + 3 ≤ 4 * tot a := by
                have h1 : (3 : ℝ) * ((Hcop b (tot b)).card : ℝ) + 3 ≤ 4 * (tot a : ℝ) := by linarith only [hR]
                have h2 : (3 * (Hcop b (tot b)).card + 3 : ℕ) ≤ 4 * tot a := by exact_mod_cast h1
                exact h2
              intro n han hnb
              have hn_tot : n ^ 2 < 4 * tot n := by
                have hle1 : n ^ 2 ≤ b * b := by rw [sq]; exact Nat.mul_le_mul hnb hnb
                have hle2 : tot a ≤ tot n := tot_mono han
                omega
              have hsub : Hcop n (tot n) ⊆ Hcop b (tot b) := by
                intro p hp
                simp only [Hcop, mem_filter, mem_product, mem_Icc] at hp ⊢
                have htn : tot n ≤ tot b := tot_mono hnb
                exact ⟨⟨⟨hp.1.1.1, hp.1.1.2.trans hnb⟩, ⟨hp.1.2.1, hp.1.2.2.trans hnb⟩⟩, hp.2.1, hp.2.2.trans htn⟩
              have hcard_le : (Hcop n (tot n)).card ≤ (Hcop b (tot b)).card := Finset.card_le_card hsub
              have htn_ge : tot a ≤ tot n := tot_mono han
              exact reduce_to_Hcop n (by omega) hn_tot (by omega)

def checkSchedV2 (t : Node4) (P : ℕ) : ℕ → List (ℕ × ℕ × ℕ) → ℕ → Bool
  | cur, [], target => cur == target
  | cur, (b, K, mc) :: rest, target =>
    cur <= b && checkBlock t P cur b K mc && checkSchedV2 t P (b + 1) rest target

lemma checkSchedV2_sound (cur target : ℕ) (sched : List (ℕ × ℕ × ℕ))
    (h : checkSchedV2 segTable recipPack cur sched target = true) :
    ∀ n, cur ≤ n → n < target → (long n).card + 2 * (atLeastAverage n).card ≤ tot n := by
  induction sched generalizing cur with
  | nil =>
    simp only [checkSchedV2, beq_iff_eq] at h
    intro n h1 h2; omega
  | cons hd tl ih =>
    rcases hd with ⟨b, K, mc⟩
    simp only [checkSchedV2, Bool.and_eq_true, decide_eq_true_eq] at h
    intro n h1 h2
    by_cases hle : n ≤ b
    · exact checkBlock_sound cur b K mc h.1.2 n h1 hle
    · exact ih (b + 1) h.2 n (by omega) h2

/-! ### Part 4: SWAR finite-range certificates for 246 <= n < 9000 and final assembly -/
def sc0 : List (ℕ × ℕ × ℕ) := [
  (246,71,3), (247,16,15), (248,16,15), (249,16,15), (250,58,3), (251,16,15), (252,62,3), (253,16,15), (254,16,15), (255,70,3),
  (256,70,3), (257,17,15), (258,67,3), (259,17,15), (260,67,3), (261,67,3), (262,67,3), (263,17,15), (264,62,3), (265,17,15),
  (266,65,3), (267,59,3), (268,59,3), (269,17,15), (270,65,3), (271,18,15), (272,18,15), (273,18,15), (274,59,3), (275,18,15),
  (276,53,3), (277,18,15), (278,18,15), (279,18,15), (280,57,3), (281,18,15), (282,58,3), (283,18,15), (284,18,15), (285,19,15),
  (286,58,3), (287,19,15), (288,62,3), (289,19,15), (290,55,3)
]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
def part3_cert_0 :
    PLift (checkSchedV2 segTable recipPack 246 sc0 291 = true) :=
  ⟨by decide +kernel⟩

def sc1 : List (ℕ × ℕ × ℕ) := [
  (291,19,15), (292,53,3), (293,19,15), (294,53,3), (295,19,15), (296,19,15), (297,19,15), (298,57,3), (299,19,15), (300,66,3),
  (301,20,15), (302,58,3), (303,58,3), (304,59,3), (305,20,15), (306,57,3), (307,20,15), (308,59,3), (309,59,3), (310,55,3),
  (311,20,15), (312,53,3), (313,20,15), (314,20,15), (315,62,3), (316,67,3), (317,21,15), (318,61,3), (319,21,15), (320,69,3),
  (321,21,15), (322,71,3), (323,21,15), (324,65,3), (325,70,3), (326,74,3), (327,71,3), (328,73,3), (329,21,15), (330,62,3),
  (331,22,15), (332,69,3), (333,70,3)
]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
def part3_cert_1 :
    PLift (checkSchedV2 segTable recipPack 291 sc1 334 = true) :=
  ⟨by decide +kernel⟩

def sc2 : List (ℕ × ℕ × ℕ) := [
  (334,67,3), (335,22,15), (336,71,3), (337,22,15), (338,70,3), (339,22,15), (340,67,3), (341,22,15), (342,70,3), (343,22,15),
  (344,66,3), (345,66,3), (346,69,3), (347,23,15), (348,82,3), (349,23,15), (350,61,3), (351,69,3), (352,66,3), (353,23,15),
  (354,61,3), (355,23,15), (356,61,3), (357,67,3), (358,69,3), (359,23,15), (360,70,3), (361,24,15), (362,24,15), (363,24,15),
  (364,69,3), (365,73,3), (366,71,3), (367,24,15), (368,66,3), (369,24,15), (370,78,3), (371,24,15), (372,69,3)
]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
def part3_cert_2 :
    PLift (checkSchedV2 segTable recipPack 334 sc2 373 = true) :=
  ⟨by decide +kernel⟩

def sc3 : List (ℕ × ℕ × ℕ) := [
  (373,24,15), (374,74,3), (375,69,3), (376,66,3), (377,25,15), (378,74,3), (379,25,15), (380,83,3), (381,69,3), (382,74,3),
  (383,25,15), (384,74,3), (385,77,3), (386,69,3), (387,67,3), (388,67,3), (389,25,15), (390,67,3), (391,26,15), (392,71,3),
  (393,77,3), (394,71,3), (395,26,15), (396,73,3), (397,26,15), (398,74,3), (399,42,5), (400,78,3), (401,26,15), (402,78,3),
  (403,26,15), (404,93,3), (405,83,3), (406,79,3), (407,77,3), (408,73,3)
]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
def part3_cert_3 :
    PLift (checkSchedV2 segTable recipPack 373 sc3 409 = true) :=
  ⟨by decide +kernel⟩

def sc4 : List (ℕ × ℕ × ℕ) := [
  (409,27,15), (410,74,3), (411,78,3), (412,85,3), (413,27,15), (414,78,3), (415,82,3), (416,87,3), (417,83,3), (418,79,3),
  (419,27,15), (420,85,3), (421,28,15), (422,77,3), (423,79,3), (424,77,3), (425,73,3), (426,73,3), (427,70,3), (428,69,3),
  (429,67,3), (430,71,3), (431,73,3), (432,69,3), (433,28,15), (434,77,3), (435,78,3), (436,73,3), (437,59,3), (438,71,3),
  (439,29,15), (440,67,3), (441,69,3), (442,69,3)
]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
def part3_cert_4 :
    PLift (checkSchedV2 segTable recipPack 409 sc4 443 = true) :=
  ⟨by decide +kernel⟩

def sc5 : List (ℕ × ℕ × ℕ) := [
  (443,29,15), (444,65,3), (445,70,3), (446,55,3), (447,66,3), (448,66,3), (449,29,15), (450,67,3), (451,62,3), (452,66,3),
  (453,70,3), (454,67,3), (455,70,3), (456,74,3), (457,66,3), (458,66,3), (459,66,3), (460,66,3), (461,30,15), (462,73,3),
  (463,30,15), (464,71,3), (465,73,3), (466,73,3), (467,31,15), (468,58,3), (469,31,15), (470,57,3), (471,57,3), (472,58,3),
  (473,31,15), (474,67,3), (475,66,3), (476,65,3), (477,67,3), (478,73,3), (479,31,15)
]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
def part3_cert_5 :
    PLift (checkSchedV2 segTable recipPack 443 sc5 480 = true) :=
  ⟨by decide +kernel⟩

def sc6 : List (ℕ × ℕ × ℕ) := [
  (480,73,3), (481,77,3), (482,67,3), (483,73,3), (484,69,3), (485,78,3), (486,71,3), (487,61,3), (488,69,3), (489,73,3),
  (490,67,3), (491,32,15), (492,73,3), (493,32,15), (494,73,3), (495,67,3), (496,77,3), (497,65,3), (498,65,3), (499,69,3),
  (500,59,3), (501,67,3), (502,66,3), (503,33,15), (504,57,3), (505,59,3), (506,59,3), (507,65,3), (508,55,3), (509,33,15),
  (510,57,3), (511,61,3), (512,71,3), (513,58,3), (514,62,3), (515,59,3), (516,62,3)
]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
def part3_cert_6 :
    PLift (checkSchedV2 segTable recipPack 480 sc6 517 = true) :=
  ⟨by decide +kernel⟩

def sc7 : List (ℕ × ℕ × ℕ) := [
  (517,57,3), (518,57,3), (519,71,3), (520,73,3), (521,66,3), (522,66,3), (523,34,15), (524,61,3), (525,59,3), (526,58,3),
  (527,67,3), (528,65,3), (529,65,3), (530,73,3), (531,71,3), (532,77,3), (533,70,3), (534,73,3), (535,69,3), (536,62,3),
  (537,69,3), (538,83,3), (539,69,3), (540,78,3), (541,69,3), (542,61,3), (543,62,3), (544,62,3), (545,62,3), (546,69,3),
  (547,71,3), (548,62,3), (549,41,5), (550,78,3), (551,70,3), (552,70,3)
]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
def part3_cert_7 :
    PLift (checkSchedV2 segTable recipPack 517 sc7 553 = true) :=
  ⟨by decide +kernel⟩

def sc8 : List (ℕ × ℕ × ℕ) := [
  (553,69,3), (554,73,3), (555,78,3), (556,86,3), (557,69,3), (558,69,3), (559,86,3), (560,71,3), (561,83,3), (562,74,3),
  (563,77,3), (564,71,3), (565,77,3), (566,83,3), (567,78,3), (568,79,3), (569,74,3), (570,85,3), (571,70,3), (572,83,3),
  (573,78,3), (574,77,3), (575,71,3), (576,74,3), (577,83,3), (578,70,3), (579,77,3), (580,74,3), (581,46,5), (582,82,3),
  (583,70,3), (584,70,3)
]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
def part3_cert_8 :
    PLift (checkSchedV2 segTable recipPack 553 sc8 585 = true) :=
  ⟨by decide +kernel⟩

def sc9 : List (ℕ × ℕ × ℕ) := [
  (585,77,3), (586,39,5), (587,74,3), (588,78,3), (589,77,3), (590,71,3), (591,70,3), (592,77,3), (593,78,3), (594,77,3),
  (595,73,3), (596,74,3), (597,83,3), (598,71,3), (599,78,3), (600,74,3), (601,65,3), (602,69,3), (603,70,3), (604,67,3),
  (605,66,3), (606,69,3), (607,69,3), (608,82,3), (609,67,3), (610,67,3), (611,70,3), (612,71,3), (613,71,3), (614,71,3),
  (615,67,3), (616,73,3), (617,74,3), (618,71,3)
]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
def part3_cert_9 :
    PLift (checkSchedV2 segTable recipPack 585 sc9 619 = true) :=
  ⟨by decide +kernel⟩

def sc10 : List (ℕ × ℕ × ℕ) := [
  (619,69,3), (620,61,3), (621,74,3), (622,70,3), (623,66,3), (624,69,3), (625,69,3), (626,71,3), (627,66,3), (628,67,3),
  (629,70,3), (630,69,3), (631,67,3), (632,66,3), (633,66,3), (634,67,3), (635,74,3), (636,71,3), (637,74,3), (638,71,3),
  (639,82,3), (640,66,3), (641,59,3), (642,59,3), (643,71,3), (644,77,3), (645,59,3), (646,67,3), (647,69,3), (648,71,3),
  (649,73,3), (650,65,3), (651,71,3), (652,74,3), (653,73,3)
]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
def part3_cert_10 :
    PLift (checkSchedV2 segTable recipPack 619 sc10 654 = true) :=
  ⟨by decide +kernel⟩

def sc11 : List (ℕ × ℕ × ℕ) := [
  (654,69,3), (655,70,3), (656,67,3), (657,66,3), (658,61,3), (659,65,3), (660,70,3), (661,62,3), (662,66,3), (663,62,3),
  (664,65,3), (665,67,3), (666,62,3), (667,66,3), (668,61,3), (669,61,3), (670,62,3), (671,62,3), (672,66,3), (673,62,3),
  (674,66,3), (675,62,3), (676,62,3), (677,61,3), (678,59,3), (679,59,3), (680,66,3), (681,66,3), (682,66,3), (683,62,3),
  (684,69,3), (685,65,3), (686,57,3), (687,66,3), (688,66,3), (689,53,3), (690,59,3)
]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
def part3_cert_11 :
    PLift (checkSchedV2 segTable recipPack 654 sc11 691 = true) :=
  ⟨by decide +kernel⟩

def sc12 : List (ℕ × ℕ × ℕ) := [
  (691,66,3), (692,62,3), (693,65,3), (694,59,3), (695,69,3), (696,65,3), (697,59,3), (698,58,3), (699,65,3), (700,66,3),
  (701,62,3), (702,67,3), (703,67,3), (704,65,3), (705,62,3), (706,61,3), (707,62,3), (708,57,3), (709,53,3), (710,61,3),
  (711,57,3), (712,58,3), (713,65,3), (714,58,3), (715,57,3), (716,61,3), (717,66,3), (718,65,3), (719,62,3), (720,69,3),
  (721,57,3), (722,61,3), (723,57,3), (724,59,3), (725,55,3), (726,58,3), (727,57,3), (728,62,3), (729,51,3)
]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
def part3_cert_12 :
    PLift (checkSchedV2 segTable recipPack 691 sc12 730 = true) :=
  ⟨by decide +kernel⟩

def sc13 : List (ℕ × ℕ × ℕ) := [
  (730,53,3), (731,53,3), (732,51,3), (733,58,3), (734,55,3), (735,53,3), (736,59,3), (737,51,3), (738,66,3), (739,58,3),
  (740,47,3), (741,47,3), (742,58,3), (743,51,3), (744,51,3), (745,57,3), (746,59,3), (747,58,3), (748,69,3), (749,59,3),
  (750,59,3), (751,61,3), (752,58,3), (753,67,3), (754,55,3), (755,58,3), (756,57,3), (757,59,3), (758,55,3), (759,51,3),
  (760,57,3), (761,62,3), (762,61,3), (763,62,3), (764,59,3), (765,57,3), (766,57,3), (767,51,3), (768,57,3), (769,47,3),
  (770,58,3)
]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
def part3_cert_13 :
    PLift (checkSchedV2 segTable recipPack 730 sc13 771 = true) :=
  ⟨by decide +kernel⟩

def sc14 : List (ℕ × ℕ × ℕ) := [
  (771,55,3), (772,58,3), (773,51,3), (774,59,3), (775,55,3), (776,61,3), (777,61,3), (778,62,3), (779,66,3), (780,58,3),
  (781,69,3), (782,61,3), (783,55,3), (784,57,3), (785,58,3), (786,59,3), (787,51,3), (788,55,3), (789,59,3), (790,53,3),
  (791,51,3), (792,51,3), (793,55,3), (794,51,3), (795,57,3), (796,43,3), (797,47,3), (798,51,3), (799,51,3), (800,55,3),
  (801,47,3), (802,58,3), (803,58,3), (804,51,3), (805,51,3), (806,58,3), (807,51,3), (808,58,3), (809,53,3), (810,51,3),
  (811,42,3), (812,46,3), (813,47,3)
]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
def part3_cert_14 :
    PLift (checkSchedV2 segTable recipPack 771 sc14 814 = true) :=
  ⟨by decide +kernel⟩

def sc15 : List (ℕ × ℕ × ℕ) := [
  (814,46,3), (815,46,3), (816,43,3), (817,47,3), (818,41,3), (819,46,3), (820,47,3), (821,51,3), (822,47,3), (823,53,3),
  (824,47,3), (825,47,3), (826,53,3), (827,46,3), (828,57,3), (829,57,3), (830,53,3), (831,57,3), (832,53,3), (833,53,3),
  (834,58,3), (835,53,3), (836,53,3), (837,46,3), (838,51,3), (839,47,3), (840,42,3), (841,46,3), (842,55,3), (843,46,3),
  (844,53,3), (845,51,3), (846,53,3), (847,53,3), (848,58,3), (849,47,3), (850,53,3), (851,59,3), (852,55,3), (853,57,3),
  (854,51,3), (855,58,3), (856,57,3), (857,47,3), (858,55,3), (859,53,3)
]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
def part3_cert_15 :
    PLift (checkSchedV2 segTable recipPack 814 sc15 860 = true) :=
  ⟨by decide +kernel⟩

def sc16 : List (ℕ × ℕ × ℕ) := [
  (860,59,3), (861,57,3), (862,47,3), (863,57,3), (864,61,3), (865,53,3), (866,57,3), (867,53,3), (868,51,3), (869,57,3),
  (870,59,3), (871,57,3), (872,51,3), (873,57,3), (874,61,3), (875,57,3), (876,55,3), (877,51,3), (878,53,3), (879,53,3),
  (880,61,3), (881,57,3), (882,58,3), (883,46,3), (884,53,3), (885,53,3), (886,62,3), (887,58,3), (888,61,3), (889,62,3),
  (890,55,3), (891,58,3), (892,57,3), (893,43,3), (894,42,3), (895,51,3), (896,47,3), (897,59,3), (898,51,3), (899,59,3),
  (900,53,3), (901,51,3), (902,55,3)
]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
def part3_cert_16 :
    PLift (checkSchedV2 segTable recipPack 860 sc16 903 = true) :=
  ⟨by decide +kernel⟩

def sc17 : List (ℕ × ℕ × ℕ) := [
  (903,46,3), (904,57,3), (905,51,3), (906,51,3), (907,47,3), (908,42,3), (909,43,3), (910,43,3), (911,46,3), (912,42,3),
  (913,43,3), (914,42,3), (915,51,3), (916,42,3), (917,51,3), (918,47,3), (919,41,3), (920,46,3), (921,51,3), (922,51,3),
  (923,43,3), (924,53,3), (925,38,3), (926,43,3), (927,42,3), (928,43,3), (929,42,3), (930,41,3), (931,46,3), (932,47,3),
  (933,51,3), (934,47,3), (935,47,3), (936,47,3), (937,46,3), (938,47,3), (939,46,3), (940,46,3), (941,42,3), (942,53,3),
  (943,47,3), (944,46,3), (945,42,3), (946,43,3), (947,41,3), (948,41,3), (949,42,3), (950,42,3), (951,46,3), (952,42,3)
]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
def part3_cert_17 :
    PLift (checkSchedV2 segTable recipPack 903 sc17 953 = true) :=
  ⟨by decide +kernel⟩

def sc18 : List (ℕ × ℕ × ℕ) := [
  (953,47,3), (954,42,3), (955,51,3), (956,41,3), (957,47,3), (958,42,3), (959,39,3), (960,42,3), (961,42,3), (962,51,3),
  (963,42,3), (964,41,3), (965,38,3), (966,38,3), (967,46,3), (968,43,3), (969,47,3), (970,42,3), (971,42,3), (972,43,3),
  (973,41,3), (974,39,3), (975,38,3), (976,39,3), (977,43,3), (978,41,3), (979,41,3), (980,43,3), (981,41,3), (982,46,3),
  (983,47,3), (984,47,3), (985,47,3), (986,41,3), (987,39,3), (988,39,3), (989,43,3), (990,43,3), (991,42,3), (992,41,3),
  (993,42,3), (994,42,3), (995,47,3), (996,43,3), (997,42,3), (998,42,3), (999,43,3), (1000,43,3), (1001,41,3), (1002,41,3),
  (1003,42,3), (1004,39,3), (1005,42,3)
]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
def part3_cert_18 :
    PLift (checkSchedV2 segTable recipPack 953 sc18 1006 = true) :=
  ⟨by decide +kernel⟩

def sc19 : List (ℕ × ℕ × ℕ) := [
  (1006,42,3), (1007,43,3), (1008,39,3), (1009,39,3), (1010,38,3), (1011,47,3), (1012,43,3), (1013,43,3), (1014,41,3), (1015,41,3),
  (1016,41,3), (1017,42,3), (1018,42,3), (1019,39,3), (1020,46,3), (1021,41,3), (1022,42,3), (1023,39,3), (1024,42,3), (1025,41,3),
  (1026,42,3), (1027,43,3), (1028,43,3), (1029,42,3), (1030,42,3), (1031,41,3), (1032,41,3), (1033,41,3), (1034,41,3), (1035,39,3),
  (1036,41,3), (1037,41,3), (1038,41,3), (1039,41,3), (1040,42,3), (1041,41,3), (1042,38,3), (1043,51,3), (1044,41,3), (1045,39,3),
  (1046,41,3), (1047,41,3), (1048,38,3), (1049,43,3), (1050,42,3), (1051,41,3), (1052,41,3), (1053,43,3), (1054,41,3), (1055,41,3),
  (1056,41,3), (1057,41,3), (1058,42,3), (1059,41,3), (1060,42,3)
]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
def part3_cert_19 :
    PLift (checkSchedV2 segTable recipPack 1006 sc19 1061 = true) :=
  ⟨by decide +kernel⟩

def sc20 : List (ℕ × ℕ × ℕ) := [
  (1061,41,3), (1062,42,3), (1063,41,3), (1064,41,3), (1065,41,3), (1066,41,3), (1067,41,3), (1068,41,3), (1069,39,3), (1070,42,3),
  (1071,42,3), (1072,42,3), (1073,39,3), (1074,41,3), (1075,41,3), (1076,42,3), (1077,42,3), (1078,43,3), (1079,41,3), (1080,42,3),
  (1081,41,3), (1082,41,3), (1083,41,3), (1084,43,3), (1085,41,3), (1086,41,3), (1087,42,3), (1088,42,3), (1089,42,3), (1090,42,3),
  (1091,41,3), (1092,39,3), (1093,41,3), (1094,39,3), (1095,38,3), (1096,38,3), (1097,39,3), (1098,39,3), (1099,41,3), (1100,41,3),
  (1101,41,3), (1102,41,3), (1103,41,3), (1104,41,3), (1105,42,3), (1106,41,3), (1107,41,3), (1108,39,3), (1109,38,3), (1110,38,3),
  (1111,38,3), (1112,38,3), (1113,37,3), (1114,37,3), (1115,39,3), (1116,39,3)
]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
def part3_cert_20 :
    PLift (checkSchedV2 segTable recipPack 1061 sc20 1117 = true) :=
  ⟨by decide +kernel⟩

def sc21 : List (ℕ × ℕ × ℕ) := [
  (1117,39,3), (1118,37,3), (1119,38,3), (1120,38,3), (1121,38,3), (1122,39,3), (1123,37,3), (1124,37,3), (1125,37,3), (1126,35,3),
  (1127,38,3), (1128,38,3), (1129,35,3), (1130,41,3), (1131,39,3), (1132,37,3), (1133,37,3), (1134,35,3), (1135,37,3), (1136,37,3),
  (1137,34,3), (1138,38,3), (1139,37,3), (1140,37,3), (1141,37,3), (1142,38,3), (1143,41,3), (1144,37,3), (1145,37,3), (1146,39,3),
  (1147,37,3), (1148,35,3), (1149,35,3), (1150,37,3), (1151,35,3), (1152,35,3), (1153,34,3), (1154,37,3), (1155,37,3), (1156,37,3),
  (1157,37,3), (1158,37,3), (1159,37,3), (1160,37,3), (1161,38,3), (1162,39,3), (1163,37,3), (1164,35,3), (1165,37,3), (1166,38,3),
  (1167,35,3), (1168,37,3), (1169,35,3), (1170,34,3), (1171,37,3), (1172,37,3), (1173,37,3), (1174,37,3), (1175,37,3), (1176,37,3)
]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
def part3_cert_21 :
    PLift (checkSchedV2 segTable recipPack 1117 sc21 1177 = true) :=
  ⟨by decide +kernel⟩

def sc22 : List (ℕ × ℕ × ℕ) := [
  (1177,37,3), (1178,37,3), (1179,37,3), (1180,37,3), (1181,39,3), (1182,37,3), (1183,35,3), (1184,38,3), (1185,38,3), (1186,37,3),
  (1187,37,3), (1188,37,3), (1189,34,3), (1190,35,3), (1191,34,3), (1192,34,3), (1193,34,3), (1194,34,3), (1195,34,3), (1196,35,3),
  (1197,38,3), (1198,38,3), (1199,37,3), (1200,38,3), (1201,37,3), (1202,35,3), (1203,39,3), (1204,37,3), (1205,35,3), (1206,35,3),
  (1207,34,3), (1208,34,3), (1209,35,3), (1210,37,3), (1211,37,3), (1212,35,3), (1213,37,3), (1214,35,3), (1215,37,3), (1216,34,3),
  (1217,34,3), (1218,34,3), (1219,37,3), (1220,35,3), (1221,35,3), (1222,35,3), (1223,35,3), (1224,37,3), (1225,37,3), (1226,37,3),
  (1227,35,3), (1228,35,3), (1229,34,3), (1230,34,3), (1231,37,3), (1232,37,3), (1233,33,3), (1234,35,3), (1235,34,3), (1236,37,3),
  (1237,35,3), (1238,35,3)
]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
def part3_cert_22 :
    PLift (checkSchedV2 segTable recipPack 1177 sc22 1239 = true) :=
  ⟨by decide +kernel⟩

def sc23 : List (ℕ × ℕ × ℕ) := [
  (1239,35,3), (1240,37,3), (1241,35,3), (1242,37,3), (1243,35,3), (1244,37,3), (1245,37,3), (1246,37,3), (1247,34,3), (1248,35,3),
  (1249,35,3), (1250,34,3), (1251,34,3), (1252,34,3), (1253,33,3), (1254,34,3), (1255,35,3), (1256,35,3), (1257,35,3), (1258,37,3),
  (1260,62,5), (1261,35,3), (1262,34,3), (1263,34,3), (1264,33,3), (1265,34,3), (1266,33,3), (1267,33,3), (1268,33,3), (1269,35,3),
  (1270,33,3), (1271,35,3), (1272,34,3), (1273,31,3), (1274,34,3), (1275,33,3), (1276,33,3), (1277,33,3), (1278,37,3), (1279,34,3),
  (1280,34,3), (1281,35,3), (1282,35,3), (1283,33,3), (1284,34,3), (1285,34,3), (1286,33,3), (1287,31,3), (1288,33,3), (1290,70,5),
  (1291,34,3), (1292,34,3), (1293,33,3), (1294,34,3), (1295,34,3), (1296,37,3), (1297,35,3), (1298,33,3), (1299,35,3), (1300,37,3),
  (1301,33,3), (1302,33,3)
]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
def part3_cert_23 :
    PLift (checkSchedV2 segTable recipPack 1239 sc23 1303 = true) :=
  ⟨by decide +kernel⟩

def sc24 : List (ℕ × ℕ × ℕ) := [
  (1303,34,3), (1304,35,3), (1305,34,3), (1306,35,3), (1307,35,3), (1308,33,3), (1309,34,3), (1310,34,3), (1311,35,3), (1312,34,3),
  (1313,35,3), (1314,34,3), (1315,31,3), (1316,34,3), (1317,34,3), (1318,35,3), (1320,71,5), (1321,34,3), (1322,34,3), (1323,37,3),
  (1324,34,3), (1325,34,3), (1326,35,3), (1327,34,3), (1328,35,3), (1329,34,3), (1330,35,3), (1331,35,3), (1332,35,3), (1333,34,3),
  (1334,38,3), (1335,37,3), (1336,37,3), (1337,37,3), (1338,35,3), (1339,37,3), (1340,35,3), (1341,34,3), (1342,34,3), (1343,33,3),
  (1344,33,3), (1345,33,3), (1346,34,3), (1347,35,3), (1348,34,3), (1349,34,3), (1350,34,3), (1351,33,3), (1352,34,3), (1353,31,3),
  (1354,33,3), (1355,34,3), (1356,33,3), (1357,35,3), (1358,33,3), (1359,35,3), (1360,33,3), (1361,33,3), (1362,33,3), (1363,31,3),
  (1364,31,3), (1365,31,3), (1366,33,3)
]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
def part3_cert_24 :
    PLift (checkSchedV2 segTable recipPack 1303 sc24 1367 = true) :=
  ⟨by decide +kernel⟩

def sc25 : List (ℕ × ℕ × ℕ) := [
  (1367,34,3), (1368,33,3), (1369,33,3), (1370,37,3), (1371,34,3), (1372,33,3), (1373,33,3), (1374,34,3), (1375,34,3), (1376,31,3),
  (1377,34,3), (1378,33,3), (1379,31,3), (1380,33,3), (1381,33,3), (1382,31,3), (1383,33,3), (1384,34,3), (1385,34,3), (1386,34,3),
  (1387,33,3), (1388,33,3), (1389,33,3), (1390,33,3), (1391,31,3), (1392,34,3), (1393,33,3), (1394,33,3), (1395,33,3), (1396,31,3),
  (1397,34,3), (1398,31,3), (1399,34,3), (1400,33,3), (1401,31,3), (1402,31,3), (1403,33,3), (1404,31,3), (1405,31,3), (1406,31,3),
  (1407,31,3), (1408,33,3), (1409,31,3), (1410,34,3), (1411,31,3), (1412,31,3), (1413,31,3), (1414,31,3), (1415,31,3), (1416,31,3),
  (1417,31,3), (1418,30,3), (1419,33,3), (1420,30,3), (1421,31,3), (1422,31,3), (1423,31,3), (1424,31,3), (1425,31,3), (1426,31,3),
  (1427,30,3), (1428,31,3), (1429,30,3), (1430,33,3), (1431,31,3), (1432,33,3), (1433,30,3), (1434,31,3)
]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
def part3_cert_25 :
    PLift (checkSchedV2 segTable recipPack 1367 sc25 1435 = true) :=
  ⟨by decide +kernel⟩

def sc26 : List (ℕ × ℕ × ℕ) := [
  (1435,31,3), (1436,31,3), (1437,31,3), (1438,31,3), (1439,31,3), (1440,31,3), (1441,31,3), (1442,31,3), (1443,33,3), (1444,31,3),
  (1445,31,3), (1446,31,3), (1447,30,3), (1448,30,3), (1449,30,3), (1450,30,3), (1451,30,3), (1452,31,3), (1453,33,3), (1454,31,3),
  (1455,31,3), (1456,31,3), (1457,33,3), (1458,33,3), (1459,29,3), (1460,30,3), (1461,31,3), (1462,31,3), (1463,31,3), (1464,31,3),
  (1465,30,3), (1466,30,3), (1467,30,3), (1468,31,3), (1470,57,5), (1471,30,3), (1472,29,3), (1473,30,3), (1474,30,3), (1475,31,3),
  (1476,31,3), (1477,30,3), (1478,30,3), (1479,31,3), (1480,30,3), (1481,30,3), (1482,31,3), (1483,30,3), (1484,31,3), (1485,31,3),
  (1486,31,3), (1487,30,3), (1488,31,3), (1489,31,3), (1490,30,3), (1491,29,3), (1492,31,3), (1493,30,3), (1494,29,3), (1495,30,3),
  (1496,31,3), (1497,31,3), (1498,31,3), (1499,30,3), (1500,31,3), (1501,30,3), (1502,30,3), (1503,30,3), (1504,29,3), (1505,29,3)
]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
def part3_cert_26 :
    PLift (checkSchedV2 segTable recipPack 1435 sc26 1506 = true) :=
  ⟨by decide +kernel⟩

def sc27 : List (ℕ × ℕ × ℕ) := [
  (1506,29,3), (1507,31,3), (1508,31,3), (1509,31,3), (1510,30,3), (1511,31,3), (1512,31,3), (1513,30,3), (1514,30,3), (1515,31,3),
  (1516,29,3), (1517,29,3), (1518,29,3), (1519,30,3), (1520,30,3), (1521,30,3), (1522,30,3), (1523,29,3), (1524,31,3), (1525,30,3),
  (1526,29,3), (1527,30,3), (1528,31,3), (1530,59,5), (1531,29,3), (1532,30,3), (1533,31,3), (1534,29,3), (1535,30,3), (1536,29,3),
  (1537,29,3), (1538,30,3), (1539,30,3), (1540,31,3), (1541,29,3), (1542,29,3), (1543,30,3), (1544,29,3), (1545,29,3), (1546,30,3),
  (1547,29,3), (1548,29,3), (1549,26,3), (1550,30,3), (1551,30,3), (1552,29,3), (1554,62,5), (1555,29,3), (1556,29,3), (1557,26,3),
  (1558,26,3), (1560,53,5), (1561,26,3), (1562,26,3), (1563,29,3), (1564,29,3), (1565,29,3), (1566,29,3), (1567,23,3), (1568,23,3),
  (1569,26,3), (1570,26,3), (1571,29,3), (1572,26,3), (1573,26,3), (1574,26,3), (1575,26,3), (1576,23,3), (1577,29,3), (1578,29,3),
  (1579,29,3)
]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
def part3_cert_27 :
    PLift (checkSchedV2 segTable recipPack 1506 sc27 1580 = true) :=
  ⟨by decide +kernel⟩

def sc28 : List (ℕ × ℕ × ℕ) := [
  (1580,26,3), (1581,26,3), (1582,29,3), (1583,23,3), (1584,26,3), (1585,23,3), (1586,26,3), (1587,23,3), (1588,23,3), (1590,58,5),
  (1591,26,3), (1592,26,3), (1593,23,3), (1594,22,3), (1595,23,3), (1596,23,3), (1597,26,3), (1598,23,3), (1599,23,3), (1600,26,3),
  (1601,23,3), (1602,23,3), (1603,23,3), (1604,23,3), (1605,23,3), (1606,26,3), (1607,23,3), (1608,23,3), (1609,23,3), (1610,23,3),
  (1611,26,3), (1612,23,3), (1613,22,3), (1614,23,3), (1615,23,3), (1616,23,3), (1617,26,3), (1618,23,3), (1619,22,3), (1620,22,3),
  (1621,22,3), (1622,23,3), (1623,23,3), (1624,23,3), (1625,22,3), (1626,23,3), (1627,26,3), (1628,23,3), (1629,23,3), (1630,23,3),
  (1631,22,3), (1632,23,3), (1633,22,3), (1634,26,3), (1635,23,3), (1636,23,3), (1637,22,3), (1638,23,3), (1639,26,3), (1640,23,3),
  (1641,23,3), (1642,26,3), (1643,22,3), (1644,23,3), (1645,22,3), (1646,22,3), (1647,22,3), (1648,22,3), (1650,85,3), (1651,22,3),
  (1652,22,3), (1653,23,3), (1654,23,3), (1655,22,3), (1656,22,3), (1657,22,3), (1658,22,3), (1659,23,3), (1660,21,3), (1661,23,3),
  (1662,22,3), (1663,21,3), (1664,22,3), (1665,22,3), (1666,23,3)
]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
def part3_cert_28 :
    PLift (checkSchedV2 segTable recipPack 1580 sc28 1667 = true) :=
  ⟨by decide +kernel⟩

def sc29 : List (ℕ × ℕ × ℕ) := [
  (1667,21,3), (1668,21,3), (1669,21,3), (1670,22,3), (1671,22,3), (1672,23,3), (1673,22,3), (1674,21,3), (1675,22,3), (1676,22,3),
  (1677,23,3), (1678,23,3), (1680,73,3), (1681,21,3), (1682,21,3), (1683,21,3), (1684,22,3), (1685,21,3), (1686,22,3), (1687,22,3),
  (1688,21,3), (1689,21,3), (1690,21,3), (1691,22,3), (1692,21,3), (1693,22,3), (1694,21,3), (1695,21,3), (1696,22,3), (1697,21,3),
  (1698,22,3), (1699,22,3), (1700,21,3), (1701,21,3), (1702,21,3), (1703,22,3), (1704,22,3), (1705,22,3), (1706,19,3), (1707,21,3),
  (1708,21,3), (1710,73,3), (1711,19,3), (1712,21,3), (1713,21,3), (1714,19,3), (1715,21,3), (1716,21,3), (1717,21,3), (1718,21,3),
  (1719,21,3), (1720,21,3), (1721,19,3), (1722,21,3), (1723,21,3), (1724,21,3), (1725,21,3), (1726,21,3), (1727,21,3), (1728,19,3),
  (1729,21,3), (1730,19,3), (1731,21,3), (1732,22,3), (1733,19,3), (1734,19,3), (1735,17,3), (1736,19,3), (1737,19,3), (1738,21,3),
  (1740,77,3), (1741,19,3), (1742,19,3), (1743,19,3), (1744,19,3), (1745,19,3), (1746,19,3), (1747,19,3), (1748,19,3), (1749,19,3),
  (1750,21,3), (1751,21,3), (1752,19,3), (1753,21,3), (1754,19,3), (1755,19,3), (1756,19,3), (1757,19,3), (1758,19,3), (1759,19,3),
  (1760,19,3)
]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
def part3_cert_29 :
    PLift (checkSchedV2 segTable recipPack 1667 sc29 1761 = true) :=
  ⟨by decide +kernel⟩

def sc30 : List (ℕ × ℕ × ℕ) := [
  (1761,21,3), (1762,19,3), (1764,85,3), (1765,21,3), (1766,19,3), (1767,19,3), (1768,19,3), (1770,78,3), (1771,19,3), (1772,19,3),
  (1773,19,3), (1774,19,3), (1775,19,3), (1776,19,3), (1777,19,3), (1778,21,3), (1779,19,3), (1780,19,3), (1781,19,3), (1782,21,3),
  (1783,19,3), (1784,19,3), (1785,19,3), (1786,21,3), (1787,19,3), (1788,19,3), (1789,21,3), (1790,19,3), (1791,19,3), (1792,19,3),
  (1793,19,3), (1794,21,3), (1795,19,3), (1796,21,3), (1797,22,3), (1798,21,3), (1800,82,3), (1801,19,3), (1802,19,3), (1803,19,3),
  (1804,17,3), (1806,78,3), (1807,21,3), (1808,19,3), (1809,17,3), (1810,19,3), (1811,19,3), (1812,19,3), (1813,19,3), (1814,19,3),
  (1815,19,3), (1816,17,3), (1817,17,3), (1818,17,3), (1819,17,3), (1820,17,3), (1821,17,3), (1822,19,3), (1823,19,3), (1824,19,3),
  (1825,19,3), (1826,19,3), (1827,33,2), (1828,33,2), (1830,71,3), (1831,17,3), (1832,19,3), (1833,19,3), (1834,17,3), (1835,17,3),
  (1836,17,3), (1837,17,3), (1838,19,3), (1839,19,3), (1840,19,3), (1841,17,3), (1842,17,3), (1843,19,3), (1844,17,3), (1845,31,2),
  (1846,17,3), (1848,67,3), (1849,17,3), (1850,31,2), (1851,17,3), (1852,31,2), (1853,31,2)
]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
def part3_cert_30 :
    PLift (checkSchedV2 segTable recipPack 1761 sc30 1854 = true) :=
  ⟨by decide +kernel⟩

def sc31 : List (ℕ × ℕ × ℕ) := [
  (1854,31,2), (1855,31,2), (1856,31,2), (1857,31,2), (1858,33,2), (1860,69,3), (1861,17,3), (1862,17,3), (1863,15,3), (1864,31,2),
  (1865,17,3), (1866,17,3), (1867,31,2), (1868,15,3), (1869,31,2), (1870,17,3), (1872,77,3), (1873,31,2), (1874,17,3), (1875,31,2),
  (1876,31,2), (1877,31,2), (1878,33,2), (1879,31,2), (1880,30,2), (1881,31,2), (1882,31,2), (1883,31,2), (1884,31,2), (1885,31,2),
  (1886,15,3), (1887,17,3), (1888,31,2), (1890,59,3), (1891,15,3), (1892,17,3), (1893,31,2), (1894,17,3), (1895,15,3), (1896,31,2),
  (1897,31,2), (1898,30,2), (1899,29,2), (1900,31,2), (1901,31,2), (1902,30,2), (1903,31,2), (1904,31,2), (1905,17,3), (1906,15,3),
  (1907,15,3), (1908,30,2), (1909,30,2), (1910,30,2), (1911,30,2), (1912,30,2), (1914,71,3), (1915,31,2), (1916,30,2), (1917,30,2),
  (1918,30,2), (1920,66,3), (1921,30,2), (1922,30,2), (1923,30,2), (1924,14,3), (1925,15,3), (1926,29,2), (1927,29,2), (1928,30,2),
  (1929,30,2), (1930,29,2), (1932,67,3), (1933,29,2), (1934,14,3)
]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
def part3_cert_31 :
    PLift (checkSchedV2 segTable recipPack 1854 sc31 1935 = true) :=
  ⟨by decide +kernel⟩

def sc32 : List (ℕ × ℕ × ℕ) := [
  (1935,29,2), (1936,15,3), (1938,73,3), (1939,30,2), (1940,26,2), (1941,29,2), (1942,29,2), (1943,30,2), (1944,30,2), (1945,29,2),
  (1946,29,2), (1947,14,3), (1948,30,2), (1950,61,3), (1951,29,2), (1952,30,2), (1953,29,2), (1954,29,2), (1955,14,3), (1956,14,3),
  (1957,14,3), (1958,30,2), (1959,29,2), (1960,30,2), (1961,29,2), (1962,26,2), (1963,29,2), (1964,29,2), (1965,30,2), (1966,29,2),
  (1968,78,3), (1969,29,2), (1970,29,2), (1971,29,2), (1972,29,2), (1974,69,3), (1975,26,2), (1976,26,2), (1977,29,2), (1978,29,2),
  (1980,59,3), (1981,29,2), (1982,29,2), (1983,29,2), (1984,26,2), (1985,29,2), (1986,30,2), (1987,26,2), (1988,23,2), (1989,26,2),
  (1990,29,2), (1992,74,3), (1993,29,2), (1994,29,2), (1995,29,2), (1996,29,2), (1997,26,2), (1998,26,2), (1999,26,2), (2000,26,2),
  (2001,29,2), (2002,29,2), (2003,29,2), (2004,26,2), (2005,26,2), (2006,26,2), (2007,26,2), (2008,26,2), (2010,61,3), (2011,26,2),
  (2012,26,2), (2013,26,2), (2014,29,2)
]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
def part3_cert_32 :
    PLift (checkSchedV2 segTable recipPack 1935 sc32 2015 = true) :=
  ⟨by decide +kernel⟩

def sc33 : List (ℕ × ℕ × ℕ) := [
  (2016,69,3), (2017,26,2), (2018,23,2), (2019,26,2), (2020,23,2), (2021,23,2), (2022,23,2), (2023,26,2), (2024,23,2), (2025,23,2),
  (2026,23,2), (2028,70,3), (2029,23,2), (2030,26,2), (2031,26,2), (2032,29,2), (2033,23,2), (2034,23,2), (2035,23,2), (2036,23,2),
  (2037,26,2), (2038,23,2), (2040,58,3), (2041,23,2), (2042,26,2), (2043,23,2), (2044,26,2), (2046,66,3), (2047,26,2), (2048,23,2),
  (2049,23,2), (2050,22,2), (2052,71,3), (2053,22,2), (2054,23,2), (2055,23,2), (2056,23,2), (2058,67,3), (2059,23,2), (2060,23,2),
  (2061,23,2), (2062,23,2), (2063,22,2), (2064,22,2), (2065,23,2), (2066,22,2), (2067,23,2), (2068,23,2), (2070,57,3), (2071,21,2),
  (2072,23,2), (2073,23,2), (2074,23,2), (2075,23,2), (2076,23,2), (2077,23,2), (2078,26,2), (2079,23,2), (2080,23,2), (2081,22,2),
  (2082,23,2), (2083,22,2), (2084,22,2), (2085,23,2), (2086,23,2), (2087,22,2), (2088,22,2), (2089,23,2), (2090,23,2), (2091,22,2),
  (2092,23,2), (2093,22,2), (2094,23,2), (2095,22,2), (2096,23,2), (2097,22,2), (2098,23,2), (2100,51,3), (2101,22,2), (2102,22,2),
  (2103,21,2), (2104,22,2)
]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
def part3_cert_33 :
    PLift (checkSchedV2 segTable recipPack 2015 sc33 2105 = true) :=
  ⟨by decide +kernel⟩

def sc34 : List (ℕ × ℕ × ℕ) := [
  (2106,67,3), (2107,23,2), (2108,22,2), (2109,22,2), (2110,21,2), (2112,69,3), (2113,22,2), (2114,22,2), (2115,22,2), (2116,23,2),
  (2117,22,2), (2118,21,2), (2119,21,2), (2120,21,2), (2121,23,2), (2122,21,2), (2123,21,2), (2124,22,2), (2125,21,2), (2126,21,2),
  (2127,22,2), (2128,21,2), (2130,55,3), (2131,21,2), (2132,21,2), (2133,22,2), (2134,22,2), (2135,22,2), (2136,22,2), (2137,22,2),
  (2138,21,2), (2139,21,2), (2140,22,2), (2142,55,3), (2143,22,2), (2144,21,2), (2145,21,2), (2146,21,2), (2147,22,2), (2148,22,2),
  (2149,21,2), (2150,22,2), (2151,22,2), (2152,21,2), (2153,21,2), (2154,21,2), (2155,23,2), (2156,21,2), (2157,22,2), (2158,19,2),
  (2160,51,3), (2161,22,2), (2162,21,2), (2163,21,2), (2164,21,2), (2165,21,2), (2166,21,2), (2167,21,2), (2168,21,2), (2169,21,2),
  (2170,21,2), (2171,19,2), (2172,19,2), (2173,19,2), (2174,21,2), (2175,19,2), (2176,21,2), (2178,66,3), (2179,21,2), (2180,19,2),
  (2181,19,2), (2182,21,2), (2184,47,3), (2185,19,2), (2186,21,2), (2187,21,2), (2188,19,2), (2190,53,3), (2191,17,2), (2192,21,2),
  (2193,19,2), (2194,19,2), (2195,17,2), (2196,17,2), (2197,21,2), (2198,19,2), (2199,19,2), (2200,19,2), (2201,19,2), (2202,19,2),
  (2203,19,2)
]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
def part3_cert_34 :
    PLift (checkSchedV2 segTable recipPack 2105 sc34 2204 = true) :=
  ⟨by decide +kernel⟩

def sc35 : List (ℕ × ℕ × ℕ) := [
  (2204,19,2), (2205,19,2), (2206,19,2), (2207,17,2), (2208,19,2), (2209,17,2), (2210,19,2), (2211,19,2), (2212,19,2), (2213,21,2),
  (2214,22,2), (2215,19,2), (2216,19,2), (2217,19,2), (2218,17,2), (2220,46,3), (2221,19,2), (2222,17,2), (2223,17,2), (2224,17,2),
  (2226,53,3), (2227,17,2), (2228,19,2), (2229,17,2), (2230,19,2), (2231,19,2), (2232,19,2), (2233,17,2), (2234,17,2), (2235,17,2),
  (2236,17,2), (2237,19,2), (2238,17,2), (2239,17,2), (2240,17,2), (2241,17,2), (2242,17,2), (2244,53,3), (2245,19,2), (2246,19,2),
  (2247,17,2), (2248,19,2), (2250,47,3), (2251,19,2), (2252,17,2), (2253,17,2), (2254,17,2), (2255,17,2), (2256,17,2), (2257,17,2),
  (2258,17,2), (2259,17,2), (2260,17,2), (2262,55,3), (2263,17,2), (2264,15,2), (2265,15,2), (2266,17,2), (2268,51,3), (2269,17,2),
  (2270,17,2), (2271,17,2), (2272,17,2), (2273,17,2), (2274,17,2), (2275,17,2), (2276,17,2), (2277,19,2), (2278,17,2), (2280,39,3),
  (2281,17,2), (2282,17,2), (2283,17,2), (2284,15,2), (2285,15,2), (2286,17,2), (2287,15,2), (2288,17,2), (2289,17,2), (2290,19,2),
  (2291,17,2), (2292,15,2), (2293,17,2), (2294,15,2), (2295,17,2), (2296,15,2), (2297,17,2), (2298,15,2), (2299,15,2), (2300,17,2),
  (2301,15,2), (2302,17,2), (2303,15,2), (2304,15,2), (2305,17,2), (2306,17,2), (2307,15,2), (2308,15,2), (2310,31,3), (2311,17,2),
  (2312,15,2), (2313,17,2), (2314,15,2), (2315,15,2), (2316,15,2), (2317,15,2), (2318,15,2), (2319,15,2), (2320,15,2), (2321,15,2)
]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
def part3_cert_35 :
    PLift (checkSchedV2 segTable recipPack 2204 sc35 2322 = true) :=
  ⟨by decide +kernel⟩

def sc36 : List (ℕ × ℕ × ℕ) := [
  (2322,15,2), (2323,14,2), (2324,15,2), (2325,15,2), (2326,15,2), (2327,14,2), (2328,15,2), (2329,15,2), (2330,14,2), (2331,14,2),
  (2332,15,2), (2333,15,2), (2334,14,2), (2335,14,2), (2336,15,2), (2337,14,2), (2338,14,2), (2340,38,3), (2341,15,2), (2342,15,2),
  (2343,14,2), (2344,15,2), (2346,46,3), (2347,15,2), (2348,15,2), (2349,14,2), (2350,14,2), (2352,43,3), (2353,14,2), (2354,14,2),
  (2355,15,2), (2356,14,2), (2357,14,2), (2358,14,2), (2359,14,2), (2360,14,2), (2361,14,2), (2362,14,2), (2363,13,2), (2364,14,2),
  (2365,14,2), (2366,15,2), (2367,14,2), (2368,14,2), (2370,38,3), (2371,14,2), (2372,14,2), (2373,15,2), (2374,14,2), (2376,46,3),
  (2377,14,2), (2378,14,2), (2379,14,2), (2380,14,2), (2381,14,2), (2382,14,2), (2383,13,2), (2384,14,2), (2385,14,2), (2386,14,2),
  (2387,14,2), (2388,14,2), (2389,14,2), (2390,14,2), (2391,14,2), (2392,13,2), (2394,41,3), (2395,13,2), (2396,14,2), (2397,13,2),
  (2398,13,2), (2400,39,3), (2401,14,2), (2402,13,2), (2403,14,2), (2404,14,2), (2405,13,2), (2406,14,2), (2407,13,2), (2408,13,2),
  (2409,14,2), (2410,14,2), (2411,13,2), (2412,14,2), (2413,13,2), (2414,13,2), (2415,13,2), (2416,13,2), (2418,42,3), (2419,13,2),
  (2420,13,2), (2421,13,2), (2422,14,2), (2424,47,3), (2425,13,2), (2426,13,2), (2427,13,2), (2428,13,2), (2430,35,3), (2431,13,2),
  (2432,14,2), (2433,13,2), (2434,13,2), (2436,39,3), (2437,13,2), (2438,13,2), (2439,13,2), (2440,13,2), (2442,43,3), (2443,13,2),
  (2444,13,2), (2445,13,2), (2446,13,2), (2448,43,3), (2449,13,2), (2450,13,2), (2451,13,2), (2452,13,2), (2453,11,2), (2454,13,2),
  (2455,13,2), (2456,13,2), (2457,13,2)
]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
def part3_cert_36 :
    PLift (checkSchedV2 segTable recipPack 2322 sc36 2458 = true) :=
  ⟨by decide +kernel⟩

def sc37 : List (ℕ × ℕ × ℕ) := [
  (2458,13,2), (2460,34,3), (2461,13,2), (2462,13,2), (2463,13,2), (2464,13,2), (2465,13,2), (2466,13,2), (2467,13,2), (2468,13,2),
  (2469,13,2), (2470,11,2), (2471,11,2), (2472,13,2), (2473,11,2), (2474,13,2), (2475,13,2), (2476,11,2), (2478,38,3), (2479,13,2),
  (2480,13,2), (2481,13,2), (2482,13,2), (2484,43,3), (2485,11,2), (2486,13,2), (2487,11,2), (2488,11,2), (2490,35,3), (2491,11,2),
  (2492,11,2), (2493,11,2), (2494,11,2), (2496,41,3), (2497,11,2), (2498,11,2), (2499,11,2), (2500,11,2), (2501,11,2), (2502,11,2),
  (2503,11,2), (2504,11,2), (2505,11,2), (2506,11,2), (2508,35,3), (2509,11,2), (2510,11,2), (2511,10,2), (2512,11,2), (2513,11,2),
  (2514,10,2), (2515,11,2), (2516,10,2), (2517,10,2), (2518,11,2), (2520,23,3), (2521,11,2), (2522,11,2), (2523,11,2), (2524,11,2),
  (2526,42,3), (2527,11,2), (2528,11,2), (2529,11,2), (2530,11,2), (2532,43,3), (2533,10,2), (2534,11,2), (2535,11,2), (2536,11,2),
  (2538,41,3), (2539,10,2), (2540,11,2), (2541,11,2), (2542,11,2), (2543,10,2), (2544,10,2), (2545,11,2), (2546,11,2), (2547,11,2),
  (2548,11,2), (2550,29,3), (2551,11,2), (2552,10,2), (2553,11,2), (2554,11,2), (2556,41,3), (2557,10,2), (2558,11,2), (2559,11,2),
  (2560,11,2), (2562,33,3), (2563,10,2), (2564,11,2), (2565,10,2), (2566,11,2), (2568,41,3), (2569,11,2), (2570,11,2), (2571,10,2),
  (2572,10,2), (2574,31,3), (2575,11,2), (2576,10,2), (2577,11,2), (2578,10,2), (2580,30,3), (2581,10,2), (2582,10,2), (2583,10,2),
  (2584,10,2), (2585,10,2), (2586,10,2), (2587,10,2), (2588,10,2), (2590,41,3), (2592,41,3), (2593,10,2), (2594,10,2), (2595,10,2),
  (2596,10,2), (2598,41,3), (2599,10,2), (2600,10,2), (2601,10,2), (2602,10,2), (2604,30,3), (2605,11,2), (2606,10,2), (2607,10,2),
  (2608,10,2), (2610,23,3), (2611,10,2), (2612,10,2)
]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
def part3_cert_37 :
    PLift (checkSchedV2 segTable recipPack 2458 sc37 2613 = true) :=
  ⟨by decide +kernel⟩

def sc38 : List (ℕ × ℕ × ℕ) := [
  (2613,10,2), (2614,10,2), (2615,7,2), (2616,7,2), (2617,10,2), (2618,10,2), (2619,10,2), (2620,10,2), (2622,33,3), (2623,10,2),
  (2624,10,2), (2625,10,2), (2626,10,2), (2628,37,3), (2629,7,2), (2630,10,2), (2631,10,2), (2632,10,2), (2634,37,3), (2635,7,2),
  (2636,10,2), (2637,10,2), (2638,10,2), (2640,23,3), (2641,7,2), (2642,7,2), (2643,7,2), (2644,7,2), (2646,29,3), (2647,7,2),
  (2648,7,2), (2649,7,2), (2650,7,2), (2652,29,3), (2653,7,2), (2654,7,2), (2655,7,2), (2656,7,2), (2658,37,3), (2660,35,3),
  (2661,10,2), (2662,7,2), (2664,35,3), (2665,7,2), (2666,7,2), (2667,7,2), (2668,7,2), (2670,23,3), (2671,7,2), (2672,7,2),
  (2673,7,2), (2674,7,2), (2676,37,3), (2677,7,2), (2678,7,2), (2679,7,2), (2680,7,2), (2682,35,3), (2683,7,2), (2684,7,2),
  (2685,7,2), (2686,7,2), (2688,26,3), (2689,7,2), (2690,7,2), (2691,7,2), (2692,7,2), (2694,37,3), (2695,7,2), (2696,7,2),
  (2697,7,2), (2698,7,2), (2700,22,3), (2701,7,2), (2702,7,2), (2703,7,2), (2704,7,2), (2706,30,3), (2707,7,2), (2708,7,2),
  (2709,7,2), (2710,7,2), (2712,33,3), (2713,7,2), (2714,7,2), (2715,7,2), (2716,7,2), (2718,33,3), (2719,7,2), (2720,7,2),
  (2721,7,2), (2722,7,2), (2724,34,3), (2725,7,2), (2726,7,2), (2727,7,2), (2728,7,2), (2730,15,3), (2731,7,2), (2732,7,2),
  (2733,7,2), (2734,7,2), (2736,30,3), (2737,7,2), (2738,6,2), (2739,7,2), (2740,7,2), (2742,33,3), (2743,7,2), (2744,6,2),
  (2745,7,2), (2746,7,2), (2748,33,3), (2749,7,2), (2750,7,2), (2751,7,2), (2752,7,2), (2754,31,3), (2755,7,2), (2756,7,2),
  (2757,6,2), (2758,7,2), (2760,19,3), (2761,7,2), (2762,7,2), (2763,7,2), (2764,7,2), (2766,34,3), (2767,7,2), (2768,6,2),
  (2769,7,2), (2770,6,2), (2772,19,3), (2773,6,2), (2774,7,2), (2775,6,2), (2776,6,2), (2778,30,3), (2779,7,2), (2780,6,2),
  (2781,7,2), (2782,6,2), (2784,29,3), (2785,6,2), (2786,6,2), (2787,6,2), (2788,6,2), (2790,19,3), (2791,6,2), (2792,7,2),
  (2793,6,2), (2794,6,2), (2796,30,3), (2797,6,2), (2798,6,2), (2800,31,3), (2802,30,3)
]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
def part3_cert_38 :
    PLift (checkSchedV2 segTable recipPack 2613 sc38 2803 = true) :=
  ⟨by decide +kernel⟩

def sc39 : List (ℕ × ℕ × ℕ) := [
  (2803,6,2), (2804,6,2), (2805,6,2), (2806,6,2), (2808,26,3), (2809,6,2), (2810,6,2), (2811,6,2), (2812,6,2), (2814,21,3),
  (2815,6,2), (2816,6,2), (2817,6,2), (2818,6,2), (2820,17,3), (2821,6,2), (2822,6,2), (2823,6,2), (2824,6,2), (2826,29,3),
  (2827,6,2), (2828,6,2), (2829,6,2), (2830,6,2), (2832,29,3), (2833,6,2), (2834,6,2), (2835,6,2), (2836,6,2), (2838,22,3),
  (2839,6,2), (2840,6,2), (2841,6,2), (2842,6,2), (2844,26,3), (2845,6,2), (2846,6,2), (2847,6,2), (2848,6,2), (2850,15,3),
  (2851,6,2), (2852,6,2), (2853,6,2), (2854,6,2), (2856,19,3), (2857,6,2), (2858,6,2), (2860,29,3), (2862,26,3), (2863,6,2),
  (2864,6,2), (2865,6,2), (2866,6,2), (2868,29,3), (2870,26,3), (2871,6,2), (2872,6,2), (2874,30,3), (2875,6,2), (2876,6,2),
  (2877,6,2), (2878,5,2), (2880,15,3), (2881,6,2), (2882,6,2), (2883,6,2), (2884,5,2), (2886,19,3), (2887,6,2), (2888,6,2),
  (2889,5,2), (2890,6,2), (2892,26,3), (2893,5,2), (2894,5,2), (2895,5,2), (2896,6,2), (2898,17,3), (2900,35,3), (2901,6,2),
  (2902,6,2), (2904,21,3), (2905,5,2), (2906,5,2), (2907,5,2), (2908,5,2), (2910,15,3), (2912,35,3), (2913,5,2), (2914,5,2),
  (2916,23,3), (2917,5,2), (2918,6,2), (2919,5,2), (2920,5,2), (2922,23,3), (2923,5,2), (2924,5,2), (2926,31,3), (2928,22,3),
  (2929,5,2), (2930,5,2), (2931,5,2), (2932,5,2), (2934,22,3), (2935,5,2), (2936,5,2), (2937,5,2), (2938,5,2), (2940,23,2),
  (2941,5,2), (2942,5,2), (2943,5,2), (2944,5,2), (2946,22,3), (2947,5,2), (2948,5,2), (2950,33,3), (2952,21,3), (2953,5,2),
  (2954,5,2), (2955,5,2), (2956,5,2), (2958,17,3), (2960,31,3), (2961,5,2), (2962,5,2), (2964,17,3), (2965,5,2), (2966,5,2),
  (2967,5,2), (2968,5,2), (2970,23,2), (2971,5,2), (2972,5,2), (2973,5,2), (2974,5,2), (2976,19,3), (2977,5,2), (2978,5,2),
  (2980,33,3), (2982,30,2), (2983,5,2), (2984,5,2), (2985,5,2), (2986,5,2), (2988,21,3), (2990,26,3), (2991,5,2), (2992,5,2),
  (2994,22,3), (2995,5,2), (2996,5,2), (2997,5,2), (2998,5,2), (3000,26,2), (3001,5,2), (3002,5,2), (3003,3,2), (3004,5,2),
  (3006,21,3), (3007,5,2), (3008,5,2), (3010,21,3), (3012,21,3), (3013,5,2), (3014,5,2), (3015,5,2), (3016,5,2), (3018,19,3),
  (3020,31,3)
]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
def part3_cert_39 :
    PLift (checkSchedV2 segTable recipPack 2803 sc39 3021 = true) :=
  ⟨by decide +kernel⟩

def sc40 : List (ℕ × ℕ × ℕ) := [
  (3021,5,2), (3022,5,2), (3024,29,2), (3025,3,2), (3026,5,2), (3027,5,2), (3028,5,2), (3030,23,2), (3031,3,2), (3032,3,2),
  (3033,3,2), (3034,5,2), (3036,14,3), (3038,33,3), (3040,26,3), (3042,14,3), (3043,5,2), (3044,5,2), (3045,3,2), (3046,3,2),
  (3048,21,3), (3050,30,3), (3051,3,2), (3052,3,2), (3054,19,3), (3055,3,2), (3056,3,2), (3057,3,2), (3058,3,2), (3060,22,2),
  (3061,3,2), (3062,3,2), (3063,3,2), (3064,3,2), (3066,26,2), (3067,3,2), (3068,3,2), (3070,29,3), (3072,17,3), (3073,3,2),
  (3074,3,2), (3075,3,2), (3076,3,2), (3078,15,3), (3080,15,3), (3081,3,2), (3082,3,2), (3084,15,3), (3085,3,2), (3086,3,2),
  (3087,3,2), (3088,3,2), (3090,22,2), (3091,3,2), (3092,3,2), (3094,23,3), (3096,15,3), (3097,3,2), (3098,3,2), (3100,23,3),
  (3102,13,3), (3103,3,2), (3104,3,2), (3105,3,2), (3106,3,2), (3108,23,2), (3110,23,3), (3111,3,2), (3112,3,2), (3114,15,3),
  (3115,3,2), (3116,3,2), (3117,3,2), (3118,3,2), (3120,17,2), (3121,3,2), (3122,3,2), (3123,3,2), (3124,3,2), (3126,17,3),
  (3127,3,2), (3128,3,2), (3130,26,3), (3132,14,3), (3133,3,2), (3134,15,1), (3135,3,2), (3136,3,2), (3138,15,3), (3140,26,3),
  (3141,3,2), (3142,15,1), (3144,15,3), (3146,29,3), (3147,3,2), (3148,3,2), (3150,15,2), (3151,15,1), (3152,15,1), (3153,15,1),
  (3154,15,1), (3156,14,3), (3157,15,1), (3158,15,1), (3160,22,3), (3162,22,2), (3164,29,3), (3165,14,1), (3166,15,1), (3168,23,2),
  (3170,22,3), (3171,3,2), (3172,15,1), (3174,13,3), (3175,15,1), (3176,15,1), (3178,29,3), (3180,17,2), (3181,15,1), (3182,15,1),
  (3183,14,1), (3184,15,1), (3186,29,2), (3187,14,1), (3188,15,1), (3190,15,3), (3192,17,2), (3193,14,1), (3194,15,1), (3195,15,1),
  (3196,14,1), (3197,14,1), (3198,15,1), (3199,14,1), (3200,14,1), (3201,14,1), (3202,14,1), (3203,14,1), (3204,15,1), (3205,14,1),
  (3206,14,1), (3207,14,1), (3208,14,1), (3209,14,1), (3210,14,1), (3211,14,1), (3212,14,1), (3213,15,1), (3214,14,1), (3215,14,1),
  (3216,14,1), (3217,14,1), (3218,14,1), (3219,14,1), (3220,14,1), (3221,14,1), (3222,14,1), (3223,14,1), (3224,14,1), (3225,14,1),
  (3226,14,1), (3228,29,2), (3229,14,1), (3230,14,1)
]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
def part3_cert_40 :
    PLift (checkSchedV2 segTable recipPack 3021 sc40 3231 = true) :=
  ⟨by decide +kernel⟩

def sc41 : List (ℕ × ℕ × ℕ) := [
  (3231,14,1), (3232,13,1), (3233,13,1), (3234,14,1), (3235,14,1), (3236,14,1), (3237,14,1), (3238,13,1), (3239,14,1), (3240,14,1),
  (3241,14,1), (3242,13,1), (3243,13,1), (3244,13,1), (3245,13,1), (3246,13,1), (3247,14,1), (3248,13,1), (3249,13,1), (3250,14,1),
  (3251,13,1), (3252,13,1), (3253,13,1), (3254,13,1), (3255,14,1), (3256,14,1), (3257,14,1), (3258,14,1), (3259,13,1), (3260,13,1),
  (3261,14,1), (3262,14,1), (3263,14,1), (3264,13,1), (3265,14,1), (3266,13,1), (3267,13,1), (3268,13,1), (3269,13,1), (3270,13,1),
  (3271,13,1), (3272,13,1), (3273,13,1), (3274,13,1), (3275,13,1), (3276,14,1), (3277,13,1), (3278,13,1), (3279,14,1), (3280,14,1),
  (3281,13,1), (3282,13,1), (3283,13,1), (3284,13,1), (3285,14,1), (3286,13,1), (3287,13,1), (3288,13,1), (3289,13,1), (3290,13,1),
  (3291,13,1), (3292,13,1), (3293,13,1), (3294,13,1), (3295,13,1), (3296,13,1), (3297,13,1), (3298,13,1), (3299,11,1), (3300,13,1),
  (3301,11,1), (3302,13,1), (3303,13,1), (3304,13,1), (3305,13,1), (3306,11,1), (3307,13,1), (3308,13,1), (3309,13,1), (3310,13,1),
  (3311,13,1), (3312,13,1), (3313,11,1), (3314,11,1), (3315,11,1), (3316,13,1), (3317,11,1), (3318,13,1), (3319,11,1), (3320,13,1),
  (3321,13,1), (3322,11,1), (3323,13,1), (3324,11,1), (3325,13,1), (3326,13,1), (3327,13,1), (3328,11,1), (3329,11,1), (3330,11,1),
  (3331,11,1), (3332,11,1), (3333,11,1), (3334,11,1), (3335,11,1), (3336,11,1), (3337,11,1), (3338,11,1), (3339,11,1), (3340,13,1),
  (3341,11,1), (3342,11,1), (3343,11,1), (3344,11,1), (3345,11,1), (3346,11,1), (3347,11,1), (3348,13,1), (3349,11,1), (3350,11,1),
  (3351,11,1), (3352,11,1), (3353,11,1), (3354,11,1), (3355,11,1), (3356,11,1), (3357,11,1), (3358,11,1), (3359,11,1), (3360,11,1),
  (3361,11,1), (3362,11,1), (3363,11,1), (3364,11,1), (3365,11,1), (3366,11,1), (3367,11,1), (3368,11,1), (3369,11,1), (3370,11,1),
  (3371,11,1), (3372,10,1), (3373,11,1), (3374,11,1), (3375,11,1), (3376,11,1), (3377,11,1), (3378,11,1), (3379,11,1), (3380,10,1),
  (3381,11,1), (3382,11,1), (3383,11,1), (3384,10,1), (3385,11,1), (3386,11,1), (3387,11,1), (3388,11,1), (3389,10,1), (3390,11,1),
  (3391,11,1), (3392,11,1), (3393,11,1), (3394,11,1), (3395,11,1), (3396,10,1), (3397,10,1), (3398,10,1), (3399,10,1), (3400,10,1),
  (3401,10,1), (3402,11,1), (3403,10,1), (3404,11,1), (3405,10,1), (3406,10,1), (3407,10,1), (3408,10,1), (3409,10,1), (3410,10,1),
  (3411,10,1), (3412,10,1), (3413,10,1), (3414,10,1)
]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
def part3_cert_41 :
    PLift (checkSchedV2 segTable recipPack 3231 sc41 3415 = true) :=
  ⟨by decide +kernel⟩

def sc42 : List (ℕ × ℕ × ℕ) := [
  (3415,10,1), (3416,10,1), (3417,10,1), (3418,10,1), (3419,10,1), (3420,10,1), (3421,10,1), (3422,10,1), (3423,10,1), (3424,10,1),
  (3425,10,1), (3426,10,1), (3427,10,1), (3428,10,1), (3429,10,1), (3430,10,1), (3431,10,1), (3432,10,1), (3433,10,1), (3434,10,1),
  (3435,10,1), (3436,10,1), (3437,10,1), (3438,10,1), (3439,10,1), (3440,10,1), (3441,10,1), (3442,10,1), (3443,10,1), (3444,10,1),
  (3445,10,1), (3446,10,1), (3447,7,1), (3448,10,1), (3449,7,1), (3450,10,1), (3451,10,1), (3452,10,1), (3453,10,1), (3454,10,1),
  (3455,10,1), (3456,10,1), (3457,7,1), (3458,7,1), (3459,10,1), (3460,7,1), (3461,10,1), (3462,10,1), (3463,7,1), (3464,10,1),
  (3465,10,1), (3466,10,1), (3467,10,1), (3468,10,1), (3469,10,1), (3470,10,1), (3471,10,1), (3472,10,1), (3473,10,1), (3474,10,1),
  (3475,10,1), (3476,10,1), (3477,10,1), (3478,10,1), (3479,7,1), (3480,7,1), (3481,10,1), (3482,7,1), (3483,10,1), (3484,7,1),
  (3485,7,1), (3486,7,1), (3487,7,1), (3488,7,1), (3489,7,1), (3490,7,1), (3491,7,1), (3492,7,1), (3493,7,1), (3494,10,1),
  (3495,7,1), (3496,7,1), (3497,7,1), (3498,7,1), (3499,7,1), (3500,7,1), (3501,7,1), (3502,7,1), (3503,7,1), (3504,7,1),
  (3505,7,1), (3506,7,1), (3507,7,1), (3508,7,1), (3509,7,1), (3510,7,1), (3511,7,1), (3512,7,1), (3513,7,1), (3514,7,1),
  (3515,7,1), (3516,7,1), (3517,7,1), (3518,7,1), (3519,7,1), (3520,7,1), (3521,7,1), (3522,7,1), (3523,7,1), (3524,7,1),
  (3525,7,1), (3526,7,1), (3527,7,1), (3528,7,1), (3529,7,1), (3530,7,1), (3531,7,1), (3532,7,1), (3533,7,1), (3534,7,1),
  (3535,7,1), (3536,7,1), (3537,7,1), (3538,7,1), (3539,7,1), (3540,7,1), (3541,7,1), (3542,7,1), (3543,7,1), (3544,7,1),
  (3545,7,1), (3546,7,1), (3547,7,1), (3548,7,1), (3549,7,1), (3550,7,1), (3551,7,1), (3552,7,1), (3553,7,1), (3554,7,1),
  (3555,7,1), (3556,7,1), (3557,7,1), (3558,7,1), (3559,7,1), (3560,7,1), (3561,7,1), (3562,7,1), (3563,7,1), (3564,7,1),
  (3565,7,1), (3566,7,1), (3567,7,1), (3568,6,1), (3569,6,1), (3570,7,1), (3571,7,1), (3572,7,1), (3573,7,1), (3574,7,1),
  (3575,7,1), (3576,7,1), (3577,6,1), (3578,6,1), (3579,6,1), (3580,6,1), (3581,7,1), (3582,7,1), (3583,6,1), (3584,6,1),
  (3585,7,1), (3586,6,1), (3587,6,1), (3588,6,1), (3589,6,1), (3590,7,1), (3591,6,1), (3592,6,1), (3593,6,1), (3594,6,1),
  (3595,6,1), (3596,6,1), (3597,6,1), (3598,6,1), (3599,6,1), (3600,6,1), (3601,6,1), (3602,6,1), (3603,6,1), (3604,6,1),
  (3605,6,1), (3606,6,1), (3607,6,1), (3608,6,1), (3609,6,1), (3610,6,1), (3611,6,1), (3612,6,1), (3613,6,1), (3614,6,1),
  (3615,6,1), (3616,6,1), (3617,6,1), (3618,6,1), (3619,6,1), (3620,6,1), (3621,6,1), (3622,6,1), (3623,6,1), (3624,6,1),
  (3625,6,1), (3626,6,1), (3627,6,1), (3628,6,1), (3629,6,1), (3630,6,1), (3631,6,1), (3632,6,1), (3633,6,1), (3634,6,1),
  (3635,6,1), (3636,6,1), (3637,6,1), (3638,6,1), (3639,6,1), (3640,6,1), (3641,6,1), (3642,6,1), (3643,6,1), (3644,6,1),
  (3645,6,1), (3646,6,1), (3647,6,1), (3648,6,1), (3649,6,1), (3650,6,1), (3651,6,1), (3652,6,1), (3653,6,1), (3654,6,1),
  (3655,6,1), (3656,6,1), (3657,6,1), (3658,6,1), (3659,6,1), (3660,6,1), (3661,6,1), (3662,6,1), (3663,6,1), (3664,6,1),
  (3665,6,1), (3666,6,1), (3667,6,1), (3668,6,1), (3669,6,1), (3670,6,1), (3671,6,1), (3672,6,1), (3673,6,1), (3674,6,1),
  (3675,6,1), (3676,6,1), (3677,6,1), (3678,6,1), (3679,6,1), (3680,6,1), (3681,6,1), (3682,5,1), (3683,5,1), (3684,6,1),
  (3685,6,1), (3686,6,1), (3687,6,1), (3688,6,1), (3689,5,1), (3690,6,1), (3691,5,1), (3692,6,1)
]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
def part3_cert_42 :
    PLift (checkSchedV2 segTable recipPack 3415 sc42 3693 = true) :=
  ⟨by decide +kernel⟩

def sc43 : List (ℕ × ℕ × ℕ) := [
  (3693,6,1), (3694,5,1), (3695,6,1), (3696,6,1), (3697,5,1), (3698,6,1), (3699,5,1), (3700,6,1), (3701,6,1), (3702,6,1),
  (3703,5,1), (3704,6,1), (3705,5,1), (3706,5,1), (3707,5,1), (3708,5,1), (3709,5,1), (3710,5,1), (3711,5,1), (3712,5,1),
  (3713,5,1), (3714,5,1), (3715,6,1), (3716,5,1), (3717,5,1), (3718,5,1), (3719,5,1), (3720,6,1), (3721,5,1), (3722,5,1),
  (3723,5,1), (3724,5,1), (3725,5,1), (3726,5,1), (3727,5,1), (3728,5,1), (3729,5,1), (3730,6,1), (3731,5,1), (3732,5,1),
  (3733,5,1), (3734,5,1), (3735,5,1), (3736,5,1), (3737,5,1), (3738,5,1), (3739,5,1), (3740,5,1), (3741,5,1), (3742,5,1),
  (3743,5,1), (3744,5,1), (3745,5,1), (3746,5,1), (3747,5,1), (3748,5,1), (3749,5,1), (3750,5,1), (3751,5,1), (3752,5,1),
  (3753,5,1), (3754,5,1), (3755,5,1), (3756,5,1), (3757,5,1), (3758,5,1), (3759,5,1), (3760,5,1), (3761,5,1), (3762,5,1),
  (3763,5,1), (3764,5,1), (3765,5,1), (3766,5,1), (3767,5,1), (3768,5,1), (3769,5,1), (3770,5,1), (3771,5,1), (3772,5,1),
  (3773,5,1), (3774,5,1), (3775,5,1), (3776,5,1), (3777,5,1), (3778,5,1), (3779,5,1), (3780,5,1), (3781,5,1), (3782,5,1),
  (3783,5,1), (3784,5,1), (3785,5,1), (3786,5,1), (3787,5,1), (3788,5,1), (3789,5,1), (3790,5,1), (3791,5,1), (3792,5,1),
  (3793,5,1), (3794,5,1), (3795,5,1), (3796,5,1), (3797,5,1), (3798,5,1), (3799,5,1), (3800,5,1), (3801,5,1), (3802,5,1),
  (3803,5,1), (3804,5,1), (3805,5,1), (3806,5,1), (3807,5,1), (3808,5,1), (3809,5,1), (3810,5,1), (3811,5,1), (3812,5,1),
  (3813,5,1), (3814,5,1), (3815,5,1), (3816,5,1), (3817,5,1), (3818,5,1), (3819,5,1), (3820,3,1), (3821,5,1), (3822,5,1),
  (3823,5,1), (3824,5,1), (3825,5,1), (3826,5,1), (3827,5,1), (3828,5,1), (3829,5,1), (3830,5,1), (3831,3,1), (3832,5,1),
  (3833,5,1), (3834,5,1), (3835,5,1), (3836,3,1), (3837,5,1), (3838,5,1), (3839,3,1), (3840,5,1), (3841,3,1), (3842,3,1),
  (3843,3,1), (3844,3,1), (3845,3,1), (3846,5,1), (3847,3,1), (3848,5,1), (3849,5,1), (3850,3,1), (3851,3,1), (3852,5,1),
  (3853,5,1), (3854,5,1), (3855,3,1), (3856,5,1), (3857,3,1), (3858,3,1), (3859,5,1), (3860,3,1), (3861,3,1), (3862,3,1),
  (3863,3,1), (3864,5,1), (3865,3,1), (3866,3,1), (3867,3,1), (3868,3,1), (3869,3,1), (3870,3,1), (3871,3,1), (3872,3,1),
  (3873,3,1), (3874,3,1), (3875,3,1), (3876,3,1), (3877,3,1), (3878,3,1), (3879,3,1), (3880,3,1), (3881,3,1), (3882,3,1),
  (3883,3,1), (3884,3,1), (3885,3,1), (3886,3,1), (3887,3,1), (3888,3,1), (3889,3,1), (3890,3,1), (3891,3,1), (3892,3,1),
  (3893,3,1), (3894,3,1), (3895,3,1), (3896,3,1), (3897,3,1), (3898,3,1), (3899,3,1), (3900,3,1), (3901,3,1), (3902,3,1),
  (3903,3,1), (3904,3,1), (3905,3,1), (3906,3,1), (3907,3,1), (3908,3,1), (3909,3,1), (3910,3,1), (3911,3,1), (3912,3,1),
  (3913,3,1), (3914,3,1), (3915,3,1), (3916,3,1), (3917,3,1), (3918,3,1), (3919,3,1), (3920,3,1), (3921,3,1), (3922,3,1),
  (3923,3,1), (3924,3,1), (3925,3,1), (3926,3,1), (3927,3,1), (3928,3,1), (3929,3,1), (3930,3,1), (3931,3,1), (3932,3,1),
  (3933,3,1), (3934,3,1), (3935,3,1), (3936,3,1), (3937,3,1), (3938,3,1), (3939,3,1), (3940,3,1), (3941,3,1), (3942,3,1),
  (3943,3,1), (3944,3,1), (3945,3,1), (3946,3,1), (3947,3,1), (3948,3,1), (3949,3,1), (3950,3,1), (3951,3,1), (3952,3,1),
  (3953,3,1), (3954,3,1), (3955,3,1), (3956,3,1), (3957,3,1), (3958,3,1), (3959,3,1), (3960,3,1), (3961,3,1), (3962,3,1),
  (3963,3,1), (3964,3,1), (3965,3,1), (3966,3,1), (3967,3,1), (3968,3,1), (3969,3,1), (3970,3,1), (3971,3,1), (3972,3,1),
  (3973,3,1), (3974,3,1), (3975,3,1), (3976,3,1), (3977,3,1), (3978,3,1), (3979,3,1), (3980,3,1), (3981,3,1), (3982,3,1),
  (3983,3,1), (3984,3,1), (3985,3,1), (3986,3,1), (3987,3,1), (3988,3,1), (3989,3,1), (3990,3,1), (3991,3,1), (3992,3,1),
  (3993,3,1), (3994,3,1), (3995,3,1), (3996,3,1), (3997,3,1), (3998,3,1), (3999,3,1), (4000,3,1), (4001,3,1), (4002,3,1),
  (4003,3,1), (4004,3,1), (4005,3,1), (4006,3,1), (4007,3,1), (4008,3,1), (4009,3,1), (4010,3,1), (4011,3,1), (4012,3,1),
  (4013,3,1), (4014,3,1), (4015,3,1), (4016,3,1), (4017,3,1), (4018,3,1), (4019,3,1), (4020,3,1), (4021,3,1), (4022,3,1),
  (4023,3,1), (4024,3,1), (4025,3,1), (4026,3,1), (4027,3,1), (4028,3,1), (4029,3,1), (4030,3,1), (4031,3,1), (4032,3,1),
  (4033,3,1), (4034,3,1), (4035,3,1), (4036,3,1), (4037,3,1), (4038,3,1), (4039,3,1), (4040,3,1), (4041,3,1), (4042,3,1),
  (4043,3,1), (4044,3,1), (4045,3,1), (4046,3,1), (4047,3,1), (4048,3,1), (4049,3,1), (4050,3,1), (4051,3,1), (4052,3,1),
  (4053,3,1), (4054,3,1), (4055,3,1), (4056,3,1), (4057,3,1), (4058,3,1), (4059,3,1), (4060,3,1), (4061,3,1), (4062,3,1),
  (4063,3,1), (4064,3,1), (4065,2,1), (4066,3,1), (4067,3,1), (4068,3,1), (4069,3,1), (4070,3,1), (4071,2,1), (4072,3,1),
  (4073,3,1), (4074,3,1), (4075,3,1), (4076,3,1), (4077,2,1), (4078,3,1), (4079,3,1), (4080,3,1), (4081,3,1), (4082,3,1),
  (4083,2,1), (4084,3,1), (4085,2,1), (4086,2,1), (4087,3,1), (4088,3,1), (4089,2,1), (4090,2,1), (4091,2,1), (4092,2,1),
  (4093,2,1), (4094,3,1), (4095,2,1), (4096,2,1), (4097,2,1), (4098,2,1), (4099,3,1), (4100,3,1), (4101,2,1), (4102,3,1),
  (4103,3,1), (4104,2,1), (4105,2,1), (4106,3,1), (4107,2,1), (4108,2,1), (4109,2,1), (4110,2,1), (4111,2,1), (4112,2,1),
  (4113,2,1), (4114,2,1), (4115,2,1), (4116,2,1), (4117,2,1), (4118,2,1), (4119,2,1), (4120,2,1), (4121,2,1), (4122,2,1),
  (4123,2,1), (4124,2,1), (4125,2,1), (4126,2,1), (4127,2,1), (4128,2,1), (4129,2,1), (4130,2,1), (4131,2,1), (4132,2,1),
  (4133,2,1), (4134,2,1), (4135,2,1), (4136,2,1), (4137,2,1), (4138,2,1), (4139,2,1), (4140,2,1), (4141,2,1), (4142,2,1),
  (4143,2,1), (4144,2,1), (4145,2,1), (4146,2,1), (4147,2,1), (4148,2,1), (4149,2,1), (4150,2,1), (4151,2,1), (4152,2,1),
  (4153,2,1), (4154,2,1), (4155,2,1)
]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
def part3_cert_43 :
    PLift (checkSchedV2 segTable recipPack 3693 sc43 4156 = true) :=
  ⟨by decide +kernel⟩

def sc44 : List (ℕ × ℕ × ℕ) := [
  (4156,2,1), (4157,2,1), (4158,2,1), (4159,2,1), (4160,2,1), (4161,2,1), (4162,2,1), (4163,2,1), (4164,2,1), (4165,2,1),
  (4166,2,1), (4167,2,1), (4168,2,1), (4169,2,1), (4170,2,1), (4171,2,1), (4172,2,1), (4173,2,1), (4174,2,1), (4175,2,1),
  (4176,2,1), (4177,2,1), (4178,2,1), (4179,2,1), (4180,2,1), (4181,2,1), (4182,2,1), (4183,2,1), (4184,2,1), (4185,2,1),
  (4186,2,1), (4187,2,1), (4188,2,1), (4189,2,1), (4190,2,1), (4191,2,1), (4192,2,1), (4193,2,1), (4194,2,1), (4195,2,1),
  (4196,2,1), (4197,2,1), (4198,2,1), (4199,2,1), (4200,2,1), (4201,2,1), (4202,2,1), (4203,2,1), (4204,2,1), (4205,2,1),
  (4206,2,1), (4207,2,1), (4208,2,1), (4209,2,1), (4210,2,1), (4211,2,1), (4212,2,1), (4213,2,1), (4214,2,1), (4215,2,1),
  (4216,2,1), (4217,2,1), (4218,2,1), (4219,2,1), (4220,2,1), (4221,2,1), (4222,2,1), (4223,2,1), (4224,2,1), (4225,2,1),
  (4226,2,1), (4227,2,1), (4228,2,1), (4229,2,1), (4230,2,1), (4231,2,1), (4232,2,1), (4233,2,1), (4234,2,1), (4235,2,1),
  (4236,2,1), (4237,2,1), (4238,2,1), (4239,2,1), (4240,2,1), (4241,2,1), (4242,2,1), (4243,2,1), (4244,2,1), (4245,2,1),
  (4246,2,1), (4247,2,1), (4248,2,1), (4249,2,1), (4250,2,1), (4251,2,1), (4252,2,1), (4253,2,1), (4254,2,1), (4255,2,1),
  (4256,2,1), (4257,2,1), (4258,2,1), (4259,2,1), (4260,2,1), (4261,2,1), (4262,2,1), (4263,2,1), (4264,2,1), (4265,2,1),
  (4266,2,1), (4267,2,1), (4268,2,1), (4269,2,1), (4270,2,1), (4271,2,1), (4272,2,1), (4273,2,1), (4274,2,1), (4275,2,1),
  (4276,2,1), (4277,2,1), (4278,2,1), (4279,2,1), (4280,2,1), (4281,2,1), (4282,2,1), (4283,2,1), (4284,2,1), (4285,2,1),
  (4286,2,1), (4287,2,1), (4288,2,1), (4289,2,1), (4290,2,1), (4291,2,1), (4292,2,1), (4293,2,1), (4294,2,1), (4295,2,1),
  (4296,2,1), (4297,2,1), (4298,2,1), (4299,2,1), (4300,2,1), (4301,2,1), (4302,2,1), (4303,2,1), (4304,2,1), (4305,2,1),
  (4306,2,1), (4307,2,1), (4308,2,1), (4309,2,1), (4310,2,1), (4311,2,1), (4312,2,1), (4313,2,1), (4314,2,1), (4315,2,1),
  (4316,2,1), (4317,2,1), (4318,2,1), (4319,2,1), (4320,2,1), (4321,2,1), (4322,2,1), (4323,2,1), (4324,2,1), (4325,2,1),
  (4326,2,1), (4327,2,1), (4328,2,1), (4329,2,1), (4330,2,1), (4331,2,1), (4332,2,1), (4333,2,1), (4334,2,1), (4335,2,1),
  (4336,2,1), (4337,2,1), (4338,2,1), (4339,2,1), (4340,2,1), (4341,2,1), (4342,2,1), (4343,2,1), (4344,2,1), (4345,2,1),
  (4346,2,1), (4347,2,1), (4348,2,1), (4349,2,1), (4350,2,1), (4351,2,1), (4352,2,1), (4353,2,1), (4354,2,1), (4355,2,1),
  (4356,2,1), (4357,2,1), (4358,2,1), (4359,2,1), (4360,2,1), (4361,2,1), (4362,2,1), (4363,2,1), (4364,2,1), (4365,2,1),
  (4366,2,1), (4367,2,1), (4368,2,1), (4369,2,1), (4370,2,1), (4371,2,1), (4372,2,1), (4373,2,1), (4374,2,1), (4375,2,1),
  (4376,2,1), (4377,2,1), (4378,2,1), (4379,2,1), (4380,2,1), (4381,2,1), (4382,2,1), (4383,2,1), (4384,2,1), (4385,2,1),
  (4386,0,2), (4387,2,1), (4388,2,1), (4389,2,1), (4390,0,2), (4391,2,1), (4392,0,2), (4393,2,1), (4394,2,1), (4395,2,1),
  (4396,0,2), (4397,2,1), (4398,0,2), (4399,2,1), (4400,2,1), (4401,2,1), (4402,0,2), (4403,2,1), (4404,0,2), (4405,2,1),
  (4406,0,2), (4407,0,2), (4408,0,2), (4409,2,1), (4410,0,2), (4411,2,1), (4412,0,2), (4413,0,2), (4414,0,2), (4415,2,1),
  (4416,0,2), (4417,0,2), (4418,0,2), (4419,0,2), (4420,0,2), (4421,2,1), (4422,0,2), (4423,2,1), (4424,0,2), (4425,0,2),
  (4426,0,2), (4427,2,1), (4428,0,2), (4429,2,1), (4430,0,2), (4431,0,2), (4432,0,2), (4433,0,2), (4434,0,2), (4435,0,2),
  (4436,0,2), (4437,0,2), (4438,0,2), (4439,0,2), (4440,0,2), (4441,0,2), (4442,0,2), (4443,0,2), (4444,0,2), (4445,0,2),
  (4446,0,2), (4447,0,2), (4448,0,2), (4449,0,2), (4450,0,2), (4451,0,2), (4452,0,2), (4453,0,2), (4454,0,2), (4455,0,2),
  (4456,0,2), (4457,0,2), (4458,0,2), (4459,0,2), (4460,0,2), (4461,0,2), (4462,0,2), (4463,0,2), (4464,0,2), (4465,0,2),
  (4466,0,2), (4467,0,2), (4468,0,2), (4469,0,2), (4470,0,2), (4471,0,2), (4472,0,2), (4473,0,2), (4474,0,2), (4475,0,2),
  (4476,0,2), (4477,0,2), (4478,0,2), (4479,0,2), (4480,0,2), (4481,0,2), (4482,0,2), (4483,0,2), (4484,0,2), (4485,0,2),
  (4486,0,2), (4487,0,2), (4488,0,2), (4489,0,2), (4490,0,2), (4491,0,2), (4492,0,2), (4493,0,2), (4494,0,2), (4495,0,2),
  (4496,0,2), (4497,0,2), (4498,0,2), (4499,0,2), (4500,0,2), (4501,0,2), (4502,0,2), (4503,0,2), (4504,0,2), (4505,0,2),
  (4506,0,2), (4507,0,2), (4508,0,2), (4509,0,2), (4510,0,2), (4511,0,2), (4512,0,2), (4513,0,2), (4514,0,2), (4515,0,2),
  (4516,0,2), (4517,0,2), (4518,0,2), (4519,0,2), (4520,0,2), (4521,0,2), (4522,0,2), (4523,0,2), (4524,0,2), (4525,0,2),
  (4526,0,2), (4527,0,2), (4528,0,2), (4529,0,2), (4530,0,2), (4531,0,2), (4532,0,2), (4533,0,2), (4534,0,2), (4535,0,2),
  (4536,0,2), (4537,0,2), (4538,0,2), (4539,0,2), (4540,0,2), (4541,0,2), (4542,0,2), (4543,0,2), (4544,0,2), (4545,0,2),
  (4546,0,2), (4547,0,2), (4548,0,2), (4549,0,2), (4550,0,2), (4551,0,2), (4552,0,2), (4553,0,2), (4554,0,2), (4555,0,2),
  (4556,0,2), (4557,0,2), (4558,0,2), (4559,0,2), (4560,0,2), (4561,0,2), (4562,0,2), (4563,0,2), (4564,0,2), (4565,0,2),
  (4566,0,2), (4567,0,2), (4568,0,2), (4569,0,2), (4570,0,2), (4571,0,2), (4572,0,2), (4573,0,2), (4574,0,2), (4575,0,2),
  (4576,0,2), (4577,0,2), (4578,0,2), (4579,0,2), (4580,0,2), (4581,0,2), (4582,0,2), (4583,0,2), (4584,0,2), (4585,0,2),
  (4586,0,2), (4587,0,2), (4588,0,2), (4589,0,2), (4590,0,2), (4591,0,2), (4592,0,2), (4593,0,2), (4594,0,2), (4595,0,2),
  (4596,0,2), (4597,0,2), (4598,0,2), (4599,0,2), (4600,0,2), (4601,0,2), (4602,0,2), (4603,0,2), (4604,0,2), (4605,0,2),
  (4606,0,2), (4607,0,2), (4608,0,2), (4609,0,2), (4610,0,2), (4611,0,2), (4612,0,2), (4613,0,2), (4614,0,2), (4615,0,2),
  (4616,0,2), (4617,0,2), (4618,0,2), (4620,0,4), (4621,0,2), (4622,0,2), (4623,0,2), (4624,0,2), (4625,0,2), (4626,0,2),
  (4627,0,2), (4628,0,2), (4629,0,2), (4630,0,2), (4631,0,2), (4632,0,2), (4633,0,2), (4634,0,2), (4635,0,2), (4636,0,2),
  (4637,0,2), (4638,0,2), (4639,0,2), (4640,0,2), (4641,0,2), (4642,0,2), (4643,0,2), (4644,0,2), (4645,0,2), (4646,0,2),
  (4647,0,2), (4648,0,2), (4649,0,2), (4650,0,2), (4651,0,2), (4652,0,2), (4653,0,2), (4654,0,2), (4655,0,2), (4656,0,2),
  (4657,0,2), (4658,0,2), (4659,0,2), (4660,0,2), (4661,0,2), (4662,0,2), (4663,0,2), (4664,0,2), (4665,0,2), (4666,0,2),
  (4667,0,2), (4668,0,2), (4669,0,2), (4670,0,2), (4671,0,2), (4672,0,2), (4673,0,2), (4674,0,2), (4675,0,2), (4676,0,2),
  (4677,0,2), (4678,0,2), (4680,0,4), (4681,0,2), (4682,0,2), (4683,0,2), (4684,0,2), (4685,0,2), (4686,0,2), (4687,0,2),
  (4688,0,2), (4689,0,2), (4690,0,2), (4691,0,2), (4692,0,2), (4693,0,2), (4694,0,2), (4695,0,2), (4696,0,2), (4697,0,2),
  (4698,0,2), (4699,0,2), (4700,0,2), (4701,0,2), (4702,0,2), (4703,0,2), (4704,0,2), (4705,0,2), (4706,0,2), (4707,0,2),
  (4708,0,2), (4709,0,2), (4710,0,2), (4711,0,2), (4712,0,2), (4713,0,2), (4714,0,2), (4715,0,2), (4716,0,2), (4717,0,2),
  (4718,0,2), (4719,0,2), (4720,0,2), (4721,0,2), (4722,0,2), (4723,0,2), (4724,0,2), (4725,0,2), (4726,0,2), (4727,0,2),
  (4728,0,2), (4729,0,2), (4730,0,2), (4731,0,2), (4732,0,2), (4733,0,2), (4734,0,2), (4735,0,2), (4736,0,2), (4737,0,2),
  (4738,0,2), (4740,0,4), (4741,0,2), (4742,0,2), (4743,0,2), (4744,0,2), (4745,0,2), (4746,0,2), (4747,0,2), (4748,0,2),
  (4749,0,2), (4750,0,2), (4751,0,2), (4752,0,2), (4753,0,2), (4754,0,2), (4755,0,2), (4756,0,2), (4757,0,2), (4758,0,2),
  (4759,0,2), (4760,0,2), (4761,0,2), (4762,0,2), (4763,0,2), (4764,0,2), (4765,0,2), (4766,0,2), (4767,0,2), (4768,0,2),
  (4770,0,4), (4771,0,2), (4772,0,2), (4773,0,2), (4774,0,2), (4775,0,2), (4776,0,2), (4777,0,2), (4778,0,2), (4779,0,2),
  (4780,0,2), (4781,0,2), (4782,0,2), (4783,0,2), (4784,0,2), (4785,0,2), (4786,0,2), (4788,0,4), (4789,0,2), (4790,0,2),
  (4791,0,2), (4792,0,2), (4793,0,2), (4794,0,2), (4795,0,2), (4796,0,2), (4797,0,2)
]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
def part3_cert_44 :
    PLift (checkSchedV2 segTable recipPack 4156 sc44 4798 = true) :=
  ⟨by decide +kernel⟩

def sc45 : List (ℕ × ℕ × ℕ) := [
  (4798,0,2), (4800,0,4), (4801,0,2), (4802,0,2), (4803,0,2), (4804,0,2), (4805,0,2), (4806,0,2), (4807,0,2), (4808,0,2),
  (4809,0,2), (4810,0,2), (4811,0,2), (4812,0,2), (4813,0,2), (4814,0,2), (4815,0,2), (4816,0,2), (4817,0,2), (4818,0,2),
  (4819,0,2), (4820,0,2), (4821,0,2), (4822,0,2), (4823,0,2), (4824,0,2), (4825,0,2), (4826,0,2), (4827,0,2), (4828,0,2),
  (4830,0,3), (4831,0,2), (4832,0,2), (4833,0,2), (4834,0,2), (4835,0,2), (4836,0,2), (4837,0,2), (4838,0,2), (4839,0,2),
  (4840,0,2), (4841,0,2), (4842,0,2), (4843,0,2), (4844,0,2), (4845,0,2), (4846,0,2), (4847,0,2), (4848,0,2), (4849,0,2),
  (4850,0,2), (4851,0,2), (4852,0,2), (4853,0,2), (4854,0,2), (4855,0,2), (4856,0,2), (4857,0,2), (4858,0,2), (4860,0,4),
  (4861,0,2), (4862,0,2), (4863,0,2), (4864,0,2), (4865,0,2), (4866,0,2), (4867,0,2), (4868,0,2), (4869,0,2), (4870,0,2),
  (4872,0,4), (4873,0,2), (4874,0,2), (4875,0,2), (4876,0,2), (4877,0,2), (4878,0,2), (4879,0,2), (4880,0,2), (4881,0,2),
  (4882,0,2), (4884,0,4), (4885,0,2), (4886,0,2), (4887,0,2), (4888,0,2), (4890,0,4), (4891,0,2), (4892,0,2), (4893,0,2),
  (4894,0,2), (4896,0,4), (4897,0,2), (4898,0,2), (4899,0,2), (4900,0,2), (4902,0,4), (4903,0,2), (4904,0,2), (4905,0,2),
  (4906,0,2), (4907,0,2), (4908,0,2), (4909,0,2), (4910,0,2), (4911,0,2), (4912,0,2), (4914,0,4), (4915,0,2), (4916,0,2),
  (4917,0,2), (4918,0,2), (4920,0,4), (4921,0,2), (4922,0,2), (4923,0,2), (4924,0,2), (4925,0,2), (4926,0,2), (4927,0,2),
  (4928,0,2), (4929,0,2), (4930,0,2), (4931,0,2), (4932,0,2), (4933,0,2), (4934,0,2), (4935,0,2), (4936,0,2), (4937,0,2),
  (4938,0,2), (4939,0,2), (4940,0,2), (4941,0,2), (4942,0,2), (4943,0,2), (4944,0,2), (4945,0,2), (4946,0,2), (4947,0,2),
  (4948,0,2), (4950,0,3), (4951,0,2), (4952,0,2), (4953,0,2), (4954,0,2), (4956,0,4), (4957,0,2), (4958,0,2), (4959,0,2),
  (4960,0,2), (4962,0,4), (4963,0,2), (4964,0,2), (4965,0,2), (4966,0,2), (4968,0,4), (4969,0,2), (4970,0,2), (4971,0,2),
  (4972,0,2), (4974,0,4), (4975,0,2), (4976,0,2), (4977,0,2), (4978,0,2), (4980,0,3), (4981,0,2), (4982,0,2), (4983,0,2),
  (4984,0,2), (4986,0,4), (4987,0,2), (4988,0,2), (4989,0,2), (4990,0,2), (4992,0,4), (4993,0,2), (4994,0,2), (4995,0,2),
  (4996,0,2), (4998,0,3), (4999,0,2), (5000,0,2), (5001,0,2), (5002,0,2), (5004,0,4), (5005,0,2), (5006,0,2), (5007,0,2),
  (5008,0,2), (5010,0,3), (5011,0,2), (5012,0,2), (5013,0,2), (5014,0,2), (5016,0,3), (5017,0,2), (5018,0,2), (5019,0,2),
  (5020,0,2), (5022,0,4), (5023,0,2), (5024,0,2), (5025,0,2), (5026,0,2), (5028,0,4), (5029,0,2), (5030,0,2), (5031,0,2),
  (5032,0,2), (5034,0,4), (5035,0,2), (5036,0,2), (5037,0,2), (5038,0,2), (5040,0,3), (5041,0,2), (5042,0,2), (5043,0,2),
  (5044,0,2), (5046,0,4), (5047,0,2), (5048,0,2), (5049,0,2), (5050,0,2), (5052,0,4), (5053,0,2), (5054,0,2), (5055,0,2),
  (5056,0,2), (5058,0,4), (5060,0,4), (5061,0,2), (5062,0,2), (5064,0,4), (5065,0,2), (5066,0,2), (5067,0,2), (5068,0,2),
  (5070,0,3), (5071,0,2), (5072,0,2), (5073,0,2), (5074,0,2), (5076,0,4), (5077,0,2), (5078,0,2), (5079,0,2), (5080,0,2),
  (5082,0,3), (5083,0,2), (5084,0,2), (5085,0,2), (5086,0,2), (5088,0,4), (5089,0,2), (5090,0,2), (5091,0,2), (5092,0,2),
  (5094,0,4), (5095,0,2), (5096,0,2), (5097,0,2), (5098,0,2), (5100,0,3), (5101,0,2), (5102,0,2), (5103,0,2), (5104,0,2),
  (5106,0,3), (5107,0,2), (5108,0,2), (5110,0,4), (5112,0,4), (5113,0,2), (5114,0,2), (5115,0,2), (5116,0,2), (5118,0,4),
  (5119,0,2), (5120,0,2), (5121,0,2), (5122,0,2), (5124,0,3), (5125,0,2), (5126,0,2), (5127,0,2), (5128,0,2), (5130,0,3),
  (5131,0,2), (5132,0,2), (5133,0,2), (5134,0,2), (5136,0,3), (5137,0,2), (5138,0,2), (5139,0,2), (5140,0,2), (5142,0,4),
  (5143,0,2), (5144,0,2), (5145,0,2), (5146,0,2), (5148,0,3), (5149,0,2), (5150,0,2), (5151,0,2), (5152,0,2), (5154,0,4),
  (5155,0,2), (5156,0,2), (5157,0,2), (5158,0,2), (5160,0,3), (5161,0,2), (5162,0,2), (5163,0,2), (5164,0,2), (5166,0,3),
  (5167,0,2), (5168,0,2), (5170,0,4), (5172,0,3), (5173,0,2), (5174,0,2), (5175,0,2), (5176,0,2), (5178,0,3), (5180,0,3),
  (5181,0,2), (5182,0,2), (5184,0,3), (5185,0,2), (5186,0,2), (5187,0,2), (5188,0,1), (5190,0,3), (5191,0,2), (5192,0,2),
  (5193,0,2), (5194,0,1), (5196,0,3), (5197,0,2), (5198,0,2), (5200,0,4), (5202,0,3), (5203,0,2), (5204,0,2), (5205,0,1),
  (5206,0,1), (5208,0,3), (5210,0,4), (5211,0,2), (5212,0,1), (5214,0,3), (5215,0,1), (5216,0,1), (5217,0,1), (5218,0,1),
  (5220,0,3), (5221,0,2), (5222,0,1), (5223,0,1), (5224,0,1), (5225,0,1), (5226,0,1), (5227,0,1), (5228,0,1), (5229,0,1),
  (5230,0,1), (5231,0,1), (5232,0,1), (5233,0,2), (5234,0,1), (5235,0,1), (5236,0,1), (5237,0,2), (5238,0,1), (5239,0,1),
  (5240,0,1), (5241,0,1), (5242,0,1), (5243,0,1), (5244,0,1), (5245,0,1), (5246,0,1), (5247,0,1), (5248,0,1), (5249,0,1),
  (5250,0,1), (5251,0,1), (5252,0,1), (5253,0,1), (5254,0,1), (5255,0,1), (5256,0,1), (5257,0,1), (5258,0,1), (5259,0,1),
  (5260,0,1), (5261,0,1), (5262,0,1), (5263,0,1), (5264,0,1), (5265,0,1), (5266,0,1), (5267,0,1), (5268,0,1), (5269,0,1),
  (5270,0,1), (5271,0,1), (5272,0,1), (5273,0,1), (5274,0,1), (5275,0,1), (5276,0,1), (5277,0,1), (5278,0,1), (5279,0,1),
  (5280,0,1), (5281,0,1), (5282,0,1), (5283,0,1), (5284,0,1), (5285,0,1), (5286,0,1), (5287,0,1), (5288,0,1), (5289,0,1),
  (5290,0,1), (5291,0,1), (5292,0,1), (5293,0,1), (5294,0,1), (5295,0,1), (5296,0,1), (5297,0,1), (5298,0,1), (5299,0,1),
  (5300,0,1), (5301,0,1), (5302,0,1), (5303,0,1), (5304,0,1), (5305,0,1), (5306,0,1), (5307,0,1), (5308,0,1), (5309,0,1),
  (5310,0,1), (5311,0,1), (5312,0,1), (5313,0,1), (5314,0,1), (5315,0,1), (5316,0,1), (5317,0,1), (5318,0,1), (5319,0,1),
  (5320,0,1), (5321,0,1), (5322,0,1), (5323,0,1), (5324,0,1), (5325,0,1), (5326,0,1), (5327,0,1), (5328,0,1), (5329,0,1),
  (5330,0,1), (5331,0,1), (5332,0,1), (5333,0,1), (5334,0,1), (5335,0,1), (5336,0,1), (5337,0,1), (5338,0,1), (5339,0,1),
  (5340,0,1), (5341,0,1), (5342,0,1), (5343,0,1), (5344,0,1), (5345,0,1), (5346,0,1), (5347,0,1), (5348,0,1), (5349,0,1),
  (5350,0,1), (5351,0,1), (5352,0,1), (5353,0,1), (5354,0,1), (5355,0,1), (5356,0,1), (5357,0,1), (5358,0,1), (5359,0,1),
  (5360,0,1), (5361,0,1), (5362,0,1), (5363,0,1), (5364,0,1), (5365,0,1), (5366,0,1), (5367,0,1), (5368,0,1), (5369,0,1),
  (5370,0,1), (5371,0,1), (5372,0,1), (5373,0,1), (5374,0,1), (5375,0,1), (5376,0,1), (5377,0,1), (5378,0,1), (5379,0,1),
  (5380,0,1), (5381,0,1), (5382,0,1), (5383,0,1), (5384,0,1), (5385,0,1), (5386,0,1), (5387,0,1), (5388,0,1), (5389,0,1),
  (5390,0,1), (5391,0,1), (5392,0,1), (5393,0,1), (5394,0,1), (5395,0,1), (5396,0,1), (5397,0,1), (5398,0,1), (5399,0,1),
  (5400,0,1), (5401,0,1), (5402,0,1), (5403,0,1), (5404,0,1), (5405,0,1), (5406,0,1), (5407,0,1), (5408,0,1), (5409,0,1),
  (5410,0,1), (5411,0,1), (5412,0,1), (5413,0,1), (5414,0,1), (5415,0,1), (5416,0,1), (5417,0,1), (5418,0,1), (5419,0,1),
  (5420,0,1), (5421,0,1), (5422,0,1), (5423,0,1), (5424,0,1), (5425,0,1), (5426,0,1), (5427,0,1), (5428,0,1), (5429,0,1),
  (5430,0,1), (5431,0,1), (5432,0,1), (5433,0,1), (5434,0,1), (5435,0,1), (5436,0,1), (5437,0,1), (5438,0,1), (5439,0,1),
  (5440,0,1), (5441,0,1), (5442,0,1), (5443,0,1), (5444,0,1), (5445,0,1), (5446,0,1), (5447,0,1), (5448,0,1), (5449,0,1),
  (5450,0,1), (5451,0,1), (5452,0,1), (5453,0,1), (5454,0,1), (5455,0,1), (5456,0,1), (5457,0,1), (5458,0,1), (5459,0,1),
  (5460,0,1), (5461,0,1), (5462,0,1), (5463,0,1), (5464,0,1), (5465,0,1), (5466,0,1), (5467,0,1), (5468,0,1), (5469,0,1),
  (5470,0,1), (5471,0,1), (5472,0,1), (5473,0,1), (5474,0,1), (5475,0,1), (5476,0,1), (5477,0,1), (5478,0,1), (5479,0,1),
  (5480,0,1), (5481,0,1), (5482,0,1), (5483,0,1), (5484,0,1), (5485,0,1), (5486,0,1), (5487,0,1), (5488,0,1), (5489,0,1),
  (5490,0,1), (5491,0,1), (5492,0,1), (5493,0,1), (5494,0,1), (5495,0,1), (5496,0,1), (5497,0,1), (5498,0,1), (5499,0,1),
  (5500,0,1), (5501,0,1), (5502,0,1), (5503,0,1), (5504,0,1), (5505,0,1), (5506,0,1), (5507,0,1), (5508,0,1), (5509,0,1),
  (5510,0,1), (5511,0,1), (5512,0,1), (5513,0,1), (5514,0,1), (5515,0,1), (5516,0,1), (5517,0,1), (5518,0,1), (5519,0,1),
  (5520,0,1), (5521,0,1), (5522,0,1), (5523,0,1), (5524,0,1), (5525,0,1), (5526,0,1), (5527,0,1), (5528,0,1), (5529,0,1),
  (5530,0,1), (5531,0,1), (5532,0,1), (5533,0,1), (5534,0,1), (5535,0,1), (5536,0,1), (5537,0,1), (5538,0,1), (5539,0,1),
  (5540,0,1), (5541,0,1), (5542,0,1), (5543,0,1), (5544,0,1), (5545,0,1), (5546,0,1), (5547,0,1), (5548,0,1), (5549,0,1),
  (5550,0,1), (5551,0,1), (5552,0,1), (5553,0,1), (5554,0,1), (5555,0,1), (5556,0,1), (5557,0,1), (5558,0,1), (5559,0,1),
  (5560,0,1), (5561,0,1), (5562,0,1), (5563,0,1), (5564,0,1), (5565,0,1), (5566,0,1), (5567,0,1), (5568,0,1), (5569,0,1),
  (5570,0,1), (5571,0,1), (5572,0,1), (5573,0,1), (5574,0,1), (5575,0,1), (5576,0,1), (5577,0,1), (5578,0,1), (5579,0,1),
  (5580,0,1), (5581,0,1), (5582,0,1), (5583,0,1), (5584,0,1), (5585,0,1), (5586,0,1), (5587,0,1), (5588,0,1), (5589,0,1),
  (5590,0,1), (5591,0,1), (5592,0,1), (5593,0,1), (5594,0,1), (5595,0,1), (5596,0,1), (5597,0,1), (5598,0,1), (5599,0,1),
  (5600,0,1), (5601,0,1), (5602,0,1), (5603,0,1), (5604,0,1), (5605,0,1), (5606,0,1), (5607,0,1), (5608,0,1), (5609,0,1),
  (5610,0,1), (5611,0,1), (5612,0,1), (5613,0,1), (5614,0,1), (5615,0,1), (5616,0,1), (5617,0,1), (5618,0,1), (5619,0,1),
  (5620,0,1), (5621,0,1), (5622,0,1), (5623,0,1), (5624,0,1), (5625,0,1), (5626,0,1), (5627,0,1), (5628,0,1), (5629,0,1),
  (5630,0,1), (5631,0,1), (5632,0,1), (5633,0,1), (5634,0,1), (5635,0,1), (5636,0,1), (5637,0,1), (5638,0,1), (5639,0,1),
  (5640,0,1), (5641,0,1), (5642,0,1), (5643,0,1), (5644,0,1), (5645,0,1), (5646,0,1), (5647,0,1), (5648,0,1), (5649,0,1),
  (5650,0,1), (5651,0,1), (5652,0,1), (5653,0,1), (5654,0,1), (5655,0,1), (5656,0,1), (5657,0,1), (5658,0,1), (5659,0,1),
  (5660,0,1), (5661,0,1), (5662,0,1), (5663,0,1), (5664,0,1), (5665,0,1), (5666,0,1), (5667,0,1), (5668,0,1), (5669,0,1),
  (5670,0,1), (5671,0,1), (5672,0,1), (5673,0,1), (5674,0,1), (5675,0,1), (5676,0,1), (5677,0,1), (5678,0,1), (5679,0,1),
  (5680,0,1), (5681,0,1), (5682,0,1), (5683,0,1), (5684,0,1), (5685,0,1), (5686,0,1), (5687,0,1), (5688,0,1), (5689,0,1),
  (5690,0,1)
]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
def part3_cert_45 :
    PLift (checkSchedV2 segTable recipPack 4798 sc45 5691 = true) :=
  ⟨by decide +kernel⟩

def sc46 : List (ℕ × ℕ × ℕ) := [
  (5691,0,1), (5692,0,1), (5693,0,1), (5694,0,1), (5695,0,1), (5696,0,1), (5697,0,1), (5698,0,1), (5699,0,1), (5700,0,1),
  (5701,0,1), (5702,0,1), (5703,0,1), (5704,0,1), (5705,0,1), (5706,0,1), (5707,0,1), (5708,0,1), (5709,0,1), (5710,0,1),
  (5711,0,1), (5712,0,1), (5713,0,1), (5714,0,1), (5715,0,1), (5716,0,1), (5717,0,1), (5718,0,1), (5719,0,1), (5720,0,1),
  (5721,0,1), (5722,0,1), (5723,0,1), (5724,0,1), (5725,0,1), (5726,0,1), (5727,0,1), (5728,0,1), (5729,0,1), (5730,0,1),
  (5731,0,1), (5732,0,1), (5733,0,1), (5734,0,1), (5735,0,1), (5736,0,1), (5737,0,1), (5738,0,1), (5739,0,1), (5740,0,1),
  (5741,0,1), (5742,0,1), (5743,0,1), (5744,0,1), (5745,0,1), (5746,0,1), (5747,0,1), (5748,0,1), (5749,0,1), (5750,0,1),
  (5751,0,1), (5752,0,1), (5753,0,1), (5754,0,1), (5755,0,1), (5756,0,1), (5757,0,1), (5758,0,1), (5759,0,1), (5760,0,1),
  (5761,0,1), (5762,0,1), (5763,0,1), (5764,0,1), (5765,0,1), (5766,0,1), (5767,0,1), (5768,0,1), (5769,0,1), (5770,0,1),
  (5771,0,1), (5772,0,1), (5773,0,1), (5774,0,1), (5775,0,1), (5776,0,1), (5777,0,1), (5778,0,1), (5779,0,1), (5780,0,1),
  (5781,0,1), (5782,0,1), (5783,0,1), (5784,0,1), (5785,0,1), (5786,0,1), (5787,0,1), (5788,0,1), (5789,0,1), (5790,0,1),
  (5791,0,1), (5792,0,1), (5793,0,1), (5794,0,1), (5795,0,1), (5796,0,1), (5797,0,1), (5798,0,1), (5799,0,1), (5800,0,1),
  (5801,0,1), (5802,0,1), (5803,0,1), (5804,0,1), (5805,0,1), (5806,0,1), (5807,0,1), (5808,0,1), (5809,0,1), (5810,0,1),
  (5811,0,1), (5812,0,1), (5813,0,1), (5814,0,1), (5815,0,1), (5816,0,1), (5817,0,1), (5818,0,1), (5819,0,1), (5820,0,1),
  (5821,0,1), (5822,0,1), (5823,0,1), (5824,0,1), (5825,0,1), (5826,0,1), (5827,0,1), (5828,0,1), (5829,0,1), (5830,0,1),
  (5831,0,1), (5832,0,1), (5833,0,1), (5834,0,1), (5835,0,1), (5836,0,1), (5837,0,1), (5838,0,1), (5839,0,1), (5840,0,1),
  (5841,0,1), (5842,0,1), (5843,0,1), (5844,0,1), (5845,0,1), (5846,0,1), (5847,0,1), (5848,0,1), (5849,0,1), (5850,0,1),
  (5851,0,1), (5852,0,1), (5853,0,1), (5854,0,1), (5855,0,1), (5856,0,1), (5857,0,1), (5858,0,1), (5859,0,1), (5860,0,1),
  (5861,0,1), (5862,0,1), (5863,0,1), (5864,0,1), (5865,0,1), (5866,0,1), (5867,0,1), (5868,0,1), (5869,0,1), (5870,0,1),
  (5871,0,1), (5872,0,1), (5873,0,1), (5874,0,1), (5875,0,1), (5876,0,1), (5877,0,1), (5878,0,1), (5879,0,1), (5880,0,1),
  (5881,0,1), (5882,0,1), (5883,0,1), (5884,0,1), (5885,0,1), (5886,0,1), (5887,0,1), (5888,0,1), (5889,0,1), (5890,0,1),
  (5891,0,1), (5892,0,1), (5893,0,1), (5894,0,1), (5895,0,1), (5896,0,1), (5897,0,1), (5898,0,1), (5899,0,1), (5900,0,1),
  (5901,0,1), (5902,0,1), (5903,0,1), (5904,0,1), (5905,0,1), (5906,0,1), (5907,0,1), (5908,0,1), (5909,0,1), (5910,0,1),
  (5911,0,1), (5912,0,1), (5913,0,1), (5914,0,1), (5915,0,1), (5916,0,1), (5917,0,1), (5918,0,1), (5919,0,1), (5920,0,1),
  (5921,0,1), (5922,0,1), (5923,0,1), (5924,0,1), (5925,0,1), (5926,0,1), (5927,0,1), (5928,0,1), (5929,0,1), (5930,0,1),
  (5931,0,1), (5932,0,1), (5933,0,1), (5934,0,1), (5935,0,1), (5936,0,1), (5937,0,1), (5938,0,1), (5939,0,1), (5940,0,1),
  (5941,0,1), (5942,0,1), (5943,0,1), (5944,0,1), (5945,0,1), (5946,0,1), (5947,0,1), (5948,0,1), (5949,0,1), (5950,0,1),
  (5951,0,1), (5952,0,1), (5953,0,1), (5954,0,1), (5955,0,1), (5956,0,1), (5957,0,1), (5958,0,1), (5959,0,1), (5960,0,1),
  (5961,0,1), (5962,0,1), (5963,0,1), (5964,0,1), (5965,0,1), (5966,0,1), (5967,0,1), (5968,0,1), (5969,0,1), (5970,0,1),
  (5971,0,1), (5972,0,1), (5973,0,1), (5974,0,1), (5975,0,1), (5976,0,1), (5977,0,1), (5978,0,1), (5979,0,1), (5980,0,1),
  (5981,0,1), (5982,0,1), (5983,0,1), (5984,0,1), (5985,0,1), (5986,0,1), (5987,0,1), (5988,0,1), (5989,0,1), (5990,0,1),
  (5991,0,1), (5992,0,1), (5993,0,1), (5994,0,1), (5995,0,1), (5996,0,1), (5997,0,1), (5998,0,1), (5999,0,1), (6000,0,1),
  (6001,0,1), (6002,0,1), (6003,0,1), (6004,0,1), (6006,0,1), (6007,0,1), (6008,0,1), (6009,0,1), (6010,0,1), (6011,0,1),
  (6012,0,1), (6013,0,1), (6014,0,1), (6015,0,1), (6016,0,1), (6017,0,1), (6018,0,1), (6019,0,1), (6020,0,1), (6021,0,1),
  (6022,0,1), (6023,0,1), (6024,0,1), (6025,0,1), (6026,0,1), (6027,0,1), (6028,0,1), (6029,0,1), (6030,0,1), (6031,0,1),
  (6032,0,1), (6033,0,1), (6034,0,1), (6035,0,1), (6036,0,1), (6037,0,1), (6038,0,1), (6039,0,1), (6040,0,1), (6041,0,1),
  (6042,0,1), (6043,0,1), (6044,0,1), (6045,0,1), (6046,0,1), (6047,0,1), (6048,0,1), (6049,0,1), (6050,0,1), (6051,0,1),
  (6052,0,1), (6053,0,1), (6054,0,1), (6055,0,1), (6056,0,1), (6057,0,1), (6058,0,1), (6060,0,1), (6061,0,1), (6062,0,1),
  (6063,0,1), (6064,0,1), (6065,0,1), (6066,0,1), (6067,0,1), (6068,0,1), (6069,0,1), (6070,0,1), (6071,0,1), (6072,0,1),
  (6073,0,1), (6074,0,1), (6075,0,1), (6076,0,1), (6077,0,1), (6078,0,1), (6079,0,1), (6080,0,1), (6081,0,1), (6082,0,1),
  (6083,0,1), (6084,0,1), (6085,0,1), (6086,0,1), (6087,0,1), (6088,0,1), (6090,0,1), (6091,0,1), (6092,0,1), (6093,0,1),
  (6094,0,1), (6095,0,1), (6096,0,1), (6097,0,1), (6098,0,1), (6099,0,1), (6100,0,1), (6101,0,1), (6102,0,1), (6103,0,1),
  (6104,0,1), (6105,0,1), (6106,0,1), (6107,0,1), (6108,0,1), (6109,0,1), (6110,0,1), (6111,0,1), (6112,0,1), (6113,0,1),
  (6114,0,1), (6115,0,1), (6116,0,1), (6117,0,1), (6118,0,1), (6120,0,1), (6121,0,1), (6122,0,1), (6123,0,1), (6124,0,1),
  (6125,0,1), (6126,0,1), (6127,0,1), (6128,0,1), (6129,0,1), (6130,0,1), (6132,0,1), (6133,0,1), (6134,0,1), (6135,0,1),
  (6136,0,1), (6137,0,1), (6138,0,1), (6139,0,1), (6140,0,1), (6141,0,1), (6142,0,1), (6143,0,1), (6144,0,1), (6145,0,1),
  (6146,0,1), (6147,0,1), (6148,0,1), (6150,0,1), (6151,0,1), (6152,0,1), (6153,0,1), (6154,0,1), (6155,0,1), (6156,0,1),
  (6157,0,1), (6158,0,1), (6159,0,1), (6160,0,1), (6161,0,1), (6162,0,1), (6163,0,1), (6164,0,1), (6165,0,1), (6166,0,1),
  (6167,0,1), (6168,0,1), (6169,0,1), (6170,0,1), (6171,0,1), (6172,0,1), (6174,0,1), (6175,0,1), (6176,0,1), (6177,0,1),
  (6178,0,1), (6180,0,1), (6181,0,1), (6182,0,1), (6183,0,1), (6184,0,1), (6185,0,1), (6186,0,1), (6187,0,1), (6188,0,1),
  (6189,0,1), (6190,0,1), (6191,0,1), (6192,0,1), (6193,0,1), (6194,0,1), (6195,0,1), (6196,0,1), (6197,0,1), (6198,0,1),
  (6199,0,1), (6200,0,1), (6201,0,1), (6202,0,1), (6204,0,1), (6205,0,1), (6206,0,1), (6207,0,1), (6208,0,1), (6210,0,1),
  (6211,0,1), (6212,0,1), (6213,0,1), (6214,0,1), (6216,0,1), (6217,0,1), (6218,0,1), (6219,0,1), (6220,0,1), (6222,0,1),
  (6223,0,1), (6224,0,1), (6225,0,1), (6226,0,1), (6227,0,1), (6228,0,1), (6229,0,1), (6230,0,1), (6231,0,1), (6232,0,1),
  (6233,0,1), (6234,0,1), (6235,0,1), (6236,0,1), (6237,0,1), (6238,0,1), (6240,0,1), (6241,0,1), (6242,0,1), (6243,0,1),
  (6244,0,1), (6245,0,1), (6246,0,1), (6247,0,1), (6248,0,1), (6249,0,1), (6250,0,1), (6251,0,1), (6252,0,1), (6253,0,1),
  (6254,0,1), (6255,0,1), (6256,0,1), (6258,0,1), (6259,0,1), (6260,0,1), (6261,0,1), (6262,0,1), (6264,0,1), (6265,0,1),
  (6266,0,1), (6267,0,1), (6268,0,1), (6270,0,1), (6271,0,1), (6272,0,1), (6273,0,1), (6274,0,1), (6276,0,1), (6277,0,1),
  (6278,0,1), (6279,0,1), (6280,0,1), (6282,0,1), (6283,0,1), (6284,0,1), (6285,0,1), (6286,0,1), (6288,0,1), (6289,0,1),
  (6290,0,1), (6291,0,1), (6292,0,1), (6294,0,1), (6295,0,1), (6296,0,1), (6297,0,1), (6298,0,1), (6300,0,1), (6301,0,1),
  (6302,0,1), (6303,0,1), (6304,0,1), (6306,0,1), (6307,0,1), (6308,0,1), (6309,0,1), (6310,0,1), (6312,0,1), (6313,0,1),
  (6314,0,1), (6315,0,1), (6316,0,1), (6318,0,1), (6319,0,1), (6320,0,1), (6321,0,1), (6322,0,1), (6324,0,1), (6325,0,1),
  (6326,0,1), (6327,0,1), (6328,0,1), (6330,0,1), (6331,0,1), (6332,0,1), (6333,0,1), (6334,0,1), (6336,0,1), (6337,0,1),
  (6338,0,1), (6339,0,1), (6340,0,1), (6342,0,1), (6343,0,1), (6344,0,1), (6345,0,1), (6346,0,1), (6348,0,1), (6349,0,1),
  (6350,0,1), (6351,0,1), (6352,0,1), (6354,0,1), (6355,0,1), (6356,0,1), (6357,0,1), (6358,0,1), (6360,0,1), (6361,0,1),
  (6362,0,1), (6363,0,1), (6364,0,1), (6366,0,1), (6367,0,1), (6368,0,1), (6370,0,1), (6372,0,1), (6373,0,1), (6374,0,1),
  (6375,0,1), (6376,0,1), (6378,0,1), (6380,0,1), (6381,0,1), (6382,0,1), (6384,0,1), (6385,0,1), (6386,0,1), (6387,0,1),
  (6388,0,1), (6390,0,1), (6391,0,1), (6392,0,1), (6393,0,1), (6394,0,1), (6396,0,1), (6397,0,1), (6398,0,1), (6399,0,1),
  (6400,0,1), (6402,0,1), (6403,0,1), (6404,0,1), (6405,0,1), (6406,0,1), (6408,0,1), (6409,0,1), (6410,0,1), (6411,0,1),
  (6412,0,1), (6414,0,1), (6415,0,1), (6416,0,1), (6417,0,1), (6418,0,1), (6420,0,1), (6421,0,1), (6422,0,1), (6423,0,1),
  (6424,0,1), (6426,0,1), (6427,0,1), (6428,0,1), (6429,0,1), (6430,0,1), (6432,0,1), (6433,0,1), (6434,0,1), (6435,0,1),
  (6436,0,1), (6438,0,1), (6440,0,1), (6441,0,1), (6442,0,1), (6444,0,1), (6445,0,1), (6446,0,1), (6447,0,1), (6448,0,1),
  (6450,0,1), (6451,0,1), (6452,0,1), (6453,0,1), (6454,0,1), (6456,0,1), (6457,0,1), (6458,0,1), (6460,0,1), (6462,0,1),
  (6463,0,1), (6464,0,1), (6465,0,1), (6466,0,1), (6468,0,1), (6469,0,1), (6470,0,1), (6471,0,1), (6472,0,1), (6474,0,1),
  (6475,0,1), (6476,0,1), (6477,0,1), (6478,0,1), (6480,0,1), (6481,0,1), (6482,0,1), (6483,0,1), (6484,0,1), (6486,0,1),
  (6487,0,1), (6488,0,1), (6490,0,1), (6492,0,1), (6493,0,1), (6494,0,1), (6495,0,1), (6496,0,1), (6498,0,1), (6500,0,1),
  (6501,0,1), (6502,0,1), (6504,0,1), (6505,0,1), (6506,0,1), (6507,0,1), (6508,0,1), (6510,0,1), (6511,0,1), (6512,0,1),
  (6513,0,1), (6514,0,1), (6516,0,1), (6517,0,1), (6518,0,1), (6520,0,1), (6522,0,1), (6523,0,1), (6524,0,1), (6525,0,1),
  (6526,0,1), (6528,0,1), (6530,0,1), (6531,0,1), (6532,0,1), (6534,0,1), (6535,0,1), (6536,0,1), (6537,0,1), (6538,0,1),
  (6540,0,1), (6541,0,1), (6542,0,1), (6543,0,1), (6544,0,1), (6546,0,1), (6547,0,1), (6548,0,1), (6550,0,1), (6552,0,1),
  (6553,0,1), (6554,0,1), (6555,0,1), (6556,0,1), (6558,0,1), (6560,0,1), (6561,0,1), (6562,0,1), (6564,0,1), (6565,0,1),
  (6566,0,1), (6567,0,1), (6568,0,1), (6570,0,1), (6571,0,1), (6572,0,1), (6573,0,1), (6574,0,1), (6576,0,1), (6578,0,1),
  (6580,0,1), (6582,0,1), (6583,0,1), (6584,0,1), (6585,0,1), (6586,0,1), (6588,0,1), (6590,0,1), (6591,0,1), (6592,0,1),
  (6594,0,1), (6595,0,1), (6596,0,1), (6597,0,1), (6598,0,1), (6600,0,1), (6601,0,1), (6602,0,1), (6603,0,1), (6604,0,1),
  (6606,0,1), (6608,0,1), (6610,0,1), (6612,0,1), (6613,0,1), (6614,0,1), (6615,0,1), (6616,0,1), (6618,0,1), (6620,0,1),
  (6622,0,1), (6624,0,1), (6625,0,1), (6626,0,1), (6627,0,1), (6628,0,1), (6630,0,1), (6631,0,1), (6632,0,1), (6633,0,1),
  (6634,0,1), (6636,0,1), (6637,0,1), (6638,0,1), (6640,0,1), (6642,0,1), (6643,0,1), (6644,0,1), (6645,0,1), (6646,0,1),
  (6648,0,1), (6650,0,1), (6651,0,1), (6652,0,1), (6654,0,1), (6655,0,1), (6656,0,1), (6657,0,1), (6658,0,1), (6660,0,1),
  (6661,0,1), (6662,0,1), (6664,0,1), (6666,0,1), (6667,0,1), (6668,0,1), (6670,0,1), (6672,0,1), (6673,0,1), (6674,0,1),
  (6675,0,1), (6676,0,1), (6678,0,1), (6680,0,1), (6681,0,1), (6682,0,1), (6684,0,1), (6685,0,1), (6686,0,1), (6688,0,1),
  (6690,0,1), (6692,0,1), (6693,0,1), (6694,0,1), (6696,0,1), (6697,0,1), (6698,0,1), (6700,0,1), (6702,0,1), (6703,0,1),
  (6704,0,1), (6706,0,1), (6708,0,1), (6710,0,1), (6711,0,1), (6712,0,1), (6714,0,1), (6715,0,1), (6716,0,1), (6717,0,1),
  (6718,0,1), (6720,0,1), (6721,0,1), (6722,0,1), (6723,0,1), (6724,0,1), (6726,0,1), (6727,0,1), (6728,0,1), (6730,0,1),
  (6732,0,1), (6734,0,1), (6735,0,1), (6736,0,1), (6738,0,1), (6740,0,1), (6741,0,1), (6742,0,1), (6744,0,1), (6745,0,1),
  (6746,0,1), (6748,0,1), (6750,0,1), (6751,0,1), (6752,0,1), (6754,0,1), (6756,0,1), (6757,0,1), (6758,0,1), (6760,0,1),
  (6762,0,1), (6764,0,1), (6766,0,1), (6768,0,1), (6770,0,1), (6771,0,1), (6772,0,1), (6774,0,1), (6776,0,1), (6777,0,1),
  (6778,0,1), (6780,0,1), (6781,0,1), (6782,0,1), (6783,0,1), (6784,0,1), (6786,0,1), (6787,0,1), (6788,0,1), (6790,0,1),
  (6792,0,1), (6794,0,1), (6795,0,1), (6796,0,1), (6798,0,1), (6800,0,1), (6802,0,1), (6804,0,1), (6806,0,1), (6808,0,1),
  (6810,0,1), (6812,0,1), (6813,0,1), (6814,0,1), (6816,0,1), (6818,0,1), (6820,0,1), (6822,0,1), (6823,0,1), (6825,0,1),
  (6826,0,1), (6828,0,1), (6830,0,1), (6832,0,1), (6834,0,1), (6835,0,1), (6836,0,1), (6838,0,1), (6840,0,1), (6842,0,1),
  (6844,0,1), (6846,0,1), (6848,0,1), (6850,0,1), (6852,0,1), (6854,0,1), (6856,0,1), (6858,0,1), (6860,0,1), (6862,0,1),
  (6864,0,1), (6866,0,1), (6868,0,1), (6870,0,1), (6872,0,1), (6874,0,1), (6876,0,1), (6878,0,1), (6880,0,1), (6882,0,1),
  (6884,0,1), (6886,0,1), (6888,0,1), (6890,0,1), (6892,0,1), (6894,0,1), (6896,0,1), (6898,0,1), (6900,0,1), (6902,0,1),
  (6904,0,1), (6906,0,1), (6908,0,1), (6910,0,1), (6912,0,1), (6914,0,1), (6916,0,1), (6918,0,1), (6920,0,1), (6922,0,1),
  (6924,0,1), (6926,0,1), (6928,0,1), (6930,0,1), (6932,0,1), (6934,0,1), (6936,0,1), (6938,0,1), (6940,0,1), (6942,0,1),
  (6944,0,1), (6946,0,1), (6948,0,1), (6950,0,1), (6952,0,1), (6954,0,1), (6956,0,1), (6958,0,1), (6960,0,1), (6962,0,1),
  (6964,0,1), (6966,0,1), (6968,0,1), (6970,0,1), (6972,0,1), (6974,0,1), (6976,0,1), (6978,0,1), (6980,0,1), (6982,0,1),
  (6984,0,1), (6986,0,1), (6988,0,1), (6990,0,1), (6992,0,1), (6994,0,1), (6996,0,1), (6998,0,1), (7000,0,1), (7002,0,1),
  (7004,0,1), (7006,0,1), (7008,0,1), (7010,0,1), (7012,0,1), (7014,0,1), (7016,0,1), (7018,0,1), (7020,0,1), (7022,0,1),
  (7024,0,1), (7026,0,1), (7028,0,1), (7030,0,1), (7032,0,1), (7034,0,1), (7036,0,1), (7038,0,1), (7040,0,1), (7042,0,1),
  (7044,0,1), (7046,0,1), (7048,0,1), (7050,0,1), (7052,0,1), (7054,0,1), (7056,0,1), (7058,0,1), (7060,0,1), (7062,0,1),
  (7064,0,1), (7066,0,1), (7068,0,1), (7070,0,1), (7072,0,1), (7074,0,1), (7076,0,1), (7078,0,1), (7080,0,1), (7082,0,1),
  (7084,0,1), (7086,0,1), (7088,0,1), (7090,0,1), (7092,0,1), (7094,0,1), (7096,0,1), (7098,0,1), (7100,0,1), (7102,0,1),
  (7104,0,1), (7106,0,1), (7108,0,1), (7110,0,1), (7112,0,1), (7114,0,1), (7116,0,1), (7118,0,1), (7120,0,1), (7122,0,1),
  (7124,0,1), (7126,0,1), (7128,0,1), (7130,0,1), (7132,0,1), (7134,0,1), (7136,0,1), (7138,0,1), (7140,0,1), (7142,0,1),
  (7144,0,1), (7146,0,1), (7148,0,1), (7150,0,1), (7152,0,1), (7154,0,1), (7156,0,1), (7158,0,1), (7160,0,1), (7162,0,1),
  (7164,0,1), (7166,0,1), (7168,0,1), (7170,0,1), (7172,0,1), (7174,0,1), (7176,0,1), (7178,0,1), (7180,0,1), (7182,0,1),
  (7184,0,1), (7186,0,1), (7188,0,1), (7190,0,1), (7192,0,1), (7194,0,1), (7196,0,1), (7198,0,1), (7200,0,1), (7202,0,1),
  (7204,0,1), (7206,0,1), (7208,0,1), (7210,0,1), (7212,0,1), (7214,0,1), (7216,0,1), (7218,0,1), (7220,0,1), (7222,0,1),
  (7224,0,1), (7226,0,1), (7228,0,1), (7230,0,1), (7232,0,1), (7234,0,1), (7236,0,1), (7238,0,1), (7240,0,1), (7242,0,1),
  (7244,0,1), (7246,0,1), (7248,0,1), (7250,0,1), (7252,0,1), (7254,0,1), (7256,0,1), (7258,0,1), (7260,0,1), (7262,0,1),
  (7264,0,1), (7266,0,1), (7268,0,1), (7270,0,1), (7272,0,1), (7274,0,1), (7276,0,1), (7278,0,1), (7280,0,1), (7282,0,1),
  (7284,0,1), (7286,0,1), (7288,0,1), (7290,0,1), (7292,0,1), (7294,0,1), (7296,0,1), (7298,0,1), (7300,0,1), (7302,0,1),
  (7304,0,1), (7306,0,1), (7308,0,1), (7310,0,1), (7312,0,1), (7314,0,1), (7316,0,1), (7318,0,1), (7320,0,1), (7322,0,1),
  (7324,0,1), (7326,0,1), (7328,0,1), (7330,0,1), (7332,0,1), (7334,0,1), (7336,0,1), (7338,0,1), (7340,0,1), (7342,0,1),
  (7344,0,1), (7346,0,1), (7348,0,1), (7350,0,1), (7352,0,1), (7354,0,1), (7356,0,1), (7358,0,1), (7360,0,1), (7362,0,1),
  (7364,0,1), (7366,0,1), (7368,0,1), (7370,0,1), (7372,0,1), (7374,0,1), (7376,0,1), (7378,0,1), (7380,0,1), (7382,0,1),
  (7384,0,1), (7386,0,1), (7388,0,1), (7390,0,1), (7392,0,1), (7394,0,1), (7396,0,1), (7398,0,1), (7400,0,1), (7402,0,1),
  (7404,0,1), (7406,0,1), (7408,0,1), (7410,0,1), (7412,0,1), (7414,0,1), (7416,0,1), (7418,0,1), (7420,0,1), (7422,0,1),
  (7424,0,1), (7426,0,1), (7428,0,1)
]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
def part3_cert_46 :
    PLift (checkSchedV2 segTable recipPack 5691 sc46 7429 = true) :=
  ⟨by decide +kernel⟩

def sc47 : List (ℕ × ℕ × ℕ) := [
  (7430,0,1), (7432,0,1), (7434,0,1), (7436,0,1), (7438,0,1), (7440,0,1), (7442,0,1), (7444,0,1), (7446,0,1), (7448,0,1),
  (7450,0,1), (7452,0,1), (7454,0,1), (7456,0,1), (7458,0,1), (7460,0,1), (7462,0,1), (7464,0,1), (7466,0,1), (7468,0,1),
  (7470,0,1), (7472,0,1), (7474,0,1), (7476,0,1), (7478,0,1), (7480,0,1), (7482,0,1), (7484,0,1), (7486,0,1), (7488,0,1),
  (7490,0,1), (7492,0,1), (7494,0,1), (7496,0,1), (7498,0,1), (7500,0,1), (7502,0,1), (7504,0,1), (7506,0,1), (7508,0,1),
  (7510,0,1), (7512,0,1), (7514,0,1), (7516,0,1), (7518,0,1), (7520,0,1), (7522,0,1), (7524,0,1), (7526,0,1), (7528,0,1),
  (7530,0,1), (7532,0,1), (7534,0,1), (7536,0,1), (7538,0,1), (7540,0,1), (7542,0,1), (7544,0,1), (7546,0,1), (7548,0,1),
  (7550,0,1), (7552,0,1), (7554,0,1), (7556,0,1), (7558,0,1), (7560,0,1), (7562,0,1), (7564,0,1), (7566,0,1), (7568,0,1),
  (7570,0,1), (7572,0,1), (7574,0,1), (7576,0,1), (7578,0,1), (7580,0,1), (7582,0,1), (7584,0,1), (7586,0,1), (7588,0,1),
  (7590,0,1), (7592,0,1), (7594,0,1), (7596,0,1), (7598,0,1), (7600,0,1), (7602,0,1), (7604,0,1), (7606,0,1), (7608,0,1),
  (7610,0,1), (7612,0,1), (7614,0,1), (7616,0,1), (7618,0,1), (7620,0,1), (7622,0,1), (7624,0,1), (7626,0,1), (7628,0,1),
  (7630,0,1), (7632,0,1), (7634,0,1), (7636,0,1), (7638,0,1), (7640,0,1), (7642,0,1), (7644,0,1), (7646,0,1), (7648,0,1),
  (7650,0,1), (7652,0,1), (7654,0,1), (7656,0,1), (7658,0,1), (7660,0,1), (7662,0,1), (7664,0,1), (7666,0,1), (7668,0,1),
  (7670,0,1), (7672,0,1), (7674,0,1), (7676,0,1), (7678,0,1), (7680,0,1), (7682,0,1), (7684,0,1), (7686,0,1), (7688,0,1),
  (7690,0,1), (7692,0,1), (7694,0,1), (7696,0,1), (7698,0,1), (7700,0,1), (7702,0,1), (7704,0,1), (7706,0,1), (7708,0,1),
  (7710,0,1), (7712,0,1), (7714,0,1), (7716,0,1), (7718,0,1), (7720,0,1), (7722,0,1), (7724,0,1), (7726,0,1), (7728,0,1),
  (7730,0,1), (7732,0,1), (7734,0,1), (7736,0,1), (7738,0,1), (7740,0,1), (7742,0,1), (7744,0,1), (7746,0,1), (7748,0,1),
  (7750,0,1), (7752,0,1), (7754,0,1), (7756,0,1), (7758,0,1), (7760,0,1), (7762,0,1), (7764,0,1), (7766,0,1), (7768,0,1),
  (7770,0,1), (7772,0,1), (7774,0,1), (7776,0,1), (7778,0,1), (7780,0,1), (7782,0,1), (7784,0,1), (7786,0,1), (7788,0,1),
  (7790,0,1), (7792,0,1), (7794,0,1), (7796,0,1), (7798,0,1), (7800,0,1), (7802,0,1), (7804,0,1), (7806,0,1), (7808,0,1),
  (7810,0,1), (7812,0,1), (7814,0,1), (7816,0,1), (7818,0,1), (7820,0,1), (7822,0,1), (7824,0,1), (7826,0,1), (7828,0,1),
  (7830,0,1), (7832,0,1), (7834,0,1), (7836,0,1), (7838,0,1), (7840,0,1), (7842,0,1), (7844,0,1), (7846,0,1), (7848,0,1),
  (7850,0,1), (7852,0,1), (7854,0,1), (7856,0,1), (7858,0,1), (7860,0,1), (7862,0,1), (7864,0,1), (7866,0,1), (7868,0,1),
  (7870,0,1), (7872,0,1), (7874,0,1), (7876,0,1), (7878,0,1), (7880,0,1), (7882,0,1), (7884,0,1), (7886,0,1), (7888,0,1),
  (7890,0,1), (7892,0,1), (7894,0,1), (7896,0,1), (7898,0,1), (7900,0,1), (7902,0,1), (7904,0,1), (7906,0,1), (7908,0,1),
  (7910,0,1), (7912,0,1), (7914,0,1), (7916,0,1), (7918,0,1), (7920,0,1), (7922,0,1), (7924,0,1), (7926,0,1), (7928,0,1),
  (7930,0,1), (7932,0,1), (7934,0,1), (7936,0,1), (7938,0,1), (7940,0,1), (7942,0,1), (7944,0,1), (7946,0,1), (7948,0,1),
  (7950,0,1), (7952,0,1), (7954,0,1), (7956,0,1), (7958,0,1), (7960,0,1), (7962,0,1), (7964,0,1), (7966,0,1), (7968,0,1),
  (7970,0,1), (7972,0,1), (7974,0,1), (7976,0,1), (7978,0,1), (7980,0,1), (7982,0,1), (7984,0,1), (7986,0,1), (7988,0,1),
  (7990,0,1), (7992,0,1), (7994,0,1), (7996,0,1), (7998,0,1), (8000,0,1), (8002,0,1), (8004,0,1), (8006,0,1), (8008,0,1),
  (8010,0,1), (8012,0,1), (8014,0,1), (8016,0,1), (8018,0,1), (8020,0,1), (8022,0,1), (8024,0,1), (8026,0,1), (8028,0,1),
  (8030,0,1), (8032,0,1), (8034,0,1), (8036,0,1), (8038,0,1), (8040,0,1), (8042,0,1), (8044,0,1), (8046,0,1), (8048,0,1),
  (8050,0,1), (8052,0,1), (8054,0,1), (8056,0,1), (8058,0,1), (8060,0,1), (8062,0,1), (8064,0,1), (8066,0,1), (8068,0,1),
  (8070,0,1), (8072,0,1), (8074,0,1), (8076,0,1), (8078,0,1), (8080,0,1), (8082,0,1), (8085,0,1), (8086,0,1), (8088,0,1),
  (8090,0,1), (8092,0,1), (8094,0,1), (8096,0,1), (8098,0,1), (8100,0,1), (8102,0,1), (8104,0,1), (8106,0,1), (8108,0,1),
  (8110,0,1), (8112,0,1), (8114,0,1), (8116,0,1), (8118,0,1), (8120,0,1), (8122,0,1), (8124,0,1), (8126,0,1), (8128,0,1),
  (8130,0,1), (8132,0,1), (8134,0,1), (8136,0,1), (8138,0,1), (8140,0,1), (8142,0,1), (8144,0,1), (8146,0,1), (8148,0,1),
  (8150,0,1), (8152,0,1), (8154,0,1), (8156,0,1), (8158,0,1), (8160,0,1), (8162,0,1), (8164,0,1), (8166,0,1), (8168,0,1),
  (8170,0,1), (8172,0,1), (8174,0,1), (8176,0,1), (8178,0,1), (8180,0,1), (8182,0,1), (8184,0,1), (8186,0,1), (8188,0,1),
  (8190,0,1), (8192,0,1), (8194,0,1), (8196,0,1), (8198,0,1), (8200,0,1), (8202,0,1), (8204,0,1), (8206,0,1), (8208,0,1),
  (8211,0,1), (8212,0,1), (8214,0,1), (8216,0,1), (8218,0,1), (8220,0,1), (8222,0,1), (8224,0,1), (8226,0,1), (8228,0,1),
  (8230,0,1), (8232,0,1), (8234,0,1), (8236,0,1), (8238,0,1), (8240,0,1), (8242,0,1), (8244,0,1), (8246,0,1), (8248,0,1),
  (8250,0,1), (8252,0,1), (8254,0,1), (8256,0,1), (8258,0,1), (8260,0,1), (8262,0,1), (8264,0,1), (8266,0,1), (8268,0,1),
  (8270,0,1), (8272,0,1), (8274,0,1), (8276,0,1), (8278,0,1), (8280,0,1), (8282,0,1), (8284,0,1), (8286,0,1), (8288,0,1),
  (8290,0,1), (8292,0,1), (8295,0,1), (8296,0,1), (8298,0,1), (8300,0,1), (8302,0,1), (8304,0,1), (8306,0,1), (8308,0,1),
  (8310,0,1), (8312,0,1), (8314,0,1), (8316,0,1), (8318,0,1), (8320,0,1), (8322,0,1), (8324,0,1), (8326,0,1), (8328,0,1),
  (8330,0,1), (8332,0,1), (8334,0,1), (8336,0,1), (8338,0,1), (8340,0,1), (8342,0,1), (8344,0,1), (8346,0,1), (8348,0,1),
  (8350,0,1), (8352,0,1), (8354,0,1), (8356,0,1), (8358,0,1), (8360,0,1), (8362,0,1), (8364,0,1), (8366,0,1), (8368,0,1),
  (8370,0,1), (8372,0,1), (8374,0,1), (8376,0,1), (8378,0,1), (8380,0,1), (8382,0,1), (8385,0,1), (8386,0,1), (8388,0,1),
  (8390,0,1), (8392,0,1), (8394,0,1), (8396,0,1), (8398,0,1), (8400,0,1), (8402,0,1), (8404,0,1), (8406,0,1), (8408,0,1),
  (8410,0,1), (8412,0,1), (8415,0,1), (8417,0,1), (8418,0,1), (8421,0,1), (8422,0,1), (8424,0,1), (8426,0,1), (8428,0,1),
  (8430,0,1), (8432,0,1), (8434,0,1), (8436,0,1), (8438,0,1), (8440,0,1), (8442,0,1), (8444,0,1), (8446,0,1), (8448,0,1),
  (8450,0,1), (8452,0,1), (8454,0,1), (8456,0,1), (8458,0,1), (8460,0,1), (8463,0,1), (8465,0,1), (8467,0,1), (8470,0,1),
  (8472,0,1), (8475,0,1), (8477,0,1), (8479,0,1), (8481,0,1), (8483,0,1), (8485,0,1), (8487,0,1), (8489,0,1), (8491,0,1),
  (8493,0,1), (8495,0,1), (8497,0,1), (8499,0,1), (8501,0,1), (8503,0,1), (8506,0,1), (8508,0,1), (8510,0,1), (8512,0,1),
  (8514,0,1), (8516,0,1), (8518,0,1), (8520,0,1), (8522,0,1), (8524,0,1), (8526,0,1), (8528,0,1), (8530,0,1), (8532,0,1),
  (8535,0,1), (8537,0,1), (8539,0,1), (8541,0,1), (8543,0,1), (8545,0,1), (8548,0,1), (8550,0,1), (8552,0,1), (8554,0,1),
  (8556,0,1), (8558,0,1), (8560,0,1), (8562,0,1), (8565,0,1), (8567,0,1), (8569,0,1), (8571,0,1), (8573,0,1), (8575,0,1),
  (8577,0,1), (8579,0,1), (8581,0,1), (8583,0,1), (8585,0,1), (8587,0,1), (8590,0,1), (8592,0,1), (8595,0,1), (8597,0,1),
  (8599,0,1), (8602,0,1), (8604,0,1), (8606,0,1), (8608,0,1), (8610,0,1), (8612,0,1), (8614,0,1), (8616,0,1), (8619,0,1),
  (8621,0,1), (8623,0,1), (8626,0,1), (8628,0,1), (8631,0,1), (8633,0,1), (8635,0,1), (8637,0,1), (8639,0,1), (8641,0,1),
  (8643,0,1), (8646,0,1), (8648,0,1), (8650,0,1), (8652,0,1), (8655,0,1), (8657,0,1), (8659,0,1), (8661,0,1), (8663,0,1),
  (8665,0,1), (8667,0,1), (8669,0,1), (8671,0,1), (8674,0,1), (8676,0,1), (8678,0,1), (8680,0,1), (8682,0,1), (8685,0,1),
  (8687,0,1), (8689,0,1), (8691,0,1), (8693,0,1), (8695,0,1), (8697,0,1), (8699,0,1), (8701,0,1), (8703,0,1), (8705,0,1),
  (8707,0,1), (8710,0,1), (8712,0,1), (8715,0,1), (8717,0,1), (8719,0,1), (8722,0,1), (8724,0,1), (8726,0,1), (8728,0,1),
  (8730,0,1), (8732,0,1), (8734,0,1), (8736,0,1), (8738,0,1), (8740,0,1), (8742,0,1), (8745,0,1), (8747,0,1), (8749,0,1),
  (8751,0,1), (8753,0,1), (8755,0,1), (8758,0,1), (8760,0,1), (8763,0,1), (8765,0,1), (8767,0,1), (8770,0,1), (8772,0,1),
  (8775,0,1), (8777,0,1), (8779,0,1), (8781,0,1), (8783,0,1), (8785,0,1), (8788,0,1), (8790,0,1), (8793,0,1), (8795,0,1),
  (8797,0,1), (8800,0,1), (8802,0,1), (8805,0,1), (8807,0,1), (8809,0,1), (8812,0,1), (8815,0,1), (8817,0,1), (8819,0,1),
  (8821,0,1), (8824,0,1), (8827,0,1), (8830,0,1), (8832,0,1), (8835,0,1), (8837,0,1), (8839,0,1), (8842,0,1), (8845,0,1),
  (8848,0,1), (8850,0,1), (8853,0,1), (8856,0,1), (8858,0,1), (8860,0,1), (8862,0,1), (8865,0,1), (8867,0,1), (8869,0,1),
  (8871,0,1), (8873,0,1), (8875,0,1), (8878,0,1), (8880,0,1), (8883,0,1), (8886,0,1), (8889,0,1), (8891,0,1), (8893,0,1),
  (8896,0,1), (8898,0,1), (8901,0,1), (8903,0,1), (8905,0,1), (8908,0,1), (8911,0,1), (8913,0,1), (8916,0,1), (8919,0,1),
  (8921,0,1), (8923,0,1), (8926,0,1), (8928,0,1), (8931,0,1), (8933,0,1), (8935,0,1), (8938,0,1), (8940,0,1), (8943,0,1),
  (8946,0,1), (8949,0,1), (8951,0,1), (8953,0,1), (8956,0,1), (8958,0,1), (8961,0,1), (8963,0,1), (8965,0,1), (8968,0,1),
  (8970,0,1), (8973,0,1), (8976,0,1), (8979,0,1), (8981,0,1), (8983,0,1), (8986,0,1), (8988,0,1), (8991,0,1), (8993,0,1),
  (8996,0,1), (8998,0,1), (8999,0,1)
]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
def part3_cert_47 :
    PLift (checkSchedV2 segTable recipPack 7429 sc47 9000 = true) :=
  ⟨by decide +kernel⟩

theorem H3_lt_9000 (n : ℕ) (hn1 : 246 ≤ n) (hn2 : n < 9000) :
    (long n).card + 2 * (atLeastAverage n).card ≤ tot n := by
  if h0 : n < 291 then exact checkSchedV2_sound 246 291 sc0 part3_cert_0.down n (by omega) h0
  else
  if h1 : n < 334 then exact checkSchedV2_sound 291 334 sc1 part3_cert_1.down n (by omega) h1
  else
  if h2 : n < 373 then exact checkSchedV2_sound 334 373 sc2 part3_cert_2.down n (by omega) h2
  else
  if h3 : n < 409 then exact checkSchedV2_sound 373 409 sc3 part3_cert_3.down n (by omega) h3
  else
  if h4 : n < 443 then exact checkSchedV2_sound 409 443 sc4 part3_cert_4.down n (by omega) h4
  else
  if h5 : n < 480 then exact checkSchedV2_sound 443 480 sc5 part3_cert_5.down n (by omega) h5
  else
  if h6 : n < 517 then exact checkSchedV2_sound 480 517 sc6 part3_cert_6.down n (by omega) h6
  else
  if h7 : n < 553 then exact checkSchedV2_sound 517 553 sc7 part3_cert_7.down n (by omega) h7
  else
  if h8 : n < 585 then exact checkSchedV2_sound 553 585 sc8 part3_cert_8.down n (by omega) h8
  else
  if h9 : n < 619 then exact checkSchedV2_sound 585 619 sc9 part3_cert_9.down n (by omega) h9
  else
  if h10 : n < 654 then exact checkSchedV2_sound 619 654 sc10 part3_cert_10.down n (by omega) h10
  else
  if h11 : n < 691 then exact checkSchedV2_sound 654 691 sc11 part3_cert_11.down n (by omega) h11
  else
  if h12 : n < 730 then exact checkSchedV2_sound 691 730 sc12 part3_cert_12.down n (by omega) h12
  else
  if h13 : n < 771 then exact checkSchedV2_sound 730 771 sc13 part3_cert_13.down n (by omega) h13
  else
  if h14 : n < 814 then exact checkSchedV2_sound 771 814 sc14 part3_cert_14.down n (by omega) h14
  else
  if h15 : n < 860 then exact checkSchedV2_sound 814 860 sc15 part3_cert_15.down n (by omega) h15
  else
  if h16 : n < 903 then exact checkSchedV2_sound 860 903 sc16 part3_cert_16.down n (by omega) h16
  else
  if h17 : n < 953 then exact checkSchedV2_sound 903 953 sc17 part3_cert_17.down n (by omega) h17
  else
  if h18 : n < 1006 then exact checkSchedV2_sound 953 1006 sc18 part3_cert_18.down n (by omega) h18
  else
  if h19 : n < 1061 then exact checkSchedV2_sound 1006 1061 sc19 part3_cert_19.down n (by omega) h19
  else
  if h20 : n < 1117 then exact checkSchedV2_sound 1061 1117 sc20 part3_cert_20.down n (by omega) h20
  else
  if h21 : n < 1177 then exact checkSchedV2_sound 1117 1177 sc21 part3_cert_21.down n (by omega) h21
  else
  if h22 : n < 1239 then exact checkSchedV2_sound 1177 1239 sc22 part3_cert_22.down n (by omega) h22
  else
  if h23 : n < 1303 then exact checkSchedV2_sound 1239 1303 sc23 part3_cert_23.down n (by omega) h23
  else
  if h24 : n < 1367 then exact checkSchedV2_sound 1303 1367 sc24 part3_cert_24.down n (by omega) h24
  else
  if h25 : n < 1435 then exact checkSchedV2_sound 1367 1435 sc25 part3_cert_25.down n (by omega) h25
  else
  if h26 : n < 1506 then exact checkSchedV2_sound 1435 1506 sc26 part3_cert_26.down n (by omega) h26
  else
  if h27 : n < 1580 then exact checkSchedV2_sound 1506 1580 sc27 part3_cert_27.down n (by omega) h27
  else
  if h28 : n < 1667 then exact checkSchedV2_sound 1580 1667 sc28 part3_cert_28.down n (by omega) h28
  else
  if h29 : n < 1761 then exact checkSchedV2_sound 1667 1761 sc29 part3_cert_29.down n (by omega) h29
  else
  if h30 : n < 1854 then exact checkSchedV2_sound 1761 1854 sc30 part3_cert_30.down n (by omega) h30
  else
  if h31 : n < 1935 then exact checkSchedV2_sound 1854 1935 sc31 part3_cert_31.down n (by omega) h31
  else
  if h32 : n < 2015 then exact checkSchedV2_sound 1935 2015 sc32 part3_cert_32.down n (by omega) h32
  else
  if h33 : n < 2105 then exact checkSchedV2_sound 2015 2105 sc33 part3_cert_33.down n (by omega) h33
  else
  if h34 : n < 2204 then exact checkSchedV2_sound 2105 2204 sc34 part3_cert_34.down n (by omega) h34
  else
  if h35 : n < 2322 then exact checkSchedV2_sound 2204 2322 sc35 part3_cert_35.down n (by omega) h35
  else
  if h36 : n < 2458 then exact checkSchedV2_sound 2322 2458 sc36 part3_cert_36.down n (by omega) h36
  else
  if h37 : n < 2613 then exact checkSchedV2_sound 2458 2613 sc37 part3_cert_37.down n (by omega) h37
  else
  if h38 : n < 2803 then exact checkSchedV2_sound 2613 2803 sc38 part3_cert_38.down n (by omega) h38
  else
  if h39 : n < 3021 then exact checkSchedV2_sound 2803 3021 sc39 part3_cert_39.down n (by omega) h39
  else
  if h40 : n < 3231 then exact checkSchedV2_sound 3021 3231 sc40 part3_cert_40.down n (by omega) h40
  else
  if h41 : n < 3415 then exact checkSchedV2_sound 3231 3415 sc41 part3_cert_41.down n (by omega) h41
  else
  if h42 : n < 3693 then exact checkSchedV2_sound 3415 3693 sc42 part3_cert_42.down n (by omega) h42
  else
  if h43 : n < 4156 then exact checkSchedV2_sound 3693 4156 sc43 part3_cert_43.down n (by omega) h43
  else
  if h44 : n < 4798 then exact checkSchedV2_sound 4156 4798 sc44 part3_cert_44.down n (by omega) h44
  else
  if h45 : n < 5691 then exact checkSchedV2_sound 4798 5691 sc45 part3_cert_45.down n (by omega) h45
  else
  if h46 : n < 7429 then exact checkSchedV2_sound 5691 7429 sc46 part3_cert_46.down n (by omega) h46
  else
  exact checkSchedV2_sound 7429 9000 sc47 part3_cert_47.down n (by omega) hn2

theorem H3_holds : OMA.R_oeis_a262669_R1.H3 := by
  unfold OMA.R_oeis_a262669_R1.H3
  dsimp only
  intro n hn
  have hmain : (long n).card + 2 * (atLeastAverage n).card ≤ tot n := by
    by_cases h9000 : 9000 ≤ n
    · exact H3_ge_9000 n h9000
    · exact H3_lt_9000 n (by omega) (by omega)
  have hpairs : ((Icc 1 n) ×ˢ (Icc 1 n)).filter (fun (b, d) => b.Coprime d ∧ n < b + d) = pairs n := by
    ext ⟨b, d⟩; simp [pairs]
  have hlong : (((Icc 1 n) ×ˢ (Icc 1 n)).filter (fun (b, d) => b.Coprime d ∧ n < b + d)).filter
      (fun (b, d) => b * d < ∑ k ∈ Icc 1 n, Nat.totient k) = long n := by
    rw [hpairs]; unfold long tot; ext ⟨b, d⟩; simp only [mem_filter]
  have hala : (((Icc 1 n) ×ˢ (Icc 1 n)).filter (fun (b, d) => b.Coprime d ∧ n < b + d)).filter
      (fun (b, d) => b * d ≤ ∑ k ∈ Icc 1 n, Nat.totient k) = atLeastAverage n := by
    rw [hpairs]; unfold atLeastAverage tot; ext ⟨b, d⟩; simp only [mem_filter]
  rw [hlong, hala]
  exact hmain

end OMAA262669H3

theorem OMA.solution : OMA.R_oeis_a262669_R1.H3 := OMAA262669H3.H3_holds
