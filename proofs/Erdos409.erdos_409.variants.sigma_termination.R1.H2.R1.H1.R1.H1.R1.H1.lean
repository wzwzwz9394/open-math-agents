import OMAReductions.R_Erdos409_erdos_409_variants_sigma_termination_R1_H2_R1_H1_R1_H1_R1

/-!
# The nonsquare odd starting values from 513 through 811

Each edge below checks a factorization by multiplication and evaluates the
divisor sum by multiplicativity. The numbers increase to a fixed prime.
Order the certificates from large to small so all incoming edges to the
same number can refer to the same proof. No divisor sets are enumerated.
-/

namespace SigmaOddWindow

open ArithmeticFunction Finset Function
open scoped ArithmeticFunction.sigma

def step (n : ℕ) : ℕ := (∑ d ∈ n.divisors, d) - 1

def Bounded (n : ℕ) : Prop := ∃ B : ℕ, ∀ i : ℕ, step^[i] n ≤ B

structure Check (n s : ℕ) : Prop where
  value : σ 1 n = s

/-- All entries are below 56², so a single gcd with 55! verifies
primality for every candidate above 55. -/
lemma trial (p : ℕ) (lo : 1 < p) (hi : p < 56^2)
    (h : Nat.gcd p (Nat.factorial 55) = 1) : p.Prime := by
  by_contra v
  have z := Nat.minFac_prime (show p ≠ 1 by omega)
  have f := Nat.minFac_sq_le_self (by omega : 0 < p) v
  have b : p.minFac ≤ 55 := by
    by_contra! u
    exact hi.not_ge ((Nat.pow_le_pow_left u 2).trans f)
  have i := Nat.dvd_gcd (Nat.minFac_dvd p) (Nat.dvd_factorial z.pos b)
  rw [h] at i
  exact z.not_dvd_one i

lemma single (p : ℕ) (h : p.Prime) : Check p (p+1) := by
  constructor
  rw [sigma_one_apply,h.divisors,sum_pair h.ne_one.symm,add_comm]

def geometric (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => geometric p k + p^(k+1)

lemma power (p k : ℕ) (h : p.Prime) : Check (p^k) (geometric p k) := by
  constructor
  rw [sigma_one_apply_prime_pow h]
  induction k with
  | zero => simp [geometric]
  | succ k ih => rw [sum_range_succ,ih,geometric]

lemma times {a b u v : ℕ} (x : Check a u) (y : Check b v) (h : a.Coprime b) :
    Check (a*b) (u*v) := by
  constructor
  rw [isMultiplicative_sigma.map_mul_of_coprime h,x.value,y.value]

lemma terminal (n : ℕ) (h : n.Prime) : Bounded n := by
  have e : step n = n := by
    rw [step,←sigma_one_apply,(single n h).value,Nat.add_sub_cancel]
  exact ⟨n, fun i => (iterate_fixed e i).le⟩

lemma back {n m : ℕ} (h : Check n (m+1)) (b : Bounded m) : Bounded n := by
  have e : step n = m := by
    rw [step,←sigma_one_apply,h.value,Nat.add_sub_cancel]
  obtain ⟨B,v⟩ := b
  refine ⟨max n B, ?_⟩
  rintro (_|i)
  · exact le_max_left _ _
  rw [iterate_succ_apply,e]
  exact (v i).trans (le_max_right _ _)

def Tail (a : ℕ) : Prop :=
  ∀ k : ℕ, a+2*k ≤ 812 → ¬ IsSquare (a+2*k) → Bounded (a+2*k)

lemma prepend {a : ℕ} (p : ¬ IsSquare a → Bounded a) (t : Tail (a+2)) : Tail a := by
  rintro (_|k)
  · simpa using fun _ : a ≤ 812 => p
  rw [show a+2*(k+1) = a+2+2*k by omega]
  exact t k

lemma add {a : ℕ} (p : Bounded a) (t : Tail (a+2)) : Tail a :=
  prepend (fun _ => p) t

lemma skip (r : ℕ) (t : Tail (r*r+2)) : Tail (r*r) :=
  prepend (fun h => (h ⟨r,rfl⟩).elim) t

lemma finish : Tail 813 := by
  intro k h
  omega

private theorem b3119 : Bounded 3119 :=
  terminal 3119 (trial 3119 (by decide) (by decide) (by decide))
private theorem b2687 : Bounded 2687 :=
  terminal 2687 (trial 2687 (by decide) (by decide) (by decide))
private theorem b2375 : Bounded 2375 :=
  back (m := 3119) (times (power 5 3 (by decide)) (single 19 (by decide)) (by decide)) b3119
private theorem b2279 : Bounded 2279 :=
  back (m := 2375) (times (single 43 (by decide)) (single 53 (by decide)) (by decide)) b2375
private theorem b2183 : Bounded 2183 :=
  back (m := 2279) (times (single 37 (by decide)) (single 59 (trial 59 (by decide) (by decide) (by decide))) (by decide)) b2279
private theorem b2063 : Bounded 2063 :=
  terminal 2063 (trial 2063 (by decide) (by decide) (by decide))
private theorem b2039 : Bounded 2039 :=
  terminal 2039 (trial 2039 (by decide) (by decide) (by decide))
private theorem b2015 : Bounded 2015 :=
  back (m := 2687) (times (single 5 (by decide)) (times (single 13 (by decide)) (single 31 (by decide)) (by decide)) (by decide)) b2687
private theorem b1919 : Bounded 1919 :=
  back (m := 2039) (times (single 19 (by decide)) (single 101 (trial 101 (by decide) (by decide) (by decide))) (by decide)) b2039
private theorem b1847 : Bounded 1847 :=
  terminal 1847 (trial 1847 (by decide) (by decide) (by decide))
private theorem b1823 : Bounded 1823 :=
  terminal 1823 (trial 1823 (by decide) (by decide) (by decide))
private theorem b1799 : Bounded 1799 :=
  back (m := 2063) (times (single 7 (by decide)) (single 257 (trial 257 (by decide) (by decide) (by decide))) (by decide)) b2063
private theorem b1639 : Bounded 1639 :=
  back (m := 1799) (times (single 11 (by decide)) (single 149 (trial 149 (by decide) (by decide) (by decide))) (by decide)) b1799
private theorem b1535 : Bounded 1535 :=
  back (m := 1847) (times (single 5 (by decide)) (single 307 (trial 307 (by decide) (by decide) (by decide))) (by decide)) b1847
private theorem b1495 : Bounded 1495 :=
  back (m := 2015) (times (single 5 (by decide)) (times (single 13 (by decide)) (single 23 (by decide)) (by decide)) (by decide)) b2015
private theorem b1487 : Bounded 1487 :=
  terminal 1487 (trial 1487 (by decide) (by decide) (by decide))
private theorem b1439 : Bounded 1439 :=
  terminal 1439 (trial 1439 (by decide) (by decide) (by decide))
private theorem b1403 : Bounded 1403 :=
  back (m := 1487) (times (single 23 (by decide)) (single 61 (trial 61 (by decide) (by decide) (by decide))) (by decide)) b1487
private theorem b1367 : Bounded 1367 :=
  terminal 1367 (trial 1367 (by decide) (by decide) (by decide))
private theorem b1343 : Bounded 1343 :=
  back (m := 1439) (times (single 17 (by decide)) (single 79 (trial 79 (by decide) (by decide) (by decide))) (by decide)) b1439
private theorem b1319 : Bounded 1319 :=
  terminal 1319 (trial 1319 (by decide) (by decide) (by decide))
private theorem b1295 : Bounded 1295 :=
  back (m := 1823) (times (single 5 (by decide)) (times (single 7 (by decide)) (single 37 (by decide)) (by decide)) (by decide)) b1823
private theorem b1271 : Bounded 1271 :=
  back (m := 1343) (times (single 31 (by decide)) (single 41 (by decide)) (by decide)) b1343
private theorem b1247 : Bounded 1247 :=
  back (m := 1319) (times (single 29 (by decide)) (single 43 (by decide)) (by decide)) b1319
private theorem b1239 : Bounded 1239 :=
  back (m := 1919) (times (single 3 (by decide)) (times (single 7 (by decide)) (single 59 (trial 59 (by decide) (by decide) (by decide))) (by decide)) (by decide)) b1919
private theorem b1227 : Bounded 1227 :=
  back (m := 1639) (times (single 3 (by decide)) (single 409 (trial 409 (by decide) (by decide) (by decide))) (by decide)) b1639
private theorem b1223 : Bounded 1223 :=
  terminal 1223 (trial 1223 (by decide) (by decide) (by decide))
private theorem b1215 : Bounded 1215 :=
  back (m := 2183) (times (power 3 5 (by decide)) (single 5 (by decide)) (by decide)) b2183
private theorem b1199 : Bounded 1199 :=
  back (m := 1319) (times (single 11 (by decide)) (single 109 (trial 109 (by decide) (by decide) (by decide))) (by decide)) b1319
private theorem b1175 : Bounded 1175 :=
  back (m := 1487) (times (power 5 2 (by decide)) (single 47 (by decide)) (by decide)) b1487
private theorem b1169 : Bounded 1169 :=
  back (m := 1343) (times (single 7 (by decide)) (single 167 (trial 167 (by decide) (by decide) (by decide))) (by decide)) b1343
private theorem b1151 : Bounded 1151 :=
  terminal 1151 (trial 1151 (by decide) (by decide) (by decide))
private theorem b1119 : Bounded 1119 :=
  back (m := 1495) (times (single 3 (by decide)) (single 373 (trial 373 (by decide) (by decide) (by decide))) (by decide)) b1495
private theorem b1111 : Bounded 1111 :=
  back (m := 1223) (times (single 11 (by decide)) (single 101 (trial 101 (by decide) (by decide) (by decide))) (by decide)) b1223
private theorem b1103 : Bounded 1103 :=
  terminal 1103 (trial 1103 (by decide) (by decide) (by decide))
private theorem b1091 : Bounded 1091 :=
  terminal 1091 (trial 1091 (by decide) (by decide) (by decide))
private theorem b1079 : Bounded 1079 :=
  back (m := 1175) (times (single 13 (by decide)) (single 83 (trial 83 (by decide) (by decide) (by decide))) (by decide)) b1175
private theorem b1063 : Bounded 1063 :=
  terminal 1063 (trial 1063 (by decide) (by decide) (by decide))
private theorem b1055 : Bounded 1055 :=
  back (m := 1271) (times (single 5 (by decide)) (single 211 (trial 211 (by decide) (by decide) (by decide))) (by decide)) b1271
private theorem b1039 : Bounded 1039 :=
  terminal 1039 (trial 1039 (by decide) (by decide) (by decide))
private theorem b1031 : Bounded 1031 :=
  terminal 1031 (trial 1031 (by decide) (by decide) (by decide))
private theorem b1023 : Bounded 1023 :=
  back (m := 1535) (times (single 3 (by decide)) (times (single 11 (by decide)) (single 31 (by decide)) (by decide)) (by decide)) b1535
private theorem b1007 : Bounded 1007 :=
  back (m := 1079) (times (single 19 (by decide)) (single 53 (by decide)) (by decide)) b1079
private theorem b992 : Bounded 992 :=
  back (m := 2015) (times (power 2 5 (by decide)) (single 31 (by decide)) (by decide)) b2015
private theorem b991 : Bounded 991 :=
  terminal 991 (trial 991 (by decide) (by decide) (by decide))
private theorem b983 : Bounded 983 :=
  terminal 983 (trial 983 (by decide) (by decide) (by decide))
private theorem b967 : Bounded 967 :=
  terminal 967 (trial 967 (by decide) (by decide) (by decide))
private theorem b961 : Bounded 961 := back (m := 992) (power 31 2 (by decide)) b992
private theorem b959 : Bounded 959 :=
  back (m := 1103) (times (single 7 (by decide)) (single 137 (trial 137 (by decide) (by decide) (by decide))) (by decide)) b1103
private theorem b947 : Bounded 947 :=
  terminal 947 (trial 947 (by decide) (by decide) (by decide))
private theorem b935 : Bounded 935 :=
  back (m := 1295) (times (single 5 (by decide)) (times (single 11 (by decide)) (single 17 (by decide)) (by decide)) (by decide)) b1295
private theorem b929 : Bounded 929 :=
  terminal 929 (trial 929 (by decide) (by decide) (by decide))
private theorem b919 : Bounded 919 :=
  terminal 919 (trial 919 (by decide) (by decide) (by decide))
private theorem b911 : Bounded 911 :=
  terminal 911 (trial 911 (by decide) (by decide) (by decide))
private theorem b899 : Bounded 899 :=
  back (m := 959) (times (single 29 (by decide)) (single 31 (by decide)) (by decide)) b959
private theorem b895 : Bounded 895 :=
  back (m := 1079) (times (single 5 (by decide)) (single 179 (trial 179 (by decide) (by decide) (by decide))) (by decide)) b1079
private theorem b887 : Bounded 887 :=
  terminal 887 (trial 887 (by decide) (by decide) (by decide))
private theorem b883 : Bounded 883 :=
  terminal 883 (trial 883 (by decide) (by decide) (by decide))
private theorem b879 : Bounded 879 :=
  back (m := 1175) (times (single 3 (by decide)) (single 293 (trial 293 (by decide) (by decide) (by decide))) (by decide)) b1175
private theorem b867 : Bounded 867 :=
  back (m := 1227) (times (single 3 (by decide)) (power 17 2 (by decide)) (by decide)) b1227
private theorem b863 : Bounded 863 :=
  terminal 863 (trial 863 (by decide) (by decide) (by decide))
private theorem b847 : Bounded 847 :=
  back (m := 1063) (times (single 7 (by decide)) (power 11 2 (by decide)) (by decide)) b1063
private theorem b839 : Bounded 839 :=
  terminal 839 (trial 839 (by decide) (by decide) (by decide))
private theorem b831 : Bounded 831 :=
  back (m := 1111) (times (single 3 (by decide)) (single 277 (trial 277 (by decide) (by decide) (by decide))) (by decide)) b1111
private theorem b827 : Bounded 827 :=
  terminal 827 (trial 827 (by decide) (by decide) (by decide))
private theorem b815 : Bounded 815 :=
  back (m := 983) (times (single 5 (by decide)) (single 163 (trial 163 (by decide) (by decide) (by decide))) (by decide)) b983
private theorem b811 : Bounded 811 :=
  terminal 811 (trial 811 (by decide) (by decide) (by decide))
private theorem b809 : Bounded 809 :=
  terminal 809 (trial 809 (by decide) (by decide) (by decide))
private theorem b807 : Bounded 807 :=
  back (m := 1079) (times (single 3 (by decide)) (single 269 (trial 269 (by decide) (by decide) (by decide))) (by decide)) b1079
private theorem b805 : Bounded 805 :=
  back (m := 1151) (times (single 5 (by decide)) (times (single 7 (by decide)) (single 23 (by decide)) (by decide)) (by decide)) b1151
private theorem b803 : Bounded 803 :=
  back (m := 887) (times (single 11 (by decide)) (single 73 (trial 73 (by decide) (by decide) (by decide))) (by decide)) b887
private theorem b801 : Bounded 801 :=
  back (m := 1169) (times (power 3 2 (by decide)) (single 89 (trial 89 (by decide) (by decide) (by decide))) (by decide)) b1169
private theorem b799 : Bounded 799 :=
  back (m := 863) (times (single 17 (by decide)) (single 47 (by decide)) (by decide)) b863
private theorem b797 : Bounded 797 :=
  terminal 797 (trial 797 (by decide) (by decide) (by decide))
private theorem b795 : Bounded 795 :=
  back (m := 1295) (times (single 3 (by decide)) (times (single 5 (by decide)) (single 53 (by decide)) (by decide)) (by decide)) b1295
private theorem b793 : Bounded 793 :=
  back (m := 867) (times (single 13 (by decide)) (single 61 (trial 61 (by decide) (by decide) (by decide))) (by decide)) b867
private theorem b791 : Bounded 791 :=
  back (m := 911) (times (single 7 (by decide)) (single 113 (trial 113 (by decide) (by decide) (by decide))) (by decide)) b911
private theorem b789 : Bounded 789 :=
  back (m := 1055) (times (single 3 (by decide)) (single 263 (trial 263 (by decide) (by decide) (by decide))) (by decide)) b1055
private theorem b787 : Bounded 787 :=
  terminal 787 (trial 787 (by decide) (by decide) (by decide))
private theorem b785 : Bounded 785 :=
  back (m := 947) (times (single 5 (by decide)) (single 157 (trial 157 (by decide) (by decide) (by decide))) (by decide)) b947
private theorem b783 : Bounded 783 :=
  back (m := 1199) (times (power 3 3 (by decide)) (single 29 (by decide)) (by decide)) b1199
private theorem b781 : Bounded 781 :=
  back (m := 863) (times (single 11 (by decide)) (single 71 (trial 71 (by decide) (by decide) (by decide))) (by decide)) b863
private theorem b779 : Bounded 779 :=
  back (m := 839) (times (single 19 (by decide)) (single 41 (by decide)) (by decide)) b839
private theorem b777 : Bounded 777 :=
  back (m := 1215) (times (single 3 (by decide)) (times (single 7 (by decide)) (single 37 (by decide)) (by decide)) (by decide)) b1215
private theorem b775 : Bounded 775 :=
  back (m := 991) (times (power 5 2 (by decide)) (single 31 (by decide)) (by decide)) b991
private theorem b773 : Bounded 773 :=
  terminal 773 (trial 773 (by decide) (by decide) (by decide))
private theorem b771 : Bounded 771 :=
  back (m := 1031) (times (single 3 (by decide)) (single 257 (trial 257 (by decide) (by decide) (by decide))) (by decide)) b1031
private theorem b769 : Bounded 769 :=
  terminal 769 (trial 769 (by decide) (by decide) (by decide))
private theorem b767 : Bounded 767 :=
  back (m := 839) (times (single 13 (by decide)) (single 59 (trial 59 (by decide) (by decide) (by decide))) (by decide)) b839
private theorem b765 : Bounded 765 :=
  back (m := 1403) (times (power 3 2 (by decide)) (times (single 5 (by decide)) (single 17 (by decide)) (by decide)) (by decide)) b1403
private theorem b763 : Bounded 763 :=
  back (m := 879) (times (single 7 (by decide)) (single 109 (trial 109 (by decide) (by decide) (by decide))) (by decide)) b879
private theorem b761 : Bounded 761 :=
  terminal 761 (trial 761 (by decide) (by decide) (by decide))
private theorem b759 : Bounded 759 :=
  back (m := 1151) (times (single 3 (by decide)) (times (single 11 (by decide)) (single 23 (by decide)) (by decide)) (by decide)) b1151
private theorem b757 : Bounded 757 :=
  terminal 757 (trial 757 (by decide) (by decide) (by decide))
private theorem b755 : Bounded 755 :=
  back (m := 911) (times (single 5 (by decide)) (single 151 (trial 151 (by decide) (by decide) (by decide))) (by decide)) b911
private theorem b753 : Bounded 753 :=
  back (m := 1007) (times (single 3 (by decide)) (single 251 (trial 251 (by decide) (by decide) (by decide))) (by decide)) b1007
private theorem b751 : Bounded 751 :=
  terminal 751 (trial 751 (by decide) (by decide) (by decide))
private theorem b749 : Bounded 749 :=
  back (m := 863) (times (single 7 (by decide)) (single 107 (trial 107 (by decide) (by decide) (by decide))) (by decide)) b863
private theorem b747 : Bounded 747 :=
  back (m := 1091) (times (power 3 2 (by decide)) (single 83 (trial 83 (by decide) (by decide) (by decide))) (by decide)) b1091
private theorem b745 : Bounded 745 :=
  back (m := 899) (times (single 5 (by decide)) (single 149 (trial 149 (by decide) (by decide) (by decide))) (by decide)) b899
private theorem b743 : Bounded 743 :=
  terminal 743 (trial 743 (by decide) (by decide) (by decide))
private theorem b741 : Bounded 741 :=
  back (m := 1119) (times (single 3 (by decide)) (times (single 13 (by decide)) (single 19 (by decide)) (by decide)) (by decide)) b1119
private theorem b739 : Bounded 739 :=
  terminal 739 (trial 739 (by decide) (by decide) (by decide))
private theorem b737 : Bounded 737 :=
  back (m := 815) (times (single 11 (by decide)) (single 67 (trial 67 (by decide) (by decide) (by decide))) (by decide)) b815
private theorem b735 : Bounded 735 :=
  back (m := 1367) (times (single 3 (by decide)) (times (single 5 (by decide)) (power 7 2 (by decide)) (by decide)) (by decide)) b1367
private theorem b733 : Bounded 733 :=
  terminal 733 (trial 733 (by decide) (by decide) (by decide))
private theorem b731 : Bounded 731 :=
  back (m := 791) (times (single 17 (by decide)) (single 43 (by decide)) (by decide)) b791
private theorem b727 : Bounded 727 :=
  terminal 727 (trial 727 (by decide) (by decide) (by decide))
private theorem b725 : Bounded 725 :=
  back (m := 929) (times (power 5 2 (by decide)) (single 29 (by decide)) (by decide)) b929
private theorem b723 : Bounded 723 :=
  back (m := 967) (times (single 3 (by decide)) (single 241 (trial 241 (by decide) (by decide) (by decide))) (by decide)) b967
private theorem b721 : Bounded 721 :=
  back (m := 831) (times (single 7 (by decide)) (single 103 (trial 103 (by decide) (by decide) (by decide))) (by decide)) b831
private theorem b719 : Bounded 719 :=
  terminal 719 (trial 719 (by decide) (by decide) (by decide))
private theorem b717 : Bounded 717 :=
  back (m := 959) (times (single 3 (by decide)) (single 239 (trial 239 (by decide) (by decide) (by decide))) (by decide)) b959
private theorem b715 : Bounded 715 :=
  back (m := 1007) (times (single 5 (by decide)) (times (single 11 (by decide)) (single 13 (by decide)) (by decide)) (by decide)) b1007
private theorem b713 : Bounded 713 :=
  back (m := 767) (times (single 23 (by decide)) (single 31 (by decide)) (by decide)) b767
private theorem b711 : Bounded 711 :=
  back (m := 1039) (times (power 3 2 (by decide)) (single 79 (trial 79 (by decide) (by decide) (by decide))) (by decide)) b1039
private theorem b709 : Bounded 709 :=
  terminal 709 (trial 709 (by decide) (by decide) (by decide))
private theorem b707 : Bounded 707 :=
  back (m := 815) (times (single 7 (by decide)) (single 101 (trial 101 (by decide) (by decide) (by decide))) (by decide)) b815
private theorem b705 : Bounded 705 :=
  back (m := 1151) (times (single 3 (by decide)) (times (single 5 (by decide)) (single 47 (by decide)) (by decide)) (by decide)) b1151
private theorem b703 : Bounded 703 :=
  back (m := 759) (times (single 19 (by decide)) (single 37 (by decide)) (by decide)) b759
private theorem b701 : Bounded 701 :=
  terminal 701 (trial 701 (by decide) (by decide) (by decide))
private theorem b699 : Bounded 699 :=
  back (m := 935) (times (single 3 (by decide)) (single 233 (trial 233 (by decide) (by decide) (by decide))) (by decide)) b935
private theorem b697 : Bounded 697 :=
  back (m := 755) (times (single 17 (by decide)) (single 41 (by decide)) (by decide)) b755
private theorem b695 : Bounded 695 :=
  back (m := 839) (times (single 5 (by decide)) (single 139 (trial 139 (by decide) (by decide) (by decide))) (by decide)) b839
private theorem b693 : Bounded 693 :=
  back (m := 1247) (times (power 3 2 (by decide)) (times (single 7 (by decide)) (single 11 (by decide)) (by decide)) (by decide)) b1247
private theorem b691 : Bounded 691 :=
  terminal 691 (trial 691 (by decide) (by decide) (by decide))
private theorem b689 : Bounded 689 :=
  back (m := 755) (times (single 13 (by decide)) (single 53 (by decide)) (by decide)) b755
private theorem b687 : Bounded 687 :=
  back (m := 919) (times (single 3 (by decide)) (single 229 (trial 229 (by decide) (by decide) (by decide))) (by decide)) b919
private theorem b685 : Bounded 685 :=
  back (m := 827) (times (single 5 (by decide)) (single 137 (trial 137 (by decide) (by decide) (by decide))) (by decide)) b827
private theorem b683 : Bounded 683 :=
  terminal 683 (trial 683 (by decide) (by decide) (by decide))
private theorem b681 : Bounded 681 :=
  back (m := 911) (times (single 3 (by decide)) (single 227 (trial 227 (by decide) (by decide) (by decide))) (by decide)) b911
private theorem b679 : Bounded 679 :=
  back (m := 783) (times (single 7 (by decide)) (single 97 (trial 97 (by decide) (by decide) (by decide))) (by decide)) b783
private theorem b677 : Bounded 677 :=
  terminal 677 (trial 677 (by decide) (by decide) (by decide))
private theorem b675 : Bounded 675 :=
  back (m := 1239) (times (power 3 3 (by decide)) (power 5 2 (by decide)) (by decide)) b1239
private theorem b673 : Bounded 673 :=
  terminal 673 (trial 673 (by decide) (by decide) (by decide))
private theorem b671 : Bounded 671 :=
  back (m := 743) (times (single 11 (by decide)) (single 61 (trial 61 (by decide) (by decide) (by decide))) (by decide)) b743
private theorem b669 : Bounded 669 :=
  back (m := 895) (times (single 3 (by decide)) (single 223 (trial 223 (by decide) (by decide) (by decide))) (by decide)) b895
private theorem b667 : Bounded 667 :=
  back (m := 719) (times (single 23 (by decide)) (single 29 (by decide)) (by decide)) b719
private theorem b665 : Bounded 665 :=
  back (m := 959) (times (single 5 (by decide)) (times (single 7 (by decide)) (single 19 (by decide)) (by decide)) (by decide)) b959
private theorem b663 : Bounded 663 :=
  back (m := 1007) (times (single 3 (by decide)) (times (single 13 (by decide)) (single 17 (by decide)) (by decide)) (by decide)) b1007
private theorem b661 : Bounded 661 :=
  terminal 661 (trial 661 (by decide) (by decide) (by decide))
private theorem b659 : Bounded 659 :=
  terminal 659 (trial 659 (by decide) (by decide) (by decide))
private theorem b657 : Bounded 657 :=
  back (m := 961) (times (power 3 2 (by decide)) (single 73 (trial 73 (by decide) (by decide) (by decide))) (by decide)) b961
private theorem b655 : Bounded 655 :=
  back (m := 791) (times (single 5 (by decide)) (single 131 (trial 131 (by decide) (by decide) (by decide))) (by decide)) b791
private theorem b653 : Bounded 653 :=
  terminal 653 (trial 653 (by decide) (by decide) (by decide))
private theorem b651 : Bounded 651 :=
  back (m := 1023) (times (single 3 (by decide)) (times (single 7 (by decide)) (single 31 (by decide)) (by decide)) (by decide)) b1023
private theorem b649 : Bounded 649 :=
  back (m := 719) (times (single 11 (by decide)) (single 59 (trial 59 (by decide) (by decide) (by decide))) (by decide)) b719
private theorem b647 : Bounded 647 :=
  terminal 647 (trial 647 (by decide) (by decide) (by decide))
private theorem b645 : Bounded 645 :=
  back (m := 1055) (times (single 3 (by decide)) (times (single 5 (by decide)) (single 43 (by decide)) (by decide)) (by decide)) b1055
private theorem b643 : Bounded 643 :=
  terminal 643 (trial 643 (by decide) (by decide) (by decide))
private theorem b641 : Bounded 641 :=
  terminal 641 (trial 641 (by decide) (by decide) (by decide))
private theorem b639 : Bounded 639 :=
  back (m := 935) (times (power 3 2 (by decide)) (single 71 (trial 71 (by decide) (by decide) (by decide))) (by decide)) b935
private theorem b637 : Bounded 637 :=
  back (m := 797) (times (power 7 2 (by decide)) (single 13 (by decide)) (by decide)) b797
private theorem b635 : Bounded 635 :=
  back (m := 767) (times (single 5 (by decide)) (single 127 (trial 127 (by decide) (by decide) (by decide))) (by decide)) b767
private theorem b633 : Bounded 633 :=
  back (m := 847) (times (single 3 (by decide)) (single 211 (trial 211 (by decide) (by decide) (by decide))) (by decide)) b847
private theorem b631 : Bounded 631 :=
  terminal 631 (trial 631 (by decide) (by decide) (by decide))
private theorem b629 : Bounded 629 :=
  back (m := 683) (times (single 17 (by decide)) (single 37 (by decide)) (by decide)) b683
private theorem b627 : Bounded 627 :=
  back (m := 959) (times (single 3 (by decide)) (times (single 11 (by decide)) (single 19 (by decide)) (by decide)) (by decide)) b959
private theorem b623 : Bounded 623 :=
  back (m := 719) (times (single 7 (by decide)) (single 89 (trial 89 (by decide) (by decide) (by decide))) (by decide)) b719
private theorem b621 : Bounded 621 :=
  back (m := 959) (times (power 3 3 (by decide)) (single 23 (by decide)) (by decide)) b959
private theorem b619 : Bounded 619 :=
  terminal 619 (trial 619 (by decide) (by decide) (by decide))
private theorem b617 : Bounded 617 :=
  terminal 617 (trial 617 (by decide) (by decide) (by decide))
private theorem b615 : Bounded 615 :=
  back (m := 1007) (times (single 3 (by decide)) (times (single 5 (by decide)) (single 41 (by decide)) (by decide)) (by decide)) b1007
private theorem b613 : Bounded 613 :=
  terminal 613 (trial 613 (by decide) (by decide) (by decide))
private theorem b611 : Bounded 611 :=
  back (m := 671) (times (single 13 (by decide)) (single 47 (by decide)) (by decide)) b671
private theorem b609 : Bounded 609 :=
  back (m := 959) (times (single 3 (by decide)) (times (single 7 (by decide)) (single 29 (by decide)) (by decide)) (by decide)) b959
private theorem b607 : Bounded 607 :=
  terminal 607 (trial 607 (by decide) (by decide) (by decide))
private theorem b605 : Bounded 605 :=
  back (m := 797) (times (single 5 (by decide)) (power 11 2 (by decide)) (by decide)) b797
private theorem b603 : Bounded 603 :=
  back (m := 883) (times (power 3 2 (by decide)) (single 67 (trial 67 (by decide) (by decide) (by decide))) (by decide)) b883
private theorem b601 : Bounded 601 :=
  terminal 601 (trial 601 (by decide) (by decide) (by decide))
private theorem b599 : Bounded 599 :=
  terminal 599 (trial 599 (by decide) (by decide) (by decide))
private theorem b597 : Bounded 597 :=
  back (m := 799) (times (single 3 (by decide)) (single 199 (trial 199 (by decide) (by decide) (by decide))) (by decide)) b799
private theorem b595 : Bounded 595 :=
  back (m := 863) (times (single 5 (by decide)) (times (single 7 (by decide)) (single 17 (by decide)) (by decide)) (by decide)) b863
private theorem b593 : Bounded 593 :=
  terminal 593 (trial 593 (by decide) (by decide) (by decide))
private theorem b591 : Bounded 591 :=
  back (m := 791) (times (single 3 (by decide)) (single 197 (trial 197 (by decide) (by decide) (by decide))) (by decide)) b791
private theorem b589 : Bounded 589 :=
  back (m := 639) (times (single 19 (by decide)) (single 31 (by decide)) (by decide)) b639
private theorem b587 : Bounded 587 :=
  terminal 587 (trial 587 (by decide) (by decide) (by decide))
private theorem b585 : Bounded 585 :=
  back (m := 1091) (times (power 3 2 (by decide)) (times (single 5 (by decide)) (single 13 (by decide)) (by decide)) (by decide)) b1091
private theorem b583 : Bounded 583 :=
  back (m := 647) (times (single 11 (by decide)) (single 53 (by decide)) (by decide)) b647
private theorem b581 : Bounded 581 :=
  back (m := 671) (times (single 7 (by decide)) (single 83 (trial 83 (by decide) (by decide) (by decide))) (by decide)) b671
private theorem b579 : Bounded 579 :=
  back (m := 775) (times (single 3 (by decide)) (single 193 (trial 193 (by decide) (by decide) (by decide))) (by decide)) b775
private theorem b577 : Bounded 577 :=
  terminal 577 (trial 577 (by decide) (by decide) (by decide))
private theorem b575 : Bounded 575 :=
  back (m := 743) (times (power 5 2 (by decide)) (single 23 (by decide)) (by decide)) b743
private theorem b573 : Bounded 573 :=
  back (m := 767) (times (single 3 (by decide)) (single 191 (trial 191 (by decide) (by decide) (by decide))) (by decide)) b767
private theorem b571 : Bounded 571 :=
  terminal 571 (trial 571 (by decide) (by decide) (by decide))
private theorem b569 : Bounded 569 :=
  terminal 569 (trial 569 (by decide) (by decide) (by decide))
private theorem b567 : Bounded 567 :=
  back (m := 967) (times (power 3 4 (by decide)) (single 7 (by decide)) (by decide)) b967
private theorem b565 : Bounded 565 :=
  back (m := 683) (times (single 5 (by decide)) (single 113 (trial 113 (by decide) (by decide) (by decide))) (by decide)) b683
private theorem b563 : Bounded 563 :=
  terminal 563 (trial 563 (by decide) (by decide) (by decide))
private theorem b561 : Bounded 561 :=
  back (m := 863) (times (single 3 (by decide)) (times (single 11 (by decide)) (single 17 (by decide)) (by decide)) (by decide)) b863
private theorem b559 : Bounded 559 :=
  back (m := 615) (times (single 13 (by decide)) (single 43 (by decide)) (by decide)) b615
private theorem b557 : Bounded 557 :=
  terminal 557 (trial 557 (by decide) (by decide) (by decide))
private theorem b555 : Bounded 555 :=
  back (m := 911) (times (single 3 (by decide)) (times (single 5 (by decide)) (single 37 (by decide)) (by decide)) (by decide)) b911
private theorem b553 : Bounded 553 :=
  back (m := 639) (times (single 7 (by decide)) (single 79 (trial 79 (by decide) (by decide) (by decide))) (by decide)) b639
private theorem b551 : Bounded 551 :=
  back (m := 599) (times (single 19 (by decide)) (single 29 (by decide)) (by decide)) b599
private theorem b549 : Bounded 549 :=
  back (m := 805) (times (power 3 2 (by decide)) (single 61 (trial 61 (by decide) (by decide) (by decide))) (by decide)) b805
private theorem b547 : Bounded 547 :=
  terminal 547 (trial 547 (by decide) (by decide) (by decide))
private theorem b545 : Bounded 545 :=
  back (m := 659) (times (single 5 (by decide)) (single 109 (trial 109 (by decide) (by decide) (by decide))) (by decide)) b659
private theorem b543 : Bounded 543 :=
  back (m := 727) (times (single 3 (by decide)) (single 181 (trial 181 (by decide) (by decide) (by decide))) (by decide)) b727
private theorem b541 : Bounded 541 :=
  terminal 541 (trial 541 (by decide) (by decide) (by decide))
private theorem b539 : Bounded 539 :=
  back (m := 683) (times (power 7 2 (by decide)) (single 11 (by decide)) (by decide)) b683
private theorem b537 : Bounded 537 :=
  back (m := 719) (times (single 3 (by decide)) (single 179 (trial 179 (by decide) (by decide) (by decide))) (by decide)) b719
private theorem b535 : Bounded 535 :=
  back (m := 647) (times (single 5 (by decide)) (single 107 (trial 107 (by decide) (by decide) (by decide))) (by decide)) b647
private theorem b533 : Bounded 533 :=
  back (m := 587) (times (single 13 (by decide)) (single 41 (by decide)) (by decide)) b587
private theorem b531 : Bounded 531 :=
  back (m := 779) (times (power 3 2 (by decide)) (single 59 (trial 59 (by decide) (by decide) (by decide))) (by decide)) b779
private theorem b527 : Bounded 527 :=
  back (m := 575) (times (single 17 (by decide)) (single 31 (by decide)) (by decide)) b575
private theorem b525 : Bounded 525 :=
  back (m := 991) (times (single 3 (by decide)) (times (power 5 2 (by decide)) (single 7 (by decide)) (by decide)) (by decide)) b991
private theorem b523 : Bounded 523 :=
  terminal 523 (trial 523 (by decide) (by decide) (by decide))
private theorem b521 : Bounded 521 :=
  terminal 521 (trial 521 (by decide) (by decide) (by decide))
private theorem b519 : Bounded 519 :=
  back (m := 695) (times (single 3 (by decide)) (single 173 (trial 173 (by decide) (by decide) (by decide))) (by decide)) b695
private theorem b517 : Bounded 517 :=
  back (m := 575) (times (single 11 (by decide)) (single 47 (by decide)) (by decide)) b575
private theorem b515 : Bounded 515 :=
  back (m := 623) (times (single 5 (by decide)) (single 103 (trial 103 (by decide) (by decide) (by decide))) (by decide)) b623
private theorem b513 : Bounded 513 :=
  back (m := 799) (times (power 3 3 (by decide)) (single 19 (by decide)) (by decide)) b799

private theorem tail793 : Tail 793 :=
  add b793 (add b795 (add b797 (add b799 (add b801
    (add b803 (add b805 (add b807 (add b809 (add b811 finish)))))))))
private theorem tail773 : Tail 773 :=
  add b773 (add b775 (add b777 (add b779 (add b781
    (add b783 (add b785 (add b787 (add b789 (add b791 tail793)))))))))
private theorem tail753 : Tail 753 :=
  add b753 (add b755 (add b757 (add b759 (add b761
    (add b763 (add b765 (add b767 (add b769 (add b771 tail773)))))))))
private theorem tail733 : Tail 733 :=
  add b733 (add b735 (add b737 (add b739 (add b741
    (add b743 (add b745 (add b747 (add b749 (add b751 tail753)))))))))
private theorem tail713 : Tail 713 :=
  add b713 (add b715 (add b717 (add b719 (add b721
    (add b723 (add b725 (add b727 (skip 27 (add b731 tail733)))))))))
private theorem tail693 : Tail 693 :=
  add b693 (add b695 (add b697 (add b699 (add b701
    (add b703 (add b705 (add b707 (add b709 (add b711 tail713)))))))))
private theorem tail673 : Tail 673 :=
  add b673 (add b675 (add b677 (add b679 (add b681
    (add b683 (add b685 (add b687 (add b689 (add b691 tail693)))))))))
private theorem tail653 : Tail 653 :=
  add b653 (add b655 (add b657 (add b659 (add b661
    (add b663 (add b665 (add b667 (add b669 (add b671 tail673)))))))))
private theorem tail633 : Tail 633 :=
  add b633 (add b635 (add b637 (add b639 (add b641
    (add b643 (add b645 (add b647 (add b649 (add b651 tail653)))))))))
private theorem tail613 : Tail 613 :=
  add b613 (add b615 (add b617 (add b619 (add b621
    (add b623 (skip 25 (add b627 (add b629 (add b631 tail633)))))))))
private theorem tail593 : Tail 593 :=
  add b593 (add b595 (add b597 (add b599 (add b601
    (add b603 (add b605 (add b607 (add b609 (add b611 tail613)))))))))
private theorem tail573 : Tail 573 :=
  add b573 (add b575 (add b577 (add b579 (add b581
    (add b583 (add b585 (add b587 (add b589 (add b591 tail593)))))))))
private theorem tail553 : Tail 553 :=
  add b553 (add b555 (add b557 (add b559 (add b561
    (add b563 (add b565 (add b567 (add b569 (add b571 tail573)))))))))
private theorem tail533 : Tail 533 :=
  add b533 (add b535 (add b537 (add b539 (add b541
    (add b543 (add b545 (add b547 (add b549 (add b551 tail553)))))))))
private theorem tail513 : Tail 513 :=
  add b513 (add b515 (add b517 (add b519 (add b521
    (add b523 (add b525 (add b527 (skip 23 (add b531 tail533)))))))))

end SigmaOddWindow

theorem OMA.solution : OMA.R_Erdos409_erdos_409_variants_sigma_termination_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro n lo hi ho ns
  obtain ⟨k,rfl⟩ := ho
  have a : 2*k+1 = 513+2*(k-256) := by omega
  rw [a] at hi ns ⊢
  exact SigmaOddWindow.tail513 _ hi ns
