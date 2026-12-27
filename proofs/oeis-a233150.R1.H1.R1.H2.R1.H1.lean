import OMAReductions.R_oeis_a233150_R1_H1_R1_H2_R1
import Mathlib
namespace CertA

def sp (n : ℕ) : Bool := if n ≤ 45 then decide n.Prime else decide (n.gcd (Nat.factorial 45) = 1)
def cc : ℕ → ℕ
| 0 => 0
| n+1 => cc n + (if sp n then 1 else 0)

theorem fac (n k : ℕ) (h : k < n) (hn : n < (k+1)^2) (hk : 1 ≤ k) : Nat.Prime n ↔ n.gcd (Nat.factorial k) = 1 := by
 change _ ↔ Nat.Coprime _ _
 constructor
 · intro hp
   apply hp.coprime_iff_not_dvd.mpr
   exact fun d => (Nat.not_le_of_lt h) ((hp.dvd_factorial).mp d)
 · intro hc
   refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
   intro m hm hs hd
   have hl : n.sqrt < k+1 := Nat.sqrt_lt.mpr (by simpa only [pow_two] using hn)
   have he := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega) (show m ≤ k by omega))
   rw [hc.gcd_eq_one, Nat.dvd_one] at he
   omega

theorem small (n : ℕ) (hn : n < 2116) : Nat.Prime n ↔ sp n = true := by
 unfold sp
 split
 · simp
 next h =>
  simp only [decide_eq_true_eq]
  exact fac n 45 (by omega) hn (by decide)

theorem count_eq (n : ℕ) : n < 2116 → Nat.count Nat.Prime n = cc n := by
 induction n with
 | zero => simp [cc]
 | succ n ih =>
   intro h
   rw [Nat.count_succ, ih (by omega), cc]
   simp only [small n (by omega)]

def mp (n a e : ℕ) : ℕ → ℕ
| 0 => 1
| k+1 => ((mp n a (e/2) k)^2 * a^(e%2)) % n

theorem mp_eq (n a e k : ℕ) : e < 2 ^ k → (mp n a e k : ZMod n) = (a : ZMod n) ^ e := by
 induction k generalizing e with
 | zero =>
   intro h
   have he : e = 0 := by omega
   simp [mp,he]
 | succ k ih =>
   intro h
   rw [pow_succ] at h
   rw [mp, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, ih (e/2) (by omega), Nat.cast_pow, ← pow_mul, ← pow_add]
   congr 1
   omega

abbrev Row := ℕ × ℕ × List ℕ

def known (l : List Row) (q : ℕ) : Bool :=
 if q < 2116 then sp q else if q < 100000 then decide (q.gcd (Nat.factorial 317) = 1) else l.any fun r => decide (r.1 = q)

theorem known_ok {l : List Row} (hl : ∀ r ∈ l, Nat.Prime r.1) {q : ℕ} (h : known l q = true) : q.Prime := by
 unfold known at h
 split at h
 · exact (small q (by omega)).mpr h
 split at h
 · exact (fac q 317 (by omega) (by norm_num; omega) (by decide)).mpr (of_decide_eq_true h)
 simp only [List.any_eq_true, decide_eq_true_eq] at h
 obtain ⟨r, hr, rfl⟩ := h
 exact hl r hr

def good (l : List Row) (n a : ℕ) (f : List ℕ) : Bool :=
 decide (1 < n) && decide (n < 2^120) && decide (f.prod = n-1) && decide (mp n a (n-1) 120 = 1) &&
 f.all fun q => known l q && decide (mp n a ((n-1)/q) 120 % n ≠ 1)

theorem good_ok {l : List Row} (hl : ∀ r ∈ l, Nat.Prime r.1) {n a : ℕ} {f : List ℕ} (h : good l n a f = true) : n.Prime := by
 simp only [good, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
 obtain ⟨⟨⟨⟨hn,hb⟩,hf⟩,ha⟩,hall⟩ := h
 apply lucas_primality n (a : ZMod n)
 · rw [← mp_eq n a (n-1) 120 (by omega), ha, Nat.cast_one]
 intro q hq hd
 rw [← hf] at hd
 have hm : q ∈ f := by
   clear hf ha
   induction f with
   | nil => simp [hq.ne_one] at hd
   | cons b bs ih =>
     rw [List.prod_cons, hq.dvd_mul] at hd
     rcases hd with d|d
     · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq (known_ok hl (hall b (by simp)).1)).mp d))
     · exact List.mem_cons.mpr (.inr (ih (fun x hx => hall x (by simp [hx])) d))
 have ht := (hall q hm).2
 rw [← mp_eq n a ((n-1)/q) 120 (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
 intro he
 haveI : NeZero n := ⟨by omega⟩
 apply ht
 simpa only [ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hn] using congrArg ZMod.val he

def valid : List Row → Bool
| [] => true
| (n,a,f)::l => good l n a f && valid l

theorem valid_ok (l : List Row) (h : valid l = true) : ∀ r ∈ l, Nat.Prime r.1 := by
 induction l with
 | nil => simp
 | cons r l ih =>
   obtain ⟨n,a,f⟩ := r
   rw [valid, Bool.and_eq_true] at h
   intro r hr
   rcases List.mem_cons.mp hr with rfl|hr
   · exact good_ok (ih h.2) h.1
   · exact ih h.2 r hr

def db : List Row := [
(158456325028528675187087901961,21,[2, 2, 2, 3, 5, 1320469375237738959892399183]),
(1320469375237738959892399183,3,[2, 3, 3, 13, 5643031518109995555095723]),
(5643031518109995555095723,2,[2, 31, 53, 103, 149, 1733, 1487641, 43403497]),
(43403497,15,[2, 2, 2, 3, 1808479]),
(1808479,7,[2, 3, 3, 7, 31, 463]),
(1487641,17,[2, 2, 2, 3, 5, 7, 7, 11, 23]),
(8589936301,2,[2, 2, 3, 5, 5, 11, 29, 89759]),
(2098651,2,[2, 3, 5, 5, 17, 823]),
(132499,2,[2, 3, 3, 17, 433]),
(263267,2,[2, 139, 947]),
(263213,2,[2, 2, 23, 2861]),
(618970019642690137449562621,6,[2, 2, 3, 3, 5, 17, 827, 1109, 817211, 269883869399]),
(269883869399,7,[2, 11, 13, 761, 1240013]),
(1240013,2,[2, 2, 151, 2053]),
(817211,2,[2, 5, 71, 1151]),
(8589935353,5,[2, 2, 2, 3, 11311, 31643]),
(2199023256229,2,[2, 2, 3, 137, 32611, 41017]),
(67109633,3,[2, 2, 2, 2, 2, 2, 2, 2, 262147]),
(262147,2,[2, 3, 43691]),
(16777973,2,[2, 2, 4194493]),
(4194493,2,[2, 2, 3, 431, 811]),
(332306998946228968225951765070086307,2,[2, 11, 113, 307, 353, 1233460604681652261016146001]),
(1233460604681652261016146001,14,[2, 2, 2, 2, 3, 5, 5, 5, 11, 139, 673, 199779758203160923]),
(199779758203160923,3,[2, 3, 19, 751, 2333494033723]),
(2333494033723,3,[2, 3, 3, 167, 179, 4336753]),
(4336753,10,[2, 2, 2, 2, 3, 7, 12907]),
(262901,2,[2, 2, 5, 5, 11, 239]),
(151115727451828646838619,2,[2, 3, 3, 3, 7, 3769, 106069794839710649]),
(106069794839710649,3,[2, 2, 2, 1103, 2741, 4385480597]),
(4385480597,5,[2, 2, 7, 7, 31, 823, 877]),
(2097769,31,[2, 2, 2, 3, 87407]),
(1048799,11,[2, 17, 109, 283]),
(2097349,2,[2, 2, 3, 11, 15889])]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem db_ok : valid db = true := by decide +kernel

def picks : List ℕ := [11, 17, 0, 23, 41, 0, 59, 59, 0, 79, 61, 0, 83, 79, 0, 149, 149, 0, 179, 191, 0, 191, 227, 0, 233, 229, 0, 269, 233, 0, 197, 223, 0, 349, 347, 0, 373, 397, 0, 431, 431, 0, 461, 463, 0, 467, 463, 0, 509, 541, 0, 541, 599, 0, 617, 599, 0, 619, 653, 0, 601, 677, 0, 673, 617, 0, 769, 757, 0, 797, 347, 0, 761, 757, 0, 163, 757, 0, 769, 677, 0, 761, 977, 0, 1031, 1031, 0, 1033, 1033, 0, 509, 1033, 0, 1103, 1123, 0, 1069, 1213, 0, 1229, 1123, 0, 1289, 1289, 0, 1319, 1319, 0, 1319, 1367, 0, 1429, 1427, 0, 1423, 1423, 0, 1423, 1427, 0, 1549, 1499, 0, 1523, 1607, 0, 1613, 1499, 0, 1637, 1697, 0, 1613, 1709, 0, 1709, 1787, 0, 1783, 1823, 0, 1861, 1831, 0, 1831, 1901, 0, 1709, 1979, 0, 1289]

def checkPair (n p : ℕ) : Bool :=
 decide (7 ∣ 2^(n-3)+5) || (decide (p < 2116) && sp p && decide (7 ≤ p) && decide (cc p < n-1) && known db (2^(n-1-cc p)+p))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem checked : ((List.range 151).all fun i => checkPair (6+2*i) (picks[i]?.getD 0)) = true := by decide +kernel
end CertA
open CertA

theorem OMA.solution : OMA.R_oeis_a233150_R1_H1_R1_H2_R1.H1 := by
 intro n lo hi ev hd _ _
 obtain ⟨m,hm⟩ := ev
 have h := List.all_eq_true.mp checked (m-3) (List.mem_range.mpr (by omega))
 rw [show 6+2*(m-3) = n by omega] at h
 simp only [checkPair, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
 obtain ⟨⟨⟨⟨hp,hs⟩,hl⟩,hc⟩,hq⟩ := h.resolve_left hd
 refine ⟨_, (small _ hp).mpr hs, hl, ?_⟩
 rw [count_eq _ hp]
 exact ⟨hc, known_ok (valid_ok db db_ok) hq⟩
