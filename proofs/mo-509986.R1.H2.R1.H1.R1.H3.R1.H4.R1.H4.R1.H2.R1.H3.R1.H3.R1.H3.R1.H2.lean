import OMAReductions.R_mo_509986_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/R_mo_509986_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1.lean

/-
Kernel exclusion: no prime `134217728 < q <= 201326592` with `q % 8` in `{1, 7}` has
`q ^ 2 ∣ 2 ^ (q - 1) - 1`.

Using a mod-120 wheel (`q % 8` in `{1, 7}` and `3, 5` not dividing `q`, leaving 16 residues per 120),
each candidate `q = 120 * (1118481 + j) + r` (`j < 560128`) is either filtered by
`Nat.gcd q P ≠ 1` where `P` is the product of all primes in `[7, 4093]` (impossible for a prime
`q > 4096`), or the kernel evaluates `2 ^ (q - 1) % q ^ 2` via 2-level base-256 GMP-accelerated
`Nat.pow` and finds a value different from `1`.
-/

namespace OMA.P_mo_509986_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2

def P : ℕ := 40130486476435731567595329286284482423699894778518728333623831231083104090535284966456039123173800236773654675113809035183742500460431832442832791604129651625228904426233432067513125343470282634541334240265806698481533834357104057374796490589160343935775339003042243188563960907227717045386821317957123360766054541505048773584726163644249510971659136379947888184365660403798001646179625290995955198552760756291004563183974231156075145900359981770677887067908258928644377042831915038779636882679780190423865879524973663641638643884695391159772743708434505519827771779511610014705083476361090805116834937472520703567845847842092339827210069714486590388893296589145475386101003570634437940403698535429622203785559443138414394134851061618601554054960244765774012077245844107316547410494136161554083437505160700874931834222084182758512727542411942315638671502268748524145229217776813448787930213054453740753695438181392663316498654335916404116641786657782994914304826288006699756073080136194521785343083426839286810852827082190061264780692048417856407774162660465631450562307087532826088810126172537049593813825253430624423091874817932558416985356881352870419392003797423205844689421918177065062297592222404776663850936013905527430084227043076272299563169097972395872578657357996058674865443780697663862382598639116761971504849055645249860909109455758600950005512394954753494239041892071611903263947669631857702459232014902554472876891273658670111643401014103014538236572688671176885276611098408506760500974947866021366080415579779026771947579415501367959820632443735557676915557488561883475144475874065510236701304185849774485732774858287183080300846716665731149540739524002366271075073839985600803969149918546269481592050312703620771892961808868764693

lemma P_dvd_fact : Nat.factorial 4096 % P = 0 := by decide +kernel

def powQ (q : ℕ) : ℕ :=
  Nat.pow (Nat.pow (Nat.pow 2 ((q - 1) / 65536) % (q * q)) 256 % (q * q) * Nat.pow 2 ((q - 1) / 256 % 256) % (q * q)) 256 % (q * q) * Nat.pow 2 ((q - 1) % 256) % (q * q)

def checkQ (q : ℕ) : Bool :=
  cond (Nat.beq (Nat.gcd q P) 1) (Bool.not (Nat.beq (powQ q) 1)) true

def checkBlock (j : ℕ) : Bool :=
  and (and (and (and (checkQ (120 * (1118481 + j) + 1)) (checkQ (120 * (1118481 + j) + 7))) (and (checkQ (120 * (1118481 + j) + 17)) (checkQ (120 * (1118481 + j) + 23)))) (and (and (checkQ (120 * (1118481 + j) + 31)) (checkQ (120 * (1118481 + j) + 41))) (and (checkQ (120 * (1118481 + j) + 47)) (checkQ (120 * (1118481 + j) + 49))))) (and (and (and (checkQ (120 * (1118481 + j) + 71)) (checkQ (120 * (1118481 + j) + 73))) (and (checkQ (120 * (1118481 + j) + 79)) (checkQ (120 * (1118481 + j) + 89)))) (and (and (checkQ (120 * (1118481 + j) + 97)) (checkQ (120 * (1118481 + j) + 103))) (and (checkQ (120 * (1118481 + j) + 113)) (checkQ (120 * (1118481 + j) + 119)))))

def tree (d : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun s => checkBlock s)
    (fun d ih s => and (ih s) (ih (s + Nat.pow 2 d))) d

lemma tree_zero (s : ℕ) : tree 0 s = checkBlock s := rfl

lemma tree_succ (d s : ℕ) : tree (d + 1) s = and (tree d s) (tree d (s + 2 ^ d)) := rfl

lemma tree_sound :
    ∀ (d start : ℕ), tree d start = true → ∀ i < 2 ^ d, checkBlock (start + i) = true
  | 0, start, h, i, hi => by
    have hi0 : i = 0 := by
      have : 2 ^ 0 = 1 := rfl
      omega
    subst hi0
    rw [tree_zero] at h
    simpa using h
  | d + 1, start, h, i, hi => by
    rw [tree_succ] at h
    have hL : tree d start = true := (Bool.and_eq_true_iff.mp h).1
    have hR : tree d (start + 2 ^ d) = true := (Bool.and_eq_true_iff.mp h).2
    by_cases hlt : i < 2 ^ d
    · exact tree_sound d start hL i hlt
    · have hi' : i - 2 ^ d < 2 ^ d := by
        rw [pow_succ] at hi
        omega
      have hR' := tree_sound d (start + 2 ^ d) hR (i - 2 ^ d) hi'
      have heq : start + 2 ^ d + (i - 2 ^ d) = start + i := by omega
      rwa [heq] at hR'

private lemma grp0 : ∀ (r : ℕ), r < 24 → 24 * 0 + r < 547 →
    tree 10 (1024 * (24 * 0 + r)) = true
  | 0, _, _ => by decide +kernel
  | 1, _, _ => by decide +kernel
  | 2, _, _ => by decide +kernel
  | 3, _, _ => by decide +kernel
  | 4, _, _ => by decide +kernel
  | 5, _, _ => by decide +kernel
  | 6, _, _ => by decide +kernel
  | 7, _, _ => by decide +kernel
  | 8, _, _ => by decide +kernel
  | 9, _, _ => by decide +kernel
  | 10, _, _ => by decide +kernel
  | 11, _, _ => by decide +kernel
  | 12, _, _ => by decide +kernel
  | 13, _, _ => by decide +kernel
  | 14, _, _ => by decide +kernel
  | 15, _, _ => by decide +kernel
  | 16, _, _ => by decide +kernel
  | 17, _, _ => by decide +kernel
  | 18, _, _ => by decide +kernel
  | 19, _, _ => by decide +kernel
  | 20, _, _ => by decide +kernel
  | 21, _, _ => by decide +kernel
  | 22, _, _ => by decide +kernel
  | 23, _, _ => by decide +kernel
  | _ + 24, hr, _ => by omega

private lemma grp1 : ∀ (r : ℕ), r < 24 → 24 * 1 + r < 547 →
    tree 10 (1024 * (24 * 1 + r)) = true
  | 0, _, _ => by decide +kernel
  | 1, _, _ => by decide +kernel
  | 2, _, _ => by decide +kernel
  | 3, _, _ => by decide +kernel
  | 4, _, _ => by decide +kernel
  | 5, _, _ => by decide +kernel
  | 6, _, _ => by decide +kernel
  | 7, _, _ => by decide +kernel
  | 8, _, _ => by decide +kernel
  | 9, _, _ => by decide +kernel
  | 10, _, _ => by decide +kernel
  | 11, _, _ => by decide +kernel
  | 12, _, _ => by decide +kernel
  | 13, _, _ => by decide +kernel
  | 14, _, _ => by decide +kernel
  | 15, _, _ => by decide +kernel
  | 16, _, _ => by decide +kernel
  | 17, _, _ => by decide +kernel
  | 18, _, _ => by decide +kernel
  | 19, _, _ => by decide +kernel
  | 20, _, _ => by decide +kernel
  | 21, _, _ => by decide +kernel
  | 22, _, _ => by decide +kernel
  | 23, _, _ => by decide +kernel
  | _ + 24, hr, _ => by omega

private lemma grp2 : ∀ (r : ℕ), r < 24 → 24 * 2 + r < 547 →
    tree 10 (1024 * (24 * 2 + r)) = true
  | 0, _, _ => by decide +kernel
  | 1, _, _ => by decide +kernel
  | 2, _, _ => by decide +kernel
  | 3, _, _ => by decide +kernel
  | 4, _, _ => by decide +kernel
  | 5, _, _ => by decide +kernel
  | 6, _, _ => by decide +kernel
  | 7, _, _ => by decide +kernel
  | 8, _, _ => by decide +kernel
  | 9, _, _ => by decide +kernel
  | 10, _, _ => by decide +kernel
  | 11, _, _ => by decide +kernel
  | 12, _, _ => by decide +kernel
  | 13, _, _ => by decide +kernel
  | 14, _, _ => by decide +kernel
  | 15, _, _ => by decide +kernel
  | 16, _, _ => by decide +kernel
  | 17, _, _ => by decide +kernel
  | 18, _, _ => by decide +kernel
  | 19, _, _ => by decide +kernel
  | 20, _, _ => by decide +kernel
  | 21, _, _ => by decide +kernel
  | 22, _, _ => by decide +kernel
  | 23, _, _ => by decide +kernel
  | _ + 24, hr, _ => by omega

private lemma grp3 : ∀ (r : ℕ), r < 24 → 24 * 3 + r < 547 →
    tree 10 (1024 * (24 * 3 + r)) = true
  | 0, _, _ => by decide +kernel
  | 1, _, _ => by decide +kernel
  | 2, _, _ => by decide +kernel
  | 3, _, _ => by decide +kernel
  | 4, _, _ => by decide +kernel
  | 5, _, _ => by decide +kernel
  | 6, _, _ => by decide +kernel
  | 7, _, _ => by decide +kernel
  | 8, _, _ => by decide +kernel
  | 9, _, _ => by decide +kernel
  | 10, _, _ => by decide +kernel
  | 11, _, _ => by decide +kernel
  | 12, _, _ => by decide +kernel
  | 13, _, _ => by decide +kernel
  | 14, _, _ => by decide +kernel
  | 15, _, _ => by decide +kernel
  | 16, _, _ => by decide +kernel
  | 17, _, _ => by decide +kernel
  | 18, _, _ => by decide +kernel
  | 19, _, _ => by decide +kernel
  | 20, _, _ => by decide +kernel
  | 21, _, _ => by decide +kernel
  | 22, _, _ => by decide +kernel
  | 23, _, _ => by decide +kernel
  | _ + 24, hr, _ => by omega

private lemma grp4 : ∀ (r : ℕ), r < 24 → 24 * 4 + r < 547 →
    tree 10 (1024 * (24 * 4 + r)) = true
  | 0, _, _ => by decide +kernel
  | 1, _, _ => by decide +kernel
  | 2, _, _ => by decide +kernel
  | 3, _, _ => by decide +kernel
  | 4, _, _ => by decide +kernel
  | 5, _, _ => by decide +kernel
  | 6, _, _ => by decide +kernel
  | 7, _, _ => by decide +kernel
  | 8, _, _ => by decide +kernel
  | 9, _, _ => by decide +kernel
  | 10, _, _ => by decide +kernel
  | 11, _, _ => by decide +kernel
  | 12, _, _ => by decide +kernel
  | 13, _, _ => by decide +kernel
  | 14, _, _ => by decide +kernel
  | 15, _, _ => by decide +kernel
  | 16, _, _ => by decide +kernel
  | 17, _, _ => by decide +kernel
  | 18, _, _ => by decide +kernel
  | 19, _, _ => by decide +kernel
  | 20, _, _ => by decide +kernel
  | 21, _, _ => by decide +kernel
  | 22, _, _ => by decide +kernel
  | 23, _, _ => by decide +kernel
  | _ + 24, hr, _ => by omega

private lemma grp5 : ∀ (r : ℕ), r < 24 → 24 * 5 + r < 547 →
    tree 10 (1024 * (24 * 5 + r)) = true
  | 0, _, _ => by decide +kernel
  | 1, _, _ => by decide +kernel
  | 2, _, _ => by decide +kernel
  | 3, _, _ => by decide +kernel
  | 4, _, _ => by decide +kernel
  | 5, _, _ => by decide +kernel
  | 6, _, _ => by decide +kernel
  | 7, _, _ => by decide +kernel
  | 8, _, _ => by decide +kernel
  | 9, _, _ => by decide +kernel
  | 10, _, _ => by decide +kernel
  | 11, _, _ => by decide +kernel
  | 12, _, _ => by decide +kernel
  | 13, _, _ => by decide +kernel
  | 14, _, _ => by decide +kernel
  | 15, _, _ => by decide +kernel
  | 16, _, _ => by decide +kernel
  | 17, _, _ => by decide +kernel
  | 18, _, _ => by decide +kernel
  | 19, _, _ => by decide +kernel
  | 20, _, _ => by decide +kernel
  | 21, _, _ => by decide +kernel
  | 22, _, _ => by decide +kernel
  | 23, _, _ => by decide +kernel
  | _ + 24, hr, _ => by omega

private lemma grp6 : ∀ (r : ℕ), r < 24 → 24 * 6 + r < 547 →
    tree 10 (1024 * (24 * 6 + r)) = true
  | 0, _, _ => by decide +kernel
  | 1, _, _ => by decide +kernel
  | 2, _, _ => by decide +kernel
  | 3, _, _ => by decide +kernel
  | 4, _, _ => by decide +kernel
  | 5, _, _ => by decide +kernel
  | 6, _, _ => by decide +kernel
  | 7, _, _ => by decide +kernel
  | 8, _, _ => by decide +kernel
  | 9, _, _ => by decide +kernel
  | 10, _, _ => by decide +kernel
  | 11, _, _ => by decide +kernel
  | 12, _, _ => by decide +kernel
  | 13, _, _ => by decide +kernel
  | 14, _, _ => by decide +kernel
  | 15, _, _ => by decide +kernel
  | 16, _, _ => by decide +kernel
  | 17, _, _ => by decide +kernel
  | 18, _, _ => by decide +kernel
  | 19, _, _ => by decide +kernel
  | 20, _, _ => by decide +kernel
  | 21, _, _ => by decide +kernel
  | 22, _, _ => by decide +kernel
  | 23, _, _ => by decide +kernel
  | _ + 24, hr, _ => by omega

private lemma grp7 : ∀ (r : ℕ), r < 24 → 24 * 7 + r < 547 →
    tree 10 (1024 * (24 * 7 + r)) = true
  | 0, _, _ => by decide +kernel
  | 1, _, _ => by decide +kernel
  | 2, _, _ => by decide +kernel
  | 3, _, _ => by decide +kernel
  | 4, _, _ => by decide +kernel
  | 5, _, _ => by decide +kernel
  | 6, _, _ => by decide +kernel
  | 7, _, _ => by decide +kernel
  | 8, _, _ => by decide +kernel
  | 9, _, _ => by decide +kernel
  | 10, _, _ => by decide +kernel
  | 11, _, _ => by decide +kernel
  | 12, _, _ => by decide +kernel
  | 13, _, _ => by decide +kernel
  | 14, _, _ => by decide +kernel
  | 15, _, _ => by decide +kernel
  | 16, _, _ => by decide +kernel
  | 17, _, _ => by decide +kernel
  | 18, _, _ => by decide +kernel
  | 19, _, _ => by decide +kernel
  | 20, _, _ => by decide +kernel
  | 21, _, _ => by decide +kernel
  | 22, _, _ => by decide +kernel
  | 23, _, _ => by decide +kernel
  | _ + 24, hr, _ => by omega

private lemma grp8 : ∀ (r : ℕ), r < 24 → 24 * 8 + r < 547 →
    tree 10 (1024 * (24 * 8 + r)) = true
  | 0, _, _ => by decide +kernel
  | 1, _, _ => by decide +kernel
  | 2, _, _ => by decide +kernel
  | 3, _, _ => by decide +kernel
  | 4, _, _ => by decide +kernel
  | 5, _, _ => by decide +kernel
  | 6, _, _ => by decide +kernel
  | 7, _, _ => by decide +kernel
  | 8, _, _ => by decide +kernel
  | 9, _, _ => by decide +kernel
  | 10, _, _ => by decide +kernel
  | 11, _, _ => by decide +kernel
  | 12, _, _ => by decide +kernel
  | 13, _, _ => by decide +kernel
  | 14, _, _ => by decide +kernel
  | 15, _, _ => by decide +kernel
  | 16, _, _ => by decide +kernel
  | 17, _, _ => by decide +kernel
  | 18, _, _ => by decide +kernel
  | 19, _, _ => by decide +kernel
  | 20, _, _ => by decide +kernel
  | 21, _, _ => by decide +kernel
  | 22, _, _ => by decide +kernel
  | 23, _, _ => by decide +kernel
  | _ + 24, hr, _ => by omega

private lemma grp9 : ∀ (r : ℕ), r < 24 → 24 * 9 + r < 547 →
    tree 10 (1024 * (24 * 9 + r)) = true
  | 0, _, _ => by decide +kernel
  | 1, _, _ => by decide +kernel
  | 2, _, _ => by decide +kernel
  | 3, _, _ => by decide +kernel
  | 4, _, _ => by decide +kernel
  | 5, _, _ => by decide +kernel
  | 6, _, _ => by decide +kernel
  | 7, _, _ => by decide +kernel
  | 8, _, _ => by decide +kernel
  | 9, _, _ => by decide +kernel
  | 10, _, _ => by decide +kernel
  | 11, _, _ => by decide +kernel
  | 12, _, _ => by decide +kernel
  | 13, _, _ => by decide +kernel
  | 14, _, _ => by decide +kernel
  | 15, _, _ => by decide +kernel
  | 16, _, _ => by decide +kernel
  | 17, _, _ => by decide +kernel
  | 18, _, _ => by decide +kernel
  | 19, _, _ => by decide +kernel
  | 20, _, _ => by decide +kernel
  | 21, _, _ => by decide +kernel
  | 22, _, _ => by decide +kernel
  | 23, _, _ => by decide +kernel
  | _ + 24, hr, _ => by omega

private lemma grp10 : ∀ (r : ℕ), r < 24 → 24 * 10 + r < 547 →
    tree 10 (1024 * (24 * 10 + r)) = true
  | 0, _, _ => by decide +kernel
  | 1, _, _ => by decide +kernel
  | 2, _, _ => by decide +kernel
  | 3, _, _ => by decide +kernel
  | 4, _, _ => by decide +kernel
  | 5, _, _ => by decide +kernel
  | 6, _, _ => by decide +kernel
  | 7, _, _ => by decide +kernel
  | 8, _, _ => by decide +kernel
  | 9, _, _ => by decide +kernel
  | 10, _, _ => by decide +kernel
  | 11, _, _ => by decide +kernel
  | 12, _, _ => by decide +kernel
  | 13, _, _ => by decide +kernel
  | 14, _, _ => by decide +kernel
  | 15, _, _ => by decide +kernel
  | 16, _, _ => by decide +kernel
  | 17, _, _ => by decide +kernel
  | 18, _, _ => by decide +kernel
  | 19, _, _ => by decide +kernel
  | 20, _, _ => by decide +kernel
  | 21, _, _ => by decide +kernel
  | 22, _, _ => by decide +kernel
  | 23, _, _ => by decide +kernel
  | _ + 24, hr, _ => by omega

private lemma grp11 : ∀ (r : ℕ), r < 24 → 24 * 11 + r < 547 →
    tree 10 (1024 * (24 * 11 + r)) = true
  | 0, _, _ => by decide +kernel
  | 1, _, _ => by decide +kernel
  | 2, _, _ => by decide +kernel
  | 3, _, _ => by decide +kernel
  | 4, _, _ => by decide +kernel
  | 5, _, _ => by decide +kernel
  | 6, _, _ => by decide +kernel
  | 7, _, _ => by decide +kernel
  | 8, _, _ => by decide +kernel
  | 9, _, _ => by decide +kernel
  | 10, _, _ => by decide +kernel
  | 11, _, _ => by decide +kernel
  | 12, _, _ => by decide +kernel
  | 13, _, _ => by decide +kernel
  | 14, _, _ => by decide +kernel
  | 15, _, _ => by decide +kernel
  | 16, _, _ => by decide +kernel
  | 17, _, _ => by decide +kernel
  | 18, _, _ => by decide +kernel
  | 19, _, _ => by decide +kernel
  | 20, _, _ => by decide +kernel
  | 21, _, _ => by decide +kernel
  | 22, _, _ => by decide +kernel
  | 23, _, _ => by decide +kernel
  | _ + 24, hr, _ => by omega

private lemma grp12 : ∀ (r : ℕ), r < 24 → 24 * 12 + r < 547 →
    tree 10 (1024 * (24 * 12 + r)) = true
  | 0, _, _ => by decide +kernel
  | 1, _, _ => by decide +kernel
  | 2, _, _ => by decide +kernel
  | 3, _, _ => by decide +kernel
  | 4, _, _ => by decide +kernel
  | 5, _, _ => by decide +kernel
  | 6, _, _ => by decide +kernel
  | 7, _, _ => by decide +kernel
  | 8, _, _ => by decide +kernel
  | 9, _, _ => by decide +kernel
  | 10, _, _ => by decide +kernel
  | 11, _, _ => by decide +kernel
  | 12, _, _ => by decide +kernel
  | 13, _, _ => by decide +kernel
  | 14, _, _ => by decide +kernel
  | 15, _, _ => by decide +kernel
  | 16, _, _ => by decide +kernel
  | 17, _, _ => by decide +kernel
  | 18, _, _ => by decide +kernel
  | 19, _, _ => by decide +kernel
  | 20, _, _ => by decide +kernel
  | 21, _, _ => by decide +kernel
  | 22, _, _ => by decide +kernel
  | 23, _, _ => by decide +kernel
  | _ + 24, hr, _ => by omega

private lemma grp13 : ∀ (r : ℕ), r < 24 → 24 * 13 + r < 547 →
    tree 10 (1024 * (24 * 13 + r)) = true
  | 0, _, _ => by decide +kernel
  | 1, _, _ => by decide +kernel
  | 2, _, _ => by decide +kernel
  | 3, _, _ => by decide +kernel
  | 4, _, _ => by decide +kernel
  | 5, _, _ => by decide +kernel
  | 6, _, _ => by decide +kernel
  | 7, _, _ => by decide +kernel
  | 8, _, _ => by decide +kernel
  | 9, _, _ => by decide +kernel
  | 10, _, _ => by decide +kernel
  | 11, _, _ => by decide +kernel
  | 12, _, _ => by decide +kernel
  | 13, _, _ => by decide +kernel
  | 14, _, _ => by decide +kernel
  | 15, _, _ => by decide +kernel
  | 16, _, _ => by decide +kernel
  | 17, _, _ => by decide +kernel
  | 18, _, _ => by decide +kernel
  | 19, _, _ => by decide +kernel
  | 20, _, _ => by decide +kernel
  | 21, _, _ => by decide +kernel
  | 22, _, _ => by decide +kernel
  | 23, _, _ => by decide +kernel
  | _ + 24, hr, _ => by omega

private lemma grp14 : ∀ (r : ℕ), r < 24 → 24 * 14 + r < 547 →
    tree 10 (1024 * (24 * 14 + r)) = true
  | 0, _, _ => by decide +kernel
  | 1, _, _ => by decide +kernel
  | 2, _, _ => by decide +kernel
  | 3, _, _ => by decide +kernel
  | 4, _, _ => by decide +kernel
  | 5, _, _ => by decide +kernel
  | 6, _, _ => by decide +kernel
  | 7, _, _ => by decide +kernel
  | 8, _, _ => by decide +kernel
  | 9, _, _ => by decide +kernel
  | 10, _, _ => by decide +kernel
  | 11, _, _ => by decide +kernel
  | 12, _, _ => by decide +kernel
  | 13, _, _ => by decide +kernel
  | 14, _, _ => by decide +kernel
  | 15, _, _ => by decide +kernel
  | 16, _, _ => by decide +kernel
  | 17, _, _ => by decide +kernel
  | 18, _, _ => by decide +kernel
  | 19, _, _ => by decide +kernel
  | 20, _, _ => by decide +kernel
  | 21, _, _ => by decide +kernel
  | 22, _, _ => by decide +kernel
  | 23, _, _ => by decide +kernel
  | _ + 24, hr, _ => by omega

private lemma grp15 : ∀ (r : ℕ), r < 24 → 24 * 15 + r < 547 →
    tree 10 (1024 * (24 * 15 + r)) = true
  | 0, _, _ => by decide +kernel
  | 1, _, _ => by decide +kernel
  | 2, _, _ => by decide +kernel
  | 3, _, _ => by decide +kernel
  | 4, _, _ => by decide +kernel
  | 5, _, _ => by decide +kernel
  | 6, _, _ => by decide +kernel
  | 7, _, _ => by decide +kernel
  | 8, _, _ => by decide +kernel
  | 9, _, _ => by decide +kernel
  | 10, _, _ => by decide +kernel
  | 11, _, _ => by decide +kernel
  | 12, _, _ => by decide +kernel
  | 13, _, _ => by decide +kernel
  | 14, _, _ => by decide +kernel
  | 15, _, _ => by decide +kernel
  | 16, _, _ => by decide +kernel
  | 17, _, _ => by decide +kernel
  | 18, _, _ => by decide +kernel
  | 19, _, _ => by decide +kernel
  | 20, _, _ => by decide +kernel
  | 21, _, _ => by decide +kernel
  | 22, _, _ => by decide +kernel
  | 23, _, _ => by decide +kernel
  | _ + 24, hr, _ => by omega

private lemma grp16 : ∀ (r : ℕ), r < 24 → 24 * 16 + r < 547 →
    tree 10 (1024 * (24 * 16 + r)) = true
  | 0, _, _ => by decide +kernel
  | 1, _, _ => by decide +kernel
  | 2, _, _ => by decide +kernel
  | 3, _, _ => by decide +kernel
  | 4, _, _ => by decide +kernel
  | 5, _, _ => by decide +kernel
  | 6, _, _ => by decide +kernel
  | 7, _, _ => by decide +kernel
  | 8, _, _ => by decide +kernel
  | 9, _, _ => by decide +kernel
  | 10, _, _ => by decide +kernel
  | 11, _, _ => by decide +kernel
  | 12, _, _ => by decide +kernel
  | 13, _, _ => by decide +kernel
  | 14, _, _ => by decide +kernel
  | 15, _, _ => by decide +kernel
  | 16, _, _ => by decide +kernel
  | 17, _, _ => by decide +kernel
  | 18, _, _ => by decide +kernel
  | 19, _, _ => by decide +kernel
  | 20, _, _ => by decide +kernel
  | 21, _, _ => by decide +kernel
  | 22, _, _ => by decide +kernel
  | 23, _, _ => by decide +kernel
  | _ + 24, hr, _ => by omega

private lemma grp17 : ∀ (r : ℕ), r < 24 → 24 * 17 + r < 547 →
    tree 10 (1024 * (24 * 17 + r)) = true
  | 0, _, _ => by decide +kernel
  | 1, _, _ => by decide +kernel
  | 2, _, _ => by decide +kernel
  | 3, _, _ => by decide +kernel
  | 4, _, _ => by decide +kernel
  | 5, _, _ => by decide +kernel
  | 6, _, _ => by decide +kernel
  | 7, _, _ => by decide +kernel
  | 8, _, _ => by decide +kernel
  | 9, _, _ => by decide +kernel
  | 10, _, _ => by decide +kernel
  | 11, _, _ => by decide +kernel
  | 12, _, _ => by decide +kernel
  | 13, _, _ => by decide +kernel
  | 14, _, _ => by decide +kernel
  | 15, _, _ => by decide +kernel
  | 16, _, _ => by decide +kernel
  | 17, _, _ => by decide +kernel
  | 18, _, _ => by decide +kernel
  | 19, _, _ => by decide +kernel
  | 20, _, _ => by decide +kernel
  | 21, _, _ => by decide +kernel
  | 22, _, _ => by decide +kernel
  | 23, _, _ => by decide +kernel
  | _ + 24, hr, _ => by omega

private lemma grp18 : ∀ (r : ℕ), r < 24 → 24 * 18 + r < 547 →
    tree 10 (1024 * (24 * 18 + r)) = true
  | 0, _, _ => by decide +kernel
  | 1, _, _ => by decide +kernel
  | 2, _, _ => by decide +kernel
  | 3, _, _ => by decide +kernel
  | 4, _, _ => by decide +kernel
  | 5, _, _ => by decide +kernel
  | 6, _, _ => by decide +kernel
  | 7, _, _ => by decide +kernel
  | 8, _, _ => by decide +kernel
  | 9, _, _ => by decide +kernel
  | 10, _, _ => by decide +kernel
  | 11, _, _ => by decide +kernel
  | 12, _, _ => by decide +kernel
  | 13, _, _ => by decide +kernel
  | 14, _, _ => by decide +kernel
  | 15, _, _ => by decide +kernel
  | 16, _, _ => by decide +kernel
  | 17, _, _ => by decide +kernel
  | 18, _, _ => by decide +kernel
  | 19, _, _ => by decide +kernel
  | 20, _, _ => by decide +kernel
  | 21, _, _ => by decide +kernel
  | 22, _, _ => by decide +kernel
  | 23, _, _ => by decide +kernel
  | _ + 24, hr, _ => by omega

private lemma grp19 : ∀ (r : ℕ), r < 24 → 24 * 19 + r < 547 →
    tree 10 (1024 * (24 * 19 + r)) = true
  | 0, _, _ => by decide +kernel
  | 1, _, _ => by decide +kernel
  | 2, _, _ => by decide +kernel
  | 3, _, _ => by decide +kernel
  | 4, _, _ => by decide +kernel
  | 5, _, _ => by decide +kernel
  | 6, _, _ => by decide +kernel
  | 7, _, _ => by decide +kernel
  | 8, _, _ => by decide +kernel
  | 9, _, _ => by decide +kernel
  | 10, _, _ => by decide +kernel
  | 11, _, _ => by decide +kernel
  | 12, _, _ => by decide +kernel
  | 13, _, _ => by decide +kernel
  | 14, _, _ => by decide +kernel
  | 15, _, _ => by decide +kernel
  | 16, _, _ => by decide +kernel
  | 17, _, _ => by decide +kernel
  | 18, _, _ => by decide +kernel
  | 19, _, _ => by decide +kernel
  | 20, _, _ => by decide +kernel
  | 21, _, _ => by decide +kernel
  | 22, _, _ => by decide +kernel
  | 23, _, _ => by decide +kernel
  | _ + 24, hr, _ => by omega

private lemma grp20 : ∀ (r : ℕ), r < 24 → 24 * 20 + r < 547 →
    tree 10 (1024 * (24 * 20 + r)) = true
  | 0, _, _ => by decide +kernel
  | 1, _, _ => by decide +kernel
  | 2, _, _ => by decide +kernel
  | 3, _, _ => by decide +kernel
  | 4, _, _ => by decide +kernel
  | 5, _, _ => by decide +kernel
  | 6, _, _ => by decide +kernel
  | 7, _, _ => by decide +kernel
  | 8, _, _ => by decide +kernel
  | 9, _, _ => by decide +kernel
  | 10, _, _ => by decide +kernel
  | 11, _, _ => by decide +kernel
  | 12, _, _ => by decide +kernel
  | 13, _, _ => by decide +kernel
  | 14, _, _ => by decide +kernel
  | 15, _, _ => by decide +kernel
  | 16, _, _ => by decide +kernel
  | 17, _, _ => by decide +kernel
  | 18, _, _ => by decide +kernel
  | 19, _, _ => by decide +kernel
  | 20, _, _ => by decide +kernel
  | 21, _, _ => by decide +kernel
  | 22, _, _ => by decide +kernel
  | 23, _, _ => by decide +kernel
  | _ + 24, hr, _ => by omega

private lemma grp21 : ∀ (r : ℕ), r < 24 → 24 * 21 + r < 547 →
    tree 10 (1024 * (24 * 21 + r)) = true
  | 0, _, _ => by decide +kernel
  | 1, _, _ => by decide +kernel
  | 2, _, _ => by decide +kernel
  | 3, _, _ => by decide +kernel
  | 4, _, _ => by decide +kernel
  | 5, _, _ => by decide +kernel
  | 6, _, _ => by decide +kernel
  | 7, _, _ => by decide +kernel
  | 8, _, _ => by decide +kernel
  | 9, _, _ => by decide +kernel
  | 10, _, _ => by decide +kernel
  | 11, _, _ => by decide +kernel
  | 12, _, _ => by decide +kernel
  | 13, _, _ => by decide +kernel
  | 14, _, _ => by decide +kernel
  | 15, _, _ => by decide +kernel
  | 16, _, _ => by decide +kernel
  | 17, _, _ => by decide +kernel
  | 18, _, _ => by decide +kernel
  | 19, _, _ => by decide +kernel
  | 20, _, _ => by decide +kernel
  | 21, _, _ => by decide +kernel
  | 22, _, _ => by decide +kernel
  | 23, _, _ => by decide +kernel
  | _ + 24, hr, _ => by omega

private lemma grp22 : ∀ (r : ℕ), r < 24 → 24 * 22 + r < 547 →
    tree 10 (1024 * (24 * 22 + r)) = true
  | 0, _, _ => by decide +kernel
  | 1, _, _ => by decide +kernel
  | 2, _, _ => by decide +kernel
  | 3, _, _ => by decide +kernel
  | 4, _, _ => by decide +kernel
  | 5, _, _ => by decide +kernel
  | 6, _, _ => by decide +kernel
  | 7, _, _ => by decide +kernel
  | 8, _, _ => by decide +kernel
  | 9, _, _ => by decide +kernel
  | 10, _, _ => by decide +kernel
  | 11, _, _ => by decide +kernel
  | 12, _, _ => by decide +kernel
  | 13, _, _ => by decide +kernel
  | 14, _, _ => by decide +kernel
  | 15, _, _ => by decide +kernel
  | 16, _, _ => by decide +kernel
  | 17, _, _ => by decide +kernel
  | 18, _, _ => by decide +kernel
  | 19, _, hlt => by omega
  | 20, _, hlt => by omega
  | 21, _, hlt => by omega
  | 22, _, hlt => by omega
  | 23, _, hlt => by omega
  | _ + 24, hr, _ => by omega

lemma chunks_ok (k : ℕ) (hk : k < 547) : tree 10 (1024 * k) = true := by
  have hg : ∀ (g : ℕ), g < 23 → ∀ (r : ℕ), r < 24 → 24 * g + r < 547 →
      tree 10 (1024 * (24 * g + r)) = true := fun g hg =>
    match g, hg with
    | 0, _ => grp0
    | 1, _ => grp1
    | 2, _ => grp2
    | 3, _ => grp3
    | 4, _ => grp4
    | 5, _ => grp5
    | 6, _ => grp6
    | 7, _ => grp7
    | 8, _ => grp8
    | 9, _ => grp9
    | 10, _ => grp10
    | 11, _ => grp11
    | 12, _ => grp12
    | 13, _ => grp13
    | 14, _ => grp14
    | 15, _ => grp15
    | 16, _ => grp16
    | 17, _ => grp17
    | 18, _ => grp18
    | 19, _ => grp19
    | 20, _ => grp20
    | 21, _ => grp21
    | 22, _ => grp22
    | _ + 23, hg => by omega
  have h1 : k / 24 < 23 := by omega
  have h2 : k % 24 < 24 := Nat.mod_lt k (by decide)
  have h3 : 24 * (k / 24) + k % 24 = k := Nat.div_add_mod k 24
  have h4 := hg (k / 24) h1 (k % 24) h2 (by omega)
  rwa [h3] at h4

lemma all_blocks_ok {j : ℕ} (hj : j < 560128) : checkBlock j = true := by
  have hk : j / 1024 < 547 := by omega
  have hi : j % 1024 < 2 ^ 10 := by
    have : (2 : ℕ) ^ 10 = 1024 := by norm_num
    rw [this]
    exact Nat.mod_lt _ (by norm_num)
  have h := tree_sound 10 (1024 * (j / 1024)) (chunks_ok (j / 1024) hk) (j % 1024) hi
  rwa [Nat.div_add_mod j 1024] at h

lemma step_mod (e m : ℕ) :
    ((2 ^ (e / 256) % m) ^ 256 % m * 2 ^ (e % 256)) % m = 2 ^ e % m := by
  have h : e = e / 256 * 256 + e % 256 := (Nat.div_add_mod' e 256).symm
  conv_rhs => rw [h, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (2 ^ (e / 256)) 256 m]
  rw [Nat.mul_mod_mod]

lemma powQ_eq (q : ℕ) : powQ q = 2 ^ (q - 1) % (q * q) := by
  have h1 : (q - 1) / 65536 = ((q - 1) / 256) / 256 := by
    rw [show (65536 : ℕ) = 256 * 256 by norm_num, ← Nat.div_div_eq_div_mul]
  unfold powQ
  simp only [Nat.pow_eq, h1]
  rw [step_mod ((q - 1) / 256) (q * q)]
  exact step_mod (q - 1) (q * q)

lemma gcd_P_of_prime {q : ℕ} (hq : 4096 < q) (hqp : q.Prime) : Nat.gcd q P = 1 := by
  have hP : P ∣ Nat.factorial 4096 := Nat.dvd_of_mod_eq_zero P_dvd_fact
  have hc : Nat.Coprime q (Nat.factorial 4096) :=
    (Nat.Prime.coprime_iff_not_dvd hqp).2 (fun h => by
      have := (Nat.Prime.dvd_factorial hqp).1 h
      omega)
  exact hc.coprime_dvd_right hP

lemma checkQ_spec {q : ℕ} (hqlo : 134217728 < q) (hqp : q.Prime)
    (hok : checkQ q = true) : ¬ (q ^ 2 ∣ 2 ^ (q - 1) - 1) := by
  intro hdvd
  have hg : Nat.gcd q P = 1 := gcd_P_of_prime (by omega) hqp
  have hb : Nat.beq (Nat.gcd q P) 1 = true := by rw [hg]; rfl
  unfold checkQ at hok
  rw [hb] at hok
  have hm_gt1 : 1 < q * q := by nlinarith
  have h1le : 1 ≤ 2 ^ (q - 1) := Nat.one_le_pow (q - 1) 2 (by decide)
  have hdvd' : q * q ∣ 2 ^ (q - 1) - 1 := by rwa [← sq]
  have hmod1 : 1 ≡ 2 ^ (q - 1) [MOD q * q] := (Nat.modEq_iff_dvd' h1le).mpr hdvd'
  have hmod_val : 2 ^ (q - 1) % (q * q) = 1 := by
    rw [← hmod1, Nat.mod_eq_of_lt hm_gt1]
  have hpow1 : powQ q = 1 := (powQ_eq q).trans hmod_val
  rw [hpow1] at hok
  exact absurd hok Bool.false_ne_true

lemma mod120_cases :
    ∀ r : Fin 120, (r.1 % 8 = 1 ∨ r.1 % 8 = 7) → r.1 % 3 ≠ 0 → r.1 % 5 ≠ 0 →
      r.1 = 1 ∨ r.1 = 7 ∨ r.1 = 17 ∨ r.1 = 23 ∨ r.1 = 31 ∨ r.1 = 41 ∨ r.1 = 47 ∨ r.1 = 49 ∨ r.1 = 71 ∨ r.1 = 73 ∨ r.1 = 79 ∨ r.1 = 89 ∨ r.1 = 97 ∨ r.1 = 103 ∨ r.1 = 113 ∨ r.1 = 119 := by
  decide

lemma checkBlock_r1 (j : ℕ) (h : checkBlock j = true) : checkQ (120 * (1118481 + j) + 1) = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).1).1

lemma checkBlock_r7 (j : ℕ) (h : checkBlock j = true) : checkQ (120 * (1118481 + j) + 7) = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).1).2

lemma checkBlock_r17 (j : ℕ) (h : checkBlock j = true) : checkQ (120 * (1118481 + j) + 17) = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).2).1

lemma checkBlock_r23 (j : ℕ) (h : checkBlock j = true) : checkQ (120 * (1118481 + j) + 23) = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).2).2

lemma checkBlock_r31 (j : ℕ) (h : checkBlock j = true) : checkQ (120 * (1118481 + j) + 31) = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2).1).1

lemma checkBlock_r41 (j : ℕ) (h : checkBlock j = true) : checkQ (120 * (1118481 + j) + 41) = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2).1).2

lemma checkBlock_r47 (j : ℕ) (h : checkBlock j = true) : checkQ (120 * (1118481 + j) + 47) = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2).2).1

lemma checkBlock_r49 (j : ℕ) (h : checkBlock j = true) : checkQ (120 * (1118481 + j) + 49) = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2).2).2

lemma checkBlock_r71 (j : ℕ) (h : checkBlock j = true) : checkQ (120 * (1118481 + j) + 71) = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).1).1).1

lemma checkBlock_r73 (j : ℕ) (h : checkBlock j = true) : checkQ (120 * (1118481 + j) + 73) = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).1).1).2

lemma checkBlock_r79 (j : ℕ) (h : checkBlock j = true) : checkQ (120 * (1118481 + j) + 79) = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).1).2).1

lemma checkBlock_r89 (j : ℕ) (h : checkBlock j = true) : checkQ (120 * (1118481 + j) + 89) = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).1).2).2

lemma checkBlock_r97 (j : ℕ) (h : checkBlock j = true) : checkQ (120 * (1118481 + j) + 97) = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).2).1).1

lemma checkBlock_r103 (j : ℕ) (h : checkBlock j = true) : checkQ (120 * (1118481 + j) + 103) = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).2).1).2

lemma checkBlock_r113 (j : ℕ) (h : checkBlock j = true) : checkQ (120 * (1118481 + j) + 113) = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).2).2).1

lemma checkBlock_r119 (j : ℕ) (h : checkBlock j = true) : checkQ (120 * (1118481 + j) + 119) = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).2).2).2

end OMA.P_mo_509986_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2

open OMA.P_mo_509986_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2 in
theorem OMA.solution : OMA.R_mo_509986_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro q hqlo hq_le hqp hmod8
  have h3 : q % 3 ≠ 0 := by
    intro h0
    have hd : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
    rcases hqp.eq_one_or_self_of_dvd 3 hd with h1 | h3q <;> omega
  have h5 : q % 5 ≠ 0 := by
    intro h0
    have hd : 5 ∣ q := Nat.dvd_of_mod_eq_zero h0
    rcases hqp.eq_one_or_self_of_dvd 5 hd with h1 | h5q <;> omega
  have hj : q / 120 - 1118481 < 560128 := by omega
  have hblk : checkBlock (q / 120 - 1118481) = true := all_blocks_ok hj
  have hmod120 := mod120_cases ⟨q % 120, Nat.mod_lt q (by decide)⟩
    (by dsimp only; rcases hmod8 with h | h <;> [left; right] <;> omega)
    (by dsimp only; omega)
    (by dsimp only; omega)
  dsimp only at hmod120
  rcases hmod120 with hr1 | hr7 | hr17 | hr23 | hr31 | hr41 | hr47 | hr49 | hr71 | hr73 | hr79 | hr89 | hr97 | hr103 | hr113 | hr119
  · have hq_eq : q = 120 * (1118481 + (q / 120 - 1118481)) + 1 := by omega
    exact checkQ_spec hqlo hqp (hq_eq.symm ▸ checkBlock_r1 _ hblk)
  · have hq_eq : q = 120 * (1118481 + (q / 120 - 1118481)) + 7 := by omega
    exact checkQ_spec hqlo hqp (hq_eq.symm ▸ checkBlock_r7 _ hblk)
  · have hq_eq : q = 120 * (1118481 + (q / 120 - 1118481)) + 17 := by omega
    exact checkQ_spec hqlo hqp (hq_eq.symm ▸ checkBlock_r17 _ hblk)
  · have hq_eq : q = 120 * (1118481 + (q / 120 - 1118481)) + 23 := by omega
    exact checkQ_spec hqlo hqp (hq_eq.symm ▸ checkBlock_r23 _ hblk)
  · have hq_eq : q = 120 * (1118481 + (q / 120 - 1118481)) + 31 := by omega
    exact checkQ_spec hqlo hqp (hq_eq.symm ▸ checkBlock_r31 _ hblk)
  · have hq_eq : q = 120 * (1118481 + (q / 120 - 1118481)) + 41 := by omega
    exact checkQ_spec hqlo hqp (hq_eq.symm ▸ checkBlock_r41 _ hblk)
  · have hq_eq : q = 120 * (1118481 + (q / 120 - 1118481)) + 47 := by omega
    exact checkQ_spec hqlo hqp (hq_eq.symm ▸ checkBlock_r47 _ hblk)
  · have hq_eq : q = 120 * (1118481 + (q / 120 - 1118481)) + 49 := by omega
    exact checkQ_spec hqlo hqp (hq_eq.symm ▸ checkBlock_r49 _ hblk)
  · have hq_eq : q = 120 * (1118481 + (q / 120 - 1118481)) + 71 := by omega
    exact checkQ_spec hqlo hqp (hq_eq.symm ▸ checkBlock_r71 _ hblk)
  · have hq_eq : q = 120 * (1118481 + (q / 120 - 1118481)) + 73 := by omega
    exact checkQ_spec hqlo hqp (hq_eq.symm ▸ checkBlock_r73 _ hblk)
  · have hq_eq : q = 120 * (1118481 + (q / 120 - 1118481)) + 79 := by omega
    exact checkQ_spec hqlo hqp (hq_eq.symm ▸ checkBlock_r79 _ hblk)
  · have hq_eq : q = 120 * (1118481 + (q / 120 - 1118481)) + 89 := by omega
    exact checkQ_spec hqlo hqp (hq_eq.symm ▸ checkBlock_r89 _ hblk)
  · have hq_eq : q = 120 * (1118481 + (q / 120 - 1118481)) + 97 := by omega
    exact checkQ_spec hqlo hqp (hq_eq.symm ▸ checkBlock_r97 _ hblk)
  · have hq_eq : q = 120 * (1118481 + (q / 120 - 1118481)) + 103 := by omega
    exact checkQ_spec hqlo hqp (hq_eq.symm ▸ checkBlock_r103 _ hblk)
  · have hq_eq : q = 120 * (1118481 + (q / 120 - 1118481)) + 113 := by omega
    exact checkQ_spec hqlo hqp (hq_eq.symm ▸ checkBlock_r113 _ hblk)
  · have hq_eq : q = 120 * (1118481 + (q / 120 - 1118481)) + 119 := by omega
    exact checkQ_spec hqlo hqp (hq_eq.symm ▸ checkBlock_r119 _ hblk)
