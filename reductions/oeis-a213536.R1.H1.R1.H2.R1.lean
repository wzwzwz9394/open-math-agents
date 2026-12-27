import OMAReductions.R_oeis_a213536_R1_H1_R1
import Mathlib

-- Reduction oeis-a213536.R1.H1.R1.H2.R1 of step oeis-a213536.R1.H1.R1.H2
-- Credit: @MonMothma1ABY

/- Joseph Benstock, OEIS A213536. A hit at n means a(n-1) = 2n+10.
The preceding reduction gives the exact short-return test at a possible
failure. Charge the gaps between nonunit increments to their sizes,
carrying two units across increments of three. This bounds the position
of the preceding hit. Independently, work backwards from slack zero
using necessary gcd constraints modulo M. A true predecessor survives
every test. For the prime seven, successively lift surviving classes to
moduli 21, 105, 1155, 3465, 58905, where none survive at depth 57.
The finite checks use kernel reduction. H1 and H2 are proved below.
H3 is the remaining question on widely spaced consecutive hits. -/

namespace OMA.R_oeis_a213536_R1_H1_R1_H2_R1
open OMA.S_oeis_a213536 hiding main
open OMA.R_oeis_a213536_R1_H1_R1 hiding H1 H2 H3 main

/-- A spacing inequality from any hit r to every later nonunit t. -/
def H1 : Prop :=
  ∀ r t : ℕ, 2 ≤ r → a (r-1) = 2*r+10 → r ≤ t → d t ≠ 1 →
    11*t + 13*r + 120 ≤ 8*a t + 2

/-- A local exclusion for the upper member. -/
def H2 : Prop :=
  ∀ n : ℕ, 494 < n → a (n-1) = 2*n+10 → ((¬ 3 ∣ n+9) ∧ (¬ 5 ∣ n+9) ∧ (¬ 7 ∣ n+9) ∧ (¬ 11 ∣ n+9) ∧ (¬ 13 ∣ n+9))

/-- Only exceptionally widely spaced consecutive hits remain. -/
def H3 : Prop :=
  ∀ r n : ℕ, 494 ≤ r → r < n → a (r-1) = 2*r+10 → a (n-1) = 2*n+10 →
    (∀ k, r < k → k < n → a (k-1) ≠ 2*k+10) →
    5*r + 78 < 2*n → 13*r + 30 ≤ 5*n + 3*max 13 ((n+9).sqrt - 8) →
    ((¬ 3 ∣ n+9) ∧ (¬ 5 ∣ n+9) ∧ (¬ 7 ∣ n+9) ∧ (¬ 11 ∣ n+9) ∧ (¬ 13 ∣ n+9)) → (n+9).Prime

lemma short_width {r n : ℕ} (hr : 494 ≤ r) (hn : 2*n ≤ 5*r + 78) :
    5*n + 3*max 13 ((n+9).sqrt - 8) < 13*r + 30 := by
  have hs : 6*(n+9).sqrt + 284 ≤ r := by
    by_contra! h
    have hs : 36 ≤ (n+9).sqrt := by omega
    have hu : 2*n ≤ 30*(n+9).sqrt + 1493 := by omega
    nlinarith [Nat.sqrt_le' (n+9)]
  omega

lemma small_hits : a 7 = 26 ∧ a 31 = 74 ∧ a 73 = 158 ∧
    a 157 = 326 ∧ a 493 = 998 := by
  decide +kernel

lemma hit_spacing {r n : ℕ} (hr : 2 ≤ r) (rn : r < n)
    (left : a (r-1) = 2*r+10) (right : a (n-1) = 2*n+10) : 2*r+4 ≤ n := by
  have he := (Benstock.fundamental_record hr left).2
  have hs := (at_n hr).1
  have up := rise (i := r+1) (j := n) (by omega) rn
  rw [Nat.add_sub_cancel] at up
  omega

/-- These checkpoints cover every possible hit up to 494. -/
lemma companion_prefix (n : ℕ) (hn : 15 ≤ n) (hi : n ≤ 494)
    (hit : a (n-1) = 2*n+10) : (n+9).Prime := by
  obtain ⟨b,c,e,f,g⟩ := small_hits
  have gap (r s : ℕ) (hr : 2 ≤ r) (hs : s < 4*r+12)
      (hr' : a (r-1) = 2*r+10) (hs' : a (s-1) = 2*s+10) :
      n ≤ r ∨ s ≤ n := by
    by_contra! h
    have := hit_spacing hr h.1 hr' hit
    have := hit_spacing (by omega : 2 ≤ n) h.2 hit hs'
    omega
  have g₁ := gap 8 32 (by decide) (by decide) b c
  have g₂ := gap 32 74 (by decide) (by decide) c e
  have g₃ := gap 74 158 (by decide) (by decide) e f
  have g₄ := gap 158 494 (by decide) (by decide) f g
  have choices : n = 32 ∨ n = 74 ∨ n = 158 ∨ n = 494 := by omega
  rcases choices with rfl|rfl|rfl|rfl <;> decide +kernel



lemma event_charge {s t : ℕ} (hs : 2 ≤ s) (st : s < t) (dt : d t ≠ 1)
    (ones : ∀ k, s < k → k < t → d k = 1) :
    3*t + (if d s = 3 then 2 else 0) + 8 ≤
      3*s + 8*d t + (if d t = 3 then 2 else 0) := by
  have ht : 2 ≤ t := by omega
  have odd : d t % 2 = 1 := by
    have hprev := (lower ht).2
    have hnext := (lower (n := t+1) (by omega)).2
    rw [Nat.add_sub_cancel] at hnext
    have hstep := (at_n ht).1
    omega
  have gap : t ≤ s + 2*d t := by
    by_contra! h
    obtain ⟨k, _, hnear, hkt, hne⟩ :=
      divisor_window (show 1 < d t by omega) (dvd_refl (d t)) (by omega)
    exact hne (ones k (by omega) hkt)
  by_cases et : d t = 3
  · by_cases es : d s = 3
    · have divs (u : ℕ) (hu : 2 ≤ u) (eu : d u = 3) :
          3 ∣ (if u % 2 = 0 then u+5 else u+1) ∧ 3 ∣ a (u-1) := by
        rw [← eu, (at_n hu).2]
        exact ⟨Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩
      obtain ⟨sl, sr⟩ := divs s hs es
      obtain ⟨tl, tr⟩ := divs t ht et
      have step := (at_n hs).1
      have line := unit_run hs st ones
      rw [if_pos es, if_pos et]
      split at sl <;> split at tl <;> omega
    · rw [if_neg es, if_pos et]
      omega
  · rw [if_neg et]
    split <;> omega


lemma back_event {n u M : ℕ} (hn : 494 < n) (hit : a (n-1) = 2*n+10) (hu : u < 57) (hm : u < M) :
    let j := n - (u+1)
    let x := a (j-1) - (2*j+10)
    let y := a j - (2*(j+1)+10)
    let b := if (u+1)%2=1 then 8 else 0
    let c := if (u+1)%2=1 then 1 else 5
    ∃ D : ℕ, D ≤ y+1 ∧ D%2=1 ∧ x = y+2-D ∧ (y+2+b)%D=0 ∧
      Nat.gcd M D = Nat.gcd (Nat.gcd M (n%M + M + c - (u+1))) (x+b) := by
  intro j x y b c
  have hj : 2 ≤ j := by omega
  have he : n % 2 = 0 := by
    have := (lower (n := n) (by omega)).2
    omega
  obtain ⟨lo, par⟩ := lower hj
  obtain ⟨lo', par'⟩ := lower (n := j+1) (by omega)
  rw [Nat.add_sub_cancel] at lo' par'
  obtain ⟨step, gcd⟩ := at_n hj
  have hx : 0 < x := by
    by_contra! h
    have big := (Benstock.fundamental_record hj (by omega)).2
    have bound := rise (i := j+1) (j := n) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at bound
    omega
  have harg : (if j % 2 = 0 then j+5 else j+1) = j+c := by
    unfold c
    split <;> split <;> omega
  have hval : a (j-1) = 2*(j+c) + (x+b) := by
    unfold b c
    split <;> omega
  have hd : d j = Nat.gcd (j+c) (x+b) := by
    rw [gcd, harg, hval, Nat.gcd_mul_right_add_right]
  refine ⟨d j, by omega, by omega, by omega, ?_, ?_⟩
  · apply Nat.mod_eq_zero_of_dvd
    rw [show y+2+b = x+b+d j by omega]
    apply Nat.dvd_add _ (dvd_refl _)
    rw [hd]
    exact Nat.gcd_dvd_right _ _
  · have hbase : n ≡ n % M + M [MOD M] :=
      Nat.modEq_add_modulus_iff.mpr (Nat.mod_modEq n M).symm
    have hmod : j+c ≡ n%M + M + c - (u+1) [MOD M] := by
      rw [show j+c = n+c-(u+1) by omega]
      exact Nat.ModEq.sub_right (by omega) (by omega) (hbase.add_right c)
    rw [hd, ← Nat.gcd_assoc, Nat.gcd_comm M (j+c), hmod.gcd_eq, Nat.gcd_comm _ M]

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 4000 in
lemma exclude_small {n : ℕ} (hn : 494 < n) (hit : a (n-1) = 2*n+10) :
    (¬ 3 ∣ n+9) ∧ (¬ 5 ∣ n+9) ∧ (¬ 7 ∣ n+9) ∧ (¬ 11 ∣ n+9) ∧ (¬ 13 ∣ n+9) := by
  let tr (M r u : ℕ) (prev : List ℕ) : List ℕ :=
      let b := if (u+1)%2=1 then 8 else 0
      let c := if (u+1)%2=1 then 1 else 5
      (prev.flatMap fun y =>
        (((List.range (y+2)).filter fun D =>
          D%2 == 1 && (y+2+b)%D == 0 &&
          Nat.gcd M D == Nat.gcd (Nat.gcd M (r + M + c - (u+1))) (y+2-D+b)).map
          fun D => y+2-D)).eraseDups
  let B (M r : ℕ) : ℕ → List ℕ := Nat.rec (motive := fun _ => List ℕ) [0] (tr M r)
  let S (u : ℕ) := a (n-u-1) - (2*(n-u)+10)
  have valid (M u : ℕ) (hm : u ≤ M) (hu : u ≤ 57) : S u ∈ B M (n%M) u := by
    induction u with
    | zero => simp [B,S,hit]
    | succ u ih =>
      have i := ih (by omega) (by omega)
      obtain ⟨D,lim,odd,eq,div,g⟩ := back_event (M:=M) (u:=u) hn hit hu hm
      have pe : S u = a (n-(u+1)) - (2*(n-(u+1)+1)+10) := by
        unfold S
        rw [show n-u = n-(u+1)+1 by omega, Nat.add_sub_cancel]
      rw [pe] at i
      change S (u+1) ∈ tr M (n%M) u (B M (n%M) u)
      unfold tr
      apply List.mem_eraseDups.mpr
      refine List.mem_flatMap.mpr ⟨_,i,?_⟩
      apply List.mem_map.mpr
      refine ⟨D,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),?_⟩,eq.symm⟩
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨⟨odd,div⟩,by rw [← eq];exact g⟩
  have excludes (M u : ℕ) (rs : List ℕ) (hm : u ≤ M) (hu : u ≤ 57)
      (check : (rs.all fun r => (B M r u).isEmpty) = true) : n%M ∉ rs := by
    intro he
    have e := List.all_eq_true.mp check _ he
    have mem := valid M u hm hu
    simp [List.isEmpty_iff.mp e] at mem
  have at3 := excludes 3 1 [0]
    (by decide) (by decide) (by dsimp only [B,tr]; decide +kernel)
  have at5 := excludes 15 9 [1,6,11]
    (by decide) (by decide) (by dsimp only [B,tr]; decide +kernel)
  have at11 := excludes 33 9 [2,13,24]
    (by decide) (by decide) (by dsimp only [B,tr]; decide +kernel)
  have at13 := excludes 39 9 [4,17,30]
    (by decide) (by decide) (by dsimp only [B,tr]; decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at at3 at5 at11 at13
  refine ⟨by omega, by omega, ?_, by omega, by omega⟩
  clear at3 at5 at11 at13
  intro bad
  have h1 := excludes 21 6 [12,19] (by decide) (by decide) (by dsimp only [B,tr]; decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h1
  have h21 : n%21 = 5 := by omega
  have h2 := excludes 105 16 [26,47,68] (by decide) (by decide) (by dsimp only [B,tr]; decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h2
  have h105 : n%105 = 5 ∨ n%105 = 89 := by omega
  have h3 := excludes 1155 40
    [5,89,110,194,215,299,320,404,425,509,530,614,635,719,824,845,929,950,1034,1055,1139]
    (by decide) (by decide) (by dsimp only [B,tr]; decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h3
  have h1155 : n%1155 = 740 := by omega
  have h4 := excludes 3465 40 [740,1895] (by decide) (by decide) (by dsimp only [B,tr]; decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h4
  have h3465 : n%3465 = 3050 := by omega
  have h5 := excludes 58905 57
    [3050,6515,9980,13445,16910,20375,23840,27305,30770,34235,37700,41165,44630,48095,51560,55025,58490]
    (by decide) (by decide) (by dsimp only [B,tr]; decide +kernel)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h5
  omega

lemma excluded : H2 := by
  intro n hn hit
  exact exclude_small hn hit

/-- The two-unit allowance at jumps of size three telescopes. -/
lemma event_slope : H1 := by
  intro r t hr left rt dt
  have begin_step := (at_n hr).1
  have begin_d := (Benstock.fundamental_record hr left).2
  have aux : 11*t + 13*r + 120 ≤ 8*a t + (if d t = 3 then 2 else 0) := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      by_cases e : r = t
      · subst t
        omega
      obtain ⟨s,hs,ts,st,ds,ones⟩ := latest (n:=t) (w:=t-r)
        ⟨r,hr,by omega,by omega,by omega⟩
      have past := ih s st (by omega) ds
      have cost := event_charge hs st dt ones
      have line := unit_run hs st ones
      have step := (at_n (n:=t) (by omega)).1
      omega
  split at aux <;> omega

/-- Every failure at a hit already lies in the assigned short-return test. -/
lemma necessary (h : OMA.R_oeis_a213536_R1_H1_R1.H2) : H3 := by
  intro r n hr rn _ hit _ _ _ _
  have hn : 15 ≤ n := by omega
  by_contra comp
  obtain ⟨t,ht,wide,tn,dt,ones⟩ := latest (companion hn hit comp)
  have line := unit_run ht tn ones
  have eq : a t = t+n+11 := by omega
  exact comp (h t n ht dt hn tn eq wide ((return_iff ht tn eq).mp hit))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a213536_R1_H1_R1.H2 := by
  intro slope exclude large t n ht dt hn tn eq wide tests
  have hit := (return_iff ht tn eq).mpr tests
  by_cases hi : n ≤ 494
  · exact companion_prefix n hn hi hit
  let T := (Finset.range n).filter fun r => 494 ≤ r ∧ a (r-1) = 2*r+10
  have init : 494 ∈ T := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega),le_rfl,small_hits.2.2.2.2⟩
  obtain ⟨r,mem,last⟩ := Finset.exists_max_image T id ⟨494,init⟩
  obtain ⟨rn,hr,left⟩ := Finset.mem_filter.mp mem
  have lt := Finset.mem_range.mp rn
  have consecutive (k : ℕ) (rk : r < k) (kn : k < n) (e : a (k-1) = 2*k+10) : False := by
    have le : k ≤ r := last k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr kn,by omega,e⟩)
    omega
  have rt : r ≤ t := by
    by_contra! tr
    have step := rise (i:=t+1) (j:=r) (by omega) tr
    rw [Nat.add_sub_cancel] at step
    omega
  have bound := slope r t (by omega) left rt dt
  have w : 13*r+30 ≤ 5*n+3*max 13 ((n+9).sqrt - 8) := by omega
  have ratio : 5*r+78 < 2*n := by
    by_contra! h
    exact (short_width hr h).not_ge w
  exact large r n hr lt left hit consecutive ratio w (exclude n (by omega) hit)

end OMA.R_oeis_a213536_R1_H1_R1_H2_R1
