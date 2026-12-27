import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R2
import Mathlib

/- Split this star-pair case into individual 7-block seeds with the 8 forced (10305, 17026) blocks. -/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R2_H1_R1
open Finset

private def V : List Nat := [15,17,18,20,24,33,34,36,40,66,68,72,129,132,136,240,257,258,260,264,320,384,513,516,520,544,576,1025,1026,1032,1056,1088,1152,1808,2050,2052,2056,2064,2176,2560,3072,4097,4098,4100,4112,4160,4224,4608,5120,6432,8194,8200,8208,8224,8320,8448,8704,10305,12288,16385,16388,16400,16416,16448,16640,17026,17408,18432,24576,32769,32770,32784,32800,32832,32896,33024,33280,34816,41988,53256]
private def S : Finset Nat := {15,240,1808,6432,10305,17026,41988,53256}
private def T : Finset (Finset Nat) := {{34,132,1808,10305,53256},{17,72,6432,17026,41988},{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280}}

private def Q (F : Finset (Finset Nat)) : Prop :=
  T ⊆ F ∧
  (∀ b ∈ F, (∀ x ∈ b, x ∈ V) ∧ (∃ s ∈ S, s ∈ b) ∧
    (∀ x ∈ b, ∀ y ∈ b, x ≠ y → x &&& y = 0) ∧
    ∀ i : Fin 16, ∃ x ∈ b, x.testBit i.val = true) ∧
  (∀ s ∈ S, ∀ x ∈ V, s &&& x = 0 → ∃ b ∈ F, s ∈ b ∧ x ∈ b) ∧
  (∀ b ∈ F, ∀ c ∈ F, ∀ x ∈ b, ∀ y ∈ b, x ≠ y → x ∈ c → y ∈ c → b = c)

private def ClosedQ (seed finalBlocks : Finset (Finset Nat)) : Prop :=
  ∀ d ∈ finalBlocks, ¬ ∃ F, Q F ∧ insert d seed ⊆ F

private def compatT (x y : Nat) : Bool := decide (∀ t ∈ T, ¬ (x ∈ t ∧ y ∈ t))

private def enumBlocks (av : List Nat) : Nat → Nat → List Nat → List (Finset Nat)
  | 0, r, _ => if r = 0 then [∅] else []
  | fuel+1, r, chosen => if r = 0 then [∅] else
    av.flatMap fun v =>
      if v.testBit r.log2 && (v &&& r == v) && chosen.all (compatT v) then
        (enumBlocks av fuel (r ^^^ v) (v :: chosen)).map (insert v)
      else []

private theorem enumBlocks_complete {av : List Nat} {fuel r : Nat} {chosen : List Nat} {B : Finset Nat}
    (hav : ∀ v ∈ B, v ∈ av)
    (hnz : ∀ v ∈ B, v ≠ 0)
    (hcov : ∀ i, r.testBit i = true ↔ ∃ v ∈ B, v.testBit i = true)
    (huniq : ∀ v ∈ B, ∀ w ∈ B, ∀ i, v.testBit i = true → w.testBit i = true → v = w)
    (hpast : ∀ v ∈ B, ∀ c ∈ chosen, compatT v c = true)
    (hpairs : ∀ v ∈ B, ∀ w ∈ B, v ≠ w → compatT v w = true)
    (hcard : B.card ≤ fuel) : B ∈ enumBlocks av fuel r chosen := by
  induction fuel generalizing r B chosen with
  | zero =>
    have hE : B = ∅ := Finset.card_eq_zero.mp (by omega)
    have hr : r = 0 := by
      by_contra hn
      simpa [hE] using (hcov r.log2).mp (Nat.testBit_log2 hn)
    simp [enumBlocks, hE, hr]
  | succ fuel ih =>
    by_cases hr : r = 0
    · have hE : B = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro v hv
        have hit := (hcov v.log2).mpr ⟨v, hv, Nat.testBit_log2 (hnz v hv)⟩
        simp [hr] at hit
      simp [enumBlocks, hr, hE]
    · obtain ⟨v, hvB, hpiv⟩ := (hcov r.log2).mp (Nat.testBit_log2 hr)
      have hsub : v &&& r = v := by
        apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and]
        cases hi : v.testBit i with
        | false => rfl
        | true => simp [(hcov i).mpr ⟨v, hvB, hi⟩]
      have hred : ∀ i, (r ^^^ v).testBit i = true ↔ ∃ w ∈ B.erase v, w.testBit i = true := by
        intro i; rw [Nat.testBit_xor]
        by_cases bit : v.testBit i = true
        · have used := (hcov i).mpr ⟨v, hvB, bit⟩
          simp only [bit, used, Bool.xor_self, Bool.false_eq_true, false_iff]
          rintro ⟨w, hw, hwbit⟩
          exact (Finset.mem_erase.mp hw).1 (huniq w (Finset.mem_of_mem_erase hw) v hvB i hwbit bit)
        · have off : v.testBit i = false := Bool.eq_false_iff.mpr bit
          simp only [off, Bool.xor_false, hcov i]
          constructor
          · rintro ⟨w, hw, hwbit⟩
            exact ⟨w, Finset.mem_erase.mpr ⟨fun e => bit (e ▸ hwbit), hw⟩, hwbit⟩
          · rintro ⟨w, hw, hwbit⟩
            exact ⟨w, Finset.mem_of_mem_erase hw, hwbit⟩
      have htail := ih
        (fun w hw => hav w (Finset.mem_of_mem_erase hw))
        (fun w hw => hnz w (Finset.mem_of_mem_erase hw))
        hred
        (fun w hw u hu => huniq w (Finset.mem_of_mem_erase hw) u (Finset.mem_of_mem_erase hu))
        (by
          intro w hw c hc
          obtain ⟨hne, hwB⟩ := Finset.mem_erase.mp hw
          rcases List.mem_cons.mp hc with rfl | hc
          · exact hpairs w hwB v hvB hne
          · exact hpast w hwB c hc)
        (fun w hw u hu => hpairs w (Finset.mem_of_mem_erase hw) u (Finset.mem_of_mem_erase hu))
        (by rw [Finset.card_erase_of_mem hvB]; omega)
      rw [enumBlocks, if_neg hr]
      apply List.mem_flatMap.mpr
      refine ⟨v, hav v hvB, ?_⟩
      have hpc : chosen.all (compatT v) = true := List.all_eq_true.mpr (hpast v hvB)
      simp only [hpiv, hsub, beq_self_eq_true, hpc, Bool.and_self, if_true]
      apply List.mem_map.mpr
      exact ⟨B.erase v, htail, Finset.insert_erase hvB⟩

private theorem pair_block_mem {F : Finset (Finset Nat)} (hQ : Q F)
    {s1 s2 : Nat} {b : Finset Nat} {av : List Nat} {res : List (Finset Nat)}
    (hbF : b ∈ F) (hs1 : s1 ∈ b) (hs2 : s2 ∈ b) (hsne : s1 ≠ s2)
    (hnotT : ∀ t ∈ T, ¬ (s1 ∈ t ∧ s2 ∈ t))
    (hav_ok : ∀ v ∈ V, v &&& s1 = 0 → v &&& s2 = 0 → compatT v s1 = true → compatT v s2 = true → v ∈ av)
    (hav_nz : ∀ v ∈ av, v ≠ 0 ∧ v.bitIndices.length = 2 ∧ v < 65536)
    (hr_card : (65535 ^^^ s1 ^^^ s2).bitIndices.length = 8)
    (hs_lt : s1 < 65536 ∧ s2 < 65536 ∧ s1 &&& s2 = 0)
    (hres : (enumBlocks av 4 (65535 ^^^ s1 ^^^ s2) []).map (fun R => insert s1 (insert s2 R)) = res) :
    b ∈ res := by
  obtain ⟨hTF, hblk, _, huniqF⟩ := hQ
  obtain ⟨hbV, _, hbDisj, hbCov⟩ := hblk b hbF
  have hbNotT : b ∉ T := fun hbT => hnotT b hbT ⟨hs1, hs2⟩
  have hcomp : ∀ x ∈ b, ∀ y ∈ b, x ≠ y → compatT x y = true := by
    intro x hx y hy hxy
    apply decide_eq_true
    intro t ht ⟨hxt, hyt⟩
    exact hbNotT ((huniqF b hbF t (hTF ht) x hx y hy hxy hxt hyt) ▸ ht)
  let R := (b.erase s1).erase s2
  have hR_sub : ∀ v ∈ R, v ∈ av := by
    intro v hv
    obtain ⟨hne2, hv1⟩ := Finset.mem_erase.mp hv
    obtain ⟨hne1, hvB⟩ := Finset.mem_erase.mp hv1
    exact hav_ok v (hbV v hvB) (hbDisj v hvB s1 hs1 hne1) (hbDisj v hvB s2 hs2 hne2)
      (hcomp v hvB s1 hs1 hne1) (hcomp v hvB s2 hs2 hne2)
  have hbit_lt : ∀ v ∈ b, ∀ i, v.testBit i = true → i < 16 := by
    intro v hv i hi
    have hvlt : v < 65536 := by
      have hVlt : ∀ x ∈ V, x < 65536 := by decide
      exact hVlt v (hbV v hv)
    by_contra hge
    have : v.testBit i = false := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hvlt (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.not_lt.mp hge)))
    simp [this] at hi
  have hcovAll : ∀ i, (65535 : Nat).testBit i = true ↔ ∃ v ∈ b, v.testBit i = true := by
    intro i; constructor
    · intro hi
      have ilt : i < 16 := by
        by_contra hge
        have : (65535 : Nat).testBit i = false := Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by decide : 65535 < 2^16) (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.not_lt.mp hge)))
        simp [this] at hi
      exact hbCov ⟨i, ilt⟩
    · rintro ⟨v, hv, hi⟩
      have ilt := hbit_lt v hv i hi
      have h65 : ∀ j : Fin 16, (65535 : Nat).testBit j.val = true := by decide
      exact h65 ⟨i, ilt⟩
  have huniqB : ∀ v ∈ b, ∀ w ∈ b, ∀ i, v.testBit i = true → w.testBit i = true → v = w := by
    intro v hv w hw i hvi hwi
    by_contra hne
    have hz := congrArg (fun n => n.testBit i) (hbDisj v hv w hw hne)
    simp [Nat.testBit_and, hvi, hwi] at hz
  have hR_cov : ∀ i, (65535 ^^^ s1 ^^^ s2).testBit i = true ↔ ∃ v ∈ R, v.testBit i = true := by
    intro i; rw [Nat.testBit_xor, Nat.testBit_xor]
    by_cases h1 : s1.testBit i = true
    · have h2 : s2.testBit i = false := by
        have hz := congrArg (fun n => n.testBit i) hs_lt.2.2
        simp [Nat.testBit_and, h1] at hz; exact hz
      have h65 := (hcovAll i).mpr ⟨s1, hs1, h1⟩
      simp only [h65, h1, h2, Bool.xor_self, Bool.false_eq_true, false_iff]
      rintro ⟨v, hv, hvi⟩
      obtain ⟨_, hv1⟩ := Finset.mem_erase.mp hv
      exact (Finset.mem_erase.mp hv1).1 (huniqB v (Finset.mem_of_mem_erase hv1) s1 hs1 i hvi h1)
    · have h1f : s1.testBit i = false := Bool.eq_false_iff.mpr h1
      by_cases h2 : s2.testBit i = true
      · have h65 := (hcovAll i).mpr ⟨s2, hs2, h2⟩
        simp only [h65, h1f, h2, Bool.xor_false, Bool.xor_self, Bool.false_eq_true, false_iff]
        rintro ⟨v, hv, hvi⟩
        exact (Finset.mem_erase.mp hv).1 (huniqB v (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv)) s2 hs2 i hvi h2)
      · have h2f : s2.testBit i = false := Bool.eq_false_iff.mpr h2
        simp only [h1f, h2f, Bool.xor_false, hcovAll i]
        constructor
        · rintro ⟨v, hv, hvi⟩
          exact ⟨v, Finset.mem_erase.mpr ⟨fun e => h2 (e ▸ hvi), Finset.mem_erase.mpr ⟨fun e => h1 (e ▸ hvi), hv⟩⟩, hvi⟩
        · rintro ⟨v, hv, hvi⟩
          exact ⟨v, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv), hvi⟩
  have hR_card : R.card ≤ 4 := by
    have hdisj : Set.PairwiseDisjoint (R : Set Nat) (fun v => v.bitIndices.toFinset) := by
      intro v hv w hw hne
      apply Finset.disjoint_left.mpr; intro i hvi hwi
      rw [List.mem_toFinset, Nat.mem_bitIndices] at hvi hwi
      exact hne (huniqB v (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv)) w (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)) i hvi hwi)
    have hbiU : R.biUnion (fun v => v.bitIndices.toFinset) = (65535 ^^^ s1 ^^^ s2).bitIndices.toFinset := by
      ext i; simp only [Finset.mem_biUnion, List.mem_toFinset, Nat.mem_bitIndices, hR_cov]
    have hsum := Finset.card_biUnion hdisj
    rw [hbiU] at hsum
    have hle : (65535 ^^^ s1 ^^^ s2).bitIndices.toFinset.card ≤ 8 :=
      (List.toFinset_card_le _).trans (le_of_eq hr_card)
    have hge : ∑ v ∈ R, (v.bitIndices.toFinset).card = 2 * R.card := by
      have h2 : ∀ v ∈ R, (v.bitIndices.toFinset).card = 2 := by
        intro v hv
        have hnd : v.bitIndices.Nodup := Nat.bitIndices_sorted.nodup
        rw [List.toFinset_card_of_nodup hnd]
        exact (hav_nz v (hR_sub v hv)).2.1
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  have hR_mem : R ∈ enumBlocks av 4 (65535 ^^^ s1 ^^^ s2) [] := enumBlocks_complete hR_sub
    (fun v hv => (hav_nz v (hR_sub v hv)).1)
    hR_cov
    (fun v hv w hw => huniqB v (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv)) w (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)))
    (by simp)
    (fun v hv w hw => hcomp v (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv)) w (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)))
    hR_card
  have hbeq : insert s1 (insert s2 R) = b := by
    have hs2e : s2 ∈ b.erase s1 := Finset.mem_erase.mpr ⟨Ne.symm hsne, hs2⟩
    rw [Finset.insert_erase hs2e, Finset.insert_erase hs1]
  rw [← hres, ← hbeq]
  exact List.mem_map_of_mem hR_mem

private def avB : List Nat := [257, 258, 264, 513, 520, 2050, 2056, 2560, 4097, 4098, 4608, 16385, 16640]
private def avC : List Nat := [257, 258, 260, 513, 516, 1025, 1026, 2050, 2052, 2560, 3072, 8194, 8448]
private def avD : List Nat := [20, 24, 36, 40, 260, 264, 1032, 1056, 4100, 4112, 5120, 32784, 32800, 33024]
private def listB : List (Finset Nat) := [{240,264,2560,4098,16385,41988}, {240,264,2050,4608,16385,41988}, {240,258,2056,4608,16385,41988}, {240,520,2050,4097,16640,41988}, {240,513,2056,4098,16640,41988}]
private def listC : List (Finset Nat) := [{240,260,1025,2560,8194,53256}, {240,260,513,3072,8194,53256}, {240,257,516,3072,8194,53256}, {240,516,1025,2050,8448,53256}, {240,513,1026,2052,8448,53256}]
private def listD : List (Finset Nat) := [{264,1056,4100,10305,17026,32784}, {40,260,5120,10305,17026,32784}, {36,264,5120,10305,17026,32784}, {260,1032,4112,10305,17026,32800}, {24,260,5120,10305,17026,32800}, {20,264,5120,10305,17026,32800}, {24,1056,4100,10305,17026,33024}, {36,1032,4112,10305,17026,33024}]

set_option maxHeartbeats 4000000 in
private theorem enumB_eq : (enumBlocks avB 4 (65535 ^^^ 240 ^^^ 41988) []).map (fun R => insert 240 (insert 41988 R)) = listB := by decide +kernel
set_option maxHeartbeats 4000000 in
private theorem enumC_eq : (enumBlocks avC 4 (65535 ^^^ 240 ^^^ 53256) []).map (fun R => insert 240 (insert 53256 R)) = listC := by decide +kernel
set_option maxHeartbeats 4000000 in
private theorem enumD_eq : (enumBlocks avD 4 (65535 ^^^ 10305 ^^^ 17026) []).map (fun R => insert 10305 (insert 17026 R)) = listD := by decide +kernel

private def seed1 : Finset (Finset Nat) := {{34,132,1808,10305,53256},{17,72,6432,17026,41988},{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280},{240,513,2056,4098,16640,41988},{240,260,1025,2560,8194,53256}}
private def final1 : Finset (Finset Nat) := {{264,1056,4100,10305,17026,32784},{40,260,5120,10305,17026,32784},{36,264,5120,10305,17026,32784},{260,1032,4112,10305,17026,32800},{24,260,5120,10305,17026,32800},{20,264,5120,10305,17026,32800},{24,1056,4100,10305,17026,33024},{36,1032,4112,10305,17026,33024}}
def H1 : Prop := ClosedQ seed1 final1

private def seed2 : Finset (Finset Nat) := {{34,132,1808,10305,53256},{17,72,6432,17026,41988},{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280},{240,513,2056,4098,16640,41988},{240,257,516,3072,8194,53256}}
private def final2 : Finset (Finset Nat) := {{264,1056,4100,10305,17026,32784},{40,260,5120,10305,17026,32784},{36,264,5120,10305,17026,32784},{260,1032,4112,10305,17026,32800},{24,260,5120,10305,17026,32800},{20,264,5120,10305,17026,32800},{24,1056,4100,10305,17026,33024},{36,1032,4112,10305,17026,33024}}
def H2 : Prop := ClosedQ seed2 final2

private def seed3 : Finset (Finset Nat) := {{34,132,1808,10305,53256},{17,72,6432,17026,41988},{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280},{240,513,2056,4098,16640,41988},{240,516,1025,2050,8448,53256}}
private def final3 : Finset (Finset Nat) := {{264,1056,4100,10305,17026,32784},{40,260,5120,10305,17026,32784},{36,264,5120,10305,17026,32784},{260,1032,4112,10305,17026,32800}}
def H3 : Prop := ClosedQ seed3 final3

private def seed4 : Finset (Finset Nat) := {{34,132,1808,10305,53256},{17,72,6432,17026,41988},{15,240,5120,8704,18432,33024},{15,1808,4224,8224,16448,34816},{15,1088,6432,8320,16400,33280},{240,513,2056,4098,16640,41988},{240,516,1025,2050,8448,53256}}
private def final4 : Finset (Finset Nat) := {{24,260,5120,10305,17026,32800},{20,264,5120,10305,17026,32800},{24,1056,4100,10305,17026,33024},{36,1032,4112,10305,17026,33024}}
def H4 : Prop := ClosedQ seed4 final4

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R2.H1 := by
  intro h1 h2 h3 h4
  change ∀ F, Q F → ∀ b ∈ F, 240 ∈ b → 41988 ∈ b → ∀ c ∈ F, 240 ∈ c → 53256 ∈ c → ∀ x ∈ b, ∀ y ∈ c, (x,y) ∈ ({(513,2050),(513,2052),(513,2560),(513,3072)} : Finset (Nat × Nat)) → False
  intro F hQ b hbF hb240 hb419 c hcF hc240 hc532 x hxb y hyc hxy
  have hbMem : b ∈ listB := pair_block_mem hQ hbF hb240 hb419 (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide) enumB_eq
  have hcMem : c ∈ listC := pair_block_mem hQ hcF hc240 hc532 (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide) enumC_eq
  obtain ⟨d, hdF, hd103, hd170⟩ := hQ.2.2.1 10305 (by decide) 17026 (by decide) (by decide)
  have hdMem : d ∈ listD := pair_block_mem hQ hdF hd103 hd170 (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide) enumD_eq
  have hbcNe : b ≠ c := by
    intro hEq; subst hEq
    have hz := hQ.2.1 b hbF |>.2.2.1 41988 hb419 53256 hc532 (by decide)
    simp at hz
  have hbcDisj : ∀ z ∈ b, z ∈ c → z = 240 := by
    intro z hzb hzc; by_contra hne
    exact hbcNe (hQ.2.2.2 b hbF c hcF 240 hb240 z hzb (Ne.symm hne) hc240 hzc)
  simp only [listB, List.mem_cons, List.not_mem_nil, or_false] at hbMem
  simp only [listC, List.mem_cons, List.not_mem_nil, or_false] at hcMem
  rcases hbMem with rfl | rfl | rfl | rfl | rfl <;> rcases hcMem with rfl | rfl | rfl | rfl | rfl
  · exact absurd (hbcDisj 2560 (by decide) (by decide)) (by decide)
  · exact (show ¬ (∃ x ∈ ({240,264,2560,4098,16385,41988} : Finset Nat), ∃ y ∈ ({240,260,513,3072,8194,53256} : Finset Nat), (x, y) ∈ ({(513,2050),(513,2052),(513,2560),(513,3072)} : Finset (Nat × Nat))) by decide) ⟨x, hxb, y, hyc, hxy⟩
  · exact (show ¬ (∃ x ∈ ({240,264,2560,4098,16385,41988} : Finset Nat), ∃ y ∈ ({240,257,516,3072,8194,53256} : Finset Nat), (x, y) ∈ ({(513,2050),(513,2052),(513,2560),(513,3072)} : Finset (Nat × Nat))) by decide) ⟨x, hxb, y, hyc, hxy⟩
  · exact (show ¬ (∃ x ∈ ({240,264,2560,4098,16385,41988} : Finset Nat), ∃ y ∈ ({240,516,1025,2050,8448,53256} : Finset Nat), (x, y) ∈ ({(513,2050),(513,2052),(513,2560),(513,3072)} : Finset (Nat × Nat))) by decide) ⟨x, hxb, y, hyc, hxy⟩
  · exact (show ¬ (∃ x ∈ ({240,264,2560,4098,16385,41988} : Finset Nat), ∃ y ∈ ({240,513,1026,2052,8448,53256} : Finset Nat), (x, y) ∈ ({(513,2050),(513,2052),(513,2560),(513,3072)} : Finset (Nat × Nat))) by decide) ⟨x, hxb, y, hyc, hxy⟩
  · exact (show ¬ (∃ x ∈ ({240,264,2050,4608,16385,41988} : Finset Nat), ∃ y ∈ ({240,260,1025,2560,8194,53256} : Finset Nat), (x, y) ∈ ({(513,2050),(513,2052),(513,2560),(513,3072)} : Finset (Nat × Nat))) by decide) ⟨x, hxb, y, hyc, hxy⟩
  · exact (show ¬ (∃ x ∈ ({240,264,2050,4608,16385,41988} : Finset Nat), ∃ y ∈ ({240,260,513,3072,8194,53256} : Finset Nat), (x, y) ∈ ({(513,2050),(513,2052),(513,2560),(513,3072)} : Finset (Nat × Nat))) by decide) ⟨x, hxb, y, hyc, hxy⟩
  · exact (show ¬ (∃ x ∈ ({240,264,2050,4608,16385,41988} : Finset Nat), ∃ y ∈ ({240,257,516,3072,8194,53256} : Finset Nat), (x, y) ∈ ({(513,2050),(513,2052),(513,2560),(513,3072)} : Finset (Nat × Nat))) by decide) ⟨x, hxb, y, hyc, hxy⟩
  · exact absurd (hbcDisj 2050 (by decide) (by decide)) (by decide)
  · exact (show ¬ (∃ x ∈ ({240,264,2050,4608,16385,41988} : Finset Nat), ∃ y ∈ ({240,513,1026,2052,8448,53256} : Finset Nat), (x, y) ∈ ({(513,2050),(513,2052),(513,2560),(513,3072)} : Finset (Nat × Nat))) by decide) ⟨x, hxb, y, hyc, hxy⟩
  · exact (show ¬ (∃ x ∈ ({240,258,2056,4608,16385,41988} : Finset Nat), ∃ y ∈ ({240,260,1025,2560,8194,53256} : Finset Nat), (x, y) ∈ ({(513,2050),(513,2052),(513,2560),(513,3072)} : Finset (Nat × Nat))) by decide) ⟨x, hxb, y, hyc, hxy⟩
  · exact (show ¬ (∃ x ∈ ({240,258,2056,4608,16385,41988} : Finset Nat), ∃ y ∈ ({240,260,513,3072,8194,53256} : Finset Nat), (x, y) ∈ ({(513,2050),(513,2052),(513,2560),(513,3072)} : Finset (Nat × Nat))) by decide) ⟨x, hxb, y, hyc, hxy⟩
  · exact (show ¬ (∃ x ∈ ({240,258,2056,4608,16385,41988} : Finset Nat), ∃ y ∈ ({240,257,516,3072,8194,53256} : Finset Nat), (x, y) ∈ ({(513,2050),(513,2052),(513,2560),(513,3072)} : Finset (Nat × Nat))) by decide) ⟨x, hxb, y, hyc, hxy⟩
  · exact (show ¬ (∃ x ∈ ({240,258,2056,4608,16385,41988} : Finset Nat), ∃ y ∈ ({240,516,1025,2050,8448,53256} : Finset Nat), (x, y) ∈ ({(513,2050),(513,2052),(513,2560),(513,3072)} : Finset (Nat × Nat))) by decide) ⟨x, hxb, y, hyc, hxy⟩
  · exact (show ¬ (∃ x ∈ ({240,258,2056,4608,16385,41988} : Finset Nat), ∃ y ∈ ({240,513,1026,2052,8448,53256} : Finset Nat), (x, y) ∈ ({(513,2050),(513,2052),(513,2560),(513,3072)} : Finset (Nat × Nat))) by decide) ⟨x, hxb, y, hyc, hxy⟩
  · exact (show ¬ (∃ x ∈ ({240,520,2050,4097,16640,41988} : Finset Nat), ∃ y ∈ ({240,260,1025,2560,8194,53256} : Finset Nat), (x, y) ∈ ({(513,2050),(513,2052),(513,2560),(513,3072)} : Finset (Nat × Nat))) by decide) ⟨x, hxb, y, hyc, hxy⟩
  · exact (show ¬ (∃ x ∈ ({240,520,2050,4097,16640,41988} : Finset Nat), ∃ y ∈ ({240,260,513,3072,8194,53256} : Finset Nat), (x, y) ∈ ({(513,2050),(513,2052),(513,2560),(513,3072)} : Finset (Nat × Nat))) by decide) ⟨x, hxb, y, hyc, hxy⟩
  · exact (show ¬ (∃ x ∈ ({240,520,2050,4097,16640,41988} : Finset Nat), ∃ y ∈ ({240,257,516,3072,8194,53256} : Finset Nat), (x, y) ∈ ({(513,2050),(513,2052),(513,2560),(513,3072)} : Finset (Nat × Nat))) by decide) ⟨x, hxb, y, hyc, hxy⟩
  · exact absurd (hbcDisj 2050 (by decide) (by decide)) (by decide)
  · exact (show ¬ (∃ x ∈ ({240,520,2050,4097,16640,41988} : Finset Nat), ∃ y ∈ ({240,513,1026,2052,8448,53256} : Finset Nat), (x, y) ∈ ({(513,2050),(513,2052),(513,2560),(513,3072)} : Finset (Nat × Nat))) by decide) ⟨x, hxb, y, hyc, hxy⟩
  · exact h1 d (by simpa [listD, final1] using hdMem) ⟨F, hQ, by intro t ht; simp only [seed1, mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl; exact hdF; all_goals first | exact hbF | exact hcF | exact hQ.1 (by decide)⟩
  · exact absurd (hbcDisj 513 (by decide) (by decide)) (by decide)
  · exact h2 d (by simpa [listD, final2] using hdMem) ⟨F, hQ, by intro t ht; simp only [seed2, mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl; exact hdF; all_goals first | exact hbF | exact hcF | exact hQ.1 (by decide)⟩
  · have hmem : d ∈ final3 ∨ d ∈ final4 := by simp only [listD, final3, final4, List.mem_cons, List.not_mem_nil, or_false, mem_insert, mem_singleton] at hdMem ⊢; tauto
    rcases hmem with hd1 | hd2
    · exact h3 d hd1 ⟨F, hQ, by intro t ht; simp only [seed3, mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl; exact hdF; all_goals first | exact hbF | exact hcF | exact hQ.1 (by decide)⟩
    · exact h4 d hd2 ⟨F, hQ, by intro t ht; simp only [seed4, mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl; exact hdF; all_goals first | exact hbF | exact hcF | exact hQ.1 (by decide)⟩
  · exact absurd (hbcDisj 513 (by decide) (by decide)) (by decide)

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R2_H1_R1
