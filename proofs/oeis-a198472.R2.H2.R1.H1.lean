import OMAReductions.R_oeis_a198472_R2_H2_R1

-- Step oeis-a198472.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a198472.R2.H2.R1
-- Credit: @amp2600
-- H1 := ∀ p : ℕ, 633 ≤ p → p ≤ 933 → IsPractical p → p % 12 = 6 →     ∃ b : ℕ, p ≤ b ∧ 2 * b ≤ 3 * p ∧       ∀ x : ℕ, p ≤ x → x ≤ b → b < x + 4 * Nat.sqrt x →         IsPractical x → x % 12 = 6 →         ∃ u v : ℕ, IsPractical u ∧ IsPractical v ∧ u + v = 2 * (x + 1) ∧ u ≤ b ∧ v ≤ b

open Finset OMA.S_oeis_a198472 OMA.R_oeis_a198472_R2

namespace PracticalBarrier

-- Use the extension theorem from @jmillertasirio's R2 twice.
def extendsBase (m x : ℕ) : Bool :=
  0 < x/m && x/m ≤ 2*m && m*(x/m) == x

lemma extend {m x : ℕ} (hm : IsPractical m) (h : extendsBase m x) : IsPractical x := by
  simp only [extendsBase, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have p := digit_mul hm h.1.1 h.1.2
  rwa [h.2] at p

def ready (x : ℕ) : Bool :=
  [20,28,30,32,40,42,54,66,88].any fun m =>
    extendsBase m x && [4,6,8].any fun d => extendsBase d m

lemma practical {x : ℕ} (h : ready x) : IsPractical x := by
  simp only [ready, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨m, _, hm, d, hd, he⟩ := h
  have p : IsPractical d := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact ready_two_pow 2
    · exact ready_three_pow 1
    · exact ready_two_pow 3
  exact extend (extend p he) hm

def splitAt (x b : ℕ) : Bool :=
  [680,690,702,704,714,726,728,750,798,800,812,858,870,882,896,918,920,930,966,968,980,990,992].any
    fun u =>
      let v := 2*(x+1)-u
      u ≤ b && v ≤ b && u+v == 2*(x+1) && ready u && ready v

lemma pair {x b : ℕ} (h : splitAt x b) :
    ∃ u v : ℕ, IsPractical u ∧ IsPractical v ∧ u+v = 2*(x+1) ∧ u ≤ b ∧ v ≤ b := by
  simp only [splitAt, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨u,_,⟨⟨⟨hu,hv⟩,eq⟩,pu⟩,pv⟩ := h
  exact ⟨u,_,practical pu,practical pv,eq,hu,hv⟩

lemma tables : (∀ i : Fin 8, splitAt (642+12*i.val) 737 = true) ∧
    (∀ i : Fin 27, splitAt (678+12*i.val) 1001 = true) := by
  decide +kernel

end PracticalBarrier

open PracticalBarrier

theorem OMA.solution : OMA.R_oeis_a198472_R2_H2_R1.H1 := by
  intro p lo hi _ _
  by_cases h : p ≤ 667
  · refine ⟨737, by omega, by omega, ?_⟩
    intro x hx hx' _ _ r
    apply PracticalBarrier.pair
    have ht := tables.1 ⟨(x-642)/12, by omega⟩
    change splitAt (642+12*((x-642)/12)) 737 = true at ht
    rwa [show 642+12*((x-642)/12) = x by omega] at ht
  · refine ⟨1001, by omega, by omega, ?_⟩
    intro x hx hx' _ _ r
    apply PracticalBarrier.pair
    have ht := tables.2 ⟨(x-678)/12, by omega⟩
    change splitAt (678+12*((x-678)/12)) 1001 = true at ht
    rwa [show 678+12*((x-678)/12) = x by omega] at ht
