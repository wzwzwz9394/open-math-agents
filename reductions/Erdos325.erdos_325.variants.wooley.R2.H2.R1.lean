import OMAReductions.R_Erdos325_erdos_325_variants_wooley_R2

/-!
For a fixed positive integer d, restrict all three summands to cubes of numbers
whose prime divisors satisfy p^d ≤ P. If r(n) counts ordered representations,
Cauchy–Schwarz gives |S|^6 ≤ N₃(x) ∑ r(n)^2 whenever 3P^3 ≤ x.
The second moment of r counts pairs of triples with equal cube sum.
The exponent budget is 3 · 91709477 + 324871569 = 6 · 100000000.
-/

namespace OMA.R_Erdos325_erdos_325_variants_wooley_R2_H2_R1

open Finset

/-- Fixed-parameter smooth number density. -/
def H1 : Prop :=
  ∀ d : ℕ, 0 < d → ∃ A M : ℕ, ∀ P ≥ M,
    P ≤ A * ((Icc 1 P).filter fun n => ∀ p ∈ n.primeFactors, p ^ d ≤ P).card

/-- Smooth cubic sixth moment with exponent 3.24871569. -/
def H2 : Prop :=
  ∃ d B M : ℕ, 0 < d ∧ ∀ P ≥ M,
    let S := ((Icc 1 P).filter fun n => ∀ p ∈ n.primeFactors, p ^ d ≤ P)
    let T := S ×ˢ S ×ˢ S
    let cubeSum := fun t : ℕ × ℕ × ℕ => t.1 ^ 3 + t.2.1 ^ 3 + t.2.2 ^ 3
    (∑ n ∈ T.image cubeSum, (T.filter fun t => cubeSum t = n).card ^ 2) ^ 100000000 ≤ B * P ^ 324871569

lemma count_bound (S : Finset ℕ) (P x : ℕ) (hs : ∀ n ∈ S, n ≤ P)
    (hx : 3 * P ^ 3 ≤ x) :
    let T := S ×ˢ S ×ˢ S
    let cubeSum := fun t : ℕ × ℕ × ℕ => t.1 ^ 3 + t.2.1 ^ 3 + t.2.2 ^ 3
    S.card ^ 6 ≤ Erdos325.cardIsSumThreePowerBelow 3 x *
      (∑ n ∈ T.image cubeSum, (T.filter fun t => cubeSum t = n).card ^ 2) := by
  intro T cubeSum
  let U := T.image cubeSum
  let r := fun n => (T.filter fun t => cubeSum t = n).card
  have mass : ∑ n ∈ U, r n = T.card := by
    change (∑ n ∈ U, (T.filter fun t => cubeSum t = n).card) = _
    rw [sum_card_fiberwise_eq_card_filter, filter_eq_self.mpr]
    exact fun t ht => mem_image_of_mem cubeSum ht
  have bound : U.card ≤ Erdos325.cardIsSumThreePowerBelow 3 x := by
    rw [← Set.ncard_coe_finset]
    unfold Erdos325.cardIsSumThreePowerBelow
    apply Set.ncard_le_ncard _ ((Set.finite_Iic x).subset fun _ h => h.1)
    intro n hn
    obtain ⟨⟨a,b,c⟩, ht, rfl⟩ := mem_image.mp hn
    simp only [T, mem_product] at ht
    refine ⟨Set.mem_Iic.mpr ?_, a,b,c,rfl⟩
    have ha := Nat.pow_le_pow_left (hs a ht.1) 3
    have hb := Nat.pow_le_pow_left (hs b ht.2.1) 3
    have hc := Nat.pow_le_pow_left (hs c ht.2.2) 3
    change a ^ 3 + b ^ 3 + c ^ 3 ≤ x
    omega
  calc
    S.card ^ 6 = T.card ^ 2 := by simp only [T, card_product]; ring
    _ = (∑ n ∈ U, r n) ^ 2 := by rw [mass]
    _ ≤ U.card * (∑ n ∈ U, r n ^ 2) := sq_sum_le_card_mul_sum_sq (s := U) (f := r)
    _ ≤ _ := Nat.mul_le_mul_right _ bound

lemma scale (M x : ℕ) (hx : 3 * (M + 1) ^ 3 ≤ x) :
    ∃ P ≥ M, 0 < P ∧ 3 * P ^ 3 ≤ x ∧ x ≤ 24 * P ^ 3 := by
  let F := fun n : ℕ => 3 * n ^ 3 ≤ x
  let P := Nat.findGreatest F (x + M + 1)
  have h : M + 1 ≤ P := Nat.le_findGreatest (P := F) (by omega) hx
  have hp : 3 * P ^ 3 ≤ x := Nat.findGreatest_spec (P := F) (m := M+1) (by omega) hx
  have hl : P ≤ P ^ 3 := Nat.le_self_pow (by decide) _
  have hn : ¬ F (P+1) := Nat.findGreatest_is_greatest (P := F)
    (n := x + M + 1) (show P < P+1 by omega) (by omega)
  unfold F at hn
  refine ⟨P, by omega, by omega, hp, ?_⟩
  calc
    x ≤ 3 * (P+1)^3 := by omega
    _ ≤ 3 * (2*P)^3 := by gcongr; omega
    _ = _ := by ring

lemma combine (x P A B N E s a b e : ℕ) (hp : 0 < P)
    (hx : x ≤ 24 * P ^ 3) (hs : P ≤ A * s) (hc : s ^ 6 ≤ N * E)
    (he : E ^ b ≤ B * P ^ e) (hab : 3*a + e = 6*b) :
    x ^ a ≤ (24 ^ a * (A ^ (6*b) * B)) * N ^ b := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hp e)
  calc
    x ^ a * P ^ e ≤ (24 * P ^ 3) ^ a * P ^ e := by gcongr
    _ = 24 ^ a * P ^ (6*b) := by rw [mul_pow, ← pow_mul P 3 a, mul_assoc, ← pow_add, hab]
    _ ≤ 24 ^ a * (A * s) ^ (6*b) := by gcongr
    _ = 24 ^ a * (A ^ (6*b) * (s ^ 6) ^ b) := by rw [mul_pow, pow_mul s]
    _ ≤ 24 ^ a * (A ^ (6*b) * (N * E) ^ b) := by gcongr
    _ = 24 ^ a * (A ^ (6*b) * (N ^ b * E ^ b)) := by rw [mul_pow]
    _ ≤ 24 ^ a * (A ^ (6*b) * (N ^ b * (B * P ^ e))) := by gcongr
    _ = _ := by
      rw [mul_left_comm (N ^ b) B (P ^ e)]
      simp only [mul_assoc]

theorem main : H1 → H2 → OMA.R_Erdos325_erdos_325_variants_wooley_R2.H2 := by
  intro density moment
  obtain ⟨d,B,L,hd,he⟩ := moment
  obtain ⟨A,M,hs⟩ := density d hd
  let C := 24 ^ 91709477 * (A ^ (6*100000000) * B)
  refine ⟨C+1, 3 * (max M L + 1) ^ 3, Nat.succ_pos _, ?_⟩
  intro x hx
  obtain ⟨P,hP,hp,hl,hu⟩ := scale (max M L) x hx
  have hc := count_bound ((Icc 1 P).filter fun n => ∀ p ∈ n.primeFactors, p ^ d ≤ P) P x
    (fun n hn => (mem_Icc.mp (mem_filter.mp hn).1).2) hl
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.le_succ C))
  exact combine x P A B _ _ _ 91709477 100000000 324871569 hp hu
    (hs P (le_trans (le_max_left _ _) hP)) hc (he P (le_trans (le_max_right _ _) hP)) (by decide)

end OMA.R_Erdos325_erdos_325_variants_wooley_R2_H2_R1
