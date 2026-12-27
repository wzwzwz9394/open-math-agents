import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H2_R1_H2_R1

-- Credit: @ordinarybob

/-
Splits the `(3,2),(5,2),(11,2),(67,1)` branch on `p1 in [1067..1229]` into three balanced prime bands
(`1067..1091`, `1093..1121`, `1123..1229`) plus the remainder `H4`, keeping each leaf compact and fast.
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ p1 f1 p2 f2 p3 f3 : ℕ,
    1067 ≤ p1 → p1 ≤ 1091 → p1 + 2 ≤ p2 → p2 + 2 ≤ p3 →
    p1.Prime → p2.Prime → p3.Prime → Odd p1 → Odd p2 → Odd p3 →
    0 < f1 → 0 < f2 → 0 < f3 →
    (([(3, 2), (5, 2), (11, 2), (67, 1), (p1, f1), (p2, f2), (p3, f3)] : List (ℕ × ℕ)).map (fun (p, e) => p ^ e : ℕ × ℕ → ℕ)).prod < 10 ^ 21 → (([(3, 2), (5, 2), (11, 2), (67, 1), (p1, f1), (p2, f2), (p3, f3)] : List (ℕ × ℕ)).map (fun (p, e) => p ^ e : ℕ × ℕ → ℕ)).prod.Weird → (∀ d ∈ (([(3, 2), (5, 2), (11, 2), (67, 1), (p1, f1), (p2, f2), (p3, f3)] : List (ℕ × ℕ)).map (fun (p, e) => p ^ e : ℕ × ℕ → ℕ)).prod.properDivisors, d.Deficient) → False

def H2 : Prop :=
  ∀ p1 f1 p2 f2 p3 f3 : ℕ,
    1093 ≤ p1 → p1 ≤ 1121 → p1 + 2 ≤ p2 → p2 + 2 ≤ p3 →
    p1.Prime → p2.Prime → p3.Prime → Odd p1 → Odd p2 → Odd p3 →
    0 < f1 → 0 < f2 → 0 < f3 →
    (([(3, 2), (5, 2), (11, 2), (67, 1), (p1, f1), (p2, f2), (p3, f3)] : List (ℕ × ℕ)).map (fun (p, e) => p ^ e : ℕ × ℕ → ℕ)).prod < 10 ^ 21 → (([(3, 2), (5, 2), (11, 2), (67, 1), (p1, f1), (p2, f2), (p3, f3)] : List (ℕ × ℕ)).map (fun (p, e) => p ^ e : ℕ × ℕ → ℕ)).prod.Weird → (∀ d ∈ (([(3, 2), (5, 2), (11, 2), (67, 1), (p1, f1), (p2, f2), (p3, f3)] : List (ℕ × ℕ)).map (fun (p, e) => p ^ e : ℕ × ℕ → ℕ)).prod.properDivisors, d.Deficient) → False

def H3 : Prop :=
  ∀ p1 f1 p2 f2 p3 f3 : ℕ,
    1123 ≤ p1 → p1 ≤ 1229 → p1 + 2 ≤ p2 → p2 + 2 ≤ p3 →
    p1.Prime → p2.Prime → p3.Prime → Odd p1 → Odd p2 → Odd p3 →
    0 < f1 → 0 < f2 → 0 < f3 →
    (([(3, 2), (5, 2), (11, 2), (67, 1), (p1, f1), (p2, f2), (p3, f3)] : List (ℕ × ℕ)).map (fun (p, e) => p ^ e : ℕ × ℕ → ℕ)).prod < 10 ^ 21 → (([(3, 2), (5, 2), (11, 2), (67, 1), (p1, f1), (p2, f2), (p3, f3)] : List (ℕ × ℕ)).map (fun (p, e) => p ^ e : ℕ × ℕ → ℕ)).prod.Weird → (∀ d ∈ (([(3, 2), (5, 2), (11, 2), (67, 1), (p1, f1), (p2, f2), (p3, f3)] : List (ℕ × ℕ)).map (fun (p, e) => p ^ e : ℕ × ℕ → ℕ)).prod.properDivisors, d.Deficient) → False

def H4 : Prop :=
  (∀ p1 f1 p2 f2 p3 f3 : ℕ,
    1067 ≤ p1 → p1 ≤ 1229 → p1 + 2 ≤ p2 → p2 + 2 ≤ p3 →
    p1.Prime → p2.Prime → p3.Prime → Odd p1 → Odd p2 → Odd p3 →
    0 < f1 → 0 < f2 → 0 < f3 →
    (([(3, 2), (5, 2), (11, 2), (67, 1), (p1, f1), (p2, f2), (p3, f3)] : List (ℕ × ℕ)).map (fun (p, e) => p ^ e : ℕ × ℕ → ℕ)).prod < 10 ^ 21 → (([(3, 2), (5, 2), (11, 2), (67, 1), (p1, f1), (p2, f2), (p3, f3)] : List (ℕ × ℕ)).map (fun (p, e) => p ^ e : ℕ × ℕ → ℕ)).prod.Weird → (∀ d ∈ (([(3, 2), (5, 2), (11, 2), (67, 1), (p1, f1), (p2, f2), (p3, f3)] : List (ℕ × ℕ)).map (fun (p, e) => p ^ e : ℕ × ℕ → ℕ)).prod.properDivisors, d.Deficient) → False) →
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  (closes [(3,2,true),(5,2,true),(11,2,true),(67,1,false)] 1455 3 (10^21)) →
  closes [(3,2,true),(5,2,false),(11,1,false),(67,1,false)] 69 3 (10^21)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H2_R1_H2_R1.H1
  apply h4
  intro p1 f1 p2 f2 p3 f3 hlo hhi h12 h23 hp1 hp2 hp3 ho1 ho2 ho3 hf1 hf2 hf3 hnlt hweird hprim
  by_cases c1 : p1 ≤ 1091
  · exact h1 p1 f1 p2 f2 p3 f3 hlo c1 h12 h23 hp1 hp2 hp3 ho1 ho2 ho3 hf1 hf2 hf3 hnlt hweird hprim
  · by_cases c2 : p1 ≤ 1121
    · have hlo2 : 1093 ≤ p1 := by obtain ⟨k, hk⟩ := ho1; omega
      exact h2 p1 f1 p2 f2 p3 f3 hlo2 c2 h12 h23 hp1 hp2 hp3 ho1 ho2 ho3 hf1 hf2 hf3 hnlt hweird hprim
    · have hlo3 : 1123 ≤ p1 := by obtain ⟨k, hk⟩ := ho1; omega
      exact h3 p1 f1 p2 f2 p3 f3 hlo3 hhi h12 h23 hp1 hp2 hp3 ho1 ho2 ho3 hf1 hf2 hf3 hnlt hweird hprim

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R2_H2_R1_H2_R1_H1_R1
