import OMAStatements.S_oeis_a205727

/-!
# Remove the unit endpoint before estimating prime-power correlations

For n = 2j, use k = j-1 whenever n-1 already works. On the
remaining large inputs H1 is a lower estimate for the convolution
of odd prime-power indicators, counting ordered representations.
H2 concerns only the sparse set of higher powers, independently
of additive representations. Even exponents contribute at most
sqrt(n)/2 odd squares, and the odd exponents at least three
contribute at most n^(1/3)/2 + log_3(n) * n^(1/5)/2.
The union with its reflection costs at most twice the size.
H3 is a bounded verification. The quantitative hypothesis H1
is conjectural and can be stronger than mere existence.
None of the children is claimed proved here.

Credit: @TheBeems
-/

namespace OMA.R_oeis_a205727_R2
open OMA.S_oeis_a205727

def H1 : Prop :=
  ∀ j : ℕ, 100000 ≤ 2*j → ¬ OddSemiprime (2*j-1) →
    ∃ A : Finset ℕ, 2 * Nat.sqrt (2*j) < A.card ∧
      ∀ a ∈ A, a ≤ 2*j ∧ Odd a ∧ Odd (2*j-a) ∧
        (∃ p e : ℕ, p.Prime ∧ 0 < e ∧ a = p^e) ∧
        (∃ q f : ℕ, q.Prime ∧ 0 < f ∧ 2*j-a = q^f)

def H2 : Prop :=
  ∀ n : ℕ, 100000 ≤ n →
    ∃ B : Finset ℕ, B.card ≤ Nat.sqrt n ∧
      ∀ p e : ℕ, p.Prime → 2 ≤ e → Odd (p^e) → p^e ≤ n → p^e ∈ B

def H3 : Prop :=
  ∀ j : ℕ, 2 < j → 2*j < 100000 →
    ∃ k : ℕ, k ≤ j ∧ OddSemiprime (j^2-k^2)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a205727.main := by
  intro h1 h2 h3 j hj
  by_cases edge : OddSemiprime (2*j-1)
  · refine ⟨j-1, by omega, ?_⟩
    have h : j^2 = (2*j-1) + (j-1)^2 := by
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show 1 ≤ j by omega)
      rw [ht, show 1+t-1 = t by omega, show 2*(1+t)-1 = 1+2*t by omega]
      ring
    rw [h, Nat.add_sub_cancel]
    exact edge
  by_cases small : 2*j < 100000
  · exact h3 j hj small
  obtain ⟨A, ha, hA⟩ := h1 j (by omega) edge
  obtain ⟨B, hb, hB⟩ := h2 (2*j) (by omega)
  let C := B ∪ B.image (fun b => 2*j-b)
  have hc : C.card < A.card := by
    have hu : C.card ≤ B.card + (B.image (fun b => 2*j-b)).card :=
      Finset.card_union_le _ _
    have hi : (B.image (fun b => 2*j-b)).card ≤ B.card := Finset.card_image_le
    omega
  obtain ⟨a, hmem, hout⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  obtain ⟨hle, ho, ho', ⟨p,e,hp,he,hae⟩, ⟨q,f,hq,hf,haf⟩⟩ := hA a hmem
  have he1 : e = 1 := by
    by_contra hn
    apply hout
    apply Finset.mem_union.mpr
    left
    rw [hae]
    exact hB p e hp (by omega) (hae ▸ ho) (by omega)
  have hf1 : f = 1 := by
    by_contra hn
    apply hout
    apply Finset.mem_union.mpr
    right
    exact Finset.mem_image.mpr ⟨q^f, hB q f hq (by omega) (haf ▸ ho') (by omega),
      by omega⟩
  rw [he1, pow_one] at hae
  rw [hf1, pow_one] at haf
  have hop : Odd p := hae ▸ ho
  have hoq : Odd q := haf ▸ ho'
  have ordered (u v : ℕ) (huv : u ≤ v) (hu : u.Prime) (hv : v.Prime)
      (hou : Odd u) (hov : Odd v) (hs : u+v = 2*j) :
      ∃ k : ℕ, k ≤ j ∧ OddSemiprime (j^2-k^2) := by
    let k := j-u
    have hk : k ≤ j := by dsimp [k]; omega
    have hj' : j = u+k := by dsimp [k]; omega
    have hv' : v = u+2*k := by omega
    have hsq : j^2 = u*v+k^2 := by rw [hj', hv']; ring
    exact ⟨k, hk, u, v, hu, hv, hou, hov, by rw [hsq, Nat.add_sub_cancel]⟩
  rcases le_total p q with h | h
  · exact ordered p q h hp hq hop hoq (by omega)
  · exact ordered q p h hq hp hoq hop (by omega)

end OMA.R_oeis_a205727_R2
