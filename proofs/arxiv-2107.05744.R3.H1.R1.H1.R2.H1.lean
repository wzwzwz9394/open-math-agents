import OMAReductions.R_arxiv_2107_05744_R3_H1_R1_H1_R2

-- Step arxiv-2107.05744.R3.H1.R1.H1.R2.H1: hypothesis H1 of reduction arxiv-2107.05744.R3.H1.R1.H1.R2
-- Credit: @ordinarybob
-- H1 := ∀ (q : ℕ) [Fact q.Prime], 11 ≤ q → q < 17 →     ∀ S : Finset (GroupPoints q), S.card = q → IsSidon S →       ∀ a b : ZMod q, (a ≠ 0 ∨ b ≠ 0) →         (S.offDiag.filter fun p => a * p.1.1 + b * p.1.2 = a * p.2.1 + b * p.2.2).card ≠ 4

namespace OMA.Proof_arxiv_2107_05744_R3_H1_R1_H1_R2_H1

open Finset OMA.S_arxiv_2107_05744 OMA.R_arxiv_2107_05744_R3_H1_R1_H1_R2

section AffineInvariance

variable {q : ℕ} [Fact q.Prime]

private lemma affine_inj {L : GroupPoints q →+ GroupPoints q} (hL : Function.Injective L)
    (t : GroupPoints q) : Function.Injective (fun p : GroupPoints q => L p + t) := by
  intro x y h
  exact hL (add_right_cancel h)

private lemma affine_sidon {S : Finset (GroupPoints q)} (hS : IsSidon S)
    {L : GroupPoints q →+ GroupPoints q} (hL : Function.Injective L) (t : GroupPoints q) :
    IsSidon (S.image fun p => L p + t) := by
  intro x hx y hy z hz w hw heq
  obtain ⟨x', hx', rfl⟩ := mem_image.mp hx
  obtain ⟨y', hy', rfl⟩ := mem_image.mp hy
  obtain ⟨z', hz', rfl⟩ := mem_image.mp hz
  obtain ⟨w', hw', rfl⟩ := mem_image.mp hw
  have hLxy : L (x' + y') = L (z' + w') := by
    have h1 : L x' + L y' + (t + t) = L z' + L w' + (t + t) := by
      calc
        L x' + L y' + (t + t) = (L x' + t) + (L y' + t) := by abel
        _ = (L z' + t) + (L w' + t) := heq
        _ = L z' + L w' + (t + t) := by abel
    simpa [map_add] using add_right_cancel h1
  rcases hS x' hx' y' hy' z' hz' w' hw' (hL hLxy) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

private lemma reduce_to_first_coord {S : Finset (GroupPoints q)}
    (hcard : S.card = q) (hS : IsSidon S) {a b : ZMod q} (hab : a ≠ 0 ∨ b ≠ 0)
    (h4 : (S.offDiag.filter fun p => a * p.1.1 + b * p.1.2 = a * p.2.1 + b * p.2.2).card = 4) :
    ∃ T : Finset (GroupPoints q), T.card = q ∧ IsSidon T ∧
      (T.offDiag.filter fun p => p.1.1 = p.2.1).card = 4 := by
  have hL_exists : ∃ L : GroupPoints q →+ GroupPoints q,
      Function.Injective L ∧ ∀ z : GroupPoints q, (L z).1 = a * z.1 + b * z.2 := by
    rcases hab with ha | hb
    · let L : GroupPoints q →+ GroupPoints q :=
        { toFun := fun z => (a * z.1 + b * z.2, z.2)
          map_zero' := by simp
          map_add' := fun x y => by
            apply Prod.ext
            · simp; ring
            · simp }
      refine ⟨L, ?_, fun _ => rfl⟩
      intro x y h
      have h2 : x.2 = y.2 := by simpa [L] using congrArg Prod.snd h
      have h1 : a * x.1 + b * x.2 = a * y.1 + b * y.2 := by simpa [L] using congrArg Prod.fst h
      rw [h2] at h1
      exact Prod.ext (mul_left_cancel₀ ha (add_right_cancel h1)) h2
    · let L : GroupPoints q →+ GroupPoints q :=
        { toFun := fun z => (a * z.1 + b * z.2, z.1)
          map_zero' := by simp
          map_add' := fun x y => by
            apply Prod.ext
            · simp; ring
            · simp }
      refine ⟨L, ?_, fun _ => rfl⟩
      intro x y h
      have h1 : x.1 = y.1 := by simpa [L] using congrArg Prod.snd h
      have h2 : a * x.1 + b * x.2 = a * y.1 + b * y.2 := by simpa [L] using congrArg Prod.fst h
      rw [h1] at h2
      exact Prod.ext h1 (mul_left_cancel₀ hb (add_left_cancel h2))
  obtain ⟨L, hLinj, hLfst⟩ := hL_exists
  refine ⟨S.image L, ?_, ?_, ?_⟩
  · rw [card_image_of_injective _ hLinj, hcard]
  · simpa using affine_sidon hS hLinj 0
  · rw [← h4]
    symm
    apply card_bij (fun p _ => (L p.1, L p.2))
    · intro p hp
      obtain ⟨hpo, hpe⟩ := mem_filter.mp hp
      obtain ⟨hp1, hp2, hne⟩ := mem_offDiag.mp hpo
      refine mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_image_of_mem _ hp1, mem_image_of_mem _ hp2,
        fun h => hne (hLinj h)⟩, ?_⟩
      simpa [hLfst] using hpe
    · intro p1 _ p2 _ heq
      exact Prod.ext (hLinj (congrArg Prod.fst heq)) (hLinj (congrArg Prod.snd heq))
    · rintro ⟨r1, r2⟩ hr
      obtain ⟨hro, hre⟩ := mem_filter.mp hr
      obtain ⟨hr1, hr2, hne⟩ := mem_offDiag.mp hro
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hr1
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hr2
      refine ⟨(x, y), mem_filter.mpr ⟨mem_offDiag.mpr ⟨hx, hy, fun h => hne (congrArg L h)⟩, ?_⟩, rfl⟩
      simpa [hLfst] using hre

private def vaff (α β γ δ ε : ZMod q) (p : GroupPoints q) : GroupPoints q :=
  (α * p.1 + β, γ * p.2 + δ * p.1 + ε)

private lemma vaff_inj {α β γ δ ε : ZMod q} (hα : α ≠ 0) (hγ : γ ≠ 0) :
    Function.Injective (vaff α β γ δ ε) := by
  intro x y h
  have h1 : α * x.1 + β = α * y.1 + β := congrArg Prod.fst h
  have hx1 : x.1 = y.1 := mul_left_cancel₀ hα (add_right_cancel h1)
  have h2 : γ * x.2 + δ * x.1 + ε = γ * y.2 + δ * y.1 + ε := congrArg Prod.snd h
  rw [hx1] at h2
  have hx2 : x.2 = y.2 := mul_left_cancel₀ hγ (add_right_cancel (add_right_cancel h2))
  exact Prod.ext hx1 hx2

private lemma vaff_sidon {S : Finset (GroupPoints q)} (hS : IsSidon S)
    {α β γ δ ε : ZMod q} (hα : α ≠ 0) (hγ : γ ≠ 0) :
    IsSidon (S.image (vaff α β γ δ ε)) := by
  let L : GroupPoints q →+ GroupPoints q :=
    { toFun := fun p => (α * p.1, γ * p.2 + δ * p.1)
      map_zero' := by simp
      map_add' := fun x y => by apply Prod.ext <;> simp <;> ring }
  have hLinj : Function.Injective L := by
    intro x y h
    have hx1 : x.1 = y.1 := mul_left_cancel₀ hα (congrArg Prod.fst h)
    have h2 : γ * x.2 + δ * x.1 = γ * y.2 + δ * y.1 := congrArg Prod.snd h
    rw [hx1] at h2
    exact Prod.ext hx1 (mul_left_cancel₀ hγ (add_right_cancel h2))
  have hfun : (fun p => L p + (β, ε)) = vaff α β γ δ ε := by
    funext p
    rfl
  rw [← hfun]
  exact affine_sidon hS hLinj (β, ε)

private def col {q : ℕ} (S : Finset (GroupPoints q)) (c : ZMod q) : Finset (GroupPoints q) :=
  S.filter fun x => x.1 = c

private def colSum {q : ℕ} (S : Finset (GroupPoints q)) (c : ZMod q) : ZMod q :=
  ∑ p ∈ col S c, p.2

private lemma col_vaff_card {S : Finset (GroupPoints q)} {α β γ δ ε : ZMod q}
    (hα : α ≠ 0) (hγ : γ ≠ 0) (c : ZMod q) :
    (col (S.image (vaff α β γ δ ε)) (α * c + β)).card = (col S c).card := by
  symm
  apply card_bij (fun p _ => vaff α β γ δ ε p)
  · intro p hp
    obtain ⟨hpS, hpc⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨mem_image_of_mem _ hpS, ?_⟩
    simp [vaff, hpc]
  · intro p1 _ p2 _ h
    exact vaff_inj hα hγ h
  · intro r hr
    obtain ⟨hrI, hrc⟩ := mem_filter.mp hr
    obtain ⟨p, hpS, rfl⟩ := mem_image.mp hrI
    refine ⟨p, mem_filter.mpr ⟨hpS, ?_⟩, rfl⟩
    exact mul_left_cancel₀ hα (add_right_cancel hrc)

private lemma vaff_offDiag_card {S : Finset (GroupPoints q)} {α β γ δ ε : ZMod q}
    (hα : α ≠ 0) (hγ : γ ≠ 0) :
    ((S.image (vaff α β γ δ ε)).offDiag.filter fun p => p.1.1 = p.2.1).card =
      (S.offDiag.filter fun p => p.1.1 = p.2.1).card := by
  symm
  apply card_bij (fun p _ => (vaff α β γ δ ε p.1, vaff α β γ δ ε p.2))
  · intro p hp
    obtain ⟨hpo, hpe⟩ := mem_filter.mp hp
    obtain ⟨hp1, hp2, hne⟩ := mem_offDiag.mp hpo
    refine mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_image_of_mem _ hp1, mem_image_of_mem _ hp2,
      fun h => hne (vaff_inj hα hγ h)⟩, ?_⟩
    simp [vaff, hpe]
  · intro p1 _ p2 _ h
    exact Prod.ext (vaff_inj hα hγ (congrArg Prod.fst h)) (vaff_inj hα hγ (congrArg Prod.snd h))
  · rintro ⟨r1, r2⟩ hr
    obtain ⟨hro, hre⟩ := mem_filter.mp hr
    obtain ⟨hr1, hr2, hne⟩ := mem_offDiag.mp hro
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hr1
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hr2
    refine ⟨(x, y), mem_filter.mpr ⟨mem_offDiag.mpr ⟨hx, hy, fun h => hne (congrArg (vaff α β γ δ ε) h)⟩, ?_⟩, rfl⟩
    exact mul_left_cancel₀ hα (add_right_cancel hre)

end AffineInvariance

section ColumnStructure

variable {q : ℕ} [Fact q.Prime]

private lemma sum_col_card (S : Finset (GroupPoints q)) :
    ∑ c : ZMod q, (col S c).card = S.card := by
  simpa [col] using (card_eq_sum_card_fiberwise (f := Prod.fst) (s := S) (t := univ)
    (fun _ _ => mem_univ _)).symm

private lemma sum_col_offDiag (S : Finset (GroupPoints q)) :
    ∑ c : ZMod q, (col S c).card * ((col S c).card - 1) =
      (S.offDiag.filter fun p => p.1.1 = p.2.1).card := by
  have hbi : (S.offDiag.filter fun p => p.1.1 = p.2.1) =
      (univ : Finset (ZMod q)).biUnion (fun c => (col S c).offDiag) := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_offDiag, mem_biUnion, mem_univ, true_and, col]
    constructor
    · rintro ⟨⟨hx, hy, hne⟩, hxy⟩
      exact ⟨x.1, ⟨hx, rfl⟩, ⟨hy, hxy.symm⟩, hne⟩
    · rintro ⟨c, ⟨hx, hxc⟩, ⟨hy, hyc⟩, hne⟩
      exact ⟨⟨hx, hy, hne⟩, hxc.trans hyc.symm⟩
  have hdisj : Set.PairwiseDisjoint (↑(univ : Finset (ZMod q))) (fun c => (col S c).offDiag) := by
    intro c1 _ c2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (mem_filter.mp (mem_offDiag.mp hp1).1).2
    have h2 := (mem_filter.mp (mem_offDiag.mp hp2).1).2
    exact hne (h1.symm.trans h2)
  rw [hbi, card_biUnion hdisj]
  apply sum_congr rfl
  intro c _
  rw [offDiag_card]
  cases h : (col S c).card with
  | zero => simp
  | succ n =>
    have hm : (n + 1) * (n + 1) - (n + 1) = (n + 1) * n := by
      rw [Nat.mul_succ, Nat.add_sub_cancel]
    simpa using hm.symm

private lemma column_profile {S : Finset (GroupPoints q)}
    (hcard : S.card = q)
    (h4 : (S.offDiag.filter fun p => p.1.1 = p.2.1).card = 4) :
    ∃ c1 c2 e1 e2 : ZMod q,
      c1 ≠ c2 ∧ e1 ≠ e2 ∧ e1 ≠ c1 ∧ e1 ≠ c2 ∧ e2 ≠ c1 ∧ e2 ≠ c2 ∧
      (∀ c : ZMod q,
        (col S c).card = if c = c1 ∨ c = c2 then 2 else if c = e1 ∨ c = e2 then 0 else 1) := by
  have hle : ∀ c : ZMod q, (col S c).card ≤ 2 := fun c => thin_column (f := Prod.fst) h4 c
  let S2 := (univ : Finset (ZMod q)).filter fun c => (col S c).card = 2
  let S0 := (univ : Finset (ZMod q)).filter fun c => (col S c).card = 0
  have hS2_sum : ∑ c : ZMod q, (col S c).card * ((col S c).card - 1) = 2 * S2.card := by
    have hterm : ∀ c : ZMod q, (col S c).card * ((col S c).card - 1) =
        if (col S c).card = 2 then 2 else 0 := by
      intro c
      have hc := hle c
      interval_cases (col S c).card <;> decide
    simp only [hterm, sum_ite, sum_const, smul_eq_mul, S2]
    ring
  have hS2_card : S2.card = 2 := by
    have h := (sum_col_offDiag S).trans h4
    rw [hS2_sum] at h
    omega
  have hS0_card : S0.card = 2 := by
    have hsum1 : ∑ c : ZMod q, ((col S c).card + if (col S c).card = 0 then 1 else 0) =
        ∑ c : ZMod q, (1 + if (col S c).card = 2 then 1 else 0) := by
      apply sum_congr rfl
      intro c _
      have hc := hle c
      interval_cases (col S c).card <;> decide
    rw [sum_add_distrib, sum_add_distrib, sum_col_card, hcard] at hsum1
    have hu : (univ : Finset (ZMod q)).card = q := by simp [ZMod.card]
    simp only [sum_ite, sum_const, smul_eq_mul, mul_one, hu] at hsum1
    change q + S0.card = q + S2.card at hsum1
    omega
  obtain ⟨c1, c2, hcne, hS2eq⟩ := card_eq_two.mp hS2_card
  obtain ⟨e1, e2, hene, hS0eq⟩ := card_eq_two.mp hS0_card
  have h2iff : ∀ c : ZMod q, (col S c).card = 2 ↔ c = c1 ∨ c = c2 := by
    intro c
    have hm : c ∈ S2 ↔ c ∈ ({c1, c2} : Finset (ZMod q)) := by rw [hS2eq]
    simpa [S2] using hm
  have h0iff : ∀ c : ZMod q, (col S c).card = 0 ↔ c = e1 ∨ c = e2 := by
    intro c
    have hm : c ∈ S0 ↔ c ∈ ({e1, e2} : Finset (ZMod q)) := by rw [hS0eq]
    simpa [S0] using hm
  have hc1_2 : (col S c1).card = 2 := (h2iff c1).mpr (Or.inl rfl)
  have hc2_2 : (col S c2).card = 2 := (h2iff c2).mpr (Or.inr rfl)
  have he1_0 : (col S e1).card = 0 := (h0iff e1).mpr (Or.inl rfl)
  have he2_0 : (col S e2).card = 0 := (h0iff e2).mpr (Or.inr rfl)
  have he1c1 : e1 ≠ c1 := fun h => by rw [h] at he1_0; omega
  have he1c2 : e1 ≠ c2 := fun h => by rw [h] at he1_0; omega
  have he2c1 : e2 ≠ c1 := fun h => by rw [h] at he2_0; omega
  have he2c2 : e2 ≠ c2 := fun h => by rw [h] at he2_0; omega
  refine ⟨c1, c2, e1, e2, hcne, hene, he1c1, he1c2, he2c1, he2c2, fun c => ?_⟩
  have hc := hle c
  by_cases h2 : c = c1 ∨ c = c2
  · rw [if_pos h2]
    exact (h2iff c).mpr h2
  · rw [if_neg h2]
    by_cases h0 : c = e1 ∨ c = e2
    · rw [if_pos h0]
      exact (h0iff c).mpr h0
    · rw [if_neg h0]
      have hn2 : (col S c).card ≠ 2 := fun h => h2 ((h2iff c).mp h)
      have hn0 : (col S c).card ≠ 0 := fun h => h0 ((h0iff c).mp h)
      omega

private lemma col_diff_card_le {S : Finset (GroupPoints q)} (hS : IsSidon S)
    {dx : ZMod q} (hdx : dx ≠ 0) :
    ∑ x : ZMod q, (col S x).card * (col S (x - dx)).card ≤ q := by
  let P := (S ×ˢ S).filter fun p : GroupPoints q × GroupPoints q => p.1.1 - p.2.1 = dx
  have hPbi : P = (univ : Finset (ZMod q)).biUnion (fun x => col S x ×ˢ col S (x - dx)) := by
    ext ⟨u, v⟩
    simp only [P, mem_filter, mem_product, mem_biUnion, mem_univ, true_and, col]
    constructor
    · rintro ⟨⟨hu, hv⟩, hsub⟩
      refine ⟨u.1, ⟨hu, rfl⟩, ⟨hv, ?_⟩⟩
      exact eq_sub_of_add_eq (by linear_combination -hsub)
    · rintro ⟨x, ⟨hu, hux⟩, ⟨hv, hvx⟩⟩
      refine ⟨⟨hu, hv⟩, ?_⟩
      rw [hux, hvx]
      ring
  have hPdisj : Set.PairwiseDisjoint (↑(univ : Finset (ZMod q)))
      (fun x => col S x ×ˢ col S (x - dx)) := by
    intro x1 _ x2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (mem_filter.mp (mem_product.mp hp1).1).2
    have h2 := (mem_filter.mp (mem_product.mp hp2).1).2
    exact hne (h1.symm.trans h2)
  have hPcard : P.card = ∑ x : ZMod q, (col S x).card * (col S (x - dx)).card := by
    rw [hPbi, card_biUnion hPdisj]
    apply sum_congr rfl
    intro x _
    exact card_product _ _
  have hPsub : P ⊆ S.offDiag := by
    intro p hp
    obtain ⟨hmem, hsub⟩ := mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := mem_product.mp hmem
    refine mem_offDiag.mpr ⟨hp1, hp2, fun h => hdx ?_⟩
    rw [← hsub, h, sub_self]
  have hinj : Set.InjOn (fun p : GroupPoints q × GroupPoints q => p.1.2 - p.2.2) ↑P := by
    intro p1 hp1 p2 hp2 heq
    have h1 := (mem_filter.mp hp1).2
    have h2 := (mem_filter.mp hp2).2
    have hdiff : p1.1 - p1.2 = p2.1 - p2.2 := Prod.ext (h1.trans h2.symm) heq
    exact diff_inj hS (hPsub hp1) (hPsub hp2) hdiff
  rw [← hPcard, ← card_image_of_injOn hinj]
  calc
    (P.image fun p => p.1.2 - p.2.2).card ≤ (univ : Finset (ZMod q)).card := card_le_univ _
    _ = q := by simp [ZMod.card]

private lemma sum_zmod_eq_zero (h2 : (2 : ZMod q) ≠ 0) : ∑ t : ZMod q, t = 0 := by
  have hneg : ∑ t : ZMod q, (-t) = ∑ t : ZMod q, t :=
    Equiv.sum_comp (Equiv.neg (ZMod q)) (fun t => t)
  have hdouble : (2 : ZMod q) * (∑ t : ZMod q, t) = 0 := by
    calc
      (2 : ZMod q) * (∑ t : ZMod q, t) = (∑ t : ZMod q, t) + (∑ t : ZMod q, (-t)) := by
        rw [hneg, two_mul]
      _ = ∑ t : ZMod q, (t + (-t)) := by rw [← sum_add_distrib]
      _ = 0 := by simp
  exact (mul_eq_zero.mp hdouble).resolve_left h2

private lemma first_moment_eq_zero {S : Finset (GroupPoints q)} (hS : IsSidon S)
    (h2 : (2 : ZMod q) ≠ 0) {dx : ZMod q} (hdx : dx ≠ 0)
    (hfull : ∑ x : ZMod q, (col S x).card * (col S (x - dx)).card = q) :
    ∑ x : ZMod q, colSum S x *
      (((col S (x - dx)).card : ZMod q) - ((col S (x + dx)).card : ZMod q)) = 0 := by
  let P := (S ×ˢ S).filter fun p : GroupPoints q × GroupPoints q => p.1.1 - p.2.1 = dx
  have hPbi : P = (univ : Finset (ZMod q)).biUnion (fun x => col S x ×ˢ col S (x - dx)) := by
    ext ⟨u, v⟩
    simp only [P, mem_filter, mem_product, mem_biUnion, mem_univ, true_and, col]
    constructor
    · rintro ⟨⟨hu, hv⟩, hsub⟩
      refine ⟨u.1, ⟨hu, rfl⟩, ⟨hv, ?_⟩⟩
      exact eq_sub_of_add_eq (by linear_combination -hsub)
    · rintro ⟨x, ⟨hu, hux⟩, ⟨hv, hvx⟩⟩
      refine ⟨⟨hu, hv⟩, ?_⟩
      rw [hux, hvx]
      ring
  have hPdisj : Set.PairwiseDisjoint (↑(univ : Finset (ZMod q)))
      (fun x => col S x ×ˢ col S (x - dx)) := by
    intro x1 _ x2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (mem_filter.mp (mem_product.mp hp1).1).2
    have h2' := (mem_filter.mp (mem_product.mp hp2).1).2
    exact hne (h1.symm.trans h2')
  have hPcard : P.card = q := by
    rw [hPbi, card_biUnion hPdisj]
    calc
      ∑ x : ZMod q, (col S x ×ˢ col S (x - dx)).card
        = ∑ x : ZMod q, (col S x).card * (col S (x - dx)).card := by
            apply sum_congr rfl; intro x _; exact card_product _ _
      _ = q := hfull
  have hPsub : P ⊆ S.offDiag := by
    intro p hp
    obtain ⟨hmem, hsub⟩ := mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := mem_product.mp hmem
    refine mem_offDiag.mpr ⟨hp1, hp2, fun h => hdx ?_⟩
    rw [← hsub, h, sub_self]
  have hinj : Set.InjOn (fun p : GroupPoints q × GroupPoints q => p.1.2 - p.2.2) ↑P := by
    intro p1 hp1 p2 hp2 heq
    have h1 := (mem_filter.mp hp1).2
    have h2' := (mem_filter.mp hp2).2
    exact diff_inj hS (hPsub hp1) (hPsub hp2) (Prod.ext (h1.trans h2'.symm) heq)
  have himg_univ : P.image (fun p => p.1.2 - p.2.2) = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn hinj, hPcard, ZMod.card]
  have hsumP_zero : ∑ p ∈ P, (p.1.2 - p.2.2) = 0 := by
    have h := sum_image (f := fun t : ZMod q => t) (g := fun p : GroupPoints q × GroupPoints q => p.1.2 - p.2.2)
      (s := P) (fun a ha b hb hab => hinj ha hb hab)
    rw [himg_univ, sum_zmod_eq_zero h2] at h
    exact h.symm
  have hsumP_expand : ∑ p ∈ P, (p.1.2 - p.2.2) =
      (∑ x : ZMod q, colSum S x * ((col S (x - dx)).card : ZMod q)) -
      (∑ x : ZMod q, ((col S x).card : ZMod q) * colSum S (x - dx)) := by
    rw [hPbi, sum_biUnion hPdisj, ← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    rw [sum_product]
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, colSum]
    rw [← mul_sum]
    ring
  have hshift : ∑ x : ZMod q, ((col S x).card : ZMod q) * colSum S (x - dx) =
      ∑ x : ZMod q, colSum S x * ((col S (x + dx)).card : ZMod q) := by
    have h := Equiv.sum_comp (Equiv.addRight dx)
      (fun x : ZMod q => ((col S x).card : ZMod q) * colSum S (x - dx))
    rw [← h]
    apply sum_congr rfl
    intro x _
    simp [mul_comm]
  rw [hsumP_expand, hshift, ← sum_sub_distrib] at hsumP_zero
  simpa [mul_sub] using hsumP_zero

end ColumnStructure

section Normalization

variable {q : ℕ} [Fact q.Prime]

private lemma normalize_cols_01 {S : Finset (GroupPoints q)}
    (hcard : S.card = q) (hS : IsSidon S)
    (h4 : (S.offDiag.filter fun p => p.1.1 = p.2.1).card = 4) :
    ∃ T : Finset (GroupPoints q), ∃ d1 e1 e2 : ZMod q,
      T.card = q ∧ IsSidon T ∧
      e1 ≠ e2 ∧ e1 ≠ 0 ∧ e1 ≠ 1 ∧ e2 ≠ 0 ∧ e2 ≠ 1 ∧
      d1 ≠ 0 ∧ d1 ≠ 1 ∧ d1 ≠ -1 ∧
      (0, 0) ∈ T ∧ (0, 1) ∈ T ∧ (1, 0) ∈ T ∧ (1, d1) ∈ T ∧
      (∀ c : ZMod q,
        (col T c).card = if c = 0 ∨ c = 1 then 2 else if c = e1 ∨ c = e2 then 0 else 1) := by
  obtain ⟨c1, c2, e1₀, e2₀, hcne, _, _, _, _, _, hprof₀⟩ := column_profile hcard h4
  -- Step A: map c1 -> 0, c2 -> 1
  have hdiff_ne : c2 - c1 ≠ 0 := sub_ne_zero.mpr hcne.symm
  let α1 : ZMod q := (c2 - c1)⁻¹
  have hα1 : α1 ≠ 0 := inv_ne_zero hdiff_ne
  let β1 : ZMod q := -(α1 * c1)
  let S1 := S.image (vaff α1 β1 1 0 0)
  have hS1_card : S1.card = q := by rw [card_image_of_injective _ (vaff_inj hα1 one_ne_zero), hcard]
  have hS1_sid : IsSidon S1 := vaff_sidon hS hα1 one_ne_zero
  have hS1_4 : (S1.offDiag.filter fun p => p.1.1 = p.2.1).card = 4 := by
    rw [vaff_offDiag_card hα1 one_ne_zero, h4]
  have hS1_c0 : (col S1 0).card = 2 := by
    have h0 : α1 * c1 + β1 = 0 := by simp [β1]
    rw [← h0, col_vaff_card hα1 one_ne_zero, hprof₀]
    simp
  have hS1_c1 : (col S1 1).card = 2 := by
    have h1 : α1 * c2 + β1 = 1 := by
      calc
        α1 * c2 + β1 = (c2 - c1)⁻¹ * (c2 - c1) := by simp [α1, β1]; ring
        _ = 1 := inv_mul_cancel₀ hdiff_ne
    rw [← h1, col_vaff_card hα1 one_ne_zero, hprof₀]
    simp
  -- Step B: normalize column 0 to {(0, 0), (0, 1)}
  obtain ⟨p0, q0, hpq0, hcol0⟩ := card_eq_two.mp hS1_c0
  have hp0m : p0 ∈ col S1 0 := by rw [hcol0]; simp
  have hq0m : q0 ∈ col S1 0 := by rw [hcol0]; simp
  have hp0S : p0 ∈ S1 := (mem_filter.mp hp0m).1
  have hq0S : q0 ∈ S1 := (mem_filter.mp hq0m).1
  have hp0x : p0.1 = 0 := (mem_filter.mp hp0m).2
  have hq0x : q0.1 = 0 := (mem_filter.mp hq0m).2
  have hy0ne : q0.2 - p0.2 ≠ 0 := by
    intro h
    exact hpq0 (Prod.ext (hp0x.trans hq0x.symm) (sub_eq_zero.mp h).symm)
  let γ2 : ZMod q := (q0.2 - p0.2)⁻¹
  have hγ2 : γ2 ≠ 0 := inv_ne_zero hy0ne
  let ε2 : ZMod q := -(γ2 * p0.2)
  let S2 := S1.image (vaff 1 0 γ2 0 ε2)
  have hS2_card : S2.card = q := by rw [card_image_of_injective _ (vaff_inj one_ne_zero hγ2), hS1_card]
  have hS2_sid : IsSidon S2 := vaff_sidon hS1_sid one_ne_zero hγ2
  have hS2_4 : (S2.offDiag.filter fun p => p.1.1 = p.2.1).card = 4 := by
    rw [vaff_offDiag_card one_ne_zero hγ2, hS1_4]
  have h00_S2 : (0, 0) ∈ S2 := by
    refine mem_image.mpr ⟨p0, hp0S, ?_⟩
    apply Prod.ext <;> simp [vaff, hp0x, ε2]
  have h01_S2 : (0, 1) ∈ S2 := by
    refine mem_image.mpr ⟨q0, hq0S, ?_⟩
    apply Prod.ext
    · simp [vaff, hq0x]
    · simp only [vaff, zero_mul, add_zero, γ2, ε2]
      calc
        (q0.2 - p0.2)⁻¹ * q0.2 + -((q0.2 - p0.2)⁻¹ * p0.2) = (q0.2 - p0.2)⁻¹ * (q0.2 - p0.2) := by ring
        _ = 1 := inv_mul_cancel₀ hy0ne
  have hS2_c1 : (col S2 1).card = 2 := by
    have h := col_vaff_card (S := S1) (α := 1) (β := 0) (γ := γ2) (δ := 0) (ε := ε2)
      one_ne_zero hγ2 1
    simpa [S2] using h.trans hS1_c1
  -- Step C: shear column 1 to {(1, 0), (1, d1)}
  obtain ⟨p1, q1, hpq1, hcol1⟩ := card_eq_two.mp hS2_c1
  have hp1m : p1 ∈ col S2 1 := by rw [hcol1]; simp
  have hq1m : q1 ∈ col S2 1 := by rw [hcol1]; simp
  have hp1S : p1 ∈ S2 := (mem_filter.mp hp1m).1
  have hq1S : q1 ∈ S2 := (mem_filter.mp hq1m).1
  have hp1x : p1.1 = 1 := (mem_filter.mp hp1m).2
  have hq1x : q1.1 = 1 := (mem_filter.mp hq1m).2
  let δ3 : ZMod q := -p1.2
  let T := S2.image (vaff 1 0 1 δ3 0)
  have hT_card : T.card = q := by rw [card_image_of_injective _ (vaff_inj one_ne_zero one_ne_zero), hS2_card]
  have hT_sid : IsSidon T := vaff_sidon hS2_sid one_ne_zero one_ne_zero
  have hT_4 : (T.offDiag.filter fun p => p.1.1 = p.2.1).card = 4 := by
    rw [vaff_offDiag_card one_ne_zero one_ne_zero, hS2_4]
  have h00_T : (0, 0) ∈ T := by
    refine mem_image.mpr ⟨(0, 0), h00_S2, ?_⟩
    apply Prod.ext <;> simp [vaff]
  have h01_T : (0, 1) ∈ T := by
    refine mem_image.mpr ⟨(0, 1), h01_S2, ?_⟩
    apply Prod.ext <;> simp [vaff]
  have h10_T : (1, 0) ∈ T := by
    refine mem_image.mpr ⟨p1, hp1S, ?_⟩
    apply Prod.ext <;> simp [vaff, hp1x, δ3]
  let d1 : ZMod q := q1.2 - p1.2
  have h1d_T : (1, d1) ∈ T := by
    refine mem_image.mpr ⟨q1, hq1S, ?_⟩
    apply Prod.ext
    · simp [vaff, hq1x]
    · simp [vaff, hq1x, δ3, d1, sub_eq_add_neg]
  have hd1_ne0 : d1 ≠ 0 := by
    intro h
    exact hpq1 (Prod.ext (hp1x.trans hq1x.symm) (sub_eq_zero.mp h).symm)
  have hd1_ne1 : d1 ≠ 1 := by
    intro h
    have heq : ((0, 0) : GroupPoints q) + (1, d1) = (0, 1) + (1, 0) := by
      apply Prod.ext <;> simp [h]
    rcases hT_sid (0, 0) h00_T (1, d1) h1d_T (0, 1) h01_T (1, 0) h10_T heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact zero_ne_one (congrArg Prod.snd h1)
    · exact zero_ne_one (congrArg Prod.fst h1)
  have hd1_nem1 : d1 ≠ -1 := by
    intro h
    have heq : ((0, 1) : GroupPoints q) + (1, d1) = (0, 0) + (1, 0) := by
      apply Prod.ext <;> simp [h]
    rcases hT_sid (0, 1) h01_T (1, d1) h1d_T (0, 0) h00_T (1, 0) h10_T heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact one_ne_zero (congrArg Prod.snd h1)
    · exact zero_ne_one (congrArg Prod.fst h1)
  -- Profile of T
  obtain ⟨c1', c2', e1, e2, _, hene, he1c1, he1c2, he2c1, he2c2, hprofT⟩ := column_profile hT_card hT_4
  have hT_c0 : (col T 0).card = 2 := by
    have h2 : (col S2 0).card = 2 := by
      have h := col_vaff_card (S := S1) (α := 1) (β := 0) (γ := γ2) (δ := 0) (ε := ε2)
        one_ne_zero hγ2 0
      simpa [S2] using h.trans hS1_c0
    have h := col_vaff_card (S := S2) (α := 1) (β := 0) (γ := 1) (δ := δ3) (ε := 0)
      one_ne_zero one_ne_zero 0
    simpa [T] using h.trans h2
  have hT_c1 : (col T 1).card = 2 := by
    have h := col_vaff_card (S := S2) (α := 1) (β := 0) (γ := 1) (δ := δ3) (ε := 0)
      one_ne_zero one_ne_zero 1
    simpa [T] using h.trans hS2_c1
  have h0_mem : (0 : ZMod q) = c1' ∨ (0 : ZMod q) = c2' := by
    by_contra h
    have hp := hprofT 0
    rw [if_neg h] at hp
    split_ifs at hp <;> omega
  have h1_mem : (1 : ZMod q) = c1' ∨ (1 : ZMod q) = c2' := by
    by_contra h
    have hp := hprofT 1
    rw [if_neg h] at hp
    split_ifs at hp <;> omega
  have hc_iff : ∀ c : ZMod q, (c = c1' ∨ c = c2') ↔ (c = 0 ∨ c = 1) := by
    intro c
    rcases h0_mem with h0 | h0 <;> rcases h1_mem with h1 | h1
    · exfalso; exact zero_ne_one (h0.trans h1.symm)
    · subst h0; subst h1; rfl
    · subst h0; subst h1; exact or_comm
    · exfalso; exact zero_ne_one (h0.trans h1.symm)
  have hprofT' : ∀ c : ZMod q,
      (col T c).card = if c = 0 ∨ c = 1 then 2 else if c = e1 ∨ c = e2 then 0 else 1 := by
    intro c
    rw [hprofT c]
    by_cases h : c = 0 ∨ c = 1
    · rw [if_pos ((hc_iff c).mpr h), if_pos h]
    · rw [if_neg (fun h' => h ((hc_iff c).mp h')), if_neg h]
  have he1_not01 : ¬ (e1 = 0 ∨ e1 = 1) := fun h => by
    rcases (hc_iff e1).mpr h with h1 | h1
    · exact he1c1 h1
    · exact he1c2 h1
  have he2_not01 : ¬ (e2 = 0 ∨ e2 = 1) := fun h => by
    rcases (hc_iff e2).mpr h with h1 | h1
    · exact he2c1 h1
    · exact he2c2 h1
  have he10 : e1 ≠ 0 := fun h => he1_not01 (Or.inl h)
  have he11 : e1 ≠ 1 := fun h => he1_not01 (Or.inr h)
  have he20 : e2 ≠ 0 := fun h => he2_not01 (Or.inl h)
  have he21 : e2 ≠ 1 := fun h => he2_not01 (Or.inr h)
  exact ⟨T, d1, e1, e2, hT_card, hT_sid, hene, he10, he11, he20, he21,
    hd1_ne0, hd1_ne1, hd1_nem1, h00_T, h01_T, h10_T, h1d_T, hprofT'⟩

private lemma mirror_swap {S : Finset (GroupPoints q)} {d1 e1 e2 : ZMod q}
    (hcard : S.card = q) (hS : IsSidon S) (hd1 : d1 ≠ 0)
    (h00 : (0, 0) ∈ S) (h01 : (0, 1) ∈ S) (h10 : (1, 0) ∈ S) (h1d : (1, d1) ∈ S)
    (hprof : ∀ c : ZMod q,
      (col S c).card = if c = 0 ∨ c = 1 then 2 else if c = e1 ∨ c = e2 then 0 else 1) :
    ∃ T : Finset (GroupPoints q), ∃ d1' : ZMod q,
      T.card = q ∧ IsSidon T ∧
      d1' ≠ 0 ∧ d1' ≠ 1 ∧ d1' ≠ -1 ∧
      (0, 0) ∈ T ∧ (0, 1) ∈ T ∧ (1, 0) ∈ T ∧ (1, d1') ∈ T ∧
      (∀ c : ZMod q,
        (col T c).card = if c = 0 ∨ c = 1 then 2
          else if c = 1 - e1 ∨ c = 1 - e2 then 0 else 1) := by
  have hm1 : (-1 : ZMod q) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hinv : d1⁻¹ ≠ 0 := inv_ne_zero hd1
  let T := S.image (vaff (-1) 1 d1⁻¹ 0 0)
  have hT_card : T.card = q := by rw [card_image_of_injective _ (vaff_inj hm1 hinv), hcard]
  have hT_sid : IsSidon T := vaff_sidon hS hm1 hinv
  have h00_T : (0, 0) ∈ T := by
    refine mem_image.mpr ⟨(1, 0), h10, ?_⟩
    apply Prod.ext <;> simp [vaff]
  have h01_T : (0, 1) ∈ T := by
    refine mem_image.mpr ⟨(1, d1), h1d, ?_⟩
    apply Prod.ext
    · simp [vaff]
    · simp [vaff, inv_mul_cancel₀ hd1]
  have h10_T : (1, 0) ∈ T := by
    refine mem_image.mpr ⟨(0, 0), h00, ?_⟩
    apply Prod.ext <;> simp [vaff]
  have h1d_T : (1, d1⁻¹) ∈ T := by
    refine mem_image.mpr ⟨(0, 1), h01, ?_⟩
    apply Prod.ext <;> simp [vaff]
  have hd1'_ne1 : d1⁻¹ ≠ 1 := by
    intro h
    have heq : ((0, 0) : GroupPoints q) + (1, d1⁻¹) = (0, 1) + (1, 0) := by
      apply Prod.ext <;> simp [h]
    rcases hT_sid (0, 0) h00_T (1, d1⁻¹) h1d_T (0, 1) h01_T (1, 0) h10_T heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact zero_ne_one (congrArg Prod.snd h1)
    · exact zero_ne_one (congrArg Prod.fst h1)
  have hd1'_nem1 : d1⁻¹ ≠ -1 := by
    intro h
    have heq : ((0, 1) : GroupPoints q) + (1, d1⁻¹) = (0, 0) + (1, 0) := by
      apply Prod.ext <;> simp [h]
    rcases hT_sid (0, 1) h01_T (1, d1⁻¹) h1d_T (0, 0) h00_T (1, 0) h10_T heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact one_ne_zero (congrArg Prod.snd h1)
    · exact zero_ne_one (congrArg Prod.fst h1)
  refine ⟨T, d1⁻¹, hT_card, hT_sid, hinv, hd1'_ne1, hd1'_nem1, h00_T, h01_T, h10_T, h1d_T, ?_⟩
  intro c
  have hc_eq : c = (-1 : ZMod q) * (1 - c) + 1 := by ring
  conv_lhs => rw [hc_eq, col_vaff_card hm1 hinv (1 - c)]
  rw [hprof (1 - c)]
  have h01_iff : (1 - c = 0 ∨ 1 - c = 1) ↔ (c = 0 ∨ c = 1) := by
    constructor
    · rintro (h | h)
      · exact Or.inr (sub_eq_zero.mp h).symm
      · exact Or.inl (by linear_combination -h)
    · rintro (rfl | rfl)
      · exact Or.inr (by ring)
      · exact Or.inl (by ring)
  have he_iff : (1 - c = e1 ∨ 1 - c = e2) ↔ (c = 1 - e1 ∨ c = 1 - e2) := by
    constructor
    · rintro (h | h)
      · exact Or.inl (by linear_combination -h)
      · exact Or.inr (by linear_combination -h)
    · rintro (rfl | rfl)
      · exact Or.inl (by ring)
      · exact Or.inr (by ring)
  by_cases h1 : c = 0 ∨ c = 1
  · rw [if_pos (h01_iff.mpr h1), if_pos h1]
  · rw [if_neg (fun h => h1 (h01_iff.mp h)), if_neg h1]
    by_cases h2 : c = 1 - e1 ∨ c = 1 - e2
    · rw [if_pos (he_iff.mpr h2), if_pos h2]
    · rw [if_neg (fun h => h2 (he_iff.mp h)), if_neg h2]

private lemma flip_d1 {S : Finset (GroupPoints q)} {d1 e1 e2 : ZMod q}
    (hcard : S.card = q) (hS : IsSidon S)
    (h00 : (0, 0) ∈ S) (h01 : (0, 1) ∈ S) (h10 : (1, 0) ∈ S) (h1d : (1, d1) ∈ S)
    (hprof : ∀ c : ZMod q,
      (col S c).card = if c = 0 ∨ c = 1 then 2 else if c = e1 ∨ c = e2 then 0 else 1) :
    ∃ T : Finset (GroupPoints q),
      T.card = q ∧ IsSidon T ∧
      (0, 0) ∈ T ∧ (0, 1) ∈ T ∧ (1, 0) ∈ T ∧ (1, -d1) ∈ T ∧
      (∀ c : ZMod q,
        (col T c).card = if c = 0 ∨ c = 1 then 2 else if c = e1 ∨ c = e2 then 0 else 1) := by
  have hm1 : (-1 : ZMod q) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  let T := S.image (vaff 1 0 (-1) (-1) 1)
  have hT_card : T.card = q := by rw [card_image_of_injective _ (vaff_inj one_ne_zero hm1), hcard]
  have hT_sid : IsSidon T := vaff_sidon hS one_ne_zero hm1
  have h00_T : (0, 0) ∈ T := by
    refine mem_image.mpr ⟨(0, 1), h01, ?_⟩
    apply Prod.ext <;> simp [vaff]
  have h01_T : (0, 1) ∈ T := by
    refine mem_image.mpr ⟨(0, 0), h00, ?_⟩
    apply Prod.ext <;> simp [vaff]
  have h10_T : (1, 0) ∈ T := by
    refine mem_image.mpr ⟨(1, 0), h10, ?_⟩
    apply Prod.ext <;> simp [vaff]
  have h1d_T : (1, -d1) ∈ T := by
    refine mem_image.mpr ⟨(1, d1), h1d, ?_⟩
    apply Prod.ext <;> simp [vaff]
  refine ⟨T, hT_card, hT_sid, h00_T, h01_T, h10_T, h1d_T, ?_⟩
  intro c
  have h := col_vaff_card (S := S) (α := 1) (β := 0) (γ := -1) (δ := -1) (ε := 1)
    one_ne_zero hm1 c
  simpa [T] using h.trans (hprof c)

private lemma reduce_d1_half {S : Finset (GroupPoints q)} {d1 e1 e2 : ZMod q}
    (hqodd : q % 2 = 1)
    (hcard : S.card = q) (hS : IsSidon S)
    (hd0 : d1 ≠ 0) (hd1 : d1 ≠ 1) (hdm1 : d1 ≠ -1)
    (h00 : (0, 0) ∈ S) (h01 : (0, 1) ∈ S) (h10 : (1, 0) ∈ S) (h1d : (1, d1) ∈ S)
    (hprof : ∀ c : ZMod q,
      (col S c).card = if c = 0 ∨ c = 1 then 2 else if c = e1 ∨ c = e2 then 0 else 1) :
    ∃ T : Finset (GroupPoints q), ∃ d : ZMod q,
      T.card = q ∧ IsSidon T ∧
      2 ≤ d.val ∧ d.val ≤ (q - 1) / 2 ∧
      (0, 0) ∈ T ∧ (0, 1) ∈ T ∧ (1, 0) ∈ T ∧ (1, d) ∈ T ∧
      (∀ c : ZMod q,
        (col T c).card = if c = 0 ∨ c = 1 then 2 else if c = e1 ∨ c = e2 then 0 else 1) := by
  have hq : 2 ≤ q := (Fact.out : q.Prime).two_le
  have hlt : d1.val < q := ZMod.val_lt d1
  have hv0 : d1.val ≠ 0 := fun h => hd0 ((ZMod.val_eq_zero d1).mp h)
  have hv1 : d1.val ≠ 1 := by
    intro h
    apply hd1
    rw [← ZMod.natCast_zmod_val d1, h]
    simp
  have hvm1 : d1.val ≠ q - 1 := by
    intro h
    apply hdm1
    rw [← ZMod.natCast_zmod_val d1, h]
    have hsum0 : ((q - 1 : ℕ) : ZMod q) + ((1 : ℕ) : ZMod q) = 0 := by
      rw [← Nat.cast_add, Nat.sub_add_cancel (by omega : 1 ≤ q), ZMod.natCast_self]
    exact eq_neg_of_add_eq_zero_left (by simpa using hsum0)
  by_cases hle : d1.val ≤ (q - 1) / 2
  · exact ⟨S, d1, hcard, hS, by omega, hle, h00, h01, h10, h1d, hprof⟩
  · obtain ⟨T, hTc, hTs, h00T, h01T, h10T, h1dT, hprofT⟩ :=
      flip_d1 hcard hS h00 h01 h10 h1d hprof
    have hval : (-d1).val = q - d1.val := by
      rw [ZMod.neg_val]
      simp [hd0]
    exact ⟨T, -d1, hTc, hTs, by omega, by omega, h00T, h01T, h10T, h1dT, hprofT⟩

end Normalization

section Checker

def addM (q a b : Nat) : Nat := (a + b) % q
def subM (q a b : Nat) : Nat := (a + q - b) % q
def mulM (q a b : Nat) : Nat := (a * b) % q

def okPtN (q : Nat) (pts : List (Nat × Nat)) (diffs : List (Nat × Nat)) (px py : Nat) : Bool :=
  pts.all (fun a => !(diffs.contains (subM q px a.1, subM q py a.2))) &&
  let x2 := addM q px px
  let y2 := addM q py py
  pts.all (fun b => pts.all (fun c => !(x2 == addM q b.1 c.1 && y2 == addM q b.2 c.2)))

def pushPtN (q : Nat) (pts : List (Nat × Nat)) (diffs : List (Nat × Nat)) (px py : Nat) :
    List (Nat × Nat) × List (Nat × Nat) :=
  let newDiffs := pts.foldl (fun acc a =>
    (subM q px a.1, subM q py a.2) :: (subM q a.1 px, subM q a.2 py) :: acc) diffs
  ((px, py) :: pts, newDiffs)

def baseStateN (q d1 : Nat) : List (Nat × Nat) × List (Nat × Nat) :=
  let s1 := pushPtN q [(0, 0)] [] 0 1
  let s2 := pushPtN q s1.1 s1.2 1 0
  pushPtN q s2.1 s2.2 1 d1

def badYsN (q inv2 : Nat) (pts : List (Nat × Nat)) (diffs : List (Nat × Nat)) (x : Nat) : List Nat :=
  let fromDiff := pts.foldl (fun acc a =>
    let dx := subM q x a.1
    diffs.foldl (fun acc2 d => if d.1 == dx then addM q a.2 d.2 :: acc2 else acc2) acc) []
  let x2 := addM q x x
  pts.foldl (fun acc b =>
    pts.foldl (fun acc2 c =>
      if x2 == addM q b.1 c.1 then mulM q (addM q b.2 c.2) inv2 :: acc2 else acc2) acc) fromDiff

def vals11 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
def vals13 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]

def pushCheck (q : Nat) (s : List (Nat × Nat) × List (Nat × Nat)) (px py : Nat)
    (k : List (Nat × Nat) × List (Nat × Nat) → Bool) : Bool :=
  if !okPtN q s.1 s.2 px py then true else k (pushPtN q s.1 s.2 px py)

def branchCheck (q inv2 : Nat) (vals : List Nat)
    (s : List (Nat × Nat) × List (Nat × Nat)) (x : Nat)
    (k : Nat → List (Nat × Nat) × List (Nat × Nat) → Bool) : Bool :=
  let b := badYsN q inv2 s.1 s.2 x
  vals.all fun y => if b.contains y then true else k y (pushPtN q s.1 s.2 x y)

private lemma pushCheck_step {q px py : Nat} {s : List (Nat × Nat) × List (Nat × Nat)}
    {k : List (Nat × Nat) × List (Nat × Nat) → Bool}
    (h : pushCheck q s px py k = true) (hok : okPtN q s.1 s.2 px py = true) :
    k (pushPtN q s.1 s.2 px py) = true := by
  unfold pushCheck at h
  simpa [hok] using h

private lemma branchCheck_step {q inv2 x y : Nat} {vals : List Nat}
    {s : List (Nat × Nat) × List (Nat × Nat)}
    {k : Nat → List (Nat × Nat) × List (Nat × Nat) → Bool}
    (h : branchCheck q inv2 vals s x k = true) (hy : y ∈ vals)
    (hnb : (badYsN q inv2 s.1 s.2 x).contains y = false) :
    k y (pushPtN q s.1 s.2 x y) = true := by
  unfold branchCheck at h
  have h1 := List.all_eq_true.mp h y hy
  rw [hnb] at h1
  simpa using h1

def check11N (d1 : Nat) : Bool :=
  branchCheck 11 6 vals11 (baseStateN 11 d1) 10 fun y10 s1 =>
    pushCheck 11 s1 5 ((2 * d1 + 10 + 10 * y10) % 11) fun s2 =>
      branchCheck 11 6 vals11 s2 6 fun y6 s3 =>
        branchCheck 11 6 vals11 s3 9 fun y9 s4 =>
          pushCheck 11 s4 3 ((y6 + y9 + y10 + 10) % 11) fun s5 =>
            branchCheck 11 6 vals11 s5 8 fun y8 s6 =>
              !okPtN 11 s6.1 s6.2 7 (((2 * d1 + 10 + y8 + 10 * y9) * 6) % 11)

def check13N (d1 : Nat) : Bool :=
  branchCheck 13 7 vals13 (baseStateN 13 d1) 12 fun y12 s1 =>
    pushCheck 13 s1 5 ((2 * d1 + 12 + 12 * y12) % 13) fun s2 =>
      branchCheck 13 7 vals13 s2 6 fun y6 s3 =>
        branchCheck 13 7 vals13 s3 11 fun y11 s4 =>
          pushCheck 13 s4 3 ((y6 + y11 + y12 + 12) % 13) fun s5 =>
            branchCheck 13 7 vals13 s5 8 fun y8 s6 =>
              branchCheck 13 7 vals13 s6 9 fun y9 s7 =>
                pushCheck 13 s7 10 ((y6 + y9 + y11 + 11 * y8) % 13) fun s8 =>
                  !okPtN 13 s8.1 s8.2 7 ((2 * d1 + 12 + y6 + 12 * y8 + 11 * y9 + (y6 + y9 + y11 + 11 * y8) % 13) % 13)

private def ValidState (q : Nat) [NeZero q] (S : Finset (GroupPoints q))
    (pts : List (Nat × Nat)) (diffs : List (Nat × Nat)) : Prop :=
  (∀ a ∈ pts, a.1 < q ∧ a.2 < q ∧ ((a.1 : ZMod q), (a.2 : ZMod q)) ∈ S) ∧
  (∀ d ∈ diffs, d.1 < q ∧ d.2 < q ∧
    ∃ u ∈ pts, ∃ v ∈ pts,
      ((u.1 : ZMod q), (u.2 : ZMod q)) - ((v.1 : ZMod q), (v.2 : ZMod q)) =
        ((d.1 : ZMod q), (d.2 : ZMod q)))

private lemma cast_addM {q : Nat} [NeZero q] (a b : Nat) :
    ((addM q a b : Nat) : ZMod q) = (a : ZMod q) + (b : ZMod q) := by
  simp [addM, ZMod.natCast_mod]

private lemma cast_subM {q : Nat} [NeZero q] {a b : Nat} (hb : b < q) :
    ((subM q a b : Nat) : ZMod q) = (a : ZMod q) - (b : ZMod q) := by
  have hle : b ≤ a + q := by omega
  simp [subM, ZMod.natCast_mod, Nat.cast_sub hle]

private lemma cast_mulM {q : Nat} [NeZero q] (a b : Nat) :
    ((mulM q a b : Nat) : ZMod q) = (a : ZMod q) * (b : ZMod q) := by
  simp [mulM, ZMod.natCast_mod]

private lemma valid_pushPtN {q : Nat} [NeZero q] {S : Finset (GroupPoints q)}
    {pts diffs : List (Nat × Nat)} (hv : ValidState q S pts diffs)
    {px py : Nat} (hpx : px < q) (hpy : py < q)
    (hmem : ((px : ZMod q), (py : ZMod q)) ∈ S) :
    ValidState q S (pushPtN q pts diffs px py).1 (pushPtN q pts diffs px py).2 := by
  have hq : 0 < q := NeZero.pos q
  constructor
  · intro a ha
    simp only [pushPtN, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact ⟨hpx, hpy, hmem⟩
    · exact hv.1 a ha
  · have hfold : ∀ (l acc : List (Nat × Nat)),
        (∀ a ∈ l, a ∈ pts) →
        (∀ d ∈ acc, d.1 < q ∧ d.2 < q ∧
          ∃ u ∈ (px, py) :: pts, ∃ v ∈ (px, py) :: pts,
            ((u.1 : ZMod q), (u.2 : ZMod q)) - ((v.1 : ZMod q), (v.2 : ZMod q)) =
              ((d.1 : ZMod q), (d.2 : ZMod q))) →
        ∀ d ∈ l.foldl (fun acc a =>
            (subM q px a.1, subM q py a.2) :: (subM q a.1 px, subM q a.2 py) :: acc) acc,
          d.1 < q ∧ d.2 < q ∧
          ∃ u ∈ (px, py) :: pts, ∃ v ∈ (px, py) :: pts,
            ((u.1 : ZMod q), (u.2 : ZMod q)) - ((v.1 : ZMod q), (v.2 : ZMod q)) =
              ((d.1 : ZMod q), (d.2 : ZMod q)) := by
      intro l
      induction l with
      | nil => intro acc _ hacc; exact hacc
      | cons a tl ih =>
        intro acc hsub hacc
        apply ih
        · intro x hx; exact hsub x (List.mem_cons_of_mem a hx)
        · intro d hd
          have ha_pts : a ∈ pts := hsub a List.mem_cons_self
          have ⟨ha1, ha2, _⟩ := hv.1 a ha_pts
          simp only [List.mem_cons] at hd
          rcases hd with rfl | rfl | hd
          · refine ⟨Nat.mod_lt _ hq, Nat.mod_lt _ hq, (px, py), List.mem_cons_self,
              a, List.mem_cons_of_mem _ ha_pts, ?_⟩
            apply Prod.ext
            · simp [cast_subM ha1]
            · simp [cast_subM ha2]
          · refine ⟨Nat.mod_lt _ hq, Nat.mod_lt _ hq, a, List.mem_cons_of_mem _ ha_pts,
              (px, py), List.mem_cons_self, ?_⟩
            apply Prod.ext
            · simp [cast_subM hpx]
            · simp [cast_subM hpy]
          · exact hacc d hd
    apply hfold pts diffs (fun _ h => h)
    intro d hd
    obtain ⟨hd1, hd2, u, hu, v, hv', heq⟩ := hv.2 d hd
    exact ⟨hd1, hd2, u, List.mem_cons_of_mem _ hu, v, List.mem_cons_of_mem _ hv', heq⟩

private lemma valid_baseStateN {q : Nat} [Fact q.Prime] {S : Finset (GroupPoints q)}
    {d1 : ZMod q} (h00 : (0, 0) ∈ S) (h01 : (0, 1) ∈ S) (h10 : (1, 0) ∈ S) (h1d : (1, d1) ∈ S) :
    ValidState q S (baseStateN q d1.val).1 (baseStateN q d1.val).2 := by
  have hq : 2 ≤ q := (Fact.out : q.Prime).two_le
  have hv0 : ValidState q S [(0, 0)] [] := by
    refine ⟨?_, by simp⟩
    intro a ha
    simp only [List.mem_singleton] at ha
    subst ha
    exact ⟨by omega, by omega, by simpa using h00⟩
  have hv1 := valid_pushPtN hv0 (px := 0) (py := 1) (by omega) (by omega) (by simpa using h01)
  have hv2 := valid_pushPtN hv1 (px := 1) (py := 0) (by omega) (by omega) (by simpa using h10)
  have hv3 := valid_pushPtN hv2 (px := 1) (py := d1.val) (by omega) (ZMod.val_lt d1)
    (by simpa [ZMod.natCast_zmod_val] using h1d)
  exact hv3

private lemma ne_of_fresh_fst {q : Nat} [NeZero q] {px py ax ay : Nat}
    (hpx : px < q) (hax : ax < q) (hne : px ≠ ax) :
    (((px : ZMod q), (py : ZMod q)) : GroupPoints q) ≠ ((ax : ZMod q), (ay : ZMod q)) := by
  intro h
  have h1 : (px : ZMod q) = (ax : ZMod q) := congrArg Prod.fst h
  have h2 := congrArg ZMod.val h1
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hpx, Nat.mod_eq_of_lt hax] at h2
  exact hne h2

private lemma okPtN_true_of_fresh {q : Nat} [NeZero q] {S : Finset (GroupPoints q)}
    (hS : IsSidon S) {pts diffs : List (Nat × Nat)} (hv : ValidState q S pts diffs)
    {px py : Nat} (hpx : px < q) (_hpy : py < q)
    (hmem : ((px : ZMod q), (py : ZMod q)) ∈ S) (hfresh : ∀ a ∈ pts, px ≠ a.1) :
    okPtN q pts diffs px py = true := by
  simp only [okPtN, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
  refine ⟨?_, ?_⟩
  · intro a ha
    by_contra h
    have hcont : diffs.contains (subM q px a.1, subM q py a.2) = true := by
      cases hc : diffs.contains (subM q px a.1, subM q py a.2) <;> simp_all
    have hmemd : (subM q px a.1, subM q py a.2) ∈ diffs := by
      simpa [List.contains_iff_mem] using hcont
    obtain ⟨_, _, u, hu, v, hv', heq⟩ := hv.2 _ hmemd
    have ⟨ha1, ha2, haS⟩ := hv.1 a ha
    have ⟨hu1, _, huS⟩ := hv.1 u hu
    have ⟨hv1, _, hvS⟩ := hv.1 v hv'
    have hdiff : ((px : ZMod q), (py : ZMod q)) - ((a.1 : ZMod q), (a.2 : ZMod q)) =
        ((u.1 : ZMod q), (u.2 : ZMod q)) - ((v.1 : ZMod q), (v.2 : ZMod q)) := by
      rw [heq]
      apply Prod.ext
      · simp [cast_subM ha1]
      · simp [cast_subM ha2]
    have hsum : ((px : ZMod q), (py : ZMod q)) + ((v.1 : ZMod q), (v.2 : ZMod q)) =
        ((u.1 : ZMod q), (u.2 : ZMod q)) + ((a.1 : ZMod q), (a.2 : ZMod q)) :=
      sub_eq_sub_iff_add_eq_add.mp hdiff
    rcases hS _ hmem _ hvS _ huS _ haS hsum with ⟨hpu, _⟩ | ⟨hpa, _⟩
    · exact ne_of_fresh_fst hpx hu1 (hfresh u hu) hpu
    · exact ne_of_fresh_fst hpx ha1 (hfresh a ha) hpa
  · intro b hb c hc
    by_contra h
    have hboth : (addM q px px == addM q b.1 c.1 && addM q py py == addM q b.2 c.2) = true := by
      cases h1 : (addM q px px == addM q b.1 c.1 && addM q py py == addM q b.2 c.2) <;> simp_all
    simp only [Bool.and_eq_true, beq_iff_eq] at hboth
    have ⟨hb1, _, hbS⟩ := hv.1 b hb
    have ⟨hc1, _, hcS⟩ := hv.1 c hc
    have hsum : ((px : ZMod q), (py : ZMod q)) + ((px : ZMod q), (py : ZMod q)) =
        ((b.1 : ZMod q), (b.2 : ZMod q)) + ((c.1 : ZMod q), (c.2 : ZMod q)) := by
      apply Prod.ext
      · have h1 := congrArg (fun n : Nat => (n : ZMod q)) hboth.1
        simpa [cast_addM] using h1
      · have h2 := congrArg (fun n : Nat => (n : ZMod q)) hboth.2
        simpa [cast_addM] using h2
    rcases hS _ hmem _ hmem _ hbS _ hcS hsum with ⟨hpb, _⟩ | ⟨hpc, _⟩
    · exact ne_of_fresh_fst hpx hb1 (hfresh b hb) hpb
    · exact ne_of_fresh_fst hpx hc1 (hfresh c hc) hpc

private lemma not_contains_badYsN_of_fresh {q inv2 : Nat} [NeZero q]
    (hinv2 : ((2 * inv2 : Nat) : ZMod q) = 1)
    {S : Finset (GroupPoints q)} (hS : IsSidon S) {pts diffs : List (Nat × Nat)}
    (hv : ValidState q S pts diffs) {px py : Nat} (hpx : px < q) (_hpy : py < q)
    (hmem : ((px : ZMod q), (py : ZMod q)) ∈ S) (hfresh : ∀ a ∈ pts, px ≠ a.1) :
    (badYsN q inv2 pts diffs px).contains py = false := by
  by_contra h
  have hmem_bad : py ∈ badYsN q inv2 pts diffs px := by
    have ht : (badYsN q inv2 pts diffs px).contains py = true := by
      cases hc : (badYsN q inv2 pts diffs px).contains py <;> simp_all
    simpa [List.contains_iff_mem] using ht
  -- Characterize membership in the two foldl passes
  have hpass2 : ∀ (l : List (Nat × Nat)) (acc : List Nat),
      py ∈ l.foldl (fun acc b =>
        pts.foldl (fun acc2 c =>
          if addM q px px == addM q b.1 c.1 then mulM q (addM q b.2 c.2) inv2 :: acc2 else acc2) acc) acc →
      py ∈ acc ∨ ∃ b ∈ l, ∃ c ∈ pts, addM q px px = addM q b.1 c.1 ∧ py = mulM q (addM q b.2 c.2) inv2 := by
    intro l
    induction l with
    | nil => intro acc h0; exact Or.inl h0
    | cons b tl ih =>
      intro acc h0
      rcases ih _ h0 with hmid | ⟨b', hb', c, hc, hx, hy⟩
      · have hinner : ∀ (l2 : List (Nat × Nat)) (acc2 : List Nat),
            py ∈ l2.foldl (fun acc2 c =>
              if addM q px px == addM q b.1 c.1 then mulM q (addM q b.2 c.2) inv2 :: acc2 else acc2) acc2 →
            py ∈ acc2 ∨ ∃ c ∈ l2, addM q px px = addM q b.1 c.1 ∧ py = mulM q (addM q b.2 c.2) inv2 := by
          intro l2
          induction l2 with
          | nil => intro acc2 h1; exact Or.inl h1
          | cons c tl2 ih2 =>
            intro acc2 h1
            rcases ih2 _ h1 with hstep | ⟨c', hc', hx, hy⟩
            · by_cases heq : (addM q px px == addM q b.1 c.1) = true
              · simp only [heq, ↓reduceIte, List.mem_cons] at hstep
                rcases hstep with rfl | hacc2
                · exact Or.inr ⟨c, List.mem_cons_self, beq_iff_eq.mp heq, rfl⟩
                · exact Or.inl hacc2
              · simp only [heq] at hstep
                exact Or.inl hstep
            · exact Or.inr ⟨c', List.mem_cons_of_mem _ hc', hx, hy⟩
        rcases hinner pts acc hmid with hacc | ⟨c, hc, hx, hy⟩
        · exact Or.inl hacc
        · exact Or.inr ⟨b, List.mem_cons_self, c, hc, hx, hy⟩
      · exact Or.inr ⟨b', List.mem_cons_of_mem _ hb', c, hc, hx, hy⟩
  have hpass1 : ∀ (l : List (Nat × Nat)) (acc : List Nat),
      py ∈ l.foldl (fun acc a =>
        let dx := subM q px a.1
        diffs.foldl (fun acc2 d => if d.1 == dx then addM q a.2 d.2 :: acc2 else acc2) acc) acc →
      py ∈ acc ∨ ∃ a ∈ l, ∃ d ∈ diffs, d.1 = subM q px a.1 ∧ py = addM q a.2 d.2 := by
    intro l
    induction l with
    | nil => intro acc h0; exact Or.inl h0
    | cons a tl ih =>
      intro acc h0
      rcases ih _ h0 with hmid | ⟨a', ha', d, hd, hx, hy⟩
      · have hinner : ∀ (l2 : List (Nat × Nat)) (acc2 : List Nat),
            py ∈ l2.foldl (fun acc2 d => if d.1 == subM q px a.1 then addM q a.2 d.2 :: acc2 else acc2) acc2 →
            py ∈ acc2 ∨ ∃ d ∈ l2, d.1 = subM q px a.1 ∧ py = addM q a.2 d.2 := by
          intro l2
          induction l2 with
          | nil => intro acc2 h1; exact Or.inl h1
          | cons d tl2 ih2 =>
            intro acc2 h1
            rcases ih2 _ h1 with hstep | ⟨d', hd', hx, hy⟩
            · by_cases heq : (d.1 == subM q px a.1) = true
              · simp only [heq, ↓reduceIte, List.mem_cons] at hstep
                rcases hstep with rfl | hacc2
                · exact Or.inr ⟨d, List.mem_cons_self, beq_iff_eq.mp heq, rfl⟩
                · exact Or.inl hacc2
              · simp only [heq] at hstep
                exact Or.inl hstep
            · exact Or.inr ⟨d', List.mem_cons_of_mem _ hd', hx, hy⟩
        rcases hinner diffs acc hmid with hacc | ⟨d, hd, hx, hy⟩
        · exact Or.inl hacc
        · exact Or.inr ⟨a, List.mem_cons_self, d, hd, hx, hy⟩
      · exact Or.inr ⟨a', List.mem_cons_of_mem _ ha', d, hd, hx, hy⟩
  rcases hpass2 pts _ hmem_bad with hfrom1 | ⟨b, hb, c, hc, hx, hy⟩
  · rcases hpass1 pts [] hfrom1 with hnil | ⟨a, ha, d, hd, hx, hy⟩
    · exact List.not_mem_nil hnil
    · obtain ⟨_, _, u, hu, v, hv', heq⟩ := hv.2 d hd
      have ⟨ha1, _, haS⟩ := hv.1 a ha
      have ⟨hu1, _, huS⟩ := hv.1 u hu
      have ⟨hv1, _, hvS⟩ := hv.1 v hv'
      have hdiff : ((px : ZMod q), (py : ZMod q)) - ((a.1 : ZMod q), (a.2 : ZMod q)) =
          ((u.1 : ZMod q), (u.2 : ZMod q)) - ((v.1 : ZMod q), (v.2 : ZMod q)) := by
        rw [heq]
        apply Prod.ext
        · have h1 := congrArg (fun n : Nat => (n : ZMod q)) hx
          simpa [cast_subM ha1] using h1.symm
        · have h2 := congrArg (fun n : Nat => (n : ZMod q)) hy
          simp only [cast_addM] at h2
          simp only [Prod.snd_sub]
          linear_combination h2
      have hsum := sub_eq_sub_iff_add_eq_add.mp hdiff
      rcases hS _ hmem _ hvS _ huS _ haS hsum with ⟨hpu, _⟩ | ⟨hpa, _⟩
      · exact ne_of_fresh_fst hpx hu1 (hfresh u hu) hpu
      · exact ne_of_fresh_fst hpx ha1 (hfresh a ha) hpa
  · have ⟨hb1, _, hbS⟩ := hv.1 b hb
    have ⟨hc1, _, hcS⟩ := hv.1 c hc
    have hsum : ((px : ZMod q), (py : ZMod q)) + ((px : ZMod q), (py : ZMod q)) =
        ((b.1 : ZMod q), (b.2 : ZMod q)) + ((c.1 : ZMod q), (c.2 : ZMod q)) := by
      apply Prod.ext
      · have h1 := congrArg (fun n : Nat => (n : ZMod q)) hx
        simpa [cast_addM] using h1
      · have h2 := congrArg (fun n : Nat => (n : ZMod q)) hy
        simp only [cast_mulM, cast_addM] at h2
        calc
          (py : ZMod q) + (py : ZMod q) = (2 : ZMod q) * (py : ZMod q) := by ring
          _ = ((2 * inv2 : Nat) : ZMod q) * ((b.2 : ZMod q) + (c.2 : ZMod q)) := by
                rw [h2]; push_cast; ring
          _ = (b.2 : ZMod q) + (c.2 : ZMod q) := by rw [hinv2, one_mul]
    rcases hS _ hmem _ hmem _ hbS _ hcS hsum with ⟨hpb, _⟩ | ⟨hpc, _⟩
    · exact ne_of_fresh_fst hpx hb1 (hfresh b hb) hpb
    · exact ne_of_fresh_fst hpx hc1 (hfresh c hc) hpc

private lemma pushPtN_fst_mem {q : Nat} {s : List (Nat × Nat) × List (Nat × Nat)}
    {px py : Nat} {xs : List Nat} (h : ∀ a ∈ s.1, a.1 ∈ xs) :
    ∀ a ∈ (pushPtN q s.1 s.2 px py).1, a.1 ∈ px :: xs := by
  intro a ha
  simp only [pushPtN, List.mem_cons] at ha ⊢
  rcases ha with rfl | ha
  · exact Or.inl rfl
  · exact Or.inr (h a ha)

private lemma fresh_of_mem_list {pts : List (Nat × Nat)} {xs : List Nat} {px : Nat}
    (h : ∀ a ∈ pts, a.1 ∈ xs) (hn : px ∉ xs) : ∀ a ∈ pts, px ≠ a.1 := by
  intro a ha heq
  exact hn (heq ▸ h a ha)

private lemma check11N_all : [2, 3, 4, 5].all check11N = true := by decide
private lemma check13N_2 : check13N 2 = true := by decide
private lemma check13N_3 : check13N 3 = true := by decide
private lemma check13N_4 : check13N 4 = true := by decide
private lemma check13N_5 : check13N 5 = true := by decide
private lemma check13N_6 : check13N 6 = true := by decide

private lemma mem_vals11 (z : ZMod 11) : z.val ∈ vals11 := by
  have h : z.val < 11 := ZMod.val_lt z
  interval_cases z.val <;> decide

private lemma mem_vals13 (z : ZMod 13) : z.val ∈ vals13 := by
  have h : z.val < 13 := ZMod.val_lt z
  interval_cases z.val <;> decide

end Checker

section Prime11

private theorem fact11 : Fact (Nat.Prime 11) := ⟨by decide⟩

private lemma eval_zmod11_val :
    ((0 : ZMod 11).val = 0) ∧ ((1 : ZMod 11).val = 1) ∧ ((2 : ZMod 11).val = 2) ∧
    ((3 : ZMod 11).val = 3) ∧ ((4 : ZMod 11).val = 4) ∧ ((5 : ZMod 11).val = 5) ∧
    ((6 : ZMod 11).val = 6) ∧ ((7 : ZMod 11).val = 7) ∧ ((8 : ZMod 11).val = 8) ∧
    ((9 : ZMod 11).val = 9) ∧ ((10 : ZMod 11).val = 10) := by decide

private lemma valid_empty_11 (e1 e2 : ZMod 11)
    (hene : e1 ≠ e2) (he10 : e1 ≠ 0) (he11 : e1 ≠ 1) (he20 : e2 ≠ 0) (he21 : e2 ≠ 1)
    (hbound : ∀ dx : ZMod 11, dx ≠ 0 →
      (∑ x : ZMod 11,
        (if x = 0 ∨ x = 1 then 2 else if x = e1 ∨ x = e2 then 0 else 1) *
        (if x - dx = 0 ∨ x - dx = 1 then 2 else if x - dx = e1 ∨ x - dx = e2 then 0 else 1)) ≤ 11) :
    (e1 = 2 ∧ e2 = 4) ∨ (e1 = 4 ∧ e2 = 2) ∨
    (e1 = 2 ∧ e2 = 7) ∨ (e1 = 7 ∧ e2 = 2) ∨
    (e1 = 5 ∧ e2 = 10) ∨ (e1 = 10 ∧ e2 = 5) ∨
    (e1 = 8 ∧ e2 = 10) ∨ (e1 = 10 ∧ e2 = 8) := by
  revert e1 e2
  decide

private lemma sum_zmod11 (f : ZMod 11 → ZMod 11) :
    ∑ x : ZMod 11, f x =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
  have h : (univ : Finset (ZMod 11)) =
      ⟨([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] : List (ZMod 11)), by decide⟩ := by decide
  rw [h]
  simp [Finset.sum, add_assoc]

private lemma colSum_canonical_11 {S : Finset (GroupPoints 11)} {d1 e1 e2 : ZMod 11}
    (hd0 : d1 ≠ 0) (he10 : e1 ≠ 0) (he11 : e1 ≠ 1) (he20 : e2 ≠ 0) (he21 : e2 ≠ 1)
    (h00 : (0, 0) ∈ S) (h01 : (0, 1) ∈ S) (h10 : (1, 0) ∈ S) (h1d : (1, d1) ∈ S)
    (hprof : ∀ c : ZMod 11,
      (col S c).card = if c = 0 ∨ c = 1 then 2 else if c = e1 ∨ c = e2 then 0 else 1) :
    colSum S 0 = 1 ∧ colSum S 1 = d1 ∧ colSum S e1 = 0 ∧ colSum S e2 = 0 ∧
      ∀ c : ZMod 11, c ≠ 0 → c ≠ 1 → c ≠ e1 → c ≠ e2 → (c, colSum S c) ∈ S := by
  have hc0 : col S 0 = {(0, 0), (0, 1)} := by
    symm
    apply eq_of_subset_of_card_le
    · intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact mem_filter.mpr ⟨h00, rfl⟩
      · exact mem_filter.mpr ⟨h01, rfl⟩
    · rw [card_pair (by decide), hprof 0]; simp
  have hc1 : col S 1 = {(1, 0), (1, d1)} := by
    symm
    apply eq_of_subset_of_card_le
    · intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact mem_filter.mpr ⟨h10, rfl⟩
      · exact mem_filter.mpr ⟨h1d, rfl⟩
    · rw [card_pair (by intro h; exact hd0 (congrArg Prod.snd h).symm), hprof 1]; simp
  have hce1 : col S e1 = ∅ := by
    apply card_eq_zero.mp
    rw [hprof e1, if_neg (not_or.mpr ⟨he10, he11⟩)]
    simp
  have hce2 : col S e2 = ∅ := by
    apply card_eq_zero.mp
    rw [hprof e2, if_neg (not_or.mpr ⟨he20, he21⟩)]
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [colSum, hc0, sum_pair (by decide : ((0, 0) : GroupPoints 11) ≠ (0, 1))]; simp
  · rw [colSum, hc1, sum_pair (by intro h; exact hd0 (congrArg Prod.snd h).symm : ((1, 0) : GroupPoints 11) ≠ (1, d1))]; simp
  · rw [colSum, hce1]; simp
  · rw [colSum, hce2]; simp
  · intro c h0 h1 he1' he2'
    have hcard1 : (col S c).card = 1 := by
      rw [hprof c, if_neg (not_or.mpr ⟨h0, h1⟩), if_neg (not_or.mpr ⟨he1', he2'⟩)]
    obtain ⟨p, hp⟩ := card_eq_one.mp hcard1
    have hpm : p ∈ col S c := by rw [hp]; simp
    have hpS : p ∈ S := (mem_filter.mp hpm).1
    have hpx : p.1 = c := (mem_filter.mp hpm).2
    have hcs : colSum S c = p.2 := by rw [colSum, hp]; simp
    rw [hcs, ← hpx]
    exact hpS

private lemma refute_11_27 {S : Finset (GroupPoints 11)} {d1 : ZMod 11}
    (hS : IsSidon S) (hd0 : d1 ≠ 0)
    (h00 : (0, 0) ∈ S) (h01 : (0, 1) ∈ S) (h10 : (1, 0) ∈ S) (h1d : (1, d1) ∈ S)
    (hprof : ∀ c : ZMod 11,
      (col S c).card = if c = 0 ∨ c = 1 then 2 else if c = 2 ∨ c = 7 then 0 else 1) : False := by
  obtain ⟨_, hs1, hs2, hs7, hmem⟩ :=
    colSum_canonical_11 hd0 (by decide) (by decide) (by decide) (by decide) h00 h01 h10 h1d hprof
  have hfull5 : ∑ x : ZMod 11, (col S x).card * (col S (x - 5)).card = 11 := by
    simp only [hprof]
    decide
  have hm5 := @first_moment_eq_zero 11 fact11 S hS (by decide : (2 : ZMod 11) ≠ 0) 5 (by decide : (5 : ZMod 11) ≠ 0) hfull5
  simp only [hprof] at hm5
  have hcoeff : ∀ x : ZMod 11,
      (((if x - 5 = 0 ∨ x - 5 = 1 then 2 else if x - 5 = 2 ∨ x - 5 = 7 then 0 else 1 : Nat) : ZMod 11) -
       ((if x + 5 = 0 ∨ x + 5 = 1 then 2 else if x + 5 = 2 ∨ x + 5 = 7 then 0 else 1 : Nat) : ZMod 11)) =
      (match x.val with | 1 => -1 | 2 => 1 | 5 => 1 | 7 => -2 | 8 => 1 | _ => 0) := by decide
  have hm5' : ∑ x : ZMod 11, colSum S x *
      (match x.val with | 1 => -1 | 2 => 1 | 5 => 1 | 7 => -2 | 8 => 1 | _ => 0) = 0 := by
    calc
      ∑ x : ZMod 11, colSum S x *
          (match x.val with | 1 => -1 | 2 => 1 | 5 => 1 | 7 => -2 | 8 => 1 | _ => 0)
        = ∑ x : ZMod 11, colSum S x *
            (((if x - 5 = 0 ∨ x - 5 = 1 then 2 else if x - 5 = 2 ∨ x - 5 = 7 then 0 else 1 : Nat) : ZMod 11) -
             ((if x + 5 = 0 ∨ x + 5 = 1 then 2 else if x + 5 = 2 ∨ x + 5 = 7 then 0 else 1 : Nat) : ZMod 11)) := by
            apply sum_congr rfl; intro x _; rw [← hcoeff x]
      _ = 0 := hm5
  rw [sum_zmod11] at hm5'
  simp only [eval_zmod11_val] at hm5'
  rw [hs1, hs2, hs7] at hm5'
  have heq : colSum S 5 + colSum S 8 = d1 := by linear_combination hm5'
  have hp5 : (5, colSum S 5) ∈ S := hmem 5 (by decide) (by decide) (by decide) (by decide)
  have hp8 : (8, colSum S 8) ∈ S := hmem 8 (by decide) (by decide) (by decide) (by decide)
  have hsum : ((5, colSum S 5) : GroupPoints 11) + (8, colSum S 8) = (1, 0) + (1, d1) := by
    apply Prod.ext
    · show (5 : ZMod 11) + 8 = 1 + 1; decide
    · simpa using heq
  rcases hS _ hp5 _ hp8 _ h10 _ h1d hsum with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact (by decide : (5 : ZMod 11) ≠ 1) (congrArg Prod.fst h1)
  · exact (by decide : (5 : ZMod 11) ≠ 1) (congrArg Prod.fst h1)

private lemma full11_24_1 : ∑ x : ZMod 11,
    (if x = 0 ∨ x = 1 then 2 else if x = 2 ∨ x = 4 then 0 else 1) *
    (if x - 1 = 0 ∨ x - 1 = 1 then 2 else if x - 1 = 2 ∨ x - 1 = 4 then 0 else 1) = 11 := by decide
private lemma full11_24_2 : ∑ x : ZMod 11,
    (if x = 0 ∨ x = 1 then 2 else if x = 2 ∨ x = 4 then 0 else 1) *
    (if x - 2 = 0 ∨ x - 2 = 1 then 2 else if x - 2 = 2 ∨ x - 2 = 4 then 0 else 1) = 11 := by decide
private lemma full11_24_5 : ∑ x : ZMod 11,
    (if x = 0 ∨ x = 1 then 2 else if x = 2 ∨ x = 4 then 0 else 1) *
    (if x - 5 = 0 ∨ x - 5 = 1 then 2 else if x - 5 = 2 ∨ x - 5 = 4 then 0 else 1) = 11 := by decide
private lemma coeff11_24_1 : ∀ x : ZMod 11,
    (((if x - 1 = 0 ∨ x - 1 = 1 then 2 else if x - 1 = 2 ∨ x - 1 = 4 then 0 else 1 : Nat) : ZMod 11) -
     ((if x + 1 = 0 ∨ x + 1 = 1 then 2 else if x + 1 = 2 ∨ x + 1 = 4 then 0 else 1 : Nat) : ZMod 11)) =
    (match x.val with | 0 => -1 | 1 => 2 | 2 => 1 | 5 => -1 | 10 => -1 | _ => 0) := by decide
private lemma coeff11_24_2 : ∀ x : ZMod 11,
    (((if x - 2 = 0 ∨ x - 2 = 1 then 2 else if x - 2 = 2 ∨ x - 2 = 4 then 0 else 1 : Nat) : ZMod 11) -
     ((if x + 2 = 0 ∨ x + 2 = 1 then 2 else if x + 2 = 2 ∨ x + 2 = 4 then 0 else 1 : Nat) : ZMod 11)) =
    (match x.val with | 0 => 1 | 2 => 2 | 3 => 1 | 4 => -1 | 6 => -1 | 9 => -1 | 10 => -1 | _ => 0) := by decide
private lemma coeff11_24_5 : ∀ x : ZMod 11,
    (((if x - 5 = 0 ∨ x - 5 = 1 then 2 else if x - 5 = 2 ∨ x - 5 = 4 then 0 else 1 : Nat) : ZMod 11) -
     ((if x + 5 = 0 ∨ x + 5 = 1 then 2 else if x + 5 = 2 ∨ x + 5 = 4 then 0 else 1 : Nat) : ZMod 11)) =
    (match x.val with | 5 => 1 | 7 => -2 | 8 => 1 | 9 => -1 | 10 => 1 | _ => 0) := by decide

private lemma refute_11_24 {S : Finset (GroupPoints 11)} {d1 : ZMod 11}
    (hcard : S.card = 11) (hS : IsSidon S)
    (hd0 : d1 ≠ 0) (hd1 : d1 ≠ 1) (hdm1 : d1 ≠ -1)
    (h00 : (0, 0) ∈ S) (h01 : (0, 1) ∈ S) (h10 : (1, 0) ∈ S) (h1d : (1, d1) ∈ S)
    (hprof : ∀ c : ZMod 11,
      (col S c).card = if c = 0 ∨ c = 1 then 2 else if c = 2 ∨ c = 4 then 0 else 1) : False := by
  obtain ⟨T, d, _, hTs, hdlo, hdhi, h00T, h01T, h10T, h1dT, hprofT⟩ :=
    @reduce_d1_half 11 fact11 S d1 2 4 (by decide) hcard hS hd0 hd1 hdm1 h00 h01 h10 h1d hprof
  have hd_ne0 : d ≠ 0 := by intro h; subst h; simp at hdlo
  obtain ⟨hs0, hs1, hs2, hs4, hmem⟩ :=
    colSum_canonical_11 hd_ne0 (by decide) (by decide) (by decide) (by decide) h00T h01T h10T h1dT hprofT
  have hm1 := @first_moment_eq_zero 11 fact11 T hTs (by decide : (2 : ZMod 11) ≠ 0) 1 (by decide : (1 : ZMod 11) ≠ 0) (by simp only [hprofT]; exact full11_24_1)
  have hm2 := @first_moment_eq_zero 11 fact11 T hTs (by decide : (2 : ZMod 11) ≠ 0) 2 (by decide : (2 : ZMod 11) ≠ 0) (by simp only [hprofT]; exact full11_24_2)
  have hm5 := @first_moment_eq_zero 11 fact11 T hTs (by decide : (2 : ZMod 11) ≠ 0) 5 (by decide : (5 : ZMod 11) ≠ 0) (by simp only [hprofT]; exact full11_24_5)
  simp only [hprofT] at hm1 hm2 hm5
  have h11 : (11 : ZMod 11) = 0 := by decide
  have hm1' : -colSum T 0 + 2 * colSum T 1 + colSum T 2 - colSum T 5 - colSum T 10 = 0 := by
    have hs : ∑ x : ZMod 11, colSum T x *
        (match x.val with | 0 => -1 | 1 => 2 | 2 => 1 | 5 => -1 | 10 => -1 | _ => 0) = 0 := by
      calc _ = _ := sum_congr rfl fun x _ => by rw [← coeff11_24_1 x]
        _ = 0 := hm1
    rw [sum_zmod11] at hs; simp only [eval_zmod11_val] at hs; linear_combination hs
  have hm2' : colSum T 0 + 2 * colSum T 2 + colSum T 3 - colSum T 4 - colSum T 6 - colSum T 9 - colSum T 10 = 0 := by
    have hs : ∑ x : ZMod 11, colSum T x *
        (match x.val with | 0 => 1 | 2 => 2 | 3 => 1 | 4 => -1 | 6 => -1 | 9 => -1 | 10 => -1 | _ => 0) = 0 := by
      calc _ = _ := sum_congr rfl fun x _ => by rw [← coeff11_24_2 x]
        _ = 0 := hm2
    rw [sum_zmod11] at hs; simp only [eval_zmod11_val] at hs; linear_combination hs
  have hm5' : colSum T 5 - 2 * colSum T 7 + colSum T 8 - colSum T 9 + colSum T 10 = 0 := by
    have hs : ∑ x : ZMod 11, colSum T x *
        (match x.val with | 5 => 1 | 7 => -2 | 8 => 1 | 9 => -1 | 10 => 1 | _ => 0) = 0 := by
      calc _ = _ := sum_congr rfl fun x _ => by rw [← coeff11_24_5 x]
        _ = 0 := hm5
    rw [sum_zmod11] at hs; simp only [eval_zmod11_val] at hs; linear_combination hs
  rw [hs0, hs1, hs2] at hm1'
  rw [hs0, hs2, hs4] at hm2'
  have hy5_eq : colSum T 5 = 2 * d + 10 + 10 * colSum T 10 := by
    linear_combination -hm1' - h11 * (1 + colSum T 10)
  have hy3_eq : colSum T 3 = colSum T 6 + colSum T 9 + colSum T 10 + 10 := by
    linear_combination hm2' - h11
  have hy7_eq : colSum T 7 = (2 * d + 10 + colSum T 8 + 10 * colSum T 9) * 6 := by
    linear_combination -6 * (hm5' + hm1') - h11 * (colSum T 7 + 6 + 6 * colSum T 9)
  have hchk : check11N d.val = true := by
    have hm : d.val ∈ ([2, 3, 4, 5] : List Nat) := by
      have : d.val ≤ 5 := by omega
      interval_cases d.val <;> decide
    exact List.all_eq_true.mp check11N_all d.val hm
  have hv0 := @valid_baseStateN 11 fact11 T d h00T h01T h10T h1dT
  have hinv2 : ((2 * 6 : Nat) : ZMod 11) = 1 := by decide
  have hm_pt : ∀ (c : Nat) (cz : ZMod 11), (c : ZMod 11) = cz →
      cz ≠ 0 → cz ≠ 1 → cz ≠ 2 → cz ≠ 4 →
      (((c : ZMod 11), ((colSum T cz).val : ZMod 11)) : GroupPoints 11) ∈ T := by
    intro c cz hcz h0 h1 h2 h4
    rw [hcz]; simpa using hmem cz h0 h1 h2 h4
  have hp10 := hm_pt 10 10 rfl (by decide) (by decide) (by decide) (by decide)
  have hp5 := hm_pt 5 5 rfl (by decide) (by decide) (by decide) (by decide)
  have hp6 := hm_pt 6 6 rfl (by decide) (by decide) (by decide) (by decide)
  have hp9 := hm_pt 9 9 rfl (by decide) (by decide) (by decide) (by decide)
  have hp3 := hm_pt 3 3 rfl (by decide) (by decide) (by decide) (by decide)
  have hp8 := hm_pt 8 8 rfl (by decide) (by decide) (by decide) (by decide)
  have hp7 := hm_pt 7 7 rfl (by decide) (by decide) (by decide) (by decide)
  have hv5 : (2 * d.val + 10 + 10 * (colSum T 10).val) % 11 = (colSum T 5).val := by
    calc (2 * d.val + 10 + 10 * (colSum T 10).val) % 11
      _ = ((2 * d.val + 10 + 10 * (colSum T 10).val : Nat) : ZMod 11).val := (ZMod.val_natCast _ _).symm
      _ = (colSum T 5).val := by congr 1; push_cast; simp [hy5_eq]
  have hv3 : ((colSum T 6).val + (colSum T 9).val + (colSum T 10).val + 10) % 11 = (colSum T 3).val := by
    calc ((colSum T 6).val + (colSum T 9).val + (colSum T 10).val + 10) % 11
      _ = (((colSum T 6).val + (colSum T 9).val + (colSum T 10).val + 10 : Nat) : ZMod 11).val := (ZMod.val_natCast _ _).symm
      _ = (colSum T 3).val := by congr 1; push_cast; simp [hy3_eq]
  have hv7 : ((2 * d.val + 10 + (colSum T 8).val + 10 * (colSum T 9).val) * 6) % 11 = (colSum T 7).val := by
    calc ((2 * d.val + 10 + (colSum T 8).val + 10 * (colSum T 9).val) * 6) % 11
      _ = (((2 * d.val + 10 + (colSum T 8).val + 10 * (colSum T 9).val) * 6 : Nat) : ZMod 11).val := (ZMod.val_natCast _ _).symm
      _ = (colSum T 7).val := by congr 1; push_cast; simp [hy7_eq]
  have hf0 : ∀ a ∈ (baseStateN 11 d.val).1, a.1 ∈ ([0, 1] : List Nat) := by
    intro a ha; simp [baseStateN, pushPtN] at ha; rcases ha with rfl | rfl | rfl | rfl <;> simp
  have hb10 : (badYsN 11 6 (baseStateN 11 d.val).1 (baseStateN 11 d.val).2 10).contains (colSum T 10).val = false :=
    not_contains_badYsN_of_fresh hinv2 hTs hv0 (by omega) (ZMod.val_lt _) hp10 (fresh_of_mem_list hf0 (by decide))
  have h1 := branchCheck_step hchk (mem_vals11 _) hb10
  have hv1 := valid_pushPtN hv0 (by omega) (ZMod.val_lt _) hp10
  have hf1 := pushPtN_fst_mem (q := 11) (px := 10) (py := (colSum T 10).val) hf0
  rw [hv5] at h1
  have hok5 : okPtN 11 _ _ 5 (colSum T 5).val = true :=
    okPtN_true_of_fresh hTs hv1 (by omega) (ZMod.val_lt _) hp5 (fresh_of_mem_list hf1 (by decide))
  have h2 := pushCheck_step h1 hok5
  have hv2 := valid_pushPtN hv1 (by omega) (ZMod.val_lt _) hp5
  have hf2 := pushPtN_fst_mem (q := 11) (px := 5) (py := (colSum T 5).val) hf1
  have hb6 : (badYsN 11 6 _ _ 6).contains (colSum T 6).val = false :=
    not_contains_badYsN_of_fresh hinv2 hTs hv2 (by omega) (ZMod.val_lt _) hp6 (fresh_of_mem_list hf2 (by decide))
  have h3 := branchCheck_step h2 (mem_vals11 _) hb6
  have hv3s := valid_pushPtN hv2 (by omega) (ZMod.val_lt _) hp6
  have hf3 := pushPtN_fst_mem (q := 11) (px := 6) (py := (colSum T 6).val) hf2
  have hb9 : (badYsN 11 6 _ _ 9).contains (colSum T 9).val = false :=
    not_contains_badYsN_of_fresh hinv2 hTs hv3s (by omega) (ZMod.val_lt _) hp9 (fresh_of_mem_list hf3 (by decide))
  have h4 := branchCheck_step h3 (mem_vals11 _) hb9
  have hv4 := valid_pushPtN hv3s (by omega) (ZMod.val_lt _) hp9
  have hf4 := pushPtN_fst_mem (q := 11) (px := 9) (py := (colSum T 9).val) hf3
  rw [hv3] at h4
  have hok3 : okPtN 11 _ _ 3 (colSum T 3).val = true :=
    okPtN_true_of_fresh hTs hv4 (by omega) (ZMod.val_lt _) hp3 (fresh_of_mem_list hf4 (by decide))
  have h5 := pushCheck_step h4 hok3
  have hv5s := valid_pushPtN hv4 (by omega) (ZMod.val_lt _) hp3
  have hf5 := pushPtN_fst_mem (q := 11) (px := 3) (py := (colSum T 3).val) hf4
  have hb8 : (badYsN 11 6 _ _ 8).contains (colSum T 8).val = false :=
    not_contains_badYsN_of_fresh hinv2 hTs hv5s (by omega) (ZMod.val_lt _) hp8 (fresh_of_mem_list hf5 (by decide))
  have h6 := branchCheck_step h5 (mem_vals11 _) hb8
  have hv6 := valid_pushPtN hv5s (by omega) (ZMod.val_lt _) hp8
  have hf6 := pushPtN_fst_mem (q := 11) (px := 8) (py := (colSum T 8).val) hf5
  rw [hv7] at h6
  have hok7 : okPtN 11 _ _ 7 (colSum T 7).val = true :=
    okPtN_true_of_fresh hTs hv6 (by omega) (ZMod.val_lt _) hp7 (fresh_of_mem_list hf6 (by decide))
  rw [hok7] at h6
  exact Bool.noConfusion h6

private lemma solve_11 (S : Finset (GroupPoints 11)) (hcard : S.card = 11) (hS : IsSidon S)
    (a b : ZMod 11) (hab : a ≠ 0 ∨ b ≠ 0) :
    (S.offDiag.filter fun p => a * p.1.1 + b * p.1.2 = a * p.2.1 + b * p.2.2).card ≠ 4 := by
  intro h4
  obtain ⟨S0, hcard0, hS0, h40⟩ := @reduce_to_first_coord 11 fact11 S hcard hS a b hab h4
  obtain ⟨T, d1, e1, e2, hTc, hTs, hene, he10, he11, he20, he21,
    hd0, hd1, hdm1, h00, h01, h10, h1d, hprof⟩ := @normalize_cols_01 11 fact11 S0 hcard0 hS0 h40
  have hbound : ∀ dx : ZMod 11, dx ≠ 0 →
      (∑ x : ZMod 11,
        (if x = 0 ∨ x = 1 then 2 else if x = e1 ∨ x = e2 then 0 else 1) *
        (if x - dx = 0 ∨ x - dx = 1 then 2 else if x - dx = e1 ∨ x - dx = e2 then 0 else 1)) ≤ 11 := by
    intro dx hdx
    simpa [hprof] using @col_diff_card_le 11 fact11 T hTs dx hdx
  have hcases := valid_empty_11 e1 e2 hene he10 he11 he20 he21 hbound
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact refute_11_24 hTc hTs hd0 hd1 hdm1 h00 h01 h10 h1d hprof
  · exact refute_11_24 hTc hTs hd0 hd1 hdm1 h00 h01 h10 h1d (fun c => by rw [hprof c]; revert c; decide)
  · exact refute_11_27 hTs hd0 h00 h01 h10 h1d hprof
  · exact refute_11_27 hTs hd0 h00 h01 h10 h1d (fun c => by rw [hprof c]; revert c; decide)
  · obtain ⟨T', d1', hTc', hTs', hd0', _, _, h00', h01', h10', h1d', hprof'⟩ :=
      @mirror_swap 11 fact11 T d1 5 10 hTc hTs hd0 h00 h01 h10 h1d hprof
    exact refute_11_27 hTs' hd0' h00' h01' h10' h1d' (fun c => by rw [hprof' c]; revert c; decide)
  · obtain ⟨T', d1', hTc', hTs', hd0', _, _, h00', h01', h10', h1d', hprof'⟩ :=
      @mirror_swap 11 fact11 T d1 10 5 hTc hTs hd0 h00 h01 h10 h1d hprof
    exact refute_11_27 hTs' hd0' h00' h01' h10' h1d' (fun c => by rw [hprof' c]; revert c; decide)
  · obtain ⟨T', d1', hTc', hTs', hd0', hd1', hdm1', h00', h01', h10', h1d', hprof'⟩ :=
      @mirror_swap 11 fact11 T d1 8 10 hTc hTs hd0 h00 h01 h10 h1d hprof
    exact refute_11_24 hTc' hTs' hd0' hd1' hdm1' h00' h01' h10' h1d' (fun c => by rw [hprof' c]; revert c; decide)
  · obtain ⟨T', d1', hTc', hTs', hd0', hd1', hdm1', h00', h01', h10', h1d', hprof'⟩ :=
      @mirror_swap 11 fact11 T d1 10 8 hTc hTs hd0 h00 h01 h10 h1d hprof
    exact refute_11_24 hTc' hTs' hd0' hd1' hdm1' h00' h01' h10' h1d' (fun c => by rw [hprof' c]; revert c; decide)

end Prime11

section Prime13

private theorem fact13 : Fact (Nat.Prime 13) := ⟨by decide⟩

private lemma eval_zmod13_val :
    ((0 : ZMod 13).val = 0) ∧ ((1 : ZMod 13).val = 1) ∧ ((2 : ZMod 13).val = 2) ∧
    ((3 : ZMod 13).val = 3) ∧ ((4 : ZMod 13).val = 4) ∧ ((5 : ZMod 13).val = 5) ∧
    ((6 : ZMod 13).val = 6) ∧ ((7 : ZMod 13).val = 7) ∧ ((8 : ZMod 13).val = 8) ∧
    ((9 : ZMod 13).val = 9) ∧ ((10 : ZMod 13).val = 10) ∧ ((11 : ZMod 13).val = 11) ∧
    ((12 : ZMod 13).val = 12) := by decide

private lemma valid_empty_13 (e1 e2 : ZMod 13)
    (hene : e1 ≠ e2) (he10 : e1 ≠ 0) (he11 : e1 ≠ 1) (he20 : e2 ≠ 0) (he21 : e2 ≠ 1)
    (hbound : ∀ dx : ZMod 13, dx ≠ 0 →
      (∑ x : ZMod 13,
        (if x = 0 ∨ x = 1 then 2 else if x = e1 ∨ x = e2 then 0 else 1) *
        (if x - dx = 0 ∨ x - dx = 1 then 2 else if x - dx = e1 ∨ x - dx = e2 then 0 else 1)) ≤ 13) :
    (e1 = 2 ∧ e2 = 4) ∨ (e1 = 4 ∧ e2 = 2) ∨
    (e1 = 2 ∧ e2 = 8) ∨ (e1 = 8 ∧ e2 = 2) ∨
    (e1 = 6 ∧ e2 = 12) ∨ (e1 = 12 ∧ e2 = 6) ∨
    (e1 = 10 ∧ e2 = 12) ∨ (e1 = 12 ∧ e2 = 10) := by
  revert e1 e2
  decide

private lemma sum_zmod13 (f : ZMod 13 → ZMod 13) :
    ∑ x : ZMod 13, f x =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 := by
  have h : (univ : Finset (ZMod 13)) =
      ⟨([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12] : List (ZMod 13)), by decide⟩ := by decide
  rw [h]
  simp [Finset.sum, add_assoc]

private lemma colSum_canonical_13 {S : Finset (GroupPoints 13)} {d1 e1 e2 : ZMod 13}
    (hd0 : d1 ≠ 0) (he10 : e1 ≠ 0) (he11 : e1 ≠ 1) (he20 : e2 ≠ 0) (he21 : e2 ≠ 1)
    (h00 : (0, 0) ∈ S) (h01 : (0, 1) ∈ S) (h10 : (1, 0) ∈ S) (h1d : (1, d1) ∈ S)
    (hprof : ∀ c : ZMod 13,
      (col S c).card = if c = 0 ∨ c = 1 then 2 else if c = e1 ∨ c = e2 then 0 else 1) :
    colSum S 0 = 1 ∧ colSum S 1 = d1 ∧ colSum S e1 = 0 ∧ colSum S e2 = 0 ∧
      ∀ c : ZMod 13, c ≠ 0 → c ≠ 1 → c ≠ e1 → c ≠ e2 → (c, colSum S c) ∈ S := by
  have hc0 : col S 0 = {(0, 0), (0, 1)} := by
    symm
    apply eq_of_subset_of_card_le
    · intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact mem_filter.mpr ⟨h00, rfl⟩
      · exact mem_filter.mpr ⟨h01, rfl⟩
    · rw [card_pair (by decide), hprof 0]; simp
  have hc1 : col S 1 = {(1, 0), (1, d1)} := by
    symm
    apply eq_of_subset_of_card_le
    · intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact mem_filter.mpr ⟨h10, rfl⟩
      · exact mem_filter.mpr ⟨h1d, rfl⟩
    · rw [card_pair (by intro h; exact hd0 (congrArg Prod.snd h).symm), hprof 1]; simp
  have hce1 : col S e1 = ∅ := by
    apply card_eq_zero.mp
    rw [hprof e1, if_neg (not_or.mpr ⟨he10, he11⟩)]
    simp
  have hce2 : col S e2 = ∅ := by
    apply card_eq_zero.mp
    rw [hprof e2, if_neg (not_or.mpr ⟨he20, he21⟩)]
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [colSum, hc0, sum_pair (by decide : ((0, 0) : GroupPoints 13) ≠ (0, 1))]; simp
  · rw [colSum, hc1, sum_pair (by intro h; exact hd0 (congrArg Prod.snd h).symm : ((1, 0) : GroupPoints 13) ≠ (1, d1))]; simp
  · rw [colSum, hce1]; simp
  · rw [colSum, hce2]; simp
  · intro c h0 h1 he1' he2'
    have hcard1 : (col S c).card = 1 := by
      rw [hprof c, if_neg (not_or.mpr ⟨h0, h1⟩), if_neg (not_or.mpr ⟨he1', he2'⟩)]
    obtain ⟨p, hp⟩ := card_eq_one.mp hcard1
    have hpm : p ∈ col S c := by rw [hp]; simp
    have hpS : p ∈ S := (mem_filter.mp hpm).1
    have hpx : p.1 = c := (mem_filter.mp hpm).2
    have hcs : colSum S c = p.2 := by rw [colSum, hp]; simp
    rw [hcs, ← hpx]
    exact hpS

private lemma refute_13_28 {S : Finset (GroupPoints 13)} {d1 : ZMod 13}
    (hS : IsSidon S) (hd0 : d1 ≠ 0)
    (h00 : (0, 0) ∈ S) (h01 : (0, 1) ∈ S) (h10 : (1, 0) ∈ S) (h1d : (1, d1) ∈ S)
    (hprof : ∀ c : ZMod 13,
      (col S c).card = if c = 0 ∨ c = 1 then 2 else if c = 2 ∨ c = 8 then 0 else 1) : False := by
  obtain ⟨_, hs1, hs2, hs8, hmem⟩ :=
    colSum_canonical_13 hd0 (by decide) (by decide) (by decide) (by decide) h00 h01 h10 h1d hprof
  have hfull6 : ∑ x : ZMod 13, (col S x).card * (col S (x - 6)).card = 13 := by
    simp only [hprof]; decide
  have hm6 := @first_moment_eq_zero 13 fact13 S hS (by decide : (2 : ZMod 13) ≠ 0) 6 (by decide : (6 : ZMod 13) ≠ 0) hfull6
  simp only [hprof] at hm6
  have hcoeff : ∀ x : ZMod 13,
      (((if x - 6 = 0 ∨ x - 6 = 1 then 2 else if x - 6 = 2 ∨ x - 6 = 8 then 0 else 1 : Nat) : ZMod 13) -
       ((if x + 6 = 0 ∨ x + 6 = 1 then 2 else if x + 6 = 2 ∨ x + 6 = 8 then 0 else 1 : Nat) : ZMod 13)) =
      (match x.val with | 1 => -1 | 2 => 1 | 6 => 1 | 8 => -2 | 9 => 1 | _ => 0) := by decide
  have hm6' : ∑ x : ZMod 13, colSum S x *
      (match x.val with | 1 => -1 | 2 => 1 | 6 => 1 | 8 => -2 | 9 => 1 | _ => 0) = 0 := by
    calc _ = _ := sum_congr rfl fun x _ => by rw [← hcoeff x]
      _ = 0 := hm6
  rw [sum_zmod13] at hm6'
  simp only [eval_zmod13_val] at hm6'
  rw [hs1, hs2, hs8] at hm6'
  have heq : colSum S 6 + colSum S 9 = d1 := by linear_combination hm6'
  have hp6 : (6, colSum S 6) ∈ S := hmem 6 (by decide) (by decide) (by decide) (by decide)
  have hp9 : (9, colSum S 9) ∈ S := hmem 9 (by decide) (by decide) (by decide) (by decide)
  have hsum : ((6, colSum S 6) : GroupPoints 13) + (9, colSum S 9) = (1, 0) + (1, d1) := by
    apply Prod.ext
    · show (6 : ZMod 13) + 9 = 1 + 1; decide
    · simpa using heq
  rcases hS _ hp6 _ hp9 _ h10 _ h1d hsum with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact (by decide : (6 : ZMod 13) ≠ 1) (congrArg Prod.fst h1)
  · exact (by decide : (6 : ZMod 13) ≠ 1) (congrArg Prod.fst h1)

private lemma full13_24_1 : ∑ x : ZMod 13,
    (if x = 0 ∨ x = 1 then 2 else if x = 2 ∨ x = 4 then 0 else 1) *
    (if x - 1 = 0 ∨ x - 1 = 1 then 2 else if x - 1 = 2 ∨ x - 1 = 4 then 0 else 1) = 13 := by decide
private lemma full13_24_2 : ∑ x : ZMod 13,
    (if x = 0 ∨ x = 1 then 2 else if x = 2 ∨ x = 4 then 0 else 1) *
    (if x - 2 = 0 ∨ x - 2 = 1 then 2 else if x - 2 = 2 ∨ x - 2 = 4 then 0 else 1) = 13 := by decide
private lemma full13_24_5 : ∑ x : ZMod 13,
    (if x = 0 ∨ x = 1 then 2 else if x = 2 ∨ x = 4 then 0 else 1) *
    (if x - 5 = 0 ∨ x - 5 = 1 then 2 else if x - 5 = 2 ∨ x - 5 = 4 then 0 else 1) = 13 := by decide
private lemma full13_24_6 : ∑ x : ZMod 13,
    (if x = 0 ∨ x = 1 then 2 else if x = 2 ∨ x = 4 then 0 else 1) *
    (if x - 6 = 0 ∨ x - 6 = 1 then 2 else if x - 6 = 2 ∨ x - 6 = 4 then 0 else 1) = 13 := by decide
private lemma coeff13_24_1 : ∀ x : ZMod 13,
    (((if x - 1 = 0 ∨ x - 1 = 1 then 2 else if x - 1 = 2 ∨ x - 1 = 4 then 0 else 1 : Nat) : ZMod 13) -
     ((if x + 1 = 0 ∨ x + 1 = 1 then 2 else if x + 1 = 2 ∨ x + 1 = 4 then 0 else 1 : Nat) : ZMod 13)) =
    (match x.val with | 0 => -1 | 1 => 2 | 2 => 1 | 5 => -1 | 12 => -1 | _ => 0) := by decide
private lemma coeff13_24_2 : ∀ x : ZMod 13,
    (((if x - 2 = 0 ∨ x - 2 = 1 then 2 else if x - 2 = 2 ∨ x - 2 = 4 then 0 else 1 : Nat) : ZMod 13) -
     ((if x + 2 = 0 ∨ x + 2 = 1 then 2 else if x + 2 = 2 ∨ x + 2 = 4 then 0 else 1 : Nat) : ZMod 13)) =
    (match x.val with | 0 => 1 | 2 => 2 | 3 => 1 | 4 => -1 | 6 => -1 | 11 => -1 | 12 => -1 | _ => 0) := by decide
private lemma coeff13_24_5 : ∀ x : ZMod 13,
    (((if x - 5 = 0 ∨ x - 5 = 1 then 2 else if x - 5 = 2 ∨ x - 5 = 4 then 0 else 1 : Nat) : ZMod 13) -
     ((if x + 5 = 0 ∨ x + 5 = 1 then 2 else if x + 5 = 2 ∨ x + 5 = 4 then 0 else 1 : Nat) : ZMod 13)) =
    (match x.val with | 5 => 1 | 6 => 1 | 7 => -1 | 8 => -1 | 9 => -2 | 10 => 1 | 12 => 1 | _ => 0) := by decide
private lemma coeff13_24_6 : ∀ x : ZMod 13,
    (((if x - 6 = 0 ∨ x - 6 = 1 then 2 else if x - 6 = 2 ∨ x - 6 = 4 then 0 else 1 : Nat) : ZMod 13) -
     ((if x + 6 = 0 ∨ x + 6 = 1 then 2 else if x + 6 = 2 ∨ x + 6 = 4 then 0 else 1 : Nat) : ZMod 13)) =
    (match x.val with | 6 => 1 | 8 => -2 | 9 => 1 | 10 => -1 | 11 => 1 | _ => 0) := by decide

private lemma moments_13_24 {T : Finset (GroupPoints 13)} {d : ZMod 13}
    (hTs : IsSidon T) (hs0 : colSum T 0 = 1) (hs1 : colSum T 1 = d)
    (hs2 : colSum T 2 = 0) (hs4 : colSum T 4 = 0)
    (hprofT : ∀ c : ZMod 13,
      (col T c).card = if c = 0 ∨ c = 1 then 2 else if c = 2 ∨ c = 4 then 0 else 1) :
    colSum T 5 = 2 * d + 12 + 12 * colSum T 12 ∧
    colSum T 3 = colSum T 6 + colSum T 11 + colSum T 12 + 12 ∧
    colSum T 10 = colSum T 6 + colSum T 9 + colSum T 11 + 11 * colSum T 8 ∧
    colSum T 7 = 2 * d + 12 + colSum T 6 + 12 * colSum T 8 + 11 * colSum T 9 + colSum T 10 := by
  have hm1 := @first_moment_eq_zero 13 fact13 T hTs (by decide : (2 : ZMod 13) ≠ 0) 1 (by decide : (1 : ZMod 13) ≠ 0) (by simp only [hprofT]; exact full13_24_1)
  have hm2 := @first_moment_eq_zero 13 fact13 T hTs (by decide : (2 : ZMod 13) ≠ 0) 2 (by decide : (2 : ZMod 13) ≠ 0) (by simp only [hprofT]; exact full13_24_2)
  have hm5 := @first_moment_eq_zero 13 fact13 T hTs (by decide : (2 : ZMod 13) ≠ 0) 5 (by decide : (5 : ZMod 13) ≠ 0) (by simp only [hprofT]; exact full13_24_5)
  have hm6 := @first_moment_eq_zero 13 fact13 T hTs (by decide : (2 : ZMod 13) ≠ 0) 6 (by decide : (6 : ZMod 13) ≠ 0) (by simp only [hprofT]; exact full13_24_6)
  simp only [hprofT] at hm1 hm2 hm5 hm6
  have h13 : (13 : ZMod 13) = 0 := by decide
  have hm1' : -colSum T 0 + 2 * colSum T 1 + colSum T 2 - colSum T 5 - colSum T 12 = 0 := by
    have hs : ∑ x : ZMod 13, colSum T x *
        (match x.val with | 0 => -1 | 1 => 2 | 2 => 1 | 5 => -1 | 12 => -1 | _ => 0) = 0 := by
      calc _ = _ := sum_congr rfl fun x _ => by rw [← coeff13_24_1 x]
        _ = 0 := hm1
    rw [sum_zmod13] at hs; simp only [eval_zmod13_val] at hs; linear_combination hs
  have hm2' : colSum T 0 + 2 * colSum T 2 + colSum T 3 - colSum T 4 - colSum T 6 - colSum T 11 - colSum T 12 = 0 := by
    have hs : ∑ x : ZMod 13, colSum T x *
        (match x.val with | 0 => 1 | 2 => 2 | 3 => 1 | 4 => -1 | 6 => -1 | 11 => -1 | 12 => -1 | _ => 0) = 0 := by
      calc _ = _ := sum_congr rfl fun x _ => by rw [← coeff13_24_2 x]
        _ = 0 := hm2
    rw [sum_zmod13] at hs; simp only [eval_zmod13_val] at hs; linear_combination hs
  have hm5' : colSum T 5 + colSum T 6 - colSum T 7 - colSum T 8 - 2 * colSum T 9 + colSum T 10 + colSum T 12 = 0 := by
    have hs : ∑ x : ZMod 13, colSum T x *
        (match x.val with | 5 => 1 | 6 => 1 | 7 => -1 | 8 => -1 | 9 => -2 | 10 => 1 | 12 => 1 | _ => 0) = 0 := by
      calc _ = _ := sum_congr rfl fun x _ => by rw [← coeff13_24_5 x]
        _ = 0 := hm5
    rw [sum_zmod13] at hs; simp only [eval_zmod13_val] at hs; linear_combination hs
  have hm6' : colSum T 6 - 2 * colSum T 8 + colSum T 9 - colSum T 10 + colSum T 11 = 0 := by
    have hs : ∑ x : ZMod 13, colSum T x *
        (match x.val with | 6 => 1 | 8 => -2 | 9 => 1 | 10 => -1 | 11 => 1 | _ => 0) = 0 := by
      calc _ = _ := sum_congr rfl fun x _ => by rw [← coeff13_24_6 x]
        _ = 0 := hm6
    rw [sum_zmod13] at hs; simp only [eval_zmod13_val] at hs; linear_combination hs
  rw [hs0, hs1, hs2] at hm1'
  rw [hs0, hs2, hs4] at hm2'
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination -hm1' - h13 * (1 + colSum T 12)
  · linear_combination hm2' - h13
  · linear_combination -hm6' - h13 * colSum T 8
  · linear_combination -(hm5' + hm1') - h13 * (1 + colSum T 8 + colSum T 9)

private lemma refute_13_24 {S : Finset (GroupPoints 13)} {d1 : ZMod 13}
    (hcard : S.card = 13) (hS : IsSidon S)
    (hd0 : d1 ≠ 0) (hd1 : d1 ≠ 1) (hdm1 : d1 ≠ -1)
    (h00 : (0, 0) ∈ S) (h01 : (0, 1) ∈ S) (h10 : (1, 0) ∈ S) (h1d : (1, d1) ∈ S)
    (hprof : ∀ c : ZMod 13,
      (col S c).card = if c = 0 ∨ c = 1 then 2 else if c = 2 ∨ c = 4 then 0 else 1) : False := by
  obtain ⟨T, d, _, hTs, hdlo, hdhi, h00T, h01T, h10T, h1dT, hprofT⟩ :=
    @reduce_d1_half 13 fact13 S d1 2 4 (by decide) hcard hS hd0 hd1 hdm1 h00 h01 h10 h1d hprof
  have hd_ne0 : d ≠ 0 := by intro h; subst h; simp at hdlo
  obtain ⟨hs0, hs1, hs2, hs4, hmem⟩ :=
    colSum_canonical_13 hd_ne0 (by decide) (by decide) (by decide) (by decide) h00T h01T h10T h1dT hprofT
  obtain ⟨hy5_eq, hy3_eq, hy10_eq, hy7_eq⟩ := moments_13_24 hTs hs0 hs1 hs2 hs4 hprofT
  have hchk : check13N d.val = true := by
    have : d.val ≤ 6 := by omega
    interval_cases hdv : d.val
    · exact check13N_2
    · exact check13N_3
    · exact check13N_4
    · exact check13N_5
    · exact check13N_6
  have hv0 := @valid_baseStateN 13 fact13 T d h00T h01T h10T h1dT
  have hinv2 : ((2 * 7 : Nat) : ZMod 13) = 1 := by decide
  have hm_pt : ∀ (c : Nat) (cz : ZMod 13), (c : ZMod 13) = cz →
      cz ≠ 0 → cz ≠ 1 → cz ≠ 2 → cz ≠ 4 →
      (((c : ZMod 13), ((colSum T cz).val : ZMod 13)) : GroupPoints 13) ∈ T := by
    intro c cz hcz h0 h1 h2 h4
    rw [hcz]; simpa using hmem cz h0 h1 h2 h4
  have hp12 := hm_pt 12 12 rfl (by decide) (by decide) (by decide) (by decide)
  have hp5 := hm_pt 5 5 rfl (by decide) (by decide) (by decide) (by decide)
  have hp6 := hm_pt 6 6 rfl (by decide) (by decide) (by decide) (by decide)
  have hp11 := hm_pt 11 11 rfl (by decide) (by decide) (by decide) (by decide)
  have hp3 := hm_pt 3 3 rfl (by decide) (by decide) (by decide) (by decide)
  have hp8 := hm_pt 8 8 rfl (by decide) (by decide) (by decide) (by decide)
  have hp9 := hm_pt 9 9 rfl (by decide) (by decide) (by decide) (by decide)
  have hp10 := hm_pt 10 10 rfl (by decide) (by decide) (by decide) (by decide)
  have hp7 := hm_pt 7 7 rfl (by decide) (by decide) (by decide) (by decide)
  have hv5 : (2 * d.val + 12 + 12 * (colSum T 12).val) % 13 = (colSum T 5).val := by
    calc (2 * d.val + 12 + 12 * (colSum T 12).val) % 13
      _ = ((2 * d.val + 12 + 12 * (colSum T 12).val : Nat) : ZMod 13).val := (ZMod.val_natCast _ _).symm
      _ = (colSum T 5).val := by congr 1; push_cast; simp [hy5_eq]
  have hv3 : ((colSum T 6).val + (colSum T 11).val + (colSum T 12).val + 12) % 13 = (colSum T 3).val := by
    calc ((colSum T 6).val + (colSum T 11).val + (colSum T 12).val + 12) % 13
      _ = (((colSum T 6).val + (colSum T 11).val + (colSum T 12).val + 12 : Nat) : ZMod 13).val := (ZMod.val_natCast _ _).symm
      _ = (colSum T 3).val := by congr 1; push_cast; simp [hy3_eq]
  have hv10 : ((colSum T 6).val + (colSum T 9).val + (colSum T 11).val + 11 * (colSum T 8).val) % 13 = (colSum T 10).val := by
    calc ((colSum T 6).val + (colSum T 9).val + (colSum T 11).val + 11 * (colSum T 8).val) % 13
      _ = (((colSum T 6).val + (colSum T 9).val + (colSum T 11).val + 11 * (colSum T 8).val : Nat) : ZMod 13).val := (ZMod.val_natCast _ _).symm
      _ = (colSum T 10).val := by congr 1; push_cast; simp [hy10_eq]
  have hv7 : (2 * d.val + 12 + (colSum T 6).val + 12 * (colSum T 8).val + 11 * (colSum T 9).val + (colSum T 10).val) % 13 = (colSum T 7).val := by
    calc (2 * d.val + 12 + (colSum T 6).val + 12 * (colSum T 8).val + 11 * (colSum T 9).val + (colSum T 10).val) % 13
      _ = ((2 * d.val + 12 + (colSum T 6).val + 12 * (colSum T 8).val + 11 * (colSum T 9).val + (colSum T 10).val : Nat) : ZMod 13).val := (ZMod.val_natCast _ _).symm
      _ = (colSum T 7).val := by congr 1; push_cast; simp [hy7_eq]
  have hf0 : ∀ a ∈ (baseStateN 13 d.val).1, a.1 ∈ ([0, 1] : List Nat) := by
    intro a ha; simp [baseStateN, pushPtN] at ha; rcases ha with rfl | rfl | rfl | rfl <;> simp
  have hb12 : (badYsN 13 7 (baseStateN 13 d.val).1 (baseStateN 13 d.val).2 12).contains (colSum T 12).val = false :=
    not_contains_badYsN_of_fresh hinv2 hTs hv0 (by omega) (ZMod.val_lt _) hp12 (fresh_of_mem_list hf0 (by decide))
  have h1 := branchCheck_step hchk (mem_vals13 _) hb12
  have hv1 := valid_pushPtN hv0 (by omega) (ZMod.val_lt _) hp12
  have hf1 := pushPtN_fst_mem (q := 13) (px := 12) (py := (colSum T 12).val) hf0
  rw [hv5] at h1
  have hok5 : okPtN 13 _ _ 5 (colSum T 5).val = true :=
    okPtN_true_of_fresh hTs hv1 (by omega) (ZMod.val_lt _) hp5 (fresh_of_mem_list hf1 (by decide))
  have h2 := pushCheck_step h1 hok5
  have hv2 := valid_pushPtN hv1 (by omega) (ZMod.val_lt _) hp5
  have hf2 := pushPtN_fst_mem (q := 13) (px := 5) (py := (colSum T 5).val) hf1
  have hb6 : (badYsN 13 7 _ _ 6).contains (colSum T 6).val = false :=
    not_contains_badYsN_of_fresh hinv2 hTs hv2 (by omega) (ZMod.val_lt _) hp6 (fresh_of_mem_list hf2 (by decide))
  have h3 := branchCheck_step h2 (mem_vals13 _) hb6
  have hv3s := valid_pushPtN hv2 (by omega) (ZMod.val_lt _) hp6
  have hf3 := pushPtN_fst_mem (q := 13) (px := 6) (py := (colSum T 6).val) hf2
  have hb11 : (badYsN 13 7 _ _ 11).contains (colSum T 11).val = false :=
    not_contains_badYsN_of_fresh hinv2 hTs hv3s (by omega) (ZMod.val_lt _) hp11 (fresh_of_mem_list hf3 (by decide))
  have h4 := branchCheck_step h3 (mem_vals13 _) hb11
  have hv4 := valid_pushPtN hv3s (by omega) (ZMod.val_lt _) hp11
  have hf4 := pushPtN_fst_mem (q := 13) (px := 11) (py := (colSum T 11).val) hf3
  rw [hv3] at h4
  have hok3 : okPtN 13 _ _ 3 (colSum T 3).val = true :=
    okPtN_true_of_fresh hTs hv4 (by omega) (ZMod.val_lt _) hp3 (fresh_of_mem_list hf4 (by decide))
  have h5 := pushCheck_step h4 hok3
  have hv5s := valid_pushPtN hv4 (by omega) (ZMod.val_lt _) hp3
  have hf5 := pushPtN_fst_mem (q := 13) (px := 3) (py := (colSum T 3).val) hf4
  have hb8 : (badYsN 13 7 _ _ 8).contains (colSum T 8).val = false :=
    not_contains_badYsN_of_fresh hinv2 hTs hv5s (by omega) (ZMod.val_lt _) hp8 (fresh_of_mem_list hf5 (by decide))
  have h6 := branchCheck_step h5 (mem_vals13 _) hb8
  have hv6 := valid_pushPtN hv5s (by omega) (ZMod.val_lt _) hp8
  have hf6 := pushPtN_fst_mem (q := 13) (px := 8) (py := (colSum T 8).val) hf5
  have hb9 : (badYsN 13 7 _ _ 9).contains (colSum T 9).val = false :=
    not_contains_badYsN_of_fresh hinv2 hTs hv6 (by omega) (ZMod.val_lt _) hp9 (fresh_of_mem_list hf6 (by decide))
  have h7 := branchCheck_step h6 (mem_vals13 _) hb9
  have hv7s := valid_pushPtN hv6 (by omega) (ZMod.val_lt _) hp9
  have hf7 := pushPtN_fst_mem (q := 13) (px := 9) (py := (colSum T 9).val) hf6
  rw [hv10] at h7
  have hok10 : okPtN 13 _ _ 10 (colSum T 10).val = true :=
    okPtN_true_of_fresh hTs hv7s (by omega) (ZMod.val_lt _) hp10 (fresh_of_mem_list hf7 (by decide))
  have h8 := pushCheck_step h7 hok10
  have hv8 := valid_pushPtN hv7s (by omega) (ZMod.val_lt _) hp10
  have hf8 := pushPtN_fst_mem (q := 13) (px := 10) (py := (colSum T 10).val) hf7
  rw [hv7] at h8
  have hok7 : okPtN 13 _ _ 7 (colSum T 7).val = true :=
    okPtN_true_of_fresh hTs hv8 (by omega) (ZMod.val_lt _) hp7 (fresh_of_mem_list hf8 (by decide))
  rw [hok7] at h8
  exact Bool.noConfusion h8

private lemma solve_13 (S : Finset (GroupPoints 13)) (hcard : S.card = 13) (hS : IsSidon S)
    (a b : ZMod 13) (hab : a ≠ 0 ∨ b ≠ 0) :
    (S.offDiag.filter fun p => a * p.1.1 + b * p.1.2 = a * p.2.1 + b * p.2.2).card ≠ 4 := by
  intro h4
  obtain ⟨S0, hcard0, hS0, h40⟩ := @reduce_to_first_coord 13 fact13 S hcard hS a b hab h4
  obtain ⟨T, d1, e1, e2, hTc, hTs, hene, he10, he11, he20, he21,
    hd0, hd1, hdm1, h00, h01, h10, h1d, hprof⟩ := @normalize_cols_01 13 fact13 S0 hcard0 hS0 h40
  have hbound : ∀ dx : ZMod 13, dx ≠ 0 →
      (∑ x : ZMod 13,
        (if x = 0 ∨ x = 1 then 2 else if x = e1 ∨ x = e2 then 0 else 1) *
        (if x - dx = 0 ∨ x - dx = 1 then 2 else if x - dx = e1 ∨ x - dx = e2 then 0 else 1)) ≤ 13 := by
    intro dx hdx
    simpa [hprof] using @col_diff_card_le 13 fact13 T hTs dx hdx
  have hcases := valid_empty_13 e1 e2 hene he10 he11 he20 he21 hbound
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact refute_13_24 hTc hTs hd0 hd1 hdm1 h00 h01 h10 h1d hprof
  · exact refute_13_24 hTc hTs hd0 hd1 hdm1 h00 h01 h10 h1d (fun c => by rw [hprof c]; revert c; decide)
  · exact refute_13_28 hTs hd0 h00 h01 h10 h1d hprof
  · exact refute_13_28 hTs hd0 h00 h01 h10 h1d (fun c => by rw [hprof c]; revert c; decide)
  · obtain ⟨T', d1', hTc', hTs', hd0', _, _, h00', h01', h10', h1d', hprof'⟩ :=
      @mirror_swap 13 fact13 T d1 6 12 hTc hTs hd0 h00 h01 h10 h1d hprof
    exact refute_13_28 hTs' hd0' h00' h01' h10' h1d' (fun c => by rw [hprof' c]; revert c; decide)
  · obtain ⟨T', d1', hTc', hTs', hd0', _, _, h00', h01', h10', h1d', hprof'⟩ :=
      @mirror_swap 13 fact13 T d1 12 6 hTc hTs hd0 h00 h01 h10 h1d hprof
    exact refute_13_28 hTs' hd0' h00' h01' h10' h1d' (fun c => by rw [hprof' c]; revert c; decide)
  · obtain ⟨T', d1', hTc', hTs', hd0', hd1', hdm1', h00', h01', h10', h1d', hprof'⟩ :=
      @mirror_swap 13 fact13 T d1 10 12 hTc hTs hd0 h00 h01 h10 h1d hprof
    exact refute_13_24 hTc' hTs' hd0' hd1' hdm1' h00' h01' h10' h1d' (fun c => by rw [hprof' c]; revert c; decide)
  · obtain ⟨T', d1', hTc', hTs', hd0', hd1', hdm1', h00', h01', h10', h1d', hprof'⟩ :=
      @mirror_swap 13 fact13 T d1 12 10 hTc hTs hd0 h00 h01 h10 h1d hprof
    exact refute_13_24 hTc' hTs' hd0' hd1' hdm1' h00' h01' h10' h1d' (fun c => by rw [hprof' c]; revert c; decide)

end Prime13

end OMA.Proof_arxiv_2107_05744_R3_H1_R1_H1_R2_H1

theorem OMA.solution : OMA.R_arxiv_2107_05744_R3_H1_R1_H1_R2.H1 := by
  intro q hq hlo hhi S hcard hS a b hab
  have hp : q.Prime := Fact.out
  interval_cases q
  · exact OMA.Proof_arxiv_2107_05744_R3_H1_R1_H1_R2_H1.solve_11 S hcard hS a b hab
  · exfalso; norm_num at hp
  · exact OMA.Proof_arxiv_2107_05744_R3_H1_R1_H1_R2_H1.solve_13 S hcard hS a b hab
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
  · exfalso; norm_num at hp
