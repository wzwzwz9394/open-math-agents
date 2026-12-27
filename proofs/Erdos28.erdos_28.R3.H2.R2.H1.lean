import OMAReductions.R_Erdos28_erdos_28_R3_H2_R2

/-!
# An excess of representations in a bounded additive basis

At a scale where the normalized Abel mean is at most two, the number of
sums with more than two ordered representations has a square-root bound.
Repeated positive differences yield just such sums, so a prefix of length
N has at most about √(2N) elements. Coverage forces this bound to be
almost sharp at N and 2N, but pairs from the upper half of the larger
prefix cannot help cover sums up to 2N.
-/

-- Credit: @zebramaster
-- Source: https://www.erdosproblems.com/28

open AdditiveCombinatorics Finset
open scoped Classical

-- Two distinct positive-difference pairs yield at least three ordered summands.
private theorem collision28 {B : Set ℕ} {x y z w : ℕ}
    (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B) (hw : w ∈ B)
    (hxy : y < x) (hzw : w < z) (he : x - y = z - w) (hne : x ≠ z) :
    2 < sumRep B (x + w) := by
  rw [sumRep_def, Finset.two_lt_card_iff]
  by_cases h : x = w
  · refine ⟨(x,w), (z,y), (y,z), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, hx, hy, hz, hw,
        Ne, Prod.mk.injEq, and_true] <;> omega
  · refine ⟨(x,w), (z,y), (w,x), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, hx, hy, hz, hw,
        Ne, Prod.mk.injEq, and_true] <;> omega

private theorem count28 (B : Set ℕ) (C N : ℕ) (cap : ∀ n, sumRep B n ≤ C) :
    let S := (Finset.Iic N).filter (· ∈ B)
    let T := (Finset.range (2*N+1)).filter (fun n => 2 < sumRep B n)
    S.card ^ 2 ≤ 2*N + S.card + 2*C^2*T.card := by
  intro S T
  let P := (S ×ˢ S).filter (fun p => p.2 < p.1)
  let R := fun n : ℕ => (Finset.HasAntidiagonal.antidiagonal n).filter
    (fun p => p.1 ∈ B ∧ p.2 ∈ B)
  let E := fun n => ((R n) ×ˢ (R n)).image (fun p => (p.1.1, p.2.2))
  let D := T.biUnion E
  have hD : D.card ≤ T.card * C^2 := by
    apply Finset.card_biUnion_le_card_mul
    intro n _
    have hr : (R n).card ≤ C := by simpa only [sumRep_def] using cap n
    exact Finset.card_image_le.trans (by rw [Finset.card_product, sq]; exact Nat.mul_le_mul hr hr)
  -- On the complement of the exceptional pairs the difference map is injective.
  let d := fun p : ℕ × ℕ => p.1 - p.2
  have inj : Set.InjOn d ↑(P \ D) := by
    rintro ⟨x,y⟩ hp ⟨z,w⟩ hq he
    simp only [Finset.mem_coe, P, S, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Iic] at hp hq
    rcases hp with ⟨⟨⟨⟨hxn,hx⟩,⟨_,hy⟩⟩,hxy⟩,hout⟩
    rcases hq with ⟨⟨⟨⟨_,hz⟩,⟨hwn,hw⟩⟩,hzw⟩,_⟩
    change x - y = z - w at he
    by_cases h : x = z
    · exact Prod.ext h (show y = w by omega)
    exfalso
    apply hout
    apply Finset.mem_biUnion.mpr
    refine ⟨x+w, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      collision28 hx hy hz hw hxy hzw he h⟩, ?_⟩
    refine Finset.mem_image.mpr ⟨((x,w),(z,y)), ?_, rfl⟩
    simp only [R, Finset.mem_product, Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal,
      hx, hy, hz, hw, and_true, true_and]
    omega
  have hgood : (P \ D).card ≤ N := by
    rw [← Finset.card_image_iff.mpr inj]
    have sub : (P \ D).image d ⊆ Finset.Ioc 0 N := by
      intro t ht
      obtain ⟨⟨x,y⟩,hp,rfl⟩ := Finset.mem_image.mp ht
      simp only [P, S, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_product,
        Finset.mem_Iic] at hp
      change x - y ∈ Finset.Ioc 0 N
      rw [Finset.mem_Ioc]
      omega
    simpa using Finset.card_le_card sub
  have hP : P.card ≤ N + T.card * C^2 := by
    have sub : P ⊆ P \ D ∪ D := by
      intro p hp
      by_cases h : p ∈ D
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp,h⟩)
    exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hgood hD))
  have sub : S ×ˢ S ⊆ P ∪ P.image Prod.swap ∪ S.image (fun x => (x,x)) := by
    rintro ⟨x,y⟩ hp
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
    rcases lt_trichotomy y x with h|h|h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp,h⟩))
    · subst y
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(y,x), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy,hx⟩,h⟩, rfl⟩))
  have hsq : S.card ^ 2 ≤ P.card + P.card + S.card := by
    rw [sq, ← Finset.card_product]
    exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left Finset.card_image_le _)) Finset.card_image_le))
  linarith only [hsq, hP]

private theorem lower28 (B : Set ℕ) (N : ℕ) (cover : ∀ n, 1 ≤ sumRep B n) :
    let S := (Finset.Iic (2*N)).filter (· ∈ B)
    let U := (Finset.Iic N).filter (· ∈ B)
    4*N + (S.card - U.card)^2 ≤ S.card ^ 2 + S.card := by
  intro S U
  have rep (n : ℕ) : ∃ p : ℕ × ℕ, p.1 + p.2 = n ∧ p.1 ∈ B ∧ p.2 ∈ B := by
    have hn := cover n
    rw [sumRep_def] at hn
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hn
    exact ⟨p, by simpa only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] using hp⟩
  choose p hp using rep
  let I := Finset.Iic (2*N)
  let X := I.image p
  let Y := I.image (fun n => (p n).swap)
  let Z := (S \ U) ×ˢ (S \ U)
  have pinj : Function.Injective p := by
    intro i j h
    rw [← (hp i).1, h, (hp j).1]
  have cx : X.card = 2*N + 1 := by
    rw [show X = I.image p from rfl, card_image_of_injOn pinj.injOn, Nat.card_Iic]
  have cy : Y.card = 2*N + 1 := by
    have inj : Function.Injective (fun n => (p n).swap) :=
      Prod.swap_injective.comp pinj
    unfold Y I
    rw [card_image_of_injOn inj.injOn, Nat.card_Iic]
  have su : U ⊆ S := by
    intro i hi
    simp only [U, S, mem_filter, mem_Iic] at hi ⊢
    exact ⟨by omega, hi.2⟩
  have cz : Z.card = (S.card - U.card)^2 := by
    unfold Z
    rw [card_product, card_sdiff_of_subset su, sq]
  have xy (v : ℕ × ℕ) (hv : v ∈ X ∪ Y) :
      v.1 + v.2 ≤ 2*N ∧ v.1 ∈ B ∧ v.2 ∈ B := by
    rcases mem_union.mp hv with h | h
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      exact ⟨(hp i).1.le.trans (mem_Iic.mp hi), (hp i).2⟩
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      exact ⟨(Nat.add_comm _ _).le.trans ((hp i).1.le.trans (mem_Iic.mp hi)),
        (hp i).2.2, (hp i).2.1⟩
  have ci : (X ∩ Y).card ≤ S.card := by
    apply le_trans _ (card_image_le (f := fun i : ℕ => (i,i)) (s := S))
    apply card_le_card
    intro v hv
    obtain ⟨hx, hy⟩ := mem_inter.mp hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨j, _, e⟩ := mem_image.mp hy
    have e' := congrArg (fun v : ℕ × ℕ => v.1 + v.2) e
    change (p j).2 + (p j).1 = (p i).1 + (p i).2 at e'
    rw [add_comm, (hp j).1, (hp i).1] at e'
    subst j
    have d : (p i).2 = (p i).1 := congrArg Prod.fst e
    apply mem_image.mpr
    refine ⟨(p i).1, mem_filter.mpr ⟨mem_Iic.mpr ?_, (hp i).2.1⟩, Prod.ext rfl d.symm⟩
    exact (Nat.le_add_right _ _).trans ((hp i).1.le.trans (mem_Iic.mp hi))
  have hdis : Disjoint (X ∪ Y) Z := by
    rw [disjoint_left]
    intro v hv hz
    obtain ⟨h, h₁, h₂⟩ := xy v hv
    have z := mem_product.mp hz
    have a := (mem_sdiff.mp z.1).2
    have b := (mem_sdiff.mp z.2).2
    simp only [U, mem_filter, mem_Iic, h₁, h₂, and_true] at a b
    omega
  have sub : ((X ∪ Y) ∪ Z) ⊆ S ×ˢ S := by
    intro v hv
    rcases mem_union.mp hv with h | h
    · obtain ⟨hs, h₁, h₂⟩ := xy v h
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_Iic.mpr (by omega), h₁⟩,
        mem_filter.mpr ⟨mem_Iic.mpr (by omega), h₂⟩⟩
    · obtain ⟨a,b⟩ := mem_product.mp h
      exact mem_product.mpr ⟨(mem_sdiff.mp a).1, (mem_sdiff.mp b).1⟩
  have bound := card_le_card sub
  rw [card_union_of_disjoint hdis, cz, card_product, ← sq] at bound
  have eq := card_union_add_card_inter X Y
  omega

private lemma diagonal28 (B : Set ℕ) (n : ℕ) (h : sumRep B n = 1) :
    n = 2 * (n / 2) ∧ n / 2 ∈ B := by
  rw [sumRep_def, Finset.card_eq_one] at h
  obtain ⟨⟨a, b⟩, e⟩ := h
  have hm : (a, b) ∈ (Finset.HasAntidiagonal.antidiagonal n).filter
      (fun p => p.1 ∈ B ∧ p.2 ∈ B) := by
    rw [e]
    exact Finset.mem_singleton_self _
  simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hm
  have hs : (b, a) ∈ (Finset.HasAntidiagonal.antidiagonal n).filter
      (fun p => p.1 ∈ B ∧ p.2 ∈ B) :=
    Finset.mem_filter.mpr ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr
      ((Nat.add_comm b a).trans hm.1), hm.2.2, hm.2.1⟩
  rw [e, Finset.mem_singleton] at hs
  have hba : b = a := congrArg Prod.fst hs
  exact ⟨by omega, (show n / 2 = a by omega).symm ▸ hm.2.1⟩

private theorem analytic28 (B : Set ℕ) (C M : ℕ) (cap : ∀ n, sumRep B n ≤ C)
    (cover : ∀ n, 1 ≤ sumRep B n) (r : ℝ) (hr : 0 < r) (hr1 : r < 1)
    (hM : (M : ℝ) * (1-r) ≤ 1 / 2)
    (hu : (1-r) * (∑' n : ℕ, (sumRep B n : ℝ) * r ^ n) ≤ 2) :
    (((Finset.range (M+1)).filter fun n => 2 < sumRep B n).card : ℝ) ≤
      2 * (∑' a : ℕ, if a ∈ B then r ^ a else 0) := by
  let S := (Finset.range (M + 1)).filter fun n => 2 < sumRep B n
  let E : ℕ → ℝ := fun n => if n ∈ S then r ^ n else 0
  let D : ℕ → ℝ := fun n => if n = 2 * (n / 2) ∧ n / 2 ∈ B then r ^ n else 0
  let F : ℕ → ℝ := fun a => if a ∈ B then r ^ a else 0
  let T : ℕ → ℝ := fun n => (sumRep B n : ℝ) * r ^ n
  have hg := summable_geometric_of_lt_one hr.le hr1
  have he : Summable E := by
    apply hg.of_nonneg_of_le <;> intro n <;> dsimp [E] <;> split <;> first | positivity | rfl
  have hd : Summable D := by
    apply hg.of_nonneg_of_le <;> intro n <;> dsimp [D] <;> split <;> first | positivity | rfl
  have hf : Summable F := by
    apply hg.of_nonneg_of_le <;> intro n <;> dsimp [F] <;> split <;> first | positivity | rfl
  have ht : Summable T := by
    refine (hg.mul_left (C : ℝ)).of_nonneg_of_le (fun n => by dsimp [T]; positivity) ?_
    intro n
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast cap n) (pow_nonneg hr.le n)
  have hdiag : ∑' n, D n ≤ ∑' a, F a := by
    have hinj : Function.Injective (fun a : ℕ => 2 * a) := by
      intro a b hab
      dsimp at hab
      omega
    have hs : Function.support D ⊆ Set.range (fun a : ℕ => 2 * a) := by
      intro n hn
      change D n ≠ 0 at hn
      by_cases hp : n = 2 * (n / 2) ∧ n / 2 ∈ B
      · exact ⟨n / 2, hp.1.symm⟩
      · exact (hn (if_neg hp)).elim
    rw [← hinj.tsum_eq hs]
    refine Summable.tsum_le_tsum ?_ (hd.comp_injective hinj) hf
    intro a
    dsimp [D, F]
    rw [show 2 * a / 2 = a by omega]
    by_cases ha : a ∈ B
    · rw [if_pos ⟨rfl, ha⟩, if_pos ha]
      exact pow_le_pow_of_le_one hr.le hr1.le (by omega)
    · rw [if_neg (fun h => ha h.2), if_neg ha]
  have hpoint : ∀ n : ℕ, 2 * r ^ n + E n ≤ T n + D n := by
    intro n
    have hd0 : 0 ≤ D n := by dsimp [D]; split <;> positivity
    have hp := pow_nonneg hr.le n
    by_cases hn : n ∈ S
    · have h3 : (3 : ℝ) ≤ sumRep B n := by exact_mod_cast (Finset.mem_filter.mp hn).2
      unfold E T
      rw [if_pos hn]
      linarith only [mul_le_mul_of_nonneg_right h3 hp, hd0]
    unfold E T
    rw [if_neg hn]
    rcases (cover n).eq_or_lt with h1 | h2
    · unfold D
      rw [if_pos (diagonal28 B n h1.symm), ← h1, Nat.cast_one]
      linarith
    · have h2' : (2 : ℝ) ≤ sumRep B n := by exact_mod_cast h2
      linarith only [mul_le_mul_of_nonneg_right h2' hp, hd0]
  have hsum := Summable.tsum_le_tsum hpoint ((hg.mul_left 2).add he) (ht.add hd)
  rw [(hg.mul_left 2).tsum_add he, ht.tsum_add hd, tsum_mul_left,
    tsum_geometric_of_lt_one hr.le hr1] at hsum
  have hut : ∑' n, T n ≤ 2 * (1-r)⁻¹ := by
    rw [le_mul_inv_iff₀ (sub_pos.mpr hr1), mul_comm]
    exact hu
  have hm : 1 / 2 ≤ r ^ M := by
    have h := one_add_mul_le_pow (show -2 ≤ r - 1 by linarith) M
    rw [show 1 + (r - 1) = r by ring] at h
    linarith only [hM, h]
  have hcard : (S.card : ℝ) * (1/2) ≤ ∑' n, E n := by
    calc
      _ = ∑ _n ∈ S, (1 / 2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ S, E n := by
        refine Finset.sum_le_sum fun n hn => ?_
        dsimp [E]
        rw [if_pos hn]
        exact hm.trans (pow_le_pow_of_le_one hr.le hr1.le
          (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hn).1)))
      _ ≤ _ := he.sum_le_tsum S (fun n hn => by dsimp [E]; rw [if_neg hn])
  change (S.card : ℝ) ≤ 2 * ∑' a, F a
  linarith only [hcard, hut, hsum, hdiag]

private theorem incompatible (t s u : ℕ) (ht : 1000 ≤ t)
    (hs : 100 * s ^ 2 ≤ 401 * t ^ 2 + 100 * s)
    (hu : 100 * u ^ 2 ≤ 201 * t ^ 2 + 100 * u)
    (hl : 4 * t ^ 2 + (s - u) ^ 2 ≤ s ^ 2 + s) : False := by
  have ht' : 1000 * t ≤ t ^ 2 := by nlinarith
  have hs' : s ≤ 3 * t := by
    by_contra! h
    have h₁ := Nat.mul_le_mul_right s h.le
    have h₂ := Nat.mul_le_mul_right (3 * t) h.le
    nlinarith
  have hu' : 2 * u ≤ 3 * t := by
    by_contra! h
    have h₁ := Nat.mul_le_mul_right (2 * u) h.le
    have h₂ := Nat.mul_le_mul_right (3 * t) h.le
    nlinarith
  have hb : 19 * t ≤ 10 * s := by
    by_contra! h
    have h₁ := Nat.mul_le_mul_right (10 * s) h.le
    have h₂ := Nat.mul_le_mul_right (19 * t) h.le
    nlinarith
  have hgap : 2 * t ≤ 5 * (s - u) := by omega
  have hsq := Nat.pow_le_pow_left hgap 2
  nlinarith only [hs, hl, hs', hsq, ht', ht]

theorem OMA.solution : OMA.R_Erdos28_erdos_28_R3_H2_R2.H1 := by
  intro B C _ bounds _ _ gen low
  have cover : ∀ n, 1 ≤ sumRep B n := fun n => (bounds n).1
  have cap : ∀ n, sumRep B n ≤ C := fun n => (bounds n).2
  let L := 1000 + 6400 * C ^ 2
  have hL : 1000 ≤ L := by unfold L; omega
  have hpos : 0 < (8 * (L : ℝ)) ^ 2 := by positivity
  obtain ⟨r, hr, hr1, hu⟩ := low (1 - 1 / (8 * (L : ℝ)) ^ 2)
    (sub_lt_self _ (by positivity))
  obtain ⟨hr0, hrL⟩ := max_lt_iff.mp hr
  let f := ∑' a : ℕ, if a ∈ B then r ^ a else 0
  have hf : 0 ≤ f := tsum_nonneg fun a => by split <;> positivity
  obtain ⟨eqn, bot, _⟩ := gen r hr0 hr1
  change 1 ≤ (1 - r) * f ^ 2 at bot
  change (1 - r) * f ^ 2 ≤ 2 at hu
  have hd : 0 < 1 - r := sub_pos.mpr hr1
  have hlarge : 8 * (L : ℝ) ≤ f := by
    have hh := (lt_div_iff₀ hpos).mp (show 1 - r < 1 / (8 * (L : ℝ)) ^ 2 by linarith)
    have hsq := lt_of_mul_lt_mul_left (hh.trans_le bot) hd.le
    nlinarith
  let t := ⌊f / 8⌋₊
  have hl : L ≤ t := Nat.le_floor (by linarith)
  have ht := hL.trans hl
  have hft : 8 * (t : ℝ) ≤ f := by
    have : (t : ℝ) ≤ f / 8 := Nat.floor_le (by positivity)
    linarith
  have htf : f ≤ 16 * (t : ℝ) := by
    have : f / 8 < (t : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1 : (1000 : ℝ) ≤ t := by exact_mod_cast ht
    linarith
  have upper (m : ℕ) (hm : m ≤ 2 * t ^ 2) :
      let S := (Finset.Iic m).filter (· ∈ B)
      100 * S.card ^ 2 ≤ 200 * m + t ^ 2 + 100 * S.card := by
    intro S
    have hM : ((2 * m : ℕ) : ℝ) * (1 - r) ≤ 1 / 2 := by
      have hm' : (m : ℝ) ≤ 2 * (t : ℝ) ^ 2 := by exact_mod_cast hm
      have hm'' : 8 * (m : ℝ) ≤ f ^ 2 := by nlinarith
      push_cast
      nlinarith only [mul_le_mul_of_nonneg_right hm'' hd.le, hu]
    have hsum : (1 - r) * (∑' n : ℕ, (sumRep B n : ℝ) * r ^ n) ≤ 2 := by
      rw [← eqn]
      exact hu
    let T := (Finset.range (2 * m + 1)).filter fun n => 2 < sumRep B n
    have hT : (T.card : ℝ) ≤ 2 * f := analytic28 B C (2 * m) cap cover r hr0 hr1 hM hsum
    have hT' : T.card ≤ 32 * t := by
      exact_mod_cast (show (T.card : ℝ) ≤ 32 * t by linarith)
    have hc : 6400 * C ^ 2 ≤ t := by unfold L at hl; omega
    have err : 100 * (2 * C ^ 2 * T.card) ≤ t ^ 2 := by
      nlinarith only [Nat.mul_le_mul_left (C ^ 2) hT', Nat.mul_le_mul_right t hc]
    have hs : S.card ^ 2 ≤ 2 * m + S.card + 2 * C ^ 2 * T.card := count28 B C m cap
    linarith
  have hbig := upper (2 * t ^ 2) le_rfl
  have hsmall := upper (t ^ 2) (by omega)
  have hlow := lower28 B (t ^ 2) cover
  dsimp only at hbig hsmall hlow
  exact incompatible t _ _ ht (by linarith only [hbig]) (by linarith only [hsmall]) hlow
