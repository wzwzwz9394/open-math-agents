import FormalConjectures.ErdosProblems.«627»

namespace OMA.E627
open Filter SimpleGraph Finset Real Combinatorics.Diagonal
open scoped Asymptotics

abbrev Pair (n : ℕ) := { p : Fin n × Fin n // p.1 < p.2 }

def toGraph {n : ℕ} (c : Pair n → Bool) : SimpleGraph (Fin n) where
  Adj u v := if h : u < v then c ⟨(u, v), h⟩ = true else if h' : v < u then c ⟨(v, u), h'⟩ = true else False
  symm := ⟨fun u v huv => by
    by_cases h1 : u < v
    · have h2 : ¬ v < u := not_lt_of_gt h1; simp only [h1, h2, ↓reduceDIte] at huv ⊢; exact huv
    · by_cases h2 : v < u
      · simp only [h1, h2, ↓reduceDIte] at huv ⊢; exact huv
      · simp only [h1, h2, ↓reduceDIte] at huv⟩
  loopless := ⟨fun _ => by simp⟩

def pairsIn {n : ℕ} (s : Finset (Fin n)) : Finset (Pair n) := univ.filter fun p => p.1.1 ∈ s ∧ p.1.2 ∈ s

lemma pairsIn_card {n : ℕ} (s : Finset (Fin n)) : (pairsIn s).card = s.card * (s.card - 1) / 2 := by
  let L := (s ×ˢ s).filter fun p => p.1 < p.2
  let G := (s ×ˢ s).filter fun p => p.2 < p.1
  have hPL : (pairsIn s).card = L.card := card_bij (fun p _ => p.1)
    (fun p hp => by simp only [pairsIn, L, mem_filter, mem_univ, true_and, mem_product] at hp ⊢; exact ⟨hp, p.2⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun q hq => by simp only [L, mem_filter, mem_product] at hq; exact ⟨⟨q, hq.2⟩, by simp [pairsIn, hq.1], rfl⟩)
  have hLG : L.card = G.card := card_bij (fun p _ => (p.2, p.1))
    (fun p hp => by simp only [L, G, mem_filter, mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩)
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1)
    (fun q hq => by simp only [G, mem_filter, mem_product] at hq; exact ⟨(q.2, q.1), by simp [L, hq.1.1, hq.1.2, hq.2], by simp⟩)
  have hsplit : s.offDiag = L ∪ G := by
    ext ⟨u, v⟩; simp only [mem_offDiag, L, G, mem_union, mem_filter, mem_product]
    exact ⟨fun ⟨hu, hv, hne⟩ => (lt_or_gt_of_ne hne).imp (⟨⟨hu, hv⟩, ·⟩) (⟨⟨hu, hv⟩, ·⟩),
      fun h => h.elim (fun ⟨⟨hu, hv⟩, h⟩ => ⟨hu, hv, h.ne⟩) (fun ⟨⟨hu, hv⟩, h⟩ => ⟨hu, hv, h.ne'⟩)⟩
  have hdisj : Disjoint L G := disjoint_left.2 fun _ h1 h2 => lt_asymm (mem_filter.1 h1).2 (mem_filter.1 h2).2
  have h2 : 2 * (pairsIn s).card = s.card * s.card - s.card := by
    have := congrArg Finset.card hsplit; rw [offDiag_card, card_union_of_disjoint hdisj, ← hLG, ← hPL] at this; omega
  cases hk : s.card with
  | zero => rw [hk] at h2; omega
  | succ m =>
    rw [hk] at h2
    have : (m + 1) * (m + 1) - (m + 1) = (m + 1) * m := by rw [mul_add, mul_one, Nat.add_sub_cancel]
    simp only [Nat.add_sub_cancel]; omega

lemma lower_est : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    (1 / 4 - ε) * ((n : ℝ) / logb 2 n ^ 2) ≤ Erdos627.maxChromaticCliqueRatio n := fun ε hε => by
  classical
  filter_upwards [eventually_ge_atTop 32] with n hn
  let t := Nat.log 2 n; let k := 2 * t
  have ht : 5 ≤ t := (Nat.le_log_iff_pow_le (by decide) (by omega)).2 (by simpa using hn)
  have h4f : 4 ^ k ≤ k.factorial := by
    have go : ∀ m, 9 ≤ m → 4 ^ m ≤ m.factorial := fun m hm => by
      induction m, hm using Nat.le_induction with
      | base => decide
      | succ m _ ih => rw [pow_succ, Nat.factorial_succ, mul_comm (m + 1)]; exact Nat.mul_le_mul ih (by omega)
    exact go k (by dsimp [k]; omega)
  have hch : 4 ^ k * n.choose k ≤ n ^ k :=
    (Nat.mul_le_mul_right _ h4f).trans ((Nat.descFactorial_eq_factorial_mul_choose n k).symm.trans_le (Nat.descFactorial_le_pow n k))
  have hexp : 1 + (t + 1) * k < 2 * k + k * (k - 1) / 2 := by
    rw [show k * (k - 1) / 2 = t * (2 * t - 1) by dsimp [k]; rw [mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]]
    have hmul := congrArg (t * ·) (by omega : 2 * t - 1 + 1 = 2 * t); dsimp [k] at *; nlinarith
  have hlt : 2 * n.choose k < 2 ^ (k * (k - 1) / 2) := Nat.lt_of_mul_lt_mul_left (a := 4 ^ k) (calc
    4 ^ k * (2 * n.choose k) = 2 * (4 ^ k * n.choose k) := by ring
    _ ≤ 2 * n ^ k := Nat.mul_le_mul_left _ hch
    _ ≤ 2 * (2 ^ (t + 1)) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) n).le _)
    _ = 2 ^ (1 + (t + 1) * k) := by rw [pow_add 2 1, pow_one, pow_mul 2 (t + 1) k]
    _ < 2 ^ (2 * k + k * (k - 1) / 2) := Nat.pow_lt_pow_right (by decide) hexp
    _ = 4 ^ k * 2 ^ (k * (k - 1) / 2) := by rw [pow_add, pow_mul]; norm_num)
  let mono (s : Finset (Fin n)) (b : Bool) : Finset (Pair n → Bool) := univ.filter fun c => ∀ p ∈ pairsIn s, c p = b
  have hmono : ∀ s b, (mono s b).card * 2 ^ (pairsIn s).card ≤ 2 ^ Fintype.card (Pair n) := fun s b => by
    have hle : (mono s b).card ≤ Fintype.card ({p : Pair n // p ∉ pairsIn s} → Bool) := by
      simpa [card_univ] using card_le_card_of_injOn (fun (c : Pair n → Bool) (p : {p : Pair n // p ∉ pairsIn s}) => c p.1)
        (fun _ _ => mem_univ _) fun c₁ hc₁ c₂ hc₂ heq => funext fun p => by
          simp only [mem_coe, mono, mem_filter, mem_univ, true_and] at hc₁ hc₂
          by_cases hp : p ∈ pairsIn s
          · rw [hc₁ p hp, hc₂ p hp]
          · exact congrFun heq ⟨p, hp⟩
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_coe] at hle
    have hmul := Nat.mul_le_mul_right (2 ^ (pairsIn s).card) hle
    rwa [← pow_add, Nat.sub_add_cancel (card_le_univ (pairsIn s))] at hmul
  let Bad := ((univ : Finset (Fin n)).powersetCard k).biUnion fun s => mono s true ∪ mono s false
  have hbad : Bad.card * 2 ^ (k * (k - 1) / 2) ≤ (2 * n.choose k) * 2 ^ Fintype.card (Pair n) :=
    calc Bad.card * 2 ^ (k * (k - 1) / 2) ≤ (∑ s ∈ (univ : Finset (Fin n)).powersetCard k, (mono s true ∪ mono s false).card) * 2 ^ (k * (k - 1) / 2) := Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ s ∈ (univ : Finset (Fin n)).powersetCard k, (mono s true ∪ mono s false).card * 2 ^ (k * (k - 1) / 2) := sum_mul ..
      _ ≤ ∑ _s ∈ (univ : Finset (Fin n)).powersetCard k, (2 * 2 ^ Fintype.card (Pair n)) := sum_le_sum fun s hs => by
          rw [← show (pairsIn s).card = k * (k - 1) / 2 by rw [pairsIn_card, (mem_powersetCard.1 hs).2]]
          calc _ ≤ ((mono s true).card + (mono s false).card) * 2 ^ (pairsIn s).card := Nat.mul_le_mul_right _ (card_union_le _ _)
            _ = (mono s true).card * 2 ^ (pairsIn s).card + (mono s false).card * 2 ^ (pairsIn s).card := Nat.add_mul ..
            _ ≤ 2 ^ Fintype.card (Pair n) + 2 ^ Fintype.card (Pair n) := Nat.add_le_add (hmono s true) (hmono s false)
            _ = _ := by ring
      _ = (2 * n.choose k) * 2 ^ Fintype.card (Pair n) := by rw [sum_const, smul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin]; ring
  have hbadlt : Bad.card < (univ : Finset (Pair n → Bool)).card := by
    have h1 := hbad.trans_lt (Nat.mul_lt_mul_of_pos_right hlt (by positivity))
    rw [mul_comm (2 ^ (k * (k - 1) / 2))] at h1
    simpa [card_univ, Fintype.card_fun, Fintype.card_bool] using Nat.lt_of_mul_lt_mul_right h1
  obtain ⟨c, -, hc⟩ := exists_mem_notMem_of_card_lt_card hbadlt
  have hfree : ∀ (H : SimpleGraph (Fin n)) (b : Bool), (∀ {u v : Fin n} (h : u < v), H.Adj u v ↔ c ⟨(u, v), h⟩ = b) → H.cliqueNum ≤ k := fun H b hH => by
    by_contra! hgt
    obtain ⟨s, hs⟩ := H.exists_isNClique_cliqueNum
    have hnot : ¬ (completeGraph (Fin k)).IsContained H := fun ⟨f⟩ => by
      let S := univ.image f
      have hSc : S.card = k := by dsimp only [S]; rw [← Copy.coe_toHom, card_image_of_injective _ f.injective, card_univ, Fintype.card_fin]
      have hcm : c ∈ mono S b := mem_filter.2 ⟨mem_univ _, fun p hp => by
        obtain ⟨i, _, hi⟩ := mem_image.1 (mem_filter.1 hp).2.1
        obtain ⟨j, _, hj⟩ := mem_image.1 (mem_filter.1 hp).2.2
        have hij : i ≠ j := fun h => ne_of_lt p.2 (hi.symm.trans (h ▸ hj))
        exact (hH p.2).1 (by rw [← hi, ← hj]; exact f.toHom.map_rel' hij)⟩
      exact hc (mem_biUnion.2 ⟨S, mem_powersetCard.2 ⟨subset_univ _, hSc⟩, by cases b; exact mem_union_right _ hcm; exact mem_union_left _ hcm⟩)
    exact hs.not_cliqueFree (CliqueFree.mono hgt.le (by_contra fun hf => hnot ((H.not_cliqueFree_iff_top_isContained k).1 hf)))
  let G := toGraph c
  have hω : G.cliqueNum ≤ k := hfree G true fun h => by simp [G, toGraph, h]
  have hα : G.indepNum ≤ k := by simpa using hfree Gᶜ false fun h => by simp [G, compl_adj, ne_of_lt h, toGraph, h]
  have one_le : ∀ H : SimpleGraph (Fin n), 1 ≤ H.cliqueNum := fun H => by
    simpa using (show H.IsClique (({⟨0, by omega⟩} : Finset (Fin n)) : Set (Fin n)) by simp).card_le_cliqueNum
  have hpω : (0 : ℝ) < G.cliqueNum := by exact_mod_cast one_le G
  have hα0 : 0 < G.indepNum := (by decide : 0 < 1).trans_le (by simpa using one_le Gᶜ)
  have hχ : G.chromaticNumber ≠ ⊤ := chromaticNumber_ne_top_iff_exists.2 ⟨_, G.colorable_of_fintype⟩
  have hcolor := card_div_indepNum_le_chromaticNumber (G := G); rw [← ENat.natCast_toNat hχ] at hcolor
  have hnn := (div_le_iff₀ (by exact_mod_cast hα0 : (0 : ℚ≥0) < G.indepNum)).1 (Nat.ceil_le.1 (by simpa [Nat.card_eq_fintype_card] using hcolor))
  have hnk : (n : ℝ) ≤ (G.chromaticNumber.toNat : ℝ) * k := by exact_mod_cast (by exact_mod_cast hnn : n ≤ G.chromaticNumber.toNat * G.indepNum).trans (Nat.mul_le_mul_left _ hα)
  have hk' : (0 : ℝ) < k := by exact_mod_cast (by dsimp [k]; omega : 0 < k)
  have hmax : (n : ℝ) / (k : ℝ) ^ 2 ≤ Erdos627.maxChromaticCliqueRatio n := le_ciSup_of_le (Set.finite_range _).bddAbove G (by
    rw [div_le_div_iff₀ (sq_pos_of_pos hk') hpω]
    calc (n : ℝ) * G.cliqueNum ≤ n * k := by gcongr
      _ ≤ (G.chromaticNumber.toNat * k) * k := by gcongr
      _ = _ := by ring)
  have htl : (t : ℝ) ≤ logb 2 n := by simpa [t, Nat.log2_eq_log_two] using log2_le_logb n
  have ht' : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  calc _ ≤ (1 / 4 : ℝ) * ((n : ℝ) / logb 2 n ^ 2) := by gcongr; linarith
    _ = (n : ℝ) / (2 * logb 2 n) ^ 2 := by ring
    _ ≤ (n : ℝ) / ((k : ℕ) : ℝ) ^ 2 := by dsimp [k]; push_cast; gcongr
    _ ≤ _ := hmax

lemma binary_entropy_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * log (1 + b / a) + b * log (1 + a / b) ≤ 2 * log 2 * √(a * b) := by
  have logTerms : ∀ {x : ℝ}, 0 < x → HasDerivAt (fun y : ℝ => log (1 + y)) (1 / (1 + x)) x ∧
      HasDerivAt (fun y : ℝ => y * log (1 + 1 / y)) (log (1 + 1 / x) - 1 / (1 + x)) x := fun {x} hx => by
    have h1 := ((hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id x)).log (by positivity : (1 : ℝ) + x ≠ 0)
    have h2 := ((hasDerivAt_const x (1 : ℝ)).fun_add ((hasDerivAt_const x (1 : ℝ)).fun_div (hasDerivAt_id x) hx.ne')).log (by positivity : (1 : ℝ) + 1 / x ≠ 0)
    exact ⟨by simpa using h1, ((hasDerivAt_id x).fun_mul h2).congr_deriv (by simp only [id, zero_mul, one_mul, zero_sub, zero_add, mul_one]; field_simp; ring)⟩
  let imb (x : ℝ) := log (1 + x) - x * log (1 + 1 / x)
  let ent (x : ℝ) := (log (1 + x) + x * log (1 + 1 / x)) / √x
  have himb : ∀ {x : ℝ}, 1 ≤ x → 0 ≤ imb x := fun {x} hx => by
    have hd : ∀ {y : ℝ}, 0 < y → HasDerivAt imb (2 / (1 + y) - log (1 + 1 / y)) y := fun hy =>
      ((logTerms hy).1.fun_sub (logTerms hy).2).congr_deriv (by ring)
    have hmono : MonotoneOn imb (Set.Ici 1) := monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun y hy => (hd (zero_lt_one.trans_le hy)).continuousAt.continuousWithinAt)
      (fun y hy => (hd (zero_lt_one.trans_le (interior_subset hy))).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        have hy1 : 1 ≤ y := interior_subset hy; have hy0 : 0 < y := by linarith
        rw [(hd hy0).deriv]
        have hs : 1 / y ≤ 2 / (1 + y) := (div_le_div_iff₀ hy0 (by positivity)).2 (by linarith)
        linarith [log_le_sub_one_of_pos (by positivity : 0 < (1 : ℝ) + 1 / y)])
    simpa [imb] using hmono (by simp : (1 : ℝ) ∈ Set.Ici 1) hx hx
  have hent : ∀ {x : ℝ}, 1 ≤ x → ent x ≤ 2 * log 2 := fun {x} hx => by
    have hd : ∀ {y : ℝ}, 0 < y → HasDerivAt ent (-imb y / (2 * √y * y)) y := fun {y} hy => by
      have hnum : HasDerivAt (fun z : ℝ => log (1 + z) + z * log (1 + 1 / z)) (log (1 + 1 / y)) y :=
        ((logTerms hy).1.fun_add (logTerms hy).2).congr_deriv (by ring)
      exact (hnum.fun_div (hasDerivAt_sqrt hy.ne') (sqrt_pos.2 hy).ne').congr_deriv (by dsimp [imb]; field_simp; rw [sq_sqrt hy.le]; ring)
    have hanti : AntitoneOn ent (Set.Ici 1) := antitoneOn_of_deriv_nonpos (convex_Ici _)
      (fun y hy => (hd (zero_lt_one.trans_le hy)).continuousAt.continuousWithinAt)
      (fun y hy => (hd (zero_lt_one.trans_le (interior_subset hy))).differentiableAt.differentiableWithinAt)
      (fun y hy => by have hy1 : 1 ≤ y := interior_subset hy; rw [(hd (zero_lt_one.trans_le hy1)).deriv]; exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (himb hy1)) (by positivity))
    simpa [ent, two_mul, show (1 : ℝ) + 1 = 2 by norm_num] using hanti (by simp : (1 : ℝ) ∈ Set.Ici 1) hx hx
  have go : ∀ {a b : ℝ}, 0 < a → a ≤ b → a * log (1 + b / a) + b * log (1 + a / b) ≤ 2 * log 2 * √(a * b) := fun {a b} ha hab => by
    have hb := ha.trans_le hab
    have h := hent ((one_le_div ha).2 hab); dsimp [ent] at h; rw [show 1 / (b / a) = a / b by field_simp] at h
    have hm := mul_le_mul_of_nonneg_left ((div_le_iff₀ (sqrt_pos.2 (div_pos hb ha))).1 h) ha.le
    have hs : a * √(b / a) = √(a * b) := calc
      _ = √(a ^ 2) * √(b / a) := by rw [sqrt_sq ha.le]
      _ = _ := by rw [← sqrt_mul (sq_nonneg a)]; congr 1; field_simp
    calc _ = a * (log (1 + b / a) + (b / a) * log (1 + a / b)) := by field_simp
      _ ≤ a * (2 * log 2 * √(b / a)) := hm
      _ = _ := by rw [← hs]; ring
  rcases le_total a b with h | h
  · exact go ha h
  · simpa only [mul_comm b a, add_comm (b * _) (a * _)] using go hb h

lemma greedyColor {n m t : ℕ} (G : SimpleGraph (Fin n)) (ht : 1 ≤ t)
    (hlarge : ∀ S : Finset (Fin n), m ≤ S.card → ∃ T ⊆ S, t ≤ T.card ∧ G.IsIndepSet (T : Set (Fin n))) :
    G.chromaticNumber.toNat ≤ n / t + m := by
  classical
  let rec color (S : Finset (Fin n)) : (G.induce (S : Set (Fin n))).Colorable (S.card / t + m) := by
    by_cases hS : m ≤ S.card
    · obtain ⟨T, hTS, htT, hI⟩ := hlarge S hS
      let R := S \ T; have hRT : R.card + T.card = S.card := card_sdiff_add_card_eq_card hTS
      have hlt : R.card < S.card := by omega
      obtain ⟨c⟩ := color R
      have hdiv : R.card / t + 1 ≤ S.card / t := (Nat.le_div_iff_mul_le ht).2 (by rw [Nat.add_mul, Nat.one_mul]; have := Nat.div_mul_le_self R.card t; omega)
      refine Colorable.mono (by omega : R.card / t + m + 1 ≤ S.card / t + m) ⟨Coloring.mk
        (fun x => if hx : x.val ∈ T then Fin.last _ else (c ⟨x.val, mem_sdiff.2 ⟨x.property, hx⟩⟩).castSucc) fun {x y} hxy => ?_⟩
      have hxy' : G.Adj x.val y.val := hxy
      by_cases hx : x.val ∈ T <;> by_cases hy : y.val ∈ T
      · exact ((hI hx hy hxy'.ne) hxy').elim
      · simp only [dif_pos hx, dif_neg hy]; exact (Fin.castSucc_ne_last _).symm
      · simp [hx, hy, Fin.castSucc_ne_last]
      · simp only [dif_neg hx, dif_neg hy]
        exact (Fin.castSucc_injective _).ne (c.valid (show (G.induce (R : Set (Fin n))).Adj ⟨x.val, mem_sdiff.2 ⟨x.property, hx⟩⟩ ⟨y.val, mem_sdiff.2 ⟨y.property, hy⟩⟩ from hxy'))
    · exact Colorable.mono (by simpa using (Nat.le_of_lt (Nat.lt_of_not_ge hS)).trans (Nat.le_add_left m (S.card / t))) (G.induce (S : Set (Fin n))).colorable_of_fintype
  termination_by S.card
  let U : Finset (Fin n) := univ
  exact ENat.toNat_le_of_le_natCast (by simpa [U] using ((color U).of_hom ⟨fun x => ⟨x, mem_univ x⟩, fun h => h⟩).chromaticNumber_le)

lemma upper_est : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    Erdos627.maxChromaticCliqueRatio n ≤ (4 + ε) * ((n : ℝ) / logb 2 n ^ 2) := fun ε hε => by
  classical
  let q := 4 / (4 + ε / 2); have hd : 0 < 4 + ε / 2 := by positivity
  have hq : 0 < q := div_pos (by norm_num) hd; have hq1 : q < 1 := (div_lt_one hd).2 (by linarith)
  let r := √q; have hr : 0 < r := sqrt_pos.2 hq
  have hr1 : r < 1 := by nlinarith [sq_sqrt hq.le, sqrt_nonneg q]
  have hcoeff : 4 / r ^ 2 + ε / 2 ≤ 4 + ε := by rw [sq_sqrt hq.le]; dsimp [q]; rw [div_div_eq_mul_div]; linarith
  have hb : 0 < log 2 := log_pos (by norm_num)
  have hO := ((isLittleO_log_rpow_rpow_atTop 2 (sub_pos.2 hr1)).comp_tendsto (tendsto_natCast_atTop_atTop (R := ℝ))).bound (by positivity : 0 < ε / 2 * log 2 ^ 2 / 2)
  filter_upwards [eventually_ge_atTop 2, hO] with n hn hOn
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hnp := zero_lt_one.trans hn1
  change ‖log (n : ℝ) ^ (2 : ℝ)‖ ≤ ε / 2 * log 2 ^ 2 / 2 * ‖(n : ℝ) ^ (1 - r)‖ at hOn
  rw [rpow_two, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg hnp.le _)] at hOn
  have hTail : (⌈(n : ℝ) ^ r⌉₊ : ℝ) ≤ ε / 2 * ((n : ℝ) / logb 2 n ^ 2) := by
    have hc : (⌈(n : ℝ) ^ r⌉₊ : ℝ) ≤ 2 * (n : ℝ) ^ r := by linarith [Nat.ceil_lt_add_one (rpow_nonneg hnp.le r), one_le_rpow hn1.le hr.le]
    have hrat : logb 2 n ^ 2 ≤ (ε / 2 / 2) * (n : ℝ) ^ (1 - r) := by rw [logb, div_pow, div_le_iff₀ (sq_pos_of_pos hb)]; linarith
    rw [← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos (logb_pos (by norm_num) hn1))]
    calc _ ≤ (2 * (n : ℝ) ^ r) * ((ε / 2 / 2) * (n : ℝ) ^ (1 - r)) := mul_le_mul hc hrat (sq_nonneg _) (by positivity)
      _ = ε / 2 * ((n : ℝ) ^ r * (n : ℝ) ^ (1 - r)) := by ring
      _ = ε / 2 * n := by rw [← rpow_add hnp, show r + (1 - r) = 1 by ring, rpow_one]
  refine ciSup_le fun G => ?_
  have hw : 1 ≤ G.cliqueNum := by simpa using (show G.IsClique (({⟨0, by omega⟩} : Finset (Fin n)) : Set (Fin n)) by simp).card_le_cliqueNum
  let w := G.cliqueNum; let L := logb 2 n; let u := (r * L) ^ 2 / (4 * w); let t := ⌊u⌋₊; let m := ⌈(n : ℝ) ^ r⌉₊
  have hL : 0 < L := div_pos (log_pos hn1) hb
  have hw' : (0 : ℝ) < w := by exact_mod_cast (by omega : 0 < w)
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hwt : (w : ℝ) * t ≤ (r * L) ^ 2 / 4 := by linarith [(le_div_iff₀ (by positivity : 0 < 4 * (w : ℝ))).1 (Nat.floor_le (by positivity : 0 ≤ u))]
  have hroot : √((w : ℝ) * t) ≤ r * L / 2 := sqrt_le_iff.2 ⟨by positivity, by nlinarith only [hwt]⟩
  have hm : exp (2 * log 2 * √((w : ℝ) * t)) ≤ m :=
    calc _ ≤ exp (2 * log 2 * (r * L / 2)) := by gcongr
      _ = (n : ℝ) ^ r := by rw [rpow_def_of_pos hnp, ← show log 2 * L = log n by dsimp [L, logb]; field_simp]; congr 1; ring
      _ ≤ _ := Nat.le_ceil _
  have hch : ((w + t).choose w : ℝ) ≤ exp (2 * log 2 * √((w : ℝ) * t)) := by
    by_cases ht0 : t = 0
    · simp [ht0]
    have hy : (0 : ℝ) < t := Nat.cast_pos.2 (Nat.pos_of_ne_zero ht0)
    have hterm : (w : ℝ) ^ w * (t : ℝ) ^ t * ((w + t).choose w : ℝ) ≤ ((w : ℝ) + t) ^ (w + t) := by
      rw [add_pow]; simpa using single_le_sum (f := fun i => (w : ℝ) ^ i * (t : ℝ) ^ (w + t - i) * ((w + t).choose i : ℝ)) (fun _ _ => by positivity) (mem_range.2 (by omega : w < w + t + 1))
    have ex : ∀ u v : ℝ, 0 < u → 0 < v → u + v = u * exp (log (1 + v / u)) := fun u v hu hv => by rw [exp_log (by positivity)]; field_simp
    refine le_of_mul_le_mul_left (a := (w : ℝ) ^ w * (t : ℝ) ^ t) ?_ (by positivity)
    calc _ ≤ ((w : ℝ) + t) ^ (w + t) := hterm
      _ = ((w : ℝ) + t) ^ w * ((t : ℝ) + w) ^ t := by rw [pow_add, add_comm (t : ℝ) w]
      _ = ((w : ℝ) * exp (log (1 + t / w))) ^ w * ((t : ℝ) * exp (log (1 + w / t))) ^ t := by rw [ex w t hw' hy, ex t w hy hw']
      _ = (w : ℝ) ^ w * (t : ℝ) ^ t * exp ((w : ℝ) * log (1 + t / w) + t * log (1 + w / t)) := by rw [mul_pow, mul_pow, ← exp_nat_mul, ← exp_nat_mul, exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.2 (binary_entropy_le hw' hy)) (by positivity)
  have hram : ∀ s t : ℕ, HasRamseyProperty ((s + t).choose s) (s + 1) (t + 1) := fun s => by
    induction s with
    | zero => intro t; rw [Nat.choose_zero_right]; exact hasRamseyProperty_one_left (t + 1)
    | succ s ih => intro t; induction t with
      | zero => rw [Nat.add_zero, Nat.choose_self]; exact hasRamseyProperty_one_right (s + 2)
      | succ t iht =>
        have h : HasRamseyProperty ((s + (t + 1)).choose s + (s + 1 + t).choose (s + 1)) (s + 2) (t + 2) :=
          HasRamseyProperty.step (ih (t + 1)) iht (Nat.choose_pos (by omega))
        rw [show s + 1 + (t + 1) = (s + (t + 1)) + 1 by omega, Nat.choose_succ_succ]
        rw [show s + 1 + t = s + (t + 1) by omega] at h; exact fun m c V hV => h c V hV
  have hcap : G.chromaticNumber.toNat ≤ n / (t + 1) + m := greedyColor G (by omega) fun S hS => by
    have hs' : (m : ℝ) ≤ S.card := by exact_mod_cast hS
    have hsize : (w + t).choose w ≤ S.card := by exact_mod_cast hch.trans (hm.trans hs')
    let c (e : Finset (Fin n)) : Bool := decide (¬ G.IsClique (e : Set (Fin n)))
    obtain ⟨T, _, hT, hmono⟩ | ⟨T, hTS, hT, hmono⟩ := hram w t c S hsize
    · have hTc : G.IsClique (T : Set (Fin n)) := fun x hx y hy hxy => by
        have := hmono {x, y} (insert_subset hx (singleton_subset_iff.2 hy)) (by simp [hxy])
        simpa [c, isClique_pair, hxy] using this
      have := hTc.card_le_cliqueNum; omega
    · exact ⟨T, hTS, hT.ge, fun x hx y hy hxy => by
        have := hmono {x, y} (insert_subset hx (singleton_subset_iff.2 hy)) (by simp [hxy])
        simpa [c, isClique_pair, hxy] using this⟩
  have hcolor : (G.chromaticNumber.toNat : ℝ) ≤ (n : ℝ) / (t + 1) + m :=
    (by exact_mod_cast hcap : (G.chromaticNumber.toNat : ℝ) ≤ ((n / (t + 1) + m : ℕ) : ℝ)).trans (by push_cast; gcongr; exact_mod_cast (Nat.cast_div_le (α := ℝ) (m := n) (n := t + 1)))
  have hunit : (r * L) ^ 2 / 4 ≤ ((t : ℝ) + 1) * w := by linarith [(div_lt_iff₀ (by positivity : 0 < (4 : ℝ) * w)).1 (Nat.lt_floor_add_one u)]
  have hmain : ((n : ℝ) / ((t : ℝ) + 1)) / w ≤ (4 / r ^ 2) * ((n : ℝ) / L ^ 2) :=
    calc _ = (n : ℝ) / (((t : ℝ) + 1) * w) := div_div ..
      _ ≤ (n : ℝ) / ((r * L) ^ 2 / 4) := div_le_div_of_nonneg_left hnp.le (by positivity) hunit
      _ = _ := by field_simp
  have hmdiv : (m : ℝ) / w ≤ ε / 2 * ((n : ℝ) / L ^ 2) := (div_le_self (Nat.cast_nonneg _) hw1).trans hTail
  exact (calc (G.chromaticNumber.toNat : ℝ) / w ≤ ((n : ℝ) / ((t : ℝ) + 1) + m) / w := by gcongr
    _ ≤ (4 / r ^ 2 + ε / 2) * ((n : ℝ) / L ^ 2) := by rw [add_div, add_mul]; exact add_le_add hmain hmdiv).trans (mul_le_mul_of_nonneg_right hcoeff (by positivity))

end OMA.E627

open Filter Real in
theorem OMA.solution : type_of% @Erdos627.erdos_627.variants.limit_bounds := fun L hlim => by
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) / logb 2 n ^ 2 := by
    filter_upwards [eventually_gt_atTop 1] with n hn
    exact div_pos (by exact_mod_cast (by omega : 0 < n)) (sq_pos_of_pos (logb_pos (by norm_num) (by exact_mod_cast hn)))
  constructor
  · by_contra! h
    have hbound : 1 / 4 - (1 / 4 - L) / 2 ≤ L := ge_of_tendsto hlim (by
      filter_upwards [OMA.E627.lower_est ((1 / 4 - L) / 2) (by linarith), hpos] with n hn hp; exact (le_div_iff₀ hp).2 hn)
    linarith
  · by_contra! h
    have hbound : L ≤ 4 + (L - 4) / 2 := le_of_tendsto hlim (by
      filter_upwards [OMA.E627.upper_est ((L - 4) / 2) (by linarith), hpos] with n hn hp; exact (div_le_iff₀ hp).2 hn)
    linarith
