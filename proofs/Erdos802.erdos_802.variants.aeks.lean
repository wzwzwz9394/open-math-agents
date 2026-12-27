import FormalConjectures.ErdosProblems.«802»

namespace OMA.E802
open Finset
variable {V : Type*} [DecidableEq V]

abbrev Ind (G : SimpleGraph V) (I : Finset V) : Prop := ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b

instance (G : SimpleGraph V) [DecidableRel G.Adj] : DecidablePred (Ind G) := fun I => by unfold Ind; infer_instance

lemma greedy (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (D : ℕ)
    (hD : ∀ v ∈ S, (S.filter (G.Adj v)).card ≤ D) : ∃ I ⊆ S, Ind G I ∧ S.card ≤ (D + 1) * I.card := by
  obtain ⟨I, hI, hmax⟩ := exists_max_image (S.powerset.filter (Ind G)) Finset.card ⟨∅, by simp [Ind]⟩
  rw [mem_filter, mem_powerset] at hI
  refine ⟨I, hI.1, hI.2, ?_⟩
  have hcov : S ⊆ I ∪ I.biUnion fun s => S.filter (G.Adj s) := fun v hv => by_contra fun hcon => by
    simp only [mem_union, mem_biUnion, mem_filter, not_or, not_exists, not_and] at hcon
    have hind : Ind G (insert v I) := fun a ha b hb => by
      rw [mem_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact G.irrefl
      · exact fun h => hcon.2 b hb hv h.symm
      · exact fun h => hcon.2 a ha hv h
      · exact hI.2 a ha b hb
    have := hmax (insert v I) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hv hI.1), hind⟩)
    rw [card_insert_of_notMem hcon.1] at this; omega
  calc S.card ≤ (I ∪ I.biUnion fun s => S.filter (G.Adj s)).card := card_le_card hcov
    _ ≤ I.card + (I.biUnion fun s => S.filter (G.Adj s)).card := card_union_le _ _
    _ ≤ I.card + I.card * D := Nat.add_le_add_left (card_biUnion_le.trans ((sum_le_sum fun s hs => hD s (hI.1 hs)).trans_eq (by simp))) _
    _ = (D + 1) * I.card := by ring

lemma ramsey (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ) : ∀ (s : ℕ) (F : Finset V),
    (∀ T ⊆ F, ¬ G.IsNClique (s + 1) T) → m ^ s ≤ F.card → ∃ I ⊆ F, Ind G I ∧ m ≤ I.card
  | 0, F, hF, hc => by
    obtain ⟨v, hv⟩ := card_pos.mp (by simpa using hc)
    exact (hF {v} (by simpa using hv) (by simp [SimpleGraph.isNClique_iff])).elim
  | s + 1, F, hF, hc => by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨∅, by simp, by simp [Ind], by simp⟩
    by_cases h : ∃ v ∈ F, m ^ s ≤ (F.filter (G.Adj v)).card
    · obtain ⟨v, hv, hvc⟩ := h
      obtain ⟨I, hI, hind, hcard⟩ := ramsey G m s (F.filter (G.Adj v))
        (fun T hT hcl => hF _ (insert_subset hv (hT.trans (filter_subset _ _))) (hcl.insert (a := v) fun b hb => (mem_filter.mp (hT hb)).2)) hvc
      exact ⟨I, hI.trans (filter_subset _ _), hind, hcard⟩
    · push Not at h
      have hpos : 0 < m ^ s := Nat.pow_pos hm
      obtain ⟨I, hI, hind, hcard⟩ := greedy G F (m ^ s - 1) fun v hv => by have := h v hv; omega
      rw [Nat.sub_add_cancel hpos] at hcard
      exact ⟨I, hI, hind, Nat.le_of_mul_le_mul_left (by rw [← pow_succ]; exact hc.trans hcard) hpos⟩

lemma fiber_bound (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) (hv : v ∈ S)
    (Δ k m q : ℕ) (hK : G.CliqueFree (q + 2)) (hdeg : (S.filter (G.Adj v)).card ≤ Δ)
    (H1 : k * (2 * (m ^ q) ^ k) ≤ 4 * Δ) (H2 : 2 * (Δ + 1) ^ k ≤ 2 ^ m) (J : Finset V) :
    k * ((S.powerset.filter (Ind G)).filter (fun I => I.filter (fun u => u ≠ v ∧ ¬ G.Adj v u) = J)).card
      ≤ 4 * ∑ I ∈ (S.powerset.filter (Ind G)).filter (fun I => I.filter (fun u => u ≠ v ∧ ¬ G.Adj v u) = J),
          ((if v ∈ I then Δ else 0) + (I.filter (G.Adj v)).card) := by
  set Φ := (S.powerset.filter (Ind G)).filter fun I => I.filter (fun u => u ≠ v ∧ ¬ G.Adj v u) = J
  rcases Φ.eq_empty_or_nonempty with h0 | ⟨I0, hI0⟩
  · rw [h0]; simp
  have memΦ : ∀ I, I ∈ Φ ↔ I ⊆ S ∧ Ind G I ∧ I.filter (fun u => u ≠ v ∧ ¬ G.Adj v u) = J := fun I => by
    simp only [Φ, mem_filter, mem_powerset, and_assoc]
  obtain ⟨hI0S, hI0ind, hI0J⟩ := (memΦ I0).mp hI0
  have hJS : J ⊆ S := hI0J ▸ (filter_subset _ _).trans hI0S
  have hJind : Ind G J := fun a ha b hb => by
    rw [← hI0J] at ha hb; exact hI0ind a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
  have hJv : ∀ u ∈ J, u ≠ v ∧ ¬ G.Adj v u := fun u hu => by rw [← hI0J] at hu; exact (mem_filter.mp hu).2
  have hdecomp : ∀ I ∈ Φ, v ∉ I → I = J ∪ I.filter (G.Adj v) := fun I hI hvI => by
    rw [← ((memΦ I).mp hI).2.2]; ext u; simp only [mem_union, mem_filter]
    exact ⟨fun hu => if hadj : G.Adj v u then Or.inr ⟨hu, hadj⟩ else Or.inl ⟨hu, fun h => hvI (h ▸ hu), hadj⟩, fun h => h.elim And.left And.left⟩
  have hJsub : ∀ I ∈ Φ, J ⊆ I := fun I hI => ((memΦ I).mp hI).2.2 ▸ filter_subset _ _
  have hIvΦ : insert v J ∈ Φ := (memΦ _).mpr ⟨insert_subset hv hJS, fun a ha b hb => by
    rw [mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact G.irrefl
    · exact (hJv b hb).2
    · exact fun h => (hJv a ha).2 h.symm
    · exact hJind a ha b hb,
    by ext u; simp only [mem_filter, mem_insert]; exact ⟨fun ⟨h, h2⟩ => h.resolve_left h2.1, fun h => ⟨Or.inr h, hJv u h⟩⟩⟩
  set Φ' := Φ.filter fun I => v ∉ I
  set Φv := Φ.filter fun I => v ∈ I
  have hcardΦ : Φv.card + Φ'.card = Φ.card := card_filter_add_card_filter_not _
  have hΦv1 : Φv.card ≤ 1 := card_le_one.mpr fun a ha b hb => by
    have key : ∀ I ∈ Φv, I = insert v J := fun I hI => by
      obtain ⟨hIΦ, hvI⟩ := mem_filter.mp hI; obtain ⟨_, hind, hIJ⟩ := (memΦ I).mp hIΦ
      rw [← hIJ]; ext u; simp only [mem_insert, mem_filter]
      exact ⟨fun hu => if huv : u = v then Or.inl huv else Or.inr ⟨hu, huv, hind v hvI u hu⟩,
        fun h => h.elim (fun e => e ▸ hvI) And.left⟩
    rw [key a ha, key b hb]
  have hsum : ∑ I ∈ Φv, ((if v ∈ I then Δ else 0) + (I.filter (G.Adj v)).card) +
      ∑ I ∈ Φ', ((if v ∈ I then Δ else 0) + (I.filter (G.Adj v)).card) =
      ∑ I ∈ Φ, ((if v ∈ I then Δ else 0) + (I.filter (G.Adj v)).card) :=
    sum_filter_add_sum_filter_not _ _ _
  have hsumv : Δ ≤ ∑ I ∈ Φv, ((if v ∈ I then Δ else 0) + (I.filter (G.Adj v)).card) := by
    have hmem : insert v J ∈ Φv := mem_filter.mpr ⟨hIvΦ, mem_insert_self v J⟩
    refine le_trans ?_ (single_le_sum (f := fun I => (if v ∈ I then Δ else 0) + (I.filter (G.Adj v)).card)
      (fun _ _ => Nat.zero_le _) hmem)
    simp
  have hsum' : ∑ I ∈ Φ', (I.filter (G.Adj v)).card ≤ ∑ I ∈ Φ', ((if v ∈ I then Δ else 0) + (I.filter (G.Adj v)).card) :=
    sum_le_sum fun _ _ => Nat.le_add_left _ _
  set F := Φ'.biUnion fun I => I.filter (G.Adj v)
  have hFS : F ⊆ S.filter (G.Adj v) := fun u hu => by
    obtain ⟨I, hI, huI⟩ := mem_biUnion.mp hu; rw [mem_filter] at huI ⊢
    exact ⟨((memΦ I).mp (mem_filter.mp hI).1).1 huI.1, huI.2⟩
  have hx : F.card ≤ Δ := (card_le_card hFS).trans hdeg
  have hsmall_sub : ∀ r, (F.powerset.filter fun A => A.card ≤ r).card ≤ (F.card + 1) ^ r := fun r => by
    induction r with
    | zero => simpa using card_le_card (fun A hA => mem_singleton.mpr (card_eq_zero.mp (by have := (mem_filter.mp hA).2; omega)) :
        F.powerset.filter (fun A => A.card ≤ 0) ⊆ {∅})
    | succ r ih =>
      have hsub : F.powerset.filter (fun A => A.card ≤ r + 1) ⊆ F.powerset.filter (fun A => A.card ≤ r) ∪ F.powersetCard (r + 1) := fun A hA => by
        rw [mem_filter, mem_powerset] at hA; rw [mem_union, mem_filter, mem_powerset, mem_powersetCard]
        rcases Nat.lt_or_ge A.card (r + 1) with h | h; left; exact ⟨hA.1, by omega⟩; right; exact ⟨hA.1, by omega⟩
      have h1 := Nat.mul_le_mul_right F.card (Nat.pow_le_pow_left (by omega : F.card ≤ F.card + 1) r)
      calc _ ≤ (F.powerset.filter fun A => A.card ≤ r).card + (F.powersetCard (r + 1)).card := (card_le_card hsub).trans (card_union_le _ _)
        _ ≤ (F.card + 1) ^ r + F.card ^ (r + 1) := by gcongr; rw [card_powersetCard]; exact Nat.choose_le_pow _ _
        _ ≤ (F.card + 1) ^ (r + 1) := by rw [pow_succ, pow_succ]; linarith
  have hsmall : (Φ'.filter fun I => (I.filter (G.Adj v)).card ≤ k).card ≤ (F.card + 1) ^ k :=
    (card_le_card_of_injOn (fun I => I.filter (G.Adj v))
      (fun I hI => by rw [mem_coe, mem_filter] at hI; rw [mem_coe, mem_filter, mem_powerset]; exact ⟨subset_biUnion_of_mem _ hI.1, hI.2⟩)
      fun I hI I' hI' heq => by
        rw [mem_coe, mem_filter] at hI hI'; obtain ⟨h1, h2⟩ := mem_filter.mp hI.1; obtain ⟨h1', h2'⟩ := mem_filter.mp hI'.1
        dsimp only at heq; rw [hdecomp I h1 h2, hdecomp I' h1' h2', heq]).trans (hsmall_sub k)
  have hbig : k * Φ'.card ≤ ∑ I ∈ Φ', (I.filter (G.Adj v)).card + k * (F.card + 1) ^ k := by
    have h1 := card_filter_add_card_filter_not (s := Φ') fun I => (I.filter (G.Adj v)).card ≤ k
    have h2 : k * (Φ'.filter fun I => ¬ (I.filter (G.Adj v)).card ≤ k).card ≤ ∑ I ∈ Φ', (I.filter (G.Adj v)).card := calc
      _ = ∑ _I ∈ Φ'.filter fun I => ¬ (I.filter (G.Adj v)).card ≤ k, k := by simp [mul_comm]
      _ ≤ ∑ I ∈ Φ'.filter fun I => ¬ (I.filter (G.Adj v)).card ≤ k, (I.filter (G.Adj v)).card := sum_le_sum fun I hI => by have := (mem_filter.mp hI).2; omega
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
    rw [← h1, mul_add]; have := Nat.mul_le_mul_left k hsmall; omega
  by_cases hA : 2 * (F.card + 1) ^ k ≤ Φ'.card
  · have h1 : 2 * (k * (F.card + 1) ^ k) ≤ k * Φ'.card := (by ring : 2 * (k * (F.card + 1) ^ k) = k * (2 * (F.card + 1) ^ k)).trans_le (Nat.mul_le_mul_left k hA)
    have hk1 : k * Φ.card ≤ k + k * Φ'.card := by simpa [mul_add] using Nat.mul_le_mul_left k (by omega : Φ.card ≤ 1 + Φ'.card)
    have hpos : 0 < (F.card + 1) ^ k := Nat.pow_pos (by omega)
    have hki : k ≤ k * Φ'.card := Nat.le_mul_of_pos_right _ (by omega)
    omega
  · push Not at hA
    have hk1 : k * Φ.card ≤ k * (2 * (F.card + 1) ^ k) := Nat.mul_le_mul_left k (by omega)
    by_cases hL : F.card < m ^ q
    · have hP : (F.card + 1) ^ k ≤ (m ^ q) ^ k := Nat.pow_le_pow_left hL k
      have := Nat.mul_le_mul_left k (by omega : 2 * (F.card + 1) ^ k ≤ 2 * (m ^ q) ^ k); omega
    · exfalso; push Not at hL
      obtain ⟨A, hAF, hAind, hAm⟩ := ramsey G m q F (fun T hT hcl => hK _ (hcl.insert (a := v) fun b hb => (mem_filter.mp (hFS (hT hb))).2)) hL
      have key : ∀ A' ⊆ A, (J ∪ A').filter (G.Adj v) = A' := fun A' hA' => by
        ext u; simp only [mem_filter, mem_union]
        exact ⟨fun ⟨h, h2⟩ => h.resolve_left fun hu => (hJv u hu).2 h2, fun h => ⟨Or.inr h, (mem_filter.mp (hFS (hAF (hA' h)))).2⟩⟩
      have hpow : 2 ^ A.card ≤ Φ'.card := by
        rw [← card_powerset]
        refine card_le_card_of_injOn (fun A' => J ∪ A') (fun A' hA' => ?_) fun A1 h1 A2 h2 heq => by
          rw [mem_coe, mem_powerset] at h1 h2; dsimp only at heq; rw [← key A1 h1, ← key A2 h2, heq]
        rw [mem_coe, mem_powerset] at hA'; have hA'F := hA'.trans hAF
        rw [mem_coe, mem_filter, memΦ]
        refine ⟨⟨union_subset hJS fun u hu => (mem_filter.mp (hFS (hA'F hu))).1, fun a ha b hb => ?_, ?_⟩, fun hvm => ?_⟩
        · have cross : ∀ a ∈ J, ∀ b ∈ A', ¬ G.Adj a b := fun a ha b hb => by
            obtain ⟨I, hI, hbI⟩ := mem_biUnion.mp (hA'F hb); have hIΦ := (mem_filter.mp hI).1
            exact ((memΦ I).mp hIΦ).2.1 a (hJsub I hIΦ ha) b (mem_filter.mp hbI).1
          rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
          · exact hJind a ha b hb
          · exact cross a ha b hb
          · exact fun h => cross b hb a ha h.symm
          · exact hAind a (hA' ha) b (hA' hb)
        · ext u; simp only [mem_filter, mem_union]
          exact ⟨fun ⟨h, h2⟩ => h.resolve_right fun hu => h2.2 (mem_filter.mp (hFS (hA'F hu))).2, fun h => ⟨Or.inl h, hJv u h⟩⟩
        · rcases mem_union.mp hvm with h | h
          · exact (hJv v h).1 rfl
          · exact G.irrefl (mem_filter.mp (hFS (hA'F h))).2
      have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hAm
      have := Nat.pow_le_pow_left (by omega : F.card + 1 ≤ Δ + 1) k
      omega

lemma core (q : ℕ) (hq : 1 ≤ q) {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hK : G.CliqueFree (q + 2)) (ht : 2 ≤ G.averageDegree) :
    (1 / (20480 * q : ℝ)) * (Real.log G.averageDegree /
      (Real.log (Real.log (G.averageDegree + 1)) * G.averageDegree)) * Fintype.card V ≤ G.indepNum := by
  have ht2' : (2 : ℝ) ≤ (G.averageDegree : ℝ) := by exact_mod_cast ht
  set t : ℝ := (G.averageDegree : ℝ) with htdef
  have ht2 : (2 : ℝ) ≤ t := ht2'
  set D := ⌊2 * t⌋₊; set l := Nat.log 2 D; set a := Nat.log 2 l + 1
  have hDle : (D : ℝ) ≤ 2 * t := Nat.floor_le (by linarith)
  have hDlt : 2 * t < D + 1 := Nat.lt_floor_add_one _
  have hD4 : 4 ≤ D := Nat.le_floor (by push_cast; linarith)
  have hl1 : 2 ^ l ≤ D := Nat.pow_log_le_self 2 (by omega)
  have hl2 : D < 2 ^ (l + 1) := Nat.lt_pow_succ_log_self (by norm_num) D
  have hl0 : l ≠ 0 := fun h => by rw [h] at hl2; omega
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2' : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  set x := Real.log (t + 1); set y := Real.log x
  have hx : (12 : ℝ) / 11 ≤ x := by linarith [Real.log_three_gt_d9, Real.log_le_log (by norm_num : (0 : ℝ) < 3) (by linarith : (3 : ℝ) ≤ t + 1)]
  have hy12 : (1 : ℝ) / 12 ≤ y := by
    have := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < x)
    have : x⁻¹ ≤ 11 / 12 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
    linarith
  have hlogt : Real.log t ≤ l := by
    have h1 : t < 2 ^ l := by
      have : ((D + 1 : ℕ) : ℝ) ≤ ((2 ^ (l + 1) : ℕ) : ℝ) := by exact_mod_cast hl2
      push_cast at this; rw [pow_succ] at this; linarith
    have h2 := Real.log_le_log (by linarith) h1.le; rw [Real.log_pow] at h2
    have : (l : ℝ) * Real.log 2 ≤ l * 1 := by gcongr
    linarith
  have haR : (a : ℝ) ≤ 40 * y := by
    have hlR : (l : ℝ) * Real.log 2 ≤ 2 * x := by
      have h1 : ((2 ^ l : ℕ) : ℝ) ≤ D := by exact_mod_cast hl1
      push_cast at h1
      have h3 := Real.log_le_log (by positivity) (by nlinarith : (2 : ℝ) ^ l ≤ (t + 1) ^ 2)
      rw [Real.log_pow, Real.log_pow] at h3; push_cast at h3; linarith
    have hl4 : (l : ℝ) ≤ 4 * x := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) l) (by linarith : (0 : ℝ) ≤ Real.log 2 - 1 / 2)]
    have h5 := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hl0 : (0 : ℝ) < l) hl4
    rw [Real.log_mul (by norm_num) (by linarith), show Real.log 4 = 2 * Real.log 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num] at h5
    have h6 : ((Nat.log 2 l : ℕ) : ℝ) * Real.log 2 ≤ Real.log l := by
      have h1 : ((2 ^ (Nat.log 2 l) : ℕ) : ℝ) ≤ l := by exact_mod_cast Nat.pow_log_le_self 2 hl0
      push_cast at h1
      have := Real.log_le_log (by positivity) h1; rwa [Real.log_pow] at this
    have h7 : ((Nat.log 2 l : ℕ) : ℝ) - 2 ≤ 2 * y := by_contra fun hcon => by
      push Not at hcon; nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ ((Nat.log 2 l : ℕ) : ℝ) - 2) (by linarith : (0 : ℝ) ≤ Real.log 2 - 1 / 2)]
    dsimp [a]; push_cast; linarith
  have hn : (0 : ℝ) < Fintype.card V := by
    rw [Nat.cast_pos, Fintype.card_pos_iff]; by_contra hemp; rw [not_nonempty_iff] at hemp
    have : G.averageDegree = 0 := by simp [SimpleGraph.averageDegree]
    rw [this] at ht; norm_num at ht
  have hsum : (∑ v, (G.degree v : ℝ)) = t * Fintype.card V := by rw [htdef, SimpleGraph.averageDegree]; push_cast; field_simp
  set S := (univ : Finset V).filter fun v => G.degree v ≤ D
  have hSn : Fintype.card V ≤ 2 * S.card := by
    have hc : S.card + (univ.filter fun v => ¬ G.degree v ≤ D).card = Fintype.card V := by rw [card_filter_add_card_filter_not, card_univ]
    have h1 : ((univ.filter fun v => ¬ G.degree v ≤ D).card : ℝ) * (2 * t) ≤ ∑ v, (G.degree v : ℝ) := calc
      _ = ∑ _v ∈ univ.filter fun v => ¬ G.degree v ≤ D, (2 * t) := by simp
      _ ≤ ∑ v ∈ univ.filter fun v => ¬ G.degree v ≤ D, (G.degree v : ℝ) := sum_le_sum fun v hv => by
          have := (mem_filter.mp hv).2
          have : (D : ℝ) + 1 ≤ G.degree v := by exact_mod_cast (by omega : D + 1 ≤ G.degree v)
          linarith
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    rw [hsum] at h1
    have h2 : ((univ.filter fun v => ¬ G.degree v ≤ D).card : ℝ) * 2 ≤ Fintype.card V := by nlinarith
    have h4 : ((S.card + (univ.filter fun v => ¬ G.degree v ≤ D).card : ℕ) : ℝ) = Fintype.card V := by rw [hc]
    push_cast at h4; exact_mod_cast (by linarith : (Fintype.card V : ℝ) ≤ 2 * S.card)
  have hdeg : ∀ v ∈ S, (S.filter (G.Adj v)).card ≤ D := fun v hv => by
    calc (S.filter (G.Adj v)).card ≤ (univ.filter (G.Adj v)).card := card_le_card (filter_subset_filter _ (subset_univ _))
      _ = G.degree v := by rw [← SimpleGraph.neighborFinset_eq_filter, SimpleGraph.card_neighborFinset_eq_degree]
      _ ≤ D := (mem_filter.mp hv).2
  have hα : ∀ I : Finset V, Ind G I → I.card ≤ G.indepNum := fun I hI => by
    have : G.IsIndepSet (I : Set V) := fun a ha b hb _ => hI a ha b hb
    exact this.card_le_indepNum
  set k := l / (8 * q * a) with hk
  have hb : 0 < 8 * q * a := by positivity
  have hlk : l < (k + 1) * (8 * q * a) := by rw [← Nat.div_lt_iff_lt_mul hb]; omega
  have key : l * Fintype.card V ≤ 256 * q * a * D * G.indepNum := by
    rcases Nat.eq_zero_or_pos k with hk0 | hk1
    · obtain ⟨I, _, hI, hc⟩ := greedy G S D hdeg; rw [hk0] at hlk
      calc l * Fintype.card V ≤ (8 * q * a) * (2 * S.card) := Nat.mul_le_mul (by omega) hSn
        _ ≤ (8 * q * a) * (2 * ((D + 1) * G.indepNum)) := by gcongr; exact hc.trans (Nat.mul_le_mul_left _ (hα I hI))
        _ ≤ (8 * q * a) * (2 * ((2 * D) * G.indepNum)) := by gcongr; omega
        _ ≤ _ := by nlinarith [Nat.zero_le (q * a * D * G.indepNum)]
    · have h8 : k * (8 * q * a) ≤ l := hk ▸ Nat.div_mul_le_self _ _
      have hz1 : a ≤ q * a * k := (by ring : a = 1 * a * 1).trans_le (Nat.mul_le_mul (Nat.mul_le_mul hq le_rfl) hk1)
      have hkz : k ≤ q * a * k := (by ring : k = 1 * k).trans_le (Nat.mul_le_mul (Nat.mul_pos hq (by omega)) le_rfl)
      have : a * 2 * q * k = 2 * (q * a * k) := by ring
      have : k * (8 * q * a) = 8 * (q * a * k) := by ring
      have hla : l < 2 ^ a := Nat.lt_pow_succ_log_self (by norm_num) l
      have hH1 : k * (2 * ((1 + (l + 1) * k) ^ q) ^ k) ≤ 4 * D := by
        have hm : 1 + (l + 1) * k ≤ (2 ^ a) ^ 2 := by
          have := Nat.mul_le_mul_left (l + 1) (by omega : k ≤ l); have := Nat.mul_le_mul hla hla; nlinarith
        have h1 : ((1 + (l + 1) * k) ^ q) ^ k ≤ 2 ^ (a * 2 * q * k) :=
          (Nat.pow_le_pow_left (Nat.pow_le_pow_left hm q) k).trans_eq (by rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring)
        calc k * (2 * ((1 + (l + 1) * k) ^ q) ^ k) ≤ 2 ^ a * (2 * 2 ^ (a * 2 * q * k)) := by gcongr; omega
          _ = 2 ^ (a + 1 + a * 2 * q * k) := by ring
          _ ≤ 2 ^ (l + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 4 * 2 ^ l := by ring
          _ ≤ 4 * D := by omega
      have hH2 : 2 * (D + 1) ^ k ≤ 2 ^ (1 + (l + 1) * k) :=
        (by gcongr; omega : 2 * (D + 1) ^ k ≤ 2 * (2 ^ (l + 1)) ^ k).trans_eq (by rw [← pow_mul, pow_add, pow_one])
      set 𝓘 := S.powerset.filter (Ind G)
      have hmb : ∃ I ⊆ S, Ind G I ∧ k * S.card ≤ 8 * D * I.card := by_contra fun hcon => by
        push Not at hcon
        have hsumlt : ∑ I ∈ 𝓘, 8 * D * I.card < ∑ _I ∈ 𝓘, k * S.card :=
          sum_lt_sum_of_nonempty ⟨∅, by simp [𝓘, Ind]⟩ fun I hI => by rw [mem_filter, mem_powerset] at hI; exact hcon I hI.1 hI.2
        have hv : ∀ v ∈ S, k * 𝓘.card ≤ 4 * ∑ I ∈ 𝓘, ((if v ∈ I then D else 0) + (I.filter (G.Adj v)).card) := fun v hv => by
          have hmaps : (𝓘 : Set (Finset V)).MapsTo (fun I => I.filter fun u => u ≠ v ∧ ¬ G.Adj v u)
              (𝓘.image fun I => I.filter fun u => u ≠ v ∧ ¬ G.Adj v u) := fun I hI => mem_coe.mpr (mem_image_of_mem _ hI)
          rw [card_eq_sum_card_fiberwise hmaps, ← sum_fiberwise_of_maps_to hmaps, mul_sum, mul_sum]
          exact sum_le_sum fun J _ => fiber_bound G S v hv D k _ q hK (hdeg v hv) hH1 hH2 J
        have hI : ∀ I ∈ 𝓘, ∑ v ∈ S, ((if v ∈ I then D else 0) + (I.filter (G.Adj v)).card) ≤ 2 * D * I.card := fun I hI => by
          rw [mem_filter, mem_powerset] at hI; rw [sum_add_distrib]
          have h1 : ∑ v ∈ S, (if v ∈ I then D else 0) = I.card * D := by rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hI.1]; simp
          have h2 : ∑ v ∈ S, (I.filter (G.Adj v)).card = ∑ u ∈ I, (S.filter (G.Adj u)).card := by
            simp only [card_filter]; rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp only [SimpleGraph.adj_comm]
          have h3 : ∑ u ∈ I, (S.filter (G.Adj u)).card ≤ I.card * D := (sum_le_sum fun u hu => hdeg u (hI.1 hu)).trans_eq (by simp)
          rw [h1, h2]; linarith
        have htot : S.card * (k * 𝓘.card) ≤ 4 * ∑ I ∈ 𝓘, 2 * D * I.card := calc
          _ = ∑ _v ∈ S, k * 𝓘.card := by simp
          _ ≤ ∑ v ∈ S, 4 * ∑ I ∈ 𝓘, ((if v ∈ I then D else 0) + (I.filter (G.Adj v)).card) := sum_le_sum hv
          _ = 4 * ∑ I ∈ 𝓘, ∑ v ∈ S, ((if v ∈ I then D else 0) + (I.filter (G.Adj v)).card) := by rw [← mul_sum, sum_comm]
          _ ≤ _ := Nat.mul_le_mul_left 4 (sum_le_sum hI)
        simp only [sum_const, smul_eq_mul, ← mul_sum] at hsumlt htot; nlinarith
      obtain ⟨I, _, hI, hc⟩ := hmb
      have hl2k : l ≤ 2 * k * (8 * q * a) := by have := Nat.mul_le_mul_right (8 * q * a) (by omega : k + 1 ≤ 2 * k); omega
      calc l * Fintype.card V ≤ (2 * k * (8 * q * a)) * (2 * S.card) := Nat.mul_le_mul hl2k hSn
        _ = 32 * q * a * (k * S.card) := by ring
        _ ≤ 32 * q * a * (8 * D * G.indepNum) := Nat.mul_le_mul_left _ (hc.trans (Nat.mul_le_mul_left _ (hα I hI)))
        _ = _ := by ring
  have keyR : (l : ℝ) * Fintype.card V ≤ 256 * q * a * D * G.indepNum := by exact_mod_cast key
  have hfin : Real.log t * Fintype.card V ≤ 20480 * q * y * t * G.indepNum := calc
    Real.log t * Fintype.card V ≤ (l : ℝ) * Fintype.card V := by gcongr
    _ ≤ 256 * q * a * D * G.indepNum := keyR
    _ ≤ 256 * q * (40 * y) * (2 * t) * G.indepNum := by gcongr
    _ = _ := by ring
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  rw [show (1 / (20480 * q : ℝ)) * (Real.log t / (y * t)) * Fintype.card V = (Real.log t * Fintype.card V) / (20480 * q * y * t) by field_simp,
    div_le_iff₀ (by positivity)]
  linarith

end OMA.E802

lemma OMA.E802.shearerBound : type_of% @Erdos802.erdos_802.variants.shearer := by
  classical
  intro r
  rcases Nat.lt_or_ge r 3 with hr | hr
  · refine ⟨1, one_pos, fun n G hK ht => False.elim ?_⟩
    have hK2 : G.CliqueFree 2 := hK.mono (by omega); rw [SimpleGraph.cliqueFree_two] at hK2
    have h0 : G.averageDegree = 0 := by
      unfold SimpleGraph.averageDegree
      have hd : ∀ v, G.degree v = 0 := fun v => by rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero]; ext w; simp [hK2]
      simp [hd]
    rw [h0] at ht; norm_num at ht
  · obtain ⟨q, rfl⟩ : ∃ q, r = q + 2 := ⟨r - 2, by omega⟩
    have hqR : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    exact ⟨1 / (20480 * q), by positivity, fun n G hK ht => by simpa using @OMA.E802.core q (by omega) _ _ _ G _ hK ht⟩

open Finset Real in
theorem OMA.solution : type_of% @Erdos802.erdos_802.variants.aeks := by
  classical
  intro r
  obtain ⟨c1, hc1, hS⟩ := OMA.E802.shearerBound r
  refine ⟨min (c1 / 8) (1 / 8), lt_min (by positivity) (by norm_num), fun n G hK => ?_⟩
  set t : ℝ := (G.averageDegree : ℝ); set c := min (c1 / 8) (1 / 8 : ℝ)
  have hnn : (0 : ℝ) ≤ n := by positivity
  have hα0 : (0 : ℝ) ≤ G.indepNum := by positivity
  have ht0 : (0 : ℝ) ≤ t := by dsimp [t]; exact_mod_cast (by unfold SimpleGraph.averageDegree; positivity : (0 : ℚ) ≤ G.averageDegree)
  have hcpos : 0 < c := lt_min (by positivity) (by norm_num)
  rcases le_or_gt (log (log (t + 1))) 0 with hy | hy
  · linarith [mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hcpos.le (div_nonpos_of_nonpos_of_nonneg hy ht0)) hnn]
  · rcases le_or_gt 2 t with h2 | h2
    · have hL1 : 1 < log (t + 1) := (lt_log_iff_exp_lt (by linarith)).2 (by linarith [exp_one_lt_d9])
      set L := log (t + 1); set y := log L
      have hy0 : 0 < y := log_pos hL1
      have hLt : L ≤ 2 * log t := by have := log_le_log (by linarith) (by nlinarith : t + 1 ≤ t ^ 2); rw [log_pow] at this; push_cast at this; exact this
      have h4 : y ≤ 2 * √L := by linarith [log_le_sub_one_of_pos (sqrt_pos.2 (by linarith : 0 < L)), show y = 2 * log (√L) by rw [log_sqrt (by linarith)]; ring]
      have hy2 : y ^ 2 ≤ 8 * log t := by nlinarith [sq_sqrt (by linarith : 0 ≤ L), sqrt_nonneg L]
      have hsh := hS n G hK (by exact_mod_cast (show (2 : ℝ) ≤ (G.averageDegree : ℝ) from h2))
      have hlt : 0 < log t := log_pos (by linarith)
      have key : c * (y / t) ≤ c1 * (log t / (y * t)) :=
        (by gcongr; exact min_le_left _ _ : c * (y / t) ≤ (c1 / 8) * (y / t)).trans (by
          rw [show c1 / 8 * (y / t) = c1 * y / (8 * t) by field_simp, show c1 * (log t / (y * t)) = c1 * log t / (y * t) by ring,
            div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_pos hy0 (by linarith : 0 < t), mul_pos hc1 hlt, mul_nonneg (mul_pos hc1 (by linarith : 0 < t)).le (by linarith : 0 ≤ 8 * log t - y ^ 2)])
      exact (by gcongr : c * (y / t) * n ≤ c1 * (log t / (y * t)) * n).trans hsh
    · have hsp : (n : ℝ) ≤ 8 * G.indepNum := by
        have hsum : (∑ v, (G.degree v : ℝ)) = t * n := by
          rcases Nat.eq_zero_or_pos n with rfl | h0
          · simp
          · rw [show t = (G.averageDegree : ℝ) from rfl, SimpleGraph.averageDegree]; simp; field_simp
        set S := (univ : Finset (Fin n)).filter fun v => G.degree v ≤ 3
        have hSn : (n : ℝ) ≤ 2 * S.card := by
          have hc : S.card + (univ.filter fun v : Fin n => ¬ G.degree v ≤ 3).card = n := by
            rw [card_filter_add_card_filter_not, card_univ, Fintype.card_fin]
          have h1 : ((univ.filter fun v : Fin n => ¬ G.degree v ≤ 3).card : ℝ) * 4 ≤ ∑ v, (G.degree v : ℝ) :=
            (by simp : _ = ∑ _v ∈ univ.filter fun v : Fin n => ¬ G.degree v ≤ 3, (4 : ℝ)).trans_le
              ((sum_le_sum fun v hv => by exact_mod_cast (by have := (mem_filter.1 hv).2; omega : 4 ≤ G.degree v)).trans
                (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity))
          rw [hsum] at h1
          have h4 : (S.card : ℝ) + (univ.filter fun v : Fin n => ¬ G.degree v ≤ 3).card = n := by exact_mod_cast hc
          nlinarith
        obtain ⟨I, _, hI, hc⟩ := OMA.E802.greedy G S 3 fun v hv =>
          ((card_le_card (filter_subset_filter _ (subset_univ _))).trans_eq
            (by rw [← SimpleGraph.neighborFinset_eq_filter, SimpleGraph.card_neighborFinset_eq_degree])).trans (mem_filter.1 hv).2
        have hα : I.card ≤ G.indepNum := SimpleGraph.IsIndepSet.card_le_indepNum (fun a ha b hb _ => hI a ha b hb)
        have : (S.card : ℝ) ≤ 4 * G.indepNum := by exact_mod_cast hc.trans (by omega)
        linarith
      have hL1 : 1 < log (t + 1) := by_contra fun h => by linarith [log_nonpos (log_nonneg (by linarith)) (le_of_not_gt h)]
      have ht1 : 1 < t := by linarith [(lt_log_iff_exp_lt (by linarith)).1 hL1, exp_one_gt_d9]
      have hL3 : log (t + 1) ≤ 2 := (log_le_iff_le_exp (by linarith)).2 (by
        have : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
        nlinarith [exp_one_gt_d9])
      have hy1 : log (log (t + 1)) ≤ 1 := by linarith [log_le_sub_one_of_pos (by linarith : 0 < log (t + 1))]
      have hyt : log (log (t + 1)) / t ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
      have : c * (log (log (t + 1)) / t) * n ≤ (1 / 8) * 1 * n := by gcongr; exact min_le_right _ _
      linarith
