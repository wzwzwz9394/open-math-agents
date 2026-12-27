import OMAReductions.R_arxiv_2110_10294_R2
import Mathlib

open OMA.S_arxiv_2110_10294 OMA.R_arxiv_2110_10294_R2
open Filter
open scoped BigOperators Topology

namespace OMA.P_arxiv_2110_10294_R2_H1

private def run {d : ℕ} (l : List (Site d)) (h : Heights d) : Heights d :=
  l.foldl deposit h

private lemma run_nil {d : ℕ} (h : Heights d) : run [] h = h := rfl

private lemma run_cons {d : ℕ} (x : Site d) (l : List (Site d)) (h : Heights d) :
    run (x :: l) h = run l (deposit h x) := rfl

private lemma run_append {d : ℕ} (l₁ l₂ : List (Site d)) (h : Heights d) :
    run (l₁ ++ l₂) h = run l₂ (run l₁ h) := by
  simp [run, List.foldl_append]

private lemma run_ofFn_map {d R m : ℕ} (w : Fin m → Box d R) (h : Heights d) :
    (List.ofFn w).foldl (fun z b => deposit z (location b)) h =
      run ((List.ofFn w).map location) h := by
  rw [run, List.foldl_map]

private lemma le_deposit {d : ℕ} (h : Heights d) (x y : Site d) :
    h y ≤ deposit h x y := by
  unfold deposit
  by_cases hyx : y = x
  · subst hyx
    rw [Function.update_self]
    have hmem : h y + 1 ∈ insert (h y + 1) ((Finset.univ : Finset (Fin d)).image
        (fun i => max (h (y + unitSite i)) (h (y - unitSite i)))) :=
      Finset.mem_insert_self _ _
    have hle := Finset.le_max' _ _ hmem
    omega
  · rw [Function.update_of_ne hyx]

private lemma deposit_mono {d : ℕ} {h₁ h₂ : Heights d} (hle : ∀ y, h₁ y ≤ h₂ y) (x y : Site d) :
    deposit h₁ x y ≤ deposit h₂ x y := by
  unfold deposit
  by_cases hyx : y = x
  · subst hyx
    rw [Function.update_self, Function.update_self]
    refine Finset.max'_le _ _ _ fun v hv => ?_
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact le_trans (by have := hle y; omega) (Finset.le_max' _ _ (Finset.mem_insert_self _ _))
    · rcases Finset.mem_image.mp hv' with ⟨i, hi, rfl⟩
      have hmem : max (h₂ (y + unitSite i)) (h₂ (y - unitSite i)) ∈
          insert (h₂ y + 1) ((Finset.univ : Finset (Fin d)).image
            (fun i => max (h₂ (y + unitSite i)) (h₂ (y - unitSite i)))) :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi)
      exact le_trans (max_le_max (hle _) (hle _)) (Finset.le_max' _ _ hmem)
  · rw [Function.update_of_ne hyx, Function.update_of_ne hyx]
    exact hle y

private lemma run_mono {d : ℕ} (l : List (Site d)) {h₁ h₂ : Heights d}
    (hle : ∀ y, h₁ y ≤ h₂ y) : ∀ y, run l h₁ y ≤ run l h₂ y := by
  induction l generalizing h₁ h₂ with
  | nil => exact hle
  | cons x l ih => exact ih (deposit_mono hle x)

private lemma run_sublist_le {d : ℕ} {l₁ l₂ : List (Site d)} (hsub : List.Sublist l₁ l₂)
    (h : Heights d) : ∀ y, run l₁ h y ≤ run l₂ h y := by
  induction hsub generalizing h with
  | slnil => intro y; exact le_rfl
  | cons x _ ih =>
    intro y
    exact le_trans (ih h y) (run_mono _ (le_deposit h x) y)
  | cons_cons x _ ih =>
    intro y
    exact ih (deposit h x) y

private lemma le_run {d : ℕ} (l : List (Site d)) (h : Heights d) (y : Site d) :
    h y ≤ run l h y :=
  run_sublist_le (List.nil_sublist l) h y

private lemma deposit_add_const {d : ℕ} (h : Heights d) (c : ℤ) (x : Site d) :
    deposit (fun y => h y + c) x = fun y => deposit h x y + c := by
  funext y
  unfold deposit
  by_cases hyx : y = x
  · subst hyx
    rw [Function.update_self, Function.update_self]
    let S1 : Finset ℤ := insert (h y + 1) ((Finset.univ : Finset (Fin d)).image
      (fun i => max (h (y + unitSite i)) (h (y - unitSite i))))
    let S2 : Finset ℤ := insert (h y + c + 1) ((Finset.univ : Finset (Fin d)).image
      (fun i => max (h (y + unitSite i) + c) (h (y - unitSite i) + c)))
    change S2.max' (Finset.insert_nonempty _ _) = S1.max' (Finset.insert_nonempty _ _) + c
    apply le_antisymm
    · refine Finset.max'_le S2 _ _ fun v hv => ?_
      rcases Finset.mem_insert.mp hv with rfl | hv'
      · have hle := Finset.le_max' S1 _ (Finset.mem_insert_self (h y + 1) _)
        omega
      · rcases Finset.mem_image.mp hv' with ⟨i, hi, rfl⟩
        have hmem : max (h (y + unitSite i)) (h (y - unitSite i)) ∈ S1 :=
          Finset.mem_insert.mpr (Or.inr (Finset.mem_image_of_mem _ hi))
        have hle := Finset.le_max' S1 _ hmem
        have : max (h (y + unitSite i) + c) (h (y - unitSite i) + c) =
            max (h (y + unitSite i)) (h (y - unitSite i)) + c := max_add_add_right _ _ _
        omega
    · have hle : S1.max' (Finset.insert_nonempty _ _) ≤ S2.max' (Finset.insert_nonempty _ _) - c := by
        refine Finset.max'_le S1 _ _ fun v hv => ?_
        rcases Finset.mem_insert.mp hv with rfl | hv'
        · have hle := Finset.le_max' S2 _ (Finset.mem_insert_self (h y + c + 1) _)
          omega
        · rcases Finset.mem_image.mp hv' with ⟨i, hi, rfl⟩
          have hmem : max (h (y + unitSite i) + c) (h (y - unitSite i) + c) ∈ S2 :=
            Finset.mem_insert.mpr (Or.inr (Finset.mem_image_of_mem _ hi))
          have hle := Finset.le_max' S2 _ hmem
          have : max (h (y + unitSite i) + c) (h (y - unitSite i) + c) =
              max (h (y + unitSite i)) (h (y - unitSite i)) + c := max_add_add_right _ _ _
          omega
      omega
  · rw [Function.update_of_ne hyx, Function.update_of_ne hyx]

private lemma run_add_const {d : ℕ} (l : List (Site d)) (h : Heights d) (c : ℤ) :
    run l (fun y => h y + c) = fun y => run l h y + c := by
  induction l generalizing h with
  | nil => rfl
  | cons x l ih =>
    simp only [run_cons, deposit_add_const]
    exact ih (deposit h x)

private lemma deposit_shift {d : ℕ} (h : Heights d) (v x : Site d) :
    deposit (fun y => h (y + v)) x = fun y => deposit h (x + v) (y + v) := by
  funext y
  unfold deposit
  by_cases hyx : y = x
  · subst hyx
    rw [Function.update_self, Function.update_self]
    congr 1
    have hadd : ∀ i : Fin d, y + unitSite i + v = y + v + unitSite i := fun i => by
      funext j; simp [Pi.add_apply]; ring
    have hsub : ∀ i : Fin d, y - unitSite i + v = y + v - unitSite i := fun i => by
      funext j; simp [Pi.add_apply, Pi.sub_apply]; ring
    simp only [hadd, hsub]
  · have hyxv : y + v ≠ x + v := fun heq => hyx (add_right_cancel heq)
    rw [Function.update_of_ne hyx, Function.update_of_ne hyxv]

private lemma run_shift {d : ℕ} (l : List (Site d)) (h : Heights d) (v : Site d) :
    run l (fun y => h (y + v)) = fun y => run (l.map (· + v)) h (y + v) := by
  induction l generalizing h with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, run_cons, deposit_shift]
    exact ih (deposit h (x + v))

private lemma exists_witness {d : ℕ} (l : List (Site d)) (h : Heights d) (x : Site d) :
    ∃ y : Site d,
      (y = x ∨ ∃ u ∈ l, ∀ i : Fin d, |y i - u i| ≤ 1) ∧
      ∀ z : Heights d, z y - h y + run l h x ≤ run l z x := by
  induction l using List.reverseRecOn generalizing x with
  | nil =>
    refine ⟨x, Or.inl rfl, fun z => ?_⟩
    simp [run_nil]
  | append_singleton l u ih =>
    by_cases hxu : x = u
    · subst hxu
      simp only [run_append, run_cons, run_nil]
      let S := insert (run l h x + 1) ((Finset.univ : Finset (Fin d)).image
        (fun i => max (run l h (x + unitSite i)) (run l h (x - unitSite i))))
      have hmax_mem : S.max' (Finset.insert_nonempty _ _) ∈ S := Finset.max'_mem S _
      have hdep_eq : deposit (run l h) x x = S.max' (Finset.insert_nonempty _ _) := by
        simp [deposit, S]
      rcases Finset.mem_insert.mp hmax_mem with hcase0 | hcase1
      · obtain ⟨y, hy_loc, hy_le⟩ := ih x
        refine ⟨y, ?_, fun z => ?_⟩
        · rcases hy_loc with rfl | ⟨u', hu', hdist⟩
          · exact Or.inr ⟨y, List.mem_append_right _ (List.mem_singleton_self _),
              fun i => by simp⟩
          · exact Or.inr ⟨u', List.mem_append_left _ hu', hdist⟩
        · rw [hdep_eq, hcase0]
          have h1 := hy_le z
          have h2 : run l z x + 1 ≤ deposit (run l z) x x := by
            unfold deposit
            rw [Function.update_self]
            exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)
          omega
      · rcases Finset.mem_image.mp hcase1 with ⟨i, hi, hmax_eq⟩
        rcases le_total (run l h (x + unitSite i)) (run l h (x - unitSite i)) with hle | hle
        · rw [max_eq_right hle] at hmax_eq
          obtain ⟨y, hy_loc, hy_le⟩ := ih (x - unitSite i)
          refine ⟨y, ?_, fun z => ?_⟩
          · rcases hy_loc with rfl | ⟨u', hu', hdist⟩
            · refine Or.inr ⟨x, List.mem_append_right _ (List.mem_singleton_self _), fun j => ?_⟩
              simp only [Pi.sub_apply, unitSite]
              split_ifs <;> norm_num
            · exact Or.inr ⟨u', List.mem_append_left _ hu', hdist⟩
          · rw [hdep_eq, ← hmax_eq]
            have h1 := hy_le z
            have h2 : run l z (x - unitSite i) ≤ deposit (run l z) x x := by
              unfold deposit
              rw [Function.update_self]
              have hmem : max (run l z (x + unitSite i)) (run l z (x - unitSite i)) ∈
                insert (run l z x + 1) ((Finset.univ : Finset (Fin d)).image
                  (fun i => max (run l z (x + unitSite i)) (run l z (x - unitSite i)))) :=
                Finset.mem_insert.mpr (Or.inr (Finset.mem_image_of_mem _ hi))
              exact le_trans (le_max_right _ _) (Finset.le_max' _ _ hmem)
            omega
        · rw [max_eq_left hle] at hmax_eq
          obtain ⟨y, hy_loc, hy_le⟩ := ih (x + unitSite i)
          refine ⟨y, ?_, fun z => ?_⟩
          · rcases hy_loc with rfl | ⟨u', hu', hdist⟩
            · refine Or.inr ⟨x, List.mem_append_right _ (List.mem_singleton_self _), fun j => ?_⟩
              simp only [Pi.add_apply, unitSite]
              split_ifs <;> norm_num
            · exact Or.inr ⟨u', List.mem_append_left _ hu', hdist⟩
          · rw [hdep_eq, ← hmax_eq]
            have h1 := hy_le z
            have h2 : run l z (x + unitSite i) ≤ deposit (run l z) x x := by
              unfold deposit
              rw [Function.update_self]
              have hmem : max (run l z (x + unitSite i)) (run l z (x - unitSite i)) ∈
                insert (run l z x + 1) ((Finset.univ : Finset (Fin d)).image
                  (fun i => max (run l z (x + unitSite i)) (run l z (x - unitSite i)))) :=
                Finset.mem_insert.mpr (Or.inr (Finset.mem_image_of_mem _ hi))
              exact le_trans (le_max_left _ _) (Finset.le_max' _ _ hmem)
            omega
    · obtain ⟨y, hy_loc, hy_le⟩ := ih x
      refine ⟨y, ?_, fun z => ?_⟩
      · rcases hy_loc with rfl | ⟨u', hu', hdist⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨u', List.mem_append_left _ hu', hdist⟩
      · simp only [run_append, run_cons, run_nil, deposit, Function.update_of_ne hxu]
        exact hy_le z

private lemma location_abs_le {d R : ℕ} (b : Box d R) (i : Fin d) :
    |location b i| ≤ (R : ℤ) := by
  simp only [location]
  have hlt := (b i).isLt
  rw [abs_le]
  omega

private def embedShift {d R S : ℕ} (y : Site d) (hy : ∀ i : Fin d, |y i| ≤ (S : ℤ) + 1) :
    Box d R ↪ Box d (R + S + 1) where
  toFun b i := ⟨(b i).val + (y i + (S : ℤ) + 1).toNat, by
    have hb := (b i).isLt
    have hyi := abs_le.mp (hy i)
    omega⟩
  inj' b₁ b₂ heq := by
    funext i
    have hi := congrArg (fun f : Box d (R + S + 1) => (f i).val) heq
    dsimp only at hi
    apply Fin.ext
    omega

private lemma location_embedShift {d R S : ℕ} (y : Site d) (hy : ∀ i : Fin d, |y i| ≤ (S : ℤ) + 1)
    (b : Box d R) :
    location (embedShift y hy b) = location b + y := by
  funext i
  have hyi := abs_le.mp (hy i)
  have h1 : ((y i + (S : ℤ) + 1).toNat : ℤ) = y i + (S : ℤ) + 1 := Int.toNat_of_nonneg (by omega)
  change (((b i).val + (y i + (S : ℤ) + 1).toNat : ℕ) : ℤ) - ((R + S + 1 : ℕ) : ℤ) =
    ((b i).val : ℤ) - (R : ℤ) + y i
  push_cast
  rw [h1]
  ring

private def embedBox {d R S : ℕ} : Box d S ↪ Box d (R + S + 1) where
  toFun b i := ⟨(b i).val + R + 1, by have := (b i).isLt; omega⟩
  inj' b₁ b₂ heq := by
    funext i
    have hi := congrArg (fun f : Box d (R + S + 1) => (f i).val) heq
    dsimp only at hi
    apply Fin.ext
    omega

private lemma location_embedBox {d R S : ℕ} (b : Box d S) :
    location (embedBox (R := R) b) = location b := by
  funext i
  change (((b i).val + R + 1 : ℕ) : ℤ) - ((R + S + 1 : ℕ) : ℤ) = ((b i).val : ℤ) - (S : ℤ)
  push_cast
  ring

/-- Poisson thinning inequality on words over a finite alphabet. -/
private lemma thin_le {α T : Type*} [Fintype α] [Fintype T] [DecidableEq T]
    (ι : α ↪ T) (t : ℝ) (ht : 0 ≤ t)
    (G : List T → ℝ) (hG0 : ∀ l, 0 ≤ G l) (hGmono : ∀ l₁ l₂, List.Sublist l₁ l₂ → G l₁ ≤ G l₂)
    (hsumT : Summable fun k : ℕ =>
      t ^ k / (k.factorial : ℝ) * ∑ w : Fin k → T, G (List.ofFn w)) :
    Real.exp (-(Fintype.card α : ℝ) * t) *
      ∑' a : ℕ, t ^ a / (a.factorial : ℝ) * ∑ w : Fin a → α, G ((List.ofFn w).map ι) ≤
    Real.exp (-(Fintype.card T : ℝ) * t) *
      ∑' k : ℕ, t ^ k / (k.factorial : ℝ) * ∑ w : Fin k → T, G (List.ofFn w) := by
  let S_in : Finset T := Finset.univ.map ι
  let S_out : Finset T := Finset.univ \ S_in
  have hcard_in : S_in.card = Fintype.card α := by simp [S_in]
  have hcard_out : S_out.card = Fintype.card T - Fintype.card α := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard_in]
  have hcard_le : Fintype.card α ≤ Fintype.card T := Fintype.card_le_of_injective ι ι.injective
  have hcard_add : (Fintype.card α : ℝ) + (S_out.card : ℝ) = (Fintype.card T : ℝ) := by
    rw [hcard_out]
    exact_mod_cast Nat.add_sub_of_le hcard_le
  -- Combinatorial step for each length k
  have hcomb : ∀ k : ℕ,
      ∑ a ∈ Finset.range (k + 1),
        ((k.choose a : ℕ) : ℝ) * (S_out.card : ℝ) ^ (k - a) *
          ∑ w : Fin a → α, G ((List.ofFn w).map ι) ≤
      ∑ w : Fin k → T, G (List.ofFn w) := by
    intro k
    let p : (Fin k → T) → Finset (Fin k) := fun w => Finset.univ.filter (fun i => w i ∈ S_in)
    rw [← Finset.sum_fiberwise_of_maps_to (g := p) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    have hpowset : ∀ I : Finset (Fin k),
        ((S_out.card : ℝ) ^ (k - I.card) *
          ∑ u : Fin I.card → α, G ((List.ofFn u).map ι)) ≤
        ∑ w ∈ Finset.univ.filter (fun w : Fin k → T => p w = I), G (List.ofFn w) := by
      intro I
      let eI : Fin I.card ≃o {i : Fin k // i ∈ I} := I.orderIsoOfFin rfl
      let eC : Fin (k - I.card) ≃ {i : Fin k // i ∉ I} := by
        have hcc : (Finset.univ \ I).card = k - I.card := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        exact (Fintype.equivFinOfCardEq (by
          rw [Fintype.card_subtype]
          have heq : (Finset.univ.filter fun x : Fin k => x ∉ I) = Finset.univ \ I := by
            ext i; simp
          rw [heq, hcc])).symm
      let merge : (Fin I.card → α) × (Fin (k - I.card) → {x : T // x ∈ S_out}) → (Fin k → T) :=
        fun ⟨u, v⟩ i =>
          if hi : i ∈ I then ι (u (eI.symm ⟨i, hi⟩))
          else (v (eC.symm ⟨i, hi⟩)).val
      have hmerge_mem : ∀ uv, merge uv ∈ Finset.univ.filter (fun w : Fin k → T => p w = I) := by
        intro ⟨u, v⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, p]
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, merge]
        by_cases hi : i ∈ I
        · simp only [dif_pos hi, hi, iff_true, S_in, Finset.mem_map, Finset.mem_univ, true_and]
          exact ⟨_, rfl⟩
        · simp only [dif_neg hi, hi, iff_false]
          exact (Finset.mem_sdiff.mp (v (eC.symm ⟨i, hi⟩)).property).2
      have hmerge_inj : Function.Injective merge := by
        intro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ heq
        ext j
        · have hj := congrFun heq (eI j).val
          simp only [merge, dif_pos (eI j).property, Subtype.coe_eta, OrderIso.symm_apply_apply] at hj
          exact ι.injective hj
        · have hj := congrFun heq (eC j).val
          simp only [merge, dif_neg (eC j).property, Subtype.coe_eta, Equiv.symm_apply_apply] at hj
          exact hj
      have hsublist : ∀ uv : (Fin I.card → α) × (Fin (k - I.card) → {x : T // x ∈ S_out}),
          List.Sublist ((List.ofFn uv.1).map ι) (List.ofFn (merge uv)) := by
        intro ⟨u, v⟩
        have h1 : (List.ofFn u).map ι =
            (List.ofFn (fun j : Fin I.card => (eI j).val)).map (merge (u, v)) := by
          rw [List.map_ofFn, List.map_ofFn]
          congr 1; funext j
          simp only [Function.comp_apply, merge, dif_pos (eI j).property, Subtype.coe_eta,
            OrderIso.symm_apply_apply]
        rw [h1]
        have hfilt : List.ofFn (fun j : Fin I.card => (eI j).val) =
            (List.finRange k).filter (fun x => decide (x ∈ I)) := by
          have hp1 : (List.ofFn (fun j : Fin I.card => (eI j).val)).Pairwise (· < ·) := by
            rw [List.pairwise_ofFn]
            exact fun a b hab => eI.strictMono hab
          have hp2 : ((List.finRange k).filter (fun x => decide (x ∈ I))).Pairwise (· < ·) :=
            (List.pairwise_lt_finRange k).filter _
          have hperm : (List.ofFn (fun j : Fin I.card => (eI j).val)).Perm
              ((List.finRange k).filter (fun x => decide (x ∈ I))) := by
            refine (List.perm_ext_iff_of_nodup (hp1.imp ne_of_lt) (hp2.imp ne_of_lt)).mpr fun x => ?_
            simp only [List.mem_ofFn, Set.mem_range, List.mem_filter, List.mem_finRange,
              true_and, decide_eq_true_eq]
            constructor
            · rintro ⟨j, rfl⟩; exact (eI j).property
            · intro hx; exact ⟨eI.symm ⟨x, hx⟩, by simp⟩
          exact hperm.eq_of_pairwise' hp1 hp2
        rw [hfilt, List.ofFn_eq_map]
        exact List.filter_sublist.map (merge (u, v))
      have hsum_le :
          ∑ uv : (Fin I.card → α) × (Fin (k - I.card) → {x : T // x ∈ S_out}),
            G ((List.ofFn uv.1).map ι) ≤
          ∑ w ∈ Finset.univ.filter (fun w : Fin k → T => p w = I), G (List.ofFn w) := by
        calc _ ≤ ∑ uv : (Fin I.card → α) × (Fin (k - I.card) → {x : T // x ∈ S_out}),
                G (List.ofFn (merge uv)) :=
              Finset.sum_le_sum fun uv _ => hGmono _ _ (hsublist uv)
          _ = ∑ w ∈ Finset.univ.image merge, G (List.ofFn w) :=
              (Finset.sum_image (f := fun w => G (List.ofFn w)) (fun a _ b _ h => hmerge_inj h)).symm
          _ ≤ ∑ w ∈ Finset.univ.filter (fun w : Fin k → T => p w = I), G (List.ofFn w) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hG0 _)
              intro w hw
              rcases Finset.mem_image.mp hw with ⟨uv, _, rfl⟩
              exact hmerge_mem uv
      have hprod_eq :
          ∑ uv : (Fin I.card → α) × (Fin (k - I.card) → {x : T // x ∈ S_out}),
            G ((List.ofFn uv.1).map ι) =
          (S_out.card : ℝ) ^ (k - I.card) * ∑ u : Fin I.card → α, G ((List.ofFn u).map ι) := by
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
          Fintype.card_coe, Fintype.card_fin]
        rw [← Finset.mul_sum]
        push_cast
        ring
      linarith
    calc ∑ a ∈ Finset.range (k + 1),
            ((k.choose a : ℕ) : ℝ) * (S_out.card : ℝ) ^ (k - a) *
              ∑ w : Fin a → α, G ((List.ofFn w).map ι)
        = ∑ a ∈ Finset.range (k + 1),
            ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin k) => I.card = a),
              ((S_out.card : ℝ) ^ (k - I.card) *
                ∑ u : Fin I.card → α, G ((List.ofFn u).map ι)) := by
          refine Finset.sum_congr rfl fun a ha => ?_
          have hcard_eq : (Finset.univ.filter (fun I : Finset (Fin k) => I.card = a)).card =
              k.choose a := by
            have heq : (Finset.univ.filter (fun I : Finset (Fin k) => I.card = a)) =
                (Finset.univ : Finset (Fin k)).powersetCard a := by
              ext I; simp [Finset.mem_powersetCard]
            rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
          have hconst : ∀ I ∈ Finset.univ.filter (fun I : Finset (Fin k) => I.card = a),
              (S_out.card : ℝ) ^ (k - I.card) * ∑ u : Fin I.card → α, G ((List.ofFn u).map ι) =
              (S_out.card : ℝ) ^ (k - a) * ∑ u : Fin a → α, G ((List.ofFn u).map ι) := by
            intro I hI
            have hIa : I.card = a := (Finset.mem_filter.mp hI).2
            subst hIa; rfl
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard_eq, nsmul_eq_mul]
          ring
      _ ≤ ∑ a ∈ Finset.range (k + 1),
            ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin k) => I.card = a),
              ∑ w ∈ Finset.univ.filter (fun w : Fin k → T => p w = I), G (List.ofFn w) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun I _ => hpowset I
      _ = ∑ I : Finset (Fin k),
            ∑ w ∈ Finset.univ.filter (fun w : Fin k → T => p w = I), G (List.ofFn w) := by
          rw [Finset.sum_fiberwise_of_maps_to]
          intro I _
          rw [Finset.mem_range]
          exact Nat.lt_succ_of_le (by simpa using I.card_le_univ)
  -- Now compare partial sums of the Poisson series
  let fα : ℕ → ℝ := fun a => t ^ a / (a.factorial : ℝ) * ∑ w : Fin a → α, G ((List.ofFn w).map ι)
  let fT : ℕ → ℝ := fun k => t ^ k / (k.factorial : ℝ) * ∑ w : Fin k → T, G (List.ofFn w)
  have hfα0 : ∀ a, 0 ≤ fα a := fun a => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hG0 _)
  have hfT0 : ∀ k, 0 ≤ fT k := fun k => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hG0 _)
  have hpartial : ∀ A C : ℕ,
      (∑ a ∈ Finset.range A, fα a) *
        (∑ c ∈ Finset.range C, (t * (S_out.card : ℝ)) ^ c / (c.factorial : ℝ)) ≤
      ∑' k : ℕ, fT k := by
    intro A C
    calc (∑ a ∈ Finset.range A, fα a) *
            (∑ c ∈ Finset.range C, (t * (S_out.card : ℝ)) ^ c / (c.factorial : ℝ))
        = ∑ p ∈ Finset.range A ×ˢ Finset.range C,
            fα p.1 * ((t * (S_out.card : ℝ)) ^ p.2 / (p.2.factorial : ℝ)) := by
          rw [Finset.sum_mul_sum, Finset.sum_product]
      _ ≤ ∑ k ∈ Finset.range (A + C),
            ∑ a ∈ Finset.range (k + 1),
              fα a * ((t * (S_out.card : ℝ)) ^ (k - a) / ((k - a).factorial : ℝ)) := by
          have hsub : (Finset.range A ×ˢ Finset.range C).image
                (fun p : ℕ × ℕ => (⟨p.1 + p.2, p.1⟩ : Σ _ : ℕ, ℕ)) ⊆
              (Finset.range (A + C)).sigma (fun k => Finset.range (k + 1)) := by
            intro ⟨k, a⟩ hka
            rcases Finset.mem_image.mp hka with ⟨⟨a', c'⟩, hac, heq⟩
            rcases Finset.mem_product.mp hac with ⟨ha', hc'⟩
            simp only [Finset.mem_range] at ha' hc'
            simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
            simp only [Finset.mem_sigma, Finset.mem_range]
            omega
          have hinj : Set.InjOn (fun p : ℕ × ℕ => (⟨p.1 + p.2, p.1⟩ : Σ _ : ℕ, ℕ))
              (Finset.range A ×ˢ Finset.range C : Set (ℕ × ℕ)) := by
            intro ⟨a₁, c₁⟩ _ ⟨a₂, c₂⟩ _ h
            simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
            ext <;> omega
          conv_rhs => rw [← Finset.sum_sigma (f := fun q : Σ _ : ℕ, ℕ => fα q.2 * ((t * (S_out.card : ℝ)) ^ (q.1 - q.2) / ((q.1 - q.2).factorial : ℝ)))]
          calc _ = ∑ q ∈ (Finset.range A ×ˢ Finset.range C).image
                    (fun p : ℕ × ℕ => (⟨p.1 + p.2, p.1⟩ : Σ _ : ℕ, ℕ)),
                  fα q.2 * ((t * (S_out.card : ℝ)) ^ (q.1 - q.2) / ((q.1 - q.2).factorial : ℝ)) := by
                rw [Finset.sum_image (fun ⟨a₁, c₁⟩ _ ⟨a₂, c₂⟩ _ h => by
                  simp only [Sigma.mk.inj_iff, heq_eq_eq] at h; ext <;> omega)]
                refine Finset.sum_congr rfl fun ⟨a, c⟩ _ => ?_
                simp
            _ ≤ _ := by
                refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => ?_
                exact mul_nonneg (hfα0 _) (by positivity)
      _ ≤ ∑ k ∈ Finset.range (A + C), fT k := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hterm : ∑ a ∈ Finset.range (k + 1),
              fα a * ((t * (S_out.card : ℝ)) ^ (k - a) / ((k - a).factorial : ℝ)) =
              t ^ k / (k.factorial : ℝ) * ∑ a ∈ Finset.range (k + 1),
                ((k.choose a : ℕ) : ℝ) * (S_out.card : ℝ) ^ (k - a) *
                  ∑ w : Fin a → α, G ((List.ofFn w).map ι) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a ha => ?_
            have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
            have hch : (k.choose a : ℝ) * (a.factorial : ℝ) * ((k - a).factorial : ℝ) =
                (k.factorial : ℝ) := by
              exact_mod_cast Nat.choose_mul_factorial_mul_factorial hak
            have hfa : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
            have hfb : ((k - a).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
            have hpow : t ^ a * t ^ (k - a) = t ^ k := by rw [← pow_add, Nat.add_sub_of_le hak]
            simp only [fα, mul_pow]
            field_simp [hfa, hfb, hfk]
            rw [← hch, ← hpow]
            ring
          rw [hterm]
          exact mul_le_mul_of_nonneg_left (hcomb k) (by positivity)
      _ ≤ ∑' k : ℕ, fT k := hsumT.sum_le_tsum _ (fun k _ => hfT0 k)
  have hexp : HasSum (fun c : ℕ => (t * (S_out.card : ℝ)) ^ c / (c.factorial : ℝ))
      (Real.exp (t * (S_out.card : ℝ))) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have hA : ∀ A : ℕ,
      (∑ a ∈ Finset.range A, fα a) * Real.exp (t * (S_out.card : ℝ)) ≤ ∑' k : ℕ, fT k := by
    intro A
    have htend : Tendsto
        (fun C : ℕ => (∑ a ∈ Finset.range A, fα a) *
          ∑ c ∈ Finset.range C, (t * (S_out.card : ℝ)) ^ c / (c.factorial : ℝ))
        atTop (𝓝 ((∑ a ∈ Finset.range A, fα a) * Real.exp (t * (S_out.card : ℝ)))) :=
      (hexp.tendsto_sum_nat).const_mul _
    exact le_of_tendsto htend (Eventually.of_forall fun C => hpartial A C)
  have hsumα : Summable fα := by
    refine summable_of_sum_range_le hfα0 (c := (∑' k : ℕ, fT k) * Real.exp (-(t * (S_out.card : ℝ))))
      fun A => ?_
    have h1 := hA A
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(t * (S_out.card : ℝ)))).le
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h2
    exact h2
  have htsum : (∑' a : ℕ, fα a) * Real.exp (t * (S_out.card : ℝ)) ≤ ∑' k : ℕ, fT k := by
    have htend : Tendsto (fun A : ℕ => (∑ a ∈ Finset.range A, fα a) * Real.exp (t * (S_out.card : ℝ)))
        atTop (𝓝 ((∑' a : ℕ, fα a) * Real.exp (t * (S_out.card : ℝ)))) :=
      (hsumα.hasSum.tendsto_sum_nat).mul_const _
    exact le_of_tendsto htend (Eventually.of_forall hA)
  have hmul := mul_le_mul_of_nonneg_left htsum (Real.exp_pos (-(Fintype.card T : ℝ) * t)).le
  refine le_trans (le_of_eq ?_) hmul
  rw [mul_comm (∑' a : ℕ, fα a), ← mul_assoc, ← Real.exp_add]
  congr 2
  nlinarith [hcard_add]

/-- Time-splitting inequality for Poisson sums on a finite alphabet (for n > 0). -/
private lemma time_split_pos {T : Type*} [Fintype T] (m n : ℝ) (hm : 0 ≤ m) (hn : 0 < n)
    (F : List T → ℝ) (hF0 : ∀ l, 0 ≤ F l)
    (hsumMN : Summable fun j : ℕ =>
      (m + n) ^ j / (j.factorial : ℝ) * ∑ w : Fin j → T, F (List.ofFn w)) :
    (∀ b : ℕ, ∀ w₂ : Fin b → T, Summable fun a : ℕ =>
      m ^ a / (a.factorial : ℝ) * ∑ w₁ : Fin a → T, F (List.ofFn w₁ ++ List.ofFn w₂)) ∧
    (Summable fun b : ℕ => n ^ b / (b.factorial : ℝ) * ∑ w₂ : Fin b → T,
      (Real.exp (-(Fintype.card T : ℝ) * m) *
        ∑' a : ℕ, m ^ a / (a.factorial : ℝ) * ∑ w₁ : Fin a → T,
          F (List.ofFn w₁ ++ List.ofFn w₂))) ∧
    Real.exp (-(Fintype.card T : ℝ) * n) *
      ∑' b : ℕ, n ^ b / (b.factorial : ℝ) * ∑ w₂ : Fin b → T,
        (Real.exp (-(Fintype.card T : ℝ) * m) *
          ∑' a : ℕ, m ^ a / (a.factorial : ℝ) * ∑ w₁ : Fin a → T,
            F (List.ofFn w₁ ++ List.ofFn w₂)) ≤
    Real.exp (-(Fintype.card T : ℝ) * (m + n)) *
      ∑' j : ℕ, (m + n) ^ j / (j.factorial : ℝ) * ∑ w : Fin j → T, F (List.ofFn w) := by
  let fMN : ℕ → ℝ := fun j => (m + n) ^ j / (j.factorial : ℝ) * ∑ w : Fin j → T, F (List.ofFn w)
  have hfMN0 : ∀ j, 0 ≤ fMN j := fun j => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hF0 _)
  have hAB : ∀ A B : ℕ,
      ∑ b ∈ Finset.range B, n ^ b / (b.factorial : ℝ) * ∑ w₂ : Fin b → T,
        (∑ a ∈ Finset.range A, m ^ a / (a.factorial : ℝ) *
          ∑ w₁ : Fin a → T, F (List.ofFn w₁ ++ List.ofFn w₂)) ≤
      ∑' j : ℕ, fMN j := by
    intro A B
    have hsplit_eq : ∀ j : ℕ,
        fMN j = ∑ a ∈ Finset.range (j + 1),
          (m ^ a / (a.factorial : ℝ)) * (n ^ (j - a) / ((j - a).factorial : ℝ)) *
            ∑ w₂ : Fin (j - a) → T, ∑ w₁ : Fin a → T, F (List.ofFn w₁ ++ List.ofFn w₂) := by
      intro j
      simp only [fMN]
      have hpow : (m + n) ^ j = ∑ a ∈ Finset.range (j + 1),
          (j.choose a : ℝ) * m ^ a * n ^ (j - a) := by
        rw [add_pow]
        refine Finset.sum_congr rfl fun a _ => ?_
        ring
      have hbij : ∀ a ≤ j,
          ∑ w : Fin j → T, F (List.ofFn w) =
          ∑ w₂ : Fin (j - a) → T, ∑ w₁ : Fin a → T, F (List.ofFn w₁ ++ List.ofFn w₂) := by
        intro a haj
        let e_fin : Fin a ⊕ Fin (j - a) ≃ Fin j :=
          finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le haj))
        let e : (Fin a → T) × (Fin (j - a) → T) ≃ (Fin j → T) :=
          (Equiv.sumArrowEquivProdArrow (Fin a) (Fin (j - a)) T).symm.trans
            (Equiv.arrowCongr e_fin (Equiv.refl T))
        rw [Finset.sum_comm, ← Fintype.sum_prod_type (f := fun p : (Fin a → T) × (Fin (j - a) → T) => F (List.ofFn p.1 ++ List.ofFn p.2))]
        rw [← Equiv.sum_comp e]
        refine Finset.sum_congr rfl fun ⟨w₁, w₂⟩ _ => ?_
        congr 1
        apply List.ext_getElem
        · simp [Nat.add_sub_of_le haj]
        · intro idx h1 h2
          have hidxj : idx < j := by simpa using h1
          rw [List.getElem_ofFn, List.getElem_append]
          simp only [List.length_ofFn, List.getElem_ofFn]
          by_cases hia : idx < a
          · rw [dif_pos hia]
            have hsym : e_fin.symm ⟨idx, hidxj⟩ = Sum.inl ⟨idx, hia⟩ := by
              apply e_fin.injective
              simp [e_fin, finSumFinEquiv_apply_left]
            change Sum.elim w₁ w₂ (e_fin.symm ⟨idx, hidxj⟩) = w₁ ⟨idx, hia⟩
            rw [hsym]; rfl
          · rw [dif_neg hia]
            have hsym : e_fin.symm ⟨idx, hidxj⟩ = Sum.inr ⟨idx - a, by omega⟩ := by
              apply e_fin.injective
              simp [e_fin, finSumFinEquiv_apply_right, Nat.add_sub_of_le (not_lt.mp hia)]
            change Sum.elim w₁ w₂ (e_fin.symm ⟨idx, hidxj⟩) = w₂ ⟨idx - a, by omega⟩
            rw [hsym]; rfl
      rw [hpow, Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a ha => ?_
      have haj : a ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [hbij a haj]
      have hch : (j.choose a : ℝ) * (a.factorial : ℝ) * ((j - a).factorial : ℝ) =
          (j.factorial : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial haj
      have hfa : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
      have hfb : ((j - a).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hfj : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      field_simp [hfa, hfb, hfj]
      rw [← hch]
      ring
    calc ∑ b ∈ Finset.range B, n ^ b / (b.factorial : ℝ) * ∑ w₂ : Fin b → T,
            (∑ a ∈ Finset.range A, m ^ a / (a.factorial : ℝ) *
              ∑ w₁ : Fin a → T, F (List.ofFn w₁ ++ List.ofFn w₂))
        = ∑ p ∈ Finset.range A ×ˢ Finset.range B,
            (m ^ p.1 / (p.1.factorial : ℝ)) * (n ^ p.2 / (p.2.factorial : ℝ)) *
              ∑ w₂ : Fin p.2 → T, ∑ w₁ : Fin p.1 → T, F (List.ofFn w₁ ++ List.ofFn w₂) := by
          rw [Finset.sum_product_right]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.mul_sum]
          ring
      _ ≤ ∑ j ∈ Finset.range (A + B), fMN j := by
          simp_rw [hsplit_eq]
          conv_rhs => rw [← Finset.sum_sigma (f := fun q : Σ _ : ℕ, ℕ => (m ^ q.2 / (q.2.factorial : ℝ)) * (n ^ (q.1 - q.2) / ((q.1 - q.2).factorial : ℝ)) * ∑ w₂ : Fin (q.1 - q.2) → T, ∑ w₁ : Fin q.2 → T, F (List.ofFn w₁ ++ List.ofFn w₂))]
          have hsub : (Finset.range A ×ˢ Finset.range B).image
                (fun p : ℕ × ℕ => (⟨p.1 + p.2, p.1⟩ : Σ _ : ℕ, ℕ)) ⊆
              (Finset.range (A + B)).sigma (fun j => Finset.range (j + 1)) := by
            intro ⟨j, a⟩ hja
            rcases Finset.mem_image.mp hja with ⟨⟨a', b'⟩, hab, heq⟩
            rcases Finset.mem_product.mp hab with ⟨ha', hb'⟩
            simp only [Finset.mem_range] at ha' hb'
            simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
            simp only [Finset.mem_sigma, Finset.mem_range]
            omega
          have hinj : Set.InjOn (fun p : ℕ × ℕ => (⟨p.1 + p.2, p.1⟩ : Σ _ : ℕ, ℕ))
              (Finset.range A ×ˢ Finset.range B : Set (ℕ × ℕ)) := by
            intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
            simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
            ext <;> omega
          calc _ = ∑ q ∈ (Finset.range A ×ˢ Finset.range B).image
                    (fun p : ℕ × ℕ => (⟨p.1 + p.2, p.1⟩ : Σ _ : ℕ, ℕ)),
                  (m ^ q.2 / (q.2.factorial : ℝ)) * (n ^ (q.1 - q.2) / ((q.1 - q.2).factorial : ℝ)) *
                    ∑ w₂ : Fin (q.1 - q.2) → T, ∑ w₁ : Fin q.2 → T,
                      F (List.ofFn w₁ ++ List.ofFn w₂) := by
                rw [Finset.sum_image (fun ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h => by
                  simp only [Sigma.mk.inj_iff, heq_eq_eq] at h; ext <;> omega)]
                refine Finset.sum_congr rfl fun ⟨a, b⟩ _ => ?_
                dsimp only
                have hgen : ∀ k (hk : k = b),
                    (m ^ a / (a.factorial : ℝ)) * (n ^ b / (b.factorial : ℝ)) *
                      ∑ w₂ : Fin b → T, ∑ w₁ : Fin a → T, F (List.ofFn w₁ ++ List.ofFn w₂) =
                    (m ^ a / (a.factorial : ℝ)) * (n ^ k / (k.factorial : ℝ)) *
                      ∑ w₂ : Fin k → T, ∑ w₁ : Fin a → T, F (List.ofFn w₁ ++ List.ofFn w₂) := by
                  rintro _ rfl; rfl
                exact hgen (a + b - a) (Nat.add_sub_cancel_left a b)
            _ ≤ _ := by
                refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => ?_
                exact mul_nonneg (mul_nonneg (by positivity) (by positivity))
                  (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hF0 _)
      _ ≤ ∑' j : ℕ, fMN j := hsumMN.sum_le_tsum _ (fun j _ => hfMN0 j)
  have hsum_inner : ∀ b : ℕ, ∀ w₂ : Fin b → T,
      Summable fun a : ℕ => m ^ a / (a.factorial : ℝ) *
        ∑ w₁ : Fin a → T, F (List.ofFn w₁ ++ List.ofFn w₂) := by
    intro b w₂
    have hnb_pos : 0 < n ^ b / (b.factorial : ℝ) := by positivity
    refine summable_of_sum_range_le
      (fun a => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hF0 _))
      (c := (∑' j : ℕ, fMN j) / (n ^ b / (b.factorial : ℝ))) fun A => ?_
    rw [le_div_iff₀ hnb_pos]
    calc (∑ a ∈ Finset.range A, m ^ a / (a.factorial : ℝ) *
            ∑ w₁ : Fin a → T, F (List.ofFn w₁ ++ List.ofFn w₂)) *
          (n ^ b / (b.factorial : ℝ))
        = n ^ b / (b.factorial : ℝ) *
          (∑ a ∈ Finset.range A, m ^ a / (a.factorial : ℝ) *
            ∑ w₁ : Fin a → T, F (List.ofFn w₁ ++ List.ofFn w₂)) := mul_comm _ _
      _ ≤ n ^ b / (b.factorial : ℝ) * ∑ w₂' : Fin b → T,
          (∑ a ∈ Finset.range A, m ^ a / (a.factorial : ℝ) *
            ∑ w₁ : Fin a → T, F (List.ofFn w₁ ++ List.ofFn w₂')) := by
          refine mul_le_mul_of_nonneg_left ?_ hnb_pos.le
          exact Finset.single_le_sum (f := fun w₂' : Fin b → T =>
            ∑ a ∈ Finset.range A, m ^ a / (a.factorial : ℝ) *
              ∑ w₁ : Fin a → T, F (List.ofFn w₁ ++ List.ofFn w₂'))
            (fun _ _ => Finset.sum_nonneg fun _ _ =>
              mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hF0 _))
            (Finset.mem_univ w₂)
      _ ≤ ∑ b' ∈ Finset.range (b + 1), n ^ b' / (b'.factorial : ℝ) * ∑ w₂' : Fin b' → T,
          (∑ a ∈ Finset.range A, m ^ a / (a.factorial : ℝ) *
            ∑ w₁ : Fin a → T, F (List.ofFn w₁ ++ List.ofFn w₂')) := by
          exact Finset.single_le_sum (f := fun b' => n ^ b' / (b'.factorial : ℝ) *
            ∑ w₂' : Fin b' → T, ∑ a ∈ Finset.range A, m ^ a / (a.factorial : ℝ) *
              ∑ w₁ : Fin a → T, F (List.ofFn w₁ ++ List.ofFn w₂'))
            (fun _ _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ =>
                mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hF0 _)))
            (Finset.mem_range.mpr (Nat.lt_succ_self b))
      _ ≤ ∑' j : ℕ, fMN j := hAB A (b + 1)
  have hB_le : ∀ B : ℕ,
      ∑ b ∈ Finset.range B, n ^ b / (b.factorial : ℝ) * ∑ w₂ : Fin b → T,
        (∑' a : ℕ, m ^ a / (a.factorial : ℝ) *
          ∑ w₁ : Fin a → T, F (List.ofFn w₁ ++ List.ofFn w₂)) ≤
      ∑' j : ℕ, fMN j := by
    intro B
    have htend : Tendsto
        (fun A : ℕ => ∑ b ∈ Finset.range B, n ^ b / (b.factorial : ℝ) * ∑ w₂ : Fin b → T,
          (∑ a ∈ Finset.range A, m ^ a / (a.factorial : ℝ) *
            ∑ w₁ : Fin a → T, F (List.ofFn w₁ ++ List.ofFn w₂)))
        atTop
        (𝓝 (∑ b ∈ Finset.range B, n ^ b / (b.factorial : ℝ) * ∑ w₂ : Fin b → T,
          (∑' a : ℕ, m ^ a / (a.factorial : ℝ) *
            ∑ w₁ : Fin a → T, F (List.ofFn w₁ ++ List.ofFn w₂)))) := by
      refine tendsto_finset_sum _ fun b _ => Tendsto.const_mul _ ?_
      refine tendsto_finset_sum _ fun w₂ _ => (hsum_inner b w₂).hasSum.tendsto_sum_nat
    exact le_of_tendsto htend (Eventually.of_forall fun A => hAB A B)
  have hsum_outer0 : Summable fun b : ℕ => n ^ b / (b.factorial : ℝ) * ∑ w₂ : Fin b → T,
      (∑' a : ℕ, m ^ a / (a.factorial : ℝ) *
        ∑ w₁ : Fin a → T, F (List.ofFn w₁ ++ List.ofFn w₂)) :=
    summable_of_sum_range_le
      (fun b => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
        tsum_nonneg fun _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hF0 _)))
      hB_le
  have hsum_outer : Summable fun b : ℕ => n ^ b / (b.factorial : ℝ) * ∑ w₂ : Fin b → T,
      (Real.exp (-(Fintype.card T : ℝ) * m) *
        ∑' a : ℕ, m ^ a / (a.factorial : ℝ) *
          ∑ w₁ : Fin a → T, F (List.ofFn w₁ ++ List.ofFn w₂)) := by
    have h := hsum_outer0.mul_left (Real.exp (-(Fintype.card T : ℝ) * m))
    refine h.congr fun b => ?_
    rw [← Finset.mul_sum]; ring
  have htsum_le :
      ∑' b : ℕ, n ^ b / (b.factorial : ℝ) * ∑ w₂ : Fin b → T,
        (∑' a : ℕ, m ^ a / (a.factorial : ℝ) *
          ∑ w₁ : Fin a → T, F (List.ofFn w₁ ++ List.ofFn w₂)) ≤
      ∑' j : ℕ, fMN j :=
    le_of_tendsto hsum_outer0.hasSum.tendsto_sum_nat (Eventually.of_forall hB_le)
  refine ⟨hsum_inner, hsum_outer, ?_⟩
  have hfactor :
      ∑' b : ℕ, n ^ b / (b.factorial : ℝ) * ∑ w₂ : Fin b → T,
        (Real.exp (-(Fintype.card T : ℝ) * m) *
          ∑' a : ℕ, m ^ a / (a.factorial : ℝ) *
            ∑ w₁ : Fin a → T, F (List.ofFn w₁ ++ List.ofFn w₂)) =
      Real.exp (-(Fintype.card T : ℝ) * m) *
        ∑' b : ℕ, n ^ b / (b.factorial : ℝ) * ∑ w₂ : Fin b → T,
          (∑' a : ℕ, m ^ a / (a.factorial : ℝ) *
            ∑ w₁ : Fin a → T, F (List.ofFn w₁ ++ List.ofFn w₂)) := by
    rw [← tsum_mul_left]
    congr 1; funext b
    rw [← Finset.mul_sum]
    ring
  rw [hfactor]
  have hmul := mul_le_mul_of_nonneg_left htsum_le
    (mul_nonneg (Real.exp_pos (-(Fintype.card T : ℝ) * n)).le
      (Real.exp_pos (-(Fintype.card T : ℝ) * m)).le)
  refine le_trans (le_of_eq ?_) (hmul.trans (le_of_eq ?_))
  · ring
  · rw [← Real.exp_add]
    congr 2; ring

private lemma summable_box_site {d : ℕ} (i0 : Fin d) (M R : ℕ) (t : ℝ) (ht : 0 ≤ t) (y : Site d) :
    Summable fun j : ℕ => t ^ j / (j.factorial : ℝ) * ∑ w : Fin j → Box d R,
      (((run ((List.ofFn w).map location) (fun x => ((M : ℕ) : ℤ) * x i0) y -
        ((M : ℕ) : ℤ) * y i0 : ℤ) : ℝ)) := by
  set A : ℝ := Real.exp 1 + 2 * d * Real.exp M
  set N : ℝ := (Fintype.card (Box d R) : ℝ)
  have hdom : Summable fun j : ℕ => (t * (N + A)) ^ j / (j.factorial : ℝ) :=
    (NormedSpace.expSeries_div_hasSum_exp (t * (N + A))).summable
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) hdom
  · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ => ?_)
    have h0 := le_run ((List.ofFn w).map location) (fun x => ((M : ℕ) : ℤ) * x i0) y
    have hsub : 0 ≤ run ((List.ofFn w).map location) (fun x => ((M : ℕ) : ℤ) * x i0) y -
        ((M : ℕ) : ℤ) * y i0 := by omega
    exact_mod_cast hsub
  · have hw := exp_words i0 M R j y
    have hsum : ∑ w : Fin j → Box d R,
        (((run ((List.ofFn w).map location) (fun x => ((M : ℕ) : ℤ) * x i0) y -
          ((M : ℕ) : ℤ) * y i0 : ℤ) : ℝ)) ≤ (N + A) ^ j := by
      have hexp_le : ∑ w : Fin j → Box d R,
          Real.exp (((run ((List.ofFn w).map location) (fun x => ((M : ℕ) : ℤ) * x i0) y -
            ((M : ℕ) : ℤ) * y i0 : ℤ) : ℝ)) ≤ (N + A) ^ j := by
        have h1 : ∑ w : Fin j → Box d R,
            Real.exp (((run ((List.ofFn w).map location) (fun x => ((M : ℕ) : ℤ) * x i0) y -
              ((M : ℕ) : ℤ) * y i0 : ℤ) : ℝ)) =
            Real.exp (-((M : ℝ) * (y i0 : ℝ))) *
              ∑ w : Fin j → Box d R, Real.exp (((List.ofFn w).foldl (fun z b => deposit z (location b))
                (fun x => ((M : ℕ) : ℤ) * x i0) y : ℤ) : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [← Real.exp_add, run_ofFn_map]
          congr 1
          push_cast
          ring
        rw [h1]
        have hmul := mul_le_mul_of_nonneg_left hw (Real.exp_pos (-((M : ℝ) * (y i0 : ℝ)))).le
        refine hmul.trans (le_of_eq ?_)
        rw [← mul_assoc, mul_comm (Real.exp (-(↑M * ↑(y i0)))), mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      refine le_trans (Finset.sum_le_sum fun w _ => ?_) hexp_le
      have := Real.add_one_le_exp (((run ((List.ofFn w).map location)
        (fun x => ((M : ℕ) : ℤ) * x i0) y - ((M : ℕ) : ℤ) * y i0 : ℤ) : ℝ))
      linarith
    calc t ^ j / (j.factorial : ℝ) * ∑ w : Fin j → Box d R, _
        ≤ t ^ j / (j.factorial : ℝ) * (N + A) ^ j :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (t * (N + A)) ^ j / (j.factorial : ℝ) := by rw [mul_pow]; ring

private lemma exp_tsum_const {T : Type*} [Fintype T] (t : ℝ) :
    Real.exp (-(Fintype.card T : ℝ) * t) *
      ∑' j : ℕ, t ^ j / (j.factorial : ℝ) * (Fintype.card T : ℝ) ^ j = 1 := by
  have hexp : HasSum (fun j : ℕ => (t * (Fintype.card T : ℝ)) ^ j / (j.factorial : ℝ))
      (Real.exp (t * (Fintype.card T : ℝ))) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have heq : (fun j : ℕ => t ^ j / (j.factorial : ℝ) * (Fintype.card T : ℝ) ^ j) =
      (fun j : ℕ => (t * (Fintype.card T : ℝ)) ^ j / (j.factorial : ℝ)) := by
    funext j; rw [mul_pow]; ring
  rw [heq, hexp.tsum_eq, ← Real.exp_add]
  have : -(Fintype.card T : ℝ) * t + t * (Fintype.card T : ℝ) = 0 := by ring
  rw [this, Real.exp_zero]

private lemma summable_exp_const {T : Type*} [Fintype T] (t : ℝ) :
    Summable fun j : ℕ => t ^ j / (j.factorial : ℝ) * (Fintype.card T : ℝ) ^ j := by
  have heq : (fun j : ℕ => t ^ j / (j.factorial : ℝ) * (Fintype.card T : ℝ) ^ j) =
      (fun j : ℕ => (t * (Fintype.card T : ℝ)) ^ j / (j.factorial : ℝ)) := by
    funext j; rw [mul_pow]; ring
  rw [heq]
  exact (NormedSpace.expSeries_div_hasSum_exp (t * (Fintype.card T : ℝ))).summable

end OMA.P_arxiv_2110_10294_R2_H1

open OMA.P_arxiv_2110_10294_R2_H1 in
theorem OMA.solution : OMA.R_arxiv_2110_10294_R2.H1 := by
  intro d hd M m n R S
  let i0 : Fin d := ⟨0, hd⟩
  let h0 : Heights d := fun x => ((M : ℕ) : ℤ) * x i0
  let T := Box d (R + S + 1)
  let F : List T → ℝ := fun l => (run (l.map location) h0 0 : ℝ)
  have hF0 : ∀ l : List T, 0 ≤ F l := fun l => by
    have h := le_run (l.map location) h0 0
    simp only [h0, Pi.zero_apply, mul_zero] at h
    show (0 : ℝ) ≤ (run (l.map location) h0 0 : ℝ)
    exact_mod_cast h
  have hFmono : ∀ l₁ l₂ : List T, List.Sublist l₁ l₂ → F l₁ ≤ F l₂ := fun l₁ l₂ hsub => by
    show (run (l₁.map location) h0 0 : ℝ) ≤ (run (l₂.map location) h0 0 : ℝ)
    exact_mod_cast run_sublist_le (hsub.map location) h0 0
  have hsumMN : Summable fun j : ℕ =>
      ((m + n : ℕ) : ℝ) ^ j / (j.factorial : ℝ) * ∑ w : Fin j → T, F (List.ofFn w) := by
    convert summable_box_site i0 M (R + S + 1) ((m + n : ℕ) : ℝ) (by positivity) 0 using 1
    funext j; congr 1; refine Finset.sum_congr rfl fun w _ => ?_
    simp [F, h0, i0]
  -- Handle n = 0 separately via mean_zero + thin_le
  by_cases hn0 : n = 0
  · subst hn0
    have hzero := mean_zero i0 M S
    rw [hzero, add_zero]
    have hy0 : ∀ i : Fin d, |(0 : Site d) i| ≤ (S : ℤ) + 1 := fun _ => by simp; positivity
    have hthin := thin_le (embedShift (R := R) (S := S) 0 hy0) (m : ℝ) (by positivity) F hF0 hFmono
      (by simpa using hsumMN)
    refine le_trans (le_of_eq ?_) (hthin.trans (le_of_eq ?_))
    · congr 1; congr 1; funext a; congr 1; refine Finset.sum_congr rfl fun w _ => ?_
      simp only [F, run_ofFn_map, List.map_map]
      congr 1; congr 1; congr 1; funext b
      simp [location_embedShift]
    · congr 1; congr 1; funext j; congr 1; refine Finset.sum_congr rfl fun w _ => ?_
      simp [F, h0, i0, run_ofFn_map]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    -- Step 1: Time split on T
    obtain ⟨hsum_inner, hsum_outer, hstep1⟩ :=
      time_split_pos (m : ℝ) (n : ℝ) (by positivity) hn_pos F hF0
        (by simpa [Nat.cast_add] using hsumMN)
    -- Define Φ(l₂) for l₂ : List T
    let Φ : List T → ℝ := fun l₂ =>
      Real.exp (-(Fintype.card T : ℝ) * (m : ℝ)) *
        ∑' a : ℕ, ((m : ℕ) : ℝ) ^ a / (a.factorial : ℝ) * ∑ w₁ : Fin a → T,
          F (List.ofFn w₁ ++ l₂)
    have hΦ0 : ∀ l₂, 0 ≤ Φ l₂ := fun l₂ =>
      mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun _ =>
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hF0 _))
    have hΦ_inner_sum : ∀ l₂ : List T,
        Summable fun a : ℕ => ((m : ℕ) : ℝ) ^ a / (a.factorial : ℝ) * ∑ w₁ : Fin a → T,
          F (List.ofFn w₁ ++ l₂) := by
      intro l₂
      have hl : l₂ = List.ofFn (fun i : Fin l₂.length => l₂.get i) := (List.ofFn_get l₂).symm
      rw [hl]
      exact hsum_inner l₂.length (fun i => l₂.get i)
    have hΦmono : ∀ l₁ l₂ : List T, List.Sublist l₁ l₂ → Φ l₁ ≤ Φ l₂ := by
      intro l₁ l₂ hsub
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      exact (hΦ_inner_sum l₁).tsum_le_tsum (fun a =>
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w₁ _ =>
          hFmono _ _ (List.Sublist.append_left hsub _)) (by positivity)) (hΦ_inner_sum l₂)
    -- Step 2: Thin w₂ from T to Box d S
    have hstep2 := thin_le (embedBox (d := d) (R := R) (S := S)) (n : ℝ) (by positivity)
      Φ hΦ0 hΦmono hsum_outer
    -- Step 3: For each w₂ : Fin b → Box d S, lower-bound Φ((List.ofFn w₂).map embedBox)
    let E_R : ℝ := Real.exp (-(Fintype.card (Box d R) : ℝ) * (m : ℝ)) *
      ∑' a : ℕ, ((m : ℕ) : ℝ) ^ a / (a.factorial : ℝ) * ∑ w₁ : Fin a → Box d R,
        (((List.ofFn w₁).foldl (fun z b => deposit z (location b)) h0 0 : ℤ) : ℝ)
    have hstep3 : ∀ b : ℕ, ∀ w₂ : Fin b → Box d S,
        E_R + (((List.ofFn w₂).foldl (fun z b => deposit z (location b)) h0 0 : ℤ) : ℝ) ≤
          Φ ((List.ofFn w₂).map (embedBox (R := R))) := by
      intro b w₂
      let l₂S : List (Site d) := (List.ofFn w₂).map location
      have hl₂_eq : ((List.ofFn w₂).map (embedBox (R := R))).map location = l₂S := by
        rw [List.map_map]
        apply List.map_congr_left
        intro x _; exact location_embedBox x
      obtain ⟨y, hy_loc, hy_le⟩ := exists_witness l₂S h0 0
      have hy_abs : ∀ i : Fin d, |y i| ≤ (S : ℤ) + 1 := by
        intro i
        rcases hy_loc with rfl | ⟨u, hu, hdist⟩
        · simp; positivity
        · rcases List.mem_map.mp hu with ⟨b', _, rfl⟩
          have hb' := location_abs_le b' i
          have hd' := hdist i
          have h1 := abs_le.mp hb'
          have h2 := abs_le.mp hd'
          rw [abs_le]; omega
      let G_y : List T → ℝ := fun l₁ => ((run (l₁.map location) h0 y - h0 y : ℤ) : ℝ)
      have hGy0 : ∀ l₁, 0 ≤ G_y l₁ := fun l₁ => by
        have h := le_run (l₁.map location) h0 y
        have hsub : 0 ≤ run (l₁.map location) h0 y - h0 y := by omega
        show (0 : ℝ) ≤ ((run (l₁.map location) h0 y - h0 y : ℤ) : ℝ)
        exact_mod_cast hsub
      have hGymono : ∀ l₁ l₁', List.Sublist l₁ l₁' → G_y l₁ ≤ G_y l₁' := fun l₁ l₁' hsub => by
        have h := run_sublist_le (hsub.map location) h0 y
        have hle : run (l₁.map location) h0 y - h0 y ≤ run (l₁'.map location) h0 y - h0 y := by omega
        show ((run (l₁.map location) h0 y - h0 y : ℤ) : ℝ) ≤ ((run (l₁'.map location) h0 y - h0 y : ℤ) : ℝ)
        exact_mod_cast hle
      have hGy_sum : Summable fun a : ℕ =>
          ((m : ℕ) : ℝ) ^ a / (a.factorial : ℝ) * ∑ w₁ : Fin a → T, G_y (List.ofFn w₁) :=
        summable_box_site i0 M (R + S + 1) (m : ℝ) (by positivity) y
      -- Pointwise lower bound for every w₁ : Fin a → T
      have hpt : ∀ a : ℕ, ∀ w₁ : Fin a → T,
          G_y (List.ofFn w₁) + (run l₂S h0 0 : ℝ) ≤
            F (List.ofFn w₁ ++ (List.ofFn w₂).map (embedBox (R := R))) := by
        intro a w₁
        have h := hy_le (run ((List.ofFn w₁).map location) h0)
        simp only [F, G_y, List.map_append, hl₂_eq, run_append]
        exact_mod_cast h
      -- Sum over w₁ and a
      have hsum_const : Summable fun a : ℕ =>
          ((m : ℕ) : ℝ) ^ a / (a.factorial : ℝ) *
            ∑ _w₁ : Fin a → T, (run l₂S h0 0 : ℝ) := by
        have hc := (summable_exp_const (T := T) (m : ℝ)).mul_right (run l₂S h0 0 : ℝ)
        refine hc.congr fun a => ?_
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
          Fintype.card_fin]
        push_cast; ring
      have hsum_add :
          (Real.exp (-(Fintype.card T : ℝ) * (m : ℝ)) *
            ∑' a : ℕ, ((m : ℕ) : ℝ) ^ a / (a.factorial : ℝ) * ∑ w₁ : Fin a → T, G_y (List.ofFn w₁)) +
          (run l₂S h0 0 : ℝ) ≤ Φ ((List.ofFn w₂).map (embedBox (R := R))) := by
        have hconst_val :
            Real.exp (-(Fintype.card T : ℝ) * (m : ℝ)) *
              ∑' a : ℕ, ((m : ℕ) : ℝ) ^ a / (a.factorial : ℝ) *
                ∑ _w₁ : Fin a → T, (run l₂S h0 0 : ℝ) = (run l₂S h0 0 : ℝ) := by
          have heq : (fun a : ℕ => ((m : ℕ) : ℝ) ^ a / (a.factorial : ℝ) *
              ∑ _w₁ : Fin a → T, (run l₂S h0 0 : ℝ)) =
              (fun a : ℕ => (((m : ℕ) : ℝ) ^ a / (a.factorial : ℝ) * (Fintype.card T : ℝ) ^ a) *
                (run l₂S h0 0 : ℝ)) := by
            funext a
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
              Fintype.card_fin]
            push_cast; ring
          rw [heq, tsum_mul_right, ← mul_assoc, exp_tsum_const, one_mul]
        rw [← hconst_val, ← mul_add, ← hGy_sum.tsum_add hsum_const]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        exact (hGy_sum.add hsum_const).tsum_le_tsum (fun a => by
          rw [← mul_add, ← Finset.sum_add_distrib]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w₁ _ => hpt a w₁) (by positivity))
          (hΦ_inner_sum _)
      -- Thin G_y along embedShift y : Box d R ↪ T
      have hthin_y := thin_le (embedShift (R := R) (S := S) y hy_abs) (m : ℝ) (by positivity)
        G_y hGy0 hGymono hGy_sum
      have hER_eq : E_R = Real.exp (-(Fintype.card (Box d R) : ℝ) * (m : ℝ)) *
          ∑' a : ℕ, ((m : ℕ) : ℝ) ^ a / (a.factorial : ℝ) * ∑ w₁ : Fin a → Box d R,
            G_y ((List.ofFn w₁).map (embedShift (R := R) (S := S) y hy_abs)) := by
        dsimp only [E_R]
        congr 1; congr 1; funext a; congr 1; refine Finset.sum_congr rfl fun w₁ _ => ?_
        simp only [G_y, run_ofFn_map, List.map_map]
        have hloc : ((List.ofFn w₁).map (location ∘ embedShift (R := R) (S := S) y hy_abs)) =
            ((List.ofFn w₁).map location).map (· + y) := by
          rw [List.map_map]
          apply List.map_congr_left
          intro x _; exact location_embedShift y hy_abs x
        rw [hloc]
        have hsh := congrFun (run_shift ((List.ofFn w₁).map location) h0 y) 0
        have h0shift : (fun z : Site d => h0 (z + y)) = (fun z : Site d => h0 z + h0 y) := by
          funext z; simp only [h0, Pi.add_apply]; ring
        rw [h0shift, run_add_const, zero_add] at hsh
        dsimp only at hsh
        have heq_int : run (((List.ofFn w₁).map location).map (· + y)) h0 y - h0 y =
            run ((List.ofFn w₁).map location) h0 0 := by omega
        exact_mod_cast heq_int.symm
      rw [hER_eq]
      have hl₂S_eq : (run l₂S h0 0 : ℝ) =
          (((List.ofFn w₂).foldl (fun z b => deposit z (location b)) h0 0 : ℤ) : ℝ) := by
        simp [l₂S, run_ofFn_map]
      linarith
    -- Step 4: Sum Step 3 over w₂ : Fin b → Box d S and b : ℕ
    have hsum_S : Summable fun b : ℕ =>
        ((n : ℕ) : ℝ) ^ b / (b.factorial : ℝ) * ∑ w₂ : Fin b → Box d S,
          (((List.ofFn w₂).foldl (fun z b => deposit z (location b)) h0 0 : ℤ) : ℝ) := by
      convert summable_box_site i0 M S (n : ℝ) (by positivity) 0 using 1
      funext b; congr 1; refine Finset.sum_congr rfl fun w₂ _ => ?_
      simp [h0, i0, run_ofFn_map]
    have hsum_ER : Summable fun b : ℕ =>
        ((n : ℕ) : ℝ) ^ b / (b.factorial : ℝ) * ∑ _w₂ : Fin b → Box d S, E_R := by
      have hc := (summable_exp_const (T := Box d S) (n : ℝ)).mul_right E_R
      refine hc.congr fun b => ?_
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
        Fintype.card_fin]
      push_cast; ring
    have hsum_ΦS : Summable fun b : ℕ =>
        ((n : ℕ) : ℝ) ^ b / (b.factorial : ℝ) * ∑ w₂ : Fin b → Box d S,
          Φ ((List.ofFn w₂).map (embedBox (R := R))) := by
      -- Follows from thin_le proof? Wait: we know Φ((List.ofFn w₂).map embedBox) ≤ ...
      -- Actually, Φ is nonnegative and bounded by thin_le? No, thin_le gave tsum ≤ RHS only if summable!
      -- Let's prove Summable of Φ on Box d S directly from hsum_outer!
      refine Summable.of_nonneg_of_le
        (fun b => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hΦ0 _))
        (fun b => ?_) hsum_outer
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      let f_emb : (Fin b → Box d S) → (Fin b → T) := fun w₂ i => embedBox (R := R) (w₂ i)
      have hf_inj : Function.Injective f_emb := fun u v h => by
        funext i; exact (embedBox (R := R)).injective (congrFun h i)
      calc ∑ w₂ : Fin b → Box d S, Φ ((List.ofFn w₂).map (embedBox (R := R)))
          = ∑ w₂ : Fin b → Box d S, Φ (List.ofFn (f_emb w₂)) := by
            refine Finset.sum_congr rfl fun w₂ _ => by rw [List.map_ofFn]; rfl
        _ = ∑ w ∈ Finset.univ.image f_emb, Φ (List.ofFn w) :=
            (Finset.sum_image (f := fun w => Φ (List.ofFn w)) fun _ _ _ _ h => hf_inj h).symm
        _ ≤ ∑ w : Fin b → T, Φ (List.ofFn w) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hΦ0 _
    have hER_val :
        Real.exp (-(Fintype.card (Box d S) : ℝ) * (n : ℝ)) *
          ∑' b : ℕ, ((n : ℕ) : ℝ) ^ b / (b.factorial : ℝ) * ∑ _w₂ : Fin b → Box d S, E_R = E_R := by
      have heq : (fun b : ℕ => ((n : ℕ) : ℝ) ^ b / (b.factorial : ℝ) *
          ∑ _w₂ : Fin b → Box d S, E_R) =
          (fun b : ℕ => (((n : ℕ) : ℝ) ^ b / (b.factorial : ℝ) * (Fintype.card (Box d S) : ℝ) ^ b) *
            E_R) := by
        funext b
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
          Fintype.card_fin]
        push_cast; ring
      rw [heq, tsum_mul_right, ← mul_assoc, exp_tsum_const, one_mul]
    have hstep4 :
        E_R + (Real.exp (-(Fintype.card (Box d S) : ℝ) * (n : ℝ)) *
          ∑' b : ℕ, ((n : ℕ) : ℝ) ^ b / (b.factorial : ℝ) * ∑ w₂ : Fin b → Box d S,
            (((List.ofFn w₂).foldl (fun z b => deposit z (location b)) h0 0 : ℤ) : ℝ)) ≤
        Real.exp (-(Fintype.card (Box d S) : ℝ) * (n : ℝ)) *
          ∑' b : ℕ, ((n : ℕ) : ℝ) ^ b / (b.factorial : ℝ) * ∑ w₂ : Fin b → Box d S,
            Φ ((List.ofFn w₂).map (embedBox (R := R))) := by
      nth_rw 1 [← hER_val]
      rw [← mul_add, ← hsum_ER.tsum_add hsum_S]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      exact (hsum_ER.add hsum_S).tsum_le_tsum (fun b => by
        rw [← mul_add, ← Finset.sum_add_distrib]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w₂ _ => hstep3 b w₂) (by positivity))
        hsum_ΦS
    have hfinal : E_R + (Real.exp (-(Fintype.card (Box d S) : ℝ) * (n : ℝ)) *
        ∑' b : ℕ, ((n : ℕ) : ℝ) ^ b / (b.factorial : ℝ) * ∑ w₂ : Fin b → Box d S,
          (((List.ofFn w₂).foldl (fun z b => deposit z (location b)) h0 0 : ℤ) : ℝ)) ≤
        Real.exp (-(Fintype.card T : ℝ) * ((m + n : ℕ) : ℝ)) *
          ∑' j : ℕ, ((m + n : ℕ) : ℝ) ^ j / (j.factorial : ℝ) * ∑ w : Fin j → T,
            F (List.ofFn w) :=
      le_trans hstep4 (le_trans hstep2 (by
        have h1 : Real.exp (-(Fintype.card T : ℝ) * (n : ℝ)) *
            ∑' b : ℕ, ((n : ℕ) : ℝ) ^ b / (b.factorial : ℝ) * ∑ w₂ : Fin b → T, Φ (List.ofFn w₂) ≤
          Real.exp (-(Fintype.card T : ℝ) * ((m + n : ℕ) : ℝ)) *
            ∑' j : ℕ, ((m + n : ℕ) : ℝ) ^ j / (j.factorial : ℝ) * ∑ w : Fin j → T, F (List.ofFn w) := by
          rw [Nat.cast_add]; exact hstep1
        exact h1))
    convert hfinal using 1
    congr 1; congr 1; funext j; congr 1; refine Finset.sum_congr rfl fun w _ => ?_
    simp [F, h0, i0, run_ofFn_map]
