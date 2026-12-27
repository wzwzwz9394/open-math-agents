-- Credit: @dynamicwebpaige
import OMAReductions.R_arxiv_2610_37351_R1

/-!
# Unconditional Inclusion `conjSpace ≤ edsKernel` (Conjecture 4.14, arXiv:2610.37351)

Proof of `OMA.R_arxiv_2610_37351_R1.H1`: `<1>_* + rho^{-1}(<1>_sh) ≤ <1, I_EDS>` unconditionally
across all weights.

Main ingredients:
1. Algebraic identities for `stuffle` and `shuffle`: commutativity of `stuffle`, unit property of
   the empty word for both `stuffle` and `shuffle`, and closure of `IsShElem` under `shuffle`.
2. Depth (`count 1`) and `IsShElem` analysis of `gammaWord`, `powCoeff`, `lam`, and `rhoWord`:
   * `gammaWord` is a bijection from `StWord` onto words that are empty or start with `1`,
     sending word length to `depth`.
   * `powCoeff n k = 0` for `k < 2 * n`, and every word in its support has `depth = n`.
   * `lam 0 = single [] 1`, `lam 1 = 0`, and every word in `(lam k).support` has `2 * depth ≤ k`.
   * `rho stOne = shOne`, and `rhoWord w = single (gammaWord w) 1 + rhoTail w` where every word in
     `(rhoTail w).support` has `depth < w.length`.
3. Lemma 4.9 of Burmester-Charlton-Kidambi-Lotter-Preiß: `rho` is injective and maps `S^*`
   surjectively onto `{u | IsShElem u}`.
4. Deduction of `conjSpace ≤ edsKernel`:
   * `stuffle stOne a = stuffle a stOne ∈ edsKernel`.
   * For `IsShElem u`, choosing `w` with `rho w = u` and `y` with `rho y = shuffle shOne u` gives
     `stuffle stOne w - y ∈ edsKernel` and `stuffle stOne w ∈ edsKernel`, hence `y ∈ edsKernel`.
     Injectivity of `rho` then yields `Submodule.comap rho <1>_sh ≤ edsKernel`.
-/

namespace OMA.P_arxiv_2610_37351_R1_H1

open OMA.S_arxiv_2610_37351 OMA.R_arxiv_2610_37351_R1

/-! ### Section 1: Support propagation and bilinear product identities -/

private lemma supp_zero {β : Type} {P : β → Prop} :
    ∀ s ∈ (0 : β →₀ ℚ).support, P s := by
  intro s hs
  simp at hs

private lemma supp_single {β : Type} {P : β → Prop} {w : β} {c : ℚ} (hw : P w) :
    ∀ s ∈ (Finsupp.single w c).support, P s := by
  intro s hs
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hs)]
  exact hw

private lemma supp_add {β : Type} {P : β → Prop} {x y : β →₀ ℚ}
    (hx : ∀ s ∈ x.support, P s) (hy : ∀ s ∈ y.support, P s) :
    ∀ s ∈ (x + y).support, P s := by
  classical
  intro s hs
  rcases Finset.mem_union.mp (Finsupp.support_add hs) with h | h
  · exact hx s h
  · exact hy s h

private lemma supp_neg {β : Type} {P : β → Prop} {x : β →₀ ℚ}
    (hx : ∀ s ∈ x.support, P s) :
    ∀ s ∈ (-x).support, P s := by
  intro s hs
  exact hx s (by simpa using hs)

private lemma supp_sub {β : Type} {P : β → Prop} {x y : β →₀ ℚ}
    (hx : ∀ s ∈ x.support, P s) (hy : ∀ s ∈ y.support, P s) :
    ∀ s ∈ (x - y).support, P s := by
  rw [sub_eq_add_neg]
  exact supp_add hx (supp_neg hy)

private lemma supp_smul {β : Type} {P : β → Prop} {x : β →₀ ℚ} {c : ℚ}
    (hx : ∀ s ∈ x.support, P s) :
    ∀ s ∈ (c • x).support, P s := by
  intro s hs
  exact hx s (Finsupp.support_smul hs)

private lemma supp_finset_sum {ι β : Type} {P : β → Prop}
    (S : Finset ι) (f : ι → (β →₀ ℚ))
    (hf : ∀ i ∈ S, ∀ s ∈ (f i).support, P s) :
    ∀ s ∈ (∑ i ∈ S, f i).support, P s := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro s hs
    simp at hs
  | @insert a t ha ih =>
    intro s hs
    rw [Finset.sum_insert ha] at hs
    rcases Finset.mem_union.mp (Finsupp.support_add hs) with h1 | h2
    · exact hf a (Finset.mem_insert_self a t) s h1
    · exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) s h2

private lemma supp_sum {α β : Type} {P : β → Prop} {x : α →₀ ℚ} {g : α → ℚ → (β →₀ ℚ)}
    (hg : ∀ a ∈ x.support, ∀ s ∈ (g a (x a)).support, P s) :
    ∀ s ∈ (x.sum g).support, P s := by
  rw [Finsupp.sum]
  exact supp_finset_sum x.support (fun a => g a (x a)) hg

private lemma supp_consL {α : Type} {P : List α → Prop} {a : α} {x : List α →₀ ℚ}
    (hx : ∀ w ∈ x.support, P (a :: w)) :
    ∀ s ∈ (consL a x).support, P s := by
  unfold consL Finsupp.mapDomain
  exact supp_sum (fun w hw => supp_single (hx w hw))

private lemma supp_bilin {α β γ : Type} {P : γ → Prop} {f : α → β → (γ →₀ ℚ)}
    {x : α →₀ ℚ} {y : β →₀ ℚ}
    (hf : ∀ u ∈ x.support, ∀ v ∈ y.support, ∀ s ∈ (f u v).support, P s) :
    ∀ s ∈ (bilin f x y).support, P s := by
  unfold bilin
  exact supp_sum (fun u hu => supp_sum (fun v hv => supp_smul (hf u hu v hv)))

private lemma bilin_zero_left {α β γ : Type} {f : α → β → (γ →₀ ℚ)} (y : β →₀ ℚ) :
    bilin f 0 y = 0 := by
  unfold bilin
  simp

private lemma bilin_zero_right {α β γ : Type} {f : α → β → (γ →₀ ℚ)} (x : α →₀ ℚ) :
    bilin f x 0 = 0 := by
  unfold bilin
  simp

private lemma bilin_single_left {α β γ : Type} {f : α → β → (γ →₀ ℚ)}
    (u : α) (c : ℚ) (y : β →₀ ℚ) :
    bilin f (Finsupp.single u c) y = y.sum fun v d => (c * d) • f u v := by
  unfold bilin
  rw [Finsupp.sum_single_index]
  simp

private lemma bilin_comm {α γ : Type} {f : α → α → (γ →₀ ℚ)}
    (hf : ∀ u v, f u v = f v u) (x y : α →₀ ℚ) :
    bilin f x y = bilin f y x := by
  unfold bilin
  rw [Finsupp.sum_comm]
  refine Finsupp.sum_congr (fun v _ => Finsupp.sum_congr (fun u _ => ?_))
  rw [mul_comm, hf]

private lemma bilin_single_one_left {α : Type} {f : α → α → (α →₀ ℚ)} {e : α}
    (he : ∀ v, f e v = Finsupp.single v 1) (y : α →₀ ℚ) :
    bilin f (Finsupp.single e 1) y = y := by
  rw [bilin_single_left]
  conv_rhs => rw [← Finsupp.sum_single y]
  refine Finsupp.sum_congr (fun v _ => ?_)
  rw [one_mul, he, Finsupp.smul_single, smul_eq_mul, mul_one]

private lemma stuffleWord_comm : ∀ u v : StWord, stuffleWord u v = stuffleWord v u
  | [], [] => rfl
  | [], b :: v => by simp [stuffleWord]
  | a :: u, [] => by simp [stuffleWord]
  | a :: u, b :: v => by
    simp only [stuffleWord]
    rw [stuffleWord_comm u (b :: v), stuffleWord_comm (a :: u) v, stuffleWord_comm u v,
      add_comm a b, add_comm (consL a (stuffleWord (b :: v) u))]
termination_by u v => u.length + v.length

private lemma stuffle_comm (x y : StWord →₀ ℚ) : stuffle x y = stuffle y x :=
  bilin_comm stuffleWord_comm x y

private lemma stuffle_empty_left (y : StWord →₀ ℚ) :
    stuffle (Finsupp.single [] 1) y = y :=
  bilin_single_one_left (fun v => by simp [stuffleWord]) y

private lemma shuffle_empty_left (y : ShWord →₀ ℚ) :
    shuffle (Finsupp.single [] 1) y = y :=
  bilin_single_one_left (fun v => by simp [shuffleWord]) y

private lemma shuffle_zero_left (y : ShWord →₀ ℚ) : shuffle 0 y = 0 :=
  bilin_zero_left y

private lemma shuffle_zero_right (x : ShWord →₀ ℚ) : shuffle x 0 = 0 :=
  bilin_zero_right x

/-! ### Section 2: `IsShWord`, `depth`, and closure under `shuffle` -/

private abbrev IsShWord (s : ShWord) : Prop :=
  s = [] ∨ s.head? = some (1 : Fin 2)

private def depth (s : ShWord) : ℕ :=
  s.count (1 : Fin 2)

private lemma depth_nil : depth [] = 0 := rfl

private lemma depth_cons (a : Fin 2) (s : ShWord) :
    depth (a :: s) = (if a = (1 : Fin 2) then 1 else 0) + depth s := by
  fin_cases a <;> simp [depth, add_comm]

private lemma depth_append (s t : ShWord) : depth (s ++ t) = depth s + depth t := by
  simp [depth]

private lemma depth_replicate_zero (n : ℕ) : depth (List.replicate n (0 : Fin 2)) = 0 := by
  simp [depth, List.count_replicate]

private lemma shuffleWord_isSh {u v : ShWord} (hu : IsShWord u) (hv : IsShWord v) :
    IsShElem (shuffleWord u v) := by
  cases u with
  | nil =>
    simp only [shuffleWord]
    exact supp_single hv
  | cons a u' =>
    cases v with
    | nil =>
      simp only [shuffleWord]
      exact supp_single hu
    | cons b v' =>
      have ha : a = (1 : Fin 2) := by
        rcases hu with h | h
        · cases h
        · simpa using h
      have hb : b = (1 : Fin 2) := by
        rcases hv with h | h
        · cases h
        · simpa using h
      subst ha
      subst hb
      simp only [shuffleWord]
      exact supp_add
        (supp_consL (fun _ _ => Or.inr rfl))
        (supp_consL (fun _ _ => Or.inr rfl))

private lemma isShElem_shuffle {x y : ShWord →₀ ℚ} (hx : IsShElem x) (hy : IsShElem y) :
    IsShElem (shuffle x y) :=
  supp_bilin (fun u hu v hv => shuffleWord_isSh (hx u hu) (hy v hv))

private lemma shuffleWord_depth : ∀ u v : ShWord,
    ∀ s ∈ (shuffleWord u v).support, depth s = depth u + depth v
  | [], v => by
    simp only [shuffleWord, depth_nil, zero_add]
    exact supp_single rfl
  | a :: u, [] => by
    simp only [shuffleWord, depth_nil, add_zero]
    exact supp_single rfl
  | a :: u, b :: v => by
    simp only [shuffleWord]
    refine supp_add ?_ ?_
    · refine supp_consL (fun t ht => ?_)
      have ih := shuffleWord_depth u (b :: v) t ht
      rw [depth_cons, depth_cons, ih, add_assoc]
    · refine supp_consL (fun t ht => ?_)
      have ih := shuffleWord_depth (a :: u) v t ht
      rw [depth_cons, ih, depth_cons b v]
      omega
termination_by u v => u.length + v.length

private lemma shuffle_depth {P : ℕ → Prop} {x y : ShWord →₀ ℚ}
    (h : ∀ u ∈ x.support, ∀ v ∈ y.support, P (depth u + depth v)) :
    ∀ s ∈ (shuffle x y).support, P (depth s) :=
  supp_bilin (fun u hu v hv s hs => by rw [shuffleWord_depth u v s hs]; exact h u hu v hv)

/-! ### Section 3: Bijection properties of `gammaWord` -/

private lemma gammaWord_cons (i : ℕ+) (w : StWord) :
    gammaWord (i :: w) =
      (1 : Fin 2) :: (List.replicate ((i : ℕ) - 1) (0 : Fin 2) ++ gammaWord w) := rfl

private lemma gammaWord_isSh (w : StWord) : IsShWord (gammaWord w) := by
  cases w with
  | nil => exact Or.inl rfl
  | cons i w' => rw [gammaWord_cons]; exact Or.inr rfl

private lemma gammaWord_depth (w : StWord) : depth (gammaWord w) = w.length := by
  induction w with
  | nil => rfl
  | cons i w' ih =>
    rw [gammaWord_cons, depth_cons, depth_append, depth_replicate_zero, ih]
    simp only [↓reduceIte, zero_add, List.length_cons]
    omega

private lemma replicate_zero_append_inj {m n : ℕ} {s t : ShWord}
    (hs : IsShWord s) (ht : IsShWord t)
    (h : List.replicate m (0 : Fin 2) ++ s = List.replicate n (0 : Fin 2) ++ t) :
    m = n ∧ s = t := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => simpa using h
    | succ n' =>
      exfalso
      simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append] at h
      rcases hs with rfl | hs
      · cases h
      · rw [h] at hs
        simp at hs
  | succ m' ih =>
    cases n with
    | zero =>
      exfalso
      simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append] at h
      rcases ht with rfl | ht
      · cases h
      · rw [← h] at ht
        simp at ht
    | succ n' =>
      simp only [List.replicate_succ, List.cons_append] at h
      obtain ⟨hm, hst⟩ := ih (List.cons.inj h).2
      exact ⟨congrArg Nat.succ hm, hst⟩

private lemma gammaWord_injective : Function.Injective gammaWord := by
  intro w₁
  induction w₁ with
  | nil =>
    intro w₂ h
    cases w₂ with
    | nil => rfl
    | cons j v =>
      rw [gammaWord_cons] at h
      cases h
  | cons i u ih =>
    intro w₂ h
    cases w₂ with
    | nil =>
      rw [gammaWord_cons] at h
      cases h
    | cons j v =>
      rw [gammaWord_cons, gammaWord_cons] at h
      have htail : List.replicate ((i : ℕ) - 1) (0 : Fin 2) ++ gammaWord u =
          List.replicate ((j : ℕ) - 1) (0 : Fin 2) ++ gammaWord v := (List.cons.inj h).2
      obtain ⟨hij, huv⟩ := replicate_zero_append_inj (gammaWord_isSh u) (gammaWord_isSh v) htail
      have hi : i = j := by
        apply Subtype.ext
        have hi1 : 1 ≤ i.1 := i.2
        have hj1 : 1 ≤ j.1 := j.2
        change i.1 - 1 = j.1 - 1 at hij
        omega
      exact congrArg₂ List.cons hi (ih huv)

private lemma split_leading_zeros (t : ShWord) :
    ∃ (k : ℕ) (r : ShWord),
      t = List.replicate k (0 : Fin 2) ++ r ∧ IsShWord r ∧ r.length ≤ t.length := by
  induction t with
  | nil => exact ⟨0, [], rfl, Or.inl rfl, le_rfl⟩
  | cons b t' ih =>
    fin_cases b
    · obtain ⟨k, r, htr, hr, hlen⟩ := ih
      refine ⟨k + 1, r, ?_, hr, ?_⟩
      · simp [List.replicate_succ, htr]
      · simp
        omega
    · exact ⟨0, (1 : Fin 2) :: t', rfl, Or.inr rfl, le_rfl⟩

private lemma gammaWord_surjective_aux :
    ∀ n : ℕ, ∀ s : ShWord, s.length ≤ n → IsShWord s → ∃ w : StWord, gammaWord w = s := by
  intro n
  induction n with
  | zero =>
    intro s hs _
    cases s with
    | nil => exact ⟨[], rfl⟩
    | cons _ _ => simp at hs
  | succ n ih =>
    intro s hlen hs
    cases s with
    | nil => exact ⟨[], rfl⟩
    | cons a t =>
      have ha : a = (1 : Fin 2) := by
        rcases hs with h | h
        · cases h
        · simpa using h
      subst ha
      obtain ⟨k, r, htr, hr, hrlen⟩ := split_leading_zeros t
      have hrn : r.length ≤ n := by
        simp at hlen
        omega
      obtain ⟨u, hu⟩ := ih r hrn hr
      let i : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
      refine ⟨i :: u, ?_⟩
      rw [gammaWord_cons, hu]
      have hi : (i : ℕ) - 1 = k := Nat.add_sub_cancel k 1
      rw [hi, ← htr]

private lemma gammaWord_surjective (s : ShWord) (hs : IsShWord s) :
    ∃ w : StWord, gammaWord w = s :=
  gammaWord_surjective_aux s.length s le_rfl hs

private noncomputable def invGamma (s : ShWord) : StWord :=
  if h : IsShWord s then Classical.choose (gammaWord_surjective s h) else []

private lemma gammaWord_invGamma {s : ShWord} (hs : IsShWord s) :
    gammaWord (invGamma s) = s := by
  simp only [invGamma, dif_pos hs]
  exact Classical.choose_spec (gammaWord_surjective s hs)

private lemma invGamma_length {s : ShWord} (hs : IsShWord s) :
    (invGamma s).length = depth s := by
  rw [← gammaWord_depth, gammaWord_invGamma hs]

/-! ### Section 4: Depth and triangularity of `powCoeff`, `lam`, and `rhoWord` -/

private lemma oneZeros_isSh (m : ℕ) : IsShWord (oneZeros m) := Or.inr rfl

private lemma oneZeros_depth (m : ℕ) : depth (oneZeros m) = 1 := by
  simp [oneZeros, depth_cons, depth_replicate_zero]

private lemma powCoeff_eq_zero_of_lt : ∀ n k : ℕ, k < 2 * n → powCoeff n k = 0
  | 0, k, h => by omega
  | n + 1, k, h => by
    simp only [powCoeff]
    refine Finset.sum_eq_zero (fun m hm => ?_)
    have hm2 : 2 ≤ m := (Finset.mem_Ico.mp hm).1
    have hmk : m < k + 1 := (Finset.mem_Ico.mp hm).2
    rw [powCoeff_eq_zero_of_lt n (k - m) (by omega), shuffle_zero_right, smul_zero]

private lemma powCoeff_isSh : ∀ n k : ℕ, IsShElem (powCoeff n k)
  | 0, k => by
    simp only [powCoeff]
    split_ifs
    · exact supp_single (Or.inl rfl)
    · exact supp_zero
  | n + 1, k => by
    simp only [powCoeff]
    refine supp_finset_sum _ _ (fun m _ => supp_smul ?_)
    exact isShElem_shuffle (supp_single (oneZeros_isSh m)) (powCoeff_isSh n (k - m))

private lemma powCoeff_depth : ∀ n k : ℕ, ∀ s ∈ (powCoeff n k).support, depth s = n
  | 0, k => by
    simp only [powCoeff]
    split_ifs
    · exact supp_single rfl
    · exact supp_zero
  | n + 1, k => by
    simp only [powCoeff]
    refine supp_finset_sum _ _ (fun m _ => supp_smul ?_)
    refine shuffle_depth (P := fun d => d = n + 1) (fun u hu v hv => ?_)
    have hu' : u = oneZeros m := Finset.mem_singleton.mp (Finsupp.support_single_subset hu)
    rw [hu', oneZeros_depth, powCoeff_depth n (k - m) v hv]
    omega

private lemma lam_zero : lam 0 = Finsupp.single [] 1 := by
  simp [lam, powCoeff]

private lemma lam_one : lam 1 = 0 := by
  simp [lam, Finset.sum_range_succ, powCoeff]

private lemma lam_isSh (k : ℕ) : IsShElem (lam k) := by
  unfold lam
  exact supp_finset_sum _ _ (fun n _ => supp_smul (powCoeff_isSh n k))

private lemma lam_depth_bound (k : ℕ) : ∀ s ∈ (lam k).support, 2 * depth s ≤ k := by
  unfold lam
  refine supp_finset_sum _ _ (fun n _ => supp_smul ?_)
  by_cases h : k < 2 * n
  · rw [powCoeff_eq_zero_of_lt n k h]
    exact supp_zero
  · intro s hs
    rw [powCoeff_depth n k s hs]
    omega

private lemma rhoWord_isSh (w : StWord) : IsShElem (rhoWord w) := by
  unfold rhoWord
  refine supp_finset_sum _ _ (fun k _ => ?_)
  split_ifs
  · exact isShElem_shuffle (lam_isSh k) (supp_single (gammaWord_isSh _))
  · exact supp_zero

private lemma rho_isSh (x : StWord →₀ ℚ) : IsShElem (rho x) := by
  change IsShElem (Finsupp.linearCombination ℚ rhoWord x)
  rw [Finsupp.linearCombination_apply]
  exact supp_sum (fun w _ => supp_smul (rhoWord_isSh w))

private lemma rhoWord_stOne : rhoWord [(1 : ℕ+)] = shOne := by
  unfold rhoWord
  simp [Finset.sum_range_succ, lam_zero, lam_one, shuffle_empty_left, shuffle_zero_left,
    gammaWord, shOne]

private lemma rho_stOne : rho stOne = shOne := by
  simp [rho, stOne, rhoWord_stOne]

private noncomputable def rhoTail (w : StWord) : ShWord →₀ ℚ :=
  ∑ k ∈ Finset.range w.length,
    if w.drop (w.length - (k + 1)) = List.replicate (k + 1) (1 : ℕ+) then
      shuffle (lam (k + 1)) (Finsupp.single (gammaWord (w.take (w.length - (k + 1)))) 1)
    else 0

private lemma rhoWord_eq_single_add_tail (w : StWord) :
    rhoWord w = Finsupp.single (gammaWord w) 1 + rhoTail w := by
  unfold rhoWord rhoTail
  rw [Finset.sum_range_succ', add_comm]
  congr 1
  simp [lam_zero, shuffle_empty_left]

private lemma rhoTail_depth_lt (w : StWord) :
    ∀ s ∈ (rhoTail w).support, depth s < w.length := by
  unfold rhoTail
  refine supp_finset_sum _ _ (fun k hk => ?_)
  have hkw : k < w.length := Finset.mem_range.mp hk
  split_ifs
  · cases k with
    | zero =>
      rw [lam_one, shuffle_zero_left]
      exact supp_zero
    | succ k' =>
      refine shuffle_depth (P := fun d => d < w.length) (fun u hu v hv => ?_)
      have hv' : v = gammaWord (w.take (w.length - (k' + 2))) :=
        Finset.mem_singleton.mp (Finsupp.support_single_subset hv)
      have hu_bound : 2 * depth u ≤ k' + 2 := lam_depth_bound (k' + 2) u hu
      rw [hv', gammaWord_depth, List.length_take]
      omega
  · exact supp_zero

private lemma rhoWord_apply_self (w : StWord) : (rhoWord w) (gammaWord w) = 1 := by
  rw [rhoWord_eq_single_add_tail, Finsupp.add_apply, Finsupp.single_eq_same]
  have h0 : (rhoTail w) (gammaWord w) = 0 := by
    by_contra hne
    have hlt := rhoTail_depth_lt w (gammaWord w) (Finsupp.mem_support_iff.mpr hne)
    rw [gammaWord_depth] at hlt
    exact lt_irrefl _ hlt
  rw [h0, add_zero]

private lemma rhoWord_apply_of_le_ne {w w' : StWord} (hlen : w'.length ≤ w.length)
    (hne : w' ≠ w) : (rhoWord w') (gammaWord w) = 0 := by
  rw [rhoWord_eq_single_add_tail, Finsupp.add_apply]
  have hgn : gammaWord w' ≠ gammaWord w := fun h => hne (gammaWord_injective h)
  have h1 : (Finsupp.single (gammaWord w') (1 : ℚ)) (gammaWord w) = 0 := by
    simp [hgn]
  have h2 : (rhoTail w') (gammaWord w) = 0 := by
    by_contra hnz
    have hlt := rhoTail_depth_lt w' (gammaWord w) (Finsupp.mem_support_iff.mpr hnz)
    rw [gammaWord_depth] at hlt
    omega
  rw [h1, h2, add_zero]

/-! ### Section 5: Lemma 4.9 (`rho` is a linear isomorphism onto `IsShElem`) -/

private lemma rho_apply (x : StWord →₀ ℚ) (s : ShWord) :
    (rho x) s = ∑ w ∈ x.support, x w * (rhoWord w) s := by
  change (Finsupp.linearCombination ℚ rhoWord x) s = _
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  simp [Finsupp.smul_apply]

private lemma rho_injective : Function.Injective rho := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hx0
  have hne : x.support.Nonempty := Finsupp.support_nonempty_iff.mpr hx0
  obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image x.support List.length hne
  have hval : (rho x) (gammaWord w) = x w := by
    rw [rho_apply, Finset.sum_eq_single w]
    · rw [rhoWord_apply_self, mul_one]
    · intro w' hw' hne'
      rw [rhoWord_apply_of_le_ne (hmax w' hw') hne', mul_zero]
    · intro hnw
      exact (hnw hw).elim
  have hxw : x w = 0 := by
    rw [← hval, hx]
    rfl
  exact (Finsupp.mem_support_iff.mp hw) hxw

private lemma exists_sub_depth_lt (D : ℕ) (u : ShWord →₀ ℚ) (hu : IsShElem u)
    (hle : ∀ s ∈ u.support, depth s ≤ D) :
    ∃ x₀ : StWord →₀ ℚ, ∀ t ∈ (u - rho x₀).support, depth t < D := by
  let S : Finset ShWord := u.support.filter (fun s => depth s = D)
  let x₀ : StWord →₀ ℚ := ∑ s ∈ S, Finsupp.single (invGamma s) (u s)
  refine ⟨x₀, ?_⟩
  have hrho : rho x₀ = ∑ s ∈ S, u s • rhoWord (invGamma s) := by
    simp [x₀, map_sum, rho]
  intro t ht
  by_contra hnotlt
  have hD : D ≤ depth t := Nat.le_of_not_lt hnotlt
  have hzero : (u - rho x₀) t = 0 := by
    simp only [Finsupp.sub_apply, hrho, Finsupp.finsetSum_apply]
    have htail_zero : ∀ s ∈ S, (rhoTail (invGamma s)) t = 0 := by
      intro s hs
      have hss : IsShWord s := hu s (Finset.mem_filter.mp hs).1
      have hslen : (invGamma s).length = D := by
        rw [invGamma_length hss]
        exact (Finset.mem_filter.mp hs).2
      by_contra hnz
      have hlt := rhoTail_depth_lt (invGamma s) t (Finsupp.mem_support_iff.mpr hnz)
      omega
    have hsum_eq : ∑ s ∈ S, (u s • rhoWord (invGamma s)) t =
        ∑ s ∈ S, (Finsupp.single s (u s)) t := by
      refine Finset.sum_congr rfl (fun s hs => ?_)
      have hss : IsShWord s := hu s (Finset.mem_filter.mp hs).1
      rw [Finsupp.smul_apply, rhoWord_eq_single_add_tail, Finsupp.add_apply,
        gammaWord_invGamma hss, htail_zero s hs, add_zero, Finsupp.single_apply,
        Finsupp.single_apply]
      split_ifs <;> simp
    rw [hsum_eq]
    by_cases htS : t ∈ S
    · rw [Finset.sum_eq_single t]
      · simp
      · intro s _ hst
        simp [hst]
      · intro hnt
        exact (hnt htS).elim
    · have hut : u t = 0 := by
        by_contra hnz
        have htu : t ∈ u.support := Finsupp.mem_support_iff.mpr hnz
        have hteq : depth t = D := le_antisymm (hle t htu) hD
        exact htS (Finset.mem_filter.mpr ⟨htu, hteq⟩)
      have hsum0 : ∑ s ∈ S, (Finsupp.single s (u s)) t = 0 := by
        refine Finset.sum_eq_zero (fun s hs => ?_)
        have hst : s ≠ t := fun h => htS (h ▸ hs)
        simp [hst]
      rw [hut, hsum0, sub_self]
  exact (Finsupp.mem_support_iff.mp ht) hzero

private lemma rho_surj_le (D : ℕ) :
    ∀ u : ShWord →₀ ℚ, IsShElem u → (∀ s ∈ u.support, depth s ≤ D) →
      ∃ x : StWord →₀ ℚ, rho x = u := by
  induction D with
  | zero =>
    intro u hu hle
    obtain ⟨x₀, hx₀⟩ := exists_sub_depth_lt 0 u hu hle
    refine ⟨x₀, ?_⟩
    have hsub : u - rho x₀ = 0 := by
      rw [← Finsupp.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
      intro t ht
      exact Nat.not_lt_zero _ (hx₀ t ht)
    exact (sub_eq_zero.mp hsub).symm
  | succ D ih =>
    intro u hu hle
    obtain ⟨x₀, hx₀⟩ := exists_sub_depth_lt (D + 1) u hu hle
    have hu' : IsShElem (u - rho x₀) := supp_sub hu (rho_isSh x₀)
    have hle' : ∀ t ∈ (u - rho x₀).support, depth t ≤ D :=
      fun t ht => Nat.lt_succ_iff.mp (hx₀ t ht)
    obtain ⟨x₁, hx₁⟩ := ih (u - rho x₀) hu' hle'
    refine ⟨x₀ + x₁, ?_⟩
    rw [map_add, hx₁, add_sub_cancel]

private lemma rho_surj (u : ShWord →₀ ℚ) (hu : IsShElem u) :
    ∃ x : StWord →₀ ℚ, rho x = u :=
  rho_surj_le (u.support.sup depth) u hu (fun _ hs => Finset.le_sup hs)

/-! ### Section 6: Proof of `conjSpace ≤ edsKernel` -/

private lemma stuffle_stOne_mem_edsKernel (a : StWord →₀ ℚ) :
    stuffle stOne a ∈ edsKernel := by
  refine Submodule.subset_span ?_
  exact ⟨a, stOne, Or.inl rfl, stuffle_comm stOne a⟩

private lemma shOne_isSh : IsShElem shOne :=
  supp_single (Or.inr rfl)

lemma h1_proof : OMA.R_arxiv_2610_37351_R1.H1 := by
  unfold OMA.R_arxiv_2610_37351_R1.H1 conjSpace
  refine sup_le ?_ ?_
  · rw [Submodule.span_le]
    rintro x ⟨a, rfl⟩
    exact stuffle_stOne_mem_edsKernel a
  · have hspan :
        Submodule.span ℚ {z | ∃ u : ShWord →₀ ℚ, IsShElem u ∧ z = shuffle shOne u} ≤
          Submodule.map rho edsKernel := by
      rw [Submodule.span_le]
      rintro z ⟨u, hu, rfl⟩
      obtain ⟨w, hw⟩ := rho_surj u hu
      obtain ⟨y, hy⟩ := rho_surj (shuffle shOne u) (isShElem_shuffle shOne_isSh hu)
      have hy_rel : rho y = shuffle (rho stOne) (rho w) := by
        rw [hy, rho_stOne, hw]
      have hgen : stuffle stOne w - y ∈ edsKernel := by
        refine Submodule.subset_span ?_
        refine ⟨Finsupp.single [] 1, stuffle stOne w - y, ?_, ?_⟩
        · exact Or.inr ⟨stOne, w, y, hy_rel, rfl⟩
        · exact (stuffle_empty_left _).symm
      have hy_mem : y ∈ edsKernel := by
        have hsub := edsKernel.sub_mem (stuffle_stOne_mem_edsKernel w) hgen
        simpa [sub_sub_cancel] using hsub
      exact ⟨y, hy_mem, hy⟩
    intro x hx
    have hmap : rho x ∈ Submodule.map rho edsKernel := hspan hx
    rcases hmap with ⟨y, hy, hyx⟩
    rw [← rho_injective hyx]
    exact hy

end OMA.P_arxiv_2610_37351_R1_H1

theorem OMA.solution : OMA.R_arxiv_2610_37351_R1.H1 :=
  OMA.P_arxiv_2610_37351_R1_H1.h1_proof
