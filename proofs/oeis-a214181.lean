import OMAStatements.S_oeis_a214181

namespace OMA.S_oeis_a214181

open PowerSeries Finset


instance {R C K : ℕ} : DecidablePred (@RowMajorNew R C K) := fun x => by
  unfold RowMajorNew; infer_instance


instance {R K : ℕ} : DecidablePred (@Proper R K) := fun x => by
  unfold Proper; infer_instance


/-! ## Rows -/

/-- Cyclically adjacent entries of a row differ. -/
def hrow (r : Fin 3 → Fin 7) : Prop := ∀ j j' : Fin 3, j'.val = (j.val + 1) % 3 → r j ≠ r j'

/-- The row s may lie directly below the row r: vertically adjacent entries differ. -/
def ok (r s : Fin 3 → Fin 7) : Prop := ∀ j, r j ≠ s j

instance : DecidablePred hrow := fun r => by unfold hrow; infer_instance

instance : DecidableRel ok := fun r s => by unfold ok; infer_instance

/-- Rows valid and consecutive rows compatible. -/
def Valid {n : ℕ} (g : Fin n → Fin 3 → Fin 7) : Prop :=
  (∀ i, hrow (g i)) ∧ ∀ i i' : Fin n, i'.val = i.val + 1 → ok (g i) (g i')

instance {n : ℕ} : DecidablePred (@Valid n) := fun g => by unfold Valid; infer_instance

lemma cond_iff {n : ℕ} (x : Fin n → Fin 3 → Fin 7) : Proper x ↔ Valid x := by
  unfold Proper Valid hrow ok
  exact Iff.rfl

/-! ## Values introduced in row major order, after the values below c -/

/-- The values below c count as introduced before the array; every other value below an entry
occurs at an earlier position in row major order. -/
def RGSfrom {R C K : ℕ} (c : ℕ) (x : Fin R → Fin C → Fin K) : Prop :=
  ∀ i j, ∀ u : Fin K, u < x i j → u.val < c ∨ ∃ i' j', (i' < i ∨ (i' = i ∧ j' < j)) ∧ x i' j' = u

instance {R C K : ℕ} (c : ℕ) : DecidablePred (@RGSfrom R C K c) := fun x => by
  unfold RGSfrom; infer_instance

/-- The same for one row. -/
def rowRgs {C K : ℕ} (c : ℕ) (r : Fin C → Fin K) : Prop :=
  ∀ j, ∀ u : Fin K, u < r j → u.val < c ∨ ∃ j', j' < j ∧ r j' = u

instance {C K : ℕ} (c : ℕ) : DecidablePred (@rowRgs C K c) := fun r => by
  unfold rowRgs; infer_instance

/-- The number of values introduced after the row r, when c were introduced before it. -/
def newc {C K : ℕ} (c : ℕ) (r : Fin C → Fin K) : ℕ := max c (univ.sup fun j => (r j).val + 1)

lemma lt_newc {C K : ℕ} (c : ℕ) (r : Fin C → Fin K) (u : ℕ) :
    u < newc c r ↔ u < c ∨ ∃ j, u ≤ (r j).val := by
  unfold newc
  rw [lt_max_iff, Finset.lt_sup_iff]
  simp

lemma newc_le {C K : ℕ} (c : ℕ) (hc : c ≤ K) (r : Fin C → Fin K) : newc c r ≤ K :=
  max_le hc (Finset.sup_le fun j _ => (r j).isLt)

lemma rmn_iff {R C K : ℕ} (x : Fin R → Fin C → Fin K) : RowMajorNew x ↔ RGSfrom 0 x := by
  unfold RowMajorNew RGSfrom
  simp only [Nat.not_lt_zero, false_or]

lemma RGSfrom_cons {n C K : ℕ} (c : ℕ) (r : Fin C → Fin K) (h : Fin n → Fin C → Fin K) :
    RGSfrom c (Fin.cons r h : Fin (n + 1) → Fin C → Fin K) ↔
      rowRgs c r ∧ RGSfrom (newc c r) h := by
  constructor
  · intro H
    refine ⟨fun j u hu => ?_, fun i j u hu => ?_⟩
    · rcases H 0 j u (by simpa using hu) with h1 | ⟨i', j', hb, he⟩
      · exact Or.inl h1
      · right
        rcases hb with hb | ⟨rfl, hj⟩
        · exact absurd hb (Fin.not_lt_zero _)
        · exact ⟨j', hj, by simpa using he⟩
    · rcases H i.succ j u (by simpa using hu) with h1 | ⟨i', j', hb, he⟩
      · left
        rw [lt_newc]
        exact Or.inl h1
      · induction i' using Fin.cases with
        | zero =>
          left
          rw [lt_newc]
          right
          refine ⟨j', ?_⟩
          simp only [Fin.cons_zero] at he
          rw [he]
        | succ i'' =>
          right
          refine ⟨i'', j', ?_, by simpa using he⟩
          rcases hb with hb | ⟨hb, hj⟩
          · exact Or.inl (Fin.succ_lt_succ_iff.mp hb)
          · exact Or.inr ⟨Fin.succ_injective _ hb, hj⟩
  · rintro ⟨H0, H⟩ i j u hu
    induction i using Fin.cases with
    | zero =>
      rcases H0 j u (by simpa using hu) with h1 | ⟨j', hj, he⟩
      · exact Or.inl h1
      · exact Or.inr ⟨0, j', Or.inr ⟨rfl, hj⟩, by simpa using he⟩
    | succ i =>
      rcases H i j u (by simpa using hu) with h1 | ⟨i', j', hb, he⟩
      · rw [lt_newc] at h1
        rcases h1 with h1 | ⟨j', hj'⟩
        · exact Or.inl h1
        · rcases Nat.lt_or_eq_of_le hj' with hlt | heq
          · rcases H0 j' u hlt with h2 | ⟨j'', _, he⟩
            · exact Or.inl h2
            · exact Or.inr ⟨0, j'', Or.inl (Fin.succ_pos _), by simpa using he⟩
          · exact Or.inr ⟨0, j', Or.inl (Fin.succ_pos _), by simpa using (Fin.ext heq).symm⟩
      · right
        refine ⟨i'.succ, j', ?_, by simpa using he⟩
        rcases hb with hb | ⟨rfl, hj⟩
        · exact Or.inl (Fin.succ_lt_succ_iff.mpr hb)
        · exact Or.inr ⟨rfl, hj⟩

lemma hrow_perm (σ : Equiv.Perm (Fin 7)) (r : Fin 3 → Fin 7) : hrow (fun j => σ (r j)) ↔ hrow r := by
  unfold hrow
  simp only [ne_eq, EmbeddingLike.apply_eq_iff_eq]

lemma ok_perm (σ : Equiv.Perm (Fin 7)) (r s : Fin 3 → Fin 7) :
    ok (fun j => σ (r j)) (fun j => σ (s j)) ↔ ok r s := by
  unfold ok
  simp only [ne_eq, EmbeddingLike.apply_eq_iff_eq]

def FixFrom (c : ℕ) (σ : Equiv.Perm (Fin 7)) : Prop := ∀ v : Fin 7, c ≤ v.val → σ v = v

lemma fixFrom_lt (c : ℕ) (σ : Equiv.Perm (Fin 7)) (h : FixFrom c σ) (v : Fin 7)
    (hv : v.val < c) : (σ v).val < c := by
  by_contra hc
  push Not at hc
  have h1 : σ (σ v) = σ v := h (σ v) hc
  have h2 : σ v = v := σ.injective h1
  rw [h2] at hc
  omega

lemma fixFrom_symm (c : ℕ) (σ : Equiv.Perm (Fin 7)) (h : FixFrom c σ) : FixFrom c σ.symm := by
  intro v hv
  rw [Equiv.symm_apply_eq]
  exact (h v hv).symm

lemma RGSfrom_perm {R : ℕ} (c : ℕ) (σ : Equiv.Perm (Fin 7)) (h : FixFrom c σ)
    (g : Fin R → Fin 3 → Fin 7) (H : RGSfrom c g) : RGSfrom c (fun i j => σ (g i j)) := by
  intro i j u hu
  by_cases huc : u.val < c
  · exact Or.inl huc
  · push Not at huc
    have hv : c ≤ (g i j).val := by
      by_contra hv
      push Not at hv
      have h1 := fixFrom_lt c σ h (g i j) hv
      have h2 : u.val < (σ (g i j)).val := hu
      omega
    have hσv : σ (g i j) = g i j := h _ hv
    have hu' : u < g i j := by
      have h2 : u.val < (σ (g i j)).val := hu
      rw [hσv] at h2
      exact h2
    rcases H i j u hu' with h1 | ⟨i', j', hb, he⟩
    · omega
    · right
      refine ⟨i', j', hb, ?_⟩
      show σ (g i' j') = u
      rw [he]
      exact h u huc

lemma RGSfrom_perm_iff {R : ℕ} (c : ℕ) (σ : Equiv.Perm (Fin 7)) (h : FixFrom c σ)
    (g : Fin R → Fin 3 → Fin 7) : RGSfrom c (fun i j => σ (g i j)) ↔ RGSfrom c g := by
  constructor
  · intro H
    have := RGSfrom_perm c σ.symm (fixFrom_symm c σ h) _ H
    simpa using this
  · exact RGSfrom_perm c σ h g


abbrev R := Fin 3 → Fin 7

-- f restricts the first row, and all labels below c are already available.
def count (n c : ℕ) (f : R → Prop) [DecidablePred f] :=
  ∑ x : Fin n → R, if Valid x ∧ RGSfrom c x ∧ (∀ i : Fin n, i.val=0 → f (x i)) then 1 else 0

lemma peel (n c : ℕ) (f : R → Prop) [DecidablePred f] :
    count (n+1) c f = ∑ r : R, if f r ∧ hrow r ∧ rowRgs c r then
      count n (newc c r) (ok r) else 0 := by
  unfold count
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => R)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl (fun r _ => ?_)
  have e (x : Fin n → R) : Valid (Fin.cons r x : Fin (n+1) → R) ↔
      hrow r ∧ Valid x ∧ (∀ i : Fin n, i.val=0 → ok r (x i)) := by
    simp [Valid, Fin.forall_fin_succ (n := n)]
    tauto
  rw [ite_sum_zero]
  refine sum_congr rfl (fun x _ => ?_)
  change (if Valid (Fin.cons r x : Fin (n+1) → R) ∧ RGSfrom c (Fin.cons r x : Fin (n+1) → R) ∧
    (∀ i : Fin (n+1), i.val=0 → f ((Fin.cons r x : Fin (n+1) → R) i)) then 1 else 0) = _
  simp only [e,RGSfrom_cons,Fin.forall_fin_succ (n := n),Fin.cons_zero,Fin.cons_succ,
    Fin.val_zero,Fin.val_succ,Nat.succ_ne_zero,IsEmpty.forall_iff,forall_const,
    ← ite_and]
  split_ifs <;> first | rfl | tauto

def basic : R := ![0,1,2]

def b (n c : ℕ) := count n c (ok basic)

-- Any proper row can be renamed to 0,1,2 while fixing all unused labels.
lemma normRow (n c : ℕ) (r : R) (h : hrow r) (hc : ∀ i, (r i).val < c) :
    count n c (ok r) = b n c := by
  have inj : ∀ s : R, hrow s → Function.Injective s := by
    unfold Function.Injective
    decide +kernel
  have hc3 : 3 ≤ c := by
    let u : Fin 3 → Fin c := fun i => ⟨(r i).val,hc i⟩
    simpa using Fintype.card_le_of_injective u (fun i j hij => inj r h (Fin.ext (congrArg (@Fin.val c) hij)))
  let v := {x : Fin 7 // x.val < c}
  let u : Fin 3 → v := fun i => ⟨basic i,lt_of_lt_of_le ((by decide : ∀ i, (basic i).val < 3) i) hc3⟩
  let w : Fin 3 → v := fun i => ⟨r i,hc i⟩
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair u w
    (fun i j hij => inj basic (by decide) (congrArg Subtype.val hij))
    (fun i j hij => inj r h (congrArg Subtype.val hij))
  let σ : Equiv.Perm (Fin 7) := p.extendDomain (Equiv.refl v)
  have fix : FixFrom c σ := fun i hi =>
    p.extendDomain_apply_not_subtype (Equiv.refl v) (not_lt_of_ge hi)
  have eq : r = fun j => σ (basic j) := by
    funext j
    exact (p.extendDomain_apply_image (Equiv.refl v) (u j) |>.trans (congrArg Subtype.val (hp j))).symm
  let E : Equiv.Perm (Fin n → R) := Equiv.arrowCongr (Equiv.refl _) (Equiv.arrowCongr (Equiv.refl _) σ)
  rw [eq,b,count,count,← Equiv.sum_comp E]
  refine sum_congr rfl (fun x _ => ?_)
  have hx : E x = fun i j => σ (x i j) := rfl
  simp only [hx,Valid,hrow_perm,ok_perm,RGSfrom_perm_iff c σ fix]
  split_ifs with h
  · exact (if_pos h).symm
  · exact (if_neg h).symm

lemma start (n : ℕ) : a (n+1) = b n 3 := by
  have e : a (n+1) = count (n+1) 0 (fun _ => True) := by
    rw [a,card_filter]
    simp only [count,cond_iff,rmn_iff,implies_true,and_true]
  have z : ∀ r : R, hrow r ∧ rowRgs 0 r ↔ r = basic := by decide +kernel
  rw [e,peel]
  simp only [true_and,z,sum_ite_eq',mem_univ,if_true]
  rw [show newc 0 basic=3 by decide]
  rfl

def T (f : ℕ → ℕ) (c : ℕ) :=
  ∑ r : R, if ok basic r ∧ hrow r ∧ rowRgs c r then f (newc c r) else 0

lemma advance (n c : ℕ) : b (n+1) c = T (b n) c := by
  rw [b,peel,T]
  refine sum_congr rfl (fun r _ => ?_)
  split_ifs with h
  · exact normRow _ _ _ h.2.1 fun j => (lt_newc _ _ _).2 (Or.inr ⟨j,le_rfl⟩)
  · rfl

-- The five entries in each row count extensions starting with 3 through 7 labels.
def tab (i c : ℕ) := ((#[#[1, 1, 1, 1, 1],#[18, 42, 83, 134, 134],#[1046, 3545, 9490, 17956, 17956],#[108893, 417845, 1219436, 2406104, 2406104],#[13701111, 54265491, 161733256, 322417936, 322417936]][i]?.getD #[])[c-3]?).getD 0

set_option maxHeartbeats 4000000 in
lemma checks : ∀ i : Fin 4, ∀ j : Fin 5, T (tab i.val) (j.val+3) = tab (i.val+1) (j.val+3) := by
  decide +kernel

lemma small (i : ℕ) (hi : i ≤ 4) (c : ℕ) (lo : 3 ≤ c) (up : c ≤ 7) : b i c = tab i c := by
  induction i generalizing c with
  | zero =>
    have z : tab 0 c = 1 := by interval_cases c <;> decide
    simp [b,count,Valid,RGSfrom,z]
  | succ i ih =>
    have e := checks ⟨i,hi⟩ ⟨c-3,by omega⟩
    simp only [Nat.sub_add_cancel lo] at e
    rw [advance,← e,T,T]
    refine sum_congr rfl (fun r _ => ?_)
    rw [ih (by omega) (newc c r) (lo.trans (le_max_left _ _)) (newc_le c up r)]

lemma recur (n c : ℕ) (lo : 3 ≤ c) (up : c ≤ 7) :
    b (n+4) c + 6468*b (n+2) c + 94336*b n c = 179*b (n+3) c + 59396*b (n+1) c := by
  induction n generalizing c with
  | zero =>
    rw [small 4 (by decide) c lo up,small 2 (by decide) c lo up,small 0 (by decide) c lo up,
      small 3 (by decide) c lo up,small 1 (by decide) c lo up]
    interval_cases c <;> decide
  | succ n ih =>
    rw [advance,advance,advance,advance,advance]
    simp only [T,mul_sum,← sum_add_distrib]
    refine sum_congr rfl (fun r _ => ?_)
    split_ifs
    · exact ih _ (lo.trans (le_max_left _ _)) (newc_le c up r)
    · simp

lemma a_rec (n : ℕ) : a (n+5) + 6468*a (n+3) + 94336*a (n+1) = 179*a (n+4) + 59396*a (n+2) := by
  rw [start,start,start,start,start]
  exact recur n 3 le_rfl (by decide)

lemma a_one : a 1 = 1 := by rw [start 0,small 0 (by decide) 3 le_rfl (by decide)]; decide
lemma a_two : a 2 = 18 := by rw [start 1,small 1 (by decide) 3 le_rfl (by decide)]; decide
lemma a_three : a 3 = 1046 := by rw [start 2,small 2 (by decide) 3 le_rfl (by decide)]; decide
lemma a_four : a 4 = 108893 := by rw [start 3,small 3 (by decide) 3 le_rfl (by decide)]; decide


theorem cf (b : ℕ → ℕ) (h1 : b 1 = 1) (h2 : b 2 = 18) (h3 : b 3 = 1046)
    (h4 : b 4 = 108893)
    (hr : ∀ n, b (n + 5) + 6468 * b (n + 3) + 94336 * b (n + 1) =
      179 * b (n + 4) + 59396 * b (n + 2)) :
    ∀ n : ℕ, 1 ≤ n → (b n : ℝ) =
      (2 ^ ((n : ℤ) - 4) * (67 ^ ((n : ℤ) - 1) + 9) + 11 ^ ((n : ℤ) - 1) +
        3 * 2 ^ (5 * (n : ℤ) - 7)) / 3 := by
  set H : ℕ → ℝ := fun n => 9 * 2 ^ n / 16 + 2 ^ n * 67 ^ n / 1072 + 11 ^ n / 11 +
    3 * 2 ^ (5 * n) / 128 with hH
  have key : ∀ k, (b (k + 1) : ℝ) * 3 = H (k + 1) ∧ (b (k + 2) : ℝ) * 3 = H (k + 2) ∧
      (b (k + 3) : ℝ) * 3 = H (k + 3) ∧ (b (k + 4) : ℝ) * 3 = H (k + 4) := by
    intro k
    induction k with
    | zero =>
      simp only [hH, Nat.zero_add]
      rw [h1, h2, h3, h4]
      norm_num
    | succ k ih =>
      obtain ⟨i1, i2, i3, i4⟩ := ih
      refine ⟨i2, i3, i4, ?_⟩
      have h := hr k
      have hq : ((b (k + 5) : ℕ) : ℝ) + 6468 * b (k + 3) + 94336 * b (k + 1) =
          179 * b (k + 4) + 59396 * b (k + 2) := by exact_mod_cast h
      rw [show k + 1 + 4 = k + 5 from rfl]
      simp only [hH] at i1 i2 i3 i4 ⊢
      linear_combination 3 * hq + 179 * i4 - 6468 * i3 + 59396 * i2 - 94336 * i1
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk := (key k).1
  have e1 : (2 : ℝ) ^ (((k + 1 : ℕ) : ℤ) - 4) = 2 ^ (k + 1) / 16 := by
    rw [zpow_sub₀ (by norm_num), zpow_natCast]
    norm_num
  have e2 : (67 : ℝ) ^ (((k + 1 : ℕ) : ℤ) - 1) = 67 ^ k := by
    rw [show ((k + 1 : ℕ) : ℤ) - 1 = ((k : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  have e3 : (11 : ℝ) ^ (((k + 1 : ℕ) : ℤ) - 1) = 11 ^ k := by
    rw [show ((k + 1 : ℕ) : ℤ) - 1 = ((k : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  have e4 : (2 : ℝ) ^ (5 * ((k + 1 : ℕ) : ℤ) - 7) = 2 ^ (5 * (k + 1)) / 128 := by
    rw [show 5 * ((k + 1 : ℕ) : ℤ) - 7 = ((5 * (k + 1) : ℕ) : ℤ) - 7 by push_cast; ring,
      zpow_sub₀ (by norm_num), zpow_natCast]
    norm_num
  rw [e1, e2, e3, e4]
  have hb : (b (k + 1) : ℝ) = H (k + 1) / 3 := by linarith
  rw [hb]
  simp only [hH]
  ring

end OMA.S_oeis_a214181

open PowerSeries OMA.S_oeis_a214181 in
theorem OMA.solution : type_of% @OMA.S_oeis_a214181.main := by
  refine ⟨?_, cf a a_one a_two a_three a_four a_rec⟩
  ring_nf
  ext (_|_|_|_|_|m) <;>
    simp [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,a_one,a_two,a_three,a_four] <;> try norm_num
  have h := a_rec m
  qify at h
  linear_combination h
