import OMAStatements.S_oeis_a229450
-- Adapted from the row decomposition of proofs/oeis-a229449.lean (@jleguina).

namespace OMA.S_oeis_a229450

open PowerSeries Finset

lemma lexLE_cons {m q : ℕ} (a b : Fin q) (u v : Fin m → Fin q) :
    lexLE (Fin.cons a u : Fin (m + 1) → Fin q) (Fin.cons b v) ↔ a < b ∨ (a = b ∧ lexLE u v) := by
  unfold lexLE
  rw [Fin.cons_inj, Fin.exists_fin_succ]
  simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.not_lt_zero, Fin.succ_pos, Fin.succ_lt_succ_iff, false_implies,
    true_implies, implies_true, true_and, exists_and_left, and_assoc]
  tauto

/-! ## The status of a pair of columns -/

-- A true flag means that all earlier entries of this pair agreed.
abbrev R := Fin 7 → Fin 3
abbrev M := Fin 6 → Bool
abbrev PT {m : ℕ} (t : Bool) (u v : Fin m → Fin 3) : Prop := t = true → lexLE u v

/-- The entries (x, y) of the next row in the two columns are allowed after the status t. -/
abbrev okT (t : Bool) (x y : Fin 3) : Prop := t = true → x ≤ y

/-- The status after the entries (x, y). -/
def stpT (t : Bool) (x y : Fin 3) : Bool := if x = y then t else false

lemma PT_cons {m : ℕ} (t : Bool) (x y : Fin 3) (u v : Fin m → Fin 3) :
    PT t (Fin.cons x u : Fin (m + 1) → Fin 3) (Fin.cons y v) ↔ okT t x y ∧ PT (stpT t x y) u v := by
  cases t <;> by_cases h : x = y <;> simp [PT,okT,stpT,lexLE_cons,h]
  omega

lemma PT_nil (t : Bool) (u v : Fin 0 → Fin 3) : PT t u v := by
  exact fun _ => Or.inl (funext fun i => i.elim0)

/-! ## The arrays the proof counts -/

/-- The condition inside a row. -/
def hrow (r : R) : Prop :=
  ∀ j : Fin 6, ¬ ((r j.succ : ℤ) - r j.castSucc ≡ -1 [ZMOD 3])

instance (r : R) : Decidable (hrow r) := by unfold hrow; infer_instance

/-- The conditions between a row r and the row s below it. -/
def vcond (r s : R) : Prop :=
  (∀ j : Fin 7, ¬ ((s j : ℤ) - r j ≡ 1 [ZMOD 3])) ∧ lexLE r s

instance (r s : R) : Decidable (vcond r s) := by unfold vcond; infer_instance

/-- Column j of the array f. -/
def col {m : ℕ} (f : Fin m → R) (j : Fin 7) : Fin m → Fin 3 := fun i => f i j

/-- Consecutive rows satisfy the conditions between rows. -/
abbrev chain {m : ℕ} (y : Fin m → R) : Prop :=
  ∀ i i' : Fin m, i.val + 1 = i'.val → vcond (y i) (y i')

/-- The arrays counted by the proof. -/
def core {m : ℕ} (y : Fin m → R) : Prop :=
  (∀ i, hrow (y i)) ∧ chain y ∧ ∀ j : Fin 6, PT true (col y j.castSucc) (col y j.succ)

/-- The rows f continue the row r validly, when the column pairs have statuses τ after r. -/
def Cont {m : ℕ} (τ : M) (r : R) (f : Fin m → R) : Prop :=
  chain (Fin.cons r f : Fin (m + 1) → R) ∧
    (∀ i, hrow (f i)) ∧ ∀ j : Fin 6, PT (τ j) (col f j.castSucc) (col f j.succ)

/-- The next row s is allowed by the statuses τ. -/
def okR (τ : M) (s : R) : Prop :=
  ∀ j : Fin 6, okT (τ j) (s j.castSucc) (s j.succ)

instance (τ : M) (r : R) : Decidable (okR τ r) := by unfold okR; infer_instance

/-- The statuses after the row s. -/
def stpR (τ : M) (s : R) : M :=
  fun j => stpT (τ j) (s j.castSucc) (s j.succ)

lemma col_cons {m : ℕ} (s : R) (g : Fin m → R) (j : Fin 7) :
    col (Fin.cons s g : Fin (m + 1) → R) j = Fin.cons (s j) (col g j) := by
  funext i
  induction i using Fin.cases <;> rfl

lemma chain_cons2 {m : ℕ} (r s : R) (g : Fin m → R) :
    chain (Fin.cons r (Fin.cons s g) : Fin (m + 2) → R) ↔
      vcond r s ∧ chain (Fin.cons s g : Fin (m + 1) → R) := by
  unfold chain
  rw [Fin.forall_fin_succ]
  simp only [Fin.forall_fin_succ,Fin.val_zero,Fin.val_succ,Fin.cons_zero,Fin.cons_succ,
    Nat.succ_ne_zero,Nat.succ.injEq,zero_add,false_implies,true_implies,true_and]
  grind

lemma all_hrow_cons {m : ℕ} (s : R) (g : Fin m → R) :
    (∀ i, hrow ((Fin.cons s g : Fin (m + 1) → R) i)) ↔ hrow s ∧ ∀ i, hrow (g i) := by
  rw [Fin.forall_fin_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

lemma Cont_cons {m : ℕ} (τ : M) (r s : R) (g : Fin m → R) :
    Cont τ r (Fin.cons s g) ↔ (hrow s ∧ vcond r s) ∧ okR τ s ∧ Cont (stpR τ s) s g := by
  unfold Cont okR stpR
  rw [chain_cons2, all_hrow_cons]
  simp only [col_cons, PT_cons]
  simp only [forall_and]
  tauto

lemma Cont_nil (τ : M) (r : R) (f : Fin 0 → R) :
    Cont τ r f := by
  refine ⟨fun i i' h => ?_, fun i => i.elim0, fun j => PT_nil _ _ _⟩
  have := i'.isLt
  have := i.isLt
  omega

lemma core_cons {m : ℕ} (s : R) (g : Fin m → R) :
    core (Fin.cons s g : Fin (m + 1) → R) ↔
      (hrow s ∧ okR (fun _ => true) s) ∧ Cont (stpR (fun _ => true) s) s g := by
  unfold core Cont okR stpR
  rw [all_hrow_cons]
  simp only [col_cons, PT_cons]
  simp only [forall_and]
  tauto

/-! ## Counting by the first row -/

lemma card_by_head {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (Q : (Fin (m + 1) → α) → Prop) [DecidablePred Q] :
    (univ.filter Q).card = ∑ v : α, (univ.filter (fun h : Fin m → α => Q (Fin.cons v h))).card := by
  have e := natCast_card_filter (R := ℕ) Q univ
  rw [Nat.cast_id,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => α)),
    Fintype.sum_prod_type] at e
  refine e.trans (sum_congr rfl fun v _ => ?_)
  exact (sum_boole (R := ℕ) (fun h => Q (Fin.cons v h)) univ).trans (Nat.cast_id _)

open Classical

/-- F(m, τ, r): the number of ways to continue the row r by m more rows, statuses τ after r. -/
noncomputable def F (m : ℕ) (τ : M) (r : R) : ℕ :=
  (univ.filter (fun f : Fin m → R => Cont τ r f)).card

lemma F_succ (m : ℕ) (τ : M) (r : R) :
    F (m + 1) τ r = ∑ s : R,
      if (hrow s ∧ vcond r s) ∧ okR τ s then F m (stpR τ s) s else 0 := by
  unfold F
  rw [card_by_head]
  refine sum_congr rfl fun s _ => ?_
  simp only [Cont_cons,← and_assoc]
  split_ifs with h <;> simp [h]

lemma F_zero (τ : M) (r : R) : F 0 τ r = 1 := by
  simp [F, Cont_nil]

lemma good_iff_core {n : ℕ} (x : Fin 7 → Fin n → Fin 3) :
    good x ↔ core (fun j i => x i j) := by
  unfold good core chain hrow vcond col
  simp only [PT,true_implies]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun j i => h2 i.castSucc i.succ j (by simp), fun j j' hj => ⟨fun i => h1 i j j' hj, h4 j j' hj⟩,
      fun i => h3 i.castSucc i.succ (by simp)⟩
  · rintro ⟨h1, h2, h4⟩
    refine ⟨fun i j j' hj => (h2 j j' hj).1 i, fun i i' j hi => ?_, fun i i' hi => ?_,
      fun j j' hj => (h2 j j' hj).2⟩
    · have hj3 : i.val < 6 := by have := i'.isLt; omega
      have e1 : i = (⟨i.val, hj3⟩ : Fin 6).castSucc := Fin.ext rfl
      have e2 : i' = (⟨i.val, hj3⟩ : Fin 6).succ := Fin.ext (by simp; omega)
      rw [e1, e2]
      exact h1 j _
    · have hj3 : i.val < 6 := by have := i'.isLt; omega
      have e1 : i = (⟨i.val, hj3⟩ : Fin 6).castSucc := Fin.ext rfl
      have e2 : i' = (⟨i.val, hj3⟩ : Fin 6).succ := Fin.ext (by simp; omega)
      rw [e1, e2]
      exact h4 _

lemma a_eq (n : ℕ) : a n = (univ.filter (fun y : Fin n → R => core y)).card := by
  unfold a
  apply Finset.card_bij (fun x _ => (fun j i => x i j : Fin n → R))
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact (good_iff_core x).1 hx
  · intro x₁ _ x₂ _ e
    funext i j
    exact congrFun (congrFun e j) i
  · intro y hy
    refine ⟨fun i j => y j i, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact (good_iff_core _).2 hy

lemma a_succ (m : ℕ) : a (m + 1) = ∑ s : R,
    if hrow s ∧ okR (fun _ => true) s then F m (stpR (fun _ => true) s) s else 0 := by
  rw [a_eq,card_by_head]
  refine sum_congr rfl fun s _ => ?_
  simp only [core_cons]
  split_ifs with h <;> simp [F,h]

-- Count strictly increasing steps separately from repeated rows.
def rows (r : R) := (univ.filter hrow).filter fun s => vcond r s ∧ s ≠ r

def paths (f : M → R → ℕ) : ℕ → M → R → ℕ
  | 0, t, r => f t r
  | i+1, t, r => ∑ s ∈ rows r, if okR t s then paths f i (stpR t s) s else 0

def tot (f : M → R → ℕ) (i : ℕ) := ∑ s ∈ univ.filter hrow,
  if okR (fun _ => true) s then paths f i (stpR (fun _ => true) s) s else 0

lemma next_paths (n i : ℕ) (w : M) (r : R) (hr : hrow r) :
    paths (F (n+1)) i (stpR w r) r =
    paths (F n) i (stpR w r) r + paths (F n) (i+1) (stpR w r) r := by
  induction i generalizing w r with
  | zero =>
    have hv : vcond r r := ⟨fun j => by rw [sub_self]; decide, Or.inl rfl⟩
    have ho : okR (stpR w r) r := by
      intro j
      simp only [okT,stpR,stpT]
      split <;> simp_all
    have he : stpR (stpR w r) r = stpR w r := by
      ext j
      unfold stpR stpT; split <;> simp_all
    simp only [paths,F_succ,rows,sum_filter]
    rw [← sum_ite_eq' univ r (fun _ => F n (stpR w r) r) |>.trans (if_pos (mem_univ r)),
      ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    by_cases h : s = r
    · subst s; simp [hr,hv,ho,he]
    · split_ifs <;> simp_all
  | succ i ih =>
    simp only [paths,← sum_add_distrib]
    refine sum_congr rfl fun s hs => ?_
    split
    · exact ih _ s (mem_filter.mp (mem_filter.mp hs).1).2
    · simp

lemma zero_paths (n i : ℕ) (w : M) (r : R) (h : paths (F 0) i w r = 0) :
    paths (F n) i w r = 0 := by
  induction i generalizing w r with
  | zero => simp [paths,F_zero] at h
  | succ i ih =>
    rw [paths,sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)] at h ⊢
    intro s hs
    specialize h s hs
    split_ifs at h ⊢
    · exact ih _ _ h
    · rfl

def dif : ℕ → ℕ → ℤ
  | 0, n => a (n+1)
  | i+1, n => dif i (n+1) - dif i n

lemma dt (i n : ℕ) : dif i n = tot (F n) i := by
  induction i generalizing n with
  | zero =>
    rw [dif,a_succ]
    simp only [tot,sum_filter,paths,ite_and]
  | succ i ih =>
    have h : tot (F (n+1)) i = tot (F n) i + tot (F n) (i+1) := by
      unfold tot
      rw [← sum_add_distrib]
      refine sum_congr rfl fun s hs => ?_
      split
      · exact next_paths n i _ s (mem_filter.mp hs).2
      · simp
    rw [dif,ih,ih,h,Nat.cast_add]
    omega

/- Encode a row in base three. An admissible row is determined by its first symbol
and six bits recording changes. The bits give an index into the table of successors. -/
def unpack (n : ℕ) : R := fun j => ⟨n / 3 ^ j.val % 3, Nat.mod_lt _ (by decide)⟩

def slot (r : R) : ℕ :=
  (r 0).val * 64 + ∑ j : Fin 6, if r j.castSucc = r j.succ then 0 else 2 ^ j.val

/-- Split the legal rows into blocks to bound the work of each kernel check. -/
def chunks : List (List ℕ) := [
  [0, 1092, 1089, 2181, 1080, 2172, 2169, 21, 1053, 2145, 2142, 75],
  [2133, 66, 63, 1074, 972, 2064, 2061, 237, 2052, 228, 225, 993],
  [2025, 201, 198, 1047, 189, 1038, 1035, 2046, 729, 1821, 1818, 723],
  [1809, 714, 711, 750, 1782, 687, 684, 804, 675, 795, 792, 1803],
  [1701, 606, 603, 966, 594, 957, 954, 1722, 567, 930, 927, 1776],
  [918, 1767, 1764, 588, 1093, 2185, 2182, 7, 2173, 25, 22, 1087],
  [2146, 79, 76, 1060, 67, 1078, 1075, 2140, 2065, 241, 238, 979],
  [229, 997, 994, 2059, 202, 1051, 1048, 2032, 1039, 2050, 2047, 196],
  [1822, 727, 724, 736, 715, 754, 751, 1816, 688, 808, 805, 1789],
  [796, 1807, 1804, 682, 607, 970, 967, 1708, 958, 1726, 1723, 601],
  [931, 1780, 1777, 574, 1768, 592, 589, 925, 2186, 2, 8, 1091],
  [26, 1082, 1088, 2171, 80, 1055, 1061, 2144, 1079, 2135, 2141, 65],
  [242, 974, 980, 2063, 998, 2054, 2060, 227, 1052, 2027, 2033, 200],
  [2051, 191, 197, 1037, 728, 731, 737, 1820, 755, 1811, 1817, 713],
  [809, 1784, 1790, 686, 1808, 677, 683, 794, 971, 1703, 1709, 605],
  [1727, 596, 602, 956, 1781, 569, 575, 929, 593, 920, 926, 1766]]

def codes := chunks.flatten

set_option maxRecDepth 8000 in
def legal : Finset R := ⟨(codes.map unpack : List R), by
  change (codes.map unpack).Nodup
  exact List.Nodup.of_map slot (by decide +kernel)⟩

set_option maxRecDepth 8000 in
lemma legal_eq : univ.filter hrow = legal := by
  symm
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro r hr
    change r ∈ codes.map unpack at hr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    exact mem_filter.mpr ⟨mem_univ _, (by decide +kernel : ∀ n ∈ codes, hrow (unpack n)) i hi⟩
  · decide +kernel

set_option maxRecDepth 8000 in
/-- For each admissible row, the indices of all its strict successors.
The checks below compare each list with the original adjacency predicate. -/
def adjTable : List (List ℕ) := [
  [129, 130, 132, 136, 144, 160, 128],
  [129, 161, 145, 137, 133, 131],
  [129, 161, 145, 137, 133, 131, 130, 162, 146, 138, 134],
  [131, 163, 147, 139, 135],
  [129, 161, 145, 137, 133, 130, 162, 146, 138, 134, 132, 164, 148, 140],
  [133, 165, 149, 141, 131, 163, 147, 139, 135],
  [133, 165, 149, 141, 131, 163, 147, 139, 135, 134, 166, 150, 142],
  [11, 19, 35, 3, 143, 151, 167, 135],
  [129, 161, 145, 137, 130, 162, 146, 138, 132, 164, 148, 140, 136, 168, 152],
  [137, 169, 153, 133, 165, 149, 141, 131, 163, 147, 139],
  [137, 169, 153, 133, 165, 149, 141, 131, 163, 147, 139, 138, 170, 154, 134, 166, 150, 142],
  [19, 35, 3, 155, 171, 139, 143, 151, 167, 135],
  [137, 169, 153, 133, 165, 149, 141, 138, 170, 154, 134, 166, 150, 142, 140, 172, 156],
  [21, 37, 5, 157, 173, 141, 155, 171, 139, 143, 151, 167, 135],
  [22, 38, 6, 157, 173, 141, 155, 171, 139, 143, 151, 167, 135, 158, 174, 142],
  [11, 43, 27, 143, 175, 159],
  [129, 161, 145, 130, 162, 146, 132, 164, 148, 136, 168, 152, 144, 176],
  [145, 177, 137, 169, 153, 133, 165, 149, 131, 163, 147],
  [145, 177, 137, 169, 153, 133, 165, 149, 131, 163, 147, 146, 178, 138, 170, 154, 134, 166, 150],
  [35, 3, 179, 147, 155, 171, 139, 151, 167, 135],
  [145, 177, 137, 169, 153, 133, 165, 149, 146, 178, 138, 170, 154, 134, 166, 150, 148, 180, 140, 172, 156],
  [37, 5, 181, 149, 157, 173, 141, 179, 147, 155, 171, 139, 151, 167, 135],
  [38, 6, 181, 149, 157, 173, 141, 179, 147, 155, 171, 139, 151, 167, 135, 182, 150, 158, 174, 142],
  [11, 43, 27, 19, 51, 143, 175, 159, 151, 183],
  [145, 177, 137, 169, 153, 146, 178, 138, 170, 154, 148, 180, 140, 172, 156, 152, 184],
  [41, 9, 185, 153, 181, 149, 157, 173, 141, 179, 147, 155, 171, 139],
  [42, 10, 185, 153, 181, 149, 157, 173, 141, 179, 147, 155, 171, 139, 186, 154, 182, 150, 158, 174, 142],
  [19, 51, 155, 187, 143, 175, 159, 151, 183],
  [44, 12, 185, 153, 181, 149, 157, 173, 141, 186, 154, 182, 150, 158, 174, 142, 188, 156],
  [21, 53, 157, 189, 155, 187, 143, 175, 159, 151, 183],
  [22, 54, 157, 189, 155, 187, 143, 175, 159, 151, 183, 158, 190],
  [27, 59, 159, 191],
  [129, 161, 130, 162, 132, 164, 136, 168, 144, 176, 160],
  [161, 145, 177, 137, 169, 133, 165, 131, 163],
  [161, 145, 177, 137, 169, 133, 165, 131, 163, 162, 146, 178, 138, 170, 134, 166],
  [3, 163, 179, 147, 171, 139, 167, 135],
  [161, 145, 177, 137, 169, 133, 165, 162, 146, 178, 138, 170, 134, 166, 164, 148, 180, 140, 172],
  [5, 165, 181, 149, 173, 141, 163, 179, 147, 171, 139, 167, 135],
  [6, 165, 181, 149, 173, 141, 163, 179, 147, 171, 139, 167, 135, 166, 182, 150, 174, 142],
  [11, 43, 19, 51, 35, 143, 175, 151, 183, 167],
  [161, 145, 177, 137, 169, 162, 146, 178, 138, 170, 164, 148, 180, 140, 172, 168, 152, 184],
  [9, 169, 185, 153, 165, 181, 149, 173, 141, 163, 179, 147, 171, 139],
  [10, 169, 185, 153, 165, 181, 149, 173, 141, 163, 179, 147, 171, 139, 170, 186, 154, 166, 182, 150, 174, 142],
  [19, 51, 35, 155, 187, 171, 143, 175, 151, 183, 167],
  [12, 169, 185, 153, 165, 181, 149, 173, 141, 170, 186, 154, 166, 182, 150, 174, 142, 172, 188, 156],
  [21, 53, 37, 157, 189, 173, 155, 187, 171, 143, 175, 151, 183, 167],
  [22, 54, 38, 157, 189, 173, 155, 187, 171, 143, 175, 151, 183, 167, 158, 190, 174],
  [43, 27, 59, 175, 159, 191],
  [161, 145, 177, 162, 146, 178, 164, 148, 180, 168, 152, 184, 176],
  [17, 177, 169, 185, 153, 165, 181, 149, 163, 179, 147],
  [18, 177, 169, 185, 153, 165, 181, 149, 163, 179, 147, 178, 170, 186, 154, 166, 182, 150],
  [35, 179, 155, 187, 171, 151, 183, 167],
  [20, 177, 169, 185, 153, 165, 181, 149, 178, 170, 186, 154, 166, 182, 150, 180, 172, 188, 156],
  [37, 181, 157, 189, 173, 179, 155, 187, 171, 151, 183, 167],
  [38, 181, 157, 189, 173, 179, 155, 187, 171, 151, 183, 167, 182, 158, 190, 174],
  [43, 27, 59, 51, 175, 159, 191, 183],
  [24, 177, 169, 185, 153, 178, 170, 186, 154, 180, 172, 188, 156, 184],
  [41, 185, 181, 157, 189, 173, 179, 155, 187, 171],
  [42, 185, 181, 157, 189, 173, 179, 155, 187, 171, 186, 182, 158, 190, 174],
  [51, 187, 175, 159, 191, 183],
  [44, 185, 181, 157, 189, 173, 186, 182, 158, 190, 174, 188],
  [53, 189, 187, 175, 159, 191, 183],
  [54, 189, 187, 175, 159, 191, 183, 190],
  [31, 59, 191],
  [],
  [],
  [],
  [69, 73, 81, 97, 65],
  [],
  [73, 81, 97, 65],
  [74, 82, 98, 66],
  [69, 101, 85, 77],
  [],
  [81, 97, 65],
  [82, 98, 66],
  [69, 101, 85, 77, 73, 105, 89],
  [84, 100, 68],
  [73, 105, 89],
  [74, 106, 90],
  [77, 109, 93],
  [],
  [97, 65],
  [98, 66],
  [69, 101, 85, 73, 105, 89, 81, 113],
  [100, 68],
  [73, 105, 89, 81, 113],
  [74, 106, 90, 82, 114],
  [85, 117, 77, 109, 93],
  [104, 72],
  [81, 113],
  [82, 114],
  [85, 117, 77, 109, 93, 89, 121],
  [84, 116],
  [89, 121],
  [90, 122],
  [111, 79, 125, 93],
  [],
  [65],
  [66],
  [69, 101, 73, 105, 81, 113, 97],
  [68],
  [73, 105, 81, 113, 97],
  [74, 106, 82, 114, 98],
  [101, 85, 117, 77, 109],
  [72],
  [81, 113, 97],
  [82, 114, 98],
  [101, 85, 117, 77, 109, 105, 89, 121],
  [84, 116, 100],
  [105, 89, 121],
  [106, 90, 122],
  [79, 109, 125, 93],
  [80],
  [97],
  [98],
  [101, 85, 117, 105, 89, 121, 113],
  [100],
  [105, 89, 121, 113],
  [106, 90, 122, 114],
  [87, 117, 109, 125, 93],
  [104],
  [113],
  [114],
  [91, 117, 109, 125, 93, 121],
  [116],
  [93, 121],
  [94, 122],
  [111, 125],
  [],
  [130, 132, 136, 144, 160, 128],
  [132, 136, 144, 160, 128],
  [130, 162, 146, 138, 134],
  [136, 144, 160, 128],
  [130, 162, 146, 138, 134, 132, 164, 148, 140],
  [132, 164, 148, 140],
  [134, 166, 150, 142],
  [144, 160, 128],
  [130, 162, 146, 138, 132, 164, 148, 140, 136, 168, 152],
  [132, 164, 148, 140, 136, 168, 152],
  [138, 170, 154, 134, 166, 150, 142],
  [136, 168, 152],
  [138, 170, 154, 134, 166, 150, 142, 140, 172, 156],
  [140, 172, 156],
  [151, 167, 135, 158, 174, 142],
  [160, 128],
  [130, 162, 146, 132, 164, 148, 136, 168, 152, 144, 176],
  [132, 164, 148, 136, 168, 152, 144, 176],
  [146, 178, 138, 170, 154, 134, 166, 150],
  [136, 168, 152, 144, 176],
  [146, 178, 138, 170, 154, 134, 166, 150, 148, 180, 140, 172, 156],
  [148, 180, 140, 172, 156],
  [167, 135, 182, 150, 158, 174, 142],
  [144, 176],
  [146, 178, 138, 170, 154, 148, 180, 140, 172, 156, 152, 184],
  [148, 180, 140, 172, 156, 152, 184],
  [171, 139, 186, 154, 182, 150, 158, 174, 142],
  [152, 184],
  [173, 141, 186, 154, 182, 150, 158, 174, 142, 188, 156],
  [174, 142, 188, 156],
  [151, 183, 158, 190],
  [128],
  [130, 162, 132, 164, 136, 168, 144, 176, 160],
  [132, 164, 136, 168, 144, 176, 160],
  [162, 146, 178, 138, 170, 134, 166],
  [136, 168, 144, 176, 160],
  [162, 146, 178, 138, 170, 134, 166, 164, 148, 180, 140, 172],
  [164, 148, 180, 140, 172],
  [135, 166, 182, 150, 174, 142],
  [144, 176, 160],
  [162, 146, 178, 138, 170, 164, 148, 180, 140, 172, 168, 152, 184],
  [164, 148, 180, 140, 172, 168, 152, 184],
  [139, 170, 186, 154, 166, 182, 150, 174, 142],
  [168, 152, 184],
  [141, 170, 186, 154, 166, 182, 150, 174, 142, 172, 188, 156],
  [142, 172, 188, 156],
  [151, 183, 167, 158, 190, 174],
  [160],
  [162, 146, 178, 164, 148, 180, 168, 152, 184, 176],
  [164, 148, 180, 168, 152, 184, 176],
  [147, 178, 170, 186, 154, 166, 182, 150],
  [168, 152, 184, 176],
  [149, 178, 170, 186, 154, 166, 182, 150, 180, 172, 188, 156],
  [150, 180, 172, 188, 156],
  [167, 182, 158, 190, 174],
  [176],
  [153, 178, 170, 186, 154, 180, 172, 188, 156, 184],
  [154, 180, 172, 188, 156, 184],
  [171, 186, 182, 158, 190, 174],
  [156, 184],
  [173, 186, 182, 158, 190, 174, 188],
  [174, 188],
  [183, 190]]

def jumps (r : R) : Finset R :=
  ((adjTable.getD (slot r) []).map fun i => unpack (codes.getD i 0)).toFinset

def validJump (i : ℕ) : Prop :=
  (legal.filter fun s => vcond (unpack i) s ∧ s ≠ unpack i) = jumps (unpack i)

instance (i : ℕ) : Decidable (validJump i) := by unfold validJump; infer_instance

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma rows_eq (r : R) (hr : hrow r) : rows r = jumps r := by
  have h : r ∈ legal := by rw [← legal_eq]; exact mem_filter.mpr ⟨mem_univ _,hr⟩
  change r ∈ codes.map unpack at h
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp h
  rw [rows, legal_eq]
  change validJump n
  have blocks (i : Fin 16) : ∀ x ∈ chunks.get i, validJump x := by
    fin_cases i <;> decide +kernel
  obtain ⟨xs, hx, hi⟩ := List.mem_flatten.mp hn
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hx
  exact blocks j n hi

def walk : ℕ → M → R → ℕ
  | 0, _, _ => 1
  | i+1, t, r => ∑ s ∈ jumps r, if okR t s then walk i (stpR t s) s else 0

lemma walks (i : ℕ) (t : M) (r : R) (hr : hrow r) :
    paths (F 0) i t r = walk i t r := by
  induction i generalizing t r with
  | zero => exact F_zero _ _
  | succ i ih =>
    rw [paths, walk, ← rows_eq r hr]
    refine sum_congr rfl fun s hs => ?_
    rw [ih _ s (mem_filter.mp (mem_filter.mp hs).1).2]

def total (i : ℕ) := ∑ s ∈ legal, if okR (fun _ => true) s then
  walk i (stpR (fun _ => true) s) s else 0

lemma total_eq (i : ℕ) : tot (F 0) i = total i := by
  rw [tot, total, ← legal_eq]
  refine sum_congr rfl fun s hs => ?_
  rw [walks _ _ _ (mem_filter.mp hs).2]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
lemma first : tot (F 0) 0 = 30 ∧
    tot (F 0) 1 = 112 ∧
    tot (F 0) 2 = 371 ∧
    tot (F 0) 3 = 923 ∧
    tot (F 0) 4 = 1628 ∧
    tot (F 0) 5 = 1940 ∧
    tot (F 0) 6 = 1418 ∧
    tot (F 0) 7 = 475 ∧
    tot (F 0) 8 = 0 := by
  simp only [total_eq]
  decide +kernel

set_option maxHeartbeats 2000000 in
lemma a_rel (n : ℕ) : a (n + 9) + 28 * a (n + 7) + 70 * a (n + 5) + 28 * a (n + 3) + a (n + 1) =
    8 * a (n + 8) + 56 * a (n + 6) + 56 * a (n + 4) + 8 * a (n + 2) := by
  have z : tot (F n) 8 = 0 := by
    have h := first.2.2.2.2.2.2.2.2
    unfold tot at h ⊢
    rw [sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)] at h ⊢
    intro s hs
    specialize h s hs
    split_ifs at h ⊢
    · exact zero_paths _ _ _ _ h
    · rfl
  have h := dt 8 n
  rw [z] at h
  simp only [dif,Nat.add_assoc,Nat.reduceAdd] at h
  omega

set_option maxHeartbeats 2000000 in
lemma vals : a 1 = 30 ∧ a 2 = 142 ∧ a 3 = 625 ∧ a 4 = 2402 ∧ a 5 = 8024 ∧ a 6 = 23610 ∧ a 7 = 62205 ∧ a 8 = 149031 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := first
  have v0 := (dt 0 0).trans (congrArg (Nat.cast : ℕ → ℤ) h0)
  have v1 := (dt 1 0).trans (congrArg (Nat.cast : ℕ → ℤ) h1)
  have v2 := (dt 2 0).trans (congrArg (Nat.cast : ℕ → ℤ) h2)
  have v3 := (dt 3 0).trans (congrArg (Nat.cast : ℕ → ℤ) h3)
  have v4 := (dt 4 0).trans (congrArg (Nat.cast : ℕ → ℤ) h4)
  have v5 := (dt 5 0).trans (congrArg (Nat.cast : ℕ → ℤ) h5)
  have v6 := (dt 6 0).trans (congrArg (Nat.cast : ℕ → ℤ) h6)
  have v7 := (dt 7 0).trans (congrArg (Nat.cast : ℕ → ℤ) h7)
  simp only [dif,Nat.reduceAdd] at v0 v1 v2 v3 v4 v5 v6 v7
  omega

end OMA.S_oeis_a229450

open PowerSeries OMA.S_oeis_a229450 in
theorem OMA.solution : type_of% @OMA.S_oeis_a229450.main := by
  obtain ⟨a_v1,a_v2,a_v3,a_v4,a_v5,a_v6,a_v7,a_v8⟩ := vals
  constructor
  · ring_nf
    ext (_|_|_|_|_|_|_|_|_|m) <;>
      simp [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,a_v1,a_v2,a_v3,a_v4,a_v5,a_v6,a_v7,a_v8] <;> try norm_num
    have h := a_rel m
    qify at h
    linear_combination h
  · rintro (_|_|_|_|_|_|_|_|_|m) hn <;> try omega
    have h := a_rel m
    zify at h
    simp [Nat.add_assoc]
    linear_combination h
