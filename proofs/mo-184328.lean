import OMAStatements.S_mo_184328
import Mathlib

/-!
Credit: @asieke
-/

open Turing OMA.S_mo_184328

namespace Mo184328Proof
lemma D {P : Prop} [Decidable P] (h : P := by decide) : P := h


section Layer1

def flatOfTuple {n d : ℕ} (s : PermTuple n d) : List ℕ :=
  (List.finRange d).flatMap fun i => (List.finRange n).map fun x => (s i x).val

lemma list_flatMap_length_const {α β : Type*} (l : List α) (f : α → List β) (k : ℕ)
    (hf : ∀ a ∈ l, (f a).length = k) :
    (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [hf a (by simp), ih (fun x hx => hf x (by simp [hx]))]
    ring

lemma list_flatMap_getElem_const {α β : Type*} (l : List α) (f : α → List β) (k : ℕ)
    (hf : ∀ a ∈ l, (f a).length = k) (i j : ℕ) (hi : i < l.length) (hj : j < k) :
    (l.flatMap f)[i * k + j]'(by
      rw [list_flatMap_length_const l f k hf]
      have h1 : (i + 1) * k ≤ l.length * k := Nat.mul_le_mul_right k hi
      rw [add_mul, one_mul] at h1
      omega) = (f l[i])[j]'(by rw [hf _ (List.getElem_mem hi)]; exact hj) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
      rw [List.getElem_append_left]
    | succ i =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      have ha : (f a).length = k := hf a (by simp)
      have hge : (f a).length ≤ (i + 1) * k + j := by
        rw [ha, add_mul, one_mul]; omega
      rw [List.getElem_append_right hge]
      have hidx : (i + 1) * k + j - (f a).length = i * k + j := by
        rw [ha, add_mul, one_mul]; omega
      simp only [hidx]
      exact ih (fun x hx => hf x (by simp [hx])) i (by simpa using hi)

lemma flatOfTuple_length {n d : ℕ} (s : PermTuple n d) :
    (flatOfTuple s).length = d * n := by
  unfold flatOfTuple
  rw [list_flatMap_length_const _ _ n (fun _ _ => by simp)]
  simp

lemma flatOfTuple_getElem {n d : ℕ} (s : PermTuple n d) (i : Fin d) (x : Fin n) :
    (flatOfTuple s)[i.val * n + x.val]'(by
      rw [flatOfTuple_length]
      have h1 : (i.val + 1) * n ≤ d * n := Nat.mul_le_mul_right n i.isLt
      rw [add_mul, one_mul] at h1
      omega) = (s i x).val := by
  unfold flatOfTuple
  have h := list_flatMap_getElem_const (List.finRange d)
    (fun j => (List.finRange n).map fun y => (s j y).val) n
    (fun _ _ => by simp) i.val x.val (by simp) x.isLt
  simpa [List.getElem_finRange] using h

lemma flatOfTuple_inj {n d : ℕ} : Function.Injective (@flatOfTuple n d) := by
  intro s t h
  funext i
  ext x
  have hi := flatOfTuple_getElem s i x
  have hj := flatOfTuple_getElem t i x
  simp only [h] at hi
  exact hi.symm.trans hj

def recordFromFlat (n : ℕ) (xs : List ℕ) : List Out :=
  (xs.flatMap fun v => (List.finRange n).map fun y => Out.bit (decide (v = y.val))) ++ [.delimiter]

lemma recordFromFlat_flatOfTuple {n d : ℕ} (s : PermTuple n d) :
    recordFromFlat n (flatOfTuple s) = record s := by
  unfold recordFromFlat flatOfTuple record
  congr 1
  have hfm_assoc : ∀ {α β γ : Type} (l : List α) (f : α → List β) (g : β → List γ),
      (l.flatMap f).flatMap g = l.flatMap (fun a => (f a).flatMap g) := by
    intro _ _ _ l f g
    induction l with
    | nil => rfl
    | cons a l ih => simp [List.flatMap_append, ih]
  rw [hfm_assoc]
  congr 1
  funext i
  rw [List.flatMap_map]
  congr 1
  funext x
  congr 1
  funext y
  simp [Fin.ext_iff]

def listLt : List ℕ → List ℕ → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a = b then listLt as bs else decide (a < b)

lemma listLt_irrefl (xs : List ℕ) : listLt xs xs = false := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [listLt, ih]

lemma listLt_trichotomy (xs ys : List ℕ) :
    listLt xs ys = true ∨ xs = ys ∨ listLt ys xs = true := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact Or.inr (Or.inl rfl)
    | cons b bs => exact Or.inl rfl
  | cons a as ih =>
    cases ys with
    | nil => exact Or.inr (Or.inr rfl)
    | cons b bs =>
      unfold listLt
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte]
        rcases ih bs with h | rfl | h
        · exact Or.inl h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr h)
      · simp only [hab, ↓reduceIte, Ne.symm hab]
        rcases Nat.lt_or_gt_of_ne hab with h | h
        · exact Or.inl (by simp [h])
        · exact Or.inr (Or.inr (by simp [h]))

lemma listLt_trans {xs ys zs : List ℕ} (h1 : listLt xs ys = true) (h2 : listLt ys zs = true) :
    listLt xs zs = true := by
  induction xs generalizing ys zs with
  | nil =>
    cases ys with
    | nil => simp [listLt] at h1
    | cons b bs =>
      cases zs with
      | nil => simp [listLt] at h2
      | cons c cs => rfl
  | cons a as ih =>
    cases ys with
    | nil => simp [listLt] at h1
    | cons b bs =>
      cases zs with
      | nil => simp [listLt] at h2
      | cons c cs =>
        unfold listLt at h1 h2 ⊢
        by_cases hab : a = b
        · subst hab
          simp only [↓reduceIte] at h1
          by_cases hbc : a = c
          · subst hbc
            simp only [↓reduceIte] at h2 ⊢
            exact ih h1 h2
          · simp only [hbc, ↓reduceIte] at h2 ⊢
            exact h2
        · simp only [hab, ↓reduceIte, decide_eq_true_eq] at h1
          by_cases hbc : b = c
          · subst hbc
            simp only [↓reduceIte] at h2
            simp only [hab, ↓reduceIte, decide_eq_true_eq]
            exact h1
          · simp only [hbc, ↓reduceIte, decide_eq_true_eq] at h2
            have hac : a ≠ c := by omega
            simp only [hac, ↓reduceIte, decide_eq_true_eq]
            omega

lemma listLt_asymm {xs ys : List ℕ} (h1 : listLt xs ys = true) (h2 : listLt ys xs = true) :
    False := by
  have := listLt_trans h1 h2
  rw [listLt_irrefl] at this
  exact Bool.false_ne_true this

def bfsExpand {n d : ℕ} (s : PermTuple n d) (u : Fin n) (phi : List (Fin n)) : List (Fin n) :=
  (List.finRange d).foldl (fun acc i =>
    let v := s i u
    if v ∈ acc then acc else acc ++ [v]) phi

def bfsQueueAux {n d : ℕ} (s : PermTuple n d) : ℕ → ℕ → List (Fin n) → List (Fin n)
  | 0, _, phi => phi
  | fuel + 1, q, phi =>
    if h : q < phi.length then
      bfsQueueAux s fuel (q + 1) (bfsExpand s phi[q] phi)
    else
      bfsQueueAux s fuel q phi

def bfsOrder {n d : ℕ} (s : PermTuple n d) (r : Fin n) : List (Fin n) :=
  bfsQueueAux s n 0 [r]

def Reachable {n d : ℕ} (s : PermTuple n d) (u v : Fin n) : Prop :=
  Relation.ReflTransGen (fun x y => ∃ i : Fin d, s i x = y) u v

lemma reachable_pow {n d : ℕ} (s : PermTuple n d) (i : Fin d) (m : ℕ) (x : Fin n) :
    Reachable s x ((s i ^ m) x) := by
  induction m with
  | zero => exact .refl
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact ih.tail ⟨i, rfl⟩

lemma reachable_symm {n d : ℕ} (s : PermTuple n d) {u v : Fin n} (h : Reachable s u v) :
    Reachable s v u := by
  induction h with
  | refl => exact .refl
  | @tail b c _ hstep ih =>
    rcases hstep with ⟨i, rfl⟩
    have hfin : IsOfFinOrder (s i) := isOfFinOrder_of_finite (s i)
    have hpos : 0 < orderOf (s i) := hfin.orderOf_pos
    have hpow : (s i ^ (orderOf (s i) - 1)) (s i b) = b := by
      have h1 : (s i ^ (orderOf (s i) - 1) * s i) b = b := by
        rw [← pow_succ, Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
        rfl
      simpa [Equiv.Perm.mul_apply] using h1
    have hback : Reachable s (s i b) b := by
      have h := reachable_pow s i (orderOf (s i) - 1) (s i b)
      rwa [hpow] at h
    exact hback.trans ih

lemma foldl_bfs_props {n d : ℕ} (s : PermTuple n d) (u : Fin n) (l : List (Fin d))
    (phi : List (Fin n)) :
    (∃ suf, l.foldl (fun acc i => if s i u ∈ acc then acc else acc ++ [s i u]) phi = phi ++ suf) ∧
    (phi.Nodup → (l.foldl (fun acc i => if s i u ∈ acc then acc else acc ++ [s i u]) phi).Nodup) ∧
    (∀ i ∈ l, s i u ∈ l.foldl (fun acc i => if s i u ∈ acc then acc else acc ++ [s i u]) phi) ∧
    (∀ w ∈ l.foldl (fun acc i => if s i u ∈ acc then acc else acc ++ [s i u]) phi,
      w ∈ phi ∨ ∃ i ∈ l, w = s i u) := by
  induction l generalizing phi with
  | nil =>
    refine ⟨⟨[], by simp⟩, fun h => h, by simp, fun w hw => Or.inl hw⟩
  | cons a l ih =>
    simp only [List.foldl_cons]
    set phi1 := if s a u ∈ phi then phi else phi ++ [s a u]
    have hpre1 : ∃ suf1, phi1 = phi ++ suf1 := by
      by_cases ha : s a u ∈ phi
      · exact ⟨[], by simp [phi1, ha]⟩
      · exact ⟨[s a u], by simp [phi1, ha]⟩
    have hnd1 : phi.Nodup → phi1.Nodup := by
      intro hnd
      by_cases ha : s a u ∈ phi
      · simpa [phi1, ha] using hnd
      · simp only [phi1, ha, ↓reduceIte]
        rw [List.nodup_append]
        exact ⟨hnd, List.nodup_singleton _, fun x hx y hy => by
          simp only [List.mem_singleton] at hy; subst hy; exact fun h => ha (h ▸ hx)⟩
    have hmem_a : s a u ∈ phi1 := by
      by_cases ha : s a u ∈ phi <;> simp [phi1, ha]
    have hsub1 : ∀ w ∈ phi1, w ∈ phi ∨ w = s a u := by
      intro w hw
      by_cases ha : s a u ∈ phi
      · simp only [phi1, ha, ↓reduceIte] at hw; exact Or.inl hw
      · simp only [phi1, ha, ↓reduceIte, List.mem_append, List.mem_singleton] at hw; exact hw
    rcases ih phi1 with ⟨⟨suf2, hsuf2⟩, hnd2, hmem2, hsub2⟩
    rcases hpre1 with ⟨suf1, hsuf1⟩
    refine ⟨⟨suf1 ++ suf2, by rw [hsuf2, hsuf1, List.append_assoc]⟩,
      fun h => hnd2 (hnd1 h), ?_, ?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | hi'
      · rw [hsuf2]; exact List.mem_append_left _ hmem_a
      · exact hmem2 i hi'
    · intro w hw
      rcases hsub2 w hw with hw1 | ⟨i, hi, rfl⟩
      · rcases hsub1 w hw1 with hw0 | rfl
        · exact Or.inl hw0
        · exact Or.inr ⟨a, by simp, rfl⟩
      · exact Or.inr ⟨i, by simp [hi], rfl⟩

lemma bfsExpand_prefix {n d : ℕ} (s : PermTuple n d) (u : Fin n) (phi : List (Fin n)) :
    ∃ suf, bfsExpand s u phi = phi ++ suf :=
  (foldl_bfs_props s u (List.finRange d) phi).1

lemma bfsExpand_nodup {n d : ℕ} (s : PermTuple n d) (u : Fin n) {phi : List (Fin n)}
    (h : phi.Nodup) : (bfsExpand s u phi).Nodup :=
  (foldl_bfs_props s u (List.finRange d) phi).2.1 h

lemma bfsExpand_mem_step {n d : ℕ} (s : PermTuple n d) (u : Fin n) (phi : List (Fin n))
    (i : Fin d) : s i u ∈ bfsExpand s u phi :=
  (foldl_bfs_props s u (List.finRange d) phi).2.2.1 i (List.mem_finRange i)

lemma bfsExpand_mem_iff {n d : ℕ} (s : PermTuple n d) (u : Fin n) (phi : List (Fin n))
    {w : Fin n} (hw : w ∈ bfsExpand s u phi) :
    w ∈ phi ∨ ∃ i : Fin d, w = s i u := by
  rcases (foldl_bfs_props s u (List.finRange d) phi).2.2.2 w hw with h | ⟨i, _, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨i, rfl⟩

lemma bfsQueueAux_prefix {n d : ℕ} (s : PermTuple n d) (fuel q : ℕ) (phi : List (Fin n)) :
    ∃ suf, bfsQueueAux s fuel q phi = phi ++ suf := by
  induction fuel generalizing q phi with
  | zero => exact ⟨[], by simp [bfsQueueAux]⟩
  | succ fuel ih =>
    unfold bfsQueueAux
    split_ifs with h
    · rcases bfsExpand_prefix s phi[q] phi with ⟨s1, hs1⟩
      rcases ih (q + 1) (bfsExpand s phi[q] phi) with ⟨s2, hs2⟩
      exact ⟨s1 ++ s2, by rw [hs2, hs1, List.append_assoc]⟩
    · exact ih q phi

lemma bfsQueueAux_nodup {n d : ℕ} (s : PermTuple n d) (fuel q : ℕ) {phi : List (Fin n)}
    (hnd : phi.Nodup) : (bfsQueueAux s fuel q phi).Nodup := by
  induction fuel generalizing q phi with
  | zero => simpa [bfsQueueAux] using hnd
  | succ fuel ih =>
    unfold bfsQueueAux
    split_ifs with h
    · exact ih (q + 1) (bfsExpand_nodup s phi[q] hnd)
    · exact ih q hnd

lemma bfsQueueAux_reachable {n d : ℕ} (s : PermTuple n d) (r : Fin n) (fuel q : ℕ)
    (phi : List (Fin n)) (hphi : ∀ x ∈ phi, Reachable s r x) :
    ∀ x ∈ bfsQueueAux s fuel q phi, Reachable s r x := by
  induction fuel generalizing q phi with
  | zero => simpa [bfsQueueAux] using hphi
  | succ fuel ih =>
    unfold bfsQueueAux
    split_ifs with h
    · apply ih (q + 1)
      intro w hw
      rcases bfsExpand_mem_iff s phi[q] phi hw with hw' | ⟨i, rfl⟩
      · exact hphi w hw'
      · exact (hphi phi[q] (List.getElem_mem h)).tail ⟨i, rfl⟩
    · exact ih q phi hphi

def ClosedUpTo {n d : ℕ} (s : PermTuple n d) (q : ℕ) (phi : List (Fin n)) : Prop :=
  ∀ (j : ℕ) (hj : j < q) (hj' : j < phi.length) (i : Fin d), s i phi[j] ∈ phi

lemma bfsQueueAux_closed {n d : ℕ} (s : PermTuple n d) (fuel q : ℕ) (phi : List (Fin n))
    (hnd : phi.Nodup) (hcl : ClosedUpTo s q phi) (hfuel : n ≤ q + fuel) :
    ∀ u ∈ bfsQueueAux s fuel q phi, ∀ i : Fin d, s i u ∈ bfsQueueAux s fuel q phi := by
  induction fuel generalizing q phi with
  | zero =>
    simp only [bfsQueueAux]
    intro u hu i
    rcases List.getElem_of_mem hu with ⟨j, hj, rfl⟩
    have hlen : phi.length ≤ n := by
      have := hnd.length_le_card
      simpa using this
    exact hcl j (by omega) hj i
  | succ fuel ih =>
    unfold bfsQueueAux
    split_ifs with h
    · set phi' := bfsExpand s phi[q] phi
      have hnd' : phi'.Nodup := bfsExpand_nodup s phi[q] hnd
      rcases bfsExpand_prefix s phi[q] phi with ⟨suf, hsuf⟩
      have hsuf' : phi' = phi ++ suf := hsuf
      have hcl' : ClosedUpTo s (q + 1) phi' := by
        intro j hj hj' i
        by_cases hjq : j < q
        · have hj0 : j < phi.length := by omega
          have hget : phi'[j] = phi[j] := by
            simp only [hsuf']; rw [List.getElem_append_left hj0]
          rw [hget, hsuf']
          exact List.mem_append_left _ (hcl j hjq hj0 i)
        · have hjeq : j = q := by omega
          subst hjeq
          have hget : phi'[j] = phi[j] := by
            simp only [hsuf']; rw [List.getElem_append_left h]
          rw [hget]
          exact bfsExpand_mem_step s phi[j] phi i
      exact ih (q + 1) phi' hnd' hcl' (by omega)
    · -- Already phi.length ≤ q, so phi never changes further
      have hconst : ∀ f, bfsQueueAux s f q phi = phi := by
        intro f
        induction f with
        | zero => rfl
        | succ f ihf => simp [bfsQueueAux, h, ihf]
      rw [hconst fuel]
      intro u hu i
      rcases List.getElem_of_mem hu with ⟨j, hj, rfl⟩
      exact hcl j (by omega) hj i

lemma bfsOrder_nodup {n d : ℕ} (s : PermTuple n d) (r : Fin n) : (bfsOrder s r).Nodup :=
  bfsQueueAux_nodup s n 0 (List.nodup_singleton r)

lemma bfsOrder_mem_self {n d : ℕ} (s : PermTuple n d) (r : Fin n) : r ∈ bfsOrder s r := by
  rcases bfsQueueAux_prefix s n 0 [r] with ⟨suf, hsuf⟩
  rw [bfsOrder, hsuf]
  simp

lemma bfsOrder_closed {n d : ℕ} (s : PermTuple n d) (r : Fin n) :
    ∀ u ∈ bfsOrder s r, ∀ i : Fin d, s i u ∈ bfsOrder s r :=
  bfsQueueAux_closed s n 0 [r] (List.nodup_singleton r) (fun _ hj => by omega) (by omega)

lemma mem_bfsOrder_iff_reachable {n d : ℕ} (s : PermTuple n d) (u v : Fin n) :
    v ∈ bfsOrder s u ↔ Reachable s u v := by
  constructor
  · intro hv
    exact bfsQueueAux_reachable s u n 0 [u] (fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx; exact .refl) v hv
  · intro h
    induction h with
    | refl => exact bfsOrder_mem_self s u
    | tail _ hstep ih =>
      rcases hstep with ⟨i, rfl⟩
      exact bfsOrder_closed s u _ ih i

def SameComp {n d : ℕ} (s : PermTuple n d) (u v : Fin n) : Prop :=
  v ∈ bfsOrder s u

lemma sameComp_refl {n d : ℕ} (s : PermTuple n d) (u : Fin n) : SameComp s u u :=
  bfsOrder_mem_self s u

lemma sameComp_symm {n d : ℕ} (s : PermTuple n d) {u v : Fin n} (h : SameComp s u v) :
    SameComp s v u := by
  rw [SameComp, mem_bfsOrder_iff_reachable] at h ⊢
  exact reachable_symm s h

lemma sameComp_trans {n d : ℕ} (s : PermTuple n d) {u v w : Fin n}
    (h1 : SameComp s u v) (h2 : SameComp s v w) : SameComp s u w := by
  rw [SameComp, mem_bfsOrder_iff_reachable] at h1 h2 ⊢
  exact h1.trans h2

def bfsKey {n d : ℕ} (s : PermTuple n d) (r : Fin n) : List ℕ :=
  let phi := bfsOrder s r
  phi.length :: ((List.finRange d).flatMap fun i =>
    phi.map fun u => phi.idxOf (s i u))

lemma list_idxOf_map_injective {α β : Type*} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    {f : α → β} (hf : Function.Injective f) (l : List α) (x : α) :
    (l.map f).idxOf (f x) = l.idxOf x := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.idxOf_cons]
    by_cases h : a = x
    · subst h; simp
    · have hne : f a ≠ f x := fun heq => h (hf heq)
      simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr hne, ih]

lemma bfsExpand_conj {n d : ℕ} (s : PermTuple n d) (p : Equiv.Perm (Fin n))
    (u : Fin n) (phi : List (Fin n)) :
    bfsExpand (fun i => p * s i * p⁻¹) (p u) (phi.map p) = (bfsExpand s u phi).map p := by
  unfold bfsExpand
  generalize List.finRange d = l
  induction l generalizing phi with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldl_cons]
    have hact : (p * s i * p⁻¹) (p u) = p (s i u) := by
      simp [Equiv.Perm.mul_apply]
    rw [hact]
    have hmem : p (s i u) ∈ phi.map p ↔ s i u ∈ phi := by
      simp [p.injective.eq_iff]
    by_cases h : s i u ∈ phi
    · simp only [h, hmem.mpr h, ↓reduceIte]
      exact ih phi
    · have h' : p (s i u) ∉ phi.map p := fun hm => h (hmem.mp hm)
      simp only [h, h', ↓reduceIte]
      have hmap : phi.map p ++ [p (s i u)] = (phi ++ [s i u]).map p := by simp
      rw [hmap]
      exact ih (phi ++ [s i u])

lemma bfsQueueAux_conj {n d : ℕ} (s : PermTuple n d) (p : Equiv.Perm (Fin n))
    (fuel q : ℕ) (phi : List (Fin n)) :
    bfsQueueAux (fun i => p * s i * p⁻¹) fuel q (phi.map p) =
      (bfsQueueAux s fuel q phi).map p := by
  induction fuel generalizing q phi with
  | zero => rfl
  | succ fuel ih =>
    unfold bfsQueueAux
    simp only [List.length_map]
    split_ifs with h
    · rw [List.getElem_map, bfsExpand_conj]
      exact ih (q + 1) (bfsExpand s phi[q] phi)
    · exact ih q phi

lemma bfsOrder_conj {n d : ℕ} (s : PermTuple n d) (p : Equiv.Perm (Fin n)) (r : Fin n) :
    bfsOrder (fun i => p * s i * p⁻¹) (p r) = (bfsOrder s r).map p := by
  simpa [bfsOrder] using bfsQueueAux_conj s p n 0 [r]

lemma bfsKey_conj {n d : ℕ} (s : PermTuple n d) (p : Equiv.Perm (Fin n)) (r : Fin n) :
    bfsKey (fun i => p * s i * p⁻¹) (p r) = bfsKey s r := by
  unfold bfsKey
  rw [bfsOrder_conj]
  simp only [List.length_map, List.map_map, List.cons.injEq, true_and]
  congr 1
  funext i
  congr 1
  funext u
  have hact : (p * s i * p⁻¹) (p u) = p (s i u) := by simp [Equiv.Perm.mul_apply]
  simp only [Function.comp_apply, hact]
  exact list_idxOf_map_injective p.injective (bfsOrder s r) (s i u)

def selectStep {n d : ℕ} (s : PermTuple n d) (placed : List (Fin n))
    (best : Option (Fin n)) (r : Fin n) : Option (Fin n) :=
  if r ∈ placed then best
  else match best with
    | none => some r
    | some b => if listLt (bfsKey s r) (bfsKey s b) then some r else some b

def selectBestRoot {n d : ℕ} (s : PermTuple n d) (placed : List (Fin n)) : Option (Fin n) :=
  (List.finRange n).foldl (selectStep s placed) none

lemma selectBestRoot_foldl_spec {n d : ℕ} (s : PermTuple n d) (placed : List (Fin n))
    (l : List (Fin n)) (init : Option (Fin n))
    (hinit : ∀ b, init = some b → b ∉ placed) :
    let res := l.foldl (selectStep s placed) init
    (res = none ↔ init = none ∧ ∀ r ∈ l, r ∈ placed) ∧
    (∀ b, res = some b → b ∉ placed ∧
      (∀ b0, init = some b0 → listLt (bfsKey s b0) (bfsKey s b) = false) ∧
      (∀ r ∈ l, r ∉ placed → listLt (bfsKey s r) (bfsKey s b) = false)) := by
  induction l generalizing init with
  | nil =>
    refine ⟨by simp, fun b hb => ⟨hinit b hb, fun b0 hb0 => ?_, fun _ hr => by simp at hr⟩⟩
    rw [hb0] at hb; injection hb with h; subst h; exact listLt_irrefl _
  | cons a l ih =>
    simp only [List.foldl_cons]
    have hnext : ∀ b, selectStep s placed init a = some b → b ∉ placed := by
      intro b hb
      unfold selectStep at hb
      by_cases ha : a ∈ placed
      · simp only [ha, ↓reduceIte] at hb; exact hinit b hb
      · simp only [ha, ↓reduceIte] at hb
        cases init with
        | none => injection hb with h; subst h; exact ha
        | some b0 =>
          simp only at hb
          split_ifs at hb
          · injection hb with h; subst h; exact ha
          · injection hb with h; subst h; exact hinit b0 rfl
    rcases ih (selectStep s placed init a) hnext with ⟨hnone, hsome⟩
    constructor
    · rw [hnone]
      unfold selectStep
      by_cases ha : a ∈ placed
      · simp [ha]
      · simp only [ha, ↓reduceIte, List.mem_cons, forall_eq_or_imp, false_and, and_false, iff_false,
          not_and]
        intro h1 _
        cases init with
        | none => simp at h1
        | some b0 =>
          simp only at h1
          cases hlt : listLt (bfsKey s a) (bfsKey s b0) <;> simp [hlt] at h1
    · intro b hb
      rcases hsome b hb with ⟨hb_not, hle_next, hle_l⟩
      refine ⟨hb_not, ?_, ?_⟩
      · intro b0 hb0
        by_cases ha : a ∈ placed
        · exact hle_next b0 (by simp [selectStep, ha, hb0])
        · by_cases hlt : listLt (bfsKey s a) (bfsKey s b0) = true
          · have hnext_a : selectStep s placed init a = some a := by simp [selectStep, ha, hb0, hlt]
            have ha_le := hle_next a hnext_a
            cases hcb : listLt (bfsKey s b0) (bfsKey s b) with
            | false => rfl
            | true =>
              have := listLt_trans hlt hcb
              rw [ha_le] at this; exact absurd this D
          · have hnext_b0 : selectStep s placed init a = some b0 := by simp [selectStep, ha, hb0, hlt]
            exact hle_next b0 hnext_b0
      · intro r hr hr_not
        rcases List.mem_cons.mp hr with rfl | hr'
        · cases hinit_eq : init with
          | none =>
            have hnext_r : selectStep s placed init r = some r := by simp [selectStep, hr_not, hinit_eq]
            exact hle_next r hnext_r
          | some b0 =>
            by_cases hlt : listLt (bfsKey s r) (bfsKey s b0) = true
            · have hnext_r : selectStep s placed init r = some r := by simp [selectStep, hr_not, hinit_eq, hlt]
              exact hle_next r hnext_r
            · have hnext_b0 : selectStep s placed init r = some b0 := by simp [selectStep, hr_not, hinit_eq, hlt]
              have hb0_le := hle_next b0 hnext_b0
              cases hrb : listLt (bfsKey s r) (bfsKey s b) with
              | false => rfl
              | true =>
                rcases listLt_trichotomy (bfsKey s r) (bfsKey s b0) with h1 | h1 | h1
                · exact absurd h1 hlt
                · rw [h1] at hrb; rw [hb0_le] at hrb; exact absurd hrb D
                · have := listLt_trans h1 hrb
                  rw [hb0_le] at this; exact absurd this D
        · exact hle_l r hr' hr_not

lemma selectBestRoot_none_iff {n d : ℕ} (s : PermTuple n d) (placed : List (Fin n)) :
    selectBestRoot s placed = none ↔ ∀ r : Fin n, r ∈ placed := by
  have h := (selectBestRoot_foldl_spec s placed (List.finRange n) none (by simp)).1
  simpa [selectBestRoot] using h

lemma selectBestRoot_some {n d : ℕ} (s : PermTuple n d) (placed : List (Fin n)) {b : Fin n}
    (hb : selectBestRoot s placed = some b) :
    b ∉ placed ∧ ∀ r : Fin n, r ∉ placed → listLt (bfsKey s r) (bfsKey s b) = false := by
  have h := (selectBestRoot_foldl_spec s placed (List.finRange n) none (by simp)).2 b hb
  exact ⟨h.1, fun r hr => h.2.2 r (List.mem_finRange r) hr⟩

def canonPhiAux {n d : ℕ} (s : PermTuple n d) : ℕ → List (Fin n) → List (Fin n)
  | 0, acc => acc
  | fuel + 1, acc =>
    match selectBestRoot s acc with
    | none => acc
    | some r => canonPhiAux s fuel (acc ++ bfsOrder s r)

def canonPhi {n d : ℕ} (s : PermTuple n d) : List (Fin n) :=
  canonPhiAux s n []

def CompClosed {n d : ℕ} (s : PermTuple n d) (acc : List (Fin n)) : Prop :=
  ∀ u ∈ acc, ∀ v, SameComp s u v → v ∈ acc

lemma canonPhiAux_perm {n d : ℕ} (s : PermTuple n d) (fuel : ℕ) (acc : List (Fin n))
    (hnd : acc.Nodup) (hcl : CompClosed s acc) (hfuel : n ≤ acc.length + fuel) :
    (canonPhiAux s fuel acc).Nodup ∧ (canonPhiAux s fuel acc).length = n := by
  induction fuel generalizing acc with
  | zero =>
    simp only [canonPhiAux]
    have hle : acc.length ≤ n := by simpa using hnd.length_le_card
    exact ⟨hnd, by omega⟩
  | succ fuel ih =>
    unfold canonPhiAux
    cases hsel : selectBestRoot s acc with
    | none =>
      have hall : ∀ r : Fin n, r ∈ acc := (selectBestRoot_none_iff s acc).mp hsel
      have hcard : acc.toFinset = Finset.univ := by
        ext r; simp [hall r]
      have hlen : acc.length = n := by
        rw [← List.toFinset_card_of_nodup hnd, hcard]
        simp
      exact ⟨hnd, hlen⟩
    | some r =>
      have hr : r ∉ acc := (selectBestRoot_some s acc hsel).1
      have hdisj : ∀ x ∈ acc, ∀ y ∈ bfsOrder s r, x ≠ y := by
        intro x hx y hy hxy
        subst hxy
        exact hr (hcl x hx r (sameComp_symm s hy))
      have hnd' : (acc ++ bfsOrder s r).Nodup :=
        List.nodup_append.mpr ⟨hnd, bfsOrder_nodup s r, hdisj⟩
      have hcl' : CompClosed s (acc ++ bfsOrder s r) := by
        intro u hu v huv
        rcases List.mem_append.mp hu with hu1 | hu2
        · exact List.mem_append_left _ (hcl u hu1 v huv)
        · exact List.mem_append_right _ (sameComp_trans s hu2 huv)
      have hpos : 1 ≤ (bfsOrder s r).length := by
        have hmem := bfsOrder_mem_self s r
        cases hord : bfsOrder s r with
        | nil => rw [hord] at hmem; simp at hmem
        | cons _ _ => simp
      exact ih (acc ++ bfsOrder s r) hnd' hcl' (by simp only [List.length_append]; omega)

lemma canonPhi_nodup {n d : ℕ} (s : PermTuple n d) : (canonPhi s).Nodup :=
  (canonPhiAux_perm s n [] List.nodup_nil (fun _ h => by simp at h) (by simp)).1

lemma canonPhi_length {n d : ℕ} (s : PermTuple n d) : (canonPhi s).length = n :=
  (canonPhiAux_perm s n [] List.nodup_nil (fun _ h => by simp at h) (by simp)).2

noncomputable def canonEquiv {n d : ℕ} (s : PermTuple n d) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun idx : Fin n => (canonPhi s)[idx.val]'(by rw [canonPhi_length]; exact idx.isLt))
    (by
      have hinj : Function.Injective
          (fun idx : Fin n => (canonPhi s)[idx.val]'(by rw [canonPhi_length]; exact idx.isLt)) := by
        intro a b hab
        have := (List.Nodup.getElem_inj_iff (canonPhi_nodup s)).mp hab
        exact Fin.ext this
      exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩)

noncomputable def canonTuple {n d : ℕ} (s : PermTuple n d) : PermTuple n d :=
  fun i => (canonEquiv s).symm * s i * canonEquiv s

lemma simConj_canon {n d : ℕ} (s : PermTuple n d) : SimConj s (canonTuple s) :=
  ⟨(canonEquiv s).symm, fun _ => rfl⟩

lemma canonTuple_val {n d : ℕ} (s : PermTuple n d) (i : Fin d) (idx : Fin n) :
    ((canonTuple s) i idx).val =
      (canonPhi s).idxOf (s i ((canonPhi s)[idx.val]'(by rw [canonPhi_length]; exact idx.isLt))) := by
  set y := (canonTuple s) i idx
  have hy : (canonPhi s)[y.val]'(by rw [canonPhi_length]; exact y.isLt) =
      s i ((canonPhi s)[idx.val]'(by rw [canonPhi_length]; exact idx.isLt)) := by
    have h1 : canonEquiv s y = s i (canonEquiv s idx) := by
      simp [y, canonTuple, Equiv.Perm.mul_apply]
    exact h1
  rw [← hy]
  exact (List.Nodup.idxOf_getElem (canonPhi_nodup s) y.val _).symm

lemma bfsKey_eq_imp_same_action {n d : ℕ} {s t : PermTuple n d} {rs rt : Fin n}
    (hkey : bfsKey s rs = bfsKey t rt) :
    (bfsOrder s rs).length = (bfsOrder t rt).length ∧
    ∀ (i : Fin d) (j : ℕ) (hj : j < (bfsOrder s rs).length),
      (bfsOrder s rs).idxOf (s i (bfsOrder s rs)[j]) =
        (bfsOrder t rt).idxOf (t i ((bfsOrder t rt)[j]'(by
          have hl : (bfsOrder s rs).length = (bfsOrder t rt).length := by
            unfold bfsKey at hkey; exact (List.cons.inj hkey).1
          omega))) := by
  unfold bfsKey at hkey
  have hcons := List.cons.inj hkey
  have hlen : (bfsOrder s rs).length = (bfsOrder t rt).length := hcons.1
  refine ⟨hlen, fun i j hj => ?_⟩
  have hflat := hcons.2
  set ms := (bfsOrder s rs).length
  have hget1 := list_flatMap_getElem_const (List.finRange d)
    (fun k => (bfsOrder s rs).map fun u => (bfsOrder s rs).idxOf (s k u)) ms
    (fun _ _ => by simp [ms]) i.val j (by simp) hj
  have hget2 := list_flatMap_getElem_const (List.finRange d)
    (fun k => (bfsOrder t rt).map fun u => (bfsOrder t rt).idxOf (t k u)) ms
    (fun _ _ => by simp [ms, hlen]) i.val j (by simp) hj
  have heq : ((List.finRange d).flatMap fun k =>
        (bfsOrder s rs).map fun u => (bfsOrder s rs).idxOf (s k u))[i.val * ms + j]'(by
          rw [list_flatMap_length_const _ _ ms (fun _ _ => by simp [ms]), List.length_finRange]
          have h1 : (i.val + 1) * ms ≤ d * ms := Nat.mul_le_mul_right ms i.isLt
          rw [add_mul, one_mul] at h1; omega) =
      ((List.finRange d).flatMap fun k =>
        (bfsOrder t rt).map fun u => (bfsOrder t rt).idxOf (t k u))[i.val * ms + j]'(by
          rw [list_flatMap_length_const _ _ ms (fun _ _ => by simp [ms, hlen]), List.length_finRange]
          have h1 : (i.val + 1) * ms ≤ d * ms := Nat.mul_le_mul_right ms i.isLt
          rw [add_mul, one_mul] at h1; omega) := by
    simp only [hflat]
  rw [hget1, hget2] at heq
  simpa [List.getElem_finRange] using heq

lemma list_idxOf_append_left {α : Type*} [BEq α] [LawfulBEq α] {l1 l2 : List α} {x : α}
    (hx : x ∈ l1) : (l1 ++ l2).idxOf x = l1.idxOf x := by
  induction l1 with
  | nil => simp at hx
  | cons a l1 ih =>
    simp only [List.cons_append, List.idxOf_cons]
    by_cases h : a = x
    · subst h; simp
    · simp only [beq_eq_false_iff_ne.mpr h, cond_false]
      have hx' : x ∈ l1 := by
        rcases List.mem_cons.mp hx with rfl | h'
        · exact absurd rfl h
        · exact h'
      rw [ih hx']

lemma list_idxOf_append_right {α : Type*} [BEq α] [LawfulBEq α] {l1 l2 : List α} {x : α}
    (hx : x ∉ l1) : (l1 ++ l2).idxOf x = l1.length + l2.idxOf x := by
  induction l1 with
  | nil => simp
  | cons a l1 ih =>
    have hne : a ≠ x := fun h => hx (h ▸ List.mem_cons_self)
    have hx' : x ∉ l1 := fun h => hx (List.mem_cons_of_mem a h)
    simp only [List.cons_append, List.idxOf_cons, beq_eq_false_iff_ne.mpr hne, cond_false,
      List.length_cons]
    rw [ih hx']
    omega

lemma exists_aut_of_iso_orbits {n d : ℕ} (s : PermTuple n d) (r1 r2 : Fin n)
    (hkey : bfsKey s r1 = bfsKey s r2) :
    ∃ τ : Equiv.Perm (Fin n),
      (∀ i, τ * s i * τ⁻¹ = s i) ∧
      (∀ v, v ∉ bfsOrder s r1 → v ∉ bfsOrder s r2 → τ v = v) ∧
      (∀ (j : ℕ) (hj : j < (bfsOrder s r1).length),
        τ (bfsOrder s r1)[j] = (bfsOrder s r2)[j]'(by
          have := (bfsKey_eq_imp_same_action hkey).1; omega)) := by
  rcases bfsKey_eq_imp_same_action hkey with ⟨hlen, hact⟩
  set l1 := bfsOrder s r1
  set l2 := bfsOrder s r2
  have hnd1 : l1.Nodup := bfsOrder_nodup s r1
  have hnd2 : l2.Nodup := bfsOrder_nodup s r2
  have hcl1 : ∀ u ∈ l1, ∀ i, s i u ∈ l1 := bfsOrder_closed s r1
  have hcl2 : ∀ u ∈ l2, ∀ i, s i u ∈ l2 := bfsOrder_closed s r2
  by_cases hsame : r2 ∈ l1
  · -- Same orbit: l1 and l2 have identical membership!
    have hmem_iff : ∀ v, v ∈ l1 ↔ v ∈ l2 := by
      intro v
      constructor
      · intro hv; exact sameComp_trans s (sameComp_symm s hsame) hv
      · intro hv; exact sameComp_trans s hsame hv
    let f : Fin n → Fin n := fun v =>
      if hv : v ∈ l1 then
        l2[l1.idxOf v]'(by rw [← hlen]; exact List.idxOf_lt_length_of_mem hv)
      else v
    let g : Fin n → Fin n := fun v =>
      if hv : v ∈ l2 then
        l1[l2.idxOf v]'(by rw [hlen]; exact List.idxOf_lt_length_of_mem hv)
      else v
    have hfg : Function.LeftInverse g f := by
      intro v
      by_cases hv : v ∈ l1
      · have hlt : l1.idxOf v < l2.length := by rw [← hlen]; exact List.idxOf_lt_length_of_mem hv
        have hfv : f v = l2[l1.idxOf v]'hlt := dif_pos hv
        have hfv_mem : f v ∈ l2 := hfv ▸ List.getElem_mem hlt
        dsimp only [g]
        rw [dif_pos hfv_mem]
        have hidx : l2.idxOf (f v) = l1.idxOf v := by rw [hfv]; exact hnd2.idxOf_getElem _ _
        simp_rw [hidx]
        exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hv)
      · have hv2 : v ∉ l2 := fun h => hv ((hmem_iff v).mpr h)
        simp [f, g, hv, hv2]
    have hgf : Function.RightInverse g f := by
      intro v
      by_cases hv : v ∈ l2
      · have hlt : l2.idxOf v < l1.length := by rw [hlen]; exact List.idxOf_lt_length_of_mem hv
        have hgv : g v = l1[l2.idxOf v]'hlt := dif_pos hv
        have hgv_mem : g v ∈ l1 := hgv ▸ List.getElem_mem hlt
        dsimp only [f]
        rw [dif_pos hgv_mem]
        have hidx : l1.idxOf (g v) = l2.idxOf v := by rw [hgv]; exact hnd1.idxOf_getElem _ _
        simp_rw [hidx]
        exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hv)
      · have hv1 : v ∉ l1 := fun h => hv ((hmem_iff v).mp h)
        simp [f, g, hv, hv1]
    let τ : Equiv.Perm (Fin n) := ⟨f, g, hfg, hgf⟩
    refine ⟨τ, ?_, ?_, ?_⟩
    · intro i
      apply Equiv.Perm.ext
      intro w
      suffices hcomm : ∀ v, τ (s i v) = s i (τ v) by
        have := hcomm (τ⁻¹ w)
        simpa [Equiv.Perm.mul_apply] using this
      intro v
      by_cases hv : v ∈ l1
      · set j := l1.idxOf v
        have hj : j < l1.length := List.idxOf_lt_length_of_mem hv
        have hvj : l1[j]'hj = v := List.getElem_idxOf hj
        have hsv_mem : s i v ∈ l1 := hcl1 v hv i
        have hτv : τ v = l2[j]'(by omega) := dif_pos hv
        have hτsv : τ (s i v) = l2[l1.idxOf (s i v)]'(by
          rw [← hlen]; exact List.idxOf_lt_length_of_mem hsv_mem) := dif_pos hsv_mem
        rw [hτv, hτsv]
        have hidx : l1.idxOf (s i v) = l2.idxOf (s i (l2[j]'(by omega))) := by
          have := hact i j hj
          change l1.idxOf (s i l1[j]) = l2.idxOf (s i (l2[j]'(by omega))) at this
          rwa [hvj] at this
        simp_rw [hidx]
        exact List.getElem_idxOf (List.idxOf_lt_length_of_mem (hcl2 _ (List.getElem_mem _) i))
      · have hsv : s i v ∉ l1 := by
          intro hmem
          have := sameComp_symm s (show SameComp s v (s i v) from
            (mem_bfsOrder_iff_reachable s v (s i v)).mpr (.single ⟨i, rfl⟩))
          exact hv (sameComp_trans s hmem this)
        simp [τ, f, hv, hsv]
    · intro v hv1 _
      exact dif_neg hv1
    · intro j hj
      have hmem : l1[j] ∈ l1 := List.getElem_mem hj
      change f l1[j] = l2[j]'(by omega)
      dsimp only [f]
      rw [dif_pos hmem]
      have hidx : l1.idxOf l1[j] = j := hnd1.idxOf_getElem j hj
      simp_rw [hidx]
  · -- Disjoint orbits: l1 and l2 are disjoint, swap them via an involution!
    have hdisj : ∀ v, v ∈ l1 → v ∉ l2 := by
      intro v hv1 hv2
      exact hsame (sameComp_trans s hv1 (sameComp_symm s hv2))
    let f : Fin n → Fin n := fun v =>
      if hv1 : v ∈ l1 then
        l2[l1.idxOf v]'(by rw [← hlen]; exact List.idxOf_lt_length_of_mem hv1)
      else if hv2 : v ∈ l2 then
        l1[l2.idxOf v]'(by rw [hlen]; exact List.idxOf_lt_length_of_mem hv2)
      else v
    have hinv : Function.Involutive f := by
      intro v
      by_cases hv1 : v ∈ l1
      · have hlt : l1.idxOf v < l2.length := by rw [← hlen]; exact List.idxOf_lt_length_of_mem hv1
        have hfv : f v = l2[l1.idxOf v]'hlt := dif_pos hv1
        have hfv2 : f v ∈ l2 := hfv ▸ List.getElem_mem hlt
        have hfv1 : f v ∉ l1 := fun h => hdisj _ h hfv2
        have hstep : f (f v) = l1[l2.idxOf (f v)]'(by rw [hlen]; exact List.idxOf_lt_length_of_mem hfv2) := by
          simp [f, hfv1, hfv2]
        rw [hstep]
        have hidx : l2.idxOf (f v) = l1.idxOf v := by rw [hfv]; exact hnd2.idxOf_getElem _ _
        simp_rw [hidx]
        exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hv1)
      · by_cases hv2 : v ∈ l2
        · have hlt : l2.idxOf v < l1.length := by rw [hlen]; exact List.idxOf_lt_length_of_mem hv2
          have hfv : f v = l1[l2.idxOf v]'hlt := by simp [f, hv1, hv2]
          have hfv1 : f v ∈ l1 := hfv ▸ List.getElem_mem hlt
          have hstep : f (f v) = l2[l1.idxOf (f v)]'(by rw [← hlen]; exact List.idxOf_lt_length_of_mem hfv1) := by
            simp [f, hfv1]
          rw [hstep]
          have hidx : l1.idxOf (f v) = l2.idxOf v := by rw [hfv]; exact hnd1.idxOf_getElem _ _
          simp_rw [hidx]
          exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hv2)
        · simp [f, hv1, hv2]
    let τ : Equiv.Perm (Fin n) := hinv.toPerm f
    refine ⟨τ, ?_, ?_, ?_⟩
    · intro i
      apply Equiv.Perm.ext
      intro w
      suffices hcomm : ∀ v, τ (s i v) = s i (τ v) by
        have := hcomm (τ⁻¹ w)
        simpa [Equiv.Perm.mul_apply] using this
      intro v
      by_cases hv1 : v ∈ l1
      · set j := l1.idxOf v
        have hj : j < l1.length := List.idxOf_lt_length_of_mem hv1
        have hvj : l1[j]'hj = v := List.getElem_idxOf hj
        have hsv_mem : s i v ∈ l1 := hcl1 v hv1 i
        have hτv : τ v = l2[j]'(by omega) := by simp [τ, f, hv1, j]
        have hτsv : τ (s i v) = l2[l1.idxOf (s i v)]'(by
          rw [← hlen]; exact List.idxOf_lt_length_of_mem hsv_mem) := by simp [τ, f, hsv_mem]
        rw [hτv, hτsv]
        have hidx : l1.idxOf (s i v) = l2.idxOf (s i (l2[j]'(by omega))) := by
          have := hact i j hj
          change l1.idxOf (s i l1[j]) = l2.idxOf (s i (l2[j]'(by omega))) at this
          rwa [hvj] at this
        simp_rw [hidx]
        exact List.getElem_idxOf (List.idxOf_lt_length_of_mem (hcl2 _ (List.getElem_mem _) i))
      · by_cases hv2 : v ∈ l2
        · set j := l2.idxOf v
          have hj : j < l2.length := List.idxOf_lt_length_of_mem hv2
          have hvj : l2[j]'hj = v := List.getElem_idxOf hj
          have hsv_mem : s i v ∈ l2 := hcl2 v hv2 i
          have hsv1 : s i v ∉ l1 := fun h => hdisj _ h hsv_mem
          have hτv : τ v = l1[j]'(by omega) := by simp [τ, f, hv1, hv2, j]
          have hτsv : τ (s i v) = l1[l2.idxOf (s i v)]'(by
            rw [hlen]; exact List.idxOf_lt_length_of_mem hsv_mem) := by simp [τ, f, hsv1, hsv_mem]
          rw [hτv, hτsv]
          have hidx : l2.idxOf (s i v) = l1.idxOf (s i (l1[j]'(by omega))) := by
            have := (hact i j (by omega)).symm
            change l2.idxOf (s i l2[j]) = l1.idxOf (s i (l1[j]'(by omega))) at this
            rwa [hvj] at this
          simp_rw [hidx]
          exact List.getElem_idxOf (List.idxOf_lt_length_of_mem (hcl1 _ (List.getElem_mem _) i))
        · have hsv1 : s i v ∉ l1 := by
            intro hmem
            have := sameComp_symm s (show SameComp s v (s i v) from
              (mem_bfsOrder_iff_reachable s v (s i v)).mpr (.single ⟨i, rfl⟩))
            exact hv1 (sameComp_trans s hmem this)
          have hsv2 : s i v ∉ l2 := by
            intro hmem
            have := sameComp_symm s (show SameComp s v (s i v) from
              (mem_bfsOrder_iff_reachable s v (s i v)).mpr (.single ⟨i, rfl⟩))
            exact hv2 (sameComp_trans s hmem this)
          simp [τ, f, hv1, hv2, hsv1, hsv2]
    · intro v hv1 hv2
      change v ∉ l1 at hv1
      change v ∉ l2 at hv2
      simp [τ, f, hv1, hv2]
    · intro j hj
      have hmem : l1[j] ∈ l1 := List.getElem_mem hj
      change f l1[j] = l2[j]'(by omega)
      dsimp only [f]
      rw [dif_pos hmem]
      have hidx : l1.idxOf l1[j] = j := hnd1.idxOf_getElem j hj
      simp_rw [hidx]

lemma canonPhiAux_conj_action {n d : ℕ} (s t : PermTuple n d) (fuel : ℕ)
    (acc_s acc_t : List (Fin n))
    (hnd_s : acc_s.Nodup) (hnd_t : acc_t.Nodup)
    (hcl_s : CompClosed s acc_s) (hcl_t : CompClosed t acc_t)
    (hconj : ∃ q : Equiv.Perm (Fin n),
      (∀ i, t i = q * s i * q⁻¹) ∧ (∀ v, v ∈ acc_s ↔ q v ∈ acc_t))
    (hlen : acc_s.length = acc_t.length)
    (hact : ∀ (i : Fin d) (j : ℕ) (hj : j < acc_s.length) (hj' : j < acc_t.length),
      acc_s.idxOf (s i acc_s[j]) = acc_t.idxOf (t i acc_t[j])) :
    (canonPhiAux s fuel acc_s).length = (canonPhiAux t fuel acc_t).length ∧
    ∀ (i : Fin d) (j : ℕ) (hj : j < (canonPhiAux s fuel acc_s).length)
      (hj' : j < (canonPhiAux t fuel acc_t).length),
      (canonPhiAux s fuel acc_s).idxOf (s i (canonPhiAux s fuel acc_s)[j]) =
        (canonPhiAux t fuel acc_t).idxOf (t i (canonPhiAux t fuel acc_t)[j]) := by
  induction fuel generalizing acc_s acc_t with
  | zero => exact ⟨hlen, hact⟩
  | succ fuel ih =>
    rcases hconj with ⟨q, hqt, hqmem⟩
    have ht_eq : t = fun i => q * s i * q⁻¹ := funext hqt
    unfold canonPhiAux
    rcases Option.eq_none_or_eq_some (selectBestRoot s acc_s) with hs | ⟨rs, hs⟩
    · have hall_s : ∀ r : Fin n, r ∈ acc_s := (selectBestRoot_none_iff s acc_s).mp hs
      have hall_t : ∀ r : Fin n, r ∈ acc_t := by
        intro r
        have := (hqmem (q⁻¹ r)).mp (hall_s (q⁻¹ r))
        simpa using this
      have ht_none : selectBestRoot t acc_t = none := (selectBestRoot_none_iff t acc_t).mpr hall_t
      simp only [hs, ht_none]
      exact ⟨hlen, hact⟩
    · rcases selectBestRoot_some s acc_s hs with ⟨hrs_not, hrs_min⟩
      have hqrs_not : q rs ∉ acc_t := fun h => hrs_not ((hqmem rs).mpr h)
      rcases Option.eq_none_or_eq_some (selectBestRoot t acc_t) with ht_none | ⟨rt, ht_sel⟩
      · exact absurd ((selectBestRoot_none_iff t acc_t).mp ht_none (q rs)) hqrs_not
      · simp only [hs, ht_sel]
        rcases selectBestRoot_some t acc_t ht_sel with ⟨hrt_not, hrt_min⟩
        have hqinv_not : q⁻¹ rt ∉ acc_s := by
          intro h
          have := (hqmem (q⁻¹ rt)).mp h
          simp at this
          exact hrt_not this
        have hkey_qrs : bfsKey t (q rs) = bfsKey s rs := by
          rw [ht_eq]; exact bfsKey_conj s q rs
        have hkey_qrt : bfsKey t rt = bfsKey s (q⁻¹ rt) := by
          have := bfsKey_conj s q (q⁻¹ rt)
          rw [← ht_eq] at this
          simpa using this
        have hkey_eq : bfsKey s rs = bfsKey t rt := by
          have h1 : listLt (bfsKey t (q rs)) (bfsKey t rt) = false := hrt_min (q rs) hqrs_not
          have h2 : listLt (bfsKey s (q⁻¹ rt)) (bfsKey s rs) = false := hrs_min (q⁻¹ rt) hqinv_not
          rw [hkey_qrs] at h1
          rw [← hkey_qrt] at h2
          rcases listLt_trichotomy (bfsKey s rs) (bfsKey t rt) with hlt | heq | hgt
          · rw [hlt] at h1; exact absurd h1 D
          · exact heq
          · rw [hgt] at h2; exact absurd h2 D
        have hkey_s : bfsKey s rs = bfsKey s (q⁻¹ rt) := hkey_eq.trans hkey_qrt
        rcases exists_aut_of_iso_orbits s rs (q⁻¹ rt) hkey_s with ⟨τ, hτ_aut, hτ_fix, hτ_map⟩
        have hord_rt : bfsOrder t rt = (bfsOrder s (q⁻¹ rt)).map q := by
          have := bfsOrder_conj s q (q⁻¹ rt)
          rw [← ht_eq] at this
          simpa using this
        have hdisj_s : ∀ x ∈ acc_s, ∀ y ∈ bfsOrder s rs, x ≠ y := by
          intro x hx y hy hxy
          subst hxy
          exact hrs_not (hcl_s x hx rs (sameComp_symm s hy))
        have hdisj_s2 : ∀ x ∈ acc_s, ∀ y ∈ bfsOrder s (q⁻¹ rt), x ≠ y := by
          intro x hx y hy hxy
          subst hxy
          exact hqinv_not (hcl_s x hx (q⁻¹ rt) (sameComp_symm s hy))
        have hdisj_t : ∀ x ∈ acc_t, ∀ y ∈ bfsOrder t rt, x ≠ y := by
          intro x hx y hy hxy
          subst hxy
          exact hrt_not (hcl_t x hx rt (sameComp_symm t hy))
        have hnd_s' : (acc_s ++ bfsOrder s rs).Nodup :=
          List.nodup_append.mpr ⟨hnd_s, bfsOrder_nodup s rs, hdisj_s⟩
        have hnd_t' : (acc_t ++ bfsOrder t rt).Nodup :=
          List.nodup_append.mpr ⟨hnd_t, bfsOrder_nodup t rt, hdisj_t⟩
        have hcl_s' : CompClosed s (acc_s ++ bfsOrder s rs) := by
          intro u hu v huv
          rcases List.mem_append.mp hu with hu1 | hu2
          · exact List.mem_append_left _ (hcl_s u hu1 v huv)
          · exact List.mem_append_right _ (sameComp_trans s hu2 huv)
        have hcl_t' : CompClosed t (acc_t ++ bfsOrder t rt) := by
          intro u hu v huv
          rcases List.mem_append.mp hu with hu1 | hu2
          · exact List.mem_append_left _ (hcl_t u hu1 v huv)
          · exact List.mem_append_right _ (sameComp_trans t hu2 huv)
        rcases bfsKey_eq_imp_same_action hkey_eq with ⟨hmlen, hmact⟩
        have hlen' : (acc_s ++ bfsOrder s rs).length = (acc_t ++ bfsOrder t rt).length := by
          simp [hlen, hmlen]
        let q' : Equiv.Perm (Fin n) := q * τ
        have hq'_conj : ∀ i, t i = q' * s i * q'⁻¹ := by
          intro i
          rw [hqt i]
          simp only [q', mul_inv_rev, mul_assoc]
          have hτi : τ * s i * τ⁻¹ = s i := hτ_aut i
          calc q * (s i * q⁻¹) = q * ((τ * s i * τ⁻¹) * q⁻¹) := by rw [hτi]
            _ = q * (τ * (s i * (τ⁻¹ * q⁻¹))) := by simp [mul_assoc]
        have hτ_on_acc : ∀ v ∈ acc_s, τ v = v := fun v hv =>
          hτ_fix v (fun h => hdisj_s v hv v h rfl) (fun h => hdisj_s2 v hv v h rfl)
        have hq'_mem_fwd : ∀ v ∈ acc_s ++ bfsOrder s rs, q' v ∈ acc_t ++ bfsOrder t rt := by
          intro v hv
          rcases List.mem_append.mp hv with hv1 | hv2
          · apply List.mem_append_left
            simp only [q', Equiv.Perm.mul_apply, hτ_on_acc v hv1]
            exact (hqmem v).mp hv1
          · apply List.mem_append_right
            rcases List.getElem_of_mem hv2 with ⟨j, hj, rfl⟩
            simp only [q', Equiv.Perm.mul_apply]
            rw [hτ_map j hj, hord_rt]
            exact List.mem_map_of_mem (List.getElem_mem _)
        have hq'_mem : ∀ v, v ∈ acc_s ++ bfsOrder s rs ↔ q' v ∈ acc_t ++ bfsOrder t rt := by
          intro v
          constructor
          · exact hq'_mem_fwd v
          · intro hqv
            have hsub : (acc_s ++ bfsOrder s rs).toFinset.image q' ⊆
                (acc_t ++ bfsOrder t rt).toFinset := by
              intro w hw
              rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
              exact List.mem_toFinset.mpr (hq'_mem_fwd u (List.mem_toFinset.mp hu))
            have hcard : ((acc_s ++ bfsOrder s rs).toFinset.image q').card =
                (acc_t ++ bfsOrder t rt).toFinset.card := by
              rw [Finset.card_image_of_injective _ q'.injective,
                List.toFinset_card_of_nodup hnd_s', List.toFinset_card_of_nodup hnd_t', hlen']
            have heq_set := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
            have hmem_im : q' v ∈ (acc_s ++ bfsOrder s rs).toFinset.image q' := by
              rw [heq_set]; exact List.mem_toFinset.mpr hqv
            rcases Finset.mem_image.mp hmem_im with ⟨u, hu, huq⟩
            have huv : u = v := q'.injective huq
            subst huv
            exact List.mem_toFinset.mp hu
        have hact' : ∀ (i : Fin d) (j : ℕ) (hj : j < (acc_s ++ bfsOrder s rs).length)
            (hj' : j < (acc_t ++ bfsOrder t rt).length),
            (acc_s ++ bfsOrder s rs).idxOf (s i (acc_s ++ bfsOrder s rs)[j]) =
              (acc_t ++ bfsOrder t rt).idxOf (t i (acc_t ++ bfsOrder t rt)[j]) := by
          intro i j hj hj'
          by_cases hj1 : j < acc_s.length
          · have hj1' : j < acc_t.length := by omega
            rw [List.getElem_append_left hj1, List.getElem_append_left hj1']
            have hs_mem : s i acc_s[j] ∈ acc_s :=
              hcl_s acc_s[j] (List.getElem_mem hj1) (s i acc_s[j])
                ((mem_bfsOrder_iff_reachable s _ _).mpr (.single ⟨i, rfl⟩))
            have ht_mem : t i acc_t[j] ∈ acc_t :=
              hcl_t acc_t[j] (List.getElem_mem hj1') (t i acc_t[j])
                ((mem_bfsOrder_iff_reachable t _ _).mpr (.single ⟨i, rfl⟩))
            rw [list_idxOf_append_left hs_mem, list_idxOf_append_left ht_mem]
            exact hact i j hj1 hj1'
          · have hge_s : acc_s.length ≤ j := by omega
            have hge_t : acc_t.length ≤ j := by omega
            rw [List.getElem_append_right hge_s, List.getElem_append_right hge_t]
            set k := j - acc_s.length
            have hk_t : j - acc_t.length = k := by omega
            have hk : k < (bfsOrder s rs).length := by
              simp only [List.length_append] at hj; omega
            have hs_in : s i (bfsOrder s rs)[k] ∈ bfsOrder s rs :=
              bfsOrder_closed s rs _ (List.getElem_mem hk) i
            have hs_not : s i (bfsOrder s rs)[k] ∉ acc_s := fun h => hdisj_s _ h _ hs_in rfl
            have ht_in : t i ((bfsOrder t rt)[k]'(by omega)) ∈ bfsOrder t rt :=
              bfsOrder_closed t rt _ (List.getElem_mem _) i
            have ht_not : t i ((bfsOrder t rt)[k]'(by omega)) ∉ acc_t := fun h => hdisj_t _ h _ ht_in rfl
            simp only [hk_t]
            rw [list_idxOf_append_right hs_not, list_idxOf_append_right ht_not, hlen, hmact i k hk]
        exact ih (acc_s ++ bfsOrder s rs) (acc_t ++ bfsOrder t rt) hnd_s' hnd_t' hcl_s' hcl_t'
          ⟨q', hq'_conj, hq'_mem⟩ hlen' hact'

lemma canonTuple_eq_of_simConj {n d : ℕ} {s t : PermTuple n d} (h : SimConj s t) :
    canonTuple s = canonTuple t := by
  rcases h with ⟨p, hp⟩
  have hact := (canonPhiAux_conj_action s t n [] [] List.nodup_nil List.nodup_nil
    (fun _ hx => by simp at hx) (fun _ hx => by simp at hx)
    ⟨p, hp, fun _ => by simp⟩ rfl (fun _ _ hj => by simp at hj)).2
  funext i
  ext idx
  rw [canonTuple_val s i idx, canonTuple_val t i idx]
  exact hact i idx.val (by change idx.val < (canonPhi s).length; rw [canonPhi_length]; exact idx.isLt)
    (by change idx.val < (canonPhi t).length; rw [canonPhi_length]; exact idx.isLt)

lemma simConj_refl {n d : ℕ} (s : PermTuple n d) : SimConj s s :=
  ⟨1, fun _ => by simp⟩

lemma simConj_symm {n d : ℕ} {s t : PermTuple n d} (h : SimConj s t) : SimConj t s := by
  rcases h with ⟨p, hp⟩
  refine ⟨p⁻¹, fun i => ?_⟩
  rw [hp i]
  group

lemma simConj_trans {n d : ℕ} {s t u : PermTuple n d}
    (h1 : SimConj s t) (h2 : SimConj t u) : SimConj s u := by
  rcases h1 with ⟨p, hp⟩
  rcases h2 with ⟨q, hq⟩
  refine ⟨q * p, fun i => ?_⟩
  rw [hq i, hp i]
  group

lemma simConj_iff_canonTuple_eq {n d : ℕ} (s t : PermTuple n d) :
    SimConj s t ↔ canonTuple s = canonTuple t := by
  constructor
  · exact canonTuple_eq_of_simConj
  · intro h
    have h1 := simConj_canon s
    have h2 := simConj_canon t
    rw [h] at h1
    exact simConj_trans h1 (simConj_symm h2)

lemma canonTuple_idem {n d : ℕ} (s : PermTuple n d) :
    canonTuple (canonTuple s) = canonTuple s :=
  (canonTuple_eq_of_simConj (simConj_canon s)).symm


def rootTuple (n d : ℕ) : PermTuple n d := fun _ => 1

lemma canonTuple_root {n d : ℕ} : canonTuple (rootTuple n d) = rootTuple n d := by
  funext i
  simp only [canonTuple, rootTuple, mul_one]
  exact inv_mul_cancel (canonEquiv (rootTuple n d))

def SameCycle {n : ℕ} (σ : Equiv.Perm (Fin n)) (x y : Fin n) : Prop :=
  ∃ k : ℕ, (σ ^ k) x = y

lemma sameCycle_refl {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) : SameCycle σ x x :=
  ⟨0, rfl⟩

lemma sameCycle_trans {n : ℕ} {σ : Equiv.Perm (Fin n)} {x y z : Fin n}
    (h1 : SameCycle σ x y) (h2 : SameCycle σ y z) : SameCycle σ x z := by
  rcases h1 with ⟨k1, rfl⟩
  rcases h2 with ⟨k2, rfl⟩
  exact ⟨k2 + k1, by rw [pow_add, Equiv.Perm.mul_apply]⟩

lemma sameCycle_symm {n : ℕ} {σ : Equiv.Perm (Fin n)} {x y : Fin n}
    (h : SameCycle σ x y) : SameCycle σ y x := by
  rcases h with ⟨k, rfl⟩
  induction k generalizing x with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    have hfin : IsOfFinOrder σ := isOfFinOrder_of_finite σ
    have hpos : 0 < orderOf σ := hfin.orderOf_pos
    have hstep : SameCycle σ (σ ((σ ^ k) x)) ((σ ^ k) x) := by
      refine ⟨orderOf σ - 1, ?_⟩
      have h1 : (σ ^ (orderOf σ - 1) * σ) ((σ ^ k) x) = (σ ^ k) x := by
        rw [← pow_succ, Nat.sub_add_cancel hpos, pow_orderOf_eq_one]; rfl
      simpa [Equiv.Perm.mul_apply] using h1
    have hpow : (σ ^ (k + 1)) x = σ ((σ ^ k) x) := by
      rw [pow_succ', Equiv.Perm.mul_apply]
    rw [hpow]
    exact sameCycle_trans hstep ih

noncomputable def cycleOf {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) : Finset (Fin n) :=
  letI := Classical.decPred (SameCycle σ x)
  Finset.univ.filter (SameCycle σ x)

lemma mem_cycleOf {n : ℕ} (σ : Equiv.Perm (Fin n)) (x y : Fin n) :
    y ∈ cycleOf σ x ↔ SameCycle σ x y := by
  classical
  simp [cycleOf]

lemma cycleOf_eq_of_mem {n : ℕ} {σ : Equiv.Perm (Fin n)} {x y : Fin n}
    (h : y ∈ cycleOf σ x) : cycleOf σ y = cycleOf σ x := by
  ext z
  simp only [mem_cycleOf] at h ⊢
  exact ⟨fun hyz => sameCycle_trans h hyz, fun hxz => sameCycle_trans (sameCycle_symm h) hxz⟩

noncomputable def cycles {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Finset (Fin n)) :=
  Finset.univ.image (cycleOf σ)

noncomputable def numCycles {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (cycles σ).card

lemma numCycles_le {n : ℕ} (σ : Equiv.Perm (Fin n)) : numCycles σ ≤ n := by
  unfold numCycles cycles
  exact Finset.card_image_le.trans (by simp)

lemma cycleOf_one {n : ℕ} (x : Fin n) : cycleOf (1 : Equiv.Perm (Fin n)) x = {x} := by
  ext y
  simp only [mem_cycleOf, SameCycle, one_pow, Equiv.Perm.coe_one, id_eq, Finset.mem_singleton]
  exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨0, h.symm⟩⟩

lemma numCycles_one {n : ℕ} : numCycles (1 : Equiv.Perm (Fin n)) = n := by
  unfold numCycles cycles
  have hinj : Function.Injective (cycleOf (1 : Equiv.Perm (Fin n))) := by
    intro x y h
    have hx : x ∈ cycleOf (1 : Equiv.Perm (Fin n)) y := by
      rw [← h, cycleOf_one]; simp
    rw [cycleOf_one, Finset.mem_singleton] at hx
    exact hx
  rw [Finset.card_image_of_injective _ hinj]
  simp

lemma numCycles_eq_n_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) : numCycles σ = n ↔ σ = 1 := by
  constructor
  · intro h
    have hcard : (Finset.univ.image (cycleOf σ)).card = (Finset.univ : Finset (Fin n)).card := by
      simpa [numCycles, cycles] using h
    have hinj := Finset.injOn_of_card_image_eq hcard
    apply Equiv.Perm.ext
    intro x
    have hmem : σ x ∈ cycleOf σ x := (mem_cycleOf σ x (σ x)).mpr ⟨1, by simp⟩
    have heq : cycleOf σ (σ x) = cycleOf σ x := cycleOf_eq_of_mem hmem
    exact hinj (Finset.mem_univ (σ x)) (Finset.mem_univ x) heq
  · rintro rfl
    exact numCycles_one

lemma numCycles_conj {n : ℕ} (p σ : Equiv.Perm (Fin n)) :
    numCycles (p * σ * p⁻¹) = numCycles σ := by
  have hcyc : ∀ x : Fin n, cycleOf (p * σ * p⁻¹) (p x) = (cycleOf σ x).image p := by
    intro x
    ext y
    simp only [mem_cycleOf, SameCycle, Finset.mem_image]
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨(σ ^ k) x, ⟨k, rfl⟩, ?_⟩
      have hconj : (p * σ * p⁻¹) ^ k = p * σ ^ k * p⁻¹ := conj_pow
      rw [hconj] at hk
      simpa [Equiv.Perm.mul_apply] using hk
    · rintro ⟨z, ⟨k, rfl⟩, rfl⟩
      refine ⟨k, ?_⟩
      have hconj : (p * σ * p⁻¹) ^ k = p * σ ^ k * p⁻¹ := conj_pow
      rw [hconj]
      simp [Equiv.Perm.mul_apply]
  have him : cycles (p * σ * p⁻¹) = (cycles σ).image (Finset.image p) := by
    ext S
    simp only [cycles, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨cycleOf σ (p⁻¹ y), ⟨p⁻¹ y, rfl⟩, ?_⟩
      have := hcyc (p⁻¹ y)
      simpa using this.symm
    · rintro ⟨T, ⟨x, rfl⟩, rfl⟩
      exact ⟨p x, hcyc x⟩
  unfold numCycles
  rw [him, Finset.card_image_of_injective _ (Finset.image_injective p.injective)]

lemma numCycles_mul_swap_succ {n : ℕ} (σ : Equiv.Perm (Fin n)) (u : Fin n) (hu : σ u ≠ u) :
    numCycles (σ * Equiv.swap u (σ u)) = numCycles σ + 1 := by
  set v := σ u
  set σ' := σ * Equiv.swap u v
  have huv : u ≠ v := hu.symm
  have hσ'v : σ' v = v := by simp [σ', Equiv.Perm.mul_apply, v]
  have hσ'u : σ' u = σ v := by simp [σ', Equiv.Perm.mul_apply]
  have hσ'_other : ∀ w, w ≠ u → w ≠ v → σ' w = σ w := by
    intro w hwu hwv
    simp [σ', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hwu hwv]
  have hcyc_v : cycleOf σ' v = {v} := by
    ext y
    simp only [mem_cycleOf, SameCycle, Finset.mem_singleton]
    constructor
    · rintro ⟨k, rfl⟩
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hσ'v]
    · rintro rfl; exact ⟨0, rfl⟩
  have hcyc_u : cycleOf σ' u = (cycleOf σ u).erase v := by
    ext y
    simp only [mem_cycleOf, Finset.mem_erase, SameCycle]
    constructor
    · rintro ⟨k, rfl⟩
      induction k with
      | zero => exact ⟨huv, ⟨0, rfl⟩⟩
      | succ k ih =>
        rcases ih with ⟨hwv, ⟨m, hm⟩⟩
        set w := (σ' ^ k) u
        have hpow : (σ' ^ (k + 1)) u = σ' w := by rw [pow_succ', Equiv.Perm.mul_apply]
        rw [hpow]
        by_cases hwu : w = u
        · rw [hwu, hσ'u]
          refine ⟨?_, ⟨2, by simp [pow_two, Equiv.Perm.mul_apply, v]⟩⟩
          intro h; exact huv (σ.injective h.symm)
        · rw [hσ'_other w hwu hwv]
          refine ⟨?_, ⟨m + 1, by rw [pow_succ', Equiv.Perm.mul_apply, hm]⟩⟩
          intro h; exact hwu (σ.injective h)
    · rintro ⟨hyv, ⟨k, rfl⟩⟩
      have hdisj : ∀ m : ℕ, (σ ^ m) u = v ∨ SameCycle σ' u ((σ ^ m) u) := by
        intro m
        induction m with
        | zero => exact Or.inr ⟨0, rfl⟩
        | succ m ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          rcases ih with hmv | hm'
          · rw [hmv, ← hσ'u]
            exact Or.inr ⟨1, by simp⟩
          · by_cases hmu : (σ ^ m) u = u
            · rw [hmu]; exact Or.inl rfl
            · by_cases hmv2 : (σ ^ m) u = v
              · rw [hmv2, ← hσ'u]; exact Or.inr ⟨1, by simp⟩
              · rw [← hσ'_other _ hmu hmv2]
                exact Or.inr (sameCycle_trans hm' ⟨1, by simp⟩)
      rcases hdisj k with hkv | hsc
      · exact absurd hkv hyv
      · exact hsc
  have hcyc_other : ∀ w, w ∉ cycleOf σ u → cycleOf σ' w = cycleOf σ w := by
    intro w hw
    have hpow_eq : ∀ k, (σ' ^ k) w = (σ ^ k) w := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
        have hne_u : (σ ^ k) w ≠ u := by
          intro h
          have h1 : SameCycle σ w u := ⟨k, h⟩
          exact hw ((mem_cycleOf σ u w).mpr (sameCycle_symm h1))
        have hne_v : (σ ^ k) w ≠ v := by
          intro h
          have h1 : SameCycle σ u ((σ ^ k) w) := h ▸ ⟨1, by simp [v]⟩
          have h2 : SameCycle σ u w := sameCycle_trans h1 (sameCycle_symm ⟨k, rfl⟩)
          exact hw ((mem_cycleOf σ u w).mpr h2)
        exact hσ'_other _ hne_u hne_v
    ext y
    simp only [mem_cycleOf, SameCycle, hpow_eq]
  have hset : cycles σ' = insert {v} (insert ((cycleOf σ u).erase v) ((cycles σ).erase (cycleOf σ u))) := by
    ext S
    simp only [Finset.mem_insert, Finset.mem_erase, cycles, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨w, rfl⟩
      by_cases hw : w ∈ cycleOf σ u
      · by_cases hwv : w = v
        · left; rw [hwv, hcyc_v]
        · right; left
          have hwu : w ∈ cycleOf σ' u := by rw [hcyc_u]; exact Finset.mem_erase.mpr ⟨hwv, hw⟩
          rw [cycleOf_eq_of_mem hwu, hcyc_u]
      · right; right
        rw [hcyc_other w hw]
        refine ⟨?_, w, rfl⟩
        intro heq
        have hmem : w ∈ cycleOf σ w := (mem_cycleOf σ w w).mpr (sameCycle_refl σ w)
        rw [heq] at hmem
        exact hw hmem
    · rintro (rfl | rfl | ⟨hne, w, rfl⟩)
      · exact ⟨v, hcyc_v⟩
      · exact ⟨u, hcyc_u⟩
      · have hw : w ∉ cycleOf σ u := fun h => hne (cycleOf_eq_of_mem h)
        exact ⟨w, hcyc_other w hw⟩
  have hne1 : ({v} : Finset (Fin n)) ≠ (cycleOf σ u).erase v := by
    intro h
    have hu_in : u ∈ (cycleOf σ u).erase v :=
      Finset.mem_erase.mpr ⟨huv, (mem_cycleOf σ u u).mpr (sameCycle_refl σ u)⟩
    rw [← h, Finset.mem_singleton] at hu_in
    exact huv hu_in
  have hnot1 : ({v} : Finset (Fin n)) ∉ (cycles σ).erase (cycleOf σ u) := by
    intro h
    rcases Finset.mem_erase.mp h with ⟨hne, hmem⟩
    rcases Finset.mem_image.mp hmem with ⟨w, _, hw⟩
    have hv_in : v ∈ cycleOf σ w := by rw [hw]; simp
    have hvu : v ∈ cycleOf σ u := (mem_cycleOf σ u v).mpr ⟨1, by simp [v]⟩
    have heq : cycleOf σ w = cycleOf σ u := (cycleOf_eq_of_mem hv_in).symm.trans (cycleOf_eq_of_mem hvu)
    exact hne (hw.symm.trans heq)
  have hnot2 : (cycleOf σ u).erase v ∉ (cycles σ).erase (cycleOf σ u) := by
    intro h
    rcases Finset.mem_erase.mp h with ⟨hne, hmem⟩
    rcases Finset.mem_image.mp hmem with ⟨w, _, hw⟩
    have hu_in : u ∈ cycleOf σ w := by
      rw [hw]; exact Finset.mem_erase.mpr ⟨huv, (mem_cycleOf σ u u).mpr (sameCycle_refl σ u)⟩
    have heq : cycleOf σ w = cycleOf σ u := (cycleOf_eq_of_mem hu_in).symm
    exact hne (hw.symm.trans heq)
  have hmem_u : cycleOf σ u ∈ cycles σ := Finset.mem_image_of_mem _ (Finset.mem_univ u)
  have hpos : 1 ≤ (cycles σ).card := Finset.card_pos.mpr ⟨_, hmem_u⟩
  unfold numCycles
  rw [hset, Finset.card_insert_of_notMem (by simp [hne1, hnot1]),
    Finset.card_insert_of_notMem hnot2, Finset.card_erase_of_mem hmem_u]
  omega

noncomputable def mu {n d : ℕ} (s : PermTuple n d) : ℕ :=
  ∑ i : Fin d, (n - numCycles (s i))

lemma mu_le {n d : ℕ} (s : PermTuple n d) : mu s ≤ d * n := by
  unfold mu
  calc ∑ i : Fin d, (n - numCycles (s i))
      ≤ ∑ _i : Fin d, n := Finset.sum_le_sum (fun _ _ => Nat.sub_le n _)
    _ = d * n := by simp

lemma mu_eq_zero_iff {n d : ℕ} (s : PermTuple n d) : mu s = 0 ↔ s = rootTuple n d := by
  unfold mu
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h
    funext i
    have hi := h i (Finset.mem_univ i)
    have hle := numCycles_le (s i)
    exact (numCycles_eq_n_iff (s i)).mp (by omega)
  · rintro rfl i _
    simp [rootTuple, numCycles_one]

lemma mu_eq_of_simConj {n d : ℕ} {s t : PermTuple n d} (h : SimConj s t) : mu s = mu t := by
  rcases h with ⟨p, hp⟩
  unfold mu
  congr 1
  funext i
  rw [hp i, numCycles_conj]

def firstMoved {n d : ℕ} (t : PermTuple n d) : Option (Fin d × Fin n) :=
  ((List.finRange d).flatMap fun i => (List.finRange n).map fun u => (i, u)).find?
    (fun p => decide (t p.1 p.2 ≠ p.2))

lemma firstMoved_none_iff {n d : ℕ} (t : PermTuple n d) :
    firstMoved t = none ↔ t = rootTuple n d := by
  unfold firstMoved
  rw [List.find?_eq_none]
  constructor
  · intro h
    funext i
    apply Equiv.Perm.ext
    intro u
    have hmem : (i, u) ∈ (List.finRange d).flatMap fun j => (List.finRange n).map fun x => (j, x) := by
      simp [List.mem_flatMap, List.mem_map]
    have := h (i, u) hmem
    simpa [rootTuple] using this
  · rintro rfl p _
    simp [rootTuple]

lemma firstMoved_some_ne {n d : ℕ} {t : PermTuple n d} {i : Fin d} {u : Fin n}
    (h : firstMoved t = some (i, u)) : t i u ≠ u := by
  unfold firstMoved at h
  have := List.find?_some h
  simpa using this

noncomputable def parentTuple {n d : ℕ} (t : PermTuple n d) : Option (PermTuple n d) :=
  match firstMoved t with
  | none => none
  | some (i, u) =>
    some (canonTuple (Function.update t i (t i * Equiv.swap u (t i u))))

lemma parentTuple_none_iff {n d : ℕ} (t : PermTuple n d) :
    parentTuple t = none ↔ t = rootTuple n d := by
  unfold parentTuple
  cases h : firstMoved t with
  | none => simpa using (firstMoved_none_iff t).mp h
  | some p =>
    simp only [reduceCtorEq, false_iff]
    intro heq
    rw [heq] at h
    have := (firstMoved_none_iff (rootTuple n d)).mpr rfl
    rw [this] at h
    simp at h

lemma parentTuple_spec {n d : ℕ} {t p : PermTuple n d} (h : parentTuple t = some p) :
    canonTuple p = p ∧ mu t = mu p + 1 := by
  unfold parentTuple at h
  cases hfm : firstMoved t with
  | none => rw [hfm] at h; simp at h
  | some iu =>
    rcases iu with ⟨i, u⟩
    rw [hfm] at h
    injection h with hp
    subst hp
    have hne : t i u ≠ u := firstMoved_some_ne hfm
    set t' : PermTuple n d := Function.update t i (t i * Equiv.swap u (t i u))
    refine ⟨canonTuple_idem t', ?_⟩
    rw [← mu_eq_of_simConj (simConj_canon t')]
    unfold mu
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hsum_eq : ∑ j ∈ Finset.univ.erase i, (n - numCycles (t j)) =
        ∑ j ∈ Finset.univ.erase i, (n - numCycles (t' j)) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [t', Function.update_of_ne hji]
    rw [hsum_eq]
    have hti : t' i = t i * Equiv.swap u (t i u) := Function.update_self i _ t
    have hsucc : numCycles (t' i) = numCycles (t i) + 1 := by
      rw [hti]; exact numCycles_mul_swap_succ (t i) u hne
    have hle' : numCycles (t' i) ≤ n := numCycles_le (t' i)
    omega

abbrev Move (n d : ℕ) := Fin d × Fin n × Fin n

def movesList (n d : ℕ) : List (Move n d) :=
  (List.finRange d).flatMap fun i =>
    (List.finRange n).flatMap fun a =>
      ((List.finRange n).filter (fun b => decide (a.val < b.val))).map fun b => (i, a, b)

lemma mem_movesList_iff {n d : ℕ} (m : Move n d) :
    m ∈ movesList n d ↔ m.2.1.val < m.2.2.val := by
  rcases m with ⟨i, a, b⟩
  simp only [movesList, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
    true_and, decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨_, _, _, hlt, rfl, rfl, rfl⟩; exact hlt
  · intro hlt; exact ⟨i, a, b, hlt, rfl, rfl, rfl⟩

lemma movesList_length_le (n d : ℕ) : (movesList n d).length ≤ d * (n * n) := by
  have hsum_le : ∀ {α : Type} (l : List α) (f : α → ℕ) (c : ℕ),
      (∀ x ∈ l, f x ≤ c) → (l.map f).sum ≤ l.length * c := by
    intro _ l f c hfc
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, add_mul, one_mul]
      have h1 := hfc a (by simp)
      have h2 := ih (fun x hx => hfc x (by simp [hx]))
      omega
  unfold movesList
  have hinner : ∀ (i : Fin d) (a : Fin n),
      (((List.finRange n).filter (fun b => decide (a.val < b.val))).map fun b => (i, a, b)).length ≤ n := by
    intro i a
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  have hmid : ∀ i : Fin d,
      ((List.finRange n).flatMap fun a =>
        ((List.finRange n).filter (fun b => decide (a.val < b.val))).map fun b => (i, a, b)).length ≤ n * n := by
    intro i
    rw [List.length_flatMap]
    have := hsum_le (List.finRange n)
      (fun a : Fin n => (((List.finRange n).filter (fun b => decide (a.val < b.val))).map fun b => (i, a, b)).length)
      n (fun a _ => hinner i a)
    simpa using this
  rw [List.length_flatMap]
  have := hsum_le (List.finRange d)
    (fun i : Fin d => ((List.finRange n).flatMap fun a : Fin n =>
      ((List.finRange n).filter (fun b => decide (a.val < b.val))).map fun b => (i, a, b)).length)
    (n * n) (fun i _ => hmid i)
  simpa using this

def applyMove {n d : ℕ} (p : PermTuple n d) (m : Move n d) : PermTuple n d :=
  Function.update p m.1 (p m.1 * Equiv.swap m.2.1 m.2.2)

lemma conj_swap_eq {n : ℕ} (π : Equiv.Perm (Fin n)) (u v : Fin n) :
    π * Equiv.swap u v * π⁻¹ = Equiv.swap (π u) (π v) := by
  apply Equiv.Perm.ext
  intro x
  simp only [Equiv.Perm.mul_apply]
  by_cases h1 : x = π u
  · subst h1; simp
  · by_cases h2 : x = π v
    · subst h2; simp
    · have hu : π⁻¹ x ≠ u := fun h => h1 (by
        have h' : π (π⁻¹ x) = x := Equiv.apply_symm_apply π x
        rw [h] at h'; exact h'.symm)
      have hv : π⁻¹ x ≠ v := fun h => h2 (by
        have h' : π (π⁻¹ x) = x := Equiv.apply_symm_apply π x
        rw [h] at h'; exact h'.symm)
      rw [Equiv.swap_apply_of_ne_of_ne hu hv, Equiv.swap_apply_of_ne_of_ne h1 h2]
      simp

open Classical in
noncomputable def validChildAt {n d : ℕ} (p : PermTuple n d) (idx : ℕ) : Option (PermTuple n d) :=
  if h : idx < (movesList n d).length then
    let m := (movesList n d)[idx]
    let c := canonTuple (applyMove p m)
    if parentTuple c = some p ∧
       ∀ (j : ℕ) (hj : j < idx),
         canonTuple (applyMove p ((movesList n d)[j]'(Nat.lt_trans hj h))) ≠ c
    then some c else none
  else none

lemma validChildAt_some_iff {n d : ℕ} (p c : PermTuple n d) (idx : ℕ) :
    validChildAt p idx = some c ↔
      ∃ (h : idx < (movesList n d).length),
        canonTuple (applyMove p (movesList n d)[idx]) = c ∧
        parentTuple c = some p ∧
        ∀ (j : ℕ) (hj : j < idx),
          canonTuple (applyMove p ((movesList n d)[j]'(Nat.lt_trans hj h))) ≠ c := by
  classical
  unfold validChildAt
  constructor
  · intro hvc
    by_cases h1 : idx < (movesList n d).length
    · rw [dif_pos h1] at hvc
      dsimp only at hvc
      split_ifs at hvc with h2
      injection hvc with hc
      subst hc
      exact ⟨h1, rfl, h2.1, h2.2⟩
    · rw [dif_neg h1] at hvc; simp at hvc
  · rintro ⟨h1, rfl, hpar, hmin⟩
    rw [dif_pos h1]
    dsimp only
    rw [if_pos ⟨hpar, hmin⟩]

lemma exists_unique_validChildAt {n d : ℕ} {p c : PermTuple n d}
    (hc : canonTuple c = c) (hpar : parentTuple c = some p) :
    ∃! idx : ℕ, validChildAt p idx = some c := by
  classical
  have hex : ∃ j : ℕ, ∃ (hj : j < (movesList n d).length),
      canonTuple (applyMove p (movesList n d)[j]) = c := by
    unfold parentTuple at hpar
    cases hfm : firstMoved c with
    | none => rw [hfm] at hpar; simp at hpar
    | some iu =>
      rcases iu with ⟨i, u⟩
      rw [hfm] at hpar
      injection hpar with hp
      have hne : c i u ≠ u := firstMoved_some_ne hfm
      set v := c i u
      set t' : PermTuple n d := Function.update c i (c i * Equiv.swap u v)
      have hsim : SimConj t' p := by rw [← hp]; exact simConj_canon t'
      rcases hsim with ⟨π, hπ⟩
      have hπne : π u ≠ π v := fun h => hne (π.injective h).symm
      set a := if (π u).val < (π v).val then π u else π v
      set b := if (π u).val < (π v).val then π v else π u
      have hab : a.val < b.val := by
        have hval_ne : (π u).val ≠ (π v).val := fun h => hπne (Fin.ext h)
        by_cases hlt : (π u).val < (π v).val
        · simp [a, b, hlt]
        · simp only [a, b, hlt, ↓reduceIte]; omega
      have hswap : Equiv.swap a b = Equiv.swap (π u) (π v) := by
        by_cases hlt : (π u).val < (π v).val
        · simp [a, b, hlt]
        · simp only [a, b, hlt, ↓reduceIte]; exact Equiv.swap_comm _ _
      have hm_mem : (i, a, b) ∈ movesList n d := (mem_movesList_iff (i, a, b)).mpr hab
      rcases List.getElem_of_mem hm_mem with ⟨j, hj, hmj⟩
      refine ⟨j, hj, ?_⟩
      rw [hmj]
      have hsim_c : SimConj c (applyMove p (i, a, b)) := by
        refine ⟨π, fun k => ?_⟩
        by_cases hki : k = i
        · rcases hki with rfl
          simp only [applyMove, Function.update_self]
          rw [hπ k, hswap, ← conj_swap_eq]
          have ht'i : t' k = c k * Equiv.swap u v := Function.update_self k _ c
          rw [ht'i]
          have hsq : Equiv.swap u v * Equiv.swap u v = 1 := Equiv.swap_mul_self u v
          calc π * (c k * Equiv.swap u v) * π⁻¹ * (π * Equiv.swap u v * π⁻¹)
              = π * c k * (Equiv.swap u v * (π⁻¹ * π) * Equiv.swap u v) * π⁻¹ := by group
            _ = π * c k * (Equiv.swap u v * Equiv.swap u v) * π⁻¹ := by simp
            _ = π * c k * π⁻¹ := by rw [hsq, mul_one]
        · simp only [applyMove, Function.update_of_ne hki]
          rw [hπ k]
          simp [t', Function.update_of_ne hki]
      rw [← canonTuple_eq_of_simConj hsim_c, hc]
  let idx := Nat.find hex
  have hidx_spec := Nat.find_spec hex
  rcases hidx_spec with ⟨hidx_lt, hidx_eq⟩
  refine ⟨idx, ?_, ?_⟩
  · dsimp only
    rw [validChildAt_some_iff]
    refine ⟨hidx_lt, hidx_eq, hpar, fun j hj heq => ?_⟩
    exact Nat.find_min hex hj ⟨Nat.lt_trans hj hidx_lt, heq⟩
  · intro idx2 hvc2
    rw [validChildAt_some_iff] at hvc2
    rcases hvc2 with ⟨h2_lt, h2_eq, _, h2_min⟩
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact Nat.find_min hex hlt ⟨h2_lt, h2_eq⟩
    · exact h2_min idx hgt hidx_eq

open Classical in
noncomputable def firstMoveIdx {n d : ℕ} (par c : PermTuple n d) : ℕ :=
  if h : ∃ j : ℕ, ∃ (_ : j < (movesList n d).length),
      canonTuple (applyMove par (movesList n d)[j]) = c
  then Nat.find h
  else (movesList n d).length

open Classical in
lemma firstMoveIdx_eq_of_validChildAt {n d : ℕ} {p c : PermTuple n d} {idx : ℕ}
    (hvc : validChildAt p idx = some c) : firstMoveIdx p c = idx := by
  rw [validChildAt_some_iff] at hvc
  rcases hvc with ⟨hlt, heq, _, hmin⟩
  have hex : ∃ j : ℕ, ∃ (_ : j < (movesList n d).length),
      canonTuple (applyMove p (movesList n d)[j]) = c := ⟨idx, hlt, heq⟩
  unfold firstMoveIdx
  rw [dif_pos hex]
  have hle : Nat.find hex ≤ idx := Nat.find_min' hex ⟨hlt, heq⟩
  rcases Nat.lt_or_eq_of_le hle with hlt' | heq'
  · rcases Nat.find_spec hex with ⟨_, hfeq⟩
    exact absurd hfeq (hmin _ hlt')
  · exact heq'

inductive EulerStepRes (n d : ℕ) where
  | emit (c : PermTuple n d)
  | cont (curr' : PermTuple n d) (idx' : ℕ)
  | done

noncomputable def eulerStep {n d : ℕ} (curr : PermTuple n d) (idx : ℕ) : EulerStepRes n d :=
  if idx < (movesList n d).length then
    match validChildAt curr idx with
    | some c => .emit c
    | none => .cont curr (idx + 1)
  else
    match parentTuple curr with
    | some par => .cont par (firstMoveIdx par curr + 1)
    | none => .done

noncomputable def stepMeasure {n d : ℕ} (curr : PermTuple n d) (idx : ℕ) : ℕ :=
  mu curr * ((movesList n d).length + 1) + ((movesList n d).length - idx)

lemma stepMeasure_lt_of_cont {n d : ℕ} {curr curr' : PermTuple n d} {idx idx' : ℕ}
    (hstep : eulerStep curr idx = .cont curr' idx') :
    stepMeasure curr' idx' < stepMeasure curr idx := by
  unfold eulerStep at hstep
  split_ifs at hstep with hlt
  · cases hvc : validChildAt curr idx with
    | some c => rw [hvc] at hstep; simp at hstep
    | none =>
      rw [hvc] at hstep
      injection hstep with h1 h2
      subst h1; subst h2
      unfold stepMeasure
      omega
  · cases hpar : parentTuple curr with
    | none => rw [hpar] at hstep; simp at hstep
    | some par =>
      rw [hpar] at hstep
      injection hstep with h1 h2
      subst h1; subst h2
      have hmu := (parentTuple_spec hpar).2
      unfold stepMeasure
      have hsub1 : (movesList n d).length - (firstMoveIdx par curr + 1) ≤ (movesList n d).length :=
        Nat.sub_le _ _
      have hsub0 : (movesList n d).length - idx = 0 := by omega
      rw [hmu, add_mul, one_mul, hsub0]
      omega

lemma eulerStep_cont_inv {n d : ℕ} {curr curr' : PermTuple n d} {idx idx' : ℕ}
    (hcan : canonTuple curr = curr) (hstep : eulerStep curr idx = .cont curr' idx') :
    canonTuple curr' = curr' ∧ idx' ≤ (movesList n d).length := by
  unfold eulerStep at hstep
  split_ifs at hstep with hlt
  · cases hvc : validChildAt curr idx with
    | some c => rw [hvc] at hstep; simp at hstep
    | none =>
      rw [hvc] at hstep
      injection hstep with h1 h2
      subst h1; subst h2
      exact ⟨hcan, by omega⟩
  · cases hpar : parentTuple curr with
    | none => rw [hpar] at hstep; simp at hstep
    | some par =>
      rw [hpar] at hstep
      injection hstep with h1 h2
      subst h1; subst h2
      refine ⟨(parentTuple_spec hpar).1, ?_⟩
      rcases exists_unique_validChildAt hcan hpar with ⟨j, hj, _⟩
      rw [firstMoveIdx_eq_of_validChildAt hj]
      have hjlt := ((validChildAt_some_iff par curr j).mp hj).1
      omega

lemma stepMeasure_le (n d : ℕ) (curr : PermTuple n d) (idx : ℕ) :
    stepMeasure curr idx ≤ d * n * ((movesList n d).length + 1) + (movesList n d).length := by
  unfold stepMeasure
  have h1 := Nat.mul_le_mul_right ((movesList n d).length + 1) (mu_le curr)
  have h2 : (movesList n d).length - idx ≤ (movesList n d).length := Nat.sub_le _ _
  omega

noncomputable def nextRepAux {n d : ℕ} : ℕ → PermTuple n d → ℕ → Option (PermTuple n d)
  | 0, _, _ => none
  | fuel + 1, curr, idx =>
    match eulerStep curr idx with
    | .emit c => some c
    | .done => none
    | .cont curr' idx' => nextRepAux fuel curr' idx'

lemma nextRepAux_eq_of_gt {n d : ℕ} {f1 f2 : ℕ} (curr : PermTuple n d) (idx : ℕ)
    (h1 : stepMeasure curr idx < f1) (h2 : stepMeasure curr idx < f2) :
    nextRepAux f1 curr idx = nextRepAux f2 curr idx := by
  induction f1 generalizing f2 curr idx with
  | zero => omega
  | succ f1 ih =>
    cases f2 with
    | zero => omega
    | succ f2 =>
      unfold nextRepAux
      cases hst : eulerStep curr idx with
      | emit c => rfl
      | done => rfl
      | cont curr' idx' =>
        have hlt := stepMeasure_lt_of_cont hst
        exact ih curr' idx' (by omega) (by omega)

noncomputable def nextRep {n d : ℕ} (curr : PermTuple n d) (idx : ℕ) : Option (PermTuple n d) :=
  nextRepAux (stepMeasure curr idx + 1) curr idx

lemma nextRep_unfold {n d : ℕ} (curr : PermTuple n d) (idx : ℕ) :
    nextRep curr idx =
      match eulerStep curr idx with
      | .emit c => some c
      | .done => none
      | .cont curr' idx' => nextRep curr' idx' := by
  unfold nextRep
  conv_lhs => unfold nextRepAux
  cases hst : eulerStep curr idx with
  | emit c => rfl
  | done => rfl
  | cont curr' idx' =>
    have hlt := stepMeasure_lt_of_cont hst
    exact nextRepAux_eq_of_gt curr' idx' hlt (Nat.lt_succ_self _)

def IsDescendant {n d : ℕ} (p t : PermTuple n d) : Prop :=
  Relation.ReflTransGen (fun x y => parentTuple y = some x) p t

lemma isDescendant_mu_le {n d : ℕ} {p t : PermTuple n d} (h : IsDescendant p t) :
    mu p ≤ mu t := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih =>
    have := (parentTuple_spec hstep).2
    omega

lemma isDescendant_root {n d : ℕ} (t : PermTuple n d) : IsDescendant (rootTuple n d) t := by
  suffices ∀ k, ∀ s : PermTuple n d, mu s = k → IsDescendant (rootTuple n d) s from
    this (mu t) t rfl
  intro k
  induction k with
  | zero =>
    intro s hs
    rw [(mu_eq_zero_iff s).mp hs]
    exact .refl
  | succ k ih =>
    intro s hs
    cases hpar : parentTuple s with
    | none =>
      have := (parentTuple_none_iff s).mp hpar
      have := (mu_eq_zero_iff s).mpr this
      omega
    | some p =>
      have hp : mu p = k := by have := (parentTuple_spec hpar).2; omega
      exact (ih p hp).tail hpar

lemma isDescendant_unique_child {n d : ℕ} {p c1 c2 t : PermTuple n d}
    (h1 : parentTuple c1 = some p) (h2 : parentTuple c2 = some p)
    (hd1 : IsDescendant c1 t) (hd2 : IsDescendant c2 t) : c1 = c2 := by
  have hunique : ∀ k (x y t : PermTuple n d), mu t - mu x = k →
      mu x = mu y → IsDescendant x t → IsDescendant y t → x = y := by
    intro k
    induction k with
    | zero =>
      intro x y t hsub hmu hx hy
      have hxle := isDescendant_mu_le hx
      have hyle := isDescendant_mu_le hy
      have hxt : x = t := by
        rcases Relation.ReflTransGen.cases_tail hx with h | ⟨z, hxz, hzt⟩
        · exact h.symm
        · have := isDescendant_mu_le hxz
          have := (parentTuple_spec hzt).2
          omega
      have hyt : y = t := by
        rcases Relation.ReflTransGen.cases_tail hy with h | ⟨z, hyz, hzt⟩
        · exact h.symm
        · have := isDescendant_mu_le hyz
          have := (parentTuple_spec hzt).2
          omega
      exact hxt.trans hyt.symm
    | succ k ih =>
      intro x y t hsub hmu hx hy
      have hxle := isDescendant_mu_le hx
      have hyle := isDescendant_mu_le hy
      rcases Relation.ReflTransGen.cases_tail hx with h | ⟨zx, hxz, hzt⟩
      · subst h; omega
      · rcases Relation.ReflTransGen.cases_tail hy with h | ⟨zy, hyz, hzt2⟩
        · subst h; omega
        · rw [hzt] at hzt2
          injection hzt2 with hzeq
          subst hzeq
          have hmuz := (parentTuple_spec hzt).2
          exact ih x y zx (by omega) hmu hxz hyz
  have hm1 := (parentTuple_spec h1).2
  have hm2 := (parentTuple_spec h2).2
  exact hunique (mu t - mu c1) c1 c2 t rfl (by omega) hd1 hd2

noncomputable def subtreeAux {n d : ℕ} : ℕ → PermTuple n d → List (PermTuple n d)
  | 0, p => [p]
  | h + 1, p =>
    p :: ((List.range (movesList n d).length).flatMap fun idx =>
      match validChildAt p idx with
      | some c => subtreeAux h c
      | none => [])

noncomputable def subtreeChildrenFrom {n d : ℕ} (h : ℕ) (p : PermTuple n d) (idx : ℕ) :
    List (PermTuple n d) :=
  ((List.range ((movesList n d).length - idx)).map (· + idx)).flatMap fun k =>
    match validChildAt p k with
    | some c => subtreeAux h c
    | none => []

lemma subtreeChildrenFrom_eq_nil {n d : ℕ} (h : ℕ) (p : PermTuple n d) (idx : ℕ)
    (hge : (movesList n d).length ≤ idx) :
    subtreeChildrenFrom h p idx = [] := by
  unfold subtreeChildrenFrom
  have : (movesList n d).length - idx = 0 := by omega
  simp [this]

lemma subtreeChildrenFrom_step {n d : ℕ} (h : ℕ) (p : PermTuple n d) (idx : ℕ)
    (hlt : idx < (movesList n d).length) :
    subtreeChildrenFrom h p idx =
      (match validChildAt p idx with
       | some c => subtreeAux h c
       | none => []) ++ subtreeChildrenFrom h p (idx + 1) := by
  unfold subtreeChildrenFrom
  have hsub : (movesList n d).length - idx = ((movesList n d).length - (idx + 1)) + 1 := by omega
  rw [hsub]
  have hrange : (List.range (((movesList n d).length - (idx + 1)) + 1)).map (· + idx) =
      idx :: (List.range ((movesList n d).length - (idx + 1))).map (· + (idx + 1)) := by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.zero_add, List.cons.injEq, true_and]
    congr 1; funext x; dsimp; omega
  rw [hrange, List.flatMap_cons]

lemma subtreeAux_eq_cons_children {n d : ℕ} (h : ℕ) (p : PermTuple n d) :
    subtreeAux (h + 1) p = p :: subtreeChildrenFrom h p 0 := by
  unfold subtreeAux subtreeChildrenFrom
  simp

lemma subtreeAux_spec {n d : ℕ} :
    ∀ h (p : PermTuple n d), canonTuple p = p → d * n - mu p ≤ h →
      (subtreeAux h p).Nodup ∧
      ∀ t : PermTuple n d, t ∈ subtreeAux h p ↔ (canonTuple t = t ∧ IsDescendant p t) := by
  intro h
  induction h with
  | zero =>
    intro p hp hle
    have hmule := mu_le p
    have hmu : mu p = d * n := by omega
    refine ⟨List.nodup_singleton p, fun t => ?_⟩
    simp only [subtreeAux, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨hp, .refl⟩
    · rintro ⟨_, hdesc⟩
      rcases Relation.ReflTransGen.cases_head hdesc with heq | ⟨c, hpc, hct⟩
      · exact heq.symm
      · have h1 := (parentTuple_spec hpc).2
        have h2 := mu_le c
        omega
  | succ h ih =>
    intro p hp hle
    have hchild : ∀ idx c, validChildAt p idx = some c →
        (subtreeAux h c).Nodup ∧
        ∀ t, t ∈ subtreeAux h c ↔ (canonTuple t = t ∧ IsDescendant c t) := by
      intro idx c hvc
      rcases (validChildAt_some_iff p c idx).mp hvc with ⟨hlt, hceq, hpar, _⟩
      have hcan_c : canonTuple c = c := by rw [← hceq]; exact canonTuple_idem _
      have hmu_c := (parentTuple_spec hpar).2
      have hmu_le := mu_le c
      exact ih c hcan_c (by omega)
    have hmem : ∀ t, t ∈ subtreeAux (h + 1) p ↔ (canonTuple t = t ∧ IsDescendant p t) := by
      intro t
      simp only [subtreeAux, List.mem_cons, List.mem_flatMap, List.mem_range]
      constructor
      · rintro (rfl | ⟨idx, hidx, ht⟩)
        · exact ⟨hp, .refl⟩
        · cases hvc : validChildAt p idx with
          | none => rw [hvc] at ht; simp at ht
          | some c =>
            rw [hvc] at ht
            rcases ((hchild idx c hvc).2 t).mp ht with ⟨htc, hdesc⟩
            have hpar := ((validChildAt_some_iff p c idx).mp hvc).2.2.1
            exact ⟨htc, Relation.ReflTransGen.head hpar hdesc⟩
      · rintro ⟨htc, hdesc⟩
        rcases Relation.ReflTransGen.cases_head hdesc with heq | ⟨c, hpc, hct⟩
        · exact Or.inl heq.symm
        · right
          have hcan_c : canonTuple c = c := by
            rcases Relation.ReflTransGen.cases_head hct with h | ⟨c', hc', _⟩
            · exact h ▸ htc
            · exact (parentTuple_spec hc').1
          rcases exists_unique_validChildAt hcan_c hpc with ⟨idx, hvc, _⟩
          have hidx := ((validChildAt_some_iff p c idx).mp hvc).1
          refine ⟨idx, hidx, ?_⟩
          rw [hvc]
          exact ((hchild idx c hvc).2 t).mpr ⟨htc, hct⟩
    refine ⟨?_, hmem⟩
    unfold subtreeAux
    rw [List.nodup_cons]
    constructor
    · -- p not in any child subtree
      simp only [List.mem_flatMap, List.mem_range, not_exists, not_and]
      intro idx _ hp_in
      cases hvc : validChildAt p idx with
      | none => rw [hvc] at hp_in; simp at hp_in
      | some c =>
        rw [hvc] at hp_in
        have hdesc := (((hchild idx c hvc).2 p).mp hp_in).2
        have hpar := ((validChildAt_some_iff p c idx).mp hvc).2.2.1
        have h1 := isDescendant_mu_le hdesc
        have h2 := (parentTuple_spec hpar).2
        omega
    · -- Pairwise disjointness across indices in List.range
      rw [List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro idx _
        cases hvc : validChildAt p idx with
        | none => exact List.nodup_nil
        | some c => exact (hchild idx c hvc).1
      · apply List.Pairwise.imp_of_mem _ List.nodup_range
        intro i j _ _ hij t hti htj
        dsimp only at hti htj
        cases hvci : validChildAt p i with
        | none => rw [hvci] at hti; simp at hti
        | some ci =>
          cases hvcj : validChildAt p j with
          | none => rw [hvcj] at htj; simp at htj
          | some cj =>
            rw [hvci] at hti; rw [hvcj] at htj
            have hdi := (((hchild i ci hvci).2 t).mp hti).2
            have hdj := (((hchild j cj hvcj).2 t).mp htj).2
            have hpari := ((validChildAt_some_iff p ci i).mp hvci).2.2.1
            have hparj := ((validChildAt_some_iff p cj j).mp hvcj).2.2.1
            have hceq : ci = cj := isDescendant_unique_child hpari hparj hdi hdj
            subst hceq
            have hcan_ci : canonTuple ci = ci := by
              have h1 := ((validChildAt_some_iff p ci i).mp hvci).2.1
              rw [← h1]; exact canonTuple_idem _
            rcases exists_unique_validChildAt hcan_ci hpari with ⟨u, _, hu⟩
            exact hij ((hu i hvci).trans (hu j hvcj).symm)

inductive EulerTrace {n d : ℕ} : PermTuple n d → ℕ → List (PermTuple n d) → Prop where
  | done (curr idx) :
      nextRep curr idx = none → EulerTrace curr idx []
  | emit (curr idx c rest) :
      nextRep curr idx = some c →
      EulerTrace c 0 rest →
      EulerTrace curr idx (c :: rest)

lemma eulerTrace_of_nextRep_eq {n d : ℕ} {curr1 curr2 : PermTuple n d} {idx1 idx2 : ℕ}
    {L : List (PermTuple n d)}
    (heq : nextRep curr1 idx1 = nextRep curr2 idx2) (h : EulerTrace curr2 idx2 L) :
    EulerTrace curr1 idx1 L := by
  cases h with
  | done _ _ hnone => exact .done curr1 idx1 (heq.trans hnone)
  | emit _ _ c rest hsome hrest => exact .emit curr1 idx1 c rest (heq.trans hsome) hrest

lemma eulerTrace_subtreeChildren {n d : ℕ} :
    ∀ h (curr : PermTuple n d), canonTuple curr = curr → d * n - mu curr ≤ h + 1 →
      ∀ (k : ℕ) (idx : ℕ), idx + k = (movesList n d).length →
        ∀ after, EulerTrace curr (movesList n d).length after →
          EulerTrace curr idx (subtreeChildrenFrom h curr idx ++ after) := by
  intro h
  induction h with
  | zero =>
    intro curr hcan hle k
    induction k with
    | zero =>
      intro idx hsum after hafter
      rw [subtreeChildrenFrom_eq_nil 0 curr idx (by omega), List.nil_append]
      have : idx = (movesList n d).length := by omega
      rwa [this]
    | succ k ihk =>
      intro idx hsum after hafter
      have hlt : idx < (movesList n d).length := by omega
      rw [subtreeChildrenFrom_step 0 curr idx hlt]
      cases hvc : validChildAt curr idx with
      | none =>
        simp only [List.nil_append]
        have hstep : eulerStep curr idx = .cont curr (idx + 1) := by
          simp [eulerStep, hlt, hvc]
        have hnext : nextRep curr idx = nextRep curr (idx + 1) := by
          rw [nextRep_unfold, hstep]
        exact eulerTrace_of_nextRep_eq hnext (ihk (idx + 1) (by omega) after hafter)
      | some c =>
        simp only [subtreeAux, List.cons_append, List.nil_append]
        have hstep : eulerStep curr idx = .emit c := by
          simp [eulerStep, hlt, hvc]
        have hnext : nextRep curr idx = some c := by
          rw [nextRep_unfold, hstep]
        apply EulerTrace.emit curr idx c _ hnext
        have hpar := ((validChildAt_some_iff curr c idx).mp hvc).2.2.1
        have hmuc := (parentTuple_spec hpar).2
        have hle_c := mu_le c
        have hno_child : ∀ j, validChildAt c j = none := by
          intro j
          cases hcj : validChildAt c j with
          | none => rfl
          | some c' =>
            have hpar' := ((validChildAt_some_iff c c' j).mp hcj).2.2.1
            have h1 := (parentTuple_spec hpar').2
            have h2 := mu_le c'
            omega
        have hwalk : ∀ m (j : ℕ), j + m = (movesList n d).length →
            nextRep c j = nextRep c (movesList n d).length := by
          intro m
          induction m with
          | zero =>
            intro j hj
            have hjeq : j = (movesList n d).length := by omega
            rw [hjeq]
          | succ m ihm =>
            intro j hj
            have hjlt : j < (movesList n d).length := by omega
            rw [nextRep_unfold]
            have hs : eulerStep c j = .cont c (j + 1) := by
              simp [eulerStep, hjlt, hno_child j]
            rw [hs]
            exact ihm (j + 1) (by omega)
        have hback : nextRep c (movesList n d).length = nextRep curr (idx + 1) := by
          rw [nextRep_unfold]
          have hs : eulerStep c (movesList n d).length = .cont curr (idx + 1) := by
            simp [eulerStep, hpar, firstMoveIdx_eq_of_validChildAt hvc]
          rw [hs]
        have h0 : nextRep c 0 = nextRep curr (idx + 1) :=
          (hwalk (movesList n d).length 0 (by omega)).trans hback
        exact eulerTrace_of_nextRep_eq h0 (ihk (idx + 1) (by omega) after hafter)
  | succ h ih =>
    intro curr hcan hle k
    induction k with
    | zero =>
      intro idx hsum after hafter
      rw [subtreeChildrenFrom_eq_nil (h + 1) curr idx (by omega), List.nil_append]
      have : idx = (movesList n d).length := by omega
      rwa [this]
    | succ k ihk =>
      intro idx hsum after hafter
      have hlt : idx < (movesList n d).length := by omega
      rw [subtreeChildrenFrom_step (h + 1) curr idx hlt]
      cases hvc : validChildAt curr idx with
      | none =>
        simp only [List.nil_append]
        have hstep : eulerStep curr idx = .cont curr (idx + 1) := by
          simp [eulerStep, hlt, hvc]
        have hnext : nextRep curr idx = nextRep curr (idx + 1) := by
          rw [nextRep_unfold, hstep]
        exact eulerTrace_of_nextRep_eq hnext (ihk (idx + 1) (by omega) after hafter)
      | some c =>
        dsimp only
        rw [subtreeAux_eq_cons_children, List.cons_append, List.cons_append, List.append_assoc]
        have hstep : eulerStep curr idx = .emit c := by
          simp [eulerStep, hlt, hvc]
        have hnext : nextRep curr idx = some c := by
          rw [nextRep_unfold, hstep]
        apply EulerTrace.emit curr idx c _ hnext
        rcases (validChildAt_some_iff curr c idx).mp hvc with ⟨_, hceq, hpar, _⟩
        have hcan_c : canonTuple c = c := by rw [← hceq]; exact canonTuple_idem _
        have hmuc := (parentTuple_spec hpar).2
        have hback : nextRep c (movesList n d).length = nextRep curr (idx + 1) := by
          rw [nextRep_unfold]
          have hs : eulerStep c (movesList n d).length = .cont curr (idx + 1) := by
            simp [eulerStep, hpar, firstMoveIdx_eq_of_validChildAt hvc]
          rw [hs]
        have htail : EulerTrace c (movesList n d).length
            (subtreeChildrenFrom (h + 1) curr (idx + 1) ++ after) :=
          eulerTrace_of_nextRep_eq hback (ihk (idx + 1) (by omega) after hafter)
        exact ih c hcan_c (by omega) (movesList n d).length 0 (by omega) _ htail

noncomputable def eulerTail (n d : ℕ) : List (PermTuple n d) :=
  subtreeChildrenFrom (d * n) (rootTuple n d) 0

noncomputable def eulerReps (n d : ℕ) : List (PermTuple n d) :=
  rootTuple n d :: eulerTail n d

theorem eulerReps_spec (n d : ℕ) :
    (∀ s : PermTuple n d, ∃ t ∈ eulerReps n d, SimConj s t) ∧
    (eulerReps n d).Pairwise (fun s t => ¬ SimConj s t) ∧
    EulerTrace (rootTuple n d) 0 (eulerTail n d) := by
  have hsub := subtreeAux_spec (d * n + 1) (rootTuple n d) canonTuple_root (by omega)
  have heq : eulerReps n d = subtreeAux (d * n + 1) (rootTuple n d) := by
    unfold eulerReps eulerTail
    rw [subtreeAux_eq_cons_children]
  rw [heq]
  refine ⟨?_, ?_, ?_⟩
  · intro s
    refine ⟨canonTuple s, ?_, simConj_canon s⟩
    exact (hsub.2 (canonTuple s)).mpr ⟨canonTuple_idem s, isDescendant_root _⟩
  · apply List.Pairwise.imp_of_mem _ hsub.1
    intro s t hs ht hne hsim
    have hs_can := ((hsub.2 s).mp hs).1
    have ht_can := ((hsub.2 t).mp ht).1
    have hce := (simConj_iff_canonTuple_eq s t).mp hsim
    rw [hs_can, ht_can] at hce
    exact hne hce
  · have hroot_done : EulerTrace (rootTuple n d) (movesList n d).length [] := by
      apply EulerTrace.done
      rw [nextRep_unfold]
      have hpar : parentTuple (rootTuple n d) = none := (parentTuple_none_iff _).mpr rfl
      simp [eulerStep, hpar]
    have htr := eulerTrace_subtreeChildren (d * n) (rootTuple n d) canonTuple_root
      (by omega) (movesList n d).length 0 (by omega) [] hroot_done
    simpa [eulerTail] using htr

end Layer1


section Layer2

def PolyBound (f : ℕ → ℕ → ℕ) : Prop :=
  ∃ C k : ℕ, ∀ n d : ℕ, f n d ≤ C * (n + d + 1) ^ k

lemma PolyBound.const (c : ℕ) : PolyBound (fun _ _ => c) :=
  ⟨c, 0, fun _ _ => by simp⟩

lemma PolyBound.of_n : PolyBound (fun n _ => n) :=
  ⟨1, 1, fun n d => by simp; omega⟩

lemma PolyBound.of_d : PolyBound (fun _ d => d) :=
  ⟨1, 1, fun n d => by simp; omega⟩

lemma PolyBound.mono {f g : ℕ → ℕ → ℕ} (hfg : ∀ n d, f n d ≤ g n d) (hg : PolyBound g) :
    PolyBound f := by
  rcases hg with ⟨C, k, hk⟩
  exact ⟨C, k, fun n d => (hfg n d).trans (hk n d)⟩

lemma PolyBound.add {f g : ℕ → ℕ → ℕ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun n d => f n d + g n d) := by
  rcases hf with ⟨C1, k1, h1⟩
  rcases hg with ⟨C2, k2, h2⟩
  refine ⟨C1 + C2, max k1 k2, fun n d => ?_⟩
  have hbase : 1 ≤ n + d + 1 := by omega
  have hp1 : (n + d + 1) ^ k1 ≤ (n + d + 1) ^ max k1 k2 :=
    Nat.pow_le_pow_right hbase (le_max_left k1 k2)
  have hp2 : (n + d + 1) ^ k2 ≤ (n + d + 1) ^ max k1 k2 :=
    Nat.pow_le_pow_right hbase (le_max_right k1 k2)
  calc f n d + g n d
      ≤ C1 * (n + d + 1) ^ k1 + C2 * (n + d + 1) ^ k2 := Nat.add_le_add (h1 n d) (h2 n d)
    _ ≤ C1 * (n + d + 1) ^ max k1 k2 + C2 * (n + d + 1) ^ max k1 k2 :=
        Nat.add_le_add (Nat.mul_le_mul_left C1 hp1) (Nat.mul_le_mul_left C2 hp2)
    _ = (C1 + C2) * (n + d + 1) ^ max k1 k2 := by rw [add_mul]

lemma PolyBound.mul {f g : ℕ → ℕ → ℕ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun n d => f n d * g n d) := by
  rcases hf with ⟨C1, k1, h1⟩
  rcases hg with ⟨C2, k2, h2⟩
  refine ⟨C1 * C2, k1 + k2, fun n d => ?_⟩
  calc f n d * g n d
      ≤ (C1 * (n + d + 1) ^ k1) * (C2 * (n + d + 1) ^ k2) := Nat.mul_le_mul (h1 n d) (h2 n d)
    _ = (C1 * C2) * (n + d + 1) ^ (k1 + k2) := by rw [pow_add]; ring

lemma PolyBound.max {f g : ℕ → ℕ → ℕ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun n d => max (f n d) (g n d)) :=
  PolyBound.mono (fun _ _ => max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)) (hf.add hg)

def boolToSym (b : Bool) : Symbol := if b then 2 else 1

def stackTape (s : List Bool) : Tape Symbol :=
  Tape.mk' (ListBlank.mk (s.map boolToSym)) (ListBlank.mk [])

lemma listBlank_replicate_zero (m : ℕ) :
    ListBlank.mk (List.replicate m (0 : Symbol)) = ListBlank.mk [] := by
  ext i
  simp only [ListBlank.nth_mk, List.getI_eq_getElem?_getD, List.getElem?_replicate,
    List.getElem?_nil, Option.getD_none]
  split_ifs <;> rfl

lemma listBlank_singleton_zero :
    ListBlank.mk ([0] : List Symbol) = ListBlank.mk [] :=
  listBlank_replicate_zero 1

lemma listBlank_cons_zero (l : List Symbol) (hl : ListBlank.mk l = ListBlank.mk []) :
    ListBlank.mk (0 :: l) = ListBlank.mk [] := by
  have h1 : ListBlank.mk (0 :: l) = ListBlank.cons (0 : Symbol) (ListBlank.mk l) :=
    (ListBlank.cons_mk 0 l).symm
  rw [h1, hl, ListBlank.cons_mk]
  exact listBlank_singleton_zero

lemma stackTape_head (s : List Bool) : (stackTape s).head = 0 := by
  simp [stackTape]

lemma stackTape_write_zero (s : List Bool) : (stackTape s).write 0 = stackTape s := by
  simp only [stackTape, Tape.write_mk', ListBlank.tail_mk, List.tail_nil, ListBlank.cons_mk,
    listBlank_singleton_zero]

lemma stackTape_push (s : List Bool) (b : Bool) :
    ((stackTape s).write (boolToSym b)).move Dir.right = stackTape (b :: s) := by
  simp [stackTape, Tape.write_mk', Tape.move_right_mk', ListBlank.tail_mk, ListBlank.cons_mk,
    ListBlank.head_mk]

lemma stackTape_pop_empty_left :
    ((stackTape []).write 0).move Dir.left = stackTape [] := by
  rw [stackTape_write_zero]
  simp only [stackTape, List.map_nil, Tape.move_left_mk', ListBlank.tail_mk, List.tail_nil,
    ListBlank.head_mk, List.headI_nil, ListBlank.cons_mk]
  change Tape.mk' (ListBlank.mk []) (ListBlank.mk [0]) = Tape.mk' (ListBlank.mk []) (ListBlank.mk [])
  rw [listBlank_singleton_zero]

lemma stackTape_pop_empty_right :
    ((stackTape []).write 0).move Dir.right = stackTape [] := by
  rw [stackTape_write_zero]
  simp only [stackTape, List.map_nil, Tape.move_right_mk', ListBlank.tail_mk, List.tail_nil,
    ListBlank.head_mk, List.headI_nil, ListBlank.cons_mk]
  change Tape.mk' (ListBlank.mk [0]) (ListBlank.mk []) = Tape.mk' (ListBlank.mk []) (ListBlank.mk [])
  rw [listBlank_singleton_zero]

lemma stackTape_pop_cons_left (b : Bool) (s : List Bool) :
    ((stackTape (b :: s)).write 0).move Dir.left =
      Tape.mk' (ListBlank.mk (s.map boolToSym)) (ListBlank.mk [boolToSym b]) := by
  rw [stackTape_write_zero]
  simp [stackTape, Tape.move_left_mk', ListBlank.tail_mk, ListBlank.head_mk, ListBlank.cons_mk]

lemma poppedTape_head (b : Bool) (s : List Bool) :
    (Tape.mk' (ListBlank.mk (s.map boolToSym)) (ListBlank.mk [boolToSym b])).head = boolToSym b := by
  simp [ListBlank.head_mk]

lemma poppedTape_write_zero (b : Bool) (s : List Bool) :
    (Tape.mk' (ListBlank.mk (s.map boolToSym)) (ListBlank.mk [boolToSym b])).write 0 = stackTape s := by
  simp only [stackTape, Tape.write_mk', ListBlank.tail_mk, List.tail_cons, ListBlank.cons_mk,
    listBlank_singleton_zero]

inductive LoopMode where
  | whileTrue
  | whileFalse
  | whileNonEmpty
  deriving DecidableEq

def LoopMode.cont : LoopMode → Bool → Bool
  | .whileTrue, b => b
  | .whileFalse, b => !b
  | .whileNonEmpty, _ => true

inductive Prog (K : ℕ) where
  | skip : Prog K
  | emit : Out → Prog K
  | push : Fin (K + 1) → Bool → Prog K
  | pop  : Fin (K + 1) → Prog K → Prog K → Prog K → Prog K
  | seq  : Prog K → Prog K → Prog K
  | loop : LoopMode → Fin (K + 1) → Prog K → Prog K

def seqs {K : ℕ} : List (Prog K) → Prog K
  | [] => .skip
  | [p] => p
  | p :: ps => .seq p (seqs ps)

abbrev Stacks (K : ℕ) := Fin (K + 1) → List Bool

def Stacks.set {K : ℕ} (st : Stacks K) (k : Fin (K + 1)) (v : List Bool) : Stacks K :=
  Function.update st k v

@[simp] lemma Stacks.set_self {K : ℕ} (st : Stacks K) (k : Fin (K + 1)) (v : List Bool) :
    st.set k v k = v := by simp [Stacks.set]

@[simp] lemma Stacks.set_ne {K : ℕ} (st : Stacks K) {k r : Fin (K + 1)} (v : List Bool)
    (h : r ≠ k) : st.set k v r = st r := by simp [Stacks.set, h]

inductive BigStep {K : ℕ} : Prog K → Stacks K → Stacks K → List Out → ℕ → Prop where
  | skip (st) : BigStep .skip st st [] 0
  | emit (o st) : BigStep (.emit o) st st [o] 1
  | push (k b st) : BigStep (.push k b) st (st.set k (b :: st k)) [] 1
  | pop_empty (k p0 p1 p2 st st' out s) :
      st k = [] → BigStep p0 st st' out s →
      BigStep (.pop k p0 p1 p2) st st' out (2 + s)
  | pop_false (k p0 p1 p2 st tail st' out s) :
      st k = false :: tail → BigStep p1 (st.set k tail) st' out s →
      BigStep (.pop k p0 p1 p2) st st' out (2 + s)
  | pop_true (k p0 p1 p2 st tail st' out s) :
      st k = true :: tail → BigStep p2 (st.set k tail) st' out s →
      BigStep (.pop k p0 p1 p2) st st' out (2 + s)
  | seq (p1 p2 st st1 st2 o1 o2 s1 s2) :
      BigStep p1 st st1 o1 s1 → BigStep p2 st1 st2 o2 s2 →
      BigStep (.seq p1 p2) st st2 (o1 ++ o2) (s1 + s2)
  | loop_empty (m k body st) :
      st k = [] → BigStep (.loop m k body) st st [] 2
  | loop_stop (m k body st b tail) :
      st k = b :: tail → m.cont b = false →
      BigStep (.loop m k body) st (st.set k tail) [] 2
  | loop_cont (m k body st b tail st1 st2 o1 o2 s1 s2) :
      st k = b :: tail → m.cont b = true →
      BigStep body (st.set k tail) st1 o1 s1 →
      BigStep (.loop m k body) st1 st2 o2 s2 →
      BigStep (.loop m k body) st st2 (o1 ++ o2) (2 + s1 + s2)

def Prog.size {K : ℕ} : Prog K → ℕ
  | .skip => 0
  | .emit _ => 1
  | .push _ _ => 1
  | .pop _ p0 p1 p2 => 2 + p0.size + p1.size + p2.size
  | .seq p1 p2 => p1.size + p2.size
  | .loop _ _ body => 2 + body.size

def Prog.entry {K : ℕ} : Prog K → ℕ → ℕ → ℕ
  | .skip, _, exit => exit
  | .emit _, base, _ => base
  | .push _ _, base, _ => base
  | .pop _ _ _ _, base, _ => base
  | .seq p1 p2, base, exit => p1.entry base (p2.entry (base + p1.size) exit)
  | .loop _ _ _, base, _ => base

lemma Prog.entry_lt {K : ℕ} (p : Prog K) (base exit bound : ℕ)
    (hb : base + p.size ≤ bound) (he : exit < bound) :
    p.entry base exit < bound := by
  induction p generalizing base exit with
  | skip => exact he
  | emit _ => simp [Prog.entry, Prog.size] at hb ⊢; omega
  | push _ _ => simp [Prog.entry, Prog.size] at hb ⊢; omega
  | pop _ _ _ _ => simp [Prog.entry, Prog.size] at hb ⊢; omega
  | seq p1 p2 ih1 ih2 =>
    simp only [Prog.entry, Prog.size] at hb ⊢
    exact ih1 base _ (by omega) (ih2 (base + p1.size) exit (by omega) he)
  | loop _ _ _ => simp [Prog.entry, Prog.size] at hb ⊢; omega

structure RawAct (K : ℕ) where
  next : ℕ
  write : Fin (K + 1) → Symbol
  move : Fin (K + 1) → Option Dir
  output : Option Out

def RawAct.toAction {K S : ℕ} (a : RawAct K) : Action K S :=
  ⟨if h : a.next < S + 1 then ⟨a.next, h⟩ else ⟨0, Nat.zero_lt_succ S⟩,
   a.write, a.move, a.output⟩

def Prog.instr {K : ℕ} : Prog K → ℕ → ℕ → ℕ → (Fin (K + 1) → Symbol) → Option (RawAct K)
  | .skip, _, _, _, _ => none
  | .emit o, base, exit, q, _ =>
      if q = base then some ⟨exit, fun _ => 0, fun _ => none, some o⟩ else none
  | .push k b, base, exit, q, _ =>
      if q = base then
        some ⟨exit, Function.update (fun _ => 0) k (boolToSym b),
          Function.update (fun _ => none) k (some Dir.right), none⟩
      else none
  | .pop k p0 p1 p2, base, exit, q, heads =>
      let b0 := base + 2
      let b1 := b0 + p0.size
      let b2 := b1 + p1.size
      if q = base then
        some ⟨base + 1, fun _ => 0, Function.update (fun _ => none) k (some Dir.left), none⟩
      else if q = base + 1 then
        let h := heads k
        if h = 0 then
          some ⟨p0.entry b0 exit, fun _ => 0, Function.update (fun _ => none) k (some Dir.right), none⟩
        else if h = 1 then
          some ⟨p1.entry b1 exit, fun _ => 0, fun _ => none, none⟩
        else
          some ⟨p2.entry b2 exit, fun _ => 0, fun _ => none, none⟩
      else if q < b1 then p0.instr b0 exit q heads
      else if q < b2 then p1.instr b1 exit q heads
      else p2.instr b2 exit q heads
  | .seq p1 p2, base, exit, q, heads =>
      let mid := p2.entry (base + p1.size) exit
      if q < base + p1.size then p1.instr base mid q heads
      else p2.instr (base + p1.size) exit q heads
  | .loop m k body, base, exit, q, heads =>
      if q = base then
        some ⟨base + 1, fun _ => 0, Function.update (fun _ => none) k (some Dir.left), none⟩
      else if q = base + 1 then
        let h := heads k
        if h = 0 then
          some ⟨exit, fun _ => 0, Function.update (fun _ => none) k (some Dir.right), none⟩
        else if h = 1 then
          some ⟨if m.cont false then body.entry (base + 2) base else exit,
            fun _ => 0, fun _ => none, none⟩
        else
          some ⟨if m.cont true then body.entry (base + 2) base else exit,
            fun _ => 0, fun _ => none, none⟩
      else body.instr (base + 2) base q heads

lemma run_add (M : Machine) {k1 k2 : ℕ} {c0 c1 c2 : Config M} {o1 o2 : List Out}
    (h1 : run M k1 c0 = some (c1, o1)) (h2 : run M k2 c1 = some (c2, o2)) :
    run M (k1 + k2) c0 = some (c2, o1 ++ o2) := by
  induction k1 generalizing c0 o1 with
  | zero =>
    simp only [run, Option.some.injEq, Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl⟩
    simpa using h2
  | succ k1 ih =>
    simp only [Nat.succ_add, run] at h1 ⊢
    cases hs : step M c0 with
    | none => simp [hs] at h1
    | some p =>
      rcases p with ⟨c', sym⟩
      simp only [hs, Option.bind_eq_bind, Option.bind_some] at h1 ⊢
      cases hr : run M k1 c' with
      | none => simp [hr] at h1
      | some p2 =>
        rcases p2 with ⟨last, rest⟩
        simp only [hr, Option.bind_some] at h1
        rcases h1 with ⟨rfl, rfl⟩
        rw [ih hr]
        simp [List.append_assoc]

lemma run_one (M : Machine) {c c' : Config M} {o : Option Out}
    (h : step M c = some (c', o)) : run M 1 c = some (c', o.toList) := by
  simp [run, h]

lemma run_two (M : Machine) {c0 c1 c2 : Config M} {o1 o2 : Option Out}
    (h1 : step M c0 = some (c1, o1)) (h2 : step M c1 = some (c2, o2)) :
    run M 2 c0 = some (c2, o1.toList ++ o2.toList) := by
  simpa using run_add M (run_one M h1) (run_one M h2)

structure Embedded (M : Machine) (p : Prog M.tracks) (base exit : ℕ) : Prop where
  hb : base + p.size ≤ M.states + 1
  he : exit < M.states + 1
  hinstr : ∀ (q : ℕ) (hq : base ≤ q ∧ q < base + p.size) (heads : Fin (M.tracks + 1) → Symbol),
    M.instruction ⟨q, by omega⟩ heads =
      (p.instr base exit q heads).map (@RawAct.toAction M.tracks M.states)

def stackConfig (M : Machine) (q : ℕ) (hq : q < M.states + 1)
    (st : Stacks M.tracks) : Config M :=
  ⟨⟨q, hq⟩, fun i => stackTape (st i)⟩

lemma step_eq_of_raw (M : Machine) (c : Config M) (a : RawAct M.tracks)
    (hinst : M.instruction c.state (fun i => (c.tape i).head) = some a.toAction)
    (hnext : a.next < M.states + 1) :
    step M c = some (⟨⟨a.next, hnext⟩, fun i =>
      let t := (c.tape i).write (a.write i)
      match a.move i with
      | none => t
      | some dir => t.move dir⟩, a.output) := by
  unfold step
  rw [hinst]
  dsimp only [Bind.bind, Option.bind, Pure.pure, RawAct.toAction]
  simp only [dif_pos hnext]
  rfl

lemma compileProg_correct_aux {K : ℕ}
    {p : Prog K} {st st' : Stacks K} {out : List Out} {steps : ℕ}
    (hstep : BigStep p st st' out steps) :
    ∀ {S : ℕ} {instr : Fin (S + 1) → (Fin (K + 1) → Symbol) → Option (Action K S)}
      {base exit : ℕ} (hemb : Embedded ⟨K, S, instr⟩ p base exit),
      run ⟨K, S, instr⟩ steps
        (stackConfig ⟨K, S, instr⟩ (p.entry base exit) (p.entry_lt base exit _ hemb.hb hemb.he) st) =
        some (stackConfig ⟨K, S, instr⟩ exit hemb.he st', out) := by
  induction hstep with
  | skip st =>
    intro S instr base exit hemb
    simp [Prog.entry, run]
  | emit o st =>
    intro S instr base exit hemb
    let M : Machine := ⟨K, S, instr⟩
    change run M 1 _ = some (_, (some o).toList)
    apply run_one M
    simp only [Prog.entry]
    have hq : base ≤ base ∧ base < base + (@Prog.emit K o).size := by simp [Prog.size]
    have hheads : (fun i : Fin (K + 1) => (stackTape (st i)).head) = fun _ => 0 := by
      funext i; exact stackTape_head _
    have hinst : M.instruction ⟨base, by have : base + (@Prog.emit K o).size ≤ M.states + 1 := hemb.hb; simp [Prog.size] at this; omega⟩
        (fun i => (stackTape (st i)).head) =
        some (RawAct.mk exit (fun _ => 0) (fun _ => none) (some o)).toAction := by
      rw [hheads, hemb.hinstr base hq]; simp [Prog.instr]; rfl
    rw [step_eq_of_raw M (stackConfig M base _ st) _ hinst hemb.he]
    simp only [stackConfig, Option.some.injEq, Prod.mk.injEq, Config.mk.injEq, true_and, and_true]
    funext i; exact stackTape_write_zero _
  | push k b st =>
    intro S instr base exit hemb
    let M : Machine := ⟨K, S, instr⟩
    change run M 1 _ = some (_, none.toList)
    apply run_one M
    simp only [Prog.entry]
    have hq : base ≤ base ∧ base < base + (Prog.push k b).size := by simp [Prog.size]
    have hheads : (fun i : Fin (K + 1) => (stackTape (st i)).head) = fun _ => 0 := by
      funext i; exact stackTape_head _
    have hinst : M.instruction ⟨base, by have : base + (Prog.push k b).size ≤ M.states + 1 := hemb.hb; simp [Prog.size] at this; omega⟩
        (fun i => (stackTape (st i)).head) =
        some (RawAct.mk exit (Function.update (fun _ => 0) k (boolToSym b))
          (Function.update (fun _ => none) k (some Dir.right)) none).toAction := by
      rw [hheads, hemb.hinstr base hq]; simp [Prog.instr]
    rw [step_eq_of_raw M (stackConfig M base _ st) _ hinst hemb.he]
    congr 1; congr 1; congr 1
    funext i
    by_cases hik : i = k
    · subst hik; simp [stackConfig, stackTape_push]
    · simp [stackConfig, Function.update_of_ne hik, Stacks.set_ne _ _ hik, stackTape_write_zero]
  | pop_empty k p0 p1 p2 st st' out s hst hp0 ih =>
    intro S instr base exit hemb
    let M : Machine := ⟨K, S, instr⟩
    have hb : base + (Prog.pop k p0 p1 p2).size ≤ M.states + 1 := hemb.hb
    have he : exit < M.states + 1 := hemb.he
    have hsz : (Prog.pop k p0 p1 p2).size = 2 + p0.size + p1.size + p2.size := rfl
    have hemb0 : Embedded M p0 (base + 2) exit := by
      refine ⟨by omega, he, fun q hq heads => ?_⟩
      have h1 := hemb.hinstr q ⟨by omega, by omega⟩ heads
      have hne0 : q ≠ base := by omega
      have hne1 : q ≠ base + 1 := by omega
      have hlt1 : q < base + 2 + p0.size := hq.2
      simpa [Prog.instr, hne0, hne1, hlt1] using h1
    have hheads0 : (fun i : Fin (K + 1) => (stackTape (st i)).head) = fun _ => 0 := by
      funext i; exact stackTape_head _
    have hstep1 : step M (stackConfig M base (by omega) st) =
        some (stackConfig M (base + 1) (by omega) st, none) := by
      have hinst : M.instruction ⟨base, by omega⟩ (fun i => (stackTape (st i)).head) =
          some (RawAct.mk (base + 1) (fun _ => 0)
            (Function.update (fun _ => none) k (some Dir.left)) none).toAction := by
        rw [hheads0, hemb.hinstr base ⟨le_rfl, by omega⟩]; simp [Prog.instr]
      rw [step_eq_of_raw M (stackConfig M base _ st) _ hinst (by dsimp; omega)]
      congr 1; congr 1; congr 1
      funext i
      by_cases hik : i = k
      · subst hik; simp [stackConfig, hst, stackTape_pop_empty_left]
      · simp [stackConfig, Function.update_of_ne hik, stackTape_write_zero]
    have hent0 := p0.entry_lt (base + 2) exit (M.states + 1) hemb0.hb he
    have hstep2 : step M (stackConfig M (base + 1) (by omega) st) =
        some (stackConfig M (p0.entry (base + 2) exit) hent0 st, none) := by
      have hne : base + 1 ≠ base := by omega
      have hinst : M.instruction ⟨base + 1, by omega⟩ (fun i => (stackTape (st i)).head) =
          some (RawAct.mk (p0.entry (base + 2) exit) (fun _ => 0)
            (Function.update (fun _ => none) k (some Dir.right)) none).toAction := by
        rw [hheads0, hemb.hinstr (base + 1) ⟨by omega, by omega⟩]; simp [Prog.instr]
      rw [step_eq_of_raw M (stackConfig M (base + 1) _ st) _ hinst hent0]
      congr 1; congr 1; congr 1
      funext i
      by_cases hik : i = k
      · subst hik; simp [stackConfig, hst, stackTape_pop_empty_right]
      · simp [stackConfig, Function.update_of_ne hik, stackTape_write_zero]
    have h2 : run M 2 (stackConfig M base (by omega) st) =
        some (stackConfig M (p0.entry (base + 2) exit) hent0 st, []) := by
      simpa using run_two M hstep1 hstep2
    simpa [Prog.entry] using run_add M h2 (ih hemb0)
  | pop_false k p0 p1 p2 st tail st' out s hst hp1 ih =>
    intro S instr base exit hemb
    let M : Machine := ⟨K, S, instr⟩
    have hb : base + (Prog.pop k p0 p1 p2).size ≤ M.states + 1 := hemb.hb
    have he : exit < M.states + 1 := hemb.he
    have hsz : (Prog.pop k p0 p1 p2).size = 2 + p0.size + p1.size + p2.size := rfl
    set b1 := base + 2 + p0.size
    have hemb1 : Embedded M p1 b1 exit := by
      refine ⟨by omega, he, fun q hq heads => ?_⟩
      have h1 := hemb.hinstr q ⟨by omega, by omega⟩ heads
      have hne0 : q ≠ base := by omega
      have hne1 : q ≠ base + 1 := by omega
      have hnlt1 : ¬ (q < base + 2 + p0.size) := by omega
      have hlt2 : q < base + 2 + p0.size + p1.size := hq.2
      simpa [Prog.instr, hne0, hne1, hnlt1, hlt2, b1] using h1
    let cMid : Config M := ⟨⟨base + 1, by omega⟩, fun i =>
      if i = k then Tape.mk' (ListBlank.mk (tail.map boolToSym)) (ListBlank.mk [1])
      else stackTape (st i)⟩
    have hheads0 : (fun i : Fin (K + 1) => (stackTape (st i)).head) = fun _ => 0 := by
      funext i; exact stackTape_head _
    have hstep1 : step M (stackConfig M base (by omega) st) = some (cMid, none) := by
      have hinst : M.instruction ⟨base, by omega⟩ (fun i => (stackTape (st i)).head) =
          some (RawAct.mk (base + 1) (fun _ => 0)
            (Function.update (fun _ => none) k (some Dir.left)) none).toAction := by
        rw [hheads0, hemb.hinstr base ⟨le_rfl, by omega⟩]; simp [Prog.instr]
      rw [step_eq_of_raw M (stackConfig M base _ st) _ hinst (by dsimp; omega)]
      congr 1; congr 1; congr 1
      funext i
      by_cases hik : i = k
      · subst hik; simp only [stackConfig, Function.update_self, ↓reduceIte, hst]
        simpa [boolToSym] using stackTape_pop_cons_left false tail
      · simp [stackConfig, hik, stackTape_write_zero]
    have hent1 := p1.entry_lt b1 exit (M.states + 1) hemb1.hb he
    have hstep2 : step M cMid = some (stackConfig M (p1.entry b1 exit) hent1 (st.set k tail), none) := by
      let heads1 : Fin (K + 1) → Symbol := Function.update (fun _ => 0) k 1
      have hheads : (fun i : Fin (K + 1) => (cMid.tape i).head) = heads1 := by
        funext i
        by_cases hik : i = k
        · subst hik; simp [cMid, heads1]
        · simp [cMid, heads1, hik, stackTape_head]
      have hne : base + 1 ≠ base := by omega
      have h10 : (1 : Symbol) ≠ 0 := by decide
      have hinst : M.instruction cMid.state (fun i => (cMid.tape i).head) =
          some (RawAct.mk (p1.entry b1 exit) (fun _ => 0) (fun _ => none) none).toAction := by
        rw [hheads]
        have := hemb.hinstr (base + 1) ⟨by omega, by omega⟩ heads1
        simpa [cMid, Prog.instr, hne, heads1, h10, b1] using this
      rw [step_eq_of_raw M cMid _ hinst hent1]
      congr 1; congr 1; congr 1
      funext i
      by_cases hik : i = k
      · subst hik; simp only [cMid, ↓reduceIte, Stacks.set_self]
        simpa [boolToSym] using poppedTape_write_zero false tail
      · simp [cMid, hik, stackTape_write_zero]
    have h2 : run M 2 (stackConfig M base (by omega) st) =
        some (stackConfig M (p1.entry b1 exit) hent1 (st.set k tail), []) := by
      simpa using run_two M hstep1 hstep2
    simpa [Prog.entry] using run_add M h2 (ih hemb1)
  | pop_true k p0 p1 p2 st tail st' out s hst hp2 ih =>
    intro S instr base exit hemb
    let M : Machine := ⟨K, S, instr⟩
    have hb : base + (Prog.pop k p0 p1 p2).size ≤ M.states + 1 := hemb.hb
    have he : exit < M.states + 1 := hemb.he
    have hsz : (Prog.pop k p0 p1 p2).size = 2 + p0.size + p1.size + p2.size := rfl
    set b2 := base + 2 + p0.size + p1.size
    have hemb2 : Embedded M p2 b2 exit := by
      refine ⟨by omega, he, fun q hq heads => ?_⟩
      have h1 := hemb.hinstr q ⟨by omega, by omega⟩ heads
      have hne0 : q ≠ base := by omega
      have hne1 : q ≠ base + 1 := by omega
      have hnlt1 : ¬ (q < base + 2 + p0.size) := by omega
      have hnlt2 : ¬ (q < base + 2 + p0.size + p1.size) := by omega
      simpa [Prog.instr, hne0, hne1, hnlt1, hnlt2, b2] using h1
    let cMid : Config M := ⟨⟨base + 1, by omega⟩, fun i =>
      if i = k then Tape.mk' (ListBlank.mk (tail.map boolToSym)) (ListBlank.mk [2])
      else stackTape (st i)⟩
    have hheads0 : (fun i : Fin (K + 1) => (stackTape (st i)).head) = fun _ => 0 := by
      funext i; exact stackTape_head _
    have hstep1 : step M (stackConfig M base (by omega) st) = some (cMid, none) := by
      have hinst : M.instruction ⟨base, by omega⟩ (fun i => (stackTape (st i)).head) =
          some (RawAct.mk (base + 1) (fun _ => 0)
            (Function.update (fun _ => none) k (some Dir.left)) none).toAction := by
        rw [hheads0, hemb.hinstr base ⟨le_rfl, by omega⟩]; simp [Prog.instr]
      rw [step_eq_of_raw M (stackConfig M base _ st) _ hinst (by dsimp; omega)]
      congr 1; congr 1; congr 1
      funext i
      by_cases hik : i = k
      · subst hik; simp only [stackConfig, Function.update_self, ↓reduceIte, hst]
        simpa [boolToSym] using stackTape_pop_cons_left true tail
      · simp [stackConfig, hik, stackTape_write_zero]
    have hent2 := p2.entry_lt b2 exit (M.states + 1) hemb2.hb he
    have hstep2 : step M cMid = some (stackConfig M (p2.entry b2 exit) hent2 (st.set k tail), none) := by
      let heads2 : Fin (K + 1) → Symbol := Function.update (fun _ => 0) k 2
      have hheads : (fun i : Fin (K + 1) => (cMid.tape i).head) = heads2 := by
        funext i
        by_cases hik : i = k
        · subst hik; simp [cMid, heads2]
        · simp [cMid, heads2, hik, stackTape_head]
      have hne : base + 1 ≠ base := by omega
      have h20 : (2 : Symbol) ≠ 0 := by decide
      have h21 : (2 : Symbol) ≠ 1 := by decide
      have hinst : M.instruction cMid.state (fun i => (cMid.tape i).head) =
          some (RawAct.mk (p2.entry b2 exit) (fun _ => 0) (fun _ => none) none).toAction := by
        rw [hheads]
        have := hemb.hinstr (base + 1) ⟨by omega, by omega⟩ heads2
        simpa [cMid, Prog.instr, hne, heads2, h20, h21, b2] using this
      rw [step_eq_of_raw M cMid _ hinst hent2]
      congr 1; congr 1; congr 1
      funext i
      by_cases hik : i = k
      · subst hik; simp only [cMid, ↓reduceIte, Stacks.set_self]
        simpa [boolToSym] using poppedTape_write_zero true tail
      · simp [cMid, hik, stackTape_write_zero]
    have h2 : run M 2 (stackConfig M base (by omega) st) =
        some (stackConfig M (p2.entry b2 exit) hent2 (st.set k tail), []) := by
      simpa using run_two M hstep1 hstep2
    simpa [Prog.entry] using run_add M h2 (ih hemb2)
  | seq p1 p2 st st1 st2 o1 o2 s1 s2 hp1 hp2 ih1 ih2 =>
    intro S instr base exit hemb
    let M : Machine := ⟨K, S, instr⟩
    have hb : base + (Prog.seq p1 p2).size ≤ M.states + 1 := hemb.hb
    have he : exit < M.states + 1 := hemb.he
    have hsz : (Prog.seq p1 p2).size = p1.size + p2.size := rfl
    set mid := p2.entry (base + p1.size) exit
    have hemb2 : Embedded M p2 (base + p1.size) exit := by
      refine ⟨by omega, he, fun q hq heads => ?_⟩
      have h1 := hemb.hinstr q ⟨by omega, by omega⟩ heads
      have hnlt : ¬ (q < base + p1.size) := by omega
      simpa [Prog.instr, hnlt] using h1
    have hmid_lt : mid < M.states + 1 := p2.entry_lt (base + p1.size) exit _ hemb2.hb he
    have hemb1 : Embedded M p1 base mid := by
      refine ⟨by omega, hmid_lt, fun q hq heads => ?_⟩
      have h1 := hemb.hinstr q ⟨hq.1, by omega⟩ heads
      simpa [Prog.instr, hq.2, mid] using h1
    exact run_add M (ih1 hemb1) (ih2 hemb2)
  | loop_empty m k body st hst =>
    intro S instr base exit hemb
    let M : Machine := ⟨K, S, instr⟩
    have hb : base + (Prog.loop m k body).size ≤ M.states + 1 := hemb.hb
    have he : exit < M.states + 1 := hemb.he
    have hsz : (Prog.loop m k body).size = 2 + body.size := rfl
    have hheads0 : (fun i : Fin (K + 1) => (stackTape (st i)).head) = fun _ => 0 := by
      funext i; exact stackTape_head _
    have hstep1 : step M (stackConfig M base (by omega) st) =
        some (stackConfig M (base + 1) (by omega) st, none) := by
      have hinst : M.instruction ⟨base, by omega⟩ (fun i => (stackTape (st i)).head) =
          some (RawAct.mk (base + 1) (fun _ => 0)
            (Function.update (fun _ => none) k (some Dir.left)) none).toAction := by
        rw [hheads0, hemb.hinstr base ⟨le_rfl, by omega⟩]; simp [Prog.instr]
      rw [step_eq_of_raw M (stackConfig M base _ st) _ hinst (by dsimp; omega)]
      congr 1; congr 1; congr 1
      funext i
      by_cases hik : i = k
      · subst hik; simp [stackConfig, hst, stackTape_pop_empty_left]
      · simp [stackConfig, Function.update_of_ne hik, stackTape_write_zero]
    have hstep2 : step M (stackConfig M (base + 1) (by omega) st) =
        some (stackConfig M exit he st, none) := by
      have hinst : M.instruction ⟨base + 1, by omega⟩ (fun i => (stackTape (st i)).head) =
          some (RawAct.mk exit (fun _ => 0)
            (Function.update (fun _ => none) k (some Dir.right)) none).toAction := by
        rw [hheads0, hemb.hinstr (base + 1) ⟨by omega, by omega⟩]; simp [Prog.instr]
      rw [step_eq_of_raw M (stackConfig M (base + 1) _ st) _ hinst he]
      congr 1; congr 1; congr 1
      funext i
      by_cases hik : i = k
      · subst hik; simp [stackConfig, hst, stackTape_pop_empty_right]
      · simp [stackConfig, Function.update_of_ne hik, stackTape_write_zero]
    simpa [Prog.entry] using run_two M hstep1 hstep2
  | loop_stop m k body st b tail hst hcont =>
    intro S instr base exit hemb
    let M : Machine := ⟨K, S, instr⟩
    have hb : base + (Prog.loop m k body).size ≤ M.states + 1 := hemb.hb
    have he : exit < M.states + 1 := hemb.he
    have hsz : (Prog.loop m k body).size = 2 + body.size := rfl
    let cMid : Config M := ⟨⟨base + 1, by omega⟩, fun i =>
      if i = k then Tape.mk' (ListBlank.mk (tail.map boolToSym)) (ListBlank.mk [boolToSym b])
      else stackTape (st i)⟩
    have hheads0 : (fun i : Fin (K + 1) => (stackTape (st i)).head) = fun _ => 0 := by
      funext i; exact stackTape_head _
    have hstep1 : step M (stackConfig M base (by omega) st) = some (cMid, none) := by
      have hinst : M.instruction ⟨base, by omega⟩ (fun i => (stackTape (st i)).head) =
          some (RawAct.mk (base + 1) (fun _ => 0)
            (Function.update (fun _ => none) k (some Dir.left)) none).toAction := by
        rw [hheads0, hemb.hinstr base ⟨le_rfl, by omega⟩]; simp [Prog.instr]
      rw [step_eq_of_raw M (stackConfig M base _ st) _ hinst (by dsimp; omega)]
      congr 1; congr 1; congr 1
      funext i
      by_cases hik : i = k
      · subst hik; simp only [stackConfig, Function.update_self, ↓reduceIte, hst]
        exact stackTape_pop_cons_left b tail
      · simp [stackConfig, hik, stackTape_write_zero]
    have hstep2 : step M cMid = some (stackConfig M exit he (st.set k tail), none) := by
      let headsB : Fin (K + 1) → Symbol := Function.update (fun _ => 0) k (boolToSym b)
      have hheads : (fun i : Fin (K + 1) => (cMid.tape i).head) = headsB := by
        funext i
        by_cases hik : i = k
        · subst hik; simp [cMid, headsB]
        · simp [cMid, headsB, hik, stackTape_head]
      have hne : base + 1 ≠ base := by omega
      have hinst : M.instruction cMid.state (fun i => (cMid.tape i).head) =
          some (RawAct.mk exit (fun _ => 0) (fun _ => none) none).toAction := by
        rw [hheads]
        have h1 := hemb.hinstr (base + 1) ⟨by omega, by omega⟩ headsB
        change M.instruction ⟨base + 1, by omega⟩ headsB = _
        rw [h1]
        have hkb : headsB k = boolToSym b := Function.update_self k _ _
        simp only [Prog.instr, hne, ↓reduceIte, hkb]
        cases b <;> simp [boolToSym, hcont] <;> rfl
      rw [step_eq_of_raw M cMid _ hinst he]
      congr 1; congr 1; congr 1
      funext i
      by_cases hik : i = k
      · subst hik; simp only [cMid, ↓reduceIte, Stacks.set_self]
        exact poppedTape_write_zero b tail
      · simp [cMid, hik, stackTape_write_zero]
    simpa [Prog.entry] using run_two M hstep1 hstep2
  | loop_cont m k body st b tail st1 st2 o1 o2 s1 s2 hst hcont hbody hloop ih1 ih2 =>
    intro S instr base exit hemb
    let M : Machine := ⟨K, S, instr⟩
    have hb : base + (Prog.loop m k body).size ≤ M.states + 1 := hemb.hb
    have he : exit < M.states + 1 := hemb.he
    have hsz : (Prog.loop m k body).size = 2 + body.size := rfl
    have hembBody : Embedded M body (base + 2) base := by
      refine ⟨by omega, by omega, fun q hq heads => ?_⟩
      have h1 := hemb.hinstr q ⟨by omega, by omega⟩ heads
      have hne0 : q ≠ base := by omega
      have hne1 : q ≠ base + 1 := by omega
      simpa [Prog.instr, hne0, hne1] using h1
    let cMid : Config M := ⟨⟨base + 1, by omega⟩, fun i =>
      if i = k then Tape.mk' (ListBlank.mk (tail.map boolToSym)) (ListBlank.mk [boolToSym b])
      else stackTape (st i)⟩
    have hheads0 : (fun i : Fin (K + 1) => (stackTape (st i)).head) = fun _ => 0 := by
      funext i; exact stackTape_head _
    have hstep1 : step M (stackConfig M base (by omega) st) = some (cMid, none) := by
      have hinst : M.instruction ⟨base, by omega⟩ (fun i => (stackTape (st i)).head) =
          some (RawAct.mk (base + 1) (fun _ => 0)
            (Function.update (fun _ => none) k (some Dir.left)) none).toAction := by
        rw [hheads0, hemb.hinstr base ⟨le_rfl, by omega⟩]; simp [Prog.instr]
      rw [step_eq_of_raw M (stackConfig M base _ st) _ hinst (by dsimp; omega)]
      congr 1; congr 1; congr 1
      funext i
      by_cases hik : i = k
      · subst hik; simp only [stackConfig, Function.update_self, ↓reduceIte, hst]
        exact stackTape_pop_cons_left b tail
      · simp [stackConfig, hik, stackTape_write_zero]
    have hentB := body.entry_lt (base + 2) base (M.states + 1) hembBody.hb (by omega)
    have hstep2 : step M cMid =
        some (stackConfig M (body.entry (base + 2) base) hentB (st.set k tail), none) := by
      let headsB : Fin (K + 1) → Symbol := Function.update (fun _ => 0) k (boolToSym b)
      have hheads : (fun i : Fin (K + 1) => (cMid.tape i).head) = headsB := by
        funext i
        by_cases hik : i = k
        · subst hik; simp [cMid, headsB]
        · simp [cMid, headsB, hik, stackTape_head]
      have hne : base + 1 ≠ base := by omega
      have hinst : M.instruction cMid.state (fun i => (cMid.tape i).head) =
          some (RawAct.mk (body.entry (base + 2) base) (fun _ => 0) (fun _ => none) none).toAction := by
        rw [hheads]
        have h1 := hemb.hinstr (base + 1) ⟨by omega, by omega⟩ headsB
        change M.instruction ⟨base + 1, by omega⟩ headsB = _
        rw [h1]
        have hkb : headsB k = boolToSym b := Function.update_self k _ _
        simp only [Prog.instr, hne, ↓reduceIte, hkb]
        cases b <;> simp [boolToSym, hcont] <;> rfl
      rw [step_eq_of_raw M cMid _ hinst hentB]
      congr 1; congr 1; congr 1
      funext i
      by_cases hik : i = k
      · subst hik; simp only [cMid, ↓reduceIte, Stacks.set_self]
        exact poppedTape_write_zero b tail
      · simp [cMid, hik, stackTape_write_zero]
    have h2 : run M 2 (stackConfig M base (by omega) st) =
        some (stackConfig M (body.entry (base + 2) base) hentB (st.set k tail), []) := by
      simpa using run_two M hstep1 hstep2
    have h12 := run_add M h2 (ih1 hembBody)
    have h123 := run_add M h12 (ih2 hemb)
    simpa [Prog.entry, Nat.add_assoc] using h123

lemma compileProg_correct (M : Machine)
    {p : Prog M.tracks} {st st' : Stacks M.tracks} {out : List Out} {steps : ℕ}
    (hstep : BigStep p st st' out steps) {base exit : ℕ} (hemb : Embedded M p base exit) :
    run M steps (stackConfig M (p.entry base exit) (p.entry_lt base exit _ hemb.hb hemb.he) st) =
      some (stackConfig M exit hemb.he st', out) := by
  cases M
  exact compileProg_correct_aux hstep hemb

def buildMachine {K : ℕ} (rN rD rDone : Fin (K + 1)) (pInit pNext : Prog K) : Machine where
  tracks := K
  states := 5 + pInit.size + pNext.size
  instruction q heads :=
    let S := 5 + pInit.size + pNext.size
    let b1 := 5
    let b2 := 5 + pInit.size
    let raw : Option (RawAct K) :=
      if q.val = 0 then
        if heads 0 = 1 then
          some ⟨0, Function.update (fun _ => 0) rN 1,
            Function.update (Function.update (fun _ => none) 0 (some Dir.right)) rN (some Dir.right), none⟩
        else if heads 0 = 2 then
          some ⟨1, fun _ => 0, Function.update (fun _ => none) 0 (some Dir.right), none⟩
        else
          some ⟨4, fun _ => 0, fun _ => none, none⟩
      else if q.val = 1 then
        if heads 0 = 1 then
          some ⟨1, Function.update (fun _ => 0) rD 1,
            Function.update (Function.update (fun _ => none) 0 (some Dir.right)) rD (some Dir.right), none⟩
        else
          some ⟨pInit.entry b1 2, fun _ => 0, fun _ => none, none⟩
      else if q.val = 2 then
        some ⟨3, fun _ => 0, Function.update (fun _ => none) rDone (some Dir.left), none⟩
      else if q.val = 3 then
        if heads rDone = 0 then
          some ⟨pNext.entry b2 2, fun _ => 0, Function.update (fun _ => none) rDone (some Dir.right), none⟩
        else if heads rDone = 1 then
          some ⟨pNext.entry b2 2, fun _ => 0, fun _ => none, none⟩
        else
          some ⟨4, fun _ => 0, fun _ => none, none⟩
      else if q.val = 4 then
        none
      else if q.val < b2 then
        pInit.instr b1 2 q.val heads
      else
        pNext.instr b2 2 q.val heads
    raw.map (@RawAct.toAction K S)

def preambleStacks {K : ℕ} (rN rD : Fin (K + 1)) (n d : ℕ) : Stacks K :=
  Function.update (Function.update (fun _ => []) rN (List.replicate n false)) rD (List.replicate d false)

lemma buildMachine_emb_init {K : ℕ} (rN rD rDone : Fin (K + 1)) (pInit pNext : Prog K) :
    Embedded (buildMachine rN rD rDone pInit pNext) pInit 5 2 := by
  refine ⟨by dsimp [buildMachine]; omega, by dsimp [buildMachine]; omega, fun q hq heads => ?_⟩
  simp only [buildMachine]
  have h0 : q ≠ 0 := by omega
  have h1 : q ≠ 1 := by omega
  have h2 : q ≠ 2 := by omega
  have h3 : q ≠ 3 := by omega
  have h4 : q ≠ 4 := by omega
  have hlt : q < 5 + pInit.size := hq.2
  simp [h0, h1, h2, h3, h4, hlt]

lemma buildMachine_emb_next {K : ℕ} (rN rD rDone : Fin (K + 1)) (pInit pNext : Prog K) :
    Embedded (buildMachine rN rD rDone pInit pNext) pNext (5 + pInit.size) 2 := by
  refine ⟨by dsimp [buildMachine]; omega, by dsimp [buildMachine]; omega, fun q hq heads => ?_⟩
  simp only [buildMachine]
  have h0 : q ≠ 0 := by omega
  have h1 : q ≠ 1 := by omega
  have h2 : q ≠ 2 := by omega
  have h3 : q ≠ 3 := by omega
  have h4 : q ≠ 4 := by omega
  have hnlt : ¬ (q < 5 + pInit.size) := by omega
  simp [h0, h1, h2, h3, h4, hnlt]

lemma buildMachine_preamble {K : ℕ} {rN rD rDone : Fin (K + 1)}
    (hN0 : rN ≠ 0) (hD0 : rD ≠ 0) (hND : rN ≠ rD) (pInit pNext : Prog K) (n d : ℕ) :
    run (buildMachine rN rD rDone pInit pNext) (n + d + 2)
      (initial (buildMachine rN rD rDone pInit pNext) n d) =
      some (stackConfig (buildMachine rN rD rDone pInit pNext) (pInit.entry 5 2)
        (pInit.entry_lt 5 2 _ (buildMachine_emb_init rN rD rDone pInit pNext).hb
          (buildMachine_emb_init rN rD rDone pInit pNext).he)
        (preambleStacks rN rD n d), []) := by
  set M := buildMachine rN rD rDone pInit pNext
  have hst0 : 0 < (buildMachine rN rD rDone pInit pNext).states + 1 := by dsimp [buildMachine]; omega
  have hst1 : 1 < (buildMachine rN rD rDone pInit pNext).states + 1 := by dsimp [buildMachine]; omega
  have hscan0 : ∀ (k : ℕ) (acc : List Bool) (rest : List Symbol),
      run (buildMachine rN rD rDone pInit pNext) k ⟨⟨0, hst0⟩, fun i : Fin (K + 1) =>
        if i = 0 then Tape.mk' (ListBlank.mk []) (ListBlank.mk (List.replicate k 1 ++ rest))
        else if i = rN then stackTape acc
        else stackTape []⟩ =
      some (⟨⟨0, hst0⟩, fun i : Fin (K + 1) =>
        if i = 0 then Tape.mk' (ListBlank.mk []) (ListBlank.mk rest)
        else if i = rN then stackTape (List.replicate k false ++ acc)
        else stackTape []⟩, []) := by
    intro k
    induction k with
    | zero => intro acc rest; simp [run]
    | succ k ih =>
      intro acc rest
      let c0 : Config (buildMachine rN rD rDone pInit pNext) := ⟨⟨0, hst0⟩, fun i : Fin (K + 1) =>
        if i = 0 then Tape.mk' (ListBlank.mk []) (ListBlank.mk (List.replicate (k + 1) 1 ++ rest))
        else if i = rN then stackTape acc
        else stackTape []⟩
      have h1 : step (buildMachine rN rD rDone pInit pNext) c0 =
        some (⟨⟨0, hst0⟩, fun i : Fin (K + 1) =>
          if i = 0 then Tape.mk' (ListBlank.mk []) (ListBlank.mk (List.replicate k 1 ++ rest))
          else if i = rN then stackTape (false :: acc)
          else stackTape []⟩, none) := by
        have hh0 : (c0.tape 0).head = 1 := by
          change (Tape.mk' (ListBlank.mk []) (ListBlank.mk (List.replicate (k + 1) 1 ++ rest))).head = 1
          simp [List.replicate_succ, ListBlank.head_mk]
        have hinst : (buildMachine rN rD rDone pInit pNext).instruction c0.state
            (fun i => (c0.tape i).head) =
            some (RawAct.mk 0 (Function.update (fun _ => 0) rN 1)
              (Function.update (Function.update (fun _ => none) 0 (some Dir.right)) rN (some Dir.right)) none).toAction := by
          dsimp only [buildMachine]
          simp only [c0, ↓reduceIte]
          change Option.map _ (if (c0.tape 0).head = 1 then _ else _) = _
          rw [hh0]
          simp
        rw [step_eq_of_raw (buildMachine rN rD rDone pInit pNext) c0 _ hinst hst0]
        congr 1; congr 1; congr 1
        funext i
        dsimp only [buildMachine] at i ⊢
        change (let t := (c0.tape i).write (Function.update (fun _ => (0 : Symbol)) rN 1 i)
          match Function.update (Function.update (fun _ => none) 0 (some Dir.right)) rN (some Dir.right) i with
          | none => t | some dir => t.move dir) = _
        by_cases hi0 : i = 0
        · rw [hi0]
          have h0N : (0 : Fin (K + 1)) ≠ rN := hN0.symm
          simp only [c0, ↓reduceIte, Function.update_of_ne h0N, Function.update_self, List.replicate_succ,
            List.cons_append, Tape.write_mk', Tape.move_right_mk', ListBlank.tail_mk, List.tail_cons,
            ListBlank.cons_mk, ListBlank.head_mk, List.headI_cons, listBlank_singleton_zero]
        · by_cases hiN : i = rN
          · rw [hiN]
            simp only [c0, hN0, ↓reduceIte, Function.update_self]
            simpa [boolToSym] using stackTape_push acc false
          · simp [c0, hi0, hiN, stackTape_write_zero]
      have hnext := ih (false :: acc) rest
      have hrep : List.replicate k false ++ false :: acc = List.replicate (k + 1) false ++ acc := by
        rw [List.replicate_succ', List.append_assoc]; rfl
      rw [hrep] at hnext
      have hcomb := run_add (buildMachine rN rD rDone pInit pNext) (run_one _ h1) hnext
      simpa [c0, Nat.add_comm] using hcomb
  have hsep : step (buildMachine rN rD rDone pInit pNext) ⟨⟨0, hst0⟩, fun i : Fin (K + 1) =>
      if i = 0 then Tape.mk' (ListBlank.mk []) (ListBlank.mk (2 :: List.replicate d 1))
      else if i = rN then stackTape (List.replicate n false)
      else stackTape []⟩ =
    some (⟨⟨1, hst1⟩, fun i : Fin (K + 1) =>
      if i = 0 then Tape.mk' (ListBlank.mk []) (ListBlank.mk (List.replicate d 1))
      else if i = rN then stackTape (List.replicate n false)
      else stackTape []⟩, none) := by
    let c0 : Config (buildMachine rN rD rDone pInit pNext) := ⟨⟨0, hst0⟩, fun i : Fin (K + 1) =>
      if i = 0 then Tape.mk' (ListBlank.mk []) (ListBlank.mk (2 :: List.replicate d 1))
      else if i = rN then stackTape (List.replicate n false)
      else stackTape []⟩
    have hh0 : (c0.tape 0).head = 2 := by
      change (Tape.mk' (ListBlank.mk []) (ListBlank.mk (2 :: List.replicate d 1))).head = 2
      simp [ListBlank.head_mk]
    have h21 : (2 : Symbol) ≠ 1 := by decide
    have hinst : (buildMachine rN rD rDone pInit pNext).instruction c0.state
        (fun i => (c0.tape i).head) =
        some (RawAct.mk 1 (fun _ => 0) (Function.update (fun _ => none) 0 (some Dir.right)) none).toAction := by
      dsimp only [buildMachine]
      simp only [c0, ↓reduceIte]
      change Option.map _ (if (c0.tape 0).head = 1 then _ else if (c0.tape 0).head = 2 then _ else _) = _
      rw [hh0]
      simp only [h21, ↓reduceIte, Option.map_some]
      rfl
    change step _ c0 = _
    rw [step_eq_of_raw (buildMachine rN rD rDone pInit pNext) c0 _ hinst hst1]
    congr 1; congr 1; congr 1
    funext i
    dsimp only [buildMachine] at i ⊢
    change (let t := (c0.tape i).write (0 : Symbol)
      match Function.update (fun _ => none) 0 (some Dir.right) i with
      | none => t | some dir => t.move dir) = _
    by_cases hi0 : i = 0
    · rw [hi0]
      simp only [c0, ↓reduceIte, Function.update_self, Tape.write_mk', Tape.move_right_mk',
        ListBlank.tail_mk, List.tail_cons, ListBlank.cons_mk, ListBlank.head_mk, List.headI_cons,
        listBlank_singleton_zero]
    · by_cases hiN : i = rN
      · rw [hiN]; simp [c0, hN0, stackTape_write_zero]
      · simp [c0, hi0, hiN, stackTape_write_zero]
  have hscan1 : ∀ (k : ℕ) (acc : List Bool),
      run (buildMachine rN rD rDone pInit pNext) k ⟨⟨1, hst1⟩, fun i : Fin (K + 1) =>
        if i = 0 then Tape.mk' (ListBlank.mk []) (ListBlank.mk (List.replicate k 1))
        else if i = rD then stackTape acc
        else if i = rN then stackTape (List.replicate n false)
        else stackTape []⟩ =
      some (⟨⟨1, hst1⟩, fun i : Fin (K + 1) =>
        if i = 0 then Tape.mk' (ListBlank.mk []) (ListBlank.mk [])
        else if i = rD then stackTape (List.replicate k false ++ acc)
        else if i = rN then stackTape (List.replicate n false)
        else stackTape []⟩, []) := by
    intro k
    induction k with
    | zero => intro acc; simp [run]
    | succ k ih =>
      intro acc
      let c0 : Config (buildMachine rN rD rDone pInit pNext) := ⟨⟨1, hst1⟩, fun i : Fin (K + 1) =>
        if i = 0 then Tape.mk' (ListBlank.mk []) (ListBlank.mk (List.replicate (k + 1) 1))
        else if i = rD then stackTape acc
        else if i = rN then stackTape (List.replicate n false)
        else stackTape []⟩
      have h1 : step (buildMachine rN rD rDone pInit pNext) c0 =
        some (⟨⟨1, hst1⟩, fun i : Fin (K + 1) =>
          if i = 0 then Tape.mk' (ListBlank.mk []) (ListBlank.mk (List.replicate k 1))
          else if i = rD then stackTape (false :: acc)
          else if i = rN then stackTape (List.replicate n false)
          else stackTape []⟩, none) := by
        have hh0 : (c0.tape 0).head = 1 := by
          change (Tape.mk' (ListBlank.mk []) (ListBlank.mk (List.replicate (k + 1) 1))).head = 1
          simp [List.replicate_succ, ListBlank.head_mk]
        have hinst : (buildMachine rN rD rDone pInit pNext).instruction c0.state
            (fun i => (c0.tape i).head) =
            some (RawAct.mk 1 (Function.update (fun _ => 0) rD 1)
              (Function.update (Function.update (fun _ => none) 0 (some Dir.right)) rD (some Dir.right)) none).toAction := by
          dsimp only [buildMachine]
          simp only [c0, ↓reduceIte, Nat.one_ne_zero]
          change Option.map _ (if (c0.tape 0).head = 1 then _ else _) = _
          rw [hh0]
          simp
        rw [step_eq_of_raw (buildMachine rN rD rDone pInit pNext) c0 _ hinst hst1]
        congr 1; congr 1; congr 1
        funext i
        dsimp only [buildMachine] at i ⊢
        change (let t := (c0.tape i).write (Function.update (fun _ => (0 : Symbol)) rD 1 i)
          match Function.update (Function.update (fun _ => none) 0 (some Dir.right)) rD (some Dir.right) i with
          | none => t | some dir => t.move dir) = _
        by_cases hi0 : i = 0
        · rw [hi0]
          have h0D : (0 : Fin (K + 1)) ≠ rD := hD0.symm
          simp only [c0, ↓reduceIte, Function.update_of_ne h0D, Function.update_self, List.replicate_succ,
            Tape.write_mk', Tape.move_right_mk', ListBlank.tail_mk, List.tail_cons,
            ListBlank.cons_mk, ListBlank.head_mk, List.headI_cons, listBlank_singleton_zero]
        · by_cases hiD : i = rD
          · rw [hiD]
            simp only [c0, hD0, ↓reduceIte, Function.update_self]
            simpa [boolToSym] using stackTape_push acc false
          · by_cases hiN : i = rN
            · rw [hiN]; simp [c0, hN0, hND, stackTape_write_zero]
            · simp [c0, hi0, hiD, hiN, stackTape_write_zero]
      have hnext := ih (false :: acc)
      have hrep : List.replicate k false ++ false :: acc = List.replicate (k + 1) false ++ acc := by
        rw [List.replicate_succ', List.append_assoc]; rfl
      rw [hrep] at hnext
      have hcomb := run_add (buildMachine rN rD rDone pInit pNext) (run_one _ h1) hnext
      simpa [c0, Nat.add_comm] using hcomb
  have hent := pInit.entry_lt 5 2 ((buildMachine rN rD rDone pInit pNext).states + 1)
    (buildMachine_emb_init rN rD rDone pInit pNext).hb
    (buildMachine_emb_init rN rD rDone pInit pNext).he
  have hdone : step (buildMachine rN rD rDone pInit pNext) ⟨⟨1, hst1⟩, fun i : Fin (K + 1) =>
      if i = 0 then Tape.mk' (ListBlank.mk []) (ListBlank.mk [])
      else if i = rD then stackTape (List.replicate d false)
      else if i = rN then stackTape (List.replicate n false)
      else stackTape []⟩ =
    some (stackConfig (buildMachine rN rD rDone pInit pNext) (pInit.entry 5 2) hent
      (preambleStacks rN rD n d), none) := by
    let c0 : Config (buildMachine rN rD rDone pInit pNext) := ⟨⟨1, hst1⟩, fun i : Fin (K + 1) =>
      if i = 0 then Tape.mk' (ListBlank.mk []) (ListBlank.mk [])
      else if i = rD then stackTape (List.replicate d false)
      else if i = rN then stackTape (List.replicate n false)
      else stackTape []⟩
    have hh0 : (c0.tape 0).head = 0 := by
      change (Tape.mk' (ListBlank.mk []) (ListBlank.mk ([] : List Symbol))).head = 0
      simp
    have h01 : (0 : Symbol) ≠ 1 := by decide
    have hinst : (buildMachine rN rD rDone pInit pNext).instruction c0.state
        (fun i => (c0.tape i).head) =
        some (RawAct.mk (pInit.entry 5 2) (fun _ => 0) (fun _ => none) none).toAction := by
      dsimp only [buildMachine]
      simp only [c0, ↓reduceIte, Nat.one_ne_zero]
      change Option.map _ (if (c0.tape 0).head = 1 then _ else _) = _
      rw [hh0]
      simp only [h01, ↓reduceIte, Option.map_some]
    change step _ c0 = _
    rw [step_eq_of_raw (buildMachine rN rD rDone pInit pNext) c0 _ hinst hent]
    congr 1; congr 1; congr 1
    funext i
    dsimp only [buildMachine] at i ⊢
    change (c0.tape i).write (0 : Symbol) = stackTape (preambleStacks rN rD n d i)
    by_cases hi0 : i = 0
    · rw [hi0]
      simp only [c0, ↓reduceIte, preambleStacks, Function.update_of_ne hD0.symm, Function.update_of_ne hN0.symm]
      exact stackTape_write_zero []
    · by_cases hiD : i = rD
      · rw [hiD]; simp [c0, hD0, preambleStacks, stackTape_write_zero]
      · by_cases hiN : i = rN
        · rw [hiN]; simp [c0, hN0, hND, preambleStacks, stackTape_write_zero]
        · simp [c0, hi0, hiD, hiN, preambleStacks, stackTape_write_zero]
  have hinit_eq : initial (buildMachine rN rD rDone pInit pNext) n d =
      ⟨⟨0, hst0⟩, fun i : Fin (K + 1) =>
        if i = 0 then Tape.mk' (ListBlank.mk []) (ListBlank.mk (List.replicate n 1 ++ (2 :: List.replicate d 1)))
        else if i = rN then stackTape []
        else stackTape []⟩ := by
    unfold initial
    congr 1
    funext i
    dsimp only [buildMachine] at i ⊢
    change Tape.mk₁ (if i = 0 then List.replicate n 1 ++ [2] ++ List.replicate d 1 else []) = _
    by_cases hi0 : i = 0
    · rw [hi0]; simp only [↓reduceIte, List.append_assoc, List.singleton_append]; rfl
    · by_cases hiN : i = rN
      · rw [hiN]; simp only [hN0, ↓reduceIte]; rfl
      · simp only [hi0, hiN, ↓reduceIte]; rfl
  rw [hinit_eq]
  have hp1 := hscan0 n [] (2 :: List.replicate d 1)
  simp only [List.append_nil] at hp1
  have hp2 := run_add (buildMachine rN rD rDone pInit pNext) hp1 (run_one _ hsep)
  have hmid_eq : (⟨⟨1, hst1⟩, fun i : Fin (K + 1) =>
        if i = 0 then Tape.mk' (ListBlank.mk []) (ListBlank.mk (List.replicate d 1))
        else if i = rN then stackTape (List.replicate n false)
        else stackTape []⟩ : Config (buildMachine rN rD rDone pInit pNext)) =
      ⟨⟨1, hst1⟩, fun i : Fin (K + 1) =>
        if i = 0 then Tape.mk' (ListBlank.mk []) (ListBlank.mk (List.replicate d 1))
        else if i = rD then stackTape []
        else if i = rN then stackTape (List.replicate n false)
        else stackTape []⟩ := by
    congr 1
    funext i
    by_cases hi0 : i = 0
    · rw [hi0]; simp
    · by_cases hiD : i = rD
      · rw [hiD]; simp [hD0, hND.symm]
      · simp [hi0, hiD]
  rw [hmid_eq] at hp2
  have hp3 := hscan1 d []
  simp only [List.append_nil] at hp3
  have hp4 := run_add (buildMachine rN rD rDone pInit pNext)
    (run_add (buildMachine rN rD rDone pInit pNext) hp2 hp3) (run_one _ hdone)
  have hsteps : n + 1 + d + 1 = n + d + 2 := by omega
  simpa [hsteps] using hp4

lemma buildMachine_outer_cont {K : ℕ} (rN rD rDone : Fin (K + 1)) (pInit pNext : Prog K)
    {st st' : Stacks K} {out : List Out} {s : ℕ}
    (hdone : st rDone = []) (hnext : BigStep pNext st st' out s) :
    run (buildMachine rN rD rDone pInit pNext) (2 + s)
      (stackConfig (buildMachine rN rD rDone pInit pNext) 2 (by dsimp [buildMachine]; omega) st) =
      some (stackConfig (buildMachine rN rD rDone pInit pNext) 2 (by dsimp [buildMachine]; omega) st', out) := by
  have hst2 : 2 < (buildMachine rN rD rDone pInit pNext).states + 1 := by dsimp [buildMachine]; omega
  have hst3 : 3 < (buildMachine rN rD rDone pInit pNext).states + 1 := by dsimp [buildMachine]; omega
  have hemb := buildMachine_emb_next rN rD rDone pInit pNext
  have hent := pNext.entry_lt (5 + pInit.size) 2 ((buildMachine rN rD rDone pInit pNext).states + 1) hemb.hb hemb.he
  have h1 : step (buildMachine rN rD rDone pInit pNext)
      (stackConfig (buildMachine rN rD rDone pInit pNext) 2 hst2 st) =
      some (stackConfig (buildMachine rN rD rDone pInit pNext) 3 hst3 st, none) := by
    have hinst : (buildMachine rN rD rDone pInit pNext).instruction
        (stackConfig (buildMachine rN rD rDone pInit pNext) 2 hst2 st).state
        (fun i => ((stackConfig (buildMachine rN rD rDone pInit pNext) 2 hst2 st).tape i).head) =
        some (RawAct.mk 3 (fun _ => 0) (Function.update (fun _ => none) rDone (some Dir.left)) none).toAction := by
      simp [buildMachine, stackConfig]
    rw [step_eq_of_raw (buildMachine rN rD rDone pInit pNext) _ _ hinst hst3]
    congr 1; congr 1; congr 1
    funext i
    dsimp only [buildMachine] at i ⊢
    change (let t := (stackTape (st i)).write (0 : Symbol)
      match Function.update (fun _ => none) rDone (some Dir.left) i with
      | none => t | some dir => t.move dir) = stackTape (st i)
    by_cases hi : i = rDone
    · rw [hi]; simp [hdone, stackTape_pop_empty_left]
    · simp [Function.update_of_ne hi, stackTape_write_zero]
  have h2 : step (buildMachine rN rD rDone pInit pNext)
      (stackConfig (buildMachine rN rD rDone pInit pNext) 3 hst3 st) =
      some (stackConfig (buildMachine rN rD rDone pInit pNext) (pNext.entry (5 + pInit.size) 2) hent st, none) := by
    have hh : (stackTape (st rDone)).head = 0 := stackTape_head _
    have hinst : (buildMachine rN rD rDone pInit pNext).instruction
        (stackConfig (buildMachine rN rD rDone pInit pNext) 3 hst3 st).state
        (fun i => ((stackConfig (buildMachine rN rD rDone pInit pNext) 3 hst3 st).tape i).head) =
        some (RawAct.mk (pNext.entry (5 + pInit.size) 2) (fun _ => 0)
          (Function.update (fun _ => none) rDone (some Dir.right)) none).toAction := by
      simp [buildMachine, stackConfig, hh]
    rw [step_eq_of_raw (buildMachine rN rD rDone pInit pNext) _ _ hinst hent]
    congr 1; congr 1; congr 1
    funext i
    dsimp only [buildMachine] at i ⊢
    change (let t := (stackTape (st i)).write (0 : Symbol)
      match Function.update (fun _ => none) rDone (some Dir.right) i with
      | none => t | some dir => t.move dir) = stackTape (st i)
    by_cases hi : i = rDone
    · rw [hi]; simp [hdone, stackTape_pop_empty_right]
    · simp [Function.update_of_ne hi, stackTape_write_zero]
  have h12 : run (buildMachine rN rD rDone pInit pNext) 2
      (stackConfig (buildMachine rN rD rDone pInit pNext) 2 hst2 st) =
      some (stackConfig (buildMachine rN rD rDone pInit pNext) (pNext.entry (5 + pInit.size) 2) hent st, []) := by
    simpa using run_two _ h1 h2
  simpa using run_add _ h12 (compileProg_correct (buildMachine rN rD rDone pInit pNext) hnext hemb)

lemma buildMachine_outer_halt {K : ℕ} (rN rD rDone : Fin (K + 1)) (pInit pNext : Prog K)
    {st : Stacks K} (hdone : st rDone = [true]) :
    ∃ last, run (buildMachine rN rD rDone pInit pNext) 2
        (stackConfig (buildMachine rN rD rDone pInit pNext) 2 (by dsimp [buildMachine]; omega) st) =
        some (last, []) ∧
      step (buildMachine rN rD rDone pInit pNext) last = none := by
  have hst2 : 2 < (buildMachine rN rD rDone pInit pNext).states + 1 := by dsimp [buildMachine]; omega
  have hst3 : 3 < (buildMachine rN rD rDone pInit pNext).states + 1 := by dsimp [buildMachine]; omega
  have hst4 : 4 < (buildMachine rN rD rDone pInit pNext).states + 1 := by dsimp [buildMachine]; omega
  let cMid : Config (buildMachine rN rD rDone pInit pNext) := ⟨⟨3, hst3⟩, fun i : Fin (K + 1) =>
    if i = rDone then Tape.mk' (ListBlank.mk []) (ListBlank.mk [2]) else stackTape (st i)⟩
  let cHalt : Config (buildMachine rN rD rDone pInit pNext) :=
    stackConfig (buildMachine rN rD rDone pInit pNext) 4 hst4 (st.set rDone [])
  have h1 : step (buildMachine rN rD rDone pInit pNext)
      (stackConfig (buildMachine rN rD rDone pInit pNext) 2 hst2 st) = some (cMid, none) := by
    have hinst : (buildMachine rN rD rDone pInit pNext).instruction
        (stackConfig (buildMachine rN rD rDone pInit pNext) 2 hst2 st).state
        (fun i => ((stackConfig (buildMachine rN rD rDone pInit pNext) 2 hst2 st).tape i).head) =
        some (RawAct.mk 3 (fun _ => 0) (Function.update (fun _ => none) rDone (some Dir.left)) none).toAction := by
      simp [buildMachine, stackConfig]
    rw [step_eq_of_raw (buildMachine rN rD rDone pInit pNext) _ _ hinst hst3]
    congr 1; congr 1; congr 1
    funext i
    dsimp only [buildMachine] at i ⊢
    change (let t := (stackTape (st i)).write (0 : Symbol)
      match Function.update (fun _ => none) rDone (some Dir.left) i with
      | none => t | some dir => t.move dir) = cMid.tape i
    by_cases hi : i = rDone
    · rw [hi]
      simp only [cMid, Function.update_self, ↓reduceIte, hdone]
      simpa [boolToSym] using stackTape_pop_cons_left true []
    · simp [cMid, hi, stackTape_write_zero]
  have h2 : step (buildMachine rN rD rDone pInit pNext) cMid = some (cHalt, none) := by
    have hh : (cMid.tape rDone).head = 2 := by
      simp [cMid, ListBlank.head_mk]
    have h20 : (2 : Symbol) ≠ 0 := by decide
    have h21 : (2 : Symbol) ≠ 1 := by decide
    have hinst : (buildMachine rN rD rDone pInit pNext).instruction cMid.state
        (fun i => (cMid.tape i).head) =
        some (RawAct.mk 4 (fun _ => 0) (fun _ => none) none).toAction := by
      dsimp only [buildMachine]
      simp only [cMid, ↓reduceIte]
      have h30 : (3 : ℕ) ≠ 0 := by decide
      have h31 : (3 : ℕ) ≠ 1 := by decide
      have h32 : (3 : ℕ) ≠ 2 := by decide
      simp only [h30, h31, h32, ↓reduceIte]
      have hh' : (Tape.mk' (ListBlank.mk []) (ListBlank.mk ([2] : List Symbol))).head = 2 := by
        simp [ListBlank.head_mk]
      simp only [hh', h20, h21, ↓reduceIte, Option.map_some]
    rw [step_eq_of_raw (buildMachine rN rD rDone pInit pNext) cMid _ hinst hst4]
    congr 1; congr 1; congr 1
    funext i
    dsimp only [buildMachine] at i ⊢
    change (cMid.tape i).write (0 : Symbol) = stackTape (st.set rDone [] i)
    by_cases hi : i = rDone
    · rw [hi]
      simp only [cMid, ↓reduceIte, Stacks.set_self]
      simpa [boolToSym] using poppedTape_write_zero true []
    · simp [cMid, hi, stackTape_write_zero]
  refine ⟨cHalt, by simpa using run_two _ h1 h2, ?_⟩
  simp [step, cHalt, stackConfig, buildMachine]

end Layer2


section Layer3A

abbrev NK : ℕ := 109
abbrev Reg := Fin (NK + 1)

def R_T0  : Reg := ⟨0, D⟩
def R_T1  : Reg := ⟨1, D⟩
abbrev R_T2  : Reg := ⟨2, D⟩
abbrev R_T3  : Reg := ⟨3, D⟩
abbrev R_T4  : Reg := ⟨4, D⟩
abbrev R_T5  : Reg := ⟨5, D⟩
abbrev R_T6  : Reg := ⟨6, D⟩
abbrev R_T7  : Reg := ⟨7, D⟩
abbrev R_T8  : Reg := ⟨8, D⟩
abbrev R_T9  : Reg := ⟨9, D⟩
abbrev R_SA  : Reg := ⟨10, D⟩
abbrev R_SB  : Reg := ⟨11, D⟩
abbrev R_VA  : Reg := ⟨12, D⟩
abbrev R_VB  : Reg := ⟨13, D⟩
abbrev R_HA  : Reg := ⟨14, D⟩
abbrev R_HB  : Reg := ⟨15, D⟩
abbrev R_CLF : Reg := ⟨16, D⟩
abbrev R_FEQ : Reg := ⟨17, D⟩
abbrev R_FLT : Reg := ⟨18, D⟩

abbrev R_BFS_ROOT : Reg := ⟨20, D⟩
abbrev R_BFS_PHI  : Reg := ⟨21, D⟩
abbrev R_BFS_KEY  : Reg := ⟨22, D⟩
abbrev R_BFS_VIS  : Reg := ⟨23, D⟩
abbrev R_BFS_Q    : Reg := ⟨24, D⟩
abbrev R_BFS_M    : Reg := ⟨25, D⟩
abbrev R_BFS_U    : Reg := ⟨26, D⟩
abbrev R_BFS_I    : Reg := ⟨27, D⟩
abbrev R_BFS_V    : Reg := ⟨28, D⟩
abbrev R_BFS_INV  : Reg := ⟨29, D⟩
abbrev R_BFS_IDX  : Reg := ⟨30, D⟩
abbrev R_BFS_CNT1 : Reg := ⟨31, D⟩
abbrev R_BFS_CNT2 : Reg := ⟨32, D⟩
abbrev R_BFS_TIDX : Reg := ⟨33, D⟩
abbrev R_BFS_EQ   : Reg := ⟨34, D⟩
abbrev R_BFS_LT   : Reg := ⟨35, D⟩
abbrev R_BFS_ONE  : Reg := ⟨36, D⟩

abbrev R_CAN_IN      : Reg := ⟨37, D⟩
abbrev R_CAN_OUT     : Reg := ⟨38, D⟩
abbrev R_CAN_PLACED  : Reg := ⟨39, D⟩
abbrev R_CAN_FULLPHI : Reg := ⟨40, D⟩
abbrev R_CAN_BESTR   : Reg := ⟨41, D⟩
abbrev R_CAN_BESTKEY : Reg := ⟨42, D⟩
abbrev R_CAN_HASBEST : Reg := ⟨43, D⟩
abbrev R_CAN_R       : Reg := ⟨44, D⟩
abbrev R_CAN_INVFULL : Reg := ⟨45, D⟩
abbrev R_CAN_CNT1    : Reg := ⟨46, D⟩
abbrev R_CAN_CNT2    : Reg := ⟨47, D⟩
abbrev R_CAN_EQ      : Reg := ⟨48, D⟩
abbrev R_CAN_LT      : Reg := ⟨49, D⟩
abbrev R_CAN_TMP     : Reg := ⟨50, D⟩
abbrev R_CAN_BESTPHI : Reg := ⟨51, D⟩
abbrev R_CAN_TIDX    : Reg := ⟨52, D⟩
abbrev R_CAN_U       : Reg := ⟨53, D⟩
abbrev R_CAN_V       : Reg := ⟨54, D⟩
abbrev R_CAN_LF      : Reg := ⟨55, D⟩

abbrev R_PAR_IN    : Reg := ⟨56, D⟩
abbrev R_PAR_OUT   : Reg := ⟨57, D⟩
abbrev R_PAR_FOUND : Reg := ⟨58, D⟩
abbrev R_PAR_I     : Reg := ⟨59, D⟩
abbrev R_PAR_U     : Reg := ⟨60, D⟩
abbrev R_PAR_V     : Reg := ⟨61, D⟩
abbrev R_PAR_CNTI  : Reg := ⟨62, D⟩
abbrev R_PAR_CNTU  : Reg := ⟨63, D⟩
abbrev R_PAR_T1    : Reg := ⟨64, D⟩
abbrev R_PAR_T2    : Reg := ⟨65, D⟩
abbrev R_PAR_EQ    : Reg := ⟨66, D⟩
abbrev R_PAR_LT    : Reg := ⟨67, D⟩

abbrev R_VC_P   : Reg := ⟨68, D⟩
abbrev R_VC_MI  : Reg := ⟨69, D⟩
abbrev R_VC_MA  : Reg := ⟨70, D⟩
abbrev R_VC_MB  : Reg := ⟨71, D⟩
abbrev R_VC_C   : Reg := ⟨72, D⟩
abbrev R_VC_OK  : Reg := ⟨73, D⟩
abbrev R_VC_I2  : Reg := ⟨74, D⟩
abbrev R_VC_A2  : Reg := ⟨75, D⟩
abbrev R_VC_B2  : Reg := ⟨76, D⟩
abbrev R_VC_MD2 : Reg := ⟨77, D⟩
abbrev R_VC_LF  : Reg := ⟨78, D⟩
abbrev R_VC_T1  : Reg := ⟨79, D⟩
abbrev R_VC_T2  : Reg := ⟨80, D⟩
abbrev R_VC_EQ  : Reg := ⟨81, D⟩
abbrev R_VC_LT  : Reg := ⟨82, D⟩

abbrev R_EM_LIST : Reg := ⟨83, D⟩
abbrev R_EM_LF   : Reg := ⟨84, D⟩
abbrev R_EM_V    : Reg := ⟨85, D⟩
abbrev R_EM_Y    : Reg := ⟨86, D⟩
abbrev R_EM_CNTY : Reg := ⟨87, D⟩
abbrev R_EM_HAS  : Reg := ⟨88, D⟩
abbrev R_EM_EQ   : Reg := ⟨89, D⟩
abbrev R_EM_LT   : Reg := ⟨90, D⟩

abbrev R_N          : Reg := ⟨91, D⟩
abbrev R_D          : Reg := ⟨92, D⟩
abbrev R_CURR       : Reg := ⟨93, D⟩
abbrev R_MI         : Reg := ⟨94, D⟩
abbrev R_MA         : Reg := ⟨95, D⟩
abbrev R_MB         : Reg := ⟨96, D⟩
abbrev R_MOVES_DONE : Reg := ⟨97, D⟩
abbrev R_DONE       : Reg := ⟨98, D⟩
abbrev R_MAIN_LF    : Reg := ⟨99, D⟩
abbrev R_BT_LF      : Reg := ⟨100, D⟩
abbrev R_BT_PAR     : Reg := ⟨101, D⟩
abbrev R_BT_I       : Reg := ⟨102, D⟩
abbrev R_BT_A       : Reg := ⟨103, D⟩
abbrev R_BT_B       : Reg := ⟨104, D⟩
abbrev R_BT_DONE    : Reg := ⟨105, D⟩
abbrev R_BT_EQ      : Reg := ⟨106, D⟩
abbrev R_BT_LT      : Reg := ⟨107, D⟩
abbrev R_BT_T1      : Reg := ⟨108, D⟩
abbrev R_BT_T2      : Reg := ⟨109, D⟩

lemma reg_ne_of_lt_le {a b : Reg} {k : ℕ} (ha : a.val < k) (hb : k ≤ b.val) : a ≠ b :=
  fun h => by subst h; omega

lemma reg_ne_of_le_lt {a b : Reg} {k : ℕ} (ha : k ≤ a.val) (hb : b.val < k) : a ≠ b :=
  fun h => by subst h; omega

def unaryNat (x : ℕ) : List Bool := List.replicate x false

def flagBool (b : Bool) : List Bool := if b then [true] else []

def encList : List ℕ → List Bool
  | [] => []
  | x :: xs => List.replicate x false ++ (true :: encList xs)

def listWeight : List ℕ → ℕ
  | [] => 0
  | x :: xs => (x + 1) + listWeight xs

@[simp] lemma unaryNat_zero : unaryNat 0 = [] := rfl
@[simp] lemma unaryNat_succ (x : ℕ) : unaryNat (x + 1) = false :: unaryNat x := by
  simp [unaryNat, List.replicate_succ]
@[simp] lemma unaryNat_length (x : ℕ) : (unaryNat x).length = x := by simp [unaryNat]
@[simp] lemma flagBool_false : flagBool false = [] := rfl
@[simp] lemma flagBool_true : flagBool true = [true] := rfl
@[simp] lemma flagBool_length_le (b : Bool) : (flagBool b).length ≤ 1 := by cases b <;> simp [flagBool]

@[simp] lemma encList_nil : encList [] = [] := rfl
@[simp] lemma encList_cons (x : ℕ) (xs : List ℕ) :
    encList (x :: xs) = List.replicate x false ++ (true :: encList xs) := rfl

lemma encList_length (xs : List ℕ) : (encList xs).length = listWeight xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [encList, listWeight, ih]; omega

lemma listWeight_append (xs ys : List ℕ) :
    listWeight (xs ++ ys) = listWeight xs + listWeight ys := by
  induction xs with
  | nil => simp [listWeight]
  | cons x xs ih => simp [listWeight, ih]; omega

lemma listWeight_reverse (xs : List ℕ) : listWeight xs.reverse = listWeight xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [listWeight, listWeight_append, ih]; omega

lemma listWeight_replicate_zero (k : ℕ) : listWeight (List.replicate k 0) = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, listWeight, ih]; omega

lemma listWeight_le_of_forall {xs : List ℕ} {M : ℕ} (h : ∀ x ∈ xs, x ≤ M) :
    listWeight xs ≤ xs.length * (M + 1) := by
  induction xs with
  | nil => simp [listWeight]
  | cons a xs ih =>
    simp only [listWeight, List.length_cons, add_mul, one_mul]
    have h1 := h a (by simp)
    have h2 := ih (fun x hx => h x (by simp [hx]))
    omega

lemma listWeight_set_le (xs : List ℕ) (i v : ℕ) :
    listWeight (xs.set i v) ≤ listWeight xs + v + 1 := by
  induction xs generalizing i with
  | nil => simp [listWeight]
  | cons a xs ih =>
    cases i with
    | zero => simp [listWeight]; omega
    | succ i =>
      simp only [List.set_cons_succ, listWeight]
      have := ih i
      omega

def ScratchClean (st : Stacks NK) : Prop :=
  ∀ r : Reg, r.val < 20 → st r = []

def maxStackLen (n d : ℕ) : ℕ := (d + 2) * (n + 2) * (n + 2)

def Bounded (n d : ℕ) (st : Stacks NK) : Prop :=
  ScratchClean st ∧ ∀ r : Reg, (st r).length ≤ maxStackLen n d

lemma maxStackLen_poly : PolyBound maxStackLen := by
  unfold maxStackLen
  have hd : PolyBound (fun _ d => d + 2) := PolyBound.of_d.add (PolyBound.const 2)
  have hn : PolyBound (fun n _ => n + 2) := PolyBound.of_n.add (PolyBound.const 2)
  exact (hd.mul hn).mul hn

lemma Bounded.set {n d : ℕ} {st : Stacks NK} (hb : Bounded n d st)
    {r : Reg} (hr : 20 ≤ r.val) {v : List Bool} (hv : v.length ≤ maxStackLen n d) :
    Bounded n d (st.set r v) := by
  refine ⟨fun q hq => ?_, fun q => ?_⟩
  · have hne : q ≠ r := fun h => by subst h; omega
    rw [Stacks.set_ne _ _ hne]
    exact hb.1 q hq
  · by_cases hqr : q = r
    · subst hqr; simpa using hv
    · rw [Stacks.set_ne _ _ hqr]; exact hb.2 q

lemma Bounded.len {n d : ℕ} {st : Stacks NK} (hb : Bounded n d st) (r : Reg) :
    (st r).length ≤ maxStackLen n d := hb.2 r

lemma nat_le_maxStackLen (n d x : ℕ) (hx : x ≤ n + d + 2) : x ≤ maxStackLen n d := by
  have h : maxStackLen n d = d * n * n + 4 * d * n + 4 * d + 2 * n * n + 8 * n + 8 := by
    unfold maxStackLen; ring
  omega

lemma mul_add_le_maxStackLen (n d i u : ℕ) (hi : i ≤ d) (hu : u ≤ n) :
    i * n + u ≤ maxStackLen n d := by
  have h1 : i * n ≤ d * n := Nat.mul_le_mul_right n hi
  have h : maxStackLen n d = d * n * n + 4 * (d * n) + 4 * d + 2 * n * n + 8 * n + 8 := by
    unfold maxStackLen; ring
  omega

lemma flatOfTuple_weight_le {n d : ℕ} (s : PermTuple n d) :
    listWeight (flatOfTuple s) ≤ maxStackLen n d := by
  have hmem : ∀ x ∈ flatOfTuple s, x ≤ n := by
    intro x hx
    unfold flatOfTuple at hx
    simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hx
    rcases hx with ⟨i, y, rfl⟩
    exact Nat.le_of_lt (s i y).isLt
  have h1 := listWeight_le_of_forall hmem
  rw [flatOfTuple_length] at h1
  have h : maxStackLen n d = d * n * (n + 1) + 3 * d * n + 4 * d + 2 * n * n + 8 * n + 8 := by
    unfold maxStackLen; ring
  omega

lemma bfsKey_weight_le {n d : ℕ} (s : PermTuple n d) (r : Fin n) :
    listWeight (bfsKey s r) ≤ maxStackLen n d := by
  unfold bfsKey
  set phi := bfsOrder s r
  have hm : phi.length ≤ n := by simpa using (bfsOrder_nodup s r).length_le_card
  have htail_len : ((List.finRange d).flatMap fun i => phi.map fun u => phi.idxOf (s i u)).length =
      d * phi.length := by
    rw [list_flatMap_length_const _ _ phi.length (fun _ _ => by simp), List.length_finRange]
  have htail_mem : ∀ x ∈ ((List.finRange d).flatMap fun i => phi.map fun u => phi.idxOf (s i u)),
      x ≤ n := by
    intro x hx
    simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hx
    rcases hx with ⟨i, u, hu, rfl⟩
    have hcl : s i u ∈ phi := bfsOrder_closed s r u hu i
    have hlt : phi.idxOf (s i u) < phi.length := List.idxOf_lt_length_of_mem hcl
    omega
  have hw := listWeight_le_of_forall htail_mem
  rw [htail_len] at hw
  have h1 : d * phi.length * (n + 1) ≤ d * n * (n + 1) :=
    Nat.mul_le_mul_right (n + 1) (Nat.mul_le_mul_left d hm)
  simp only [listWeight]
  have h : maxStackLen n d = d * n * (n + 1) + 3 * d * n + 4 * d + 2 * n * n + 8 * n + 8 := by
    unfold maxStackLen; ring
  omega

def Exec (p : Prog NK) (st : Stacks NK) (P : Stacks NK → ℕ → Prop) : Prop :=
  ∃ st' s, BigStep p st st' [] s ∧ P st' s

def Runs (p : Prog NK) (st : Stacks NK) (P : Stacks NK → List Out → ℕ → Prop) : Prop :=
  ∃ st' out s, BigStep p st st' out s ∧ P st' out s

lemma Exec.of_bigStep {p : Prog NK} {st st' : Stacks NK} {s : ℕ}
    (hb : BigStep p st st' [] s) {P : Stacks NK → ℕ → Prop} (hp : P st' s) :
    Exec p st P := ⟨st', s, hb, hp⟩

lemma Exec.mono {p : Prog NK} {st : Stacks NK} {P Q : Stacks NK → ℕ → Prop}
    (h : Exec p st P) (hPQ : ∀ st' s, P st' s → Q st' s) : Exec p st Q := by
  rcases h with ⟨st', s, hb, hp⟩
  exact ⟨st', s, hb, hPQ st' s hp⟩

lemma Exec.seq {p1 p2 : Prog NK} {st : Stacks NK} {P1 P2 : Stacks NK → ℕ → Prop}
    (h1 : Exec p1 st P1)
    (h2 : ∀ st1 s1, P1 st1 s1 → Exec p2 st1 (fun st2 s2 => P2 st2 (s1 + s2))) :
    Exec (.seq p1 p2) st P2 := by
  rcases h1 with ⟨st1, s1, hb1, hp1⟩
  rcases h2 st1 s1 hp1 with ⟨st2, s2, hb2, hp2⟩
  exact ⟨st2, s1 + s2, by simpa using BigStep.seq p1 p2 st st1 st2 [] [] s1 s2 hb1 hb2, hp2⟩

lemma Exec.step_big {p1 p2 : Prog NK} {st st1 : Stacks NK} {s1 : ℕ}
    {P : Stacks NK → ℕ → Prop}
    (h1 : BigStep p1 st st1 [] s1)
    (h2 : Exec p2 st1 (fun st2 s2 => P st2 (s1 + s2))) :
    Exec (.seq p1 p2) st P :=
  Exec.seq (Exec.of_bigStep h1 (P := fun st' s => st' = st1 ∧ s = s1) ⟨rfl, rfl⟩)
    (fun _ _ ⟨hA, hB⟩ => by subst hA; subst hB; exact h2)

lemma Exec.skip {st : Stacks NK} {P : Stacks NK → ℕ → Prop} (hp : P st 0) :
    Exec .skip st P := ⟨st, 0, .skip st, hp⟩

lemma Runs.of_exec {p : Prog NK} {st : Stacks NK} {P : Stacks NK → ℕ → Prop}
    (h : Exec p st P) : Runs p st (fun st' out s => out = [] ∧ P st' s) := by
  rcases h with ⟨st', s, hb, hp⟩
  exact ⟨st', [], s, hb, rfl, hp⟩

lemma Runs.seq {p1 p2 : Prog NK} {st : Stacks NK}
    {P1 P2 : Stacks NK → List Out → ℕ → Prop}
    (h1 : Runs p1 st P1)
    (h2 : ∀ st1 o1 s1, P1 st1 o1 s1 → Runs p2 st1 (fun st2 o2 s2 => P2 st2 (o1 ++ o2) (s1 + s2))) :
    Runs (.seq p1 p2) st P2 := by
  rcases h1 with ⟨st1, o1, s1, hb1, hp1⟩
  rcases h2 st1 o1 s1 hp1 with ⟨st2, o2, s2, hb2, hp2⟩
  exact ⟨st2, o1 ++ o2, s1 + s2, .seq p1 p2 st st1 st2 o1 o2 s1 s2 hb1 hb2, hp2⟩

lemma Runs.mono {p : Prog NK} {st : Stacks NK} {P Q : Stacks NK → List Out → ℕ → Prop}
    (h : Runs p st P) (hPQ : ∀ st' out s, P st' out s → Q st' out s) : Runs p st Q := by
  rcases h with ⟨st', out, s, hb, hp⟩
  exact ⟨st', out, s, hb, hPQ st' out s hp⟩

lemma Exec.forLoop (cnt : Reg) (body : Prog NK)
    (Inv : ℕ → Stacks NK → Prop) (stepB : ℕ)
    (hInv_set : ∀ k st v, Inv k st → Inv k (st.set cnt v))
    (hbody : ∀ k st, Inv (k + 1) st → st cnt = unaryNat k →
      Exec body st (fun st' s => Inv k st' ∧ st' cnt = unaryNat k ∧ s ≤ stepB)) :
    ∀ k st, Inv k st → st cnt = unaryNat k →
      Exec (.loop .whileFalse cnt body) st
        (fun st' s => Inv 0 st' ∧ st' cnt = [] ∧ s ≤ k * (stepB + 2) + 2) := by
  intro k
  induction k with
  | zero =>
    intro st hinv hcnt
    refine ⟨st, 2, .loop_empty .whileFalse cnt body st hcnt, hinv, hcnt, by omega⟩
  | succ k ih =>
    intro st hinv hcnt
    have hcnt' : st cnt = false :: unaryNat k := by simpa using hcnt
    rcases hbody k (st.set cnt (unaryNat k)) (hInv_set (k + 1) st _ hinv) (by simp) with
      ⟨st1, s1, hb1, hinv1, hcnt1, hs1⟩
    rcases ih st1 hinv1 hcnt1 with ⟨st2, s2, hb2, hinv2, hcnt2, hs2⟩
    refine ⟨st2, 2 + s1 + s2, ?_, hinv2, hcnt2, ?_⟩
    · simpa using BigStep.loop_cont .whileFalse cnt body st false (unaryNat k) st1 st2 [] [] s1 s2
        hcnt' rfl hb1 hb2
    · rw [add_mul, one_mul]; omega

lemma Runs.forLoop (cnt : Reg) (body : Prog NK)
    (Inv : ℕ → Stacks NK → Prop) (outOf : ℕ → List Out) (stepB : ℕ)
    (hInv_set : ∀ k st v, Inv k st → Inv k (st.set cnt v))
    (hbody : ∀ k st, Inv (k + 1) st → st cnt = unaryNat k →
      Runs body st (fun st' out s => Inv k st' ∧ st' cnt = unaryNat k ∧ out = outOf k ∧ s ≤ stepB)) :
    ∀ k st, Inv k st → st cnt = unaryNat k →
      Runs (.loop .whileFalse cnt body) st
        (fun st' out s => Inv 0 st' ∧ st' cnt = [] ∧
          out = ((List.range k).reverse.flatMap outOf) ∧ s ≤ k * (stepB + 2) + 2) := by
  intro k
  induction k with
  | zero =>
    intro st hinv hcnt
    refine ⟨st, [], 2, .loop_empty .whileFalse cnt body st hcnt, hinv, hcnt, rfl, by omega⟩
  | succ k ih =>
    intro st hinv hcnt
    have hcnt' : st cnt = false :: unaryNat k := by simpa using hcnt
    rcases hbody k (st.set cnt (unaryNat k)) (hInv_set (k + 1) st _ hinv) (by simp) with
      ⟨st1, o1, s1, hb1, hinv1, hcnt1, ho1, hs1⟩
    rcases ih st1 hinv1 hcnt1 with ⟨st2, o2, s2, hb2, hinv2, hcnt2, ho2, hs2⟩
    refine ⟨st2, o1 ++ o2, 2 + s1 + s2,
      .loop_cont .whileFalse cnt body st false (unaryNat k) st1 st2 o1 o2 s1 s2 hcnt' rfl hb1 hb2,
      hinv2, hcnt2, ?_, ?_⟩
    · rw [ho1, ho2, List.range_succ, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.flatMap_cons]
    · rw [add_mul, one_mul]; omega

def clear (k : Reg) : Prog NK := .loop .whileNonEmpty k .skip

lemma bigStep_clear (k : Reg) (st : Stacks NK) :
    BigStep (clear k) st (st.set k []) [] (2 * (st k).length + 2) := by
  generalize hl : st k = l
  induction l generalizing st with
  | nil =>
    have hset : st.set k [] = st := by
      funext r; by_cases h : r = k
      · subst h; simp [hl]
      · simp [h]
    rw [hset]
    simpa [clear] using BigStep.loop_empty .whileNonEmpty k .skip st hl
  | cons b tail ih =>
    have htail := ih (st.set k tail) (by simp)
    have hset : (st.set k tail).set k [] = st.set k [] := by
      funext r; by_cases h : r = k <;> simp [h]
    rw [hset] at htail
    have hcomb := BigStep.loop_cont .whileNonEmpty k .skip st b tail (st.set k tail) (st.set k [])
      [] [] 0 (2 * tail.length + 2) hl rfl (.skip _) htail
    have hsteps : 2 + 0 + (2 * tail.length + 2) = 2 * (b :: tail).length + 2 := by simp; omega
    simpa [clear, hsteps] using hcomb

def setFlag (k : Reg) (b : Bool) : Prog NK :=
  if b then .seq (clear k) (.push k true) else clear k

lemma bigStep_setFlag (k : Reg) (b : Bool) (st : Stacks NK) :
    BigStep (setFlag k b) st (st.set k (flagBool b)) []
      (2 * (st k).length + 2 + if b then 1 else 0) := by
  cases b with
  | false => simpa [setFlag, flagBool] using bigStep_clear k st
  | true =>
    have h1 := bigStep_clear k st
    have h2 := BigStep.push k true (st.set k [])
    have hset : (st.set k []).set k (true :: (st.set k []) k) = st.set k [true] := by
      funext r; by_cases h : r = k <;> simp [h]
    rw [hset] at h2
    simpa [setFlag, flagBool] using BigStep.seq _ _ _ _ _ _ _ _ _ h1 h2

def ifFlag (k : Reg) (pThen pElse : Prog NK) : Prog NK :=
  .pop k pElse pElse pThen

lemma exec_ifFlag {k : Reg} {pThen pElse : Prog NK} {st : Stacks NK} {b : Bool}
    {P : Stacks NK → ℕ → Prop} (hk : st k = flagBool b)
    (hbr : Exec (if b then pThen else pElse) (st.set k []) (fun st' s => P st' (2 + s))) :
    Exec (ifFlag k pThen pElse) st P := by
  cases b with
  | false =>
    have hset : st.set k [] = st := by
      funext r; by_cases h : r = k
      · subst h; simp [hk]
      · simp [h]
    rw [hset] at hbr
    rcases hbr with ⟨st', s, hb, hp⟩
    exact ⟨st', 2 + s, .pop_empty k pElse pElse pThen st st' [] s hk hb, hp⟩
  | true =>
    rcases hbr with ⟨st', s, hb, hp⟩
    exact ⟨st', 2 + s, .pop_true k pElse pElse pThen st [] st' [] s hk hb, hp⟩

lemma runs_ifFlag {k : Reg} {pThen pElse : Prog NK} {st : Stacks NK} {b : Bool}
    {P : Stacks NK → List Out → ℕ → Prop} (hk : st k = flagBool b)
    (hbr : Runs (if b then pThen else pElse) (st.set k []) (fun st' out s => P st' out (2 + s))) :
    Runs (ifFlag k pThen pElse) st P := by
  cases b with
  | false =>
    have hset : st.set k [] = st := by
      funext r; by_cases h : r = k
      · subst h; simp [hk]
      · simp [h]
    rw [hset] at hbr
    rcases hbr with ⟨st', out, s, hb, hp⟩
    exact ⟨st', out, 2 + s, .pop_empty k pElse pElse pThen st st' out s hk hb, hp⟩
  | true =>
    rcases hbr with ⟨st', out, s, hb, hp⟩
    exact ⟨st', out, 2 + s, .pop_true k pElse pElse pThen st [] st' out s hk hb, hp⟩

def incNat (k : Reg) : Prog NK := .push k false

lemma bigStep_incNat (k : Reg) (st : Stacks NK) (x : ℕ) (hx : st k = unaryNat x) :
    BigStep (incNat k) st (st.set k (unaryNat (x + 1))) [] 1 := by
  have h := BigStep.push k false st
  simpa [incNat, hx, unaryNat_succ] using h

def addMoveNat (src dst : Reg) : Prog NK :=
  .loop .whileFalse src (.push dst false)

lemma bigStep_addMoveNat {src dst : Reg} (hne : src ≠ dst) (st : Stacks NK) (a b : ℕ)
    (ha : st src = unaryNat a) (hb : st dst = unaryNat b) :
    BigStep (addMoveNat src dst) st ((st.set src []).set dst (unaryNat (a + b))) [] (3 * a + 2) := by
  induction a generalizing st b with
  | zero =>
    have hset : (st.set src []).set dst (unaryNat (0 + b)) = st := by
      funext r; by_cases hr : r = dst
      · subst hr; simp [hb]
      · by_cases hs : r = src
        · subst hs; simp [ha, hr]
        · simp [hr, hs]
    rw [hset]
    simpa [addMoveNat] using BigStep.loop_empty .whileFalse src (.push dst false) st ha
  | succ a ih =>
    have ha' : st src = false :: unaryNat a := by simpa using ha
    set st1 := (st.set src (unaryNat a)).set dst (unaryNat (b + 1))
    have hpush : BigStep (.push dst false) (st.set src (unaryNat a)) st1 [] 1 := by
      have h := BigStep.push dst false (st.set src (unaryNat a))
      have hd : (st.set src (unaryNat a)) dst = unaryNat b := by rw [Stacks.set_ne _ _ hne.symm]; exact hb
      simpa [st1, hd, unaryNat_succ] using h
    have hrest := ih st1 (b + 1) (by simp [st1, hne]) (by simp [st1])
    have hset : (st1.set src []).set dst (unaryNat (a + (b + 1))) =
        (st.set src []).set dst (unaryNat (a + 1 + b)) := by
      funext r
      have hadd : a + (b + 1) = a + 1 + b := by omega
      by_cases hr : r = dst
      · subst hr; simp [hadd]
      · by_cases hs : r = src
        · subst hs; simp [hr]
        · simp [st1, hr, hs]
    rw [hset] at hrest
    have hcomb := BigStep.loop_cont .whileFalse src (.push dst false) st false (unaryNat a)
      st1 _ [] [] 1 (3 * a + 2) ha' rfl hpush hrest
    have hsteps : 2 + 1 + (3 * a + 2) = 3 * (a + 1) + 2 := by omega
    simpa [addMoveNat, hsteps] using hcomb

lemma bigStep_dupLoop {src dst : Reg} (hne : src ≠ dst) (hs : src ≠ R_T0) (hd : dst ≠ R_T0) :
    ∀ (k : ℕ) (st0 : Stacks NK) (l : List Bool) (c : ℕ),
      st0 src = unaryNat k → st0 dst = l → st0 R_T0 = unaryNat c →
      BigStep (.loop .whileFalse src (.seq (.push dst false) (.push R_T0 false))) st0
        (((st0.set src []).set dst (List.replicate k false ++ l)).set R_T0 (unaryNat (k + c)))
        [] (4 * k + 2) := by
  intro k
  induction k with
  | zero =>
    intro st0 l c hk hl hc
    have hset : (((st0.set src []).set dst (List.replicate 0 false ++ l)).set R_T0 (unaryNat (0 + c))) = st0 := by
      funext r; by_cases h1 : r = R_T0
      · subst h1; simp [hc]
      · by_cases h2 : r = dst
        · subst h2; simp [hl, h1]
        · by_cases h3 : r = src
          · subst h3; simp [hk, h1, h2]
          · simp [h1, h2, h3]
    rw [hset]
    simpa using BigStep.loop_empty .whileFalse src _ st0 hk
  | succ k ih =>
    intro st0 l c hk hl hc
    have hk' : st0 src = false :: unaryNat k := by simpa using hk
    set stA := st0.set src (unaryNat k)
    set stB := stA.set dst (false :: l)
    set stC := stB.set R_T0 (unaryNat (c + 1))
    have hp1 : BigStep (.push dst false) stA stB [] 1 := by
      have h := BigStep.push dst false stA
      have hdl : stA dst = l := by simp [stA, hne.symm, hl]
      simpa [stB, hdl] using h
    have hp2 : BigStep (.push R_T0 false) stB stC [] 1 := by
      have h := BigStep.push R_T0 false stB
      have hrc : stB R_T0 = unaryNat c := by simp [stB, stA, hd.symm, hs.symm, hc]
      simpa [stC, hrc, unaryNat_succ] using h
    have hbody : BigStep (.seq (.push dst false) (.push R_T0 false)) stA stC [] 2 := by
      simpa using BigStep.seq _ _ _ _ _ _ _ _ _ hp1 hp2
    have hrest := ih stC (false :: l) (c + 1) (by simp [stC, stB, stA, hs, hne])
      (by simp [stC, stB, hd]) (by simp [stC])
    have hset : (((stC.set src []).set dst (List.replicate k false ++ false :: l)).set R_T0 (unaryNat (k + (c + 1)))) =
        (((st0.set src []).set dst (List.replicate (k + 1) false ++ l)).set R_T0 (unaryNat (k + 1 + c))) := by
      funext r
      have hrep : List.replicate k false ++ false :: l = List.replicate (k + 1) false ++ l := by
        rw [List.replicate_succ', List.append_assoc]; rfl
      have h2 : k + (c + 1) = k + 1 + c := by omega
      by_cases hr1 : r = R_T0
      · subst hr1; simp [h2]
      · by_cases hr2 : r = dst
        · subst hr2; simp [hr1, hrep]
        · by_cases hr3 : r = src
          · subst hr3; simp [hr1, hr2]
          · simp [stC, stB, stA, hr1, hr2, hr3]
    rw [hset] at hrest
    have hcomb := BigStep.loop_cont .whileFalse src _ st0 false (unaryNat k) stC _ [] [] 2 (4 * k + 2)
      hk' rfl hbody hrest
    have hsteps : 2 + 2 + (4 * k + 2) = 4 * (k + 1) + 2 := by omega
    simpa [hsteps] using hcomb

def copyNat (src dst : Reg) : Prog NK :=
  seqs [clear dst,
    .loop .whileFalse src (.seq (.push dst false) (.push R_T0 false)),
    addMoveNat R_T0 src]

lemma bigStep_copyNat {src dst : Reg} (hne : src ≠ dst) (hs : src ≠ R_T0) (hd : dst ≠ R_T0)
    (st : Stacks NK) (a : ℕ) (ha : st src = unaryNat a) (ht0 : st R_T0 = []) :
    BigStep (copyNat src dst) st (st.set dst (unaryNat a)) [] (2 * (st dst).length + 7 * a + 6) := by
  have h1 := bigStep_clear dst st
  have h2 := bigStep_dupLoop hne hs hd a (st.set dst []) [] 0 (by simp [hne, ha]) (by simp) (by simp [hd.symm, ht0])
  set st2 := (((st.set dst []).set src []).set dst (List.replicate a false ++ [])).set R_T0 (unaryNat (a + 0))
  have h3 := bigStep_addMoveNat hs.symm st2 a 0 (by simp [st2]) (by simp [st2, hs, hne])
  have hfinal : (st2.set R_T0 []).set src (unaryNat (a + 0)) = st.set dst (unaryNat a) := by
    funext r
    by_cases hr1 : r = src
    · subst hr1; simp [hne, ha]
    · by_cases hr2 : r = R_T0
      · subst hr2; simp [hr1, hd.symm, ht0]
      · by_cases hr3 : r = dst
        · subst hr3; simp [st2, hr1, hr2, unaryNat]
        · simp [st2, hr1, hr2, hr3]
  rw [hfinal] at h3
  have h23 := BigStep.seq _ _ _ _ _ _ _ _ _ h2 h3
  have h123 := BigStep.seq _ _ _ _ _ _ _ _ _ h1 h23
  have hsteps : (2 * (st dst).length + 2) + ((4 * a + 2) + (3 * a + 2)) = 2 * (st dst).length + 7 * a + 6 := by omega
  simpa [copyNat, seqs, hsteps] using h123

def addNat (src dst : Reg) : Prog NK :=
  seqs [
    .loop .whileFalse src (.seq (.push dst false) (.push R_T0 false)),
    addMoveNat R_T0 src]

lemma bigStep_addNat {src dst : Reg} (hne : src ≠ dst) (hs : src ≠ R_T0) (hd : dst ≠ R_T0)
    (st : Stacks NK) (a b : ℕ) (ha : st src = unaryNat a) (hb : st dst = unaryNat b) (ht0 : st R_T0 = []) :
    BigStep (addNat src dst) st (st.set dst (unaryNat (a + b))) [] (7 * a + 4) := by
  have h1 := bigStep_dupLoop hne hs hd a st (unaryNat b) 0 ha hb ht0
  set st1 := ((st.set src []).set dst (List.replicate a false ++ unaryNat b)).set R_T0 (unaryNat (a + 0))
  have h2 := bigStep_addMoveNat hs.symm st1 a 0 (by simp [st1]) (by simp [st1, hs, hne])
  have hfinal : (st1.set R_T0 []).set src (unaryNat (a + 0)) = st.set dst (unaryNat (a + b)) := by
    funext r
    by_cases hr1 : r = src
    · subst hr1; simp [hne, ha]
    · by_cases hr2 : r = R_T0
      · subst hr2; simp [hr1, hd.symm, ht0]
      · by_cases hr3 : r = dst
        · subst hr3; simp only [st1, Stacks.set_ne _ _ hr1, Stacks.set_ne _ _ hr2, Stacks.set_self,
            unaryNat, List.replicate_add]
        · simp [st1, hr1, hr2, hr3]
  rw [hfinal] at h2
  have h12 := BigStep.seq _ _ _ _ _ _ _ _ _ h1 h2
  have hsteps : (4 * a + 2) + (3 * a + 2) = 7 * a + 4 := by omega
  simpa [addNat, seqs, hsteps] using h12

def mulNat (a b dst : Reg) : Prog NK :=
  seqs [copyNat a R_T1, clear dst, .loop .whileFalse R_T1 (addNat b dst)]

lemma exec_mulNat {a b dst : Reg} (ha20 : 20 ≤ a.val) (hb20 : 20 ≤ b.val) (hd20 : 20 ≤ dst.val)
    (hbd : b ≠ dst) (st : Stacks NK) (x y : ℕ)
    (hx : st a = unaryNat x) (hy : st b = unaryNat y) (hcl : ScratchClean st) :
    Exec (mulNat a b dst) st (fun st' s =>
      st' = st.set dst (unaryNat (x * y)) ∧ s ≤ 2 * (st dst).length + 7 * x + x * (7 * y + 6) + 12) := by
  have ha1 : a ≠ R_T1 := reg_ne_of_le_lt ha20 D
  have ha0 : a ≠ R_T0 := reg_ne_of_le_lt ha20 D
  have h10 : R_T1 ≠ R_T0 := by decide
  have hb0 : b ≠ R_T0 := reg_ne_of_le_lt hb20 D
  have hd0 : dst ≠ R_T0 := reg_ne_of_le_lt hd20 D
  have hb1 : b ≠ R_T1 := reg_ne_of_le_lt hb20 D
  have hd1 : dst ≠ R_T1 := reg_ne_of_le_lt hd20 D
  have ht0 : st R_T0 = [] := hcl R_T0 D
  have ht1 : st R_T1 = [] := hcl R_T1 D
  unfold mulNat seqs
  refine Exec.step_big (bigStep_copyNat ha1 ha0 h10 st x hx ht0) ?_
  refine Exec.step_big (bigStep_clear dst _) ?_
  have hloop := Exec.forLoop R_T1 (addNat b dst)
    (fun k st0 => k ≤ x ∧ st0 = (st.set R_T1 (st0 R_T1)).set dst (unaryNat ((x - k) * y)))
    (7 * y + 4)
    (by
      intro k st0 v ⟨hk, hst0⟩
      refine ⟨hk, ?_⟩
      rw [hst0]
      funext r
      by_cases h1 : r = dst
      · subst h1; simp [hd1]
      · by_cases h2 : r = R_T1
        · subst h2; simp [h1]
        · simp [h1, h2])
    (by
      intro k st0 ⟨hk, hst0⟩ hcnt
      have hst0' : st0 = (st.set R_T1 (unaryNat k)).set dst (unaryNat ((x - (k + 1)) * y)) := by
        simpa [hcnt] using hst0
      have hb_val : st0 b = unaryNat y := by rw [hst0']; simp [hbd, hb1, hy]
      have hd_val : st0 dst = unaryNat ((x - (k + 1)) * y) := by rw [hst0']; simp
      have ht0' : st0 R_T0 = [] := by rw [hst0']; simp [hd0.symm, h10.symm, ht0]
      refine Exec.of_bigStep (bigStep_addNat hbd hb0 hd0 st0 y ((x - (k + 1)) * y) hb_val hd_val ht0') ?_
      refine ⟨⟨by omega, ?_⟩, by simp [hd1.symm, hcnt], by omega⟩
      rw [hst0']
      have hmul : y + (x - (k + 1)) * y = (x - k) * y := by
        have : x - k = (x - (k + 1)) + 1 := by omega
        rw [this, add_mul, one_mul]; omega
      funext r
      by_cases h1 : r = dst
      · subst h1; simp [hmul]
      · by_cases h2 : r = R_T1
        · subst h2; simp [h1]
        · simp [h1, h2])
    x ((st.set R_T1 (unaryNat x)).set dst []) ⟨le_rfl, by simp [hd1.symm]⟩ (by simp [hd1.symm])
  refine Exec.mono hloop ?_
  intro st' s' ⟨⟨_, hst'⟩, hcnt', hs'⟩
  refine ⟨?_, ?_⟩
  · rw [hst', hcnt']
    funext r
    by_cases h1 : r = dst
    · subst h1; simp
    · by_cases h2 : r = R_T1
      · subst h2; simp [h1, ht1]
      · simp [h1, h2]
  · simp [ht1, hd1] at hs' ⊢
    have h7 : 7 * y + 4 + 2 = 7 * y + 6 := by omega
    rw [h7] at hs'; omega

def cmpNat (a b outEq outLt : Reg) : Prog NK :=
  seqs [
    copyNat a R_T1,
    copyNat b R_T2,
    setFlag outEq false,
    setFlag outLt false,
    .push R_T5 true,
    .loop .whileTrue R_T5
      (.pop R_T1
        (.pop R_T2 (setFlag outEq true) (setFlag outLt true) .skip)
        (.pop R_T2 .skip (.push R_T5 true) .skip)
        .skip),
    clear R_T1,
    clear R_T2
  ]

lemma exec_cmpNat {a b outEq outLt : Reg}
    (ha6 : 6 ≤ a.val) (hb6 : 6 ≤ b.val) (he6 : 6 ≤ outEq.val) (hl6 : 6 ≤ outLt.val)
    (heql : outEq ≠ outLt) (st : Stacks NK) (x y : ℕ)
    (hx : st a = unaryNat x) (hy : st b = unaryNat y)
    (ht0 : st R_T0 = []) (ht1 : st R_T1 = []) (ht2 : st R_T2 = []) (ht5 : st R_T5 = []) :
    Exec (cmpNat a b outEq outLt) st (fun st' s =>
      st' = (st.set outEq (flagBool (decide (x = y)))).set outLt (flagBool (decide (x < y))) ∧
      s ≤ 2 * (st outEq).length + 2 * (st outLt).length + 16 * x + 16 * y + 36) := by
  have h10 : R_T1 ≠ R_T0 := by decide
  have h20 : R_T2 ≠ R_T0 := by decide
  have h12 : R_T1 ≠ R_T2 := by decide
  have h15 : R_T1 ≠ R_T5 := by decide
  have h25 : R_T2 ≠ R_T5 := by decide
  have ha0 : a ≠ R_T0 := reg_ne_of_le_lt ha6 D
  have ha1 : a ≠ R_T1 := reg_ne_of_le_lt ha6 D
  have hb0 : b ≠ R_T0 := reg_ne_of_le_lt hb6 D
  have hb1 : b ≠ R_T1 := reg_ne_of_le_lt hb6 D
  have hb2 : b ≠ R_T2 := reg_ne_of_le_lt hb6 D
  have he1 : outEq ≠ R_T1 := reg_ne_of_le_lt he6 D
  have he2 : outEq ≠ R_T2 := reg_ne_of_le_lt he6 D
  have he5 : outEq ≠ R_T5 := reg_ne_of_le_lt he6 D
  have hl1 : outLt ≠ R_T1 := reg_ne_of_le_lt hl6 D
  have hl2 : outLt ≠ R_T2 := reg_ne_of_le_lt hl6 D
  have hl5 : outLt ≠ R_T5 := reg_ne_of_le_lt hl6 D
  let cmpBody : Prog NK :=
    .pop R_T1
      (.pop R_T2 (setFlag outEq true) (setFlag outLt true) .skip)
      (.pop R_T2 .skip (.push R_T5 true) .skip)
      .skip
  have hcmpLoop : ∀ (u v : ℕ) (st0 : Stacks NK),
      st0 R_T1 = unaryNat u → st0 R_T2 = unaryNat v → st0 R_T5 = [true] →
      st0 outEq = [] → st0 outLt = [] →
      Exec (.loop .whileTrue R_T5 cmpBody) st0
        (fun st' s =>
          ∃ u' v', u' ≤ u ∧ v' ≤ v ∧
            st' = (((((st0.set R_T5 []).set R_T1 (unaryNat u')).set R_T2 (unaryNat v')).set outEq
              (flagBool (decide (u = v)))).set outLt (flagBool (decide (u < v)))) ∧
            s ≤ 7 * u + 7 * v + 12) := by
    intro u
    induction u with
    | zero =>
      intro v st0 hu hv h5 heq hlt
      cases v with
      | zero =>
        have hbody : BigStep cmpBody (st0.set R_T5 [])
            ((st0.set R_T5 []).set outEq [true]) [] (2 + (2 + (2 * 0 + 2 + 1))) := by
          apply BigStep.pop_empty _ _ _ _ _ _ _ _ (by simp [h15, hu])
          apply BigStep.pop_empty _ _ _ _ _ _ _ _ (by simp [h25, hv])
          have hsf := bigStep_setFlag outEq true (st0.set R_T5 [])
          simpa [he5, heq, flagBool] using hsf
        have hdone := BigStep.loop_empty .whileTrue R_T5 cmpBody ((st0.set R_T5 []).set outEq [true])
          (by simp [he5.symm])
        have hcomb := BigStep.loop_cont .whileTrue R_T5 cmpBody st0 true [] _ _ [] [] _ _ h5 rfl hbody hdone
        refine ⟨_, _, by simpa using hcomb, 0, 0, le_rfl, le_rfl, ?_, by omega⟩
        funext r
        by_cases hr1 : r = outLt
        · subst hr1; simp [heql.symm, hl5, hlt]
        · by_cases hr2 : r = outEq
          · subst hr2; simp [hr1]
          · by_cases hr3 : r = R_T2
            · subst hr3; simp [hr1, hr2, h25, hv]
            · by_cases hr4 : r = R_T1
              · subst hr4; simp [hr1, hr2, hr3, h15, hu]
              · simp [hr1, hr2, hr3, hr4]
      | succ v =>
        have hv' : (st0.set R_T5 []) R_T2 = false :: unaryNat v := by simp [h25, hv]
        have hbody : BigStep cmpBody (st0.set R_T5 [])
            (((st0.set R_T5 []).set R_T2 (unaryNat v)).set outLt [true]) [] (2 + (2 + (2 * 0 + 2 + 1))) := by
          apply BigStep.pop_empty _ _ _ _ _ _ _ _ (by simp [h15, hu])
          apply BigStep.pop_false _ _ _ _ _ (unaryNat v) _ _ _ hv'
          have hsf := bigStep_setFlag outLt true ((st0.set R_T5 []).set R_T2 (unaryNat v))
          simpa [hl2, hl5, hlt, flagBool] using hsf
        have hdone := BigStep.loop_empty .whileTrue R_T5 cmpBody
          (((st0.set R_T5 []).set R_T2 (unaryNat v)).set outLt [true]) (by simp [hl5.symm, h25.symm])
        have hcomb := BigStep.loop_cont .whileTrue R_T5 cmpBody st0 true [] _ _ [] [] _ _ h5 rfl hbody hdone
        refine ⟨_, _, by simpa using hcomb, 0, v, le_rfl, by omega, ?_, by omega⟩
        funext r
        by_cases hr1 : r = outLt
        · subst hr1; simp
        · by_cases hr2 : r = outEq
          · subst hr2; simp [hr1, he2, he5, heq]
          · by_cases hr3 : r = R_T2
            · subst hr3; simp [hr1, hr2]
            · by_cases hr4 : r = R_T1
              · subst hr4; simp [hr1, hr2, hr3, h15, hu]
              · simp [hr1, hr2, hr3, hr4]
    | succ u ih =>
      intro v st0 hu hv h5 heq hlt
      have hu' : (st0.set R_T5 []) R_T1 = false :: unaryNat u := by simp [h15, hu]
      cases v with
      | zero =>
        have hbody : BigStep cmpBody (st0.set R_T5 [])
            ((st0.set R_T5 []).set R_T1 (unaryNat u)) [] (2 + (2 + 0)) := by
          apply BigStep.pop_false _ _ _ _ _ (unaryNat u) _ _ _ hu'
          apply BigStep.pop_empty _ _ _ _ _ _ _ _ (by simp [h12.symm, h25, hv])
          exact BigStep.skip _
        have hdone := BigStep.loop_empty .whileTrue R_T5 cmpBody ((st0.set R_T5 []).set R_T1 (unaryNat u))
          (by simp [h15.symm])
        have hcomb := BigStep.loop_cont .whileTrue R_T5 cmpBody st0 true [] _ _ [] [] _ _ h5 rfl hbody hdone
        refine ⟨_, _, by simpa using hcomb, u, 0, by omega, le_rfl, ?_, by omega⟩
        funext r
        by_cases hr1 : r = outLt
        · subst hr1; simp [hl1, hl5, hlt]
        · by_cases hr2 : r = outEq
          · subst hr2; simp [hr1, he1, he5, heq]
          · by_cases hr3 : r = R_T2
            · subst hr3; simp [hr1, hr2, h12.symm, h25, hv]
            · by_cases hr4 : r = R_T1
              · subst hr4; simp [hr1, hr2, hr3]
              · simp [hr1, hr2, hr3, hr4]
      | succ v =>
        set st1 := ((st0.set R_T5 []).set R_T1 (unaryNat u)).set R_T2 (unaryNat v)
        set st2 := st1.set R_T5 [true]
        have hbody : BigStep (.pop R_T1 (.pop R_T2 (setFlag outEq true) (setFlag outLt true) .skip)
            (.pop R_T2 .skip (.push R_T5 true) .skip) .skip) (st0.set R_T5 []) st2 [] (2 + (2 + 1)) := by
          apply BigStep.pop_false _ _ _ _ _ (unaryNat u) _ _ _ hu'
          apply BigStep.pop_false _ _ _ _ _ (unaryNat v) _ _ _ (by simp [h12.symm, h25, hv])
          have hp := BigStep.push R_T5 true st1
          simpa [st2, st1, h25.symm, h15.symm] using hp
        rcases ih v st2 (by simp [st2, st1, h15, h12]) (by simp [st2, st1, h25]) (by simp [st2])
          (by simp [st2, st1, he5, he2, he1, heq]) (by simp [st2, st1, hl5, hl2, hl1, hlt]) with
          ⟨st', s', hb', u', v', hu'le, hv'le, hst', hs'⟩
        have hcomb := BigStep.loop_cont .whileTrue R_T5 _ st0 true [] st2 st' [] [] _ s' h5 rfl hbody hb'
        refine ⟨st', _, by simpa using hcomb, u', v', by omega, by omega, ?_, by omega⟩
        rw [hst']
        have heq_iff : (u + 1 = v + 1) ↔ (u = v) := by omega
        have hlt_iff : (u + 1 < v + 1) ↔ (u < v) := by omega
        funext r
        by_cases hr1 : r = outLt
        · subst hr1; simp [hlt_iff]
        · by_cases hr2 : r = outEq
          · subst hr2; simp [hr1]
          · by_cases hr3 : r = R_T2
            · subst hr3; simp [hr1, hr2]
            · by_cases hr4 : r = R_T1
              · subst hr4; simp [hr1, hr2, hr3]
              · by_cases hr5 : r = R_T5
                · subst hr5; simp [hr1, hr2, hr3, hr4]
                · simp [st2, st1, hr1, hr2, hr3, hr4, hr5]
  unfold cmpNat seqs
  refine Exec.step_big (bigStep_copyNat ha1 ha0 h10 st x hx ht0) ?_
  refine Exec.step_big (bigStep_copyNat hb2 hb0 h20 _ y (by simp [hb1, hy]) (by simp [h10.symm, ht0])) ?_
  refine Exec.step_big (bigStep_setFlag outEq false _) ?_
  refine Exec.step_big (bigStep_setFlag outLt false _) ?_
  refine Exec.step_big (BigStep.push R_T5 true _) ?_
  refine Exec.seq (hcmpLoop x y _ (by simp [h15, hl1.symm, he1.symm, h12])
    (by simp [h25, hl2.symm, he2.symm]) (by simp [hl5.symm, he5.symm, h25.symm, h15.symm, ht5])
    (by simp [he5, heql]) (by simp [hl5])) ?_
  rintro stM sM ⟨u', v', hu'le, hv'le, hstM, hsM⟩
  refine Exec.step_big (bigStep_clear R_T1 stM) ?_
  refine Exec.of_bigStep (bigStep_clear R_T2 _) ?_
  refine ⟨?_, ?_⟩
  · rw [hstM]
    funext r
    by_cases hr1 : r = outLt
    · subst hr1; simp [hl2, hl1]
    · by_cases hr2 : r = outEq
      · subst hr2; simp [hr1, he2, he1]
      · by_cases hr3 : r = R_T2
        · subst hr3; simp [hr1, hr2, ht2]
        · by_cases hr4 : r = R_T1
          · subst hr4; simp [hr1, hr2, hr3, ht1]
          · by_cases hr5 : r = R_T5
            · subst hr5; simp [hr1, hr2, hr3, hr4, ht5]
            · simp [hr1, hr2, hr3, hr4, hr5]
  · have hlen1 : (stM R_T1).length = u' := by rw [hstM]; simp [hl1.symm, he1.symm, h12]
    have hlen2 : (stM R_T2).length = v' := by rw [hstM]; simp [hl2.symm, he2.symm]
    simp [ht1, ht2, h12.symm, he2, he1, hl2, hl1, heql.symm, hlen1, hlen2] at hsM ⊢
    omega

def pushHeadNat (src listSt : Reg) : Prog NK :=
  seqs [
    .push listSt true,
    .loop .whileFalse src (.seq (.push listSt false) (.push R_T0 false)),
    addMoveNat R_T0 src
  ]

lemma bigStep_pushHeadNat {src listSt : Reg} (hne : src ≠ listSt) (hs : src ≠ R_T0) (hl : listSt ≠ R_T0)
    (st : Stacks NK) (x : ℕ) (xs : List ℕ)
    (hx : st src = unaryNat x) (hxs : st listSt = encList xs) (ht0 : st R_T0 = []) :
    BigStep (pushHeadNat src listSt) st (st.set listSt (encList (x :: xs))) [] (7 * x + 5) := by
  have h1 := BigStep.push listSt true st
  have h2 := bigStep_dupLoop hne hs hl x (st.set listSt (true :: st listSt)) (true :: encList xs) 0
    (by simp [hne, hx]) (by simp [hxs]) (by simp [hl.symm, ht0])
  set st2 := (((st.set listSt (true :: st listSt)).set src []).set listSt
    (List.replicate x false ++ true :: encList xs)).set R_T0 (unaryNat (x + 0))
  have h3 := bigStep_addMoveNat hs.symm st2 x 0 (by simp [st2]) (by simp [st2, hs, hne])
  have hfinal : (st2.set R_T0 []).set src (unaryNat (x + 0)) = st.set listSt (encList (x :: xs)) := by
    funext r
    by_cases hr1 : r = src
    · subst hr1; simp [hne, hx]
    · by_cases hr2 : r = R_T0
      · subst hr2; simp [hr1, hl.symm, ht0]
      · by_cases hr3 : r = listSt
        · subst hr3; simp [st2, hr1, hr2, encList]
        · simp [st2, hr1, hr2, hr3]
  rw [hfinal] at h3
  have h23 := BigStep.seq _ _ _ _ _ _ _ _ _ h2 h3
  have h123 := BigStep.seq _ _ _ _ _ _ _ _ _ h1 h23
  have hsteps : 1 + ((4 * x + 2) + (3 * x + 2)) = 7 * x + 5 := by omega
  simpa [pushHeadNat, seqs, hsteps] using h123

def popHeadNat (listSt dst hasF : Reg) : Prog NK :=
  seqs [
    clear dst,
    .pop listSt
      (setFlag hasF false)
      (seqs [setFlag hasF true, .push dst false, .loop .whileFalse listSt (.push dst false)])
      (setFlag hasF true)
  ]

lemma exec_popHeadNat_nil {listSt dst hasF : Reg}
    (hld : listSt ≠ dst) (_hlf : listSt ≠ hasF) (hdf : dst ≠ hasF)
    (st : Stacks NK) (hxs : st listSt = []) :
    Exec (popHeadNat listSt dst hasF) st (fun st' s =>
      st' = (st.set dst []).set hasF (flagBool false) ∧
      s ≤ 2 * (st dst).length + 2 * (st hasF).length + 8) := by
  unfold popHeadNat seqs
  refine Exec.step_big (bigStep_clear dst st) ?_
  have hpop : BigStep (.pop listSt (setFlag hasF false)
        (seqs [setFlag hasF true, .push dst false, .loop .whileFalse listSt (.push dst false)])
        (setFlag hasF true)) (st.set dst [])
      ((st.set dst []).set hasF (flagBool false)) [] (2 + (2 * ((st.set dst []) hasF).length + 2 + 0)) := by
    apply BigStep.pop_empty _ _ _ _ _ _ _ _ (by simp [hld, hxs])
    simpa using bigStep_setFlag hasF false (st.set dst [])
  refine Exec.of_bigStep hpop ⟨rfl, ?_⟩
  simp [hdf.symm]; omega

lemma exec_popHeadNat_cons {listSt dst hasF : Reg}
    (hld : listSt ≠ dst) (hlf : listSt ≠ hasF) (hdf : dst ≠ hasF)
    (st : Stacks NK) (x : ℕ) (xs : List ℕ) (hxs : st listSt = encList (x :: xs)) :
    Exec (popHeadNat listSt dst hasF) st (fun st' s =>
      st' = ((st.set dst (unaryNat x)).set listSt (encList xs)).set hasF (flagBool true) ∧
      s ≤ 2 * (st dst).length + 2 * (st hasF).length + 3 * x + 12) := by
  have hreadLoop : ∀ (k : ℕ) (b : ℕ) (st0 : Stacks NK),
      st0 listSt = List.replicate k false ++ (true :: encList xs) →
      st0 dst = unaryNat b →
      BigStep (.loop .whileFalse listSt (.push dst false)) st0
        ((st0.set listSt (encList xs)).set dst (unaryNat (k + b))) [] (3 * k + 2) := by
    intro k
    induction k with
    | zero =>
      intro b st0 hl hb
      have hstop := BigStep.loop_stop .whileFalse listSt (.push dst false) st0 true (encList xs)
        (by simpa using hl) rfl
      have hset : (st0.set listSt (encList xs)).set dst (unaryNat (0 + b)) = st0.set listSt (encList xs) := by
        funext r; by_cases hr : r = dst
        · subst hr; simp [hld.symm, hb]
        · simp [hr]
      rw [hset]
      exact hstop
    | succ k ih =>
      intro b st0 hl hb
      have hl' : st0 listSt = false :: (List.replicate k false ++ (true :: encList xs)) := by
        simpa [List.replicate_succ] using hl
      set st1 := (st0.set listSt (List.replicate k false ++ (true :: encList xs))).set dst (unaryNat (b + 1))
      have hp : BigStep (.push dst false) (st0.set listSt (List.replicate k false ++ (true :: encList xs))) st1 [] 1 := by
        have h := BigStep.push dst false (st0.set listSt (List.replicate k false ++ (true :: encList xs)))
        simpa [st1, hld.symm, hb, unaryNat_succ] using h
      have hrest := ih (b + 1) st1 (by simp [st1, hld]) (by simp [st1])
      have hset : (st1.set listSt (encList xs)).set dst (unaryNat (k + (b + 1))) =
          (st0.set listSt (encList xs)).set dst (unaryNat (k + 1 + b)) := by
        funext r
        have hadd : k + (b + 1) = k + 1 + b := by omega
        by_cases h1 : r = dst
        · subst h1; simp [hadd]
        · by_cases h2 : r = listSt
          · subst h2; simp [h1]
          · simp [st1, h1, h2]
      rw [hset] at hrest
      have hcomb := BigStep.loop_cont .whileFalse listSt (.push dst false) st0 false _ st1 _ [] [] 1 (3 * k + 2)
        hl' rfl hp hrest
      have hsteps : 2 + 1 + (3 * k + 2) = 3 * (k + 1) + 2 := by omega
      simpa [hsteps] using hcomb
  unfold popHeadNat seqs
  refine Exec.step_big (bigStep_clear dst st) ?_
  cases x with
  | zero =>
    have hxs' : (st.set dst []) listSt = true :: encList xs := by simpa [hld, encList] using hxs
    have hsf := bigStep_setFlag hasF true ((st.set dst []).set listSt (encList xs))
    have hpop := BigStep.pop_true listSt (setFlag hasF false)
      (seqs [setFlag hasF true, .push dst false, .loop .whileFalse listSt (.push dst false)])
      (setFlag hasF true) (st.set dst []) (encList xs) _ [] _ hxs' hsf
    refine Exec.of_bigStep hpop ⟨rfl, ?_⟩
    simp [hlf.symm, hdf.symm]; omega
  | succ x =>
    have hxs' : (st.set dst []) listSt = false :: (List.replicate x false ++ (true :: encList xs)) := by
      simpa [hld, encList, List.replicate_succ] using hxs
    set stA := (st.set dst []).set listSt (List.replicate x false ++ (true :: encList xs))
    have h1 := bigStep_setFlag hasF true stA
    set stB := stA.set hasF (flagBool true)
    have h2 : BigStep (.push dst false) stB (stB.set dst (unaryNat 1)) [] 1 := by
      have h := BigStep.push dst false stB
      simpa [stB, stA, hdf, hld.symm, unaryNat_succ] using h
    have h3 := hreadLoop x 1 (stB.set dst (unaryNat 1)) (by simp [stB, stA, hld, hlf]) (by simp)
    have h23 := BigStep.seq _ _ _ _ _ _ _ _ _ h2 h3
    have h123 := BigStep.seq _ _ _ _ _ _ _ _ _ h1 h23
    have hpop := BigStep.pop_false listSt (setFlag hasF false)
      (seqs [setFlag hasF true, .push dst false, .loop .whileFalse listSt (.push dst false)])
      (setFlag hasF true) (st.set dst []) _ _ [] _ hxs' (by simpa [seqs] using h123)
    refine Exec.of_bigStep hpop ⟨?_, ?_⟩
    · funext r
      by_cases hr1 : r = hasF
      · subst hr1; simp [stB, stA, hlf.symm, hdf.symm]
      · by_cases hr2 : r = listSt
        · subst hr2; simp [hr1, hld]
        · by_cases hr3 : r = dst
          · subst hr3; simp [hr1, hr2]
          · simp [stB, stA, hr1, hr2, hr3]
    · simp [stA, hlf.symm, hdf.symm]; omega

def revMoveList (src dst : Reg) : Prog NK :=
  seqs [
    .push R_T5 true,
    .loop .whileTrue R_T5
      (seqs [
        popHeadNat src R_T3 R_T4,
        ifFlag R_T4 (seqs [pushHeadNat R_T3 dst, .push R_T5 true]) .skip
      ]),
    clear R_T3
  ]

lemma exec_revMoveList {src dst : Reg} (hs6 : 6 ≤ src.val) (hd6 : 6 ≤ dst.val) (hne : src ≠ dst)
    (st : Stacks NK) (xs ys : List ℕ)
    (hxs : st src = encList xs) (hys : st dst = encList ys)
    (ht0 : st R_T0 = []) (ht3 : st R_T3 = []) (ht4 : st R_T4 = []) (ht5 : st R_T5 = []) :
    Exec (revMoveList src dst) st (fun st' s =>
      st' = (st.set src []).set dst (encList (xs.reverse ++ ys)) ∧
      s ≤ 40 * listWeight xs + 20) := by
  have h30 : R_T3 ≠ R_T0 := by decide
  have h34 : R_T3 ≠ R_T4 := by decide
  have h35 : R_T3 ≠ R_T5 := by decide
  have h45 : R_T4 ≠ R_T5 := by decide
  have hs3 : src ≠ R_T3 := reg_ne_of_le_lt hs6 D
  have hs4 : src ≠ R_T4 := reg_ne_of_le_lt hs6 D
  have hs5 : src ≠ R_T5 := reg_ne_of_le_lt hs6 D
  have hd0 : dst ≠ R_T0 := reg_ne_of_le_lt hd6 D
  have hd3 : dst ≠ R_T3 := reg_ne_of_le_lt hd6 D
  have hd4 : dst ≠ R_T4 := reg_ne_of_le_lt hd6 D
  have hd5 : dst ≠ R_T5 := reg_ne_of_le_lt hd6 D
  have hs0 : src ≠ R_T0 := reg_ne_of_le_lt hs6 D
  have hloop : ∀ (xs0 ys0 : List ℕ) (prev : ℕ) (st0 : Stacks NK),
      st0 src = encList xs0 → st0 dst = encList ys0 →
      st0 R_T0 = [] → st0 R_T3 = unaryNat prev → st0 R_T4 = [] → st0 R_T5 = [true] →
      Exec (.loop .whileTrue R_T5
        (seqs [popHeadNat src R_T3 R_T4,
          ifFlag R_T4 (seqs [pushHeadNat R_T3 dst, .push R_T5 true]) .skip])) st0
        (fun st' s =>
          st' = (((st0.set R_T5 []).set R_T3 []).set src []).set dst (encList (xs0.reverse ++ ys0)) ∧
          s ≤ 2 * prev + 40 * listWeight xs0 + 16) := by
    intro xs0
    induction xs0 with
    | nil =>
      intro ys0 prev st0 h1 h2 h0 h3 h4 h5
      set stA := st0.set R_T5 []
      have hbody : Exec (seqs [popHeadNat src R_T3 R_T4,
          ifFlag R_T4 (seqs [pushHeadNat R_T3 dst, .push R_T5 true]) .skip]) stA
          (fun stB sB => stB = stA.set R_T3 [] ∧ sB ≤ 2 * prev + 10) := by
        unfold seqs
        refine Exec.seq (exec_popHeadNat_nil hs3 hs4 h34 stA (by simp [stA, hs5, h1])) ?_
        rintro _ s1 ⟨rfl, hs1⟩
        refine exec_ifFlag (b := false) (by simp) ?_
        refine Exec.skip ⟨?_, ?_⟩
        · funext r
          by_cases hr1 : r = R_T4
          · subst hr1; simp [stA, h34.symm, h45, h4]
          · simp [hr1]
        · simp [stA, h35, h45, h3, h4] at hs1 ⊢; omega
      rcases hbody with ⟨stB, sB, hbB, hstB, hsB⟩
      have hdone := BigStep.loop_empty .whileTrue R_T5
        (seqs [popHeadNat src R_T3 R_T4,
          ifFlag R_T4 (seqs [pushHeadNat R_T3 dst, .push R_T5 true]) .skip])
        stB (by rw [hstB]; simp [stA, h35.symm])
      have hcomb := BigStep.loop_cont .whileTrue R_T5
        (seqs [popHeadNat src R_T3 R_T4,
          ifFlag R_T4 (seqs [pushHeadNat R_T3 dst, .push R_T5 true]) .skip])
        st0 true [] stB stB [] [] sB 2 h5 rfl hbB hdone
      refine ⟨stB, 2 + sB + 2, by simpa using hcomb, ?_, by simp [listWeight]; omega⟩
      rw [hstB]
      funext r
      by_cases hr1 : r = dst
      · subst hr1; simp [stA, hd5, hd3, h2]
      · by_cases hr2 : r = src
        · subst hr2; simp [stA, hr1, hs5, hs3, h1]
        · by_cases hr3 : r = R_T3
          · subst hr3; simp [hr1, hr2]
          · simp [stA, hr1, hr2, hr3]
    | cons x xs0 ih =>
      intro ys0 prev st0 h1 h2 h0 h3 h4 h5
      set stA := st0.set R_T5 []
      have hbody : Exec (seqs [popHeadNat src R_T3 R_T4,
          ifFlag R_T4 (seqs [pushHeadNat R_T3 dst, .push R_T5 true]) .skip]) stA
          (fun stB sB =>
            stB = ((((stA.set R_T3 (unaryNat x)).set src (encList xs0)).set dst (encList (x :: ys0))).set R_T5 [true]) ∧
            sB ≤ 2 * prev + 10 * x + 20) := by
        unfold seqs
        refine Exec.seq (exec_popHeadNat_cons hs3 hs4 h34 stA x xs0 (by simp [stA, hs5, h1])) ?_
        rintro _ s1 ⟨rfl, hs1⟩
        refine exec_ifFlag (b := true) (by simp) ?_
        refine Exec.step_big (bigStep_pushHeadNat hd3.symm h30 hd0 _ x ys0
            (by simp [h34, hs3.symm]) (by simp [hd4, hne.symm, hd3, stA, hd5, h2])
            (by simp [h30.symm, stA, h0, show R_T0 ≠ R_T4 by decide, hs0.symm,
              show R_T0 ≠ R_T5 by decide])) ?_
        refine Exec.of_bigStep (BigStep.push R_T5 true _) ⟨?_, ?_⟩
        · funext r
          by_cases hr1 : r = R_T5
          · subst hr1; simp [stA, hd5.symm, h45.symm, hs5.symm, h35.symm]
          · by_cases hr2 : r = dst
            · subst hr2; simp [hr1]
            · by_cases hr3 : r = src
              · subst hr3; simp [hr1, hr2, hs4]
              · by_cases hr4 : r = R_T3
                · subst hr4; simp [hr1, hr2, hr3, h34]
                · by_cases hr5 : r = R_T4
                  · subst hr5; simp [stA, hr1, hr2, hr3, hr4, h4]
                  · simp [hr1, hr2, hr3, hr4, hr5]
        · simp [stA, h35, h45, h3, h4] at hs1 ⊢; omega
      rcases hbody with ⟨stB, sB, hbB, hstB, hsB⟩
      rcases ih (x :: ys0) x stB
        (by rw [hstB]; simp [hs5, hne])
        (by rw [hstB]; simp [hd5])
        (by rw [hstB]; simp [stA, h0, show R_T0 ≠ R_T5 by decide, show R_T0 ≠ dst from hd0.symm,
          hs0.symm, h30.symm])
        (by rw [hstB]; simp [h35, hd3.symm, hs3.symm])
        (by rw [hstB]; simp [stA, h45, hd4.symm, hs4.symm, h34.symm, h4])
        (by rw [hstB]; simp) with ⟨stC, sC, hbC, hstC, hsC⟩
      have hcomb := BigStep.loop_cont .whileTrue R_T5 _ st0 true [] stB stC [] [] sB sC h5 rfl hbB hbC
      refine ⟨stC, 2 + sB + sC, by simpa using hcomb, ?_, ?_⟩
      · rw [hstC, hstB]
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
        funext r
        by_cases hr1 : r = dst
        · subst hr1; simp
        · by_cases hr2 : r = src
          · subst hr2; simp [hr1]
          · by_cases hr3 : r = R_T3
            · subst hr3; simp [hr1, hr2]
            · by_cases hr4 : r = R_T5
              · subst hr4; simp [stA, hr1, hr2, hr3]
              · simp [stA, hr1, hr2, hr3, hr4]
      · simp only [listWeight]; omega
  unfold revMoveList seqs
  refine Exec.step_big (BigStep.push R_T5 true st) ?_
  refine Exec.seq (hloop xs ys 0 _ (by simp [hs5, hxs]) (by simp [hd5, hys])
    (by simp [show R_T0 ≠ R_T5 by decide, ht0]) (by simp [h35, ht3]) (by simp [h45, ht4])
    (by simp [ht5])) ?_
  rintro stM sM ⟨hstM, hsM⟩
  refine Exec.of_bigStep (bigStep_clear R_T3 stM) ⟨?_, ?_⟩
  · rw [hstM]
    funext r
    by_cases hr1 : r = dst
    · subst hr1; simp [hd3]
    · by_cases hr2 : r = src
      · subst hr2; simp [hr1, hs3]
      · by_cases hr3 : r = R_T3
        · subst hr3; simp [hr1, hr2, ht3]
        · by_cases hr4 : r = R_T5
          · subst hr4; simp [hr1, hr2, hr3, ht5]
          · simp [hr1, hr2, hr3, hr4]
  · have h3m : stM R_T3 = [] := by rw [hstM]; simp [hd3.symm, hs3.symm]
    simp [h3m] at hsM ⊢; omega

def copyList (src dst : Reg) : Prog NK :=
  seqs [
    clear dst,
    revMoveList src R_T6,
    .push R_T5 true,
    .loop .whileTrue R_T5
      (seqs [
        popHeadNat R_T6 R_T3 R_T4,
        ifFlag R_T4 (seqs [pushHeadNat R_T3 src, pushHeadNat R_T3 dst, .push R_T5 true]) .skip
      ]),
    clear R_T3
  ]

lemma exec_copyList {src dst : Reg} (hs20 : 20 ≤ src.val) (hd20 : 20 ≤ dst.val) (hne : src ≠ dst)
    (st : Stacks NK) (xs : List ℕ) (hxs : st src = encList xs) (hcl : ScratchClean st) :
    Exec (copyList src dst) st (fun st' s =>
      st' = st.set dst (encList xs) ∧ s ≤ 2 * (st dst).length + 95 * listWeight xs + 50) := by
  have hs6 : src ≠ R_T6 := reg_ne_of_le_lt hs20 D
  have hd6 : dst ≠ R_T6 := reg_ne_of_le_lt hd20 D
  have h63 : R_T6 ≠ R_T3 := by decide
  have h64 : R_T6 ≠ R_T4 := by decide
  have h65 : R_T6 ≠ R_T5 := by decide
  have h34 : R_T3 ≠ R_T4 := by decide
  have h35 : R_T3 ≠ R_T5 := by decide
  have h45 : R_T4 ≠ R_T5 := by decide
  have h30 : R_T3 ≠ R_T0 := by decide
  have hs0 : src ≠ R_T0 := reg_ne_of_le_lt hs20 D
  have hd0 : dst ≠ R_T0 := reg_ne_of_le_lt hd20 D
  have hs3 : src ≠ R_T3 := reg_ne_of_le_lt hs20 D
  have hd3 : dst ≠ R_T3 := reg_ne_of_le_lt hd20 D
  have hs4 : src ≠ R_T4 := reg_ne_of_le_lt hs20 D
  have hd4 : dst ≠ R_T4 := reg_ne_of_le_lt hd20 D
  have hs5 : src ≠ R_T5 := reg_ne_of_le_lt hs20 D
  have hd5 : dst ≠ R_T5 := reg_ne_of_le_lt hd20 D
  have hloop : ∀ (zs ys : List ℕ) (prev : ℕ) (st0 : Stacks NK),
      st0 R_T6 = encList zs → st0 src = encList ys → st0 dst = encList ys →
      st0 R_T0 = [] → st0 R_T3 = unaryNat prev → st0 R_T4 = [] → st0 R_T5 = [true] →
      Exec (.loop .whileTrue R_T5
        (seqs [popHeadNat R_T6 R_T3 R_T4,
          ifFlag R_T4 (seqs [pushHeadNat R_T3 src, pushHeadNat R_T3 dst, .push R_T5 true]) .skip])) st0
        (fun st' s =>
          st' = ((((st0.set R_T5 []).set R_T3 []).set R_T6 []).set src (encList (zs.reverse ++ ys))).set dst
            (encList (zs.reverse ++ ys)) ∧
          s ≤ 2 * prev + 50 * listWeight zs + 16) := by
    intro zs
    induction zs with
    | nil =>
      intro ys prev st0 h6 hs hd h0 h3 h4 h5
      set stA := st0.set R_T5 []
      have hbody : Exec (seqs [popHeadNat R_T6 R_T3 R_T4,
          ifFlag R_T4 (seqs [pushHeadNat R_T3 src, pushHeadNat R_T3 dst, .push R_T5 true]) .skip]) stA
          (fun stB sB => stB = stA.set R_T3 [] ∧ sB ≤ 2 * prev + 10) := by
        unfold seqs
        refine Exec.seq (exec_popHeadNat_nil h63 h64 h34 stA (by simp [stA, h65, h6])) ?_
        rintro _ s1 ⟨rfl, hs1⟩
        refine exec_ifFlag (b := false) (by simp) ?_
        refine Exec.skip ⟨?_, ?_⟩
        · funext r; by_cases hr : r = R_T4
          · subst hr; simp [stA, h34.symm, h45, h4]
          · simp [hr]
        · simp [stA, h35, h45, h3, h4] at hs1 ⊢; omega
      rcases hbody with ⟨stB, sB, hbB, hstB, hsB⟩
      have hdone := BigStep.loop_empty .whileTrue R_T5
        (seqs [popHeadNat R_T6 R_T3 R_T4,
          ifFlag R_T4 (seqs [pushHeadNat R_T3 src, pushHeadNat R_T3 dst, .push R_T5 true]) .skip])
        stB (by rw [hstB]; simp [stA, h35.symm])
      have hcomb := BigStep.loop_cont .whileTrue R_T5
        (seqs [popHeadNat R_T6 R_T3 R_T4,
          ifFlag R_T4 (seqs [pushHeadNat R_T3 src, pushHeadNat R_T3 dst, .push R_T5 true]) .skip])
        st0 true [] stB stB [] [] sB 2 h5 rfl hbB hdone
      refine ⟨stB, 2 + sB + 2, by simpa using hcomb, ?_, by simp [listWeight]; omega⟩
      rw [hstB]
      funext r
      by_cases hr1 : r = dst
      · subst hr1; simp [stA, hd5, hd3, hd]
      · by_cases hr2 : r = src
        · subst hr2; simp [stA, hr1, hs5, hs3, hs]
        · by_cases hr3 : r = R_T6
          · subst hr3; simp [stA, hr1, hr2, h65, h63, h6]
          · by_cases hr4 : r = R_T3
            · subst hr4; simp [hr1, hr2, hr3]
            · simp [stA, hr1, hr2, hr3, hr4]
    | cons z zs ih =>
      intro ys prev st0 h6 hs hd h0 h3 h4 h5
      set stA := st0.set R_T5 []
      have hbody : Exec (seqs [popHeadNat R_T6 R_T3 R_T4,
          ifFlag R_T4 (seqs [pushHeadNat R_T3 src, pushHeadNat R_T3 dst, .push R_T5 true]) .skip]) stA
          (fun stB sB =>
            stB = (((((stA.set R_T3 (unaryNat z)).set R_T6 (encList zs)).set src
              (encList (z :: ys))).set dst (encList (z :: ys))).set R_T5 [true]) ∧
            sB ≤ 2 * prev + 17 * z + 26) := by
        unfold seqs
        refine Exec.seq (exec_popHeadNat_cons h63 h64 h34 stA z zs (by simp [stA, h65, h6])) ?_
        rintro _ s1 ⟨rfl, hs1⟩
        refine exec_ifFlag (b := true) (by simp) ?_
        refine Exec.step_big (bigStep_pushHeadNat hs3.symm h30 hs0 _ z ys
            (by simp [h34, h63.symm]) (by simp [hs4, hs6, hs3, stA, hs5, hs])
            (by simp [stA, h0, show R_T0 ≠ R_T4 by decide, show R_T0 ≠ R_T6 by decide, h30.symm, show R_T0 ≠ R_T5 by decide])) ?_
        refine Exec.step_big (bigStep_pushHeadNat hd3.symm h30 hd0 _ z ys
            (by simp [hs3.symm, h34, h63.symm]) (by simp [hne.symm, hd4, hd6, hd3, stA, hd5, hd])
            (by simp [hs0.symm, stA, h0, show R_T0 ≠ R_T4 by decide, show R_T0 ≠ R_T6 by decide, h30.symm, show R_T0 ≠ R_T5 by decide])) ?_
        refine Exec.of_bigStep (BigStep.push R_T5 true _) ⟨?_, ?_⟩
        · funext r
          by_cases hr1 : r = R_T5
          · subst hr1; simp [stA, hd5.symm, hs5.symm, h45.symm, h65.symm, h35.symm]
          · by_cases hr2 : r = dst
            · subst hr2; simp [hr1]
            · by_cases hr3 : r = src
              · subst hr3; simp [hr1, hr2]
              · by_cases hr4 : r = R_T6
                · subst hr4; simp [hr1, hr2, hr3, h64]
                · by_cases hr5 : r = R_T3
                  · subst hr5; simp [hr1, hr2, hr3, hr4, h34]
                  · by_cases hr6 : r = R_T4
                    · subst hr6; simp [stA, hr1, hr2, hr3, hr4, hr5, h4]
                    · simp [hr1, hr2, hr3, hr4, hr5, hr6]
        · simp [stA, h35, h45, h3, h4] at hs1 ⊢; omega
      rcases hbody with ⟨stB, sB, hbB, hstB, hsB⟩
      rcases ih (z :: ys) z stB
        (by rw [hstB]; simp [h65, hd6.symm, hs6.symm])
        (by rw [hstB]; simp [hs5, hne])
        (by rw [hstB]; simp [hd5])
        (by rw [hstB]; simp [stA, h0, show R_T0 ≠ R_T5 by decide, hd0.symm, hs0.symm, show R_T0 ≠ R_T6 by decide, h30.symm])
        (by rw [hstB]; simp [h35, hd3.symm, hs3.symm, h63.symm])
        (by rw [hstB]; simp [stA, h45, hd4.symm, hs4.symm, h64.symm, h34.symm, h4])
        (by rw [hstB]; simp) with ⟨stC, sC, hbC, hstC, hsC⟩
      have hcomb := BigStep.loop_cont .whileTrue R_T5 _ st0 true [] stB stC [] [] sB sC h5 rfl hbB hbC
      refine ⟨stC, 2 + sB + sC, by simpa using hcomb, ?_, ?_⟩
      · rw [hstC, hstB]
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
        funext r
        by_cases hr1 : r = dst
        · subst hr1; simp
        · by_cases hr2 : r = src
          · subst hr2; simp [hr1]
          · by_cases hr3 : r = R_T6
            · subst hr3; simp [hr1, hr2]
            · by_cases hr4 : r = R_T3
              · subst hr4; simp [hr1, hr2, hr3]
              · by_cases hr5 : r = R_T5
                · subst hr5; simp [stA, hr1, hr2, hr3, hr4]
                · simp [stA, hr1, hr2, hr3, hr4, hr5]
      · simp only [listWeight]; omega
  unfold copyList seqs
  refine Exec.step_big (bigStep_clear dst st) ?_
  refine Exec.seq (exec_revMoveList (by omega) D hs6 _ xs [] (by simp [hne, hxs])
    (by simp [hd6.symm, hcl R_T6 D])
    (by simp [hd0.symm, hcl R_T0 D])
    (by simp [hd3.symm, hcl R_T3 D])
    (by simp [hd4.symm, hcl R_T4 D])
    (by simp [hd5.symm, hcl R_T5 D])) ?_
  rintro _ s1 ⟨rfl, hs1⟩
  refine Exec.step_big (BigStep.push R_T5 true _) ?_
  refine Exec.seq (hloop xs.reverse [] 0 _ (by simp [h65]) (by simp [hs5, hs6])
    (by simp [hd5, hd6, hne.symm])
    (by simp [show R_T0 ≠ R_T5 by decide, show R_T0 ≠ R_T6 by decide, hs0.symm, hd0.symm, hcl R_T0 D])
    (by simp [h35, h63.symm, hs3.symm, hd3.symm, hcl R_T3 D])
    (by simp [h45, h64.symm, hs4.symm, hd4.symm, hcl R_T4 D])
    (by simp [h65.symm, hs5.symm, hd5.symm, hcl R_T5 D])) ?_
  rintro stM sM ⟨hstM, hsM⟩
  refine Exec.of_bigStep (bigStep_clear R_T3 stM) ⟨?_, ?_⟩
  · rw [hstM]
    funext r
    by_cases hr1 : r = dst
    · subst hr1; simp [hd3]
    · by_cases hr2 : r = src
      · subst hr2; simp [hr1, hs3, hxs]
      · by_cases hr3 : r = R_T6
        · subst hr3; simp [hr1, hr2, h63, hcl R_T6 D]
        · by_cases hr4 : r = R_T3
          · subst hr4; simp [hr1, hcl R_T3 D]
          · by_cases hr5 : r = R_T5
            · subst hr5; simp [hr1, hr2, hr3, hr4, hcl R_T5 D]
            · simp [hr1, hr2, hr3, hr4, hr5]
  · have h3m : stM R_T3 = [] := by rw [hstM]; simp [hd3.symm, hs3.symm, h63.symm]
    rw [listWeight_reverse] at hsM
    simp [h3m] at hsM ⊢; omega

def appendTailNat (src listSt : Reg) : Prog NK :=
  seqs [revMoveList listSt R_T6, pushHeadNat src R_T6, revMoveList R_T6 listSt]

lemma exec_appendTailNat {src listSt : Reg} (hs20 : 20 ≤ src.val) (hl20 : 20 ≤ listSt.val)
    (hne : src ≠ listSt) (st : Stacks NK) (x : ℕ) (xs : List ℕ)
    (hx : st src = unaryNat x) (hxs : st listSt = encList xs) (hcl : ScratchClean st) :
    Exec (appendTailNat src listSt) st (fun st' s =>
      st' = st.set listSt (encList (xs ++ [x])) ∧ s ≤ 80 * listWeight xs + 50 * x + 90) := by
  have hl6 : listSt ≠ R_T6 := reg_ne_of_le_lt hl20 D
  have hs6 : src ≠ R_T6 := reg_ne_of_le_lt hs20 D
  have hs0 : src ≠ R_T0 := reg_ne_of_le_lt hs20 D
  have hl0 : listSt ≠ R_T0 := reg_ne_of_le_lt hl20 D
  have h60 : R_T6 ≠ R_T0 := by decide
  have h63 : R_T6 ≠ R_T3 := by decide
  have h64 : R_T6 ≠ R_T4 := by decide
  have h65 : R_T6 ≠ R_T5 := by decide
  have hl3 : listSt ≠ R_T3 := reg_ne_of_le_lt hl20 D
  have hl4 : listSt ≠ R_T4 := reg_ne_of_le_lt hl20 D
  have hl5 : listSt ≠ R_T5 := reg_ne_of_le_lt hl20 D
  unfold appendTailNat seqs
  refine Exec.seq (exec_revMoveList (by omega) D hl6 st xs [] hxs
    (hcl R_T6 D) (hcl R_T0 D) (hcl R_T3 D)
    (hcl R_T4 D) (hcl R_T5 D)) ?_
  rintro _ s1 ⟨rfl, hs1⟩
  refine Exec.step_big (bigStep_pushHeadNat hs6 hs0 h60 _ x xs.reverse
    (by simp [hs6, hne, hx]) (by simp)
    (by simp [h60.symm, hl0.symm, hcl R_T0 D])) ?_
  refine Exec.mono (exec_revMoveList D (by omega) hl6.symm _ (x :: xs.reverse) []
    (by simp) (by simp [hl6])
    (by simp [h60.symm, hl0.symm, hcl R_T0 D])
    (by simp [h63.symm, hl3.symm, hcl R_T3 D])
    (by simp [h64.symm, hl4.symm, hcl R_T4 D])
    (by simp [h65.symm, hl5.symm, hcl R_T5 D])) ?_
  rintro _ s3 ⟨rfl, hs3⟩
  refine ⟨?_, ?_⟩
  · funext r
    by_cases hr1 : r = listSt
    · subst hr1; simp
    · by_cases hr2 : r = R_T6
      · subst hr2; simp [hr1, hcl R_T6 D]
      · simp [hr1, hr2]
  · simp only [listWeight, listWeight_reverse] at hs3; omega

def makeZeroList (len dst : Reg) : Prog NK :=
  seqs [copyNat len R_T1, clear dst, .loop .whileFalse R_T1 (.push dst true)]

lemma exec_makeZeroList {len dst : Reg} (hl20 : 20 ≤ len.val) (hd20 : 20 ≤ dst.val)
    (st : Stacks NK) (k : ℕ) (hk : st len = unaryNat k) (hcl : ScratchClean st) :
    Exec (makeZeroList len dst) st (fun st' s =>
      st' = st.set dst (encList (List.replicate k 0)) ∧ s ≤ 2 * (st dst).length + 10 * k + 12) := by
  have hl1 : len ≠ R_T1 := reg_ne_of_le_lt hl20 D
  have hl0 : len ≠ R_T0 := reg_ne_of_le_lt hl20 D
  have h10 : R_T1 ≠ R_T0 := by decide
  have hd1 : dst ≠ R_T1 := reg_ne_of_le_lt hd20 D
  unfold makeZeroList seqs
  refine Exec.step_big (bigStep_copyNat hl1 hl0 h10 st k hk (hcl R_T0 D)) ?_
  refine Exec.step_big (bigStep_clear dst _) ?_
  have hloop := Exec.forLoop R_T1 (.push dst true)
    (fun m st0 => m ≤ k ∧ st0 = (st.set R_T1 (st0 R_T1)).set dst (encList (List.replicate (k - m) 0)))
    1
    (by
      intro m st0 v ⟨hm, hst0⟩
      refine ⟨hm, ?_⟩
      rw [hst0]
      funext r
      by_cases h1 : r = dst
      · subst h1; simp [hd1]
      · by_cases h2 : r = R_T1
        · subst h2; simp [h1]
        · simp [h1, h2])
    (by
      intro m st0 ⟨hm, hst0⟩ hcnt
      have hst0' : st0 = (st.set R_T1 (unaryNat m)).set dst (encList (List.replicate (k - (m + 1)) 0)) := by
        simpa [hcnt] using hst0
      refine Exec.of_bigStep (BigStep.push dst true st0) ⟨⟨by omega, ?_⟩, by simp [hd1.symm, hcnt], le_rfl⟩
      rw [hst0']
      have hrep : true :: encList (List.replicate (k - (m + 1)) 0) = encList (List.replicate (k - m) 0) := by
        have hsub : k - m = (k - (m + 1)) + 1 := by omega
        rw [hsub, List.replicate_succ]; rfl
      funext r
      by_cases h1 : r = dst
      · subst h1; simp [hrep]
      · by_cases h2 : r = R_T1
        · subst h2; simp [h1]
        · simp [h1, h2])
    k ((st.set R_T1 (unaryNat k)).set dst []) ⟨le_rfl, by simp [hd1.symm]⟩ (by simp [hd1.symm])
  refine Exec.mono hloop ?_
  intro st' s' ⟨⟨_, hst'⟩, hcnt', hs'⟩
  refine ⟨?_, ?_⟩
  · rw [hst', hcnt']
    funext r
    by_cases h1 : r = dst
    · subst h1; simp
    · by_cases h2 : r = R_T1
      · subst h2; simp [h1, hcl R_T1 D]
      · simp [h1, h2]
  · simp [hcl R_T1 D, hd1] at hs' ⊢; omega

def makeIdTuple (nSt dSt dst : Reg) : Prog NK :=
  seqs [
    clear dst,
    copyNat dSt R_T1,
    .loop .whileFalse R_T1
      (seqs [
        copyNat nSt R_T2,
        .loop .whileFalse R_T2 (pushHeadNat R_T2 dst)
      ])
  ]

lemma flatOfTuple_root (n d : ℕ) :
    flatOfTuple (rootTuple n d) = (List.replicate d (List.range n)).flatten := by
  unfold flatOfTuple rootTuple
  have hinner : ((List.finRange n).map fun x : Fin n => ((1 : Equiv.Perm (Fin n)) x).val) = List.range n := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp
  simp only [hinner]
  have hfm : ∀ k, ((List.finRange k).flatMap fun _ => List.range n) = (List.replicate k (List.range n)).flatten := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map, List.replicate_succ, List.flatten_cons]
      simpa [Function.comp_def] using congrArg (List.range n ++ ·) ih
  exact hfm d

lemma exec_makeIdTuple {nSt dSt dst : Reg}
    (hn20 : 20 ≤ nSt.val) (hd20 : 20 ≤ dSt.val) (ho20 : 20 ≤ dst.val)
    (hno : nSt ≠ dst) (hdo : dSt ≠ dst)
    (st : Stacks NK) (n d : ℕ) (hn : st nSt = unaryNat n) (hd : st dSt = unaryNat d)
    (hcl : ScratchClean st) :
    Exec (makeIdTuple nSt dSt dst) st (fun st' s =>
      st' = st.set dst (encList (flatOfTuple (rootTuple n d))) ∧
      s ≤ 2 * (st dst).length + 7 * d + d * (7 * n + n * (7 * n + 7) + 12) + 12) := by
  have hd1 : dSt ≠ R_T1 := reg_ne_of_le_lt hd20 D
  have hd0 : dSt ≠ R_T0 := reg_ne_of_le_lt hd20 D
  have hn2 : nSt ≠ R_T2 := reg_ne_of_le_lt hn20 D
  have hn0 : nSt ≠ R_T0 := reg_ne_of_le_lt hn20 D
  have ho0 : dst ≠ R_T0 := reg_ne_of_le_lt ho20 D
  have ho1 : dst ≠ R_T1 := reg_ne_of_le_lt ho20 D
  have ho2 : dst ≠ R_T2 := reg_ne_of_le_lt ho20 D
  have h10 : R_T1 ≠ R_T0 := by decide
  have h20 : R_T2 ≠ R_T0 := by decide
  have h12 : R_T1 ≠ R_T2 := by decide
  have hn1 : nSt ≠ R_T1 := reg_ne_of_le_lt hn20 D
  have hinner : ∀ (m : ℕ) (acc : List ℕ) (st0 : Stacks NK),
      st0 R_T2 = unaryNat m → st0 dst = encList acc → st0 R_T0 = [] →
      Exec (.loop .whileFalse R_T2 (pushHeadNat R_T2 dst)) st0
        (fun st' s => st' = (st0.set R_T2 []).set dst (encList (List.range m ++ acc)) ∧
          s ≤ m * (7 * m + 7) + 2) := by
    intro m
    induction m with
    | zero =>
      intro acc st0 h2 hdst h0
      refine ⟨st0, 2, .loop_empty .whileFalse R_T2 _ st0 h2, ?_, by omega⟩
      funext r; by_cases hr1 : r = dst
      · subst hr1; simp [hdst]
      · by_cases hr2 : r = R_T2
        · subst hr2; simp [hr1, h2]
        · simp [hr1, hr2]
    | succ m ih =>
      intro acc st0 h2 hdst h0
      have h2' : st0 R_T2 = false :: unaryNat m := by simpa using h2
      have hp := bigStep_pushHeadNat ho2.symm h20 ho0 (st0.set R_T2 (unaryNat m)) m acc
        (by simp) (by simp [ho2, hdst]) (by simp [h20.symm, h0])
      rcases ih (m :: acc) ((st0.set R_T2 (unaryNat m)).set dst (encList (m :: acc)))
        (by simp [ho2.symm]) (by simp) (by simp [ho0.symm, h20.symm, h0]) with ⟨st', s', hb', hst', hs'⟩
      have hcomb := BigStep.loop_cont .whileFalse R_T2 _ st0 false (unaryNat m) _ st' [] [] _ s' h2' rfl hp hb'
      refine ⟨st', _, by simpa using hcomb, ?_, ?_⟩
      · rw [hst']
        have hrg : List.range m ++ m :: acc = List.range (m + 1) ++ acc := by
          rw [List.range_succ, List.append_assoc]; rfl
        funext r
        by_cases hr1 : r = dst
        · subst hr1; simp [hrg]
        · by_cases hr2 : r = R_T2
          · subst hr2; simp [hr1]
          · simp [hr1, hr2]
      · have : m * (7 * m + 7) ≤ m * (7 * (m + 1) + 7) := Nat.mul_le_mul_left m (by omega)
        rw [add_mul, one_mul]; omega
  unfold makeIdTuple seqs
  refine Exec.step_big (bigStep_clear dst st) ?_
  refine Exec.step_big (bigStep_copyNat hd1 hd0 h10 _ d (by simp [hdo, hd])
    (by simp [ho0.symm, hcl R_T0 D])) ?_
  have houter := Exec.forLoop R_T1
    (seqs [copyNat nSt R_T2, .loop .whileFalse R_T2 (pushHeadNat R_T2 dst)])
    (fun k st0 => k ≤ d ∧ st0 = (st.set R_T1 (st0 R_T1)).set dst
      (encList (List.replicate (d - k) (List.range n)).flatten))
    (7 * n + n * (7 * n + 7) + 10)
    (by
      intro k st0 v ⟨hk, hst0⟩
      refine ⟨hk, ?_⟩
      rw [hst0]
      funext r
      by_cases h1 : r = dst
      · subst h1; simp [ho1]
      · by_cases h2 : r = R_T1
        · subst h2; simp [h1]
        · simp [h1, h2])
    (by
      intro k st0 ⟨hk, hst0⟩ hcnt
      have hst0' : st0 = (st.set R_T1 (unaryNat k)).set dst
          (encList (List.replicate (d - (k + 1)) (List.range n)).flatten) := by
        simpa [hcnt] using hst0
      unfold seqs
      refine Exec.step_big (bigStep_copyNat hn2 hn0 h20 st0 n
        (by rw [hst0']; simp [hno, hn1, hn]) (by rw [hst0']; simp [ho0.symm, h10.symm, hcl R_T0 D])) ?_
      refine Exec.mono (hinner n (List.replicate (d - (k + 1)) (List.range n)).flatten _ (by simp) (by rw [hst0']; simp [ho2])
        (by rw [hst0']; simp [h20.symm, ho0.symm, h10.symm, hcl R_T0 D])) ?_
      intro st' s' ⟨hst', hs'⟩
      refine ⟨⟨by omega, ?_⟩, ?_, ?_⟩
      · rw [hst', hst0']
        have hrep : List.range n ++ (List.replicate (d - (k + 1)) (List.range n)).flatten =
            (List.replicate (d - k) (List.range n)).flatten := by
          have hsub : d - k = (d - (k + 1)) + 1 := by omega
          rw [hsub, List.replicate_succ, List.flatten_cons]
        funext r
        by_cases h1 : r = dst
        · subst h1; simp [hrep]
        · by_cases h2 : r = R_T1
          · subst h2; simp [h1]
          · by_cases h3 : r = R_T2
            · subst h3; simp [h1, h2, hcl R_T2 D]
            · simp [h1, h2, h3]
      · rw [hst', hst0']; simp [ho1.symm, h12]
      · have ht2 : st0 R_T2 = [] := by rw [hst0']; simp [ho2.symm, h12.symm, hcl R_T2 D]
        simp [ht2] at hs' ⊢; omega)
    d ((st.set dst []).set R_T1 (unaryNat d))
    ⟨le_rfl, by
      funext r
      by_cases h1 : r = dst
      · subst h1; simp [ho1]
      · by_cases h2 : r = R_T1
        · subst h2; simp [h1]
        · simp [h1, h2]⟩
    (by simp)
  refine Exec.mono houter ?_
  intro st' s' ⟨⟨_, hst'⟩, hcnt', hs'⟩
  refine ⟨?_, ?_⟩
  · rw [hst', hcnt', flatOfTuple_root]
    funext r
    by_cases h1 : r = dst
    · subst h1; simp
    · by_cases h2 : r = R_T1
      · subst h2; simp [h1, hcl R_T1 D]
      · simp [h1, h2]
  · simp [ho1.symm, hcl R_T1 D] at hs' ⊢
    have h12 : 7 * n + n * (7 * n + 7) + 10 + 2 = 7 * n + n * (7 * n + 7) + 12 := by omega
    rw [h12] at hs'; omega

lemma exec_shiftPrefixLoop {listSt : Reg} (hl8 : 8 ≤ listSt.val) :
    ∀ (k : ℕ) (pref suf : List ℕ) (prev : ℕ) (hasLen : ℕ) (st0 : Stacks NK),
      k ≤ suf.length →
      st0 R_T7 = unaryNat k →
      st0 listSt = encList suf →
      st0 R_T6 = encList pref →
      st0 R_T0 = [] →
      (st0 R_T3).length = prev →
      (st0 R_T4).length = hasLen →
      Exec (.loop .whileFalse R_T7 (seqs [popHeadNat listSt R_T3 R_T4, pushHeadNat R_T3 R_T6])) st0
        (fun st' s =>
          ∃ prev' has',
            prev' ≤ prev + listWeight (suf.take k) ∧ has' ≤ max hasLen 1 ∧
            st' R_T7 = [] ∧
            st' listSt = encList (suf.drop k) ∧
            st' R_T6 = encList ((suf.take k).reverse ++ pref) ∧
            st' R_T0 = [] ∧
            (st' R_T3).length = prev' ∧
            (st' R_T4).length = has' ∧
            (∀ r : Reg, r ≠ R_T7 → r ≠ listSt → r ≠ R_T6 → r ≠ R_T3 → r ≠ R_T4 → st' r = st0 r) ∧
            s ≤ 2 * prev + 2 * hasLen + 22 * listWeight (suf.take k) + 2) := by
  have h60 : R_T6 ≠ R_T0 := by decide
  have h30 : R_T3 ≠ R_T0 := by decide
  have h34 : R_T3 ≠ R_T4 := by decide
  have h36 : R_T3 ≠ R_T6 := by decide
  have h37 : R_T3 ≠ R_T7 := by decide
  have h46 : R_T4 ≠ R_T6 := by decide
  have h47 : R_T4 ≠ R_T7 := by decide
  have h67 : R_T6 ≠ R_T7 := by decide
  have hl3 : listSt ≠ R_T3 := fun h => by subst h; dsimp at *; omega
  have hl4 : listSt ≠ R_T4 := fun h => by subst h; dsimp at *; omega
  have hl6 : listSt ≠ R_T6 := fun h => by subst h; dsimp at *; omega
  have hl7 : listSt ≠ R_T7 := fun h => by subst h; dsimp at *; omega
  intro k
  induction k with
  | zero =>
    intro pref suf prev hasLen st0 _ h7 hl h6 h0 h3 h4
    refine ⟨st0, 2, .loop_empty .whileFalse R_T7 _ st0 h7, prev, hasLen, by omega, by omega,
      h7, by simpa using hl, by simpa using h6, h0, h3, h4, fun _ _ _ _ _ _ => rfl, by simp [listWeight]⟩
  | succ k ih =>
    intro pref suf prev hasLen st0 hkle h7 hl h6 h0 h3 h4
    cases suf with
    | nil => simp at hkle
    | cons a suf =>
      have h7' : st0 R_T7 = false :: unaryNat k := by simpa using h7
      set stA := st0.set R_T7 (unaryNat k)
      have hbody : Exec (seqs [popHeadNat listSt R_T3 R_T4, pushHeadNat R_T3 R_T6]) stA
          (fun stB sB =>
            stB = (((stA.set R_T3 (unaryNat a)).set listSt (encList suf)).set R_T4 [true]).set R_T6 (encList (a :: pref)) ∧
            sB ≤ 2 * prev + 2 * hasLen + 10 * a + 17) := by
        unfold seqs
        refine Exec.seq (exec_popHeadNat_cons hl3 hl4 h34 stA a suf (by simp [stA, hl7, hl])) ?_
        rintro _ s1 ⟨rfl, hs1⟩
        refine Exec.of_bigStep (bigStep_pushHeadNat h36 h30 h60 _ a pref
          (by simp [h34, hl3.symm]) (by simp [h46.symm, hl6.symm, h36.symm, stA, h67, h6])
          (by simp [stA, h0, show R_T0 ≠ R_T4 by decide, show R_T0 ≠ listSt from (reg_ne_of_le_lt hl8 D).symm,
            h30.symm, show R_T0 ≠ R_T7 by decide])) ⟨rfl, ?_⟩
        simp [stA, h37, h47, h3, h4] at hs1 ⊢; omega
      rcases hbody with ⟨stB, sB, hbB, hstB, hsB⟩
      rcases ih (a :: pref) suf a 1 stB (by simp at hkle; omega)
        (by rw [hstB]; simp [stA, h67.symm, h47.symm, hl7.symm, h37.symm])
        (by rw [hstB]; simp [hl6, hl4])
        (by rw [hstB]; simp)
        (by rw [hstB]; simp [stA, h0, h60.symm, show R_T0 ≠ R_T4 by decide,
          show R_T0 ≠ listSt from (reg_ne_of_le_lt hl8 D).symm, h30.symm, show R_T0 ≠ R_T7 by decide])
        (by rw [hstB]; simp [h36, h34, hl3.symm])
        (by rw [hstB]; simp [h46]) with
        ⟨stC, sC, hbC, prev', has', hprev', hhas', h7C, hlC, h6C, h0C, h3C, h4C, hfrC, hsC⟩
      have hcomb := BigStep.loop_cont .whileFalse R_T7 _ st0 false (unaryNat k) stB stC [] [] sB sC h7' rfl hbB hbC
      refine ⟨stC, 2 + sB + sC, by simpa using hcomb, prev', has', ?_, ?_, h7C, ?_, ?_, h0C, h3C, h4C, ?_, ?_⟩
      · simp only [List.take_succ_cons, listWeight] at hprev' ⊢; omega
      · omega
      · simpa using hlC
      · simpa [List.take_succ_cons, List.reverse_cons, List.append_assoc] using h6C
      · intro r hr7 hrl hr6 hr3 hr4
        rw [hfrC r hr7 hrl hr6 hr3 hr4, hstB]
        simp [stA, hr7, hrl, hr6, hr3, hr4]
      · simp only [List.take_succ_cons, listWeight] at hsC ⊢; omega

def listGet (listSt idx outVal : Reg) : Prog NK :=
  seqs [
    copyNat idx R_T7,
    .loop .whileFalse R_T7 (seqs [popHeadNat listSt R_T3 R_T4, pushHeadNat R_T3 R_T6]),
    popHeadNat listSt outVal R_T4,
    pushHeadNat outVal listSt,
    clear R_T3,
    clear R_T4,
    revMoveList R_T6 listSt
  ]

lemma exec_listGet {listSt idx outVal : Reg} (hl8 : 8 ≤ listSt.val) (hi8 : 8 ≤ idx.val) (ho8 : 8 ≤ outVal.val)
    (hlo : listSt ≠ outVal) (hio : idx ≠ outVal) (hli : listSt ≠ idx)
    (st : Stacks NK) (xs : List ℕ) (i : ℕ) (hi : i < xs.length)
    (hxs : st listSt = encList xs) (hidx : st idx = unaryNat i)
    (ht0 : st R_T0 = []) (ht3 : st R_T3 = []) (ht4 : st R_T4 = [])
    (ht5 : st R_T5 = []) (ht6 : st R_T6 = []) (ht7 : st R_T7 = []) :
    Exec (listGet listSt idx outVal) st (fun st' s =>
      st' = st.set outVal (unaryNat xs[i]) ∧
      s ≤ 2 * (st outVal).length + 7 * i + 75 * listWeight xs + 60) := by
  have hi7 : idx ≠ R_T7 := reg_ne_of_le_lt hi8 D
  have hi0 : idx ≠ R_T0 := reg_ne_of_le_lt hi8 D
  have h70 : R_T7 ≠ R_T0 := by decide
  have hl0 : listSt ≠ R_T0 := reg_ne_of_le_lt hl8 D
  have ho0 : outVal ≠ R_T0 := reg_ne_of_le_lt ho8 D
  have hl3 : listSt ≠ R_T3 := fun h => by subst h; dsimp at *; omega
  have hl4 : listSt ≠ R_T4 := fun h => by subst h; dsimp at *; omega
  have hl5 : listSt ≠ R_T5 := fun h => by subst h; dsimp at *; omega
  have hl6 : listSt ≠ R_T6 := fun h => by subst h; dsimp at *; omega
  have hl7 : listSt ≠ R_T7 := fun h => by subst h; dsimp at *; omega
  have ho3 : outVal ≠ R_T3 := fun h => by subst h; dsimp at *; omega
  have ho4 : outVal ≠ R_T4 := fun h => by subst h; dsimp at *; omega
  have ho5 : outVal ≠ R_T5 := fun h => by subst h; dsimp at *; omega
  have ho6 : outVal ≠ R_T6 := fun h => by subst h; dsimp at *; omega
  have ho7 : outVal ≠ R_T7 := fun h => by subst h; dsimp at *; omega
  have h34 : R_T3 ≠ R_T4 := by decide
  have h35 : R_T3 ≠ R_T5 := by decide
  have h36 : R_T3 ≠ R_T6 := by decide
  have h37 : R_T3 ≠ R_T7 := by decide
  have h45 : R_T4 ≠ R_T5 := by decide
  have h46 : R_T4 ≠ R_T6 := by decide
  have h47 : R_T4 ≠ R_T7 := by decide
  have h56 : R_T5 ≠ R_T6 := by decide
  have h57 : R_T5 ≠ R_T7 := by decide
  have h67 : R_T6 ≠ R_T7 := by decide
  have hdrop : xs.drop i = xs[i] :: xs.drop (i + 1) := List.drop_eq_getElem_cons hi
  have htake_w : listWeight (xs.take i) + (xs[i] + 1) + listWeight (xs.drop (i + 1)) = listWeight xs := by
    have hsplit : xs.take i ++ (xs[i] :: xs.drop (i + 1)) = xs := by
      rw [← hdrop, List.take_append_drop]
    have := congrArg listWeight hsplit
    simp only [listWeight_append, listWeight] at this; omega
  unfold listGet seqs
  refine Exec.step_big (bigStep_copyNat hi7 hi0 h70 st i hidx ht0) ?_
  refine Exec.seq (exec_shiftPrefixLoop hl8 i [] xs 0 0 (st.set R_T7 (unaryNat i)) (by omega)
    (by simp) (by simp [hl7, hxs]) (by simp [h67, ht6]) (by simp [h70.symm, ht0])
    (by simp [h37, ht3]) (by simp [h47, ht4])) ?_
  rintro st1 s1 ⟨prev', has', hprev', hhas', h71, hl1, h61, h01, h31, h41, hfr1, hs1⟩
  have hdrop1 : st1 listSt = encList (xs[i] :: xs.drop (i + 1)) := by rw [hl1, hdrop]
  refine Exec.seq (exec_popHeadNat_cons hlo hl4 ho4 st1 xs[i] (xs.drop (i + 1)) hdrop1) ?_
  rintro _ s2 ⟨rfl, hs2⟩
  refine Exec.step_big (bigStep_pushHeadNat hlo.symm ho0 hl0 _ xs[i] (xs.drop (i + 1))
    (by simp [ho4, hlo.symm]) (by simp [hl4])
    (by simp [show R_T0 ≠ R_T4 by decide, hl0.symm, ho0.symm, h01])) ?_
  refine Exec.step_big (bigStep_clear R_T3 _) ?_
  refine Exec.step_big (bigStep_clear R_T4 _) ?_
  refine Exec.mono (exec_revMoveList D (by omega) hl6.symm _ (xs.take i).reverse (xs[i] :: xs.drop (i + 1))
    (by simp [h46.symm, h36.symm, hl6.symm, ho6.symm, h61])
    (by simp [hl4, hl3])
    (by simp [show R_T0 ≠ R_T4 by decide, show R_T0 ≠ R_T3 by decide, hl0.symm, ho0.symm, h01])
    (by simp [h34])
    (by simp)
    (by rw [Stacks.set_ne _ _ h45.symm, Stacks.set_ne _ _ h35.symm, Stacks.set_ne _ _ hl5.symm,
      Stacks.set_ne _ _ h45.symm, Stacks.set_ne _ _ hl5.symm, Stacks.set_ne _ _ ho5.symm,
      hfr1 R_T5 h57 hl5.symm h56 h35.symm h45.symm]; simp [h57, ht5])) ?_
  rintro _ s6 ⟨rfl, hs6⟩
  refine ⟨?_, ?_⟩
  · have hrest : (xs.take i).reverse.reverse ++ (xs[i] :: xs.drop (i + 1)) = xs := by
      rw [List.reverse_reverse, ← hdrop, List.take_append_drop]
    funext r
    by_cases hr1 : r = listSt
    · subst hr1; simp [hlo, hxs]
    · by_cases hr2 : r = R_T6
      · subst hr2; simp [hr1, ho6.symm, ht6]
      · by_cases hr3 : r = R_T4
        · subst hr3; simp [hr1, hr2, ho4.symm, ht4]
        · by_cases hr4 : r = R_T3
          · subst hr4; simp [hr1, hr2, hr3, ho3.symm, ht3]
          · by_cases hr5 : r = outVal
            · subst hr5; simp [hr1, hr2, hr3, hr4]
            · by_cases hr6 : r = R_T7
              · subst hr6; simp [hr1, hr2, hr3, hr4, hr5, h71, ht7]
              · simp only [Stacks.set_ne _ _ hr1, Stacks.set_ne _ _ hr2, Stacks.set_ne _ _ hr3,
                  Stacks.set_ne _ _ hr4, Stacks.set_ne _ _ hr5]
                rw [hfr1 r hr6 hr1 hr2 hr4 hr3]
                simp [hr6]
  · have ho1 : st1 outVal = st outVal := by
      rw [hfr1 outVal ho7 hlo.symm ho6 ho3 ho4]; simp [ho7]
    rw [listWeight_reverse] at hs6
    simp [ht7, ho1, h41, hl3.symm, hl4.symm, h34, h34.symm, ho3.symm, h31] at hs1 hs2 hs6 ⊢
    omega

def listSet (listSt idx newVal : Reg) : Prog NK :=
  seqs [
    copyNat idx R_T7,
    .loop .whileFalse R_T7 (seqs [popHeadNat listSt R_T3 R_T4, pushHeadNat R_T3 R_T6]),
    popHeadNat listSt R_T3 R_T4,
    pushHeadNat newVal listSt,
    clear R_T3,
    clear R_T4,
    revMoveList R_T6 listSt
  ]

lemma exec_listSet {listSt idx newVal : Reg} (hl8 : 8 ≤ listSt.val) (hi8 : 8 ≤ idx.val) (hv8 : 8 ≤ newVal.val)
    (hlv : listSt ≠ newVal) (hli : listSt ≠ idx)
    (st : Stacks NK) (xs : List ℕ) (i v : ℕ) (hi : i < xs.length)
    (hxs : st listSt = encList xs) (hidx : st idx = unaryNat i) (hv : st newVal = unaryNat v)
    (ht0 : st R_T0 = []) (ht3 : st R_T3 = []) (ht4 : st R_T4 = [])
    (ht5 : st R_T5 = []) (ht6 : st R_T6 = []) (ht7 : st R_T7 = []) :
    Exec (listSet listSt idx newVal) st (fun st' s =>
      st' = st.set listSt (encList (xs.set i v)) ∧
      s ≤ 7 * i + 75 * listWeight xs + 10 * v + 60) := by
  have hi7 : idx ≠ R_T7 := reg_ne_of_le_lt hi8 D
  have hi0 : idx ≠ R_T0 := reg_ne_of_le_lt hi8 D
  have h70 : R_T7 ≠ R_T0 := by decide
  have hl0 : listSt ≠ R_T0 := reg_ne_of_le_lt hl8 D
  have hv0 : newVal ≠ R_T0 := reg_ne_of_le_lt hv8 D
  have hl3 : listSt ≠ R_T3 := fun h => by subst h; dsimp at *; omega
  have hl4 : listSt ≠ R_T4 := fun h => by subst h; dsimp at *; omega
  have hl5 : listSt ≠ R_T5 := fun h => by subst h; dsimp at *; omega
  have hl6 : listSt ≠ R_T6 := fun h => by subst h; dsimp at *; omega
  have hl7 : listSt ≠ R_T7 := fun h => by subst h; dsimp at *; omega
  have hv3 : newVal ≠ R_T3 := fun h => by subst h; dsimp at *; omega
  have hv4 : newVal ≠ R_T4 := fun h => by subst h; dsimp at *; omega
  have hv6 : newVal ≠ R_T6 := fun h => by subst h; dsimp at *; omega
  have hv7 : newVal ≠ R_T7 := fun h => by subst h; dsimp at *; omega
  have h34 : R_T3 ≠ R_T4 := by decide
  have h35 : R_T3 ≠ R_T5 := by decide
  have h36 : R_T3 ≠ R_T6 := by decide
  have h37 : R_T3 ≠ R_T7 := by decide
  have h45 : R_T4 ≠ R_T5 := by decide
  have h46 : R_T4 ≠ R_T6 := by decide
  have h47 : R_T4 ≠ R_T7 := by decide
  have h56 : R_T5 ≠ R_T6 := by decide
  have h57 : R_T5 ≠ R_T7 := by decide
  have h67 : R_T6 ≠ R_T7 := by decide
  have hdrop : xs.drop i = xs[i] :: xs.drop (i + 1) := List.drop_eq_getElem_cons hi
  have htake_w : listWeight (xs.take i) + (xs[i] + 1) + listWeight (xs.drop (i + 1)) = listWeight xs := by
    have hsplit : xs.take i ++ (xs[i] :: xs.drop (i + 1)) = xs := by
      rw [← hdrop, List.take_append_drop]
    have := congrArg listWeight hsplit
    simp only [listWeight_append, listWeight] at this; omega
  have hset_eq : xs.take i ++ (v :: xs.drop (i + 1)) = xs.set i v := by
    apply List.ext_getElem
    · simp; omega
    · intro j hj1 hj2
      by_cases hji : j < i
      · rw [List.getElem_append_left (by simp; omega), List.getElem_take, List.getElem_set_ne (by omega)]
      · rw [List.getElem_append_right (by simp; omega)]
        by_cases hjeq : j = i
        · subst hjeq; simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
        · have hsub : j - (xs.take i).length = (j - i - 1) + 1 := by
            simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]; omega
          simp only [hsub, List.getElem_cons_succ, List.getElem_drop,
            List.getElem_set_ne (show i ≠ j by omega)]
          congr 1; omega
  unfold listSet seqs
  refine Exec.step_big (bigStep_copyNat hi7 hi0 h70 st i hidx ht0) ?_
  refine Exec.seq (exec_shiftPrefixLoop hl8 i [] xs 0 0 (st.set R_T7 (unaryNat i)) (by omega)
    (by simp) (by simp [hl7, hxs]) (by simp [h67, ht6]) (by simp [h70.symm, ht0])
    (by simp [h37, ht3]) (by simp [h47, ht4])) ?_
  rintro st1 s1 ⟨prev', has', hprev', hhas', h71, hl1, h61, h01, h31, h41, hfr1, hs1⟩
  have hdrop1 : st1 listSt = encList (xs[i] :: xs.drop (i + 1)) := by rw [hl1, hdrop]
  refine Exec.seq (exec_popHeadNat_cons hl3 hl4 h34 st1 xs[i] (xs.drop (i + 1)) hdrop1) ?_
  rintro _ s2 ⟨rfl, hs2⟩
  have hv1 : st1 newVal = unaryNat v := by
    rw [hfr1 newVal hv7 hlv.symm hv6 hv3 hv4]; simp [hv7, hv]
  refine Exec.step_big (bigStep_pushHeadNat hlv.symm hv0 hl0 _ v (xs.drop (i + 1))
    (by simp [hv4, hlv.symm, hv3, hv1]) (by simp [hl4])
    (by simp [show R_T0 ≠ R_T4 by decide, hl0.symm, show R_T0 ≠ R_T3 by decide, h01])) ?_
  refine Exec.step_big (bigStep_clear R_T3 _) ?_
  refine Exec.step_big (bigStep_clear R_T4 _) ?_
  refine Exec.mono (exec_revMoveList D (by omega) hl6.symm _ (xs.take i).reverse (v :: xs.drop (i + 1))
    (by simp [h46.symm, h36.symm, hl6.symm, h61])
    (by simp [hl4, hl3])
    (by simp [show R_T0 ≠ R_T4 by decide, show R_T0 ≠ R_T3 by decide, hl0.symm, h01])
    (by simp [h34])
    (by simp)
    (by rw [Stacks.set_ne _ _ h45.symm, Stacks.set_ne _ _ h35.symm, Stacks.set_ne _ _ hl5.symm,
      Stacks.set_ne _ _ h45.symm, Stacks.set_ne _ _ hl5.symm, Stacks.set_ne _ _ h35.symm,
      hfr1 R_T5 h57 hl5.symm h56 h35.symm h45.symm]; simp [h57, ht5])) ?_
  rintro _ s6 ⟨rfl, hs6⟩
  refine ⟨?_, ?_⟩
  · funext r
    by_cases hr1 : r = listSt
    · subst hr1; simp [hset_eq]
    · by_cases hr2 : r = R_T6
      · subst hr2; simp [hr1, ht6]
      · by_cases hr3 : r = R_T4
        · subst hr3; simp [hr1, hr2, ht4]
        · by_cases hr4 : r = R_T3
          · subst hr4; simp [hr1, hr2, hr3, ht3]
          · by_cases hr5 : r = R_T7
            · subst hr5; simp [hr1, hr2, hr3, hr4, h71, ht7]
            · simp only [Stacks.set_ne _ _ hr1, Stacks.set_ne _ _ hr2, Stacks.set_ne _ _ hr3,
                Stacks.set_ne _ _ hr4]
              rw [hfr1 r hr5 hr1 hr2 hr4 hr3]
              simp [hr5]
  · rw [listWeight_reverse] at hs6
    simp [ht7, h31, h41, hl3.symm, hl4.symm, h34, h34.symm] at hs1 hs2 hs6 ⊢
    omega

def listSwap (listSt idx1 idx2 : Reg) : Prog NK :=
  seqs [
    listGet listSt idx1 R_T8,
    listGet listSt idx2 R_T9,
    listSet listSt idx1 R_T9,
    listSet listSt idx2 R_T8,
    clear R_T8,
    clear R_T9
  ]

lemma exec_listSwap {listSt idx1 idx2 : Reg}
    (hl20 : 20 ≤ listSt.val) (h120 : 20 ≤ idx1.val) (h220 : 20 ≤ idx2.val)
    (hl1 : listSt ≠ idx1) (hl2 : listSt ≠ idx2)
    (st : Stacks NK) (xs : List ℕ) (i1 i2 : ℕ) (hi1 : i1 < xs.length) (hi2 : i2 < xs.length)
    (hxs : st listSt = encList xs) (hidx1 : st idx1 = unaryNat i1) (hidx2 : st idx2 = unaryNat i2)
    (hcl : ScratchClean st) :
    Exec (listSwap listSt idx1 idx2) st (fun st' s =>
      st' = st.set listSt (encList ((xs.set i1 xs[i2]).set i2 xs[i1])) ∧
      s ≤ 14 * i1 + 14 * i2 + 400 * listWeight xs + 300) := by
  have hl8 : listSt ≠ R_T8 := fun h => by subst h; dsimp at *; omega
  have hl9 : listSt ≠ R_T9 := fun h => by subst h; dsimp at *; omega
  have h18 : idx1 ≠ R_T8 := fun h => by subst h; dsimp at *; omega
  have h29 : idx2 ≠ R_T9 := fun h => by subst h; dsimp at *; omega
  have h19 : idx1 ≠ R_T9 := fun h => by subst h; dsimp at *; omega
  have h28 : idx2 ≠ R_T8 := fun h => by subst h; dsimp at *; omega
  have h89 : R_T8 ≠ R_T9 := by decide
  have hw1 : xs[i1] + 1 ≤ listWeight xs := by
    have hsplit : xs.take i1 ++ (xs[i1] :: xs.drop (i1 + 1)) = xs := by
      rw [← List.drop_eq_getElem_cons hi1, List.take_append_drop]
    have := congrArg listWeight hsplit
    simp only [listWeight_append, listWeight] at this; omega
  have hw2 : xs[i2] + 1 ≤ listWeight xs := by
    have hsplit : xs.take i2 ++ (xs[i2] :: xs.drop (i2 + 1)) = xs := by
      rw [← List.drop_eq_getElem_cons hi2, List.take_append_drop]
    have := congrArg listWeight hsplit
    simp only [listWeight_append, listWeight] at this; omega
  have hwset : listWeight (xs.set i1 xs[i2]) ≤ listWeight xs + xs[i2] + 1 := listWeight_set_le xs i1 xs[i2]
  unfold listSwap seqs
  refine Exec.seq (exec_listGet (by omega) (by omega) D hl8 h18 hl1 st xs i1 hi1 hxs hidx1
    (hcl R_T0 D) (hcl R_T3 D) (hcl R_T4 D)
    (hcl R_T5 D) (hcl R_T6 D) (hcl R_T7 D)) ?_
  rintro _ s1 ⟨rfl, hs1⟩
  refine Exec.seq (exec_listGet (by omega) (by omega) D hl9 h29 hl2 _ xs i2 hi2
    (by simp [hl8, hxs]) (by simp [h28, hidx2])
    (by simp [show R_T0 ≠ R_T8 by decide, hcl R_T0 D])
    (by simp [show R_T3 ≠ R_T8 by decide, hcl R_T3 D])
    (by simp [show R_T4 ≠ R_T8 by decide, hcl R_T4 D])
    (by simp [show R_T5 ≠ R_T8 by decide, hcl R_T5 D])
    (by simp [show R_T6 ≠ R_T8 by decide, hcl R_T6 D])
    (by simp [show R_T7 ≠ R_T8 by decide, hcl R_T7 D])) ?_
  rintro _ s2 ⟨rfl, hs2⟩
  refine Exec.seq (exec_listSet (by omega) (by omega) D hl9 hl1 _ xs i1 xs[i2] hi1
    (by simp [hl9, hl8, hxs]) (by simp [h19, h18, hidx1]) (by simp)
    (by simp [show R_T0 ≠ R_T9 by decide, show R_T0 ≠ R_T8 by decide, hcl R_T0 D])
    (by simp [show R_T3 ≠ R_T9 by decide, show R_T3 ≠ R_T8 by decide, hcl R_T3 D])
    (by simp [show R_T4 ≠ R_T9 by decide, show R_T4 ≠ R_T8 by decide, hcl R_T4 D])
    (by simp [show R_T5 ≠ R_T9 by decide, show R_T5 ≠ R_T8 by decide, hcl R_T5 D])
    (by simp [show R_T6 ≠ R_T9 by decide, show R_T6 ≠ R_T8 by decide, hcl R_T6 D])
    (by simp [show R_T7 ≠ R_T9 by decide, show R_T7 ≠ R_T8 by decide, hcl R_T7 D])) ?_
  rintro _ s3 ⟨rfl, hs3⟩
  refine Exec.seq (exec_listSet (by omega) (by omega) D hl8 hl2 _ (xs.set i1 xs[i2]) i2 xs[i1]
    (by simpa using hi2) (by simp) (by simp [hl2.symm, h29, h28, hidx2]) (by simp [hl8.symm, h89])
    (by simp [show R_T0 ≠ listSt from (reg_ne_of_le_lt hl20 D).symm, show R_T0 ≠ R_T9 by decide, show R_T0 ≠ R_T8 by decide, hcl R_T0 D])
    (by simp [show R_T3 ≠ listSt from fun h => by subst h; dsimp at *; omega, show R_T3 ≠ R_T9 by decide, show R_T3 ≠ R_T8 by decide, hcl R_T3 D])
    (by simp [show R_T4 ≠ listSt from fun h => by subst h; dsimp at *; omega, show R_T4 ≠ R_T9 by decide, show R_T4 ≠ R_T8 by decide, hcl R_T4 D])
    (by simp [show R_T5 ≠ listSt from fun h => by subst h; dsimp at *; omega, show R_T5 ≠ R_T9 by decide, show R_T5 ≠ R_T8 by decide, hcl R_T5 D])
    (by simp [show R_T6 ≠ listSt from fun h => by subst h; dsimp at *; omega, show R_T6 ≠ R_T9 by decide, show R_T6 ≠ R_T8 by decide, hcl R_T6 D])
    (by simp [show R_T7 ≠ listSt from fun h => by subst h; dsimp at *; omega, show R_T7 ≠ R_T9 by decide, show R_T7 ≠ R_T8 by decide, hcl R_T7 D])) ?_
  rintro _ s4 ⟨rfl, hs4⟩
  refine Exec.step_big (bigStep_clear R_T8 _) ?_
  refine Exec.of_bigStep (bigStep_clear R_T9 _) ⟨?_, ?_⟩
  · funext r
    by_cases hr1 : r = listSt
    · subst hr1; simp [hl9, hl8]
    · by_cases hr2 : r = R_T9
      · subst hr2; simp [hr1, hcl R_T9 D]
      · by_cases hr3 : r = R_T8
        · subst hr3; simp [hr1, hr2, hcl R_T8 D]
        · simp [hr1, hr2, hr3]
  · simp [hcl R_T8 D, hcl R_T9 D, h89, h89.symm, hl8.symm, hl9.symm] at hs1 hs2 hs3 hs4 ⊢
    omega

def cmpList (listA listB outEq outLt : Reg) : Prog NK :=
  seqs [
    setFlag outEq true,
    setFlag outLt false,
    .push R_CLF true,
    .loop .whileTrue R_CLF
      (seqs [
        popHeadNat listA R_VA R_HA,
        popHeadNat listB R_VB R_HB,
        ifFlag R_HA
          (seqs [
            pushHeadNat R_VA R_SA,
            ifFlag R_HB
              (seqs [
                pushHeadNat R_VB R_SB,
                cmpNat R_VA R_VB R_FEQ R_FLT,
                ifFlag R_FEQ
                  (.push R_CLF true)
                  (seqs [
                    setFlag outEq false,
                    ifFlag R_FLT (setFlag outLt true) (setFlag outLt false)
                  ])
              ])
              (seqs [setFlag outEq false, setFlag outLt false])
          ])
          (ifFlag R_HB
            (seqs [pushHeadNat R_VB R_SB, setFlag outEq false, setFlag outLt true])
            .skip)
      ]),
    revMoveList R_SA listA,
    revMoveList R_SB listB,
    clear R_VA, clear R_VB, clear R_FEQ, clear R_FLT
  ]

set_option maxHeartbeats 800000 in
lemma exec_cmpList {listA listB outEq outLt : Reg}
    (ha20 : 20 ≤ listA.val) (hb20 : 20 ≤ listB.val) (he20 : 20 ≤ outEq.val) (hl20 : 20 ≤ outLt.val)
    (hab : listA ≠ listB) (heql : outEq ≠ outLt)
    (hae : listA ≠ outEq) (hal : listA ≠ outLt) (hbe : listB ≠ outEq) (hbl : listB ≠ outLt)
    (st : Stacks NK) (xs ys : List ℕ)
    (hxs : st listA = encList xs) (hys : st listB = encList ys) (hcl : ScratchClean st) :
    Exec (cmpList listA listB outEq outLt) st (fun st' s =>
      st' = (st.set outEq (flagBool (decide (xs = ys)))).set outLt (flagBool (listLt xs ys)) ∧
      s ≤ 2 * (st outEq).length + 2 * (st outLt).length + 160 * listWeight xs + 160 * listWeight ys + 150) := by
  have hA (s : Reg) (hs : s.val < 19 := by decide) : listA ≠ s := fun h => by subst h; omega
  have hB (s : Reg) (hs : s.val < 19 := by decide) : listB ≠ s := fun h => by subst h; omega
  have hE (s : Reg) (hs : s.val < 19 := by decide) : outEq ≠ s := fun h => by subst h; omega
  have hL (s : Reg) (hs : s.val < 19 := by decide) : outLt ≠ s := fun h => by subst h; omega
  have hA' (s : Reg) (hs : s.val < 19 := by decide) : s ≠ listA := (hA s hs).symm
  have hB' (s : Reg) (hs : s.val < 19 := by decide) : s ≠ listB := (hB s hs).symm
  have hE' (s : Reg) (hs : s.val < 19 := by decide) : s ≠ outEq := (hE s hs).symm
  have hL' (s : Reg) (hs : s.val < 19 := by decide) : s ≠ outLt := (hL s hs).symm
  have hR1 {r : Reg} (hr : r.val < 10) (s : Reg) (hs : 10 ≤ s.val := by decide) : r ≠ s := fun h => by subst h; omega
  have hR2 {r : Reg} (hr : 19 ≤ r.val) (s : Reg) (hs : s.val < 19 := by decide) : r ≠ s := fun h => by subst h; omega
  have hRA {r : Reg} (hr : r.val < 10) : r ≠ listA := fun h => by subst h; omega
  have hRB {r : Reg} (hr : r.val < 10) : r ≠ listB := fun h => by subst h; omega
  have hRE {r : Reg} (hr : r.val < 10) : r ≠ outEq := fun h => by subst h; omega
  have hRL {r : Reg} (hr : r.val < 10) : r ≠ outLt := fun h => by subst h; omega
  let clBody : Prog NK :=
    seqs [
      popHeadNat listA R_VA R_HA,
      popHeadNat listB R_VB R_HB,
      ifFlag R_HA
        (seqs [
          pushHeadNat R_VA R_SA,
          ifFlag R_HB
            (seqs [
              pushHeadNat R_VB R_SB,
              cmpNat R_VA R_VB R_FEQ R_FLT,
              ifFlag R_FEQ
                (.push R_CLF true)
                (seqs [
                  setFlag outEq false,
                  ifFlag R_FLT (setFlag outLt true) (setFlag outLt false)
                ])
            ])
            (seqs [setFlag outEq false, setFlag outLt false])
        ])
        (ifFlag R_HB
          (seqs [pushHeadNat R_VB R_SB, setFlag outEq false, setFlag outLt true])
          .skip)
    ]
  have hloop : ∀ (as bs psa psb : List ℕ) (pva pvb : ℕ) (st0 : Stacks NK),
      st0 listA = encList as → st0 listB = encList bs →
      st0 R_SA = encList psa → st0 R_SB = encList psb →
      st0 R_CLF = [true] → st0 outEq = [true] → st0 outLt = [] →
      (∀ r : Reg, r.val < 10 → st0 r = []) →
      (st0 R_VA).length = pva → (st0 R_VB).length = pvb →
      st0 R_HA = [] → st0 R_HB = [] → st0 R_FEQ = [] → (st0 R_FLT).length ≤ 1 →
      Exec (.loop .whileTrue R_CLF clBody) st0
        (fun st' s =>
          ∃ kva kvb sufA sufB preA preB,
            preA.reverse ++ sufA = as ∧ preB.reverse ++ sufB = bs ∧
            kva ≤ pva + listWeight as ∧ kvb ≤ pvb + listWeight bs ∧
            st' listA = encList sufA ∧ st' listB = encList sufB ∧
            st' R_SA = encList (preA ++ psa) ∧ st' R_SB = encList (preB ++ psb) ∧
            st' outEq = flagBool (decide (as = bs)) ∧ st' outLt = flagBool (listLt as bs) ∧
            st' R_CLF = [] ∧ st' R_HA = [] ∧ st' R_HB = [] ∧ st' R_FEQ = [] ∧ (st' R_FLT).length ≤ 1 ∧
            (st' R_VA).length = kva ∧ (st' R_VB).length = kvb ∧
            (∀ r : Reg, r.val < 10 → st' r = []) ∧
            (∀ r : Reg, 19 ≤ r.val → r ≠ listA → r ≠ listB → r ≠ outEq → r ≠ outLt → st' r = st0 r) ∧
            s ≤ 2 * pva + 2 * pvb + 75 * listWeight as + 75 * listWeight bs + 75) := by
    intro as
    induction as with
    | nil =>
      intro bs psa psb pva pvb st0 ha hb hsa hsb hclf heq hlt hlt10 hva hvb hha hhb hfeq hflt
      set stA := st0.set R_CLF []
      cases bs with
      | nil =>
        have hbody : Exec clBody stA
            (fun stB sB => stB = (stA.set R_VA []).set R_VB [] ∧ sB ≤ 2 * pva + 2 * pvb + 20) := by
          unfold clBody seqs
          refine Exec.seq (exec_popHeadNat_nil (fun h => by subst h; dsimp at *; omega) (fun h => by subst h; dsimp at *; omega)
            D stA (by simp [stA, hA R_CLF, ha])) ?_
          rintro _ s1 ⟨rfl, hs1⟩
          refine Exec.seq (exec_popHeadNat_nil (fun h => by subst h; dsimp at *; omega) (fun h => by subst h; dsimp at *; omega)
            D _ (by simp [stA, hB R_HA,
              hB R_VA, hB R_CLF, hb])) ?_
          rintro _ s2 ⟨rfl, hs2⟩
          refine exec_ifFlag (b := false) (by simp) ?_
          refine exec_ifFlag (b := false) (by simp) ?_
          refine Exec.skip ⟨?_, ?_⟩
          · funext r
            by_cases h1 : r = R_HB
            · subst h1; simp [stA, hhb]
            · by_cases h2 : r = R_HA
              · subst h2; simp [stA, h1, hha]
              · by_cases h3 : r = R_VB
                · subst h3; simp [h1, h2]
                · by_cases h4 : r = R_VA
                  · subst h4; simp [h1, h2, h3]
                  · simp [h1, h2, h3, h4]
          · simp [stA, hva, hvb, hha, hhb] at hs1 hs2 ⊢; omega
        rcases hbody with ⟨stB, sB, hbB, hstB, hsB⟩
        have hdone := BigStep.loop_empty .whileTrue R_CLF clBody stB (by rw [hstB]; simp [stA])
        have hcomb := BigStep.loop_cont .whileTrue R_CLF clBody st0 true [] stB stB [] [] sB 2 hclf rfl hbB hdone
        refine ⟨stB, 2 + sB + 2, by simpa using hcomb, 0, 0, [], [], [], [], rfl, rfl,
          by omega, by omega,
          by rw [hstB]; simp [stA, hA R_VB,
            hA R_VA, hA R_CLF, ha],
          by rw [hstB]; simp [stA, hB R_VB,
            hB R_VA, hB R_CLF, hb],
          by rw [hstB]; simp [stA, hsa], by rw [hstB]; simp [stA, hsb],
          by rw [hstB]; simp [stA, hE R_VB,
            hE R_VA, hE R_CLF, heq],
          by rw [hstB]; simp [stA, hL R_VB,
            hL R_VA, hL R_CLF, hlt, listLt],
          by rw [hstB]; simp [stA], by rw [hstB]; simp [stA, hha], by rw [hstB]; simp [stA, hhb],
          by rw [hstB]; simp [stA, hfeq], by rw [hstB]; simpa [stA] using hflt,
          by rw [hstB]; simp, by rw [hstB]; simp,
          fun r hr => by rw [hstB]; simp [stA, hR1 hr R_VB,
            hR1 hr R_VA, hR1 hr R_CLF, hlt10 r hr],
          fun r hr _ _ _ _ => by rw [hstB]; simp [stA, hR2 hr R_VB,
            hR2 hr R_VA, hR2 hr R_CLF],
          by simp [listWeight]; omega⟩
      | cons b bs =>
        have hbody : Exec clBody stA
            (fun stB sB =>
              stB = (((((stA.set R_VA []).set R_VB (unaryNat b)).set listB (encList bs)).set R_SB
                (encList (b :: psb))).set outEq []).set outLt [true] ∧
              sB ≤ 2 * pva + 2 * pvb + 10 * b + 36) := by
          unfold clBody seqs
          refine Exec.seq (exec_popHeadNat_nil (fun h => by subst h; dsimp at *; omega) (fun h => by subst h; dsimp at *; omega)
            D stA (by simp [stA, hA R_CLF, ha])) ?_
          rintro _ s1 ⟨rfl, hs1⟩
          refine Exec.seq (exec_popHeadNat_cons (fun h => by subst h; dsimp at *; omega) (fun h => by subst h; dsimp at *; omega)
            D _ b bs (by simp [stA, hB R_HA,
              hB R_VA, hB R_CLF, hb])) ?_
          rintro _ s2 ⟨rfl, hs2⟩
          refine exec_ifFlag (b := false) (by simp [hB' R_HA]) ?_
          refine exec_ifFlag (b := true) (by simp) ?_
          refine Exec.step_big (bigStep_pushHeadNat D D D _ b psb
            (by simp [hB' R_VB])
            (by simp [stA, hB' R_SB, hsb])
            (by simp [stA, show R_T0 ≠ R_HB by decide, show R_T0 ≠ R_HA by decide,
              show R_T0 ≠ R_VB by decide, show R_T0 ≠ R_VA by decide, show R_T0 ≠ R_CLF by decide,
              hB' R_T0, hlt10 R_T0 D])) ?_
          refine Exec.step_big (bigStep_setFlag outEq false _) ?_
          refine Exec.of_bigStep (bigStep_setFlag outLt true _) ⟨?_, ?_⟩
          · funext r
            by_cases h1 : r = outLt
            · subst r; simp
            · by_cases h2 : r = outEq
              · subst r; simp [h1]
              · by_cases h3 : r = R_SB
                · subst r; simp [h1, h2]
                · by_cases h4 : r = listB
                  · subst r; simp [h1, h2, h3, hB R_HB,
                      hB R_HA]
                  · by_cases h5 : r = R_VB
                    · subst r; simp [h1, h2, h3, h4]
                    · by_cases h6 : r = R_VA
                      · subst r; simp [h1, h2, h3, h4, h5]
                      · by_cases h7 : r = R_HB
                        · subst r; simp [stA, h1, h2, h3, h4, h5, h6, hhb]
                        · by_cases h8 : r = R_HA
                          · subst r; simp [stA, h1, h2, h3, h4, h5, h6, h7, hha]
                          · simp [h1, h2, h3, h4, h5, h6, h7, h8]
          · simp [stA, hva, hvb, hha, hhb, heql.symm, hbe.symm, hbl.symm, heq, hlt,
              hE R_SB,
              hE R_HB,
              hE R_HA,
              hE R_VB,
              hE R_VA,
              hE R_CLF,
              hL R_SB,
              hL R_HB,
              hL R_HA,
              hL R_VB,
              hL R_VA,
              hL R_CLF] at hs1 hs2 ⊢; omega
        rcases hbody with ⟨stB, sB, hbB, hstB, hsB⟩
        have hdone := BigStep.loop_empty .whileTrue R_CLF clBody stB (by
          rw [hstB]; simp [stA, hL' R_CLF,
            hE' R_CLF, hB' R_CLF])
        have hcomb := BigStep.loop_cont .whileTrue R_CLF clBody st0 true [] stB stB [] [] sB 2 hclf rfl hbB hdone
        refine ⟨stB, 2 + sB + 2, by simpa using hcomb, 0, b, [], bs, [], [b], rfl, by simp,
          by omega, by simp [listWeight]; omega,
          by rw [hstB]; simp [stA, hal, hae, hab, hA R_SB,
            hA R_VB, hA R_VA,
            hA R_CLF, ha],
          by rw [hstB]; simp [hbl, hbe, hB R_SB],
          by rw [hstB]; simp [stA, hL' R_SA,
            hE' R_SA, hB' R_SA, hsa],
          by rw [hstB]; simp [hL' R_SB,
            hE' R_SB],
          by rw [hstB]; simp [heql],
          by rw [hstB]; simp [listLt],
          by rw [hstB]; simp [stA, hL' R_CLF,
            hE' R_CLF, hB' R_CLF],
          by rw [hstB]; simp [stA, hL' R_HA,
            hE' R_HA, hB' R_HA, hha],
          by rw [hstB]; simp [stA, hL' R_HB,
            hE' R_HB, hB' R_HB, hhb],
          by rw [hstB]; simp [stA, hL' R_FEQ,
            hE' R_FEQ, hB' R_FEQ, hfeq],
          by rw [hstB]; simpa [stA, hL' R_FLT,
            hE' R_FLT, hB' R_FLT] using hflt,
          by rw [hstB]; simp [hL' R_VA,
            hE' R_VA, hB' R_VA],
          by rw [hstB]; simp [hL' R_VB,
            hE' R_VB, hB' R_VB],
          fun r hr => by rw [hstB]; simp [stA, hRL hr,
            hRE hr, hR1 hr R_SB,
            hRB hr, hR1 hr R_VB,
            hR1 hr R_VA, hR1 hr R_CLF, hlt10 r hr],
          fun r hr _ hrb hre hrl => by rw [hstB]; simp [stA, hrl, hre, hrb,
            hR2 hr R_SB, hR2 hr R_VB,
            hR2 hr R_VA, hR2 hr R_CLF],
          by simp [listWeight]; omega⟩
    | cons a as ih =>
      intro bs psa psb pva pvb st0 ha hb hsa hsb hclf heq hlt hlt10 hva hvb hha hhb hfeq hflt
      set stA := st0.set R_CLF []
      cases bs with
      | nil =>
        have hbody : Exec clBody stA
            (fun stB sB =>
              stB = (((((stA.set R_VA (unaryNat a)).set listA (encList as)).set R_VB []).set R_SA
                (encList (a :: psa))).set outEq []).set outLt [] ∧
              sB ≤ 2 * pva + 2 * pvb + 10 * a + 36) := by
          unfold clBody seqs
          refine Exec.seq (exec_popHeadNat_cons (fun h => by subst h; dsimp at *; omega) (fun h => by subst h; dsimp at *; omega)
            D stA a as (by simp [stA, hA R_CLF, ha])) ?_
          rintro _ s1 ⟨rfl, hs1⟩
          refine Exec.seq (exec_popHeadNat_nil (fun h => by subst h; dsimp at *; omega) (fun h => by subst h; dsimp at *; omega)
            D _ (by simp [stA, hB R_HA,
              hab.symm, hB R_VA,
              hB R_CLF, hb])) ?_
          rintro _ s2 ⟨rfl, hs2⟩
          refine exec_ifFlag (b := true) (by simp) ?_
          refine Exec.step_big (bigStep_pushHeadNat D D D _ a psa
            (by simp [hA' R_VA])
            (by simp [stA, hA' R_SA, hsa])
            (by simp [stA, show R_T0 ≠ R_HA by decide, show R_T0 ≠ R_HB by decide,
              show R_T0 ≠ R_VB by decide, show R_T0 ≠ R_VA by decide, show R_T0 ≠ R_CLF by decide,
              hA' R_T0, hlt10 R_T0 D])) ?_
          refine exec_ifFlag (b := false) (by simp) ?_
          refine Exec.step_big (bigStep_setFlag outEq false _) ?_
          refine Exec.of_bigStep (bigStep_setFlag outLt false _) ⟨?_, ?_⟩
          · funext r
            by_cases h1 : r = outLt
            · subst r; simp
            · by_cases h2 : r = outEq
              · subst r; simp [h1]
              · by_cases h3 : r = R_SA
                · subst r; simp [h1, h2]
                · by_cases h4 : r = R_VB
                  · subst r; simp [h1, h2, h3]
                  · by_cases h5 : r = listA
                    · subst r; simp [h1, h2, h3, h4, hA R_HB,
                        hA R_HA]
                    · by_cases h6 : r = R_VA
                      · subst r; simp [h1, h2, h3, h4, h5]
                      · by_cases h7 : r = R_HB
                        · subst r; simp [stA, h1, h2, h3, h4, h5, h6, hhb]
                        · by_cases h8 : r = R_HA
                          · subst r; simp [stA, h1, h2, h3, h4, h5, h6, h7, hha]
                          · simp [h1, h2, h3, h4, h5, h6, h7, h8]
          · simp [stA, hva, hvb, hha, hhb, heql.symm, hae.symm, hal.symm, heq, hlt,
              hA' R_VB,
              hA' R_HB,
              hE R_HB,
              hE R_SA,
              hE R_HA,
              hE R_VB,
              hE R_VA,
              hE R_CLF,
              hL R_HB,
              hL R_SA,
              hL R_HA,
              hL R_VB,
              hL R_VA,
              hL R_CLF] at hs1 hs2 ⊢; omega
        rcases hbody with ⟨stB, sB, hbB, hstB, hsB⟩
        have hdone := BigStep.loop_empty .whileTrue R_CLF clBody stB (by
          rw [hstB]; simp [stA, hL' R_CLF,
            hE' R_CLF, hA' R_CLF])
        have hcomb := BigStep.loop_cont .whileTrue R_CLF clBody st0 true [] stB stB [] [] sB 2 hclf rfl hbB hdone
        refine ⟨stB, 2 + sB + 2, by simpa using hcomb, a, 0, as, [], [a], [], by simp, rfl,
          by simp [listWeight]; omega, by omega,
          by rw [hstB]; simp [hal, hae, hA R_SA,
            hA R_VB],
          by rw [hstB]; simp [stA, hbl, hbe, hab.symm, hB R_SA,
            hB R_VB, hB R_VA,
            hB R_CLF, hb],
          by rw [hstB]; simp [hL' R_SA,
            hE' R_SA],
          by rw [hstB]; simp [stA, hL' R_SB,
            hE' R_SB, hA' R_SB, hsb],
          by rw [hstB]; simp [heql],
          by rw [hstB]; simp [listLt],
          by rw [hstB]; simp [stA, hL' R_CLF,
            hE' R_CLF, hA' R_CLF],
          by rw [hstB]; simp [stA, hL' R_HA,
            hE' R_HA, hA' R_HA, hha],
          by rw [hstB]; simp [stA, hL' R_HB,
            hE' R_HB, hA' R_HB, hhb],
          by rw [hstB]; simp [stA, hL' R_FEQ,
            hE' R_FEQ, hA' R_FEQ, hfeq],
          by rw [hstB]; simpa [stA, hL' R_FLT,
            hE' R_FLT, hA' R_FLT] using hflt,
          by rw [hstB]; simp [hL' R_VA,
            hE' R_VA, hA' R_VA],
          by rw [hstB]; simp [hL' R_VB,
            hE' R_VB],
          fun r hr => by rw [hstB]; simp [stA, hRL hr,
            hRE hr, hR1 hr R_SA,
            hRA hr, hR1 hr R_VB,
            hR1 hr R_VA, hR1 hr R_CLF, hlt10 r hr],
          fun r hr hra _ hre hrl => by rw [hstB]; simp [stA, hrl, hre, hra,
            hR2 hr R_SA, hR2 hr R_VB,
            hR2 hr R_VA, hR2 hr R_CLF],
          by simp [listWeight]; omega⟩
      | cons b bs =>
        have hbody : Exec clBody stA
            (fun stB sB =>
              (if a = b then
                stB = (((((((stA.set R_VA (unaryNat a)).set listA (encList as)).set R_VB (unaryNat b)).set listB
                  (encList bs)).set R_SA (encList (a :: psa))).set R_SB (encList (b :: psb))).set R_FLT
                    (flagBool (decide (a < b)))).set R_CLF [true]
               else
                stB = ((((((((stA.set R_VA (unaryNat a)).set listA (encList as)).set R_VB (unaryNat b)).set listB
                  (encList bs)).set R_SA (encList (a :: psa))).set R_SB (encList (b :: psb))).set R_FLT
                    []).set outEq []).set outLt (flagBool (decide (a < b)))) ∧
              sB ≤ 2 * pva + 2 * pvb + 30 * a + 30 * b + 90) := by
          unfold clBody seqs
          refine Exec.seq (exec_popHeadNat_cons (fun h => by subst h; dsimp at *; omega) (fun h => by subst h; dsimp at *; omega)
            D stA a as (by simp [stA, hA R_CLF, ha])) ?_
          rintro _ s1 ⟨rfl, hs1⟩
          refine Exec.seq (exec_popHeadNat_cons (fun h => by subst h; dsimp at *; omega) (fun h => by subst h; dsimp at *; omega)
            D _ b bs (by simp [stA, hB R_HA,
              hab.symm, hB R_VA,
              hB R_CLF, hb])) ?_
          rintro _ s2 ⟨rfl, hs2⟩
          refine exec_ifFlag (b := true) (by simp [hB' R_HA]) ?_
          refine Exec.step_big (bigStep_pushHeadNat D D D _ a psa
            (by simp [hB' R_VA, hA' R_VA])
            (by simp [stA, hB' R_SA,
              hA' R_SA, hsa])
            (by simp [stA, show R_T0 ≠ R_HA by decide, show R_T0 ≠ R_HB by decide,
              show R_T0 ≠ R_VB by decide, show R_T0 ≠ R_VA by decide, show R_T0 ≠ R_CLF by decide,
              hB' R_T0,
              hA' R_T0, hlt10 R_T0 D])) ?_
          refine exec_ifFlag (b := true) (by simp) ?_
          refine Exec.step_big (bigStep_pushHeadNat D D D _ b psb
            (by simp [hB' R_VB])
            (by simp [stA, hB' R_SB,
              hA' R_SB, hsb])
            (by simp [stA, show R_T0 ≠ R_HB by decide, show R_T0 ≠ R_SA by decide, show R_T0 ≠ R_HA by decide,
              show R_T0 ≠ R_VB by decide, show R_T0 ≠ R_VA by decide, show R_T0 ≠ R_CLF by decide,
              hB' R_T0,
              hA' R_T0, hlt10 R_T0 D])) ?_
          refine Exec.seq (exec_cmpNat D D D D D _ a b
            (by simp [hB' R_VA, hA' R_VA])
            (by simp [hB' R_VB])
            (by simp [stA, show R_T0 ≠ R_SB by decide, show R_T0 ≠ R_HB by decide, show R_T0 ≠ R_SA by decide,
              show R_T0 ≠ R_HA by decide, show R_T0 ≠ R_VB by decide, show R_T0 ≠ R_VA by decide,
              show R_T0 ≠ R_CLF by decide,
              hB' R_T0,
              hA' R_T0, hlt10 R_T0 D])
            (by simp [stA, show R_T1 ≠ R_SB by decide, show R_T1 ≠ R_HB by decide, show R_T1 ≠ R_SA by decide,
              show R_T1 ≠ R_HA by decide, show R_T1 ≠ R_VB by decide, show R_T1 ≠ R_VA by decide,
              show R_T1 ≠ R_CLF by decide,
              hB' R_T1,
              hA' R_T1, hlt10 R_T1 D])
            (by simp [stA, hB' R_T2,
              hA' R_T2, hlt10 R_T2 D])
            (by simp [stA, hB' R_T5,
              hA' R_T5, hlt10 R_T5 D])) ?_
          rintro _ s3 ⟨rfl, hs3⟩
          refine exec_ifFlag (b := decide (a = b)) (by simp) ?_
          by_cases hab_eq : a = b
          · simp only [hab_eq, decide_true, ↓reduceIte]
            refine Exec.of_bigStep (BigStep.push R_CLF true _) ⟨?_, ?_⟩
            · funext r
              by_cases h1 : r = R_CLF
              · subst h1; simp [stA, hB' R_CLF,
                  hA' R_CLF]
              · by_cases h2 : r = R_FLT
                · subst h2; simp [h1]
                · by_cases h3 : r = R_FEQ
                  · subst h3; simp [stA, h1, h2, hB' R_FEQ,
                      hA' R_FEQ, hfeq]
                  · by_cases h4 : r = R_SB
                    · subst h4; simp [h1, h2, h3]
                    · by_cases h5 : r = R_SA
                      · subst h5; simp [h1, h2, h3, h4]
                      · by_cases h6 : r = R_HB
                        · subst h6; simp [stA, h1, h2, h3, h4, h5, hB' R_HB,
                            hA' R_HB, hhb]
                        · by_cases h7 : r = R_HA
                          · subst h7; simp [stA, h1, h2, h3, h4, h5, h6, hB' R_HA,
                              hA' R_HA, hha]
                          · by_cases h8 : r = listB
                            · subst r; simp [h1, h2, h3, h4, h5, h6, h7]
                            · by_cases h9 : r = R_VB
                              · subst r; simp [h1, h2, h3, h4, h5, h6, h7, h8]
                              · simp [h1, h2, h3, h4, h5, h6, h7, h8, h9]
            · simp [stA, hva, hvb, hha, hhb, hfeq,
                hA' R_VB,
                hA' R_HB,
                hB' R_FEQ,
                hA' R_FEQ,
                hB' R_FLT,
                hA' R_FLT] at hs1 hs2 hs3 ⊢; omega
          · simp only [hab_eq, decide_false, Bool.false_eq_true, ↓reduceIte]
            refine Exec.step_big (bigStep_setFlag outEq false _) ?_
            refine exec_ifFlag (b := decide (a < b)) (by simp [hE' R_FLT]) ?_
            cases hlt_ab : decide (a < b) with
            | false =>
              refine Exec.of_bigStep (bigStep_setFlag outLt false _) ⟨?_, ?_⟩
              · funext r
                by_cases h1 : r = outLt
                · subst r; simp
                · by_cases h2 : r = outEq
                  · subst r; simp [h1, hE R_FLT]
                  · by_cases h3 : r = R_FLT
                    · subst r; simp [h1, h2]
                    · by_cases h4 : r = R_FEQ
                      · subst r; simp [stA, h1, h2, h3, hB' R_FEQ,
                          hA' R_FEQ, hfeq]
                      · by_cases h5 : r = R_SB
                        · subst r; simp [h1, h2, h3, h4]
                        · by_cases h6 : r = R_SA
                          · subst r; simp [h1, h2, h3, h4, h5]
                          · by_cases h7 : r = R_HB
                            · subst r; simp [stA, h1, h2, h3, h4, h5, h6, hB' R_HB,
                                hA' R_HB, hhb]
                            · by_cases h8 : r = R_HA
                              · subst r; simp [stA, h1, h2, h3, h4, h5, h6, h7, hB' R_HA,
                                  hA' R_HA, hha]
                              · by_cases h9 : r = listB
                                · subst r; simp [h1, h2, h3, h4, h5, h6, h7, h8]
                                · by_cases h10 : r = R_VB
                                  · subst r; simp [h1, h2, h3, h4, h5, h6, h7, h8, h9]
                                  · simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
              · simp [stA, hva, hvb, hha, hhb, hfeq, heq, hlt, heql.symm, hae.symm, hal.symm, hbe.symm, hbl.symm,
                  hA' R_VB,
                  hA' R_HB,
                  hB' R_FEQ,
                  hA' R_FEQ,
                  hB' R_FLT,
                  hA' R_FLT,
                  hE R_FEQ,
                  hE R_FLT,
                  hE R_SB,
                  hE R_HB,
                  hE R_SA,
                  hE R_HA,
                  hE R_VB,
                  hE R_VA,
                  hE R_CLF,
                  hL R_FLT,
                  hL R_FEQ,
                  hL R_SB,
                  hL R_HB,
                  hL R_SA,
                  hL R_HA,
                  hL R_VB,
                  hL R_VA,
                  hL R_CLF] at hs1 hs2 hs3 ⊢; omega
            | true =>
              refine Exec.of_bigStep (bigStep_setFlag outLt true _) ⟨?_, ?_⟩
              · funext r
                by_cases h1 : r = outLt
                · subst r; simp
                · by_cases h2 : r = outEq
                  · subst r; simp [h1, hE R_FLT]
                  · by_cases h3 : r = R_FLT
                    · subst r; simp [h1, h2]
                    · by_cases h4 : r = R_FEQ
                      · subst r; simp [stA, h1, h2, h3, hB' R_FEQ,
                          hA' R_FEQ, hfeq]
                      · by_cases h5 : r = R_SB
                        · subst r; simp [h1, h2, h3, h4]
                        · by_cases h6 : r = R_SA
                          · subst r; simp [h1, h2, h3, h4, h5]
                          · by_cases h7 : r = R_HB
                            · subst r; simp [stA, h1, h2, h3, h4, h5, h6, hB' R_HB,
                                hA' R_HB, hhb]
                            · by_cases h8 : r = R_HA
                              · subst r; simp [stA, h1, h2, h3, h4, h5, h6, h7, hB' R_HA,
                                  hA' R_HA, hha]
                              · by_cases h9 : r = listB
                                · subst r; simp [h1, h2, h3, h4, h5, h6, h7, h8]
                                · by_cases h10 : r = R_VB
                                  · subst r; simp [h1, h2, h3, h4, h5, h6, h7, h8, h9]
                                  · simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
              · simp [stA, hva, hvb, hha, hhb, hfeq, heq, hlt, heql.symm, hae.symm, hal.symm, hbe.symm, hbl.symm,
                  hA' R_VB,
                  hA' R_HB,
                  hB' R_FEQ,
                  hA' R_FEQ,
                  hB' R_FLT,
                  hA' R_FLT,
                  hE R_FEQ,
                  hE R_FLT,
                  hE R_SB,
                  hE R_HB,
                  hE R_SA,
                  hE R_HA,
                  hE R_VB,
                  hE R_VA,
                  hE R_CLF,
                  hL R_FLT,
                  hL R_FEQ,
                  hL R_SB,
                  hL R_HB,
                  hL R_SA,
                  hL R_HA,
                  hL R_VB,
                  hL R_VA,
                  hL R_CLF] at hs1 hs2 hs3 ⊢; omega
        rcases hbody with ⟨stB, sB, hbB, hstB, hsB⟩
        by_cases hab_eq : a = b
        · simp only [hab_eq, ↓reduceIte] at hstB
          rcases ih bs (b :: psa) (b :: psb) b b stB
            (by rw [hstB]; simp [hA R_CLF,
              hA R_FLT, hA R_SB,
              hA R_SA, hab, hA R_VB])
            (by rw [hstB]; simp [hB R_CLF,
              hB R_FLT, hB R_SB,
              hB R_SA])
            (by rw [hstB]; simp) (by rw [hstB]; simp) (by rw [hstB]; simp)
            (by rw [hstB]; simp [stA, hE R_CLF,
              hE R_FLT, hE R_SB,
              hE R_SA, hbe.symm,
              hE R_VB, hae.symm,
              hE R_VA, heq])
            (by rw [hstB]; simp [stA, hL R_CLF,
              hL R_FLT, hL R_SB,
              hL R_SA, hbl.symm,
              hL R_VB, hal.symm,
              hL R_VA, hlt])
            (fun r hr => by rw [hstB]; simp [stA, hR1 hr R_CLF,
              hR1 hr R_FLT, hR1 hr R_SB,
              hR1 hr R_SA, hRB hr,
              hR1 hr R_VB, hRA hr,
              hR1 hr R_VA, hlt10 r hr])
            (by rw [hstB]; simp [hB' R_VA,
              hA' R_VA])
            (by rw [hstB]; simp [hB' R_VB])
            (by rw [hstB]; simp [stA, hB' R_HA,
              hA' R_HA, hha])
            (by rw [hstB]; simp [stA, hB' R_HB,
              hA' R_HB, hhb])
            (by rw [hstB]; simp [stA, hB' R_FEQ,
              hA' R_FEQ, hfeq])
            (by rw [hstB]; simp) with
            ⟨stC, sC, hbC, kva, kvb, sufA, sufB, preA, preB, hspA, hspB, hka, hkb, hlAC, hlBC,
              hsaC, hsbC, heqC, hltC, hclfC, hhaC, hhbC, hfeqC, hfltC, hvaC, hvbC, hlt10C, hfrC, hsC⟩
          have hcomb := BigStep.loop_cont .whileTrue R_CLF clBody st0 true [] stB stC [] [] sB sC hclf rfl hbB hbC
          refine ⟨stC, 2 + sB + sC, by simpa using hcomb, kva, kvb, sufA, sufB, preA ++ [b], preB ++ [b],
            by rw [hab_eq, List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons_append, hspA],
            by rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons_append, hspB],
            by simp only [listWeight]; omega, by simp only [listWeight]; omega,
            hlAC, hlBC, by simpa [List.append_assoc] using hsaC, by simpa [List.append_assoc] using hsbC,
            by simpa [hab_eq] using heqC, by simpa [listLt, hab_eq] using hltC,
            hclfC, hhaC, hhbC, hfeqC, hfltC, hvaC, hvbC, hlt10C,
            fun r hr hra hrb hre hrl => by
              rw [hfrC r hr hra hrb hre hrl, hstB]
              simp [stA, hra, hrb, hR2 hr R_CLF,
                hR2 hr R_FLT, hR2 hr R_SB,
                hR2 hr R_SA, hR2 hr R_VB,
                hR2 hr R_VA],
            by simp only [listWeight] at hsC ⊢; omega⟩
        · simp only [hab_eq, ↓reduceIte] at hstB
          have hdone := BigStep.loop_empty .whileTrue R_CLF clBody stB (by
            rw [hstB]; simp [stA, hL' R_CLF,
              hE' R_CLF,
              hB' R_CLF,
              hA' R_CLF])
          have hcomb := BigStep.loop_cont .whileTrue R_CLF clBody st0 true [] stB stB [] [] sB 2 hclf rfl hbB hdone
          refine ⟨stB, 2 + sB + 2, by simpa using hcomb, a, b, as, bs, [a], [b], by simp, by simp,
            by simp [listWeight]; omega, by simp [listWeight]; omega,
            by rw [hstB]; simp [hal, hae, hA R_FLT,
              hA R_SB, hA R_SA,
              hab, hA R_VB],
            by rw [hstB]; simp [hbl, hbe, hB R_FLT,
              hB R_SB, hB R_SA],
            by rw [hstB]; simp [hL' R_SA,
              hE' R_SA],
            by rw [hstB]; simp [hL' R_SB,
              hE' R_SB],
            by rw [hstB]; simp [heql, hab_eq],
            by rw [hstB]; simp [listLt, hab_eq],
            by rw [hstB]; simp [stA, hL' R_CLF,
              hE' R_CLF,
              hB' R_CLF,
              hA' R_CLF],
            by rw [hstB]; simp [stA, hL' R_HA,
              hE' R_HA,
              hB' R_HA,
              hA' R_HA, hha],
            by rw [hstB]; simp [stA, hL' R_HB,
              hE' R_HB,
              hB' R_HB,
              hA' R_HB, hhb],
            by rw [hstB]; simp [stA, hL' R_FEQ,
              hE' R_FEQ,
              hB' R_FEQ,
              hA' R_FEQ, hfeq],
            by rw [hstB]; simp [hL' R_FLT,
              hE' R_FLT],
            by rw [hstB]; simp [hL' R_VA,
              hE' R_VA,
              hB' R_VA,
              hA' R_VA],
            by rw [hstB]; simp [hL' R_VB,
              hE' R_VB,
              hB' R_VB],
            fun r hr => by rw [hstB]; simp [stA, hRL hr,
              hRE hr, hR1 hr R_FLT,
              hR1 hr R_SB, hR1 hr R_SA,
              hRB hr, hR1 hr R_VB,
              hRA hr, hR1 hr R_VA,
              hR1 hr R_CLF, hlt10 r hr],
            fun r hr hra hrb hre hrl => by rw [hstB]; simp [stA, hrl, hre, hrb, hra,
              hR2 hr R_FLT, hR2 hr R_SB,
              hR2 hr R_SA, hR2 hr R_VB,
              hR2 hr R_VA, hR2 hr R_CLF],
            by simp only [listWeight]; omega⟩
  unfold cmpList seqs
  refine Exec.step_big (bigStep_setFlag outEq true st) ?_
  refine Exec.step_big (bigStep_setFlag outLt false _) ?_
  refine Exec.step_big (BigStep.push R_CLF true _) ?_
  refine Exec.seq (hloop xs ys [] [] 0 0 _
    (by simp [hA R_CLF, hal, hae, hxs])
    (by simp [hB R_CLF, hbl, hbe, hys])
    (by simp [hL' R_SA,
      hE' R_SA, hcl R_SA D])
    (by simp [hL' R_SB,
      hE' R_SB, hcl R_SB D])
    (by simp [hL' R_CLF,
      hE' R_CLF, hcl R_CLF D])
    (by simp [hE R_CLF, heql])
    (by simp [hL R_CLF])
    (fun r hr => by simp [hR1 hr R_CLF,
      hRL hr, hRE hr,
      hcl r (by omega)])
    (by simp [hL' R_VA,
      hE' R_VA, hcl R_VA D])
    (by simp [hL' R_VB,
      hE' R_VB, hcl R_VB D])
    (by simp [hL' R_HA,
      hE' R_HA, hcl R_HA D])
    (by simp [hL' R_HB,
      hE' R_HB, hcl R_HB D])
    (by simp [hL' R_FEQ,
      hE' R_FEQ, hcl R_FEQ D])
    (by simp [hL' R_FLT,
      hE' R_FLT, hcl R_FLT D])) ?_
  rintro st1 s1 ⟨kva, kvb, sufA, sufB, preA, preB, hspA, hspB, hka, hkb, hlA1, hlB1, hsa1, hsb1,
    heq1, hlt1, hclf1, hha1, hhb1, hfeq1, hflt1, hva1, hvb1, hlt10_1, hfr1, hs1⟩
  have hpreA_w : listWeight preA ≤ listWeight xs := by
    have := congrArg listWeight hspA; simp only [listWeight_append, listWeight_reverse] at this; omega
  have hpreB_w : listWeight preB ≤ listWeight ys := by
    have := congrArg listWeight hspB; simp only [listWeight_append, listWeight_reverse] at this; omega
  refine Exec.seq (exec_revMoveList D (by omega) (fun h => by subst h; dsimp at *; omega) st1 preA sufA
    (by simpa using hsa1) hlA1 (hlt10_1 R_T0 D) (hlt10_1 R_T3 D)
    (hlt10_1 R_T4 D) (hlt10_1 R_T5 D)) ?_
  rintro _ s2 ⟨rfl, hs2⟩
  refine Exec.seq (exec_revMoveList D (by omega) (fun h => by subst h; dsimp at *; omega) _ preB sufB
    (by simp [hA' R_SB, hsb1])
    (by simp [hab.symm, hB R_SA, hlB1])
    (by simp [hA' R_T0, show R_T0 ≠ R_SA by decide, hlt10_1 R_T0 D])
    (by simp [hA' R_T3, hlt10_1 R_T3 D])
    (by simp [hA' R_T4, hlt10_1 R_T4 D])
    (by simp [hA' R_T5, hlt10_1 R_T5 D])) ?_
  rintro _ s3 ⟨rfl, hs3⟩
  refine Exec.step_big (bigStep_clear R_VA _) ?_
  refine Exec.step_big (bigStep_clear R_VB _) ?_
  refine Exec.step_big (bigStep_clear R_FEQ _) ?_
  refine Exec.of_bigStep (bigStep_clear R_FLT _) ⟨?_, ?_⟩
  · funext r
    by_cases h1 : r = outLt
    · subst r; simp [hL R_FLT,
        hL R_FEQ, hL R_VB,
        hL R_VA, hbl.symm,
        hL R_SB, hal.symm,
        hL R_SA, hlt1]
    · by_cases h2 : r = outEq
      · subst r; simp [h1, hE R_FLT,
          hE R_FEQ, hE R_VB,
          hE R_VA, hbe.symm,
          hE R_SB, hae.symm,
          hE R_SA, heq1]
      · by_cases h3 : r = listB
        · subst r; simp [h1, h2, hB R_FLT,
            hB R_FEQ, hB R_VB,
            hB R_VA, hspB, hys]
        · by_cases h4 : r = listA
          · subst r; simp [h1, h2, h3, hA R_FLT,
              hA R_FEQ, hA R_VB,
              hA R_VA, hA R_SB,
              hspA, hxs]
          · by_cases h19 : 19 ≤ r.val
            · simp only [Stacks.set_ne _ _ h1, Stacks.set_ne _ _ h2,
                Stacks.set_ne _ _ (hR2 h19 R_FLT),
                Stacks.set_ne _ _ (hR2 h19 R_FEQ),
                Stacks.set_ne _ _ (hR2 h19 R_VB),
                Stacks.set_ne _ _ (hR2 h19 R_VA),
                Stacks.set_ne _ _ h3,
                Stacks.set_ne _ _ (hR2 h19 R_SB),
                Stacks.set_ne _ _ h4,
                Stacks.set_ne _ _ (hR2 h19 R_SA)]
              rw [hfr1 r h19 h4 h3 h2 h1]
              simp [hR2 h19 R_CLF, h1, h2]
            · -- r.val < 19: every register < 19 is [] in both st' and st!
              have hst_r : st r = [] := hcl r (by omega)
              rw [Stacks.set_ne _ _ h1, Stacks.set_ne _ _ h2, hst_r]
              by_cases hr10 : r.val < 10
              · simp [hR1 hr10 R_FLT,
                  hR1 hr10 R_FEQ, hR1 hr10 R_VB,
                  hR1 hr10 R_VA, h3,
                  hR1 hr10 R_SB, h4,
                  hR1 hr10 R_SA, hlt10_1 r hr10]
              · have hcases : r = R_SA ∨ r = R_SB ∨ r = R_VA ∨ r = R_VB ∨ r = R_HA ∨ r = R_HB ∨
                    r = R_CLF ∨ r = R_FEQ ∨ r = R_FLT := by
                  rcases r with ⟨rv, hrv⟩
                  simp only [Fin.mk.injEq]
                  dsimp at *
                  omega
                rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · simp [hB' R_SA,
                    hA' R_SA]
                · simp [hB' R_SB]
                · simp
                · simp
                · simp [hB' R_HA,
                    hA' R_HA, hha1]
                · simp [hB' R_HB,
                    hA' R_HB, hhb1]
                · simp [hB' R_CLF,
                    hA' R_CLF, hclf1]
                · simp
                · simp
  · simp [heql.symm, hB' R_VA,
      hA' R_VA,
      hB' R_VB,
      hA' R_VB,
      hB' R_FEQ,
      hA' R_FEQ,
      hB' R_FLT,
      hA' R_FLT,
      hva1, hvb1, hfeq1] at hs1 hs2 hs3 ⊢
    omega

end Layer3A


section Layer3B

def unitStep (n d : ℕ) : ℕ := 500 * maxStackLen n d + 400

lemma unitStep_poly : PolyBound unitStep :=
  ((PolyBound.const 500).mul maxStackLen_poly).add (PolyBound.const 400)

def PreservesFrom (hi : ℕ) (st st' : Stacks NK) : Prop :=
  ∀ r : Reg, hi ≤ r.val → st' r = st r

lemma PreservesFrom.refl (hi : ℕ) (st : Stacks NK) : PreservesFrom hi st st :=
  fun _ _ => rfl

lemma PreservesFrom.trans {hi : ℕ} {s1 s2 s3 : Stacks NK}
    (h1 : PreservesFrom hi s1 s2) (h2 : PreservesFrom hi s2 s3) : PreservesFrom hi s1 s3 :=
  fun r hr => (h2 r hr).trans (h1 r hr)

lemma PreservesFrom.mono {h1 h2 : ℕ} {s1 s2 : Stacks NK} (hle : h1 ≤ h2)
    (hp : PreservesFrom h1 s1 s2) : PreservesFrom h2 s1 s2 :=
  fun r hr => hp r (le_trans hle hr)

lemma PreservesFrom.set {hi : ℕ} {st : Stacks NK} {r0 : Reg} (hr0 : r0.val < hi) (v : List Bool) :
    PreservesFrom hi st (st.set r0 v) :=
  fun r hr => Stacks.set_ne st v (fun h => by subst h; omega)

lemma pf {hi : ℕ} {st : Stacks NK} {r0 : Reg} (hr0 : r0.val < hi) (v : List Bool) :
    PreservesFrom hi st (st.set r0 v) := PreservesFrom.set hr0 v

lemma listWeight_finMap_le {n d : ℕ} (l : List (Fin n)) (hl : l.length ≤ n) :
    listWeight (l.map Fin.val) ≤ maxStackLen n d := by
  have hm : ∀ x ∈ l.map Fin.val, x ≤ n := by
    intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; exact Nat.le_of_lt a.isLt
  have h1 := listWeight_le_of_forall hm
  rw [List.length_map] at h1
  have h2 : l.length * (n + 1) ≤ n * (n + 1) := Nat.mul_le_mul_right (n + 1) hl
  have h3 : maxStackLen n d = d * n * n + 4 * d * n + 4 * d + n * (n + 1) + n * n + 7 * n + 8 := by
    unfold maxStackLen; ring
  omega

lemma listWeight_le_of_len_le {n d : ℕ} (l : List ℕ) (hlen : l.length ≤ n)
    (hval : ∀ x ∈ l, x ≤ n) : listWeight l ≤ maxStackLen n d := by
  have h1 := listWeight_le_of_forall hval
  have h2 : l.length * (n + 1) ≤ n * (n + 1) := Nat.mul_le_mul_right (n + 1) hlen
  have h3 : maxStackLen n d = d * n * n + 4 * d * n + 4 * d + n * (n + 1) + n * n + 7 * n + 8 := by
    unfold maxStackLen; ring
  omega

lemma listWeight_take_le (l : List ℕ) (k : ℕ) : listWeight (l.take k) ≤ listWeight l := by
  have h := congrArg listWeight (List.take_append_drop k l)
  rw [listWeight_append] at h; omega

lemma listWeight_drop_le (l : List ℕ) (k : ℕ) : listWeight (l.drop k) ≤ listWeight l := by
  have h := congrArg listWeight (List.take_append_drop k l)
  rw [listWeight_append] at h; omega

lemma Exec.bind {p1 p2 : Prog NK} {st : Stacks NK} {B1 B2 : ℕ} {Q P : Stacks NK → Prop}
    (h1 : Exec p1 st (fun st1 s1 => Q st1 ∧ s1 ≤ B1))
    (h2 : ∀ st1, Q st1 → Exec p2 st1 (fun st2 s2 => P st2 ∧ s2 ≤ B2)) :
    Exec (.seq p1 p2) st (fun st2 s => P st2 ∧ s ≤ B1 + B2) :=
  Exec.seq h1 (fun st1 _ ⟨hq, hs1⟩ => Exec.mono (h2 st1 hq) (fun _ _ ⟨hp, hs2⟩ => ⟨hp, by omega⟩))

lemma Exec.bind_eqB {n d : ℕ} {p1 p2 : Prog NK} {st st1 : Stacks NK} {B1 B2 : ℕ}
    {P : Stacks NK → Prop}
    (h1 : Exec p1 st (fun st' s => st' = st1 ∧ Bounded n d st' ∧ s ≤ B1))
    (h2 : Bounded n d st1 → Exec p2 st1 (fun st2 s2 => P st2 ∧ s2 ≤ B2)) :
    Exec (.seq p1 p2) st (fun st2 s => P st2 ∧ s ≤ B1 + B2) :=
  Exec.seq h1 (fun _ _ ⟨rfl, hb1, hs1⟩ => Exec.mono (h2 hb1) (fun _ _ ⟨hp, hs2⟩ => ⟨hp, by omega⟩))

lemma Exec.weaken {p : Prog NK} {st : Stacks NK} {P Q : Stacks NK → Prop} {B1 B2 : ℕ}
    (h : Exec p st (fun st' s => P st' ∧ s ≤ B1))
    (hPQ : ∀ st', P st' → Q st') (hB : B1 ≤ B2) :
    Exec p st (fun st' s => Q st' ∧ s ≤ B2) :=
  Exec.mono h (fun st' _ ⟨hp, hs⟩ => ⟨hPQ st' hp, le_trans hs hB⟩)

lemma Exec.forLoopB {n d : ℕ} (cnt : Reg) (hcnt20 : 20 ≤ cnt.val) (body : Prog NK)
    (Inv : ℕ → Stacks NK → Prop) (stepB : ℕ)
    (hInv_set : ∀ k st v, Inv k st → Inv k (st.set cnt v))
    (hbody : ∀ k st, Bounded n d st → Inv (k + 1) st → st cnt = unaryNat k →
      Exec body st (fun st' s => Bounded n d st' ∧ Inv k st' ∧ st' cnt = unaryNat k ∧ s ≤ stepB)) :
    ∀ k st, Bounded n d st → Inv k st → st cnt = unaryNat k →
      Exec (.loop .whileFalse cnt body) st
        (fun st' s => (Bounded n d st' ∧ Inv 0 st' ∧ st' cnt = []) ∧ s ≤ k * (stepB + 2) + 2) := by
  intro k
  induction k with
  | zero =>
    intro st hb hinv hcnt
    exact ⟨st, 2, .loop_empty .whileFalse cnt body st hcnt, ⟨hb, hinv, hcnt⟩, by omega⟩
  | succ k ih =>
    intro st hb hinv hcnt
    have hcnt' : st cnt = false :: unaryNat k := by simpa using hcnt
    have hb1 : Bounded n d (st.set cnt (unaryNat k)) := by
      apply hb.set hcnt20
      have hlen := hb.len cnt; rw [hcnt] at hlen; simp at hlen ⊢; omega
    rcases hbody k (st.set cnt (unaryNat k)) hb1 (hInv_set (k + 1) st _ hinv) (by simp) with
      ⟨st1, s1, hb_step, hb1', hinv1, hcnt1, hs1⟩
    rcases ih st1 hb1' hinv1 hcnt1 with ⟨st2, s2, hb2, ⟨hb2', hinv2, hcnt2⟩, hs2⟩
    refine ⟨st2, 2 + s1 + s2, ?_, ⟨hb2', hinv2, hcnt2⟩, ?_⟩
    · simpa using BigStep.loop_cont .whileFalse cnt body st false (unaryNat k) st1 st2 [] [] s1 s2
        hcnt' rfl hb_step hb2
    · rw [add_mul, one_mul]; omega

lemma Runs.forLoopB {n d : ℕ} (cnt : Reg) (hcnt20 : 20 ≤ cnt.val) (body : Prog NK)
    (Inv : ℕ → Stacks NK → Prop) (outOf : ℕ → List Out) (stepB : ℕ)
    (hInv_set : ∀ k st v, Inv k st → Inv k (st.set cnt v))
    (hbody : ∀ k st, Bounded n d st → Inv (k + 1) st → st cnt = unaryNat k →
      Runs body st (fun st' out s => Bounded n d st' ∧ Inv k st' ∧ st' cnt = unaryNat k ∧
        out = outOf k ∧ s ≤ stepB)) :
    ∀ k st, Bounded n d st → Inv k st → st cnt = unaryNat k →
      Runs (.loop .whileFalse cnt body) st
        (fun st' out s => Bounded n d st' ∧ Inv 0 st' ∧ st' cnt = [] ∧
          out = ((List.range k).reverse.flatMap outOf) ∧ s ≤ k * (stepB + 2) + 2) := by
  intro k
  induction k with
  | zero =>
    intro st hb hinv hcnt
    exact ⟨st, [], 2, .loop_empty .whileFalse cnt body st hcnt, hb, hinv, hcnt, rfl, by omega⟩
  | succ k ih =>
    intro st hb hinv hcnt
    have hcnt' : st cnt = false :: unaryNat k := by simpa using hcnt
    have hb1 : Bounded n d (st.set cnt (unaryNat k)) := by
      apply hb.set hcnt20
      have hlen := hb.len cnt; rw [hcnt] at hlen; simp at hlen ⊢; omega
    rcases hbody k (st.set cnt (unaryNat k)) hb1 (hInv_set (k + 1) st _ hinv) (by simp) with
      ⟨st1, o1, s1, hb_step, hb1', hinv1, hcnt1, ho1, hs1⟩
    rcases ih st1 hb1' hinv1 hcnt1 with ⟨st2, o2, s2, hb2, hb2', hinv2, hcnt2, ho2, hs2⟩
    refine ⟨st2, o1 ++ o2, 2 + s1 + s2,
      .loop_cont .whileFalse cnt body st false (unaryNat k) st1 st2 o1 o2 s1 s2 hcnt' rfl hb_step hb2,
      hb2', hinv2, hcnt2, ?_, ?_⟩
    · rw [ho1, ho2, List.range_succ, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.flatMap_cons]
    · rw [add_mul, one_mul]; omega

lemma exec_ifZero {n d : ℕ} {k : Reg} (hk20 : 20 ≤ k.val) {pZero : Prog NK}
    {st : Stacks NK} (hb : Bounded n d st) {x : ℕ} (hx : x ≤ 1) (hk : st k = unaryNat x)
    {P : Stacks NK → Prop} {B : ℕ}
    (hbr : Bounded n d (st.set k []) →
      Exec (if x = 0 then pZero else .skip) (st.set k []) (fun st' s => P st' ∧ s ≤ B)) :
    Exec (.pop k pZero .skip .skip) st (fun st' s => P st' ∧ s ≤ B + 2) := by
  have hb0 : Bounded n d (st.set k []) := hb.set hk20 (by simp)
  cases x with
  | zero =>
    have hset : st.set k [] = st := by
      funext r; by_cases h : r = k
      · subst h; simp [hk]
      · simp [h]
    rcases hbr hb0 with ⟨st', s, hbig, hp, hs⟩
    rw [hset] at hbig
    exact ⟨st', 2 + s, .pop_empty k pZero .skip .skip st st' [] s hk hbig, hp, by omega⟩
  | succ x =>
    have hx0 : x = 0 := by omega
    subst hx0
    rcases hbr hb0 with ⟨st', s, hbig, hp, hs⟩
    have hbig' : BigStep .skip (st.set k []) st' [] s := by simpa using hbig
    exact ⟨st', 2 + s, .pop_false k pZero .skip .skip st [] st' [] s (by simpa using hk) hbig', hp, by omega⟩

lemma b_clear {n d : ℕ} (r : Reg) (hr : 20 ≤ r.val) {st : Stacks NK} (hb : Bounded n d st) :
    Exec (clear r) st (fun st' s => st' = st.set r [] ∧ Bounded n d st' ∧ s ≤ unitStep n d) := by
  refine Exec.of_bigStep (bigStep_clear r st) ⟨rfl, hb.set hr (by simp), ?_⟩
  have := hb.len r; unfold unitStep; omega

lemma b_setFlag {n d : ℕ} (r : Reg) (hr : 20 ≤ r.val) (b : Bool) {st : Stacks NK} (hb : Bounded n d st) :
    Exec (setFlag r b) st (fun st' s => st' = st.set r (flagBool b) ∧ Bounded n d st' ∧ s ≤ unitStep n d) := by
  refine Exec.of_bigStep (bigStep_setFlag r b st) ⟨rfl, hb.set hr ?_, ?_⟩
  · have h1 := flagBool_length_le b; have h2 := nat_le_maxStackLen n d 1 (by omega); omega
  · have := hb.len r; unfold unitStep; split_ifs <;> omega

lemma b_push_true {n d : ℕ} (r : Reg) (hr : 20 ≤ r.val) {st : Stacks NK} (hb : Bounded n d st)
    (hemp : st r = []) :
    Exec (.push r true) st (fun st' s => st' = st.set r [true] ∧ Bounded n d st' ∧ s ≤ unitStep n d) := by
  refine Exec.of_bigStep (BigStep.push r true st) ⟨by simp [hemp], hb.set hr ?_, ?_⟩
  · have h2 := nat_le_maxStackLen n d 1 (by omega); simp [hemp]; omega
  · unfold unitStep; omega

lemma b_incNat {n d : ℕ} (r : Reg) (hr : 20 ≤ r.val) {st : Stacks NK} (hb : Bounded n d st)
    {x : ℕ} (hx : st r = unaryNat x) (hle : x + 1 ≤ maxStackLen n d) :
    Exec (incNat r) st (fun st' s => st' = st.set r (unaryNat (x + 1)) ∧ Bounded n d st' ∧ s ≤ unitStep n d) := by
  refine Exec.of_bigStep (bigStep_incNat r st x hx) ⟨rfl, hb.set hr (by simpa using hle), ?_⟩
  unfold unitStep; omega

lemma b_copyNat {n d : ℕ} {src dst : Reg} (hs : 20 ≤ src.val) (hd : 20 ≤ dst.val) (hne : src ≠ dst)
    {st : Stacks NK} (hb : Bounded n d st) {x : ℕ} (hx : st src = unaryNat x) :
    Exec (copyNat src dst) st (fun st' s => st' = st.set dst (unaryNat x) ∧ Bounded n d st' ∧ s ≤ unitStep n d) := by
  have hs0 : src ≠ R_T0 := reg_ne_of_le_lt hs D
  have hd0 : dst ≠ R_T0 := reg_ne_of_le_lt hd D
  have hxl : x ≤ maxStackLen n d := by have := hb.len src; rw [hx] at this; simpa using this
  have hdl := hb.len dst
  refine Exec.of_bigStep (bigStep_copyNat hne hs0 hd0 st x hx (hb.1 R_T0 D))
    ⟨rfl, hb.set hd (by simpa using hxl), ?_⟩
  unfold unitStep; omega

lemma b_addNat {n d : ℕ} {src dst : Reg} (hs : 20 ≤ src.val) (hd : 20 ≤ dst.val) (hne : src ≠ dst)
    {st : Stacks NK} (hb : Bounded n d st) {a b : ℕ} (ha : st src = unaryNat a) (hbv : st dst = unaryNat b)
    (hle : a + b ≤ maxStackLen n d) :
    Exec (addNat src dst) st (fun st' s => st' = st.set dst (unaryNat (a + b)) ∧ Bounded n d st' ∧ s ≤ unitStep n d) := by
  have hs0 : src ≠ R_T0 := reg_ne_of_le_lt hs D
  have hd0 : dst ≠ R_T0 := reg_ne_of_le_lt hd D
  have hal : a ≤ maxStackLen n d := by have := hb.len src; rw [ha] at this; simpa using this
  refine Exec.of_bigStep (bigStep_addNat hne hs0 hd0 st a b ha hbv (hb.1 R_T0 D))
    ⟨rfl, hb.set hd (by simpa using hle), ?_⟩
  unfold unitStep; omega

lemma b_mulNat {n d : ℕ} {a b dst : Reg} (ha20 : 20 ≤ a.val) (hb20 : 20 ≤ b.val) (hd20 : 20 ≤ dst.val)
    (hbd : b ≠ dst) {st : Stacks NK} (hb : Bounded n d st) {x y : ℕ}
    (hx : st a = unaryNat x) (hy : st b = unaryNat y) (hxle : x ≤ d) (hyle : y ≤ n) :
    Exec (mulNat a b dst) st (fun st' s => st' = st.set dst (unaryNat (x * y)) ∧ Bounded n d st' ∧ s ≤ unitStep n d) := by
  have hxy : x * y ≤ maxStackLen n d := by
    have h0 : x * y ≤ x * n := Nat.mul_le_mul_left x hyle
    have h1 := mul_add_le_maxStackLen n d x 0 hxle (Nat.zero_le n); omega
  have hdl := hb.len dst
  have hxl : x ≤ maxStackLen n d := nat_le_maxStackLen n d x (by omega)
  refine Exec.mono (exec_mulNat ha20 hb20 hd20 hbd st x y hx hy hb.1) ?_
  rintro _ s ⟨rfl, hs⟩
  refine ⟨rfl, hb.set hd20 (by simpa using hxy), ?_⟩
  have hprod : x * (7 * y + 6) = 7 * (x * y) + 6 * x := by ring
  rw [hprod] at hs
  unfold unitStep; omega

lemma b_cmpNat {n d : ℕ} {a b outEq outLt : Reg}
    (ha20 : 20 ≤ a.val) (hb20 : 20 ≤ b.val) (he20 : 20 ≤ outEq.val) (hl20 : 20 ≤ outLt.val)
    (heql : outEq ≠ outLt) {st : Stacks NK} (hb : Bounded n d st) {x y : ℕ}
    (hx : st a = unaryNat x) (hy : st b = unaryNat y) :
    Exec (cmpNat a b outEq outLt) st (fun st' s =>
      st' = (st.set outEq (flagBool (decide (x = y)))).set outLt (flagBool (decide (x < y))) ∧
      Bounded n d st' ∧ s ≤ unitStep n d) := by
  have hxl : x ≤ maxStackLen n d := by have := hb.len a; rw [hx] at this; simpa using this
  have hyl : y ≤ maxStackLen n d := by have := hb.len b; rw [hy] at this; simpa using this
  have hel := hb.len outEq; have hll := hb.len outLt
  have h1 := nat_le_maxStackLen n d 1 (by omega)
  refine Exec.mono (exec_cmpNat (by omega) (by omega) (by omega) (by omega) heql st x y hx hy
    (hb.1 R_T0 D) (hb.1 R_T1 D) (hb.1 R_T2 D) (hb.1 R_T5 D)) ?_
  rintro _ s ⟨rfl, hs⟩
  refine ⟨rfl, (hb.set he20 (le_trans (flagBool_length_le _) h1)).set hl20 (le_trans (flagBool_length_le _) h1), ?_⟩
  unfold unitStep; omega

lemma b_pushHeadNat {n d : ℕ} {src listSt : Reg} (hs : 20 ≤ src.val) (hl : 20 ≤ listSt.val) (hne : src ≠ listSt)
    {st : Stacks NK} (hb : Bounded n d st) {x : ℕ} {xs : List ℕ}
    (hx : st src = unaryNat x) (hxs : st listSt = encList xs) (hle : listWeight (x :: xs) ≤ maxStackLen n d) :
    Exec (pushHeadNat src listSt) st (fun st' s =>
      st' = st.set listSt (encList (x :: xs)) ∧ Bounded n d st' ∧ s ≤ unitStep n d) := by
  have hs0 : src ≠ R_T0 := reg_ne_of_le_lt hs D
  have hl0 : listSt ≠ R_T0 := reg_ne_of_le_lt hl D
  have hxl : x ≤ maxStackLen n d := by have := hb.len src; rw [hx] at this; simpa using this
  refine Exec.of_bigStep (bigStep_pushHeadNat hne hs0 hl0 st x xs hx hxs (hb.1 R_T0 D))
    ⟨rfl, hb.set hl (by rw [encList_length]; exact hle), ?_⟩
  unfold unitStep; omega

lemma b_popHeadNat_nil {n d : ℕ} {listSt dst hasF : Reg}
    (_hl : 20 ≤ listSt.val) (hd : 20 ≤ dst.val) (hf : 20 ≤ hasF.val)
    (hld : listSt ≠ dst) (hlf : listSt ≠ hasF) (hdf : dst ≠ hasF)
    {st : Stacks NK} (hb : Bounded n d st) (hxs : st listSt = []) :
    Exec (popHeadNat listSt dst hasF) st (fun st' s =>
      st' = (st.set dst []).set hasF (flagBool false) ∧ Bounded n d st' ∧ s ≤ unitStep n d) := by
  have hdl := hb.len dst; have hfl := hb.len hasF
  refine Exec.mono (exec_popHeadNat_nil hld hlf hdf st hxs) ?_
  rintro _ s ⟨rfl, hs⟩
  refine ⟨rfl, (hb.set hd (by simp)).set hf (by simp), ?_⟩
  unfold unitStep; omega

lemma b_popHeadNat_cons {n d : ℕ} {listSt dst hasF : Reg}
    (hl : 20 ≤ listSt.val) (hd : 20 ≤ dst.val) (hf : 20 ≤ hasF.val)
    (hld : listSt ≠ dst) (hlf : listSt ≠ hasF) (hdf : dst ≠ hasF)
    {st : Stacks NK} (hb : Bounded n d st) {x : ℕ} {xs : List ℕ}
    (hxs : st listSt = encList (x :: xs)) :
    Exec (popHeadNat listSt dst hasF) st (fun st' s =>
      st' = ((st.set dst (unaryNat x)).set listSt (encList xs)).set hasF (flagBool true) ∧
      Bounded n d st' ∧ s ≤ unitStep n d) := by
  have hdl := hb.len dst; have hfl := hb.len hasF
  have hw : listWeight (x :: xs) ≤ maxStackLen n d := by
    have := hb.len listSt; rw [hxs, encList_length] at this; exact this
  have h1 := nat_le_maxStackLen n d 1 (by omega)
  simp only [listWeight] at hw
  refine Exec.mono (exec_popHeadNat_cons hld hlf hdf st x xs hxs) ?_
  rintro _ s ⟨rfl, hs⟩
  refine ⟨rfl, ((hb.set hd (by simp; omega)).set hl (by rw [encList_length]; omega)).set hf (by simp; omega), ?_⟩
  unfold unitStep; omega

lemma b_revMoveList {n d : ℕ} {src dst : Reg} (hs : 20 ≤ src.val) (hd : 20 ≤ dst.val) (hne : src ≠ dst)
    {st : Stacks NK} (hb : Bounded n d st) {xs ys : List ℕ}
    (hxs : st src = encList xs) (hys : st dst = encList ys)
    (hle : listWeight (xs.reverse ++ ys) ≤ maxStackLen n d) :
    Exec (revMoveList src dst) st (fun st' s =>
      st' = (st.set src []).set dst (encList (xs.reverse ++ ys)) ∧ Bounded n d st' ∧ s ≤ unitStep n d) := by
  have hwx : listWeight xs ≤ maxStackLen n d := by
    have := hb.len src; rw [hxs, encList_length] at this; exact this
  refine Exec.mono (exec_revMoveList (by omega) (by omega) hne st xs ys hxs hys
    (hb.1 R_T0 D) (hb.1 R_T3 D) (hb.1 R_T4 D) (hb.1 R_T5 D)) ?_
  rintro _ s ⟨rfl, hstep⟩
  refine ⟨rfl, (hb.set hs (by simp)).set hd (by rw [encList_length]; exact hle), ?_⟩
  unfold unitStep; omega

lemma b_copyList {n d : ℕ} {src dst : Reg} (hs : 20 ≤ src.val) (hd : 20 ≤ dst.val) (hne : src ≠ dst)
    {st : Stacks NK} (hb : Bounded n d st) {xs : List ℕ} (hxs : st src = encList xs) :
    Exec (copyList src dst) st (fun st' s =>
      st' = st.set dst (encList xs) ∧ Bounded n d st' ∧ s ≤ unitStep n d) := by
  have hwx : listWeight xs ≤ maxStackLen n d := by
    have := hb.len src; rw [hxs, encList_length] at this; exact this
  have hdl := hb.len dst
  refine Exec.mono (exec_copyList hs hd hne st xs hxs hb.1) ?_
  rintro _ s ⟨rfl, hs⟩
  refine ⟨rfl, hb.set hd (by rw [encList_length]; exact hwx), ?_⟩
  unfold unitStep; omega

lemma b_appendTailNat {n d : ℕ} {src listSt : Reg} (hs : 20 ≤ src.val) (hl : 20 ≤ listSt.val) (hne : src ≠ listSt)
    {st : Stacks NK} (hb : Bounded n d st) {x : ℕ} {xs : List ℕ}
    (hx : st src = unaryNat x) (hxs : st listSt = encList xs) (hle : listWeight (xs ++ [x]) ≤ maxStackLen n d) :
    Exec (appendTailNat src listSt) st (fun st' s =>
      st' = st.set listSt (encList (xs ++ [x])) ∧ Bounded n d st' ∧ s ≤ unitStep n d) := by
  have hwx : listWeight xs ≤ maxStackLen n d := by
    have := hb.len listSt; rw [hxs, encList_length] at this; exact this
  have hxl : x ≤ maxStackLen n d := by have := hb.len src; rw [hx] at this; simpa using this
  refine Exec.mono (exec_appendTailNat hs hl hne st x xs hx hxs hb.1) ?_
  rintro _ s ⟨rfl, hs⟩
  refine ⟨rfl, hb.set hl (by rw [encList_length]; exact hle), ?_⟩
  unfold unitStep; omega

lemma b_makeZeroList {n d : ℕ} {len dst : Reg} (hl : 20 ≤ len.val) (hd : 20 ≤ dst.val)
    {st : Stacks NK} (hb : Bounded n d st) {k : ℕ} (hk : st len = unaryNat k) :
    Exec (makeZeroList len dst) st (fun st' s =>
      st' = st.set dst (encList (List.replicate k 0)) ∧ Bounded n d st' ∧ s ≤ unitStep n d) := by
  have hkl : k ≤ maxStackLen n d := by have := hb.len len; rw [hk] at this; simpa using this
  have hdl := hb.len dst
  refine Exec.mono (exec_makeZeroList hl hd st k hk hb.1) ?_
  rintro _ s ⟨rfl, hs⟩
  refine ⟨rfl, hb.set hd (by rw [encList_length, listWeight_replicate_zero]; exact hkl), ?_⟩
  unfold unitStep; omega

lemma b_makeIdTuple {n d : ℕ} {nSt dSt dst : Reg}
    (hn20 : 20 ≤ nSt.val) (hd20 : 20 ≤ dSt.val) (ho20 : 20 ≤ dst.val)
    (hno : nSt ≠ dst) (hdo : dSt ≠ dst)
    {st : Stacks NK} (hb : Bounded n d st) (hn : st nSt = unaryNat n) (hd : st dSt = unaryNat d) :
    Exec (makeIdTuple nSt dSt dst) st (fun st' s =>
      st' = st.set dst (encList (flatOfTuple (rootTuple n d))) ∧ Bounded n d st' ∧ s ≤ unitStep n d) := by
  have hdl := hb.len dst
  refine Exec.mono (exec_makeIdTuple hn20 hd20 ho20 hno hdo st n d hn hd hb.1) ?_
  rintro _ s ⟨rfl, hs⟩
  refine ⟨rfl, hb.set ho20 (by rw [encList_length]; exact flatOfTuple_weight_le _), ?_⟩
  have hmax : maxStackLen n d = (d * n) * n + 4 * (d * n) + 4 * d + 2 * n * n + 8 * n + 8 := by
    unfold maxStackLen; ring
  have hterm : d * (7 * n + n * (7 * n + 7) + 12) = 7 * ((d * n) * n) + 14 * (d * n) + 12 * d := by ring
  rw [hterm] at hs
  unfold unitStep; omega

lemma b_listGet {n d : ℕ} {listSt idx outVal : Reg}
    (hl : 20 ≤ listSt.val) (hi : 20 ≤ idx.val) (ho : 20 ≤ outVal.val)
    (hlo : listSt ≠ outVal) (hio : idx ≠ outVal) (hli : listSt ≠ idx)
    {st : Stacks NK} (hb : Bounded n d st) {xs : List ℕ} {i : ℕ} (hilt : i < xs.length)
    (hxs : st listSt = encList xs) (hidx : st idx = unaryNat i) :
    Exec (listGet listSt idx outVal) st (fun st' s =>
      st' = st.set outVal (unaryNat xs[i]) ∧ Bounded n d st' ∧ s ≤ unitStep n d) := by
  have hwx : listWeight xs ≤ maxStackLen n d := by
    have := hb.len listSt; rw [hxs, encList_length] at this; exact this
  have hil : i ≤ maxStackLen n d := by have := hb.len idx; rw [hidx] at this; simpa using this
  have hol := hb.len outVal
  have hxil : xs[i] ≤ maxStackLen n d := by
    have hsplit : xs.take i ++ (xs[i] :: xs.drop (i + 1)) = xs := by
      rw [← List.drop_eq_getElem_cons hilt, List.take_append_drop]
    have := congrArg listWeight hsplit; simp only [listWeight_append, listWeight] at this; omega
  refine Exec.mono (exec_listGet (by omega) (by omega) (by omega) hlo hio hli st xs i hilt hxs hidx
    (hb.1 R_T0 D) (hb.1 R_T3 D) (hb.1 R_T4 D)
    (hb.1 R_T5 D) (hb.1 R_T6 D) (hb.1 R_T7 D)) ?_
  rintro _ s ⟨rfl, hs⟩
  refine ⟨rfl, hb.set ho (by simpa using hxil), ?_⟩
  unfold unitStep; omega

lemma b_listSet {n d : ℕ} {listSt idx newVal : Reg}
    (hl : 20 ≤ listSt.val) (hi : 20 ≤ idx.val) (hv : 20 ≤ newVal.val)
    (hlv : listSt ≠ newVal) (hli : listSt ≠ idx)
    {st : Stacks NK} (hb : Bounded n d st) {xs : List ℕ} {i v : ℕ} (hilt : i < xs.length)
    (hxs : st listSt = encList xs) (hidx : st idx = unaryNat i) (hv_eq : st newVal = unaryNat v)
    (hle : listWeight (xs.set i v) ≤ maxStackLen n d) :
    Exec (listSet listSt idx newVal) st (fun st' s =>
      st' = st.set listSt (encList (xs.set i v)) ∧ Bounded n d st' ∧ s ≤ unitStep n d) := by
  have hwx : listWeight xs ≤ maxStackLen n d := by
    have := hb.len listSt; rw [hxs, encList_length] at this; exact this
  have hil : i ≤ maxStackLen n d := by have := hb.len idx; rw [hidx] at this; simpa using this
  have hvl : v ≤ maxStackLen n d := by have := hb.len newVal; rw [hv_eq] at this; simpa using this
  refine Exec.mono (exec_listSet (by omega) (by omega) (by omega) hlv hli st xs i v hilt hxs hidx hv_eq
    (hb.1 R_T0 D) (hb.1 R_T3 D) (hb.1 R_T4 D)
    (hb.1 R_T5 D) (hb.1 R_T6 D) (hb.1 R_T7 D)) ?_
  rintro _ s ⟨rfl, hs⟩
  refine ⟨rfl, hb.set hl (by rw [encList_length]; exact hle), ?_⟩
  unfold unitStep; omega

lemma b_listSwap {n d : ℕ} {listSt idx1 idx2 : Reg}
    (hl : 20 ≤ listSt.val) (h1 : 20 ≤ idx1.val) (h2 : 20 ≤ idx2.val)
    (hl1 : listSt ≠ idx1) (hl2 : listSt ≠ idx2)
    {st : Stacks NK} (hb : Bounded n d st) {xs : List ℕ} {i1 i2 : ℕ}
    (hi1 : i1 < xs.length) (hi2 : i2 < xs.length)
    (hxs : st listSt = encList xs) (hidx1 : st idx1 = unaryNat i1) (hidx2 : st idx2 = unaryNat i2)
    (hle : listWeight ((xs.set i1 xs[i2]).set i2 xs[i1]) ≤ maxStackLen n d) :
    Exec (listSwap listSt idx1 idx2) st (fun st' s =>
      st' = st.set listSt (encList ((xs.set i1 xs[i2]).set i2 xs[i1])) ∧ Bounded n d st' ∧ s ≤ unitStep n d) := by
  have hwx : listWeight xs ≤ maxStackLen n d := by
    have := hb.len listSt; rw [hxs, encList_length] at this; exact this
  have h1l : i1 ≤ maxStackLen n d := by have := hb.len idx1; rw [hidx1] at this; simpa using this
  have h2l : i2 ≤ maxStackLen n d := by have := hb.len idx2; rw [hidx2] at this; simpa using this
  refine Exec.mono (exec_listSwap hl h1 h2 hl1 hl2 st xs i1 i2 hi1 hi2 hxs hidx1 hidx2 hb.1) ?_
  rintro _ s ⟨rfl, hs⟩
  refine ⟨rfl, hb.set hl (by rw [encList_length]; exact hle), ?_⟩
  unfold unitStep; omega

lemma b_cmpList {n d : ℕ} {listA listB outEq outLt : Reg}
    (ha20 : 20 ≤ listA.val) (hb20 : 20 ≤ listB.val) (he20 : 20 ≤ outEq.val) (hl20 : 20 ≤ outLt.val)
    (hab : listA ≠ listB) (heql : outEq ≠ outLt)
    (hae : listA ≠ outEq) (hal : listA ≠ outLt) (hbe : listB ≠ outEq) (hbl : listB ≠ outLt)
    {st : Stacks NK} (hb : Bounded n d st) {xs ys : List ℕ}
    (hxs : st listA = encList xs) (hys : st listB = encList ys) :
    Exec (cmpList listA listB outEq outLt) st (fun st' s =>
      st' = (st.set outEq (flagBool (decide (xs = ys)))).set outLt (flagBool (listLt xs ys)) ∧
      Bounded n d st' ∧ s ≤ unitStep n d) := by
  have hwx : listWeight xs ≤ maxStackLen n d := by
    have := hb.len listA; rw [hxs, encList_length] at this; exact this
  have hwy : listWeight ys ≤ maxStackLen n d := by
    have := hb.len listB; rw [hys, encList_length] at this; exact this
  have hel := hb.len outEq; have hll := hb.len outLt
  have h1 := nat_le_maxStackLen n d 1 (by omega)
  refine Exec.mono (exec_cmpList ha20 hb20 he20 hl20 hab heql hae hal hbe hbl st xs ys hxs hys hb.1) ?_
  rintro _ s ⟨rfl, hs⟩
  refine ⟨rfl, (hb.set he20 (le_trans (flagBool_length_le _) h1)).set hl20 (le_trans (flagBool_length_le _) h1), ?_⟩
  unfold unitStep; omega

lemma Exec.startK {p : Prog NK} {st : Stacks NK} {P : Stacks NK → Prop} {B : ℕ}
    (h : Exec p st (fun st' s => P st' ∧ 0 + s ≤ B)) :
    Exec p st (fun st' s => P st' ∧ s ≤ B) :=
  Exec.mono h (fun _ _ ⟨hp, hs⟩ => ⟨hp, by omega⟩)

lemma Exec.bindB {n d : ℕ} {p1 p2 : Prog NK} {st st1 : Stacks NK} {B1 K B : ℕ}
    {P : Stacks NK → Prop}
    (h1 : Exec p1 st (fun st' s => st' = st1 ∧ Bounded n d st' ∧ s ≤ B1))
    (h2 : Bounded n d st1 → Exec p2 st1 (fun st2 s2 => P st2 ∧ (K + B1) + s2 ≤ B)) :
    Exec (.seq p1 p2) st (fun st2 s => P st2 ∧ K + s ≤ B) :=
  Exec.seq h1 (fun _ _ ⟨rfl, hb1, hs1⟩ => Exec.mono (h2 hb1) (fun _ _ ⟨hp, hs2⟩ => ⟨hp, by omega⟩))

lemma Exec.bindG {p1 p2 : Prog NK} {st : Stacks NK} {B1 K B : ℕ}
    {Q P : Stacks NK → Prop}
    (h1 : Exec p1 st (fun st1 s1 => Q st1 ∧ s1 ≤ B1))
    (h2 : ∀ st1, Q st1 → Exec p2 st1 (fun st2 s2 => P st2 ∧ (K + B1) + s2 ≤ B)) :
    Exec (.seq p1 p2) st (fun st2 s => P st2 ∧ K + s ≤ B) :=
  Exec.seq h1 (fun st1 _ ⟨hq, hs1⟩ => Exec.mono (h2 st1 hq) (fun _ _ ⟨hp, hs2⟩ => ⟨hp, by omega⟩))

lemma Exec.lastB {n d : ℕ} {p : Prog NK} {st st1 : Stacks NK} {B1 K B : ℕ} {P : Stacks NK → Prop}
    (h : Exec p st (fun st' s => st' = st1 ∧ Bounded n d st' ∧ s ≤ B1))
    (hP : Bounded n d st1 → P st1) (hB : K + B1 ≤ B) :
    Exec p st (fun st' s => P st' ∧ K + s ≤ B) :=
  Exec.mono h (fun _ _ ⟨rfl, hb1, hs⟩ => ⟨hP hb1, by omega⟩)

lemma Exec.lastG {p : Prog NK} {st : Stacks NK} {B1 K B : ℕ} {Q P : Stacks NK → Prop}
    (h : Exec p st (fun st' s => Q st' ∧ s ≤ B1))
    (hPQ : ∀ st', Q st' → P st') (hB : K + B1 ≤ B) :
    Exec p st (fun st' s => P st' ∧ K + s ≤ B) :=
  Exec.mono h (fun st' _ ⟨hq, hs⟩ => ⟨hPQ st' hq, by omega⟩)

lemma Exec.skipK {st : Stacks NK} {P : Stacks NK → Prop} {K B : ℕ}
    (hp : P st) (hB : K ≤ B) :
    Exec .skip st (fun st' s => P st' ∧ K + s ≤ B) :=
  ⟨st, 0, .skip st, hp, by omega⟩

lemma Exec.ifFlagK {n d : ℕ} {k : Reg} (hk20 : 20 ≤ k.val) {pThen pElse : Prog NK}
    {st : Stacks NK} (hb : Bounded n d st) {b : Bool} (hk : st k = flagBool b)
    {P : Stacks NK → Prop} {K B : ℕ}
    (hbr : Bounded n d (st.set k []) →
      Exec (if b then pThen else pElse) (st.set k []) (fun st' s => P st' ∧ (K + 2) + s ≤ B)) :
    Exec (ifFlag k pThen pElse) st (fun st' s => P st' ∧ K + s ≤ B) := by
  have hb0 : Bounded n d (st.set k []) := hb.set hk20 (by simp)
  exact exec_ifFlag hk (Exec.mono (hbr hb0) (fun _ _ ⟨hp, hs⟩ => ⟨hp, by omega⟩))

lemma Runs.startK {p : Prog NK} {st : Stacks NK} {P : Stacks NK → List Out → Prop} {B : ℕ}
    (h : Runs p st (fun st' out s => P st' out ∧ 0 + s ≤ B)) :
    Runs p st (fun st' out s => P st' out ∧ s ≤ B) :=
  Runs.mono h (fun _ _ _ ⟨hp, hs⟩ => ⟨hp, by omega⟩)

lemma Runs.bindB {n d : ℕ} {p1 p2 : Prog NK} {st st1 : Stacks NK} {B1 K B : ℕ}
    {P : Stacks NK → List Out → Prop}
    (h1 : Exec p1 st (fun st' s => st' = st1 ∧ Bounded n d st' ∧ s ≤ B1))
    (h2 : Bounded n d st1 → Runs p2 st1 (fun st2 out s2 => P st2 out ∧ (K + B1) + s2 ≤ B)) :
    Runs (.seq p1 p2) st (fun st2 out s => P st2 out ∧ K + s ≤ B) := by
  refine Runs.seq (Runs.of_exec h1) ?_
  rintro _ _ _ ⟨rfl, rfl, hb1, hs1⟩
  exact Runs.mono (h2 hb1) (fun _ _ _ ⟨hp, hs2⟩ => ⟨by simpa using hp, by omega⟩)

lemma Runs.bindG {p1 p2 : Prog NK} {st : Stacks NK} {B1 K B : ℕ}
    {Q : Stacks NK → Prop} {P : Stacks NK → List Out → Prop}
    (h1 : Exec p1 st (fun st1 s1 => Q st1 ∧ s1 ≤ B1))
    (h2 : ∀ st1, Q st1 → Runs p2 st1 (fun st2 out s2 => P st2 out ∧ (K + B1) + s2 ≤ B)) :
    Runs (.seq p1 p2) st (fun st2 out s => P st2 out ∧ K + s ≤ B) := by
  refine Runs.seq (Runs.of_exec h1) ?_
  rintro st1 _ _ ⟨rfl, hq, hs1⟩
  exact Runs.mono (h2 st1 hq) (fun _ _ _ ⟨hp, hs2⟩ => ⟨by simpa using hp, by omega⟩)

lemma Runs.bindR {p1 p2 : Prog NK} {st : Stacks NK} {B1 K B : ℕ}
    {Q P : Stacks NK → List Out → Prop}
    (h1 : Runs p1 st (fun st1 o1 s1 => Q st1 o1 ∧ s1 ≤ B1))
    (h2 : ∀ st1 o1, Q st1 o1 → Runs p2 st1 (fun st2 o2 s2 => P st2 (o1 ++ o2) ∧ (K + B1) + s2 ≤ B)) :
    Runs (.seq p1 p2) st (fun st2 out s => P st2 out ∧ K + s ≤ B) :=
  Runs.seq h1 (fun st1 o1 _ ⟨hq, hs1⟩ =>
    Runs.mono (h2 st1 o1 hq) (fun _ _ _ ⟨hp, hs2⟩ => ⟨hp, by omega⟩))

lemma Runs.ifFlagK {n d : ℕ} {k : Reg} (hk20 : 20 ≤ k.val) {pThen pElse : Prog NK}
    {st : Stacks NK} (hb : Bounded n d st) {b : Bool} (hk : st k = flagBool b)
    {P : Stacks NK → List Out → Prop} {K B : ℕ}
    (hbr : Bounded n d (st.set k []) →
      Runs (if b then pThen else pElse) (st.set k []) (fun st' out s => P st' out ∧ (K + 2) + s ≤ B)) :
    Runs (ifFlag k pThen pElse) st (fun st' out s => P st' out ∧ K + s ≤ B) := by
  have hb0 : Bounded n d (st.set k []) := hb.set hk20 (by simp)
  exact runs_ifFlag hk (Runs.mono (hbr hb0) (fun _ _ _ ⟨hp, hs⟩ => ⟨hp, by omega⟩))

lemma Runs.lastR {p : Prog NK} {st : Stacks NK} {B1 K B : ℕ} {Q P : Stacks NK → List Out → Prop}
    (h : Runs p st (fun st' out s => Q st' out ∧ s ≤ B1))
    (hPQ : ∀ st' out, Q st' out → P st' out) (hB : K + B1 ≤ B) :
    Runs p st (fun st' out s => P st' out ∧ K + s ≤ B) :=
  Runs.mono h (fun st' out _ ⟨hq, hs⟩ => ⟨hPQ st' out hq, by omega⟩)

lemma Runs.lastG {p : Prog NK} {st : Stacks NK} {B1 K B : ℕ}
    {Q : Stacks NK → Prop} {P : Stacks NK → List Out → Prop}
    (h : Exec p st (fun st' s => Q st' ∧ s ≤ B1))
    (hPQ : ∀ st', Q st' → P st' []) (hB : K + B1 ≤ B) :
    Runs p st (fun st' out s => P st' out ∧ K + s ≤ B) := by
  refine Runs.mono (Runs.of_exec h) ?_
  rintro st' _ _ ⟨rfl, hq, hs⟩
  exact ⟨hPQ st' hq, by omega⟩

lemma Runs.lastB {n d : ℕ} {p : Prog NK} {st st1 : Stacks NK} {B1 K B : ℕ}
    {P : Stacks NK → List Out → Prop}
    (h : Exec p st (fun st' s => st' = st1 ∧ Bounded n d st' ∧ s ≤ B1))
    (hP : Bounded n d st1 → P st1 []) (hB : K + B1 ≤ B) :
    Runs p st (fun st' out s => P st' out ∧ K + s ≤ B) := by
  refine Runs.mono (Runs.of_exec h) ?_
  rintro _ _ _ ⟨rfl, rfl, hb1, hs⟩
  exact ⟨hP hb1, by omega⟩

lemma Runs.emitK {o : Out} {st : Stacks NK} {P : Stacks NK → List Out → Prop} {K B : ℕ}
    (hp : P st [o]) (hB : K + 1 ≤ B) :
    Runs (.emit o) st (fun st' out s => P st' out ∧ K + s ≤ B) :=
  ⟨st, [o], 1, .emit o st, hp, by omega⟩

lemma Runs.skipK {st : Stacks NK} {P : Stacks NK → List Out → Prop} {K B : ℕ}
    (hp : P st []) (hB : K ≤ B) :
    Runs (.skip) st (fun st' out s => P st' out ∧ K + s ≤ B) :=
  ⟨st, [], 0, .skip st, hp, by omega⟩

lemma Exec.forLoopB' {n d : ℕ} (cnt : Reg) (hcnt20 : 20 ≤ cnt.val) (body : Prog NK)
    (Inv : ℕ → Stacks NK → Prop) (stepB : ℕ)
    (hInv_set : ∀ k st v, Inv k st → Inv k (st.set cnt v))
    (hbody : ∀ k st, Bounded n d st → Inv (k + 1) st → st cnt = unaryNat k →
      Exec body st (fun st' s => (Bounded n d st' ∧ Inv k st' ∧ st' cnt = unaryNat k) ∧ s ≤ stepB)) :
    ∀ k st, Bounded n d st → Inv k st → st cnt = unaryNat k →
      Exec (.loop .whileFalse cnt body) st
        (fun st' s => (Bounded n d st' ∧ Inv 0 st' ∧ st' cnt = []) ∧ s ≤ k * (stepB + 2) + 2) :=
  Exec.forLoopB cnt hcnt20 body Inv stepB hInv_set (fun k st hb hinv hcnt =>
    Exec.mono (hbody k st hb hinv hcnt) (fun _ _ ⟨⟨h1, h2, h3⟩, hs⟩ => ⟨h1, h2, h3, hs⟩))

lemma b_ifFlag {n d : ℕ} {k : Reg} (hk20 : 20 ≤ k.val) {pThen pElse : Prog NK}
    {st : Stacks NK} (hb : Bounded n d st) {b : Bool} (hk : st k = flagBool b)
    {P : Stacks NK → Prop} {B : ℕ}
    (hbr : Bounded n d (st.set k []) →
      Exec (if b then pThen else pElse) (st.set k []) (fun st' s => P st' ∧ s ≤ B)) :
    Exec (ifFlag k pThen pElse) st (fun st' s => P st' ∧ s ≤ B + 2) := by
  have hb0 : Bounded n d (st.set k []) := hb.set hk20 (by simp)
  exact exec_ifFlag hk (Exec.mono (hbr hb0) (fun _ _ ⟨hp, hs⟩ => ⟨hp, by omega⟩))

lemma b_runs_ifFlag {n d : ℕ} {k : Reg} (hk20 : 20 ≤ k.val) {pThen pElse : Prog NK}
    {st : Stacks NK} (hb : Bounded n d st) {b : Bool} (hk : st k = flagBool b)
    {P : Stacks NK → List Out → Prop} {B : ℕ}
    (hbr : Bounded n d (st.set k []) →
      Runs (if b then pThen else pElse) (st.set k []) (fun st' out s => P st' out ∧ s ≤ B)) :
    Runs (ifFlag k pThen pElse) st (fun st' out s => P st' out ∧ s ≤ B + 2) := by
  have hb0 : Bounded n d (st.set k []) := hb.set hk20 (by simp)
  exact runs_ifFlag hk (Runs.mono (hbr hb0) (fun _ _ _ ⟨hp, hs⟩ => ⟨hp, by omega⟩))


def bfsInnerExpand : Prog NK :=
  seqs [
    mulNat R_BFS_I R_N R_BFS_TIDX,
    addNat R_BFS_U R_BFS_TIDX,
    listGet R_CAN_IN R_BFS_TIDX R_BFS_V,
    listGet R_BFS_VIS R_BFS_V R_BFS_IDX,
    .pop R_BFS_IDX
      (seqs [
        listSet R_BFS_VIS R_BFS_V R_BFS_ONE,
        appendTailNat R_BFS_V R_BFS_PHI,
        incNat R_BFS_M
      ])
      .skip .skip,
    incNat R_BFS_I
  ]

def bfsQueueStep : Prog NK :=
  seqs [
    cmpNat R_BFS_Q R_BFS_M R_BFS_EQ R_BFS_LT,
    ifFlag R_BFS_LT
      (seqs [
        listGet R_BFS_PHI R_BFS_Q R_BFS_U,
        incNat R_BFS_Q,
        clear R_BFS_I,
        copyNat R_D R_BFS_CNT2,
        .loop .whileFalse R_BFS_CNT2 bfsInnerExpand
      ])
      .skip
  ]

def bfsKeyInner : Prog NK :=
  seqs [
    listGet R_BFS_PHI R_BFS_IDX R_BFS_U,
    mulNat R_BFS_I R_N R_BFS_TIDX,
    addNat R_BFS_U R_BFS_TIDX,
    listGet R_CAN_IN R_BFS_TIDX R_BFS_V,
    listGet R_BFS_INV R_BFS_V R_BFS_Q,
    pushHeadNat R_BFS_Q R_BFS_VIS,
    incNat R_BFS_IDX
  ]

def bfsProg : Prog NK :=
  seqs [
    clear R_BFS_PHI,
    pushHeadNat R_BFS_ROOT R_BFS_PHI,
    clear R_BFS_M,
    incNat R_BFS_M,
    makeZeroList R_N R_BFS_VIS,
    clear R_BFS_ONE,
    incNat R_BFS_ONE,
    listSet R_BFS_VIS R_BFS_ROOT R_BFS_ONE,
    clear R_BFS_Q,
    copyNat R_N R_BFS_CNT1,
    .loop .whileFalse R_BFS_CNT1 bfsQueueStep,
    makeZeroList R_N R_BFS_INV,
    clear R_BFS_IDX,
    copyNat R_BFS_M R_BFS_CNT1,
    .loop .whileFalse R_BFS_CNT1
      (seqs [
        listGet R_BFS_PHI R_BFS_IDX R_BFS_V,
        listSet R_BFS_INV R_BFS_V R_BFS_IDX,
        incNat R_BFS_IDX
      ]),
    clear R_BFS_VIS,
    pushHeadNat R_BFS_M R_BFS_VIS,
    clear R_BFS_I,
    copyNat R_D R_BFS_CNT1,
    .loop .whileFalse R_BFS_CNT1
      (seqs [
        clear R_BFS_IDX,
        copyNat R_BFS_M R_BFS_CNT2,
        .loop .whileFalse R_BFS_CNT2 bfsKeyInner,
        incNat R_BFS_I
      ]),
    clear R_BFS_KEY,
    revMoveList R_BFS_VIS R_BFS_KEY
  ]

def bfsStep (n d : ℕ) : ℕ :=
  (n + d + 2) * ((n + d + 2) * (10 * unitStep n d + 10) + 10 * unitStep n d + 10) + 30 * unitStep n d + 30

lemma bfsStep_poly : PolyBound bfsStep := by
  unfold bfsStep
  have hnd : PolyBound (fun n d => n + d + 2) := (PolyBound.of_n.add PolyBound.of_d).add (PolyBound.const 2)
  have hu := unitStep_poly
  have h10u := (PolyBound.const 10).mul hu
  have h10 := h10u.add (PolyBound.const 10)
  have h30u := (PolyBound.const 30).mul hu
  exact ((hnd.mul (((hnd.mul h10).add h10u).add (PolyBound.const 10))).add h30u).add (PolyBound.const 30)

lemma finRange_take_succ {m : ℕ} (k : ℕ) (hk : k < m) :
    (List.finRange m).take (k + 1) = (List.finRange m).take k ++ [⟨k, hk⟩] := by
  have h := List.take_succ_eq_append_getElem (l := List.finRange m) (i := k) (by simpa using hk)
  simpa using h

lemma bfsExpand_take_step {n d : ℕ} (s : PermTuple n d) (u : Fin n) (phi : List (Fin n))
    (k : ℕ) (hk : k < d) :
    ((List.finRange d).take (k + 1)).foldl
        (fun acc i => let v := s i u; if v ∈ acc then acc else acc ++ [v]) phi =
      let prev := ((List.finRange d).take k).foldl
        (fun acc i => let v := s i u; if v ∈ acc then acc else acc ++ [v]) phi
      let v := s ⟨k, hk⟩ u
      if v ∈ prev then prev else prev ++ [v] := by
  rw [finRange_take_succ k hk, List.foldl_append, List.foldl_cons, List.foldl_nil]

lemma exec_bfsInner {n d : ℕ} (s : PermTuple n d) (u : Fin n) (phi0 : List (Fin n)) (st0 : Stacks NK)
    (hb0 : Bounded n d st0) (hnd0 : phi0.Nodup)
    (hn0 : st0 R_N = unaryNat n) (hd0 : st0 R_D = unaryNat d) (hs0 : st0 R_CAN_IN = encList (flatOfTuple s))
    (hu0 : st0 R_BFS_U = unaryNat u.val) (hone0 : st0 R_BFS_ONE = unaryNat 1)
    (hphi0 : st0 R_BFS_PHI = encList (phi0.map Fin.val)) (hm0 : st0 R_BFS_M = unaryNat phi0.length)
    (hi0 : st0 R_BFS_I = unaryNat 0) (hcnt2 : st0 R_BFS_CNT2 = unaryNat d)
    (hvis0 : ∃ (vis0 : List ℕ) (hlen : vis0.length = n),
      (∀ x : Fin n, vis0[x.val]'(by have := x.isLt; omega) = if x ∈ phi0 then 1 else 0) ∧
      st0 R_BFS_VIS = encList vis0) :
    Exec (.loop .whileFalse R_BFS_CNT2 bfsInnerExpand) st0 (fun st1 s1 =>
      (Bounded n d st1 ∧
        st1 R_BFS_PHI = encList ((bfsExpand s u phi0).map Fin.val) ∧
        st1 R_BFS_M = unaryNat (bfsExpand s u phi0).length ∧
        (∃ (vis1 : List ℕ) (hlen : vis1.length = n),
          (∀ x : Fin n, vis1[x.val]'(by have := x.isLt; omega) = if x ∈ bfsExpand s u phi0 then 1 else 0) ∧
          st1 R_BFS_VIS = encList vis1) ∧
        st1 R_BFS_Q = st0 R_BFS_Q ∧ st1 R_BFS_ONE = unaryNat 1 ∧
        st1 R_BFS_CNT1 = st0 R_BFS_CNT1 ∧ PreservesFrom 37 st0 st1) ∧
      s1 ≤ d * (9 * unitStep n d + 6) + 2) := by
  let fstep : List (Fin n) → Fin d → List (Fin n) :=
    fun acc i => let v := s i u; if v ∈ acc then acc else acc ++ [v]
  let Inv : ℕ → Stacks NK → Prop := fun k stX =>
    k ≤ d ∧
    let idx := d - k
    let phi := ((List.finRange d).take idx).foldl fstep phi0
    phi.Nodup ∧
    stX R_N = unaryNat n ∧ stX R_D = unaryNat d ∧ stX R_CAN_IN = encList (flatOfTuple s) ∧
    stX R_BFS_U = unaryNat u.val ∧ stX R_BFS_ONE = unaryNat 1 ∧
    stX R_BFS_PHI = encList (phi.map Fin.val) ∧ stX R_BFS_M = unaryNat phi.length ∧
    stX R_BFS_I = unaryNat idx ∧
    (∃ (vis : List ℕ) (hlen : vis.length = n),
      (∀ x : Fin n, vis[x.val]'(by have := x.isLt; omega) = if x ∈ phi then 1 else 0) ∧
      stX R_BFS_VIS = encList vis) ∧
    stX R_BFS_Q = st0 R_BFS_Q ∧ stX R_BFS_CNT1 = st0 R_BFS_CNT1 ∧ PreservesFrom 37 st0 stX
  have hloop := Exec.forLoopB' R_BFS_CNT2 D bfsInnerExpand Inv (9 * unitStep n d + 4)
    (by
      intro k stX v ⟨hk, hnd, h1, h2, h3, h4, h5, h6, h7, h8, ⟨vis, hvlen, hvis, hstvis⟩, hq, hc1, hpr⟩
      exact ⟨hk, hnd, by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5],
        by simp [h6], by simp [h7], by simp [h8], ⟨vis, hvlen, hvis, by simp [hstvis]⟩,
        by simp [hq], by simp [hc1], hpr.trans (PreservesFrom.set D v)⟩)
    (by
      intro k stX hbX ⟨hk, hnd, hnX, hdX, hsX, huX, honeX, hphiX, hmX, hiX, ⟨vis, hvlen, hvis, hstvis⟩,
        hqX, hc1X, hprX⟩ hcntX
      set idx := d - (k + 1)
      have hidx_lt : idx < d := by omega
      set phi := ((List.finRange d).take idx).foldl fstep phi0
      have hphi_len : phi.length ≤ n := by simpa using hnd.length_le_card
      set v : Fin n := s ⟨idx, hidx_lt⟩ u
      have hflat_idx : idx * n + u.val < (flatOfTuple s).length := by
        rw [flatOfTuple_length]
        have h1 : (idx + 1) * n ≤ d * n := Nat.mul_le_mul_right n hidx_lt
        rw [add_mul, one_mul] at h1; omega
      have hflat_get : (flatOfTuple s)[idx * n + u.val]'hflat_idx = v.val :=
        flatOfTuple_getElem s ⟨idx, hidx_lt⟩ u
      unfold bfsInnerExpand seqs
      refine Exec.startK ?_
      refine Exec.bindB (b_mulNat D D D D hbX hiX hnX (by omega) le_rfl) fun hbX => ?_
      refine Exec.bindB (b_addNat D D D hbX (a := u.val) (b := idx * n)
        (by simp [huX]) (by simp)
        (by have := mul_add_le_maxStackLen n d idx u.val (by omega) (Nat.le_of_lt u.isLt); omega)) fun hbX => ?_
      refine Exec.bindB (b_listGet D D D D D D
        hbX (xs := flatOfTuple s) (i := idx * n + u.val) hflat_idx (by simp [hsX]) (by simp; rw [add_comm])) fun hbX => ?_
      refine Exec.bindB (b_listGet D D D D D D
        hbX (xs := vis) (i := v.val) (by have := v.isLt; omega) (by simp [hstvis]) (by simp [hflat_get])) fun hbX => ?_
      have hvis_le : vis[v.val]'(by have := v.isLt; omega) ≤ 1 := by rw [hvis v]; split_ifs <;> omega
      let phi' := if v ∈ phi then phi else phi ++ [v]
      have hzero := exec_ifZero (k := R_BFS_IDX)
        (pZero := seqs [listSet R_BFS_VIS R_BFS_V R_BFS_ONE, appendTailNat R_BFS_V R_BFS_PHI, incNat R_BFS_M])
        D hbX hvis_le (by simp)
        (P := fun stY =>
          Bounded n d stY ∧ phi'.Nodup ∧
          stY R_N = unaryNat n ∧ stY R_D = unaryNat d ∧ stY R_CAN_IN = encList (flatOfTuple s) ∧
          stY R_BFS_U = unaryNat u.val ∧ stY R_BFS_ONE = unaryNat 1 ∧
          stY R_BFS_PHI = encList (phi'.map Fin.val) ∧ stY R_BFS_M = unaryNat phi'.length ∧
          stY R_BFS_I = unaryNat idx ∧
          (∃ (visY : List ℕ) (hlen : visY.length = n),
            (∀ x : Fin n, visY[x.val]'(by have := x.isLt; omega) = if x ∈ phi' then 1 else 0) ∧
            stY R_BFS_VIS = encList visY) ∧
          stY R_BFS_Q = st0 R_BFS_Q ∧ stY R_BFS_CNT1 = st0 R_BFS_CNT1 ∧
          stY R_BFS_CNT2 = unaryNat k ∧ PreservesFrom 37 st0 stY)
        (B := 3 * unitStep n d)
        (fun hbZ => by
          by_cases hmem : v ∈ phi
          · have hv1 : vis[v.val]'(by have := v.isLt; omega) ≠ 0 := by rw [hvis v, if_pos hmem]; omega
            rw [if_neg hv1]
            refine Exec.skip ⟨?_, by omega⟩
            refine ⟨hbZ, by simp [phi', hmem, hnd], by simp [hnX], by simp [hdX], by simp [hsX], by simp [huX], by simp [honeX],
              by simp [phi', hphiX, hmem], by simp [phi', hmX, hmem], by simp [hiX],
              ⟨vis, hvlen, fun x => by simp [phi', hvis x, hmem], by simp [hstvis]⟩,
              by simp [hqX], by simp [hc1X], by simp [hcntX],
              hprX.trans (pf D _ |>.trans (pf D _ |>.trans
                (pf D _ |>.trans (pf D _ |>.trans
                (pf D _)))))⟩
          · have hv0 : vis[v.val]'(by have := v.isLt; omega) = 0 := by rw [hvis v, if_neg hmem]
            rw [if_pos hv0]
            have hnd' : (phi ++ [v]).Nodup :=
              List.nodup_append.mpr ⟨hnd, List.nodup_singleton v, fun a ha b hb hab => by
                simp at hb; subst hb; subst hab; exact hmem ha⟩
            have hlen' : (phi ++ [v]).length ≤ n := by simpa using hnd'.length_le_card
            have hvis_set_w : listWeight (vis.set v.val 1) ≤ maxStackLen n d := by
              apply listWeight_le_of_len_le _ (by simp [hvlen])
              intro z hz
              rcases List.mem_iff_getElem.mp hz with ⟨j, hj, rfl⟩
              by_cases hje : j = v.val
              · subst hje; simp; omega
              · rw [List.getElem_set_ne (Ne.symm hje)]
                have hjlt : j < n := by simp [hvlen] at hj; exact hj
                have := hvis ⟨j, hjlt⟩; simp only at this; rw [this]; split_ifs <;> omega
            unfold seqs
            refine Exec.startK ?_
            refine Exec.bindB (b_listSet D D D D D hbZ
              (xs := vis) (i := v.val) (v := 1) (by have := v.isLt; omega) (by simp [hstvis]) (by simp [hflat_get])
              (by simp [honeX]) hvis_set_w) fun hbZ => ?_
            refine Exec.bindB (b_appendTailNat D D D hbZ
              (x := v.val) (xs := phi.map Fin.val) (by simp [hflat_get]) (by simp [hphiX])
              (by rw [← List.map_singleton, ← List.map_append]; exact listWeight_finMap_le _ hlen')) fun hbZ => ?_
            refine Exec.lastB (b_incNat R_BFS_M D hbZ (x := phi.length) (by simp [hmX])
              (nat_le_maxStackLen n d _ (by simp at hlen'; omega))) (fun hbZ => ?_) (by omega)
            refine ⟨hbZ, by simp [phi', hmem, hnd'], by simp [hnX], by simp [hdX], by simp [hsX], by simp [huX], by simp [honeX],
              by simp [phi', hmem, List.map_append], by simp [phi', hmem], by simp [hiX],
              ⟨vis.set v.val 1, by simp [hvlen], fun x => by
                by_cases hxv : x = v
                · subst hxv; simp [phi', hmem]
                · have hne : v.val ≠ x.val := fun h => hxv (Fin.ext h.symm)
                  rw [List.getElem_set_ne hne, hvis x]; simp [phi', hmem, hxv],
                by simp⟩,
              by simp [hqX], by simp [hc1X], by simp [hcntX],
              hprX.trans (pf D _ |>.trans (pf D _ |>.trans
                (pf D _ |>.trans (pf D _ |>.trans
                (pf D _ |>.trans (pf D _ |>.trans
                (pf D _ |>.trans (pf D _))))))))⟩)
      refine Exec.bindG hzero ?_
      rintro stY ⟨hbY, hndY, hnY, hdY, hsY, huY, honeY, hphiY, hmY, hiY, ⟨visY, hvlenY, hvisY, hstvisY⟩,
        hqY, hc1Y, hcntY, hprY⟩
      have hstep_eq : ((List.finRange d).take (d - k)).foldl fstep phi0 = phi' := by
        have : d - k = idx + 1 := by omega
        rw [this]; exact bfsExpand_take_step s u phi0 idx hidx_lt
      refine Exec.lastB (b_incNat R_BFS_I D hbY hiY (nat_le_maxStackLen n d _ (by omega)))
        (fun hbY => ?_) (by omega)
      have hidx_succ : d - k = idx + 1 := by omega
      exact ⟨hbY, ⟨by omega, by simpa [hstep_eq] using hndY, by simp [hnY], by simp [hdY], by simp [hsY], by simp [huY],
        by simp [honeY], by simpa [hstep_eq] using hphiY, by simpa [hstep_eq] using hmY,
        by simp [hidx_succ], ⟨visY, hvlenY, fun x => by simpa [hstep_eq] using hvisY x, by simp [hstvisY]⟩,
        by simp [hqY], by simp [hc1Y], hprY.trans (pf D _)⟩, by simp [hcntY]⟩)
    d st0 hb0 ⟨le_rfl, by simpa using hnd0, hn0, hd0, hs0, hu0, hone0, by simpa using hphi0,
      by simpa using hm0, by simpa using hi0, by simpa using hvis0, rfl, rfl, PreservesFrom.refl 37 st0⟩ hcnt2
  refine Exec.weaken hloop ?_ (Nat.add_le_add_right (Nat.mul_le_mul_left d (by omega)) 2)
  rintro st1 ⟨hb1, ⟨_, _, _, _, _, _, hone1, hphi1, hm1, _, hvis1, hq1, hc1, hpr1⟩, _⟩
  simp only [Nat.sub_zero] at hphi1 hm1 hvis1
  have htake : (List.finRange d).take d = List.finRange d := List.take_of_length_le (by simp)
  have hexp : ((List.finRange d).take d).foldl fstep phi0 = bfsExpand s u phi0 := by
    rw [htake]; rfl
  simp only [hexp] at hphi1 hm1 hvis1
  exact ⟨hb1, hphi1, hm1, hvis1, hq1, hone1, hc1, hpr1⟩

set_option maxRecDepth 20000 in
lemma exec_bfsProg {n d : ℕ} (s : PermTuple n d) (r : Fin n) {st : Stacks NK}
    (hb : Bounded n d st)
    (hn : st R_N = unaryNat n) (hd : st R_D = unaryNat d)
    (hs : st R_CAN_IN = encList (flatOfTuple s))
    (hr : st R_BFS_ROOT = unaryNat r.val) :
    Exec bfsProg st (fun st' steps =>
      (Bounded n d st' ∧
        st' R_BFS_PHI = encList ((bfsOrder s r).map Fin.val) ∧
        st' R_BFS_KEY = encList (bfsKey s r) ∧
        PreservesFrom 37 st st') ∧
      steps ≤ bfsStep n d) := by
  unfold bfsProg seqs
  refine Exec.startK ?_
  refine Exec.bindB (b_clear R_BFS_PHI D hb) fun hb => ?_
  refine Exec.bindB (b_pushHeadNat D D D hb (x := r.val) (xs := [])
    (by simp [hr]) (by simp)
    (by simp [listWeight]; exact nat_le_maxStackLen n d _ (by have := r.isLt; omega))) fun hb => ?_
  refine Exec.bindB (b_clear R_BFS_M D hb) fun hb => ?_
  refine Exec.bindB (b_incNat R_BFS_M D hb (x := 0) (by simp) (nat_le_maxStackLen n d 1 (by omega))) fun hb => ?_
  refine Exec.bindB (b_makeZeroList D D hb (k := n) (by simp [hn])) fun hb => ?_
  refine Exec.bindB (b_clear R_BFS_ONE D hb) fun hb => ?_
  refine Exec.bindB (b_incNat R_BFS_ONE D hb (x := 0) (by simp) (nat_le_maxStackLen n d 1 (by omega))) fun hb => ?_
  have hvis0_w : listWeight ((List.replicate n 0).set r.val 1) ≤ maxStackLen n d := by
    apply listWeight_le_of_len_le _ (by simp)
    intro z hz; rcases List.mem_iff_getElem.mp hz with ⟨j, hj, rfl⟩
    by_cases hje : j = r.val
    · subst hje; simp; omega
    · rw [List.getElem_set_ne (Ne.symm hje)]; simp
  refine Exec.bindB (b_listSet D D D D D hb
    (xs := List.replicate n 0) (i := r.val) (v := 1) (by simp) (by simp) (by simp [hr]) (by simp) hvis0_w) fun hb => ?_
  refine Exec.bindB (b_clear R_BFS_Q D hb) fun hb => ?_
  refine Exec.bindB (b_copyNat D D D hb (x := n) (by simp [hn])) fun hb => ?_
  let Inv1 : ℕ → Stacks NK → Prop := fun k stX =>
    ∃ (q : ℕ) (phi : List (Fin n)),
      phi.Nodup ∧ q ≤ n ∧
      bfsQueueAux s k q phi = bfsOrder s r ∧
      stX R_N = unaryNat n ∧ stX R_D = unaryNat d ∧ stX R_CAN_IN = encList (flatOfTuple s) ∧
      stX R_BFS_PHI = encList (phi.map Fin.val) ∧ stX R_BFS_M = unaryNat phi.length ∧
      stX R_BFS_Q = unaryNat q ∧ stX R_BFS_ONE = unaryNat 1 ∧
      (∃ (vis : List ℕ) (hlen : vis.length = n),
        (∀ x : Fin n, vis[x.val]'(by have := x.isLt; omega) = if x ∈ phi then 1 else 0) ∧
        stX R_BFS_VIS = encList vis) ∧
      PreservesFrom 37 st stX
  have hP1 := Exec.forLoopB' R_BFS_CNT1 D bfsQueueStep Inv1
    (d * (9 * unitStep n d + 6) + 2 + 5 * unitStep n d + 4)
    (by
      intro k stX v ⟨q, phi, hnd, hqle, haux, h1, h2, h3, h4, h5, h6, h7, ⟨vis, hvlen, hvis, hstv⟩, hpr⟩
      exact ⟨q, phi, hnd, hqle, haux, by simp [h1], by simp [h2], by simp [h3], by simp [h4],
        by simp [h5], by simp [h6], by simp [h7], ⟨vis, hvlen, hvis, by simp [hstv]⟩,
        hpr.trans (PreservesFrom.set D v)⟩)
    (by
      intro k stX hbX ⟨q, phi, hnd, hqle, haux, hnX, hdX, hsX, hphiX, hmX, hqX, honeX,
        ⟨vis, hvlen, hvis, hstv⟩, hprX⟩ hcntX
      have hphi_le : phi.length ≤ n := by simpa using hnd.length_le_card
      unfold bfsQueueStep seqs
      refine Exec.startK ?_
      refine Exec.bindB (b_cmpNat D D D D D hbX hqX hmX) fun hbX => ?_
      refine Exec.ifFlagK D hbX (b := decide (q < phi.length)) (by simp) fun hbF => ?_
      by_cases hqlt : q < phi.length
      · simp only [hqlt, decide_true, ↓reduceIte] at hbF ⊢
        set u : Fin n := phi[q]
        unfold seqs
        refine Exec.bindB (b_listGet D D D D D D
          hbF (xs := phi.map Fin.val) (i := q) (by simpa using hqlt) (by simp [hphiX]) (by simp [hqX])) fun hbF => ?_
        refine Exec.bindB (b_incNat R_BFS_Q D hbF (x := q) (by simp [hqX])
          (nat_le_maxStackLen n d _ (by omega))) fun hbF => ?_
        refine Exec.bindB (b_clear R_BFS_I D hbF) fun hbF => ?_
        refine Exec.bindB (b_copyNat D D D hbF (x := d) (by simp [hdX])) fun hbF => ?_
        refine Exec.lastG (exec_bfsInner s u phi _ hbF hnd (by simp [hnX]) (by simp [hdX]) (by simp [hsX])
          (by simp [u]) (by simp [honeX]) (by simp [hphiX]) (by simp [hmX]) (by simp) (by simp)
          ⟨vis, hvlen, hvis, by simp [hstv]⟩) ?_ (by omega)
        rintro stY ⟨hbY, hphiY, hmY, hvisY, hqY, honeY, hc1Y, hprY⟩
        have haux' : bfsQueueAux s k (q + 1) (bfsExpand s u phi) = bfsOrder s r := by
          simp only [bfsQueueAux, dif_pos hqlt] at haux; exact haux
        exact ⟨hbY, ⟨q + 1, bfsExpand s u phi, bfsExpand_nodup s u hnd, by omega, haux',
          by rw [hprY R_N D]; simp [hnX], by rw [hprY R_D D]; simp [hdX],
          by rw [hprY R_CAN_IN D]; simp [hsX], hphiY, hmY, by simpa using hqY, honeY, hvisY,
          hprX.trans (pf D _ |>.trans (pf D _ |>.trans
            (pf D _ |>.trans (pf D _ |>.trans
            (pf D _ |>.trans (pf D _ |>.trans
            (pf D _ |>.trans hprY)))))))⟩, by simpa [hcntX] using hc1Y⟩
      · simp only [hqlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hbF ⊢
        have haux' : bfsQueueAux s k q phi = bfsOrder s r := by
          simpa [bfsQueueAux, hqlt] using haux
        exact Exec.skipK ⟨hbF, ⟨q, phi, hnd, hqle, haux', by simp [hnX], by simp [hdX], by simp [hsX],
          by simp [hphiX], by simp [hmX], by simp [hqX], by simp [honeX],
          ⟨vis, hvlen, hvis, by simp [hstv]⟩,
          hprX.trans (pf D _ |>.trans (pf D _ |>.trans
            (pf D _)))⟩, by simp [hcntX]⟩ (by omega))
    n _ hb ⟨0, [r], List.nodup_singleton r, Nat.zero_le n, rfl, by simp [hn], by simp [hd], by simp [hs],
      by simp, by simp, by simp, by simp,
      ⟨(List.replicate n 0).set r.val 1, by simp, fun x => by
        by_cases hxr : x = r
        · subst hxr; simp
        · rw [List.getElem_set_ne (fun h => hxr (Fin.ext h.symm))]; simp [hxr],
        by simp⟩,
      pf D _ |>.trans (pf D _ |>.trans
        (pf D _ |>.trans (pf D _ |>.trans
        (pf D _ |>.trans (pf D _ |>.trans
        (pf D _ |>.trans (pf D _ |>.trans
        (pf D _ |>.trans (pf D _)))))))))⟩ (by simp)
  refine Exec.bindG hP1 ?_
  rintro st1 ⟨hb1, ⟨_, phi, hnd, _, haux0, hn1, hd1, hs1, hphi1, hm1, _, _, _, hpr1⟩, _⟩
  have hphi_eq : phi = bfsOrder s r := haux0
  subst hphi_eq
  set m := (bfsOrder s r).length
  have hm_le : m ≤ n := by simpa using hnd.length_le_card
  refine Exec.bindB (b_makeZeroList D D hb1 hn1) fun hb1 => ?_
  refine Exec.bindB (b_clear R_BFS_IDX D hb1) fun hb1 => ?_
  refine Exec.bindB (b_copyNat D D D hb1 (x := m) (by simp [hm1])) fun hb1 => ?_
  let Inv2 : ℕ → Stacks NK → Prop := fun k stX =>
    k ≤ m ∧
    let idx := m - k
    stX R_N = unaryNat n ∧ stX R_D = unaryNat d ∧ stX R_CAN_IN = encList (flatOfTuple s) ∧
    stX R_BFS_PHI = encList ((bfsOrder s r).map Fin.val) ∧ stX R_BFS_M = unaryNat m ∧
    stX R_BFS_IDX = unaryNat idx ∧
    (∃ (inv : List ℕ) (hlen : inv.length = n), (∀ x ∈ inv, x ≤ n) ∧
      (∀ (j : ℕ) (hj : j < idx), inv[((bfsOrder s r)[j]'(by omega)).val]'(by have := ((bfsOrder s r)[j]'(by omega)).isLt; omega) = j) ∧
      stX R_BFS_INV = encList inv) ∧
    PreservesFrom 37 st stX
  have hP2 := Exec.forLoopB' R_BFS_CNT1 D
    (seqs [listGet R_BFS_PHI R_BFS_IDX R_BFS_V, listSet R_BFS_INV R_BFS_V R_BFS_IDX, incNat R_BFS_IDX])
    Inv2 (3 * unitStep n d)
    (by
      intro k stX v ⟨hk, h1, h2, h3, h4, h5, h6, ⟨inv, hl, hv, hmap, hstinv⟩, hpr⟩
      exact ⟨hk, by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5], by simp [h6],
        ⟨inv, hl, hv, hmap, by simp [hstinv]⟩, hpr.trans (PreservesFrom.set D v)⟩)
    (by
      intro k stX hbX ⟨hk, hnX, hdX, hsX, hphiX, hmX, hidxX, ⟨inv, hl, hv, hmap, hstinv⟩, hprX⟩ hcntX
      set idx := m - (k + 1)
      have hidx_lt : idx < m := by omega
      set v : Fin n := (bfsOrder s r)[idx]'hidx_lt
      unfold seqs
      refine Exec.startK ?_
      refine Exec.bindB (b_listGet D D D D D D
        hbX (by simpa [m] using hidx_lt) hphiX hidxX) fun hbX => ?_
      have hinv_w : listWeight (inv.set v.val idx) ≤ maxStackLen n d := by
        apply listWeight_le_of_len_le _ (by simp [hl])
        intro z hz; rcases List.mem_iff_getElem.mp hz with ⟨j, hj, rfl⟩
        by_cases hje : j = v.val
        · subst hje; simp; omega
        · rw [List.getElem_set_ne (Ne.symm hje)]; exact hv _ (List.getElem_mem _)
      refine Exec.bindB (b_listSet D D D D D hbX
        (xs := inv) (i := v.val) (v := idx) (by have := v.isLt; omega) (by simp [hstinv]) (by simp [v]) (by simp [hidxX]) hinv_w) fun hbX => ?_
      refine Exec.lastB (b_incNat R_BFS_IDX D hbX (x := idx) (by simp [hidxX])
        (nat_le_maxStackLen n d _ (by omega))) (fun hbX => ?_) (by omega)
      have hsucc : m - k = idx + 1 := by omega
      exact ⟨hbX, ⟨by omega, by simp [hnX], by simp [hdX], by simp [hsX], by simp [hphiX], by simp [hmX],
        by simp [hsucc], ⟨inv.set v.val idx, by simp [hl], fun z hz => by
          rcases List.mem_iff_getElem.mp hz with ⟨j, hj, rfl⟩
          by_cases hje : j = v.val
          · subst hje; simp; omega
          · rw [List.getElem_set_ne (Ne.symm hje)]; exact hv _ (List.getElem_mem _),
        fun j hj => by
          by_cases hje : j = idx
          · subst hje; simp [v]
          · have hjlt : j < idx := by omega
            have hne : v.val ≠ ((bfsOrder s r)[j]'(by omega)).val := by
              intro heq
              have hfin : (bfsOrder s r)[idx]'hidx_lt = (bfsOrder s r)[j]'(by omega) := Fin.ext heq
              have := (List.Nodup.getElem_inj_iff hnd).mp hfin
              omega
            rw [List.getElem_set_ne hne]; exact hmap j hjlt,
        by simp⟩,
        hprX.trans (pf D _ |>.trans (pf D _ |>.trans
          (pf D _)))⟩, by simp [hcntX]⟩)
    m _ hb1 ⟨le_rfl, by simp [hn1], by simp [hd1], by simp [hs1], by simp [hphi1], by simp [hm1], by simp,
      ⟨List.replicate n 0, by simp, fun z hz => by simp at hz; omega, fun _ hj => by omega, by simp⟩,
      hpr1.trans (pf D _ |>.trans (pf D _ |>.trans
        (pf D _)))⟩ (by simp)
  have hP2' := Exec.weaken hP2 (fun _ h => h)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hm_le) 2)
  refine Exec.bindG hP2' ?_
  rintro st2 ⟨hb2, ⟨_, hn2, hd2, hs2, hphi2, hm2, _, ⟨inv, hinv_len, _, hinv_map, hstinv2⟩, hpr2⟩, _⟩
  have hinv_idxOf : ∀ w ∈ bfsOrder s r, inv[w.val]'(by have := w.isLt; omega) = (bfsOrder s r).idxOf w := by
    intro w hw
    have hlt : (bfsOrder s r).idxOf w < m := List.idxOf_lt_length_of_mem hw
    have hget : (bfsOrder s r)[(bfsOrder s r).idxOf w]'hlt = w := List.getElem_idxOf hlt
    have := hinv_map ((bfsOrder s r).idxOf w) (by omega)
    simpa [hget] using this
  let rowOf : Fin d → List ℕ := fun i => (bfsOrder s r).map fun u => (bfsOrder s r).idxOf (s i u)
  have hkey_eq : bfsKey s r = m :: (List.finRange d).flatMap rowOf := rfl
  refine Exec.bindB (b_clear R_BFS_VIS D hb2) fun hb2 => ?_
  refine Exec.bindB (b_pushHeadNat D D D hb2 (x := m) (xs := [])
    (by simp [hm2]) (by simp)
    (by simp [listWeight]; exact nat_le_maxStackLen n d _ (by omega))) fun hb2 => ?_
  refine Exec.bindB (b_clear R_BFS_I D hb2) fun hb2 => ?_
  refine Exec.bindB (b_copyNat D D D hb2 (x := d) (by simp [hd2])) fun hb2 => ?_
  let Inv3 : ℕ → Stacks NK → Prop := fun k stX =>
    k ≤ d ∧
    let i := d - k
    stX R_N = unaryNat n ∧ stX R_D = unaryNat d ∧ stX R_CAN_IN = encList (flatOfTuple s) ∧
    stX R_BFS_PHI = encList ((bfsOrder s r).map Fin.val) ∧ stX R_BFS_M = unaryNat m ∧
    stX R_BFS_INV = encList inv ∧ stX R_BFS_I = unaryNat i ∧
    stX R_BFS_VIS = encList (m :: ((List.finRange d).take i).flatMap rowOf).reverse ∧
    PreservesFrom 37 st stX
  have hP3 := Exec.forLoopB' R_BFS_CNT1 D
    (seqs [clear R_BFS_IDX, copyNat R_BFS_M R_BFS_CNT2, .loop .whileFalse R_BFS_CNT2 bfsKeyInner, incNat R_BFS_I])
    Inv3 (n * (7 * unitStep n d + 2) + 2 + 3 * unitStep n d)
    (by
      intro k stX v ⟨hk, h1, h2, h3, h4, h5, h6, h7, h8, hpr⟩
      exact ⟨hk, by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5], by simp [h6],
        by simp [h7], by simp [h8], hpr.trans (PreservesFrom.set D v)⟩)
    (by
      intro k stX hbX ⟨hk, hnX, hdX, hsX, hphiX, hmX, hinvX, hiX, hvisX, hprX⟩ hcntX
      set i := d - (k + 1)
      have hi_lt : i < d := by omega
      set pref := m :: ((List.finRange d).take i).flatMap rowOf
      unfold seqs
      refine Exec.startK ?_
      refine Exec.bindB (b_clear R_BFS_IDX D hbX) fun hbX => ?_
      refine Exec.bindB (b_copyNat D D D hbX (x := m) (by simp [hmX])) fun hbX => ?_
      let Inv3In : ℕ → Stacks NK → Prop := fun j stY =>
        j ≤ m ∧
        let idx := m - j
        stY R_N = unaryNat n ∧ stY R_D = unaryNat d ∧ stY R_CAN_IN = encList (flatOfTuple s) ∧
        stY R_BFS_PHI = encList ((bfsOrder s r).map Fin.val) ∧ stY R_BFS_M = unaryNat m ∧
        stY R_BFS_INV = encList inv ∧ stY R_BFS_I = unaryNat i ∧
        stY R_BFS_IDX = unaryNat idx ∧
        stY R_BFS_VIS = encList (pref ++ (rowOf ⟨i, hi_lt⟩).take idx).reverse ∧
        stY R_BFS_CNT1 = unaryNat k ∧ PreservesFrom 37 st stY
      have hIn := Exec.forLoopB' R_BFS_CNT2 D bfsKeyInner Inv3In (7 * unitStep n d)
        (by
          intro j stY v ⟨hj, h1, h2, h3, h4, h5, h6, h7, h8, h9, hc1, hpr⟩
          exact ⟨hj, by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5], by simp [h6],
            by simp [h7], by simp [h8], by simp [h9], by simp [hc1], hpr.trans (PreservesFrom.set D v)⟩)
        (by
          intro j stY hbY ⟨hj, hnY, hdY, hsY, hphiY, hmY, hinvY, hiY, hidxY, hvisY, hc1Y, hprY⟩ hcntY
          set idx := m - (j + 1)
          have hidx_lt : idx < m := by omega
          set u : Fin n := (bfsOrder s r)[idx]'hidx_lt
          set v : Fin n := s ⟨i, hi_lt⟩ u
          have hv_mem : v ∈ bfsOrder s r := bfsOrder_closed s r u (List.getElem_mem hidx_lt) ⟨i, hi_lt⟩
          have hflat_idx : i * n + u.val < (flatOfTuple s).length := by
            rw [flatOfTuple_length]
            have h1 : (i + 1) * n ≤ d * n := Nat.mul_le_mul_right n hi_lt
            rw [add_mul, one_mul] at h1; omega
          have hflat_get : (flatOfTuple s)[i * n + u.val]'hflat_idx = v.val :=
            flatOfTuple_getElem s ⟨i, hi_lt⟩ u
          have hrow_elem : (rowOf ⟨i, hi_lt⟩).take (idx + 1) =
              (rowOf ⟨i, hi_lt⟩).take idx ++ [(bfsOrder s r).idxOf v] := by
            have hlen_row : (rowOf ⟨i, hi_lt⟩).length = m := by simp [rowOf, m]
            have htake := List.take_succ_eq_append_getElem (l := rowOf ⟨i, hi_lt⟩) (i := idx) (by omega)
            simpa [rowOf, u, v] using htake
          have hw_le : listWeight ((bfsOrder s r).idxOf v :: (pref ++ (rowOf ⟨i, hi_lt⟩).take idx).reverse) ≤
              maxStackLen n d := by
            have hrev : (bfsOrder s r).idxOf v :: (pref ++ (rowOf ⟨i, hi_lt⟩).take idx).reverse =
                (pref ++ (rowOf ⟨i, hi_lt⟩).take (idx + 1)).reverse := by
              rw [hrow_elem, ← List.append_assoc]; simp
            rw [hrev, listWeight_reverse]
            have hsplit : bfsKey s r = (pref ++ (rowOf ⟨i, hi_lt⟩).take (idx + 1)) ++
                ((rowOf ⟨i, hi_lt⟩).drop (idx + 1) ++ ((List.finRange d).drop (i + 1)).flatMap rowOf) := by
              have hfd : List.finRange d = (List.finRange d).take i ++ (⟨i, hi_lt⟩ :: (List.finRange d).drop (i + 1)) := by
                have hdrop : (List.finRange d).drop i = ⟨i, hi_lt⟩ :: (List.finRange d).drop (i + 1) := by
                  rw [List.drop_eq_getElem_cons (by simp; exact hi_lt)]
                  congr 1; apply Fin.ext; simp
                rw [← hdrop, List.take_append_drop]
              rw [hkey_eq]; conv_lhs => rw [hfd]
              simp only [List.flatMap_append, List.flatMap_cons, pref, List.cons_append, List.append_assoc]
              congr 1; congr 1
              rw [← List.append_assoc, List.take_append_drop]
            have hws := congrArg listWeight hsplit
            rw [listWeight_append] at hws
            have hbk := bfsKey_weight_le s r
            omega
          unfold bfsKeyInner seqs
          refine Exec.startK ?_
          refine Exec.bindB (b_listGet D D D D D D
            hbY (xs := (bfsOrder s r).map Fin.val) (i := idx) (by simpa [m] using hidx_lt) hphiY hidxY) fun hbY => ?_
          refine Exec.bindB (b_mulNat D D D D hbY
            (x := i) (y := n) (by simp [hiY]) (by simp [hnY]) (by omega) le_rfl) fun hbY => ?_
          refine Exec.bindB (b_addNat D D D hbY (a := u.val) (b := i * n)
            (by simp [u]) (by simp)
            (by have := mul_add_le_maxStackLen n d i u.val (by omega) (Nat.le_of_lt u.isLt); omega)) fun hbY => ?_
          refine Exec.bindB (b_listGet D D D D D D
            hbY (xs := flatOfTuple s) (i := i * n + u.val) hflat_idx (by simp [hsY]) (by simp; rw [add_comm])) fun hbY => ?_
          refine Exec.bindB (b_listGet D D D D D D
            hbY (xs := inv) (i := v.val) (by have := v.isLt; omega) (by simp [hinvY]) (by simp [hflat_get])) fun hbY => ?_
          refine Exec.bindB (b_pushHeadNat D D D hbY
            (x := (bfsOrder s r).idxOf v) (xs := (pref ++ (rowOf ⟨i, hi_lt⟩).take idx).reverse)
            (by simp [hinv_idxOf v hv_mem]) (by simp [hvisY]) hw_le) fun hbY => ?_
          refine Exec.lastB (b_incNat R_BFS_IDX D hbY (x := idx) (by simp [hidxY])
            (nat_le_maxStackLen n d _ (by omega))) (fun hbY => ?_) (by omega)
          have hsucc : m - j = idx + 1 := by omega
          have hrev : (bfsOrder s r).idxOf v :: (pref ++ (rowOf ⟨i, hi_lt⟩).take idx).reverse =
              (pref ++ (rowOf ⟨i, hi_lt⟩).take (idx + 1)).reverse := by
            rw [hrow_elem, ← List.append_assoc]; simp
          exact ⟨hbY, ⟨by omega, by simp [hnY], by simp [hdY], by simp [hsY], by simp [hphiY], by simp [hmY],
            by simp [hinvY], by simp [hiY], by simp [hsucc],
            by rw [Stacks.set_ne _ _ D, Stacks.set_self, hsucc, hrev], by simp [hc1Y],
            hprY.trans (pf D _ |>.trans (pf D _ |>.trans
              (pf D _ |>.trans (pf D _ |>.trans
              (pf D _ |>.trans (pf D _ |>.trans
              (pf D _)))))))⟩, by simp [hcntY]⟩)
        m _ hbX ⟨le_rfl, by simp [hnX], by simp [hdX], by simp [hsX], by simp [hphiX], by simp [hmX],
          by simp [hinvX], by simp [hiX], by simp, by simp [hvisX, pref], by simp [hcntX],
          hprX.trans (pf D _ |>.trans (pf D _))⟩ (by simp)
      have hIn' := Exec.weaken hIn (fun _ h => h)
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ hm_le) 2)
      refine Exec.bindG hIn' ?_
      rintro stY ⟨hbY, ⟨_, hnY, hdY, hsY, hphiY, hmY, hinvY, hiY, _, hvisY, hc1Y, hprY⟩, _⟩
      refine Exec.lastB (b_incNat R_BFS_I D hbY hiY (nat_le_maxStackLen n d _ (by omega)))
        (fun hbY => ?_) (by omega)
      have hsucc : d - k = i + 1 := by omega
      have htake_row : (rowOf ⟨i, hi_lt⟩).take m = rowOf ⟨i, hi_lt⟩ :=
        List.take_of_length_le (by simp [rowOf, m])
      have hpref_succ : pref ++ (rowOf ⟨i, hi_lt⟩).take m =
          m :: ((List.finRange d).take (i + 1)).flatMap rowOf := by
        rw [htake_row, finRange_take_succ i hi_lt, List.flatMap_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil]; rfl
      exact ⟨hbY, ⟨by omega, by simp [hnY], by simp [hdY], by simp [hsY], by simp [hphiY], by simp [hmY],
        by simp [hinvY], by simp [hsucc], by simp [hsucc, ← hpref_succ, hvisY],
        hprY.trans (pf D _)⟩, by simp [hc1Y]⟩)
    d _ hb2 ⟨le_rfl, by simp [hn2], by simp [hd2], by simp [hs2], by simp [hphi2], by simp [hm2],
      by simp [hstinv2], by simp, by simp,
      hpr2.trans (pf D _ |>.trans (pf D _ |>.trans
        (pf D _ |>.trans (pf D _))))⟩ (by simp)
  refine Exec.bindG hP3 ?_
  rintro st3 ⟨hb3, ⟨_, _, _, _, hphi3, _, _, _, hvis3, hpr3⟩, _⟩
  have htake_d : (List.finRange d).take d = List.finRange d := List.take_of_length_le (by simp)
  have hvis3' : st3 R_BFS_VIS = encList (bfsKey s r).reverse := by
    simpa [htake_d, hkey_eq] using hvis3
  refine Exec.bindB (b_clear R_BFS_KEY D hb3) fun hb3 => ?_
  refine Exec.lastB (b_revMoveList D D D hb3
    (xs := (bfsKey s r).reverse) (ys := []) (by simp [hvis3']) (by simp)
    (by simp [bfsKey_weight_le s r])) (fun hb4 => ?_) ?_
  · exact ⟨hb4, by simp [hphi3], by simp,
      hpr3.trans (pf D _ |>.trans (pf D _ |>.trans
        (pf D _)))⟩
  · unfold bfsStep
    have hbig : (n + d + 2) * ((n + d + 2) * (10 * unitStep n d + 10) + 10 * unitStep n d + 10) =
        n * (d * (10 * unitStep n d + 10) + 10 * unitStep n d + 10) +
        d * (n * (10 * unitStep n d + 10) + 10 * unitStep n d + 10) +
        n * (n * (10 * unitStep n d + 10) + 20 * unitStep n d + 20) +
        d * (d * (10 * unitStep n d + 10) + 20 * unitStep n d + 20) +
        2 * (n * (10 * unitStep n d + 10) + d * (10 * unitStep n d + 10) + 30 * unitStep n d + 30) := by ring
    have ha : n * ((d * (9 * unitStep n d + 6) + 2 + 5 * unitStep n d + 4) + 2) ≤
        n * (d * (10 * unitStep n d + 10) + 10 * unitStep n d + 10) :=
      Nat.mul_le_mul_left n (by
        have := Nat.mul_le_mul_left d (show 9 * unitStep n d + 6 ≤ 10 * unitStep n d + 10 by omega)
        omega)
    have hb_ : d * ((n * (7 * unitStep n d + 2) + 2 + 3 * unitStep n d) + 2) ≤
        d * (n * (10 * unitStep n d + 10) + 10 * unitStep n d + 10) :=
      Nat.mul_le_mul_left d (by
        have := Nat.mul_le_mul_left n (show 7 * unitStep n d + 2 ≤ 10 * unitStep n d + 10 by omega)
        omega)
    have hc_ : n * (3 * unitStep n d + 2) ≤ n * (n * (10 * unitStep n d + 10) + 20 * unitStep n d + 20) :=
      Nat.mul_le_mul_left n (by omega)
    omega


def canonTryRoot : Prog NK :=
  seqs [
    listGet R_CAN_PLACED R_CAN_R R_CAN_TMP,
    .pop R_CAN_TMP
      (seqs [
        copyNat R_CAN_R R_BFS_ROOT,
        bfsProg,
        ifFlag R_CAN_HASBEST
          (seqs [
            setFlag R_CAN_HASBEST true,
            cmpList R_BFS_KEY R_CAN_BESTKEY R_CAN_EQ R_CAN_LT,
            ifFlag R_CAN_LT
              (seqs [
                copyNat R_CAN_R R_CAN_BESTR,
                copyList R_BFS_KEY R_CAN_BESTKEY,
                copyList R_BFS_PHI R_CAN_BESTPHI
              ])
              .skip
          ])
          (seqs [
            setFlag R_CAN_HASBEST true,
            copyNat R_CAN_R R_CAN_BESTR,
            copyList R_BFS_KEY R_CAN_BESTKEY,
            copyList R_BFS_PHI R_CAN_BESTPHI
          ])
      ])
      .skip .skip,
    incNat R_CAN_R
  ]

def canonAppendBestPhi : Prog NK :=
  seqs [
    clear R_CAN_TMP,
    incNat R_CAN_TMP,
    clear R_CAN_LF,
    .push R_CAN_LF true,
    .loop .whileTrue R_CAN_LF
      (seqs [
        popHeadNat R_CAN_BESTPHI R_CAN_U R_CAN_EQ,
        ifFlag R_CAN_EQ
          (seqs [
            appendTailNat R_CAN_U R_CAN_FULLPHI,
            listSet R_CAN_PLACED R_CAN_U R_CAN_TMP,
            .push R_CAN_LF true
          ])
          .skip
      ])
  ]

def canonOutInner : Prog NK :=
  seqs [
    listGet R_CAN_FULLPHI R_CAN_R R_CAN_U,
    mulNat R_CAN_BESTR R_N R_CAN_TIDX,
    addNat R_CAN_U R_CAN_TIDX,
    listGet R_CAN_IN R_CAN_TIDX R_CAN_V,
    listGet R_CAN_INVFULL R_CAN_V R_CAN_TMP,
    pushHeadNat R_CAN_TMP R_CAN_PLACED,
    incNat R_CAN_R
  ]

def canonProg : Prog NK :=
  seqs [
    makeZeroList R_N R_CAN_PLACED,
    clear R_CAN_FULLPHI,
    copyNat R_N R_CAN_CNT1,
    .loop .whileFalse R_CAN_CNT1
      (seqs [
        setFlag R_CAN_HASBEST false,
        clear R_CAN_R,
        copyNat R_N R_CAN_CNT2,
        .loop .whileFalse R_CAN_CNT2 canonTryRoot,
        ifFlag R_CAN_HASBEST canonAppendBestPhi .skip
      ]),
    makeZeroList R_N R_CAN_INVFULL,
    clear R_CAN_R,
    copyNat R_N R_CAN_CNT1,
    .loop .whileFalse R_CAN_CNT1
      (seqs [
        listGet R_CAN_FULLPHI R_CAN_R R_CAN_U,
        listSet R_CAN_INVFULL R_CAN_U R_CAN_R,
        incNat R_CAN_R
      ]),
    clear R_CAN_PLACED,
    clear R_CAN_BESTR,
    copyNat R_D R_CAN_CNT1,
    .loop .whileFalse R_CAN_CNT1
      (seqs [
        clear R_CAN_R,
        copyNat R_N R_CAN_CNT2,
        .loop .whileFalse R_CAN_CNT2 canonOutInner,
        incNat R_CAN_BESTR
      ]),
    clear R_CAN_OUT,
    revMoveList R_CAN_PLACED R_CAN_OUT
  ]

def canonStep (n d : ℕ) : ℕ :=
  (n + d + 2) * ((n + 3) * (bfsStep n d + 20 * unitStep n d + 20) + 20 * unitStep n d + 20) + 40 * unitStep n d + 40

lemma canonStep_poly : PolyBound canonStep := by
  unfold canonStep
  have hnd : PolyBound (fun n d => n + d + 2) := (PolyBound.of_n.add PolyBound.of_d).add (PolyBound.const 2)
  have hn3 : PolyBound (fun n _ => n + 3) := PolyBound.of_n.add (PolyBound.const 3)
  have h20u := (PolyBound.const 20).mul unitStep_poly
  have h40u := (PolyBound.const 40).mul unitStep_poly
  have hinner := (bfsStep_poly.add h20u).add (PolyBound.const 20)
  exact ((hnd.mul (((hn3.mul hinner).add h20u).add (PolyBound.const 20))).add h40u).add (PolyBound.const 40)

lemma exec_canonDrain {n d : ℕ} (rem acc : List (Fin n)) (pl : List ℕ) (st0 : Stacks NK)
    (hb0 : Bounded n d st0) (hnd : (acc ++ rem).Nodup)
    (hplen : pl.length = n) (hpl : ∀ x : Fin n, pl[x.val]'(by have := x.isLt; omega) = if x ∈ acc then 1 else 0)
    (hbp : st0 R_CAN_BESTPHI = encList (rem.map Fin.val))
    (hfp : st0 R_CAN_FULLPHI = encList (acc.map Fin.val))
    (hplst : st0 R_CAN_PLACED = encList pl)
    (htmp : st0 R_CAN_TMP = unaryNat 1)
    (hlf : st0 R_CAN_LF = [true]) :
    Exec (.loop .whileTrue R_CAN_LF
      (seqs [
        popHeadNat R_CAN_BESTPHI R_CAN_U R_CAN_EQ,
        ifFlag R_CAN_EQ
          (seqs [
            appendTailNat R_CAN_U R_CAN_FULLPHI,
            listSet R_CAN_PLACED R_CAN_U R_CAN_TMP,
            .push R_CAN_LF true
          ])
          .skip
      ])) st0 (fun st1 s1 =>
        (Bounded n d st1 ∧
          st1 R_CAN_FULLPHI = encList ((acc ++ rem).map Fin.val) ∧
          (∃ (pl1 : List ℕ) (hlen : pl1.length = n),
            (∀ x : Fin n, pl1[x.val]'(by have := x.isLt; omega) = if x ∈ acc ++ rem then 1 else 0) ∧
            st1 R_CAN_PLACED = encList pl1) ∧
          st1 R_CAN_IN = st0 R_CAN_IN ∧ st1 R_CAN_CNT1 = st0 R_CAN_CNT1 ∧
          PreservesFrom 56 st0 st1) ∧
        s1 ≤ rem.length * (4 * unitStep n d + 6) + unitStep n d + 6) := by
  let drBody : Prog NK := seqs [
    popHeadNat R_CAN_BESTPHI R_CAN_U R_CAN_EQ,
    ifFlag R_CAN_EQ
      (seqs [
        appendTailNat R_CAN_U R_CAN_FULLPHI,
        listSet R_CAN_PLACED R_CAN_U R_CAN_TMP,
        .push R_CAN_LF true
      ])
      .skip
  ]
  induction rem generalizing acc pl st0 with
  | nil =>
    have hbA : Bounded n d (st0.set R_CAN_LF []) := hb0.set D (by simp)
    have hbody : Exec drBody (st0.set R_CAN_LF []) (fun stB sB =>
        (Bounded n d stB ∧ stB = ((st0.set R_CAN_LF []).set R_CAN_U []).set R_CAN_EQ []) ∧
        sB ≤ unitStep n d + 2) := by
      unfold drBody seqs
      refine Exec.startK ?_
      refine Exec.bindB (b_popHeadNat_nil D D D D D D
        hbA (by simp [hbp])) fun hbA => ?_
      refine Exec.ifFlagK D hbA (b := false) (by simp) fun hbF => ?_
      refine Exec.skipK ⟨hbF, ?_⟩ (by omega)
      funext r; by_cases hr : r = R_CAN_EQ <;> simp [Stacks.set, hr, flagBool]
    rcases hbody with ⟨stB, sB, hbB, ⟨hbB', hstB⟩, hsB⟩
    have hdone := BigStep.loop_empty .whileTrue R_CAN_LF drBody stB (by rw [hstB]; simp)
    have hcomb := BigStep.loop_cont .whileTrue R_CAN_LF drBody st0 true [] stB stB [] [] sB 2 hlf rfl hbB hdone
    refine ⟨stB, 2 + sB + 2, by simpa using hcomb, ⟨hbB', by rw [hstB]; simp [hfp],
      ⟨pl, hplen, by simpa using hpl, by rw [hstB]; simp [hplst]⟩,
      by rw [hstB]; simp, by rw [hstB]; simp,
      by rw [hstB]; exact pf D _ |>.trans (pf D _ |>.trans
        (pf D _))⟩, by simp; omega⟩
  | cons v rem ih =>
    have hbA : Bounded n d (st0.set R_CAN_LF []) := hb0.set D (by simp)
    have hnd_step : (acc ++ [v]).Nodup := by
      have hsub : acc ++ [v] <+: acc ++ (v :: rem) := ⟨rem, by simp⟩
      exact hnd.sublist hsub.sublist
    have hlen_step : (acc ++ [v]).length ≤ n := by simpa using hnd_step.length_le_card
    have hpl_w : listWeight (pl.set v.val 1) ≤ maxStackLen n d := by
      apply listWeight_le_of_len_le _ (by simp [hplen])
      intro z hz; rcases List.mem_iff_getElem.mp hz with ⟨j, hj, rfl⟩
      by_cases hje : j = v.val
      · subst hje; simp; omega
      · rw [List.getElem_set_ne (Ne.symm hje)]
        have hjlt : j < n := by simp [hplen] at hj; exact hj
        have := hpl ⟨j, hjlt⟩; simp only at this; rw [this]; split_ifs <;> omega
    have hbp' : (st0.set R_CAN_LF []) R_CAN_BESTPHI = encList (v.val :: rem.map Fin.val) := by
      simpa using hbp
    have hbody : Exec drBody (st0.set R_CAN_LF []) (fun stB sB =>
        (Bounded n d stB ∧
          stB R_CAN_BESTPHI = encList (rem.map Fin.val) ∧
          stB R_CAN_FULLPHI = encList ((acc ++ [v]).map Fin.val) ∧
          stB R_CAN_PLACED = encList (pl.set v.val 1) ∧
          stB R_CAN_TMP = unaryNat 1 ∧ stB R_CAN_LF = [true] ∧
          stB R_CAN_IN = st0 R_CAN_IN ∧ stB R_CAN_CNT1 = st0 R_CAN_CNT1 ∧
          PreservesFrom 56 st0 stB) ∧
        sB ≤ 4 * unitStep n d + 4) := by
      unfold drBody seqs
      refine Exec.startK ?_
      refine Exec.bindB (b_popHeadNat_cons D D D D D D
        hbA hbp') fun hbA => ?_
      refine Exec.ifFlagK D hbA (b := true) (by simp) fun hbT => ?_
      unfold seqs
      refine Exec.bindB (b_appendTailNat D D D hbT
        (x := v.val) (xs := acc.map Fin.val) (by simp) (by simp [hfp])
        (by rw [← List.map_singleton, ← List.map_append]; exact listWeight_finMap_le _ hlen_step)) fun hbT => ?_
      refine Exec.bindB (b_listSet D D D D D hbT
        (xs := pl) (i := v.val) (v := 1) (by have := v.isLt; omega) (by simp [hplst]) (by simp) (by simp [htmp]) hpl_w) fun hbT => ?_
      refine Exec.lastB (b_push_true R_CAN_LF D hbT (by simp)) (fun hbT => ?_) (by omega)
      exact ⟨hbT, by simp, by simp [List.map_append], by simp, by simp [htmp], by simp,
        by simp, by simp,
        pf D _ |>.trans (pf D _ |>.trans
          (pf D _ |>.trans (pf D _ |>.trans
          (pf D _ |>.trans (pf D _ |>.trans
          (pf D _ |>.trans (pf D _)))))))⟩
    rcases hbody with ⟨stB, sB, hbB, ⟨hbB', hbpB, hfpB, hplB, htmpB, hlfB, hinB, hc1B, hprB⟩, hsB⟩
    have hnd_next : ((acc ++ [v]) ++ rem).Nodup := by simpa [List.append_assoc] using hnd
    rcases ih (acc ++ [v]) (pl.set v.val 1) stB hbB' hnd_next (by simp [hplen])
      (fun x => by
        by_cases hxv : x = v
        · subst hxv; simp
        · rw [List.getElem_set_ne (fun h => hxv (Fin.ext h.symm)), hpl x]; simp [hxv])
      hbpB hfpB hplB htmpB hlfB with
      ⟨stC, sC, hbC, ⟨hbC', hfpC, ⟨pl1, hpl1len, hpl1, hstpl1⟩, hinC, hc1C, hprC⟩, hsC⟩
    have hcomb := BigStep.loop_cont .whileTrue R_CAN_LF drBody st0 true [] stB stC [] [] sB sC hlf rfl hbB hbC
    refine ⟨stC, 2 + sB + sC, by simpa using hcomb, ⟨hbC', by simpa [List.append_assoc] using hfpC,
      ⟨pl1, hpl1len, fun x => by simpa [List.append_assoc] using hpl1 x, hstpl1⟩,
      hinC.trans hinB, hc1C.trans hc1B, hprB.trans hprC⟩, ?_⟩
    simp only [List.length_cons, add_mul, one_mul]; omega

lemma exec_canonSelect {n d : ℕ} (s : PermTuple n d) (acc : List (Fin n)) (pl : List ℕ) (st0 : Stacks NK)
    (hb0 : Bounded n d st0)
    (hn0 : st0 R_N = unaryNat n) (hd0 : st0 R_D = unaryNat d) (hs0 : st0 R_CAN_IN = encList (flatOfTuple s))
    (hfp0 : st0 R_CAN_FULLPHI = encList (acc.map Fin.val))
    (hplen : pl.length = n) (hpl : ∀ x : Fin n, pl[x.val]'(by have := x.isLt; omega) = if x ∈ acc then 1 else 0)
    (hplst : st0 R_CAN_PLACED = encList pl)
    (hhas0 : st0 R_CAN_HASBEST = flagBool false)
    (hr0 : st0 R_CAN_R = unaryNat 0) (hcnt2 : st0 R_CAN_CNT2 = unaryNat n) :
    Exec (.loop .whileFalse R_CAN_CNT2 canonTryRoot) st0 (fun st1 s1 =>
      (Bounded n d st1 ∧
        st1 R_CAN_IN = encList (flatOfTuple s) ∧
        st1 R_CAN_FULLPHI = encList (acc.map Fin.val) ∧
        st1 R_CAN_PLACED = encList pl ∧
        st1 R_CAN_CNT1 = st0 R_CAN_CNT1 ∧
        st1 R_CAN_HASBEST = flagBool (selectBestRoot s acc).isSome ∧
        (∀ b : Fin n, selectBestRoot s acc = some b →
          st1 R_CAN_BESTPHI = encList ((bfsOrder s b).map Fin.val)) ∧
        PreservesFrom 56 st0 st1) ∧
      s1 ≤ n * (bfsStep n d + 10 * unitStep n d + 10) + 2) := by
  let Inv : ℕ → Stacks NK → Prop := fun k stX =>
    k ≤ n ∧
    let rIdx := n - k
    let best := ((List.finRange n).take rIdx).foldl (selectStep s acc) none
    stX R_N = unaryNat n ∧ stX R_D = unaryNat d ∧ stX R_CAN_IN = encList (flatOfTuple s) ∧
    stX R_CAN_FULLPHI = encList (acc.map Fin.val) ∧ stX R_CAN_PLACED = encList pl ∧
    stX R_CAN_R = unaryNat rIdx ∧ stX R_CAN_CNT1 = st0 R_CAN_CNT1 ∧
    stX R_CAN_HASBEST = flagBool best.isSome ∧
    (∀ b : Fin n, best = some b →
      stX R_CAN_BESTR = unaryNat b.val ∧
      stX R_CAN_BESTKEY = encList (bfsKey s b) ∧
      stX R_CAN_BESTPHI = encList ((bfsOrder s b).map Fin.val)) ∧
    PreservesFrom 56 st0 stX
  have hloop := Exec.forLoopB' R_CAN_CNT2 D canonTryRoot Inv (bfsStep n d + 10 * unitStep n d + 8)
    (by
      intro k stX v ⟨hk, h1, h2, h3, h4, h5, h6, h7, h8, h9, hpr⟩
      exact ⟨hk, by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5],
        by simp [h6], by simp [h7], by simp [h8],
        fun b hb => let ⟨ha, hb', hc⟩ := h9 b hb; ⟨by simp [ha], by simp [hb'], by simp [hc]⟩,
        hpr.trans (PreservesFrom.set D v)⟩)
    (by
      intro k stX hbX ⟨hk, hnX, hdX, hsX, hfpX, hplX, hrX, hc1X, hhasX, hbestX, hprX⟩ hcntX
      set rIdx := n - (k + 1)
      have hr_lt : rIdx < n := by omega
      set r : Fin n := ⟨rIdx, hr_lt⟩
      set best := ((List.finRange n).take rIdx).foldl (selectStep s acc) none
      have hsucc : n - k = rIdx + 1 := by omega
      have hnext_best : ((List.finRange n).take (rIdx + 1)).foldl (selectStep s acc) none =
          selectStep s acc best r := by
        rw [finRange_take_succ rIdx hr_lt, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hpl_le : pl[rIdx]'(by omega) ≤ 1 := by
        have := hpl r; simp only [r] at this; rw [this]; split_ifs <;> omega
      unfold canonTryRoot seqs
      refine Exec.startK ?_
      refine Exec.bindB (b_listGet D D D D D D
        hbX (by omega : rIdx < pl.length) hplX hrX) fun hbX => ?_
      let best' := selectStep s acc best r
      have hzero := exec_ifZero (k := R_CAN_TMP)
        (pZero := seqs [
          copyNat R_CAN_R R_BFS_ROOT,
          bfsProg,
          ifFlag R_CAN_HASBEST
            (seqs [
              setFlag R_CAN_HASBEST true,
              cmpList R_BFS_KEY R_CAN_BESTKEY R_CAN_EQ R_CAN_LT,
              ifFlag R_CAN_LT
                (seqs [
                  copyNat R_CAN_R R_CAN_BESTR,
                  copyList R_BFS_KEY R_CAN_BESTKEY,
                  copyList R_BFS_PHI R_CAN_BESTPHI
                ])
                .skip
            ])
            (seqs [
              setFlag R_CAN_HASBEST true,
              copyNat R_CAN_R R_CAN_BESTR,
              copyList R_BFS_KEY R_CAN_BESTKEY,
              copyList R_BFS_PHI R_CAN_BESTPHI
            ])
        ])
        D hbX hpl_le (by simp)
        (P := fun stY =>
          Bounded n d stY ∧
          stY R_N = unaryNat n ∧ stY R_D = unaryNat d ∧ stY R_CAN_IN = encList (flatOfTuple s) ∧
          stY R_CAN_FULLPHI = encList (acc.map Fin.val) ∧ stY R_CAN_PLACED = encList pl ∧
          stY R_CAN_R = unaryNat rIdx ∧ stY R_CAN_CNT1 = st0 R_CAN_CNT1 ∧
          stY R_CAN_CNT2 = unaryNat k ∧ stY R_CAN_HASBEST = flagBool best'.isSome ∧
          (∀ b : Fin n, best' = some b →
            stY R_CAN_BESTR = unaryNat b.val ∧
            stY R_CAN_BESTKEY = encList (bfsKey s b) ∧
            stY R_CAN_BESTPHI = encList ((bfsOrder s b).map Fin.val)) ∧
          PreservesFrom 56 st0 stY)
        (B := bfsStep n d + 8 * unitStep n d + 6)
        (fun hbZ => by
          by_cases hmem : r ∈ acc
          · have hpl1 : pl[rIdx]'(by omega) ≠ 0 := by have := hpl r; simp only [r, hmem, ↓reduceIte] at this; omega
            rw [if_neg hpl1]
            refine Exec.skip ⟨?_, by omega⟩
            have hsel : best' = best := by simp [best', selectStep, hmem]
            refine ⟨hbZ, by simp [hnX], by simp [hdX], by simp [hsX], by simp [hfpX], by simp [hplX],
              by simp [hrX], by simp [hc1X], by simp [hcntX], by simp [hsel, hhasX],
              fun b hb => by
                rw [hsel] at hb
                rcases hbestX b hb with ⟨h1, h2, h3⟩
                exact ⟨by simp [h1], by simp [h2], by simp [h3]⟩,
              hprX.trans (pf D _ |>.trans (pf D _))⟩
          · have hpl0 : pl[rIdx]'(by omega) = 0 := by have := hpl r; simpa [r, hmem] using this
            rw [if_pos hpl0]
            unfold seqs
            refine Exec.startK ?_
            refine Exec.bindB (b_copyNat D D D hbZ (x := rIdx) (by simp [hrX])) fun hbZ => ?_
            refine Exec.bindG (exec_bfsProg s r hbZ (by simp [hnX]) (by simp [hdX]) (by simp [hsX]) (by simp [r])) ?_
            rintro stB ⟨hbB, hphiB, hkeyB, hprB⟩
            have hprB37 := hprB
            have hnB : stB R_N = unaryNat n := by rw [hprB37 R_N D]; simp [hnX]
            have hdB : stB R_D = unaryNat d := by rw [hprB37 R_D D]; simp [hdX]
            have hsB : stB R_CAN_IN = encList (flatOfTuple s) := by rw [hprB37 R_CAN_IN D]; simp [hsX]
            have hfpB : stB R_CAN_FULLPHI = encList (acc.map Fin.val) := by rw [hprB37 R_CAN_FULLPHI D]; simp [hfpX]
            have hplB : stB R_CAN_PLACED = encList pl := by rw [hprB37 R_CAN_PLACED D]; simp [hplX]
            have hrB : stB R_CAN_R = unaryNat rIdx := by rw [hprB37 R_CAN_R D]; simp [hrX]
            have hc1B : stB R_CAN_CNT1 = st0 R_CAN_CNT1 := by rw [hprB37 R_CAN_CNT1 D]; simp [hc1X]
            have hcntB : stB R_CAN_CNT2 = unaryNat k := by rw [hprB37 R_CAN_CNT2 D]; simp [hcntX]
            have hhasB : stB R_CAN_HASBEST = flagBool best.isSome := by rw [hprB37 R_CAN_HASBEST D]; simp [hhasX]
            have hprXB : PreservesFrom 56 st0 stB :=
              hprX.trans (pf D _ |>.trans (pf D _ |>.trans
                (pf D _ |>.trans (hprB37.mono D))))
            refine Exec.ifFlagK D hbB hhasB fun hbF => ?_
            cases hbest_eq : best with
            | none =>
              simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
              unfold seqs
              refine Exec.bindB (b_setFlag R_CAN_HASBEST D true hbF) fun hbF => ?_
              refine Exec.bindB (b_copyNat D D D hbF (x := rIdx) (by simp [hrB])) fun hbF => ?_
              refine Exec.bindB (b_copyList D D D hbF (xs := bfsKey s r) (by simp [hkeyB])) fun hbF => ?_
              refine Exec.lastB (b_copyList D D D hbF (xs := (bfsOrder s r).map Fin.val) (by simp [hphiB]))
                (fun hbF => ?_) (by omega)
              have hsel : best' = some r := by simp [best', selectStep, hmem, hbest_eq]
              exact ⟨hbF, by simp [hnB], by simp [hdB], by simp [hsB], by simp [hfpB], by simp [hplB],
                by simp [hrB], by simp [hc1B], by simp [hcntB], by simp [hsel],
                fun b hb => by
                  rw [hsel] at hb; injection hb with hbr; subst hbr
                  exact ⟨by simp [r], by simp, by simp⟩,
                hprXB.trans (pf D _ |>.trans (pf D _ |>.trans
                  (pf D _ |>.trans (pf D _ |>.trans
                  (pf D _)))))⟩
            | some b0 =>
              simp only [Option.isSome_some, ↓reduceIte]
              rcases hbestX b0 hbest_eq with ⟨hbr0, hbk0, hbp0⟩
              have hbr0B : stB R_CAN_BESTR = unaryNat b0.val := by rw [hprB37 R_CAN_BESTR D]; simp [hbr0]
              have hbk0B : stB R_CAN_BESTKEY = encList (bfsKey s b0) := by rw [hprB37 R_CAN_BESTKEY D]; simp [hbk0]
              have hbp0B : stB R_CAN_BESTPHI = encList ((bfsOrder s b0).map Fin.val) := by rw [hprB37 R_CAN_BESTPHI D]; simp [hbp0]
              unfold seqs
              refine Exec.bindB (b_setFlag R_CAN_HASBEST D true hbF) fun hbF => ?_
              refine Exec.bindB (b_cmpList D D D D D D
                D D D D hbF (xs := bfsKey s r) (ys := bfsKey s b0)
                (by simp [hkeyB]) (by simp [hbk0B])) fun hbF => ?_
              refine Exec.ifFlagK D hbF (b := listLt (bfsKey s r) (bfsKey s b0)) (by simp) fun hbL => ?_
              cases hlt : listLt (bfsKey s r) (bfsKey s b0) with
              | true =>
                rw [hlt] at hbL
                simp only [↓reduceIte]
                unfold seqs
                refine Exec.bindB (b_copyNat D D D hbL (x := rIdx) (by simp [hrB])) fun hbL => ?_
                refine Exec.bindB (b_copyList D D D hbL (xs := bfsKey s r) (by simp [hkeyB])) fun hbL => ?_
                refine Exec.lastB (b_copyList D D D hbL (xs := (bfsOrder s r).map Fin.val) (by simp [hphiB]))
                  (fun hbL => ?_) (by omega)
                have hsel : best' = some r := by simp [best', selectStep, hmem, hbest_eq, hlt]
                exact ⟨hbL, by simp [hnB], by simp [hdB], by simp [hsB], by simp [hfpB], by simp [hplB],
                  by simp [hrB], by simp [hc1B], by simp [hcntB], by simp [hsel],
                  fun b hb => by
                    rw [hsel] at hb; injection hb with hbr; subst hbr
                    exact ⟨by simp [r], by simp, by simp⟩,
                  hprXB.trans (pf D _ |>.trans (pf D _ |>.trans
                    (pf D _ |>.trans (pf D _ |>.trans
                    (pf D _ |>.trans (pf D _ |>.trans
                    (pf D _ |>.trans (pf D _))))))))⟩
              | false =>
                rw [hlt] at hbL
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hsel : best' = some b0 := by simp [best', selectStep, hmem, hbest_eq, hlt]
                exact Exec.skipK ⟨hbL, by simp [hnB], by simp [hdB], by simp [hsB], by simp [hfpB], by simp [hplB],
                  by simp [hrB], by simp [hc1B], by simp [hcntB], by simp [hsel],
                  fun b hb => by
                    rw [hsel] at hb; injection hb with hbb; subst hbb
                    exact ⟨by simp [hbr0B], by simp [hbk0B], by simp [hbp0B]⟩,
                  hprXB.trans (pf D _ |>.trans (pf D _ |>.trans
                    (pf D _ |>.trans (pf D _ |>.trans
                    (pf D _)))))⟩ (by omega))
      refine Exec.bindG hzero ?_
      rintro stY ⟨hbY, hnY, hdY, hsY, hfpY, hplY, hrY, hc1Y, hcntY, hhasY, hbestY, hprY⟩
      refine Exec.lastB (b_incNat R_CAN_R D hbY hrY (nat_le_maxStackLen n d _ (by omega)))
        (fun hbY => ?_) (by omega)
      exact ⟨hbY, ⟨by omega, by simp [hnY], by simp [hdY], by simp [hsY], by simp [hfpY], by simp [hplY],
        by simp [hsucc], by simp [hc1Y], by simpa [hsucc, hnext_best] using hhasY,
        fun b hb => by
          rw [hsucc, hnext_best] at hb
          rcases hbestY b hb with ⟨h1, h2, h3⟩
          exact ⟨by simp [h1], by simp [h2], by simp [h3]⟩,
        hprY.trans (pf D _)⟩, by simp [hcntY]⟩)
    n st0 hb0 ⟨le_rfl, hn0, hd0, hs0, hfp0, hplst, by simp [hr0], rfl, by simp [hhas0],
      fun b hb => by simp at hb, PreservesFrom.refl 56 st0⟩ hcnt2
  refine Exec.weaken hloop ?_ (Nat.add_le_add_right (Nat.mul_le_mul_left n (by omega)) 2)
  rintro st1 ⟨hb1, ⟨_, _, _, hs1, hfp1, hpl1, _, hc1, hhas1, hbest1, hpr1⟩, _⟩
  simp only [Nat.sub_zero] at hhas1 hbest1
  have htake : (List.finRange n).take n = List.finRange n := List.take_of_length_le (by simp)
  have hsel : ((List.finRange n).take n).foldl (selectStep s acc) none = selectBestRoot s acc := by
    rw [htake]; rfl
  rw [hsel] at hhas1 hbest1
  exact ⟨hb1, hs1, hfp1, hpl1, hc1, hhas1, fun b hb => (hbest1 b hb).2.2, hpr1⟩

lemma canonStep_bound (n d U B : ℕ) :
    0 + U + U + U + (n * ((n + 1) * (B + 16 * U + 18) + 12 * U + 12 + 2) + 2) +
    U + U + U + (n * (3 * U + 2) + 2) +
    U + U + U + (d * (n * (7 * U + 2) + 2 + 3 * U + 2) + 2) + U + U ≤
    (n + d + 2) * ((n + 3) * (B + 20 * U + 20) + 20 * U + 20) + 40 * U + 40 := by
  have hM1 : (n + 1) * (B + 16 * U + 18) + 12 * U + 12 + 2 ≤ (n + 3) * (B + 20 * U + 20) + 20 * U + 20 := by
    have := Nat.mul_le_mul (show n + 1 ≤ n + 3 by omega) (show B + 16 * U + 18 ≤ B + 20 * U + 20 by omega); omega
  have hM2 : n * (7 * U + 2) + 2 + 3 * U + 2 ≤ (n + 3) * (B + 20 * U + 20) + 20 * U + 20 := by
    have := Nat.mul_le_mul (show n ≤ n + 3 by omega) (show 7 * U + 2 ≤ B + 20 * U + 20 by omega); omega
  have hM3 : n * (3 * U + 2) ≤ (n + 3) * (B + 20 * U + 20) + 20 * U + 20 := by
    have := Nat.mul_le_mul (show n ≤ n + 3 by omega) (show 3 * U + 2 ≤ B + 20 * U + 20 by omega); omega
  have h1 := Nat.mul_le_mul_left n hM1
  have h2 := Nat.mul_le_mul_left d hM2
  have h3 : (n + d + 2) * ((n + 3) * (B + 20 * U + 20) + 20 * U + 20) =
      n * ((n + 3) * (B + 20 * U + 20) + 20 * U + 20) +
      d * ((n + 3) * (B + 20 * U + 20) + 20 * U + 20) +
      2 * ((n + 3) * (B + 20 * U + 20) + 20 * U + 20) := by ring
  omega

set_option maxRecDepth 20000 in
lemma exec_canonProg {n d : ℕ} (s : PermTuple n d) {st : Stacks NK}
    (hb : Bounded n d st)
    (hn : st R_N = unaryNat n) (hd : st R_D = unaryNat d)
    (hs : st R_CAN_IN = encList (flatOfTuple s)) :
    Exec canonProg st (fun st' steps =>
      (Bounded n d st' ∧
        st' R_CAN_OUT = encList (flatOfTuple (canonTuple s)) ∧
        PreservesFrom 56 st st') ∧
      steps ≤ canonStep n d) := by
  unfold canonProg seqs
  refine Exec.startK ?_
  refine Exec.bindB (b_makeZeroList D D hb hn) fun hb => ?_
  refine Exec.bindB (b_clear R_CAN_FULLPHI D hb) fun hb => ?_
  refine Exec.bindB (b_copyNat D D D hb (x := n) (by simp [hn])) fun hb => ?_
  let Inv1 : ℕ → Stacks NK → Prop := fun k stX =>
    ∃ acc : List (Fin n),
      acc.Nodup ∧ CompClosed s acc ∧
      canonPhiAux s k acc = canonPhi s ∧
      stX R_N = unaryNat n ∧ stX R_D = unaryNat d ∧ stX R_CAN_IN = encList (flatOfTuple s) ∧
      stX R_CAN_FULLPHI = encList (acc.map Fin.val) ∧
      (∃ (pl : List ℕ) (hlen : pl.length = n),
        (∀ x : Fin n, pl[x.val]'(by have := x.isLt; omega) = if x ∈ acc then 1 else 0) ∧
        stX R_CAN_PLACED = encList pl) ∧
      PreservesFrom 56 st stX
  have hP1 := Exec.forLoopB' R_CAN_CNT1 D
    (seqs [
      setFlag R_CAN_HASBEST false,
      clear R_CAN_R,
      copyNat R_N R_CAN_CNT2,
      .loop .whileFalse R_CAN_CNT2 canonTryRoot,
      ifFlag R_CAN_HASBEST canonAppendBestPhi .skip
    ])
    Inv1 ((n + 1) * (bfsStep n d + 16 * unitStep n d + 18) + 12 * unitStep n d + 12)
    (by
      intro k stX v ⟨acc, hnd, hcl, haux, h1, h2, h3, h4, ⟨pl, hplen, hpl, hstpl⟩, hpr⟩
      exact ⟨acc, hnd, hcl, haux, by simp [h1], by simp [h2], by simp [h3], by simp [h4],
        ⟨pl, hplen, hpl, by simp [hstpl]⟩, hpr.trans (PreservesFrom.set D v)⟩)
    (by
      intro k stX hbX ⟨acc, hnd, hcl, haux, hnX, hdX, hsX, hfpX, ⟨pl, hplen, hpl, hstpl⟩, hprX⟩ hcntX
      unfold seqs
      refine Exec.startK ?_
      refine Exec.bindB (b_setFlag R_CAN_HASBEST D false hbX) fun hbX => ?_
      refine Exec.bindB (b_clear R_CAN_R D hbX) fun hbX => ?_
      refine Exec.bindB (b_copyNat D D D hbX (x := n) (by simp [hnX])) fun hbX => ?_
      refine Exec.bindG (exec_canonSelect s acc pl _ hbX (by simp [hnX]) (by simp [hdX]) (by simp [hsX])
        (by simp [hfpX]) hplen hpl (by simp [hstpl]) (by simp) (by simp) (by simp)) ?_
      rintro stS ⟨hbS, hsS, hfpS, hplS, hc1S, hhasS, hbestS, hprS⟩
      have hnS : stS R_N = unaryNat n := by rw [hprS R_N D]; simp [hnX]
      have hdS : stS R_D = unaryNat d := by rw [hprS R_D D]; simp [hdX]
      have hprXS : PreservesFrom 56 st stS :=
        hprX.trans (pf D _ |>.trans (pf D _ |>.trans
          (pf D _ |>.trans hprS)))
      refine Exec.ifFlagK D hbS hhasS fun hbF => ?_
      cases hsel : selectBestRoot s acc with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        have haux' : canonPhiAux s k acc = canonPhi s := by
          unfold canonPhiAux at haux; rw [hsel] at haux
          cases k with
          | zero => exact haux
          | succ k => unfold canonPhiAux; rw [hsel]; exact haux
        refine Exec.skipK ⟨hbF, ⟨acc, hnd, hcl, haux', by simp [hnS], by simp [hdS], by simp [hsS],
          by simp [hfpS], ⟨pl, hplen, hpl, by simp [hplS]⟩,
          hprXS.trans (pf D _)⟩, by simpa [hcntX] using hc1S⟩ ?_
        have hle := Nat.mul_le_mul (show n ≤ n + 1 by omega)
          (show bfsStep n d + 10 * unitStep n d + 10 ≤ bfsStep n d + 16 * unitStep n d + 18 by omega)
        omega
      | some b =>
        simp only [Option.isSome_some, ↓reduceIte]
        have hbpS : stS R_CAN_BESTPHI = encList ((bfsOrder s b).map Fin.val) := hbestS b hsel
        have hb_not : b ∉ acc := (selectBestRoot_some s acc hsel).1
        have hdisj : ∀ x ∈ acc, ∀ y ∈ bfsOrder s b, x ≠ y := by
          intro x hx y hy hxy; subst hxy
          exact hb_not (hcl x hx b (sameComp_symm s hy))
        have hnd' : (acc ++ bfsOrder s b).Nodup :=
          List.nodup_append.mpr ⟨hnd, bfsOrder_nodup s b, hdisj⟩
        have hcl' : CompClosed s (acc ++ bfsOrder s b) := by
          intro u hu v huv
          rcases List.mem_append.mp hu with hu1 | hu2
          · exact List.mem_append_left _ (hcl u hu1 v huv)
          · exact List.mem_append_right _ (sameComp_trans s hu2 huv)
        have hbfs_len : (bfsOrder s b).length ≤ n := by
          simpa using (bfsOrder_nodup s b).length_le_card
        unfold canonAppendBestPhi seqs
        refine Exec.bindB (b_clear R_CAN_TMP D hbF) fun hbF => ?_
        refine Exec.bindB (b_incNat R_CAN_TMP D hbF (x := 0) (by simp)
          (nat_le_maxStackLen n d 1 (by omega))) fun hbF => ?_
        refine Exec.bindB (b_clear R_CAN_LF D hbF) fun hbF => ?_
        refine Exec.bindB (b_push_true R_CAN_LF D hbF (by simp)) fun hbF => ?_
        refine Exec.lastG (exec_canonDrain (bfsOrder s b) acc pl _ hbF hnd' hplen hpl
          (by simp [hbpS]) (by simp [hfpS]) (by simp [hplS]) (by simp) (by simp)) ?_ ?_
        · rintro stD ⟨hbD, hfpD, hplD, hinD, hc1D, hprD⟩
          have haux' : canonPhiAux s k (acc ++ bfsOrder s b) = canonPhi s := by
            unfold canonPhiAux at haux; rw [hsel] at haux; exact haux
          exact ⟨hbD, ⟨acc ++ bfsOrder s b, hnd', hcl', haux',
            by rw [hprD R_N D]; simp [hnS],
            by rw [hprD R_D D]; simp [hdS],
            by simpa [hsS] using hinD, hfpD, hplD,
            hprXS.trans (pf D _ |>.trans (pf D _ |>.trans
              (pf D _ |>.trans (pf D _ |>.trans
              (pf D _ |>.trans hprD)))))⟩,
            by simpa [hcntX, hc1S] using hc1D⟩
        · have hmul : (bfsOrder s b).length * (4 * unitStep n d + 6) ≤ n * (4 * unitStep n d + 6) :=
            Nat.mul_le_mul_right _ hbfs_len
          have h1 : n * (bfsStep n d + 10 * unitStep n d + 10) + n * (4 * unitStep n d + 6) =
              n * (bfsStep n d + 14 * unitStep n d + 16) := by ring
          have h2 : n * (bfsStep n d + 14 * unitStep n d + 16) ≤
              (n + 1) * (bfsStep n d + 16 * unitStep n d + 18) :=
            Nat.mul_le_mul (show n ≤ n + 1 by omega) (by omega)
          omega)
    n _ hb ⟨[], List.nodup_nil, fun _ h => by simp at h, rfl, by simp [hn], by simp [hd], by simp [hs],
      by simp, ⟨List.replicate n 0, by simp, fun x => by simp, by simp⟩,
      pf D _ |>.trans (pf D _ |>.trans
        (pf D _))⟩ (by simp)
  refine Exec.bindG hP1 ?_
  rintro st1 ⟨hb1, ⟨acc, _, _, haux0, hn1, hd1, hs1, hfp1, _, hpr1⟩, _⟩
  have hacc_eq : acc = canonPhi s := haux0
  subst hacc_eq
  have hphi_nd := canonPhi_nodup s
  have hphi_len := canonPhi_length s
  refine Exec.bindB (b_makeZeroList D D hb1 hn1) fun hb1 => ?_
  refine Exec.bindB (b_clear R_CAN_R D hb1) fun hb1 => ?_
  refine Exec.bindB (b_copyNat D D D hb1 (x := n) (by simp [hn1])) fun hb1 => ?_
  let Inv2 : ℕ → Stacks NK → Prop := fun k stX =>
    k ≤ n ∧
    let idx := n - k
    stX R_N = unaryNat n ∧ stX R_D = unaryNat d ∧ stX R_CAN_IN = encList (flatOfTuple s) ∧
    stX R_CAN_FULLPHI = encList ((canonPhi s).map Fin.val) ∧ stX R_CAN_R = unaryNat idx ∧
    (∃ (inv : List ℕ) (hlen : inv.length = n), (∀ x ∈ inv, x ≤ n) ∧
      (∀ (j : ℕ) (hj : j < idx),
        inv[((canonPhi s)[j]'(by omega)).val]'(by have := ((canonPhi s)[j]'(by omega)).isLt; omega) = j) ∧
      stX R_CAN_INVFULL = encList inv) ∧
    PreservesFrom 56 st stX
  have hP2 := Exec.forLoopB' R_CAN_CNT1 D
    (seqs [listGet R_CAN_FULLPHI R_CAN_R R_CAN_U, listSet R_CAN_INVFULL R_CAN_U R_CAN_R, incNat R_CAN_R])
    Inv2 (3 * unitStep n d)
    (by
      intro k stX v ⟨hk, h1, h2, h3, h4, h5, ⟨inv, hl, hv, hmap, hsti⟩, hpr⟩
      exact ⟨hk, by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5],
        ⟨inv, hl, hv, hmap, by simp [hsti]⟩, hpr.trans (PreservesFrom.set D v)⟩)
    (by
      intro k stX hbX ⟨hk, hnX, hdX, hsX, hfpX, hrX, ⟨inv, hl, hv, hmap, hsti⟩, hprX⟩ hcntX
      set idx := n - (k + 1)
      have hidx_lt : idx < n := by omega
      set u : Fin n := (canonPhi s)[idx]'(by omega)
      unfold seqs
      refine Exec.startK ?_
      refine Exec.bindB (b_listGet D D D D D D
        hbX (by simp [hphi_len]; exact hidx_lt) hfpX hrX) fun hbX => ?_
      have hinv_w : listWeight (inv.set u.val idx) ≤ maxStackLen n d := by
        apply listWeight_le_of_len_le _ (by simp [hl])
        intro z hz; rcases List.mem_iff_getElem.mp hz with ⟨j, hj, rfl⟩
        by_cases hje : j = u.val
        · subst hje; simp; omega
        · rw [List.getElem_set_ne (Ne.symm hje)]; exact hv _ (List.getElem_mem _)
      refine Exec.bindB (b_listSet D D D D D hbX
        (xs := inv) (i := u.val) (v := idx) (by have := u.isLt; omega) (by simp [hsti]) (by simp [u]) (by simp [hrX]) hinv_w) fun hbX => ?_
      refine Exec.lastB (b_incNat R_CAN_R D hbX (x := idx) (by simp [hrX])
        (nat_le_maxStackLen n d _ (by omega))) (fun hbX => ?_) (by omega)
      have hsucc : n - k = idx + 1 := by omega
      exact ⟨hbX, ⟨by omega, by simp [hnX], by simp [hdX], by simp [hsX], by simp [hfpX],
        by simp [hsucc], ⟨inv.set u.val idx, by simp [hl], fun z hz => by
          rcases List.mem_iff_getElem.mp hz with ⟨j, hj, rfl⟩
          by_cases hje : j = u.val
          · subst hje; simp; omega
          · rw [List.getElem_set_ne (Ne.symm hje)]; exact hv _ (List.getElem_mem _),
        fun j hj => by
          by_cases hje : j = idx
          · subst hje; simp [u]
          · have hjlt : j < idx := by omega
            have hne : u.val ≠ ((canonPhi s)[j]'(by omega)).val := by
              intro heq
              have hfin : (canonPhi s)[idx]'(by omega) = (canonPhi s)[j]'(by omega) := Fin.ext heq
              have := (List.Nodup.getElem_inj_iff hphi_nd).mp hfin
              omega
            rw [List.getElem_set_ne hne]; exact hmap j hjlt,
        by simp⟩,
        hprX.trans (pf D _ |>.trans (pf D _ |>.trans
          (pf D _)))⟩, by simp [hcntX]⟩)
    n _ hb1 ⟨le_rfl, by simp [hn1], by simp [hd1], by simp [hs1], by simp [hfp1], by simp,
      ⟨List.replicate n 0, by simp, fun z hz => by simp at hz; omega, fun _ hj => by omega, by simp⟩,
      hpr1.trans (pf D _ |>.trans (pf D _ |>.trans
        (pf D _)))⟩ (by simp)
  refine Exec.bindG hP2 ?_
  rintro st2 ⟨hb2, ⟨_, hn2, hd2, hs2, hfp2, _, ⟨inv, hinv_len, _, hinv_map, hsti2⟩, hpr2⟩, _⟩
  have hinv_idxOf : ∀ w : Fin n, inv[w.val]'(by have := w.isLt; omega) = (canonPhi s).idxOf w := by
    intro w
    have hw_mem : w ∈ canonPhi s := by
      have hcard : (canonPhi s).toFinset.card = n := by
        rw [List.toFinset_card_of_nodup hphi_nd, hphi_len]
      have huniv : (canonPhi s).toFinset = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa using hcard)
      have : w ∈ (canonPhi s).toFinset := by rw [huniv]; exact Finset.mem_univ w
      exact List.mem_toFinset.mp this
    have hlt : (canonPhi s).idxOf w < n := by
      have := List.idxOf_lt_length_of_mem hw_mem; omega
    have hget : (canonPhi s)[(canonPhi s).idxOf w]'(by omega) = w := List.getElem_idxOf (by omega)
    have := hinv_map ((canonPhi s).idxOf w) (by omega)
    simpa [hget] using this
  let rowOf : Fin d → List ℕ := fun i => (List.finRange n).map fun idx => ((canonTuple s) i idx).val
  have hflat_eq : flatOfTuple (canonTuple s) = (List.finRange d).flatMap rowOf := rfl
  refine Exec.bindB (b_clear R_CAN_PLACED D hb2) fun hb2 => ?_
  refine Exec.bindB (b_clear R_CAN_BESTR D hb2) fun hb2 => ?_
  refine Exec.bindB (b_copyNat D D D hb2 (x := d) (by simp [hd2])) fun hb2 => ?_
  let Inv3 : ℕ → Stacks NK → Prop := fun k stX =>
    k ≤ d ∧
    let i := d - k
    stX R_N = unaryNat n ∧ stX R_D = unaryNat d ∧ stX R_CAN_IN = encList (flatOfTuple s) ∧
    stX R_CAN_FULLPHI = encList ((canonPhi s).map Fin.val) ∧ stX R_CAN_INVFULL = encList inv ∧
    stX R_CAN_BESTR = unaryNat i ∧
    stX R_CAN_PLACED = encList (((List.finRange d).take i).flatMap rowOf).reverse ∧
    PreservesFrom 56 st stX
  have hP3 := Exec.forLoopB' R_CAN_CNT1 D
    (seqs [clear R_CAN_R, copyNat R_N R_CAN_CNT2, .loop .whileFalse R_CAN_CNT2 canonOutInner, incNat R_CAN_BESTR])
    Inv3 (n * (7 * unitStep n d + 2) + 2 + 3 * unitStep n d)
    (by
      intro k stX v ⟨hk, h1, h2, h3, h4, h5, h6, h7, hpr⟩
      exact ⟨hk, by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5],
        by simp [h6], by simp [h7], hpr.trans (PreservesFrom.set D v)⟩)
    (by
      intro k stX hbX ⟨hk, hnX, hdX, hsX, hfpX, hinvX, hiX, hplX, hprX⟩ hcntX
      set i := d - (k + 1)
      have hi_lt : i < d := by omega
      set pref := ((List.finRange d).take i).flatMap rowOf
      unfold seqs
      refine Exec.startK ?_
      refine Exec.bindB (b_clear R_CAN_R D hbX) fun hbX => ?_
      refine Exec.bindB (b_copyNat D D D hbX (x := n) (by simp [hnX])) fun hbX => ?_
      let Inv3In : ℕ → Stacks NK → Prop := fun j stY =>
        j ≤ n ∧
        let idx := n - j
        stY R_N = unaryNat n ∧ stY R_D = unaryNat d ∧ stY R_CAN_IN = encList (flatOfTuple s) ∧
        stY R_CAN_FULLPHI = encList ((canonPhi s).map Fin.val) ∧ stY R_CAN_INVFULL = encList inv ∧
        stY R_CAN_BESTR = unaryNat i ∧ stY R_CAN_R = unaryNat idx ∧
        stY R_CAN_PLACED = encList (pref ++ (rowOf ⟨i, hi_lt⟩).take idx).reverse ∧
        stY R_CAN_CNT1 = unaryNat k ∧ PreservesFrom 56 st stY
      have hIn := Exec.forLoopB' R_CAN_CNT2 D canonOutInner Inv3In (7 * unitStep n d)
        (by
          intro j stY v ⟨hj, h1, h2, h3, h4, h5, h6, h7, h8, hc1, hpr⟩
          exact ⟨hj, by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5],
            by simp [h6], by simp [h7], by simp [h8], by simp [hc1], hpr.trans (PreservesFrom.set D v)⟩)
        (by
          intro j stY hbY ⟨hj, hnY, hdY, hsY, hfpY, hinvY, hiY, hrY, hplY, hc1Y, hprY⟩ hcntY
          set idx := n - (j + 1)
          have hidx_lt : idx < n := by omega
          set u : Fin n := (canonPhi s)[idx]'(by omega)
          set v : Fin n := s ⟨i, hi_lt⟩ u
          have hflat_idx : i * n + u.val < (flatOfTuple s).length := by
            rw [flatOfTuple_length]
            have h1 : (i + 1) * n ≤ d * n := Nat.mul_le_mul_right n hi_lt
            rw [add_mul, one_mul] at h1; omega
          have hflat_get : (flatOfTuple s)[i * n + u.val]'hflat_idx = v.val :=
            flatOfTuple_getElem s ⟨i, hi_lt⟩ u
          have hval_eq : inv[v.val]'(by have := v.isLt; omega) = ((canonTuple s) ⟨i, hi_lt⟩ ⟨idx, hidx_lt⟩).val := by
            rw [hinv_idxOf v, canonTuple_val]
          have hrow_elem : (rowOf ⟨i, hi_lt⟩).take (idx + 1) =
              (rowOf ⟨i, hi_lt⟩).take idx ++ [((canonTuple s) ⟨i, hi_lt⟩ ⟨idx, hidx_lt⟩).val] := by
            have hlen_row : (rowOf ⟨i, hi_lt⟩).length = n := by simp [rowOf]
            have htake := List.take_succ_eq_append_getElem (l := rowOf ⟨i, hi_lt⟩) (i := idx) (by omega)
            simpa [rowOf] using htake
          have hw_le : listWeight (((canonTuple s) ⟨i, hi_lt⟩ ⟨idx, hidx_lt⟩).val ::
              (pref ++ (rowOf ⟨i, hi_lt⟩).take idx).reverse) ≤ maxStackLen n d := by
            have hrev : ((canonTuple s) ⟨i, hi_lt⟩ ⟨idx, hidx_lt⟩).val :: (pref ++ (rowOf ⟨i, hi_lt⟩).take idx).reverse =
                (pref ++ (rowOf ⟨i, hi_lt⟩).take (idx + 1)).reverse := by
              rw [hrow_elem, ← List.append_assoc]; simp
            rw [hrev, listWeight_reverse]
            have hsplit : flatOfTuple (canonTuple s) = (pref ++ (rowOf ⟨i, hi_lt⟩).take (idx + 1)) ++
                ((rowOf ⟨i, hi_lt⟩).drop (idx + 1) ++ ((List.finRange d).drop (i + 1)).flatMap rowOf) := by
              have hfd : List.finRange d = (List.finRange d).take i ++ (⟨i, hi_lt⟩ :: (List.finRange d).drop (i + 1)) := by
                have hdrop : (List.finRange d).drop i = ⟨i, hi_lt⟩ :: (List.finRange d).drop (i + 1) := by
                  rw [List.drop_eq_getElem_cons (by simp; exact hi_lt)]
                  congr 1; apply Fin.ext; simp
                rw [← hdrop, List.take_append_drop]
              rw [hflat_eq]; conv_lhs => rw [hfd]
              simp only [List.flatMap_append, List.flatMap_cons, pref, List.append_assoc]
              congr 1; rw [← List.append_assoc, List.take_append_drop]
            have hws := congrArg listWeight hsplit
            rw [listWeight_append] at hws
            have hfw := flatOfTuple_weight_le (canonTuple s)
            omega
          unfold canonOutInner seqs
          refine Exec.startK ?_
          refine Exec.bindB (b_listGet D D D D D D
            hbY (xs := (canonPhi s).map Fin.val) (i := idx) (by simp [hphi_len]; exact hidx_lt) hfpY hrY) fun hbY => ?_
          refine Exec.bindB (b_mulNat D D D D hbY
            (x := i) (y := n) (by simp [hiY]) (by simp [hnY]) (by omega) le_rfl) fun hbY => ?_
          refine Exec.bindB (b_addNat D D D hbY (a := u.val) (b := i * n)
            (by simp [u]) (by simp)
            (by have := mul_add_le_maxStackLen n d i u.val (by omega) (Nat.le_of_lt u.isLt); omega)) fun hbY => ?_
          refine Exec.bindB (b_listGet D D D D D D
            hbY (xs := flatOfTuple s) (i := i * n + u.val) hflat_idx (by simp [hsY]) (by simp; rw [add_comm])) fun hbY => ?_
          refine Exec.bindB (b_listGet D D D D D D
            hbY (xs := inv) (i := v.val) (by have := v.isLt; omega) (by simp [hinvY]) (by simp [hflat_get])) fun hbY => ?_
          refine Exec.bindB (b_pushHeadNat D D D hbY
            (x := ((canonTuple s) ⟨i, hi_lt⟩ ⟨idx, hidx_lt⟩).val)
            (xs := (pref ++ (rowOf ⟨i, hi_lt⟩).take idx).reverse)
            (by simp [hval_eq]) (by simp [hplY]) hw_le) fun hbY => ?_
          refine Exec.lastB (b_incNat R_CAN_R D hbY (x := idx) (by simp [hrY])
            (nat_le_maxStackLen n d _ (by omega))) (fun hbY => ?_) (by omega)
          have hsucc : n - j = idx + 1 := by omega
          have hrev : ((canonTuple s) ⟨i, hi_lt⟩ ⟨idx, hidx_lt⟩).val :: (pref ++ (rowOf ⟨i, hi_lt⟩).take idx).reverse =
              (pref ++ (rowOf ⟨i, hi_lt⟩).take (idx + 1)).reverse := by
            rw [hrow_elem, ← List.append_assoc]; simp
          exact ⟨hbY, ⟨by omega, by simp [hnY], by simp [hdY], by simp [hsY], by simp [hfpY], by simp [hinvY],
            by simp [hiY], by simp [hsucc],
            by rw [Stacks.set_ne _ _ D, Stacks.set_self, hsucc, hrev], by simp [hc1Y],
            hprY.trans (pf D _ |>.trans (pf D _ |>.trans
              (pf D _ |>.trans (pf D _ |>.trans
              (pf D _ |>.trans (pf D _ |>.trans
              (pf D _)))))))⟩, by simp [hcntY]⟩)
        n _ hbX ⟨le_rfl, by simp [hnX], by simp [hdX], by simp [hsX], by simp [hfpX], by simp [hinvX],
          by simp [hiX], by simp, by simp [hplX, pref], by simp [hcntX],
          hprX.trans (pf D _ |>.trans (pf D _))⟩ (by simp)
      refine Exec.bindG hIn ?_
      rintro stY ⟨hbY, ⟨_, hnY, hdY, hsY, hfpY, hinvY, hiY, _, hplY, hc1Y, hprY⟩, _⟩
      refine Exec.lastB (b_incNat R_CAN_BESTR D hbY hiY (nat_le_maxStackLen n d _ (by omega)))
        (fun hbY => ?_) (by omega)
      have hsucc : d - k = i + 1 := by omega
      have htake_row : (rowOf ⟨i, hi_lt⟩).take n = rowOf ⟨i, hi_lt⟩ :=
        List.take_of_length_le (by simp [rowOf])
      have hpref_succ : pref ++ (rowOf ⟨i, hi_lt⟩).take n =
          ((List.finRange d).take (i + 1)).flatMap rowOf := by
        rw [htake_row, finRange_take_succ i hi_lt, List.flatMap_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil]
      exact ⟨hbY, ⟨by omega, by simp [hnY], by simp [hdY], by simp [hsY], by simp [hfpY], by simp [hinvY],
        by simp [hsucc], by simp [hsucc, ← hpref_succ, hplY],
        hprY.trans (pf D _)⟩, by simp [hc1Y]⟩)
    d _ hb2 ⟨le_rfl, by simp [hn2], by simp [hd2], by simp [hs2], by simp [hfp2], by simp [hsti2],
      by simp, by simp,
      hpr2.trans (pf D _ |>.trans (pf D _ |>.trans
        (pf D _)))⟩ (by simp)
  refine Exec.bindG hP3 ?_
  rintro st3 ⟨hb3, ⟨_, _, _, _, _, _, _, hpl3, hpr3⟩, _⟩
  have htake_d : (List.finRange d).take d = List.finRange d := List.take_of_length_le (by simp)
  have hpl3' : st3 R_CAN_PLACED = encList (flatOfTuple (canonTuple s)).reverse := by
    simpa [htake_d, hflat_eq] using hpl3
  refine Exec.bindB (b_clear R_CAN_OUT D hb3) fun hb3 => ?_
  refine Exec.lastB (b_revMoveList D D D hb3
    (xs := (flatOfTuple (canonTuple s)).reverse) (ys := []) (by simp [hpl3']) (by simp)
    (by simp [flatOfTuple_weight_le])) (fun hb4 => ?_) ?_
  · exact ⟨hb4, by simp,
      hpr3.trans (pf D _ |>.trans (pf D _ |>.trans
        (pf D _)))⟩
  · unfold canonStep
    exact canonStep_bound n d (unitStep n d) (bfsStep n d)


lemma flatOfTuple_swap {n d : ℕ} (t : PermTuple n d) (i : Fin d) (a b : Fin n)
    (ha : i.val * n + a.val < (flatOfTuple t).length)
    (hb : i.val * n + b.val < (flatOfTuple t).length) :
    ((flatOfTuple t).set (i.val * n + a.val) (flatOfTuple t)[i.val * n + b.val]).set
      (i.val * n + b.val) (flatOfTuple t)[i.val * n + a.val] =
      flatOfTuple (applyMove t (i, a, b)) := by
  have hlen1 : (((flatOfTuple t).set (i.val * n + a.val) (flatOfTuple t)[i.val * n + b.val]).set
      (i.val * n + b.val) (flatOfTuple t)[i.val * n + a.val]).length = d * n := by
    simp [flatOfTuple_length]
  have hlen2 : (flatOfTuple (applyMove t (i, a, b))).length = d * n := flatOfTuple_length _
  apply List.ext_getElem (by omega)
  intro k hk1 hk2
  have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
  have hjlt : k / n < d := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
  have hxlt : k % n < n := Nat.mod_lt k hn_pos
  have hk_eq : k = (k / n) * n + k % n := by
    have := Nat.div_add_mod k n; rw [mul_comm] at this; omega
  have hrhs : (flatOfTuple (applyMove t (i, a, b)))[k]'hk2 =
      ((applyMove t (i, a, b)) ⟨k / n, hjlt⟩ ⟨k % n, hxlt⟩).val := by
    have := flatOfTuple_getElem (applyMove t (i, a, b)) ⟨k / n, hjlt⟩ ⟨k % n, hxlt⟩
    simpa [← hk_eq] using this
  rw [hrhs]
  have hga : (flatOfTuple t)[i.val * n + a.val]'ha = (t i a).val := flatOfTuple_getElem t i a
  have hgb : (flatOfTuple t)[i.val * n + b.val]'hb = (t i b).val := flatOfTuple_getElem t i b
  by_cases hkb : k = i.val * n + b.val
  · have hji : (⟨k / n, hjlt⟩ : Fin d) = i := by
      apply Fin.ext; dsimp
      rw [hkb, mul_comm i.val n, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt b.isLt, Nat.add_zero]
    have hxb : (⟨k % n, hxlt⟩ : Fin n) = b := by
      apply Fin.ext; dsimp
      rw [hkb, mul_comm i.val n, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt b.isLt]
    rw [hji, hxb]
    simp only [hkb]
    rw [List.getElem_set_self (by simpa using hb), hga]
    simp [applyMove, Equiv.Perm.mul_apply]
  · rw [List.getElem_set_ne (Ne.symm hkb)]
    by_cases hka : k = i.val * n + a.val
    · have hji : (⟨k / n, hjlt⟩ : Fin d) = i := by
        apply Fin.ext; dsimp
        rw [hka, mul_comm i.val n, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt a.isLt, Nat.add_zero]
      have hxa : (⟨k % n, hxlt⟩ : Fin n) = a := by
        apply Fin.ext; dsimp
        rw [hka, mul_comm i.val n, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt a.isLt]
      rw [hji, hxa]
      simp only [hka]
      rw [List.getElem_set_self (by simpa using ha), hgb]
      simp [applyMove, Equiv.Perm.mul_apply]
    · rw [List.getElem_set_ne (Ne.symm hka)]
      have hlhs : (flatOfTuple t)[k]'(by rw [flatOfTuple_length]; omega) = (t ⟨k / n, hjlt⟩ ⟨k % n, hxlt⟩).val := by
        have := flatOfTuple_getElem t ⟨k / n, hjlt⟩ ⟨k % n, hxlt⟩
        simpa [← hk_eq] using this
      rw [hlhs]
      by_cases hji : (⟨k / n, hjlt⟩ : Fin d) = i
      · rw [hji]
        have h1 : k / n = i.val := congrArg Fin.val hji
        have hxa : (⟨k % n, hxlt⟩ : Fin n) ≠ a := fun h => hka (by
          have h2 : k % n = a.val := congrArg Fin.val h
          rw [h1, h2] at hk_eq; exact hk_eq)
        have hxb : (⟨k % n, hxlt⟩ : Fin n) ≠ b := fun h => hkb (by
          have h2 : k % n = b.val := congrArg Fin.val h
          rw [h1, h2] at hk_eq; exact hk_eq)
        simp [applyMove, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxa hxb]
      · simp [applyMove, Function.update_of_ne hji]

def parentInner : Prog NK :=
  seqs [
    ifFlag R_PAR_FOUND
      (setFlag R_PAR_FOUND true)
      (seqs [
        mulNat R_PAR_I R_N R_PAR_T1,
        addNat R_PAR_U R_PAR_T1,
        listGet R_PAR_IN R_PAR_T1 R_PAR_V,
        cmpNat R_PAR_V R_PAR_U R_PAR_EQ R_PAR_LT,
        ifFlag R_PAR_EQ
          .skip
          (seqs [
            setFlag R_PAR_FOUND true,
            copyList R_PAR_IN R_CAN_IN,
            mulNat R_PAR_I R_N R_PAR_T2,
            addNat R_PAR_V R_PAR_T2,
            listSwap R_CAN_IN R_PAR_T1 R_PAR_T2,
            canonProg,
            copyList R_CAN_OUT R_PAR_OUT
          ])
      ]),
    incNat R_PAR_U
  ]

def parentProg : Prog NK :=
  seqs [
    setFlag R_PAR_FOUND false,
    clear R_PAR_I,
    copyNat R_D R_PAR_CNTI,
    .loop .whileFalse R_PAR_CNTI
      (seqs [
        clear R_PAR_U,
        copyNat R_N R_PAR_CNTU,
        .loop .whileFalse R_PAR_CNTU parentInner,
        incNat R_PAR_I
      ])
  ]

def parentStep (n d : ℕ) : ℕ :=
  (d + 1) * ((n + 1) * (canonStep n d + 16 * unitStep n d + 16) + 8 * unitStep n d + 8) + 10 * unitStep n d + 10

lemma parentStep_poly : PolyBound parentStep := by
  unfold parentStep
  have hd1 : PolyBound (fun _ d => d + 1) := PolyBound.of_d.add (PolyBound.const 1)
  have hn1 : PolyBound (fun n _ => n + 1) := PolyBound.of_n.add (PolyBound.const 1)
  have h16u := (PolyBound.const 16).mul unitStep_poly
  have h8u := (PolyBound.const 8).mul unitStep_poly
  have h10u := (PolyBound.const 10).mul unitStep_poly
  have hinner := (canonStep_poly.add h16u).add (PolyBound.const 16)
  exact ((hd1.mul (((hn1.mul hinner).add h8u).add (PolyBound.const 8))).add h10u).add (PolyBound.const 10)

lemma parentStep_bound (n d U C : ℕ) :
    0 + U + U + U + (d * (n * (C + 12 * U + 6 + 2) + 2 + 3 * U + 2) + 2) ≤
    (d + 1) * ((n + 1) * (C + 16 * U + 16) + 8 * U + 8) + 10 * U + 10 := by
  have h1 : n * (C + 12 * U + 6 + 2) ≤ (n + 1) * (C + 16 * U + 16) :=
    Nat.mul_le_mul (show n ≤ n + 1 by omega) (by omega)
  have h2 : n * (C + 12 * U + 6 + 2) + 2 + 3 * U + 2 ≤ (n + 1) * (C + 16 * U + 16) + 8 * U + 8 := by omega
  have h3 := Nat.mul_le_mul_left d h2
  have h4 : (d + 1) * ((n + 1) * (C + 16 * U + 16) + 8 * U + 8) =
      d * ((n + 1) * (C + 16 * U + 16) + 8 * U + 8) +
      ((n + 1) * (C + 16 * U + 16) + 8 * U + 8) := by ring
  omega

lemma find?_append_singleton {α : Type*} (p : α → Bool) (l : List α) (x : α) :
    (l ++ [x]).find? p = (l.find? p).or (if p x then some x else none) := by
  rw [List.find?_append]; cases l.find? p <;> simp

set_option maxRecDepth 20000 in
lemma exec_parentProg {n d : ℕ} (t : PermTuple n d) {st : Stacks NK}
    (hb : Bounded n d st)
    (hn : st R_N = unaryNat n) (hd : st R_D = unaryNat d)
    (ht : st R_PAR_IN = encList (flatOfTuple t)) :
    Exec parentProg st (fun st' steps =>
      (Bounded n d st' ∧
        st' R_PAR_FOUND = flagBool (parentTuple t).isSome ∧
        (∀ p : PermTuple n d, parentTuple t = some p →
          st' R_PAR_OUT = encList (flatOfTuple p)) ∧
        PreservesFrom 68 st st') ∧
      steps ≤ parentStep n d) := by
  let pred : Fin d × Fin n → Bool := fun p => decide (t p.1 p.2 ≠ p.2)
  let rowPairs : Fin d → List (Fin d × Fin n) := fun i => (List.finRange n).map fun u => (i, u)
  have hfm_eq : firstMoved t = ((List.finRange d).flatMap rowPairs).find? pred := rfl
  let parOf : Option (Fin d × Fin n) → Option (PermTuple n d)
    | none => none
    | some (i, u) => some (canonTuple (Function.update t i (t i * Equiv.swap u (t i u))))
  have hpar_eq : parentTuple t = parOf (firstMoved t) := by
    unfold parentTuple parOf; cases firstMoved t <;> rfl
  unfold parentProg seqs
  refine Exec.startK ?_
  refine Exec.bindB (b_setFlag R_PAR_FOUND D false hb) fun hb => ?_
  refine Exec.bindB (b_clear R_PAR_I D hb) fun hb => ?_
  refine Exec.bindB (b_copyNat D D D hb (x := d) (by simp [hd])) fun hb => ?_
  let InvOut : ℕ → Stacks NK → Prop := fun k stX =>
    k ≤ d ∧
    let i := d - k
    let fm := (((List.finRange d).take i).flatMap rowPairs).find? pred
    stX R_N = unaryNat n ∧ stX R_D = unaryNat d ∧ stX R_PAR_IN = encList (flatOfTuple t) ∧
    stX R_PAR_I = unaryNat i ∧
    stX R_PAR_FOUND = flagBool fm.isSome ∧
    (∀ p : PermTuple n d, parOf fm = some p → stX R_PAR_OUT = encList (flatOfTuple p)) ∧
    PreservesFrom 68 st stX
  have hOuter := Exec.forLoopB' R_PAR_CNTI D
    (seqs [clear R_PAR_U, copyNat R_N R_PAR_CNTU, .loop .whileFalse R_PAR_CNTU parentInner, incNat R_PAR_I])
    InvOut (n * (canonStep n d + 12 * unitStep n d + 6 + 2) + 2 + 3 * unitStep n d)
    (by
      intro k stX v ⟨hk, h1, h2, h3, h4, h5, h6, hpr⟩
      exact ⟨hk, by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5],
        fun p hp => by simp [h6 p hp], hpr.trans (PreservesFrom.set D v)⟩)
    (by
      intro k stX hbX ⟨hk, hnX, hdX, htX, hiX, hfX, houtX, hprX⟩ hcntX
      set i := d - (k + 1)
      have hi_lt : i < d := by omega
      set prefI := ((List.finRange d).take i).flatMap rowPairs
      unfold seqs
      refine Exec.startK ?_
      refine Exec.bindB (b_clear R_PAR_U D hbX) fun hbX => ?_
      refine Exec.bindB (b_copyNat D D D hbX (x := n) (by simp [hnX])) fun hbX => ?_
      let InvIn : ℕ → Stacks NK → Prop := fun j stY =>
        j ≤ n ∧
        let u := n - j
        let fm := (prefI ++ (rowPairs ⟨i, hi_lt⟩).take u).find? pred
        stY R_N = unaryNat n ∧ stY R_D = unaryNat d ∧ stY R_PAR_IN = encList (flatOfTuple t) ∧
        stY R_PAR_I = unaryNat i ∧ stY R_PAR_U = unaryNat u ∧
        stY R_PAR_FOUND = flagBool fm.isSome ∧
        (∀ p : PermTuple n d, parOf fm = some p → stY R_PAR_OUT = encList (flatOfTuple p)) ∧
        stY R_PAR_CNTI = unaryNat k ∧ PreservesFrom 68 st stY
      have hInner := Exec.forLoopB' R_PAR_CNTU D parentInner InvIn
        (canonStep n d + 12 * unitStep n d + 6)
        (by
          intro j stY v ⟨hj, h1, h2, h3, h4, h5, h6, h7, hci, hpr⟩
          exact ⟨hj, by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5],
            by simp [h6], fun p hp => by simp [h7 p hp], by simp [hci], hpr.trans (PreservesFrom.set D v)⟩)
        (by
          intro j stY hbY ⟨hj, hnY, hdY, htY, hiY, huY, hfY, houtY, hciY, hprY⟩ hcntY
          set u := n - (j + 1)
          have hu_lt : u < n := by omega
          set fi : Fin d := ⟨i, hi_lt⟩
          set fu : Fin n := ⟨u, hu_lt⟩
          set fm := (prefI ++ (rowPairs fi).take u).find? pred
          set fm' := (prefI ++ (rowPairs fi).take (u + 1)).find? pred
          have htake_u : (rowPairs fi).take (u + 1) = (rowPairs fi).take u ++ [(fi, fu)] := by
            have := List.take_succ_eq_append_getElem (l := rowPairs fi) (i := u) (by simp [rowPairs]; exact hu_lt)
            simpa [rowPairs, fu] using this
          have hfm_step : fm' = fm.or (if t fi fu ≠ fu then some (fi, fu) else none) := by
            dsimp only [fm', fm]
            rw [htake_u, ← List.append_assoc, find?_append_singleton]
            simp [pred]
          have hsucc_u : n - j = u + 1 := by omega
          unfold parentInner seqs
          refine Exec.startK ?_
          have hbranch : Exec (ifFlag R_PAR_FOUND (setFlag R_PAR_FOUND true)
              (seqs [
                mulNat R_PAR_I R_N R_PAR_T1,
                addNat R_PAR_U R_PAR_T1,
                listGet R_PAR_IN R_PAR_T1 R_PAR_V,
                cmpNat R_PAR_V R_PAR_U R_PAR_EQ R_PAR_LT,
                ifFlag R_PAR_EQ .skip
                  (seqs [
                    setFlag R_PAR_FOUND true,
                    copyList R_PAR_IN R_CAN_IN,
                    mulNat R_PAR_I R_N R_PAR_T2,
                    addNat R_PAR_V R_PAR_T2,
                    listSwap R_CAN_IN R_PAR_T1 R_PAR_T2,
                    canonProg,
                    copyList R_CAN_OUT R_PAR_OUT
                  ])
              ])) stY
              (fun stZ sZ =>
                (Bounded n d stZ ∧
                  stZ R_N = unaryNat n ∧ stZ R_D = unaryNat d ∧ stZ R_PAR_IN = encList (flatOfTuple t) ∧
                  stZ R_PAR_I = unaryNat i ∧ stZ R_PAR_U = unaryNat u ∧
                  stZ R_PAR_FOUND = flagBool fm'.isSome ∧
                  (∀ p : PermTuple n d, parOf fm' = some p → stZ R_PAR_OUT = encList (flatOfTuple p)) ∧
                  stZ R_PAR_CNTI = unaryNat k ∧ stZ R_PAR_CNTU = unaryNat j ∧
                  PreservesFrom 68 st stZ) ∧
                sZ ≤ canonStep n d + 11 * unitStep n d + 6) := by
            refine Exec.startK ?_
            refine Exec.ifFlagK D hbY hfY fun hbF => ?_
            cases hfm_eq0 : fm with
            | some iu0 =>
              simp only [Option.isSome_some, ↓reduceIte]
              have hfm'eq : fm' = some iu0 := by rw [hfm_step, hfm_eq0]; rfl
              refine Exec.lastB (b_setFlag R_PAR_FOUND D true hbF) (fun hbF => ?_) (by omega)
              exact ⟨hbF, by simp [hnY], by simp [hdY], by simp [htY], by simp [hiY], by simp [huY],
                by simp [hfm'eq], fun p hp => by rw [hfm'eq] at hp; simp [houtY p (by simpa [hfm_eq0] using hp)],
                by simp [hciY], by simp [hcntY],
                hprY.trans (pf D _ |>.trans (pf D _))⟩
            | none =>
              simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
              set v : Fin n := t fi fu
              have hidx_u : i * n + u < (flatOfTuple t).length := by
                rw [flatOfTuple_length]
                have h1 : (i + 1) * n ≤ d * n := Nat.mul_le_mul_right n hi_lt
                rw [add_mul, one_mul] at h1; omega
              have hget_u : (flatOfTuple t)[i * n + u]'hidx_u = v.val := flatOfTuple_getElem t fi fu
              unfold seqs
              refine Exec.bindB (b_mulNat D D D D hbF
                (x := i) (y := n) (by simp [hiY]) (by simp [hnY]) (by omega) le_rfl) fun hbF => ?_
              refine Exec.bindB (b_addNat D D D hbF (a := u) (b := i * n)
                (by simp [huY]) (by simp)
                (by have := mul_add_le_maxStackLen n d i u (by omega) (by omega); omega)) fun hbF => ?_
              refine Exec.bindB (b_listGet D D D D D D
                hbF (xs := flatOfTuple t) (i := i * n + u) hidx_u (by simp [htY]) (by simp; rw [add_comm])) fun hbF => ?_
              refine Exec.bindB (b_cmpNat D D D D D
                hbF (x := v.val) (y := u) (by simp [hget_u]) (by simp [huY])) fun hbF => ?_
              refine Exec.ifFlagK D hbF (b := decide (v.val = u)) (by simp) fun hbE => ?_
              by_cases hvu : v = fu
              · have hvu_val : v.val = u := congrArg Fin.val hvu
                simp only [hvu_val, decide_true, ↓reduceIte] at hbE ⊢
                have hfm'eq : fm' = none := by rw [hfm_step, hfm_eq0]; simp [hvu]
                refine Exec.skipK ⟨hbE, by simp [hnY], by simp [hdY], by simp [htY], by simp [hiY], by simp [huY],
                  by simp [hfm'eq], fun p hp => by simp [hfm'eq, parOf] at hp,
                  by simp [hciY], by simp [hcntY],
                  hprY.trans (pf D _ |>.trans (pf D _ |>.trans
                    (pf D _ |>.trans (pf D _ |>.trans
                    (pf D _ |>.trans (pf D _ |>.trans
                    (pf D _)))))))⟩ (by omega)
              · have hvu_val : v.val ≠ u := fun h => hvu (Fin.ext h)
                simp only [hvu_val, decide_false, Bool.false_eq_true, ↓reduceIte] at hbE ⊢
                have hfm'eq : fm' = some (fi, fu) := by
                  rw [hfm_step, hfm_eq0]; simp [hvu]
                have hidx_v : i * n + v.val < (flatOfTuple t).length := by
                  rw [flatOfTuple_length]
                  have h1 : (i + 1) * n ≤ d * n := Nat.mul_le_mul_right n hi_lt
                  have hvl : v.val < n := v.isLt
                  rw [add_mul, one_mul] at h1; omega
                have hswap_eq : ((flatOfTuple t).set (i * n + u) (flatOfTuple t)[i * n + v.val]).set
                    (i * n + v.val) (flatOfTuple t)[i * n + u] =
                    flatOfTuple (applyMove t (fi, fu, v)) :=
                  flatOfTuple_swap t fi fu v hidx_u hidx_v
                unfold seqs
                refine Exec.bindB (b_setFlag R_PAR_FOUND D true hbE) fun hbE => ?_
                refine Exec.bindB (b_copyList D D D hbE
                  (xs := flatOfTuple t) (by simp [htY])) fun hbE => ?_
                refine Exec.bindB (b_mulNat D D D D hbE
                  (x := i) (y := n) (by simp [hiY]) (by simp [hnY]) (by omega) le_rfl) fun hbE => ?_
                refine Exec.bindB (b_addNat D D D hbE (a := v.val) (b := i * n)
                  (by simp [hget_u]) (by simp)
                  (by have := mul_add_le_maxStackLen n d i v.val (by omega) (Nat.le_of_lt v.isLt); omega)) fun hbE => ?_
                refine Exec.bindB (b_listSwap D D D D D hbE
                  (xs := flatOfTuple t) (i1 := i * n + u) (i2 := i * n + v.val) hidx_u hidx_v
                  (by simp) (by simp; rw [add_comm]) (by simp; rw [add_comm])
                  (by rw [hswap_eq]; exact flatOfTuple_weight_le _)) fun hbE => ?_
                refine Exec.bindG (exec_canonProg (applyMove t (fi, fu, v)) hbE
                  (by simp [hnY]) (by simp [hdY]) (by simp [hswap_eq])) ?_
                rintro stC ⟨hbC, houtC, hprC⟩
                refine Exec.lastB (b_copyList D D D hbC
                  (xs := flatOfTuple (canonTuple (applyMove t (fi, fu, v)))) houtC)
                  (fun hbC => ?_) (by omega)
                have hprE : PreservesFrom 68 st stC :=
                  hprY.trans (pf D _ |>.trans (pf D _ |>.trans
                    (pf D _ |>.trans (pf D _ |>.trans
                    (pf D _ |>.trans (pf D _ |>.trans
                    (pf D _ |>.trans (pf D _ |>.trans
                    (pf D _ |>.trans (pf D _ |>.trans
                    (pf D _ |>.trans (pf D _ |>.trans
                    (hprC.mono D)))))))))))))
                exact ⟨hbC, by rw [Stacks.set_ne _ _ D, hprC R_N D]; simp [hnY],
                  by rw [Stacks.set_ne _ _ D, hprC R_D D]; simp [hdY],
                  by rw [Stacks.set_ne _ _ D, hprC R_PAR_IN D]; simp [htY],
                  by rw [Stacks.set_ne _ _ D, hprC R_PAR_I D]; simp [hiY],
                  by rw [Stacks.set_ne _ _ D, hprC R_PAR_U D]; simp [huY],
                  by rw [Stacks.set_ne _ _ D, hprC R_PAR_FOUND D]; simp [hfm'eq],
                  fun p hp => by
                    rw [hfm'eq] at hp; simp only [parOf, Option.some.injEq] at hp; subst hp
                    simp [applyMove, v],
                  by rw [Stacks.set_ne _ _ D, hprC R_PAR_CNTI D]; simp [hciY],
                  by rw [Stacks.set_ne _ _ D, hprC R_PAR_CNTU D]; simp [hcntY],
                  hprE.trans (pf D _)⟩
          refine Exec.bindG hbranch ?_
          rintro stZ ⟨hbZ, hnZ, hdZ, htZ, hiZ, huZ, hfZ, houtZ, hciZ, hcuZ, hprZ⟩
          refine Exec.lastB (b_incNat R_PAR_U D hbZ huZ (nat_le_maxStackLen n d _ (by omega)))
            (fun hbZ => ?_) (by omega)
          exact ⟨hbZ, ⟨by omega, by simp [hnZ], by simp [hdZ], by simp [htZ], by simp [hiZ],
            by simp [hsucc_u],
            by rw [Stacks.set_ne _ _ D, hsucc_u]; exact hfZ,
            fun p hp => by rw [hsucc_u] at hp; rw [Stacks.set_ne _ _ D]; exact houtZ p hp,
            by simp [hciZ], hprZ.trans (pf D _)⟩, by simp [hcuZ]⟩)
        n _ hbX ⟨le_rfl, by simp [hnX], by simp [hdX], by simp [htX], by simp [hiX], by simp,
          by simp [hfX, prefI], fun p hp => by simp [houtX p (by simpa [prefI] using hp)], by simp [hcntX],
          hprX.trans (pf D _ |>.trans (pf D _))⟩ (by simp)
      refine Exec.bindG hInner ?_
      rintro stY ⟨hbY, ⟨_, hnY, hdY, htY, hiY, _, hfY, houtY, hciY, hprY⟩, _⟩
      refine Exec.lastB (b_incNat R_PAR_I D hbY hiY (nat_le_maxStackLen n d _ (by omega)))
        (fun hbY => ?_) (by omega)
      have hsucc_i : d - k = i + 1 := by omega
      have htake_row : (rowPairs ⟨i, hi_lt⟩).take n = rowPairs ⟨i, hi_lt⟩ :=
        List.take_of_length_le (by simp [rowPairs])
      have hpref_succ : prefI ++ (rowPairs ⟨i, hi_lt⟩).take n =
          ((List.finRange d).take (i + 1)).flatMap rowPairs := by
        rw [htake_row, finRange_take_succ i hi_lt, List.flatMap_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil]
      exact ⟨hbY, ⟨by omega, by simp [hnY], by simp [hdY], by simp [htY], by simp [hsucc_i],
        by simp [hsucc_i, ← hpref_succ, hfY],
        fun p hp => by
          rw [hsucc_i, ← hpref_succ] at hp
          simp [houtY p (by simpa using hp)],
        hprY.trans (pf D _)⟩, by simp [hciY]⟩)
    d _ hb ⟨le_rfl, by simp [hn], by simp [hd], by simp [ht], by simp, by simp,
      fun p hp => by simp [parOf] at hp,
      pf D _ |>.trans (pf D _ |>.trans
        (pf D _))⟩ (by simp)
  refine Exec.lastG hOuter ?_ ?_
  · rintro st1 ⟨hb1, ⟨_, _, _, _, _, hf1, hout1, hpr1⟩, _⟩
    have htake_d : (List.finRange d).take d = List.finRange d := List.take_of_length_le (by simp)
    have hfm1 : (((List.finRange d).take (d - 0)).flatMap rowPairs).find? pred = firstMoved t := by
      simp [htake_d, hfm_eq]
    have hisSome : (parentTuple t).isSome = (firstMoved t).isSome := by
      rw [hpar_eq]; cases firstMoved t <;> rfl
    refine ⟨hb1, ?_, ?_, hpr1⟩
    · rw [hisSome, ← hfm1]; exact hf1
    · intro p hp
      rw [hpar_eq, ← hfm1] at hp
      exact hout1 p hp
  · unfold parentStep
    exact parentStep_bound n d (unitStep n d) (canonStep n d)


def moveLt {n d : ℕ} (m1 m2 : Move n d) : Prop :=
  m1.1.val < m2.1.val ∨
    (m1.1 = m2.1 ∧ (m1.2.1.val < m2.2.1.val ∨ (m1.2.1 = m2.2.1 ∧ m1.2.2.val < m2.2.2.val)))

lemma moveLt_irrefl {n d : ℕ} (m : Move n d) : ¬ moveLt m m := by
  unfold moveLt; omega

lemma moveLt_trans {n d : ℕ} {m1 m2 m3 : Move n d} (h1 : moveLt m1 m2) (h2 : moveLt m2 m3) :
    moveLt m1 m3 := by
  unfold moveLt at h1 h2 ⊢
  rcases h1 with h1 | ⟨e1, h1 | ⟨e2, h1⟩⟩ <;> rcases h2 with h2 | ⟨f1, h2 | ⟨f2, h2⟩⟩
  · exact Or.inl (by omega)
  · rw [← f1]; exact Or.inl h1
  · rw [← f1]; exact Or.inl h1
  · rw [e1]; exact Or.inl h2
  · exact Or.inr ⟨e1.trans f1, Or.inl (by omega)⟩
  · rw [← f2]; exact Or.inr ⟨e1.trans f1, Or.inl h1⟩
  · rw [e1]; exact Or.inl h2
  · rw [e2]; exact Or.inr ⟨e1.trans f1, Or.inl h2⟩
  · exact Or.inr ⟨e1.trans f1, Or.inr ⟨e2.trans f2, by omega⟩⟩

lemma pairwise_finRange_val (m : ℕ) : (List.finRange m).Pairwise (fun x y : Fin m => x.val < y.val) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa using hij

lemma movesList_pairwise_lt (n d : ℕ) : (movesList n d).Pairwise moveLt := by
  unfold movesList
  rw [List.pairwise_flatMap]
  refine ⟨fun i _ => ?_, ?_⟩
  · rw [List.pairwise_flatMap]
    refine ⟨fun a _ => ?_, ?_⟩
    · rw [List.pairwise_map]
      apply List.Pairwise.imp (fun {b1 b2} h => Or.inr ⟨rfl, Or.inr ⟨rfl, h⟩⟩)
      exact (pairwise_finRange_val n).filter _
    · refine List.Pairwise.imp (fun {a1 a2} ha x hx y hy => ?_) (pairwise_finRange_val n)
      simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hx hy
      rcases hx with ⟨b1, _, rfl⟩
      rcases hy with ⟨b2, _, rfl⟩
      exact Or.inr ⟨rfl, Or.inl ha⟩
  · refine List.Pairwise.imp (fun {i1 i2} hi x hx y hy => ?_) (pairwise_finRange_val d)
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and] at hx hy
    rcases hx with ⟨a1, b1, _, rfl⟩
    rcases hy with ⟨a2, b2, _, rfl⟩
    exact Or.inl hi

lemma movesList_getElem_lt_iff {n d : ℕ} {i j : ℕ}
    (hi : i < (movesList n d).length) (hj : j < (movesList n d).length) :
    moveLt ((movesList n d)[i]'hi) ((movesList n d)[j]'hj) ↔ i < j := by
  have hp := List.pairwise_iff_getElem.mp (movesList_pairwise_lt n d)
  constructor
  · intro hlt
    by_contra hge
    rcases Nat.eq_or_lt_of_not_lt hge with rfl | hji
    · exact moveLt_irrefl _ hlt
    · exact moveLt_irrefl _ (moveLt_trans hlt (hp j i hj hi hji))
  · exact hp i j hi hj

lemma movesList_getElem_eq_iff {n d : ℕ} {i j : ℕ}
    (hi : i < (movesList n d).length) (hj : j < (movesList n d).length) :
    (movesList n d)[i]'hi = (movesList n d)[j]'hj ↔ i = j := by
  constructor
  · intro heq
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have := (movesList_getElem_lt_iff hi hj).mpr hlt
      rw [heq] at this; exact moveLt_irrefl _ this
    · have := (movesList_getElem_lt_iff hj hi).mpr hgt
      rw [heq] at this; exact moveLt_irrefl _ this
  · rintro rfl; rfl

def MoveStateAt (n d : ℕ) (idx : ℕ) (mi ma mb : ℕ) (mdone : Bool) : Prop :=
  idx ≤ (movesList n d).length ∧
  if h : idx < (movesList n d).length then
    mdone = false ∧
    mi = ((movesList n d)[idx]'h).1.val ∧
    ma = ((movesList n d)[idx]'h).2.1.val ∧
    mb = ((movesList n d)[idx]'h).2.2.val
  else
    mdone = true

lemma movesList_empty_iff (n d : ℕ) : (movesList n d).length = 0 ↔ d = 0 ∨ n < 2 := by
  constructor
  · intro h0
    by_contra h
    have hd0 : 0 < d := by omega
    have hn2 : 2 ≤ n := by omega
    have hmem : (⟨0, hd0⟩, ⟨0, by omega⟩, ⟨1, by omega⟩) ∈ movesList n d :=
      (mem_movesList_iff _).mpr (by dsimp; omega)
    have hpos : 0 < (movesList n d).length := List.length_pos_of_mem hmem
    omega
  · intro h
    cases hml : movesList n d with
    | nil => rfl
    | cons m rest =>
      have hmem : m ∈ movesList n d := by rw [hml]; simp
      have hlt := (mem_movesList_iff m).mp hmem
      have hi := m.1.isLt
      have hb := m.2.2.isLt
      omega

lemma movesList_first {n d : ℕ} (hd : 0 < d) (hn : 2 ≤ n) :
    ∃ h0 : 0 < (movesList n d).length,
      ((movesList n d)[0]'h0).1.val = 0 ∧
      ((movesList n d)[0]'h0).2.1.val = 0 ∧
      ((movesList n d)[0]'h0).2.2.val = 1 := by
  have hmem : (⟨0, hd⟩, ⟨0, by omega⟩, ⟨1, by omega⟩) ∈ movesList n d :=
    (mem_movesList_iff _).mpr (by dsimp; omega)
  rcases List.getElem_of_mem hmem with ⟨j, hj, hmj⟩
  have h0 : 0 < (movesList n d).length := Nat.lt_of_le_of_lt (Nat.zero_le j) hj
  refine ⟨h0, ?_⟩
  have hj0 : j = 0 := by
    by_contra hne
    have hlt := (movesList_getElem_lt_iff h0 hj).mpr (Nat.pos_of_ne_zero hne)
    rw [hmj] at hlt
    have h0ab := (mem_movesList_iff ((movesList n d)[0]'h0)).mp (List.getElem_mem h0)
    unfold moveLt at hlt
    rcases hlt with h1 | ⟨e1, h2 | ⟨e2, h3⟩⟩
    · simp at h1
    · simp at h2
    · have : ((movesList n d)[0]'h0).2.1.val = 0 := congrArg Fin.val e2
      simp at h3; omega
  subst hj0
  rw [hmj]; exact ⟨rfl, rfl, rfl⟩

lemma movesList_succ_unique {n d : ℕ} {idx : ℕ} (h : idx < (movesList n d).length)
    (m' : Move n d) (hm' : m' ∈ movesList n d)
    (hlt : moveLt ((movesList n d)[idx]'h) m')
    (hmin : ∀ x ∈ movesList n d, moveLt ((movesList n d)[idx]'h) x → ¬ moveLt x m') :
    ∃ h' : idx + 1 < (movesList n d).length, (movesList n d)[idx + 1]'h' = m' := by
  rcases List.getElem_of_mem hm' with ⟨j, hj, hmj⟩
  have hij : idx < j := (movesList_getElem_lt_iff h hj).mp (by rwa [hmj])
  have h' : idx + 1 < (movesList n d).length := by omega
  refine ⟨h', ?_⟩
  have heq : idx + 1 = j := by
    by_contra hne
    have hlt1 : idx + 1 < j := by omega
    have hx_gt : moveLt ((movesList n d)[idx]'h) ((movesList n d)[idx + 1]'h') :=
      (movesList_getElem_lt_iff h h').mpr (by omega)
    have hx_lt : moveLt ((movesList n d)[idx + 1]'h') m' := by
      rw [← hmj]; exact (movesList_getElem_lt_iff h' hj).mpr hlt1
    exact hmin _ (List.getElem_mem h') hx_gt hx_lt
  subst heq; exact hmj

lemma movesList_next_spec {n d : ℕ} {idx : ℕ} (h : idx < (movesList n d).length) :
    let m := (movesList n d)[idx]'h
    if m.2.2.val + 1 < n then
      MoveStateAt n d (idx + 1) m.1.val m.2.1.val (m.2.2.val + 1) false
    else if m.2.1.val + 2 < n then
      MoveStateAt n d (idx + 1) m.1.val (m.2.1.val + 1) (m.2.1.val + 2) false
    else if m.1.val + 1 < d then
      MoveStateAt n d (idx + 1) (m.1.val + 1) 0 1 false
    else
      MoveStateAt n d (idx + 1) (m.1.val + 1) (m.2.1.val + 1) (m.2.1.val + 2) true := by
  intro m
  have hab : m.2.1.val < m.2.2.val := (mem_movesList_iff m).mp (List.getElem_mem h)
  have hbn : m.2.2.val < n := m.2.2.isLt
  have hid : m.1.val < d := m.1.isLt
  by_cases h1 : m.2.2.val + 1 < n
  · simp only [h1, ↓reduceIte]
    let m' : Move n d := (m.1, m.2.1, ⟨m.2.2.val + 1, h1⟩)
    have hm'_mem : m' ∈ movesList n d := (mem_movesList_iff m').mpr (by dsimp [m']; omega)
    have hm'_lt : moveLt m m' := Or.inr ⟨rfl, Or.inr ⟨rfl, by dsimp [m']; omega⟩⟩
    have hm'_min : ∀ x ∈ movesList n d, moveLt m x → ¬ moveLt x m' := by
      intro x _ hx1 hx2
      unfold moveLt at hx1 hx2
      simp only [m', Fin.ext_iff] at hx1 hx2
      omega
    rcases movesList_succ_unique h m' hm'_mem hm'_lt hm'_min with ⟨h', hget⟩
    refine ⟨by omega, ?_⟩
    rw [dif_pos h', hget]; exact ⟨rfl, rfl, rfl, rfl⟩
  · simp only [h1, ↓reduceIte]
    by_cases h2 : m.2.1.val + 2 < n
    · simp only [h2, ↓reduceIte]
      let m' : Move n d := (m.1, ⟨m.2.1.val + 1, by omega⟩, ⟨m.2.1.val + 2, h2⟩)
      have hm'_mem : m' ∈ movesList n d := (mem_movesList_iff m').mpr (by dsimp [m']; omega)
      have hm'_lt : moveLt m m' := Or.inr ⟨rfl, Or.inl (by dsimp [m']; omega)⟩
      have hm'_min : ∀ x ∈ movesList n d, moveLt m x → ¬ moveLt x m' := by
        intro x hx hx1 hx2
        have hxab := (mem_movesList_iff x).mp hx
        have hxbn := x.2.2.isLt
        unfold moveLt at hx1 hx2
        simp only [m', Fin.ext_iff] at hx1 hx2
        omega
      rcases movesList_succ_unique h m' hm'_mem hm'_lt hm'_min with ⟨h', hget⟩
      refine ⟨by omega, ?_⟩
      rw [dif_pos h', hget]; exact ⟨rfl, rfl, rfl, rfl⟩
    · simp only [h2, ↓reduceIte]
      by_cases h3 : m.1.val + 1 < d
      · simp only [h3, ↓reduceIte]
        let m' : Move n d := (⟨m.1.val + 1, h3⟩, ⟨0, by omega⟩, ⟨1, by omega⟩)
        have hm'_mem : m' ∈ movesList n d := (mem_movesList_iff m').mpr (by dsimp [m']; omega)
        have hm'_lt : moveLt m m' := Or.inl (by dsimp [m']; omega)
        have hm'_min : ∀ x ∈ movesList n d, moveLt m x → ¬ moveLt x m' := by
          intro x hx hx1 hx2
          have hxab := (mem_movesList_iff x).mp hx
          have hxbn := x.2.2.isLt
          unfold moveLt at hx1 hx2
          simp only [m', Fin.ext_iff] at hx1 hx2
          omega
        rcases movesList_succ_unique h m' hm'_mem hm'_lt hm'_min with ⟨h', hget⟩
        refine ⟨by omega, ?_⟩
        rw [dif_pos h', hget]; exact ⟨rfl, rfl, rfl, rfl⟩
      · simp only [h3, ↓reduceIte]
        have hlast : ¬ (idx + 1 < (movesList n d).length) := by
          intro h'
          have hlt := (movesList_getElem_lt_iff h h').mpr (by omega)
          set x := (movesList n d)[idx + 1]'h'
          have hxab := (mem_movesList_iff x).mp (List.getElem_mem h')
          have hxid := x.1.isLt
          have hxbn := x.2.2.isLt
          unfold moveLt at hlt
          simp only [Fin.ext_iff] at hlt
          change _ at hlt
          have hm1 : ((movesList n d)[idx]'h).1.val = m.1.val := rfl
          have hm2 : ((movesList n d)[idx]'h).2.1.val = m.2.1.val := rfl
          have hm3 : ((movesList n d)[idx]'h).2.2.val = m.2.2.val := rfl
          omega
        refine ⟨by omega, ?_⟩
        rw [dif_neg hlast]

def initMoveProg (mi ma mb mdone eqF ltF t1 t2 : Reg) : Prog NK :=
  seqs [
    clear t1,
    clear t2,
    incNat t2,
    incNat t2,
    cmpNat t1 R_D eqF ltF,
    ifFlag ltF
      (seqs [
        cmpNat R_N t2 eqF ltF,
        ifFlag ltF
          (setFlag mdone true)
          (seqs [clear mi, clear ma, clear mb, incNat mb, setFlag mdone false])
      ])
      (setFlag mdone true)
  ]

def MoveRegsAt (n d : ℕ) (mi ma mb mdone : Reg) (idx : ℕ) (st : Stacks NK) : Prop :=
  idx ≤ (movesList n d).length ∧
  if h : idx < (movesList n d).length then
    st mdone = flagBool false ∧
    st mi = unaryNat ((movesList n d)[idx]'h).1.val ∧
    st ma = unaryNat ((movesList n d)[idx]'h).2.1.val ∧
    st mb = unaryNat ((movesList n d)[idx]'h).2.2.val
  else
    st mdone = flagBool true

lemma MoveRegsAt.of_eq {n d : ℕ} {mi ma mb mdone : Reg} {idx : ℕ} {st1 st2 : Stacks NK}
    (h : MoveRegsAt n d mi ma mb mdone idx st1)
    (h1 : st2 mi = st1 mi) (h2 : st2 ma = st1 ma) (h3 : st2 mb = st1 mb) (h4 : st2 mdone = st1 mdone) :
    MoveRegsAt n d mi ma mb mdone idx st2 := by
  refine ⟨h.1, ?_⟩
  have h' := h.2
  split_ifs with hlt
  · simp only [hlt, ↓reduceDIte] at h'
    exact ⟨h4.trans h'.1, h1.trans h'.2.1, h2.trans h'.2.2.1, h3.trans h'.2.2.2⟩
  · simp only [hlt, ↓reduceDIte] at h'
    exact h4.trans h'

lemma exec_initMoveProg {n d : ℕ} {mi ma mb mdone eqF ltF t1 t2 : Reg}
    (hmi : 20 ≤ mi.val) (hma : 20 ≤ ma.val) (hmb : 20 ≤ mb.val) (hmd : 20 ≤ mdone.val)
    (heq : 20 ≤ eqF.val) (hlt : 20 ≤ ltF.val) (ht1 : 20 ≤ t1.val) (ht2 : 20 ≤ t2.val)
    (h_el : eqF ≠ ltF) (h_t1t2 : t1 ≠ t2) (h_t1D : t1 ≠ R_D) (h_t2D : t2 ≠ R_D)
    (h_t1N : t1 ≠ R_N) (h_t2N : t2 ≠ R_N) (h_eN : eqF ≠ R_N) (h_lN : ltF ≠ R_N)
    (h_et2 : eqF ≠ t2) (h_lt2 : ltF ≠ t2)
    (h_mia : mi ≠ ma) (h_mib : mi ≠ mb) (h_mim : mi ≠ mdone)
    (h_mab : ma ≠ mb) (h_mam : ma ≠ mdone) (h_mbm : mb ≠ mdone)
    {st : Stacks NK} (hb : Bounded n d st)
    (hn : st R_N = unaryNat n) (hd : st R_D = unaryNat d) :
    Exec (initMoveProg mi ma mb mdone eqF ltF t1 t2) st (fun st' steps =>
      (Bounded n d st' ∧
        MoveRegsAt n d mi ma mb mdone 0 st' ∧
        (∀ r : Reg, 20 ≤ r.val → r ≠ mi → r ≠ ma → r ≠ mb → r ≠ mdone →
          r ≠ eqF → r ≠ ltF → r ≠ t1 → r ≠ t2 → st' r = st r)) ∧
      steps ≤ 12 * unitStep n d + 4) := by
  unfold initMoveProg seqs
  refine Exec.startK ?_
  refine Exec.bindB (b_clear t1 ht1 hb) fun hb => ?_
  refine Exec.bindB (b_clear t2 ht2 hb) fun hb => ?_
  refine Exec.bindB (b_incNat t2 ht2 hb (x := 0) (by simp) (nat_le_maxStackLen n d 1 (by omega))) fun hb => ?_
  refine Exec.bindB (b_incNat t2 ht2 hb (x := 1) (by simp) (nat_le_maxStackLen n d 2 (by omega))) fun hb => ?_
  refine Exec.bindB (b_cmpNat ht1 D heq hlt h_el hb (x := 0) (y := d)
    (by simp [Stacks.set_ne _ _ h_t1t2]) (by simp [Stacks.set_ne _ _ h_t2D.symm, Stacks.set_ne _ _ h_t1D.symm, hd])) fun hb => ?_
  refine Exec.ifFlagK hlt hb (b := decide (0 < d)) (by simp) fun hbF => ?_
  by_cases hd0 : 0 < d
  · simp only [hd0, decide_true, ↓reduceIte] at hbF ⊢
    unfold seqs
    refine Exec.bindB (b_cmpNat D ht2 heq hlt h_el hbF (x := n) (y := 2)
      (by simp [Stacks.set_ne _ _ h_lN.symm, Stacks.set_ne _ _ h_eN.symm,
        Stacks.set_ne _ _ h_t2N.symm, Stacks.set_ne _ _ h_t1N.symm, hn])
      (by simp [Stacks.set_ne _ _ h_lt2.symm, Stacks.set_ne _ _ h_et2.symm])) fun hbF => ?_
    refine Exec.ifFlagK hlt hbF (b := decide (n < 2)) (by simp) fun hb2 => ?_
    by_cases hn2 : n < 2
    · simp only [hn2, decide_true, ↓reduceIte] at hb2 ⊢
      refine Exec.lastB (b_setFlag mdone hmd true hb2) (fun hb2 => ?_) (by omega)
      have hlen0 : (movesList n d).length = 0 := (movesList_empty_iff n d).mpr (Or.inr hn2)
      refine ⟨hb2, ⟨Nat.zero_le _, ?_⟩, fun r _ _ _ _ h4 h5 h6 h7 h8 => by simp [h4, h5, h6, h7, h8]⟩
      rw [dif_neg (by omega)]; simp
    · simp only [hn2, decide_false, Bool.false_eq_true, ↓reduceIte] at hb2 ⊢
      unfold seqs
      refine Exec.bindB (b_clear mi hmi hb2) fun hb2 => ?_
      refine Exec.bindB (b_clear ma hma hb2) fun hb2 => ?_
      refine Exec.bindB (b_clear mb hmb hb2) fun hb2 => ?_
      refine Exec.bindB (b_incNat mb hmb hb2 (x := 0) (by simp) (nat_le_maxStackLen n d 1 (by omega))) fun hb2 => ?_
      refine Exec.lastB (b_setFlag mdone hmd false hb2) (fun hb2 => ?_) (by omega)
      rcases movesList_first (n := n) (d := d) hd0 (by omega) with ⟨h0, h01, h02, h03⟩
      refine ⟨hb2, ⟨Nat.zero_le _, ?_⟩,
        fun r _ h1 h2 h3 h4 h5 h6 h7 h8 => by simp [h1, h2, h3, h4, h5, h6, h7, h8]⟩
      rw [dif_pos h0]
      exact ⟨by simp, by simp [h_mim, h_mib, h_mia, h01], by simp [h_mam, h_mab, h02], by simp [h_mbm, h03]⟩
  · simp only [hd0, decide_false, Bool.false_eq_true, ↓reduceIte] at hbF ⊢
    refine Exec.lastB (b_setFlag mdone hmd true hbF) (fun hbF => ?_) (by omega)
    have hlen0 : (movesList n d).length = 0 := (movesList_empty_iff n d).mpr (Or.inl (by omega))
    refine ⟨hbF, ⟨Nat.zero_le _, ?_⟩, fun r _ _ _ _ h4 h5 h6 h7 h8 => by simp [h4, h5, h6, h7, h8]⟩
    rw [dif_neg (by omega)]; simp

def nextMoveProg (mi ma mb mdone eqF ltF : Reg) : Prog NK :=
  seqs [
    incNat mb,
    cmpNat mb R_N eqF ltF,
    ifFlag ltF
      .skip
      (seqs [
        incNat ma,
        copyNat ma mb,
        incNat mb,
        cmpNat mb R_N eqF ltF,
        ifFlag ltF
          .skip
          (seqs [
            incNat mi,
            cmpNat mi R_D eqF ltF,
            ifFlag ltF
              (seqs [clear ma, clear mb, incNat mb])
              (setFlag mdone true)
          ])
      ])
  ]

lemma exec_nextMoveProg {n d : ℕ} {mi ma mb mdone eqF ltF : Reg}
    (hmi : 20 ≤ mi.val) (hma : 20 ≤ ma.val) (hmb : 20 ≤ mb.val) (hmd : 20 ≤ mdone.val)
    (heq : 20 ≤ eqF.val) (hlt : 20 ≤ ltF.val)
    (h_el : eqF ≠ ltF)
    (h_mia : mi ≠ ma) (h_mib : mi ≠ mb) (h_mim : mi ≠ mdone) (h_mie : mi ≠ eqF) (h_mil : mi ≠ ltF)
    (h_mab : ma ≠ mb) (h_mam : ma ≠ mdone) (h_mae : ma ≠ eqF) (h_mal : ma ≠ ltF)
    (h_mbm : mb ≠ mdone) (h_mbe : mb ≠ eqF) (h_mbl : mb ≠ ltF)
    (h_mde : mdone ≠ eqF) (h_mdl : mdone ≠ ltF)
    (_h_miN : mi ≠ R_N) (h_maN : ma ≠ R_N) (h_mbN : mb ≠ R_N) (h_eN : eqF ≠ R_N) (h_lN : ltF ≠ R_N)
    (h_miD : mi ≠ R_D) (h_maD : ma ≠ R_D) (h_mbD : mb ≠ R_D) (h_eD : eqF ≠ R_D) (h_lD : ltF ≠ R_D)
    {idx : ℕ} (hidx : idx < (movesList n d).length)
    {st : Stacks NK} (hb : Bounded n d st)
    (hn : st R_N = unaryNat n) (hd : st R_D = unaryNat d)
    (hmr : MoveRegsAt n d mi ma mb mdone idx st) :
    Exec (nextMoveProg mi ma mb mdone eqF ltF) st (fun st' steps =>
      (Bounded n d st' ∧
        MoveRegsAt n d mi ma mb mdone (idx + 1) st' ∧
        (∀ r : Reg, 20 ≤ r.val → r ≠ mi → r ≠ ma → r ≠ mb → r ≠ mdone → r ≠ eqF → r ≠ ltF → st' r = st r)) ∧
      steps ≤ 12 * unitStep n d + 6) := by
  have hmr' := hmr.2
  simp only [hidx, ↓reduceDIte] at hmr'
  rcases hmr' with ⟨hmd0, hmi0, hma0, hmb0⟩
  set m := (movesList n d)[idx]'hidx
  have hab : m.2.1.val < m.2.2.val := (mem_movesList_iff m).mp (List.getElem_mem hidx)
  have hbn : m.2.2.val < n := m.2.2.isLt
  have hid : m.1.val < d := m.1.isLt
  have hspec := movesList_next_spec hidx
  change (if m.2.2.val + 1 < n then
      MoveStateAt n d (idx + 1) m.1.val m.2.1.val (m.2.2.val + 1) false
    else if m.2.1.val + 2 < n then
      MoveStateAt n d (idx + 1) m.1.val (m.2.1.val + 1) (m.2.1.val + 2) false
    else if m.1.val + 1 < d then
      MoveStateAt n d (idx + 1) (m.1.val + 1) 0 1 false
    else
      MoveStateAt n d (idx + 1) (m.1.val + 1) (m.2.1.val + 1) (m.2.1.val + 2) true) at hspec
  unfold nextMoveProg seqs
  refine Exec.startK ?_
  refine Exec.bindB (b_incNat mb hmb hb (x := m.2.2.val) hmb0 (nat_le_maxStackLen n d _ (by omega))) fun hb => ?_
  refine Exec.bindB (b_cmpNat hmb D heq hlt h_el hb (x := m.2.2.val + 1) (y := n)
    (by simp) (by simp [h_mbN.symm, hn])) fun hb => ?_
  refine Exec.ifFlagK hlt hb (b := decide (m.2.2.val + 1 < n)) (by simp) fun hb1 => ?_
  by_cases h1 : m.2.2.val + 1 < n
  · simp only [h1, decide_true, ↓reduceIte] at hb1 hspec ⊢
    refine Exec.skipK ⟨hb1, ⟨hspec.1, ?_⟩, fun r _ _ _ r3 _ r5 r6 => by simp [r3, r5, r6]⟩ (by omega)
    have hsp := hspec.2
    split_ifs with hlt'
    · simp only [hlt', ↓reduceDIte] at hsp
      exact ⟨by simp [h_mdl, h_mde, h_mbm.symm, hmd0],
        by simp [h_mil, h_mie, h_mib, hmi0, hsp.2.1],
        by simp [h_mal, h_mae, h_mab, hma0, hsp.2.2.1],
        by simp [h_mbl, h_mbe, hsp.2.2.2]⟩
    · simp only [hlt', ↓reduceDIte] at hsp; exact absurd hsp D
  · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte] at hb1 hspec ⊢
    unfold seqs
    refine Exec.bindB (b_incNat ma hma hb1 (x := m.2.1.val)
      (by simp [h_mal, h_mae, h_mab, hma0]) (nat_le_maxStackLen n d _ (by omega))) fun hb1 => ?_
    refine Exec.bindB (b_copyNat hma hmb h_mab hb1 (x := m.2.1.val + 1) (by simp)) fun hb1 => ?_
    refine Exec.bindB (b_incNat mb hmb hb1 (x := m.2.1.val + 1) (by simp)
      (nat_le_maxStackLen n d _ (by omega))) fun hb1 => ?_
    refine Exec.bindB (b_cmpNat hmb D heq hlt h_el hb1 (x := m.2.1.val + 2) (y := n)
      (by simp) (by simp [h_mbN.symm, h_maN.symm, h_lN.symm, h_eN.symm, hn])) fun hb1 => ?_
    refine Exec.ifFlagK hlt hb1 (b := decide (m.2.1.val + 2 < n)) (by simp) fun hb2 => ?_
    by_cases h2 : m.2.1.val + 2 < n
    · simp only [h2, decide_true, ↓reduceIte] at hb2 hspec ⊢
      refine Exec.skipK ⟨hb2, ⟨hspec.1, ?_⟩, fun r _ _ r2 r3 _ r5 r6 => by simp [r2, r3, r5, r6]⟩ (by omega)
      have hsp := hspec.2
      split_ifs with hlt'
      · simp only [hlt', ↓reduceDIte] at hsp
        exact ⟨by simp [h_mdl, h_mde, h_mbm.symm, h_mam.symm, hmd0],
          by simp [h_mil, h_mie, h_mib, h_mia, hmi0, hsp.2.1],
          by simp [h_mal, h_mae, h_mab, hsp.2.2.1],
          by simp [h_mbl, h_mbe, hsp.2.2.2]⟩
      · simp only [hlt', ↓reduceDIte] at hsp; exact absurd hsp D
    · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte] at hb2 hspec ⊢
      unfold seqs
      refine Exec.bindB (b_incNat mi hmi hb2 (x := m.1.val)
        (by simp [h_mil, h_mie, h_mib, h_mia, hmi0]) (nat_le_maxStackLen n d _ (by omega))) fun hb2 => ?_
      refine Exec.bindB (b_cmpNat hmi D heq hlt h_el hb2 (x := m.1.val + 1) (y := d)
        (by simp) (by simp [h_miD.symm, h_lD.symm, h_eD.symm, h_mbD.symm, h_maD.symm, hd])) fun hb2 => ?_
      refine Exec.ifFlagK hlt hb2 (b := decide (m.1.val + 1 < d)) (by simp) fun hb3 => ?_
      by_cases h3 : m.1.val + 1 < d
      · simp only [h3, decide_true, ↓reduceIte] at hb3 hspec ⊢
        unfold seqs
        refine Exec.bindB (b_clear ma hma hb3) fun hb3 => ?_
        refine Exec.bindB (b_clear mb hmb hb3) fun hb3 => ?_
        refine Exec.lastB (b_incNat mb hmb hb3 (x := 0) (by simp) (nat_le_maxStackLen n d 1 (by omega)))
          (fun hb3 => ?_) (by omega)
        refine ⟨hb3, ⟨hspec.1, ?_⟩, fun r _ r1 r2 r3 _ r5 r6 => by simp [r1, r2, r3, r5, r6]⟩
        have hsp := hspec.2
        split_ifs with hlt'
        · simp only [hlt', ↓reduceDIte] at hsp
          exact ⟨by simp [h_mbm.symm, h_mam.symm, h_mdl, h_mde, h_mim.symm, hmd0],
            by simp [h_mib, h_mia, h_mil, h_mie, hsp.2.1],
            by simp [h_mab, ← hsp.2.2.1],
            by simp [← hsp.2.2.2]⟩
        · simp only [hlt', ↓reduceDIte] at hsp; exact absurd hsp D
      · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte] at hb3 hspec ⊢
        refine Exec.lastB (b_setFlag mdone hmd true hb3) (fun hb3 => ?_) (by omega)
        refine ⟨hb3, ⟨hspec.1, ?_⟩, fun r _ r1 r2 r3 r4 r5 r6 => by simp [r1, r2, r3, r4, r5, r6]⟩
        have hsp := hspec.2
        split_ifs with hlt'
        · simp only [hlt', ↓reduceDIte] at hsp; exact absurd hsp.1 D
        · simp

def applyMoveProg (src dst mi ma mb t1 t2 : Reg) : Prog NK :=
  seqs [
    copyList src dst,
    mulNat mi R_N t1,
    addNat ma t1,
    mulNat mi R_N t2,
    addNat mb t2,
    listSwap dst t1 t2
  ]

lemma exec_applyMoveProg {n d : ℕ} {src dst mi ma mb t1 t2 : Reg}
    (hsrc : 20 ≤ src.val) (hdst : 20 ≤ dst.val) (hmi : 20 ≤ mi.val) (hma : 20 ≤ ma.val)
    (hmb : 20 ≤ mb.val) (ht1 : 20 ≤ t1.val) (ht2 : 20 ≤ t2.val)
    (h_sd : src ≠ dst) (h_dt1 : dst ≠ t1) (h_dt2 : dst ≠ t2) (h_t1t2 : t1 ≠ t2)
    (h_dmi : dst ≠ mi) (h_dma : dst ≠ ma) (h_dmb : dst ≠ mb)
    (h_t1mi : t1 ≠ mi) (h_t1ma : t1 ≠ ma) (h_t1mb : t1 ≠ mb) (h_t1N : t1 ≠ R_N)
    (_h_t2ma : t2 ≠ ma) (h_t2mb : t2 ≠ mb) (h_t2N : t2 ≠ R_N) (h_dN : dst ≠ R_N)
    (p : PermTuple n d) (m : Move n d)
    {st : Stacks NK} (hb : Bounded n d st)
    (hn : st R_N = unaryNat n)
    (hp : st src = encList (flatOfTuple p))
    (hmi0 : st mi = unaryNat m.1.val) (hma0 : st ma = unaryNat m.2.1.val) (hmb0 : st mb = unaryNat m.2.2.val) :
    Exec (applyMoveProg src dst mi ma mb t1 t2) st (fun st' steps =>
      (Bounded n d st' ∧
        st' dst = encList (flatOfTuple (applyMove p m)) ∧
        (∀ r : Reg, 20 ≤ r.val → r ≠ dst → r ≠ t1 → r ≠ t2 → st' r = st r)) ∧
      steps ≤ 6 * unitStep n d) := by
  have hi_lt : m.1.val < d := m.1.isLt
  have ha_lt : m.2.1.val < n := m.2.1.isLt
  have hb_lt : m.2.2.val < n := m.2.2.isLt
  have hidx_a : m.1.val * n + m.2.1.val < (flatOfTuple p).length := by
    rw [flatOfTuple_length]
    have := Nat.mul_le_mul_right n (show m.1.val + 1 ≤ d by omega); rw [add_mul, one_mul] at this; omega
  have hidx_b : m.1.val * n + m.2.2.val < (flatOfTuple p).length := by
    rw [flatOfTuple_length]
    have := Nat.mul_le_mul_right n (show m.1.val + 1 ≤ d by omega); rw [add_mul, one_mul] at this; omega
  have hswap := flatOfTuple_swap p m.1 m.2.1 m.2.2 hidx_a hidx_b
  unfold applyMoveProg seqs
  refine Exec.startK ?_
  refine Exec.bindB (b_copyList hsrc hdst h_sd hb hp) fun hb => ?_
  refine Exec.bindB (b_mulNat hmi D ht1 h_t1N.symm hb (x := m.1.val) (y := n)
    (by simp [h_dmi.symm, hmi0]) (by simp [h_dN.symm, hn]) (by omega) le_rfl) fun hb => ?_
  refine Exec.bindB (b_addNat hma ht1 h_t1ma.symm hb (a := m.2.1.val) (b := m.1.val * n)
    (by simp [h_t1ma.symm, h_dma.symm, hma0]) (by simp)
    (by have := mul_add_le_maxStackLen n d m.1.val m.2.1.val (by omega) (by omega); omega)) fun hb => ?_
  refine Exec.bindB (b_mulNat hmi D ht2 h_t2N.symm hb (x := m.1.val) (y := n)
    (by simp [h_t1mi.symm, h_dmi.symm, hmi0]) (by simp [h_t1N.symm, h_dN.symm, hn]) (by omega) le_rfl) fun hb => ?_
  refine Exec.bindB (b_addNat hmb ht2 h_t2mb.symm hb (a := m.2.2.val) (b := m.1.val * n)
    (by simp [h_t2mb.symm, h_t1mb.symm, h_dmb.symm, hmb0]) (by simp)
    (by have := mul_add_le_maxStackLen n d m.1.val m.2.2.val (by omega) (by omega); omega)) fun hb => ?_
  refine Exec.lastB (b_listSwap hdst ht1 ht2 h_dt1 h_dt2 hb
    (xs := flatOfTuple p) (i1 := m.1.val * n + m.2.1.val) (i2 := m.1.val * n + m.2.2.val)
    hidx_a hidx_b (by simp [h_dt2, h_dt1]) (by simp [h_t1t2, add_comm]) (by simp [add_comm])
    (by rw [hswap]; exact flatOfTuple_weight_le _)) (fun hb => ?_) (by omega)
  exact ⟨hb, by simp [hswap], fun r _ r1 r2 r3 => by simp [r1, r2, r3]⟩

def validChildCmpMove : Prog NK :=
  seqs [
    cmpNat R_VC_I2 R_VC_MI R_VC_EQ R_VC_LT,
    ifFlag R_VC_EQ
      (seqs [
        cmpNat R_VC_A2 R_VC_MA R_VC_EQ R_VC_LT,
        ifFlag R_VC_EQ
          (seqs [
            cmpNat R_VC_B2 R_VC_MB R_VC_EQ R_VC_LT,
            ifFlag R_VC_EQ (setFlag R_VC_OK true) .skip
          ])
          .skip
      ])
      .skip
  ]

def validChildDedupBody : Prog NK :=
  .seq validChildCmpMove
    (ifFlag R_VC_OK
      (setFlag R_VC_OK true)
      (seqs [
        applyMoveProg R_VC_P R_CAN_IN R_VC_I2 R_VC_A2 R_VC_B2 R_VC_T1 R_VC_T2,
        canonProg,
        cmpList R_CAN_OUT R_VC_C R_VC_EQ R_VC_LT,
        ifFlag R_VC_EQ
          .skip
          (seqs [
            nextMoveProg R_VC_I2 R_VC_A2 R_VC_B2 R_VC_MD2 R_VC_EQ R_VC_LT,
            .push R_VC_LF true
          ])
      ]))

def validChildProg : Prog NK :=
  seqs [
    setFlag R_VC_OK false,
    applyMoveProg R_VC_P R_CAN_IN R_VC_MI R_VC_MA R_VC_MB R_VC_T1 R_VC_T2,
    canonProg,
    copyList R_CAN_OUT R_VC_C,
    copyList R_VC_C R_PAR_IN,
    parentProg,
    ifFlag R_PAR_FOUND
      (seqs [
        cmpList R_PAR_OUT R_VC_P R_VC_EQ R_VC_LT,
        ifFlag R_VC_EQ
          (seqs [
            initMoveProg R_VC_I2 R_VC_A2 R_VC_B2 R_VC_MD2 R_VC_EQ R_VC_LT R_VC_T1 R_VC_T2,
            clear R_VC_LF,
            .push R_VC_LF true,
            .loop .whileTrue R_VC_LF validChildDedupBody
          ])
          .skip
      ])
      .skip
  ]

def validChildStep (n d : ℕ) : ℕ :=
  (d * (n * n) + 1) * (canonStep n d + 30 * unitStep n d + 30) +
    parentStep n d + canonStep n d + 40 * unitStep n d + 40

lemma validChildStep_poly : PolyBound validChildStep := by
  unfold validChildStep
  have hnn : PolyBound (fun n _ => n * n) := PolyBound.of_n.mul PolyBound.of_n
  have hdnn1 : PolyBound (fun n d => d * (n * n) + 1) := (PolyBound.of_d.mul hnn).add (PolyBound.const 1)
  have h30u := (PolyBound.const 30).mul unitStep_poly
  have h40u := (PolyBound.const 40).mul unitStep_poly
  have hbody := (canonStep_poly.add h30u).add (PolyBound.const 30)
  exact ((((hdnn1.mul hbody).add parentStep_poly).add canonStep_poly).add h40u).add (PolyBound.const 40)

set_option maxRecDepth 20000 in
lemma exec_validChildDedup {n d : ℕ} (p : PermTuple n d) {idx : ℕ}
    (hidx : idx < (movesList n d).length)
    (c : PermTuple n d) (hc : c = canonTuple (applyMove p ((movesList n d)[idx]'hidx)))
    (hpar : parentTuple c = some p) :
    ∀ (rem j : ℕ) (st0 : Stacks NK) (hsum : j + rem = idx),
      Bounded n d st0 →
      st0 R_N = unaryNat n → st0 R_D = unaryNat d →
      st0 R_VC_P = encList (flatOfTuple p) →
      st0 R_VC_MI = unaryNat ((movesList n d)[idx]'hidx).1.val →
      st0 R_VC_MA = unaryNat ((movesList n d)[idx]'hidx).2.1.val →
      st0 R_VC_MB = unaryNat ((movesList n d)[idx]'hidx).2.2.val →
      st0 R_VC_C = encList (flatOfTuple c) →
      st0 R_VC_OK = flagBool false →
      st0 R_VC_LF = [true] →
      MoveRegsAt n d R_VC_I2 R_VC_A2 R_VC_B2 R_VC_MD2 j st0 →
      (∀ (k : ℕ) (hk : k < j), canonTuple (applyMove p ((movesList n d)[k]'(by omega))) ≠ c) →
      Exec (.loop .whileTrue R_VC_LF validChildDedupBody) st0 (fun st1 s1 =>
        (Bounded n d st1 ∧
          st1 R_VC_OK = flagBool (validChildAt p idx).isSome ∧
          st1 R_VC_C = encList (flatOfTuple c) ∧
          PreservesFrom 83 st0 st1) ∧
        s1 ≤ (rem + 1) * (canonStep n d + 30 * unitStep n d + 30)) := by
  intro rem
  induction rem with
  | zero =>
    intro j st0 hsum hb0 hn0 hd0 hp0 hmi0 hma0 hmb0 hc0 hok0 hlf0 hmr0 hprev
    have hj_eq : j = idx := by omega
    subst hj_eq
    have hmr' := hmr0.2
    simp only [hidx, ↓reduceDIte] at hmr'
    rcases hmr' with ⟨_, hi2, ha2, hb2⟩
    have hbA : Bounded n d (st0.set R_VC_LF []) := hb0.set D (by simp)
    have hvc_some : validChildAt p j = some c :=
      (validChildAt_some_iff p c j).mpr ⟨hidx, hc.symm, hpar, hprev⟩
    have hcmp1 : Exec validChildCmpMove (st0.set R_VC_LF []) (fun stB sB =>
        (Bounded n d stB ∧ stB R_VC_OK = flagBool true ∧ stB R_VC_C = encList (flatOfTuple c) ∧
          stB R_VC_LF = [] ∧ PreservesFrom 83 st0 stB) ∧
        sB ≤ 5 * unitStep n d + 6) := by
      unfold validChildCmpMove seqs
      refine Exec.startK ?_
      refine Exec.bindB (b_cmpNat D D D D D hbA
        (x := ((movesList n d)[j]'hidx).1.val) (y := ((movesList n d)[j]'hidx).1.val)
        (by simp [hi2]) (by simp [hmi0])) fun hbA => ?_
      refine Exec.ifFlagK D hbA (b := true) (by simp) fun hb1 => ?_
      unfold seqs
      refine Exec.bindB (b_cmpNat D D D D D hb1
        (x := ((movesList n d)[j]'hidx).2.1.val) (y := ((movesList n d)[j]'hidx).2.1.val)
        (by simp [ha2]) (by simp [hma0])) fun hb1 => ?_
      refine Exec.ifFlagK D hb1 (b := true) (by simp) fun hb2' => ?_
      unfold seqs
      refine Exec.bindB (b_cmpNat D D D D D hb2'
        (x := ((movesList n d)[j]'hidx).2.2.val) (y := ((movesList n d)[j]'hidx).2.2.val)
        (by simp [hb2]) (by simp [hmb0])) fun hb2' => ?_
      refine Exec.ifFlagK D hb2' (b := true) (by simp) fun hb3 => ?_
      refine Exec.lastB (b_setFlag R_VC_OK D true hb3) (fun hb3 => ?_) (by omega)
      exact ⟨hb3, by simp, by simp [hc0], by simp,
        pf D _ |>.trans (pf D _ |>.trans
        (pf D _ |>.trans (pf D _ |>.trans
        (pf D _ |>.trans (pf D _ |>.trans
        (pf D _ |>.trans (pf D _ |>.trans
        (pf D _ |>.trans (pf D _ |>.trans
        (pf D _))))))))))⟩
    have hbody : Exec validChildDedupBody (st0.set R_VC_LF []) (fun stB sB =>
        (Bounded n d stB ∧ stB R_VC_OK = flagBool true ∧ stB R_VC_C = encList (flatOfTuple c) ∧
          stB R_VC_LF = [] ∧ PreservesFrom 83 st0 stB) ∧
        sB ≤ 10 * unitStep n d + 10) := by
      unfold validChildDedupBody
      refine Exec.startK ?_
      refine Exec.bindG hcmp1 ?_
      rintro stB ⟨hbB, hokB, hcB, hlfB, hprB⟩
      refine Exec.ifFlagK D hbB (b := true) hokB fun hbT => ?_
      refine Exec.lastB (b_setFlag R_VC_OK D true hbT) (fun hbT => ?_) (by omega)
      exact ⟨hbT, by simp, by simp [hcB], by simp [hlfB],
        hprB.trans (pf D _ |>.trans (pf D _))⟩
    rcases hbody with ⟨stB, sB, hbB, ⟨hbB', hokB, hcB, hlfB, hprB⟩, hsB⟩
    have hdone := BigStep.loop_empty .whileTrue R_VC_LF validChildDedupBody stB hlfB
    have hcomb := BigStep.loop_cont .whileTrue R_VC_LF validChildDedupBody st0 true [] stB stB [] [] sB 2 hlf0 rfl hbB hdone
    refine ⟨stB, 2 + sB + 2, by simpa using hcomb, ⟨hbB', by rw [hvc_some]; simpa using hokB, hcB, hprB⟩, by omega⟩
  | succ rem ih =>
    intro j st0 hsum hb0 hn0 hd0 hp0 hmi0 hma0 hmb0 hc0 hok0 hlf0 hmr0 hprev
    have hj_lt : j < (movesList n d).length := by omega
    have hmr' := hmr0.2
    simp only [hj_lt, ↓reduceDIte] at hmr'
    rcases hmr' with ⟨hmd2, hi2, ha2, hb2⟩
    set m2 := (movesList n d)[j]'hj_lt
    set m := (movesList n d)[idx]'hidx
    have hm_ne : m2 ≠ m := fun h => by
      have := (movesList_getElem_eq_iff hj_lt hidx).mp h
      omega
    have hbA : Bounded n d (st0.set R_VC_LF []) := hb0.set D (by simp)
    have hcmp : Exec validChildCmpMove (st0.set R_VC_LF []) (fun st1 s1 =>
        (Bounded n d st1 ∧
          st1 R_N = unaryNat n ∧ st1 R_D = unaryNat d ∧
          st1 R_VC_P = encList (flatOfTuple p) ∧
          st1 R_VC_MI = unaryNat m.1.val ∧ st1 R_VC_MA = unaryNat m.2.1.val ∧ st1 R_VC_MB = unaryNat m.2.2.val ∧
          st1 R_VC_C = encList (flatOfTuple c) ∧ st1 R_VC_OK = flagBool false ∧ st1 R_VC_LF = [] ∧
          MoveRegsAt n d R_VC_I2 R_VC_A2 R_VC_B2 R_VC_MD2 j st1 ∧
          PreservesFrom 83 st0 st1) ∧
        s1 ≤ 4 * unitStep n d + 6) := by
      unfold validChildCmpMove seqs
      refine Exec.startK ?_
      refine Exec.bindB (b_cmpNat D D D D D hbA
        (x := m2.1.val) (y := m.1.val) (by simp [hi2]) (by simp [hmi0])) fun hbA => ?_
      refine Exec.ifFlagK D hbA (b := decide (m2.1.val = m.1.val)) (by simp) fun hb1 => ?_
      by_cases hi_eq : m2.1.val = m.1.val
      · simp only [hi_eq, decide_true, ↓reduceIte] at hb1 ⊢
        unfold seqs
        refine Exec.bindB (b_cmpNat D D D D D hb1
          (x := m2.2.1.val) (y := m.2.1.val) (by simp [ha2]) (by simp [hma0])) fun hb1 => ?_
        refine Exec.ifFlagK D hb1 (b := decide (m2.2.1.val = m.2.1.val)) (by simp) fun hb2' => ?_
        by_cases ha_eq : m2.2.1.val = m.2.1.val
        · simp only [ha_eq, decide_true, ↓reduceIte] at hb2' ⊢
          have hb_ne : m2.2.2.val ≠ m.2.2.val := fun hb_eq => hm_ne (by
            rcases m2 with ⟨i2', a2', b2'⟩; rcases m with ⟨i', a', b'⟩
            exact Prod.ext (Fin.ext hi_eq) (Prod.ext (Fin.ext ha_eq) (Fin.ext hb_eq)))
          unfold seqs
          refine Exec.bindB (b_cmpNat D D D D D hb2'
            (x := m2.2.2.val) (y := m.2.2.val) (by simp [hb2]) (by simp [hmb0])) fun hb2' => ?_
          refine Exec.ifFlagK D hb2' (b := decide (m2.2.2.val = m.2.2.val)) (by simp) fun hb3 => ?_
          simp only [hb_ne, decide_false, Bool.false_eq_true, ↓reduceIte] at hb3 ⊢
          refine Exec.skipK ⟨hb3, by simp [hn0], by simp [hd0], by simp [hp0], by simp [hmi0], by simp [hma0],
            by simp [hmb0], by simp [hc0], by simp [hok0], by simp,
            hmr0.of_eq (by simp) (by simp) (by simp) (by simp),
            pf D _ |>.trans (pf D _ |>.trans
            (pf D _ |>.trans (pf D _ |>.trans
            (pf D _ |>.trans (pf D _ |>.trans
            (pf D _ |>.trans (pf D _ |>.trans
            (pf D _ |>.trans (pf D _)))))))))⟩ (by omega)
        · simp only [ha_eq, decide_false, Bool.false_eq_true, ↓reduceIte] at hb2' ⊢
          refine Exec.skipK ⟨hb2', by simp [hn0], by simp [hd0], by simp [hp0], by simp [hmi0], by simp [hma0],
            by simp [hmb0], by simp [hc0], by simp [hok0], by simp,
            hmr0.of_eq (by simp) (by simp) (by simp) (by simp),
            pf D _ |>.trans (pf D _ |>.trans
            (pf D _ |>.trans (pf D _ |>.trans
            (pf D _ |>.trans (pf D _ |>.trans
            (pf D _))))))⟩ (by omega)
      · simp only [hi_eq, decide_false, Bool.false_eq_true, ↓reduceIte] at hb1 ⊢
        refine Exec.skipK ⟨hb1, by simp [hn0], by simp [hd0], by simp [hp0], by simp [hmi0], by simp [hma0],
          by simp [hmb0], by simp [hc0], by simp [hok0], by simp,
          hmr0.of_eq (by simp) (by simp) (by simp) (by simp),
          pf D _ |>.trans (pf D _ |>.trans
          (pf D _ |>.trans (pf D _)))⟩ (by omega)
    set c2 := canonTuple (applyMove p m2)
    have hbody : Exec validChildDedupBody (st0.set R_VC_LF []) (fun stB sB =>
        (Bounded n d stB ∧
          stB R_N = unaryNat n ∧ stB R_D = unaryNat d ∧
          stB R_VC_P = encList (flatOfTuple p) ∧
          stB R_VC_MI = unaryNat m.1.val ∧ stB R_VC_MA = unaryNat m.2.1.val ∧ stB R_VC_MB = unaryNat m.2.2.val ∧
          stB R_VC_C = encList (flatOfTuple c) ∧ stB R_VC_OK = flagBool false ∧
          PreservesFrom 83 st0 stB ∧
          if c2 = c then stB R_VC_LF = []
          else stB R_VC_LF = [true] ∧ MoveRegsAt n d R_VC_I2 R_VC_A2 R_VC_B2 R_VC_MD2 (j + 1) stB) ∧
        sB ≤ canonStep n d + 26 * unitStep n d + 20) := by
      unfold validChildDedupBody
      refine Exec.startK ?_
      refine Exec.bindG hcmp ?_
      rintro st1 ⟨hb1, hn1, hd1, hp1, hmi1, hma1, hmb1, hc1, hok1, hlf1, hmr1, hpr1⟩
      refine Exec.ifFlagK D hb1 (b := false) hok1 fun hbF => ?_
      have hmr1' := hmr1.2
      simp only [hj_lt, ↓reduceDIte] at hmr1'
      unfold seqs
      refine Exec.bindG (exec_applyMoveProg D D D D D D
        D D D D D D D D
        D D D D D D D D
        p m2 hbF (by simp [hn1]) (by simp [hp1]) (by simp [hmr1'.2.1, m2]) (by simp [hmr1'.2.2.1, m2])
        (by simp [hmr1'.2.2.2, m2])) ?_
      rintro stA ⟨hbA', hcinA, hframeA⟩
      have hprA : PreservesFrom 83 st0 stA :=
        hpr1.trans (pf D _ |>.trans fun r hr =>
          hframeA r (by omega) (reg_ne_of_le_lt hr D) (reg_ne_of_le_lt hr D)
            (reg_ne_of_le_lt hr D))
      refine Exec.bindG (exec_canonProg (applyMove p m2) hbA'
        (by rw [hframeA R_N D D D D]; simp [hn1])
        (by rw [hframeA R_D D D D D]; simp [hd1])
        hcinA) ?_
      rintro stC ⟨hbC, houtC, hprC⟩
      have hkeep : ∀ r : Reg, 56 ≤ r.val → r ≠ R_VC_T1 → r ≠ R_VC_T2 → r ≠ R_VC_OK → stC r = st1 r := by
        intro r hr r1 r2 r3
        rw [hprC r hr, hframeA r (by omega) (reg_ne_of_le_lt hr D) r1 r2, Stacks.set_ne _ _ r3]
      refine Exec.bindB (b_cmpList D D D D D D
        D D D D hbC
        (xs := flatOfTuple c2) (ys := flatOfTuple c) houtC
        (by rw [hkeep R_VC_C D D D D]; exact hc1)) fun hbC => ?_
      refine Exec.ifFlagK D hbC (b := decide (flatOfTuple c2 = flatOfTuple c)) (by simp) fun hbE => ?_
      by_cases hceq : c2 = c
      · have hfeq : flatOfTuple c2 = flatOfTuple c := congrArg flatOfTuple hceq
        simp only [hfeq, decide_true, ↓reduceIte] at hbE ⊢
        refine Exec.skipK ⟨hbE,
          by simp [hkeep R_N D D D D, hn1],
          by simp [hkeep R_D D D D D, hd1],
          by simp [hkeep R_VC_P D D D D, hp1],
          by simp [hkeep R_VC_MI D D D D, hmi1],
          by simp [hkeep R_VC_MA D D D D, hma1],
          by simp [hkeep R_VC_MB D D D D, hmb1],
          by simp [hkeep R_VC_C D D D D, hc1],
          by simp [hprC R_VC_OK D, hframeA R_VC_OK D D D D],
          hprA.trans ((hprC.mono D).trans (pf D _ |>.trans
            (pf D _ |>.trans (pf D _)))),
          by rw [if_pos hceq]; simp [hkeep R_VC_LF D D D D, hlf1]⟩ (by omega)
      · have hfne : flatOfTuple c2 ≠ flatOfTuple c := fun h => hceq (flatOfTuple_inj h)
        simp only [hfne, decide_false, Bool.false_eq_true, ↓reduceIte] at hbE ⊢
        unfold seqs
        refine Exec.bindG (exec_nextMoveProg D D D D D D
          D D D D D D D D
          D D D D D D D D
          D D D D D D D D
          D hj_lt hbE
          (by simp [hkeep R_N D D D D, hn1])
          (by simp [hkeep R_D D D D D, hd1])
          (hmr1.of_eq
            (by simp [hkeep R_VC_I2 D D D D])
            (by simp [hkeep R_VC_A2 D D D D])
            (by simp [hkeep R_VC_B2 D D D D])
            (by simp [hkeep R_VC_MD2 D D D D]))) ?_
        rintro stN ⟨hbN, hmrN, hframeN⟩
        have hkeepN : ∀ r : Reg, 56 ≤ r.val → r ≠ R_VC_I2 → r ≠ R_VC_A2 → r ≠ R_VC_B2 →
            r ≠ R_VC_MD2 → r ≠ R_VC_EQ → r ≠ R_VC_LT → r ≠ R_VC_T1 → r ≠ R_VC_T2 → r ≠ R_VC_OK →
            stN r = st1 r := by
          intro r hr r1 r2 r3 r4 r5 r6 r7 r8 r9
          rw [hframeN r (by omega) r1 r2 r3 r4 r5 r6, Stacks.set_ne _ _ r5, Stacks.set_ne _ _ r6, Stacks.set_ne _ _ r5]
          exact hkeep r hr r7 r8 r9
        refine Exec.lastB (b_push_true R_VC_LF D hbN
          (by rw [hkeepN R_VC_LF D D D D D D
            D D D D]; exact hlf1)) (fun hbN => ?_) (by omega)
        have hprN : PreservesFrom 83 st0 stN :=
          hprA.trans ((hprC.mono D).trans (pf D _ |>.trans
            (pf D _ |>.trans (pf D _ |>.trans fun r hr =>
              hframeN r (by omega) (reg_ne_of_le_lt hr D) (reg_ne_of_le_lt hr D)
                (reg_ne_of_le_lt hr D) (reg_ne_of_le_lt hr D)
                (reg_ne_of_le_lt hr D) (reg_ne_of_le_lt hr D)))))
        refine ⟨hbN,
          by simp [hkeepN R_N D D D D D D D D D D, hn1],
          by simp [hkeepN R_D D D D D D D D D D D, hd1],
          by simp [hkeepN R_VC_P D D D D D D D D D D, hp1],
          by simp [hkeepN R_VC_MI D D D D D D D D D D, hmi1],
          by simp [hkeepN R_VC_MA D D D D D D D D D D, hma1],
          by simp [hkeepN R_VC_MB D D D D D D D D D D, hmb1],
          by simp [hkeepN R_VC_C D D D D D D D D D D, hc1],
          by rw [Stacks.set_ne _ _ D, hframeN R_VC_OK D D D D D D D]; simp [hprC R_VC_OK D, hframeA R_VC_OK D D D D],
          hprN.trans (pf D _), ?_⟩
        rw [if_neg hceq]
        exact ⟨by simp, hmrN.of_eq (by simp) (by simp) (by simp) (by simp)⟩
    rcases hbody with ⟨stB, sB, hbB, ⟨hbB', hnB, hdB, hpB, hmiB, hmaB, hmbB, hcB, hokB, hprB, hcont⟩, hsB⟩
    by_cases hceq : c2 = c
    · rw [if_pos hceq] at hcont
      have hdone := BigStep.loop_empty .whileTrue R_VC_LF validChildDedupBody stB hcont
      have hcomb := BigStep.loop_cont .whileTrue R_VC_LF validChildDedupBody st0 true [] stB stB [] [] sB 2 hlf0 rfl hbB hdone
      have hvc_none : validChildAt p idx = none := by
        cases hvc : validChildAt p idx with
        | none => rfl
        | some c' =>
          rcases (validChildAt_some_iff p c' idx).mp hvc with ⟨_, hce, _, hmin⟩
          have hc'eq : c' = c := by rw [← hce, hc]
          subst hc'eq
          exact absurd hceq (hmin j (by omega))
      refine ⟨stB, 2 + sB + 2, by simpa using hcomb, ⟨hbB', by rw [hvc_none]; simpa using hokB, hcB, hprB⟩, ?_⟩
      have h1 : canonStep n d + 30 * unitStep n d + 30 ≤ (rem + 1 + 1) * (canonStep n d + 30 * unitStep n d + 30) :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega
    · rw [if_neg hceq] at hcont
      rcases hcont with ⟨hlfB, hmrB⟩
      have hprev' : ∀ (k : ℕ) (hk : k < j + 1), canonTuple (applyMove p ((movesList n d)[k]'(by omega))) ≠ c := by
        intro k hk
        by_cases hkj : k = j
        · subst hkj; exact hceq
        · exact hprev k (by omega)
      rcases ih (j + 1) stB (by omega) hbB' hnB hdB hpB hmiB hmaB hmbB hcB hokB hlfB hmrB hprev' with
        ⟨stC, sC, hbC, ⟨hbC', hokC, hcC, hprC⟩, hsC⟩
      have hcomb := BigStep.loop_cont .whileTrue R_VC_LF validChildDedupBody st0 true [] stB stC [] [] sB sC hlf0 rfl hbB hbC
      refine ⟨stC, 2 + sB + sC, by simpa using hcomb, ⟨hbC', hokC, hcC, hprB.trans hprC⟩, ?_⟩
      have hstep : (rem + 1 + 1) * (canonStep n d + 30 * unitStep n d + 30) =
          (canonStep n d + 30 * unitStep n d + 30) + (rem + 1) * (canonStep n d + 30 * unitStep n d + 30) := by ring
      omega

lemma validChildStep_bound (n d U C P : ℕ) (idx : ℕ) (hidx : idx < d * (n * n)) :
    0 + U + 6 * U + C + U + U + P + 2 + U + 2 + (12 * U + 4) + U + U +
      (idx + 1) * (C + 30 * U + 30) ≤
    (d * (n * n) + 1) * (C + 30 * U + 30) + P + C + 40 * U + 40 := by
  have h1 : (idx + 1) * (C + 30 * U + 30) ≤ (d * (n * n) + 1) * (C + 30 * U + 30) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

set_option maxRecDepth 20000 in
lemma exec_validChildProg {n d : ℕ} (p : PermTuple n d) {idx : ℕ}
    (hidx : idx < (movesList n d).length)
    {st : Stacks NK} (hb : Bounded n d st)
    (hn : st R_N = unaryNat n) (hd : st R_D = unaryNat d)
    (hp : st R_VC_P = encList (flatOfTuple p))
    (hmi : st R_VC_MI = unaryNat ((movesList n d)[idx]'hidx).1.val)
    (hma : st R_VC_MA = unaryNat ((movesList n d)[idx]'hidx).2.1.val)
    (hmb : st R_VC_MB = unaryNat ((movesList n d)[idx]'hidx).2.2.val) :
    Exec validChildProg st (fun st' steps =>
      (Bounded n d st' ∧
        st' R_VC_OK = flagBool (validChildAt p idx).isSome ∧
        (∀ c : PermTuple n d, validChildAt p idx = some c →
          st' R_VC_C = encList (flatOfTuple c)) ∧
        PreservesFrom 83 st st') ∧
      steps ≤ validChildStep n d) := by
  set m := (movesList n d)[idx]'hidx
  set c := canonTuple (applyMove p m)
  have hidx_bound : idx < d * (n * n) := Nat.lt_of_lt_of_le hidx (movesList_length_le n d)
  unfold validChildProg seqs
  refine Exec.startK ?_
  refine Exec.bindB (b_setFlag R_VC_OK D false hb) fun hb => ?_
  refine Exec.bindG (exec_applyMoveProg D D D D D D
    D D D D D D D D
    D D D D D D D D
    p m hb (by simp [hn]) (by simp [hp]) (by simp [hmi]) (by simp [hma]) (by simp [hmb])) ?_
  rintro stA ⟨hbA, hcinA, hframeA⟩
  have hprA : PreservesFrom 83 st stA :=
    pf D _ |>.trans fun r hr =>
      hframeA r (by omega) (reg_ne_of_le_lt hr D) (reg_ne_of_le_lt hr D)
        (reg_ne_of_le_lt hr D)
  refine Exec.bindG (exec_canonProg (applyMove p m) hbA
    (by rw [hframeA R_N D D D D]; simp [hn])
    (by rw [hframeA R_D D D D D]; simp [hd])
    hcinA) ?_
  rintro stC ⟨hbC, houtC, hprC⟩
  have hkeepC : ∀ r : Reg, 56 ≤ r.val → r ≠ R_VC_T1 → r ≠ R_VC_T2 → r ≠ R_VC_OK → stC r = st r := by
    intro r hr r1 r2 r3
    rw [hprC r hr, hframeA r (by omega) (reg_ne_of_le_lt hr D) r1 r2, Stacks.set_ne _ _ r3]
  refine Exec.bindB (b_copyList D D D hbC (xs := flatOfTuple c) houtC) fun hbC => ?_
  refine Exec.bindB (b_copyList D D D hbC (xs := flatOfTuple c) (by simp)) fun hbC => ?_
  refine Exec.bindG (exec_parentProg c hbC
    (by simp [hkeepC R_N D D D D, hn])
    (by simp [hkeepC R_D D D D D, hd])
    (by simp)) ?_
  rintro stP ⟨hbP, hpfP, hpoutP, hprP⟩
  have hkeepP : ∀ r : Reg, 68 ≤ r.val → r ≠ R_VC_T1 → r ≠ R_VC_T2 → r ≠ R_VC_OK → r ≠ R_VC_C → stP r = st r := by
    intro r hr r1 r2 r3 r4
    rw [hprP r hr, Stacks.set_ne _ _ (reg_ne_of_le_lt hr D), Stacks.set_ne _ _ r4]
    exact hkeepC r (by omega) r1 r2 r3
  have hokP : stP R_VC_OK = flagBool false := by
    rw [hprP R_VC_OK D]; simp [hprC R_VC_OK D, hframeA R_VC_OK D D D D]
  have hcP : stP R_VC_C = encList (flatOfTuple c) := by
    rw [hprP R_VC_C D]; simp
  have hprP83 : PreservesFrom 83 st stP :=
    hprA.trans ((hprC.mono D).trans (pf D _ |>.trans
      (pf D _ |>.trans (hprP.mono D))))
  refine Exec.ifFlagK D hbP hpfP fun hbF => ?_
  cases hpar_eq : parentTuple c with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    have hvc_none : validChildAt p idx = none := by
      cases hvc : validChildAt p idx with
      | none => rfl
      | some c' =>
        rcases (validChildAt_some_iff p c' idx).mp hvc with ⟨_, hce, hpar', _⟩
        rw [← hce] at hpar'; rw [hpar_eq] at hpar'; simp at hpar'
    refine Exec.skipK ⟨hbF, by rw [hvc_none]; simp [hokP], fun c' hc' => by rw [hvc_none] at hc'; simp at hc',
      hprP83.trans (pf D _)⟩ ?_
    unfold validChildStep; omega
  | some par =>
    simp only [Option.isSome_some, ↓reduceIte]
    have hpoutF : (stP.set R_PAR_FOUND []) R_PAR_OUT = encList (flatOfTuple par) := by
      simp [hpoutP par hpar_eq]
    unfold seqs
    refine Exec.bindB (b_cmpList D D D D D D
      D D D D hbF
      (xs := flatOfTuple par) (ys := flatOfTuple p) hpoutF
      (by simp [hkeepP R_VC_P D D D D D, hp])) fun hbF => ?_
    refine Exec.ifFlagK D hbF (b := decide (flatOfTuple par = flatOfTuple p)) (by simp) fun hbE => ?_
    by_cases hpeq : par = p
    · have hfeq : flatOfTuple par = flatOfTuple p := congrArg flatOfTuple hpeq
      simp only [hfeq, decide_true, ↓reduceIte] at hbE ⊢
      subst hpeq
      unfold seqs
      refine Exec.bindG (exec_initMoveProg (mi := R_VC_I2) (ma := R_VC_A2) (mb := R_VC_B2) (mdone := R_VC_MD2)
        (eqF := R_VC_EQ) (ltF := R_VC_LT) (t1 := R_VC_T1) (t2 := R_VC_T2)
        D D D D D D D D
        D D D D D D D D
        D D D D D D D D
        hbE
        (by simp [hkeepP R_N D D D D D, hn])
        (by simp [hkeepP R_D D D D D D, hd])) ?_
      rintro stI ⟨hbI, hmrI, hframeI⟩
      have hkeepI : ∀ r : Reg, 68 ≤ r.val → r ≠ R_VC_I2 → r ≠ R_VC_A2 → r ≠ R_VC_B2 → r ≠ R_VC_MD2 →
          r ≠ R_VC_EQ → r ≠ R_VC_LT → r ≠ R_VC_T1 → r ≠ R_VC_T2 → stI r = stP r := by
        intro r hr r1 r2 r3 r4 r5 r6 r7 r8
        rw [hframeI r (by omega) r1 r2 r3 r4 r5 r6 r7 r8,
          Stacks.set_ne _ _ r5, Stacks.set_ne _ _ r6, Stacks.set_ne _ _ r5,
          Stacks.set_ne _ _ (reg_ne_of_le_lt hr D)]
      refine Exec.bindB (b_clear R_VC_LF D hbI) fun hbI => ?_
      refine Exec.bindB (b_push_true R_VC_LF D hbI (by simp)) fun hbI => ?_
      refine Exec.lastG (exec_validChildDedup par hidx c rfl hpar_eq idx 0 _ (by omega) hbI
        (by simp [hkeepI R_N D D D D D D D D D,
          hkeepP R_N D D D D D, hn])
        (by simp [hkeepI R_D D D D D D D D D D,
          hkeepP R_D D D D D D, hd])
        (by simp [hkeepI R_VC_P D D D D D D D D D,
          hkeepP R_VC_P D D D D D, hp])
        (by simp [hkeepI R_VC_MI D D D D D D D D D,
          hkeepP R_VC_MI D D D D D, hmi, m])
        (by simp [hkeepI R_VC_MA D D D D D D D D D,
          hkeepP R_VC_MA D D D D D, hma, m])
        (by simp [hkeepI R_VC_MB D D D D D D D D D,
          hkeepP R_VC_MB D D D D D, hmb, m])
        (by simp [hkeepI R_VC_C D D D D D D D D D, hcP])
        (by simp [hkeepI R_VC_OK D D D D D D D D D, hokP])
        (by simp)
        (hmrI.of_eq (by simp) (by simp) (by simp) (by simp))
        (fun _ hk => by omega)) ?_ ?_
      · rintro stD ⟨hbD, hokD, hcD, hprD⟩
        have hprI : PreservesFrom 83 stP stI := fun r hr =>
          hkeepI r (by omega) (reg_ne_of_le_lt hr D) (reg_ne_of_le_lt hr D)
            (reg_ne_of_le_lt hr D) (reg_ne_of_le_lt hr D) (reg_ne_of_le_lt hr D)
            (reg_ne_of_le_lt hr D) (reg_ne_of_le_lt hr D) (reg_ne_of_le_lt hr D)
        refine ⟨hbD, hokD, fun c' hc' => ?_, ?_⟩
        · have hc'eq : c' = c := by
            rcases (validChildAt_some_iff par c' idx).mp hc' with ⟨_, hce, _, _⟩
            exact hce.symm
          subst hc'eq; exact hcD
        · exact hprP83.trans (hprI.trans (pf D _ |>.trans
            (pf D _ |>.trans hprD)))
      · unfold validChildStep
        exact validChildStep_bound n d (unitStep n d) (canonStep n d) (parentStep n d) idx hidx_bound
    · have hfne : flatOfTuple par ≠ flatOfTuple p := fun h => hpeq (flatOfTuple_inj h)
      simp only [hfne, decide_false, Bool.false_eq_true, ↓reduceIte] at hbE ⊢
      have hvc_none : validChildAt p idx = none := by
        cases hvc : validChildAt p idx with
        | none => rfl
        | some c' =>
          rcases (validChildAt_some_iff p c' idx).mp hvc with ⟨_, hce, hpar', _⟩
          rw [← hce] at hpar'; rw [hpar_eq] at hpar'
          injection hpar' with hpp; exact absurd hpp hpeq
      refine Exec.skipK ⟨hbE, by rw [hvc_none]; simp [hokP], fun c' hc' => by rw [hvc_none] at hc'; simp at hc',
        hprP83.trans (pf D _ |>.trans (pf D _ |>.trans
        (pf D _ |>.trans (pf D _))))⟩ ?_
      unfold validChildStep; omega


def emitRowBit : Prog NK :=
  seqs [
    cmpNat R_EM_V R_EM_Y R_EM_EQ R_EM_LT,
    ifFlag R_EM_EQ (.emit (.bit true)) (.emit (.bit false)),
    incNat R_EM_Y
  ]

def emitListBody : Prog NK :=
  seqs [
    popHeadNat R_EM_LIST R_EM_V R_EM_HAS,
    ifFlag R_EM_HAS
      (seqs [
        clear R_EM_Y,
        copyNat R_N R_EM_CNTY,
        .loop .whileFalse R_EM_CNTY emitRowBit,
        .push R_EM_LF true
      ])
      .skip
  ]

def emitRecordProg (src : Reg) : Prog NK :=
  seqs [
    copyList src R_EM_LIST,
    clear R_EM_LF,
    .push R_EM_LF true,
    .loop .whileTrue R_EM_LF emitListBody,
    .emit .delimiter
  ]

def emitStep (n d : ℕ) : ℕ :=
  (d * n + 1) * (n * (2 * unitStep n d + 5) + 4 * unitStep n d + 10) + 3 * unitStep n d + 10

lemma emitStep_poly : PolyBound emitStep := by
  unfold emitStep
  have hdn1 : PolyBound (fun n d => d * n + 1) :=
    (PolyBound.of_d.mul PolyBound.of_n).add (PolyBound.const 1)
  have h2u : PolyBound (fun n d => 2 * unitStep n d + 5) :=
    ((PolyBound.const 2).mul unitStep_poly).add (PolyBound.const 5)
  have h4u := (PolyBound.const 4).mul unitStep_poly
  have h3u := (PolyBound.const 3).mul unitStep_poly
  have hmid := ((PolyBound.of_n.mul h2u).add h4u).add (PolyBound.const 10)
  exact ((hdn1.mul hmid).add h3u).add (PolyBound.const 10)

lemma range_reverse_flatMap_eq_finRange {α : Type*} (n : ℕ) (f : ℕ → α) :
    (List.range n).reverse.flatMap (fun k => [f (n - (k + 1))]) =
      (List.finRange n).map (fun y => f y.val) := by
  have hfm : ∀ (l : List ℕ) (g : ℕ → α), l.flatMap (fun k => [g k]) = l.map g := by
    intro l g
    induction l with
    | nil => rfl
    | cons a l ih => simp [ih]
  rw [hfm]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_map, List.length_finRange] at h2
    simp only [List.getElem_map, List.getElem_reverse, List.length_range, List.getElem_range,
      List.getElem_finRange]
    congr 1; simp only [Fin.val_cast]; omega

lemma runs_emitRow {n d : ℕ} (v : ℕ) {st : Stacks NK} (hb : Bounded n d st)
    (hv : st R_EM_V = unaryNat v) (hy : st R_EM_Y = unaryNat 0) (hcnt : st R_EM_CNTY = unaryNat n) :
    Runs (.loop .whileFalse R_EM_CNTY emitRowBit) st (fun st' out steps =>
      (Bounded n d st' ∧
        out = (List.finRange n).map (fun y => Out.bit (decide (v = y.val))) ∧
        st' R_EM_LIST = st R_EM_LIST ∧ st' R_EM_LF = st R_EM_LF ∧
        PreservesFrom 91 st st') ∧
      steps ≤ n * (2 * unitStep n d + 5) + 2) := by
  let Inv : ℕ → Stacks NK → Prop := fun k stX =>
    k ≤ n ∧
    stX R_EM_V = unaryNat v ∧
    stX R_EM_Y = unaryNat (n - k) ∧
    stX R_EM_LIST = st R_EM_LIST ∧
    stX R_EM_LF = st R_EM_LF ∧
    PreservesFrom 91 st stX
  have hloop := Runs.forLoopB R_EM_CNTY D emitRowBit Inv
    (fun k => [Out.bit (decide (v = n - (k + 1)))]) (2 * unitStep n d + 3)
    (by
      intro k stX w ⟨hk, h1, h2, h3, h4, hpr⟩
      exact ⟨hk, by simp [h1], by simp [h2], by simp [h3], by simp [h4],
        hpr.trans (PreservesFrom.set D w)⟩)
    (by
      intro k stX hbX ⟨hk, hvX, hyX, hlX, hlfX, hprX⟩ hcntX
      set y := n - (k + 1)
      have hy_lt : y < n := by omega
      unfold emitRowBit seqs
      have hsub : Runs (cmpNat R_EM_V R_EM_Y R_EM_EQ R_EM_LT |>.seq
          ((ifFlag R_EM_EQ (.emit (.bit true)) (.emit (.bit false))).seq (incNat R_EM_Y))) stX
          (fun stY outY sY =>
            (Bounded n d stY ∧ Inv k stY ∧ stY R_EM_CNTY = unaryNat k ∧
              outY = [Out.bit (decide (v = y))]) ∧ sY ≤ 2 * unitStep n d + 3) := by
        refine Runs.startK ?_
        refine Runs.bindB (b_cmpNat D D D D D hbX
          (x := v) (y := y) hvX hyX) fun hbX => ?_
        refine Runs.bindR (Q := fun st1 o1 =>
            Bounded n d st1 ∧
            st1 R_EM_V = unaryNat v ∧ st1 R_EM_Y = unaryNat y ∧
            st1 R_EM_LIST = st R_EM_LIST ∧ st1 R_EM_LF = st R_EM_LF ∧
            st1 R_EM_CNTY = unaryNat k ∧ PreservesFrom 91 st st1 ∧
            o1 = [Out.bit (decide (v = y))])
          (B1 := 3) ?_ ?_
        · refine Runs.startK ?_
          refine Runs.ifFlagK D hbX (b := decide (v = y)) (by simp) fun hbF => ?_
          by_cases hvy : v = y
          · simp only [hvy, decide_true, ↓reduceIte] at hbF ⊢
            refine Runs.emitK ⟨hbF, by simp [hvX, hvy], by simp [hyX], by simp [hlX], by simp [hlfX],
              by simp [hcntX],
              hprX.trans (pf D _ |>.trans (pf D _ |>.trans
                (pf D _))), rfl⟩ (by omega)
          · simp only [hvy, decide_false, Bool.false_eq_true, ↓reduceIte] at hbF ⊢
            refine Runs.emitK ⟨hbF, by simp [hvX], by simp [hyX], by simp [hlX], by simp [hlfX],
              by simp [hcntX],
              hprX.trans (pf D _ |>.trans (pf D _ |>.trans
                (pf D _))), rfl⟩ (by omega)
        · rintro st1 o1 ⟨hb1, hv1, hy1, hl1, hlf1, hcnt1, hpr1, ho1⟩
          refine Runs.lastB (b_incNat R_EM_Y D hb1 hy1 (nat_le_maxStackLen n d _ (by omega)))
            (fun hb1 => ?_) (by omega)
          have hsucc : n - k = y + 1 := by omega
          exact ⟨hb1, ⟨by omega, by simp [hv1], by simp [hsucc], by simp [hl1], by simp [hlf1],
            hpr1.trans (pf D _)⟩, by simp [hcnt1], by simp [ho1]⟩
      exact Runs.mono hsub (fun _ _ _ ⟨⟨h1, h2, h3, h4⟩, hs⟩ => ⟨h1, h2, h3, h4, hs⟩))
    n st hb ⟨le_rfl, hv, by simpa using hy, rfl, rfl, PreservesFrom.refl 91 st⟩ hcnt
  refine Runs.mono hloop ?_
  rintro st' out s ⟨hb', ⟨_, _, _, hl', hlf', hpr'⟩, _, hout, hs⟩
  refine ⟨⟨hb', ?_, hl', hlf', hpr'⟩, by omega⟩
  rw [hout]
  exact range_reverse_flatMap_eq_finRange n (fun y => Out.bit (decide (v = y)))

lemma runs_emitList {n d : ℕ} : ∀ (xs : List ℕ) (st : Stacks NK),
    Bounded n d st → st R_N = unaryNat n → st R_EM_LIST = encList xs → st R_EM_LF = [true] →
    Runs (.loop .whileTrue R_EM_LF emitListBody) st (fun st' out steps =>
      (Bounded n d st' ∧
        out = xs.flatMap (fun v => (List.finRange n).map fun y => Out.bit (decide (v = y.val))) ∧
        PreservesFrom 91 st st') ∧
      steps ≤ (xs.length + 1) * (n * (2 * unitStep n d + 5) + 4 * unitStep n d + 10) + 4) := by
  intro xs
  induction xs with
  | nil =>
    intro st hb hn hl hlf
    have hb0 : Bounded n d (st.set R_EM_LF []) := hb.set D (by simp)
    have hbody : Runs emitListBody (st.set R_EM_LF []) (fun st1 o1 s1 =>
        (Bounded n d st1 ∧ o1 = [] ∧ st1 R_EM_LF = [] ∧ PreservesFrom 91 st st1) ∧
        s1 ≤ unitStep n d + 2) := by
      unfold emitListBody seqs
      refine Runs.startK ?_
      refine Runs.bindB (b_popHeadNat_nil D D D D D D
        hb0 (by simp [hl])) fun hb0 => ?_
      refine Runs.ifFlagK D hb0 (b := false) (by simp) fun hbF => ?_
      refine Runs.skipK ⟨hbF, rfl, by simp,
        pf D _ |>.trans (pf D _ |>.trans
          (pf D _ |>.trans (pf D _)))⟩ (by omega)
    rcases hbody with ⟨st1, o1, s1, hbig1, ⟨hb1, ho1, hlf1, hpr1⟩, hs1⟩
    have hdone := BigStep.loop_empty .whileTrue R_EM_LF emitListBody st1 hlf1
    have hcomb := BigStep.loop_cont .whileTrue R_EM_LF emitListBody st true [] st1 st1 o1 [] s1 2
      hlf rfl hbig1 hdone
    refine ⟨st1, o1 ++ [], 2 + s1 + 2, hcomb, ⟨hb1, by simp [ho1], hpr1⟩, ?_⟩
    simp only [List.length_nil, zero_add, one_mul]; omega
  | cons v vs ih =>
    intro st hb hn hl hlf
    have hb0 : Bounded n d (st.set R_EM_LF []) := hb.set D (by simp)
    have hbody : Runs emitListBody (st.set R_EM_LF []) (fun st1 o1 s1 =>
        (Bounded n d st1 ∧
          o1 = (List.finRange n).map (fun y => Out.bit (decide (v = y.val))) ∧
          st1 R_N = unaryNat n ∧ st1 R_EM_LIST = encList vs ∧ st1 R_EM_LF = [true] ∧
          PreservesFrom 91 st st1) ∧
        s1 ≤ n * (2 * unitStep n d + 5) + 4 * unitStep n d + 4) := by
      unfold emitListBody seqs
      refine Runs.startK ?_
      refine Runs.bindB (b_popHeadNat_cons D D D D D D
        hb0 (x := v) (xs := vs) (by simp [hl])) fun hb0 => ?_
      refine Runs.ifFlagK D hb0 (b := true) (by simp) fun hbF => ?_
      simp only [↓reduceIte]
      unfold seqs
      refine Runs.bindB (b_clear R_EM_Y D hbF) fun hbF => ?_
      refine Runs.bindB (b_copyNat D D D hbF (x := n) (by simp [hn])) fun hbF => ?_
      refine Runs.bindR (runs_emitRow v hbF (by simp) (by simp) (by simp)) ?_
      rintro stR oR ⟨hbR, hoR, hlR, hlfR, hprR⟩
      refine Runs.lastB (b_push_true R_EM_LF D hbR (by simp [hlfR])) (fun hbR => ?_) (by omega)
      have hpr0 : PreservesFrom 91 st (((((((st.set R_EM_LF []).set R_EM_V (unaryNat v)).set R_EM_LIST (encList vs)).set
          R_EM_HAS [true]).set R_EM_HAS []).set R_EM_Y []).set R_EM_CNTY (unaryNat n)) :=
        pf D _ |>.trans (pf D _ |>.trans
          (pf D _ |>.trans (pf D _ |>.trans
          (pf D _ |>.trans (pf D _ |>.trans
          (pf D _))))))
      have hprAll : PreservesFrom 91 st stR := hpr0.trans hprR
      exact ⟨hbR, by simp [hoR], by rw [Stacks.set_ne _ _ D, hprAll R_N D, hn],
        by simp [hlR], by simp, hprAll.trans (pf D _)⟩
    rcases hbody with ⟨st1, o1, s1, hbig1, ⟨hb1, ho1, hn1, hl1, hlf1, hpr1⟩, hs1⟩
    rcases ih st1 hb1 hn1 hl1 hlf1 with ⟨st2, o2, s2, hbig2, ⟨hb2, ho2, hpr2⟩, hs2⟩
    have hcomb := BigStep.loop_cont .whileTrue R_EM_LF emitListBody st true [] st1 st2 o1 o2 s1 s2
      hlf rfl hbig1 hbig2
    refine ⟨st2, o1 ++ o2, 2 + s1 + s2, hcomb, ⟨hb2, by simp [ho1, ho2], hpr1.trans hpr2⟩, ?_⟩
    set B := n * (2 * unitStep n d + 5) + 4 * unitStep n d + 10
    have hlen : (v :: vs).length + 1 = (vs.length + 1) + 1 := by simp
    rw [hlen, add_mul, one_mul]
    omega

lemma runs_emitRecordProg {n d : ℕ} {src : Reg} (hsrc : 91 ≤ src.val)
    (s : PermTuple n d) {st : Stacks NK} (hb : Bounded n d st)
    (hn : st R_N = unaryNat n) (hs : st src = encList (flatOfTuple s)) :
    Runs (emitRecordProg src) st (fun st' out steps =>
      (Bounded n d st' ∧ out = record s ∧ PreservesFrom 91 st st') ∧
      steps ≤ emitStep n d) := by
  have hne : src ≠ R_EM_LIST := reg_ne_of_le_lt hsrc D
  unfold emitRecordProg seqs
  refine Runs.startK ?_
  refine Runs.bindB (b_copyList (by omega) D hne hb hs) fun hb => ?_
  refine Runs.bindB (b_clear R_EM_LF D hb) fun hb => ?_
  refine Runs.bindB (b_push_true R_EM_LF D hb (by simp)) fun hb => ?_
  refine Runs.bindR (runs_emitList (flatOfTuple s) _ hb (by simp [hn]) (by simp) (by simp)) ?_
  rintro stL oL ⟨hbL, hoL, hprL⟩
  refine Runs.emitK ⟨hbL, ?_, ?_⟩ ?_
  · rw [hoL]
    exact recordFromFlat_flatOfTuple s
  · exact (pf D _ |>.trans (pf D _ |>.trans
      (pf D _ |>.trans hprL)))
  · rw [flatOfTuple_length]
    unfold emitStep; omega

def TourInv {n d : ℕ} (curr : PermTuple n d) (idx : ℕ) (st : Stacks NK) : Prop :=
  Bounded n d st ∧
  st R_N = unaryNat n ∧
  st R_D = unaryNat d ∧
  st R_CURR = encList (flatOfTuple curr) ∧
  MoveRegsAt n d R_MI R_MA R_MB R_MOVES_DONE idx st ∧
  st R_DONE = []

lemma bounded_preambleStacks (n d : ℕ) : Bounded n d (preambleStacks R_N R_D n d) := by
  refine ⟨fun r hr => ?_, fun r => ?_⟩
  · have h1 : r ≠ R_D := reg_ne_of_lt_le hr D
    have h2 : r ≠ R_N := reg_ne_of_lt_le hr D
    simp [preambleStacks, h1, h2]
  · by_cases hD : r = R_D
    · subst hD; simp [preambleStacks]; exact nat_le_maxStackLen n d d (by omega)
    · by_cases hN : r = R_N
      · subst hN; simp [preambleStacks, hD]; exact nat_le_maxStackLen n d n (by omega)
      · simp [preambleStacks, hD, hN]

def initRootProg : Prog NK :=
  seqs [
    makeIdTuple R_N R_D R_CURR,
    initMoveProg R_MI R_MA R_MB R_MOVES_DONE R_BT_EQ R_BT_LT R_BT_T1 R_BT_T2,
    setFlag R_DONE false,
    emitRecordProg R_CURR
  ]

def initRootStep (n d : ℕ) : ℕ :=
  emitStep n d + 14 * unitStep n d + 4

lemma initRootStep_poly : PolyBound initRootStep := by
  unfold initRootStep
  exact (emitStep_poly.add ((PolyBound.const 14).mul unitStep_poly)).add (PolyBound.const 4)

lemma runs_initRootProg (n d : ℕ) :
    Runs initRootProg (preambleStacks R_N R_D n d) (fun st' out steps =>
      (TourInv (rootTuple n d) 0 st' ∧ out = record (rootTuple n d)) ∧
      steps ≤ initRootStep n d) := by
  have hb0 : Bounded n d (preambleStacks R_N R_D n d) := bounded_preambleStacks n d
  have hn0 : preambleStacks R_N R_D n d R_N = unaryNat n := by simp [preambleStacks, unaryNat]
  have hd0 : preambleStacks R_N R_D n d R_D = unaryNat d := by simp [preambleStacks, unaryNat]
  unfold initRootProg seqs
  refine Runs.startK ?_
  refine Runs.bindB (b_makeIdTuple D D D D D hb0 hn0 hd0) fun hb1 => ?_
  refine Runs.bindG (exec_initMoveProg (mi := R_MI) (ma := R_MA) (mb := R_MB) (mdone := R_MOVES_DONE)
    (eqF := R_BT_EQ) (ltF := R_BT_LT) (t1 := R_BT_T1) (t2 := R_BT_T2)
    D D D D D D D D
    D D D D D D D D
    D D D D D D D D
    hb1 (by simp [hn0]) (by simp [hd0])) ?_
  rintro stI ⟨hbI, hmrI, hframeI⟩
  have hnI : stI R_N = unaryNat n := by
    rw [hframeI R_N D D D D D
      D D D D]; simp [hn0]
  have hdI : stI R_D = unaryNat d := by
    rw [hframeI R_D D D D D D
      D D D D]; simp [hd0]
  have hcI : stI R_CURR = encList (flatOfTuple (rootTuple n d)) := by
    rw [hframeI R_CURR D D D D D
      D D D D]; simp
  refine Runs.bindB (b_setFlag R_DONE D false hbI) fun hb2 => ?_
  refine Runs.lastR (runs_emitRecordProg D (rootTuple n d) hb2 (by simp [hnI]) (by simp [hcI])) ?_ ?_
  · rintro stE outE ⟨hbE, houtE, hprE⟩
    refine ⟨⟨hbE, ?_, ?_, ?_, ?_, ?_⟩, houtE⟩
    · rw [hprE R_N D]; simp [hnI]
    · rw [hprE R_D D]; simp [hdI]
    · rw [hprE R_CURR D]; simp [hcI]
    · exact hmrI.of_eq
        (by rw [hprE R_MI D]; simp)
        (by rw [hprE R_MA D]; simp)
        (by rw [hprE R_MB D]; simp)
        (by rw [hprE R_MOVES_DONE D]; simp)
    · rw [hprE R_DONE D]; simp
  · unfold initRootStep; omega

def backtrackFindBody : Prog NK :=
  seqs [
    applyMoveProg R_BT_PAR R_CAN_IN R_BT_I R_BT_A R_BT_B R_BT_T1 R_BT_T2,
    canonProg,
    cmpList R_CAN_OUT R_CURR R_BT_EQ R_BT_LT,
    ifFlag R_BT_EQ
      .skip
      (seqs [
        nextMoveProg R_BT_I R_BT_A R_BT_B R_BT_DONE R_BT_EQ R_BT_LT,
        .push R_BT_LF true
      ])
  ]

lemma exec_backtrackFind {n d : ℕ} (curr par : PermTuple n d)
    (hcan : canonTuple curr = curr) (hpar : parentTuple curr = some par) :
    ∀ (rem j : ℕ) (st0 : Stacks NK),
      j + rem = firstMoveIdx par curr →
      Bounded n d st0 →
      st0 R_N = unaryNat n → st0 R_D = unaryNat d →
      st0 R_CURR = encList (flatOfTuple curr) →
      st0 R_BT_PAR = encList (flatOfTuple par) →
      st0 R_BT_LF = [true] →
      MoveRegsAt n d R_BT_I R_BT_A R_BT_B R_BT_DONE j st0 →
      Exec (.loop .whileTrue R_BT_LF backtrackFindBody) st0 (fun st' steps =>
        (Bounded n d st' ∧
          MoveRegsAt n d R_BT_I R_BT_A R_BT_B R_BT_DONE (firstMoveIdx par curr) st' ∧
          (∀ r : Reg, 91 ≤ r.val → r.val ≤ 101 → r ≠ R_BT_LF → st' r = st0 r)) ∧
        steps ≤ (rem + 1) * (canonStep n d + 20 * unitStep n d + 12)) := by
  rcases exists_unique_validChildAt hcan hpar with ⟨idx0, hvc0, _⟩
  have htarget_eq : firstMoveIdx par curr = idx0 := firstMoveIdx_eq_of_validChildAt hvc0
  rw [← htarget_eq] at hvc0
  rcases (validChildAt_some_iff par curr (firstMoveIdx par curr)).mp hvc0 with ⟨htarget_lt, htarget_hit, _, htarget_min⟩
  intro rem
  induction rem with
  | zero =>
    intro j st0 hsum hb0 hn0 hd0 hcurr0 hpar0 hlf0 hmr0
    have hjeq : j = firstMoveIdx par curr := by omega
    subst hjeq
    have hb1 : Bounded n d (st0.set R_BT_LF []) := hb0.set D (by simp)
    have hmr1 := hmr0.2
    simp only [htarget_lt, ↓reduceDIte] at hmr1
    rcases hmr1 with ⟨hmd1, hmi1, hma1, hmb1⟩
    set m := (movesList n d)[firstMoveIdx par curr]'htarget_lt
    have hbody : Exec backtrackFindBody (st0.set R_BT_LF []) (fun st1 s1 =>
        (Bounded n d st1 ∧
          MoveRegsAt n d R_BT_I R_BT_A R_BT_B R_BT_DONE (firstMoveIdx par curr) st1 ∧
          st1 R_BT_LF = [] ∧
          (∀ r : Reg, 91 ≤ r.val → r.val ≤ 101 → r ≠ R_BT_LF → st1 r = st0 r)) ∧
        s1 ≤ canonStep n d + 7 * unitStep n d + 2) := by
      unfold backtrackFindBody seqs
      refine Exec.startK ?_
      refine Exec.bindG (exec_applyMoveProg (src := R_BT_PAR) (dst := R_CAN_IN)
        (mi := R_BT_I) (ma := R_BT_A) (mb := R_BT_B) (t1 := R_BT_T1) (t2 := R_BT_T2)
        D D D D D D D
        D D D D D D D
        D D D D D D D D
        par m hb1 (by simp [hn0]) (by simp [hpar0]) (by simp [hmi1]) (by simp [hma1]) (by simp [hmb1])) ?_
      rintro stA ⟨hbA, hcanInA, hframeA⟩
      have hkeepA : ∀ r : Reg, 91 ≤ r.val → r.val ≤ 105 → stA r = (st0.set R_BT_LF []) r := fun r h1 h2 =>
        hframeA r (by omega) (reg_ne_of_le_lt h1 D)
          (reg_ne_of_lt_le (k := 106) (by omega) D) (reg_ne_of_lt_le (k := 106) (by omega) D)
      refine Exec.bindG (exec_canonProg (applyMove par m) hbA
        (by rw [hkeepA R_N D D]; simp [hn0])
        (by rw [hkeepA R_D D D]; simp [hd0]) hcanInA) ?_
      rintro stC ⟨hbC, hcanOutC, hprC⟩
      have hkeepC : ∀ r : Reg, 91 ≤ r.val → r.val ≤ 105 → stC r = (st0.set R_BT_LF []) r := fun r h1 h2 =>
        (hprC r (by omega)).trans (hkeepA r h1 h2)
      refine Exec.bindB (b_cmpList D D D D
        D D D D D D hbC
        (xs := flatOfTuple (canonTuple (applyMove par m))) (ys := flatOfTuple curr)
        hcanOutC (by rw [hkeepC R_CURR D D]; simp [hcurr0])) fun hbC => ?_
      refine Exec.ifFlagK D hbC (b := decide (flatOfTuple (canonTuple (applyMove par m)) = flatOfTuple curr))
        (by simp) fun hbF => ?_
      have hfeq : flatOfTuple (canonTuple (applyMove par m)) = flatOfTuple curr :=
        congrArg flatOfTuple htarget_hit
      simp only [hfeq, decide_true, ↓reduceIte] at hbF ⊢
      refine Exec.skipK ⟨hbF, ?_, ?_, ?_⟩ (by omega)
      · exact hmr0.of_eq
          (by simp [hkeepC R_BT_I D D])
          (by simp [hkeepC R_BT_A D D])
          (by simp [hkeepC R_BT_B D D])
          (by simp [hkeepC R_BT_DONE D D])
      · simp [hkeepC R_BT_LF D D]
      · intro r h1 h2 hne
        have hr1 : r ≠ R_BT_EQ := reg_ne_of_lt_le (k := 106) (by omega) D
        have hr2 : r ≠ R_BT_LT := reg_ne_of_lt_le (k := 106) (by omega) D
        simp [hr1, hr2, hkeepC r h1 (by omega), hne]
    rcases hbody with ⟨st1, s1, hbig1, ⟨hb1', hmr1', hlf1, hfr1⟩, hs1⟩
    have hdone := BigStep.loop_empty .whileTrue R_BT_LF backtrackFindBody st1 hlf1
    have hcomb := BigStep.loop_cont .whileTrue R_BT_LF backtrackFindBody st0 true [] st1 st1 [] [] s1 2
      hlf0 rfl hbig1 hdone
    refine ⟨st1, 2 + s1 + 2, by simpa using hcomb, ⟨hb1', hmr1', hfr1⟩, ?_⟩
    simp only [zero_add, one_mul]; omega
  | succ rem ih =>
    intro j st0 hsum hb0 hn0 hd0 hcurr0 hpar0 hlf0 hmr0
    have hjlt_t : j < firstMoveIdx par curr := by omega
    have hjlt : j < (movesList n d).length := Nat.lt_trans hjlt_t htarget_lt
    have hb1 : Bounded n d (st0.set R_BT_LF []) := hb0.set D (by simp)
    have hmr1 := hmr0.2
    simp only [hjlt, ↓reduceDIte] at hmr1
    rcases hmr1 with ⟨hmd1, hmi1, hma1, hmb1⟩
    set m := (movesList n d)[j]'hjlt
    have hne_c : canonTuple (applyMove par m) ≠ curr := htarget_min j hjlt_t
    have hbody : Exec backtrackFindBody (st0.set R_BT_LF []) (fun st1 s1 =>
        (Bounded n d st1 ∧
          MoveRegsAt n d R_BT_I R_BT_A R_BT_B R_BT_DONE (j + 1) st1 ∧
          st1 R_BT_LF = [true] ∧
          (∀ r : Reg, 91 ≤ r.val → r.val ≤ 101 → r ≠ R_BT_LF → st1 r = st0 r)) ∧
        s1 ≤ canonStep n d + 20 * unitStep n d + 8) := by
      unfold backtrackFindBody seqs
      refine Exec.startK ?_
      refine Exec.bindG (exec_applyMoveProg (src := R_BT_PAR) (dst := R_CAN_IN)
        (mi := R_BT_I) (ma := R_BT_A) (mb := R_BT_B) (t1 := R_BT_T1) (t2 := R_BT_T2)
        D D D D D D D
        D D D D D D D
        D D D D D D D D
        par m hb1 (by simp [hn0]) (by simp [hpar0]) (by simp [hmi1]) (by simp [hma1]) (by simp [hmb1])) ?_
      rintro stA ⟨hbA, hcanInA, hframeA⟩
      have hkeepA : ∀ r : Reg, 91 ≤ r.val → r.val ≤ 105 → stA r = (st0.set R_BT_LF []) r := fun r h1 h2 =>
        hframeA r (by omega) (reg_ne_of_le_lt h1 D)
          (reg_ne_of_lt_le (k := 106) (by omega) D) (reg_ne_of_lt_le (k := 106) (by omega) D)
      refine Exec.bindG (exec_canonProg (applyMove par m) hbA
        (by rw [hkeepA R_N D D]; simp [hn0])
        (by rw [hkeepA R_D D D]; simp [hd0]) hcanInA) ?_
      rintro stC ⟨hbC, hcanOutC, hprC⟩
      have hkeepC : ∀ r : Reg, 91 ≤ r.val → r.val ≤ 105 → stC r = (st0.set R_BT_LF []) r := fun r h1 h2 =>
        (hprC r (by omega)).trans (hkeepA r h1 h2)
      refine Exec.bindB (b_cmpList D D D D
        D D D D D D hbC
        (xs := flatOfTuple (canonTuple (applyMove par m))) (ys := flatOfTuple curr)
        hcanOutC (by rw [hkeepC R_CURR D D]; simp [hcurr0])) fun hbC => ?_
      refine Exec.ifFlagK D hbC (b := decide (flatOfTuple (canonTuple (applyMove par m)) = flatOfTuple curr))
        (by simp) fun hbF => ?_
      have hfne : flatOfTuple (canonTuple (applyMove par m)) ≠ flatOfTuple curr :=
        fun h => hne_c (flatOfTuple_inj h)
      simp only [hfne, decide_false, Bool.false_eq_true, ↓reduceIte] at hbF ⊢
      unfold seqs
      refine Exec.bindG (exec_nextMoveProg (mi := R_BT_I) (ma := R_BT_A) (mb := R_BT_B) (mdone := R_BT_DONE)
        (eqF := R_BT_EQ) (ltF := R_BT_LT)
        D D D D D D
        D D D D D D
        D D D D D D
        D D D D D D
        D D D D D D
        D hjlt hbF
        (by simp [hkeepC R_N D D, hn0])
        (by simp [hkeepC R_D D D, hd0])
        (hmr0.of_eq
          (by simp [hkeepC R_BT_I D D])
          (by simp [hkeepC R_BT_A D D])
          (by simp [hkeepC R_BT_B D D])
          (by simp [hkeepC R_BT_DONE D D]))) ?_
      rintro stN ⟨hbN, hmrN, hframeN⟩
      have hkeepN : ∀ r : Reg, 91 ≤ r.val → r.val ≤ 101 → stN r = (st0.set R_BT_LF []) r := by
        intro r h1 h2
        have hr_eq : r ≠ R_BT_EQ := reg_ne_of_lt_le (k := 102) (by omega) D
        have hr_lt : r ≠ R_BT_LT := reg_ne_of_lt_le (k := 102) (by omega) D
        rw [hframeN r (by omega)
          (reg_ne_of_lt_le (k := 102) (by omega) D)
          (reg_ne_of_lt_le (k := 102) (by omega) D)
          (reg_ne_of_lt_le (k := 102) (by omega) D)
          (reg_ne_of_lt_le (k := 102) (by omega) D)
          hr_eq hr_lt]
        simp [hr_eq, hr_lt, hkeepC r h1 (by omega)]
      refine Exec.lastB (b_push_true R_BT_LF D hbN
        (by rw [hkeepN R_BT_LF D D]; simp)) (fun hbN => ?_) (by omega)
      refine ⟨hbN, hmrN.of_eq (by simp) (by simp) (by simp) (by simp), by simp, fun r h1 h2 hne => ?_⟩
      simp [hne, hkeepN r h1 h2]
    rcases hbody with ⟨st1, s1, hbig1, ⟨hb1', hmr1', hlf1, hfr1⟩, hs1⟩
    rcases ih (j + 1) st1 (by omega) hb1'
      (by rw [hfr1 R_N D D D, hn0])
      (by rw [hfr1 R_D D D D, hd0])
      (by rw [hfr1 R_CURR D D D, hcurr0])
      (by rw [hfr1 R_BT_PAR D D D, hpar0])
      hlf1 hmr1' with ⟨st2, s2, hbig2, ⟨hb2', hmr2', hfr2⟩, hs2⟩
    have hcomb := BigStep.loop_cont .whileTrue R_BT_LF backtrackFindBody st0 true [] st1 st2 [] [] s1 s2
      hlf0 rfl hbig1 hbig2
    refine ⟨st2, 2 + s1 + s2, by simpa using hcomb,
      ⟨hb2', hmr2', fun r h1 h2 hne => (hfr2 r h1 h2 hne).trans (hfr1 r h1 h2 hne)⟩, ?_⟩
    set B := canonStep n d + 20 * unitStep n d + 12
    have hstep : (rem + 1 + 1) * B = B + (rem + 1) * B := by ring
    omega

def findNextBody : Prog NK :=
  ifFlag R_MOVES_DONE
    (seqs [
      copyList R_CURR R_PAR_IN,
      parentProg,
      ifFlag R_PAR_FOUND
        (seqs [
          copyList R_PAR_OUT R_BT_PAR,
          initMoveProg R_BT_I R_BT_A R_BT_B R_BT_DONE R_BT_EQ R_BT_LT R_BT_T1 R_BT_T2,
          clear R_BT_LF,
          .push R_BT_LF true,
          .loop .whileTrue R_BT_LF backtrackFindBody,
          copyList R_BT_PAR R_CURR,
          copyNat R_BT_I R_MI,
          copyNat R_BT_A R_MA,
          copyNat R_BT_B R_MB,
          setFlag R_MOVES_DONE false,
          nextMoveProg R_MI R_MA R_MB R_MOVES_DONE R_BT_EQ R_BT_LT,
          .push R_MAIN_LF true
        ])
        (setFlag R_DONE true)
    ])
    (seqs [
      copyList R_CURR R_VC_P,
      copyNat R_MI R_VC_MI,
      copyNat R_MA R_VC_MA,
      copyNat R_MB R_VC_MB,
      validChildProg,
      ifFlag R_VC_OK
        (seqs [
          copyList R_VC_C R_CURR,
          initMoveProg R_MI R_MA R_MB R_MOVES_DONE R_BT_EQ R_BT_LT R_BT_T1 R_BT_T2,
          emitRecordProg R_CURR
        ])
        (seqs [
          nextMoveProg R_MI R_MA R_MB R_MOVES_DONE R_BT_EQ R_BT_LT,
          .push R_MAIN_LF true
        ])
    ])

def findNextAndEmitProg : Prog NK :=
  seqs [
    clear R_MAIN_LF,
    .push R_MAIN_LF true,
    .loop .whileTrue R_MAIN_LF findNextBody
  ]

def oneEulerStep (n d : ℕ) : ℕ :=
  validChildStep n d + emitStep n d + parentStep n d +
    (d * (n * n) + 1) * (canonStep n d + 20 * unitStep n d + 12) + 40 * unitStep n d + 30

lemma oneEulerStep_poly : PolyBound oneEulerStep := by
  unfold oneEulerStep
  have hdn2 : PolyBound (fun n d => d * (n * n) + 1) :=
    (PolyBound.of_d.mul (PolyBound.of_n.mul PolyBound.of_n)).add (PolyBound.const 1)
  have hbt := (canonStep_poly.add ((PolyBound.const 20).mul unitStep_poly)).add (PolyBound.const 12)
  have h40u := (PolyBound.const 40).mul unitStep_poly
  exact (((((validChildStep_poly.add emitStep_poly).add parentStep_poly).add
    (hdn2.mul hbt)).add h40u).add (PolyBound.const 30))

def maxEulerSteps (n d : ℕ) : ℕ :=
  d * n * (d * (n * n) + 1) + d * (n * n) + 1

lemma maxEulerSteps_poly : PolyBound maxEulerSteps := by
  unfold maxEulerSteps
  have hdn : PolyBound (fun n d => d * n) := PolyBound.of_d.mul PolyBound.of_n
  have hdn2 : PolyBound (fun n d => d * (n * n)) := PolyBound.of_d.mul (PolyBound.of_n.mul PolyBound.of_n)
  exact ((hdn.mul (hdn2.add (PolyBound.const 1))).add hdn2).add (PolyBound.const 1)

def findNextStep (n d : ℕ) : ℕ :=
  maxEulerSteps n d * oneEulerStep n d + 2 * unitStep n d

lemma findNextStep_poly : PolyBound findNextStep := by
  unfold findNextStep
  exact (maxEulerSteps_poly.mul oneEulerStep_poly).add ((PolyBound.const 2).mul unitStep_poly)

lemma backtrack_euler_bound (n d U C P V E target : ℕ) (ht : target < d * (n * n)) :
    0 + 2 + U + P + 2 + U + (12 * U + 4) + U + U + (target + 1) * (C + 20 * U + 12) +
      U + U + U + U + U + (12 * U + 6) + U + 4 ≤
    V + E + P + (d * (n * n) + 1) * (C + 20 * U + 12) + 40 * U + 30 := by
  have h1 : (target + 1) * (C + 20 * U + 12) ≤ (d * (n * n) + 1) * (C + 20 * U + 12) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

set_option maxHeartbeats 800000 in
set_option maxRecDepth 20000 in
lemma runs_findNextBody {n d : ℕ} (curr : PermTuple n d) (idx : ℕ)
    (hcan : canonTuple curr = curr) {st : Stacks NK}
    (hinv : TourInv curr idx st) (hlf : st R_MAIN_LF = []) :
    Runs findNextBody st (fun st' out steps =>
      (match eulerStep curr idx with
       | .emit c => TourInv c 0 st' ∧ st' R_MAIN_LF = [] ∧ out = record c
       | .cont curr' idx' => TourInv curr' idx' st' ∧ st' R_MAIN_LF = [true] ∧ out = []
       | .done => st' R_DONE = [true] ∧ st' R_MAIN_LF = [] ∧ out = []) ∧
      steps + 4 ≤ oneEulerStep n d) := by
  rcases hinv with ⟨hb, hn, hd, hcurr, hmr, hdone⟩
  have hmr_le := hmr.1
  have hmr_cond := hmr.2
  refine Runs.mono (P := fun st' out steps =>
      (match eulerStep curr idx with
       | .emit c => TourInv c 0 st' ∧ st' R_MAIN_LF = [] ∧ out = record c
       | .cont curr' idx' => TourInv curr' idx' st' ∧ st' R_MAIN_LF = [true] ∧ out = []
       | .done => st' R_DONE = [true] ∧ st' R_MAIN_LF = [] ∧ out = []) ∧
      steps ≤ oneEulerStep n d - 4) ?_ (fun _ _ _ ⟨h1, h2⟩ => ⟨h1, by unfold oneEulerStep at h2 ⊢; omega⟩)
  by_cases hlt : idx < (movesList n d).length
  · -- Valid-child branch (R_MOVES_DONE = false)
    simp only [hlt, ↓reduceDIte] at hmr_cond
    rcases hmr_cond with ⟨hmd, hmi, hma, hmb⟩
    unfold findNextBody
    refine Runs.startK ?_
    refine Runs.ifFlagK D hb (b := false) hmd fun hb0 => ?_
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold seqs
    refine Runs.bindB (b_copyList D D D hb0 (xs := flatOfTuple curr) (by simp [hcurr])) fun hb0 => ?_
    refine Runs.bindB (b_copyNat D D D hb0 (x := ((movesList n d)[idx]'hlt).1.val) (by simp [hmi])) fun hb0 => ?_
    refine Runs.bindB (b_copyNat D D D hb0 (x := ((movesList n d)[idx]'hlt).2.1.val) (by simp [hma])) fun hb0 => ?_
    refine Runs.bindB (b_copyNat D D D hb0 (x := ((movesList n d)[idx]'hlt).2.2.val) (by simp [hmb])) fun hb0 => ?_
    refine Runs.bindG (exec_validChildProg curr hlt hb0 (by simp [hn]) (by simp [hd])
      (by simp) (by simp) (by simp) (by simp)) ?_
    rintro stV ⟨hbV, hokV, hcV, hprV⟩
    have hkeepV : ∀ r : Reg, 91 ≤ r.val → stV r = (st.set R_MOVES_DONE []) r := fun r hr => by
      rw [hprV r (by omega)]
      simp [reg_ne_of_le_lt hr (by decide : R_VC_MB.val < 91),
        reg_ne_of_le_lt hr (by decide : R_VC_MA.val < 91),
        reg_ne_of_le_lt hr (by decide : R_VC_MI.val < 91),
        reg_ne_of_le_lt hr (by decide : R_VC_P.val < 91)]
    refine Runs.ifFlagK D hbV hokV fun hbF => ?_
    cases hvc : validChildAt curr idx with
    | some c =>
      have hes : eulerStep curr idx = .emit c := by simp [eulerStep, hlt, hvc]
      simp only [Option.isSome_some, ↓reduceIte, hes] at hbF ⊢
      unfold seqs
      refine Runs.bindB (b_copyList D D D hbF
        (xs := flatOfTuple c) (by simp [hcV c hvc])) fun hbF => ?_
      refine Runs.bindG (exec_initMoveProg (mi := R_MI) (ma := R_MA) (mb := R_MB) (mdone := R_MOVES_DONE)
        (eqF := R_BT_EQ) (ltF := R_BT_LT) (t1 := R_BT_T1) (t2 := R_BT_T2)
        D D D D D D D D
        D D D D D D D D
        D D D D D D D D
        hbF
        (by simp [hkeepV R_N D, hn])
        (by simp [hkeepV R_D D, hd])) ?_
      rintro stI ⟨hbI, hmrI, hframeI⟩
      have hkeepI : ∀ r : Reg, r = R_N ∨ r = R_D ∨ r = R_DONE ∨ r = R_MAIN_LF → stI r = st r := by
        intro r hr
        rcases hr with rfl | rfl | rfl | rfl <;>
          · rw [hframeI _ D D D D D
              D D D D]
            simp; rw [hkeepV _ D]; simp
      have hcI : stI R_CURR = encList (flatOfTuple c) := by
        rw [hframeI R_CURR D D D D D
          D D D D]; simp
      refine Runs.lastR (runs_emitRecordProg D c hbI
        (by rw [hkeepI R_N (Or.inl rfl), hn]) hcI) ?_ ?_
      · rintro stE outE ⟨hbE, houtE, hprE⟩
        refine ⟨⟨hbE, ?_, ?_, ?_, ?_, ?_⟩, ?_, houtE⟩
        · rw [hprE R_N D, hkeepI R_N (Or.inl rfl), hn]
        · rw [hprE R_D D, hkeepI R_D (Or.inr (Or.inl rfl)), hd]
        · rw [hprE R_CURR D, hcI]
        · exact hmrI.of_eq (hprE R_MI D) (hprE R_MA D)
            (hprE R_MB D) (hprE R_MOVES_DONE D)
        · rw [hprE R_DONE D, hkeepI R_DONE (Or.inr (Or.inr (Or.inl rfl))), hdone]
        · rw [hprE R_MAIN_LF D, hkeepI R_MAIN_LF (Or.inr (Or.inr (Or.inr rfl))), hlf]
      · unfold oneEulerStep; omega
    | none =>
      have hes : eulerStep curr idx = .cont curr (idx + 1) := by simp [eulerStep, hlt, hvc]
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hes] at hbF ⊢
      unfold seqs
      refine Runs.bindG (exec_nextMoveProg (mi := R_MI) (ma := R_MA) (mb := R_MB) (mdone := R_MOVES_DONE)
        (eqF := R_BT_EQ) (ltF := R_BT_LT)
        D D D D D D
        D D D D D D
        D D D D D D
        D D D D D D
        D D D D D D
        D hlt hbF
        (by simp [hkeepV R_N D, hn])
        (by simp [hkeepV R_D D, hd])
        (hmr.of_eq
          (by simp [hkeepV R_MI D])
          (by simp [hkeepV R_MA D])
          (by simp [hkeepV R_MB D])
          (by simp [hkeepV R_MOVES_DONE D, hmd]))) ?_
      rintro stN ⟨hbN, hmrN, hframeN⟩
      have hkeepN : ∀ r : Reg, r = R_N ∨ r = R_D ∨ r = R_CURR ∨ r = R_DONE ∨ r = R_MAIN_LF → stN r = st r := by
        intro r hr
        rcases hr with rfl | rfl | rfl | rfl | rfl <;>
          · rw [hframeN _ D D D D D D D]
            simp; rw [hkeepV _ D]; simp
      refine Runs.lastB (b_push_true R_MAIN_LF D hbN
        (by rw [hkeepN R_MAIN_LF (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), hlf])) (fun hbN => ?_) ?_
      · refine ⟨⟨hbN, ?_, ?_, ?_, ?_, ?_⟩, by simp, rfl⟩
        · simp [hkeepN R_N (Or.inl rfl), hn]
        · simp [hkeepN R_D (Or.inr (Or.inl rfl)), hd]
        · simp [hkeepN R_CURR (Or.inr (Or.inr (Or.inl rfl))), hcurr]
        · exact hmrN.of_eq (by simp) (by simp) (by simp) (by simp)
        · simp [hkeepN R_DONE (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hdone]
      · unfold oneEulerStep; omega
  · -- Backtrack / done branch (R_MOVES_DONE = true)
    simp only [hlt, ↓reduceDIte] at hmr_cond
    unfold findNextBody
    refine Runs.startK ?_
    refine Runs.ifFlagK D hb (b := true) hmr_cond fun hb0 => ?_
    simp only [↓reduceIte]
    unfold seqs
    refine Runs.bindB (b_copyList D D D hb0 (xs := flatOfTuple curr) (by simp [hcurr])) fun hb0 => ?_
    refine Runs.bindG (exec_parentProg curr hb0 (by simp [hn]) (by simp [hd]) (by simp)) ?_
    rintro stP ⟨hbP, hpfP, hpoutP, hprP⟩
    have hkeepP : ∀ r : Reg, 91 ≤ r.val → stP r = (st.set R_MOVES_DONE []) r := fun r hr => by
      rw [hprP r (by omega)]
      exact Stacks.set_ne _ _ (reg_ne_of_le_lt hr (by decide : R_PAR_IN.val < 91))
    refine Runs.ifFlagK D hbP hpfP fun hbF => ?_
    cases hpar : parentTuple curr with
    | some par =>
      have hes : eulerStep curr idx = .cont par (firstMoveIdx par curr + 1) := by
        simp [eulerStep, hlt, hpar]
      simp only [Option.isSome_some, ↓reduceIte, hes] at hbF ⊢
      rcases exists_unique_validChildAt hcan hpar with ⟨idx0, hvc0, _⟩
      have htarget_lt : firstMoveIdx par curr < (movesList n d).length := by
        rw [firstMoveIdx_eq_of_validChildAt hvc0]
        exact ((validChildAt_some_iff par curr idx0).mp hvc0).1
      have htarget_bound : firstMoveIdx par curr < d * (n * n) :=
        Nat.lt_of_lt_of_le htarget_lt (movesList_length_le n d)
      unfold seqs
      refine Runs.bindB (b_copyList D D D hbF
        (xs := flatOfTuple par) (by simp [hpoutP par hpar])) fun hbF => ?_
      refine Runs.bindG (exec_initMoveProg (mi := R_BT_I) (ma := R_BT_A) (mb := R_BT_B) (mdone := R_BT_DONE)
        (eqF := R_BT_EQ) (ltF := R_BT_LT) (t1 := R_BT_T1) (t2 := R_BT_T2)
        D D D D D D D D
        D D D D D D D D
        D D D D D D D D
        hbF
        (by simp [hkeepP R_N D, hn])
        (by simp [hkeepP R_D D, hd])) ?_
      rintro stI ⟨hbI, hmrI, hframeI⟩
      have hkeepI : ∀ r : Reg, r = R_N ∨ r = R_D ∨ r = R_CURR ∨ r = R_DONE ∨ r = R_MAIN_LF → stI r = st r := by
        intro r hr
        rcases hr with rfl | rfl | rfl | rfl | rfl <;>
          · rw [hframeI _ D D D D D
              D D D D]
            simp; rw [hkeepP _ D]; simp
      have hparI : stI R_BT_PAR = encList (flatOfTuple par) := by
        rw [hframeI R_BT_PAR D D D D D
          D D D D]; simp
      refine Runs.bindB (b_clear R_BT_LF D hbI) fun hbI => ?_
      refine Runs.bindB (b_push_true R_BT_LF D hbI (by simp)) fun hbI => ?_
      refine Runs.bindG (exec_backtrackFind curr par hcan hpar (firstMoveIdx par curr) 0 _ (by omega) hbI
        (by simp [hkeepI R_N (Or.inl rfl), hn])
        (by simp [hkeepI R_D (Or.inr (Or.inl rfl)), hd])
        (by simp [hkeepI R_CURR (Or.inr (Or.inr (Or.inl rfl))), hcurr])
        (by simp [hparI])
        (by simp)
        (hmrI.of_eq (by simp) (by simp) (by simp) (by simp))) ?_
      rintro stB ⟨hbB, hmrB, hfrB⟩
      have hkeepB : ∀ r : Reg, r = R_N ∨ r = R_D ∨ r = R_DONE ∨ r = R_MAIN_LF → stB r = st r := by
        intro r hr
        rcases hr with rfl | rfl | rfl | rfl <;>
          · rw [hfrB _ D D D]
            simp; exact hkeepI _ (by tauto)
      have hparB : stB R_BT_PAR = encList (flatOfTuple par) := by
        rw [hfrB R_BT_PAR D D D]; simp [hparI]
      have hmrB' := hmrB.2
      simp only [htarget_lt, ↓reduceDIte] at hmrB'
      rcases hmrB' with ⟨_, hbiB, hbaB, hbbB⟩
      refine Runs.bindB (b_copyList D D D hbB hparB) fun hbB => ?_
      refine Runs.bindB (b_copyNat D D D hbB
        (x := ((movesList n d)[firstMoveIdx par curr]'htarget_lt).1.val) (by simp [hbiB])) fun hbB => ?_
      refine Runs.bindB (b_copyNat D D D hbB
        (x := ((movesList n d)[firstMoveIdx par curr]'htarget_lt).2.1.val) (by simp [hbaB])) fun hbB => ?_
      refine Runs.bindB (b_copyNat D D D hbB
        (x := ((movesList n d)[firstMoveIdx par curr]'htarget_lt).2.2.val) (by simp [hbbB])) fun hbB => ?_
      refine Runs.bindB (b_setFlag R_MOVES_DONE D false hbB) fun hbB => ?_
      refine Runs.bindG (exec_nextMoveProg (mi := R_MI) (ma := R_MA) (mb := R_MB) (mdone := R_MOVES_DONE)
        (eqF := R_BT_EQ) (ltF := R_BT_LT)
        D D D D D D
        D D D D D D
        D D D D D D
        D D D D D D
        D D D D D D
        D htarget_lt hbB
        (by simp [hkeepB R_N (Or.inl rfl), hn])
        (by simp [hkeepB R_D (Or.inr (Or.inl rfl)), hd])
        ⟨Nat.le_of_lt htarget_lt, by simp [htarget_lt]⟩) ?_
      rintro stN ⟨hbN, hmrN, hframeN⟩
      have hkeepN : ∀ r : Reg, r = R_N ∨ r = R_D ∨ r = R_DONE ∨ r = R_MAIN_LF → stN r = st r := by
        intro r hr
        rcases hr with rfl | rfl | rfl | rfl <;>
          · rw [hframeN _ D D D D D D D]
            simp; exact hkeepB _ (by tauto)
      have hcN : stN R_CURR = encList (flatOfTuple par) := by
        rw [hframeN R_CURR D D D D D D D]
        simp
      refine Runs.lastB (b_push_true R_MAIN_LF D hbN
        (by rw [hkeepN R_MAIN_LF (Or.inr (Or.inr (Or.inr rfl))), hlf])) (fun hbN => ?_) ?_
      · refine ⟨⟨hbN, ?_, ?_, ?_, ?_, ?_⟩, by simp, rfl⟩
        · simp [hkeepN R_N (Or.inl rfl), hn]
        · simp [hkeepN R_D (Or.inr (Or.inl rfl)), hd]
        · simp [hcN]
        · exact hmrN.of_eq (by simp) (by simp) (by simp) (by simp)
        · simp [hkeepN R_DONE (Or.inr (Or.inr (Or.inl rfl))), hdone]
      · unfold oneEulerStep
        have hbd := backtrack_euler_bound n d (unitStep n d) (canonStep n d) (parentStep n d)
          (validChildStep n d) (emitStep n d) (firstMoveIdx par curr) htarget_bound
        omega
    | none =>
      have hes : eulerStep curr idx = .done := by simp [eulerStep, hlt, hpar]
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hes] at hbF ⊢
      refine Runs.lastB (b_setFlag R_DONE D true hbF) (fun _ => ?_) ?_
      · refine ⟨by simp, ?_, rfl⟩
        simp [hkeepP R_MAIN_LF D, hlf]
      · unfold oneEulerStep; omega

lemma runs_findNextLoop {n d : ℕ} : ∀ (fuel : ℕ) (curr : PermTuple n d) (idx : ℕ) (st : Stacks NK),
    stepMeasure curr idx < fuel →
    canonTuple curr = curr →
    TourInv curr idx st →
    st R_MAIN_LF = [true] →
    Runs (.loop .whileTrue R_MAIN_LF findNextBody) st (fun st' out steps =>
      (match nextRep curr idx with
       | some c => TourInv c 0 st' ∧ out = record c
       | none => st' R_DONE = [true] ∧ out = []) ∧
      steps ≤ fuel * oneEulerStep n d) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; omega
  | succ fuel ih =>
    intro curr idx st hfuel hcan hinv hlf
    have hinv0 : TourInv curr idx (st.set R_MAIN_LF []) := by
      rcases hinv with ⟨hb, hn, hd, hcurr, hmr, hdone⟩
      exact ⟨hb.set D (by simp), by simp [hn], by simp [hd], by simp [hcurr],
        hmr.of_eq (by simp) (by simp) (by simp) (by simp), by simp [hdone]⟩
    rcases runs_findNextBody curr idx hcan hinv0 (by simp) with ⟨st1, o1, s1, hbig1, hres1, hs1⟩
    rw [nextRep_unfold]
    cases hes : eulerStep curr idx with
    | emit c =>
      rw [hes] at hres1
      rcases hres1 with ⟨hinv1, hlf1, ho1⟩
      have hdone := BigStep.loop_empty .whileTrue R_MAIN_LF findNextBody st1 hlf1
      have hcomb := BigStep.loop_cont .whileTrue R_MAIN_LF findNextBody st true [] st1 st1 o1 [] s1 2
        hlf rfl hbig1 hdone
      refine ⟨st1, o1 ++ [], 2 + s1 + 2, hcomb, ⟨hinv1, by simp [ho1]⟩, ?_⟩
      have hmul : oneEulerStep n d ≤ (fuel + 1) * oneEulerStep n d := Nat.le_mul_of_pos_left _ (by omega)
      omega
    | done =>
      rw [hes] at hres1
      rcases hres1 with ⟨hdone1, hlf1, ho1⟩
      have hdone := BigStep.loop_empty .whileTrue R_MAIN_LF findNextBody st1 hlf1
      have hcomb := BigStep.loop_cont .whileTrue R_MAIN_LF findNextBody st true [] st1 st1 o1 [] s1 2
        hlf rfl hbig1 hdone
      refine ⟨st1, o1 ++ [], 2 + s1 + 2, hcomb, ⟨hdone1, by simp [ho1]⟩, ?_⟩
      have hmul : oneEulerStep n d ≤ (fuel + 1) * oneEulerStep n d := Nat.le_mul_of_pos_left _ (by omega)
      omega
    | cont curr' idx' =>
      rw [hes] at hres1
      rcases hres1 with ⟨hinv1, hlf1, ho1⟩
      have hlt' : stepMeasure curr' idx' < fuel := by
        have := stepMeasure_lt_of_cont hes; omega
      have hcan' : canonTuple curr' = curr' := (eulerStep_cont_inv hcan hes).1
      rcases ih curr' idx' st1 hlt' hcan' hinv1 hlf1 with ⟨st2, o2, s2, hbig2, hres2, hs2⟩
      have hcomb := BigStep.loop_cont .whileTrue R_MAIN_LF findNextBody st true [] st1 st2 o1 o2 s1 s2
        hlf rfl hbig1 hbig2
      refine ⟨st2, o1 ++ o2, 2 + s1 + s2, hcomb, ?_, ?_⟩
      · dsimp only
        rw [ho1, List.nil_append]
        exact hres2
      · have hstep : (fuel + 1) * oneEulerStep n d = oneEulerStep n d + fuel * oneEulerStep n d := by ring
        omega

lemma runs_findNextAndEmitProg {n d : ℕ} (curr : PermTuple n d) (idx : ℕ)
    (hcan : canonTuple curr = curr) {st : Stacks NK} (hinv : TourInv curr idx st) :
    Runs findNextAndEmitProg st (fun st' out steps =>
      (match nextRep curr idx with
       | some c => TourInv c 0 st' ∧ out = record c
       | none => st' R_DONE = [true] ∧ out = []) ∧
      steps ≤ findNextStep n d) := by
  have hmeas : stepMeasure curr idx < maxEulerSteps n d := by
    have h1 := stepMeasure_le n d curr idx
    have h2 := movesList_length_le n d
    have h3 : d * n * ((movesList n d).length + 1) ≤ d * n * (d * (n * n) + 1) :=
      Nat.mul_le_mul_left (d * n) (by omega)
    unfold maxEulerSteps; omega
  rcases hinv with ⟨hb, hn, hd, hcurr, hmr, hdone⟩
  unfold findNextAndEmitProg seqs
  refine Runs.startK ?_
  refine Runs.bindB (b_clear R_MAIN_LF D hb) fun hb => ?_
  refine Runs.bindB (b_push_true R_MAIN_LF D hb (by simp)) fun hb => ?_
  refine Runs.lastR (runs_findNextLoop (maxEulerSteps n d) curr idx _ hmeas hcan
    ⟨hb, by simp [hn], by simp [hd], by simp [hcurr],
      hmr.of_eq (by simp) (by simp) (by simp) (by simp), by simp [hdone]⟩ (by simp))
    (fun _ _ h => h) ?_
  unfold findNextStep; omega

lemma canonTuple_of_nextRep_some {n d : ℕ} {curr c : PermTuple n d} {idx : ℕ}
    (hcan : canonTuple curr = curr) (hnext : nextRep curr idx = some c) :
    canonTuple c = c := by
  suffices ∀ fuel (curr : PermTuple n d) (idx : ℕ), stepMeasure curr idx < fuel →
      canonTuple curr = curr → nextRep curr idx = some c → canonTuple c = c from
    this (stepMeasure curr idx + 1) curr idx (Nat.lt_succ_self _) hcan hnext
  intro fuel
  induction fuel with
  | zero => intro _ _ h; omega
  | succ fuel ih =>
    intro curr idx hlt hcan hnext
    rw [nextRep_unfold] at hnext
    cases hs : eulerStep curr idx with
    | emit c' =>
      rw [hs] at hnext; injection hnext with hceq; subst hceq
      unfold eulerStep at hs
      split_ifs at hs with hi
      · cases hvc : validChildAt curr idx with
        | none => rw [hvc] at hs; simp at hs
        | some c'' =>
          rw [hvc] at hs; injection hs with heq; subst heq
          have h1 := ((validChildAt_some_iff curr c'' idx).mp hvc).2.1
          rw [← h1]; exact canonTuple_idem _
      · cases hpar : parentTuple curr with
        | none => rw [hpar] at hs; simp at hs
        | some _ => rw [hpar] at hs; simp at hs
    | done => rw [hs] at hnext; simp at hnext
    | cont curr' idx' =>
      rw [hs] at hnext
      exact ih curr' idx' (by have := stepMeasure_lt_of_cont hs; omega)
        (eulerStep_cont_inv hcan hs).1 hnext

end Layer3B

end Mo184328Proof

theorem OMA.solution : type_of% @OMA.S_mo_184328.main := by
  open Mo184328Proof in
  let M : Machine := buildMachine R_N R_D R_DONE initRootProg findNextAndEmitProg
  have hdelay_poly : PolyBound (fun n d => (n + d + 2 + initRootStep n d) + (4 + findNextStep n d)) :=
    ((((PolyBound.of_n.add PolyBound.of_d).add (PolyBound.const 2)).add initRootStep_poly).add
      ((PolyBound.const 4).add findNextStep_poly))
  rcases hdelay_poly with ⟨C, k, hCk⟩
  refine ⟨M, C, k, fun n d => ?_⟩
  set budget := C * (n + d + 1) ^ k
  have hbud : (n + d + 2 + initRootStep n d) + (4 + findNextStep n d) ≤ budget := hCk n d
  rcases eulerReps_spec n d with ⟨hcov, hpw, htr⟩
  refine ⟨eulerReps n d, hcov, hpw, ?_⟩
  unfold eulerReps
  have hpre := buildMachine_preamble (rN := R_N) (rD := R_D) (rDone := R_DONE)
    (by decide) (by decide) (by decide) initRootProg findNextAndEmitProg n d
  rcases runs_initRootProg n d with ⟨st0, out0, s0, hbig0, ⟨hinv0, hout0⟩, hs0⟩
  have hinit_run := compileProg_correct M hbig0 (buildMachine_emb_init R_N R_D R_DONE initRootProg findNextAndEmitProg)
  have hfirst := run_add M hpre hinit_run
  rw [List.nil_append, hout0] at hfirst
  refine ⟨(n + d + 2) + s0, by omega,
    stackConfig M 2 (by dsimp [M, buildMachine]; omega) st0, hfirst, ?_⟩
  have htail : ∀ {curr : PermTuple n d} {idx : ℕ} {L : List (PermTuple n d)},
      EulerTrace curr idx L →
      canonTuple curr = curr →
      ∀ st, TourInv curr idx st →
        enumerates M budget L (stackConfig M 2 (by dsimp [M, buildMachine]; omega) st) := by
    intro curr idx L htrace
    induction htrace with
    | done curr idx hnone =>
      intro hcan st hinv
      rcases runs_findNextAndEmitProg curr idx hcan hinv with ⟨st', out', s', hbig', hres', hs'⟩
      rw [hnone] at hres'
      rcases hres' with ⟨hdone', hout'⟩
      rw [hout'] at hbig'
      have hstep1 := buildMachine_outer_cont R_N R_D R_DONE initRootProg findNextAndEmitProg hinv.2.2.2.2.2 hbig'
      rcases buildMachine_outer_halt R_N R_D R_DONE initRootProg findNextAndEmitProg hdone' with
        ⟨last, hstep2, hhalt⟩
      have hcomb := run_add M hstep1 hstep2
      rw [List.nil_append] at hcomb
      exact ⟨(2 + s') + 2, by omega, last, hcomb, hhalt⟩
    | emit curr idx c rest hsome hrest ih =>
      intro hcan st hinv
      rcases runs_findNextAndEmitProg curr idx hcan hinv with ⟨st', out', s', hbig', hres', hs'⟩
      rw [hsome] at hres'
      rcases hres' with ⟨hinv', hout'⟩
      rw [hout'] at hbig'
      have hstep1 := buildMachine_outer_cont R_N R_D R_DONE initRootProg findNextAndEmitProg hinv.2.2.2.2.2 hbig'
      exact ⟨2 + s', by omega,
        stackConfig M 2 (by dsimp [M, buildMachine]; omega) st', hstep1,
        ih (canonTuple_of_nextRep_some hcan hsome) st' hinv'⟩
  exact htail htr canonTuple_root st0 hinv0
