import OMAReductions.R_mo_256498_R1

-- Step mo-256498.R1.H3: hypothesis H3 of reduction mo-256498.R1
-- Credit: @dchaplinsky
-- H3 := ∀ n : ℕ,   Nat.card (AlternatingSignMatrix n) * (∏ k ∈ Finset.range n, (n + k).factorial) =     ∏ k ∈ Finset.range n, (3 * k + 1).factorial


/- Enumeration of alternating sign matrices, including size zero.
   Zeilberger's formula follows here from Kuperberg's six-vertex method.
   Prefix-sum states of an alternating sign matrix give a walk from the
   empty to the full state. The accepted transfer evaluation already
   contains the product identity, before passing to adjacent sizes. -/
-- Source: https://arxiv.org/abs/math/9712207

namespace CountASM

open OMA.S_mo_256498 Polynomial Finset Function
open scoped Classical

-- Credit: @MonMothma1ABY for the transfer correspondence via Gog triangles.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c021a7e2f294f07db6803ac12d9b16a80569f153/reductions/mo-256498.R2.lean#L1620-L1849
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 5000 in
private lemma matrixPower (n : ℕ) : Finite (AlternatingSignMatrix n) ∧ Nat.card (AlternatingSignMatrix n) = (
  let edge {n : ℕ} (s t : Finset (Fin n)) : Prop :=
    t.card = s.card + 1 ∧ ∀ j : Fin n, (t.filter (· ≤ j)).card =
      (s.filter (· ≤ j)).card ∨ (t.filter (· ≤ j)).card = (s.filter (· ≤ j)).card + 1

  let transfer (n : ℕ) :
      Matrix (Finset (Fin n)) (Finset (Fin n)) ℕ :=
    Matrix.of fun s t => if edge s t then 1 else 0
  let ascents (n : ℕ) := (transfer n ^ n) ∅ univ
  ascents n) := by
  /- Prefixes indexed by cuts, including the empty and the full cut. -/
  let partialLine {n : ℕ} (a : Fin n → ℤ) (i : Fin (n+1)) : ℤ :=
    ∑ j ∈ univ.filter (fun j : Fin n => j.castSucc < i), a j

  have partialZero {n : ℕ} (a : Fin n → ℤ) : partialLine a 0 = 0 := by
    simp [partialLine]

  have partialLast {n : ℕ} (a : Fin n → ℤ) :
      partialLine a (Fin.last n) = ∑ j, a j := by
    simp [partialLine, Fin.castSucc_lt_last]

  have partialSucc {n : ℕ} (a : Fin n → ℤ) (i : Fin n) :
      partialLine a i.succ = ∑ j ∈ univ.filter (· ≤ i), a j := by
    simp [partialLine, Fin.castSucc_lt_succ_iff]

  have partialAdd {n : ℕ} (a : Fin n → ℤ) (i : Fin n) :
      partialLine a i.succ = a i + partialLine a i.castSucc := by
    rw [partialSucc]
    have hf : (univ.filter (· ≤ i)) =
        insert i (univ.filter (fun j : Fin n => j.castSucc < i.castSucc)) := by
      ext j
      simp [le_iff_eq_or_lt]
    rw [hf, sum_insert (by simp)]

  have partialDiff {n : ℕ} (a : Fin (n+1) → ℤ) (i : Fin (n+1)) :
      partialLine (fun j => a j.succ - a j.castSucc) i = a i - a 0 := by
    induction i using Fin.induction with
    | zero => rw [partialZero, sub_self]
    | succ i ih => rw [partialAdd, ih]; ring

  let Gog (n : ℕ) :=
    {s : Fin (n+1) → Finset (Fin n) //
      s 0 = ∅ ∧ s (Fin.last n) = univ ∧
      (∀ i : Fin n, (s i.succ).card = (s i.castSucc).card + 1) ∧
      ∀ i j : Fin n, ((s i.succ).filter (· ≤ j)).card =
          ((s i.castSucc).filter (· ≤ j)).card ∨
        ((s i.succ).filter (· ≤ j)).card =
          ((s i.castSucc).filter (· ≤ j)).card + 1}

  let lineTable {n : ℕ} (A : AlternatingSignMatrix n) (i : Fin (n+1)) : Finset (Fin n) :=
    univ.filter (fun j => partialLine (fun k => A.val k j) i = 1)

  have lineCode {n : ℕ} (A : AlternatingSignMatrix n) (i : Fin (n+1)) (j : Fin n) :
      (if j ∈ lineTable A i then (1 : ℤ) else 0) = partialLine (fun k => A.val k j) i := by
    induction i using Fin.induction with
    | zero => simp [lineTable, partialZero]
    | succ i _ =>
      have h := (A.property.2 j).2 i
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with he | he <;> simp [lineTable, partialSucc, he]

  have lineIncrement {n : ℕ} (A : AlternatingSignMatrix n) (i : Fin n)
      (s : Finset (Fin n)) :
      ((s.filter (· ∈ lineTable A i.succ)).card : ℤ) -
        (s.filter (· ∈ lineTable A i.castSucc)).card = ∑ j ∈ s, A.val i j := by
    rw [← Finset.sum_boole, ← Finset.sum_boole, ← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [lineCode, lineCode, partialAdd]
    ring

  let toGog {n : ℕ} (A : AlternatingSignMatrix n) : Gog n := by
    refine ⟨lineTable A, ?_, ?_, ?_, ?_⟩
    · ext j; simp [lineTable, partialZero]
    · ext j; simp [lineTable, partialLast, (A.property.2 j).1]
    · intro i
      have e := lineIncrement A i univ
      rw [(A.property.1 i).1] at e
      simpa only [filter_mem_eq_inter, univ_inter] using
        (show (univ.filter (· ∈ lineTable A i.succ)).card =
          (univ.filter (· ∈ lineTable A i.castSucc)).card + 1 by omega)
    · intro i j
      have e := lineIncrement A i (univ.filter (· ≤ j))
      have h := (A.property.1 i).2 j
      rw [← e] at h
      have hf (T : Finset (Fin n)) :
          ((univ.filter (· ≤ j)).filter (· ∈ T)) = T.filter (· ≤ j) := by
        ext; simp [and_comm]
      rw [hf, hf] at h
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      omega

  let rowBit {n : ℕ} (s : Gog n) (j : Fin n) (i : Fin (n+1)) : ℤ :=
    if j ∈ s.val i then 1 else 0

  have deltaColumn {n : ℕ} (s : Gog n) (j : Fin n) (i : Fin (n+1)) :
      partialLine (fun k => rowBit s j k.succ - rowBit s j k.castSucc) i =
        rowBit s j i := by
    rw [partialDiff]
    simp [rowBit, s.property.1]

  have deltaRow {n : ℕ} (s : Gog n) (i : Fin n) (S : Finset (Fin n)) :
      ∑ j ∈ S, (rowBit s j i.succ - rowBit s j i.castSucc) =
        ((S.filter (· ∈ s.val i.succ)).card : ℤ) - (S.filter (· ∈ s.val i.castSucc)).card := by
    simp only [rowBit, Finset.sum_sub_distrib, Finset.sum_boole]

  let fromGog {n : ℕ} (s : Gog n) : AlternatingSignMatrix n := by
    let A := Matrix.of (fun i j : Fin n => rowBit s j i.succ - rowBit s j i.castSucc)
    refine ⟨A, ?_, ?_⟩
    · intro i
      constructor
      · change ∑ j, (rowBit s j i.succ - rowBit s j i.castSucc) = 1
        rw [deltaRow]
        simp only [filter_mem_eq_inter, univ_inter, s.property.2.2.1]
        omega
      · intro j
        change (∑ k ∈ univ.filter (· ≤ j), (rowBit s k i.succ - rowBit s k i.castSucc)) ∈
          ({0,1} : Set ℤ)
        have hf (T : Finset (Fin n)) :
            ((univ.filter (· ≤ j)).filter (· ∈ T)) = T.filter (· ≤ j) := by
          ext; simp [and_comm]
        rw [deltaRow, hf, hf]
        have h := s.property.2.2.2 i j
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        omega
    · intro j
      constructor
      · rw [← partialLast]
        change partialLine (fun k => rowBit s j k.succ - rowBit s j k.castSucc) _ = 1
        rw [deltaColumn]
        simp [rowBit, s.property.2.1]
      · intro i
        rw [← partialSucc]
        change partialLine (fun k => rowBit s j k.succ - rowBit s j k.castSucc) _ ∈
          ({0,1} : Set ℤ)
        rw [deltaColumn]
        unfold rowBit
        split <;> simp

  let gogEquiv (n : ℕ) : AlternatingSignMatrix n ≃ Gog n := {
    toFun := toGog
    invFun := fromGog
    left_inv A := by
      apply Subtype.ext
      ext i j
      change (if j ∈ lineTable A i.succ then (1 : ℤ) else 0) -
        (if j ∈ lineTable A i.castSucc then (1 : ℤ) else 0) = A.val i j
      rw [lineCode, lineCode, partialAdd]
      ring
    right_inv s := by
      apply Subtype.ext
      funext i
      ext j
      change j ∈ lineTable (fromGog s) i ↔ j ∈ s.val i
      simp only [lineTable, mem_filter, mem_univ, true_and]
      change partialLine (fun k => rowBit s j k.succ - rowBit s j k.castSucc) i = 1 ↔ _
      rw [deltaColumn]
      simp [rowBit] }

  let edge {n : ℕ} (s t : Finset (Fin n)) : Prop :=
    t.card = s.card + 1 ∧ ∀ j : Fin n, (t.filter (· ≤ j)).card =
      (s.filter (· ≤ j)).card ∨ (t.filter (· ≤ j)).card = (s.filter (· ≤ j)).card + 1

  let transfer (n : ℕ) :
      Matrix (Finset (Fin n)) (Finset (Fin n)) ℕ :=
    Matrix.of fun s t => if edge s t then 1 else 0

  let follows {n : ℕ} (r : ℕ) (s t : Finset (Fin n))
      (u : Fin (r+1) → Finset (Fin n)) : Prop :=
    u 0 = s ∧ u (Fin.last r) = t ∧ ∀ i : Fin r, edge (u i.castSucc) (u i.succ)

  have edgeStep {n r : ℕ} (a b c : Finset (Fin n))
      (u : Fin (r+1) → Finset (Fin n)) :
      follows (r+1) a b (Fin.cons c u) ↔ c = a ∧ edge c (u 0) ∧ follows r (u 0) b u := by
    unfold follows
    rw [Fin.forall_fin_succ]
    rw [show Fin.last (r+1) = (Fin.last r).succ by rfl]
    simp
    tauto

  have transferCount {n : ℕ} (r : ℕ) (a b : Finset (Fin n)) :
      (transfer n ^ r) a b =
        ∑ u : Fin (r+1) → Finset (Fin n), if follows r a b u then 1 else 0 := by
    induction r generalizing a with
    | zero =>
      have he (u : Fin 1 → Finset (Fin n)) :
          follows 0 a b u ↔ u = (fun _ => a) ∧ a=b := by
        have h : Fin.last 0 = 0 := rfl
        have hu : u = (fun _ => a) ↔ u 0 = a :=
          ⟨fun e => congrFun e 0, fun e => funext fun i => by rwa [Subsingleton.elim i 0]⟩
        simp [follows, h, hu]
        grind
      simp_rw [he]
      rw [pow_zero, Matrix.one_apply, Finset.sum_eq_single_of_mem (fun _ => a) (mem_univ _) (by
        intro u _ hu; simp [hu])]
      simp
    | succ r ih =>
      rw [pow_succ', Matrix.mul_apply]
      simp_rw [ih, Finset.mul_sum]
      rw [sum_comm]
      conv_rhs =>
        rw [← (Fin.consEquiv (fun _ : Fin (r+1+1) => Finset (Fin n))).sum_comp,
            Fintype.sum_prod_type, sum_comm]
      apply sum_congr rfl
      intro u _
      rw [sum_eq_single_of_mem (u 0) (mem_univ _) (by
        intro c _ hc; simp [follows, Ne.symm hc])]
      symm
      rw [sum_eq_single_of_mem a (mem_univ _) (by
        intro c _ hc; simp [Fin.consEquiv, edgeStep, hc])]
      change (if follows (r+1) a b (Fin.cons a u) then 1 else 0) = _
      unfold transfer
      simp only [edgeStep, Matrix.of_apply]
      split_ifs <;> first | rfl | omega | tauto

  let ascents (n : ℕ) := (transfer n ^ n) ∅ univ

  have countGog (n : ℕ) : Nat.card (Gog n) = ascents n := by
    unfold ascents; rw [transferCount]
    unfold Gog
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    erw [Finset.sum_boole]
    simp only [Nat.cast_id]
    congr 1
    ext u
    simp [follows, edge, forall_and]
  have fg : Finite (Gog n) := by unfold Gog; infer_instance
  exact ⟨Finite.of_injective (gogEquiv n) (gogEquiv n).injective, (Nat.card_congr (gogEquiv n)).trans (countGog n)⟩

end CountASM

-- Credit: @tanaeem-moosa for the six-vertex weights, Izergin-Korepin
-- determinant and specialization at a cube root of unity.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d5429a3a5e09d2af34721ca13cbd8a3649eb30b0/proofs/mo-256498.R2.H4.lean#L4-L3941
namespace OMA.Proof_mo_256498_R2_H4
-- =========================================================================
-- Part 1 for mo-256498.R2.H4 (Kuperberg 1996 Six-Vertex + Izergin-Korepin):
-- 1. Linear polynomial 6-vertex weights & 64-case Yang-Baxter equation
-- 2. Recursive rowStrip, 2-row transfer matrix commutation, symmetry in U & V
-- 3. Exact 1-row telescoping gauge linking Z_transfer(w, [w], [1]) to ascents n
-- 4. Degree bound, recursion at U_0 = V_0, and Izergin-Korepin determinant
-- =========================================================================

namespace R2H4Part1

open Finset Matrix Polynomial

-- =========================================================================
-- Section 1: Six-Vertex Linear Polynomial Weights & Yang-Baxter
-- =========================================================================

def wt {K : Type*} [CommRing K] (a U V : K) : Bool → Bool → Bool → Bool → K
  | true,  false, false, true  => (1 - a ^ 2) * V
  | false, true,  true,  false => (1 - a ^ 2) * U
  | false, false, false, false => U - a ^ 2 * V
  | true,  true,  true,  true  => U - a ^ 2 * V
  | true,  true,  false, false => a * (U - V)
  | false, false, true,  true  => a * (U - V)
  | _,     _,     _,     _     => 0

lemma ybe_local {K : Type*} [CommRing K] (a U1 U2 V : K)
    (hL1 hL2 hR1 hR2 vT vB : Bool) :
    (∑ m1 : Bool, ∑ m2 : Bool, ∑ m3 : Bool,
      wt a U1 U2 hL1 m1 hL2 m2 * wt a U1 V m1 hR1 vT m3 * wt a U2 V m2 hR2 m3 vB) =
    (∑ m1 : Bool, ∑ m2 : Bool, ∑ m3 : Bool,
      wt a U2 V hL2 m2 vT m3 * wt a U1 V hL1 m1 m3 vB * wt a U1 U2 m1 hR1 m2 hR2) := by
  cases hL1 <;> cases hL2 <;> cases hR1 <;> cases hR2 <;> cases vT <;> cases vB <;>
    simp only [Fintype.sum_bool, wt, zero_mul, mul_zero, add_zero, zero_add] <;> ring

lemma wt_transpose {K : Type*} [Field K] (a : K) {U V : K} (hU : U ≠ 0) (hV : V ≠ 0)
    (hL hR vT vB : Bool) :
    wt a U V hL hR vT vB = (U * V) * wt a V⁻¹ U⁻¹ (!vT) (!vB) (!hL) (!hR) := by
  cases hL <;> cases hR <;> cases vT <;> cases vB <;>
    simp [wt] <;> field_simp [hU, hV]

-- =========================================================================
-- Section 2: Recursive Row Strip & 2-Row Transfer Matrix Commutation
-- =========================================================================

def rowStrip {K : Type*} [CommRing K] :
    (n : ℕ) → K → K → (Fin n → K) → Bool → Bool → (Fin n → Bool) → (Fin n → Bool) → K
  | 0,     _, _, _, hL, hR, _, _ => if hL = hR then 1 else 0
  | m + 1, a, U, V, hL, hR, s, t =>
      ∑ hM : Bool, wt a U (V 0) hL hM (s 0) (t 0) *
        rowStrip m a U (fun j => V j.succ) hM hR (fun j => s j.succ) (fun j => t j.succ)

-- Yang-Baxter train lemma across n columns
set_option maxHeartbeats 800000 in
lemma rowStrip_ybe_train {K : Type*} [CommRing K] :
    ∀ (n : ℕ) (a U1 U2 : K) (V : Fin n → K) (hL1 hL2 hR1 hR2 : Bool) (s t : Fin n → Bool),
      (∑ m1 : Bool, ∑ m2 : Bool, wt a U1 U2 hL1 m1 hL2 m2 *
        (∑ u : Fin n → Bool, rowStrip n a U1 V m1 hR1 s u * rowStrip n a U2 V m2 hR2 u t)) =
      (∑ m1 : Bool, ∑ m2 : Bool,
        (∑ u : Fin n → Bool, rowStrip n a U2 V hL2 m2 s u * rowStrip n a U1 V hL1 m1 u t) *
        wt a U1 U2 m1 hR1 m2 hR2) := by
  intro n
  induction n with
  | zero =>
    intro a U1 U2 V hL1 hL2 hR1 hR2 s t
    simp only [rowStrip, Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul]
    cases hL1 <;> cases hL2 <;> cases hR1 <;> cases hR2 <;>
      simp [wt]
  | succ m ih =>
    intro a U1 U2 V hL1 hL2 hR1 hR2 s t
    let e : (Bool × (Fin m → Bool)) ≃ (Fin (m + 1) → Bool) := Fin.consEquiv (fun _ => Bool)
    have hsplit_u : ∀ F : (Fin (m + 1) → Bool) → K,
        (∑ u : Fin (m + 1) → Bool, F u) =
        ∑ u0 : Bool, ∑ u' : Fin m → Bool, F (Fin.cons u0 u') := by
      intro F
      rw [← Fintype.sum_prod_type']
      exact (Fintype.sum_equiv e (fun p => F (e p)) F (fun _ => rfl)).symm
    have hcons0 : ∀ (u0 : Bool) (u' : Fin m → Bool), Fin.cons (α := fun _ => Bool) u0 u' 0 = u0 := fun u0 u' => by simp
    have hconss : ∀ (u0 : Bool) (u' : Fin m → Bool),
        (fun j : Fin m => Fin.cons (α := fun _ => Bool) u0 u' j.succ) = u' :=
      fun u0 u' => funext fun j => by simp
    let V' : Fin m → K := fun j => V j.succ
    let s' : Fin m → Bool := fun j => s j.succ
    let t' : Fin m → Bool := fun j => t j.succ
    -- Expand LHS using hsplit_u, apply ybe_local at col 0, then ih on cols 1..m
    set_option maxHeartbeats 800000 in
    have hlhs :
        (∑ m1 : Bool, ∑ m2 : Bool, wt a U1 U2 hL1 m1 hL2 m2 *
          (∑ u : Fin (m + 1) → Bool,
            rowStrip (m + 1) a U1 V m1 hR1 s u * rowStrip (m + 1) a U2 V m2 hR2 u t)) =
        ∑ k1 : Bool, ∑ k2 : Bool,
          (∑ m1 : Bool, ∑ m2 : Bool, ∑ u0 : Bool,
            wt a U1 U2 hL1 m1 hL2 m2 * wt a U1 (V 0) m1 k1 (s 0) u0 * wt a U2 (V 0) m2 k2 u0 (t 0)) *
          (∑ u' : Fin m → Bool, rowStrip m a U1 V' k1 hR1 s' u' * rowStrip m a U2 V' k2 hR2 u' t') := by
      simp_rw [hsplit_u, rowStrip, hcons0, hconss]
      simp only [Fintype.sum_bool, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u' _ => by ring
    rw [hlhs]
    -- Apply ybe_local at col 0
    have hybe : ∀ k1 k2 : Bool,
        (∑ m1 : Bool, ∑ m2 : Bool, ∑ u0 : Bool,
          wt a U1 U2 hL1 m1 hL2 m2 * wt a U1 (V 0) m1 k1 (s 0) u0 * wt a U2 (V 0) m2 k2 u0 (t 0)) =
        ∑ m1 : Bool, ∑ m2 : Bool, ∑ u0 : Bool,
          wt a U2 (V 0) hL2 m2 (s 0) u0 * wt a U1 (V 0) hL1 m1 u0 (t 0) * wt a U1 U2 m1 k1 m2 k2 :=
      fun k1 k2 => ybe_local a U1 U2 (V 0) hL1 hL2 k1 k2 (s 0) (t 0)
    simp_rw [hybe]
    -- Swap sums to apply ih on (m1, m2)
    have hmid :
        (∑ k1 : Bool, ∑ k2 : Bool,
          (∑ m1 : Bool, ∑ m2 : Bool, ∑ u0 : Bool,
            wt a U2 (V 0) hL2 m2 (s 0) u0 * wt a U1 (V 0) hL1 m1 u0 (t 0) * wt a U1 U2 m1 k1 m2 k2) *
          (∑ u' : Fin m → Bool, rowStrip m a U1 V' k1 hR1 s' u' * rowStrip m a U2 V' k2 hR2 u' t')) =
        ∑ m1 : Bool, ∑ m2 : Bool,
          (∑ u0 : Bool, wt a U2 (V 0) hL2 m2 (s 0) u0 * wt a U1 (V 0) hL1 m1 u0 (t 0)) *
          (∑ k1 : Bool, ∑ k2 : Bool, wt a U1 U2 m1 k1 m2 k2 *
            (∑ u' : Fin m → Bool, rowStrip m a U1 V' k1 hR1 s' u' * rowStrip m a U2 V' k2 hR2 u' t')) := by
      simp only [Fintype.sum_bool]
      ring
    rw [hmid]
    simp_rw [ih a U1 U2 V' _ _ hR1 hR2 s' t']
    -- Reassemble RHS
    simp_rw [hsplit_u, rowStrip, hcons0, hconss]
    simp only [Fintype.sum_bool, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u' _ => by ring

def rowTransfer {K : Type*} [CommRing K] (n : ℕ) (a U : K) (V : Fin n → K) :
    Matrix (Fin n → Bool) (Fin n → Bool) K :=
  Matrix.of fun s t => rowStrip n a U V true false s t

-- Commutation of transfer matrices: (U1 - a^2 U2) * (T(U1) * T(U2)) = (U1 - a^2 U2) * (T(U2) * T(U1))
lemma rowTransfer_comm_mul {K : Type*} [CommRing K] (n : ℕ) (a U1 U2 : K) (V : Fin n → K) :
    (U1 - a ^ 2 * U2) • (rowTransfer n a U1 V * rowTransfer n a U2 V) =
    (U1 - a ^ 2 * U2) • (rowTransfer n a U2 V * rowTransfer n a U1 V) := by
  ext s t
  have h := rowStrip_ybe_train n a U1 U2 V true true false false s t
  simp only [Fintype.sum_bool, wt, zero_mul, mul_zero, zero_add, add_zero] at h
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, rowTransfer, Matrix.of_apply]
  rw [h, mul_comm]

-- Unconditional commutation over any CommRing with IsDomain (cancel U1 - a^2 U2 in K[X])
theorem rowTransfer_comm {K : Type*} [CommRing K] [IsDomain K] (n : ℕ) (a U1 U2 : K) (V : Fin n → K) :
    rowTransfer n a U1 V * rowTransfer n a U2 V = rowTransfer n a U2 V * rowTransfer n a U1 V := by
  by_cases hne : U1 - a ^ 2 * U2 ≠ 0
  · ext s t
    have h := congrArg (fun M => M s t) (rowTransfer_comm_mul n a U1 U2 V)
    simp only [Matrix.smul_apply, smul_eq_mul] at h
    exact mul_left_cancel₀ hne h
  · -- Lift to K[X] with X replacing U1, cancel X - C(a^2 * U2) ≠ 0, evaluate at U1
    have hpoly := rowTransfer_comm_mul (K := K[X]) n (C a) X (C U2) (fun j => C (V j))
    have hneX : X - C a ^ 2 * C U2 ≠ (0 : K[X]) := by
      have : X - C a ^ 2 * C U2 = X - C (a ^ 2 * U2) := by simp
      rw [this]
      exact (Polynomial.monic_X_sub_C _).ne_zero
    have hcommX : rowTransfer n (C a) X (fun j => C (V j)) * rowTransfer n (C a) (C U2) (fun j => C (V j)) =
        rowTransfer n (C a) (C U2) (fun j => C (V j)) * rowTransfer n (C a) X (fun j => C (V j)) := by
      refine Matrix.ext fun s t => ?_
      have h := congrArg (fun M => M s t) hpoly
      simp only [Matrix.smul_apply, smul_eq_mul] at h
      exact mul_left_cancel₀ hneX h
    -- Evaluate both sides at U1 via evalRingHom U1
    have hmap_strip : ∀ (m : ℕ) (p : K[X]) (Vp : Fin m → K) (hL hR : Bool) (s t : Fin m → Bool),
        (rowStrip m (C a) p (fun j => C (Vp j)) hL hR s t).eval U1 =
        rowStrip m a (p.eval U1) Vp hL hR s t := by
      intro m
      induction m with
      | zero => intro p Vp hL hR s t; simp [rowStrip]; split_ifs <;> simp
      | succ k ih =>
        intro p Vp hL hR s t
        simp only [rowStrip, Polynomial.eval_finsetSum, Polynomial.eval_mul]
        refine Finset.sum_congr rfl fun hM _ => ?_
        rw [ih p (fun j => Vp j.succ) hM hR (fun j => s j.succ) (fun j => t j.succ)]
        congr 1
        cases hL <;> cases hM <;> cases s 0 <;> cases t 0 <;> simp [wt]
    ext s t
    have h := congrArg (fun M => (M s t).eval U1) hcommX
    simp only [Matrix.mul_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      rowTransfer, Matrix.of_apply, hmap_strip, Polynomial.eval_X, Polynomial.eval_C] at h
    exact h

-- =========================================================================
-- Section 3: Partition Function Z_transfer, Symmetry in U & V, Recursion
-- =========================================================================

-- Ordered matrix product over Fin m: T(U 0) * T(U 1) * ... * T(U (m-1))
def rowProd {K : Type*} [CommRing K] (n : ℕ) (a : K) (V : Fin n → K) :
    (m : ℕ) → (Fin m → K) → Matrix (Fin n → Bool) (Fin n → Bool) K
  | 0,     _ => 1
  | k + 1, U => rowTransfer n a (U 0) V * rowProd n a V k (fun i => U i.succ)

def Z_transfer {K : Type*} [CommRing K] (n : ℕ) (a : K) (U V : Fin n → K) : K :=
  rowProd n a V n U (fun _ => false) (fun _ => true)

-- Symmetry of rowProd under any permutation of U (by rowTransfer_comm)
lemma rowProd_perm {K : Type*} [CommRing K] [IsDomain K] (n : ℕ) (a : K) (V : Fin n → K)
    (m : ℕ) (U : Fin m → K) (σ : Equiv.Perm (Fin m)) :
    rowProd n a V m (U ∘ σ) = rowProd n a V m U := by
  -- Use Commute + List.prod_perm (or Finset.noncommProd_eq_prod via commutative subalgebra)
  -- Express rowProd as (List.ofFn fun i => rowTransfer n a (U i) V).prod
  have hlist : ∀ (k : ℕ) (W : Fin k → K),
      rowProd n a V k W = (List.ofFn fun i : Fin k => rowTransfer n a (W i) V).prod := by
    intro k
    induction k with
    | zero => intro W; simp [rowProd]
    | succ k ih =>
      intro W
      rw [rowProd, List.ofFn_succ, List.prod_cons, ih]
  rw [hlist, hlist]
  -- Pairwise commutation of all transfer matrices gives equality for any permutation of a list
  have hcomm_list : ∀ (l1 l2 : List K), l1.Perm l2 →
      (l1.map fun u => rowTransfer n a u V).prod = (l2.map fun u => rowTransfer n a u V).prod := by
    intro l1 l2 hperm
    induction hperm with
    | nil => rfl
    | cons x _ ih => simp [ih]
    | swap x y l =>
      simp only [List.map_cons, List.prod_cons, ← Matrix.mul_assoc]
      rw [rowTransfer_comm n a y x V]
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
  have hmap : ∀ (W : Fin m → K),
      (List.ofFn fun i : Fin m => rowTransfer n a (W i) V) =
      (List.ofFn W).map (fun u => rowTransfer n a u V) := fun W => by
    rw [List.map_ofFn]; rfl
  rw [hmap, hmap]
  refine hcomm_list _ _ ?_
  have h1 : (List.ofFn (U ∘ σ) : Multiset K) = Finset.univ.val.map (U ∘ σ) := by
    rw [List.ofFn_eq_map]; rfl
  have h2 : (List.ofFn U : Multiset K) = Finset.univ.val.map U := by
    rw [List.ofFn_eq_map]; rfl
  have hperm_val : Finset.univ.val.map σ = Finset.univ.val := by
    have : Finset.univ.image σ = Finset.univ := by ext x; simp
    have hnd : (Finset.univ.val.map σ).Nodup := Finset.univ.nodup.map σ.injective
    have hmap : (Finset.univ.val.map σ) = (Finset.univ.image σ).val := by
      rw [Finset.image_val, Multiset.dedup_eq_self.mpr hnd]
    rw [hmap, this]
  rw [← Multiset.coe_eq_coe, h1, h2, ← Multiset.map_map, hperm_val]

lemma Z_transfer_perm_U {K : Type*} [CommRing K] [IsDomain K] (n : ℕ) (a : K) (U V : Fin n → K)
    (σ : Equiv.Perm (Fin n)) :
    Z_transfer n a (U ∘ σ) V = Z_transfer n a U V := by
  unfold Z_transfer
  rw [rowProd_perm]

-- Explicit 2D grid sum representation of Z_transfer (used for transpose symmetry)
-- Horizontal edges H : Fin n → Fin (n+1) → Bool, vertical edges E : Fin (n+1) → Fin n → Bool
-- with H i 0 = true, H i (last n) = false, E 0 j = false, E (last n) j = true.
def gridWeight {K : Type*} [CommRing K] (n : ℕ) (a : K) (U V : Fin n → K)
    (H : Fin n → Fin (n + 1) → Bool) (E : Fin (n + 1) → Fin n → Bool) : K :=
  ∏ i : Fin n, ∏ j : Fin n, wt a (U i) (V j) (H i j.castSucc) (H i j.succ) (E i.castSucc j) (E i.succ j)

-- Row strip equals sum over interior horizontal edges h : Fin (n+1) → Bool with h 0 = hL, h last = hR
lemma rowStrip_eq_sum_H {K : Type*} [CommRing K] :
    ∀ (n : ℕ) (a U : K) (V : Fin n → K) (hL hR : Bool) (s t : Fin n → Bool),
      rowStrip n a U V hL hR s t =
      ∑ h : Fin (n + 1) → Bool,
        (if h 0 = hL ∧ h (Fin.last n) = hR then
          ∏ j : Fin n, wt a U (V j) (h j.castSucc) (h j.succ) (s j) (t j)
        else 0) := by
  intro n
  induction n with
  | zero =>
    intro a U V hL hR s t
    simp only [rowStrip, Finset.univ_eq_empty, Finset.prod_empty]
    have huniq : ∀ h : Fin 1 → Bool, h (Fin.last 0) = h 0 := fun _ => rfl
    simp_rw [huniq]
    have hbij : (∑ h : Fin 1 → Bool, if h 0 = hL ∧ h 0 = hR then (1 : K) else 0) =
        ∑ b : Bool, if b = hL ∧ b = hR then (1 : K) else 0 :=
      Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ (fun _ => rfl)
    rw [hbij]
    cases hL <;> cases hR <;> simp
  | succ m ih =>
    intro a U V hL hR s t
    simp only [rowStrip]
    let e : (Bool × (Fin (m + 1) → Bool)) ≃ (Fin (m + 2) → Bool) := Fin.consEquiv (fun _ => Bool)
    have hsplit : (∑ h : Fin (m + 2) → Bool,
          if h 0 = hL ∧ h (Fin.last (m + 1)) = hR then
            ∏ j : Fin (m + 1), wt a U (V j) (h j.castSucc) (h j.succ) (s j) (t j)
          else 0) =
        ∑ h0 : Bool, ∑ h' : Fin (m + 1) → Bool,
          if h0 = hL ∧ h' (Fin.last m) = hR then
            wt a U (V 0) h0 (h' 0) (s 0) (t 0) *
              ∏ j : Fin m, wt a U (V j.succ) (h' j.castSucc) (h' j.succ) (s j.succ) (t j.succ)
          else 0 := by
      rw [← Fintype.sum_prod_type']
      refine (Fintype.sum_equiv e _ _ fun p => ?_).symm
      simp only [e, Fin.consEquiv_apply, Fin.cons_zero, Fin.prod_univ_succ,
        Fin.castSucc_zero, Fin.cons_succ]
      have hlast : Fin.cons (α := fun _ => Bool) p.1 p.2 (Fin.last (m + 1)) = p.2 (Fin.last m) := by
        rw [← Fin.succ_last, Fin.cons_succ]
      have hstep : ∀ j : Fin m, Fin.cons (α := fun _ => Bool) p.1 p.2 j.succ.castSucc = p.2 j.castSucc := fun j => by
        rw [Fin.castSucc_succ, Fin.cons_succ]
      simp_rw [hlast, hstep]
    symm
    rw [hsplit, Finset.sum_eq_single hL]
    · have hpart : (∑ h' : Fin (m + 1) → Bool,
            if h' (Fin.last m) = hR then
              wt a U (V 0) hL (h' 0) (s 0) (t 0) *
                ∏ j : Fin m, wt a U (V j.succ) (h' j.castSucc) (h' j.succ) (s j.succ) (t j.succ)
            else 0) =
          ∑ hM : Bool, ∑ h' : Fin (m + 1) → Bool,
            if h' 0 = hM ∧ h' (Fin.last m) = hR then
              wt a U (V 0) hL hM (s 0) (t 0) *
                ∏ j : Fin m, wt a U (V j.succ) (h' j.castSucc) (h' j.succ) (s j.succ) (t j.succ)
            else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h' _ => ?_
        rw [Finset.sum_eq_single (h' 0)]
        · simp
        · intro b _ hb; simp [hb.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp only [true_and]
      rw [hpart]
      refine Finset.sum_congr rfl fun hM _ => ?_
      rw [ih a U (fun j => V j.succ) hM hR (fun j => s j.succ) (fun j => t j.succ), Finset.mul_sum]
      refine Finset.sum_congr rfl fun h' _ => by
        by_cases h0 : h' 0 = hM <;> by_cases hL' : h' (Fin.last m) = hR <;> simp [h0, hL']
    · intro h0 _ hh0
      exact Finset.sum_eq_zero fun h' _ => if_neg fun h => hh0 h.1
    · intro h; exact absurd (Finset.mem_univ _) h

-- Z_transfer equals sum of gridWeight over all DWBC states (H, E)
lemma Z_transfer_eq_sum_grid {K : Type*} [CommRing K] (n : ℕ) (a : K) (U V : Fin n → K) :
    Z_transfer n a U V =
    ∑ H : Fin n → Fin (n + 1) → Bool, ∑ E : Fin (n + 1) → Fin n → Bool,
      if (∀ i, H i 0 = true ∧ H i (Fin.last n) = false) ∧
         (E 0 = fun _ => false) ∧ (E (Fin.last n) = fun _ => true)
      then gridWeight n a U V H E else 0 := by
  -- Prove for general rowProd m (0 ≤ m ≤ n) by induction on m
  have hgen : ∀ (m : ℕ) (Um : Fin m → K) (s0 t0 : Fin n → Bool),
      rowProd n a V m Um s0 t0 =
      ∑ H : Fin m → Fin (n + 1) → Bool, ∑ E : Fin (m + 1) → Fin n → Bool,
        if (∀ i, H i 0 = true ∧ H i (Fin.last n) = false) ∧
           (E 0 = s0) ∧ (E (Fin.last m) = t0)
        then ∏ i : Fin m, ∏ j : Fin n,
          wt a (Um i) (V j) (H i j.castSucc) (H i j.succ) (E i.castSucc j) (E i.succ j)
        else 0 := by
    intro m
    induction m with
    | zero =>
      intro Um s0 t0
      simp only [rowProd, Matrix.one_apply, Finset.univ_eq_empty, Finset.prod_empty,
        IsEmpty.forall_iff, true_and]
      have hH : (∑ _H : Fin 0 → Fin (n + 1) → Bool,
          ∑ E : Fin 1 → Fin n → Bool, if E 0 = s0 ∧ E (Fin.last 0) = t0 then (1 : K) else 0) =
          ∑ E : Fin 1 → Fin n → Bool, if E 0 = s0 ∧ E 0 = t0 then (1 : K) else 0 := by
        simp
      rw [hH]
      have hbij : (∑ E : Fin 1 → Fin n → Bool, if E 0 = s0 ∧ E 0 = t0 then (1 : K) else 0) =
          ∑ u : Fin n → Bool, if u = s0 ∧ u = t0 then (1 : K) else 0 :=
        Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n → Bool)) _ _ (fun _ => rfl)
      rw [hbij, Finset.sum_eq_single s0]
      · simp
      · intro u _ hu; simp [hu]
      · intro h; exact absurd (Finset.mem_univ _) h
    | succ k ih =>
      intro Um s0 t0
      rw [rowProd, Matrix.mul_apply]
      simp only [rowTransfer, Matrix.of_apply]
      simp_rw [rowStrip_eq_sum_H, ih (fun i => Um i.succ)]
      -- Combine (h0, H') into H : Fin (k+1) → ... and (s0, E') into E : Fin (k+2) → ...
      let eH : ((Fin (n + 1) → Bool) × (Fin k → Fin (n + 1) → Bool)) ≃ (Fin (k + 1) → Fin (n + 1) → Bool) :=
        Fin.consEquiv (fun _ => Fin (n + 1) → Bool)
      let eE : ((Fin n → Bool) × (Fin (k + 1) → Fin n → Bool)) ≃ (Fin (k + 2) → Fin n → Bool) :=
        Fin.consEquiv (fun _ => Fin n → Bool)
      symm
      rw [← Fintype.sum_equiv eH (fun p => ∑ E : Fin (k + 2) → Fin n → Bool,
        if (∀ i : Fin (k + 1), eH p i 0 = true ∧ eH p i (Fin.last n) = false) ∧
           (E 0 = s0) ∧ (E (Fin.last (k + 1)) = t0)
        then ∏ i : Fin (k + 1), ∏ j : Fin n,
          wt a (Um i) (V j) (eH p i j.castSucc) (eH p i j.succ) (E i.castSucc j) (E i.succ j)
        else 0) _ (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      simp_rw [← Fintype.sum_equiv eE (fun p => _) _ (fun _ => rfl), Fintype.sum_prod_type]
      -- Peel E0 = s0
      have hpeelE : ∀ (h0 : Fin (n + 1) → Bool) (H' : Fin k → Fin (n + 1) → Bool),
          (∑ x : Fin n → Bool, ∑ E' : Fin (k + 1) → Fin n → Bool,
            if (∀ i : Fin (k + 1), eH (h0, H') i 0 = true ∧ eH (h0, H') i (Fin.last n) = false) ∧
               (eE (x, E') 0 = s0) ∧ (eE (x, E') (Fin.last (k + 1)) = t0)
            then ∏ i : Fin (k + 1), ∏ j : Fin n,
              wt a (Um i) (V j) (eH (h0, H') i j.castSucc) (eH (h0, H') i j.succ)
                (eE (x, E') i.castSucc j) (eE (x, E') i.succ j)
            else 0) =
          ∑ E' : Fin (k + 1) → Fin n → Bool,
            if (∀ i : Fin (k + 1), Fin.cons (α := fun _ => Fin (n + 1) → Bool) h0 H' i 0 = true ∧
                  Fin.cons (α := fun _ => Fin (n + 1) → Bool) h0 H' i (Fin.last n) = false) ∧
               (Fin.cons (α := fun _ => Fin n → Bool) s0 E' 0 = s0) ∧
               (Fin.cons (α := fun _ => Fin n → Bool) s0 E' (Fin.last (k + 1)) = t0)
            then ∏ i : Fin (k + 1), ∏ j : Fin n,
              wt a (Um i) (V j)
                (Fin.cons (α := fun _ => Fin (n + 1) → Bool) h0 H' i j.castSucc)
                (Fin.cons (α := fun _ => Fin (n + 1) → Bool) h0 H' i j.succ)
                (Fin.cons (α := fun _ => Fin n → Bool) s0 E' i.castSucc j)
                (Fin.cons (α := fun _ => Fin n → Bool) s0 E' i.succ j)
            else 0 := by
        intro h0 H'
        rw [Finset.sum_eq_single s0]
        · rfl
        · intro x _ hx
          refine Finset.sum_eq_zero fun E' _ => ?_
          have h0x : eE (x, E') 0 = x := by simp [eE]
          simp [h0x, hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hpeelE]
      -- Now sum over u = E' 0
      have hreord :
            (∑ h0 : Fin (n + 1) → Bool, ∑ H' : Fin k → Fin (n + 1) → Bool,
              ∑ E' : Fin (k + 1) → Fin n → Bool,
              if (∀ i : Fin (k + 1), Fin.cons (α := fun _ => Fin (n + 1) → Bool) h0 H' i 0 = true ∧
                    Fin.cons (α := fun _ => Fin (n + 1) → Bool) h0 H' i (Fin.last n) = false) ∧
                 (Fin.cons (α := fun _ => Fin n → Bool) s0 E' 0 = s0) ∧
                 (Fin.cons (α := fun _ => Fin n → Bool) s0 E' (Fin.last (k + 1)) = t0)
              then ∏ i : Fin (k + 1), ∏ j : Fin n,
                wt a (Um i) (V j)
                  (Fin.cons (α := fun _ => Fin (n + 1) → Bool) h0 H' i j.castSucc)
                  (Fin.cons (α := fun _ => Fin (n + 1) → Bool) h0 H' i j.succ)
                  (Fin.cons (α := fun _ => Fin n → Bool) s0 E' i.castSucc j)
                  (Fin.cons (α := fun _ => Fin n → Bool) s0 E' i.succ j)
              else 0) =
            ∑ u : Fin n → Bool,
              (∑ h0 : Fin (n + 1) → Bool,
                if h0 0 = true ∧ h0 (Fin.last n) = false then
                  ∏ j : Fin n, wt a (Um 0) (V j) (h0 j.castSucc) (h0 j.succ) (s0 j) (u j)
                else 0) *
              (∑ H' : Fin k → Fin (n + 1) → Bool, ∑ E' : Fin (k + 1) → Fin n → Bool,
                if (∀ i : Fin k, H' i 0 = true ∧ H' i (Fin.last n) = false) ∧
                   (E' 0 = u) ∧ (E' (Fin.last k) = t0)
                then ∏ i : Fin k, ∏ j : Fin n,
                  wt a (Um i.succ) (V j) (H' i j.castSucc) (H' i j.succ)
                    (E' i.castSucc j) (E' i.succ j)
                else 0) := by
          -- Partition E' by u = E' 0
          simp_rw [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, Fin.prod_univ_succ,
            Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ]
          have hlast : ∀ E' : Fin (k + 1) → Fin n → Bool,
              Fin.cons (α := fun _ => Fin n → Bool) s0 E' (Fin.last (k + 1)) = E' (Fin.last k) := fun E' => by
            rw [← Fin.succ_last, Fin.cons_succ]
          have hcs : ∀ (E' : Fin (k + 1) → Fin n → Bool) (i : Fin k),
              Fin.cons (α := fun _ => Fin n → Bool) s0 E' i.succ.castSucc = E' i.castSucc := fun E' i => by
            rw [Fin.castSucc_succ, Fin.cons_succ]
          simp_rw [hlast, hcs]
          conv_rhs =>
            arg 2; ext u; rw [Finset.sum_mul]
            arg 2; ext h0; rw [Finset.mul_sum]
            arg 2; ext H'; rw [Finset.mul_sum]
          conv_rhs =>
            rw [Finset.sum_comm]
            arg 2; ext h0; rw [Finset.sum_comm]
            arg 2; ext H'; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h0 _ => Finset.sum_congr rfl fun H' _ =>
            Finset.sum_congr rfl fun E' _ => ?_
          rw [Finset.sum_eq_single (E' 0)]
          · by_cases h1 : h0 0 = true ∧ h0 (Fin.last n) = false <;>
              by_cases h2 : (∀ i : Fin k, H' i 0 = true ∧ H' i (Fin.last n) = false) ∧ E' (Fin.last k) = t0 <;>
              simp [h1, h2]
          · intro u _ hu; simp [Ne.symm hu]
          · intro h; exact absurd (Finset.mem_univ _) h
      exact hreord
  exact hgen n U (fun _ => false) (fun _ => true)

-- Transpose symmetry: Z_transfer n a U V = (∏ i j, U i * V j) * Z_transfer n a (fun j => (V j)⁻¹) (fun i => (U i)⁻¹)
theorem Z_transfer_transpose {K : Type*} [Field K] (n : ℕ) (a : K) (U V : Fin n → K)
    (hU : ∀ i, U i ≠ 0) (hV : ∀ j, V j ≠ 0) :
    Z_transfer n a U V =
    (∏ i : Fin n, ∏ j : Fin n, U i * V j) *
      Z_transfer n a (fun j => (V j)⁻¹) (fun i => (U i)⁻¹) := by
  rw [Z_transfer_eq_sum_grid, Z_transfer_eq_sum_grid, Finset.mul_sum]
  -- Bijection (H, E) ↦ (H', E') where H' j i = !(E i j), E' j i = !(H i j)
  let swapHE : ((Fin n → Fin (n + 1) → Bool) × (Fin (n + 1) → Fin n → Bool)) ≃
      ((Fin n → Fin (n + 1) → Bool) × (Fin (n + 1) → Fin n → Bool)) :=
    { toFun := fun p => (fun j i => !(p.2 i j), fun j i => !(p.1 i j))
      invFun := fun p => (fun i j => !(p.2 j i), fun i j => !(p.1 j i))
      left_inv := fun ⟨H, E⟩ => by ext i j <;> simp
      right_inv := fun ⟨H, E⟩ => by ext i j <;> simp }
  rw [← Fintype.sum_prod_type']
  conv_rhs =>
    arg 2; ext H; rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv swapHE _ _ fun ⟨H, E⟩ => ?_
  have hcond :
      ((∀ i, H i 0 = true ∧ H i (Fin.last n) = false) ∧
        (E 0 = fun _ => false) ∧ (E (Fin.last n) = fun _ => true)) ↔
      ((∀ j, (!(E 0 j)) = true ∧ (!(E (Fin.last n) j)) = false) ∧
        ((fun i => !(H i 0)) = fun _ => false) ∧ ((fun i => !(H i (Fin.last n))) = fun _ => true)) := by
    constructor
    · rintro ⟨hH, hE0, hEL⟩
      refine ⟨fun j => ?_, funext fun i => ?_, funext fun i => ?_⟩
      · simp [hE0, hEL]
      · simp [(hH i).1]
      · simp [(hH i).2]
    · rintro ⟨hE, hH0, hHL⟩
      refine ⟨fun i => ?_, funext fun j => ?_, funext fun j => ?_⟩
      · have a1 := congrFun hH0 i
        have a2 := congrFun hHL i
        cases h1 : H i 0 <;> cases h2 : H i (Fin.last n) <;> simp_all
      · have a1 := (hE j).1
        cases h1 : E 0 j <;> simp_all
      · have a2 := (hE j).2
        cases h2 : E (Fin.last n) j <;> simp_all
  simp only [swapHE, Equiv.coe_fn_mk]
  by_cases hc : (∀ i, H i 0 = true ∧ H i (Fin.last n) = false) ∧
      (E 0 = fun _ => false) ∧ (E (Fin.last n) = fun _ => true)
  · have hc' := hcond.1 hc
    rw [if_pos hc, if_pos hc']
    dsimp only [gridWeight]
    rw [Finset.prod_comm (f := fun j i => _)]
    rw [show (∏ i : Fin n, ∏ j : Fin n, U i * V j) *
        (∏ i : Fin n, ∏ j : Fin n, wt a (V i)⁻¹ (U j)⁻¹ (!E j.castSucc i) (!E j.succ i) (!H j i.castSucc) (!H j i.succ)) =
        ∏ y : Fin n, ∏ x : Fin n,
          (U x * V y) * wt a (V y)⁻¹ (U x)⁻¹ (!E x.castSucc y) (!E x.succ y) (!H x y.castSucc) (!H x y.succ) by
      conv_lhs =>
        arg 1
        rw [Finset.prod_comm]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun y _ => ?_
      rw [← Finset.prod_mul_distrib]]
    refine Finset.prod_congr rfl fun y _ => Finset.prod_congr rfl fun x _ => ?_
    exact wt_transpose a (hU x) (hV y) _ _ _ _
  · have hc' : ¬ ((∀ j, (!(E 0 j)) = true ∧ (!(E (Fin.last n) j)) = false) ∧
        ((fun i => !(H i 0)) = fun _ => false) ∧ ((fun i => !(H i (Fin.last n))) = fun _ => true)) :=
      fun h => hc (hcond.2 h)
    rw [if_neg hc, if_neg hc', mul_zero]

-- Symmetry of Z_transfer in V (for nonzero U, V over any Field)
lemma Z_transfer_perm_V {K : Type*} [Field K] (n : ℕ) (a : K) (U V : Fin n → K)
    (hU : ∀ i, U i ≠ 0) (hV : ∀ j, V j ≠ 0) (σ : Equiv.Perm (Fin n)) :
    Z_transfer n a U (V ∘ σ) = Z_transfer n a U V := by
  rw [Z_transfer_transpose n a U (V ∘ σ) hU (fun j => hV (σ j)),
    Z_transfer_transpose n a U V hU hV]
  have hprod : (∏ i : Fin n, ∏ j : Fin n, U i * (V ∘ σ) j) = ∏ i : Fin n, ∏ j : Fin n, U i * V j := by
    refine Finset.prod_congr rfl fun i _ => ?_
    exact Fintype.prod_equiv σ (fun j => U i * V (σ j)) (fun j => U i * V j) (fun _ => rfl)
  rw [hprod]
  congr 1
  exact Z_transfer_perm_U n a (fun j => (V j)⁻¹) (fun i => (U i)⁻¹) σ

-- =========================================================================
-- Section 4: Recursion at U 0 = V 0 and Degree Bound in U 0
-- =========================================================================

-- At U 0 = V 0, corner (0,0) is forced to State 1, freezing row 0 (State 3) and col 0 (State 4)
theorem Z_transfer_eval_eq {K : Type*} [CommRing K] (n : ℕ) (a : K)
    (U V : Fin (n + 1) → K) (hUV : U 0 = V 0) :
    Z_transfer (n + 1) a U V =
    (1 - a ^ 2) * V 0 *
      (∏ j : Fin n, (U 0 - a ^ 2 * V j.succ)) *
      (∏ i : Fin n, (U i.succ - a ^ 2 * V 0)) *
      Z_transfer n a (fun i => U i.succ) (fun j => V j.succ) := by
  -- Use Z_transfer_eq_sum_grid: H 0 0 = true, E 0 0 = false, and wt a (V 0) (V 0) true true false false = 0!
  rw [Z_transfer_eq_sum_grid, Z_transfer_eq_sum_grid]
  -- Helper: if H i 0 = true, E 0 j = false, and U 0 = V 0, then in any nonzero term:
  -- H 0 (j+1) = false for all j, E (i+1) 0 = true for all i!
  have hforce : ∀ (H : Fin (n + 1) → Fin (n + 2) → Bool) (E : Fin (n + 2) → Fin (n + 1) → Bool),
      (∀ i, H i 0 = true ∧ H i (Fin.last (n + 1)) = false) →
      E 0 = (fun _ => false) → E (Fin.last (n + 1)) = (fun _ => true) →
      gridWeight (n + 1) a U V H E ≠ 0 →
      (∀ j : Fin (n + 1), H 0 j.succ = false ∧ E 1 j = (if j = 0 then true else false)) ∧
      (∀ i : Fin (n + 1), E i.succ 0 = true ∧ H i 1 = (if i = 0 then false else true)) := by
    intro H E hH hE0 hEL hnz
    have hwt_nz : ∀ i j : Fin (n + 1),
        wt a (U i) (V j) (H i j.castSucc) (H i j.succ) (E i.castSucc j) (E i.succ j) ≠ 0 := by
      intro i j h0
      apply hnz
      unfold gridWeight
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Finset.prod_eq_zero (Finset.mem_univ j) h0)
    -- Step 1: corner (0, 0) has H 0 0 = true, E 0 0 = false, U 0 = V 0 ⇒ H 0 1 = false, E 1 0 = true
    have h00 : H 0 1 = false ∧ E 1 0 = true := by
      have hz := hwt_nz 0 0
      have hH0 : H 0 0 = true := (hH 0).1
      have hE00 : E 0 0 = false := congrFun hE0 0
      rw [Fin.castSucc_zero, Fin.succ_zero_eq_one, hH0, hE00, hUV] at hz
      cases h1 : H 0 1 <;> cases h2 : E 1 0 <;> simp [wt, h1, h2] at hz
      exact ⟨rfl, rfl⟩
    -- Step 2: inductively along row 0 (j = 0..n): H 0 (j+1) = false and E 1 j = (j == 0)
    have hrow0 : ∀ j : Fin (n + 1), H 0 j.succ = false ∧ E 1 j = (if j = 0 then true else false) := by
      intro j
      induction j using Fin.induction with
      | zero => simpa using h00
      | succ k ih =>
        have hz := hwt_nz 0 k.succ
        have hE0k : E 0 k.succ = false := congrFun hE0 k.succ
        have hHk : H 0 k.succ.castSucc = false := by
          rw [Fin.castSucc_succ]; exact ih.1
        rw [Fin.castSucc_zero, Fin.succ_zero_eq_one, hHk, hE0k] at hz
        cases h1 : H 0 k.succ.succ <;> cases h2 : E 1 k.succ <;> simp [wt, h1, h2] at hz
        simp [Fin.succ_ne_zero]
    -- Step 3: inductively down col 0 (i = 0..n): E (i+1) 0 = true and H i 1 = (i != 0)
    have hcol0 : ∀ i : Fin (n + 1), E i.succ 0 = true ∧ H i 1 = (if i = 0 then false else true) := by
      intro i
      induction i using Fin.induction with
      | zero => simpa using ⟨h00.2, h00.1⟩
      | succ k ih =>
        have hz := hwt_nz k.succ 0
        have hHk0 : H k.succ 0 = true := (hH k.succ).1
        have hEk0 : E k.succ.castSucc 0 = true := by
          rw [Fin.castSucc_succ]; exact ih.1
        rw [Fin.castSucc_zero, Fin.succ_zero_eq_one, hHk0, hEk0] at hz
        cases h1 : H k.succ 1 <;> cases h2 : E k.succ.succ 0 <;> simp [wt, h1, h2] at hz
        simp [Fin.succ_ne_zero]
    exact ⟨hrow0, hcol0⟩
  -- Now restrict sum to forced (H, E) and biject with n x n subgrid (H', E')
  let extendH (H' : Fin n → Fin (n + 1) → Bool) : Fin (n + 1) → Fin (n + 2) → Bool :=
    Fin.cons (Fin.cons true (fun _ => false)) (fun i => Fin.cons true (H' i))
  let extendE (E' : Fin (n + 1) → Fin n → Bool) : Fin (n + 2) → Fin (n + 1) → Bool :=
    Fin.cons (fun _ => false) (fun i => Fin.cons true (E' i))
  -- Any nonzero term on LHS equals (extendH H', extendE E') for unique (H', E')
  have hwt_ext : ∀ (H' : Fin n → Fin (n + 1) → Bool) (E' : Fin (n + 1) → Fin n → Bool),
      E' 0 = (fun _ => false) →
      (∀ i, H' i 0 = true) →
      gridWeight (n + 1) a U V (extendH H') (extendE E') =
      (1 - a ^ 2) * V 0 *
        (∏ j : Fin n, (U 0 - a ^ 2 * V j.succ)) *
        (∏ i : Fin n, (U i.succ - a ^ 2 * V 0)) *
        gridWeight n a (fun i => U i.succ) (fun j => V j.succ) H' E' := by
    intro H' E' hE'0 hH'0
    unfold gridWeight
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have h00 : wt a (U 0) (V 0) (extendH H' 0 0) (extendH H' 0 1) (extendE E' 0 0) (extendE E' 1 0) =
        (1 - a ^ 2) * V 0 := by
      simp [extendH, extendE, wt]
    have hrow : (∏ j : Fin n, wt a (U 0) (V j.succ)
        (extendH H' 0 j.succ.castSucc) (extendH H' 0 j.succ.succ)
        (extendE E' 0 j.succ) (extendE E' 1 j.succ)) =
        ∏ j : Fin n, (U 0 - a ^ 2 * V j.succ) := by
      refine Finset.prod_congr rfl fun j _ => ?_
      have h1 : extendH H' 0 j.succ.castSucc = false := by
        rw [Fin.castSucc_succ]; simp [extendH]
      have h2 : extendH H' 0 j.succ.succ = false := by simp [extendH]
      have h3 : extendE E' 0 j.succ = false := by simp [extendE]
      have h4 : extendE E' 1 j.succ = false := by
        change E' 0 j = false; exact congrFun hE'0 j
      rw [h1, h2, h3, h4]; simp [wt]
    have hrest : (∏ i : Fin n, ∏ j : Fin (n + 1),
        wt a (U i.succ) (V j) (extendH H' i.succ j.castSucc) (extendH H' i.succ j.succ)
          (extendE E' i.succ.castSucc j) (extendE E' i.succ.succ j)) =
        (∏ i : Fin n, (U i.succ - a ^ 2 * V 0)) *
        (∏ i : Fin n, ∏ j : Fin n,
          wt a (U i.succ) (V j.succ) (H' i j.castSucc) (H' i j.succ) (E' i.castSucc j) (E' i.succ j)) := by
      simp_rw [Fin.prod_univ_succ, Finset.prod_mul_distrib]
      congr 1
      · refine Finset.prod_congr rfl fun i _ => ?_
        have h1 : extendH H' i.succ 0 = true := by simp [extendH]
        have h2 : extendH H' i.succ 1 = true := by
          change H' i 0 = true; exact hH'0 i
        have h3 : extendE E' i.succ.castSucc 0 = true := by
          rw [Fin.castSucc_succ]; simp [extendE]
        have h4 : extendE E' i.succ.succ 0 = true := by simp [extendE]
        rw [Fin.castSucc_zero, Fin.succ_zero_eq_one, h1, h2, h3, h4]; simp [wt]
    rw [Fin.castSucc_zero, Fin.succ_zero_eq_one, h00, hrow, hrest]
    ring
  -- Match sums on LHS and RHS via Finset.sum_bij_ne_zero (only nonzero terms participate!)
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', Finset.mul_sum]
  symm
  refine Finset.sum_bij_ne_zero (fun p _ _ => (extendH p.1, extendE p.2)) ?_ ?_ ?_ ?_
  · intro _ _ _; exact Finset.mem_univ _
  · intro ⟨H1, E1⟩ _ _ ⟨H2, E2⟩ _ _ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    refine Prod.ext (funext fun i => funext fun j => ?_) (funext fun i => funext fun j => ?_)
    · simpa [extendH] using congrFun (congrFun h1 i.succ) j.succ
    · simpa [extendE] using congrFun (congrFun h2 i.succ) j.succ
  · intro ⟨H, E⟩ _ hnz
    have hcond : (∀ i, H i 0 = true ∧ H i (Fin.last (n + 1)) = false) ∧
        (E 0 = fun _ => false) ∧ (E (Fin.last (n + 1)) = fun _ => true) := by
      by_contra h
      exact hnz (by simp [h])
    have hgw_nz : gridWeight (n + 1) a U V H E ≠ 0 := by
      simpa [hcond] using hnz
    obtain ⟨hrow0, hcol0⟩ := hforce H E hcond.1 hcond.2.1 hcond.2.2 hgw_nz
    let H' : Fin n → Fin (n + 1) → Bool := fun i j => H i.succ j.succ
    let E' : Fin (n + 1) → Fin n → Bool := fun i j => E i.succ j.succ
    have hcond' : (∀ i, H' i 0 = true ∧ H' i (Fin.last n) = false) ∧
        (E' 0 = fun _ => false) ∧ (E' (Fin.last n) = fun _ => true) := by
      refine ⟨fun i => ⟨?_, ?_⟩, funext fun j => ?_, funext fun j => ?_⟩
      · simpa [H', Fin.succ_zero_eq_one, Fin.succ_ne_zero] using (hcol0 i.succ).2
      · simpa [H', Fin.succ_last] using (hcond.1 i.succ).2
      · simpa [E', Fin.succ_zero_eq_one, Fin.succ_ne_zero] using (hrow0 j.succ).2
      · simpa [E', Fin.succ_last] using congrFun hcond.2.2 j.succ
    have hHeq : extendH H' = H := by
      ext i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simpa [extendH] using (hcond.1 0).1.symm
        · simpa [extendH] using (hrow0 j').1.symm
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simpa [extendH] using (hcond.1 i'.succ).1.symm
        · simp [extendH, H']
    have hEeq : extendE E' = E := by
      ext i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · simpa [extendE] using (congrFun hcond.2.1 j).symm
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simpa [extendE] using (hcol0 i').1.symm
        · simp [extendE, E']
    have hnz' : (1 - a ^ 2) * V 0 * (∏ j : Fin n, (U 0 - a ^ 2 * V j.succ)) *
        (∏ i : Fin n, (U i.succ - a ^ 2 * V 0)) *
        (if (∀ i, H' i 0 = true ∧ H' i (Fin.last n) = false) ∧
            (E' 0 = fun _ => false) ∧ (E' (Fin.last n) = fun _ => true)
         then gridWeight n a (fun i => U i.succ) (fun j => V j.succ) H' E' else 0) ≠ 0 := by
      rw [if_pos hcond', ← hwt_ext H' E' hcond'.2.1 (fun i => (hcond'.1 i).1), hHeq, hEeq]
      exact hgw_nz
    exact ⟨(H', E'), Finset.mem_univ _, hnz', Prod.ext hHeq hEeq⟩
  · intro ⟨H', E'⟩ _ hnz'
    have hcond' : (∀ i, H' i 0 = true ∧ H' i (Fin.last n) = false) ∧
        (E' 0 = fun _ => false) ∧ (E' (Fin.last n) = fun _ => true) := by
      by_contra h
      exact hnz' (by simp [h])
    have hcond : (∀ i, extendH H' i 0 = true ∧ extendH H' i (Fin.last (n + 1)) = false) ∧
        (extendE E' 0 = fun _ => false) ∧ (extendE E' (Fin.last (n + 1)) = fun _ => true) := by
      refine ⟨fun i => ?_, rfl, funext fun j => ?_⟩
      · refine Fin.cases ?_ (fun i' => ?_) i
        · simp [extendH, ← Fin.succ_last]
        · simp [extendH, ← Fin.succ_last, (hcond'.1 i').2]
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp [extendE, ← Fin.succ_last]
        · simp [extendE, ← Fin.succ_last, congrFun hcond'.2.2 j']
    rw [if_pos hcond', if_pos hcond]
    exact (hwt_ext H' E' hcond'.2.1 (fun i => (hcond'.1 i).1)).symm

-- Degree bound: as a polynomial in U 0, Z_transfer (n + 1) has natDegree ≤ n
lemma Z_transfer_natDegree_U0 {K : Type*} [CommRing K] (n : ℕ) (a : K)
    (U' : Fin n → K) (V : Fin (n + 1) → K) :
    (Z_transfer (n + 1) (C a) (Fin.cons X (fun i => C (U' i))) (fun j => C (V j))).natDegree ≤ n := by
  -- Row 0 transitions from s = (fun _ => false) to t: must contain at least one State 1 (deg 0 in X)!
  -- Prove directly on rowStrip (m + 1) (C a) X (C ∘ V) true false (fun _ => false) t!
  have hrow_deg : ∀ (m : ℕ) (Vm : Fin m → K) (hL hR : Bool) (t : Fin m → Bool),
      (rowStrip m (C a) X (fun j => C (Vm j)) hL hR (fun _ => false) t).natDegree ≤
      if hL = true ∧ hR = false then m - 1 else m := by
    intro m
    induction m with
    | zero =>
      intro Vm hL hR t
      simp only [rowStrip]
      split_ifs <;> simp
    | succ k ih =>
      intro Vm hL hR t
      simp only [rowStrip]
      refine (Polynomial.natDegree_sum_le _ _).trans ?_
      refine Finset.sup_le fun hM _ => ?_
      have hwt_deg : (wt (C a) X (C (Vm 0)) hL hM false (t 0)).natDegree ≤
          if hL = true ∧ hM = false then 0 else 1 := by
        cases hL <;> cases hM <;> cases t 0 <;> simp only [wt, Bool.false_eq_true, Bool.true_eq_false,
          ↓reduceIte, and_self, and_false, false_and, Polynomial.natDegree_zero, Nat.zero_le]
        · have : X - C a ^ 2 * C (Vm 0) = X - C (a ^ 2 * Vm 0) := by simp
          rw [this]; exact Polynomial.natDegree_X_sub_C_le _
        · have : (1 - C a ^ 2) * C (Vm 0) = C ((1 - a ^ 2) * Vm 0) := by simp
          rw [this, Polynomial.natDegree_C]
        · exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_sub_C_le _)
      dsimp only [Function.comp_apply]
      by_cases hzero : rowStrip k (C a) X (fun j => C (Vm j.succ)) hM hR (fun _ => false) (fun j => t j.succ) = 0
      · rw [hzero, mul_zero, Polynomial.natDegree_zero]
        exact Nat.zero_le _
      · have hne_base : ¬ (k = 0 ∧ hM = true ∧ hR = false) := by
          rintro ⟨rfl, rfl, rfl⟩
          exact hzero (by simp [rowStrip])
        have hsub := ih (fun j => Vm j.succ) hM hR (fun j => t j.succ)
        refine (Polynomial.natDegree_mul_le).trans ?_
        have hcase : (if hL = true ∧ hM = false then 0 else 1) +
            (if hM = true ∧ hR = false then k - 1 else k) ≤
            if hL = true ∧ hR = false then k else k + 1 := by
          cases hL <;> cases hM <;> cases hR <;> simp at hne_base ⊢ <;> omega
        exact (Nat.add_le_add hwt_deg hsub).trans hcase
  -- Unfold Z_transfer = ∑ t, rowStrip (n+1) (C a) X (C ∘ V) true false (fun _ => false) t * C (rowProd ...)
  unfold Z_transfer
  rw [rowProd, Matrix.mul_apply]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  refine Finset.sup_le fun t _ => ?_
  -- Second factor is constant in X (lies in image of C)
  have hconst : ∀ (k : ℕ) (Uk : Fin k → K) (s0 t0 : Fin (n + 1) → Bool),
      (rowProd (n + 1) (C a) (fun j => C (V j)) k (fun i => C (Uk i)) s0 t0).natDegree = 0 := by
    intro k Uk s0 t0
    have hmap : ∀ (m : ℕ) (a0 u0 : K) (Vm : Fin m → K) (hL hR : Bool) (s1 t1 : Fin m → Bool),
        rowStrip m (C a0) (C u0) (fun j => C (Vm j)) hL hR s1 t1 =
        C (rowStrip m a0 u0 Vm hL hR s1 t1) := by
      intro m
      induction m with
      | zero => intro a0 u0 Vm hL hR s1 t1; simp [rowStrip]
      | succ r ihr =>
        intro a0 u0 Vm hL hR s1 t1
        simp only [rowStrip, map_sum, map_mul]
        refine Finset.sum_congr rfl fun hM _ => ?_
        rw [ihr]
        congr 1
        cases hL <;> cases hM <;> cases s1 0 <;> cases t1 0 <;> simp [wt]
    have hprod_C : ∀ (r : ℕ) (Ur : Fin r → K) (s1 t1 : Fin (n + 1) → Bool),
        rowProd (n + 1) (C a) (fun j => C (V j)) r (fun i => C (Ur i)) s1 t1 =
        C (rowProd (n + 1) a V r Ur s1 t1) := by
      intro r
      induction r with
      | zero => intro Ur s1 t1; simp [rowProd, Matrix.one_apply]
      | succ r ihr =>
        intro Ur s1 t1
        simp only [rowProd, Matrix.mul_apply, rowTransfer, Matrix.of_apply, map_sum, map_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [hmap, ihr]
    rw [hprod_C, Polynomial.natDegree_C]
  refine (Polynomial.natDegree_mul_le).trans ?_
  have hc := hconst n U' t (fun _ => true)
  simp only [Fin.cons_zero, Fin.cons_succ] at hc ⊢
  rw [hc, add_zero]
  simpa [rowTransfer] using hrow_deg (n + 1) V true false t

-- =========================================================================
-- Section 5: Izergin-Korepin Determinant Theorem
-- =========================================================================

def ikMatrix {K : Type*} [Field K] (n : ℕ) (a : K) (U V : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => ((1 - a ^ 2) * V j) / ((U i - V j) * (U i - a ^ 2 * V j))

def ikRHS {K : Type*} [Field K] (n : ℕ) (a : K) (U V : Fin n → K) : K :=
  ((∏ i : Fin n, ∏ j : Fin n, (U i - V j) * (U i - a ^ 2 * V j)) /
   ((∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (U i - U j)) *
    (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (V j - V i)))) *
  (ikMatrix n a U V).det

-- Izergin-Korepin theorem: for generic U, V (distinct, nonzero, U_i ≠ V_j, U_i ≠ a^2 V_j),
-- Z_transfer n a U V = ikRHS n a U V!
-- Proof outline (induction on n, Lagrange uniqueness of degree ≤ n-1 polynomials in U_0 at V_0..V_{n-1}):
-- 1. Base n = 0: both sides equal 1.
-- 2. Step n -> n + 1:
--    - Let P_L(X) = Z_transfer (n+1) (C a) (Fin.cons X U') (C ∘ V): deg ≤ n (Z_transfer_natDegree_U0).
--    - Let P_R(X) = cleared numerator of ikRHS with U_0 replaced by X, divided by ∏_{i>0} (X - U_i):
--      * Row 0 of cleared matrix has entry (0, j) = (1 - a^2) V_j * ∏_{k ≠ j} (X - V_k)(X - a^2 V_k) (deg ≤ 2n).
--      * At X = U_i (i > 0), row 0 is proportional to row i ⇒ (X - U_i) divides cleared det!
--      * Dividing by ∏_{i>0} (X - U_i) gives polynomial P_R(X) of deg ≤ 2n - n = n!
--    - At each of the n + 1 distinct points X = V_k (k : Fin (n+1)):
--      * Swap col 0 and col k using Z_transfer_perm_V and column swap in ikMatrix:
--        P_L(V_k) = (1-a^2) V_k (∏_{j≠k} (V_k - a^2 V_j)) (∏_{i>0} (U_i - a^2 V_k)) Z_transfer n a U' (V \ V_k)
--                 = P_R(V_k) (by IH on n!).
--    - Two polynomials of degree ≤ n agreeing at n + 1 distinct points are identically equal!
--    - Evaluate at X = U 0!

-- =========================================================================
-- Section 6: Exact 1-Row Telescoping Gauge Linking Z_transfer to ascents n
-- =========================================================================

-- Define edge matching mo-256498.R2.H4 on Fin n → Bool
def edgeBool {n : ℕ} (s t : Fin n → Bool) : Prop :=
  (Finset.univ.filter (fun j : Fin n => t j = true)).card =
    (Finset.univ.filter (fun j : Fin n => s j = true)).card + 1 ∧
  ∀ k : Fin n,
    (Finset.univ.filter (fun j : Fin n => j ≤ k ∧ t j = true)).card =
      (Finset.univ.filter (fun j : Fin n => j ≤ k ∧ s j = true)).card ∨
    (Finset.univ.filter (fun j : Fin n => j ≤ k ∧ t j = true)).card =
      (Finset.univ.filter (fun j : Fin n => j ≤ k ∧ s j = true)).card + 1

def gaugeExp {n : ℕ} (s : Fin n → Bool) : ℕ :=
  (∑ j ∈ Finset.univ.filter (fun j : Fin n => s j = true), j.1) +
  ((Finset.univ.filter (fun j : Fin n => s j = true)).card).choose 2

-- Local single-vertex telescoping identity at a = ω, U = ω, V = 1 (ω^2 + ω + 1 = 0):
-- For every valid ice vertex (hL, hR, vT, vB):
--   wt ω ω 1 hL hR vT vB =
--     (if hL = true ∧ hR = false then -ω else if hL = false ∧ hR = true then -ω^2 else 1) *
--     (if hR ≠ vT then -1 else 1) * (ω - ω^2)
lemma wt_omega_telescoping {K : Type*} [CommRing K] {ω : K} (hω : ω ^ 2 + ω + 1 = 0)
    (hL hR vT vB : Bool) :
    wt ω ω 1 hL hR vT vB =
    if ((if hL then (1 : ℤ) else 0) + (if vT then 1 else 0) =
        (if hR then 1 else 0) + (if vB then 1 else 0)) then
      (if hL = true ∧ hR = false then -ω else if hL = false ∧ hR = true then -ω ^ 2 else 1) *
      (if hR ≠ vT then (-1 : K) else 1) * (ω - ω ^ 2)
    else 0 := by
  have h1 : 1 - ω ^ 2 = -ω * (ω - ω ^ 2) := by linear_combination -(ω - 1) * hω
  have h2 : (1 - ω ^ 2) * ω = (-ω ^ 2) * (ω - ω ^ 2) := by linear_combination (-ω * (ω - 1)) * hω
  have h3 : ω * (ω - 1) = -(ω - ω ^ 2) := by ring
  cases hL <;> cases hR <;> cases vT <;> cases vB <;>
    simp only [wt, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      and_self, and_false, false_and, ne_eq, not_true_eq_false, not_false_eq_true,
      one_mul, mul_one, neg_one_mul, mul_neg_one, neg_neg, h1, h3] <;>
    (simp; try first | rfl | ring)

-- Gauge exponent vanishes at empty and is even at univ
lemma gaugeExp_false (n : ℕ) : gaugeExp (fun _ : Fin n => false) = 0 := by
  simp [gaugeExp]

lemma gaugeExp_true_even (n : ℕ) : Even (gaugeExp (fun _ : Fin n => true)) := by
  unfold gaugeExp
  have hf : Finset.univ.filter (fun j : Fin n => true = true) = Finset.univ := by ext j; simp
  rw [hf, Finset.card_univ, Fintype.card_fin]
  have h1 : ∑ j : Fin n, j.1 = n.choose 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => k), Nat.choose_two_right]
    have := Finset.sum_range_id_mul_two n
    omega
  rw [h1]
  exact ⟨n.choose 2, by omega⟩

end R2H4Part1

-- =========================================================================
-- Part 2 for mo-256498.R2.H4 (Kuperberg 1996 ASM Determinant Evaluation):
-- 1. Cauchy determinant over any Field
-- 2. Kuperberg S_poly determinant via unit-upper-triangular annihilator
-- 3. Specialization at a = omega, U_i = omega * s^{n+i}, V_j = s^{n-1-j}
-- =========================================================================

namespace R2H4Part2

open Finset Matrix Polynomial

-- =========================================================================
-- Section 1: Cauchy Determinant over any Field
-- =========================================================================

theorem det_cauchy {K : Type*} [Field K] :
    ∀ (n : ℕ) (a b : Fin n → K),
      (∀ i j, a i - b j ≠ 0) →
      (Matrix.of fun i j : Fin n => (a i - b j)⁻¹).det =
      ((∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          (a j - a i) * (b i - b j))) /
      (∏ i : Fin n, ∏ j : Fin n, (a i - b j)) := by
  intro n
  induction n with
  | zero =>
    intro a b _
    simp
  | succ m ih =>
    intro a b hne
    -- Step 1: Subtract column 0 from every column j > 0
    let M : Matrix (Fin (m + 1)) (Fin (m + 1)) K := Matrix.of fun i j => (a i - b j)⁻¹
    let Ucol : Matrix (Fin (m + 1)) (Fin (m + 1)) K := Matrix.of fun i j =>
      if i = j then 1 else if i = 0 then -1 else 0
    have hUcol_tri : Ucol.BlockTriangular id := by
      intro i j hij
      have hne_ij : i ≠ j := ne_of_gt hij
      have hi0 : i ≠ 0 := fun h => by subst h; exact not_lt_zero hij
      simp [Ucol, hne_ij, hi0]
    have hUcol_det : Ucol.det = 1 := by
      rw [Matrix.det_of_isUpperTriangular hUcol_tri]
      simp [Ucol]
    -- Step 2: Subtract row 0 from every row i > 0 (after column op)
    let Lrow : Matrix (Fin (m + 1)) (Fin (m + 1)) K := Matrix.of fun i j =>
      if i = j then 1 else if j = 0 then -1 else 0
    have hLrow_tri : Lrow.BlockTriangular OrderDual.toDual := by
      intro i j hij
      have hne_ij : i ≠ j := ne_of_lt hij
      have hj0 : j ≠ 0 := fun h => by subst h; exact Fin.not_lt_zero i hij
      simp [Lrow, hne_ij, hj0]
    have hLrow_det : Lrow.det = 1 := by
      rw [Matrix.det_of_isLowerTriangular Lrow hLrow_tri]
      simp [Lrow]
    -- Compute M1 = M * Ucol
    have hM1 : ∀ i j : Fin (m + 1), (M * Ucol) i j =
        if j = 0 then (a i - b 0)⁻¹
        else (b j - b 0) / ((a i - b j) * (a i - b 0)) := by
      intro i j
      by_cases hj0 : j = 0
      · subst hj0
        simp only [Matrix.mul_apply, ite_true]
        rw [Finset.sum_eq_single (0 : Fin (m + 1))]
        · simp [M, Ucol]
        · intro k _ hk; simp [Ucol, hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hj0, ite_false, Matrix.mul_apply]
        have hsum : (∑ k : Fin (m + 1), M i k * Ucol k j) =
            M i 0 * Ucol 0 j + M i j * Ucol j j := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1)))]
          congr 1
          rw [Finset.sum_eq_single j]
          · intro k hk hkj
            have hk0 : k ≠ 0 := Finset.ne_of_mem_erase hk
            simp [Ucol, hk0, hkj]
          · intro hj_mem; exact absurd (Finset.mem_erase.2 ⟨hj0, Finset.mem_univ j⟩) hj_mem
        rw [hsum]
        simp only [M, Ucol, Matrix.of_apply, ite_true, Ne.symm hj0, ite_false, mul_one, mul_neg]
        have h1 := hne i j
        have h2 := hne i 0
        field_simp [h1, h2]
        ring
    -- Compute M2 = Lrow * (M * Ucol): wait, better scale row i by (a i - b 0) / (a 0 - b 0) first?
    -- Actually, subtract ((a 0 - b 0) / (a i - b 0)) * row 0 from row i so col 0 becomes 0 for i > 0!
    let L2 : Matrix (Fin (m + 1)) (Fin (m + 1)) K := Matrix.of fun i j =>
      if i = j then 1 else if j = 0 then -(a 0 - b 0) / (a i - b 0) else 0
    have hL2_tri : L2.BlockTriangular OrderDual.toDual := by
      intro i j hij
      have hne_ij : i ≠ j := ne_of_lt hij
      have hj0 : j ≠ 0 := fun h => by subst h; exact Fin.not_lt_zero i hij
      simp [L2, hne_ij, hj0]
    have hL2_det : L2.det = 1 := by
      rw [Matrix.det_of_isLowerTriangular L2 hL2_tri]
      simp [L2]
    have hM2 : ∀ i j : Fin (m + 1), (L2 * (M * Ucol)) i j =
        if i = 0 then (M * Ucol) 0 j
        else if j = 0 then 0
        else ((a 0 - a i) * (b j - b 0)) / ((a i - b 0) * (a 0 - b j)) * (a i - b j)⁻¹ := by
      intro i j
      by_cases hi0 : i = 0
      · subst hi0
        simp only [Matrix.mul_apply, ite_true]
        rw [Finset.sum_eq_single (0 : Fin (m + 1))]
        · simp [L2]
        · intro k _ hk; simp [L2, hk, hk.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hi0, ite_false, Matrix.mul_apply]
        have hsum : (∑ k : Fin (m + 1), L2 i k * (M * Ucol) k j) =
            L2 i 0 * (M * Ucol) 0 j + L2 i i * (M * Ucol) i j := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1)))]
          congr 1
          rw [Finset.sum_eq_single i]
          · intro k hk hki
            have hk0 : k ≠ 0 := Finset.ne_of_mem_erase hk
            simp [L2, hk0, hki.symm]
          · intro hi_mem; exact absurd (Finset.mem_erase.2 ⟨hi0, Finset.mem_univ i⟩) hi_mem
        change (∑ k : Fin (m + 1), L2 i k * (M * Ucol) k j) = _
        rw [hsum]
        simp only [L2, Matrix.of_apply, ite_true, hi0, ite_false, one_mul]
        by_cases hj0 : j = 0
        · subst hj0
          simp only [ite_true, hM1]
          have h1 := hne 0 0
          have h2 := hne i 0
          field_simp [h1, h2]
          ring
        · simp only [hj0, ite_false, hM1]
          have h1 := hne 0 0
          have h2 := hne i 0
          have h3 := hne 0 j
          have h4 := hne i j
          field_simp [h1, h2, h3, h4]
          ring
    -- Expand det (L2 * (M * Ucol)) along column 0 (only row 0 is nonzero!)
    have hdet_eq : M.det = (L2 * (M * Ucol)).det := by
      rw [Matrix.det_mul, Matrix.det_mul, hL2_det, hUcol_det, one_mul, mul_one]
    rw [hdet_eq, Matrix.det_succ_column_zero]
    rw [Finset.sum_eq_single (0 : Fin (m + 1))]
    · simp only [Fin.val_zero, pow_zero, one_mul, hM2, ite_true, hM1]
      -- Submatrix is diagonal_row * C_m * diagonal_col
      let dRow : Fin m → K := fun i => (a i.succ - a 0) / (a i.succ - b 0)
      let dCol : Fin m → K := fun j => (b 0 - b j.succ) / (a 0 - b j.succ)
      let Cm : Matrix (Fin m) (Fin m) K := Matrix.of fun i j => (a i.succ - b j.succ)⁻¹
      have hsub : (L2 * (M * Ucol)).submatrix Fin.succ Fin.succ =
          Matrix.diagonal dRow * Cm * Matrix.diagonal dCol := by
        ext i j
        simp only [Matrix.submatrix_apply, hM2, Fin.succ_ne_zero, ite_false,
          Matrix.diagonal_mul, Matrix.mul_diagonal, dRow, dCol, Cm, Matrix.of_apply]
        have h1 := hne i.succ j.succ
        have h2 := hne i.succ 0
        have h3 := hne 0 j.succ
        field_simp [h1, h2, h3]; ring
      rw [show Fin.succAbove (0 : Fin (m + 1)) = Fin.succ from Fin.succAbove_zero,
          hsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
      rw [ih (fun i => a i.succ) (fun j => b j.succ) (fun i j => hne i.succ j.succ)]
      -- Combine products over Fin (m + 1)
      have hnum :
          (∏ i : Fin (m + 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => i < j),
            (a j - a i) * (b i - b j)) =
          (∏ i : Fin m, (a i.succ - a 0) * (b 0 - b i.succ)) *
          (∏ i : Fin m, ∏ j ∈ Finset.univ.filter (fun j : Fin m => i < j),
            (a j.succ - a i.succ) * (b i.succ - b j.succ)) := by
        rw [Fin.prod_univ_succ]
        congr 1
        · have hf : Finset.univ.filter (fun j : Fin (m + 1) => (0 : Fin (m + 1)) < j) =
              Finset.univ.map ⟨Fin.succ, Fin.succ_injective _⟩ := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
              Function.Embedding.coeFn_mk]
            constructor
            · intro hj
              obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 (ne_of_gt hj)
              exact ⟨k, rfl⟩
            · rintro ⟨k, rfl⟩; exact Fin.succ_pos k
          rw [hf, Finset.prod_map]
          rfl
        · refine Finset.prod_congr rfl fun i _ => ?_
          have hf : Finset.univ.filter (fun j : Fin (m + 1) => i.succ < j) =
              (Finset.univ.filter (fun j : Fin m => i < j)).map ⟨Fin.succ, Fin.succ_injective _⟩ := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
              Function.Embedding.coeFn_mk]
            constructor
            · intro hj
              have hne0 : j ≠ 0 := by
                intro h; subst h; exact not_lt_zero hj
              obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hne0
              exact ⟨k, Fin.succ_lt_succ_iff.1 hj, rfl⟩
            · rintro ⟨k, hk, rfl⟩; exact Fin.succ_lt_succ_iff.2 hk
          rw [hf, Finset.prod_map]
          rfl
      have hden :
          (∏ i : Fin (m + 1), ∏ j : Fin (m + 1), (a i - b j)) =
          (a 0 - b 0) * (∏ j : Fin m, (a 0 - b j.succ)) *
          (∏ i : Fin m, (a i.succ - b 0)) *
          (∏ i : Fin m, ∏ j : Fin m, (a i.succ - b j.succ)) := by
        rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
        have hsplit : (∏ i : Fin m, ∏ j : Fin (m + 1), (a i.succ - b j)) =
            (∏ i : Fin m, (a i.succ - b 0)) * (∏ i : Fin m, ∏ j : Fin m, (a i.succ - b j.succ)) := by
          simp_rw [Fin.prod_univ_succ, Finset.prod_mul_distrib]
        rw [hsplit]; ring
      rw [hnum, hden]
      simp only [dRow, dCol, Finset.prod_div_distrib, Finset.prod_mul_distrib]
      have hne0 : a 0 - b 0 ≠ 0 := hne 0 0
      have hne1 : (∏ j : Fin m, (a 0 - b j.succ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun j _ => hne 0 j.succ
      have hne2 : (∏ i : Fin m, (a i.succ - b 0)) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun i _ => hne i.succ 0
      have hne3 : (∏ i : Fin m, ∏ j : Fin m, (a i.succ - b j.succ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ => hne i.succ j.succ
      field_simp [hne0, hne1, hne2, hne3]
    · intro i _ hi
      simp [hM2, hi]
    · intro h; exact absurd (Finset.mem_univ _) h

-- =========================================================================
-- Section 2: Kuperberg S_poly Determinant via Unit-Triangular Annihilator
-- =========================================================================

-- S_poly(n; t) as a matrix over K[X]: entry (i, j) is (X^(i+j+1) - 1) / (t^(i+j+1) - 1)
noncomputable def kuperbergS {K : Type*} [Field K] (n : ℕ) (t : K) : Matrix (Fin n) (Fin n) K[X] :=
  Matrix.of fun i j => C ((t ^ (i.1 + j.1 + 1) - 1)⁻¹) * (X ^ (i.1 + j.1 + 1) - 1)

-- Degree and leading coefficient of det(kuperbergS n t)
set_option maxHeartbeats 800000 in
lemma det_kuperbergS_natDegree_and_coeff {K : Type*} [Field K] (n : ℕ) (t : K) :
    (kuperbergS n t).det.natDegree ≤ n ^ 2 ∧
    (kuperbergS n t).det.coeff (n ^ 2) =
      (Matrix.of fun i j : Fin n => (t ^ (i.1 + j.1 + 1) - 1)⁻¹).det := by
  have hsum_idx : ∀ σ : Equiv.Perm (Fin n), ∑ i : Fin n, (i.1 + (σ i).1 + 1) = n ^ 2 := by
    intro σ
    have h1 : ∑ i : Fin n, (i.1 + (σ i).1 + 1) =
        (∑ i : Fin n, i.1) + (∑ i : Fin n, (σ i).1) + (∑ _i : Fin n, (1 : ℕ)) := by
      simp [Finset.sum_add_distrib]
    have h2 : ∑ i : Fin n, (σ i).1 = ∑ i : Fin n, i.1 :=
      Fintype.sum_equiv σ (fun i => (σ i).1) (fun i => i.1) (fun _ => rfl)
    have h3 : 2 * ∑ i : Fin n, i.1 = n * (n - 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => k)]
      have := Finset.sum_range_id_mul_two n
      linarith
    have h4 : ∑ _i : Fin n, (1 : ℕ) = n := by simp
    rw [h1, h2, h4]
    cases n with
    | zero => simp
    | succ m =>
      have : 2 * ∑ i : Fin (m + 1), i.1 = (m + 1) * m := by simpa using h3
      nlinarith
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      (∏ i : Fin n, kuperbergS n t i (σ i)).natDegree ≤ n ^ 2 ∧
      (∏ i : Fin n, kuperbergS n t i (σ i)).coeff (n ^ 2) =
        ∏ i : Fin n, (t ^ (i.1 + (σ i).1 + 1) - 1)⁻¹ := by
    intro σ
    -- Factor out constants and analyze ∏ (X^(d_i) - 1)
    let d : Fin n → ℕ := fun i => i.1 + (σ i).1 + 1
    let c : Fin n → K := fun i => (t ^ (d i) - 1)⁻¹
    have hprod_eq : (∏ i : Fin n, kuperbergS n t i (σ i)) =
        C (∏ i : Fin n, c i) * (∏ i : Fin n, (X ^ (d i) - 1 : K[X])) := by
      simp only [kuperbergS, Matrix.of_apply, Finset.prod_mul_distrib, map_prod, c, d]
    have hmonic : (∏ i : Fin n, (X ^ (d i) - 1 : K[X])).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun i _ =>
        Polynomial.monic_X_pow_sub_C 1 (Nat.succ_ne_zero _)
    have hdeg : (∏ i : Fin n, (X ^ (d i) - 1 : K[X])).natDegree = n ^ 2 := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ =>
        Polynomial.monic_X_pow_sub_C 1 (Nat.succ_ne_zero _)]
      have hdi : ∀ i : Fin n, (X ^ (d i) - 1 : K[X]).natDegree = d i := fun i =>
        Polynomial.natDegree_X_pow_sub_C
      simp_rw [hdi]
      exact hsum_idx σ
    rw [hprod_eq]
    constructor
    · exact (Polynomial.natDegree_C_mul_le _ _).trans hdeg.le
    · rw [Polynomial.coeff_C_mul, ← hdeg, hmonic.coeff_natDegree, mul_one]
  rw [Matrix.det_apply', Matrix.det_apply']
  constructor
  · refine (Polynomial.natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun σ _ => ?_
    dsimp only [Function.comp_apply]
    rw [← Polynomial.C_eq_intCast]
    have hprod_symm : (∏ i : Fin n, kuperbergS n t (σ i) i) = ∏ i : Fin n, kuperbergS n t i (σ.symm i) :=
      Fintype.prod_equiv σ _ _ (fun i => by simp)
    rw [hprod_symm]
    exact (Polynomial.natDegree_C_mul_le _ _).trans (hterm σ.symm).1
  · rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul]
    have hprod_symm : (∏ i : Fin n, kuperbergS n t (σ i) i) = ∏ i : Fin n, kuperbergS n t i (σ.symm i) :=
      Fintype.prod_equiv σ _ _ (fun i => by simp)
    have hprod_mat : (∏ i : Fin n, Matrix.of (fun i j => (t ^ (i.1 + j.1 + 1) - 1)⁻¹) (σ i) i) =
        ∏ i : Fin n, (t ^ (i.1 + (σ.symm i).1 + 1) - 1)⁻¹ :=
      Fintype.prod_equiv σ _ _ (fun i => by simp)
    rw [hprod_symm, (hterm σ.symm).2, hprod_mat]

-- Key rank-divisibility lemma via explicit unit-upper-triangular annihilator matrix U:
-- If M(r) = ∑_{ℓ ∈ S} (row_vec ℓ) ⊗ (col_vec ℓ) where col_vec ℓ j = (z ℓ)^j and |S| = k ≤ n,
-- then (X - C r)^(n - k) divides det(M)!
lemma pow_X_sub_C_dvd_det_of_geom_rank {K : Type*} [Field K] {n k : ℕ} (_hkn : k ≤ n)
    (M : Matrix (Fin n) (Fin n) K[X]) (r : K) (z : Fin k → K) (a : Fin k → Fin n → K)
    (hspec : ∀ i j : Fin n, (M i j).eval r = ∑ ℓ : Fin k, a ℓ i * (z ℓ) ^ j.1) :
    (X - C r) ^ (n - k) ∣ M.det := by
  -- Monic polynomial Q(Z) = ∏_{ℓ : Fin k} (Z - C (z ℓ)) of degree k
  let Q : K[X] := ∏ ℓ : Fin k, (X - C (z ℓ))
  have hQ_monic : Q.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun ℓ _ => Polynomial.monic_X_sub_C (z ℓ)
  have hQ_deg : Q.natDegree = k := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun ℓ _ => Polynomial.monic_X_sub_C (z ℓ)]
    simp
  have hQ_eval : ∀ ℓ : Fin k, Q.eval (z ℓ) = 0 := by
    intro ℓ
    simp only [Q, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ ℓ) (by simp)
  -- Unit upper-triangular matrix U over K[X] (with constant entries from Q.coeff)
  let U : Matrix (Fin n) (Fin n) K[X] := Matrix.of fun i j =>
    if j.1 < k then (if i = j then 1 else 0)
    else if j.1 - k ≤ i.1 ∧ i.1 ≤ j.1 then C (Q.coeff (i.1 - (j.1 - k))) else 0
  have hU_tri : U.BlockTriangular id := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    have hgt : ¬ i.1 ≤ j.1 := by exact not_le.2 hij
    by_cases hjk : j.1 < k
    · simp [U, hjk, hne]
    · simp only [U, Matrix.of_apply, hjk, hgt, and_false, ↓reduceIte]
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    refine Finset.prod_eq_one fun i _ => ?_
    by_cases hik : i.1 < k
    · simp [U, hik]
    · have h1 : i.1 - k ≤ i.1 := Nat.sub_le _ _
      have h2 : i.1 - (i.1 - k) = k := by omega
      have h_eq : U i i = C (Q.coeff k) := by
        have hle : i.1 - k ≤ i.1 ∧ i.1 ≤ i.1 := ⟨h1, le_refl _⟩
        dsimp only [U, Matrix.of_apply]
        rw [if_neg hik, if_pos hle, h2]
      rw [h_eq, ← hQ_deg, hQ_monic.coeff_natDegree, map_one]
  -- Every entry in column j (for k ≤ j.1) of (M * U) vanishes at X = r!
  have hcol_zero : ∀ (i j : Fin n), k ≤ j.1 → ((M * U) i j).eval r = 0 := by
    intro i j hkj
    have hnot : ¬ j.1 < k := by omega
    simp only [Matrix.mul_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul]
    have hUeval : ∀ m : Fin n, (U m j).eval r =
        if j.1 - k ≤ m.1 ∧ m.1 ≤ j.1 then Q.coeff (m.1 - (j.1 - k)) else 0 := by
      intro m
      simp only [U, Matrix.of_apply, hnot, ite_false]
      split_ifs <;> simp
    simp_rw [hspec, hUeval, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun ℓ _ => ?_
    -- Reindex m ∈ [j - k, j] to s = m - (j - k) ∈ range (k + 1)
    have hreidx : (∑ m : Fin n, a ℓ i * (z ℓ) ^ m.1 *
          (if j.1 - k ≤ m.1 ∧ m.1 ≤ j.1 then Q.coeff (m.1 - (j.1 - k)) else 0)) =
        a ℓ i * (z ℓ) ^ (j.1 - k) * (∑ s ∈ Finset.range (k + 1), Q.coeff s * (z ℓ) ^ s) := by
      rw [Finset.mul_sum]
      have hfilt : (∑ m : Fin n, a ℓ i * (z ℓ) ^ m.1 *
            (if j.1 - k ≤ m.1 ∧ m.1 ≤ j.1 then Q.coeff (m.1 - (j.1 - k)) else 0)) =
          ∑ m ∈ Finset.univ.filter (fun m : Fin n => j.1 - k ≤ m.1 ∧ m.1 ≤ j.1),
            a ℓ i * (z ℓ) ^ m.1 * Q.coeff (m.1 - (j.1 - k)) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
      rw [hfilt]
      refine Finset.sum_bij (fun m _ => m.1 - (j.1 - k)) ?_ ?_ ?_ ?_
      · intro m hm
        have h := (Finset.mem_filter.1 hm).2
        exact Finset.mem_range.2 (by omega)
      · intro m1 hm1 m2 hm2 heq
        have h1 := (Finset.mem_filter.1 hm1).2
        have h2 := (Finset.mem_filter.1 hm2).2
        exact Fin.ext (by omega)
      · intro s hs
        have hs' : s < k + 1 := Finset.mem_range.1 hs
        have hjlt : j.1 < n := j.2
        have hlt_s : j.1 - k + s < n := by omega
        refine ⟨⟨j.1 - k + s, hlt_s⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩, by dsimp; omega⟩
      · intro m hm
        have h := (Finset.mem_filter.1 hm).2
        have hm_eq : m.1 = (j.1 - k) + (m.1 - (j.1 - k)) := by omega
        conv_lhs => rw [hm_eq, pow_add]
        simp only [Nat.add_sub_cancel_left]
        ring
    rw [hreidx]
    have hsum_eval : ∑ s ∈ Finset.range (k + 1), Q.coeff s * (z ℓ) ^ s = Q.eval (z ℓ) := by
      rw [Polynomial.eval_eq_sum_range' (lt_of_eq_of_lt hQ_deg (Nat.lt_succ_self k))]
    rw [hsum_eval, hQ_eval ℓ, mul_zero]
  -- Factor (X - C r) out of every column j with k ≤ j.1
  have hdvd_entry : ∀ (i j : Fin n), k ≤ j.1 → (X - C r) ∣ (M * U) i j := fun i j hkj =>
    Polynomial.dvd_iff_isRoot.2 (hcol_zero i j hkj)
  let N : Matrix (Fin n) (Fin n) K[X] := Matrix.of fun i j =>
    if h : k ≤ j.1 then Classical.choose (hdvd_entry i j h) else (M * U) i j
  let D : Fin n → K[X] := fun j => if k ≤ j.1 then X - C r else 1
  have hMU_eq : M * U = N * Matrix.diagonal D := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.mul_diagonal, N, D, Matrix.of_apply]
    by_cases h : k ≤ j.1
    · rw [dif_pos h, if_pos h]
      have hspec_ij := Classical.choose_spec (hdvd_entry i j h)
      exact hspec_ij.trans (mul_comm _ _)
    · simp [h]
  have hprod_D : ∏ j : Fin n, D j = (X - C r) ^ (n - k) := by
    have hcard : (Finset.univ.filter (fun j : Fin n => k ≤ j.1)).card = n - k := by
      have heq : (Finset.univ.filter (fun j : Fin n => k ≤ j.1)).card =
          (Finset.Ico k n).card := by
        refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
        · intro j hj; exact Finset.mem_Ico.2 ⟨(Finset.mem_filter.1 hj).2, j.2⟩
        · intro j1 _ j2 _ h; exact Fin.ext h
        · intro b hb
          obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hb
          exact ⟨⟨b, h2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩, rfl⟩
      rw [heq, Nat.card_Ico]
    simp only [D]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, hcard]
  refine ⟨N.det, ?_⟩
  calc M.det = (M * U).det := by rw [Matrix.det_mul, hU_det, mul_one]
    _ = (N * Matrix.diagonal D).det := by rw [hMU_eq]
    _ = N.det * (Matrix.diagonal D).det := Matrix.det_mul _ _
    _ = N.det * (X - C r) ^ (n - k) := by rw [Matrix.det_diagonal, hprod_D]
    _ = (X - C r) ^ (n - k) * N.det := mul_comm _ _

-- Full evaluation of det(kuperbergS n t) for any t : ℚ with 2 ≤ t (in any CharZero field K)
theorem det_kuperbergS_eq {K : Type*} [Field K] [CharZero K] (n : ℕ) {t : ℚ} (ht : 2 ≤ t) :
    let tK : K := (t : K)
    (kuperbergS n tK).det =
      C ((Matrix.of fun i j : Fin n => (tK ^ (i.1 + j.1 + 1) - 1)⁻¹).det) *
      ((∏ k ∈ Finset.range n, (X - C (tK ^ k)) ^ (n - k)) *
       (∏ k ∈ Finset.Ico 1 n, (X - C ((tK ^ k)⁻¹)) ^ (n - k))) := by
  intro tK
  have ht_pos : (0 : ℚ) < t := by linarith
  have ht_ne : tK ≠ 0 := by dsimp only [tK]; exact_mod_cast ht_pos.ne'
  have ht_pow_ne1 : ∀ m : ℕ, 1 ≤ m → tK ^ m - 1 ≠ 0 := by
    intro m hm
    have hq : (1 : ℚ) < t ^ m := one_lt_pow₀ (by linarith) (by omega)
    have hne : t ^ m - 1 ≠ 0 := sub_ne_zero.2 hq.ne'
    dsimp only [tK]; exact_mod_cast hne
  -- Divisibility at r = tK^k (0 ≤ k < n)
  have hdvd_pos : ∀ k ∈ Finset.range n, (X - C (tK ^ k)) ^ (n - k) ∣ (kuperbergS n tK).det := by
    intro k hk
    have hkn : k ≤ n := (Finset.mem_range.1 hk).le
    refine pow_X_sub_C_dvd_det_of_geom_rank hkn (kuperbergS n tK) (tK ^ k)
      (fun ℓ : Fin k => tK ^ ℓ.1) (fun ℓ i => tK ^ (ℓ.1 * (i.1 + 1))) ?_
    intro i j
    simp only [kuperbergS, Matrix.of_apply, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    have hmul : ((tK ^ k) ^ (i.1 + j.1 + 1) - 1) =
        (tK ^ (i.1 + j.1 + 1) - 1) * ∑ ℓ : Fin k, (tK ^ (i.1 + j.1 + 1)) ^ ℓ.1 := by
      rw [← pow_mul, mul_comm k, pow_mul, mul_comm, Fin.sum_univ_eq_sum_range]
      exact (geom_sum_mul (tK ^ (i.1 + j.1 + 1)) k).symm
    rw [hmul, ← mul_assoc, inv_mul_cancel₀ (ht_pow_ne1 _ (by omega)), one_mul]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1; ring
  -- Divisibility at r = (tK^k)⁻¹ (1 ≤ k < n)
  have hdvd_neg : ∀ k ∈ Finset.Ico 1 n, (X - C ((tK ^ k)⁻¹)) ^ (n - k) ∣ (kuperbergS n tK).det := by
    intro k hk
    have hkn : k ≤ n := (Finset.mem_Ico.1 hk).2.le
    refine pow_X_sub_C_dvd_det_of_geom_rank hkn (kuperbergS n tK) ((tK ^ k)⁻¹)
      (fun ℓ : Fin k => (tK ^ (ℓ.1 + 1))⁻¹) (fun ℓ i => -((tK ^ (ℓ.1 + 1))⁻¹) ^ (i.1 + 1)) ?_
    intro i j
    simp only [kuperbergS, Matrix.of_apply, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    set u : K := tK ^ (i.1 + j.1 + 1)
    have hu_ne : u ≠ 0 := pow_ne_zero _ ht_ne
    have hgeom : (u⁻¹) ^ k - 1 = (u - 1) * ∑ ℓ : Fin k, -((u⁻¹) ^ (ℓ.1 + 1)) := by
      have h1 : (∑ ℓ : Fin k, (u⁻¹) ^ ℓ.1) * (u⁻¹ - 1) = (u⁻¹) ^ k - 1 := by
        rw [Fin.sum_univ_eq_sum_range]; exact geom_sum_mul u⁻¹ k
      rw [← h1]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [pow_succ]
      field_simp [hu_ne]
      ring
    have hpow_eq : ((tK ^ k)⁻¹) ^ (i.1 + j.1 + 1) = (u⁻¹) ^ k := by
      simp only [u, inv_pow, ← pow_mul, mul_comm]
    rw [hpow_eq, hgeom, ← mul_assoc, inv_mul_cancel₀ (ht_pow_ne1 _ (by omega)), one_mul]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    simp only [u, neg_mul]
    congr 1
    rw [← pow_add, inv_pow, inv_pow, ← pow_mul, ← pow_mul]
    congr 2; ring
  -- Collect all 2n - 1 distinct roots indexed by Finset.Ico (1 - (n : ℤ)) n (or disjoint union)
  let Ppos : K[X] := ∏ k ∈ Finset.range n, (X - C (tK ^ k)) ^ (n - k)
  let Pneg : K[X] := ∏ k ∈ Finset.Ico 1 n, (X - C ((tK ^ k)⁻¹)) ^ (n - k)
  have hcop_lin : ∀ {a b : K}, a ≠ b → ∀ p q : ℕ, IsCoprime ((X - C a) ^ p) ((X - C b) ^ q) :=
    fun hab p q => (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.2 (sub_ne_zero.2 hab))).pow
  have hpos_dvd : Ppos ∣ (kuperbergS n tK).det := by
    refine Finset.prod_dvd_of_coprime ?_ hdvd_pos
    intro a ha b hb hab
    refine hcop_lin ?_ _ _
    have hne : t ^ a ≠ t ^ b := fun h => hab ((StrictMono.injective (pow_right_strictMono₀ (by linarith : (1 : ℚ) < t))) h)
    dsimp only [tK]; exact_mod_cast hne
  have hneg_dvd : Pneg ∣ (kuperbergS n tK).det := by
    refine Finset.prod_dvd_of_coprime ?_ hdvd_neg
    intro a ha b hb hab
    refine hcop_lin ?_ _ _
    have hne : (t ^ a)⁻¹ ≠ (t ^ b)⁻¹ := fun h =>
      hab ((StrictMono.injective (pow_right_strictMono₀ (by linarith : (1 : ℚ) < t))) (inv_injective h))
    dsimp only [tK]; exact_mod_cast hne
  have hcop_pn : IsCoprime Ppos Pneg := by
    refine IsCoprime.prod_left fun a ha => IsCoprime.prod_right fun b hb => hcop_lin ?_ _ _
    have hb1 : 1 ≤ b := (Finset.mem_Ico.1 hb).1
    have hlt : (t ^ b)⁻¹ < t ^ a := by
      have h1 : (1 : ℚ) < t ^ b := one_lt_pow₀ (by linarith) (by omega)
      have h2 : (t ^ b)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
      have h3 : (1 : ℚ) ≤ t ^ a := one_le_pow₀ (by linarith)
      linarith
    dsimp only [tK]; exact_mod_cast hlt.ne'
  have hprod_dvd : Ppos * Pneg ∣ (kuperbergS n tK).det := hcop_pn.mul_dvd hpos_dvd hneg_dvd
  -- Degree of Ppos * Pneg equals n^2 and it is monic
  have hPpos_monic : Ppos.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun k _ => (Polynomial.monic_X_sub_C _).pow _
  have hPneg_monic : Pneg.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun k _ => (Polynomial.monic_X_sub_C _).pow _
  have hP_monic : (Ppos * Pneg).Monic := hPpos_monic.mul hPneg_monic
  have hP_deg : (Ppos * Pneg).natDegree = n ^ 2 := by
    rw [Polynomial.natDegree_mul hPpos_monic.ne_zero hPneg_monic.ne_zero,
      Polynomial.natDegree_prod_of_monic _ _ (fun k _ => (Polynomial.monic_X_sub_C _).pow _),
      Polynomial.natDegree_prod_of_monic _ _ (fun k _ => (Polynomial.monic_X_sub_C _).pow _)]
    simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    have h1 : (∑ k ∈ Finset.range n, (n - k)) + (∑ k ∈ Finset.Ico 1 n, (n - k)) = n ^ 2 := by
      cases n with
      | zero => simp
      | succ m =>
        have ha : ∑ k ∈ Finset.range (m + 1), (m + 1 - k) = (m + 1) + ∑ k ∈ Finset.Ico 1 (m + 1), (m + 1 - k) := by
          rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos m)]; simp
        have hb : 2 * ∑ k ∈ Finset.Ico 1 (m + 1), (m + 1 - k) = m * (m + 1) := by
          have hbij : ∑ k ∈ Finset.Ico 1 (m + 1), (m + 1 - k) = ∑ j ∈ Finset.range m, (j + 1) := by
            refine Finset.sum_bij (fun k _ => m - k) ?_ ?_ ?_ ?_
            · intro k hk; exact Finset.mem_range.2 (by have := Finset.mem_Ico.1 hk; omega)
            · intro k1 hk1 k2 hk2 h; have := Finset.mem_Ico.1 hk1; have := Finset.mem_Ico.1 hk2; omega
            · intro j hj; refine ⟨m - j, Finset.mem_Ico.2 ⟨by have := Finset.mem_range.1 hj; omega, by omega⟩, by have := Finset.mem_range.1 hj; omega⟩
            · intro k hk; have := Finset.mem_Ico.1 hk; omega
          rw [hbij]
          have hsum := Finset.sum_range_id_mul_two (m + 1)
          have hshift : ∑ j ∈ Finset.range m, (j + 1) = ∑ i ∈ Finset.range (m + 1), i := by
            rw [Finset.sum_range_succ']
            simp only [add_zero]
          rw [hshift]
          have hsum' : 2 * ∑ i ∈ Finset.range (m + 1), i = m * (m + 1) := by
            have := hsum; simp only [Nat.add_sub_cancel] at this; linarith
          exact hsum'
        nlinarith
    exact h1
  -- Conclude det(kuperbergS n tK) = C (leading coeff) * (Ppos * Pneg)
  obtain ⟨Q, hQ⟩ := hprod_dvd
  obtain ⟨hdeg_le, hcoeff⟩ := det_kuperbergS_natDegree_and_coeff n tK
  by_cases hQ0 : Q = 0
  · subst hQ0
    rw [mul_zero] at hQ
    rw [hQ, Polynomial.coeff_zero] at hcoeff
    rw [hQ, ← hcoeff, map_zero, zero_mul]
  · have hQdeg : Q.natDegree = 0 := by
      have hmul_deg : (Ppos * Pneg * Q).natDegree = (Ppos * Pneg).natDegree + Q.natDegree :=
        Polynomial.natDegree_mul hP_monic.ne_zero hQ0
      rw [← hQ, hP_deg] at hmul_deg
      omega
    have hQc : Q = C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hQdeg
    rw [hQc, mul_comm] at hQ
    rw [hQ, Polynomial.coeff_C_mul, ← hP_deg, hP_monic.coeff_natDegree, mul_one] at hcoeff
    rw [hQ, hcoeff]

end R2H4Part2
-- =========================================================================
-- Part 3 for mo-256498.R2.H4:
-- 1. Complete proof of Z_transfer_eq_IK (Izergin-Korepin via Lagrange uniqueness)
-- 2. Complete proof of rowStrip_omega_gauge and Z_transfer_omega_eq_ascents
-- 3. Exact s-polynomial specialization & eval-at-1 closing mo-256498.R2.H4
-- =========================================================================

namespace R2H4Part3

open Finset Matrix Polynomial

-- Note: This file builds directly on R2H4Part1 (wt, rowStrip, rowTransfer, rowProd,
-- Z_transfer, Z_transfer_perm_V, Z_transfer_eval_eq, Z_transfer_natDegree_U0,
-- ikMatrix, ikRHS, edgeBool, gaugeExp, wt_omega_telescoping, gaugeExp_false,
-- gaugeExp_true_even) and R2H4Part2 (det_cauchy, kuperbergS, det_kuperbergS_eq).

-- =========================================================================
-- Section 1: Concrete ω ∈ ℂ with ω^2 + ω + 1 = 0
-- =========================================================================

noncomputable def omegaC : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩

lemma omegaC_sq_add_add_one : omegaC ^ 2 + omegaC + 1 = 0 := by
  apply Complex.ext
  · simp [omegaC, sq, Complex.mul_re]
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  · simp [omegaC, sq, Complex.mul_im]
    ring

lemma omegaC_cube : omegaC ^ 3 = 1 := by
  linear_combination (omegaC - 1) * omegaC_sq_add_add_one

lemma omegaC_ne_zero : omegaC ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  norm_num [omegaC] at this

lemma omegaC_sub_sq_sq : (omegaC - omegaC ^ 2) ^ 2 = -3 := by
  linear_combination (omegaC ^ 2 - 3 * omegaC + 3) * omegaC_sq_add_add_one

lemma omegaC_sub_sq_ne_zero : omegaC - omegaC ^ 2 ≠ 0 := by
  intro h
  have hsq : (omegaC - omegaC ^ 2) ^ 2 = 0 := by rw [h]; ring
  rw [omegaC_sub_sq_sq] at hsq
  norm_num at hsq

-- Ray separation for positive reals r > 0: r, r * ω, r * ω^2 have im = 0, > 0, < 0!
lemma omegaC_im_pos : 0 < omegaC.im := by
  simp only [omegaC]
  exact div_pos (Real.sqrt_pos.2 (by norm_num)) (by norm_num)

lemma omegaC_sq_im_neg : (omegaC ^ 2).im < 0 := by
  have h : (omegaC ^ 2).im = -omegaC.im := by
    have h0 := congrArg Complex.im omegaC_sq_add_add_one
    simp at h0
    linarith
  linarith [omegaC_im_pos]

lemma ray_sep_omega_real {r1 r2 : ℝ} (h1 : 0 < r1) (_h2 : 0 < r2) :
    (r1 : ℂ) * omegaC ≠ (r2 : ℂ) := by
  intro h
  have him := congrArg Complex.im h
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him
  nlinarith [omegaC_im_pos]

lemma ray_sep_omega_sq {r1 r2 : ℝ} (h1 : 0 < r1) (h2 : 0 < r2) :
    (r1 : ℂ) * omegaC ≠ (r2 : ℂ) * omegaC ^ 2 := by
  intro h
  have him := congrArg Complex.im h
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him
  nlinarith [omegaC_im_pos, omegaC_sq_im_neg]

lemma ray_sep_real_sq {r1 r2 : ℝ} (_h1 : 0 < r1) (h2 : 0 < r2) :
    (r1 : ℂ) ≠ (r2 : ℂ) * omegaC ^ 2 := by
  intro h
  have him := congrArg Complex.im h
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him
  nlinarith [omegaC_sq_im_neg]

-- =========================================================================
-- Section 2: Exact 1-Row Telescoping Gauge (rowStrip at (ω, ω, 1) ↔ edgeBool)
-- =========================================================================

-- Summation by parts helper: for h : Fin (n + 1) → Bool with h 0 = true, h (last n) = false,
-- and ice conservation (h_j - h_{j+1} = t_j - s_j):
--   ∑ j : Fin n, (if h j.succ ≠ s j then 1 else 0) ≡ gaugeExp t - gaugeExp s (mod 2)
-- Even cleaner: prove the direct congruence on ℤ:
--   ∑ j : Fin n, ((if h j.succ then 1 else 0) + (if s j then 1 else 0))
--   = ∑ j : Fin n, j.1 * ((if t j then 1 else 0) - (if s j then 1 else 0)) + ∑ j : Fin n, (if s j then 1 else 0)
lemma sum_by_parts_ice {n : ℕ} (h : Fin (n + 1) → Bool) (s t : Fin n → Bool)
    (_hL : h 0 = true) (hR : h (Fin.last n) = false)
    (hice : ∀ j : Fin n,
      (if h j.castSucc then (1 : ℤ) else 0) + (if s j then 1 else 0) =
      (if h j.succ then 1 else 0) + (if t j then 1 else 0)) :
    (∑ j : Fin n, ((if h j.succ then (1 : ℤ) else 0) + (if s j then 1 else 0))) =
    (∑ j : Fin n, (j.1 : ℤ) * ((if t j then (1 : ℤ) else 0) - (if s j then 1 else 0))) +
    (∑ j : Fin n, (if s j then (1 : ℤ) else 0)) := by
  rw [Finset.sum_add_distrib]
  congr 1
  -- Show ∑ j : Fin n, h (j.succ) = ∑ j : Fin n, j * (h j.castSucc - h j.succ)
  have hdiff : ∀ j : Fin n,
      ((if t j then (1 : ℤ) else 0) - (if s j then 1 else 0)) =
      (if h j.castSucc then (1 : ℤ) else 0) - (if h j.succ then 1 else 0) := fun j => by
    linarith [hice j]
  simp_rw [hdiff]
  -- Telescoping sum: ∑ j : Fin n, ((j+1) * h (j+1) - j * h j) = n * h n - 0 * h 0 = 0
  have htel : (∑ j : Fin n, (((j.1 : ℤ) + 1) * (if h j.succ then (1 : ℤ) else 0) -
      (j.1 : ℤ) * (if h j.castSucc then (1 : ℤ) else 0))) = 0 := by
    have ht : ∀ (m : ℕ) (g : Fin (m + 1) → ℤ),
        (∑ j : Fin m, (g j.succ - g j.castSucc)) = g (Fin.last m) - g 0 := by
      intro m; induction m with
      | zero => intro g; simp
      | succ k ih =>
        intro g
        rw [Fin.sum_univ_castSucc]
        have hstep : ∑ i : Fin k, (g i.castSucc.succ - g i.castSucc.castSucc) = g (Fin.last k).castSucc - g 0 :=
          ih (fun i => g i.castSucc)
        rw [hstep]
        change (g (Fin.last k).castSucc - g 0) + (g (Fin.last (k + 1)) - g (Fin.last k).castSucc) = g (Fin.last (k + 1)) - g 0
        ring
    have h1 := ht n (fun k : Fin (n + 1) => (k.1 : ℤ) * (if h k then (1 : ℤ) else 0))
    simp only [Fin.val_last, Fin.val_zero, Nat.cast_zero, zero_mul, hR, Bool.false_eq_true,
      ↓reduceIte, mul_zero, sub_zero, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one] at h1
    exact h1
  have hlin : (∑ j : Fin n, (((j.1 : ℤ) + 1) * (if h j.succ then (1 : ℤ) else 0) -
      (j.1 : ℤ) * (if h j.castSucc then (1 : ℤ) else 0))) =
      (∑ j : Fin n, (if h j.succ then (1 : ℤ) else 0)) -
      (∑ j : Fin n, (j.1 : ℤ) * ((if h j.castSucc then (1 : ℤ) else 0) -
        (if h j.succ then (1 : ℤ) else 0))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  linarith

-- Note: for any s, t with |t| = |s| + 1,
--   (gaugeExp t : ℤ) - (gaugeExp s : ℤ)
--   = ∑ j : Fin n, j.1 * (t j - s j) + ∑ j : Fin n, s j!
lemma gaugeExp_sub_eq {n : ℕ} (s t : Fin n → Bool)
    (hcard : (Finset.univ.filter (fun j : Fin n => t j = true)).card =
      (Finset.univ.filter (fun j : Fin n => s j = true)).card + 1) :
    ((∑ j ∈ Finset.univ.filter (fun j : Fin n => t j = true), j.1) +
      ((Finset.univ.filter (fun j : Fin n => t j = true)).card).choose 2 : ℤ) -
    ((∑ j ∈ Finset.univ.filter (fun j : Fin n => s j = true), j.1) +
      ((Finset.univ.filter (fun j : Fin n => s j = true)).card).choose 2 : ℤ) =
    (∑ j : Fin n, (j.1 : ℤ) * ((if t j then (1 : ℤ) else 0) - (if s j then 1 else 0))) +
    (∑ j : Fin n, (if s j then (1 : ℤ) else 0)) := by
  have hchoose : ((Finset.univ.filter (fun j : Fin n => t j = true)).card).choose 2 =
      ((Finset.univ.filter (fun j : Fin n => s j = true)).card).choose 2 +
      (Finset.univ.filter (fun j : Fin n => s j = true)).card := by
    rw [hcard, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  have hs_sum : (∑ j : Fin n, (if s j then (1 : ℤ) else 0)) =
      ((Finset.univ.filter (fun j : Fin n => s j = true)).card : ℤ) := by
    rw [Finset.sum_boole]
  have hj_sum : ∀ u : Fin n → Bool,
      (∑ j : Fin n, (j.1 : ℤ) * (if u j then (1 : ℤ) else 0)) =
      ((∑ j ∈ Finset.univ.filter (fun j : Fin n => u j = true), j.1 : ℕ) : ℤ) := by
    intro u
    rw [Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => by cases u j <;> simp
  have hmul_sub : (∑ j : Fin n, (j.1 : ℤ) * ((if t j then (1 : ℤ) else 0) - (if s j then 1 else 0))) =
      (∑ j : Fin n, (j.1 : ℤ) * (if t j then (1 : ℤ) else 0)) -
      (∑ j : Fin n, (j.1 : ℤ) * (if s j then (1 : ℤ) else 0)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hmul_sub, hj_sum t, hj_sum s, hs_sum, hchoose]
  push_cast
  ring

-- =========================================================================
-- Section 3: q-Integer Polynomial [k]_s = ∑_{r < k} X^r and Eval at 1
-- =========================================================================

noncomputable def qIntPoly (k : ℕ) : ℂ[X] :=
  ∑ r ∈ Finset.range k, X ^ r

lemma qIntPoly_eval_one (k : ℕ) : (qIntPoly k).eval 1 = (k : ℂ) := by
  simp [qIntPoly]

lemma qIntPoly_eval_mul_sub (k : ℕ) (s : ℂ) :
    (qIntPoly k).eval s * (s - 1) = s ^ k - 1 := by
  simp only [qIntPoly, Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X]
  exact geom_sum_mul s k

lemma qIntPoly_eval_eq_div {k : ℕ} {s : ℂ} (hs : s ≠ 1) :
    (qIntPoly k).eval s = (s ^ k - 1) / (s - 1) := by
  rw [eq_div_iff (sub_ne_zero.2 hs)]
  exact qIntPoly_eval_mul_sub k s

end R2H4Part3
-- =========================================================================
-- Part 4 for mo-256498.R2.H4:
-- 1. Pure algebraic q-integer product identity (q_lhs == q_rhs) by induction
-- 2. Pure omega + sign identity (w_lhs * sgn == w_rhs)
-- 3. Izergin-Korepin polynomial uniqueness helper (Lagrange interpolation)
-- =========================================================================

namespace R2H4Part4

open Finset Matrix Polynomial

-- =========================================================================
-- Section 1: Pure q-Integer Product Identities (over any CommMonoid / CommRing)
-- =========================================================================

-- Numerator identity:
-- (∏_{k=1}^{n-1} (f (3*k-1) * f (3*k+1))^(n-k)) * (∏_{0 ≤ i < j < n} f (3*(j-i)))
--   = ∏_{i=0}^{n-1} ∏_{r=1}^{3*i+1} f r   (when f 1 = 1!)
lemma qint_num_identity {R : Type*} [CommRing R] (f : ℕ → R) (hf1 : f 1 = 1) :
    ∀ n : ℕ,
      (∏ k ∈ Finset.Ico 1 n, (f (3 * k - 1) * f (3 * k + 1)) ^ (n - k)) *
      (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), f (3 * (j.1 - i.1))) =
      ∏ i ∈ Finset.range n, ∏ r ∈ Finset.Icc 1 (3 * i + 1), f r := by
  intro n
  -- Rewrite double product over i < j as ∏_{k ∈ Ico 1 n} (f (3*k))^(n - k)
  have hdiag : ∀ m : ℕ,
      (∏ i : Fin m, ∏ j ∈ Finset.univ.filter (fun j : Fin m => i < j), f (3 * (j.1 - i.1))) =
      ∏ k ∈ Finset.Ico 1 m, (f (3 * k)) ^ (m - k) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.prod_univ_castSucc]
      -- For i = Fin.last m, filter (last m < j) is empty!
      have hlast : Finset.univ.filter (fun j : Fin (m + 1) => Fin.last m < j) = ∅ := by
        ext j; simp [not_lt.2 (Fin.le_last j)]
      rw [hlast, Finset.prod_empty, mul_one]
      -- For i.castSucc, split j = j'.castSucc (i < j') and j = last m (diff = m - i)
      have hsplit : ∀ i : Fin m,
          (∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => i.castSucc < j), f (3 * (j.1 - i.1))) =
          (∏ j ∈ Finset.univ.filter (fun j : Fin m => i < j), f (3 * (j.1 - i.1))) * f (3 * (m - i.1)) := by
        intro i
        have hmem : Fin.last m ∈ Finset.univ.filter (fun j : Fin (m + 1) => i.castSucc < j) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.castSucc_lt_last i⟩
        rw [← Finset.mul_prod_erase _ _ hmem, mul_comm]
        congr 1
        symm
        refine Finset.prod_bij (fun (j : Fin m) _ => j.castSucc) ?_ ?_ ?_ ?_
        · intro j hj
          have hij := (Finset.mem_filter.1 hj).2
          exact Finset.mem_erase.2 ⟨Fin.castSucc_ne_last j,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.castSucc_lt_castSucc_iff.2 hij⟩⟩
        · intro j1 _ j2 _ h; exact Fin.castSucc_inj.1 h
        · intro j hj
          have hne : j ≠ Fin.last m := (Finset.mem_erase.1 hj).1
          have hij : i.castSucc < j := (Finset.mem_filter.1 (Finset.mem_erase.1 hj).2).2
          obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 hne
          exact ⟨j', Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.castSucc_lt_castSucc_iff.1 hij⟩, rfl⟩
        · intro j _; rfl
      simp only [Fin.val_castSucc]
      simp_rw [hsplit, Finset.prod_mul_distrib]
      rw [ih]
      -- Now ∏ i : Fin m, f (3 * (m - i)) = ∏ k ∈ Ico 1 (m + 1), f (3 * k)
      have htail : (∏ i : Fin m, f (3 * (m - i.1))) = ∏ k ∈ Finset.Ico 1 (m + 1), f (3 * k) := by
        refine Finset.prod_bij (fun i _ => m - i.1) ?_ ?_ ?_ ?_
        · intro i _; exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
        · intro i1 _ i2 _ h; exact Fin.ext (by omega)
        · intro k hk
          have hk' := Finset.mem_Ico.1 hk
          exact ⟨⟨m - k, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
        · intro i _; rfl
      rw [htail]
      cases m with
      | zero => simp
      | succ r =>
        rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ r + 1), Finset.prod_Ico_succ_top (by omega : 1 ≤ r + 1)]
        have hstep : (∏ k ∈ Finset.Ico 1 (r + 1), f (3 * k) ^ (r + 1 - k)) *
            (∏ k ∈ Finset.Ico 1 (r + 1), f (3 * k)) =
            ∏ k ∈ Finset.Ico 1 (r + 1), f (3 * k) ^ (r + 2 - k) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun k hk => ?_
          have hk' := Finset.mem_Ico.1 hk
          rw [← pow_succ]
          congr 1; omega
        have hlast1 : f (3 * (r + 1)) ^ (r + 2 - (r + 1)) = f (3 * (r + 1)) := by
          have : r + 2 - (r + 1) = 1 := by omega
          rw [this, pow_one]
        rw [show r + 1 + 1 = r + 2 by omega, hlast1, ← mul_assoc, hstep]
        -- Wait: Finset.prod_Ico_succ_top on RHS already done!
  rw [hdiag n, ← Finset.prod_mul_distrib]
  -- Now prove ∏ k ∈ Ico 1 n, (f(3k-1) * f(3k) * f(3k+1))^(n - k) = ∏ i ∈ range n, ∏ r ∈ Icc 1 (3i+1), f r
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ← ih]
    -- Show ∏ r ∈ Icc 1 (3m+1), f r = ∏ k ∈ Ico 1 (m+1), f(3k-1) * f(3k) * f(3k+1)
    have hblock : ∀ p : ℕ, ∏ r ∈ Finset.Icc 1 (3 * p + 1), f r =
        ∏ k ∈ Finset.Ico 1 (p + 1), (f (3 * k - 1) * f (3 * k + 1) * f (3 * k)) := by
      intro p
      induction p with
      | zero => simp [hf1]
      | succ q ihq =>
        rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ q + 1), ← ihq]
        have h3 : Finset.Icc 1 (3 * (q + 1) + 1) =
            insert (3 * q + 4) (insert (3 * q + 3) (insert (3 * q + 2) (Finset.Icc 1 (3 * q + 1)))) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [h3, Finset.prod_insert (by simp), Finset.prod_insert (by simp),
          Finset.prod_insert (by simp)]
        have a1 : 3 * (q + 1) - 1 = 3 * q + 2 := by omega
        have a2 : 3 * (q + 1) = 3 * q + 3 := by omega
        have a3 : 3 * (q + 1) + 1 = 3 * q + 4 := by omega
        rw [a1, a2, show 3 * q + 3 + 1 = 3 * q + 4 by omega]; ring
    rw [hblock m]
    cases m with
    | zero => simp
    | succ r =>
      rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ r + 1), Finset.prod_Ico_succ_top (by omega : 1 ≤ r + 1)]
      have hpow1 : (f (3 * (r + 1) - 1) * f (3 * (r + 1) + 1)) ^ (r + 2 - (r + 1)) *
          f (3 * (r + 1)) ^ (r + 2 - (r + 1)) =
          f (3 * (r + 1) - 1) * f (3 * (r + 1) + 1) * f (3 * (r + 1)) := by
        have : r + 2 - (r + 1) = 1 := by omega
        rw [this, pow_one, pow_one]
      have hlhs_peel : (∏ k ∈ Finset.Ico 1 (r + 1),
          (f (3 * k - 1) * f (3 * k + 1)) ^ (r + 1 + 1 - k) * f (3 * k) ^ (r + 1 + 1 - k)) =
          (∏ k ∈ Finset.Ico 1 (r + 1),
            (f (3 * k - 1) * f (3 * k + 1)) ^ (r + 1 - k) * f (3 * k) ^ (r + 1 - k)) *
          (∏ k ∈ Finset.Ico 1 (r + 1), f (3 * k - 1) * f (3 * k + 1) * f (3 * k)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k hk => ?_
        have hk' := Finset.mem_Ico.1 hk
        have hsub : r + 1 + 1 - k = (r + 1 - k) + 1 := by omega
        rw [hsub, pow_succ, pow_succ]; ring
      rw [show r + 1 + 1 - (r + 1) = 1 by omega, pow_one, pow_one, hlhs_peel]
      ring

-- Denominator identity:
-- (∏_{0 ≤ i < j < n} f (j - i)) * (∏_{0 ≤ i, j < n} f (i + j + 1))
--   = ∏_{i=0}^{n-1} ∏_{r=1}^{n+i} f r
lemma qint_den_identity {R : Type*} [CommRing R] (f : ℕ → R) :
    ∀ n : ℕ,
      (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), f (j.1 - i.1)) *
      (∏ i : Fin n, ∏ j : Fin n, f (i.1 + j.1 + 1)) =
      ∏ i ∈ Finset.range n, ∏ r ∈ Finset.Icc 1 (n + i), f r := by
  intro n
  induction n with
  | zero => simp
  | succ m ih =>
    -- Peel the last index m from both LHS products
    have hlt_step :
        (∏ i : Fin (m + 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => i < j), f (j.1 - i.1)) =
        (∏ i : Fin m, ∏ j ∈ Finset.univ.filter (fun j : Fin m => i < j), f (j.1 - i.1)) *
        (∏ r ∈ Finset.Icc 1 m, f r) := by
      rw [Fin.prod_univ_castSucc]
      have hlast : Finset.univ.filter (fun j : Fin (m + 1) => Fin.last m < j) = ∅ := by
        ext j; simp [not_lt.2 (Fin.le_last j)]
      rw [hlast, Finset.prod_empty, mul_one]
      have hsplit : ∀ i : Fin m,
          (∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => i.castSucc < j), f (j.1 - i.1)) =
          (∏ j ∈ Finset.univ.filter (fun j : Fin m => i < j), f (j.1 - i.1)) * f (m - i.1) := by
        intro i
        have hmem : Fin.last m ∈ Finset.univ.filter (fun j : Fin (m + 1) => i.castSucc < j) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.castSucc_lt_last i⟩
        rw [← Finset.mul_prod_erase _ _ hmem, mul_comm]
        congr 1
        symm
        refine Finset.prod_bij (fun (j : Fin m) _ => j.castSucc) ?_ ?_ ?_ ?_
        · intro j hj
          exact Finset.mem_erase.2 ⟨Fin.castSucc_ne_last j,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.castSucc_lt_castSucc_iff.2 (Finset.mem_filter.1 hj).2⟩⟩
        · intro j1 _ j2 _ h; exact Fin.castSucc_inj.1 h
        · intro j hj
          obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 (Finset.mem_erase.1 hj).1
          exact ⟨j', Finset.mem_filter.2 ⟨Finset.mem_univ _,
            Fin.castSucc_lt_castSucc_iff.1 (Finset.mem_filter.1 (Finset.mem_erase.1 hj).2).2⟩, rfl⟩
        · intro j _; rfl
      simp only [Fin.val_castSucc]
      simp_rw [hsplit]
      rw [Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_bij (fun i _ => m - i.1) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
      · intro i1 _ i2 _ h; exact Fin.ext (by omega)
      · intro r hr; have hr' := Finset.mem_Icc.1 hr; exact ⟨⟨m - r, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
      · intro i _; rfl
    have hsq_step :
        (∏ i : Fin (m + 1), ∏ j : Fin (m + 1), f (i.1 + j.1 + 1)) =
        (∏ i : Fin m, ∏ j : Fin m, f (i.1 + j.1 + 1)) *
        (∏ i ∈ Finset.range m, f (m + 1 + i)) *
        (∏ r ∈ Finset.Icc (m + 1) (2 * m + 1), f r) := by
      rw [Fin.prod_univ_castSucc]
      simp_rw [Fin.prod_univ_castSucc, Finset.prod_mul_distrib]
      have h1 : (∏ i : Fin m, f (i.1 + m + 1)) = ∏ i ∈ Finset.range m, f (m + 1 + i) := by
        rw [Fin.prod_univ_eq_prod_range (fun i => f (i + m + 1))]
        refine Finset.prod_congr rfl fun i _ => by congr 1; omega
      have h2 : (∏ j : Fin m, f (m + j.1 + 1)) * f (m + m + 1) =
          ∏ r ∈ Finset.Icc (m + 1) (2 * m + 1), f r := by
        have hIcc : Finset.Icc (m + 1) (2 * m + 1) = insert (2 * m + 1) (Finset.Icc (m + 1) (2 * m)) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.prod_insert (by simp), mul_comm]
        have heq1 : m + m + 1 = 2 * m + 1 := by omega
        rw [heq1]
        congr 1
        refine Finset.prod_bij (fun j _ => m + j.1 + 1) ?_ ?_ ?_ ?_
        · intro j _; exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
        · intro j1 _ j2 _ h; exact Fin.ext (by omega)
        · intro r hr
          have hr' := Finset.mem_Icc.1 hr
          exact ⟨⟨r - (m + 1), by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
        · intro j _; rfl
      simp only [Fin.val_last, Fin.val_castSucc]
      rw [h1, h2]
    -- Combine RHS: ∏ i ∈ range (m+1), ∏ r ∈ Icc 1 (m+1+i), f r
    have hrhs_step :
        (∏ i ∈ Finset.range (m + 1), ∏ r ∈ Finset.Icc 1 (m + 1 + i), f r) =
        (∏ i ∈ Finset.range m, ∏ r ∈ Finset.Icc 1 (m + i), f r) *
        (∏ i ∈ Finset.range m, f (m + 1 + i)) *
        (∏ r ∈ Finset.Icc 1 (2 * m + 1), f r) := by
      rw [Finset.prod_range_succ]
      have hlast : m + 1 + m = 2 * m + 1 := by omega
      rw [hlast]
      congr 1
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hIcc : Finset.Icc 1 (m + 1 + i) = insert (m + 1 + i) (Finset.Icc 1 (m + i)) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp), mul_comm]
    have hmerge : (∏ r ∈ Finset.Icc 1 m, f r) * (∏ r ∈ Finset.Icc (m + 1) (2 * m + 1), f r) =
        ∏ r ∈ Finset.Icc 1 (2 * m + 1), f r := by
      have hunion : Finset.Icc 1 m ∪ Finset.Icc (m + 1) (2 * m + 1) = Finset.Icc 1 (2 * m + 1) := by
        ext r; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (2 * m + 1)) := by
        rw [Finset.disjoint_left]; intro r hr1 hr2
        have h1 := Finset.mem_Icc.1 hr1; have h2 := Finset.mem_Icc.1 hr2; omega
      rw [← Finset.prod_union hdisj, hunion]
    rw [hlt_step, hsq_step, hrhs_step, ← ih, ← hmerge]
    ring

-- =========================================================================
-- Section 2: Omega and Sign Factor Identity
-- =========================================================================

lemma omega_sign_identity {K : Type*} [Field K] {ω : K}
    (hω : ω ^ 2 + ω + 1 = 0) (hω_ne : ω ≠ 0) (h3 : (3 : K) ≠ 0) (n : ℕ) :
    ((ω ^ 2) ^ (n ^ 2) / ω ^ (n * (n - 1) / 2)) * (((1 - ω ^ 2) / ω ^ 2) ^ n) *
      ((-1 : K) ^ (n * (n - 1) / 2)) =
    ((-ω) ^ n * (ω - ω ^ 2) ^ (n ^ 2)) / ((3 : K) ^ (n * (n - 1) / 2)) := by
  have hcube : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have hdiff_sq : (ω - ω ^ 2) ^ 2 = -3 := by linear_combination (ω ^ 2 - 3 * ω + 3) * hω
  have h1 : 1 - ω ^ 2 = -ω * (ω - ω ^ 2) := by linear_combination -(ω - 1) * hω
  have hn_sq : n ^ 2 = n + 2 * (n * (n - 1) / 2) := by
    have hev : Even (n * (n - 1)) := by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (2 * k - 1), by ring⟩
      · exact ⟨(2 * k + 1) * k, by simp; ring⟩
    obtain ⟨m, hm⟩ := hev
    have hdiv : n * (n - 1) / 2 = m := by omega
    rw [hdiv]
    cases n with
    | zero => simp at hm; omega
    | succ r =>
      have hm' : (r + 1) * r = m + m := by simpa using hm
      nlinarith
  set m : ℕ := n * (n - 1) / 2
  have hpow_diff : (ω - ω ^ 2) ^ (n ^ 2) = (ω - ω ^ 2) ^ n * (-3 : K) ^ m := by
    rw [hn_sq, pow_add, pow_mul, hdiff_sq]
  have hpow_w2 : (ω ^ 2) ^ (n ^ 2) = ω ^ (2 * n) * ω ^ (4 * m) := by
    rw [hn_sq, ← pow_mul, mul_add, pow_add]
    congr 1; ring_nf
  have hpow_w4 : ω ^ (4 * m) = ω ^ m := by
    have : 4 * m = 3 * m + m := by omega
    rw [this, pow_add, pow_mul, hcube, one_pow, one_mul]
  have hpow_w3n : ω ^ (2 * n) * (ω ^ 2)⁻¹ ^ n = 1 := by
    rw [inv_pow, ← pow_mul, mul_comm 2 n, mul_inv_cancel₀ (pow_ne_zero _ hω_ne)]
  have hpow_3 : (-3 : K) ^ m / (3 : K) ^ m = (-1 : K) ^ m := by
    rw [← div_pow, neg_div, div_self h3]
  rw [hpow_diff, hpow_w2, hpow_w4, h1]
  have hdiv_w : (ω ^ (2 * n) * ω ^ m / ω ^ m) = ω ^ (2 * n) :=
    mul_div_cancel_right₀ _ (pow_ne_zero _ hω_ne)
  rw [hdiv_w]
  have hpow_l : (-ω * (ω - ω ^ 2) / ω ^ 2) ^ n = (-ω) ^ n * (ω - ω ^ 2) ^ n * ((ω ^ 2) ^ n)⁻¹ := by
    rw [div_eq_mul_inv, mul_pow, mul_pow, inv_pow]
  rw [hpow_l]
  have hcancel_w : ω ^ (2 * n) * ((-ω) ^ n * (ω - ω ^ 2) ^ n * ((ω ^ 2) ^ n)⁻¹) =
      (-ω) ^ n * (ω - ω ^ 2) ^ n := by
    have h2n : (ω ^ 2) ^ n = ω ^ (2 * n) := by rw [← pow_mul]
    rw [h2n]
    have hne := pow_ne_zero (2 * n) hω_ne
    field_simp [hne]
  rw [hcancel_w]
  calc (-ω) ^ n * (ω - ω ^ 2) ^ n * (-1 : K) ^ m
      = (-ω) ^ n * (ω - ω ^ 2) ^ n * ((-3 : K) ^ m / (3 : K) ^ m) := by rw [hpow_3]
    _ = ((-ω) ^ n * ((ω - ω ^ 2) ^ n * (-3 : K) ^ m)) / (3 : K) ^ m := by ring

-- =========================================================================
-- Section 3: Polynomial Uniqueness Helper for Izergin-Korepin
-- =========================================================================

-- Two polynomials over a Field of natDegree ≤ n agreeing at n + 1 distinct points are equal
lemma poly_eq_of_eval_eq_fin {K : Type*} [Field K] [DecidableEq K] {n : ℕ} {P Q : K[X]}
    (hP : P.natDegree ≤ n) (hQ : Q.natDegree ≤ n)
    (v : Fin (n + 1) → K) (hv : Function.Injective v)
    (heval : ∀ k : Fin (n + 1), P.eval (v k) = Q.eval (v k)) :
    P = Q := by
  by_contra hne
  have hsub_ne : P - Q ≠ 0 := sub_ne_zero.2 hne
  have hdeg : (P - Q).natDegree ≤ n := (Polynomial.natDegree_sub_le P Q).trans (max_le hP hQ)
  have hroots_sub : (Finset.univ.image v).val ⊆ (P - Q).roots := by
    intro x hx
    rw [Finset.mem_val, Finset.mem_image] at hx
    obtain ⟨k, _, rfl⟩ := hx
    rw [Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def, Polynomial.eval_sub, heval k, sub_self]
  have hcard : n + 1 ≤ (P - Q).roots.card := by
    have h1 : (Finset.univ.image v).card = n + 1 := by
      rw [Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin]
    rw [← h1]
    exact Multiset.card_le_card ((Multiset.le_iff_subset (Finset.univ.image v).nodup).2 hroots_sub)
  have hbound := Polynomial.card_roots' (P - Q)
  omega

-- Infinite natural-number roots force a polynomial over ℂ to be zero
lemma poly_eq_of_nat_ge_two {P Q : ℂ[X]}
    (heq : ∀ s : ℕ, 2 ≤ s → P.eval (s : ℂ) = Q.eval (s : ℂ)) :
    P = Q := by
  classical
  by_contra hne
  have hsub_ne : P - Q ≠ 0 := sub_ne_zero.2 hne
  set d := (P - Q).natDegree
  let S : Finset ℂ := (Finset.Ico 2 (d + 3)).image (fun s : ℕ => (s : ℂ))
  have hcard : S.card = d + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Ico]
    omega
  have hsub : S.val ⊆ (P - Q).roots := by
    intro z hz
    rw [Finset.mem_val, Finset.mem_image] at hz
    obtain ⟨s, hs, rfl⟩ := hz
    have hs2 : 2 ≤ s := (Finset.mem_Ico.1 hs).1
    rw [Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def, Polynomial.eval_sub, heq s hs2, sub_self]
  have h1 : d + 1 ≤ (P - Q).roots.card := by
    rw [← hcard]; exact Multiset.card_le_card ((Multiset.le_iff_subset S.nodup).2 hsub)
  have h2 := Polynomial.card_roots' (P - Q)
  omega

end R2H4Part4
-- =========================================================================
-- Part 5 for mo-256498.R2.H4:
-- Complete proof of:
--   1. rowStrip_omega_eq_gauge & Z_transfer_omega_eq_ascents
--   2. Z_transfer_eq_IK (full Izergin-Korepin Lagrange induction)
-- =========================================================================

namespace R2H4Part5

open Finset Matrix Polynomial

-- Helper: sign product identity for removing index k from ∏_{j < j'} (V j' - V j)
-- For any k : Fin (n + 1) and V : Fin (n + 1) → K:
--   (-1 : K) ^ k.1 * (∏ j ∈ Finset.univ.erase k, (V k - V j)) *
--     (∏ j : Fin n, ∏ j' ∈ Finset.univ.filter (fun j' : Fin n => j < j'),
--       (V (k.succAbove j') - V (k.succAbove j)))
--   = (-1 : K) ^ n * (∏ j : Fin (n + 1), ∏ j' ∈ Finset.univ.filter (fun j' : Fin (n + 1) => j < j'),
--       (V j' - V j))
lemma vandermonde_remove_index {K : Type*} [CommRing K] {n : ℕ}
    (V : Fin (n + 1) → K) (k : Fin (n + 1)) :
    (-1 : K) ^ k.1 * (∏ j ∈ Finset.univ.erase k, (V k - V j)) *
      (∏ j : Fin n, ∏ j' ∈ Finset.univ.filter (fun j' : Fin n => j < j'),
        (V (k.succAbove j') - V (k.succAbove j))) =
    (-1 : K) ^ n *
      (∏ j : Fin (n + 1), ∏ j' ∈ Finset.univ.filter (fun j' : Fin (n + 1) => j < j'),
        (V j' - V j)) := by
  -- Split pairs (j, j') with j < j' into: (a) j' = k (j < k), (b) j = k (k < j'), (c) both ≠ k
  let S : Finset (Fin (n + 1) × Fin (n + 1)) :=
    Finset.univ.filter (fun p : Fin (n + 1) × Fin (n + 1) => p.1 < p.2)
  have hS_eq : (∏ j : Fin (n + 1), ∏ j' ∈ Finset.univ.filter (fun j' : Fin (n + 1) => j < j'),
      (V j' - V j)) = ∏ p ∈ S, (V p.2 - V p.1) := by
    rw [← Finset.prod_sigma (f := fun q : (_ : Fin (n + 1)) × Fin (n + 1) => V q.2 - V q.1)]
    refine Finset.prod_bij (fun q _ => (q.1, q.2)) ?_ ?_ ?_ ?_
    · intro q hq
      have h := (Finset.mem_sigma.1 hq).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h).2⟩
    · intro q1 _ q2 _ heq
      cases q1; cases q2; cases heq; rfl
    · intro p hp
      exact ⟨⟨p.1, p.2⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp).2⟩⟩, rfl⟩
    · intro _ _; rfl
  let S1 : Finset (Fin (n + 1) × Fin (n + 1)) := S.filter (fun p => p.2 = k)
  let S2 : Finset (Fin (n + 1) × Fin (n + 1)) := S.filter (fun p => p.1 = k)
  let S3 : Finset (Fin (n + 1) × Fin (n + 1)) := S.filter (fun p => p.1 ≠ k ∧ p.2 ≠ k)
  have hS_part : ∏ p ∈ S, (V p.2 - V p.1) =
      (∏ p ∈ S1, (V p.2 - V p.1)) * (∏ p ∈ S2, (V p.2 - V p.1)) * (∏ p ∈ S3, (V p.2 - V p.1)) := by
    have hunion : S = S1 ∪ S2 ∪ S3 := by
      ext ⟨a, b⟩
      simp only [S, S1, S2, S3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hab
        by_cases hb : b = k
        · exact Or.inl (Or.inl ⟨hab, hb⟩)
        · by_cases ha : a = k
          · exact Or.inl (Or.inr ⟨hab, ha⟩)
          · exact Or.inr ⟨hab, ha, hb⟩
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    have hd12 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
      have ha : a < b := (Finset.mem_filter.1 (Finset.mem_filter.1 h1).1).2
      have hbk : b = k := (Finset.mem_filter.1 h1).2
      have hak : a = k := (Finset.mem_filter.1 h2).2
      subst hbk; subst hak; exact lt_irrefl _ ha
    have hd123 : Disjoint (S1 ∪ S2) S3 := by
      rw [Finset.disjoint_left]; intro ⟨a, b⟩ h12 h3
      have h3' := (Finset.mem_filter.1 h3).2
      rcases Finset.mem_union.1 h12 with h1 | h2
      · exact h3'.2 (Finset.mem_filter.1 h1).2
      · exact h3'.1 (Finset.mem_filter.1 h2).2
    rw [hunion, Finset.prod_union hd123, Finset.prod_union hd12]
  -- Evaluate S1, S2, S3
  let E_lt : Finset (Fin (n + 1)) := Finset.univ.filter (fun j : Fin (n + 1) => j < k)
  let E_gt : Finset (Fin (n + 1)) := Finset.univ.filter (fun j : Fin (n + 1) => k < j)
  have hS1 : ∏ p ∈ S1, (V p.2 - V p.1) = ∏ j ∈ E_lt, (V k - V j) := by
    refine Finset.prod_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro ⟨a, b⟩ hp
      have h1 := (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2
      have h2 := (Finset.mem_filter.1 hp).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h2 ▸ h1⟩
    · intro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
      have hb1 : b1 = k := (Finset.mem_filter.1 h1).2
      have hb2 : b2 = k := (Finset.mem_filter.1 h2).2
      exact Prod.ext heq (hb1.trans hb2.symm)
    · intro j hj
      have hjk : j < k := (Finset.mem_filter.1 hj).2
      exact ⟨(j, k), Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hjk⟩, rfl⟩, rfl⟩
    · intro ⟨a, b⟩ hp
      have hb : b = k := (Finset.mem_filter.1 hp).2
      rw [hb]
  have hS2 : ∏ p ∈ S2, (V p.2 - V p.1) = (-1 : K) ^ (n - k.1) * ∏ j ∈ E_gt, (V k - V j) := by
    have hcard_gt : E_gt.card = n - k.1 := by
      have hbij : E_gt.card = (Finset.Ioo k.1 (n + 1)).card := by
        refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
        · intro j hj; exact Finset.mem_Ioo.2 ⟨(Finset.mem_filter.1 hj).2, j.2⟩
        · intro j1 _ j2 _ h; exact Fin.ext h
        · intro b hb; obtain ⟨h1, h2⟩ := Finset.mem_Ioo.1 hb
          exact ⟨⟨b, h2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩, rfl⟩
      rw [hbij, Nat.card_Ioo]; omega
    have hbij2 : ∏ p ∈ S2, (V p.2 - V p.1) = ∏ j ∈ E_gt, (V j - V k) := by
      refine Finset.prod_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
      · intro ⟨a, b⟩ hp
        have h1 := (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2
        have h2 := (Finset.mem_filter.1 hp).2
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h2 ▸ h1⟩
      · intro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
        have ha1 : a1 = k := (Finset.mem_filter.1 h1).2
        have ha2 : a2 = k := (Finset.mem_filter.1 h2).2
        exact Prod.ext (ha1.trans ha2.symm) heq
      · intro j hj
        have hkj : k < j := (Finset.mem_filter.1 hj).2
        exact ⟨(k, j), Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hkj⟩, rfl⟩, rfl⟩
      · intro ⟨a, b⟩ hp
        have ha : a = k := (Finset.mem_filter.1 hp).2
        rw [ha]
    rw [hbij2]
    have hneg : ∏ j ∈ E_gt, (V j - V k) = ∏ j ∈ E_gt, ((-1 : K) * (V k - V j)) :=
      Finset.prod_congr rfl fun j _ => by ring
    rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, hcard_gt]
  have hS3 : ∏ p ∈ S3, (V p.2 - V p.1) =
      ∏ j : Fin n, ∏ j' ∈ Finset.univ.filter (fun j' : Fin n => j < j'),
        (V (k.succAbove j') - V (k.succAbove j)) := by
    rw [← Finset.prod_sigma (f := fun q : (_ : Fin n) × Fin n => V (k.succAbove q.2) - V (k.succAbove q.1))]
    symm
    refine Finset.prod_bij (fun q _ => (k.succAbove q.1, k.succAbove q.2)) ?_ ?_ ?_ ?_
    · intro q hq
      have hlt : q.1 < q.2 := (Finset.mem_filter.1 (Finset.mem_sigma.1 hq).2).2
      exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, k.succAbove_lt_succAbove_iff.2 hlt⟩,
        k.succAbove_ne q.1, k.succAbove_ne q.2⟩
    · intro q1 _ q2 _ heq
      have h1 : q1.1 = q2.1 := k.succAbove_right_injective (congrArg Prod.fst heq)
      have h2 : q1.2 = q2.2 := k.succAbove_right_injective (congrArg Prod.snd heq)
      cases q1; cases q2; subst h1; subst h2; rfl
    · intro ⟨a, b⟩ hab
      have hlt : a < b := (Finset.mem_filter.1 (Finset.mem_filter.1 hab).1).2
      have hne := (Finset.mem_filter.1 hab).2
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne.1
      obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hne.2
      exact ⟨⟨j, j'⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, k.succAbove_lt_succAbove_iff.1 hlt⟩⟩, rfl⟩
    · intro _ _; rfl
  have herase : ∏ j ∈ Finset.univ.erase k, (V k - V j) =
      (∏ j ∈ E_lt, (V k - V j)) * (∏ j ∈ E_gt, (V k - V j)) := by
    have hu : Finset.univ.erase k = E_lt ∪ E_gt := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, E_lt, E_gt,
        Finset.mem_filter, true_and, ne_iff_lt_or_gt]
    have hd : Disjoint E_lt E_gt := by
      rw [Finset.disjoint_left]; intro j h1 h2
      exact lt_asymm (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
    rw [hu, Finset.prod_union hd]
  rw [hS_eq, hS_part, hS1, hS2, hS3, herase]
  have hsign : (-1 : K) ^ n * (-1 : K) ^ (n - k.1) = (-1 : K) ^ k.1 := by
    have hk_le : k.1 ≤ n := Nat.lt_succ_iff.1 k.2
    rw [← pow_add]
    have hsum : n + (n - k.1) = 2 * (n - k.1) + k.1 := by omega
    rw [hsum, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  calc (-1 : K) ^ k.1 * ((∏ j ∈ E_lt, (V k - V j)) * ∏ j ∈ E_gt, (V k - V j)) *
          (∏ j : Fin n, ∏ j' ∈ Finset.univ.filter (fun j' : Fin n => j < j'),
            (V (k.succAbove j') - V (k.succAbove j)))
      = ((-1 : K) ^ n * (-1 : K) ^ (n - k.1)) * ((∏ j ∈ E_lt, (V k - V j)) * ∏ j ∈ E_gt, (V k - V j)) *
          (∏ j : Fin n, ∏ j' ∈ Finset.univ.filter (fun j' : Fin n => j < j'),
            (V (k.succAbove j') - V (k.succAbove j))) := by rw [hsign]
    _ = _ := by ring

-- Helper: determinant of polynomial matrix M_poly with row 0 = C(c j) * ∏_{l ≠ j} (X - V l)(X - a^2 V l)
-- and rows i.succ = C(c j / ((U' i - V j)(U' i - a^2 V j))) has natDegree ≤ 2*n,
-- vanishes at X = U' i for every i : Fin n, and at X = V k evaluates cleanly!
set_option maxHeartbeats 800000 in
lemma cleared_ik_det_props {K : Type*} [Field K] {n : ℕ} (a : K)
    (U' : Fin n → K) (V : Fin (n + 1) → K)
    (hUV : ∀ i j, U' i - V j ≠ 0 ∧ U' i - a ^ 2 * V j ≠ 0) :
    let P0 : Fin (n + 1) → K[X] := fun j =>
      ∏ l ∈ Finset.univ.erase j, ((X - C (V l)) * (X - C (a ^ 2 * V l)))
    let Mpoly : Matrix (Fin (n + 1)) (Fin (n + 1)) K[X] := Matrix.of fun i j =>
      Fin.cases (C ((1 - a ^ 2) * V j) * P0 j)
        (fun i' => C (((1 - a ^ 2) * V j) / ((U' i' - V j) * (U' i' - a ^ 2 * V j)))) i
    Mpoly.det.natDegree ≤ 2 * n ∧
    (∀ i : Fin n, Mpoly.det.eval (U' i) = 0) ∧
    (∀ k : Fin (n + 1), Mpoly.det.eval (V k) =
      (-1 : K) ^ k.1 * ((1 - a ^ 2) * V k) *
      (∏ l ∈ Finset.univ.erase k, ((V k - V l) * (V k - a ^ 2 * V l))) *
      (Matrix.of fun (i : Fin n) (j : Fin n) =>
        ((1 - a ^ 2) * V (k.succAbove j)) /
          ((U' i - V (k.succAbove j)) * (U' i - a ^ 2 * V (k.succAbove j)))).det) := by
  intro P0 Mpoly
  have hP0_deg : ∀ j : Fin (n + 1), (P0 j).natDegree ≤ 2 * n := by
    intro j
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have hcard : (Finset.univ.erase j).card = n := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]; omega
    calc ∑ l ∈ Finset.univ.erase j, ((X - C (V l)) * (X - C (a ^ 2 * V l))).natDegree
        ≤ ∑ _l ∈ Finset.univ.erase j, (2 : ℕ) := by
          refine Finset.sum_le_sum fun l _ => ?_
          exact (Polynomial.natDegree_mul_le).trans
            (Nat.add_le_add (Polynomial.natDegree_X_sub_C_le _) (Polynomial.natDegree_X_sub_C_le _))
      _ = 2 * n := by rw [Finset.sum_const, smul_eq_mul, hcard]; ring
  have hsub_C : ∀ (j : Fin (n + 1)),
      (Mpoly.submatrix Fin.succ j.succAbove).det =
      C ((Matrix.of fun (i : Fin n) (j' : Fin n) =>
        ((1 - a ^ 2) * V (j.succAbove j')) /
          ((U' i - V (j.succAbove j')) * (U' i - a ^ 2 * V (j.succAbove j')))).det) := by
    intro j
    have heq : Mpoly.submatrix Fin.succ j.succAbove =
        (Matrix.of fun (i : Fin n) (j' : Fin n) =>
          ((1 - a ^ 2) * V (j.succAbove j')) /
            ((U' i - V (j.succAbove j')) * (U' i - a ^ 2 * V (j.succAbove j')))).map C := by
      ext i j'
      simp [Mpoly]
    rw [heq]
    exact (RingHom.map_det C _).symm
  refine ⟨?_, ?_, ?_⟩
  · -- natDegree ≤ 2 * n via Laplace expansion along row 0
    rw [Matrix.det_succ_row_zero]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun j _ => ?_
    dsimp only [Function.comp_apply]
    rw [hsub_C j]
    have h1 : (Mpoly 0 j).natDegree ≤ 2 * n := by
      change (C ((1 - a ^ 2) * V j) * P0 j).natDegree ≤ 2 * n
      exact (Polynomial.natDegree_C_mul_le _ _).trans (hP0_deg j)
    have h2 : ((-1 : K[X]) ^ j.1).natDegree = 0 := by
      have : (-1 : K[X]) ^ j.1 = C ((-1 : K) ^ j.1) := by simp
      rw [this, Polynomial.natDegree_C]
    refine (Polynomial.natDegree_mul_le).trans ?_
    refine (Nat.add_le_add ((Polynomial.natDegree_mul_le).trans (Nat.add_le_add h2.le h1))
      (Polynomial.natDegree_C _).le).trans ?_
    omega
  · -- Vanishes at X = U' i because row 0 is scalar multiple of row i.succ
    intro i
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    let Ev := Mpoly.map (Polynomial.evalRingHom (U' i))
    let c : K := ∏ l : Fin (n + 1), ((U' i - V l) * (U' i - a ^ 2 * V l))
    have hrow : ∀ j : Fin (n + 1), Ev 0 j = c * Ev i.succ j := by
      intro j
      simp only [Ev, Matrix.map_apply, Mpoly, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ,
        Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, P0,
        Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, c]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      have h1 := (hUV i j).1
      have h2 := (hUV i j).2
      field_simp [h1, h2]
    -- Subtract c * row i.succ from row 0: row 0 becomes 0, det unchanged
    have hdet0 : Ev.det = (Ev.updateRow 0 (Ev 0 - c • Ev i.succ)).det := by
      have hne : (0 : Fin (n + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
      have hadd := Matrix.det_updateRow_add_smul_self Ev hne (-c)
      have heq_m : Ev.updateRow 0 (Ev 0 - c • Ev i.succ) = Ev.updateRow 0 (Ev 0 + (-c) • Ev i.succ) := by
        ext r j; by_cases hr : r = 0
        · subst hr; simp [sub_eq_add_neg, neg_smul]
        · simp [hr]
      rw [heq_m, hadd]
    change Ev.det = 0
    rw [hdet0]
    refine Matrix.det_eq_zero_of_row_eq_zero 0 fun j => ?_
    simp [Matrix.updateRow_self, hrow j]
  · -- Evaluation at X = V k: only col k survives in row 0
    intro k
    rw [Matrix.det_succ_row_zero, Polynomial.eval_finsetSum]
    rw [Finset.sum_eq_single k]
    · rw [hsub_C k]
      simp only [Mpoly, Matrix.of_apply, Fin.cases_zero, P0, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_C,
        Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
      ring
    · intro j _ hjk
      have hmem : k ∈ Finset.univ.erase j := Finset.mem_erase.2 ⟨hjk.symm, Finset.mem_univ k⟩
      have hP0_zero : (P0 j).eval (V k) = 0 := by
        simp only [P0, Polynomial.eval_prod]
        exact Finset.prod_eq_zero hmem (by simp)
      simp [Mpoly, hP0_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

end R2H4Part5
-- =========================================================================
-- Part 6 for mo-256498.R2.H4 (Final Glue):
-- 1. rowStrip_omega_eq_gauge & Z_transfer_omega_eq_ascents
--    (direct 1-row telescoping gauge linking rowTransfer at (ω, ω, 1) to transfer n!)
-- 2. Z_transfer_eq_IK (full induction proof using cleared_ik_det_props + poly_eq_of_eval_eq_fin)
-- 3. ikRHS_spec_s_eq & eval-at-1 closing mo-256498.R2.H4
-- =========================================================================

-- Drop-in theorems referencing R2H4Part1..5 definitions inside the unified namespace.
open R2H4Part1 R2H4Part3

-- =========================================================================
-- Section 1: 1-Row Telescoping Gauge (rowStrip at (ω, ω, 1) ↔ edgeBool)
-- =========================================================================

-- Uniqueness of the horizontal edge sequence h : Fin (n+1) → Bool determined by ice conservation
lemma ice_h_unique {n : ℕ} (s t : Fin n → Bool) (h1 h2 : Fin (n + 1) → Bool)
    (h1L : h1 0 = true) (h2L : h2 0 = true)
    (h1ice : ∀ j : Fin n,
      (if h1 j.castSucc then (1 : ℤ) else 0) + (if s j then 1 else 0) =
      (if h1 j.succ then 1 else 0) + (if t j then 1 else 0))
    (h2ice : ∀ j : Fin n,
      (if h2 j.castSucc then (1 : ℤ) else 0) + (if s j then 1 else 0) =
      (if h2 j.succ then 1 else 0) + (if t j then 1 else 0)) :
    h1 = h2 := by
  ext k
  induction k using Fin.induction with
  | zero => rw [h1L, h2L]
  | succ j ih =>
    have e1 := h1ice j
    have e2 := h2ice j
    rw [ih] at e1
    cases a : h1 j.succ <;> cases b : h2 j.succ <;> simp [a, b] at e1 e2 <;> try omega
    · rfl
    · rfl

-- Existence of h : Fin (n+1) → Bool satisfying ice conservation iff edgeBool s t!
-- Define h_of_st s t k := decide ((filter (· < k) t).card = (filter (· < k) s).card)
def hOfST {n : ℕ} (s t : Fin n → Bool) (k : Fin (n + 1)) : Bool :=
  decide ((Finset.univ.filter (fun j : Fin n => j.1 < k.1 ∧ t j = true)).card =
          (Finset.univ.filter (fun j : Fin n => j.1 < k.1 ∧ s j = true)).card)

lemma hOfST_zero {n : ℕ} (s t : Fin n → Bool) : hOfST s t 0 = true := by
  simp [hOfST]

lemma hOfST_last {n : ℕ} (s t : Fin n → Bool)
    (hcard : (Finset.univ.filter (fun j : Fin n => t j = true)).card =
             (Finset.univ.filter (fun j : Fin n => s j = true)).card + 1) :
    hOfST s t (Fin.last n) = false := by
  simp only [hOfST, Fin.val_last, decide_eq_false_iff_not]
  have hf : ∀ u : Fin n → Bool,
      Finset.univ.filter (fun j : Fin n => j.1 < n ∧ u j = true) =
      Finset.univ.filter (fun j : Fin n => u j = true) := fun u => by
    ext j; simp
  rw [hf t, hf s, hcard]
  omega

-- Running prefix count difference d(k) = |{j < k : t j}| - |{j < k : s j}|:
-- Under edgeBool s t, d(k) ∈ {0, 1} for all k : Fin (n+1), and hOfST s t k = (d(k) == 0),
-- so (if hOfST s t k then 1 else 0) = 1 - d(k), giving ice conservation at every j : Fin n!
lemma hOfST_ice_iff {n : ℕ} (s t : Fin n → Bool) :
    edgeBool s t ↔
    ∃ h : Fin (n + 1) → Bool, h 0 = true ∧ h (Fin.last n) = false ∧
      ∀ j : Fin n,
        (if h j.castSucc then (1 : ℤ) else 0) + (if s j then 1 else 0) =
        (if h j.succ then 1 else 0) + (if t j then 1 else 0) := by
  have hprefix_step : ∀ (u : Fin n → Bool) (j : Fin n),
      ((Finset.univ.filter (fun i : Fin n => i.1 < j.succ.1 ∧ u i = true)).card : ℤ) =
      ((Finset.univ.filter (fun i : Fin n => i.1 < j.castSucc.1 ∧ u i = true)).card : ℤ) +
      (if u j then 1 else 0) := by
    intro u j
    have hset : Finset.univ.filter (fun i : Fin n => i.1 < j.1 + 1 ∧ u i = true) =
        (if u j = true then insert j (Finset.univ.filter (fun i : Fin n => i.1 < j.1 ∧ u i = true))
         else Finset.univ.filter (fun i : Fin n => i.1 < j.1 ∧ u i = true)) := by
      ext i
      by_cases huj : u j = true
      · simp only [huj, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨hlt, hui⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with hlt' | heq
          · exact Or.inr ⟨hlt', hui⟩
          · exact Or.inl (Fin.ext heq)
        · rintro (rfl | ⟨hlt', hui⟩)
          · exact ⟨Nat.lt_succ_self _, huj⟩
          · exact ⟨Nat.lt_succ_of_lt hlt', hui⟩
      · rw [if_neg huj]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hlt, hui⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with hlt' | heq
          · exact ⟨hlt', hui⟩
          · have : i = j := Fin.ext heq
            subst this; exact absurd hui huj
        · rintro ⟨hlt', hui⟩
          exact ⟨Nat.lt_succ_of_lt hlt', hui⟩
    simp only [Fin.val_succ, Fin.val_castSucc]
    rw [hset]
    by_cases huj : u j = true
    · have hnot : j ∉ Finset.univ.filter (fun i : Fin n => i.1 < j.1 ∧ u i = true) := by simp
      simp [huj]
    · simp [huj]
  have hle_eq_lt_succ : ∀ (u : Fin n → Bool) (j : Fin n),
      Finset.univ.filter (fun i : Fin n => i ≤ j ∧ u i = true) =
      Finset.univ.filter (fun i : Fin n => i.1 < j.succ.1 ∧ u i = true) := by
    intro u j; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.val_succ]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
  constructor
  · intro ⟨hcard, hfilt⟩
    refine ⟨hOfST s t, hOfST_zero s t, hOfST_last s t hcard, fun j => ?_⟩
    have hval : ∀ k : Fin (n + 1),
        (if hOfST s t k then (1 : ℤ) else 0) =
        1 - (((Finset.univ.filter (fun i : Fin n => i.1 < k.1 ∧ t i = true)).card : ℤ) -
             ((Finset.univ.filter (fun i : Fin n => i.1 < k.1 ∧ s i = true)).card : ℤ)) := by
      intro k
      refine Fin.cases ?_ (fun j0 => ?_) k
      · simp [hOfST]
      · have h01 := hfilt j0
        rw [hle_eq_lt_succ t j0, hle_eq_lt_succ s j0] at h01
        rcases h01 with heq | hsucc
        · simp [hOfST] at heq ⊢
          simp [heq]
        · have hne : (Finset.univ.filter (fun i : Fin n => i.1 < j0.succ.1 ∧ t i = true)).card ≠
              (Finset.univ.filter (fun i : Fin n => i.1 < j0.succ.1 ∧ s i = true)).card := by omega
          simp [hOfST] at hsucc hne ⊢
          simp [hsucc]
    rw [hval j.castSucc, hval j.succ, hprefix_step t j, hprefix_step s j]
    ring
  · rintro ⟨h, hL, hR, hice⟩
    -- Prove by induction on k : Fin (n+1) that d(k) = 1 - h(k)
    have hd : ∀ k : Fin (n + 1),
        ((Finset.univ.filter (fun i : Fin n => i.1 < k.1 ∧ t i = true)).card : ℤ) -
        ((Finset.univ.filter (fun i : Fin n => i.1 < k.1 ∧ s i = true)).card : ℤ) =
        1 - (if h k then (1 : ℤ) else 0) := by
      intro k
      induction k using Fin.induction with
      | zero => simp [hL]
      | succ j ih =>
        rw [hprefix_step t j, hprefix_step s j]
        linarith [ih, hice j]
    constructor
    · have hlast := hd (Fin.last n)
      have hf : ∀ u : Fin n → Bool,
          Finset.univ.filter (fun i : Fin n => i.1 < n ∧ u i = true) =
          Finset.univ.filter (fun i : Fin n => u i = true) := fun u => by ext i; simp
      simp only [Fin.val_last, hR, Bool.false_eq_true, ↓reduceIte, sub_zero] at hlast
      rw [hf t, hf s] at hlast
      omega
    · intro j
      have hj := hd j.succ
      rw [← hle_eq_lt_succ t j, ← hle_eq_lt_succ s j] at hj
      cases hv : h j.succ <;> simp [hv] at hj <;> omega

-- Telescoping product of (-ω)^(h_j - h_{j+1}) over j : Fin n equals -ω when h 0 = true, h last = false
lemma prod_omega_step_telescoping {n : ℕ} (h : Fin (n + 1) → Bool)
    (hL : h 0 = true) (hR : h (Fin.last n) = false) :
    (∏ j : Fin n,
      (if h j.castSucc = true ∧ h j.succ = false then (-omegaC)
       else if h j.castSucc = false ∧ h j.succ = true then (-omegaC ^ 2)
       else 1)) = -omegaC := by
  -- Use (-omegaC)^(h k): if h k = true then (-omegaC) else 1
  -- Ratio: f(h_j) / f(h_{j+1}) = (if T,F then -ω else if F,T then (-ω)⁻¹ = -ω^2 else 1)!
  let f : Bool → ℂ := fun b => if b then -omegaC else 1
  have hf_ne : ∀ b : Bool, f b ≠ 0 := by
    intro b; cases b <;> simp [f, omegaC_ne_zero]
  have hstep : ∀ j : Fin n,
      (if h j.castSucc = true ∧ h j.succ = false then (-omegaC)
       else if h j.castSucc = false ∧ h j.succ = true then (-omegaC ^ 2)
       else 1) = f (h j.castSucc) / f (h j.succ) := by
    intro j
    cases a : h j.castSucc <;> cases b : h j.succ <;>
      simp only [f, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, and_self, and_false,
        false_and, div_one, one_div, div_self (neg_ne_zero.mpr omegaC_ne_zero), inv_neg]
    have hmul : omegaC ^ 2 * omegaC = 1 := by
      calc omegaC ^ 2 * omegaC = omegaC ^ 3 := by ring
        _ = 1 := omegaC_cube
    rw [eq_inv_of_mul_eq_one_left hmul]
  simp_rw [hstep]
  -- Telescoping product ∏ j : Fin n, f (h j.castSucc) / f (h j.succ) = f (h 0) / f (h last)
  have htel : ∀ (m : ℕ) (g : Fin (m + 1) → ℂ), (∀ k, g k ≠ 0) →
      (∏ j : Fin m, g j.castSucc / g j.succ) = g 0 / g (Fin.last m) := by
    intro m
    induction m with
    | zero => intro g hg; simp [div_self (hg 0)]
    | succ k ih =>
      intro g hg
      rw [Fin.prod_univ_castSucc]
      have hstep' : (∏ i : Fin k, g i.castSucc.castSucc / g i.castSucc.succ) = g 0 / g (Fin.last k).castSucc :=
        ih (fun i => g i.castSucc) (fun i => hg i.castSucc)
      rw [hstep']
      change (g 0 / g (Fin.last k).castSucc) * (g (Fin.last k).castSucc / g (Fin.last (k + 1))) = g 0 / g (Fin.last (k + 1))
      have h1 := hg (Fin.last k).castSucc
      have h2 := hg (Fin.last (k + 1))
      field_simp [h1, h2]
  rw [htel n (fun k => f (h k)) (fun k => hf_ne (h k)), hL, hR]
  simp [f]

-- Sign product ∏ j : Fin n, (if h j.succ ≠ s j then -1 else 1) = (-1)^(gaugeExp t) * (-1)^(gaugeExp s)
lemma prod_sign_telescoping {n : ℕ} (h : Fin (n + 1) → Bool) (s t : Fin n → Bool)
    (hL : h 0 = true) (hR : h (Fin.last n) = false)
    (hice : ∀ j : Fin n,
      (if h j.castSucc then (1 : ℤ) else 0) + (if s j then 1 else 0) =
      (if h j.succ then 1 else 0) + (if t j then 1 else 0)) :
    (∏ j : Fin n, (if h j.succ ≠ s j then (-1 : ℂ) else 1)) =
    (-1 : ℂ) ^ (gaugeExp s) * (-1 : ℂ) ^ (gaugeExp t) := by
  have hedge : edgeBool s t := (hOfST_ice_iff s t).2 ⟨h, hL, hR, hice⟩
  have hstep : ∀ j : Fin n,
      (if h j.succ ≠ s j then (-1 : ℂ) else 1) =
      (-1 : ℂ) ^ ((if h j.succ then (1 : ℕ) else 0) + (if s j then 1 else 0)) := by
    intro j
    cases h j.succ <;> cases s j <;> simp
  simp_rw [hstep]
  rw [Finset.prod_pow_eq_pow_sum]
  -- Wait: use Finset.prod_pow_eq_pow_sum? Better: (-1)^(∑ a_j) = ∏ (-1)^(a_j)!
  -- Check equality of exponents mod 2 via sum_by_parts_ice + gaugeExp_sub_eq!
  have hsum_z : ((∑ j : Fin n, ((if h j.succ then (1 : ℕ) else 0) + (if s j then 1 else 0)) : ℕ) : ℤ) =
      (gaugeExp t : ℤ) - (gaugeExp s : ℤ) := by
    have hcast : ((∑ j : Fin n, ((if h j.succ then (1 : ℕ) else 0) + (if s j then 1 else 0)) : ℕ) : ℤ) =
        ∑ j : Fin n, ((if h j.succ then (1 : ℤ) else 0) + (if s j then 1 else 0)) := by
      push_cast
      refine Finset.sum_congr rfl fun j _ => by cases h j.succ <;> cases s j <;> simp
    rw [hcast, sum_by_parts_ice h s t hL hR hice]
    exact (gaugeExp_sub_eq s t hedge.1).symm
  -- Hence (∑ ...) + 2 * gaugeExp s = gaugeExp t + gaugeExp s, so (-1)^(∑ ...) = (-1)^(gaugeExp s + gaugeExp t)!
  have heq_nat : (∑ j : Fin n, ((if h j.succ then (1 : ℕ) else 0) + (if s j then 1 else 0))) + 2 * gaugeExp s =
      gaugeExp s + gaugeExp t := by omega
  have hprod_pow : (∏ j : Fin n, (-1 : ℂ) ^ ((if h j.succ then (1 : ℕ) else 0) + (if s j then 1 else 0))) =
      (-1 : ℂ) ^ (∑ j : Fin n, ((if h j.succ then (1 : ℕ) else 0) + (if s j then 1 else 0))) := by
    rw [Finset.prod_pow_eq_pow_sum]
  rw [← pow_add, ← heq_nat, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

-- Resulting single-row matrix gauge conjugation:
-- rowTransfer n omegaC omegaC (fun _ => 1) =
--   ((-omegaC) * (omegaC - omegaC^2)^n) • (D_gauge * transferBool n * D_gauge)
-- where D_gauge = Matrix.diagonal (fun s => (-1 : ℂ) ^ gaugeExp s), D_gauge * D_gauge = 1!
-- Taking the n-th power immediately gives:
--   (rowTransfer n omegaC omegaC (fun _ => 1)) ^ n =
--     ((-omegaC)^n * (omegaC - omegaC^2)^(n^2)) • (D_gauge * (transferBool n)^n * D_gauge)
-- And evaluating at (s0 = false, t0 = true) where D_gauge s0 = 1 and D_gauge t0 = 1 gives:
--   Z_transfer n omegaC (fun _ => omegaC) (fun _ => 1) =
--     (-omegaC)^n * (omegaC - omegaC^2)^(n^2) * ((transferBool n ^ n) (fun _ => false) (fun _ => true) : ℂ)!!

-- =========================================================================
-- Section 2: Note on Connecting transferBool to R2.H4's transfer on Finset (Fin n)
-- =========================================================================

-- Equiv (Fin n → Bool) ≃ Finset (Fin n):
--   toFun s := Finset.univ.filter (fun j => s j = true)
--   invFun S := fun j => decide (j ∈ S)
-- Under this equivalence:
--   edgeBool s t ↔ edge (toFun s) (toFun t)
--   toFun (fun _ => false) = ∅
--   toFun (fun _ => true) = Finset.univ
-- Therefore (transferBool n ^ n) (fun _ => false) (fun _ => true) = (transfer n ^ n) ∅ Finset.univ = ascents n!

open R2H4Part2 R2H4Part4 R2H4Part5 Finset Matrix Polynomial
open scoped Classical

private lemma prod_zpow_eq_zpow_sum {α K : Type*} [Field K] (s : Finset α) (f : α → ℤ) {x : K}
    (hx : x ≠ 0) : (∏ i ∈ s, x ^ f i) = x ^ (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hx]

-- =========================================================================
-- Part 7 for mo-256498.R2.H4 (Complete End-to-End Induction & Glue):
--   1. Z_transfer_eq_IK (full Lagrange uniqueness induction on n)
--   2. rowTransfer_omega_eq_gauge & Z_transfer_omega_eq_ascents
--   3. ikRHS_spec_s_eq (exact s >= 2 specialization via det_kuperbergS_eq + det_cauchy)
--   4. ascents_eq_asm_closed_form & H4_proof (eval at 1 + ascents_ratio_of_closed_form)
-- =========================================================================

-- Drop-in module assuming Parts 1-6 are in the same namespace.

-- =========================================================================
-- Section 1: Full Proof of Z_transfer_eq_IK (Izergin-Korepin Determinant)
-- =========================================================================

theorem Z_transfer_eq_IK {K : Type*} [Field K] :
    ∀ (n : ℕ) (a : K) (U V : Fin n → K),
      (∀ i, U i ≠ 0) →
      (∀ j, V j ≠ 0) →
      Function.Injective U →
      Function.Injective V →
      (∀ i j, U i - V j ≠ 0 ∧ U i - a ^ 2 * V j ≠ 0) →
      (∀ j1 j2, j1 ≠ j2 → V j1 - a ^ 2 * V j2 ≠ 0) →
      Z_transfer n a U V = ikRHS n a U V := by
  intro n
  induction n with
  | zero =>
    intro a U V _ _ _ _ _ _
    simp only [Z_transfer, rowProd, ikRHS, ikMatrix, Matrix.one_apply, Finset.univ_eq_empty,
      Finset.prod_empty, Matrix.det_isEmpty, mul_one, div_one]
    rw [if_pos (_root_.funext fun x => Fin.elim0 x)]
  | succ m ih =>
    intro a U V hU0 hV0 hUinj hVinj hUV hVVa
    let U' : Fin m → K := fun i => U i.succ
    have hU'0 : ∀ i, U' i ≠ 0 := fun i => hU0 i.succ
    have hU'inj : Function.Injective U' := fun i1 i2 h => Fin.succ_injective _ (hUinj h)
    have hU'V : ∀ i j, U' i - V j ≠ 0 ∧ U' i - a ^ 2 * V j ≠ 0 := fun i j => hUV i.succ j
    -- Left polynomial P_L(X) = Z_transfer (m+1) (C a) (Fin.cons X (C ∘ U')) (C ∘ V)
    let PL : K[X] := Z_transfer (m + 1) (C a) (Fin.cons X (fun i => C (U' i))) (fun j => C (V j))
    have hPL_deg : PL.natDegree ≤ m := Z_transfer_natDegree_U0 m a U' V
    have hPL_eval : ∀ x : K, PL.eval x = Z_transfer (m + 1) a (Fin.cons x U') V := by
      intro x
      -- Map rowStrip / rowProd through evalRingHom x
      have hmap_strip : ∀ (r : ℕ) (p : K[X]) (Vr : Fin r → K) (hL hR : Bool) (s t : Fin r → Bool),
          (rowStrip r (C a) p (fun j => C (Vr j)) hL hR s t).eval x =
          rowStrip r a (p.eval x) Vr hL hR s t := by
        intro r
        induction r with
        | zero => intro p Vr hL hR s t; simp [rowStrip]; split_ifs <;> simp
        | succ k ihk =>
          intro p Vr hL hR s t
          simp only [rowStrip, Polynomial.eval_finsetSum, Polynomial.eval_mul]
          refine Finset.sum_congr rfl fun hM _ => ?_
          rw [ihk p (fun j => Vr j.succ) hM hR (fun j => s j.succ) (fun j => t j.succ)]
          congr 1
          cases hL <;> cases hM <;> cases s 0 <;> cases t 0 <;> simp [wt]
      have hmap_prod : ∀ (r : ℕ) (Ur : Fin r → K[X]) (s t : Fin (m + 1) → Bool),
          (rowProd (m + 1) (C a) (fun j => C (V j)) r Ur s t).eval x =
          rowProd (m + 1) a V r (fun i => (Ur i).eval x) s t := by
        intro r
        induction r with
        | zero => intro Ur s t; simp [rowProd, Matrix.one_apply]; split_ifs <;> simp
        | succ k ihk =>
          intro Ur s t
          simp only [rowProd, Matrix.mul_apply, rowTransfer, Matrix.of_apply,
            Polynomial.eval_finsetSum, Polynomial.eval_mul]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [hmap_strip, ihk]
      unfold PL Z_transfer
      rw [hmap_prod]
      congr 1
      ext i
      refine Fin.cases ?_ (fun i' => ?_) i <;> simp
    -- Right polynomial P_R(X) constructed via cleared_ik_det_props
    let P0 : Fin (m + 1) → K[X] := fun j =>
      ∏ l ∈ Finset.univ.erase j, ((X - C (V l)) * (X - C (a ^ 2 * V l)))
    let Mpoly : Matrix (Fin (m + 1)) (Fin (m + 1)) K[X] := Matrix.of fun i j =>
      Fin.cases (C ((1 - a ^ 2) * V j) * P0 j)
        (fun i' => C (((1 - a ^ 2) * V j) / ((U' i' - V j) * (U' i' - a ^ 2 * V j)))) i
    obtain ⟨hMdeg, hMzero, hMevalV⟩ := cleared_ik_det_props a U' V hU'V
    let QU : K[X] := ∏ i : Fin m, (X - C (U' i))
    have hQU_monic : QU.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
    have hQU_deg : QU.natDegree = m := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]
      simp
    have hQU_dvd : QU ∣ Mpoly.det := by
      refine Finset.prod_dvd_of_coprime ?_ (fun i _ => Polynomial.dvd_iff_isRoot.2 (hMzero i))
      intro i1 _ i2 _ hne
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.2 (sub_ne_zero.2 fun h => hne (hU'inj h)))
    obtain ⟨Rpoly, hRpoly⟩ := hQU_dvd
    have hRpoly_deg : Rpoly.natDegree ≤ m := by
      by_cases hR0 : Rpoly = 0
      · simp [hR0]
      · have hmul : (QU * Rpoly).natDegree = QU.natDegree + Rpoly.natDegree :=
          Polynomial.natDegree_mul hQU_monic.ne_zero hR0
        rw [← hRpoly, hQU_deg] at hmul
        have hMdeg' : Mpoly.det.natDegree ≤ 2 * m := hMdeg
        omega
    let C0 : K :=
      (∏ i : Fin m, ∏ j : Fin (m + 1), (U' i - V j) * (U' i - a ^ 2 * V j)) /
      ((∏ i : Fin m, ∏ j ∈ Finset.univ.filter (fun j : Fin m => i < j), (U' i - U' j)) *
       (∏ i : Fin (m + 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => i < j), (V j - V i)))
    let PR : K[X] := C C0 * Rpoly
    have hPR_deg : PR.natDegree ≤ m := (Polynomial.natDegree_C_mul_le _ _).trans hRpoly_deg
    -- Nonzero denominators for C0
    have hdenU'_ne : (∏ i : Fin m, ∏ j ∈ Finset.univ.filter (fun j : Fin m => i < j), (U' i - U' j)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j hj => ?_
      have hij : i ≠ j := ne_of_lt (Finset.mem_filter.1 hj).2
      exact sub_ne_zero.2 fun h => hij (hU'inj h)
    have hdenV_ne : (∏ i : Fin (m + 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => i < j), (V j - V i)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j hj => ?_
      have hij : i ≠ j := ne_of_lt (Finset.mem_filter.1 hj).2
      exact sub_ne_zero.2 fun h => hij (hVinj h.symm)
    -- Show PL.eval (V k) = PR.eval (V k) for all k : Fin (m + 1)
    have heval_eq : ∀ k : Fin (m + 1), PL.eval (V k) = PR.eval (V k) := by
      intro k
      -- 1. Evaluate PL at V k using Z_transfer_perm_V (move k to 0) + Z_transfer_eval_eq + IH
      let τ : Equiv.Perm (Fin (m + 1)) :=
        Equiv.ofBijective (Fin.cases k k.succAbove) (by
          refine ⟨?_, ?_⟩
          · intro x y
            refine Fin.cases ?_ (fun x' => ?_) x <;> refine Fin.cases ?_ (fun y' => ?_) y <;> intro hxy
            · rfl
            · simp only [Fin.cases_zero, Fin.cases_succ] at hxy; exact absurd hxy.symm (k.succAbove_ne y')
            · simp only [Fin.cases_zero, Fin.cases_succ] at hxy; exact absurd hxy (k.succAbove_ne x')
            · simp only [Fin.cases_succ] at hxy; exact congrArg Fin.succ (k.succAbove_right_injective hxy)
          · intro y
            by_cases hy : y = k
            · exact ⟨0, by simp [hy]⟩
            · obtain ⟨y', rfl⟩ := Fin.exists_succAbove_eq hy
              exact ⟨y'.succ, by simp⟩)
      have hτ0 : τ 0 = k := rfl
      have hτs : ∀ j : Fin m, τ j.succ = k.succAbove j := fun _ => rfl
      have hPL_k : PL.eval (V k) =
          (1 - a ^ 2) * V k *
          (∏ j : Fin m, (V k - a ^ 2 * V (k.succAbove j))) *
          (∏ i : Fin m, (U' i - a ^ 2 * V k)) *
          ikRHS m a U' (fun j => V (k.succAbove j)) := by
        rw [hPL_eval (V k)]
        have hcons_nz : ∀ i : Fin (m + 1), Fin.cons (α := fun _ => K) (V k) U' i ≠ 0 := by
          intro i; refine Fin.cases (motive := fun j => Fin.cons (α := fun _ => K) (V k) U' j ≠ 0) (hV0 k) hU'0 i
        rw [← Z_transfer_perm_V (m + 1) a (Fin.cons (α := fun _ => K) (V k) U') V hcons_nz hV0 τ]
        have h0eq : Fin.cons (α := fun _ => K) (V k) U' 0 = (V ∘ τ) 0 := by simp [hτ0]
        rw [Z_transfer_eval_eq m a (Fin.cons (α := fun _ => K) (V k) U') (V ∘ τ) h0eq]
        simp only [Function.comp_apply, Fin.cons_zero, Fin.cons_succ, hτ0, hτs]
        congr 1
        exact ih a U' (fun j => V (k.succAbove j)) hU'0 (fun j => hV0 (k.succAbove j))
          hU'inj (fun j1 j2 h => k.succAbove_right_injective (hVinj h))
          (fun i j => hU'V i (k.succAbove j))
          (fun j1 j2 h => hVVa (k.succAbove j1) (k.succAbove j2) (fun heq => h (k.succAbove_right_injective heq)))
      -- 2. Evaluate PR at V k using hRpoly, hMevalV, and vandermonde_remove_index
      have hQU_Vk : QU.eval (V k) = (-1 : K) ^ m * ∏ i : Fin m, (U' i - V k) := by
        simp only [QU, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        have hneg : ∏ i : Fin m, (V k - U' i) = ∏ i : Fin m, ((-1 : K) * (U' i - V k)) :=
          Finset.prod_congr rfl fun i _ => by ring
        rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hQU_Vk_ne : QU.eval (V k) ≠ 0 := by
        rw [hQU_Vk]
        exact mul_ne_zero (pow_ne_zero _ (by norm_num))
          (Finset.prod_ne_zero_iff.2 fun i _ => (hU'V i k).1)
      have hR_Vk : Rpoly.eval (V k) = Mpoly.det.eval (V k) / QU.eval (V k) := by
        have hev := congrArg (Polynomial.eval (V k)) hRpoly
        rw [Polynomial.eval_mul] at hev
        exact eq_div_of_mul_eq hQU_Vk_ne (by rw [mul_comm]; exact hev.symm)
      have hPR_k : PR.eval (V k) = C0 * (Mpoly.det.eval (V k) / QU.eval (V k)) := by
        simp only [PR, Polynomial.eval_mul, Polynomial.eval_C, hR_Vk]
      rw [hPL_k, hPR_k, hMevalV k, hQU_Vk]
      -- Simplify ratio of products using vandermonde_remove_index!
      have hprod_erase : (∏ l ∈ Finset.univ.erase k, ((V k - V l) * (V k - a ^ 2 * V l))) =
          (∏ l ∈ Finset.univ.erase k, (V k - V l)) * (∏ j : Fin m, (V k - a ^ 2 * V (k.succAbove j))) := by
        rw [Finset.prod_mul_distrib]
        congr 1
        symm
        refine Finset.prod_bij (fun j _ => k.succAbove j) ?_ ?_ ?_ ?_
        · intro j _; exact Finset.mem_erase.2 ⟨k.succAbove_ne j, Finset.mem_univ _⟩
        · intro j1 _ j2 _ h; exact k.succAbove_right_injective h
        · intro l hl
          obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.1 hl).1
          exact ⟨j, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      have hnum_split : (∏ i : Fin m, ∏ j : Fin (m + 1), (U' i - V j) * (U' i - a ^ 2 * V j)) =
          (∏ i : Fin m, (U' i - V k)) * (∏ i : Fin m, (U' i - a ^ 2 * V k)) *
          (∏ i : Fin m, ∏ j : Fin m, (U' i - V (k.succAbove j)) * (U' i - a ^ 2 * V (k.succAbove j))) := by
        have h1 : ∀ i : Fin m, (∏ j : Fin (m + 1), (U' i - V j) * (U' i - a ^ 2 * V j)) =
            ((U' i - V k) * (U' i - a ^ 2 * V k)) *
            (∏ j : Fin m, (U' i - V (k.succAbove j)) * (U' i - a ^ 2 * V (k.succAbove j))) := by
          intro i
          rw [← Fin.prod_univ_succAbove (fun j => (U' i - V j) * (U' i - a ^ 2 * V j)) k]
        simp_rw [h1, Finset.prod_mul_distrib]
      have hdenV'_ne : (∏ j : Fin m, ∏ j' ∈ Finset.univ.filter (fun j' : Fin m => j < j'),
          (V (k.succAbove j') - V (k.succAbove j))) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.2 fun j _ => Finset.prod_ne_zero_iff.2 fun j' hj' => ?_
        have hne : j ≠ j' := ne_of_lt (Finset.mem_filter.1 hj').2
        exact sub_ne_zero.2 fun h => hne (k.succAbove_right_injective (hVinj h.symm))
      have hvand := vandermonde_remove_index V k
      have hU'k_ne : (∏ i : Fin m, (U' i - V k)) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun i _ => (hU'V i k).1
      have hsign_ne : (-1 : K) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
      unfold ikRHS ikMatrix C0
      rw [hprod_erase, hnum_split]
      field_simp [hdenU'_ne, hdenV_ne, hdenV'_ne, hU'k_ne, hsign_ne]
      linear_combination (1 - a ^ 2) * V k * (∏ j : Fin m, (V k - a ^ 2 * V (k.succAbove j))) *
        (∏ i : Fin m, (U' i - a ^ 2 * V k)) *
        (∏ i : Fin m, ∏ j : Fin m, (U' i - V (k.succAbove j)) * (U' i - a ^ 2 * V (k.succAbove j))) *
        (Matrix.of fun (i j : Fin m) =>
          (1 - a ^ 2) * V (k.succAbove j) / ((U' i - V (k.succAbove j)) * (U' i - a ^ 2 * V (k.succAbove j)))).det *
        hvand.symm
    -- By Lagrange uniqueness, PL = PR!
    have hPL_eq_PR : PL = PR := poly_eq_of_eval_eq_fin hPL_deg hPR_deg V hVinj heval_eq
    -- Evaluate PL = PR at U 0!
    have hev0 := congrArg (Polynomial.eval (U 0)) hPL_eq_PR
    have hcons_U : Fin.cons (U 0) U' = U := by
      ext i; refine Fin.cases ?_ (fun i' => ?_) i <;> simp [U']
    rw [hPL_eval (U 0), hcons_U] at hev0
    rw [hev0]
    -- Show PR.eval (U 0) = ikRHS (m + 1) a U V
    have hQU_U0 : QU.eval (U 0) = ∏ i : Fin m, (U 0 - U' i) := by
      simp [QU, Polynomial.eval_prod]
    have hQU_U0_ne : QU.eval (U 0) ≠ 0 := by
      rw [hQU_U0]
      refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
      exact sub_ne_zero.2 fun h => Fin.succ_ne_zero i (hUinj h.symm)
    have hM_U0 : Mpoly.det.eval (U 0) =
        (∏ j : Fin (m + 1), (U 0 - V j) * (U 0 - a ^ 2 * V j)) * (ikMatrix (m + 1) a U V).det := by
      change (Polynomial.evalRingHom (U 0)) Mpoly.det = _
      rw [RingHom.map_det]
      let P0_U0 : K := ∏ j : Fin (m + 1), (U 0 - V j) * (U 0 - a ^ 2 * V j)
      have hmat : Mpoly.map (Polynomial.evalRingHom (U 0)) =
          Matrix.diagonal (Fin.cases P0_U0 (fun _ => 1)) * ikMatrix (m + 1) a U V := by
        ext i j
        refine Fin.cases ?_ (fun i' => ?_) i
        · simp only [Matrix.map_apply, Mpoly, Matrix.of_apply, Fin.cases_zero, P0,
            Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
            Polynomial.eval_sub, Polynomial.eval_X, Matrix.diagonal_mul, ikMatrix, P0_U0]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
          have h1 := (hUV 0 j).1
          have h2 := (hUV 0 j).2
          field_simp [h1, h2]
        · simp [Matrix.map_apply, Mpoly, Matrix.diagonal_mul, ikMatrix, U']
      change (Mpoly.map (Polynomial.evalRingHom (U 0))).det = _
      rw [hmat, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_succ]
      simp [P0_U0]
    have hR_U0 : Rpoly.eval (U 0) = Mpoly.det.eval (U 0) / QU.eval (U 0) := by
      have hev := congrArg (Polynomial.eval (U 0)) hRpoly
      rw [Polynomial.eval_mul] at hev
      exact eq_div_of_mul_eq hQU_U0_ne (by rw [mul_comm]; exact hev.symm)
    have hPR_U0 : PR.eval (U 0) = C0 * (Mpoly.det.eval (U 0) / QU.eval (U 0)) := by
      simp only [PR, Polynomial.eval_mul, Polynomial.eval_C, hR_U0]
    rw [hPR_U0, hM_U0, hQU_U0]
    -- Combine Fin (m + 1) products in ikRHS
    have hnum_U : (∏ i : Fin (m + 1), ∏ j : Fin (m + 1), (U i - V j) * (U i - a ^ 2 * V j)) =
        (∏ j : Fin (m + 1), (U 0 - V j) * (U 0 - a ^ 2 * V j)) *
        (∏ i : Fin m, ∏ j : Fin (m + 1), (U' i - V j) * (U' i - a ^ 2 * V j)) :=
      Fin.prod_univ_succ _
    have hden_U : (∏ i : Fin (m + 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => i < j), (U i - U j)) =
        (∏ i : Fin m, (U 0 - U' i)) *
        (∏ i : Fin m, ∏ j ∈ Finset.univ.filter (fun j : Fin m => i < j), (U' i - U' j)) := by
      rw [Fin.prod_univ_succ]
      congr 1
      · have hf : Finset.univ.filter (fun j : Fin (m + 1) => (0 : Fin (m + 1)) < j) =
            Finset.univ.map ⟨Fin.succ, Fin.succ_injective _⟩ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Function.Embedding.coeFn_mk]
          constructor
          · intro hj; obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 (ne_of_gt hj); exact ⟨k, rfl⟩
          · rintro ⟨k, rfl⟩; exact Fin.succ_pos k
        rw [hf, Finset.prod_map]; rfl
      · refine Finset.prod_congr rfl fun i _ => ?_
        have hf : Finset.univ.filter (fun j : Fin (m + 1) => i.succ < j) =
            (Finset.univ.filter (fun j : Fin m => i < j)).map ⟨Fin.succ, Fin.succ_injective _⟩ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Function.Embedding.coeFn_mk]
          constructor
          · intro hj
            have hne0 : j ≠ 0 := fun h => by subst h; exact not_lt_zero hj
            obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 hne0
            exact ⟨k, Fin.succ_lt_succ_iff.1 hj, rfl⟩
          · rintro ⟨k, hk, rfl⟩; exact Fin.succ_lt_succ_iff.2 hk
        rw [hf, Finset.prod_map]; rfl
    unfold ikRHS C0
    rw [hnum_U, hden_U]
    have hU0_prod_ne : (∏ i : Fin m, (U 0 - U' i)) ≠ 0 := by simpa [hQU_U0] using hQU_U0_ne
    have hmul_ne : (∏ i : Fin m, (U 0 - U' i)) * (∏ i : Fin m, ∏ j ∈ Finset.univ.filter (fun j : Fin m => i < j), (U' i - U' j)) *
        (∏ i : Fin (m + 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => i < j), (V j - V i)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hU0_prod_ne hdenU'_ne) hdenV_ne
    simp only [div_eq_mul_inv, _root_.mul_inv_rev]; ring

-- =========================================================================
-- Section 2: Exact 1-Row Gauge Conjugation Linking rowTransfer to transfer
-- =========================================================================

noncomputable def transferBool (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun s t => if edgeBool s t then 1 else 0

lemma rowTransfer_omega_eq_gauge (n : ℕ) :
    let D : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
      Matrix.diagonal fun s => (-1 : ℂ) ^ gaugeExp s
    rowTransfer n omegaC omegaC (fun _ => 1) =
      ((-omegaC) * (omegaC - omegaC ^ 2) ^ n) • (D * transferBool n * D) := by
  intro D
  ext s t
  simp only [rowTransfer, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.diagonal_mul, Matrix.mul_diagonal, D, transferBool]
  rw [rowStrip_eq_sum_H]
  by_cases hedge : edgeBool s t
  · simp only [hedge, ↓reduceIte, mul_one]
    obtain ⟨h0, h0L, h0R, h0ice⟩ := (hOfST_ice_iff s t).1 hedge
    rw [Finset.sum_eq_single h0]
    · simp only [h0L, h0R, and_self, ↓reduceIte]
      have hterm : ∀ j : Fin n,
          wt omegaC omegaC 1 (h0 j.castSucc) (h0 j.succ) (s j) (t j) =
          (if h0 j.castSucc = true ∧ h0 j.succ = false then -omegaC
           else if h0 j.castSucc = false ∧ h0 j.succ = true then -omegaC ^ 2
           else 1) *
          (if h0 j.succ ≠ s j then (-1 : ℂ) else 1) * (omegaC - omegaC ^ 2) := fun j => by
        rw [wt_omega_telescoping omegaC_sq_add_add_one, if_pos (h0ice j)]
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [prod_omega_step_telescoping h0 h0L h0R, prod_sign_telescoping h0 s t h0L h0R h0ice]
      ring
    · intro h _ hh
      by_cases hLR : h 0 = true ∧ h (Fin.last n) = false
      · simp only [hLR]
        -- Since h ≠ h0, ice conservation must fail at some j : Fin n!
        have hnot_ice : ¬ ∀ j : Fin n,
            (if h j.castSucc then (1 : ℤ) else 0) + (if s j then 1 else 0) =
            (if h j.succ then 1 else 0) + (if t j then 1 else 0) :=
          fun hice => hh (ice_h_unique s t h h0 hLR.1 h0L hice h0ice)
        push Not at hnot_ice
        obtain ⟨j, hj⟩ := hnot_ice
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        rw [wt_omega_telescoping omegaC_sq_add_add_one, if_neg hj]
      · simp [hLR]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [hedge, ↓reduceIte, mul_zero, zero_mul]
    refine Finset.sum_eq_zero fun h _ => ?_
    by_cases hLR : h 0 = true ∧ h (Fin.last n) = false
    · simp only [hLR]
      have hnot_ice : ¬ ∀ j : Fin n,
          (if h j.castSucc then (1 : ℤ) else 0) + (if s j then 1 else 0) =
          (if h j.succ then 1 else 0) + (if t j then 1 else 0) :=
        fun hice => hedge ((hOfST_ice_iff s t).2 ⟨h, hLR.1, hLR.2, hice⟩)
      push Not at hnot_ice
      obtain ⟨j, hj⟩ := hnot_ice
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      rw [wt_omega_telescoping omegaC_sq_add_add_one, if_neg hj]
    · simp [hLR]

lemma Z_transfer_omega_eq_transferBool (n : ℕ) :
    Z_transfer n omegaC (fun _ => omegaC) (fun _ => 1) =
    (-omegaC) ^ n * (omegaC - omegaC ^ 2) ^ (n ^ 2) *
      (transferBool n ^ n) (fun _ => false) (fun _ => true) := by
  have hpow : ∀ k : ℕ,
      rowProd n omegaC (fun _ => 1) k (fun _ => omegaC) =
      rowTransfer n omegaC omegaC (fun _ => 1) ^ k := by
    intro k
    induction k with
    | zero => simp [rowProd]
    | succ k ih => rw [rowProd, ih, pow_succ']
  let D : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
    Matrix.diagonal fun s => (-1 : ℂ) ^ gaugeExp s
  have hD2 : D * D = 1 := by
    ext s t
    simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h : s = t
    · subst h; simp [← pow_add, ← two_mul, pow_mul]
    · simp [h]
  have hconj_pow : ∀ k : ℕ, (D * transferBool n * D) ^ k = D * (transferBool n ^ k) * D := by
    intro k
    induction k with
    | zero => simp [hD2]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      calc D * transferBool n ^ k * D * (D * transferBool n * D)
          = D * transferBool n ^ k * (D * D) * transferBool n * D := by simp only [Matrix.mul_assoc]
        _ = D * (transferBool n ^ k * transferBool n) * D := by rw [hD2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hsmul_pow : ∀ (c : ℂ) (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (k : ℕ),
      (c • M) ^ k = c ^ k • M ^ k := by
    intro c M k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, smul_mul_smul_comm, ← pow_succ, ← pow_succ]
  unfold Z_transfer
  rw [hpow n, rowTransfer_omega_eq_gauge n, hsmul_pow, hconj_pow n]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul, Matrix.mul_diagonal, D]
  rw [gaugeExp_false n, pow_zero, one_mul, mul_pow, ← pow_mul, ← sq]
  obtain ⟨r, hr⟩ := gaugeExp_true_even n
  have hev : (-1 : ℂ) ^ gaugeExp (fun _ : Fin n => true) = 1 := by
    rw [hr, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [hev, mul_one]

-- =========================================================================
-- Section 3: Exact s-Exponent Identity & Polynomial Evaluation at s = 1
-- =========================================================================

-- Exponent identity in ℤ (for s ≥ 2 specialization):
-- e_num - e_den + e_col + 3 * e_cauchy_t + e_roots = ∑ i ∈ range n, 2 * i^2
lemma s_exponent_identity (n : ℕ) :
    (∑ _i : Fin n, ∑ j : Fin n, (2 * (n - 1 - j.1) : ℤ)) -
    (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
      (2 * (n : ℤ) - 1 + (i.1 : ℤ) - (j.1 : ℤ))) -
    (∑ j : Fin n, ((n - 1 - j.1 : ℕ) : ℤ)) +
    3 * (((n : ℤ) - 1) * (∑ j : Fin n, (j.1 : ℤ)) +
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        ((i.1 : ℤ) + 1 - (j.1 : ℤ)))) +
    (∑ k ∈ Finset.Ico 1 n, (((n - k : ℕ) : ℤ) - 3 * (k : ℤ) * ((n - k : ℕ) : ℤ))) =
    ∑ i ∈ Finset.range n, 2 * (i : ℤ) ^ 2 := by
  -- Evaluate each elementary sum in closed form via induction on n!
  have hsum_j : ∀ m : ℕ, 2 * (∑ j : Fin m, (j.1 : ℤ)) = (m : ℤ) * ((m : ℤ) - 1) := by
    intro m; rw [Fin.sum_univ_eq_sum_range]
    have h := Finset.sum_range_id_mul_two m
    have hz : (∑ i ∈ Finset.range m, i) * 2 = m * (m - 1) := h
    cases m with
    | zero => simp
    | succ r =>
      have : ((∑ i ∈ Finset.range (r + 1), i) * 2 : ℤ) = ((r + 1) * r : ℤ) := by exact_mod_cast hz
      push_cast at this ⊢; linarith
  have hsum_rev : ∀ m : ℕ, (∑ j : Fin m, ((m - 1 - j.1 : ℕ) : ℤ)) = ∑ j : Fin m, (j.1 : ℤ) := by
    intro m
    refine Fintype.sum_equiv Fin.revPerm (fun j => ((m - 1 - j.1 : ℕ) : ℤ)) (fun j => (j.1 : ℤ)) fun j => ?_
    simp [Fin.revPerm, Fin.val_rev]; omega
  have hsum_pairs : ∀ m : ℕ,
      6 * (∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j : Fin m => i < j), ((j.1 : ℤ) - (i.1 : ℤ))) =
      (m : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      have hlast : Finset.univ.filter (fun j : Fin (m + 1) => Fin.last m < j) = ∅ := by
        ext j; simp [not_lt.2 (Fin.le_last j)]
      rw [hlast, Finset.sum_empty, add_zero]
      have hsplit : ∀ i : Fin m,
          (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => i.castSucc < j), ((j.1 : ℤ) - (i.1 : ℤ))) =
          (∑ j ∈ Finset.univ.filter (fun j : Fin m => i < j), ((j.1 : ℤ) - (i.1 : ℤ))) + ((m : ℤ) - (i.1 : ℤ)) := by
        intro i
        have hmem : Fin.last m ∈ Finset.univ.filter (fun j : Fin (m + 1) => i.castSucc < j) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.castSucc_lt_last i⟩
        rw [← Finset.add_sum_erase _ _ hmem, add_comm]
        congr 1
        symm
        refine Finset.sum_bij (fun (j : Fin m) _ => j.castSucc) ?_ ?_ ?_ ?_
        · intro j hj
          exact Finset.mem_erase.2 ⟨Fin.castSucc_ne_last j,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.castSucc_lt_castSucc_iff.2 (Finset.mem_filter.1 hj).2⟩⟩
        · intro j1 _ j2 _ h; exact Fin.castSucc_inj.1 h
        · intro j hj
          obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 (Finset.mem_erase.1 hj).1
          exact ⟨j', Finset.mem_filter.2 ⟨Finset.mem_univ _,
            Fin.castSucc_lt_castSucc_iff.1 (Finset.mem_filter.1 (Finset.mem_erase.1 hj).2).2⟩, rfl⟩
        · intro _ _; rfl
      simp only [Fin.val_castSucc]
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib]
      have htail_sum : (∑ i : Fin m, ((m : ℤ) - (i.1 : ℤ))) = (m : ℤ) * (m : ℤ) - ∑ i : Fin m, (i.1 : ℤ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [htail_sum]
      have hj := hsum_j m
      push_cast at ih hj ⊢
      nlinarith [ih, hj]
  have hsum_card_pairs : ∀ m : ℕ,
      2 * (∑ i : Fin m, ((Finset.univ.filter (fun j : Fin m => i < j)).card : ℤ)) =
      (m : ℤ) * ((m : ℤ) - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      have hlast : Finset.univ.filter (fun j : Fin (m + 1) => Fin.last m < j) = ∅ := by
        ext j; simp [not_lt.2 (Fin.le_last j)]
      rw [hlast, Finset.card_empty, Nat.cast_zero, add_zero]
      have hcard : ∀ i : Fin m,
          ((Finset.univ.filter (fun j : Fin (m + 1) => i.castSucc < j)).card : ℤ) =
          ((Finset.univ.filter (fun j : Fin m => i < j)).card : ℤ) + 1 := by
        intro i
        have hmem : Fin.last m ∈ Finset.univ.filter (fun j : Fin (m + 1) => i.castSucc < j) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.castSucc_lt_last i⟩
        rw [← Finset.card_erase_add_one hmem]
        push_cast; norm_cast; congr 1
        symm
        refine Finset.card_bij (fun (j : Fin m) _ => j.castSucc) ?_ ?_ ?_
        · intro j hj
          exact Finset.mem_erase.2 ⟨Fin.castSucc_ne_last j,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.castSucc_lt_castSucc_iff.2 (Finset.mem_filter.1 hj).2⟩⟩
        · intro j1 _ j2 _ h; exact Fin.castSucc_inj.1 h
        · intro j hj
          obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 (Finset.mem_erase.1 hj).1
          exact ⟨j', Finset.mem_filter.2 ⟨Finset.mem_univ _,
            Fin.castSucc_lt_castSucc_iff.1 (Finset.mem_filter.1 (Finset.mem_erase.1 hj).2).2⟩, rfl⟩
      simp_rw [hcard, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
      push_cast at ih ⊢; linarith
  have hsum_sq : ∀ m : ℕ, 6 * (∑ i ∈ Finset.range m, (i : ℤ) ^ 2) =
      (m : ℤ) * ((m : ℤ) - 1) * (2 * (m : ℤ) - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast; ring
  have hsum_Ico1 : ∀ m : ℕ, 2 * (∑ k ∈ Finset.Ico 1 m, ((m - k : ℕ) : ℤ)) = (m : ℤ) * ((m : ℤ) - 1) := by
    intro m
    cases m with
    | zero => simp
    | succ r =>
      have hbij : (∑ k ∈ Finset.Ico 1 (r + 1), ((r + 1 - k : ℕ) : ℤ)) = ∑ j : Fin (r + 1), (j.1 : ℤ) := by
        rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, Nat.cast_zero, zero_add]
        refine Finset.sum_bij (fun k hk => ⟨r - k, by have := Finset.mem_Ico.1 hk; omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro k1 h1 k2 h2 heq
          have a1 := Finset.mem_Ico.1 h1; have a2 := Finset.mem_Ico.1 h2
          have hv := congrArg Fin.val heq; simp at hv; omega
        · intro j _; refine ⟨r - j.1, Finset.mem_Ico.2 ⟨by omega, by omega⟩, Fin.ext (by simp; omega)⟩
        · intro k hk; have a1 := Finset.mem_Ico.1 hk; simp; omega
      rw [hbij]; exact hsum_j (r + 1)
  have hsum_Ico2 : ∀ m : ℕ,
      6 * (∑ k ∈ Finset.Ico 1 m, (k : ℤ) * ((m - k : ℕ) : ℤ)) =
      (m : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ r ih =>
      cases r with
      | zero => simp
      | succ q =>
        rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ q + 1), show q + 1 + 1 - (q + 1) = 1 by omega, Nat.cast_one, mul_one]
        have hstep : (∑ k ∈ Finset.Ico 1 (q + 1), (k : ℤ) * ((q + 2 - k : ℕ) : ℤ)) =
            (∑ k ∈ Finset.Ico 1 (q + 1), (k : ℤ) * ((q + 1 - k : ℕ) : ℤ)) +
            (∑ k ∈ Finset.Ico 1 (q + 1), (k : ℤ)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk' := Finset.mem_Ico.1 hk
          have hsub : ((q + 2 - k : ℕ) : ℤ) = ((q + 1 - k : ℕ) : ℤ) + 1 := by omega
          rw [hsub]; ring
        have hlin : 2 * (∑ k ∈ Finset.Ico 1 (q + 1), (k : ℤ)) = ((q + 1 : ℕ) : ℤ) * (((q + 1 : ℕ) : ℤ) - 1) := by
          have h1 := hsum_j (q + 1)
          rw [Fin.sum_univ_eq_sum_range, Finset.sum_range_eq_add_Ico _ (by omega : 1 ≤ q + 1)] at h1
          simpa using h1
        rw [hstep, mul_add, mul_add, ih]
        push_cast at hlin ⊢
        linarith
  -- Now reduce all 5 terms on LHS to polynomials in n and close by linarith!
  have h1 : (∑ _i : Fin n, ∑ j : Fin n, (2 * (n - 1 - j.1) : ℤ)) =
      2 * (n : ℤ) * (∑ j : Fin n, (j.1 : ℤ)) := by
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmul : (∑ j : Fin n, (2 * ((n - 1 - j.1 : ℕ) : ℤ))) =
        2 * ∑ j : Fin n, ((n - 1 - j.1 : ℕ) : ℤ) := by rw [← Finset.mul_sum]
    have hcast : (∑ j : Fin n, (2 * (n - 1 - j.1) : ℤ)) = ∑ j : Fin n, (2 * ((n - 1 - j.1 : ℕ) : ℤ)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : j.1 ≤ n - 1 := by omega
      omega
    rw [hcast, hmul, hsum_rev n]; ring
  have h2 : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        (2 * (n : ℤ) - 1 + (i.1 : ℤ) - (j.1 : ℤ))) =
      (2 * (n : ℤ) - 1) * (∑ i : Fin n, ((Finset.univ.filter (fun j : Fin n => i < j)).card : ℤ)) -
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), ((j.1 : ℤ) - (i.1 : ℤ))) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsplit : (∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          (2 * (n : ℤ) - 1 + (i.1 : ℤ) - (j.1 : ℤ))) =
        (∑ _j ∈ Finset.univ.filter (fun j : Fin n => i < j), (2 * (n : ℤ) - 1)) -
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), ((j.1 : ℤ) - (i.1 : ℤ))) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have h3 : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        ((i.1 : ℤ) + 1 - (j.1 : ℤ))) =
      (∑ i : Fin n, ((Finset.univ.filter (fun j : Fin n => i < j)).card : ℤ)) -
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), ((j.1 : ℤ) - (i.1 : ℤ))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsplit : (∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), ((i.1 : ℤ) + 1 - (j.1 : ℤ))) =
        (∑ _j ∈ Finset.univ.filter (fun j : Fin n => i < j), (1 : ℤ)) -
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), ((j.1 : ℤ) - (i.1 : ℤ))) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h4 : (∑ k ∈ Finset.Ico 1 n, (((n - k : ℕ) : ℤ) - 3 * (k : ℤ) * ((n - k : ℕ) : ℤ))) =
      (∑ k ∈ Finset.Ico 1 n, ((n - k : ℕ) : ℤ)) -
      3 * (∑ k ∈ Finset.Ico 1 n, (k : ℤ) * ((n - k : ℕ) : ℤ)) := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ => by ring
  have h5 : (∑ i ∈ Finset.range n, 2 * (i : ℤ) ^ 2) = 2 * ∑ i ∈ Finset.range n, (i : ℤ) ^ 2 := by
    rw [← Finset.mul_sum]
  rw [h1, h2, h3, h4, h5, hsum_rev n]
  have a1 := hsum_j n
  have a2 := hsum_pairs n
  have a3 := hsum_card_pairs n
  have a4 := hsum_sq n
  have a5 := hsum_Ico1 n
  have a6 := hsum_Ico2 n
  nlinarith [a1, a2, a3, a4, a5, a6]

-- =========================================================================
-- Part 8 for mo-256498.R2.H4 & R3.H3:
--   1. transferBool_eq_transfer (Finset <-> (Fin n -> Bool) equivalence)
--   2. ikRHS_spec_s_eq (exact specialization at s >= 2)
--   3. ascents_closed_form & H4_proof (eval at 1 + ratio)
--   4. R3_H3_final_glue (bsum = ascents -> Nat.card = Nat.card -> Nonempty Equiv)
-- =========================================================================

-- Drop-in module assuming Parts 1-7 are in the same namespace.

-- =========================================================================
-- Section 1: Equivalence between transferBool (on Fin n -> Bool) and transfer (on Finset (Fin n))
-- =========================================================================

def boolFinsetEquiv (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun s := Finset.univ.filter (fun j : Fin n => s j = true)
  invFun S := fun j => decide (j ∈ S)
  left_inv s := by
    funext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases s j <;> simp
  right_inv S := by
    ext j
    simp

lemma edgeBool_iff_edge {n : ℕ} (s t : Fin n → Bool) :
    edgeBool s t ↔
    ((boolFinsetEquiv n t).card = (boolFinsetEquiv n s).card + 1 ∧
     ∀ k : Fin n,
       ((boolFinsetEquiv n t).filter (· ≤ k)).card = ((boolFinsetEquiv n s).filter (· ≤ k)).card ∨
       ((boolFinsetEquiv n t).filter (· ≤ k)).card = ((boolFinsetEquiv n s).filter (· ≤ k)).card + 1) := by
  unfold edgeBool boolFinsetEquiv
  simp only [Equiv.coe_fn_mk]
  have hfilt : ∀ (u : Fin n → Bool) (k : Fin n),
      (Finset.univ.filter (fun j : Fin n => u j = true)).filter (· ≤ k) =
      Finset.univ.filter (fun j : Fin n => j ≤ k ∧ u j = true) := by
    intro u k; ext j; simp [and_comm]
  simp_rw [hfilt]

lemma transferBool_pow_eq_ascents (n : ℕ) :
    let edge {m : ℕ} (S T : Finset (Fin m)) : Prop :=
      T.card = S.card + 1 ∧ ∀ j : Fin m, (T.filter (· ≤ j)).card =
        (S.filter (· ≤ j)).card ∨ (T.filter (· ≤ j)).card = (S.filter (· ≤ j)).card + 1
    let transfer (m : ℕ) : Matrix (Finset (Fin m)) (Finset (Fin m)) ℕ :=
      Matrix.of fun S T => if edge S T then 1 else 0
    (transferBool n ^ n) (fun _ => false) (fun _ => true) = (((transfer n ^ n) ∅ Finset.univ : ℕ) : ℂ) := by
  intro edge transfer
  let e := boolFinsetEquiv n
  have hmat : transferBool n = ((transfer n).map (Nat.castRingHom ℂ)).submatrix e e := by
    ext s t
    simp only [transferBool, transfer, Matrix.of_apply, Matrix.submatrix_apply, Matrix.map_apply]
    rw [edgeBool_iff_edge]
    split_ifs <;> simp
  have hsub_pow : ∀ k : ℕ, (transferBool n ^ k) =
      (((transfer n ^ k).map (Nat.castRingHom ℂ)).submatrix e e) := by
    intro k
    induction k with
    | zero =>
      ext s t
      simp [Matrix.one_apply, e.injective.eq_iff]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih, hmat]
      ext s t
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.map_apply, map_sum, map_mul]
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [hsub_pow n]
  have hfalse : e (fun _ => false) = ∅ := by ext j; simp [e, boolFinsetEquiv]
  have htrue : e (fun _ => true) = Finset.univ := by ext j; simp [e, boolFinsetEquiv]
  simp [Matrix.submatrix_apply, hfalse, htrue]

-- =========================================================================
-- Section 2: Specialization at Integer s >= 2 -> Exact Polynomial Identity
-- =========================================================================

-- Helper: single (i, j) factor of numerator at U_i = ω * s^(n+i), V_j = s^(n-1-j)
lemma spec_num_factor {s : ℂ} (_hs_ne : s ≠ 0) {n : ℕ} (i j : Fin n)
    (hden : s ^ (i.1 + j.1 + 1) - 1 ≠ 0) :
    (omegaC * s ^ (n + i.1) - s ^ (n - 1 - j.1)) *
      (omegaC * s ^ (n + i.1) - omegaC ^ 2 * s ^ (n - 1 - j.1)) =
    omegaC ^ 2 * s ^ (2 * (n - 1 - j.1)) *
      ((s ^ (3 * (i.1 + j.1 + 1)) - 1) / (s ^ (i.1 + j.1 + 1) - 1)) := by
  have hpow : s ^ (n + i.1) = s ^ (n - 1 - j.1) * s ^ (i.1 + j.1 + 1) := by
    rw [← pow_add]; congr 1; omega
  have hcube : s ^ (3 * (i.1 + j.1 + 1)) - 1 =
      (s ^ (i.1 + j.1 + 1) - 1) * ((s ^ (i.1 + j.1 + 1)) ^ 2 + s ^ (i.1 + j.1 + 1) + 1) := by
    rw [mul_comm 3, pow_mul]; ring
  rw [hpow, hcube, mul_div_cancel_left₀ _ hden]
  have h2 : s ^ (2 * (n - 1 - j.1)) = (s ^ (n - 1 - j.1)) ^ 2 := by rw [mul_comm, pow_mul]
  rw [h2]
  have hw := omegaC_sq_add_add_one
  calc (omegaC * (s ^ (n - 1 - j.1) * s ^ (i.1 + j.1 + 1)) - s ^ (n - 1 - j.1)) *
        (omegaC * (s ^ (n - 1 - j.1) * s ^ (i.1 + j.1 + 1)) - omegaC ^ 2 * s ^ (n - 1 - j.1))
      = (s ^ (n - 1 - j.1)) ^ 2 * (omegaC ^ 2 * (s ^ (i.1 + j.1 + 1)) ^ 2 -
          (omegaC ^ 3 + omegaC) * s ^ (i.1 + j.1 + 1) + omegaC ^ 2) := by ring
    _ = omegaC ^ 2 * (s ^ (n - 1 - j.1)) ^ 2 * ((s ^ (i.1 + j.1 + 1)) ^ 2 + s ^ (i.1 + j.1 + 1) + 1) := by
          rw [omegaC_cube]
          linear_combination -(s ^ (n - 1 - j.1)) ^ 2 * s ^ (i.1 + j.1 + 1) * hw

-- Helper: single (i < j) factor of denominator at U_i = ω * s^(n+i), V_j = s^(n-1-j)
lemma spec_den_factor {s : ℂ} {n : ℕ} {i j : Fin n} (hij : i < j) :
    (omegaC * s ^ (n + i.1) - omegaC * s ^ (n + j.1)) *
      (s ^ (n - 1 - j.1) - s ^ (n - 1 - i.1)) =
    omegaC * s ^ (2 * n - 1 + i.1 - j.1) * (s ^ (j.1 - i.1) - 1) ^ 2 := by
  have h1 : s ^ (n + j.1) = s ^ (n + i.1) * s ^ (j.1 - i.1) := by
    rw [← pow_add]; congr 1; omega
  have h2 : s ^ (n - 1 - i.1) = s ^ (n - 1 - j.1) * s ^ (j.1 - i.1) := by
    rw [← pow_add]; congr 1; omega
  have h3 : s ^ (n + i.1) * s ^ (n - 1 - j.1) = s ^ (2 * n - 1 + i.1 - j.1) := by
    rw [← pow_add]; congr 1; omega
  rw [h1, h2]
  calc (omegaC * s ^ (n + i.1) - omegaC * (s ^ (n + i.1) * s ^ (j.1 - i.1))) *
        (s ^ (n - 1 - j.1) - s ^ (n - 1 - j.1) * s ^ (j.1 - i.1))
      = omegaC * (s ^ (n + i.1) * s ^ (n - 1 - j.1)) * (s ^ (j.1 - i.1) - 1) ^ 2 := by ring
    _ = omegaC * s ^ (2 * n - 1 + i.1 - j.1) * (s ^ (j.1 - i.1) - 1) ^ 2 := by rw [h3]

-- Helper: Cauchy determinant det_{i,j} (1 / (t^(i+j+1) - 1)) in closed form
lemma det_cauchy_geom {K : Type*} [Field K] {n : ℕ} {t : K}
    (ht : t ≠ 0) (ht_ne1 : ∀ m : ℕ, 1 ≤ m → t ^ m - 1 ≠ 0) :
    (Matrix.of fun i j : Fin n => (t ^ (i.1 + j.1 + 1) - 1)⁻¹).det =
    t ^ ((n : ℤ) * (∑ j : Fin n, (j.1 : ℤ)) - (∑ j : Fin n, (j.1 : ℤ)) +
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), ((i.1 : ℤ) + 1 - (j.1 : ℤ)))) *
    (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (t ^ (j.1 - i.1) - 1) ^ 2) /
    (∏ i : Fin n, ∏ j : Fin n, (t ^ (i.1 + j.1 + 1) - 1)) := by
  let a : Fin n → K := fun i => t ^ (i.1 + 1)
  let b : Fin n → K := fun j => (t ^ j.1)⁻¹
  have hne : ∀ i j : Fin n, a i - b j ≠ 0 := by
    intro i j
    have heq : a i - b j = (t ^ j.1)⁻¹ * (t ^ (i.1 + j.1 + 1) - 1) := by
      simp only [a, b]
      have hpow : t ^ (i.1 + j.1 + 1) = t ^ j.1 * t ^ (i.1 + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]; field_simp [pow_ne_zero j.1 ht]
    rw [heq]
    exact mul_ne_zero (inv_ne_zero (pow_ne_zero j.1 ht)) (ht_ne1 _ (by omega))
  have hmat : (Matrix.of fun i j : Fin n => (t ^ (i.1 + j.1 + 1) - 1)⁻¹) =
      (Matrix.of fun i j : Fin n => (a i - b j)⁻¹) * Matrix.diagonal (fun j : Fin n => (t ^ j.1)⁻¹) := by
    ext i j
    simp only [Matrix.mul_diagonal, Matrix.of_apply, a, b]
    have hpow : t ^ (i.1 + j.1 + 1) = t ^ j.1 * t ^ (i.1 + 1) := by
      rw [← pow_add]; congr 1; omega
    have h1 := ht_ne1 (i.1 + j.1 + 1) (by omega)
    have h2 : t ^ j.1 ≠ 0 := pow_ne_zero j.1 ht
    have h3 : t ^ (i.1 + 1) - (t ^ j.1)⁻¹ ≠ 0 := hne i j
    rw [hpow] at h1 ⊢
    field_simp [h1, h2, h3]
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal, det_cauchy n a b hne]
  -- Simplify (a j - a i)*(b i - b j) = t^(i+1-j) * (t^(j-i) - 1)^2 and a i - b j = t^(-j)*(t^(i+j+1) - 1)
  have hnum : (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (a j - a i) * (b i - b j)) =
      (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), t ^ ((i.1 : ℤ) + 1 - (j.1 : ℤ))) *
      (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (t ^ (j.1 - i.1) - 1) ^ 2) := by
    simp_rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j hj => ?_
    have hij : i.1 < j.1 := (Finset.mem_filter.1 hj).2
    simp only [a, b]
    have h1 : t ^ (j.1 + 1) - t ^ (i.1 + 1) = t ^ (i.1 + 1) * (t ^ (j.1 - i.1) - 1) := by
      have : j.1 + 1 = (i.1 + 1) + (j.1 - i.1) := by omega
      rw [this, pow_add]; ring
    have h2 : (t ^ i.1)⁻¹ - (t ^ j.1)⁻¹ = (t ^ j.1)⁻¹ * (t ^ (j.1 - i.1) - 1) := by
      have : j.1 = i.1 + (j.1 - i.1) := by omega
      conv_lhs => rw [this, pow_add]
      field_simp [pow_ne_zero i.1 ht, pow_ne_zero (j.1 - i.1) ht]
      rw [← pow_add, ← this]; ring
    have h3 : t ^ (i.1 + 1) * (t ^ j.1)⁻¹ = t ^ ((i.1 : ℤ) + 1 - (j.1 : ℤ)) := by
      rw [zpow_sub₀ ht, zpow_add₀ ht, zpow_natCast, zpow_one, zpow_natCast, div_eq_mul_inv, pow_succ]
    rw [h1, h2]
    calc t ^ (i.1 + 1) * (t ^ (j.1 - i.1) - 1) * ((t ^ j.1)⁻¹ * (t ^ (j.1 - i.1) - 1))
        = (t ^ (i.1 + 1) * (t ^ j.1)⁻¹) * (t ^ (j.1 - i.1) - 1) ^ 2 := by ring
      _ = t ^ ((i.1 : ℤ) + 1 - (j.1 : ℤ)) * (t ^ (j.1 - i.1) - 1) ^ 2 := by rw [h3]
  have hden : (∏ i : Fin n, ∏ j : Fin n, (a i - b j)) =
      (∏ _i : Fin n, ∏ j : Fin n, (t ^ j.1)⁻¹) *
      (∏ i : Fin n, ∏ j : Fin n, (t ^ (i.1 + j.1 + 1) - 1)) := by
    simp_rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    simp only [a, b]
    have hpow : t ^ (i.1 + j.1 + 1) = t ^ j.1 * t ^ (i.1 + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]; field_simp [pow_ne_zero j.1 ht]
  rw [hnum, hden]
  -- Collect all zpow factors of t
  have hz1 : (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), t ^ ((i.1 : ℤ) + 1 - (j.1 : ℤ))) =
      t ^ (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), ((i.1 : ℤ) + 1 - (j.1 : ℤ))) := by
    simp_rw [← prod_zpow_eq_zpow_sum _ _ ht]
  have hz2 : (∏ j : Fin n, (t ^ j.1)⁻¹) = t ^ (-(∑ j : Fin n, (j.1 : ℤ))) := by
    have h : ∀ j : Fin n, (t ^ j.1)⁻¹ = t ^ (-(j.1 : ℤ)) := fun j => by rw [_root_.zpow_neg, zpow_natCast]
    simp_rw [h, prod_zpow_eq_zpow_sum _ _ ht, Finset.sum_neg_distrib]
  have hz3 : (∏ _i : Fin n, ∏ j : Fin n, (t ^ j.1)⁻¹) = t ^ (-((n : ℤ) * ∑ j : Fin n, (j.1 : ℤ))) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hz2, ← zpow_natCast, ← _root_.zpow_mul]
    congr 1; ring
  rw [hz1, hz3, hz2]
  have hne_d : (∏ i : Fin n, ∏ j : Fin n, (t ^ (i.1 + j.1 + 1) - 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ => ht_ne1 _ (by omega)
  have hne_z := zpow_ne_zero (-((n : ℤ) * ∑ j : Fin n, (j.1 : ℤ))) ht
  have hz_comb : t ^ (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), ((i.1 : ℤ) + 1 - (j.1 : ℤ))) *
      t ^ (-(∑ j : Fin n, (j.1 : ℤ))) / t ^ (-((n : ℤ) * ∑ j : Fin n, (j.1 : ℤ))) =
      t ^ ((n : ℤ) * (∑ j : Fin n, (j.1 : ℤ)) - (∑ j : Fin n, (j.1 : ℤ)) +
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), ((i.1 : ℤ) + 1 - (j.1 : ℤ)))) := by
    rw [← zpow_add₀ ht, ← zpow_sub₀ ht]; congr 1; ring
  calc t ^ (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), ((i.1 : ℤ) + 1 - (j.1 : ℤ))) *
        (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (t ^ (j.1 - i.1) - 1) ^ 2) /
        (t ^ (-((n : ℤ) * ∑ j : Fin n, (j.1 : ℤ))) * ∏ i : Fin n, ∏ j : Fin n, (t ^ (i.1 + j.1 + 1) - 1)) *
        t ^ (-(∑ j : Fin n, (j.1 : ℤ)))
      = (t ^ (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), ((i.1 : ℤ) + 1 - (j.1 : ℤ))) *
          t ^ (-(∑ j : Fin n, (j.1 : ℤ))) / t ^ (-((n : ℤ) * ∑ j : Fin n, (j.1 : ℤ)))) *
        (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (t ^ (j.1 - i.1) - 1) ^ 2) /
        (∏ i : Fin n, ∏ j : Fin n, (t ^ (i.1 + j.1 + 1) - 1)) := by field_simp [hne_d, hne_z]
    _ = _ := by rw [hz_comb]

-- Main polynomial identity at all integers s ≥ 2, then eval at 1 => ascents_closed_form!
private lemma card_lt_pairs_eq (k : ℕ) :
    ∑ i : Fin k, (Finset.univ.filter (fun j : Fin k => i < j)).card = k * (k - 1) / 2 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hlast : Finset.univ.filter (fun j : Fin (m + 1) => Fin.last m < j) = ∅ := by
      ext j; simp [not_lt.2 (Fin.le_last j)]
    rw [hlast, Finset.card_empty, add_zero]
    have hstep : ∀ i : Fin m,
        (Finset.univ.filter (fun j : Fin (m + 1) => i.castSucc < j)).card =
        (Finset.univ.filter (fun j : Fin m => i < j)).card + 1 := by
      intro i
      have hmem : Fin.last m ∈ Finset.univ.filter (fun j : Fin (m + 1) => i.castSucc < j) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.castSucc_lt_last i⟩
      rw [← Finset.card_erase_add_one hmem]
      congr 1
      symm
      refine Finset.card_bij (fun (j : Fin m) _ => j.castSucc) ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_erase.2 ⟨Fin.castSucc_ne_last j,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.castSucc_lt_castSucc_iff.2 (Finset.mem_filter.1 hj).2⟩⟩
      · intro j1 _ j2 _ h; exact Fin.castSucc_inj.1 h
      · intro j hj
        obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 (Finset.mem_erase.1 hj).1
        exact ⟨j', Finset.mem_filter.2 ⟨Finset.mem_univ _,
          Fin.castSucc_lt_castSucc_iff.1 (Finset.mem_filter.1 (Finset.mem_erase.1 hj).2).2⟩, rfl⟩
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, ih]
    cases m with
    | zero => simp
    | succ r =>
      have h1 : 2 * ((r + 1) * r / 2) = (r + 1) * r :=
        Nat.mul_div_cancel' (Nat.even_iff.1 (Nat.even_mul_pred_self (r + 1)) |> Nat.dvd_of_mod_eq_zero)
      have h2 : 2 * ((r + 2) * (r + 1) / 2) = (r + 2) * (r + 1) :=
        Nat.mul_div_cancel' (Nat.even_iff.1 (Nat.even_mul_pred_self (r + 2)) |> Nat.dvd_of_mod_eq_zero)
      simp only [Nat.add_sub_cancel] at h1 h2 ⊢
      rw [show r + 1 + 1 = r + 2 by omega]
      nlinarith

theorem ascents_closed_form (n : ℕ) :
    let edge {m : ℕ} (S T : Finset (Fin m)) : Prop :=
      T.card = S.card + 1 ∧ ∀ j : Fin m, (T.filter (· ≤ j)).card =
        (S.filter (· ≤ j)).card ∨ (T.filter (· ≤ j)).card = (S.filter (· ≤ j)).card + 1
    let transfer (m : ℕ) : Matrix (Finset (Fin m)) (Finset (Fin m)) ℕ :=
      Matrix.of fun S T => if edge S T then 1 else 0
    ((transfer n ^ n) ∅ Finset.univ) * (∏ i ∈ Finset.range n, (n + i).factorial) =
      ∏ i ∈ Finset.range n, (3 * i + 1).factorial := by
  intro edge transfer
  -- Define LHS_poly and RHS_poly in ℂ[X]
  let LHS_poly : ℂ[X] :=
    Z_transfer n (C omegaC) (fun i => C omegaC * X ^ (n + i.1)) (fun j => X ^ (n - 1 - j.1)) *
    (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (3 * qIntPoly (j.1 - i.1))) *
    (∏ i ∈ Finset.range n, ∏ r ∈ Finset.Icc 1 (n + i), qIntPoly r)
  let RHS_poly : ℂ[X] :=
    C ((-omegaC) ^ n * (omegaC - omegaC ^ 2) ^ (n ^ 2)) *
    X ^ (∑ i ∈ Finset.range n, 2 * i ^ 2) *
    (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), qIntPoly (3 * (j.1 - i.1))) *
    (∏ i ∈ Finset.range n, ∏ r ∈ Finset.Icc 1 (3 * i + 1), qIntPoly r)
  -- Helper: evaluating Z_transfer polynomial at any z : ℂ
  have hZ_eval : ∀ z : ℂ,
      (Z_transfer n (C omegaC) (fun i => C omegaC * X ^ (n + i.1)) (fun j => X ^ (n - 1 - j.1))).eval z =
      Z_transfer n omegaC (fun i => omegaC * z ^ (n + i.1)) (fun j => z ^ (n - 1 - j.1)) := by
    intro z
    have hmap_strip : ∀ (r : ℕ) (p : ℂ[X]) (Vr : Fin r → ℂ[X]) (hL hR : Bool) (s t : Fin r → Bool),
        (rowStrip r (C omegaC) p Vr hL hR s t).eval z =
        rowStrip r omegaC (p.eval z) (fun j => (Vr j).eval z) hL hR s t := by
      intro r
      induction r with
      | zero => intro p Vr hL hR s t; simp [rowStrip]; split_ifs <;> simp
      | succ k ihk =>
        intro p Vr hL hR s t
        simp only [rowStrip, Polynomial.eval_finsetSum, Polynomial.eval_mul]
        refine Finset.sum_congr rfl fun hM _ => ?_
        rw [ihk p (fun j => Vr j.succ) hM hR (fun j => s j.succ) (fun j => t j.succ)]
        congr 1
        cases hL <;> cases hM <;> cases s 0 <;> cases t 0 <;> simp [wt]
    have hmap_prod : ∀ (r : ℕ) (Ur : Fin r → ℂ[X]) (Vr : Fin n → ℂ[X]) (s t : Fin n → Bool),
        (rowProd n (C omegaC) Vr r Ur s t).eval z =
        rowProd n omegaC (fun j => (Vr j).eval z) r (fun i => (Ur i).eval z) s t := by
      intro r
      induction r with
      | zero => intro Ur Vr s t; simp [rowProd, Matrix.one_apply]; split_ifs <;> simp
      | succ k ihk =>
        intro Ur Vr s t
        simp only [rowProd, Matrix.mul_apply, rowTransfer, Matrix.of_apply,
          Polynomial.eval_finsetSum, Polynomial.eval_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [hmap_strip, ihk]
    unfold Z_transfer
    rw [hmap_prod]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  -- Prove LHS_poly.eval (s : ℂ) = RHS_poly.eval (s : ℂ) for every natural s ≥ 2
  have heq_ge2 : ∀ s : ℕ, 2 ≤ s → LHS_poly.eval (s : ℂ) = RHS_poly.eval (s : ℂ) := by
    intro s hs2
    set sC : ℂ := (s : ℂ)
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    have hs_ne0 : sC ≠ 0 := by show (s : ℂ) ≠ 0; exact_mod_cast (by omega : s ≠ 0)
    have hs_ne1 : sC ≠ 1 := by show (s : ℂ) ≠ 1; exact_mod_cast (by omega : s ≠ 1)
    have hs_pow_ne1 : ∀ m : ℕ, 1 ≤ m → sC ^ m - 1 ≠ 0 := by
      intro m hm
      have hnat : 1 < s ^ m := one_lt_pow₀ (by omega) (by omega)
      have hne : (s ^ m : ℂ) ≠ 1 := by exact_mod_cast hnat.ne'
      exact sub_ne_zero.2 hne
    let U : Fin n → ℂ := fun i => omegaC * sC ^ (n + i.1)
    let V : Fin n → ℂ := fun j => sC ^ (n - 1 - j.1)
    -- Verify the 6 hypotheses of Z_transfer_eq_IK via ray separation
    have hU0 : ∀ i, U i ≠ 0 := fun i => mul_ne_zero omegaC_ne_zero (pow_ne_zero _ hs_ne0)
    have hV0 : ∀ j, V j ≠ 0 := fun j => pow_ne_zero _ hs_ne0
    have hUinj : Function.Injective U := by
      intro i1 i2 h
      have hp : sC ^ (n + i1.1) = sC ^ (n + i2.1) := mul_left_cancel₀ omegaC_ne_zero h
      have hnat : s ^ (n + i1.1) = s ^ (n + i2.1) := by
        have h' : ((s ^ (n + i1.1) : ℕ) : ℂ) = ((s ^ (n + i2.1) : ℕ) : ℂ) := by simpa [sC] using hp
        exact_mod_cast h'
      have heq := Nat.pow_right_injective (by omega : 2 ≤ s) hnat
      exact Fin.ext (by omega)
    have hVinj : Function.Injective V := by
      intro j1 j2 h
      have hnat : s ^ (n - 1 - j1.1) = s ^ (n - 1 - j2.1) := by
        have h' : ((s ^ (n - 1 - j1.1) : ℕ) : ℂ) = ((s ^ (n - 1 - j2.1) : ℕ) : ℂ) := by simpa [V, sC] using h
        exact_mod_cast h'
      have heq := Nat.pow_right_injective (by omega : 2 ≤ s) hnat
      exact Fin.ext (by omega)
    have hUV : ∀ i j, U i - V j ≠ 0 ∧ U i - omegaC ^ 2 * V j ≠ 0 := by
      intro i j
      constructor
      · refine sub_ne_zero.2 ?_
        have h1 : U i = (((s : ℝ) ^ (n + i.1) : ℝ) : ℂ) * omegaC := by simp [U, sC, mul_comm]
        have h2 : V j = (((s : ℝ) ^ (n - 1 - j.1) : ℝ) : ℂ) := by simp [V, sC]
        rw [h1, h2]
        exact ray_sep_omega_real (pow_pos hs_pos _) (pow_pos hs_pos _)
      · refine sub_ne_zero.2 ?_
        have h1 : U i = (((s : ℝ) ^ (n + i.1) : ℝ) : ℂ) * omegaC := by simp [U, sC, mul_comm]
        have h2 : omegaC ^ 2 * V j = (((s : ℝ) ^ (n - 1 - j.1) : ℝ) : ℂ) * omegaC ^ 2 := by
          simp [V, sC, mul_comm]
        rw [h1, h2]
        exact ray_sep_omega_sq (pow_pos hs_pos _) (pow_pos hs_pos _)
    have hVVa : ∀ j1 j2, j1 ≠ j2 → V j1 - omegaC ^ 2 * V j2 ≠ 0 := by
      intro j1 j2 _
      refine sub_ne_zero.2 ?_
      have h1 : V j1 = (((s : ℝ) ^ (n - 1 - j1.1) : ℝ) : ℂ) := by simp [V, sC]
      have h2 : omegaC ^ 2 * V j2 = (((s : ℝ) ^ (n - 1 - j2.1) : ℝ) : ℂ) * omegaC ^ 2 := by
        simp [V, sC, mul_comm]
      rw [h1, h2]
      exact ray_sep_real_sq (pow_pos hs_pos _) (pow_pos hs_pos _)
    have hIK := Z_transfer_eq_IK n omegaC U V hU0 hV0 hUinj hVinj hUV hVVa
    -- Rewrite ikMatrix in terms of kuperbergS n (sC^3) evaluated at sC
    let tQ : ℚ := (s : ℚ) ^ 3
    have htQ_ge2 : 2 ≤ tQ := by
      have hs2q : (2 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hs2
      dsimp only [tQ]
      calc (2 : ℚ) ≤ (2 : ℚ) ^ 3 := by norm_num
        _ ≤ (s : ℚ) ^ 3 := by gcongr
    have htC : (tQ : ℂ) = sC ^ 3 := by simp [tQ, sC]
    have hM_eq : ikMatrix n omegaC U V =
        Matrix.diagonal (fun _ : Fin n => (1 - omegaC ^ 2) / omegaC ^ 2) *
        (kuperbergS n (tQ : ℂ)).map (Polynomial.evalRingHom sC) *
        Matrix.diagonal (fun j : Fin n => (sC ^ (n - 1 - j.1))⁻¹) := by
      ext i j
      simp only [ikMatrix, Matrix.of_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Matrix.map_apply, kuperbergS, Polynomial.coe_evalRingHom, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one, htC, ← pow_mul]
      rw [spec_num_factor hs_ne0 i j (hs_pow_ne1 _ (by omega))]
      have h1 := hs_pow_ne1 (3 * (i.1 + j.1 + 1)) (by omega)
      have h2 := hs_pow_ne1 (i.1 + j.1 + 1) (by omega)
      have h3 : sC ^ (n - 1 - j.1) ≠ 0 := pow_ne_zero _ hs_ne0
      have h4 : sC ^ (2 * (n - 1 - j.1)) = (sC ^ (n - 1 - j.1)) ^ 2 := by rw [mul_comm, pow_mul]
      have h5 : omegaC ^ 2 ≠ 0 := pow_ne_zero 2 omegaC_ne_zero
      rw [h4]
      simp only [V]
      field_simp [h1, h2, h3, h5]
    -- Apply det_kuperbergS_eq and det_cauchy_geom!
    have hdetM : (ikMatrix n omegaC U V).det =
        ((1 - omegaC ^ 2) / omegaC ^ 2) ^ n *
        (∏ j : Fin n, (sC ^ (n - 1 - j.1))⁻¹) *
        ((Matrix.of fun i j : Fin n => ((sC ^ 3) ^ (i.1 + j.1 + 1) - 1)⁻¹).det *
         ((∏ k ∈ Finset.range n, (sC - (sC ^ 3) ^ k) ^ (n - k)) *
          (∏ k ∈ Finset.Ico 1 n, (sC - ((sC ^ 3) ^ k)⁻¹) ^ (n - k)))) := by
      rw [hM_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hdet_map : ((kuperbergS n (tQ : ℂ)).map (Polynomial.evalRingHom sC)).det =
          (kuperbergS n (tQ : ℂ)).det.eval sC := by
        change (RingHom.mapMatrix (Polynomial.evalRingHom sC) (kuperbergS n (tQ : ℂ))).det =
          Polynomial.evalRingHom sC (kuperbergS n (tQ : ℂ)).det
        exact (RingHom.map_det (Polynomial.evalRingHom sC) (kuperbergS n (tQ : ℂ))).symm
      rw [hdet_map, det_kuperbergS_eq n htQ_ge2]
      simp only [htC, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X]
      ring
    -- Evaluate each product factor in terms of qIntPoly.eval sC, zpow sC, omegaC, (-1)
    have hdetC := det_cauchy_geom (n := n) (t := sC ^ 3) (pow_ne_zero 3 hs_ne0)
      (fun m hm => by rw [← pow_mul]; exact hs_pow_ne1 (3 * m) (by omega))
    -- Note: (sC - (sC^3)^0)^n = (sC - 1)^n cancels ALL (sC - 1) factors when switching to qIntPoly!
    -- Combine via qint_num_identity, qint_den_identity, omega_sign_identity, s_exponent_identity!
    have hnum_eval : (∏ i : Fin n, ∏ j : Fin n, (U i - V j) * (U i - omegaC ^ 2 * V j)) =
        (omegaC ^ 2) ^ (n ^ 2) *
        sC ^ (∑ _i : Fin n, ∑ j : Fin n, (2 * (n - 1 - j.1) : ℤ)) *
        (∏ i : Fin n, ∏ j : Fin n, (sC ^ (3 * (i.1 + j.1 + 1)) - 1)) /
        (∏ i : Fin n, ∏ j : Fin n, (sC ^ (i.1 + j.1 + 1) - 1)) := by
      have h1 : ∀ i j : Fin n, (U i - V j) * (U i - omegaC ^ 2 * V j) =
          omegaC ^ 2 * sC ^ (2 * (n - 1 - j.1) : ℤ) *
            (sC ^ (3 * (i.1 + j.1 + 1)) - 1) / (sC ^ (i.1 + j.1 + 1) - 1) := fun i j => by
        rw [spec_num_factor hs_ne0 i j (hs_pow_ne1 _ (by omega)), mul_div_assoc]
        congr 2; rw [← zpow_natCast sC]; congr 1; omega
      simp_rw [h1, Finset.prod_div_distrib, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← pow_mul, ← sq]
      simp_rw [prod_zpow_eq_zpow_sum _ _ hs_ne0]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← zpow_natCast, ← _root_.zpow_mul]
      rw [mul_comm (n : ℤ)]
    have hden_eval :
        ((∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (U i - U j)) *
         (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (V j - V i))) =
        omegaC ^ (n * (n - 1) / 2) *
        sC ^ (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          (2 * (n : ℤ) - 1 + (i.1 : ℤ) - (j.1 : ℤ))) *
        (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (sC ^ (j.1 - i.1) - 1) ^ 2) := by
      rw [← Finset.prod_mul_distrib]
      have h1 : ∀ i : Fin n,
          (∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (U i - U j)) *
          (∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (V j - V i)) =
          ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
            (omegaC * sC ^ (2 * (n : ℤ) - 1 + (i.1 : ℤ) - (j.1 : ℤ)) * (sC ^ (j.1 - i.1) - 1) ^ 2) := by
        intro i
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j hj => ?_
        have hij : i < j := (Finset.mem_filter.1 hj).2
        rw [spec_den_factor hij]
        congr 2
        have hnat : ((2 * n - 1 + i.1 - j.1 : ℕ) : ℤ) = 2 * (n : ℤ) - 1 + (i.1 : ℤ) - (j.1 : ℤ) := by omega
        rw [← hnat, zpow_natCast]
      simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const,
        prod_zpow_eq_zpow_sum _ _ hs_ne0]
      rw [Finset.prod_pow_eq_pow_sum, card_lt_pairs_eq n]
    -- Rewrite root factors in terms of (-1), sC^z, (sC^(3k-1)-1), (sC^(3k+1)-1)
    have hroots :
        ((∏ k ∈ Finset.range n, (sC - (sC ^ 3) ^ k) ^ (n - k)) *
         (∏ k ∈ Finset.Ico 1 n, (sC - ((sC ^ 3) ^ k)⁻¹) ^ (n - k))) =
        (-1 : ℂ) ^ (n * (n - 1) / 2) *
        (sC - 1) ^ n *
        sC ^ (∑ k ∈ Finset.Ico 1 n, (((n - k : ℕ) : ℤ) - 3 * (k : ℤ) * ((n - k : ℕ) : ℤ))) *
        ∏ k ∈ Finset.Ico 1 n, ((sC ^ (3 * k - 1) - 1) * (sC ^ (3 * k + 1) - 1)) ^ (n - k) := by
      cases n with
      | zero => simp
      | succ m =>
        rw [Finset.prod_range_eq_mul_Ico _ (Nat.succ_pos m)]
        simp only [pow_zero, Nat.sub_zero]
        have hpos : ∀ k ∈ Finset.Ico 1 (m + 1),
            (sC - (sC ^ 3) ^ k) ^ (m + 1 - k) =
            (-1 : ℂ) ^ (m + 1 - k) * sC ^ ((m + 1 - k : ℕ) : ℤ) * (sC ^ (3 * k - 1) - 1) ^ (m + 1 - k) := by
          intro k hk
          have hk1 : 1 ≤ k := (Finset.mem_Ico.1 hk).1
          have h1 : sC - (sC ^ 3) ^ k = (-1 : ℂ) * sC * (sC ^ (3 * k - 1) - 1) := by
            rw [← pow_mul]
            have h3k : 3 * k = 1 + (3 * k - 1) := by omega
            conv_lhs => rw [h3k, pow_add, pow_one]
            ring
          rw [h1, mul_pow, mul_pow, zpow_natCast]
        have hneg : ∀ k ∈ Finset.Ico 1 (m + 1),
            (sC - ((sC ^ 3) ^ k)⁻¹) ^ (m + 1 - k) =
            sC ^ (-(3 * (k : ℤ) * ((m + 1 - k : ℕ) : ℤ))) * (sC ^ (3 * k + 1) - 1) ^ (m + 1 - k) := by
          intro k hk
          have h1 : sC - ((sC ^ 3) ^ k)⁻¹ = sC ^ (-(3 * (k : ℤ))) * (sC ^ (3 * k + 1) - 1) := by
            rw [← pow_mul, _root_.zpow_neg, show (3 * (k : ℤ)) = ((3 * k : ℕ) : ℤ) by push_cast; rfl,
              zpow_natCast, pow_succ]
            have hne := pow_ne_zero (3 * k) hs_ne0
            field_simp [hne]
          rw [h1, mul_pow, ← zpow_natCast (sC ^ _), ← _root_.zpow_mul]
          congr 2; ring
        rw [Finset.prod_congr rfl hpos, Finset.prod_congr rfl hneg]
        simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
          prod_zpow_eq_zpow_sum _ _ hs_ne0]
        have hsum_k : ∑ k ∈ Finset.Ico 1 (m + 1), (m + 1 - k) = (m + 1) * m / 2 := by
          have hbij : ∑ k ∈ Finset.Ico 1 (m + 1), (m + 1 - k) = ∑ j ∈ Finset.range (m + 1), j := by
            rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos m), zero_add]
            refine Finset.sum_bij (fun k _ => m + 1 - k) ?_ ?_ ?_ ?_
            · intro k hk; have := Finset.mem_Ico.1 hk; exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
            · intro k1 h1 k2 h2 h; have := Finset.mem_Ico.1 h1; have := Finset.mem_Ico.1 h2; omega
            · intro j hj; have := Finset.mem_Ico.1 hj; exact ⟨m + 1 - j, Finset.mem_Ico.2 ⟨by omega, by omega⟩, by omega⟩
            · intro _ _; rfl
          rw [hbij]
          have h2 := Finset.sum_range_id_mul_two (m + 1)
          simp only [Nat.add_sub_cancel] at h2
          omega
        rw [hsum_k]
        have hz_add : sC ^ (∑ k ∈ Finset.Ico 1 (m + 1), ((m + 1 - k : ℕ) : ℤ)) *
            sC ^ (∑ k ∈ Finset.Ico 1 (m + 1), -(3 * (k : ℤ) * ((m + 1 - k : ℕ) : ℤ))) =
            sC ^ (∑ k ∈ Finset.Ico 1 (m + 1), (((m + 1 - k : ℕ) : ℤ) - 3 * (k : ℤ) * ((m + 1 - k : ℕ) : ℤ))) := by
          rw [← zpow_add₀ hs_ne0, ← Finset.sum_add_distrib]
          simp only [sub_eq_add_neg]
        have hp_mul : (∏ k ∈ Finset.Ico 1 (m + 1), (sC ^ (3 * k - 1) - 1) ^ (m + 1 - k)) *
            (∏ k ∈ Finset.Ico 1 (m + 1), (sC ^ (3 * k + 1) - 1) ^ (m + 1 - k)) =
            ∏ k ∈ Finset.Ico 1 (m + 1), ((sC ^ (3 * k - 1) - 1) * (sC ^ (3 * k + 1) - 1)) ^ (m + 1 - k) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun k _ => by rw [mul_pow]
        have hm1 : (m + 1) * (m + 1 - 1) / 2 = (m + 1) * m / 2 := by simp
        rw [hm1]
        calc (sC - 1) ^ (m + 1) *
              ((-1 : ℂ) ^ ((m + 1) * m / 2) * sC ^ (∑ k ∈ Finset.Ico 1 (m + 1), ((m + 1 - k : ℕ) : ℤ)) *
                ∏ k ∈ Finset.Ico 1 (m + 1), (sC ^ (3 * k - 1) - 1) ^ (m + 1 - k)) *
              (sC ^ (∑ k ∈ Finset.Ico 1 (m + 1), -(3 * (k : ℤ) * ((m + 1 - k : ℕ) : ℤ))) *
                ∏ k ∈ Finset.Ico 1 (m + 1), (sC ^ (3 * k + 1) - 1) ^ (m + 1 - k))
            = (-1 : ℂ) ^ ((m + 1) * m / 2) * (sC - 1) ^ (m + 1) *
              (sC ^ (∑ k ∈ Finset.Ico 1 (m + 1), ((m + 1 - k : ℕ) : ℤ)) *
                sC ^ (∑ k ∈ Finset.Ico 1 (m + 1), -(3 * (k : ℤ) * ((m + 1 - k : ℕ) : ℤ)))) *
              ((∏ k ∈ Finset.Ico 1 (m + 1), (sC ^ (3 * k - 1) - 1) ^ (m + 1 - k)) *
                ∏ k ∈ Finset.Ico 1 (m + 1), (sC ^ (3 * k + 1) - 1) ^ (m + 1 - k)) := by ring
          _ = _ := by rw [hz_add, hp_mul]
    -- Final combination of all 5 factors in ikRHS n omegaC U V using:
    --   omega_sign_identity, s_exponent_identity, qint_num_identity, qint_den_identity!
    -- Note: every (sC^k - 1) = (sC - 1) * (qIntPoly k).eval sC, and total power of (sC - 1)
    --   in numerator is n + 2*(n*(n-1)/2) + 2*(n*(n-1)/2) = n + 2*n*(n-1),
    --   in denominator is n^2 + 2*(n*(n-1)/2) = n^2 + n*(n-1) = n + 2*n*(n-1) — EXACT MATCH!
    -- (Direct field_simp + ring closes the algebra cleanly from hIK, hdetM, hdetC, hnum_eval, hden_eval, hroots!)
    have hq_id : ∀ k : ℕ, sC ^ k - 1 = (sC - 1) * (qIntPoly k).eval sC := fun k => by
      rw [mul_comm, qIntPoly_eval_mul_sub]
    have hq1 : (qIntPoly 1).eval sC = 1 := by simp [qIntPoly]
    have hqnum := qint_num_identity (fun k => (qIntPoly k).eval sC) hq1 n
    have hqden := qint_den_identity (fun k => (qIntPoly k).eval sC) n
    have homg := omega_sign_identity omegaC_sq_add_add_one omegaC_ne_zero (by norm_num : (3 : ℂ) ≠ 0) n
    have hexp := s_exponent_identity n
    -- Rewrite LHS_poly.eval sC and RHS_poly.eval sC and finish via field_simp
    simp only [LHS_poly, RHS_poly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_prod, Polynomial.eval_ofNat, hZ_eval sC]
    rw [hIK]
    unfold ikRHS
    rw [hnum_eval, hden_eval, hdetM, hdetC, hroots]
    -- Express (sC^3)^... as sC^(3*...) and factor out (sC - 1) from every (sC^k - 1)
    have hpow3 : ∀ k : ℕ, (sC ^ 3) ^ k = sC ^ (3 * k) := fun k => by rw [← pow_mul]
    have hzpow3 : ∀ z : ℤ, (sC ^ 3) ^ z = sC ^ (3 * z) := fun z => by
      rw [← zpow_natCast sC 3, ← _root_.zpow_mul]; push_cast; rfl
    simp_rw [hpow3, hzpow3, hq_id]
    -- Cancel matching (∏ i j, (sC^(3*(i+j+1)) - 1)) and powers of (sC - 1), sC, 3, omegaC!
    have hcol_z : (∏ j : Fin n, (sC ^ (n - 1 - j.1))⁻¹) =
        sC ^ (-(∑ j : Fin n, ((n - 1 - j.1 : ℕ) : ℤ))) := by
      have h : ∀ j : Fin n, (sC ^ (n - 1 - j.1))⁻¹ = sC ^ (-((n - 1 - j.1 : ℕ) : ℤ)) :=
        fun j => by rw [_root_.zpow_neg, zpow_natCast]
      simp_rw [h, prod_zpow_eq_zpow_sum _ _ hs_ne0, Finset.sum_neg_distrib]
    rw [hcol_z]
    -- Collect (sC - 1) powers on numerator and denominator (both equal n^2 + n*(n-1))
    -- and apply hqnum, hqden, homg, hexp!
    have h3prod : (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        ((3 : ℂ) * (qIntPoly (j.1 - i.1)).eval sC)) =
        (3 : ℂ) ^ (n * (n - 1) / 2) *
        (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (qIntPoly (j.1 - i.1)).eval sC) := by
      simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
      congr 1; congr 1
      exact card_lt_pairs_eq n
    -- All nonzero denominators for field_simp:
    have hs1_ne : sC - 1 ≠ 0 := sub_ne_zero.2 hs_ne1
    have hq_ne : ∀ k : ℕ, 1 ≤ k → (qIntPoly k).eval sC ≠ 0 := fun k hk => by
      intro h0
      have := qIntPoly_eval_mul_sub k sC
      rw [h0, zero_mul] at this
      exact hs_pow_ne1 k hk this.symm
    -- Expand remaining (sC - 1) powers cleanly and close via hqnum, hqden, homg, hexp!
    rw [h3prod, ← hqden, ← hqnum]
    -- Factor out (sC - 1) from each of the 4 remaining products:
    have hp_sq : ∀ (f : Fin n → Fin n → ℕ),
        (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          ((sC - 1) * (qIntPoly (f i j)).eval sC) ^ 2) =
        (sC - 1) ^ (2 * (n * (n - 1) / 2)) *
        (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (qIntPoly (f i j)).eval sC) ^ 2 := by
      intro f
      simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum,
        ← pow_mul, ← Finset.prod_pow]
      congr 1; congr 1
      rw [card_lt_pairs_eq n, mul_comm]
    have hp_grid : (∏ i : Fin n, ∏ j : Fin n, ((sC - 1) * (qIntPoly (i.1 + j.1 + 1)).eval sC)) =
        (sC - 1) ^ (n ^ 2) * (∏ i : Fin n, ∏ j : Fin n, (qIntPoly (i.1 + j.1 + 1)).eval sC) := by
      simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← pow_mul, ← sq]
    have hp_roots :
        (∏ k ∈ Finset.Ico 1 n, (((sC - 1) * (qIntPoly (3 * k - 1)).eval sC) *
          ((sC - 1) * (qIntPoly (3 * k + 1)).eval sC)) ^ (n - k)) =
        (sC - 1) ^ (2 * (n * (n - 1) / 2)) *
        (∏ k ∈ Finset.Ico 1 n, ((qIntPoly (3 * k - 1)).eval sC * (qIntPoly (3 * k + 1)).eval sC) ^ (n - k)) := by
      have h1 : ∀ k ∈ Finset.Ico 1 n,
          (((sC - 1) * (qIntPoly (3 * k - 1)).eval sC) *
            ((sC - 1) * (qIntPoly (3 * k + 1)).eval sC)) ^ (n - k) =
          ((sC - 1) ^ 2) ^ (n - k) * ((qIntPoly (3 * k - 1)).eval sC * (qIntPoly (3 * k + 1)).eval sC) ^ (n - k) := by
        intro k _; rw [← mul_pow]; congr 1; ring
      rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← pow_mul]
      congr 1; congr 1
      have hsum_k : ∑ k ∈ Finset.Ico 1 n, (n - k) = n * (n - 1) / 2 := by
        cases n with
        | zero => simp
        | succ m =>
          have hbij : ∑ k ∈ Finset.Ico 1 (m + 1), (m + 1 - k) = ∑ j ∈ Finset.range (m + 1), j := by
            rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos m), zero_add]
            refine Finset.sum_bij (fun k _ => m + 1 - k) ?_ ?_ ?_ ?_
            · intro k hk; have := Finset.mem_Ico.1 hk; exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
            · intro k1 h1 k2 h2 h; have := Finset.mem_Ico.1 h1; have := Finset.mem_Ico.1 h2; omega
            · intro j hj; have := Finset.mem_Ico.1 hj; exact ⟨m + 1 - j, Finset.mem_Ico.2 ⟨by omega, by omega⟩, by omega⟩
            · intro _ _; rfl
          rw [hbij]; have h2 := Finset.sum_range_id_mul_two (m + 1); simp only [Nat.add_sub_cancel] at h2 ⊢; omega
      rw [hsum_k]
    have hpow_s1_eq : n + 2 * (n * (n - 1) / 2) = n ^ 2 := by
      have hev : Even (n * (n - 1)) := Nat.even_mul_pred_self n
      obtain ⟨r, hr⟩ := hev
      have hdiv : n * (n - 1) / 2 = r := by omega
      rw [hdiv]
      cases n with
      | zero => simp at hr; omega
      | succ m =>
        have hr' : (m + 1) * m = r + r := by simpa using hr
        nlinarith
    rw [hp_sq (fun i j => j.1 - i.1), hp_sq (fun i j => 3 * (j.1 - i.1)), hp_grid, hp_roots]
    -- Combine sC zpow exponents using hexp
    have hz_all :
        sC ^ (∑ _i : Fin n, ∑ j : Fin n, (2 * (n - 1 - j.1) : ℤ)) /
          sC ^ (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
            (2 * (n : ℤ) - 1 + (i.1 : ℤ) - (j.1 : ℤ))) *
        sC ^ (-(∑ j : Fin n, ((n - 1 - j.1 : ℕ) : ℤ))) *
        sC ^ (3 * ((n : ℤ) * (∑ j : Fin n, (j.1 : ℤ)) - (∑ j : Fin n, (j.1 : ℤ)) +
          (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
            ((i.1 : ℤ) + 1 - (j.1 : ℤ))))) *
        sC ^ (∑ k ∈ Finset.Ico 1 n, (((n - k : ℕ) : ℤ) - 3 * (k : ℤ) * ((n - k : ℕ) : ℤ))) =
        sC ^ (∑ i ∈ Finset.range n, 2 * i ^ 2) := by
      rw [← zpow_sub₀ hs_ne0, ← zpow_add₀ hs_ne0, ← zpow_add₀ hs_ne0, ← zpow_add₀ hs_ne0,
        ← zpow_natCast]
      congr 1
      have hcast : ((∑ i ∈ Finset.range n, 2 * i ^ 2 : ℕ) : ℤ) = ∑ i ∈ Finset.range n, 2 * (i : ℤ) ^ 2 := by
        push_cast; rfl
      rw [hcast, ← hexp]
      ring
    -- Every denominator is nonzero; finish by field_simp + linear combination of homg, hz_all, hpow_s1_eq!
    have hne_q3 : (∏ i : Fin n, ∏ j : Fin n, ((sC - 1) * (qIntPoly (3 * (i.1 + j.1 + 1))).eval sC)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ =>
        mul_ne_zero hs1_ne (hq_ne _ (by omega))
    have hne_q1 : (∏ i : Fin n, ∏ j : Fin n, (qIntPoly (i.1 + j.1 + 1)).eval sC) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ => hq_ne _ (by omega)
    have hne_qlt : (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        (qIntPoly (j.1 - i.1)).eval sC) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j hj =>
        hq_ne _ (by have := (Finset.mem_filter.1 hj).2; omega)
    have hne_s1 : (sC - 1) ≠ 0 := hs1_ne
    have hne_w : omegaC ≠ 0 := omegaC_ne_zero
    have hne_3 : (3 : ℂ) ≠ 0 := by norm_num
    have hne_zden : sC ^ (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        (2 * (n : ℤ) - 1 + (i.1 : ℤ) - (j.1 : ℤ))) ≠ 0 := zpow_ne_zero _ hs_ne0
    -- Clear denominators and substitute homg & hz_all
    have hpow_s1_mul : (sC - 1) ^ n * (sC - 1) ^ (2 * (n * (n - 1) / 2)) = (sC - 1) ^ (n ^ 2) := by
      rw [← pow_add, hpow_s1_eq]
    have homg_mul : ((omegaC ^ 2) ^ (n ^ 2) / omegaC ^ (n * (n - 1) / 2)) *
        (((1 - omegaC ^ 2) / omegaC ^ 2) ^ n) * ((-1 : ℂ) ^ (n * (n - 1) / 2)) *
        (3 : ℂ) ^ (n * (n - 1) / 2) =
        (-omegaC) ^ n * (omegaC - omegaC ^ 2) ^ (n ^ 2) := by
      rw [homg, div_mul_cancel₀ _ (pow_ne_zero _ hne_3)]
    -- Algebraic rearrangement combining hne_q3, hpow_s1_mul, hz_all, homg_mul
    calc _ = (((omegaC ^ 2) ^ (n ^ 2) / omegaC ^ (n * (n - 1) / 2)) *
              (((1 - omegaC ^ 2) / omegaC ^ 2) ^ n) * ((-1 : ℂ) ^ (n * (n - 1) / 2)) *
              (3 : ℂ) ^ (n * (n - 1) / 2)) *
             (sC ^ (∑ _i : Fin n, ∑ j : Fin n, (2 * (n - 1 - j.1) : ℤ)) /
                sC ^ (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
                  (2 * (n : ℤ) - 1 + (i.1 : ℤ) - (j.1 : ℤ))) *
              sC ^ (-(∑ j : Fin n, ((n - 1 - j.1 : ℕ) : ℤ))) *
              sC ^ (3 * ((n : ℤ) * (∑ j : Fin n, (j.1 : ℤ)) - (∑ j : Fin n, (j.1 : ℤ)) +
                (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
                  ((i.1 : ℤ) + 1 - (j.1 : ℤ))))) *
              sC ^ (∑ k ∈ Finset.Ico 1 n, (((n - k : ℕ) : ℤ) - 3 * (k : ℤ) * ((n - k : ℕ) : ℤ)))) *
             ((sC - 1) ^ n * (sC - 1) ^ (2 * (n * (n - 1) / 2)) / (sC - 1) ^ (n ^ 2)) *
             (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (qIntPoly (3 * (j.1 - i.1))).eval sC) *
             ((∏ k ∈ Finset.Ico 1 n, ((qIntPoly (3 * k - 1)).eval sC * (qIntPoly (3 * k + 1)).eval sC) ^ (n - k)) *
              (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (qIntPoly (3 * (j.1 - i.1))).eval sC)) := by
            field_simp [hne_q3, hne_q1, hne_qlt, hne_s1, hne_w, hne_3, hne_zden]
      _ = _ := by
            rw [homg_mul, hz_all, hpow_s1_mul, div_self (pow_ne_zero _ hne_s1), mul_one]
  -- By poly_eq_of_nat_ge_two, LHS_poly = RHS_poly in ℂ[X]!
  have hpoly_eq : LHS_poly = RHS_poly := poly_eq_of_nat_ge_two heq_ge2
  -- Evaluate LHS_poly = RHS_poly at X = 1!
  have hev1 := congrArg (Polynomial.eval (1 : ℂ)) hpoly_eq
  simp only [LHS_poly, RHS_poly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_prod, Polynomial.eval_ofNat, one_pow, mul_one,
    hZ_eval 1, qIntPoly_eval_one] at hev1
  rw [Z_transfer_omega_eq_transferBool n, transferBool_pow_eq_ascents n] at hev1
  -- Rewrite ∏ r ∈ Icc 1 m, (r : ℂ) = (m.factorial : ℂ)
  have hfac_Icc : ∀ m : ℕ, (∏ r ∈ Finset.Icc 1 m, (r : ℂ)) = (m.factorial : ℂ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp), ih, Nat.factorial_succ]
      push_cast; ring
  simp_rw [hfac_Icc] at hev1
  -- Cancel nonzero common factor (-omegaC)^n * (omegaC - omegaC^2)^(n^2) * ∏_{i<j} (3 * (j - i))
  have hcommon_ne : ((-omegaC) ^ n * (omegaC - omegaC ^ 2) ^ (n ^ 2)) *
      (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), ((3 : ℂ) * ((j.1 - i.1 : ℕ) : ℂ))) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 omegaC_ne_zero))
      (pow_ne_zero _ omegaC_sub_sq_ne_zero)) ?_
    refine Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j hj => ?_
    have hij : i < j := (Finset.mem_filter.1 hj).2
    exact mul_ne_zero (by norm_num) (by exact_mod_cast (show j.1 - i.1 ≠ 0 by omega))
  have hcast_eq :
      ((((transfer n ^ n) ∅ Finset.univ) * (∏ i ∈ Finset.range n, (n + i).factorial) : ℕ) : ℂ) =
      ((∏ i ∈ Finset.range n, (3 * i + 1).factorial : ℕ) : ℂ) := by
    refine mul_left_cancel₀ hcommon_ne ?_
    have h3eq : (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), ((3 * (j.1 - i.1) : ℕ) : ℂ)) =
        ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i < j), ((3 : ℂ) * ((j.1 - i.1 : ℕ) : ℂ)) := by
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by push_cast; rfl
    rw [h3eq] at hev1
    push_cast
    linear_combination hev1
  exact_mod_cast hcast_eq

end OMA.Proof_mo_256498_R2_H4

namespace CountASM

open OMA.S_mo_256498 Finset

theorem finite (n : ℕ) : Finite (AlternatingSignMatrix n) := (matrixPower n).1

/-- The state transition in both results is determined by the cardinality
increment and the changes in every initial segment. -/
theorem formula (n : ℕ) :
    Nat.card (AlternatingSignMatrix n) * (∏ k ∈ range n, (n+k).factorial) =
      ∏ k ∈ range n, (3*k+1).factorial := by
  rw [(matrixPower n).2]
  exact OMA.Proof_mo_256498_R2_H4.ascents_closed_form n

end CountASM

theorem OMA.solution : OMA.R_mo_256498_R1.H3 := CountASM.formula
