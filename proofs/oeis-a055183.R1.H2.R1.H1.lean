import OMAReductions.R_oeis_a055183_R1_H2_R1

-- Step oeis-a055183.R1.H2.R1.H1: every 184 < m ≤ 484 is achieved as (stage k).count v
-- Credit: @bdolan02 (adapting the binary-Trie count-table method of @vidyakin in oeis-a055183.R1.H1)

open OMA.S_oeis_a055183

namespace A055183H1

private inductive Trie : Type
  | empty : Trie
  | leaf : ℕ → Trie
  | node : Trie → Trie → Trie

private def WF : ℕ → Trie → Prop
  | _, .empty => True
  | 0, .leaf _ => True
  | 0, .node _ _ => False
  | _ + 1, .leaf _ => False
  | d + 1, .node l r => WF d l ∧ WF d r

private def tget : ℕ → Trie → ℕ → ℕ
  | _, .empty, _ => 0
  | 0, .leaf v, k => if k = 0 then v else 0
  | 0, .node _ _, _ => 0
  | _ + 1, .leaf _, _ => 0
  | d + 1, .node l r, k => if k % 2 = 0 then tget d l (k / 2) else tget d r (k / 2)

private def tinc : ℕ → Trie → ℕ → Trie
  | 0, .empty, _ => .leaf 1
  | 0, .leaf v, _ => .leaf (v + 1)
  | 0, .node _ _, _ => .leaf 1
  | d + 1, .empty, k =>
    if k % 2 = 0 then .node (tinc d .empty (k / 2)) .empty
    else .node .empty (tinc d .empty (k / 2))
  | d + 1, .leaf _, k =>
    if k % 2 = 0 then .node (tinc d .empty (k / 2)) .empty
    else .node .empty (tinc d .empty (k / 2))
  | d + 1, .node l r, k =>
    if k % 2 = 0 then .node (tinc d l (k / 2)) r
    else .node l (tinc d r (k / 2))

private def allLt1024 : Trie → Bool
  | .empty => true
  | .leaf v => decide (v < 1024)
  | .node l r => allLt1024 l && allLt1024 r

private def foldTrie : ℕ → ℕ → ℕ → Trie → Trie → Trie
  | _, _, _, .empty, acc => acc
  | 0, k0, _, .leaf v, acc => if v = 0 then acc else tinc 10 (tinc 10 acc k0) v
  | 0, _, _, .node _ _, acc => acc
  | _ + 1, _, _, .leaf _, acc => acc
  | d + 1, k0, step, .node l r, acc =>
    foldTrie d (k0 + step) (2 * step) r (foldTrie d k0 (2 * step) l acc)

private def recordHits (t : Trie) : ℕ → Trie → Trie
  | 0, hits => hits
  | v + 1, hits =>
    let c := tget 10 t v
    if 185 ≤ c ∧ c ≤ 484 then recordHits t v (tinc 9 hits c)
    else recordHits t v hits

private def checkFrom : ℕ → Trie → Trie → Bool
  | 0, t, hits =>
    let hits' := recordHits t 31 hits
    (List.range 300).all (fun i => decide (0 < tget 9 hits' (i + 185)))
  | n + 1, t, hits =>
    let hits' := recordHits t 31 hits
    allLt1024 t && checkFrom n (foldTrie 10 0 1 t t) hits'

private lemma WF_empty (d : ℕ) : WF d .empty := by
  cases d <;> trivial

private lemma tget_ge (d : ℕ) (t : Trie) (k : ℕ) (hwf : WF d t) (hk : 2 ^ d ≤ k) :
    tget d t k = 0 := by
  induction d generalizing t k with
  | zero =>
    cases t with
    | empty => rfl
    | leaf v => simp [tget]; omega
    | node _ _ => cases hwf
  | succ d ih =>
    cases t with
    | empty => rfl
    | leaf _ => cases hwf
    | node l r =>
      have hk2 : 2 ^ d ≤ k / 2 := by rw [pow_succ'] at hk; omega
      simp only [tget]
      split_ifs
      · exact ih l (k / 2) hwf.1 hk2
      · exact ih r (k / 2) hwf.2 hk2

private lemma WF_tinc (d : ℕ) (t : Trie) (k : ℕ) (hwf : WF d t) : WF d (tinc d t k) := by
  induction d generalizing t k with
  | zero =>
    cases t <;> simp [tinc, WF]
  | succ d ih =>
    cases t with
    | empty =>
      simp only [tinc]
      split_ifs
      · exact ⟨ih .empty (k / 2) (WF_empty d), WF_empty d⟩
      · exact ⟨WF_empty d, ih .empty (k / 2) (WF_empty d)⟩
    | leaf _ => cases hwf
    | node l r =>
      simp only [tinc]
      split_ifs
      · exact ⟨ih l (k / 2) hwf.1, hwf.2⟩
      · exact ⟨hwf.1, ih r (k / 2) hwf.2⟩

private lemma tget_tinc (d : ℕ) (t : Trie) (x y : ℕ) (hwf : WF d t) (hx : x < 2 ^ d) :
    tget d (tinc d t x) y = tget d t y + if x = y then 1 else 0 := by
  induction d generalizing t x y with
  | zero =>
    have hx0 : x = 0 := by omega
    subst hx0
    cases t with
    | empty =>
      by_cases hy : y = 0
      · subst hy; simp [tinc, tget]
      · have hy' : 0 ≠ y := fun h => hy h.symm
        simp [tinc, tget, hy, hy']
    | leaf v =>
      by_cases hy : y = 0
      · subst hy; simp [tinc, tget]
      · have hy' : 0 ≠ y := fun h => hy h.symm
        simp [tinc, tget, hy, hy']
    | node _ _ => cases hwf
  | succ d ih =>
    have hx2 : x / 2 < 2 ^ d := by rw [pow_succ'] at hx; omega
    cases t with
    | empty =>
      simp only [tinc]
      by_cases hxm : x % 2 = 0 <;> by_cases hym : y % 2 = 0 <;>
        simp only [hxm, hym, ite_true, ite_false, tget]
      · rw [ih .empty (x / 2) (y / 2) (WF_empty d) hx2]
        have hiff : x / 2 = y / 2 ↔ x = y := by omega
        simp [tget, hiff]
      · have hne : x ≠ y := by omega
        simp [hne]
      · have hne : x ≠ y := by omega
        simp [hne]
      · rw [ih .empty (x / 2) (y / 2) (WF_empty d) hx2]
        have hiff : x / 2 = y / 2 ↔ x = y := by omega
        simp [tget, hiff]
    | leaf _ => cases hwf
    | node l r =>
      simp only [tinc]
      by_cases hxm : x % 2 = 0 <;> by_cases hym : y % 2 = 0 <;>
        simp only [hxm, hym, ite_true, ite_false, tget]
      · rw [ih l (x / 2) (y / 2) hwf.1 hx2]
        have hiff : x / 2 = y / 2 ↔ x = y := by omega
        simp [hiff]
      · have hne : x ≠ y := by omega
        simp [hne]
      · have hne : x ≠ y := by omega
        simp [hne]
      · rw [ih r (x / 2) (y / 2) hwf.2 hx2]
        have hiff : x / 2 = y / 2 ↔ x = y := by omega
        simp [hiff]

private lemma WF_foldTrie (d : ℕ) :
    ∀ k0 step t acc, WF 10 acc → WF 10 (foldTrie d k0 step t acc) := by
  induction d with
  | zero =>
    intro k0 step t acc hacc
    cases t with
    | empty => exact hacc
    | leaf v =>
      simp only [foldTrie]
      split_ifs
      · exact hacc
      · exact WF_tinc 10 _ _ (WF_tinc 10 _ _ hacc)
    | node _ _ => exact hacc
  | succ d ih =>
    intro k0 step t acc hacc
    cases t with
    | empty => exact hacc
    | leaf _ => exact hacc
    | node l r =>
      exact ih (k0 + step) (2 * step) r _ (ih k0 (2 * step) l acc hacc)

private lemma sum_range_two_mul (N : ℕ) (f : ℕ → ℕ) :
    ∑ j ∈ Finset.range (2 * N), f j =
      ∑ j ∈ Finset.range N, f (2 * j) + ∑ j ∈ Finset.range N, f (2 * j + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    omega

private lemma tget_foldTrie (d : ℕ) :
    ∀ k0 step t acc y,
      WF d t → WF 10 acc → allLt1024 t = true →
      (∀ j < 2 ^ d, k0 + j * step < 1024) →
      tget 10 (foldTrie d k0 step t acc) y =
        tget 10 acc y +
          ∑ j ∈ Finset.range (2 ^ d),
            if tget d t j = 0 then 0
            else (if k0 + j * step = y then 1 else 0) + (if tget d t j = y then 1 else 0) := by
  induction d with
  | zero =>
    intro k0 step t acc y hwf hacc hlt hk
    cases t with
    | empty => simp [foldTrie, tget]
    | leaf v =>
      simp only [allLt1024, decide_eq_true_eq] at hlt
      have hk0 : k0 < 1024 := by simpa using hk 0 (by decide)
      simp only [foldTrie, pow_zero, Finset.sum_range_one, zero_mul, add_zero, tget, ite_true]
      by_cases hv : v = 0
      · simp [hv]
      · simp only [hv, ite_false]
        rw [tget_tinc 10 _ v y (WF_tinc 10 _ _ hacc) (by simpa using hlt)]
        rw [tget_tinc 10 _ k0 y hacc (by simpa using hk0)]
        omega
    | node _ _ => cases hwf
  | succ d ih =>
    intro k0 step t acc y hwf hacc hlt hk
    cases t with
    | empty => simp [foldTrie, tget]
    | leaf _ => cases hwf
    | node l r =>
      simp only [allLt1024, Bool.and_eq_true] at hlt
      have hkL : ∀ j < 2 ^ d, k0 + j * (2 * step) < 1024 := by
        intro j hj
        have h := hk (2 * j) (by rw [pow_succ']; omega)
        have heq : k0 + 2 * j * step = k0 + j * (2 * step) := by ring
        omega
      have hkR : ∀ j < 2 ^ d, (k0 + step) + j * (2 * step) < 1024 := by
        intro j hj
        have h := hk (2 * j + 1) (by rw [pow_succ']; omega)
        have heq : k0 + (2 * j + 1) * step = (k0 + step) + j * (2 * step) := by ring
        omega
      simp only [foldTrie]
      rw [ih (k0 + step) (2 * step) r _ y hwf.2 (WF_foldTrie d k0 (2 * step) l acc hacc) hlt.2 hkR]
      rw [ih k0 (2 * step) l acc y hwf.1 hacc hlt.1 hkL]
      rw [pow_succ', sum_range_two_mul]
      have hL :
          ∑ j ∈ Finset.range (2 ^ d),
            (if tget d l j = 0 then 0
              else (if k0 + j * (2 * step) = y then 1 else 0) + (if tget d l j = y then 1 else 0)) =
          ∑ j ∈ Finset.range (2 ^ d),
            (if tget (d + 1) (.node l r) (2 * j) = 0 then 0
              else (if k0 + 2 * j * step = y then 1 else 0) +
                (if tget (d + 1) (.node l r) (2 * j) = y then 1 else 0)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hm : (2 * j) % 2 = 0 := by omega
        have hd : (2 * j) / 2 = j := by omega
        have heq : k0 + 2 * j * step = k0 + j * (2 * step) := by ring
        simp [tget, hm, hd, heq]
      have hR :
          ∑ j ∈ Finset.range (2 ^ d),
            (if tget d r j = 0 then 0
              else (if k0 + step + j * (2 * step) = y then 1 else 0) + (if tget d r j = y then 1 else 0)) =
          ∑ j ∈ Finset.range (2 ^ d),
            (if tget (d + 1) (.node l r) (2 * j + 1) = 0 then 0
              else (if k0 + (2 * j + 1) * step = y then 1 else 0) +
                (if tget (d + 1) (.node l r) (2 * j + 1) = y then 1 else 0)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hm : (2 * j + 1) % 2 ≠ 0 := by omega
        have hd : (2 * j + 1) / 2 = j := by omega
        have heq : k0 + (2 * j + 1) * step = k0 + step + j * (2 * step) := by ring
        simp [tget, hm, hd, heq]
      rw [← hL, ← hR]
      omega

private lemma eraseDups_nodup (l : List ℕ) : l.eraseDups.Nodup := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | h k ih =>
    cases l with
    | nil => simp
    | cons a as =>
      rw [List.eraseDups_cons, List.nodup_cons]
      refine ⟨?_, ih (as.filter (fun b => !b == a)).length
        (by have := List.length_filter_le (fun b => !b == a) as; simp at hn; omega) _ rfl⟩
      rw [List.mem_eraseDups, List.mem_filter]
      simp

private lemma list_map_sum_eq_toFinset (l : List ℕ) (hnd : l.Nodup) (f : ℕ → ℕ) :
    (l.map f).sum = ∑ k ∈ l.toFinset, f k := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
    rw [Finset.sum_insert (by simpa using hnd.1), ih hnd.2]

private lemma count_nextSegment_eq (xs : List ℕ) (t : Trie) (hwf : WF 10 t)
    (hcnt : ∀ y, xs.count y = tget 10 t y) (y : ℕ) :
    (nextSegment xs).count y =
      ∑ k ∈ Finset.range 1024,
        if tget 10 t k = 0 then 0 else (if k = y then 1 else 0) + (if tget 10 t k = y then 1 else 0) := by
  let L : List ℕ := (List.range 1024).filter (fun k => decide (0 < tget 10 t k))
  have hndL : L.Nodup := (List.nodup_range).filter _
  have hperm : xs.eraseDups.Perm L := by
    rw [List.perm_ext_iff_of_nodup (eraseDups_nodup xs) hndL]
    intro x
    rw [List.mem_eraseDups, ← List.count_pos_iff, hcnt x]
    simp only [L, List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · intro hpos
      refine ⟨?_, hpos⟩
      by_contra hge
      have := tget_ge 10 t x hwf (by omega)
      omega
    · exact And.right
  have hperm2 : (nextSegment xs).Perm (L.flatMap fun k => [k, xs.count k]) :=
    hperm.flatMap (fun _ _ => List.Perm.refl _)
  rw [hperm2.count_eq y]
  have hflat : ∀ (l : List ℕ),
      (l.flatMap fun k => [k, xs.count k]).count y =
        (l.map fun k => (if k = y then 1 else 0) + (if xs.count k = y then 1 else 0)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.flatMap_cons, List.count_append, List.count_cons, List.count_nil,
        List.map_cons, List.sum_cons, beq_iff_eq, ih]
      split_ifs <;> omega
  rw [hflat L]
  have hsumL :
      (L.map fun k => (if k = y then 1 else 0) + (if xs.count k = y then 1 else 0)).sum =
        ∑ k ∈ (Finset.range 1024).filter (fun k => 0 < tget 10 t k),
          ((if k = y then 1 else 0) + (if tget 10 t k = y then 1 else 0)) := by
    have hto : L.toFinset = (Finset.range 1024).filter (fun k => 0 < tget 10 t k) := by
      ext k
      simp only [L, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
        Finset.mem_filter, Finset.mem_range]
    rw [← hto, list_map_sum_eq_toFinset L hndL]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hcnt k]
  rw [hsumL, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hv : tget 10 t k = 0 <;> simp [hv]

private lemma recordHits_sound (k : ℕ) (t : Trie) (hcnt : ∀ y, (stage k).count y = tget 10 t y) :
    ∀ n hits, WF 9 hits →
      (∀ m, 0 < tget 9 hits m → ∃ j v, (stage j).count v = m) →
      WF 9 (recordHits t n hits) ∧
      (∀ m, 0 < tget 9 (recordHits t n hits) m → ∃ j v, (stage j).count v = m) := by
  intro n
  induction n with
  | zero =>
    intro hits hwf hwit
    exact ⟨hwf, hwit⟩
  | succ n ih =>
    intro hits hwf hwit
    simp only [recordHits]
    split_ifs with h
    · refine ih (tinc 9 hits (tget 10 t n)) (WF_tinc 9 hits _ hwf) ?_
      intro m hm
      rw [tget_tinc 9 hits (tget 10 t n) m hwf (by omega)] at hm
      by_cases he : tget 10 t n = m
      · exact ⟨k, n, (hcnt n).trans he⟩
      · simp only [he, ite_false, add_zero] at hm
        exact hwit m hm
    · exact ih hits hwf hwit

private lemma checkFrom_sound (n : ℕ) :
    ∀ k t hits,
      WF 10 t → WF 9 hits →
      (∀ y, (stage k).count y = tget 10 t y) →
      (∀ m, 0 < tget 9 hits m → ∃ j v, (stage j).count v = m) →
      checkFrom n t hits = true →
      ∀ m, 184 < m → m ≤ 484 → ∃ j v, (stage j).count v = m := by
  induction n with
  | zero =>
    intro k t hits _ hwfH hcnt hwit hchk m hm1 hm2
    have hrec := recordHits_sound k t hcnt 31 hits hwfH hwit
    simp only [checkFrom] at hchk
    have hall := List.all_eq_true.mp hchk (m - 185) (List.mem_range.mpr (by omega))
    have hpos : 0 < tget 9 (recordHits t 31 hits) (m - 185 + 185) := of_decide_eq_true hall
    have heq : m - 185 + 185 = m := by omega
    rw [heq] at hpos
    exact hrec.2 m hpos
  | succ n ih =>
    intro k t hits hwfT hwfH hcnt hwit hchk m hm1 hm2
    simp only [checkFrom, Bool.and_eq_true] at hchk
    have hrec := recordHits_sound k t hcnt 31 hits hwfH hwit
    have hstep_wf : WF 10 (foldTrie 10 0 1 t t) := WF_foldTrie 10 0 1 t t hwfT
    have hstep_cnt : ∀ y, (stage (k + 1)).count y = tget 10 (foldTrie 10 0 1 t t) y := by
      intro y
      rw [stage, List.count_append, hcnt y, count_nextSegment_eq _ t hwfT hcnt y,
        tget_foldTrie 10 0 1 t t y hwfT hwfT hchk.1 (fun j hj => by omega)]
      simp only [zero_add, mul_one]
      rfl
    exact ih (k + 1) (foldTrie 10 0 1 t t) (recordHits t 31 hits)
      hstep_wf hrec.1 hstep_cnt hrec.2 hchk.2 m hm1 hm2

private lemma check130_true : checkFrom 130 (tinc 10 .empty 5) .empty = true := by
  decide +kernel

end A055183H1

theorem OMA.solution : OMA.R_oeis_a055183_R1_H2_R1.H1 := by
  intro m hm1 hm2 _
  have hwf0 : A055183H1.WF 10 (A055183H1.tinc 10 .empty 5) :=
    A055183H1.WF_tinc 10 .empty 5 trivial
  have hcnt0 : ∀ y, (stage 0).count y = A055183H1.tget 10 (A055183H1.tinc 10 .empty 5) y := by
    intro y
    rw [A055183H1.tget_tinc 10 .empty 5 y trivial (by decide)]
    by_cases h5 : 5 = y <;> simp [stage, A055183H1.tget, h5]
  exact A055183H1.checkFrom_sound 130 0 (A055183H1.tinc 10 .empty 5) .empty
    hwf0 (A055183H1.WF_empty 9) hcnt0 (fun _ h => by simp [A055183H1.tget] at h)
    A055183H1.check130_true m hm1 hm2
