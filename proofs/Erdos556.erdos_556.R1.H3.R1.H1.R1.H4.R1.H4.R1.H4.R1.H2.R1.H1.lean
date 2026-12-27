import OMAReductions.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1

/-!
# Proof of `Erdos556.erdos_556.R1.H3.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H1` (`CrossAndChordEngines`)

Self-contained kernel-verified Lean 4 proofs of all 7 sharp cycle, chord-kill, cross-cycle,
and pure-`Int` Delsarte PSD engines:
1. Sharp cyclic `{2..d+1}`-free bound `dCSharp`.
2. Sharp single-cycle edge bound `eCSharp` via 2-chord same-diagonal `C_{2(L-2r+1)}`.
3. Exact `1-chord+v` diagonal chord-kill (`alphaCycRuns`) + analytic `minFcapD1` & `minFcapD2`.
4. Theorem H3-2 Doubleton Cylinder 2-Row Cross-Cycle Bound (`1 <= d1 < d2`).
5. Theorem H3-1 General Equal-Length Cross-Cycle Bound (`d1 = d2 >= 2`).
6. Theorem H4-1C' Extremal Rotated-Grid Odd-`L` Degree-Cap Bound (`d1 = d2 = 1`, odd `L`).
7. Universal Pure-`Int` Tensor-Product PSD Delsarte Bound (`delsarte_tensor_bound`).
-/

section

open SimpleGraph Finset
open scoped Classical

/- ### Local Mirrors of Reduction Private Helpers (Definitionally Equal) -/

private def dCSharp (m d : ℕ) : ℕ :=
  let L := m + d
  if d = 1 then
    if L % 4 = 0 then L / 2
    else if L % 2 = 1 then (L - 1) / 2
    else (L - 2) / 2
  else if m - 3 ≤ d then 2
  else (2 * L) / (d + 3)

private def eCSharp (m d : ℕ) : ℕ :=
  let L := m + d
  if m - 2 ≤ d then 2 * L
  else 2 * L + (m - 2 - d) * (L / ((d + 3) / 2))

private lemma zmod_val_one {L : ℕ} [NeZero L] (h : 1 < L) : (1 : ZMod L).val = 1 := by
  simpa using ZMod.val_natCast_of_lt h

private lemma zmod_val_two {L : ℕ} [NeZero L] (h : 2 < L) : (2 : ZMod L).val = 2 := by
  simpa using ZMod.val_natCast_of_lt h

private lemma card_filter_split {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ hp hnp => hnp hp)]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]
  exact ⟨fun h => h.elim And.left And.left, fun hx => if hp : p x then Or.inl ⟨hx, hp⟩ else Or.inr ⟨hx, hp⟩⟩

private def isForbDelsarte (m d1 d2 dx dy : ℕ) : Bool :=
  let L1 := m + d1
  let L2 := m + d2
  let bad : ℕ → Bool := fun h => decide (m ≤ h ∧ h < m + d1)
  if dx = 0 ∧ dy = 0 then false
  else if dx = 0 then bad (1 + dy) || bad (1 + L1 - dy)
  else if dy = 0 then bad (1 + dx) || bad (1 + L2 - dx)
  else
    bad (1 + dx + dy) || bad (1 + dx + L1 - dy) ||
    bad (1 + L2 - dx + dy) || bad (1 + L2 - dx + L1 - dy)

private def minFcapD1 (L W0 : ℕ) : ℕ :=
  if 4 * W0 ≤ L then 0
  else
    let hi1 := min (W0 / 2) (L / 4)
    let vals : List ℕ :=
      (List.range (hi1 + 1)).flatMap fun n1 =>
        let n3_min := 4 * W0 - L - 3 * n1
        let n3_max := W0 - n1
        if n3_max < n3_min then []
        else
          (List.range (n3_max - n3_min + 1)).map fun k =>
            let n3 := n3_min + k
            (4 * n1 * n1 + W0 * n3) - (2 * n1 * min n1 n3 + 4 * n1 + 2 * n3)
    match vals with
    | [] => 0
    | v :: vs => vs.foldl min v

private def minFcapD2 (L W0 : ℕ) : ℕ :=
  if 4 * W0 ≤ L then 0
  else
    let c1 := (4 * W0 - L + 2) / 3
    6 * c1 * c1 - 8 * c1

private def alphaCycRuns (L : ℕ) (surv : ℕ → Bool) : ℕ :=
  if (List.range L).all surv then L / 2
  else
    match (List.range L).find? (fun i => !(surv i)) with
    | none => L / 2
    | some r0 =>
      let res := (List.range L).foldl (fun (st : ℕ × ℕ) idx =>
        if surv ((r0 + idx) % L) then (st.1 + 1, st.2)
        else (0, st.2 + (st.1 + 1) / 2)) (0, 0)
      res.2 + (res.1 + 1) / 2

private def eC1C2EqualGen (m d : ℕ) : ℕ :=
  let L := m + d
  let smax := dCSharp m d
  let best :=
    ((List.range (smax + 1)).flatMap fun ns =>
      let zs := ((d + 1) * ns + 1) / 2
      let rem_s := L - (ns + zs)
      let a1 := min ns (L / 4)
      let b1 := ns - a1
      (List.range (smax + 1)).map fun nt =>
        let zt := ((d + 1) * nt + 1) / 2
        let rem_t := L - (nt + zt)
        let a2 := min nt (L / 4)
        let b2 := nt - a2
        let main := if L % 2 = 1 then ns * nt else 2 * (a1 * a2 + b1 * b2)
        main + d * (rem_s + rem_t)).foldl max 0
  2 * best

private def h41cPrimeCaseA (L : ℕ) : ℕ :=
  let M := (L - 1) / 2
  ((List.range (M + 1)).flatMap fun ns =>
    let zs := if ns ≥ 1 then ns + 1 else 0
    let rem_s := L - (ns + zs)
    (List.range (M + 1)).map fun nt =>
      if ns = M ∧ nt = M then 0
      else
        let zt := if nt ≥ 1 then nt + 1 else 0
        let rem_t := L - (nt + zt)
        ns * nt + rem_s + rem_t).foldl max 0

namespace Erdos556EvenFinH2R1H1

/- ### Part 1: Alternating Cycle Builder and Side-Swap Duality -/

private lemma cycleGraph_adj_iff_aux {n : ℕ} [NeZero n] (hn : 3 ≤ n) (a b : Fin n) :
    (cycleGraph n).Adj a b ↔ (a - b = 1 ∨ b - a = 1) := by
  rw [SimpleGraph.cycleGraph_adj']
  have h1 : (1 : Fin n).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  constructor
  · rintro (h | h)
    · left; exact Fin.ext (by rw [h, h1])
    · right; exact Fin.ext (by rw [h, h1])
  · rintro (h | h)
    · left; rw [h, h1]
    · right; rw [h, h1]

private lemma cycle_of_alt {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 3 ≤ k)
    (u v : Fin k → V) (hu : Function.Injective u) (hv : Function.Injective v)
    (hdisj : ∀ i j : Fin k, u i ≠ v j)
    (h1 : ∀ i : Fin k, G.Adj (u i) (v i))
    (h2 : ∀ i : Fin k, G.Adj (v i) (u ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩)) :
    cycleGraph (2 * k) ⊑ G := by
  haveI : NeZero (2 * k) := ⟨by omega⟩
  let f : Fin (2 * k) → V := fun t =>
    if t.val % 2 = 0 then u ⟨t.val / 2, by omega⟩ else v ⟨t.val / 2, by omega⟩
  have hfinj : Function.Injective f := by
    intro a b hab; dsimp only [f] at hab
    split_ifs at hab with ha hb hb'
    · exact Fin.ext (by have := Fin.mk.inj (hu hab); omega)
    · exact absurd hab (hdisj _ _)
    · exact absurd hab.symm (hdisj _ _)
    · exact Fin.ext (by have := Fin.mk.inj (hv hab); omega)
  refine ⟨⟨⟨f, ?_⟩, hfinj⟩⟩
  have hstep : ∀ a b : Fin (2 * k), b - a = 1 → G.Adj (f a) (f b) := by
    intro a b hba
    have ha := a.isLt; have hb := b.isLt
    have hbval : b.val = (a.val + 1) % (2 * k) := by
      have h1' : b = a + 1 := eq_add_of_sub_eq' hba
      rw [h1', Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2 * k)]
    dsimp only [f]
    by_cases hae : a.val % 2 = 0
    · have hbo : b.val % 2 = 1 := by
        rw [hbval]
        by_cases hlt : a.val + 1 < 2 * k
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · omega
      have hdiv : b.val / 2 = a.val / 2 := by
        rw [hbval, Nat.mod_eq_of_lt (by omega)]; omega
      rw [if_pos hae, if_neg (by omega)]
      have heq : (⟨b.val / 2, by omega⟩ : Fin k) = ⟨a.val / 2, by omega⟩ := Fin.ext hdiv
      rw [heq]; exact h1 ⟨a.val / 2, by omega⟩
    · have hbe : b.val % 2 = 0 := by
        rw [hbval]
        by_cases hlt : a.val + 1 < 2 * k
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · have : a.val + 1 = 2 * k := by omega
          rw [this, Nat.mod_self]
      have hdiv : b.val / 2 = (a.val / 2 + 1) % k := by
        rw [hbval]
        by_cases hlt : a.val + 1 < 2 * k
        · rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]; omega
        · have : a.val + 1 = 2 * k := by omega
          rw [this, Nat.mod_self]; simp
          have : a.val / 2 + 1 = k := by omega
          rw [this, Nat.mod_self]
      rw [if_neg hae, if_pos hbe]
      have heq : (⟨b.val / 2, by omega⟩ : Fin k) = ⟨(a.val / 2 + 1) % k, Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext hdiv
      rw [heq]; exact h2 ⟨a.val / 2, by omega⟩
  intro a b hab
  rcases (cycleGraph_adj_iff_aux (by omega : 3 ≤ 2 * k) a b).mp hab with h | h
  · exact (hstep b a h).symm
  · exact hstep a b h

private lemma cycle_of_seq {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 3 ≤ k)
    (f : Fin (2 * k) → V) (hinj : Function.Injective f)
    (hstep : ∀ i : Fin (2 * k), G.Adj (f i) (f ⟨(i.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩)) :
    cycleGraph (2 * k) ⊑ G := by
  haveI : NeZero (2 * k) := ⟨by omega⟩
  refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  have h1 : ∀ a b : Fin (2 * k), b - a = 1 → G.Adj (f a) (f b) := by
    intro a b hba
    have hbval : b.val = (a.val + 1) % (2 * k) := by
      have h1' : b = a + 1 := eq_add_of_sub_eq' hba
      rw [h1', Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2 * k)]
    have hb : b = ⟨(a.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩ := Fin.ext hbval
    rw [hb]; exact hstep a
  intro a b hab
  rcases (cycleGraph_adj_iff_aux (by omega : 3 ≤ 2 * k) a b).mp hab with h | h
  · exact (h1 b a h).symm
  · exact h1 a b h

/- ### Part 2: Cyclic `{1..r}`-Free and Sharp `{2..d+1}`-Free Bounds (`dCSharp`) -/

private lemma zmod_forb_1_to_r_le {L r : ℕ} [NeZero L] (hr : 1 ≤ r) (hLr : r + 1 ≤ L)
    (S : Finset (ZMod L))
    (hforb : ∀ x ∈ S, ∀ j : ℕ, 1 ≤ j → j ≤ r → x + (j : ZMod L) ∉ S) :
    (r + 1) * S.card ≤ L := by
  have hdisj : Set.PairwiseDisjoint (Finset.range (r + 1) : Set ℕ) (fun j => S.image (fun x => x + (j : ZMod L))) := by
    intro j1 hj1 j2 hj2 hne
    rw [Finset.mem_coe, Finset.mem_range] at hj1 hj2
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.mp hz1
    obtain ⟨x2, hx2, heq⟩ := Finset.mem_image.mp hz2
    by_cases hlt : j1 < j2
    · have hx : x2 + ((j2 - j1 : ℕ) : ZMod L) = x1 := by
        rw [Nat.cast_sub (by omega)]; linear_combination heq
      exact hforb x2 hx2 (j2 - j1) (by omega) (by omega) (hx ▸ hx1)
    · have hx : x1 + ((j1 - j2 : ℕ) : ZMod L) = x2 := by
        rw [Nat.cast_sub (by omega)]; linear_combination -heq
      exact hforb x1 hx1 (j1 - j2) (by omega) (by omega) (hx ▸ hx2)
  have hcard : ((Finset.range (r + 1)).biUnion (fun j => S.image (fun x => x + (j : ZMod L)))).card =
      (r + 1) * S.card := by
    rw [Finset.card_biUnion hdisj]
    have heach : ∀ j ∈ Finset.range (r + 1), (S.image (fun x => x + (j : ZMod L))).card = S.card := fun j _ =>
      Finset.card_image_of_injective S (add_left_injective _)
    rw [Finset.sum_congr rfl heach, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hle : ((Finset.range (r + 1)).biUnion (fun j => S.image (fun x => x + (j : ZMod L)))).card ≤
      (Finset.univ : Finset (ZMod L)).card := Finset.card_le_card (Finset.subset_univ _)
  rw [hcard, Finset.card_univ, ZMod.card] at hle
  exact hle

private lemma zmod_forb2_sharp {L : ℕ} [NeZero L] (hL : 4 ≤ L)
    (S : Finset (ZMod L)) (hforb : ∀ x ∈ S, x + 2 ∉ S) :
    S.card ≤ if L % 4 = 0 then L / 2 else if L % 2 = 1 then (L - 1) / 2 else (L - 2) / 2 := by
  by_cases hodd : L % 2 = 1
  · have hdisj : Disjoint S (S.image (fun x => x + 2)) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz2
      exact hforb x hx hz1
    have h2S : 2 * S.card ≤ L := by
      have h1 : (S ∪ S.image (fun x => x + 2)).card ≤ (Finset.univ : Finset (ZMod L)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective S (add_left_injective _),
        Finset.card_univ, ZMod.card] at h1
      omega
    have h4 : L % 4 ≠ 0 := by omega
    rw [if_neg h4, if_pos hodd]; omega
  · set k := L / 2
    have hLk : L = 2 * k := by omega
    have hk : 2 ≤ k := by omega
    haveI : NeZero k := ⟨by omega⟩
    let S0 : Finset (ZMod k) := Finset.univ.filter fun j : ZMod k => ((2 * j.val : ℕ) : ZMod L) ∈ S
    let S1 : Finset (ZMod k) := Finset.univ.filter fun j : ZMod k => ((2 * j.val + 1 : ℕ) : ZMod L) ∈ S
    have hforb0 : ∀ j ∈ S0, j + 1 ∉ S0 := by
      intro j hj hj1
      have hj' := (Finset.mem_filter.mp hj).2
      have hj1' := (Finset.mem_filter.mp hj1).2
      have hval : (j + 1).val = (j.val + 1) % k := by
        rw [ZMod.val_add, ZMod.val_one_eq_one_mod]; simp [Nat.add_mod, Nat.mod_mod]
      have hcast : ((2 * (j + 1).val : ℕ) : ZMod L) = ((2 * j.val : ℕ) : ZMod L) + 2 := by
        rw [hval]
        by_cases hlt : j.val + 1 < k
        · rw [Nat.mod_eq_of_lt hlt]; push_cast; ring
        · have hjlt := j.val_lt
          have hjeq : j.val + 1 = k := by omega
          rw [hjeq, Nat.mod_self]
          have : (2 * j.val + 2 : ℕ) = L := by omega
          have hL0 : ((L : ℕ) : ZMod L) = 0 := ZMod.natCast_self L
          calc ((2 * 0 : ℕ) : ZMod L) = 0 := by simp
            _ = ((L : ℕ) : ZMod L) := hL0.symm
            _ = ((2 * j.val + 2 : ℕ) : ZMod L) := by rw [this]
            _ = ((2 * j.val : ℕ) : ZMod L) + 2 := by push_cast; ring
      rw [hcast] at hj1'; exact hforb _ hj' hj1'
    have hforb1 : ∀ j ∈ S1, j + 1 ∉ S1 := by
      intro j hj hj1
      have hj' := (Finset.mem_filter.mp hj).2
      have hj1' := (Finset.mem_filter.mp hj1).2
      have hval : (j + 1).val = (j.val + 1) % k := by
        rw [ZMod.val_add, ZMod.val_one_eq_one_mod]; simp [Nat.add_mod, Nat.mod_mod]
      have hcast : ((2 * (j + 1).val + 1 : ℕ) : ZMod L) = ((2 * j.val + 1 : ℕ) : ZMod L) + 2 := by
        rw [hval]
        by_cases hlt : j.val + 1 < k
        · rw [Nat.mod_eq_of_lt hlt]; push_cast; ring
        · have hjlt := j.val_lt
          have hjeq : j.val + 1 = k := by omega
          rw [hjeq, Nat.mod_self]
          have : (2 * j.val + 1 + 2 : ℕ) = L + 1 := by omega
          have hL0 : ((L : ℕ) : ZMod L) = 0 := ZMod.natCast_self L
          calc ((2 * 0 + 1 : ℕ) : ZMod L) = 1 := by simp
            _ = ((L : ℕ) : ZMod L) + 1 := by rw [hL0, zero_add]
            _ = ((L + 1 : ℕ) : ZMod L) := by push_cast; rfl
            _ = ((2 * j.val + 1 + 2 : ℕ) : ZMod L) := by rw [this]
            _ = ((2 * j.val + 1 : ℕ) : ZMod L) + 2 := by push_cast; ring
      rw [hcast] at hj1'; exact hforb _ hj' hj1'
    have hS0 : 2 * S0.card ≤ k := zmod_forb_1_to_r_le (r := 1) le_rfl hk S0 (fun x hx j hj1 hj2 => by
      have hj : j = 1 := by omega
      subst hj; simpa using hforb0 x hx)
    have hS1 : 2 * S1.card ≤ k := zmod_forb_1_to_r_le (r := 1) le_rfl hk S1 (fun x hx j hj1 hj2 => by
      have hj : j = 1 := by omega
      subst hj; simpa using hforb1 x hx)
    have hScard : S.card ≤ S0.card + S1.card := by
      have hsplit : S.card = (S.filter fun x => x.val % 2 = 0).card + (S.filter fun x => x.val % 2 ≠ 0).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
        · rw [Finset.disjoint_left]; intro x h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have h0le : (S.filter fun x => x.val % 2 = 0).card ≤ S0.card := by
        refine Finset.card_le_card_of_injOn (fun x : ZMod L => ((x.val / 2 : ℕ) : ZMod k)) ?_ ?_
        · intro x hx; rw [Finset.mem_coe, Finset.mem_filter] at hx
          have hlt : x.val / 2 < k := by have := x.val_lt; omega
          refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
          rw [ZMod.val_natCast_of_lt hlt]
          have : 2 * (x.val / 2) = x.val := by omega
          rw [this, ZMod.natCast_zmod_val]; exact hx.1
        · intro x1 hx1 x2 hx2 heq
          rw [Finset.mem_coe, Finset.mem_filter] at hx1 hx2
          have h1 : x1.val / 2 < k := by have := x1.val_lt; omega
          have h2 : x2.val / 2 < k := by have := x2.val_lt; omega
          have hv := congrArg ZMod.val heq
          rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
          exact (ZMod.val_injective L) (by omega)
      have h1le : (S.filter fun x => x.val % 2 ≠ 0).card ≤ S1.card := by
        refine Finset.card_le_card_of_injOn (fun x : ZMod L => ((x.val / 2 : ℕ) : ZMod k)) ?_ ?_
        · intro x hx; rw [Finset.mem_coe, Finset.mem_filter] at hx
          have hlt : x.val / 2 < k := by have := x.val_lt; omega
          refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
          rw [ZMod.val_natCast_of_lt hlt]
          have : 2 * (x.val / 2) + 1 = x.val := by omega
          rw [this, ZMod.natCast_zmod_val]; exact hx.1
        · intro x1 hx1 x2 hx2 heq
          rw [Finset.mem_coe, Finset.mem_filter] at hx1 hx2
          have h1 : x1.val / 2 < k := by have := x1.val_lt; omega
          have h2 : x2.val / 2 < k := by have := x2.val_lt; omega
          have hv := congrArg ZMod.val heq
          rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
          exact (ZMod.val_injective L) (by omega)
      omega
    split_ifs <;> omega

/-- Cyclic `{2, 4}`-free bound on `ZMod L` (`L >= 6`): `2 * (L / 6)` if `L` even, `L / 3` if `L` odd. -/
private lemma zmod_forb24_sharp {L : ℕ} [NeZero L] (hL : 6 ≤ L)
    (S : Finset (ZMod L)) (h2 : ∀ x ∈ S, x + 2 ∉ S) (h4 : ∀ x ∈ S, x + 4 ∉ S) :
    S.card ≤ if L % 2 = 0 then 2 * (L / 6) else L / 3 := by
  by_cases heven : L % 2 = 0
  · rw [if_pos heven]
    set k := L / 2
    have hLk : L = 2 * k := by omega
    have hk : 3 ≤ k := by omega
    haveI : NeZero k := ⟨by omega⟩
    let S0 : Finset (ZMod k) := Finset.univ.filter fun j : ZMod k => ((2 * j.val : ℕ) : ZMod L) ∈ S
    let S1 : Finset (ZMod k) := Finset.univ.filter fun j : ZMod k => ((2 * j.val + 1 : ℕ) : ZMod L) ∈ S
    have hshift : ∀ (j : ZMod k) (r : ℕ) (p : ℕ), r ≤ 2 →
        ((2 * (j + (r : ZMod k)).val + p : ℕ) : ZMod L) = ((2 * j.val + p : ℕ) : ZMod L) + ((2 * r : ℕ) : ZMod L) := by
      intro j r p hr
      have hval : (j + (r : ZMod k)).val = (j.val + r) % k := by
        rw [ZMod.val_add, ZMod.val_natCast_of_lt (by omega)]
      rw [hval]
      have hL0 : ((L : ℕ) : ZMod L) = 0 := ZMod.natCast_self L
      by_cases hlt : j.val + r < k
      · rw [Nat.mod_eq_of_lt hlt]; push_cast; ring
      · have hjlt := j.val_lt
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have heq : 2 * (j.val + r - k) + p + L = 2 * j.val + p + 2 * r := by omega
        have hcast : ((2 * (j.val + r - k) + p + L : ℕ) : ZMod L) = ((2 * j.val + p + 2 * r : ℕ) : ZMod L) :=
          congrArg Nat.cast heq
        push_cast at hcast; rw [hL0] at hcast; push_cast; linear_combination hcast
    have hS0 : 3 * S0.card ≤ k := zmod_forb_1_to_r_le (r := 2) (by omega) hk S0 (fun j hj r hr1 hr2 hjr => by
      have hj' := (Finset.mem_filter.mp hj).2
      have hjr' := (Finset.mem_filter.mp hjr).2
      have hs := hshift j r 0 hr2; simp only [add_zero] at hs
      rw [hs] at hjr'
      rcases (show r = 1 ∨ r = 2 by omega) with rfl | rfl
      · exact h2 _ hj' (by simpa using hjr')
      · exact h4 _ hj' (by simpa using hjr'))
    have hS1 : 3 * S1.card ≤ k := zmod_forb_1_to_r_le (r := 2) (by omega) hk S1 (fun j hj r hr1 hr2 hjr => by
      have hj' := (Finset.mem_filter.mp hj).2
      have hjr' := (Finset.mem_filter.mp hjr).2
      have hs := hshift j r 1 hr2
      rw [hs] at hjr'
      rcases (show r = 1 ∨ r = 2 by omega) with rfl | rfl
      · exact h2 _ hj' (by simpa using hjr')
      · exact h4 _ hj' (by simpa using hjr'))
    have hScard : S.card ≤ S0.card + S1.card := by
      have hsplit : S.card = (S.filter fun x => x.val % 2 = 0).card + (S.filter fun x => x.val % 2 ≠ 0).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
        · rw [Finset.disjoint_left]; intro x h1 h2; exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have h0le : (S.filter fun x => x.val % 2 = 0).card ≤ S0.card := by
        refine Finset.card_le_card_of_injOn (fun x : ZMod L => ((x.val / 2 : ℕ) : ZMod k)) ?_ ?_
        · intro x hx; rw [Finset.mem_coe, Finset.mem_filter] at hx
          have hlt : x.val / 2 < k := by have := x.val_lt; omega
          refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
          rw [ZMod.val_natCast_of_lt hlt]
          have : 2 * (x.val / 2) = x.val := by omega
          rw [this, ZMod.natCast_zmod_val]; exact hx.1
        · intro x1 hx1 x2 hx2 heq
          rw [Finset.mem_coe, Finset.mem_filter] at hx1 hx2
          have h1 : x1.val / 2 < k := by have := x1.val_lt; omega
          have h2 : x2.val / 2 < k := by have := x2.val_lt; omega
          have hv := congrArg ZMod.val heq
          rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
          exact (ZMod.val_injective L) (by omega)
      have h1le : (S.filter fun x => x.val % 2 ≠ 0).card ≤ S1.card := by
        refine Finset.card_le_card_of_injOn (fun x : ZMod L => ((x.val / 2 : ℕ) : ZMod k)) ?_ ?_
        · intro x hx; rw [Finset.mem_coe, Finset.mem_filter] at hx
          have hlt : x.val / 2 < k := by have := x.val_lt; omega
          refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
          rw [ZMod.val_natCast_of_lt hlt]
          have : 2 * (x.val / 2) + 1 = x.val := by omega
          rw [this, ZMod.natCast_zmod_val]; exact hx.1
        · intro x1 hx1 x2 hx2 heq
          rw [Finset.mem_coe, Finset.mem_filter] at hx1 hx2
          have h1 : x1.val / 2 < k := by have := x1.val_lt; omega
          have h2 : x2.val / 2 < k := by have := x2.val_lt; omega
          have hv := congrArg ZMod.val heq
          rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
          exact (ZMod.val_injective L) (by omega)
      omega
    omega
  · rw [if_neg heven]
    -- `S`, `S + 2`, `S + 4` are pairwise disjoint in `ZMod L`!
    have h02 : Disjoint S (S.image (· + 2)) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz2; exact h2 x hx hz1
    have h04 : Disjoint S (S.image (· + 4)) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz2; exact h4 x hx hz1
    have h24 : Disjoint (S.image (· + 2)) (S.image (· + 4)) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      obtain ⟨x1, hx1, rfl⟩ := Finset.mem_image.mp hz1
      obtain ⟨x2, hx2, heq⟩ := Finset.mem_image.mp hz2
      have : x2 + 2 = x1 := by linear_combination heq
      exact h2 x2 hx2 (this ▸ hx1)
    have h3S : 3 * S.card ≤ L := by
      have hu : (S ∪ S.image (· + 2) ∪ S.image (· + 4)).card ≤ (Finset.univ : Finset (ZMod L)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h04, h24⟩),
        Finset.card_union_of_disjoint h02,
        Finset.card_image_of_injective S (add_left_injective _),
        Finset.card_image_of_injective S (add_left_injective _),
        Finset.card_univ, ZMod.card] at hu
      omega
    omega

private lemma zmod_forb_d_ge2_sharp {m d : ℕ} [NeZero (m + d)] (hm : 5 ≤ m) (hd : 2 ≤ d)
    (S : Finset (ZMod (m + d)))
    (hforb : ∀ x ∈ S, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + (t : ZMod (m + d)) ∉ S) :
    S.card ≤ if m - 3 ≤ d then 2 else (2 * (m + d)) / (d + 3) := by
  let L := m + d
  have hL : 7 ≤ L := by omega
  by_cases hle2 : S.card ≤ 2
  · split_ifs with hsmall
    · exact hle2
    · have : 2 * (d + 3) ≤ 2 * (m + d) := by omega
      exact le_trans hle2 ((Nat.le_div_iff_mul_le (by omega : 0 < d + 3)).mpr this)
  · push Not at hle2
    let S1 : Finset (ZMod L) := S.filter fun x => x + 1 ∈ S
    let Heads : Finset (ZMod L) := S.filter fun x => x - 1 ∉ S
    have hS1_sub : S1 ⊆ Heads := by
      intro x hx
      have hxS := (Finset.mem_filter.mp hx).1
      have hx1 := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨hxS, fun hm1 => ?_⟩
      have heq : (x - 1) + (2 : ZMod L) = x + 1 := by ring
      exact hforb (x - 1) hm1 2 le_rfl (by omega) (heq ▸ hx1)
    have hS_sub : S ⊆ Heads ∪ S1.image (fun x => x + 1) := by
      intro x hx
      by_cases hm1 : x - 1 ∈ S
      · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x - 1, Finset.mem_filter.mpr ⟨hm1, by simpa using hx⟩, by ring⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hm1⟩)
    have hScard_le : S.card ≤ Heads.card + S1.card := by
      calc S.card ≤ (Heads ∪ S1.image (fun x => x + 1)).card := Finset.card_le_card hS_sub
        _ ≤ Heads.card + (S1.image (fun x => x + 1)).card := Finset.card_union_le _ _
        _ = Heads.card + S1.card := by rw [Finset.card_image_of_injective S1 (add_left_injective _)]
    let B : ZMod L → Finset (ZMod L) := fun h =>
      (Finset.range (if h ∈ S1 then d + 3 else d + 2)).image (fun j : ℕ => h + (j : ZMod L))
    have hB_card : ∀ h ∈ Heads, (B h).card = if h ∈ S1 then d + 3 else d + 2 := fun h _ => by
      dsimp only [B]; rw [Finset.card_image_of_injOn]
      · simp
      · intro j1 hj1 j2 hj2 heq; rw [Finset.mem_coe, Finset.mem_range] at hj1 hj2
        have hlt1 : j1 < L := by split_ifs at hj1 <;> omega
        have hlt2 : j2 < L := by split_ifs at hj2 <;> omega
        have hv := congrArg ZMod.val (add_left_cancel heq)
        rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
    have hB_disj : (Heads : Set (ZMod L)).PairwiseDisjoint B := by
      intro h1 hh1 h2 hh2 hne
      rw [Finset.mem_coe] at hh1 hh2
      have hh1S := (Finset.mem_filter.mp hh1).1; have hh2S := (Finset.mem_filter.mp hh2).1
      have hh1m := (Finset.mem_filter.mp hh1).2; have hh2m := (Finset.mem_filter.mp hh2).2
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro z hz1 hz2
      obtain ⟨j1, hj1, rfl⟩ := Finset.mem_image.mp hz1
      obtain ⟨j2, hj2, heq⟩ := Finset.mem_image.mp hz2
      rw [Finset.mem_range] at hj1 hj2
      by_cases hlt : j1 < j2
      · have hdiff : h2 + ((j2 - j1 : ℕ) : ZMod L) = h1 := by
          rw [Nat.cast_sub (by omega)]; linear_combination heq
        by_cases h1eq : j2 - j1 = 1
        · have : h1 - 1 = h2 := by rw [h1eq] at hdiff; linear_combination -hdiff
          exact hh1m (this ▸ hh2S)
        · by_cases h2s1 : h2 ∈ S1
          · rw [if_pos h2s1] at hj2
            by_cases htop : j2 - j1 = d + 2
            · have h2p1 : h2 + 1 ∈ S := (Finset.mem_filter.mp h2s1).2
              have hstep : (h2 + 1) + ((d + 1 : ℕ) : ZMod L) = h1 := by
                rw [htop] at hdiff; push_cast at hdiff ⊢; linear_combination hdiff
              exact hforb (h2 + 1) h2p1 (d + 1) (by omega) le_rfl (hstep ▸ hh1S)
            · exact hforb h2 hh2S (j2 - j1) (by omega) (by omega) (hdiff ▸ hh1S)
          · rw [if_neg h2s1] at hj2
            exact hforb h2 hh2S (j2 - j1) (by omega) (by omega) (hdiff ▸ hh1S)
      · have hgt : j2 < j1 := by
          by_contra hle; have hjeq : j1 = j2 := by omega
          subst hjeq; exact hne (add_right_cancel heq).symm
        have hdiff : h1 + ((j1 - j2 : ℕ) : ZMod L) = h2 := by
          rw [Nat.cast_sub (by omega)]; linear_combination -heq
        by_cases h1eq : j1 - j2 = 1
        · have : h2 - 1 = h1 := by rw [h1eq] at hdiff; linear_combination -hdiff
          exact hh2m (this ▸ hh1S)
        · by_cases h1s1 : h1 ∈ S1
          · rw [if_pos h1s1] at hj1
            by_cases htop : j1 - j2 = d + 2
            · have h1p1 : h1 + 1 ∈ S := (Finset.mem_filter.mp h1s1).2
              have hstep : (h1 + 1) + ((d + 1 : ℕ) : ZMod L) = h2 := by
                rw [htop] at hdiff; push_cast at hdiff ⊢; linear_combination hdiff
              exact hforb (h1 + 1) h1p1 (d + 1) (by omega) le_rfl (hstep ▸ hh2S)
            · exact hforb h1 hh1S (j1 - j2) (by omega) (by omega) (hdiff ▸ hh2S)
          · rw [if_neg h1s1] at hj1
            exact hforb h1 hh1S (j1 - j2) (by omega) (by omega) (hdiff ▸ hh2S)
    have hsum_le : ∑ h ∈ Heads, (B h).card ≤ L := by
      have h1 : (Heads.biUnion B).card ≤ (Finset.univ : Finset (ZMod L)).card := Finset.card_le_card (Finset.subset_univ _)
      rw [Finset.card_biUnion hB_disj, Finset.card_univ, ZMod.card] at h1; exact h1
    have hsum_eq : ∑ h ∈ Heads, (B h).card = Heads.card * (d + 2) + S1.card := by
      rw [Finset.sum_congr rfl hB_card]
      have hsplit : ∑ h ∈ Heads, (if h ∈ S1 then d + 3 else d + 2) =
          (∑ h ∈ Heads, (d + 2)) + (∑ h ∈ Heads, if h ∈ S1 then 1 else 0) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun h _ => ?_; split_ifs <;> omega
      rw [hsplit, Finset.sum_const, smul_eq_mul, Finset.sum_boole]
      have hfilt : Heads.filter (fun h => h ∈ S1) = S1 := by
        ext x; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hS1_sub h, h⟩⟩
      rw [hfilt]; simp
    have hS1_le_H : S1.card ≤ Heads.card := Finset.card_le_card hS1_sub
    have hkey : Heads.card * (d + 2) + S1.card ≤ L := by omega
    split_ifs with hsmall
    · have : 2 * d + 5 ≤ Heads.card * (d + 2) + S1.card := by
        by_cases hH3 : 3 ≤ Heads.card
        · nlinarith
        · have : Heads.card = 2 := by omega
          have : 1 ≤ S1.card := by omega
          nlinarith
      omega
    · have hmul : S.card * (d + 3) ≤ 2 * L := by nlinarith
      exact (Nat.le_div_iff_mul_le (by omega : 0 < d + 3)).mpr hmul

private theorem engine_dCSharp :
    ∀ (m d : ℕ) [NeZero (m + d)], 5 ≤ m → 1 ≤ d →
      ∀ S : Finset (ZMod (m + d)),
        (∀ x ∈ S, ∀ t : ℕ, 2 ≤ t → t ≤ d + 1 → x + (t : ZMod (m + d)) ∉ S) →
        S.card ≤ dCSharp m d := by
  intro m d _ hm hd S hforb
  unfold dCSharp
  by_cases hd1 : d = 1
  · subst hd1; rw [if_pos rfl]
    have hle := zmod_forb2_sharp (by omega) S (fun x hx => by simpa using hforb x hx 2 le_rfl (by omega))
    split_ifs at hle ⊢ <;> omega
  · rw [if_neg hd1]; exact zmod_forb_d_ge2_sharp hm (by omega) S hforb

/- ### Part 3: Sharp Single-Cycle Edge Bound (`eCSharp`) -/

private lemma single_chord_cycles {L : ℕ} (hL : 6 ≤ L)
    (G : SimpleGraph (Fin L ⊕ Fin L))
    (ha : ∀ i : Fin L, G.Adj (Sum.inl i) (Sum.inr i))
    (hb : ∀ i : Fin L, G.Adj (Sum.inr i) (Sum.inl ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩))
    (p q : Fin L) (hch : G.Adj (Sum.inl p) (Sum.inr q)) :
    let t := (p.val + L - q.val) % L
    (3 ≤ t → t < L → cycleGraph (2 * t) ⊑ G) ∧
    (2 ≤ t → t + 2 ≤ L → cycleGraph (2 * (L - t + 1)) ⊑ G) := by
  intro t
  have ht_lt : t < L := Nat.mod_lt _ (by omega)
  constructor
  · intro ht3 _
    let u : Fin t → Fin L ⊕ Fin L := fun i => Sum.inl ⟨(q.val + 1 + i.val) % L, Nat.mod_lt _ (by omega)⟩
    let v : Fin t → Fin L ⊕ Fin L := fun i =>
      if i.val + 1 < t then Sum.inr ⟨(q.val + 1 + i.val) % L, Nat.mod_lt _ (by omega)⟩ else Sum.inr q
    refine cycle_of_alt ht3 u v ?_ ?_ ?_ ?_ ?_
    · intro i j hij
      have h := Fin.mk.inj (Sum.inl.inj hij)
      have hi := i.isLt; have hj := j.isLt; have hq := q.isLt
      have ha1 : (q.val + 1 + i.val) % L = if q.val + 1 + i.val < L then q.val + 1 + i.val else q.val + 1 + i.val - L := by
        by_cases hc : q.val + 1 + i.val < L
        · rw [if_pos hc, Nat.mod_eq_of_lt hc]
        · rw [if_neg hc, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have ha2 : (q.val + 1 + j.val) % L = if q.val + 1 + j.val < L then q.val + 1 + j.val else q.val + 1 + j.val - L := by
        by_cases hc : q.val + 1 + j.val < L
        · rw [if_pos hc, Nat.mod_eq_of_lt hc]
        · rw [if_neg hc, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [ha1, ha2] at h; split_ifs at h <;> exact Fin.ext (by omega)
    · intro i j hij; dsimp only [v] at hij
      have hi := i.isLt; have hj := j.isLt; have hq := q.isLt
      split_ifs at hij with h1 h2 h2'
      · have h := Fin.mk.inj (Sum.inr.inj hij)
        have ha1 : (q.val + 1 + i.val) % L = if q.val + 1 + i.val < L then q.val + 1 + i.val else q.val + 1 + i.val - L := by
          by_cases hc : q.val + 1 + i.val < L
          · rw [if_pos hc, Nat.mod_eq_of_lt hc]
          · rw [if_neg hc, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have ha2 : (q.val + 1 + j.val) % L = if q.val + 1 + j.val < L then q.val + 1 + j.val else q.val + 1 + j.val - L := by
          by_cases hc : q.val + 1 + j.val < L
          · rw [if_pos hc, Nat.mod_eq_of_lt hc]
          · rw [if_neg hc, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [ha1, ha2] at h; split_ifs at h <;> exact Fin.ext (by omega)
      · have h := Fin.mk.inj (Sum.inr.inj hij)
        have ha1 : (q.val + 1 + i.val) % L = if q.val + 1 + i.val < L then q.val + 1 + i.val else q.val + 1 + i.val - L := by
          by_cases hc : q.val + 1 + i.val < L
          · rw [if_pos hc, Nat.mod_eq_of_lt hc]
          · rw [if_neg hc, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [ha1] at h; split_ifs at h <;> omega
      · have h := Fin.mk.inj (Sum.inr.inj hij)
        have ha2 : (q.val + 1 + j.val) % L = if q.val + 1 + j.val < L then q.val + 1 + j.val else q.val + 1 + j.val - L := by
          by_cases hc : q.val + 1 + j.val < L
          · rw [if_pos hc, Nat.mod_eq_of_lt hc]
          · rw [if_neg hc, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [ha2] at h; split_ifs at h <;> omega
      · exact Fin.ext (by omega)
    · intro i j; dsimp only [u, v]; split_ifs <;> simp
    · intro i; dsimp only [u, v]
      by_cases hlast : i.val + 1 < t
      · rw [if_pos hlast]; exact ha _
      · rw [if_neg hlast]
        have hi : i.val = t - 1 := by have := i.isLt; omega
        have hp_eq : (⟨(q.val + 1 + i.val) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = p := by
          apply Fin.ext; dsimp
          have hp := p.isLt; have hq := q.isLt
          have h1 : q.val + 1 + i.val = q.val + t := by omega
          rw [h1]
          have htdef : t = if q.val ≤ p.val then p.val - q.val else p.val + L - q.val := by
            dsimp only [t]; by_cases hqp : q.val ≤ p.val
            · rw [if_pos hqp]; have : p.val + L - q.val = L + (p.val - q.val) := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            · rw [if_neg hqp, Nat.mod_eq_of_lt (by omega)]
          rw [htdef]; split_ifs with hqp
          · have : q.val + (p.val - q.val) = p.val := by omega
            rw [this, Nat.mod_eq_of_lt hp]
          · have : q.val + (p.val + L - q.val) = L + p.val := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hp]
        rw [hp_eq]; exact hch
    · intro i; dsimp only [u, v]
      by_cases hlast : i.val + 1 < t
      · simp only [if_pos hlast, Nat.mod_eq_of_lt hlast]
        have hstep := hb ⟨(q.val + 1 + i.val) % L, Nat.mod_lt _ (by omega)⟩
        convert hstep using 2; apply Fin.ext; dsimp
        simp only [Nat.mod_add_mod]; congr 1
      · have hmod : (i.val + 1) % t = 0 := by
          have : i.val + 1 = t := by have := i.isLt; omega
          rw [this, Nat.mod_self]
        simp only [if_neg hlast, hmod]; simpa using hb q
  · intro ht2 ht_le
    set k := L - t + 1
    have hk3 : 3 ≤ k := by omega
    let u : Fin k → Fin L ⊕ Fin L := fun i => Sum.inl ⟨(p.val + i.val) % L, Nat.mod_lt _ (by omega)⟩
    let v : Fin k → Fin L ⊕ Fin L := fun i => Sum.inr ⟨(p.val + i.val) % L, Nat.mod_lt _ (by omega)⟩
    refine cycle_of_alt hk3 u v ?_ ?_ ?_ ?_ ?_
    · intro i j hij; have h := Fin.mk.inj (Sum.inl.inj hij)
      have hi := i.isLt; have hj := j.isLt; have hp := p.isLt
      have ha1 : (p.val + i.val) % L = if p.val + i.val < L then p.val + i.val else p.val + i.val - L := by
        by_cases hc : p.val + i.val < L
        · rw [if_pos hc, Nat.mod_eq_of_lt hc]
        · rw [if_neg hc, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have ha2 : (p.val + j.val) % L = if p.val + j.val < L then p.val + j.val else p.val + j.val - L := by
        by_cases hc : p.val + j.val < L
        · rw [if_pos hc, Nat.mod_eq_of_lt hc]
        · rw [if_neg hc, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [ha1, ha2] at h; split_ifs at h <;> exact Fin.ext (by omega)
    · intro i j hij; have h := Fin.mk.inj (Sum.inr.inj hij)
      have hi := i.isLt; have hj := j.isLt; have hp := p.isLt
      have ha1 : (p.val + i.val) % L = if p.val + i.val < L then p.val + i.val else p.val + i.val - L := by
        by_cases hc : p.val + i.val < L
        · rw [if_pos hc, Nat.mod_eq_of_lt hc]
        · rw [if_neg hc, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have ha2 : (p.val + j.val) % L = if p.val + j.val < L then p.val + j.val else p.val + j.val - L := by
        by_cases hc : p.val + j.val < L
        · rw [if_pos hc, Nat.mod_eq_of_lt hc]
        · rw [if_neg hc, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [ha1, ha2] at h; split_ifs at h <;> exact Fin.ext (by omega)
    · intro i j; simp [u, v]
    · intro i; exact ha _
    · intro i; dsimp only [u, v]
      by_cases hlast : i.val + 1 < k
      · simp only [Nat.mod_eq_of_lt hlast]
        have hstep := hb ⟨(p.val + i.val) % L, Nat.mod_lt _ (by omega)⟩
        convert hstep using 2; apply Fin.ext; dsimp
        simp only [Nat.mod_add_mod]; congr 1
      · have hmod : (i.val + 1) % k = 0 := by
          have : i.val + 1 = k := by have := i.isLt; omega
          rw [this, Nat.mod_self]
        simp only [hmod]
        have hi : i.val = L - t := by have := i.isLt; omega
        have hq_eq : (⟨(p.val + i.val) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = q := by
          apply Fin.ext; dsimp
          have hp := p.isLt; have hq := q.isLt
          have htdef : t = if q.val ≤ p.val then p.val - q.val else p.val + L - q.val := by
            dsimp only [t]; by_cases hqp : q.val ≤ p.val
            · rw [if_pos hqp]; have : p.val + L - q.val = L + (p.val - q.val) := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            · rw [if_neg hqp, Nat.mod_eq_of_lt (by omega)]
          rw [hi, htdef]; split_ifs with hqp
          · have : p.val + (L - (p.val - q.val)) = L + q.val := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hq]
          · have : p.val + (L - (p.val + L - q.val)) = q.val := by omega
            rw [this, Nat.mod_eq_of_lt hq]
        have hp0 : (⟨(p.val + 0) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = p :=
          Fin.ext (by simp [Nat.mod_eq_of_lt p.isLt])
        rw [hq_eq, hp0]; exact hch.symm

private lemma two_chord_same_diag_cycle {m d : ℕ} (hm : 5 ≤ m) (hd : 1 ≤ d)
    (G : SimpleGraph (Fin (m + d) ⊕ Fin (m + d)))
    (ha : ∀ i : Fin (m + d), G.Adj (Sum.inl i) (Sum.inr i))
    (hb : ∀ i : Fin (m + d), G.Adj (Sum.inr i) (Sum.inl ⟨(i.val + 1) % (m + d), Nat.mod_lt _ (by omega)⟩))
    (t r : ℕ) (ht1 : d + 2 ≤ t) (ht2 : t ≤ m - 1) (hr1 : 1 ≤ r) (hr2 : 2 * r ≤ d + 1)
    (p : Fin (m + d))
    (hc1 : G.Adj (Sum.inl p) (Sum.inr ⟨(p.val + (m + d) - t) % (m + d), Nat.mod_lt _ (by omega)⟩))
    (hc2 : G.Adj (Sum.inl ⟨(p.val + r) % (m + d), Nat.mod_lt _ (by omega)⟩)
      (Sum.inr ⟨(p.val + r + (m + d) - t) % (m + d), Nat.mod_lt _ (by omega)⟩)) :
    cycleGraph (2 * (m + d - 2 * r + 1)) ⊑ G := by
  let L := m + d
  set k := L - 2 * r + 1
  have hk3 : 3 ≤ k := by omega
  set len1 := L - t - r + 1
  have hlen1 : 2 ≤ len1 := by omega
  have hlen1_lt : len1 < k := by omega
  let offU : Fin k → ℕ := fun i =>
    if i.val = 0 then 0
    else if i.val ≤ len1 then L - t + 1 - i.val
    else L - t + r + (i.val - len1)
  let offV : Fin k → ℕ := fun i =>
    if i.val < len1 then L - t - i.val
    else L - t + r + (i.val - len1)
  have hoffU_lt : ∀ i : Fin k, offU i < L := fun i => by have := i.isLt; dsimp only [offU]; split_ifs <;> omega
  have hoffV_lt : ∀ i : Fin k, offV i < L := fun i => by have := i.isLt; dsimp only [offV]; split_ifs <;> omega
  have hoffU_inj : Function.Injective offU := fun i j hij => by
    have hi := i.isLt; have hj := j.isLt; dsimp only [offU] at hij; split_ifs at hij <;> exact Fin.ext (by omega)
  have hoffV_inj : Function.Injective offV := fun i j hij => by
    have hi := i.isLt; have hj := j.isLt; dsimp only [offV] at hij; split_ifs at hij <;> exact Fin.ext (by omega)
  let u : Fin k → Fin L ⊕ Fin L := fun i => Sum.inl ⟨(p.val + offU i) % L, Nat.mod_lt _ (by omega)⟩
  let v : Fin k → Fin L ⊕ Fin L := fun i => Sum.inr ⟨(p.val + offV i) % L, Nat.mod_lt _ (by omega)⟩
  have hmod_inj : ∀ (f : Fin k → ℕ), (∀ i, f i < L) → Function.Injective f →
      Function.Injective (fun i : Fin k => (⟨(p.val + f i) % L, Nat.mod_lt _ (by omega)⟩ : Fin L)) := by
    intro f hflt hfinj i j hij
    have h := Fin.mk.inj hij; have hp := p.isLt; have h1 := hflt i; have h2 := hflt j
    have ha1 : (p.val + f i) % L = if p.val + f i < L then p.val + f i else p.val + f i - L := by
      by_cases hc : p.val + f i < L
      · rw [if_pos hc, Nat.mod_eq_of_lt hc]
      · rw [if_neg hc, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have ha2 : (p.val + f j) % L = if p.val + f j < L then p.val + f j else p.val + f j - L := by
      by_cases hc : p.val + f j < L
      · rw [if_pos hc, Nat.mod_eq_of_lt hc]
      · rw [if_neg hc, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [ha1, ha2] at h; apply hfinj; split_ifs at h <;> omega
  refine cycle_of_alt hk3 u v
    (fun i j h => hmod_inj offU hoffU_lt hoffU_inj (Sum.inl.inj h))
    (fun i j h => hmod_inj offV hoffV_lt hoffV_inj (Sum.inr.inj h))
    (fun _ _ => by simp [u, v]) ?_ ?_
  · intro i; have hi := i.isLt; dsimp only [u, v, offU, offV]
    by_cases hi0 : i.val = 0
    · simp only [if_pos hi0, if_pos (by omega : i.val < len1)]
      have h1 : (⟨(p.val + 0) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = p := Fin.ext (by dsimp; exact Nat.mod_eq_of_lt p.isLt)
      have h2 : (⟨(p.val + (L - t - i.val)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
          ⟨(p.val + L - t) % L, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp; congr 1; omega)
      rw [h1, h2]; exact hc1
    · by_cases hlt : i.val < len1
      · simp only [if_neg hi0, if_pos (by omega : i.val ≤ len1), if_pos hlt]
        have hstep := (hb ⟨(p.val + (L - t - i.val)) % L, Nat.mod_lt _ (by omega)⟩).symm
        convert hstep using 2; apply Fin.ext; dsimp
        dsimp only [L]; simp only [Nat.mod_add_mod, Nat.add_mod_mod]; try (congr 1; omega)
      · by_cases heq : i.val = len1
        · simp only [if_neg hi0, if_pos (by omega : i.val ≤ len1), if_neg hlt]
          have h1 : (⟨(p.val + (L - t + 1 - i.val)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
              ⟨(p.val + r) % L, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp; congr 1; omega)
          have h2 : (⟨(p.val + (L - t + r + (i.val - len1))) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
              ⟨(p.val + r + L - t) % L, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp; congr 1; omega)
          rw [h1, h2]; exact hc2
        · simp only [if_neg hi0, if_neg (by omega : ¬ i.val ≤ len1), if_neg hlt]; exact ha _
  · intro i; have hi := i.isLt; dsimp only [u, v, offU, offV]
    by_cases hlt : i.val < len1
    · simp only [if_pos hlt, Nat.mod_eq_of_lt (by omega : i.val + 1 < k),
        if_neg (by omega : ¬ i.val + 1 = 0), if_pos (by omega : i.val + 1 ≤ len1)]
      have h1 : (⟨(p.val + (L - t + 1 - (i.val + 1))) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
          ⟨(p.val + (L - t - i.val)) % L, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by dsimp; congr 1; omega)
      rw [h1]; exact (ha _).symm
    · simp only [if_neg hlt]
      by_cases hlast : i.val + 1 < k
      · simp only [Nat.mod_eq_of_lt hlast,
          if_neg (by omega : ¬ i.val + 1 = 0), if_neg (by omega : ¬ i.val + 1 ≤ len1)]
        have hstep := hb ⟨(p.val + (L - t + r + (i.val - len1))) % L, Nat.mod_lt _ (by omega)⟩
        convert hstep using 2; apply Fin.ext; dsimp only [L]
        rw [Nat.mod_add_mod]; congr 1; omega
      · have hmod : (i.val + 1) % k = 0 := by have : i.val + 1 = k := (by omega); rw [this, Nat.mod_self]
        simp only [hmod]
        have hstep := hb ⟨(p.val + (L - t + r + (i.val - len1))) % L, Nat.mod_lt _ (by omega)⟩
        convert hstep using 2; apply Fin.ext; dsimp only [L]
        have hsum : p.val + (m + d - t + r + (i.val - len1)) + 1 = (m + d) + p.val := by omega
        simp only [if_true, Nat.add_zero, Nat.mod_add_mod, hsum, Nat.add_mod_left]

private theorem engine_eCSharp :
    ∀ (m d : ℕ) (_hm : 5 ≤ m) (_hd : 1 ≤ d),
      let L := m + d
      ∀ G : SimpleGraph (Fin L ⊕ Fin L),
        (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
        (∀ i : Fin L, G.Adj (Sum.inl i) (Sum.inr i)) →
        (∀ i : Fin L, G.Adj (Sum.inr i) (Sum.inl ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩)) →
        (∀ k : ℕ, m ≤ k → k < L → ¬ (cycleGraph (2 * k) ⊑ G)) →
        (Finset.univ.filter fun p : Fin L × Fin L => G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
          eCSharp m d := by
  intro m d hm hd L G _ ha hb hno
  unfold eCSharp
  haveI : NeZero L := ⟨by omega⟩
  let E := Finset.univ.filter fun p : Fin L × Fin L => G.Adj (Sum.inl p.1) (Sum.inr p.2)
  let diag (t : ℕ) : Finset (Fin L × Fin L) := E.filter fun p => (p.1.val + L - p.2.val) % L = t
  have hpart : E.card = ∑ t ∈ Finset.range L, (diag t).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext p; simp only [Finset.mem_biUnion, Finset.mem_range, diag, Finset.mem_filter]
      exact ⟨fun hp => ⟨(p.1.val + L - p.2.val) % L, Nat.mod_lt _ (by omega), hp, rfl⟩, fun ⟨_, _, hp, _⟩ => hp⟩
    · intro t1 _ t2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hdiag_le_L : ∀ t, (diag t).card ≤ L := fun t => by
    have : (diag t).card ≤ (Finset.univ : Finset (Fin L)).card := by
      refine Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
      intro p1 hp1 p2 hp2 heq; rw [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
      have hmod : (p1.1.val + L - p1.2.val) % L = (p2.1.val + L - p2.2.val) % L := hp1.2.trans hp2.2.symm
      rw [heq] at hmod; have h1 := p1.2.isLt; have h2 := p2.2.isLt; have hp := p2.1.isLt
      have ha1 : (p2.1.val + L - p1.2.val) % L = if p1.2.val ≤ p2.1.val then p2.1.val - p1.2.val else p2.1.val + L - p1.2.val := by
        by_cases hc : p1.2.val ≤ p2.1.val
        · rw [if_pos hc]; have : p2.1.val + L - p1.2.val = L + (p2.1.val - p1.2.val) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        · rw [if_neg hc, Nat.mod_eq_of_lt (by omega)]
      have ha2 : (p2.1.val + L - p2.2.val) % L = if p2.2.val ≤ p2.1.val then p2.1.val - p2.2.val else p2.1.val + L - p2.2.val := by
        by_cases hc : p2.2.val ≤ p2.1.val
        · rw [if_pos hc]; have : p2.1.val + L - p2.2.val = L + (p2.1.val - p2.2.val) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        · rw [if_neg hc, Nat.mod_eq_of_lt (by omega)]
      rw [ha1, ha2] at hmod; exact Prod.ext heq (Fin.ext (by split_ifs at hmod <;> omega))
    simpa using this
  have hdiag_zero_lo : ∀ t, 2 ≤ t → t ≤ d + 1 → t < L → (diag t).card = 0 := by
    intro t ht2 htd htL; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp; have hadj := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2; have ht := (Finset.mem_filter.mp hp).2
    by_cases ht_le : t + 2 ≤ L
    · have hcyc := (single_chord_cycles (by omega) G ha hb p.1 p.2 hadj).2 (by rw [ht]; exact ht2) (by rw [ht]; exact ht_le)
      rw [ht] at hcyc; exact hno (L - t + 1) (by omega) (by omega) hcyc
    · have hcyc := (single_chord_cycles (by omega) G ha hb p.1 p.2 hadj).1 (by rw [ht]; omega) (by rw [ht]; exact htL)
      rw [ht] at hcyc; exact hno t (by omega) htL hcyc
  have hdiag_zero_hi : ∀ t, m ≤ t → t < L → (diag t).card = 0 := by
    intro t htm htL; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp; have hadj := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2; have ht := (Finset.mem_filter.mp hp).2
    have hcyc := (single_chord_cycles (by omega) G ha hb p.1 p.2 hadj).1 (by rw [ht]; omega) (by rw [ht]; exact htL)
    rw [ht] at hcyc; exact hno t htm htL hcyc
  have hdiag_mid : ∀ t, d + 2 ≤ t → t ≤ m - 1 → (diag t).card ≤ L / ((d + 3) / 2) := by
    intro t ht1 ht2; set R := (d + 1) / 2
    let S : Finset (ZMod L) := (diag t).image (fun p => (p.1.val : ZMod L))
    have hScard : S.card = (diag t).card := by
      refine Finset.card_image_of_injOn fun p1 hp1 p2 hp2 heq => ?_
      rw [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
      have h1eq : p1.1 = p2.1 := by
        have hv := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt p1.1.isLt, ZMod.val_natCast_of_lt p2.1.isLt] at hv; exact Fin.ext hv
      have hmod : (p1.1.val + L - p1.2.val) % L = (p2.1.val + L - p2.2.val) % L := hp1.2.trans hp2.2.symm
      rw [h1eq] at hmod; have h1 := p1.2.isLt; have h2 := p2.2.isLt; have hp := p2.1.isLt
      have ha1 : (p2.1.val + L - p1.2.val) % L = if p1.2.val ≤ p2.1.val then p2.1.val - p1.2.val else p2.1.val + L - p1.2.val := by
        by_cases hc : p1.2.val ≤ p2.1.val
        · rw [if_pos hc]; have : p2.1.val + L - p1.2.val = L + (p2.1.val - p1.2.val) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        · rw [if_neg hc, Nat.mod_eq_of_lt (by omega)]
      have ha2 : (p2.1.val + L - p2.2.val) % L = if p2.2.val ≤ p2.1.val then p2.1.val - p2.2.val else p2.1.val + L - p2.2.val := by
        by_cases hc : p2.2.val ≤ p2.1.val
        · rw [if_pos hc]; have : p2.1.val + L - p2.2.val = L + (p2.1.val - p2.2.val) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        · rw [if_neg hc, Nat.mod_eq_of_lt (by omega)]
      rw [ha1, ha2] at hmod; exact Prod.ext h1eq (Fin.ext (by split_ifs at hmod <;> omega))
    have hSforb : ∀ x ∈ S, ∀ r : ℕ, 1 ≤ r → r ≤ R → x + (r : ZMod L) ∉ S := by
      intro x hx r hr1 hrR hxr
      obtain ⟨p1, hp1, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨p2, hp2, hp2eq⟩ := Finset.mem_image.mp hxr
      have hp1f := Finset.mem_filter.mp hp1; have hp2f := Finset.mem_filter.mp hp2
      have hadj1 := (Finset.mem_filter.mp hp1f.1).2; have hadj2 := (Finset.mem_filter.mp hp2f.1).2
      have hq1 : p1.2 = ⟨(p1.1.val + L - t) % L, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp; have h1 := p1.1.isLt; have h2 := p1.2.isLt; have ht' := hp1f.2
        have ha1 : (p1.1.val + L - p1.2.val) % L = if p1.2.val ≤ p1.1.val then p1.1.val - p1.2.val else p1.1.val + L - p1.2.val := by
          by_cases hc : p1.2.val ≤ p1.1.val
          · rw [if_pos hc]; have : p1.1.val + L - p1.2.val = L + (p1.1.val - p1.2.val) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          · rw [if_neg hc, Nat.mod_eq_of_lt (by omega)]
        rw [ha1] at ht'; split_ifs at ht' with hc
        · have : p1.1.val + L - t = L + p1.2.val := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt h2]
        · have : p1.1.val + L - t = p1.2.val := by omega
          rw [this, Nat.mod_eq_of_lt h2]
      have hp2_val : p2.1 = ⟨(p1.1.val + r) % L, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp; have hv := congrArg ZMod.val hp2eq
        rw [ZMod.val_natCast_of_lt p2.1.isLt] at hv
        rw [hv, ZMod.val_add, ZMod.val_natCast_of_lt p1.1.isLt, ZMod.val_natCast_of_lt (by omega)]
      have hq2 : p2.2 = ⟨(p1.1.val + r + L - t) % L, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp; have h1 := p2.1.isLt; have h2 := p2.2.isLt; have ht' := hp2f.2
        have ha1 : (p2.1.val + L - p2.2.val) % L = if p2.2.val ≤ p2.1.val then p2.1.val - p2.2.val else p2.1.val + L - p2.2.val := by
          by_cases hc : p2.2.val ≤ p2.1.val
          · rw [if_pos hc]; have : p2.1.val + L - p2.2.val = L + (p2.1.val - p2.2.val) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          · rw [if_neg hc, Nat.mod_eq_of_lt (by omega)]
        rw [ha1] at ht'
        have h2val : p2.1.val = (p1.1.val + r) % L := by rw [hp2_val]
        have hmod_eq : (p2.1.val + L - t) % L = (p1.1.val + r + L - t) % L := by
          rw [h2val]
          have h1' : (p1.1.val + r) % L + L - t = ((p1.1.val + r) % L) + (L - t) := by omega
          have h2' : p1.1.val + r + L - t = (p1.1.val + r) + (L - t) := by omega
          rw [h1', h2']; simp only [Nat.mod_add_mod, Nat.add_mod_mod]
        rw [← hmod_eq]; split_ifs at ht' with hc
        · have : p2.1.val + L - t = L + p2.2.val := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt h2]
        · have : p2.1.val + L - t = p2.2.val := by omega
          rw [this, Nat.mod_eq_of_lt h2]
      rw [hq1] at hadj1; rw [hp2_val, hq2] at hadj2
      exact hno (L - 2 * r + 1) (by omega) (by omega)
        (two_chord_same_diag_cycle hm hd G ha hb t r ht1 ht2 hr1 (by omega) p1.1 hadj1 hadj2)
    have hbound := zmod_forb_1_to_r_le (by omega : 1 ≤ R) (by omega : R + 1 ≤ L) S hSforb
    rw [hScard] at hbound; have hR1_eq : R + 1 = (d + 3) / 2 := (by omega); rw [hR1_eq] at hbound
    exact (Nat.le_div_iff_mul_le (by omega : 0 < (d + 3) / 2)).mpr (by rw [Nat.mul_comm]; exact hbound)
  change E.card ≤ _; rw [hpart]
  split_ifs with hbig
  · have hbound : ∑ t ∈ Finset.range L, (diag t).card ≤ ∑ t ∈ Finset.range L, if t < 2 then L else 0 := by
      refine Finset.sum_le_sum fun t ht => ?_; rw [Finset.mem_range] at ht
      split_ifs with h2
      · exact hdiag_le_L t
      · by_cases htd : t ≤ d + 1
        · rw [hdiag_zero_lo t (by omega) htd ht]
        · rw [hdiag_zero_hi t (by omega) ht]
    refine le_trans hbound ?_
    have : ∑ t ∈ Finset.range L, (if t < 2 then L else 0) = 2 * L := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      have : (Finset.range L).filter (fun t => t < 2) = Finset.range 2 := by
        ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [this, Finset.card_range]
    dsimp only [L] at *; omega
  · have hbound : ∑ t ∈ Finset.range L, (diag t).card ≤
        ∑ t ∈ Finset.range L, if t < 2 then L else if d + 2 ≤ t ∧ t ≤ m - 1 then L / ((d + 3) / 2) else 0 := by
      refine Finset.sum_le_sum fun t ht => ?_; rw [Finset.mem_range] at ht
      split_ifs with h2 hmid
      · exact hdiag_le_L t
      · exact hdiag_mid t hmid.1 hmid.2
      · by_cases htd : t ≤ d + 1
        · rw [hdiag_zero_lo t (by omega) htd ht]
        · rw [hdiag_zero_hi t (by omega) ht]
    refine le_trans hbound ?_
    have hsplit : ∑ t ∈ Finset.range L, (if t < 2 then L else if d + 2 ≤ t ∧ t ≤ m - 1 then L / ((d + 3) / 2) else 0) =
        (∑ t ∈ Finset.range L, if t < 2 then L else 0) +
        (∑ t ∈ Finset.range L, if d + 2 ≤ t ∧ t ≤ m - 1 then L / ((d + 3) / 2) else 0) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun t _ => ?_; split_ifs <;> omega
    rw [hsplit]
    have h1 : ∑ t ∈ Finset.range L, (if t < 2 then L else 0) = 2 * L := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      have : (Finset.range L).filter (fun t => t < 2) = Finset.range 2 := by
        ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [this, Finset.card_range]
    have h2 : ∑ t ∈ Finset.range L, (if d + 2 ≤ t ∧ t ≤ m - 1 then L / ((d + 3) / 2) else 0) =
        (m - 2 - d) * (L / ((d + 3) / 2)) := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      have : (Finset.range L).filter (fun t => d + 2 ≤ t ∧ t ≤ m - 1) = Finset.Icc (d + 2) (m - 1) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
      rw [this, Nat.card_Icc]; congr 1; omega
    dsimp only [L] at *; rw [h1, h2]

/- ### Part 4: `1-Chord + v` Chord-Kill (`d = 1` Runs & `minFcapD1` + `d = 2` `minFcapD2`) -/

private lemma one_chord_v_cycle {L k : ℕ} (hL : 6 ≤ L) (hk : 3 ≤ k)
    (G : SimpleGraph (Fin (L + 1) ⊕ Fin L))
    (ha : ∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr i))
    (hb : ∀ i : Fin L, G.Adj (Sum.inr i) (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩))
    (p q s1 s2 : Fin L) (hch : G.Adj (Sum.inl ⟨p.val, by omega⟩) (Sum.inr q))
    (hs1 : G.Adj (Sum.inl ⟨L, by omega⟩) (Sum.inr s1))
    (hs2 : G.Adj (Sum.inl ⟨L, by omega⟩) (Sum.inr s2))
    (d1 d2 : ℕ) (hd1 : d1 = 1 ∨ d1 = 2 * L - 1) (hd2 : d2 = 1 ∨ d2 = 2 * L - 1)
    (l1 l2 : ℕ) (hlen : l1 + l2 + 3 = 2 * k)
    (he1 : ((2 * q.val + 1) + l1 * d1) % (2 * L) = 2 * s1.val + 1)
    (he2 : ((2 * s2.val + 1) + l2 * d2) % (2 * L) = 2 * p.val)
    (hdisj : ∀ i ≤ l1, ∀ j ≤ l2,
      ((2 * q.val + 1) + i * d1) % (2 * L) ≠ ((2 * s2.val + 1) + j * d2) % (2 * L))
    (hinj1 : l1 < 2 * L) (hinj2 : l2 < 2 * L) :
    cycleGraph (2 * k) ⊑ G := by
  let cycV : ℕ → Fin (L + 1) ⊕ Fin L := fun z =>
    let r := z % (2 * L)
    if r % 2 = 0 then Sum.inl ⟨r / 2, by have := Nat.mod_lt z (by omega : 0 < 2 * L); omega⟩
    else Sum.inr ⟨r / 2, by have := Nat.mod_lt z (by omega : 0 < 2 * L); omega⟩
  have hcycV_inj : ∀ z1 z2, cycV z1 = cycV z2 → z1 % (2 * L) = z2 % (2 * L) := by
    intro z1 z2 h; dsimp only [cycV] at h
    by_cases h1 : (z1 % (2 * L)) % 2 = 0 <;> by_cases h2 : (z2 % (2 * L)) % 2 = 0
    · simp only [if_pos h1, if_pos h2] at h; have := Fin.mk.inj (Sum.inl.inj h); omega
    · simp only [if_pos h1, if_neg h2] at h; exact absurd h (by simp)
    · simp only [if_neg h1, if_pos h2] at h; exact absurd h (by simp)
    · simp only [if_neg h1, if_neg h2] at h; have := Fin.mk.inj (Sum.inr.inj h); omega
  have hcycV_ne_v : ∀ z, cycV z ≠ Sum.inl ⟨L, by omega⟩ := by
    intro z h; dsimp only [cycV] at h
    by_cases h1 : (z % (2 * L)) % 2 = 0
    · simp only [if_pos h1] at h; have := Fin.mk.inj (Sum.inl.inj h); have := Nat.mod_lt z (by omega : 0 < 2 * L); omega
    · simp only [if_neg h1] at h; exact absurd h (by simp)
  have hcycV_step : ∀ z d, (d = 1 ∨ d = 2 * L - 1) → G.Adj (cycV z) (cycV (z + d)) := by
    intro z d hd
    have hstep1 : ∀ w, G.Adj (cycV w) (cycV (w + 1)) := by
      intro w; dsimp only [cycV]; have hw := Nat.mod_lt w (by omega : 0 < 2 * L)
      by_cases he : (w % (2 * L)) % 2 = 0
      · have hmod : (w + 1) % (2 * L) = w % (2 * L) + 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 * L), Nat.mod_eq_of_lt (by omega)]
        simp only [if_pos he, hmod, if_neg (by omega : ¬ (w % (2 * L) + 1) % 2 = 0)]
        have : (w % (2 * L) + 1) / 2 = (w % (2 * L)) / 2 := by omega
        convert ha ⟨(w % (2 * L)) / 2, by omega⟩ using 2; exact Fin.ext this
      · by_cases hlast : w % (2 * L) + 1 = 2 * L
        · have hmod : (w + 1) % (2 * L) = 0 := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 * L), hlast, Nat.mod_self]
          have h0 : (0 : ℕ) % 2 = 0 := rfl
          simp only [if_neg he, hmod, h0, if_true]
          have hstep := hb ⟨L - 1, by omega⟩
          convert hstep using 2
          · exact Fin.ext (by dsimp; omega)
          · exact Fin.ext (by dsimp; rw [show L - 1 + 1 = L by omega, Nat.mod_self])
        · have hmod : (w + 1) % (2 * L) = w % (2 * L) + 1 := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 * L), Nat.mod_eq_of_lt (by omega)]
          simp only [if_neg he, hmod, if_pos (by omega : (w % (2 * L) + 1) % 2 = 0)]
          have hstep := hb ⟨(w % (2 * L)) / 2, by omega⟩
          convert hstep using 2
          exact Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega : (w % (2 * L)) / 2 + 1 < L)]; omega)
    rcases hd with rfl | rfl
    · exact hstep1 z
    · have heq : cycV (z + (2 * L - 1) + 1) = cycV z := by
        dsimp only [cycV]
        have : (z + (2 * L - 1) + 1) % (2 * L) = z % (2 * L) := by
          have : z + (2 * L - 1) + 1 = z + 2 * L := by omega
          rw [this, Nat.add_mod_right]
        simp only [this]
      rw [← heq]; exact (hstep1 (z + (2 * L - 1))).symm
  let f : Fin (2 * k) → Fin (L + 1) ⊕ Fin L := fun i =>
    if i.val ≤ l1 then cycV ((2 * q.val + 1) + i.val * d1)
    else if i.val = l1 + 1 then Sum.inl ⟨L, by omega⟩
    else cycV ((2 * s2.val + 1) + (i.val - (l1 + 2)) * d2)
  have hmod_step_inj : ∀ (base d n : ℕ), (d = 1 ∨ d = 2 * L - 1) → n < 2 * L →
      ∀ i j, i ≤ n → j ≤ n → (base + i * d) % (2 * L) = (base + j * d) % (2 * L) → i = j := by
    intro base d n hd hn i j hi hj heq
    haveI : NeZero (2 * L) := ⟨by omega⟩
    have hc : ((base + i * d : ℕ) : ZMod (2 * L)) = ((base + j * d : ℕ) : ZMod (2 * L)) := by
      rw [← ZMod.natCast_mod, heq, ZMod.natCast_mod]
    push_cast at hc
    have hmul : ((i : ZMod (2 * L)) * (d : ZMod (2 * L))) = (j : ZMod (2 * L)) * (d : ZMod (2 * L)) := by
      linear_combination hc
    rcases hd with rfl | rfl
    · simp only [Nat.cast_one, mul_one] at hmul
      have hv := congrArg ZMod.val hmul
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
    · have hneg : ((2 * L - 1 : ℕ) : ZMod (2 * L)) = -1 := by
        have h0 : ((2 * L : ℕ) : ZMod (2 * L)) = 0 := ZMod.natCast_self (2 * L)
        have h1 : (2 * L - 1 : ℕ) + 1 = 2 * L := by omega
        have h2 : ((2 * L - 1 : ℕ) : ZMod (2 * L)) + ((1 : ℕ) : ZMod (2 * L)) = 0 := by
          rw [← Nat.cast_add, h1]; exact h0
        simp only [Nat.cast_one] at h2
        linear_combination h2
      rw [hneg] at hmul
      have hij : (i : ZMod (2 * L)) = (j : ZMod (2 * L)) := by linear_combination -hmul
      have hv := congrArg ZMod.val hij
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
  refine cycle_of_seq hk f ?_ ?_
  · intro i j hij; have hi := i.isLt; have hj := j.isLt; dsimp only [f] at hij
    by_cases hi1 : i.val ≤ l1
    · rw [if_pos hi1] at hij
      by_cases hj1 : j.val ≤ l1
      · rw [if_pos hj1] at hij
        exact Fin.ext (hmod_step_inj _ d1 l1 hd1 hinj1 i.val j.val hi1 hj1 (hcycV_inj _ _ hij))
      · rw [if_neg hj1] at hij
        by_cases hj2 : j.val = l1 + 1
        · rw [if_pos hj2] at hij; exact absurd hij (hcycV_ne_v _)
        · rw [if_neg hj2] at hij; exact absurd (hcycV_inj _ _ hij) (hdisj i.val hi1 (j.val - (l1 + 2)) (by omega))
    · rw [if_neg hi1] at hij
      by_cases hi2 : i.val = l1 + 1
      · rw [if_pos hi2] at hij
        by_cases hj1 : j.val ≤ l1
        · rw [if_pos hj1] at hij; exact absurd hij.symm (hcycV_ne_v _)
        · rw [if_neg hj1] at hij
          by_cases hj2 : j.val = l1 + 1
          · exact Fin.ext (by omega)
          · rw [if_neg hj2] at hij; exact absurd hij.symm (hcycV_ne_v _)
      · rw [if_neg hi2] at hij
        by_cases hj1 : j.val ≤ l1
        · rw [if_pos hj1] at hij; exact absurd (hcycV_inj _ _ hij).symm (hdisj j.val hj1 (i.val - (l1 + 2)) (by omega))
        · rw [if_neg hj1] at hij
          by_cases hj2 : j.val = l1 + 1
          · rw [if_pos hj2] at hij; exact absurd hij (hcycV_ne_v _)
          · rw [if_neg hj2] at hij
            have hsub := hmod_step_inj _ d2 l2 hd2 hinj2 (i.val - (l1 + 2)) (j.val - (l1 + 2)) (by omega) (by omega) (hcycV_inj _ _ hij)
            exact Fin.ext (by omega)
  · intro i; have hi := i.isLt; dsimp only [f]
    by_cases h1 : i.val < l1
    · simp only [if_pos (by omega : i.val ≤ l1), Nat.mod_eq_of_lt (by omega : i.val + 1 < 2 * k),
        if_pos (by omega : i.val + 1 ≤ l1)]
      have : (2 * q.val + 1) + (i.val + 1) * d1 = ((2 * q.val + 1) + i.val * d1) + d1 := by ring
      rw [this]; exact hcycV_step _ d1 hd1
    · by_cases h2 : i.val = l1
      · simp only [if_pos (by omega : i.val ≤ l1), Nat.mod_eq_of_lt (by omega : i.val + 1 < 2 * k),
          if_neg (by omega : ¬ i.val + 1 ≤ l1), if_pos (by omega : i.val + 1 = l1 + 1)]
        have hs1eq : cycV ((2 * q.val + 1) + i.val * d1) = Sum.inr s1 := by
          rw [h2]; dsimp only [cycV]; simp only [he1, if_neg (by omega : ¬ (2 * s1.val + 1) % 2 = 0)]
          exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
        rw [hs1eq]; exact hs1.symm
      · by_cases h3 : i.val = l1 + 1
        · simp only [if_neg (by omega : ¬ i.val ≤ l1), if_pos h3, Nat.mod_eq_of_lt (by omega : i.val + 1 < 2 * k),
            if_neg (by omega : ¬ i.val + 1 ≤ l1), if_neg (by omega : ¬ i.val + 1 = l1 + 1)]
          have hs2eq : cycV ((2 * s2.val + 1) + (i.val + 1 - (l1 + 2)) * d2) = Sum.inr s2 := by
            have : i.val + 1 - (l1 + 2) = 0 := by omega
            rw [this, zero_mul, add_zero]; dsimp only [cycV]
            simp only [Nat.mod_eq_of_lt (by have := s2.isLt; omega : 2 * s2.val + 1 < 2 * L),
              if_neg (by omega : ¬ (2 * s2.val + 1) % 2 = 0)]
            exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
          rw [hs2eq]; exact hs2
        · by_cases h4 : i.val + 1 < 2 * k
          · simp only [if_neg (by omega : ¬ i.val ≤ l1), if_neg (by omega : ¬ i.val = l1 + 1),
              Nat.mod_eq_of_lt h4, if_neg (by omega : ¬ i.val + 1 ≤ l1), if_neg (by omega : ¬ i.val + 1 = l1 + 1)]
            have : (2 * s2.val + 1) + (i.val + 1 - (l1 + 2)) * d2 =
                ((2 * s2.val + 1) + (i.val - (l1 + 2)) * d2) + d2 := by
              have hsub : i.val + 1 - (l1 + 2) = (i.val - (l1 + 2)) + 1 := by omega
              rw [hsub]; ring
            rw [this]; exact hcycV_step _ d2 hd2
          · have hmod : (i.val + 1) % (2 * k) = 0 := by
              have : i.val + 1 = 2 * k := by omega
              rw [this, Nat.mod_self]
            simp only [if_neg (by omega : ¬ i.val ≤ l1), if_neg (by omega : ¬ i.val = l1 + 1),
              hmod, if_pos (Nat.zero_le _)]
            have hpeq : cycV ((2 * s2.val + 1) + (i.val - (l1 + 2)) * d2) = Sum.inl ⟨p.val, by omega⟩ := by
              have hsub : i.val - (l1 + 2) = l2 := by omega
              rw [hsub]; dsimp only [cycV]; simp only [he2, if_pos (by omega : (2 * p.val) % 2 = 0)]
              exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
            have hqeq : cycV ((2 * q.val + 1) + 0 * d1) = Sum.inr q := by
              rw [zero_mul, add_zero]; dsimp only [cycV]
              simp only [Nat.mod_eq_of_lt (by have := q.isLt; omega : 2 * q.val + 1 < 2 * L),
                if_neg (by omega : ¬ (2 * q.val + 1) % 2 = 0)]
              exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
            rw [hpeq, hqeq]; exact hch

/-- General `1-chord + v` forbidden pattern helper parameterized by shifts `(a, b) ∈ ℤ × ℤ` (`s1 = p + a`, `s2 = q + b` in `ZMod L`):
handles BOTH `d = 1` (all 4 patterns!) AND `d = 2` (all 6 patterns!) in ONE unified 40-line lemma!! -/
private lemma one_chord_v_pattern {m d : ℕ} (hm : 5 ≤ m) (hd : 1 ≤ d)
    (G : SimpleGraph (Fin (m + d + 1) ⊕ Fin (m + d)))
    (ha : ∀ i : Fin (m + d), G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr i))
    (hb : ∀ i : Fin (m + d), G.Adj (Sum.inr i) (Sum.inl ⟨(i.val + 1) % (m + d), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m + d); omega⟩))
    (hno : ¬ (cycleGraph (2 * m) ⊑ G))
    (p q : Fin (m + d)) (hch : G.Adj (Sum.inl ⟨p.val, by omega⟩) (Sum.inr q))
    (ht1 : d + 2 ≤ (p.val + (m + d) - q.val) % (m + d))
    (ht2 : (p.val + (m + d) - q.val) % (m + d) ≤ m - 1)
    (ca cb : ℕ) (hca : ca ≤ d + 1) (hcb : cb ≤ d + 1) :
    let L := m + d
    let inS : Fin L → Prop := fun j => G.Adj (Sum.inl ⟨L, by omega⟩) (Sum.inr j)
    -- Type + (CCW arc1 from `2q+1` to `2(p+ca)+1`, CW arc2 from `2(q+cb)+1` to `2p`): needs `ca + cb = d + 1`, `1 <= cb`!
    (ca + cb = d + 1 → 1 ≤ cb →
      ¬ (inS ⟨(p.val + ca) % L, Nat.mod_lt _ (by omega)⟩ ∧ inS ⟨(q.val + cb) % L, Nat.mod_lt _ (by omega)⟩)) ∧
    -- Type - (CW arc1 from `2q+1` to `2(p-ca)+1`, CCW arc2 from `2(q-cb)+1` to `2p`): needs `ca + cb = d + 2`, `1 <= ca`, `1 <= cb`!
    (ca + cb = d + 2 → 1 ≤ ca → 1 ≤ cb →
      ¬ (inS ⟨(p.val + L - ca) % L, Nat.mod_lt _ (by omega)⟩ ∧ inS ⟨(q.val + L - cb) % L, Nat.mod_lt _ (by omega)⟩)) := by
  let L := m + d
  set t := (p.val + L - q.val) % L
  have hp_lt := p.isLt; have hq_lt := q.isLt
  haveI : NeZero (2 * L) := ⟨by omega⟩
  have h0 : ((2 * L : ℕ) : ZMod (2 * L)) = 0 := ZMod.natCast_self (2 * L)
  have hneg : ((2 * L - 1 : ℕ) : ZMod (2 * L)) = -1 := by
    have h1 : (2 * L - 1 : ℕ) + 1 = 2 * L := by omega
    have h2 : ((2 * L - 1 : ℕ) : ZMod (2 * L)) + ((1 : ℕ) : ZMod (2 * L)) = 0 := by
      rw [← Nat.cast_add, h1]; exact h0
    simp only [Nat.cast_one] at h2
    linear_combination h2
  have hp_mod : (2 * q.val + 2 * t) % (2 * L) = 2 * p.val := by
    have htdef : t = if q.val ≤ p.val then p.val - q.val else p.val + L - q.val := by
      dsimp only [t]; by_cases hqp : q.val ≤ p.val
      · rw [if_pos hqp]; have : p.val + L - q.val = L + (p.val - q.val) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      · rw [if_neg hqp, Nat.mod_eq_of_lt (by omega)]
    rw [htdef]; split_ifs with hqp
    · have : 2 * q.val + 2 * (p.val - q.val) = 2 * p.val := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    · have : 2 * q.val + 2 * (p.val + L - q.val) = 2 * L + 2 * p.val := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hpz : ((2 * q.val + 2 * t : ℕ) : ZMod (2 * L)) = ((2 * p.val : ℕ) : ZMod (2 * L)) := by
    rw [← ZMod.natCast_mod, hp_mod]
  have h2mod : ∀ a : ℕ, 2 * (a % L) + 1 = (2 * a + 1) % (2 * L) := fun a => by
    have h1 := Nat.div_add_mod a L
    have h2 : 2 * a + 1 = (2 * (a % L) + 1) + (2 * L) * (a / L) := by
      have : L * (a / L) + a % L = a := h1; nlinarith
    have hlt : 2 * (a % L) + 1 < 2 * L := by
      have hmodlt : a % L < L := Nat.mod_lt a (by omega)
      omega
    rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  constructor
  · rintro hsum hcb1 ⟨hs1, hs2⟩
    apply hno
    -- Arc 1 (CCW): len `2 * L - 2 * t - 2 * ca`; Arc 2 (CW): len `2 * t - 2 * cb - 1`.
    -- Total: `2*L - 2*(ca + cb) - 1 + 3 = 2*L - 2*d = 2*m`!
    refine one_chord_v_cycle (by omega) (by omega) G ha hb p q
      ⟨(p.val + ca) % L, Nat.mod_lt _ (by omega)⟩ ⟨(q.val + cb) % L, Nat.mod_lt _ (by omega)⟩
      hch hs1 hs2 (2 * L - 1) 1 (Or.inr rfl) (Or.inl rfl)
      (2 * L - 2 * t - 2 * ca) (2 * t - 2 * cb - 1) (by omega) ?_ ?_ ?_ (by omega) (by omega)
    · rw [h2mod]
      have h1 : (2 * L - 2 * t - 2 * ca) + (2 * t + 2 * ca) = 2 * L := by omega
      have h1z : ((2 * L - 2 * t - 2 * ca : ℕ) : ZMod (2 * L)) + ((2 * t + 2 * ca : ℕ) : ZMod (2 * L)) =
          ((2 * L : ℕ) : ZMod (2 * L)) := by rw [← Nat.cast_add, h1]
      have hc : (((2 * q.val + 1) + (2 * L - 2 * t - 2 * ca) * (2 * L - 1) : ℕ) : ZMod (2 * L)) =
          ((2 * (p.val + ca) + 1 : ℕ) : ZMod (2 * L)) := by
        rw [ZMod.natCast_self] at h1z
        push_cast at h1z hpz ⊢; rw [hneg]; linear_combination -h1z + hpz
      have hv := congrArg ZMod.val hc
      rwa [ZMod.val_natCast, ZMod.val_natCast] at hv
    · rw [h2mod, mul_one, Nat.mod_add_mod]
      have : 2 * (q.val + cb) + 1 + (2 * t - 2 * cb - 1) = 2 * q.val + 2 * t := by omega
      rw [this, hp_mod]
    · intro i hi j hj heq
      rw [h2mod, mul_one, Nat.mod_add_mod] at heq
      have hc : (((2 * q.val + 1) + i * (2 * L - 1) : ℕ) : ZMod (2 * L)) =
          ((2 * (q.val + cb) + 1 + j : ℕ) : ZMod (2 * L)) := by
        rw [← ZMod.natCast_mod, heq, ZMod.natCast_mod]
      push_cast at hc; rw [hneg] at hc
      have hsum0 : ((i + j + 2 * cb : ℕ) : ZMod (2 * L)) = 0 := by push_cast; linear_combination -hc
      have hv := congrArg ZMod.val hsum0
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
  · rintro hsum hca1 hcb1 ⟨hs1, hs2⟩
    apply hno
    -- Arc 1 (CW from `2q+1` to `2(p-ca)+1`): len `2*t - 2*ca`.
    -- Arc 2 (CCW from `2(q-cb)+1` to `2p`): len `2*L - 2*t - 2*cb + 1`.
    -- Total: `2*L - 2*(ca + cb) + 1 + 3 = 2*L - 2*(d+2) + 4 = 2*m`!
    refine one_chord_v_cycle (by omega) (by omega) G ha hb p q
      ⟨(p.val + L - ca) % L, Nat.mod_lt _ (by omega)⟩ ⟨(q.val + L - cb) % L, Nat.mod_lt _ (by omega)⟩
      hch hs1 hs2 1 (2 * L - 1) (Or.inl rfl) (Or.inr rfl)
      (2 * t - 2 * ca) (2 * L - 2 * t - 2 * cb + 1) (by omega) ?_ ?_ ?_ (by omega) (by omega)
    · rw [h2mod, mul_one]
      have h1 : ((2 * q.val + 1) + (2 * t - 2 * ca)) + (2 * ca - 1) = 2 * q.val + 2 * t := by omega
      have h1z : (((2 * q.val + 1) + (2 * t - 2 * ca) : ℕ) : ZMod (2 * L)) + ((2 * ca - 1 : ℕ) : ZMod (2 * L)) =
          ((2 * q.val + 2 * t : ℕ) : ZMod (2 * L)) := by rw [← Nat.cast_add, h1]
      have h2 : (2 * (p.val + L - ca) + 1) + (2 * ca - 1) = 2 * L + 2 * p.val := by omega
      have h2z : ((2 * (p.val + L - ca) + 1 : ℕ) : ZMod (2 * L)) + ((2 * ca - 1 : ℕ) : ZMod (2 * L)) =
          ((2 * L + 2 * p.val : ℕ) : ZMod (2 * L)) := by rw [← Nat.cast_add, h2]
      have hc : (((2 * q.val + 1) + (2 * t - 2 * ca) : ℕ) : ZMod (2 * L)) =
          ((2 * (p.val + L - ca) + 1 : ℕ) : ZMod (2 * L)) := by
        rw [Nat.cast_add (2 * L), h0, zero_add] at h2z; linear_combination h1z - h2z + hpz
      have hv := congrArg ZMod.val hc
      rwa [ZMod.val_natCast, ZMod.val_natCast] at hv
    · rw [h2mod]
      have h1 : (2 * (q.val + L - cb) + 1) + (2 * cb - 1) = 2 * L + 2 * q.val := by omega
      have h1z : ((2 * (q.val + L - cb) + 1 : ℕ) : ZMod (2 * L)) + ((2 * cb - 1 : ℕ) : ZMod (2 * L)) =
          ((2 * L + 2 * q.val : ℕ) : ZMod (2 * L)) := by rw [← Nat.cast_add, h1]
      have h2 : (2 * L - 2 * t - 2 * cb + 1) + (2 * t + 2 * cb - 1) = 2 * L := by omega
      have h2z : ((2 * L - 2 * t - 2 * cb + 1 : ℕ) : ZMod (2 * L)) + ((2 * t + 2 * cb - 1 : ℕ) : ZMod (2 * L)) =
          ((2 * L : ℕ) : ZMod (2 * L)) := by rw [← Nat.cast_add, h2]
      have h3 : (2 * t + 2 * cb - 1) = 2 * t + (2 * cb - 1) := by omega
      have h3z : ((2 * t + 2 * cb - 1 : ℕ) : ZMod (2 * L)) = ((2 * t : ℕ) : ZMod (2 * L)) + ((2 * cb - 1 : ℕ) : ZMod (2 * L)) := by
        rw [← Nat.cast_add, h3]
      have hc : (((2 * (q.val + L - cb) + 1) % (2 * L) + (2 * L - 2 * t - 2 * cb + 1) * (2 * L - 1) : ℕ) : ZMod (2 * L)) =
          ((2 * p.val : ℕ) : ZMod (2 * L)) := by
        rw [Nat.cast_add (2 * L), h0, zero_add] at h1z
        rw [h0] at h2z
        rw [Nat.cast_add, ZMod.natCast_mod, Nat.cast_mul, hneg]
        rw [Nat.cast_add (2 * q.val)] at hpz
        linear_combination h1z - h2z + h3z + hpz
      have hv := congrArg ZMod.val hc
      rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt (by omega)] at hv
    · intro i hi j hj heq
      rw [h2mod, mul_one] at heq
      have hc : (((2 * q.val + 1) + i : ℕ) : ZMod (2 * L)) =
          (((2 * (q.val + L - cb) + 1) % (2 * L) + j * (2 * L - 1) : ℕ) : ZMod (2 * L)) := by
        rw [← ZMod.natCast_mod, heq, ZMod.natCast_mod]
      have hcl : (((2 * q.val + 1) + i : ℕ) : ZMod (2 * L)) =
          ((2 * q.val : ℕ) : ZMod (2 * L)) + ((1 : ℕ) : ZMod (2 * L)) + (i : ZMod (2 * L)) := by
        rw [Nat.cast_add, Nat.cast_add]
      have hcr : (((2 * (q.val + L - cb) + 1) % (2 * L) + j * (2 * L - 1) : ℕ) : ZMod (2 * L)) =
          ((2 * (q.val + L - cb) + 1 : ℕ) : ZMod (2 * L)) + (j : ZMod (2 * L)) * (-1) := by
        rw [Nat.cast_add, ZMod.natCast_mod, Nat.cast_mul, hneg]
      rw [hcl, hcr] at hc
      have h1 : (2 * (q.val + L - cb) + 1) + (2 * cb - 1) = 2 * L + 2 * q.val := by omega
      have h1z : ((2 * (q.val + L - cb) + 1 : ℕ) : ZMod (2 * L)) + ((2 * cb - 1 : ℕ) : ZMod (2 * L)) =
          ((2 * L + 2 * q.val : ℕ) : ZMod (2 * L)) := by rw [← Nat.cast_add, h1]
      have h1z' : ((2 * (q.val + L - cb) + 1 : ℕ) : ZMod (2 * L)) = ((2 * q.val : ℕ) : ZMod (2 * L)) - ((2 * cb - 1 : ℕ) : ZMod (2 * L)) := by
        rw [Nat.cast_add (2 * L), h0, zero_add] at h1z; linear_combination h1z
      have hcb_eq : (2 * cb - 1 : ℕ) + 1 = 2 * cb := by omega
      have hcb_z : ((2 * cb - 1 : ℕ) : ZMod (2 * L)) + ((1 : ℕ) : ZMod (2 * L)) = ((2 * cb : ℕ) : ZMod (2 * L)) := by
        rw [← Nat.cast_add, hcb_eq]
      have hsum0 : ((i + j + 2 * cb : ℕ) : ZMod (2 * L)) = 0 := by
        rw [Nat.cast_add, Nat.cast_add]; linear_combination hc + h1z' - hcb_z
      have hv := congrArg ZMod.val hsum0
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega

private lemma card_le_alphaCycRuns {L : ℕ} (hL : 2 ≤ L) (surv : ℕ → Bool)
    (P : Finset (Fin L))
    (hsub : ∀ p ∈ P, surv p.val = true)
    (hforb : ∀ p ∈ P, (⟨(p.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∉ P) :
    P.card ≤ alphaCycRuns L surv := by
  unfold alphaCycRuns
  haveI : NeZero L := ⟨by omega⟩
  have hhalf : P.card ≤ L / 2 := by
    let Q : Finset (ZMod L) := P.image (fun p => (p.val : ZMod L))
    have hQ : Q.card = P.card := Finset.card_image_of_injOn fun a _ b _ h => by
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt a.isLt, ZMod.val_natCast_of_lt b.isLt] at hv; exact Fin.ext hv
    have hQb := zmod_forb_1_to_r_le (r := 1) le_rfl hL Q (fun x hx j hj1 hj2 => by
      have : j = 1 := (by omega); subst this
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      intro hmem; obtain ⟨q, hq, hqeq⟩ := Finset.mem_image.mp hmem
      have hqval : q = ⟨(p.val + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp; have hv := congrArg ZMod.val hqeq
        have h1v : ((1 : ℕ) : ZMod L).val = 1 := ZMod.val_natCast_of_lt (by omega : 1 < L)
        rw [ZMod.val_natCast_of_lt q.isLt, ZMod.val_add, ZMod.val_natCast_of_lt p.isLt, h1v] at hv
        exact hv
      exact hforb p hp (hqval ▸ hq))
    omega
  split_ifs with hall
  · exact hhalf
  · cases hfind : (List.range L).find? (fun i => !(surv i)) with
    | none => exact hhalf
    | some r0 =>
      have hr0_lt : r0 < L := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
      let inP : ℕ → Prop := fun k => (⟨(r0 + k) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∈ P
      have hinP_forb : ∀ k, k + 1 < L → inP k → ¬ inP (k + 1) := by
        intro k _ hk hk1
        have hf := hforb ⟨(r0 + k) % L, Nat.mod_lt _ (by omega)⟩ hk
        have heq : (⟨(((r0 + k) % L) + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
            ⟨(r0 + (k + 1)) % L, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp; rw [Nat.mod_add_mod]; congr 1
        rw [heq] at hf; exact hf hk1
      have hrun_le : ∀ (a len : ℕ), a + len ≤ L →
          ((Finset.Ico a (a + len)).filter inP).card ≤ (len + 1) / 2 := by
        intro a len
        induction len using Nat.strong_induction_on generalizing a with
        | h len ih =>
          intro hle
          rcases len with _ | _ | len'
          · simp
          · exact le_trans (Finset.card_filter_le _ _) (by simp)
          · have hsplit : Finset.Ico a (a + (len' + 2)) = {a, a + 1} ∪ Finset.Ico (a + 2) (a + 2 + len') := by
              ext x; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; omega
            have hpair : (({a, a + 1} : Finset ℕ).filter inP).card ≤ 1 := by
              by_cases haP : inP a
              · have ha1P : ¬ inP (a + 1) := hinP_forb a (by omega) haP
                have : ({a, a + 1} : Finset ℕ).filter inP = {a} := by
                  ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨rfl | rfl, hx⟩
                    · rfl
                    · exact absurd hx ha1P
                  · rintro rfl; exact ⟨Or.inl rfl, haP⟩
                rw [this]; simp
              · have : ({a, a + 1} : Finset ℕ).filter inP ⊆ {a + 1} := by
                  intro x hx; rw [Finset.mem_filter] at hx
                  rcases Finset.mem_insert.mp hx.1 with rfl | h2
                  · exact absurd hx.2 haP
                  · exact h2
                exact le_trans (Finset.card_le_card this) (by simp)
            have hrest := ih len' (by omega) (a + 2) (by omega)
            have hcard : ((Finset.Ico a (a + (len' + 2))).filter inP).card ≤
                (({a, a + 1} : Finset ℕ).filter inP).card + ((Finset.Ico (a + 2) (a + 2 + len')).filter inP).card := by
              rw [hsplit, Finset.filter_union]; exact Finset.card_union_le _ _
            have hgoal : ((Finset.Ico a (a + (len' + 1 + 1))).filter inP).card =
                ((Finset.Ico a (a + (len' + 2))).filter inP).card := rfl
            rw [hgoal]; omega
      let step : ℕ × ℕ → ℕ → ℕ × ℕ := fun st idx =>
        if surv ((r0 + idx) % L) then (st.1 + 1, st.2) else (0, st.2 + (st.1 + 1) / 2)
      have hfold_inv : ∀ n ≤ L,
          let st := (List.range n).foldl step (0, 0)
          st.1 ≤ n ∧ ((Finset.Ico 0 (n - st.1)).filter inP).card ≤ st.2 := by
        intro n hn
        induction n with
        | zero => simp
        | succ n ih =>
          obtain ⟨hrun, hacc⟩ := ih (by omega)
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          set st := (List.range n).foldl step (0, 0)
          dsimp only [step]
          by_cases hs : surv ((r0 + n) % L) = true
          · rw [if_pos hs]
            have hsub_eq : n + 1 - (st.1 + 1) = n - st.1 := by omega
            exact ⟨by omega, by rw [hsub_eq]; exact hacc⟩
          · rw [if_neg hs]; simp only [Nat.sub_zero]
            have hnot : ¬ inP n := by
              intro h; have hs' := hsub _ h; exact hs hs'
            have hsplit : (Finset.Ico 0 (n + 1)).filter inP ⊆
                (Finset.Ico 0 (n - st.1)).filter inP ∪ (Finset.Ico (n - st.1) (n - st.1 + st.1)).filter inP := by
              intro k hk; rw [Finset.mem_filter, Finset.mem_Ico] at hk
              rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ico]
              by_cases hlt : k < n - st.1
              · left; exact ⟨⟨hk.1.1, hlt⟩, hk.2⟩
              · by_cases heq : k = n
                · subst heq; exact absurd hk.2 hnot
                · right; exact ⟨⟨by omega, by omega⟩, hk.2⟩
            have hc := le_trans (Finset.card_le_card hsplit) (Finset.card_union_le _ _)
            have hr := hrun_le (n - st.1) st.1 (by omega)
            exact ⟨Nat.zero_le _, by omega⟩
      have hmain : ((Finset.Ico 0 L).filter inP).card ≤
          let res := (List.range L).foldl step (0, 0)
          res.2 + (res.1 + 1) / 2 := by
        obtain ⟨hrun, hacc⟩ := hfold_inv L le_rfl
        dsimp only at hrun hacc ⊢
        set res := (List.range L).foldl step (0, 0)
        have hsplit : (Finset.Ico 0 L).filter inP ⊆
            (Finset.Ico 0 (L - res.1)).filter inP ∪ (Finset.Ico (L - res.1) (L - res.1 + res.1)).filter inP := by
          intro k hk; rw [Finset.mem_filter, Finset.mem_Ico] at hk
          rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ico]
          by_cases hlt : k < L - res.1
          · left; exact ⟨⟨hk.1.1, hlt⟩, hk.2⟩
          · right; exact ⟨⟨by omega, by omega⟩, hk.2⟩
        have hc := le_trans (Finset.card_le_card hsplit) (Finset.card_union_le _ _)
        have hr := hrun_le (L - res.1) res.1 (by omega)
        omega
      have hPeq : P.card = ((Finset.Ico 0 L).filter inP).card := by
        refine Finset.card_bij (fun p _ => (p.val + L - r0) % L) ?_ ?_ ?_
        · intro p hp
          refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, Nat.mod_lt _ (by omega)⟩, ?_⟩
          dsimp only [inP]
          have heq : (⟨(r0 + (p.val + L - r0) % L) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = p := by
            apply Fin.ext; dsimp; simp only [Nat.mod_add_mod, Nat.add_mod_mod]
            have : r0 + (p.val + L - r0) = L + p.val := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt p.isLt]
          rw [heq]; exact hp
        · intro p1 _ p2 _ heq; have h1 := p1.isLt; have h2 := p2.isLt
          have hmod1 : (p1.val + L - r0) % L = if r0 ≤ p1.val then p1.val - r0 else p1.val + L - r0 := by
            by_cases hc : r0 ≤ p1.val
            · rw [if_pos hc]; have : p1.val + L - r0 = L + (p1.val - r0) := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            · rw [if_neg hc, Nat.mod_eq_of_lt (by omega)]
          have hmod2 : (p2.val + L - r0) % L = if r0 ≤ p2.val then p2.val - r0 else p2.val + L - r0 := by
            by_cases hc : r0 ≤ p2.val
            · rw [if_pos hc]; have : p2.val + L - r0 = L + (p2.val - r0) := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            · rw [if_neg hc, Nat.mod_eq_of_lt (by omega)]
          rw [hmod1, hmod2] at heq; split_ifs at heq <;> exact Fin.ext (by omega)
        · intro k hk; rw [Finset.mem_filter, Finset.mem_Ico] at hk
          refine ⟨⟨(r0 + k) % L, Nat.mod_lt _ (by omega)⟩, hk.2, ?_⟩; dsimp
          by_cases hc : r0 + k < L
          · rw [Nat.mod_eq_of_lt hc]; have : r0 + k + L - r0 = L + k := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hk.1.2]
          · have hmod : (r0 + k) % L = r0 + k - L := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hmod]
            have : r0 + k - L + L - r0 = k := by omega
            rw [this, Nat.mod_eq_of_lt hk.1.2]
      rw [hPeq]; exact hmain

private lemma attach_forb_d {m d : ℕ} (hm : 5 ≤ m) (hd : 1 ≤ d)
    (G : SimpleGraph (Fin (m + d + 1) ⊕ Fin (m + d)))
    (ha : ∀ i : Fin (m + d), G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr i))
    (hb : ∀ i : Fin (m + d), G.Adj (Sum.inr i) (Sum.inl ⟨(i.val + 1) % (m + d), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m + d); omega⟩))
    (hno : ∀ k : ℕ, m ≤ k → k < m + d → ¬ (cycleGraph (2 * k) ⊑ G))
    (x : Fin (m + d)) (hx : G.Adj (Sum.inl ⟨m + d, by omega⟩) (Sum.inr x))
    (t : ℕ) (ht1 : 2 ≤ t) (ht2 : t ≤ d + 1) :
    ¬ G.Adj (Sum.inl ⟨m + d, by omega⟩) (Sum.inr ⟨(x.val + t) % (m + d), Nat.mod_lt _ (by omega)⟩) := by
  intro hxt
  let L := m + d; let k := L - t + 1
  have hk1 : m ≤ k := (by omega); have hk2 : k < L := (by omega); have hk3 : 3 ≤ k := by omega
  let u : Fin k → Fin (L + 1) ⊕ Fin L := fun i =>
    if i.val = 0 then Sum.inl ⟨L, by omega⟩
    else Sum.inl ⟨(x.val + t + i.val) % L, by have := Nat.mod_lt (x.val + t + i.val) (by omega : 0 < L); omega⟩
  let v : Fin k → Fin (L + 1) ⊕ Fin L := fun i =>
    Sum.inr ⟨(x.val + t + i.val) % L, Nat.mod_lt _ (by omega)⟩
  have hcyc : cycleGraph (2 * k) ⊑ G := by
    refine cycle_of_alt hk3 u v ?_ ?_ ?_ ?_ ?_
    · intro i j hij; have hi := i.isLt; have hj := j.isLt; dsimp only [u] at hij
      split_ifs at hij with hi0 hj0 hj0'
      · exact Fin.ext (by omega)
      · have := Fin.mk.inj (Sum.inl.inj hij); have := Nat.mod_lt (x.val + t + j.val) (by omega : 0 < L); omega
      · have := Fin.mk.inj (Sum.inl.inj hij); have := Nat.mod_lt (x.val + t + i.val) (by omega : 0 < L); omega
      · have h := Fin.mk.inj (Sum.inl.inj hij)
        have hmod : ∀ a < L, ((x.val + t) % L + a) % L = (x.val + t + a) % L := fun a _ => by
          simp only [Nat.mod_add_mod, Nat.add_mod_mod]
        rw [← hmod i.val (by omega), ← hmod j.val (by omega)] at h
        set b := (x.val + t) % L; have hb' : b < L := Nat.mod_lt _ (by omega)
        have ha1 : (b + i.val) % L = if b + i.val < L then b + i.val else b + i.val - L := by
          by_cases hc : b + i.val < L
          · rw [if_pos hc, Nat.mod_eq_of_lt hc]
          · rw [if_neg hc, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have ha2 : (b + j.val) % L = if b + j.val < L then b + j.val else b + j.val - L := by
          by_cases hc : b + j.val < L
          · rw [if_pos hc, Nat.mod_eq_of_lt hc]
          · rw [if_neg hc, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [ha1, ha2] at h; split_ifs at h <;> exact Fin.ext (by omega)
    · intro i j hij; have hi := i.isLt; have hj := j.isLt; dsimp only [v] at hij
      have h := Fin.mk.inj (Sum.inr.inj hij)
      have hmod : ∀ a < L, ((x.val + t) % L + a) % L = (x.val + t + a) % L := fun a _ => by
        simp only [Nat.mod_add_mod, Nat.add_mod_mod]
      rw [← hmod i.val (by omega), ← hmod j.val (by omega)] at h
      set b := (x.val + t) % L; have hb' : b < L := Nat.mod_lt _ (by omega)
      have ha1 : (b + i.val) % L = if b + i.val < L then b + i.val else b + i.val - L := by
        by_cases hc : b + i.val < L
        · rw [if_pos hc, Nat.mod_eq_of_lt hc]
        · rw [if_neg hc, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have ha2 : (b + j.val) % L = if b + j.val < L then b + j.val else b + j.val - L := by
        by_cases hc : b + j.val < L
        · rw [if_pos hc, Nat.mod_eq_of_lt hc]
        · rw [if_neg hc, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [ha1, ha2] at h; split_ifs at h <;> exact Fin.ext (by omega)
    · intro i j; dsimp only [u, v]; split_ifs <;> simp
    · intro i; dsimp only [u, v]
      by_cases hi0 : i.val = 0
      · rw [if_pos hi0, hi0, add_zero]; exact hxt
      · rw [if_neg hi0]; exact ha ⟨(x.val + t + i.val) % L, Nat.mod_lt _ (by omega)⟩
    · intro i; have hi := i.isLt; dsimp only [u, v]
      by_cases hlast : i.val + 1 < k
      · simp only [Nat.mod_eq_of_lt hlast, if_neg (by omega : ¬ i.val + 1 = 0)]
        have hstep := hb ⟨(x.val + t + i.val) % L, Nat.mod_lt _ (by omega)⟩
        convert hstep using 2; apply Fin.ext; dsimp only [L]
        rw [Nat.mod_add_mod]; congr 1
      · have hmod : (i.val + 1) % k = 0 := by have : i.val + 1 = k := (by omega); rw [this, Nat.mod_self]
        simp only [hmod, if_pos rfl]
        have hx_eq : (⟨(x.val + t + i.val) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = x := by
          apply Fin.ext; dsimp; have : x.val + t + i.val = x.val + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
        rw [hx_eq]; exact hx.symm
  exact hno k hk1 hk2 hcyc

private lemma d1_gap_n1_n3 {L : ℕ} [NeZero L] (hL : 6 ≤ L)
    (S : Finset (ZMod L)) (hforb : ∀ x ∈ S, x + 2 ∉ S) :
    let T := S.filter fun x => x + 1 ∈ S
    let U := S.filter fun x => x + 3 ∈ S
    4 * S.card ≤ L + 3 * T.card + U.card ∧ T.card ≤ S.card / 2 ∧ T.card ≤ L / 4 ∧ T.card + U.card ≤ S.card := by
  intro T U
  have hTU_disj : Disjoint T U := by
    rw [Finset.disjoint_left]; intro x hxT hxU
    have hx1 := (Finset.mem_filter.mp hxT).2; have hx3 := (Finset.mem_filter.mp hxU).2
    have heq : (x + 1) + 2 = x + 3 := by ring
    exact hforb (x + 1) hx1 (heq ▸ hx3)
  have hTU_le : T.card + U.card ≤ S.card := by
    rw [← Finset.card_union_of_disjoint hTU_disj]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hT_sub_S : T ⊆ S := Finset.filter_subset _ _
  have hT1_sub_S : T.image (· + 1) ⊆ S := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact (Finset.mem_filter.mp hx).2
  have hT_T1_disj : Disjoint T (T.image (· + 1)) := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz2
    have hxS := (Finset.mem_filter.mp hx).1; have hx2 := (Finset.mem_filter.mp hz1).2
    have heq : x + 2 = (x + 1) + 1 := by ring
    exact hforb x hxS (heq ▸ hx2)
  have hT_half : T.card ≤ S.card / 2 := by
    have h1 : (T ∪ T.image (· + 1)).card ≤ S.card := Finset.card_le_card (Finset.union_subset hT_sub_S hT1_sub_S)
    rw [Finset.card_union_of_disjoint hT_T1_disj, Finset.card_image_of_injective T (add_left_injective _)] at h1; omega
  have hT_forb13 : ∀ x ∈ T, ∀ j : ℕ, 1 ≤ j → j ≤ 3 → x + (j : ZMod L) ∉ T := by
    intro x hx j hj1 hj3 hxj
    have hxS := (Finset.mem_filter.mp hx).1; have hx1 := (Finset.mem_filter.mp hx).2
    have hxjS := (Finset.mem_filter.mp hxj).1; have hxj1 := (Finset.mem_filter.mp hxj).2
    rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl
    · exact hforb x hxS (by have : x + 2 = (x + (1 : ℕ)) + 1 := (by push_cast; ring); exact this ▸ hxj1)
    · exact hforb x hxS (by simpa using hxjS)
    · exact hforb (x + 1) hx1 (by have : (x + 1) + 2 = x + (3 : ℕ) := (by push_cast; ring); exact this ▸ hxjS)
  have hT_quarter : T.card ≤ L / 4 := by
    have h4 := zmod_forb_1_to_r_le (r := 3) (by omega) (by omega) T hT_forb13; omega
  let lenB : ZMod L → ℕ := fun x => if x ∈ T then 1 else if x ∈ U then 3 else 4
  let B : ZMod L → Finset (ZMod L) := fun x => (Finset.range (lenB x)).image (fun j : ℕ => x + (j : ZMod L))
  have hB_out : ∀ x ∈ S, ∀ j : ℕ, 1 ≤ j → j < lenB x → x + (j : ZMod L) ∉ S := by
    intro x hx j hj1 hjlt; dsimp only [lenB] at hjlt; split_ifs at hjlt with hT hU
    · omega
    · rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
      · intro h1; exact hT (Finset.mem_filter.mpr ⟨hx, by simpa using h1⟩)
      · simpa using hforb x hx
    · rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl
      · intro h1; exact hT (Finset.mem_filter.mpr ⟨hx, by simpa using h1⟩)
      · simpa using hforb x hx
      · intro h3; exact hU (Finset.mem_filter.mpr ⟨hx, by simpa using h3⟩)
  have hB_disj : (S : Set (ZMod L)).PairwiseDisjoint B := by
    intro x1 hx1 x2 hx2 hne; rw [Finset.mem_coe] at hx1 hx2; change Disjoint _ _; rw [Finset.disjoint_left]
    intro z hz1 hz2; obtain ⟨j1, hj1, rfl⟩ := Finset.mem_image.mp hz1
    obtain ⟨j2, hj2, heq⟩ := Finset.mem_image.mp hz2; rw [Finset.mem_range] at hj1 hj2
    by_cases hlt : j1 < j2
    · have hdiff : x2 + ((j2 - j1 : ℕ) : ZMod L) = x1 := by rw [Nat.cast_sub (by omega)]; linear_combination heq
      exact hB_out x2 hx2 (j2 - j1) (by omega) (by omega) (hdiff ▸ hx1)
    · have hgt : j2 < j1 := by by_contra hle; have hjeq : j1 = j2 := (by omega); subst hjeq; exact hne (add_right_cancel heq).symm
      have hdiff : x1 + ((j1 - j2 : ℕ) : ZMod L) = x2 := by rw [Nat.cast_sub (by omega)]; linear_combination -heq
      exact hB_out x1 hx1 (j1 - j2) (by omega) (by omega) (hdiff ▸ hx2)
  have hB_card : ∀ x ∈ S, (B x).card = lenB x := fun x _ => by
    dsimp only [B]; rw [Finset.card_image_of_injOn]
    · simp
    · intro j1 hj1 j2 hj2 heq; rw [Finset.mem_coe, Finset.mem_range] at hj1 hj2
      have hlt1 : j1 < L := by dsimp only [lenB] at hj1; split_ifs at hj1 <;> omega
      have hlt2 : j2 < L := by dsimp only [lenB] at hj2; split_ifs at hj2 <;> omega
      have hv := congrArg ZMod.val (add_left_cancel heq)
      rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
  have hsum_le : ∑ x ∈ S, lenB x ≤ L := by
    have h1 : (S.biUnion B).card ≤ (Finset.univ : Finset (ZMod L)).card := Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_biUnion hB_disj, Finset.sum_congr rfl hB_card, Finset.card_univ, ZMod.card] at h1; exact h1
  have hsum_eq : (∑ x ∈ S, lenB x) + 3 * T.card + U.card = 4 * S.card := by
    have h1 : (∑ x ∈ S, lenB x) + (∑ x ∈ S, if x ∈ T then 3 else if x ∈ U then 1 else 0) = ∑ x ∈ S, 4 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ => ?_; dsimp only [lenB]; split_ifs <;> omega
    have h2 : (∑ x ∈ S, if x ∈ T then 3 else if x ∈ U then 1 else 0) = 3 * T.card + U.card := by
      have ha : (∑ x ∈ S, if x ∈ T then 3 else if x ∈ U then 1 else 0) =
          (∑ x ∈ S, if x ∈ T then 3 else 0) + (∑ x ∈ S, if x ∈ U then 1 else 0) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hT : x ∈ T
        · simp [hT, Finset.disjoint_left.mp hTU_disj hT]
        · simp [hT]
      rw [ha, ← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
      have hTf : S.filter (fun x => x ∈ T) = T := by
        ext x; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hT_sub_S h, h⟩⟩
      have hUf : S.filter (fun x => x ∈ U) = U := by
        ext x; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨(Finset.filter_subset _ _) h, h⟩⟩
      rw [hTf, hUf]; ring
    rw [Finset.sum_const, smul_eq_mul] at h1; omega
  exact ⟨by omega, hT_half, hT_quarter, hTU_le⟩

private lemma foldl_min_le_of_mem {l : List ℕ} {init x : ℕ} (hx : x ∈ l) : l.foldl min init ≤ x := by
  induction l generalizing init with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · have hle : ∀ (ys : List ℕ) (acc : ℕ), ys.foldl min acc ≤ acc := by
        intro ys; induction ys with
        | nil => intro acc; exact le_rfl
        | cons y ys' ih' => intro acc; simp only [List.foldl_cons]; exact le_trans (ih' _) (min_le_left _ _)
      exact le_trans (hle as _) (min_le_right _ _)
    · exact ih hmem

private def listMinOr0 (l : List ℕ) : ℕ :=
  match l with
  | [] => 0
  | v :: vs => vs.foldl min v

private lemma foldl_min_match_le {l : List ℕ} {x : ℕ} (hx : x ∈ l) : listMinOr0 l ≤ x := by
  cases l with
  | nil => cases hx
  | cons v vs =>
    dsimp only [listMinOr0]
    rcases List.mem_cons.mp hx with rfl | hmem'
    · have hle : ∀ (ys : List ℕ) (acc : ℕ), ys.foldl min acc ≤ acc := by
        intro ys; induction ys with
        | nil => intro acc; exact le_rfl
        | cons y ys' ih' => intro acc; simp only [List.foldl_cons]; exact le_trans (ih' _) (min_le_left _ _)
      exact hle vs x
    · exact foldl_min_le_of_mem hmem'

/-- Helper: `T = S ∩ (S - 1)` is `{1, 2, 3}`-free when `S` is `{2}`-free, and `{1, 2, 3, 4}`-free when `S` is `{2, 3}`-free. -/
private lemma T_forb_d1 {L : ℕ} [NeZero L] (S : Finset (ZMod L)) (hforb : ∀ x ∈ S, x + 2 ∉ S) :
    let T := S.filter fun x => x + 1 ∈ S
    ∀ x ∈ T, ∀ j : ℕ, 1 ≤ j → j ≤ 3 → x + (j : ZMod L) ∉ T := by
  intro T x hx j hj1 hj3 hxj
  have hxS := (Finset.mem_filter.mp hx).1; have hx1 := (Finset.mem_filter.mp hx).2
  have hxjS := (Finset.mem_filter.mp hxj).1; have hxj1 := (Finset.mem_filter.mp hxj).2
  rcases (show j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl
  · exact hforb x hxS (by have : x + 2 = (x + (1 : ℕ)) + 1 := (by push_cast; ring); exact this ▸ hxj1)
  · exact hforb x hxS (by simpa using hxjS)
  · exact hforb (x + 1) hx1 (by have : (x + 1) + 2 = x + (3 : ℕ) := (by push_cast; ring); exact this ▸ hxjS)

private lemma T_forb_d2 {L : ℕ} [NeZero L] (S : Finset (ZMod L))
    (h2 : ∀ x ∈ S, x + 2 ∉ S) (h3 : ∀ x ∈ S, x + 3 ∉ S) :
    let T := S.filter fun x => x + 1 ∈ S
    ∀ x ∈ T, ∀ j : ℕ, 1 ≤ j → j ≤ 4 → x + (j : ZMod L) ∉ T := by
  intro T x hx j hj1 hj4 hxj
  have hxS := (Finset.mem_filter.mp hx).1; have hx1 := (Finset.mem_filter.mp hx).2
  have hxjS := (Finset.mem_filter.mp hxj).1; have hxj1 := (Finset.mem_filter.mp hxj).2
  rcases (show j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl | rfl | rfl | rfl
  · exact h2 x hxS (by have : x + 2 = (x + (1 : ℕ)) + 1 := (by push_cast; ring); exact this ▸ hxj1)
  · exact h2 x hxS (by simpa using hxjS)
  · exact h3 x hxS (by simpa using hxjS)
  · exact h3 (x + 1) hx1 (by have : (x + 1) + 3 = x + (4 : ℕ) := (by push_cast; ring); exact this ▸ hxjS)

private lemma zmod_int_diff_kill {L r : ℕ} [NeZero L] {T : Finset (ZMod L)}
    (hT : ∀ x ∈ T, ∀ j : ℕ, 1 ≤ j → j ≤ r → x + (j : ZMod L) ∉ T)
    {x y : ZMod L} (hx : x ∈ T) (hy : y ∈ T) (z : ℤ)
    (hxy : x - y = (z : ZMod L)) (hz1 : -(r : ℤ) ≤ z) (hz2 : z ≤ (r : ℤ)) :
    x = y := by
  by_cases h0 : z = 0
  · subst h0; simp only [Int.cast_zero] at hxy; exact sub_eq_zero.mp hxy
  · by_cases hpos : 0 < z
    · exfalso; refine hT y hy z.toNat (by omega) (by omega) ?_
      have hcast : (z.toNat : ZMod L) = (z : ZMod L) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      rw [hcast, ← hxy, add_sub_cancel]; exact hx
    · exfalso; refine hT x hx (-z).toNat (by omega) (by omega) ?_
      have hcast : ((-z).toNat : ZMod L) = -(z : ZMod L) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), Int.cast_neg]
      rw [hcast, ← hxy]; have : x + -(x - y) = y := by abel
      rw [this]; exact hy

private lemma inv_T_d1_le {L : ℕ} [NeZero L] (hL : 6 ≤ L) (T : Finset (ZMod L))
    (hT_forb : ∀ x ∈ T, ∀ j : ℕ, 1 ≤ j → j ≤ 3 → x + (j : ZMod L) ∉ T)
    (a b : ZMod L) (hba : b - a = 0 ∨ b - a = -1 ∨ b - a = 1 ∨ b - a = -2) :
    (((T ×ˢ T).image fun p => (p.1 + a, p.2 + b)).filter fun z =>
      ¬ (3 ≤ (z.1 - z.2).val ∧ (z.1 - z.2).val ≤ L - 2)).card ≤ T.card := by
  have hL0 : ((L : ℕ) : ZMod L) = 0 := ZMod.natCast_self L
  have hm1 : ((L - 1 : ℕ) : ZMod L) = -1 := by
    have h1 : (L - 1 : ℕ) + 1 = L := by omega
    have h2 : ((L - 1 : ℕ) : ZMod L) + 1 = 0 := by rw [← Nat.cast_one (R := ZMod L), ← Nat.cast_add, h1]; exact hL0
    exact eq_neg_of_add_eq_zero_left h2
  have hd_int : ∃ d : ℤ, -2 ≤ d ∧ d ≤ 1 ∧ b - a = (d : ZMod L) := by
    rcases hba with h | h | h | h
    · exact ⟨0, by omega, by omega, by simpa using h⟩
    · exact ⟨-1, by omega, by omega, by simpa using h⟩
    · exact ⟨1, by omega, by omega, by simpa using h⟩
    · exact ⟨-2, by omega, by omega, by simpa using h⟩
  obtain ⟨d, hd1, hd2, hba_eq⟩ := hd_int
  have hsub : (((T ×ˢ T).image fun p => (p.1 + a, p.2 + b)).filter fun z =>
      ¬ (3 ≤ (z.1 - z.2).val ∧ (z.1 - z.2).val ≤ L - 2)) ⊆
      T.image fun x => (x + a, x + b) := by
    intro z hz; rw [Finset.mem_filter] at hz
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hz.1
    have hx := (Finset.mem_product.mp hxy).1; have hy := (Finset.mem_product.mp hxy).2
    have hnot := hz.2; dsimp only at hnot
    have hvlt := ((x + a) - (y + b)).val_lt
    have hc_int : ∃ c : ℤ, -1 ≤ c ∧ c ≤ 2 ∧ (x + a) - (y + b) = (c : ZMod L) := by
      have hcases : ((x + a) - (y + b)).val = 0 ∨ ((x + a) - (y + b)).val = 1 ∨
          ((x + a) - (y + b)).val = 2 ∨ ((x + a) - (y + b)).val = L - 1 := by omega
      rcases hcases with h | h | h | h
      · exact ⟨0, by omega, by omega, by rw [← ZMod.natCast_zmod_val ((x + a) - (y + b)), h]; simp⟩
      · exact ⟨1, by omega, by omega, by rw [← ZMod.natCast_zmod_val ((x + a) - (y + b)), h]; simp⟩
      · exact ⟨2, by omega, by omega, by rw [← ZMod.natCast_zmod_val ((x + a) - (y + b)), h]; simp⟩
      · exact ⟨-1, by omega, by omega, by rw [← ZMod.natCast_zmod_val ((x + a) - (y + b)), h, hm1]; simp⟩
    obtain ⟨c, hc1, hc2, hc_eq⟩ := hc_int
    have hxy_d : x - y = ((c + d : ℤ) : ZMod L) := by
      rw [Int.cast_add, ← hc_eq, ← hba_eq]; abel
    have hxy_eq : x = y := zmod_int_diff_kill hT_forb hx hy (c + d) hxy_d (by omega) (by omega)
    subst hxy_eq; exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
  exact le_trans (Finset.card_le_card hsub) Finset.card_image_le

private lemma inv_T_d2_le {L : ℕ} [NeZero L] (hL : 7 ≤ L) (T : Finset (ZMod L))
    (hT_forb : ∀ x ∈ T, ∀ j : ℕ, 1 ≤ j → j ≤ 4 → x + (j : ZMod L) ∉ T)
    (a b : ZMod L) (ke : ℕ)
    (hspec : (b - a = -2 ∨ b - a = 0 ∨ b - a = -1 ∨ b - a = 1) ∧ ke = 0 ∨
      (b - a = 2 ∧ ke = 5) ∨ (b - a = -3 ∧ ke = 5)) :
    (((T ×ˢ T).image fun p => (p.1 + a, p.2 + b)).filter fun z =>
      ¬ (4 ≤ (z.1 - z.2).val ∧ (z.1 - z.2).val ≤ L - 3)).card ≤
      (if ke = 0 then 1 else 2) * T.card := by
  have hL0 : ((L : ℕ) : ZMod L) = 0 := ZMod.natCast_self L
  have hm1 : ((L - 1 : ℕ) : ZMod L) = -1 := by
    have h1 : (L - 1 : ℕ) + 1 = L := by omega
    have h2 : ((L - 1 : ℕ) : ZMod L) + 1 = 0 := by rw [← Nat.cast_one (R := ZMod L), ← Nat.cast_add, h1]; exact hL0
    exact eq_neg_of_add_eq_zero_left h2
  have hm2 : ((L - 2 : ℕ) : ZMod L) = -2 := by
    have h1 : (L - 2 : ℕ) + 2 = L := by omega
    have h2 : ((L - 2 : ℕ) : ZMod L) + 2 = 0 := by
      rw [show (2 : ZMod L) = ((2 : ℕ) : ZMod L) by norm_num, ← Nat.cast_add, h1]; exact hL0
    exact eq_neg_of_add_eq_zero_left h2
  have hdiff_int : ∀ x y : ZMod L, ¬ (4 ≤ ((x + a) - (y + b)).val ∧ ((x + a) - (y + b)).val ≤ L - 3) →
      ∃ c : ℤ, -2 ≤ c ∧ c ≤ 3 ∧ (x + a) - (y + b) = (c : ZMod L) := by
    intro x y hnot
    have hvlt := ((x + a) - (y + b)).val_lt
    have hc : ((x + a) - (y + b)).val = 0 ∨ ((x + a) - (y + b)).val = 1 ∨ ((x + a) - (y + b)).val = 2 ∨
        ((x + a) - (y + b)).val = 3 ∨ ((x + a) - (y + b)).val = L - 2 ∨ ((x + a) - (y + b)).val = L - 1 := by omega
    rcases hc with h | h | h | h | h | h
    · exact ⟨0, by omega, by omega, by rw [← ZMod.natCast_zmod_val ((x + a) - (y + b)), h]; simp⟩
    · exact ⟨1, by omega, by omega, by rw [← ZMod.natCast_zmod_val ((x + a) - (y + b)), h]; simp⟩
    · exact ⟨2, by omega, by omega, by rw [← ZMod.natCast_zmod_val ((x + a) - (y + b)), h]; simp⟩
    · exact ⟨3, by omega, by omega, by rw [← ZMod.natCast_zmod_val ((x + a) - (y + b)), h]; simp⟩
    · exact ⟨-2, by omega, by omega, by rw [← ZMod.natCast_zmod_val ((x + a) - (y + b)), h, hm2]; simp⟩
    · exact ⟨-1, by omega, by omega, by rw [← ZMod.natCast_zmod_val ((x + a) - (y + b)), h, hm1]; simp⟩
  rcases hspec with ⟨hba, rfl⟩ | ⟨hba, rfl⟩ | ⟨hba, rfl⟩
  · rw [if_pos rfl, one_mul]
    have hd_int : ∃ d : ℤ, -2 ≤ d ∧ d ≤ 1 ∧ b - a = (d : ZMod L) := by
      rcases hba with h | h | h | h
      · exact ⟨-2, by omega, by omega, by simpa using h⟩
      · exact ⟨0, by omega, by omega, by simpa using h⟩
      · exact ⟨-1, by omega, by omega, by simpa using h⟩
      · exact ⟨1, by omega, by omega, by simpa using h⟩
    obtain ⟨d, hd1, hd2, hba_eq⟩ := hd_int
    have hsub : (((T ×ˢ T).image fun p => (p.1 + a, p.2 + b)).filter fun z =>
        ¬ (4 ≤ (z.1 - z.2).val ∧ (z.1 - z.2).val ≤ L - 3)) ⊆ T.image fun x => (x + a, x + b) := by
      intro z hz; rw [Finset.mem_filter] at hz
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hz.1
      have hx := (Finset.mem_product.mp hxy).1; have hy := (Finset.mem_product.mp hxy).2
      obtain ⟨c, hc1, hc2, hc_eq⟩ := hdiff_int x y hz.2
      have hxy_d : x - y = ((c + d : ℤ) : ZMod L) := by rw [Int.cast_add, ← hc_eq, ← hba_eq]; abel
      have hxy_eq : x = y := zmod_int_diff_kill hT_forb hx hy (c + d) hxy_d (by omega) (by omega)
      subst hxy_eq; exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
    exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
  · rw [if_neg (by omega)]
    have hsub : (((T ×ˢ T).image fun p => (p.1 + a, p.2 + b)).filter fun z =>
        ¬ (4 ≤ (z.1 - z.2).val ∧ (z.1 - z.2).val ≤ L - 3)) ⊆
        (T.image fun y => (y + a, y + b)) ∪ (T.image fun y => (y + 5 + a, y + b)) := by
      intro z hz; rw [Finset.mem_filter] at hz
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hz.1
      have hx := (Finset.mem_product.mp hxy).1; have hy := (Finset.mem_product.mp hxy).2
      obtain ⟨c, hc1, hc2, hc_eq⟩ := hdiff_int x y hz.2
      have hxy_d : x - y = ((c + 2 : ℤ) : ZMod L) := by rw [Int.cast_add, Int.cast_ofNat, ← hc_eq, ← hba]; abel
      by_cases hc3 : c = 3
      · subst hc3
        have hx5 : x = y + 5 := eq_add_of_sub_eq' (by simpa using hxy_d)
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, hy, by rw [hx5]⟩)
      · have hxy_eq : x = y := zmod_int_diff_kill hT_forb hx hy (c + 2) hxy_d (by omega) (by omega)
        subst hxy_eq; exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ (T.image fun y => (y + a, y + b)).card + (T.image fun y => (y + 5 + a, y + b)).card := Finset.card_union_le _ _
      _ ≤ T.card + T.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * T.card := by omega
  · rw [if_neg (by omega)]
    have hsub : (((T ×ˢ T).image fun p => (p.1 + a, p.2 + b)).filter fun z =>
        ¬ (4 ≤ (z.1 - z.2).val ∧ (z.1 - z.2).val ≤ L - 3)) ⊆
        (T.image fun x => (x + a, x + b)) ∪ (T.image fun x => (x + a, x + 5 + b)) := by
      intro z hz; rw [Finset.mem_filter] at hz
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hz.1
      have hx := (Finset.mem_product.mp hxy).1; have hy := (Finset.mem_product.mp hxy).2
      obtain ⟨c, hc1, hc2, hc_eq⟩ := hdiff_int x y hz.2
      have hxy_d : x - y = ((c + (-3) : ℤ) : ZMod L) := by
        rw [Int.cast_add, Int.cast_neg, Int.cast_ofNat, ← hc_eq, ← hba]; abel
      by_cases hcm2 : c = -2
      · subst hcm2
        have hy5 : y = x + 5 := by
          have : y - x = 5 := by
            have h' : x - y = -(5 : ZMod L) := by simpa using hxy_d
            have : y - x = -(x - y) := by abel
            rw [this, h', neg_neg]
          exact eq_add_of_sub_eq' this
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, hx, by rw [hy5]⟩)
      · have hxy_eq : x = y := zmod_int_diff_kill hT_forb hx hy (c + (-3)) hxy_d (by omega) (by omega)
        subst hxy_eq; exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ (T.image fun x => (x + a, x + b)).card + (T.image fun x => (x + a, x + 5 + b)).card := Finset.card_union_le _ _
      _ ≤ T.card + T.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * T.card := by omega

/-- Part 3a of `CrossAndChordEngines`: exact `1-chord+v` diagonal runs AND analytic `minFcapD1` for `d = 1`. -/
private theorem engine_chordkill_d1 :
    ∀ (m : ℕ) (_hm : 5 ≤ m),
      let L := m + 1
      ∀ G : SimpleGraph (Fin (L + 1) ⊕ Fin L),
        (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
        (∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr i)) →
        (∀ i : Fin L, G.Adj (Sum.inr i) (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
        ¬ (cycleGraph (2 * m) ⊑ G) →
        let S : Finset (Fin L) := Finset.univ.filter fun j : Fin L => G.Adj (Sum.inl ⟨L, by omega⟩) (Sum.inr j)
        let eC := (Finset.univ.filter fun p : Fin L × Fin L => G.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr p.2)).card
        eC ≤ 2 * L + ∑ t ∈ Finset.Icc 3 (L - 2),
          alphaCycRuns L (fun p =>
            let q := (p + L - t) % L
            let inS : ℕ → Bool := fun x => decide (⟨x % L, Nat.mod_lt _ (by omega)⟩ ∈ S)
            !( (inS (p + 1) && inS (q + 1)) ||
               (inS (p + L - 1) && inS (q + L - 2)) ||
               (inS p && inS (q + 2)) ||
               (inS (p + L - 2) && inS (q + L - 1)) )) ∧
        eC ≤ 2 * L + ((m - 3) * L - minFcapD1 L S.card) / 2 := by
  intro m hm L G _ ha hb hno S eC
  haveI : NeZero L := ⟨by omega⟩
  let emb : Fin L ⊕ Fin L → Fin (L + 1) ⊕ Fin L := fun
    | Sum.inl i => Sum.inl ⟨i.val, by omega⟩
    | Sum.inr j => Sum.inr j
  have hemb_inj : Function.Injective emb := fun u v huv => by
    cases u <;> cases v <;> simp [emb] at huv
    · exact congrArg Sum.inl (Fin.ext huv)
    · exact congrArg Sum.inr huv
  let G0 : SimpleGraph (Fin L ⊕ Fin L) := G.comap emb
  have hno0 : ¬ (cycleGraph (2 * m) ⊑ G0) := fun ⟨c⟩ => hno ⟨⟨⟨emb ∘ c.toHom, fun h => c.toHom.map_rel h⟩, hemb_inj.comp c.injective⟩⟩
  let Eall := Finset.univ.filter fun p : Fin L × Fin L => G.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr p.2)
  let diag (t : ℕ) : Finset (Fin L × Fin L) := Eall.filter fun p => (p.1.val + L - p.2.val) % L = t
  have hdiag_forb : ∀ p : Fin L × Fin L, G.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr p.2) →
      let t := (p.1.val + L - p.2.val) % L; t ≠ 2 ∧ t ≠ L - 1 := by
    intro p hadj; dsimp
    have hsc := single_chord_cycles (by omega) G0 (fun i => ha i) (fun i => hb i) p.1 p.2 hadj
    refine ⟨fun h2 => hno0 ?_, fun hL1 => hno0 ?_⟩
    · have hc := hsc.2 (by omega) (by omega); rw [h2] at hc; have : L - 2 + 1 = m := (by omega); rwa [this] at hc
    · have hc := hsc.1 (by omega) (by omega); rw [hL1] at hc; have : L - 1 = m := (by omega); rwa [this] at hc
  have hpart : Eall.card ≤ 2 * L + ∑ t ∈ Finset.Icc 3 (L - 2), (diag t).card := by
    have hEq : Eall.card = ∑ t ∈ Finset.range L, (diag t).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext p; simp only [Finset.mem_biUnion, Finset.mem_range, diag, Finset.mem_filter]
        exact ⟨fun hp => ⟨(p.1.val + L - p.2.val) % L, Nat.mod_lt _ (by omega), hp, rfl⟩, fun ⟨_, _, hp, _⟩ => hp⟩
      · intro t1 _ t2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hEq]
    have hsplit : Finset.range L = ({0, 1} : Finset ℕ) ∪ ({2, L - 1} : Finset ℕ) ∪ Finset.Icc 3 (L - 2) := by
      ext t; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]; omega
    rw [hsplit]
    have hd1 : Disjoint ({0, 1} : Finset ℕ) ({2, L - 1} : Finset ℕ) := by
      rw [Finset.disjoint_left]; intro t h1 h2; simp at h1 h2; omega
    have hd2 : Disjoint (({0, 1} : Finset ℕ) ∪ {2, L - 1}) (Finset.Icc 3 (L - 2)) := by
      rw [Finset.disjoint_left]; intro t h1 h2; simp at h1 h2; omega
    rw [Finset.sum_union hd2, Finset.sum_union hd1]
    have h01 : ∑ t ∈ ({0, 1} : Finset ℕ), (diag t).card ≤ 2 * L := by
      have hle : ∀ t, (diag t).card ≤ L := fun t => by
        have : (diag t).card ≤ (Finset.univ : Finset (Fin L)).card := by
          refine Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
          intro p1 hp1 p2 hp2 heq; rw [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
          have hmod := hp1.2.trans hp2.2.symm; rw [heq] at hmod
          have h1 := p1.2.isLt; have h2 := p2.2.isLt; have hp := p2.1.isLt
          have ha1 : (p2.1.val + L - p1.2.val) % L = if p1.2.val ≤ p2.1.val then p2.1.val - p1.2.val else p2.1.val + L - p1.2.val := by
            by_cases hc : p1.2.val ≤ p2.1.val
            · rw [if_pos hc]; have : p2.1.val + L - p1.2.val = L + (p2.1.val - p1.2.val) := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            · rw [if_neg hc, Nat.mod_eq_of_lt (by omega)]
          have ha2 : (p2.1.val + L - p2.2.val) % L = if p2.2.val ≤ p2.1.val then p2.1.val - p2.2.val else p2.1.val + L - p2.2.val := by
            by_cases hc : p2.2.val ≤ p2.1.val
            · rw [if_pos hc]; have : p2.1.val + L - p2.2.val = L + (p2.1.val - p2.2.val) := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            · rw [if_neg hc, Nat.mod_eq_of_lt (by omega)]
          rw [ha1, ha2] at hmod; exact Prod.ext heq (Fin.ext (by split_ifs at hmod <;> omega))
        simpa using this
      rw [Finset.sum_pair (by omega : 0 ≠ 1)]; have := hle 0; have := hle 1; omega
    have h2L : ∑ t ∈ ({2, L - 1} : Finset ℕ), (diag t).card = 0 := by
      rw [Finset.sum_eq_zero]; intro t ht; simp at ht
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro p hp
      have hf := hdiag_forb p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hteq := (Finset.mem_filter.mp hp).2
      rcases ht with rfl | rfl <;> [exact hf.1 hteq; exact hf.2 hteq]
    omega
  -- Helper: the 4 `1-chord+v` patterns hold for every surviving chord `p ~ q` with `3 <= t <= L - 2`!
  have hpat4 : ∀ p q : Fin L, G.Adj (Sum.inl ⟨p.val, by omega⟩) (Sum.inr q) →
      3 ≤ (p.val + L - q.val) % L → (p.val + L - q.val) % L ≤ L - 2 →
      ¬ (⟨(p.val + 1) % L, Nat.mod_lt _ (by omega)⟩ ∈ S ∧ ⟨(q.val + 1) % L, Nat.mod_lt _ (by omega)⟩ ∈ S) ∧
      ¬ (⟨(p.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩ ∈ S ∧ ⟨(q.val + L - 2) % L, Nat.mod_lt _ (by omega)⟩ ∈ S) ∧
      ¬ (p ∈ S ∧ ⟨(q.val + 2) % L, Nat.mod_lt _ (by omega)⟩ ∈ S) ∧
      ¬ (⟨(p.val + L - 2) % L, Nat.mod_lt _ (by omega)⟩ ∈ S ∧ ⟨(q.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩ ∈ S) := by
    intro p q hch ht1 ht2
    have ht1' : 1 + 2 ≤ (p.val + (m + 1) - q.val) % (m + 1) := by dsimp only [L] at ht1; omega
    have ht2' : (p.val + (m + 1) - q.val) % (m + 1) ≤ m - 1 := by dsimp only [L] at ht2; omega
    have h1 := (one_chord_v_pattern hm le_rfl G ha hb hno p q hch ht1' ht2' 1 1 (by omega) (by omega)).1 (by omega) le_rfl
    have h2 := (one_chord_v_pattern hm le_rfl G ha hb hno p q hch ht1' ht2' 1 2 (by omega) (by omega)).2 (by omega) le_rfl (by omega)
    have h3 := (one_chord_v_pattern hm le_rfl G ha hb hno p q hch ht1' ht2' 0 2 (by omega) (by omega)).1 (by omega) (by omega)
    have h4 := (one_chord_v_pattern hm le_rfl G ha hb hno p q hch ht1' ht2' 2 1 (by omega) (by omega)).2 (by omega) (by omega) le_rfl
    have hSiff : ∀ j : Fin L, j ∈ S ↔ G.Adj (Sum.inl ⟨L, by omega⟩) (Sum.inr j) := fun j => by simp [S]
    refine ⟨fun ⟨a, b⟩ => h1 ⟨(hSiff _).mp a, (hSiff _).mp b⟩,
            fun ⟨a, b⟩ => h2 ⟨(hSiff _).mp a, (hSiff _).mp b⟩,
            fun ⟨a, b⟩ => h3 ⟨by
              have hpe : (⟨(p.val + 0) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = p :=
                Fin.ext (by dsimp; exact Nat.mod_eq_of_lt p.isLt)
              show G.Adj (Sum.inl ⟨L, by omega⟩) (Sum.inr ⟨(p.val + 0) % L, Nat.mod_lt _ (by omega)⟩)
              rw [hpe]; exact (hSiff p).mp a, (hSiff _).mp b⟩,
            fun ⟨a, b⟩ => h4 ⟨(hSiff _).mp a, (hSiff _).mp b⟩⟩
  constructor
  · -- Part (a): exact `alphaCycRuns` sum over `t ∈ Icc 3 (L - 2)`!
    refine le_trans hpart (Nat.add_le_add_left (Finset.sum_le_sum fun t ht => ?_) _)
    rw [Finset.mem_Icc] at ht
    let Pt : Finset (Fin L) := (diag t).image Prod.fst
    have hPt_card : Pt.card = (diag t).card := Finset.card_image_of_injOn fun p1 hp1 p2 hp2 heq => by
      rw [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
      have hmod := hp1.2.trans hp2.2.symm; rw [heq] at hmod
      have h1 := p1.2.isLt; have h2 := p2.2.isLt; have hp := p2.1.isLt
      have ha1 : (p2.1.val + L - p1.2.val) % L = if p1.2.val ≤ p2.1.val then p2.1.val - p1.2.val else p2.1.val + L - p1.2.val := by
        by_cases hc : p1.2.val ≤ p2.1.val
        · rw [if_pos hc]; have : p2.1.val + L - p1.2.val = L + (p2.1.val - p1.2.val) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        · rw [if_neg hc, Nat.mod_eq_of_lt (by omega)]
      have ha2 : (p2.1.val + L - p2.2.val) % L = if p2.2.val ≤ p2.1.val then p2.1.val - p2.2.val else p2.1.val + L - p2.2.val := by
        by_cases hc : p2.2.val ≤ p2.1.val
        · rw [if_pos hc]; have : p2.1.val + L - p2.2.val = L + (p2.1.val - p2.2.val) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        · rw [if_neg hc, Nat.mod_eq_of_lt (by omega)]
      rw [ha1, ha2] at hmod; exact Prod.ext heq (Fin.ext (by split_ifs at hmod <;> omega))
    rw [← hPt_card]
    refine card_le_alphaCycRuns (by omega) _ Pt ?_ ?_
    · intro p hp
      obtain ⟨⟨p', q'⟩, hpq, rfl⟩ := Finset.mem_image.mp hp
      have hpqf := Finset.mem_filter.mp hpq
      have hadj := (Finset.mem_filter.mp hpqf.1).2
      have ht' := hpqf.2
      have hqeq : q' = ⟨(p'.val + L - t) % L, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp; have h1 := p'.isLt; have h2 := q'.isLt
        have ha1 : (p'.val + L - q'.val) % L = if q'.val ≤ p'.val then p'.val - q'.val else p'.val + L - q'.val := by
          by_cases hc : q'.val ≤ p'.val
          · rw [if_pos hc]; have : p'.val + L - q'.val = L + (p'.val - q'.val) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          · rw [if_neg hc, Nat.mod_eq_of_lt (by omega)]
        rw [ha1] at ht'; split_ifs at ht' with hc
        · have : p'.val + L - t = L + q'.val := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt h2]
        · have : p'.val + L - t = q'.val := by omega
          rw [this, Nat.mod_eq_of_lt h2]
      have hp4 := hpat4 p' q' hadj (by rw [ht']; exact ht.1) (by rw [ht']; exact ht.2)
      have hqval : q'.val = (p'.val + L - t) % L := by rw [hqeq]
      have hmod_add : ∀ a : ℕ, ((p'.val + L - t) % L + a) % L = (q'.val + a) % L := fun a => by rw [hqval]
      have hmod_sub : ∀ a : ℕ, a ≤ L → (((p'.val + L - t) % L) + L - a) % L = (q'.val + L - a) % L := fun a _ => by rw [hqval]
      have hp_mod : (⟨p'.val % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = p' := Fin.ext (by simp [Nat.mod_eq_of_lt p'.isLt])
      dsimp only; rw [Bool.not_eq_true', Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · rw [Bool.and_eq_false_iff]; simp only [decide_eq_false_iff_not, hmod_add]
        by_contra h; push Not at h; exact hp4.1 h
      · rw [Bool.and_eq_false_iff]; simp only [decide_eq_false_iff_not, hmod_sub 2 (by omega)]
        by_contra h; push Not at h; exact hp4.2.1 h
      · rw [Bool.and_eq_false_iff]; simp only [decide_eq_false_iff_not, hp_mod, hmod_add]
        by_contra h; push Not at h; exact hp4.2.2.1 h
      · rw [Bool.and_eq_false_iff]; simp only [decide_eq_false_iff_not, hmod_sub 1 (by omega)]
        by_contra h; push Not at h; exact hp4.2.2.2 h
    · intro p hp hp1
      obtain ⟨⟨p1, q1⟩, hpq1, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨⟨p2, q2⟩, hpq2, hp2eq⟩ := Finset.mem_image.mp hp1
      have h1f := Finset.mem_filter.mp hpq1; have h2f := Finset.mem_filter.mp hpq2
      have ha1 := (Finset.mem_filter.mp h1f.1).2; have ha2 := (Finset.mem_filter.mp h2f.1).2
      have hq1 : q1 = ⟨(p1.val + L - t) % L, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp; have h1 := p1.isLt; have h2 := q1.isLt; have ht' := h1f.2
        have hmod : (p1.val + L - q1.val) % L = if q1.val ≤ p1.val then p1.val - q1.val else p1.val + L - q1.val := by
          by_cases hc : q1.val ≤ p1.val
          · rw [if_pos hc]; have : p1.val + L - q1.val = L + (p1.val - q1.val) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          · rw [if_neg hc, Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at ht'; split_ifs at ht' with hc
        · have : p1.val + L - t = L + q1.val := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt h2]
        · have : p1.val + L - t = q1.val := by omega
          rw [this, Nat.mod_eq_of_lt h2]
      have hq2 : q2 = ⟨(p1.val + 1 + L - t) % L, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp; have h1 := p2.isLt; have h2 := q2.isLt; have ht' := h2f.2
        have hmod : (p2.val + L - q2.val) % L = if q2.val ≤ p2.val then p2.val - q2.val else p2.val + L - q2.val := by
          by_cases hc : q2.val ≤ p2.val
          · rw [if_pos hc]; have : p2.val + L - q2.val = L + (p2.val - q2.val) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          · rw [if_neg hc, Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at ht'
        have h2v : p2.val = (p1.val + 1) % L := by dsimp at hp2eq; rw [hp2eq]
        have hmeq : (p2.val + L - t) % L = (p1.val + 1 + L - t) % L := by
          rw [h2v]
          have : (p1.val + 1) % L + L - t = (p1.val + 1) % L + (L - t) := by omega
          have h2' : p1.val + 1 + L - t = (p1.val + 1) + (L - t) := by omega
          rw [this, h2']; simp only [Nat.mod_add_mod, Nat.add_mod_mod]
        rw [← hmeq]; split_ifs at ht' with hc
        · have : p2.val + L - t = L + q2.val := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt h2]
        · have : p2.val + L - t = q2.val := by omega
          rw [this, Nat.mod_eq_of_lt h2]
      have hc1 : G0.Adj (Sum.inl p1) (Sum.inr ⟨(p1.val + L - t) % L, Nat.mod_lt _ (by omega)⟩) := by rw [← hq1]; exact ha1
      have hc2 : G0.Adj (Sum.inl ⟨(p1.val + 1) % L, Nat.mod_lt _ (by omega)⟩)
          (Sum.inr ⟨(p1.val + 1 + L - t) % L, Nat.mod_lt _ (by omega)⟩) := by rw [← hp2eq, ← hq2]; exact ha2
      have hcyc := two_chord_same_diag_cycle hm le_rfl G0 (fun i => ha i) (fun i => hb i) t 1 ht.1 (by omega) le_rfl (by omega) p1 hc1 hc2
      have : m + 1 - 2 * 1 + 1 = m := by omega
      rw [this] at hcyc; exact hno0 hcyc
  · -- Part (b): analytic `minFcapD1` 5-block proof!
    let CZ : Finset (ZMod L × ZMod L) := (Eall.filter fun p =>
      3 ≤ (p.1.val + L - p.2.val) % L ∧ (p.1.val + L - p.2.val) % L ≤ L - 2).image
      (fun p => ((p.1.val : ZMod L), (p.2.val : ZMod L)))
    have hCZ_eq_sum : CZ.card = ∑ t ∈ Finset.Icc 3 (L - 2), (diag t).card := by
      have hbi : Eall.filter (fun p => 3 ≤ (p.1.val + L - p.2.val) % L ∧ (p.1.val + L - p.2.val) % L ≤ L - 2) =
          (Finset.Icc 3 (L - 2)).biUnion diag := by
        ext p; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc, diag]
        exact ⟨fun ⟨hp, h1, h2⟩ => ⟨(p.1.val + L - p.2.val) % L, ⟨h1, h2⟩, hp, rfl⟩,
          fun ⟨t, ⟨h1, h2⟩, hp, hteq⟩ => ⟨hp, by omega, by omega⟩⟩
      have hcard_img : CZ.card = (Eall.filter fun p =>
          3 ≤ (p.1.val + L - p.2.val) % L ∧ (p.1.val + L - p.2.val) % L ≤ L - 2).card :=
        Finset.card_image_of_injOn fun a _ b _ h => by
          rw [Prod.mk.injEq] at h
          have h1 := congrArg ZMod.val h.1; have h2 := congrArg ZMod.val h.2
          rw [ZMod.val_natCast_of_lt a.1.isLt, ZMod.val_natCast_of_lt b.1.isLt] at h1
          rw [ZMod.val_natCast_of_lt a.2.isLt, ZMod.val_natCast_of_lt b.2.isLt] at h2
          exact Prod.ext (Fin.ext h1) (Fin.ext h2)
      rw [hcard_img, hbi, Finset.card_biUnion]
      intro t1 _ t2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    suffices h2CZ : 2 * CZ.card + minFcapD1 L S.card ≤ (m - 3) * L by
      change Eall.card ≤ _; omega
    let validD : ZMod L × ZMod L → Prop := fun p => 3 ≤ (p.1 - p.2).val ∧ (p.1 - p.2).val ≤ L - 2
    let Valid : Finset (ZMod L × ZMod L) := Finset.univ.filter validD
    have hValid_card : Valid.card = (m - 3) * L := by
      have hbij : Valid.card = (Finset.univ ×ˢ Finset.Icc 3 (L - 2) : Finset (ZMod L × ℕ)).card := by
        refine Finset.card_bij (fun p _ => (p.1, (p.1 - p.2).val)) ?_ ?_ ?_
        · intro p hp; exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr (Finset.mem_filter.mp hp).2⟩
        · intro p1 _ p2 _ heq; rw [Prod.mk.injEq] at heq
          have hdiff : p1.1 - p1.2 = p2.1 - p2.2 := ZMod.val_injective L heq.2
          exact Prod.ext heq.1 (by linear_combination heq.1 - hdiff)
        · intro q hq; rw [Finset.mem_product, Finset.mem_Icc] at hq
          refine ⟨(q.1, q.1 - (q.2 : ZMod L)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · dsimp only [validD]; have : q.1 - (q.1 - (q.2 : ZMod L)) = (q.2 : ZMod L) := by ring
            rw [this, ZMod.val_natCast_of_lt (by omega)]; exact hq.2
          · ext; · rfl
            · dsimp; have : q.1 - (q.1 - (q.2 : ZMod L)) = (q.2 : ZMod L) := by ring
              rw [this, ZMod.val_natCast_of_lt (by omega)]
      rw [hbij, Finset.card_product, Finset.card_univ, ZMod.card, Nat.card_Icc, Nat.mul_comm]
      exact congrArg (· * L) (by omega)
    have hCZ_sub : CZ ⊆ Valid := by
      intro p hp; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      have hqf := (Finset.mem_filter.mp hq).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩; dsimp only [validD]
      have hval : ((q.1.val : ZMod L) - (q.2.val : ZMod L)).val = (q.1.val + L - q.2.val) % L := by
        have h1 := q.1.isLt; have h2 := q.2.isLt
        by_cases hqp : q.2.val ≤ q.1.val
        · rw [← Nat.cast_sub hqp, ZMod.val_natCast_of_lt (by omega)]
          have : q.1.val + L - q.2.val = L + (q.1.val - q.2.val) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        · have : ((q.1.val : ZMod L) - (q.2.val : ZMod L)) = ((q.1.val + L - q.2.val : ℕ) : ZMod L) := by
            rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self]; ring
          rw [this, ZMod.val_natCast_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hval]; exact hqf
    have hCZ1_sub : CZ.image (fun p => (p.1 + 1, p.2 + 1)) ⊆ Valid := by
      intro z hz; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩; dsimp only [validD]
      have : (p.1 + 1) - (p.2 + 1) = p.1 - p.2 := by ring
      rw [this]; exact (Finset.mem_filter.mp (hCZ_sub hp)).2
    have hCZ_shift_disj : Disjoint CZ (CZ.image fun p => (p.1 + 1, p.2 + 1)) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz2
      obtain ⟨q1, hq1, hq1eq⟩ := Finset.mem_image.mp hp
      obtain ⟨q2, hq2, hq2eq⟩ := Finset.mem_image.mp hz1
      have hq1f := Finset.mem_filter.mp hq1; have hq2f := Finset.mem_filter.mp hq2
      have ha1 := (Finset.mem_filter.mp hq1f.1).2; have ha2 := (Finset.mem_filter.mp hq2f.1).2
      set t := (q1.1.val + L - q1.2.val) % L
      have hq1_2 : q1.2 = ⟨(q1.1.val + L - t) % L, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp; have h1 := q1.1.isLt; have h2 := q1.2.isLt
        have htdef : t = if q1.2.val ≤ q1.1.val then q1.1.val - q1.2.val else q1.1.val + L - q1.2.val := by
          dsimp only [t]; by_cases hc : q1.2.val ≤ q1.1.val
          · rw [if_pos hc]; have : q1.1.val + L - q1.2.val = L + (q1.1.val - q1.2.val) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          · rw [if_neg hc, Nat.mod_eq_of_lt (by omega)]
        rw [htdef]; split_ifs with hc
        · have : q1.1.val + L - (q1.1.val - q1.2.val) = L + q1.2.val := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt h2]
        · have : q1.1.val + L - (q1.1.val + L - q1.2.val) = q1.2.val := by omega
          rw [this, Nat.mod_eq_of_lt h2]
      have hq2_1 : q2.1 = ⟨(q1.1.val + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp
        have h1 : (q2.1.val : ZMod L) = (q1.1.val : ZMod L) + 1 := congrArg Prod.fst (hq2eq.trans (by rw [← hq1eq]))
        have hv := congrArg ZMod.val h1
        rwa [ZMod.val_natCast_of_lt q2.1.isLt, ZMod.val_add, ZMod.val_natCast_of_lt q1.1.isLt,
          zmod_val_one (by omega)] at hv
      have hq2_2 : q2.2 = ⟨(q1.1.val + 1 + L - t) % L, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp
        have h2 : (q2.2.val : ZMod L) = (q1.2.val : ZMod L) + 1 := congrArg Prod.snd (hq2eq.trans (by rw [← hq1eq]))
        have hv := congrArg ZMod.val h2
        rw [ZMod.val_natCast_of_lt q2.2.isLt, ZMod.val_add, ZMod.val_natCast_of_lt q1.2.isLt,
          zmod_val_one (by omega)] at hv
        rw [hv, hq1_2]; dsimp; simp only [Nat.mod_add_mod, Nat.add_mod_mod]; congr 1; omega
      have hc1 : G0.Adj (Sum.inl q1.1) (Sum.inr ⟨(q1.1.val + L - t) % L, Nat.mod_lt _ (by omega)⟩) := by rw [← hq1_2]; exact ha1
      have hc2 : G0.Adj (Sum.inl ⟨(q1.1.val + 1) % L, Nat.mod_lt _ (by omega)⟩)
          (Sum.inr ⟨(q1.1.val + 1 + L - t) % L, Nat.mod_lt _ (by omega)⟩) := by rw [← hq2_1, ← hq2_2]; exact ha2
      have hcyc := two_chord_same_diag_cycle hm le_rfl G0 (fun i => ha i) (fun i => hb i) t 1
        hq1f.2.1 (by omega) le_rfl (by omega) q1.1 hc1 hc2
      have : m + 1 - 2 * 1 + 1 = m := (by omega); rw [this] at hcyc; exact hno0 hcyc
    have hCZ1_card : (CZ.image fun p => (p.1 + 1, p.2 + 1)).card = CZ.card :=
      Finset.card_image_of_injective CZ (fun a b h => by rw [Prod.mk.injEq] at h; exact Prod.ext (add_right_cancel h.1) (add_right_cancel h.2))
    unfold minFcapD1
    by_cases h4W : 4 * S.card ≤ L
    · rw [if_pos h4W, add_zero]
      have hu := Finset.card_le_card (Finset.union_subset hCZ_sub hCZ1_sub)
      rw [Finset.card_union_of_disjoint hCZ_shift_disj, hCZ1_card, hValid_card] at hu; omega
    · rw [if_neg h4W]
      let SZ : Finset (ZMod L) := S.image (fun j => (j.val : ZMod L))
      have hSZ_card : SZ.card = S.card := Finset.card_image_of_injOn fun a _ b _ h => by
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt a.isLt, ZMod.val_natCast_of_lt b.isLt] at hv; exact Fin.ext hv
      have hSZ_forb : ∀ x ∈ SZ, x + 2 ∉ SZ := by
        intro x hx hx2
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨k, hk, hkeq⟩ := Finset.mem_image.mp hx2
        have hke : k = ⟨(j.val + 2) % L, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext; dsimp; have hv := congrArg ZMod.val hkeq
          rwa [ZMod.val_natCast_of_lt k.isLt, ZMod.val_add, ZMod.val_natCast_of_lt j.isLt,
            zmod_val_two (by omega)] at hv
        have hjA := (Finset.mem_filter.mp hj).2; have hkA := (Finset.mem_filter.mp hk).2
        rw [hke] at hkA
        exact attach_forb_d hm le_rfl G ha hb (fun r hr1 hr2 => by have : r = m := (by omega); subst this; exact hno) j hjA 2 le_rfl le_rfl hkA
      let T := SZ.filter fun x => x + 1 ∈ SZ
      let U := SZ.filter fun x => x + 3 ∈ SZ
      have hgap := d1_gap_n1_n3 (by omega) SZ hSZ_forb; dsimp only at hgap; rw [hSZ_card] at hgap
      have hT_forb := T_forb_d1 SZ hSZ_forb; dsimp only at hT_forb
      -- The 5 blocks inside `F_all ∩ (F_all + (1, 1))`:
      let B0 : Finset (ZMod L × ZMod L) := T ×ˢ T
      let B1 : Finset (ZMod L × ZMod L) := (T ×ˢ T).image fun p => (p.1 + 2, p.2 + 3)
      let B2 : Finset (ZMod L × ZMod L) := (T ×ˢ T).image fun p => (p.1 + 1, p.2 - 1)
      let B3 : Finset (ZMod L × ZMod L) := (T ×ˢ T).image fun p => (p.1 + 3, p.2 + 2)
      let B4 : Finset (ZMod L × ZMod L) := (SZ ×ˢ U).image fun p => (p.1 + 1, p.2 + 2)
      let Uall := B0 ∪ B1 ∪ B2 ∪ B3 ∪ B4
      let Ball := Uall.filter validD
      have hforb_CZ : ∀ p : ZMod L × ZMod L, p ∈ CZ →
          ¬ (p.1 + 1 ∈ SZ ∧ p.2 + 1 ∈ SZ) ∧
          ¬ (p.1 - 1 ∈ SZ ∧ p.2 - 2 ∈ SZ) ∧
          ¬ (p.1 ∈ SZ ∧ p.2 + 2 ∈ SZ) ∧
          ¬ (p.1 - 2 ∈ SZ ∧ p.2 - 1 ∈ SZ) := by
        intro p hp; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
        have hqf := Finset.mem_filter.mp hq; have hadj := (Finset.mem_filter.mp hqf.1).2
        have hcv := hpat4 q.1 q.2 hadj hqf.2.1 hqf.2.2
        have hmemSZ : ∀ (k : ℕ), ((k : ZMod L) ∈ SZ) ↔ (⟨k % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∈ S := fun k => by
          constructor
          · intro hk; obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hk
            have hje : j = ⟨k % L, Nat.mod_lt _ (by omega)⟩ := by
              apply Fin.ext; dsimp; have hv := congrArg ZMod.val hjeq
              rwa [ZMod.val_natCast_of_lt j.isLt, ZMod.val_natCast] at hv
            rwa [← hje]
          · intro hk; refine Finset.mem_image.mpr ⟨⟨k % L, Nat.mod_lt _ (by omega)⟩, hk, ZMod.natCast_mod k L⟩
        have hsubSZ : ∀ (a c : ℕ), c ≤ L → ((((a : ZMod L) - (c : ZMod L)) ∈ SZ) ↔
            (⟨(a + L - c) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) ∈ S) := fun a c hc => by
          rw [← hmemSZ (a + L - c)]
          have : ((a + L - c : ℕ) : ZMod L) = (a : ZMod L) - (c : ZMod L) := by
            rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self]; ring
          rw [this]
        refine ⟨fun ⟨h1, h2⟩ => hcv.1 ⟨(hmemSZ (q.1.val + 1)).mp (by push_cast; exact h1), (hmemSZ (q.2.val + 1)).mp (by push_cast; exact h2)⟩,
                fun ⟨h1, h2⟩ => hcv.2.1 ⟨(hsubSZ q.1.val 1 (by omega)).mp (by simpa using h1), (hsubSZ q.2.val 2 (by omega)).mp (by simpa using h2)⟩,
                fun ⟨h1, h2⟩ => hcv.2.2.1 ⟨by convert (hmemSZ q.1.val).mp h1; exact (Nat.mod_eq_of_lt q.1.isLt).symm, (hmemSZ (q.2.val + 2)).mp (by push_cast; exact h2)⟩,
                fun ⟨h1, h2⟩ => hcv.2.2.2 ⟨(hsubSZ q.1.val 2 (by omega)).mp (by simpa using h1), (hsubSZ q.2.val 1 (by omega)).mp (by simpa using h2)⟩⟩
      have hBall_disj_CZ : Disjoint Ball CZ := by
        rw [Finset.disjoint_left]; intro z hzB hzC
        have hzU := (Finset.mem_filter.mp hzB).1; have hf := hforb_CZ z hzC
        simp only [Uall, Finset.mem_union] at hzU
        rcases hzU with (((h | h) | h) | h) | h
        · have hx := (Finset.mem_filter.mp (Finset.mem_product.mp h).1).2
          have hy := (Finset.mem_filter.mp (Finset.mem_product.mp h).2).2
          exact hf.1 ⟨hx, hy⟩
        · obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp h
          have hx := (Finset.mem_filter.mp (Finset.mem_product.mp hxy).1).2
          have hy := (Finset.mem_filter.mp (Finset.mem_product.mp hxy).2).2
          exact hf.2.1 ⟨by convert hx using 1; ring, by convert hy using 1; ring⟩
        · obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp h
          have hx := (Finset.mem_filter.mp (Finset.mem_product.mp hxy).1).2
          have hy := (Finset.mem_filter.mp (Finset.mem_product.mp hxy).2).2
          exact hf.2.2.1 ⟨hx, by convert hy using 1; ring⟩
        · obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp h
          have hx := (Finset.mem_filter.mp (Finset.mem_product.mp hxy).1).2
          have hy := (Finset.mem_filter.mp (Finset.mem_product.mp hxy).2).2
          exact hf.2.2.2 ⟨by convert hx using 1; ring, by convert hy using 1; ring⟩
        · obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp h
          have hx := (Finset.mem_product.mp hxy).1
          have hy := (Finset.mem_filter.mp (Finset.mem_product.mp hxy).2).1
          exact hf.2.1 ⟨by simpa using hx, by simpa using hy⟩
      have hBall_disj_CZ1 : Disjoint Ball (CZ.image fun p => (p.1 + 1, p.2 + 1)) := by
        rw [Finset.disjoint_left]; intro z hzB hzC1
        have hzU := (Finset.mem_filter.mp hzB).1
        obtain ⟨p, hpC, rfl⟩ := Finset.mem_image.mp hzC1
        have hf := hforb_CZ p hpC
        simp only [Uall, Finset.mem_union] at hzU
        rcases hzU with (((h | h) | h) | h) | h
        · have hx := (Finset.mem_filter.mp (Finset.mem_product.mp h).1).1
          have hy := (Finset.mem_filter.mp (Finset.mem_product.mp h).2).1
          exact hf.1 ⟨hx, hy⟩
        · obtain ⟨⟨x, y⟩, hxy, heq⟩ := Finset.mem_image.mp h; rw [Prod.mk.injEq] at heq
          have hx := (Finset.mem_filter.mp (Finset.mem_product.mp hxy).1).1
          have hy := (Finset.mem_filter.mp (Finset.mem_product.mp hxy).2).1
          exact hf.2.1 ⟨by have : p.1 - 1 = x := (by linear_combination -heq.1); exact this ▸ hx,
                        by have : p.2 - 2 = y := (by linear_combination -heq.2); exact this ▸ hy⟩
        · obtain ⟨⟨x, y⟩, hxy, heq⟩ := Finset.mem_image.mp h; rw [Prod.mk.injEq] at heq
          have hx := (Finset.mem_filter.mp (Finset.mem_product.mp hxy).1).1
          have hy := (Finset.mem_filter.mp (Finset.mem_product.mp hxy).2).1
          exact hf.2.2.1 ⟨by have : p.1 = x := (by linear_combination -heq.1); exact this ▸ hx,
                          by have : p.2 + 2 = y := (by linear_combination -heq.2); exact this ▸ hy⟩
        · obtain ⟨⟨x, y⟩, hxy, heq⟩ := Finset.mem_image.mp h; rw [Prod.mk.injEq] at heq
          have hx := (Finset.mem_filter.mp (Finset.mem_product.mp hxy).1).1
          have hy := (Finset.mem_filter.mp (Finset.mem_product.mp hxy).2).1
          exact hf.2.2.2 ⟨by have : p.1 - 2 = x := (by linear_combination -heq.1); exact this ▸ hx,
                          by have : p.2 - 1 = y := (by linear_combination -heq.2); exact this ▸ hy⟩
        · obtain ⟨⟨x, y⟩, hxy, heq⟩ := Finset.mem_image.mp h; rw [Prod.mk.injEq] at heq
          have hx := (Finset.mem_product.mp hxy).1
          have hy3 := (Finset.mem_filter.mp (Finset.mem_product.mp hxy).2).2
          exact hf.2.2.1 ⟨by have : p.1 = x := (by linear_combination -heq.1); exact this ▸ hx,
                          by have : p.2 + 2 = y + 3 := (by linear_combination -heq.2); exact this ▸ hy3⟩
      -- Hence `2 * CZ.card + Ball.card <= Valid.card = (m - 3) * L`!
      have h2CZ_Ball : 2 * CZ.card + Ball.card ≤ (m - 3) * L := by
        have hsub : CZ ∪ CZ.image (fun p => (p.1 + 1, p.2 + 1)) ∪ Ball ⊆ Valid :=
          Finset.union_subset (Finset.union_subset hCZ_sub hCZ1_sub)
            (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩)
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hBall_disj_CZ.symm, hBall_disj_CZ1.symm⟩),
          Finset.card_union_of_disjoint hCZ_shift_disj, hCZ1_card, hValid_card] at h1; omega
      -- Now lower-bound `Ball.card`!
      -- Step 1: `B0, B1, B2, B3` are pairwise disjoint (by 1st coordinate `T, T+2, T+1, T+3`, `{1,2,3}`-free)!
      have hT_shift_disj : ∀ a b : ℕ, a < b → b - a ≤ 3 →
          ∀ x ∈ T, ∀ y ∈ T, x + (a : ZMod L) ≠ y + (b : ZMod L) := fun a b hab hle x hx y hy heq => by
        have : y + ((b - a : ℕ) : ZMod L) = x := by rw [Nat.cast_sub (by omega)]; linear_combination -heq
        exact hT_forb y hy (b - a) (by omega) hle (this ▸ hx)
      have h01 : Disjoint B0 B1 := by
        rw [Finset.disjoint_left]; intro z h0 h1
        obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp h1
        exact hT_shift_disj 0 2 (by omega) (by omega) (x + 2) (Finset.mem_product.mp h0).1 x (Finset.mem_product.mp hxy).1 (by simp)
      have h02 : Disjoint B0 B2 := by
        rw [Finset.disjoint_left]; intro z h0 h2
        obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp h2
        exact hT_shift_disj 0 1 (by omega) (by omega) (x + 1) (Finset.mem_product.mp h0).1 x (Finset.mem_product.mp hxy).1 (by simp)
      have h03 : Disjoint B0 B3 := by
        rw [Finset.disjoint_left]; intro z h0 h3
        obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp h3
        exact hT_shift_disj 0 3 (by omega) (by omega) (x + 3) (Finset.mem_product.mp h0).1 x (Finset.mem_product.mp hxy).1 (by simp)
      have h12 : Disjoint B1 B2 := by
        rw [Finset.disjoint_left]; intro z h1 h2
        obtain ⟨⟨x1, y1⟩, hxy1, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨⟨x2, y2⟩, hxy2, heq⟩ := Finset.mem_image.mp h2
        exact hT_shift_disj 1 2 (by omega) (by omega) x2 (Finset.mem_product.mp hxy2).1 x1 (Finset.mem_product.mp hxy1).1 (congrArg Prod.fst heq)
      have h13 : Disjoint B1 B3 := by
        rw [Finset.disjoint_left]; intro z h1 h3
        obtain ⟨⟨x1, y1⟩, hxy1, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨⟨x3, y3⟩, hxy3, heq⟩ := Finset.mem_image.mp h3
        exact hT_shift_disj 2 3 (by omega) (by omega) x1 (Finset.mem_product.mp hxy1).1 x3 (Finset.mem_product.mp hxy3).1 (congrArg Prod.fst heq).symm
      have h23 : Disjoint B2 B3 := by
        rw [Finset.disjoint_left]; intro z h2 h3
        obtain ⟨⟨x2, y2⟩, hxy2, rfl⟩ := Finset.mem_image.mp h2
        obtain ⟨⟨x3, y3⟩, hxy3, heq⟩ := Finset.mem_image.mp h3
        exact hT_shift_disj 1 3 (by omega) (by omega) x2 (Finset.mem_product.mp hxy2).1 x3 (Finset.mem_product.mp hxy3).1 (congrArg Prod.fst heq).symm
      have hcardB0 : B0.card = T.card * T.card := Finset.card_product T T
      have hcardB1 : B1.card = T.card * T.card := by
        rw [Finset.card_image_of_injective _ (fun a b h => by rw [Prod.mk.injEq] at h; exact Prod.ext (add_right_cancel h.1) (add_right_cancel h.2)), Finset.card_product]
      have hcardB2 : B2.card = T.card * T.card := by
        rw [Finset.card_image_of_injective _ (fun a b h => by rw [Prod.mk.injEq] at h; exact Prod.ext (add_right_cancel h.1) (sub_left_injective h.2)), Finset.card_product]
      have hcardB3 : B3.card = T.card * T.card := by
        rw [Finset.card_image_of_injective _ (fun a b h => by rw [Prod.mk.injEq] at h; exact Prod.ext (add_right_cancel h.1) (add_right_cancel h.2)), Finset.card_product]
      have hcardB4 : B4.card = S.card * U.card := by
        rw [Finset.card_image_of_injective _ (fun a b h => by rw [Prod.mk.injEq] at h; exact Prod.ext (add_right_cancel h.1) (add_right_cancel h.2)), Finset.card_product, hSZ_card]
      have hcard0123 : (B0 ∪ B1 ∪ B2 ∪ B3).card = 4 * T.card * T.card := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨h03, h13⟩, h23⟩),
          Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h02, h12⟩),
          Finset.card_union_of_disjoint h01, hcardB0, hcardB1, hcardB2, hcardB3]; ring
      -- Step 2: `|(B0 ∪ B1 ∪ B2 ∪ B3) ∩ B4| <= 2 * T.card * min T.card U.card`!
      have h40 : Disjoint B4 B0 := by
        rw [Finset.disjoint_left]; intro z hz4 hz0
        obtain ⟨⟨s, u⟩, hsu, rfl⟩ := Finset.mem_image.mp hz4
        have hs := (Finset.mem_product.mp hsu).1
        have ht1 := (Finset.mem_filter.mp (Finset.mem_product.mp hz0).1).2
        have : s + 2 = (s + 1) + 1 := by ring
        exact hSZ_forb s hs (this ▸ ht1)
      have h43 : Disjoint B4 B3 := by
        rw [Finset.disjoint_left]; intro z hz4 hz3
        obtain ⟨⟨s, u⟩, hsu, rfl⟩ := Finset.mem_image.mp hz4
        obtain ⟨⟨t1, t2⟩, ht, heq⟩ := Finset.mem_image.mp hz3
        have hs := (Finset.mem_product.mp hsu).1
        have htS := (Finset.mem_filter.mp (Finset.mem_product.mp ht).1).1
        have : t1 + 2 = s := by have := congrArg Prod.fst heq; linear_combination this
        exact hSZ_forb t1 htS (this ▸ hs)
      have hov_le : ((B0 ∪ B1 ∪ B2 ∪ B3) ∩ B4).card ≤ 2 * T.card * min T.card U.card := by
        have hsub : (B0 ∪ B1 ∪ B2 ∪ B3) ∩ B4 ⊆ (B1 ∩ B4) ∪ (B2 ∩ B4) := by
          intro z hz; rw [Finset.mem_inter] at hz
          simp only [Finset.mem_union] at hz ⊢
          rcases hz.1 with ((h0 | h1) | h2) | h3
          · exact absurd h0 (Finset.disjoint_left.mp h40 hz.2)
          · left; exact Finset.mem_inter.mpr ⟨h1, hz.2⟩
          · right; exact Finset.mem_inter.mpr ⟨h2, hz.2⟩
          · exact absurd h3 (Finset.disjoint_left.mp h43 hz.2)
        have h14 : (B1 ∩ B4).card ≤ T.card * min T.card U.card := by
          have hsub1 : B1 ∩ B4 ⊆ (T.image (· + 2)) ×ˢ ((T.image (· + 3)) ∩ (U.image (· + 2))) := by
            intro z hz; obtain ⟨h1, h4⟩ := Finset.mem_inter.mp hz
            obtain ⟨⟨x1, y1⟩, hxy1, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨⟨x4, y4⟩, hxy4, heq⟩ := Finset.mem_image.mp h4
            refine Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨x1, (Finset.mem_product.mp hxy1).1, rfl⟩,
              Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨y1, (Finset.mem_product.mp hxy1).2, rfl⟩,
                Finset.mem_image.mpr ⟨y4, (Finset.mem_product.mp hxy4).2, congrArg Prod.snd heq⟩⟩⟩
          have hc := Finset.card_le_card hsub1
          rw [Finset.card_product, Finset.card_image_of_injective T (add_left_injective _)] at hc
          have hmin : ((T.image (· + 3)) ∩ (U.image (· + 2))).card ≤ min T.card U.card :=
            le_min (le_trans (Finset.card_le_card Finset.inter_subset_left) (by rw [Finset.card_image_of_injective T (add_left_injective _)]))
              (le_trans (Finset.card_le_card Finset.inter_subset_right) (by rw [Finset.card_image_of_injective U (add_left_injective _)]))
          exact le_trans hc (Nat.mul_le_mul_left _ hmin)
        have h24 : (B2 ∩ B4).card ≤ T.card * min T.card U.card := by
          have hsub2 : B2 ∩ B4 ⊆ (T.image (· + 1)) ×ˢ ((T.image (· - 1)) ∩ (U.image (· + 2))) := by
            intro z hz; obtain ⟨h2, h4⟩ := Finset.mem_inter.mp hz
            obtain ⟨⟨x2, y2⟩, hxy2, rfl⟩ := Finset.mem_image.mp h2
            obtain ⟨⟨x4, y4⟩, hxy4, heq⟩ := Finset.mem_image.mp h4
            refine Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨x2, (Finset.mem_product.mp hxy2).1, rfl⟩,
              Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨y2, (Finset.mem_product.mp hxy2).2, rfl⟩,
                Finset.mem_image.mpr ⟨y4, (Finset.mem_product.mp hxy4).2, congrArg Prod.snd heq⟩⟩⟩
          have hc := Finset.card_le_card hsub2
          rw [Finset.card_product, Finset.card_image_of_injective T (add_left_injective _)] at hc
          have hmin : ((T.image (· - 1)) ∩ (U.image (· + 2))).card ≤ min T.card U.card :=
            le_min (le_trans (Finset.card_le_card Finset.inter_subset_left) (by rw [Finset.card_image_of_injective T sub_left_injective]))
              (le_trans (Finset.card_le_card Finset.inter_subset_right) (by rw [Finset.card_image_of_injective U (add_left_injective _)]))
          exact le_trans hc (Nat.mul_le_mul_left _ hmin)
        have hu := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _); linarith
      -- Step 3: invalid diagonals (`¬ validD z`, i.e., `(z.1 - z.2).val ∈ {0, 1, 2, L - 1}`) in `Uall` <= `4 * T.card + 2 * U.card`!
      have hinv_B0 : (B0.filter fun z => ¬ validD z).card ≤ T.card := by
        have hEq : B0 = (T ×ˢ T).image fun p => (p.1 + 0, p.2 + 0) := by ext ⟨x, y⟩; simp [B0]
        rw [hEq]; exact inv_T_d1_le (by omega) T hT_forb 0 0 (Or.inl (by ring))
      have hinv_B1 : (B1.filter fun z => ¬ validD z).card ≤ T.card :=
        inv_T_d1_le (by omega) T hT_forb 2 3 (Or.inr (Or.inr (Or.inl (by ring))))
      have hinv_B2 : (B2.filter fun z => ¬ validD z).card ≤ T.card := by
        have hEq : B2 = (T ×ˢ T).image fun p => (p.1 + 1, p.2 + (-1)) := by ext ⟨x, y⟩; simp [B2, sub_eq_add_neg]
        rw [hEq]; exact inv_T_d1_le (by omega) T hT_forb 1 (-1) (Or.inr (Or.inr (Or.inr (by ring))))
      have hinv_B3 : (B3.filter fun z => ¬ validD z).card ≤ T.card :=
        inv_T_d1_le (by omega) T hT_forb 3 2 (Or.inr (Or.inl (by ring)))
      have hinv_B4 : (B4.filter fun z => ¬ validD z).card ≤ 2 * U.card := by
        have hsub : (B4.filter fun z => ¬ validD z) ⊆
            (U.image fun y => (y + 1, y + 2)) ∪ (U.image fun y => (y + 4, y + 2)) := by
          intro z hz; rw [Finset.mem_filter] at hz
          obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hz.1
          have hx := (Finset.mem_product.mp hxy).1
          have hyS := (Finset.mem_filter.mp (Finset.mem_product.mp hxy).2).1
          have hy3 := (Finset.mem_filter.mp (Finset.mem_product.mp hxy).2).2
          have hnot := hz.2; dsimp only [validD] at hnot
          have hvlt := ((x + 1) - (y + 2)).val_lt
          have hcases : ((x + 1) - (y + 2)).val = 0 ∨ ((x + 1) - (y + 2)).val = 1 ∨
              ((x + 1) - (y + 2)).val = 2 ∨ ((x + 1) - (y + 2)).val = L - 1 := by omega
          have hL0 : ((L : ℕ) : ZMod L) = 0 := ZMod.natCast_self L
          have hm1 : ((L - 1 : ℕ) : ZMod L) = -1 := by
            have h1 : (L - 1 : ℕ) + 1 = L := by omega
            have h2 : ((L - 1 : ℕ) : ZMod L) + 1 = 0 := by rw [← Nat.cast_one (R := ZMod L), ← Nat.cast_add, h1]; exact hL0
            linear_combination h2
          have hdiff : x - y = 1 ∨ x - y = 2 ∨ x - y = 3 ∨ x - y = 0 := by
            rcases hcases with h | h | h | h
            · left; have h' : (x + 1) - (y + 2) = 0 := by rw [← ZMod.natCast_zmod_val ((x + 1) - (y + 2)), h]; simp
              linear_combination h'
            · right; left; have h' : (x + 1) - (y + 2) = 1 := by rw [← ZMod.natCast_zmod_val ((x + 1) - (y + 2)), h]; simp
              linear_combination h'
            · right; right; left; have h' : (x + 1) - (y + 2) = 2 := by rw [← ZMod.natCast_zmod_val ((x + 1) - (y + 2)), h]; simp
              linear_combination h'
            · right; right; right; have h' : (x + 1) - (y + 2) = -1 := by rw [← ZMod.natCast_zmod_val ((x + 1) - (y + 2)), h, hm1]
              linear_combination h'
          rcases hdiff with h1 | h2 | h3 | h0
          · -- `x = y + 1`, so `x + 2 = y + 3 ∈ SZ`, impossible!
            exact absurd (by have : x + 2 = y + 3 := (by linear_combination h1); exact this ▸ hy3) (hSZ_forb x hx)
          · -- `x = y + 2`, impossible!
            exact absurd (by have : y + 2 = x := (by linear_combination -h2); exact this ▸ hx) (hSZ_forb y hyS)
          · -- `x = y + 3` -> right!
            exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, (Finset.mem_product.mp hxy).2,
              Prod.ext (by linear_combination -h3) rfl⟩)
          · -- `x = y` -> left!
            exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y, (Finset.mem_product.mp hxy).2,
              Prod.ext (by linear_combination -h0) rfl⟩)
        calc (B4.filter fun z => ¬ validD z).card
            ≤ ((U.image fun y => (y + 1, y + 2)) ∪ (U.image fun y => (y + 4, y + 2))).card := Finset.card_le_card hsub
          _ ≤ (U.image fun y => (y + 1, y + 2)).card + (U.image fun y => (y + 4, y + 2)).card := Finset.card_union_le _ _
          _ ≤ U.card + U.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
          _ = 2 * U.card := by omega
      have hinv_all : (Uall.filter fun z => ¬ validD z).card ≤ 4 * T.card + 2 * U.card := by
        have hsub : Uall.filter (fun z => ¬ validD z) ⊆
            (B0.filter fun z => ¬ validD z) ∪ (B1.filter fun z => ¬ validD z) ∪
            (B2.filter fun z => ¬ validD z) ∪ (B3.filter fun z => ¬ validD z) ∪
            (B4.filter fun z => ¬ validD z) := by
          intro z hz; simp only [Uall, Finset.mem_filter, Finset.mem_union] at hz ⊢
          rcases hz.1 with (((h | h) | h) | h) | h
          · left; left; left; left; exact ⟨h, hz.2⟩
          · left; left; left; right; exact ⟨h, hz.2⟩
          · left; left; right; exact ⟨h, hz.2⟩
          · left; right; exact ⟨h, hz.2⟩
          · right; exact ⟨h, hz.2⟩
        calc (Uall.filter fun z => ¬ validD z).card
            ≤ _ := Finset.card_le_card hsub
          _ ≤ _ + _ := Finset.card_union_le _ _
          _ ≤ (_ + _) + _ := Nat.add_le_add_right (Finset.card_union_le _ _) _
          _ ≤ ((_ + _) + _) + _ := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
          _ ≤ (((_ + _) + _) + _) + _ := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _) _
          _ ≤ (((T.card + T.card) + T.card) + T.card) + 2 * U.card := by gcongr
          _ = 4 * T.card + 2 * U.card := by ring
      have hUall_card : Uall.card + ((B0 ∪ B1 ∪ B2 ∪ B3) ∩ B4).card = (B0 ∪ B1 ∪ B2 ∪ B3).card + B4.card :=
        Finset.card_union_add_card_inter (B0 ∪ B1 ∪ B2 ∪ B3) B4
      have hBall_split : Ball.card + (Uall.filter fun z => ¬ validD z).card = Uall.card :=
        card_filter_split Uall validD
      have hBall_lb : (4 * T.card * T.card + S.card * U.card) -
          (2 * T.card * min T.card U.card + 4 * T.card + 2 * U.card) ≤ Ball.card := by
        refine Nat.sub_le_of_le_add ?_
        calc 4 * T.card * T.card + S.card * U.card
            = (B0 ∪ B1 ∪ B2 ∪ B3).card + B4.card := by rw [hcard0123, hcardB4]
          _ = Uall.card + ((B0 ∪ B1 ∪ B2 ∪ B3) ∩ B4).card := hUall_card.symm
          _ = (Ball.card + (Uall.filter fun z => ¬ validD z).card) + ((B0 ∪ B1 ∪ B2 ∪ B3) ∩ B4).card := by rw [hBall_split]
          _ ≤ (Ball.card + (4 * T.card + 2 * U.card)) + (2 * T.card * min T.card U.card) := by gcongr
          _ = Ball.card + (2 * T.card * min T.card U.card + 4 * T.card + 2 * U.card) := by ring
      -- Finally show the `minFcapD1` list contains the value at `(n1 = T.card, n3 = U.card)`!
      have ⟨hg1, hg2, hg3, hg4⟩ := hgap
      change 4 * S.card ≤ L + 3 * T.card + U.card at hg1
      change T.card ≤ S.card / 2 at hg2
      change T.card ≤ L / 4 at hg3
      change T.card + U.card ≤ S.card at hg4
      let valTU := (4 * T.card * T.card + S.card * U.card) -
          (2 * T.card * min T.card U.card + 4 * T.card + 2 * U.card)
      let hi1 := min (S.card / 2) (L / 4)
      let vals : List ℕ :=
        (List.range (hi1 + 1)).flatMap fun n1 =>
          let n3_min := 4 * S.card - L - 3 * n1
          let n3_max := S.card - n1
          if n3_max < n3_min then []
          else
            (List.range (n3_max - n3_min + 1)).map fun k =>
              let n3 := n3_min + k
              (4 * n1 * n1 + S.card * n3) - (2 * n1 * min n1 n3 + 4 * n1 + 2 * n3)
      have hmem_vals : valTU ∈ vals := by
        rw [List.mem_flatMap]
        refine ⟨T.card, List.mem_range.mpr (by dsimp only [hi1]; omega), ?_⟩
        dsimp only
        have hle_mm : ¬ (S.card - T.card < 4 * S.card - L - 3 * T.card) := by omega
        rw [if_neg hle_mm, List.mem_map]
        refine ⟨U.card - (4 * S.card - L - 3 * T.card), List.mem_range.mpr (by omega), ?_⟩
        have heq : 4 * S.card - L - 3 * T.card + (U.card - (4 * S.card - L - 3 * T.card)) = U.card := by omega
        show (4 * T.card * T.card + S.card * (4 * S.card - L - 3 * T.card + (U.card - (4 * S.card - L - 3 * T.card)))) -
            (2 * T.card * min T.card (4 * S.card - L - 3 * T.card + (U.card - (4 * S.card - L - 3 * T.card))) +
             4 * T.card + 2 * (4 * S.card - L - 3 * T.card + (U.card - (4 * S.card - L - 3 * T.card)))) = valTU
        rw [heq]
      have hmin_le : listMinOr0 vals ≤ valTU := foldl_min_match_le hmem_vals
      have hgoal : 2 * CZ.card + listMinOr0 vals ≤ (m - 3) * L :=
        le_trans (Nat.add_le_add_left (le_trans hmin_le hBall_lb) (2 * CZ.card)) h2CZ_Ball
      exact hgoal

/-- Part 3b of `CrossAndChordEngines`: analytic `minFcapD2` 6-block proof for `d = 2`. -/
private theorem engine_chordkill_d2 :
    ∀ (m : ℕ) (_hm : 5 ≤ m),
      let L := m + 2
      ∀ G : SimpleGraph (Fin (L + 1) ⊕ Fin L),
        (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
        (∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr i)) →
        (∀ i : Fin L, G.Adj (Sum.inr i) (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
        ¬ (cycleGraph (2 * m) ⊑ G) → ¬ (cycleGraph (2 * (m + 1)) ⊑ G) →
        let S : Finset (Fin L) := Finset.univ.filter fun j : Fin L => G.Adj (Sum.inl ⟨L, by omega⟩) (Sum.inr j)
        let eC := (Finset.univ.filter fun p : Fin L × Fin L => G.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr p.2)).card
        eC ≤ 2 * L + ((m - 4) * L - minFcapD2 L S.card) / 2 := by
  intro m hm L G _ ha hb hno0 hno1 S eC
  haveI : NeZero L := ⟨by omega⟩
  have hno_all : ∀ k : ℕ, m ≤ k → k < L → ¬ (cycleGraph (2 * k) ⊑ G) := fun k hk1 hk2 => by
    rcases (show k = m ∨ k = m + 1 by omega) with rfl | rfl <;> assumption
  let emb : Fin L ⊕ Fin L → Fin (L + 1) ⊕ Fin L := fun
    | Sum.inl i => Sum.inl ⟨i.val, by omega⟩
    | Sum.inr j => Sum.inr j
  have hemb_inj : Function.Injective emb := fun u v huv => by
    cases u <;> cases v <;> simp [emb] at huv
    · exact congrArg Sum.inl (Fin.ext huv)
    · exact congrArg Sum.inr huv
  let G0 : SimpleGraph (Fin L ⊕ Fin L) := G.comap emb
  have hno0_all : ∀ k : ℕ, m ≤ k → k < L → ¬ (cycleGraph (2 * k) ⊑ G0) := fun k hk1 hk2 ⟨c⟩ =>
    hno_all k hk1 hk2 ⟨⟨⟨emb ∘ c.toHom, fun h => c.toHom.map_rel h⟩, hemb_inj.comp c.injective⟩⟩
  let Eall := Finset.univ.filter fun p : Fin L × Fin L => G.Adj (Sum.inl ⟨p.1.val, by omega⟩) (Sum.inr p.2)
  let validD : ZMod L × ZMod L → Prop := fun p => 4 ≤ (p.1 - p.2).val ∧ (p.1 - p.2).val ≤ L - 3
  let CZ : Finset (ZMod L × ZMod L) := (Eall.filter fun p =>
    4 ≤ (p.1.val + L - p.2.val) % L ∧ (p.1.val + L - p.2.val) % L ≤ L - 3).image
    (fun p => ((p.1.val : ZMod L), (p.2.val : ZMod L)))
  -- Step 1: `eC <= 2 * L + CZ.card` (since `t ∈ {2, 3, L - 2, L - 1}` create `C_{2m}` or `C_{2(m+1)}`)!
  have heC_le : eC ≤ 2 * L + CZ.card := by
    let diag (t : ℕ) : Finset (Fin L × Fin L) := Eall.filter fun p => (p.1.val + L - p.2.val) % L = t
    have hEq : Eall.card = ∑ t ∈ Finset.range L, (diag t).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext p; simp only [Finset.mem_biUnion, Finset.mem_range, diag, Finset.mem_filter]
        exact ⟨fun hp => ⟨(p.1.val + L - p.2.val) % L, Nat.mod_lt _ (by omega), hp, rfl⟩, fun ⟨_, _, hp, _⟩ => hp⟩
      · intro t1 _ t2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hCZ_eq : CZ.card = ∑ t ∈ Finset.Icc 4 (L - 3), (diag t).card := by
      have hbi : Eall.filter (fun p => 4 ≤ (p.1.val + L - p.2.val) % L ∧ (p.1.val + L - p.2.val) % L ≤ L - 3) =
          (Finset.Icc 4 (L - 3)).biUnion diag := by
        ext p; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc, diag]
        exact ⟨fun ⟨hp, h1, h2⟩ => ⟨(p.1.val + L - p.2.val) % L, ⟨h1, h2⟩, hp, rfl⟩,
          fun ⟨t, ⟨h1, h2⟩, hp, hteq⟩ => ⟨hp, by omega, by omega⟩⟩
      have hc : CZ.card = (Eall.filter fun p => 4 ≤ (p.1.val + L - p.2.val) % L ∧ (p.1.val + L - p.2.val) % L ≤ L - 3).card :=
        Finset.card_image_of_injOn fun a _ b _ h => by
          rw [Prod.mk.injEq] at h
          have h1 := congrArg ZMod.val h.1; have h2 := congrArg ZMod.val h.2
          rw [ZMod.val_natCast_of_lt a.1.isLt, ZMod.val_natCast_of_lt b.1.isLt] at h1
          rw [ZMod.val_natCast_of_lt a.2.isLt, ZMod.val_natCast_of_lt b.2.isLt] at h2
          exact Prod.ext (Fin.ext h1) (Fin.ext h2)
      rw [hc, hbi, Finset.card_biUnion]
      intro t1 _ t2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hzero : ∀ t ∈ Finset.range L, 2 ≤ t → (t ≤ 3 ∨ L - 2 ≤ t) → (diag t).card = 0 := by
      intro t ht ht2 hor; rw [Finset.mem_range] at ht
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro p hp
      have hadj := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hteq := (Finset.mem_filter.mp hp).2
      have hsc := single_chord_cycles (by omega) G0 (fun i => ha i) (fun i => hb i) p.1 p.2 hadj
      rcases hor with h3 | hL2
      · have hc := hsc.2 (by omega) (by omega); rw [hteq] at hc; exact hno0_all (L - t + 1) (by omega) (by omega) hc
      · have hc := hsc.1 (by omega) (by omega); rw [hteq] at hc; exact hno0_all t (by omega) ht hc
    have hleL : ∀ t, (diag t).card ≤ L := fun t => by
      have : (diag t).card ≤ (Finset.univ : Finset (Fin L)).card := by
        refine Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
        intro p1 hp1 p2 hp2 heq; rw [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
        have hmod := hp1.2.trans hp2.2.symm; rw [heq] at hmod
        have h1 := p1.2.isLt; have h2 := p2.2.isLt; have hp := p2.1.isLt
        have ha1 : (p2.1.val + L - p1.2.val) % L = if p1.2.val ≤ p2.1.val then p2.1.val - p1.2.val else p2.1.val + L - p1.2.val := by
          by_cases hc : p1.2.val ≤ p2.1.val
          · rw [if_pos hc]; have : p2.1.val + L - p1.2.val = L + (p2.1.val - p1.2.val) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          · rw [if_neg hc, Nat.mod_eq_of_lt (by omega)]
        have ha2 : (p2.1.val + L - p2.2.val) % L = if p2.2.val ≤ p2.1.val then p2.1.val - p2.2.val else p2.1.val + L - p2.2.val := by
          by_cases hc : p2.2.val ≤ p2.1.val
          · rw [if_pos hc]; have : p2.1.val + L - p2.2.val = L + (p2.1.val - p2.2.val) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          · rw [if_neg hc, Nat.mod_eq_of_lt (by omega)]
        rw [ha1, ha2] at hmod; exact Prod.ext heq (Fin.ext (by split_ifs at hmod <;> omega))
      simpa using this
    change Eall.card ≤ _; rw [hEq, hCZ_eq]
    have hbound : ∑ t ∈ Finset.range L, (diag t).card ≤
        ∑ t ∈ Finset.range L, if t < 2 then L else if 4 ≤ t ∧ t ≤ L - 3 then (diag t).card else 0 := by
      refine Finset.sum_le_sum fun t ht => ?_; rw [Finset.mem_range] at ht
      split_ifs with h2 hmid
      · exact hleL t
      · exact le_rfl
      · rw [hzero t (Finset.mem_range.mpr ht) (by omega) (by omega)]
    refine le_trans hbound ?_
    have hsplit : ∑ t ∈ Finset.range L, (if t < 2 then L else if 4 ≤ t ∧ t ≤ L - 3 then (diag t).card else 0) =
        (∑ t ∈ Finset.range L, if t < 2 then L else 0) +
        (∑ t ∈ Finset.range L, if 4 ≤ t ∧ t ≤ L - 3 then (diag t).card else 0) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun t _ => ?_; split_ifs <;> omega
    rw [hsplit]
    have h1 : ∑ t ∈ Finset.range L, (if t < 2 then L else 0) = 2 * L := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      have : (Finset.range L).filter (fun t => t < 2) = Finset.range 2 := by
        ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [this, Finset.card_range]
    have h2 : ∑ t ∈ Finset.range L, (if 4 ≤ t ∧ t ≤ L - 3 then (diag t).card else 0) = ∑ t ∈ Finset.Icc 4 (L - 3), (diag t).card := by
      rw [← Finset.sum_filter]
      congr 1; ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    omega
  suffices h2CZ : 2 * CZ.card + minFcapD2 L S.card ≤ (m - 4) * L by
    omega
  let Valid : Finset (ZMod L × ZMod L) := Finset.univ.filter validD
  have hValid_card : Valid.card = (m - 4) * L := by
    have hbij : Valid.card = (Finset.univ ×ˢ Finset.Icc 4 (L - 3) : Finset (ZMod L × ℕ)).card := by
      refine Finset.card_bij (fun p _ => (p.1, (p.1 - p.2).val)) ?_ ?_ ?_
      · intro p hp; exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr (Finset.mem_filter.mp hp).2⟩
      · intro p1 _ p2 _ heq; rw [Prod.mk.injEq] at heq
        have hdiff : p1.1 - p1.2 = p2.1 - p2.2 := ZMod.val_injective L heq.2
        exact Prod.ext heq.1 (by linear_combination heq.1 - hdiff)
      · intro q hq; rw [Finset.mem_product, Finset.mem_Icc] at hq
        refine ⟨(q.1, q.1 - (q.2 : ZMod L)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · dsimp only [validD]; have : q.1 - (q.1 - (q.2 : ZMod L)) = (q.2 : ZMod L) := by ring
          rw [this, ZMod.val_natCast_of_lt (by omega)]; exact hq.2
        · ext; · rfl
          · dsimp; have : q.1 - (q.1 - (q.2 : ZMod L)) = (q.2 : ZMod L) := by ring
            rw [this, ZMod.val_natCast_of_lt (by omega)]
    rw [hbij, Finset.card_product, Finset.card_univ, ZMod.card, Nat.card_Icc, Nat.mul_comm]
    exact congrArg (· * L) (by omega)
  have hCZ_sub : CZ ⊆ Valid := by
    intro p hp; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    have hqf := (Finset.mem_filter.mp hq).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩; dsimp only [validD]
    have hval : ((q.1.val : ZMod L) - (q.2.val : ZMod L)).val = (q.1.val + L - q.2.val) % L := by
      have h1 := q.1.isLt; have h2 := q.2.isLt
      by_cases hqp : q.2.val ≤ q.1.val
      · rw [← Nat.cast_sub hqp, ZMod.val_natCast_of_lt (by omega)]
        have : q.1.val + L - q.2.val = L + (q.1.val - q.2.val) := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      · have : ((q.1.val : ZMod L) - (q.2.val : ZMod L)) = ((q.1.val + L - q.2.val : ℕ) : ZMod L) := by
          rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self]; ring
        rw [this, ZMod.val_natCast_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hval]; exact hqf
  have hCZ1_sub : CZ.image (fun p => (p.1 + 1, p.2 + 1)) ⊆ Valid := by
    intro z hz; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩; dsimp only [validD]
    have : (p.1 + 1) - (p.2 + 1) = p.1 - p.2 := by ring
    rw [this]; exact (Finset.mem_filter.mp (hCZ_sub hp)).2
  have hCZ_shift_disj : Disjoint CZ (CZ.image fun p => (p.1 + 1, p.2 + 1)) := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz2
    obtain ⟨q1, hq1, hq1eq⟩ := Finset.mem_image.mp hp
    obtain ⟨q2, hq2, hq2eq⟩ := Finset.mem_image.mp hz1
    have hq1f := Finset.mem_filter.mp hq1; have hq2f := Finset.mem_filter.mp hq2
    have ha1 := (Finset.mem_filter.mp hq1f.1).2; have ha2 := (Finset.mem_filter.mp hq2f.1).2
    set t := (q1.1.val + L - q1.2.val) % L
    have hq1_2 : q1.2 = ⟨(q1.1.val + L - t) % L, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext; dsimp; have h1 := q1.1.isLt; have h2 := q1.2.isLt
      have htdef : t = if q1.2.val ≤ q1.1.val then q1.1.val - q1.2.val else q1.1.val + L - q1.2.val := by
        dsimp only [t]; by_cases hc : q1.2.val ≤ q1.1.val
        · rw [if_pos hc]; have : q1.1.val + L - q1.2.val = L + (q1.1.val - q1.2.val) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        · rw [if_neg hc, Nat.mod_eq_of_lt (by omega)]
      rw [htdef]; split_ifs with hc
      · have : q1.1.val + L - (q1.1.val - q1.2.val) = L + q1.2.val := by omega
        rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt h2]
      · have : q1.1.val + L - (q1.1.val + L - q1.2.val) = q1.2.val := by omega
        rw [this, Nat.mod_eq_of_lt h2]
    have hq2_1 : q2.1 = ⟨(q1.1.val + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext; dsimp
      have h1 : (q2.1.val : ZMod L) = (q1.1.val : ZMod L) + 1 := congrArg Prod.fst (hq2eq.trans (by rw [← hq1eq]))
      have hv := congrArg ZMod.val h1
      rwa [ZMod.val_natCast_of_lt q2.1.isLt, ZMod.val_add, ZMod.val_natCast_of_lt q1.1.isLt,
        zmod_val_one (by omega)] at hv
    have hq2_2 : q2.2 = ⟨(q1.1.val + 1 + L - t) % L, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext; dsimp
      have h2 : (q2.2.val : ZMod L) = (q1.2.val : ZMod L) + 1 := congrArg Prod.snd (hq2eq.trans (by rw [← hq1eq]))
      have hv := congrArg ZMod.val h2
      rw [ZMod.val_natCast_of_lt q2.2.isLt, ZMod.val_add, ZMod.val_natCast_of_lt q1.2.isLt,
        zmod_val_one (by omega)] at hv
      rw [hv, hq1_2]; dsimp; simp only [Nat.mod_add_mod, Nat.add_mod_mod]; congr 1; omega
    have hc1 : G0.Adj (Sum.inl q1.1) (Sum.inr ⟨(q1.1.val + L - t) % L, Nat.mod_lt _ (by omega)⟩) := by rw [← hq1_2]; exact ha1
    have hc2 : G0.Adj (Sum.inl ⟨(q1.1.val + 1) % L, Nat.mod_lt _ (by omega)⟩)
        (Sum.inr ⟨(q1.1.val + 1 + L - t) % L, Nat.mod_lt _ (by omega)⟩) := by rw [← hq2_1, ← hq2_2]; exact ha2
    have hcyc := two_chord_same_diag_cycle hm (by omega : 1 ≤ 2) G0 (fun i => ha i) (fun i => hb i) t 1
      hq1f.2.1 (by omega) le_rfl (by omega) q1.1 hc1 hc2
    exact hno0_all (m + 2 - 2 * 1 + 1) (by omega) (by omega) hcyc
  have hCZ1_card : (CZ.image fun p => (p.1 + 1, p.2 + 1)).card = CZ.card :=
    Finset.card_image_of_injective CZ (fun a b h => by rw [Prod.mk.injEq] at h; exact Prod.ext (add_right_cancel h.1) (add_right_cancel h.2))
  unfold minFcapD2
  by_cases h4W : 4 * S.card ≤ L
  · rw [if_pos h4W, add_zero]
    have hu := Finset.card_le_card (Finset.union_subset hCZ_sub hCZ1_sub)
    rw [Finset.card_union_of_disjoint hCZ_shift_disj, hCZ1_card, hValid_card] at hu; omega
  · rw [if_neg h4W]
    let SZ : Finset (ZMod L) := S.image (fun j => (j.val : ZMod L))
    have hSZ_card : SZ.card = S.card := Finset.card_image_of_injOn fun a _ b _ h => by
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt a.isLt, ZMod.val_natCast_of_lt b.isLt] at hv; exact Fin.ext hv
    have hSZ_forb : ∀ x ∈ SZ, ∀ r : ℕ, 2 ≤ r → r ≤ 3 → x + (r : ZMod L) ∉ SZ := by
      intro x hx r hr1 hr2 hxr
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨k, hk, hkeq⟩ := Finset.mem_image.mp hxr
      have hke : k = ⟨(j.val + r) % L, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp; have hv := congrArg ZMod.val hkeq
        rwa [ZMod.val_natCast_of_lt k.isLt, ZMod.val_add, ZMod.val_natCast_of_lt j.isLt,
          ZMod.val_natCast_of_lt (by omega : r < L)] at hv
      have hjA := (Finset.mem_filter.mp hj).2; have hkA := (Finset.mem_filter.mp hk).2
      rw [hke] at hkA
      exact attach_forb_d hm (by omega : 1 ≤ 2) G ha hb hno_all j hjA r hr1 hr2 hkA
    have hSZ_f2 : ∀ x ∈ SZ, x + 2 ∉ SZ := fun x hx => by simpa using hSZ_forb x hx 2 le_rfl (by omega)
    have hSZ_f3 : ∀ x ∈ SZ, x + 3 ∉ SZ := fun x hx => by simpa using hSZ_forb x hx 3 (by omega) le_rfl
    let T := SZ.filter fun x => x + 1 ∈ SZ
    have hT_forb := T_forb_d2 SZ hSZ_f2 hSZ_f3; dsimp only at hT_forb
    -- Since `SZ` is `{2, 3}`-free, `U = SZ.filter (· + 3 ∈ SZ) = ∅`, so `d1_gap_n1_n3` immediately gives `4 * S.card <= L + 3 * T.card`!
    have hgap := d1_gap_n1_n3 (by omega) SZ hSZ_f2; dsimp only at hgap; rw [hSZ_card] at hgap
    have hU0 : (SZ.filter fun x => x + 3 ∈ SZ).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro x hx
      have hf := Finset.mem_filter.mp hx; exact hSZ_f3 x hf.1 hf.2
    rw [hU0, add_zero] at hgap
    have ⟨hg1, _, _, _⟩ := hgap
    change 4 * S.card ≤ L + 3 * T.card at hg1
    have hc1_le : (4 * S.card - L + 2) / 3 ≤ T.card := by omega
    -- 6 blocks `(T + a) × (T + b)` corresponding to the 6 `d = 2` `1-chord+v` patterns:
    --   `(-3, -1)` => `B0 = (T + 4) × (T + 2)`   [from `(S+3)×(S+1)` ∩ `(S+4)×(S+2)`]
    --   `(-2, -2)` => `B1 = (T + 3) × (T + 3)`   [from `(S+2)×(S+2)` ∩ `(S+3)×(S+3)`]
    --   `(-1, -3)` => `B2 = (T + 2) × (T + 4)`   [from `(S+1)×(S+3)` ∩ `(S+2)×(S+4)`]
    --   `(0, 3)`   => `B3 = (T + 1) × (T - 2)`   [from `S×(S-3)`     ∩ `(S+1)×(S-2)`]
    --   `(1, 2)`   => `B4 = T       × (T - 1)`   [from `(S-1)×(S-2)` ∩ `S×(S-1)`]
    --   `(2, 1)`   => `B5 = (T - 1) × T`         [from `(S-2)×(S-1)` ∩ `(S-1)×S`]
    let mkB (a b : ZMod L) : Finset (ZMod L × ZMod L) := (T ×ˢ T).image fun p => (p.1 + a, p.2 + b)
    let B0 := mkB 4 2; let B1 := mkB 3 3; let B2 := mkB 2 4
    let B3 := mkB 1 (-2); let B4 := mkB 0 (-1); let B5 := mkB (-1) 0
    let Uall := B0 ∪ B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5
    let Ball := Uall.filter validD
    have hforb_CZ : ∀ p : ZMod L × ZMod L, p ∈ CZ →
        ¬ (p.1 - 3 ∈ SZ ∧ p.2 - 1 ∈ SZ) ∧
        ¬ (p.1 - 2 ∈ SZ ∧ p.2 - 2 ∈ SZ) ∧
        ¬ (p.1 - 1 ∈ SZ ∧ p.2 - 3 ∈ SZ) ∧
        ¬ (p.1 ∈ SZ ∧ p.2 + 3 ∈ SZ) ∧
        ¬ (p.1 + 1 ∈ SZ ∧ p.2 + 2 ∈ SZ) ∧
        ¬ (p.1 + 2 ∈ SZ ∧ p.2 + 1 ∈ SZ) := by
      intro p hp; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      have hqf := Finset.mem_filter.mp hq; have hadj := (Finset.mem_filter.mp hqf.1).2
      have hmemSZ : ∀ (k : ℕ), ((k : ZMod L) ∈ SZ) ↔ G.Adj (Sum.inl ⟨L, by omega⟩) (Sum.inr ⟨k % L, Nat.mod_lt _ (by omega)⟩) := fun k => by
        constructor
        · intro hk; obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hk
          have hje : j = ⟨k % L, Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext; dsimp; have hv := congrArg ZMod.val hjeq
            rwa [ZMod.val_natCast_of_lt j.isLt, ZMod.val_natCast] at hv
          rw [← hje]; exact (Finset.mem_filter.mp hj).2
        · intro hk; refine Finset.mem_image.mpr ⟨⟨k % L, Nat.mod_lt _ (by omega)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, ZMod.natCast_mod k L⟩
      have hsubSZ : ∀ (a c : ℕ), c ≤ L → ((((a : ZMod L) - (c : ZMod L)) ∈ SZ) ↔
          G.Adj (Sum.inl ⟨L, by omega⟩) (Sum.inr ⟨(a + L - c) % L, Nat.mod_lt _ (by omega)⟩)) := fun a c hc => by
        rw [← hmemSZ (a + L - c)]
        have : ((a + L - c : ℕ) : ZMod L) = (a : ZMod L) - (c : ZMod L) := by
          rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self]; ring
        rw [this]
      have ht1' : 2 + 2 ≤ (q.1.val + (m + 2) - q.2.val) % (m + 2) := by dsimp only [L] at hqf; omega
      have ht2' : (q.1.val + (m + 2) - q.2.val) % (m + 2) ≤ m - 1 := by dsimp only [L] at hqf; omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rintro ⟨h1, h2⟩
        exact (one_chord_v_pattern hm (by omega : 1 ≤ 2) G ha hb hno0 q.1 q.2 hadj ht1' ht2' 3 1 (by omega) (by omega)).2
          (by omega) (by omega) le_rfl ⟨(hsubSZ _ 3 (by omega)).mp (by simpa using h1), (hsubSZ _ 1 (by omega)).mp (by simpa using h2)⟩
      · rintro ⟨h1, h2⟩
        exact (one_chord_v_pattern hm (by omega : 1 ≤ 2) G ha hb hno0 q.1 q.2 hadj ht1' ht2' 2 2 (by omega) (by omega)).2
          (by omega) (by omega) (by omega) ⟨(hsubSZ _ 2 (by omega)).mp (by simpa using h1), (hsubSZ _ 2 (by omega)).mp (by simpa using h2)⟩
      · rintro ⟨h1, h2⟩
        exact (one_chord_v_pattern hm (by omega : 1 ≤ 2) G ha hb hno0 q.1 q.2 hadj ht1' ht2' 1 3 (by omega) (by omega)).2
          (by omega) le_rfl (by omega) ⟨(hsubSZ _ 1 (by omega)).mp (by simpa using h1), (hsubSZ _ 3 (by omega)).mp (by simpa using h2)⟩
      · rintro ⟨h1, h2⟩
        have hqe : (⟨(q.1.val + 0) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = ⟨q.1.val % L, Nat.mod_lt _ (by omega)⟩ :=
          Fin.ext (by dsimp [L])
        exact (one_chord_v_pattern hm (by omega : 1 ≤ 2) G ha hb hno0 q.1 q.2 hadj ht1' ht2' 0 3 (by omega) (by omega)).1
          (by omega) (by omega) ⟨by rw [hqe]; exact (hmemSZ q.1.val).mp h1, (hmemSZ (q.2.val + 3)).mp (by push_cast; exact h2)⟩
      · rintro ⟨h1, h2⟩
        exact (one_chord_v_pattern hm (by omega : 1 ≤ 2) G ha hb hno0 q.1 q.2 hadj ht1' ht2' 1 2 (by omega) (by omega)).1
          (by omega) (by omega) ⟨(hmemSZ (q.1.val + 1)).mp (by push_cast; exact h1), (hmemSZ (q.2.val + 2)).mp (by push_cast; exact h2)⟩
      · rintro ⟨h1, h2⟩
        exact (one_chord_v_pattern hm (by omega : 1 ≤ 2) G ha hb hno0 q.1 q.2 hadj ht1' ht2' 2 1 (by omega) (by omega)).1
          (by omega) le_rfl ⟨(hmemSZ (q.1.val + 2)).mp (by push_cast; exact h1), (hmemSZ (q.2.val + 1)).mp (by push_cast; exact h2)⟩
    have hBall_disj_CZ : Disjoint Ball CZ := by
      rw [Finset.disjoint_left]; intro z hzB hzC
      have hzU := (Finset.mem_filter.mp hzB).1; have hf := hforb_CZ z hzC
      simp only [Uall, Finset.mem_union] at hzU
      rcases hzU with ((((h | h) | h) | h) | h) | h <;>
        (obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp h
         have hx := (Finset.mem_filter.mp (Finset.mem_product.mp hxy).1).2
         have hy := (Finset.mem_filter.mp (Finset.mem_product.mp hxy).2).2)
      · exact hf.1 ⟨by convert hx using 1; ring, by convert hy using 1; ring⟩
      · exact hf.2.1 ⟨by convert hx using 1; ring, by convert hy using 1; ring⟩
      · exact hf.2.2.1 ⟨by convert hx using 1; ring, by convert hy using 1; ring⟩
      · exact hf.2.2.2.1 ⟨hx, by convert hy using 1; ring⟩
      · exact hf.2.2.2.2.1 ⟨by convert hx using 1; ring, by convert hy using 1; ring⟩
      · exact hf.2.2.2.2.2 ⟨by convert hx using 1; ring, by convert hy using 1; ring⟩
    have hBall_disj_CZ1 : Disjoint Ball (CZ.image fun p => (p.1 + 1, p.2 + 1)) := by
      rw [Finset.disjoint_left]; intro z hzB hzC1
      have hzU := (Finset.mem_filter.mp hzB).1
      obtain ⟨p, hpC, rfl⟩ := Finset.mem_image.mp hzC1; have hf := hforb_CZ p hpC
      simp only [Uall, Finset.mem_union] at hzU
      rcases hzU with ((((h | h) | h) | h) | h) | h <;>
        (obtain ⟨⟨x, y⟩, hxy, heq⟩ := Finset.mem_image.mp h; rw [Prod.mk.injEq] at heq
         have hx := (Finset.mem_filter.mp (Finset.mem_product.mp hxy).1).1
         have hy := (Finset.mem_filter.mp (Finset.mem_product.mp hxy).2).1)
      · exact hf.1 ⟨by have : p.1 - 3 = x := (by linear_combination -heq.1); exact this ▸ hx,
                    by have : p.2 - 1 = y := (by linear_combination -heq.2); exact this ▸ hy⟩
      · exact hf.2.1 ⟨by have : p.1 - 2 = x := (by linear_combination -heq.1); exact this ▸ hx,
                      by have : p.2 - 2 = y := (by linear_combination -heq.2); exact this ▸ hy⟩
      · exact hf.2.2.1 ⟨by have : p.1 - 1 = x := (by linear_combination -heq.1); exact this ▸ hx,
                        by have : p.2 - 3 = y := (by linear_combination -heq.2); exact this ▸ hy⟩
      · exact hf.2.2.2.1 ⟨by have : p.1 = x := (by linear_combination -heq.1); exact this ▸ hx,
                          by have : p.2 + 3 = y := (by linear_combination -heq.2); exact this ▸ hy⟩
      · exact hf.2.2.2.2.1 ⟨by have : p.1 + 1 = x := (by linear_combination -heq.1); exact this ▸ hx,
                            by have : p.2 + 2 = y := (by linear_combination -heq.2); exact this ▸ hy⟩
      · exact hf.2.2.2.2.2 ⟨by have : p.1 + 2 = x := (by linear_combination -heq.1); exact this ▸ hx,
                            by have : p.2 + 1 = y := (by linear_combination -heq.2); exact this ▸ hy⟩
    have h2CZ_Ball : 2 * CZ.card + Ball.card ≤ (m - 4) * L := by
      have hsub : CZ ∪ CZ.image (fun p => (p.1 + 1, p.2 + 1)) ∪ Ball ⊆ Valid :=
        Finset.union_subset (Finset.union_subset hCZ_sub hCZ1_sub)
          (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩)
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hBall_disj_CZ.symm, hBall_disj_CZ1.symm⟩),
        Finset.card_union_of_disjoint hCZ_shift_disj, hCZ1_card, hValid_card] at h1; omega
    -- Pairwise disjointness of `B0..B5` via `T` being `{1,2,3,4}`-free!
    have hmkB_disj : ∀ (a1 b1 a2 b2 : ZMod L),
        ((∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 ∧ (a1 - a2 = (k : ZMod L) ∨ a2 - a1 = (k : ZMod L))) ∨
         (∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 ∧ (b1 - b2 = (k : ZMod L) ∨ b2 - b1 = (k : ZMod L)))) →
        Disjoint (mkB a1 b1) (mkB a2 b2) := by
      intro a1 b1 a2 b2 hsep; rw [Finset.disjoint_left]; intro z hz1 hz2
      obtain ⟨⟨x1, y1⟩, hxy1, rfl⟩ := Finset.mem_image.mp hz1
      obtain ⟨⟨x2, y2⟩, hxy2, heq⟩ := Finset.mem_image.mp hz2; rw [Prod.mk.injEq] at heq
      have hx1 := (Finset.mem_product.mp hxy1).1; have hy1 := (Finset.mem_product.mp hxy1).2
      have hx2 := (Finset.mem_product.mp hxy2).1; have hy2 := (Finset.mem_product.mp hxy2).2
      rcases hsep with ⟨k, hk1, hk4, h | h⟩ | ⟨k, hk1, hk4, h | h⟩
      · exact hT_forb x1 hx1 k hk1 hk4 (by have : x1 + (k : ZMod L) = x2 := (by linear_combination -heq.1 - h); exact this ▸ hx2)
      · exact hT_forb x2 hx2 k hk1 hk4 (by have : x2 + (k : ZMod L) = x1 := (by linear_combination heq.1 - h); exact this ▸ hx1)
      · exact hT_forb y1 hy1 k hk1 hk4 (by have : y1 + (k : ZMod L) = y2 := (by linear_combination -heq.2 - h); exact this ▸ hy2)
      · exact hT_forb y2 hy2 k hk1 hk4 (by have : y2 + (k : ZMod L) = y1 := (by linear_combination heq.2 - h); exact this ▸ hy1)
    have hmkB_card : ∀ a b : ZMod L, (mkB a b).card = T.card * T.card := fun a b => by
      dsimp only [mkB]
      rw [Finset.card_image_of_injective _ (fun p q h => by rw [Prod.mk.injEq] at h; exact Prod.ext (add_right_cancel h.1) (add_right_cancel h.2)), Finset.card_product]
    have hUall_card : Uall.card = 6 * T.card * T.card := by
      have hd01 : Disjoint B0 B1 := hmkB_disj 4 2 3 3 (Or.inl ⟨1, by omega, by omega, Or.inl (by ring)⟩)
      have hd02 : Disjoint B0 B2 := hmkB_disj 4 2 2 4 (Or.inl ⟨2, by omega, by omega, Or.inl (by ring)⟩)
      have hd03 : Disjoint B0 B3 := hmkB_disj 4 2 1 (-2) (Or.inl ⟨3, by omega, by omega, Or.inl (by ring)⟩)
      have hd04 : Disjoint B0 B4 := hmkB_disj 4 2 0 (-1) (Or.inl ⟨4, by omega, by omega, Or.inl (by ring)⟩)
      have hd05 : Disjoint B0 B5 := hmkB_disj 4 2 (-1) 0 (Or.inr ⟨2, by omega, by omega, Or.inl (by ring)⟩)
      have hd12 : Disjoint B1 B2 := hmkB_disj 3 3 2 4 (Or.inl ⟨1, by omega, by omega, Or.inl (by ring)⟩)
      have hd13 : Disjoint B1 B3 := hmkB_disj 3 3 1 (-2) (Or.inl ⟨2, by omega, by omega, Or.inl (by ring)⟩)
      have hd14 : Disjoint B1 B4 := hmkB_disj 3 3 0 (-1) (Or.inl ⟨3, by omega, by omega, Or.inl (by ring)⟩)
      have hd15 : Disjoint B1 B5 := hmkB_disj 3 3 (-1) 0 (Or.inl ⟨4, by omega, by omega, Or.inl (by ring)⟩)
      have hd23 : Disjoint B2 B3 := hmkB_disj 2 4 1 (-2) (Or.inl ⟨1, by omega, by omega, Or.inl (by ring)⟩)
      have hd24 : Disjoint B2 B4 := hmkB_disj 2 4 0 (-1) (Or.inl ⟨2, by omega, by omega, Or.inl (by ring)⟩)
      have hd25 : Disjoint B2 B5 := hmkB_disj 2 4 (-1) 0 (Or.inl ⟨3, by omega, by omega, Or.inl (by ring)⟩)
      have hd34 : Disjoint B3 B4 := hmkB_disj 1 (-2) 0 (-1) (Or.inl ⟨1, by omega, by omega, Or.inl (by ring)⟩)
      have hd35 : Disjoint B3 B5 := hmkB_disj 1 (-2) (-1) 0 (Or.inl ⟨2, by omega, by omega, Or.inl (by ring)⟩)
      have hd45 : Disjoint B4 B5 := hmkB_disj 0 (-1) (-1) 0 (Or.inl ⟨1, by omega, by omega, Or.inl (by ring)⟩)
      dsimp only [Uall]
      rw [Finset.card_union_of_disjoint (by simp only [Finset.disjoint_union_left]; exact ⟨⟨⟨⟨hd05, hd15⟩, hd25⟩, hd35⟩, hd45⟩),
          Finset.card_union_of_disjoint (by simp only [Finset.disjoint_union_left]; exact ⟨⟨⟨hd04, hd14⟩, hd24⟩, hd34⟩),
          Finset.card_union_of_disjoint (by simp only [Finset.disjoint_union_left]; exact ⟨⟨hd03, hd13⟩, hd23⟩),
          Finset.card_union_of_disjoint (by simp only [Finset.disjoint_union_left]; exact ⟨hd02, hd12⟩),
          Finset.card_union_of_disjoint hd01,
          hmkB_card, hmkB_card, hmkB_card, hmkB_card, hmkB_card, hmkB_card]; ring
    -- Invalid diagonals in `B0..B5`: `<= 1 + 1 + 2 + 2 + 1 + 1 = 8 * T.card`!
    have hinv_all : (Uall.filter fun z => ¬ validD z).card ≤ 8 * T.card := by
      have hi0 := inv_T_d2_le (by omega) T hT_forb 4 2 0 (Or.inl ⟨Or.inl (by ring), rfl⟩)
      have hi1 := inv_T_d2_le (by omega) T hT_forb 3 3 0 (Or.inl ⟨Or.inr (Or.inl (by ring)), rfl⟩)
      have hi2 := inv_T_d2_le (by omega) T hT_forb 2 4 5 (Or.inr (Or.inl ⟨by ring, rfl⟩))
      have hi3 := inv_T_d2_le (by omega) T hT_forb 1 (-2) 5 (Or.inr (Or.inr ⟨by ring, rfl⟩))
      have hi4 := inv_T_d2_le (by omega) T hT_forb 0 (-1) 0 (Or.inl ⟨Or.inr (Or.inr (Or.inl (by ring))), rfl⟩)
      have hi5 := inv_T_d2_le (by omega) T hT_forb (-1) 0 0 (Or.inl ⟨Or.inr (Or.inr (Or.inr (by ring))), rfl⟩)
      simp only [if_true, if_pos rfl, if_neg (by omega : (5 : ℕ) ≠ 0), one_mul] at hi0 hi1 hi2 hi3 hi4 hi5
      have hsub : Uall.filter (fun z => ¬ validD z) ⊆
          (B0.filter fun z => ¬ validD z) ∪ (B1.filter fun z => ¬ validD z) ∪
          (B2.filter fun z => ¬ validD z) ∪ (B3.filter fun z => ¬ validD z) ∪
          (B4.filter fun z => ¬ validD z) ∪ (B5.filter fun z => ¬ validD z) := by
        intro z hz; simp only [Uall, Finset.mem_filter, Finset.mem_union] at hz ⊢
        rcases hz.1 with ((((h | h) | h) | h) | h) | h
        · left; left; left; left; left; exact ⟨h, hz.2⟩
        · left; left; left; left; right; exact ⟨h, hz.2⟩
        · left; left; left; right; exact ⟨h, hz.2⟩
        · left; left; right; exact ⟨h, hz.2⟩
        · left; right; exact ⟨h, hz.2⟩
        · right; exact ⟨h, hz.2⟩
      calc (Uall.filter fun z => ¬ validD z).card
          ≤ _ := Finset.card_le_card hsub
        _ ≤ _ + _ := Finset.card_union_le _ _
        _ ≤ (_ + _) + _ := Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ ((_ + _) + _) + _ := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
        _ ≤ (((_ + _) + _) + _) + _ := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _) _
        _ ≤ ((((_ + _) + _) + _) + _) + _ := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _) _) _
        _ ≤ ((((T.card + T.card) + 2 * T.card) + 2 * T.card) + T.card) + T.card :=
            Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hi0 hi1) hi2) hi3) hi4) hi5
        _ = 8 * T.card := by ring
    have hBall_split : Ball.card + (Uall.filter fun z => ¬ validD z).card = Uall.card :=
      card_filter_split Uall validD
    have hBall_lb : 6 * T.card * T.card - 8 * T.card ≤ Ball.card := by
      refine Nat.sub_le_of_le_add ?_
      calc 6 * T.card * T.card = Uall.card := hUall_card.symm
        _ = Ball.card + (Uall.filter fun z => ¬ validD z).card := hBall_split.symm
        _ ≤ Ball.card + 8 * T.card := Nat.add_le_add_left hinv_all _
    set c1 := (4 * S.card - L + 2) / 3
    have hc1_le_T : c1 ≤ T.card := by dsimp only [c1]; omega
    have hmono : 6 * c1 * c1 - 8 * c1 ≤ 6 * T.card * T.card - 8 * T.card := by
      by_cases hc0 : c1 = 0
      · simp [hc0]
      · by_cases hc1 : c1 = 1
        · simp [hc1]
        · have hle : 2 ≤ c1 := by omega
          refine Nat.sub_le_of_le_add ?_
          have hstep : 6 * c1 * c1 + 8 * T.card ≤ 6 * T.card * T.card + 8 * c1 := by
            have h1 : 8 * (T.card - c1) ≤ 6 * (T.card - c1) * (T.card + c1) := by
              calc 8 * (T.card - c1) ≤ (T.card - c1) * (6 * (T.card + c1)) := by
                    rw [Nat.mul_comm 8]; exact Nat.mul_le_mul_left _ (by omega)
                _ = 6 * (T.card - c1) * (T.card + c1) := by ring
            have hdiff : 6 * c1 * c1 + 6 * (T.card - c1) * (T.card + c1) = 6 * T.card * T.card := by
              have hsq : c1 * c1 + (T.card - c1) * (T.card + c1) = T.card * T.card := by
                have := Nat.add_sub_of_le hc1_le_T
                zify [hc1_le_T]; ring
              linarith
            omega
          have hsub_le : 8 * c1 ≤ 6 * c1 * c1 := by
            calc 8 * c1 ≤ (6 * c1) * c1 := Nat.mul_le_mul_right c1 (by omega)
              _ = 6 * c1 * c1 := by ring
          omega
    exact le_trans (Nat.add_le_add_left (le_trans hmono hBall_lb) _) h2CZ_Ball

/- ### Part 5: Cross-Cycle Theorems (`two_cross_edges_cycle`, `H3-2`, `H3-1 d>=2`, `H4-1C'`) -/

/-- Universal 2-cross-edge cycle builder:
Given two cross edges `(x1, y1)` and `(x2, y2)` from `A(C_2)` to `B(C_1)` (`x1, x2 : Fin L2`, `y1, y2 : Fin L1`),
and directions `cw2, cw1 : Bool`:
- `a := if cw2 then (x2.val + L2 - x1.val) % L2 else (x1.val + L2 - x2.val) % L2`
- `b := if cw1 then (y2.val + L1 - y1.val) % L1 else (y1.val + L1 - y2.val) % L1`
Whenever `3 <= a + b + 1`, there is an explicit cycle `cycleGraph (2 * (a + b + 1)) ⊑ G`! -/
private lemma two_cross_edges_cycle {L1 L2 : ℕ} (hL1 : 3 ≤ L1) (hL2 : 3 ≤ L2)
    (G : SimpleGraph (Fin (L1 + L2) ⊕ Fin (L1 + L2)))
    (h1a : ∀ i : Fin L1, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩))
    (h1b : ∀ i : Fin L1, G.Adj (Sum.inr ⟨i.val, by omega⟩)
      (Sum.inl ⟨(i.val + 1) % L1, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L1); omega⟩))
    (h2a : ∀ i : Fin L2, G.Adj (Sum.inl ⟨L1 + i.val, by omega⟩) (Sum.inr ⟨L1 + i.val, by omega⟩))
    (h2b : ∀ i : Fin L2, G.Adj (Sum.inr ⟨L1 + i.val, by omega⟩)
      (Sum.inl ⟨L1 + (i.val + 1) % L2, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L2); omega⟩))
    (x1 x2 : Fin L2) (y1 y2 : Fin L1)
    (he1 : G.Adj (Sum.inl ⟨L1 + x1.val, by omega⟩) (Sum.inr ⟨y1.val, by omega⟩))
    (he2 : G.Adj (Sum.inl ⟨L1 + x2.val, by omega⟩) (Sum.inr ⟨y2.val, by omega⟩))
    (cw2 cw1 : Bool) :
    let a := if cw2 then (x2.val + L2 - x1.val) % L2 else (x1.val + L2 - x2.val) % L2
    let b := if cw1 then (y2.val + L1 - y1.val) % L1 else (y1.val + L1 - y2.val) % L1
    3 ≤ a + b + 1 → cycleGraph (2 * (a + b + 1)) ⊑ G := by
  intro a b hk3
  set k := a + b + 1
  have ha_lt : a < L2 := by dsimp only [a]; split_ifs <;> exact Nat.mod_lt _ (by omega)
  have hb_lt : b < L1 := by dsimp only [b]; split_ifs <;> exact Nat.mod_lt _ (by omega)
  -- Traverse `C_2` from `inl (L1 + x1)` to `inl (L1 + x2)` in `a` pairs (`u_0 .. u_a`, `v_0 .. v_{a-1}`),
  -- then cross edge `he2`: `u_a = inl (L1 + x2) ~ v_a = inr y2`,
  -- then traverse `C_1` from `inr y2` to `inr y1` in `b` pairs (`u_{a+1} .. u_{a+b}`, `v_a .. v_{a+b}`),
  -- then cross edge `he1.symm`: `v_{a+b} = inr y1 ~ u_0 = inl (L1 + x1)`!
  -- Exact indexing on `C_2` (step `i ∈ [0, a]`):
  --   if `cw2`: `u_i = inl (L1 + (x1 + i) % L2)`, `v_i = inr (L1 + (x1 + i) % L2)` (`0 <= i < a`)
  --     Check `u_i ~ v_i` (`h2a`), `v_i ~ u_{i+1}` (`h2b`), `u_a = inl (L1 + x2)`!
  --   if `!cw2`: `u_i = inl (L1 + (x1 + L2 - i) % L2)`, `v_i = inr (L1 + (x1 + L2 - 1 - i) % L2)` (`0 <= i < a`)
  --     Check `u_i ~ v_i` (`h2b.symm`), `v_i ~ u_{i+1}` (`h2a.symm`), `u_a = inl (L1 + x2)`!
  -- Exact indexing on `C_1` (step `j = i - a ∈ [0, b]`):
  --   Note `b` is distance from `y1` to `y2` along `cw1`, so going from `y2` BACK to `y1` moves OPPOSITE to `cw1`!
  --   if `cw1` (so `y2 = y1 + b`, go CCW from `y2` to `y1`):
  --     `v_{a + j} = inr ((y2 + L1 - j) % L1)` (`0 <= j <= b`), `u_{a + j + 1} = inl ((y2 + L1 - j) % L1)` (`0 <= j < b`)
  --     Check `v_{a+j} ~ u_{a+j+1}` (`h1a.symm`), `u_{a+j+1} ~ v_{a+j+1}` (`h1b.symm`), `v_a = inr y2`, `v_{a+b} = inr y1`!
  --   if `!cw1` (so `y1 = y2 + b`, go CW from `y2` to `y1`):
  --     `v_{a + j} = inr ((y2 + j) % L1)` (`0 <= j <= b`), `u_{a + j + 1} = inl ((y2 + j + 1) % L1)` (`0 <= j < b`)
  --     Check `v_{a+j} ~ u_{a+j+1}` (`h1b`), `u_{a+j+1} ~ v_{a+j+1}` (`h1a`), `v_a = inr y2`, `v_{a+b} = inr y1`!
  let idx2U (i : ℕ) : ℕ := if cw2 then (x1.val + i) % L2 else (x1.val + L2 - i) % L2
  let idx2V (i : ℕ) : ℕ := if cw2 then (x1.val + i) % L2 else (x1.val + L2 - 1 - i) % L2
  let idx1V (j : ℕ) : ℕ := if cw1 then (y2.val + L1 - j) % L1 else (y2.val + j) % L1
  let idx1U (j : ℕ) : ℕ := if cw1 then (y2.val + L1 - j) % L1 else (y2.val + j + 1) % L1
  have hidx2U_lt : ∀ i, idx2U i < L2 := fun i => by dsimp only [idx2U]; split_ifs <;> exact Nat.mod_lt _ (by omega)
  have hidx2V_lt : ∀ i, idx2V i < L2 := fun i => by dsimp only [idx2V]; split_ifs <;> exact Nat.mod_lt _ (by omega)
  have hidx1U_lt : ∀ j, idx1U j < L1 := fun j => by dsimp only [idx1U]; split_ifs <;> exact Nat.mod_lt _ (by omega)
  have hidx1V_lt : ∀ j, idx1V j < L1 := fun j => by dsimp only [idx1V]; split_ifs <;> exact Nat.mod_lt _ (by omega)
  let u : Fin k → Fin (L1 + L2) ⊕ Fin (L1 + L2) := fun i =>
    if i.val ≤ a then Sum.inl ⟨L1 + idx2U i.val, by have := hidx2U_lt i.val; omega⟩
    else Sum.inl ⟨idx1U (i.val - a - 1), by have := hidx1U_lt (i.val - a - 1); omega⟩
  let v : Fin k → Fin (L1 + L2) ⊕ Fin (L1 + L2) := fun i =>
    if i.val < a then Sum.inr ⟨L1 + idx2V i.val, by have := hidx2V_lt i.val; omega⟩
    else Sum.inr ⟨idx1V (i.val - a), by have := hidx1V_lt (i.val - a); omega⟩
  have hmod_inj_add : ∀ (L base n : ℕ), 1 ≤ L → n < L → ∀ i j, i ≤ n → j ≤ n → (base + i) % L = (base + j) % L → i = j := by
    intro L base n hL hn i j hi hj heq
    haveI : NeZero L := ⟨by omega⟩
    have hc : ((base + i : ℕ) : ZMod L) = ((base + j : ℕ) : ZMod L) := by rw [← ZMod.natCast_mod, heq, ZMod.natCast_mod]
    push_cast at hc; have hij : (i : ZMod L) = (j : ZMod L) := by linear_combination hc
    have hv := congrArg ZMod.val hij; rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
  have hmod_inj_sub : ∀ (L base n : ℕ), 1 ≤ L → n < L → ∀ i j, i ≤ n → j ≤ n → (base + L - i) % L = (base + L - j) % L → i = j := by
    intro L base n hL hn i j hi hj heq
    haveI : NeZero L := ⟨by omega⟩
    have hc : ((base + L - i : ℕ) : ZMod L) = ((base + L - j : ℕ) : ZMod L) := by rw [← ZMod.natCast_mod, heq, ZMod.natCast_mod]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self] at hc
    have hij : (i : ZMod L) = (j : ZMod L) := by linear_combination -hc
    have hv := congrArg ZMod.val hij; rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
  have hidx2U_a : idx2U a = x2.val := by
    dsimp only [idx2U, a]; have h1 := x1.isLt; have h2 := x2.isLt
    cases cw2
    · simp only [Bool.false_eq_true, ↓reduceIte]
      haveI : NeZero L2 := ⟨by omega⟩
      have hsub : (x1.val + L2 - x2.val) % L2 < L2 := Nat.mod_lt _ (by omega)
      have hc : ((x1.val + L2 - (x1.val + L2 - x2.val) % L2 : ℕ) : ZMod L2) = (x2.val : ZMod L2) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, ZMod.natCast_mod,
          Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self]; ring
      have hv := congrArg ZMod.val hc; rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt h2] at hv
    · simp only [↓reduceIte]
      haveI : NeZero L2 := ⟨by omega⟩
      have hc : ((x1.val + (x2.val + L2 - x1.val) % L2 : ℕ) : ZMod L2) = (x2.val : ZMod L2) := by
        rw [Nat.cast_add, ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self]; ring
      have hv := congrArg ZMod.val hc; rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt h2] at hv
  have hidx1V_b : idx1V b = y1.val := by
    dsimp only [idx1V, b]; have h1 := y1.isLt; have h2 := y2.isLt
    cases cw1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      haveI : NeZero L1 := ⟨by omega⟩
      have hc : ((y2.val + (y1.val + L1 - y2.val) % L1 : ℕ) : ZMod L1) = (y1.val : ZMod L1) := by
        rw [Nat.cast_add, ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self]; ring
      have hv := congrArg ZMod.val hc; rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt h1] at hv
    · simp only [↓reduceIte]
      haveI : NeZero L1 := ⟨by omega⟩
      have hsub : (y2.val + L1 - y1.val) % L1 < L1 := Nat.mod_lt _ (by omega)
      have hc : ((y2.val + L1 - (y2.val + L1 - y1.val) % L1 : ℕ) : ZMod L1) = (y1.val : ZMod L1) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, ZMod.natCast_mod,
          Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self]; ring
      have hv := congrArg ZMod.val hc; rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt h1] at hv
  refine cycle_of_alt hk3 u v ?_ ?_ ?_ ?_ ?_
  · intro i j hij; have hi := i.isLt; have hj := j.isLt; dsimp only [u] at hij
    split_ifs at hij with hi1 hj1 hj1'
    · have h := Fin.mk.inj (Sum.inl.inj hij)
      have h' : idx2U i.val = idx2U j.val := by omega
      dsimp only [idx2U] at h'; cases cw2
      · simp only [Bool.false_eq_true, ↓reduceIte] at h'
        exact Fin.ext (hmod_inj_sub L2 x1.val a (by omega) ha_lt i.val j.val hi1 hj1 h')
      · simp only [↓reduceIte] at h'
        exact Fin.ext (hmod_inj_add L2 x1.val a (by omega) ha_lt i.val j.val hi1 hj1 h')
    · have h := Fin.mk.inj (Sum.inl.inj hij)
      have : idx1U (j.val - a - 1) < L1 := by dsimp only [idx1U]; split_ifs <;> exact Nat.mod_lt _ (by omega)
      omega
    · have h := Fin.mk.inj (Sum.inl.inj hij)
      have : idx1U (i.val - a - 1) < L1 := by dsimp only [idx1U]; split_ifs <;> exact Nat.mod_lt _ (by omega)
      omega
    · have h := Fin.mk.inj (Sum.inl.inj hij)
      dsimp only [idx1U] at h; cases cw1
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        have h' : ((y2.val + 1) + (i.val - a - 1)) % L1 = ((y2.val + 1) + (j.val - a - 1)) % L1 := by
          convert h using 2 <;> omega
        have heq := hmod_inj_add L1 (y2.val + 1) (b - 1) (by omega) (by omega) (i.val - a - 1) (j.val - a - 1) (by omega) (by omega) h'
        exact Fin.ext (by omega)
      · simp only [↓reduceIte] at h
        have heq := hmod_inj_sub L1 y2.val (b - 1) (by omega) (by omega) (i.val - a - 1) (j.val - a - 1) (by omega) (by omega) h
        exact Fin.ext (by omega)
  · intro i j hij; have hi := i.isLt; have hj := j.isLt; dsimp only [v] at hij
    split_ifs at hij with hi1 hj1 hj1'
    · have h := Fin.mk.inj (Sum.inr.inj hij)
      have h' : idx2V i.val = idx2V j.val := by omega
      dsimp only [idx2V] at h'; cases cw2
      · simp only [Bool.false_eq_true, ↓reduceIte] at h'
        have h'' : ((x1.val + L2 - 1) + L2 - i.val) % L2 = ((x1.val + L2 - 1) + L2 - j.val) % L2 := by
          have : ∀ t < L2, ((x1.val + L2 - 1) + L2 - t) % L2 = (x1.val + L2 - 1 - t) % L2 := fun t ht => by
            have : (x1.val + L2 - 1) + L2 - t = L2 + (x1.val + L2 - 1 - t) := by omega
            rw [this, Nat.add_mod_left]
          rw [this i.val (by omega), this j.val (by omega)]; exact h'
        exact Fin.ext (hmod_inj_sub L2 (x1.val + L2 - 1) (a - 1) (by omega) (by omega) i.val j.val (by omega) (by omega) h'')
      · simp only [↓reduceIte] at h'
        exact Fin.ext (hmod_inj_add L2 x1.val (a - 1) (by omega) (by omega) i.val j.val (by omega) (by omega) h')
    · have h := Fin.mk.inj (Sum.inr.inj hij)
      have : idx1V (j.val - a) < L1 := by dsimp only [idx1V]; split_ifs <;> exact Nat.mod_lt _ (by omega)
      omega
    · have h := Fin.mk.inj (Sum.inr.inj hij)
      have : idx1V (i.val - a) < L1 := by dsimp only [idx1V]; split_ifs <;> exact Nat.mod_lt _ (by omega)
      omega
    · have h := Fin.mk.inj (Sum.inr.inj hij)
      dsimp only [idx1V] at h; cases cw1
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        have heq := hmod_inj_add L1 y2.val b (by omega) hb_lt (i.val - a) (j.val - a) (by omega) (by omega) h
        exact Fin.ext (by omega)
      · simp only [↓reduceIte] at h
        have heq := hmod_inj_sub L1 y2.val b (by omega) hb_lt (i.val - a) (j.val - a) (by omega) (by omega) h
        exact Fin.ext (by omega)
  · intro i j; dsimp only [u, v]; split_ifs <;> simp
  · intro i; have hi := i.isLt; dsimp only [u, v]
    by_cases h1 : i.val < a
    · rw [if_pos (by omega), if_pos h1]; dsimp only [idx2U, idx2V]
      cases cw2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hstep := (h2b ⟨(x1.val + L2 - 1 - i.val) % L2, Nat.mod_lt _ (by omega)⟩).symm
        convert hstep using 2; apply Fin.ext; dsimp; congr 1
        simp only [Nat.mod_add_mod, Nat.add_mod_mod]; congr 1; omega
      · simp only [↓reduceIte]; exact h2a ⟨(x1.val + i.val) % L2, Nat.mod_lt _ (by omega)⟩
    · by_cases h2 : i.val = a
      · simp only [h2, le_rfl, if_true, lt_irrefl, if_false, Nat.sub_self]
        have hu' : (⟨L1 + idx2U a, by have := hidx2U_lt a; omega⟩ : Fin (L1 + L2)) =
            ⟨L1 + x2.val, by omega⟩ := Fin.ext (by dsimp; rw [hidx2U_a])
        have hv' : (⟨idx1V 0, by have := hidx1V_lt 0; omega⟩ : Fin (L1 + L2)) =
            ⟨y2.val, by omega⟩ := by
          apply Fin.ext; dsimp only [idx1V]; cases cw1
          · simp [Nat.mod_eq_of_lt y2.isLt]
          · simp [Nat.add_mod_right, Nat.mod_eq_of_lt y2.isLt]
        rw [hu', hv']; exact he2
      · simp only [if_neg (by omega : ¬ i.val ≤ a), if_neg h1]; dsimp only [idx1U, idx1V]
        cases cw1
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have heq : i.val - a - 1 + 1 = i.val - a := by omega
          convert h1a ⟨(y2.val + (i.val - a)) % L1, Nat.mod_lt _ (by omega)⟩ using 2
          apply Fin.ext; dsimp; congr 1; omega
        · simp only [↓reduceIte]
          have hstep := (h1b ⟨(y2.val + L1 - (i.val - a)) % L1, Nat.mod_lt _ (by omega)⟩).symm
          convert hstep using 2; apply Fin.ext; dsimp
          simp only [Nat.mod_add_mod, Nat.add_mod_mod]; congr 1; omega
  · intro i; have hi := i.isLt; dsimp only [u, v]
    by_cases h1 : i.val < a
    · simp only [if_pos h1, Nat.mod_eq_of_lt (by omega : i.val + 1 < k), if_pos (by omega : i.val + 1 ≤ a)]
      dsimp only [idx2V, idx2U]; cases cw2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hstep := (h2a ⟨(x1.val + L2 - 1 - i.val) % L2, Nat.mod_lt _ (by omega)⟩).symm
        convert hstep using 2; apply Fin.ext; dsimp; congr 2; omega
      · simp only [↓reduceIte]
        have hstep := h2b ⟨(x1.val + i.val) % L2, Nat.mod_lt _ (by omega)⟩
        convert hstep using 2; apply Fin.ext; dsimp; congr 1
        simp only [Nat.mod_add_mod, Nat.add_mod_mod]; congr 1
    · simp only [if_neg h1]
      by_cases hlast : i.val + 1 < k
      · simp only [Nat.mod_eq_of_lt hlast, if_neg (by omega : ¬ i.val + 1 ≤ a)]
        dsimp only [idx1V, idx1U]; cases cw1
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hstep := h1b ⟨(y2.val + (i.val - a)) % L1, Nat.mod_lt _ (by omega)⟩
          convert hstep using 2; apply Fin.ext; dsimp
          simp only [Nat.mod_add_mod, Nat.add_mod_mod]; congr 1; omega
        · simp only [↓reduceIte]
          have hstep := (h1a ⟨(y2.val + L1 - (i.val - a)) % L1, Nat.mod_lt _ (by omega)⟩).symm
          convert hstep using 2; apply Fin.ext; dsimp; congr 1; omega
      · have hmod : (i.val + 1) % k = 0 := by have : i.val + 1 = k := (by omega); rw [this, Nat.mod_self]
        have hsub : i.val - a = b := by omega
        simp only [hmod, if_pos (Nat.zero_le _), hsub]
        have hv' : (⟨idx1V b, by have : idx1V b < L1 := (by dsimp only [idx1V]; split_ifs <;> exact Nat.mod_lt _ (by omega)); omega⟩ : Fin (L1 + L2)) =
            ⟨y1.val, by omega⟩ := Fin.ext (by dsimp; rw [hidx1V_b])
        have hu' : (⟨L1 + idx2U 0, by have : idx2U 0 < L2 := (by dsimp only [idx2U]; split_ifs <;> exact Nat.mod_lt _ (by omega)); omega⟩ : Fin (L1 + L2)) =
            ⟨L1 + x1.val, by omega⟩ := by
          apply Fin.ext; dsimp only [idx2U]; cases cw2
          · simp [Nat.add_mod_right, Nat.mod_eq_of_lt x1.isLt]
          · simp [Nat.mod_eq_of_lt x1.isLt]
        rw [hv', hu']; exact he1.symm

/-- Side-swap + cycle-reversal duality: given any upper bound `B` on one cross direction `A(C_2) -> B(C_1)`,
applying the same bound to the dual graph `G'` bounds `A(C_1) -> B(C_2)` by `B`, giving `e(C_1, C_2) <= 2 * B`! -/
private lemma cross_dual_double {L1 L2 : ℕ} (hL1 : 3 ≤ L1) (hL2 : 3 ≤ L2)
    (G : SimpleGraph (Fin (L1 + L2) ⊕ Fin (L1 + L2)))
    (h1a : ∀ i : Fin L1, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩))
    (h1b : ∀ i : Fin L1, G.Adj (Sum.inr ⟨i.val, by omega⟩)
      (Sum.inl ⟨(i.val + 1) % L1, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L1); omega⟩))
    (h2a : ∀ i : Fin L2, G.Adj (Sum.inl ⟨L1 + i.val, by omega⟩) (Sum.inr ⟨L1 + i.val, by omega⟩))
    (h2b : ∀ i : Fin L2, G.Adj (Sum.inr ⟨L1 + i.val, by omega⟩)
      (Sum.inl ⟨L1 + (i.val + 1) % L2, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L2); omega⟩))
    (B : ℕ)
    (hdir : ∀ G' : SimpleGraph (Fin (L1 + L2) ⊕ Fin (L1 + L2)),
      (∀ i : Fin L1, G'.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) →
      (∀ i : Fin L1, G'.Adj (Sum.inr ⟨i.val, by omega⟩)
        (Sum.inl ⟨(i.val + 1) % L1, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L1); omega⟩)) →
      (∀ i : Fin L2, G'.Adj (Sum.inl ⟨L1 + i.val, by omega⟩) (Sum.inr ⟨L1 + i.val, by omega⟩)) →
      (∀ i : Fin L2, G'.Adj (Sum.inr ⟨L1 + i.val, by omega⟩)
        (Sum.inl ⟨L1 + (i.val + 1) % L2, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L2); omega⟩)) →
      (∀ k : ℕ, cycleGraph k ⊑ G' → cycleGraph k ⊑ G) →
      (Finset.univ.filter fun p : Fin L2 × Fin L1 =>
        G'.Adj (Sum.inl ⟨L1 + p.1.val, by omega⟩) (Sum.inr ⟨p.2.val, by omega⟩)).card ≤ B) :
    (Finset.univ.filter fun p : Fin (L1 + L2) × Fin (L1 + L2) =>
      ((p.1.val < L1 ∧ L1 ≤ p.2.val) ∨ (L1 ≤ p.1.val ∧ p.2.val < L1)) ∧
        G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤ 2 * B := by
  let revIdx : Fin (L1 + L2) → Fin (L1 + L2) := fun x =>
    if h : x.val < L1 then ⟨L1 - 1 - x.val, by omega⟩
    else ⟨L1 + (L2 - 1 - (x.val - L1)), by have := x.isLt; omega⟩
  have hrev_inv : ∀ x, revIdx (revIdx x) = x := fun x => by
    have hx := x.isLt; dsimp only [revIdx]
    split_ifs with h1 h2 h2'
    · exact Fin.ext (by dsimp; omega)
    · dsimp at h2; omega
    · dsimp at h2'; omega
    · exact Fin.ext (by dsimp; omega)
  have hrev_inj : Function.Injective revIdx := Function.LeftInverse.injective hrev_inv
  let swapEmb : Fin (L1 + L2) ⊕ Fin (L1 + L2) → Fin (L1 + L2) ⊕ Fin (L1 + L2) := fun
    | Sum.inl x => Sum.inr (revIdx x)
    | Sum.inr y => Sum.inl (revIdx y)
  have hswap_inj : Function.Injective swapEmb := fun u v h => by
    cases u <;> cases v <;> simp [swapEmb] at h
    · exact congrArg Sum.inl (hrev_inj h)
    · exact congrArg Sum.inr (hrev_inj h)
  let G' : SimpleGraph (Fin (L1 + L2) ⊕ Fin (L1 + L2)) := G.comap swapEmb
  have hdir1 := hdir G h1a h1b h2a h2b (fun _ h => h)
  have hdir2 : (Finset.univ.filter fun p : Fin L2 × Fin L1 =>
      G'.Adj (Sum.inl ⟨L1 + p.1.val, by omega⟩) (Sum.inr ⟨p.2.val, by omega⟩)).card ≤ B := by
    refine hdir G' ?_ ?_ ?_ ?_ (fun _ ⟨c⟩ => ⟨⟨⟨swapEmb ∘ c.toHom, fun h => c.toHom.map_rel h⟩, hswap_inj.comp c.injective⟩⟩)
    · intro i; change G.Adj (Sum.inr (revIdx ⟨i.val, by omega⟩)) (Sum.inl (revIdx ⟨i.val, by omega⟩))
      dsimp only [revIdx]; rw [dif_pos i.isLt]; exact (h1a ⟨L1 - 1 - i.val, by omega⟩).symm
    · intro i; have hi := i.isLt
      change G.Adj (Sum.inl (revIdx ⟨i.val, by omega⟩))
        (Sum.inr (revIdx ⟨(i.val + 1) % L1, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L1); omega⟩))
      dsimp only [revIdx]; rw [dif_pos hi, dif_pos (Nat.mod_lt _ (by omega))]
      have hstep := h1b ⟨L1 - 1 - (i.val + 1) % L1, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L1); omega⟩
      convert hstep.symm using 2; apply Fin.ext; dsimp
      by_cases hlast : i.val + 1 = L1
      · rw [hlast, Nat.mod_self, Nat.sub_zero, Nat.sub_add_cancel (by omega), Nat.mod_self]; omega
      · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < L1)]
        have : L1 - 1 - (i.val + 1) + 1 = L1 - 1 - i.val := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
    · intro i; change G.Adj (Sum.inr (revIdx ⟨L1 + i.val, by omega⟩)) (Sum.inl (revIdx ⟨L1 + i.val, by omega⟩))
      dsimp only [revIdx]; rw [dif_neg (by omega)]
      convert (h2a ⟨L2 - 1 - i.val, by omega⟩).symm using 2 <;> (apply Fin.ext; dsimp; omega)
    · intro i; have hi := i.isLt
      change G.Adj (Sum.inl (revIdx ⟨L1 + i.val, by omega⟩))
        (Sum.inr (revIdx ⟨L1 + (i.val + 1) % L2, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L2); omega⟩))
      dsimp only [revIdx]; rw [dif_neg (by omega), dif_neg (by omega)]
      have hstep := h2b ⟨L2 - 1 - (i.val + 1) % L2, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L2); omega⟩
      convert hstep.symm using 2
      · apply Fin.ext; dsimp
        by_cases hlast : i.val + 1 = L2
        · rw [hlast, Nat.mod_self, Nat.sub_zero, Nat.sub_add_cancel (by omega), Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < L2)]
          have : L2 - 1 - (i.val + 1) + 1 = L2 - 1 - i.val := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]; omega
      · apply Fin.ext; dsimp; omega
  let Eall := Finset.univ.filter fun p : Fin (L1 + L2) × Fin (L1 + L2) =>
    ((p.1.val < L1 ∧ L1 ≤ p.2.val) ∨ (L1 ≤ p.1.val ∧ p.2.val < L1)) ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
  let E_12 := Finset.univ.filter fun p : Fin (L1 + L2) × Fin (L1 + L2) =>
    p.1.val < L1 ∧ L1 ≤ p.2.val ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
  let E_21 := Finset.univ.filter fun p : Fin (L1 + L2) × Fin (L1 + L2) =>
    L1 ≤ p.1.val ∧ p.2.val < L1 ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
  have hsub : Eall ⊆ E_12 ∪ E_21 := fun p hp => by
    simp only [Eall, E_12, E_21, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rcases hp.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨h1, h2, hp.2⟩
    · right; exact ⟨h1, h2, hp.2⟩
  have hE21_le : E_21.card ≤ (Finset.univ.filter fun p : Fin L2 × Fin L1 =>
      G.Adj (Sum.inl ⟨L1 + p.1.val, by omega⟩) (Sum.inr ⟨p.2.val, by omega⟩)).card := by
    refine Finset.card_le_card_of_injOn
      (fun p : Fin (L1 + L2) × Fin (L1 + L2) =>
        if h : L1 ≤ p.1.val ∧ p.2.val < L1 then (⟨p.1.val - L1, by have := p.1.isLt; omega⟩, ⟨p.2.val, h.2⟩)
        else (⟨0, by omega⟩, ⟨0, by omega⟩)) ?_ ?_
    · intro p hp; rw [Finset.mem_coe, Finset.mem_filter] at hp
      have hc : L1 ≤ p.1.val ∧ p.2.val < L1 := ⟨hp.2.1, hp.2.2.1⟩
      simp only [dif_pos hc, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      convert hp.2.2.2 using 2; apply Fin.ext; dsimp; omega
    · intro p1 hp1 p2 hp2 heq; rw [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
      have hc1 : L1 ≤ p1.1.val ∧ p1.2.val < L1 := ⟨hp1.2.1, hp1.2.2.1⟩
      have hc2 : L1 ≤ p2.1.val ∧ p2.2.val < L1 := ⟨hp2.2.1, hp2.2.2.1⟩
      simp only [dif_pos hc1, dif_pos hc2, Prod.mk.injEq] at heq
      exact Prod.ext (Fin.ext (by have := Fin.mk.inj heq.1; omega)) (Fin.ext (Fin.mk.inj heq.2))
  have hE12_le : E_12.card ≤ (Finset.univ.filter fun p : Fin L2 × Fin L1 =>
      G'.Adj (Sum.inl ⟨L1 + p.1.val, by omega⟩) (Sum.inr ⟨p.2.val, by omega⟩)).card := by
    refine Finset.card_le_card_of_injOn
      (fun p : Fin (L1 + L2) × Fin (L1 + L2) =>
        if h : p.1.val < L1 ∧ L1 ≤ p.2.val then
          (⟨L2 - 1 - (p.2.val - L1), by have := p.2.isLt; omega⟩, ⟨L1 - 1 - p.1.val, by omega⟩)
        else (⟨0, by omega⟩, ⟨0, by omega⟩)) ?_ ?_
    · intro p hp; rw [Finset.mem_coe, Finset.mem_filter] at hp
      have hc : p.1.val < L1 ∧ L1 ≤ p.2.val := ⟨hp.2.1, hp.2.2.1⟩
      simp only [dif_pos hc, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      change G.Adj (Sum.inr (revIdx ⟨L1 + (L2 - 1 - (p.2.val - L1)), by have := p.2.isLt; omega⟩))
        (Sum.inl (revIdx ⟨L1 - 1 - p.1.val, by omega⟩))
      dsimp only [revIdx]; rw [dif_neg (by omega), dif_pos (by omega)]
      convert hp.2.2.2.symm using 2
      · apply Fin.ext; dsimp; have := p.2.isLt; omega
      · apply Fin.ext; dsimp; omega
    · intro p1 hp1 p2 hp2 heq; rw [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
      have hc1 : p1.1.val < L1 ∧ L1 ≤ p1.2.val := ⟨hp1.2.1, hp1.2.2.1⟩
      have hc2 : p2.1.val < L1 ∧ L1 ≤ p2.2.val := ⟨hp2.2.1, hp2.2.2.1⟩
      simp only [dif_pos hc1, dif_pos hc2, Prod.mk.injEq] at heq
      have := p1.2.isLt; have := p2.2.isLt
      exact Prod.ext (Fin.ext (by have := Fin.mk.inj heq.2; omega)) (Fin.ext (by have := Fin.mk.inj heq.1; omega))
  have htot := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  change Eall.card ≤ 2 * B; omega

/-- Helper for Theorem H3-2: Doubleton Cylinder bound on a single window `[0, H - 1] × Z_{L1}`! -/
private lemma doubleton_cylinder_window {L1 H b_max alphaF : ℕ} [NeZero L1]
    (hL1 : 6 ≤ L1) (hH : 4 < H)
    (E : Finset (Fin H × ZMod L1))
    -- Rule B on `t`-diagonals (`t = i - p`) for `a = 2`:
    (hBt : ∀ p1 ∈ E, ∀ p2 ∈ E, ((p2.1.val : ZMod L1) - p2.2) = ((p1.1.val : ZMod L1) - p1.2) + 2 → p1.1.val < p2.1.val)
    -- Rule B on `s`-diagonals (`s = i + p`) for `a = 2`:
    (hBs : ∀ p1 ∈ E, ∀ p2 ∈ E, ((p2.1.val : ZMod L1) + p2.2) = ((p1.1.val : ZMod L1) + p1.2) + 2 → p1.1.val < p2.1.val)
    -- Cross-section bound: for every `i : Fin H`, `{t : ZMod L1 | ∃ p1 ∈ E, ∃ p2 ∈ E, t(p1)=t ∧ t(p2)=t ∧ p1.1.val <= i.val ∧ i.val + b_max <= p2.1.val}.card <= alphaF`:
    (hAlpha : ∀ i : Fin H,
      (Finset.univ.filter fun t : ZMod L1 =>
        (∃ p1 ∈ E, ((p1.1.val : ZMod L1) - p1.2) = t ∧ p1.1.val ≤ i.val) ∧
        (∃ p2 ∈ E, ((p2.1.val : ZMod L1) - p2.2) = t ∧ i.val + b_max ≤ p2.1.val)).card ≤ alphaF) :
    let z0 := if L1 % 2 = 0 then 2 else 1
    2 * E.card ≤ H * alphaF + (b_max + 2) * L1 - (b_max + 3) * z0 := by
  intro z0
  -- Step 1: On `ZMod L1` (`L1 >= 6`), any set `NE ⊆ ZMod L1` admitting a function `f : NE -> ℕ` with
  -- `x ∈ NE → x + 2 ∈ NE → f(x) < f(x + 2)` misses at least `z0` elements, AND has at most `L1 - 2 * z0`
  -- transitions `(x, x + 2)` with BOTH `x ∈ NE` and `x + 2 ∈ NE`!
  have hcyc_miss : ∀ (NE : Finset (ZMod L1)) (lo hi : ZMod L1 → ℕ),
      (∀ x ∈ NE, lo x ≤ hi x) →
      (∀ x ∈ NE, x + 2 ∈ NE → hi x < lo (x + 2)) →
      NE.card + z0 ≤ L1 ∧ (NE.filter fun x => x + 2 ∈ NE).card + 2 * z0 ≤ L1 := by
    intro NE lo hi hlohi hlt
    -- First show: on any `+2`-orbit, NOT all elements belong to `NE`!
    have hnot_orbit : ∀ x0 : ZMod L1, ∃ j : ℕ, x0 + (2 * j : ℕ) ∉ NE := by
      intro x0; by_contra hall; push Not at hall
      have hinc : ∀ j : ℕ, hi x0 + j ≤ hi (x0 + (2 * j : ℕ)) := by
        intro j; induction j with
        | zero => simp
        | succ j ih =>
          have h1 := hlt (x0 + (2 * j : ℕ)) (hall j) (by convert hall (j + 1) using 1; push_cast; ring)
          have h2 := hlohi (x0 + (2 * (j + 1) : ℕ)) (hall (j + 1))
          have hstep : x0 + (2 * j : ℕ) + 2 = x0 + (2 * (j + 1) : ℕ) := by push_cast; ring
          rw [hstep] at h1; omega
      have hwrap : x0 + (2 * L1 : ℕ) = x0 := by
        have : ((2 * L1 : ℕ) : ZMod L1) = 0 := by push_cast; rw [ZMod.natCast_self]; ring
        rw [this, add_zero]
      have hcontra := hinc L1; rw [hwrap] at hcontra; omega
    -- Next show: on a single `+2`-orbit of size `k >= 3`, if `e >= 1` elements are missing, then at least `2` transitions `(x, x+2)` fail!
    have htrans_of_miss : ∀ (Orb : Finset (ZMod L1)), 3 ≤ Orb.card →
        (∀ x ∈ Orb, x + 2 ∈ Orb) → (∃ z ∈ Orb, z ∉ NE) →
        ((Orb ∩ NE).filter fun x => x + 2 ∈ NE).card + 2 ≤ Orb.card := by
      intro Orb hOrb3 hOrb_cl ⟨z, hzOrb, hzN⟩
      -- Both `z` and `z - 2` fail `x ∈ NE ∧ x + 2 ∈ NE`! And `z ≠ z - 2` since `L1 >= 6` (`2 ≠ 0` in `ZMod L1`)!
      have hzm2_Orb : z - 2 ∈ Orb := by
        -- Since `Orb` is finite and closed under `+ 2` (bijection!), `+ 2` maps `Orb` onto `Orb`, so `z - 2 ∈ Orb`!
        have hbi : Orb.image (· + 2) = Orb :=
          Finset.eq_of_subset_of_card_le (fun y hy => by obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact hOrb_cl x hx)
            (by rw [Finset.card_image_of_injective Orb (add_left_injective _)])
        have hz_im : z ∈ Orb.image (· + 2) := hbi.symm ▸ hzOrb
        obtain ⟨w, hw, hweq⟩ := Finset.mem_image.mp hz_im
        have : w = z - 2 := by linear_combination hweq
        exact this ▸ hw
      have hne : z ≠ z - 2 := by
        intro h; have h20 : (2 : ZMod L1) = 0 := by linear_combination h
        have hv := congrArg ZMod.val h20; rw [zmod_val_two (by omega), ZMod.val_zero] at hv; omega
      have hsub : ((Orb ∩ NE).filter fun x => x + 2 ∈ NE) ⊆ Orb \ {z, z - 2} := by
        intro x hx; rw [Finset.mem_filter, Finset.mem_inter] at hx
        refine Finset.mem_sdiff.mpr ⟨hx.1.1, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (rfl | rfl)
        · exact hzN hx.1.2
        · exact hzN (by convert hx.2 using 1; ring)
      have hpair : ({z, z - 2} : Finset (ZMod L1)) ⊆ Orb := by
        intro w hw; simp at hw; rcases hw with rfl | rfl <;> assumption
      have hc := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset hpair, Finset.card_pair hne] at hc
      have : 2 ≤ Orb.card := by omega
      omega
    by_cases heven : L1 % 2 = 0
    · have hz0 : z0 = 2 := if_pos heven
      let O0 : Finset (ZMod L1) := Finset.univ.filter fun x => x.val % 2 = 0
      let O1 : Finset (ZMod L1) := Finset.univ.filter fun x => x.val % 2 = 1
      have hO0_cl : ∀ x ∈ O0, x + 2 ∈ O0 := by
        intro x hx; have hx' := (Finset.mem_filter.mp hx).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [ZMod.val_add, zmod_val_two (by omega)]
        have hlt := x.val_lt
        by_cases h : x.val + 2 < L1
        · rw [Nat.mod_eq_of_lt h]; omega
        · have hmod : (x.val + 2) % L1 = x.val + 2 - L1 := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hmod]; omega
      have hO1_cl : ∀ x ∈ O1, x + 2 ∈ O1 := by
        intro x hx; have hx' := (Finset.mem_filter.mp hx).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [ZMod.val_add, zmod_val_two (by omega)]
        have hlt := x.val_lt
        by_cases h : x.val + 2 < L1
        · rw [Nat.mod_eq_of_lt h]; omega
        · have hmod : (x.val + 2) % L1 = x.val + 2 - L1 := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hmod]; omega
      have hO0_card : O0.card = L1 / 2 := by
        rw [← Finset.card_range (L1 / 2)]
        refine Finset.card_bij (fun x _ => x.val / 2) ?_ ?_ ?_
        · intro x _; exact Finset.mem_range.mpr (by have := x.val_lt; omega)
        · intro x1 hx1 x2 hx2 heq
          have h1 := (Finset.mem_filter.mp hx1).2; have h2 := (Finset.mem_filter.mp hx2).2
          exact ZMod.val_injective L1 (by omega)
        · intro j hj; rw [Finset.mem_range] at hj
          refine ⟨((2 * j : ℕ) : ZMod L1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [ZMod.val_natCast_of_lt (by omega)]; omega
          · rw [ZMod.val_natCast_of_lt (by omega)]; omega
      have hO1_card : O1.card = L1 / 2 := by
        rw [← Finset.card_range (L1 / 2)]
        refine Finset.card_bij (fun x _ => x.val / 2) ?_ ?_ ?_
        · intro x _; exact Finset.mem_range.mpr (by have := x.val_lt; omega)
        · intro x1 hx1 x2 hx2 heq
          have h1 := (Finset.mem_filter.mp hx1).2; have h2 := (Finset.mem_filter.mp hx2).2
          exact ZMod.val_injective L1 (by omega)
        · intro j hj; rw [Finset.mem_range] at hj
          refine ⟨((2 * j + 1 : ℕ) : ZMod L1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · rw [ZMod.val_natCast_of_lt (by omega)]; omega
          · rw [ZMod.val_natCast_of_lt (by omega)]; omega
      obtain ⟨j0, hj0⟩ := hnot_orbit 0
      obtain ⟨j1, hj1⟩ := hnot_orbit 1
      have h0inO0 : (0 : ZMod L1) + (2 * j0 : ℕ) ∈ O0 := by
        have : ∀ k, (0 : ZMod L1) + (2 * k : ℕ) ∈ O0 := fun k => by
          induction k with
          | zero => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
          | succ k ih =>
            have : (0 : ZMod L1) + (2 * (k + 1) : ℕ) = ((0 : ZMod L1) + (2 * k : ℕ)) + 2 := by push_cast; ring
            rw [this]; exact hO0_cl _ ih
        exact this j0
      have h1inO1 : (1 : ZMod L1) + (2 * j1 : ℕ) ∈ O1 := by
        have : ∀ k, (1 : ZMod L1) + (2 * k : ℕ) ∈ O1 := fun k => by
          induction k with
          | zero => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Nat.mul_zero, Nat.cast_zero, add_zero, zmod_val_one (by omega)]⟩
          | succ k ih =>
            have : (1 : ZMod L1) + (2 * (k + 1) : ℕ) = ((1 : ZMod L1) + (2 * k : ℕ)) + 2 := by push_cast; ring
            rw [this]; exact hO1_cl _ ih
        exact this j1
      have hdisjO : Disjoint O0 O1 := by
        rw [Finset.disjoint_left]; intro x h0 h1; have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
      have hne01 : (0 : ZMod L1) + (2 * j0 : ℕ) ≠ (1 : ZMod L1) + (2 * j1 : ℕ) :=
        fun h => Finset.disjoint_left.mp hdisjO h0inO0 (h ▸ h1inO1)
      have hNE_miss : NE.card + 2 ≤ L1 := by
        have hsub : NE ⊆ Finset.univ \ {(0 : ZMod L1) + (2 * j0 : ℕ), (1 : ZMod L1) + (2 * j1 : ℕ)} := by
          intro x hx; refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl) <;> [exact hj0 hx; exact hj1 hx]
        have hc := Finset.card_le_card hsub
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card, Finset.card_pair hne01] at hc; omega
      have ht0 := htrans_of_miss O0 (by omega) hO0_cl ⟨_, h0inO0, hj0⟩
      have ht1 := htrans_of_miss O1 (by omega) hO1_cl ⟨_, h1inO1, hj1⟩
      have hsplit_tr : (NE.filter fun x => x + 2 ∈ NE) ⊆
          ((O0 ∩ NE).filter fun x => x + 2 ∈ NE) ∪ ((O1 ∩ NE).filter fun x => x + 2 ∈ NE) := by
        intro x hx; rw [Finset.mem_filter] at hx
        by_cases hp : x.val % 2 = 0
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, hx.1⟩, hx.2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hx.1⟩, hx.2⟩)
      have htr_le := le_trans (Finset.card_le_card hsplit_tr) (Finset.card_union_le _ _)
      rw [hz0]; omega
    · have hz0 : z0 = 1 := if_neg heven
      obtain ⟨j0, hj0⟩ := hnot_orbit 0
      have hNE_miss : NE.card + 1 ≤ L1 := by
        have hsub : NE ⊆ Finset.univ.erase ((0 : ZMod L1) + (2 * j0 : ℕ)) :=
          fun x hx => Finset.mem_erase.mpr ⟨fun h => hj0 (h ▸ hx), Finset.mem_univ _⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card] at hc; omega
      have ht := htrans_of_miss Finset.univ (by rw [Finset.card_univ, ZMod.card]; omega)
        (fun _ _ => Finset.mem_univ _) ⟨_, Finset.mem_univ _, hj0⟩
      rw [Finset.univ_inter, Finset.card_univ, ZMod.card] at ht
      rw [hz0]; omega
  -- Step 2: Apply `hcyc_miss` to `t`-diagonals and `s`-diagonals!
  let Dt (t : ZMod L1) : Finset (Fin H) := Finset.univ.filter fun i => (i, (i.val : ZMod L1) - t) ∈ E
  let Ds (s : ZMod L1) : Finset (Fin H) := Finset.univ.filter fun i => (i, s - (i.val : ZMod L1)) ∈ E
  let NEt : Finset (ZMod L1) := Finset.univ.filter fun t => (Dt t).Nonempty
  let NEs : Finset (ZMod L1) := Finset.univ.filter fun s => (Ds s).Nonempty
  let amin (t : ZMod L1) : ℕ := if h : (Dt t).Nonempty then ((Dt t).image Fin.val).min' (h.image _) else 0
  let amax (t : ZMod L1) : ℕ := if h : (Dt t).Nonempty then ((Dt t).image Fin.val).max' (h.image _) else 0
  let bmin (s : ZMod L1) : ℕ := if h : (Ds s).Nonempty then ((Ds s).image Fin.val).min' (h.image _) else 0
  let bmax (s : ZMod L1) : ℕ := if h : (Ds s).Nonempty then ((Ds s).image Fin.val).max' (h.image _) else 0
  have hNEt_miss := (hcyc_miss NEt amin amax
    (fun t ht => by
      have hne := (Finset.mem_filter.mp ht).2
      dsimp only [amin, amax]; rw [dif_pos hne, dif_pos hne]
      exact Finset.min'_le _ _ (Finset.max'_mem _ _))
    (fun t ht ht2 => by
      have hne1 := (Finset.mem_filter.mp ht).2; have hne2 := (Finset.mem_filter.mp ht2).2
      dsimp only [amin, amax]; rw [dif_pos hne1, dif_pos hne2]
      obtain ⟨i1, hi1, hmax_eq⟩ := Finset.mem_image.mp (Finset.max'_mem ((Dt t).image Fin.val) (hne1.image _))
      obtain ⟨i2, hi2, hmin_eq⟩ := Finset.mem_image.mp (Finset.min'_mem ((Dt (t + 2)).image Fin.val) (hne2.image _))
      rw [← hmax_eq, ← hmin_eq]
      exact hBt (i1, (i1.val : ZMod L1) - t) (Finset.mem_filter.mp hi1).2
        (i2, (i2.val : ZMod L1) - (t + 2)) (Finset.mem_filter.mp hi2).2 (by ring))).1
  have hNEs_tr := (hcyc_miss NEs bmin bmax
    (fun s hs => by
      have hne := (Finset.mem_filter.mp hs).2
      dsimp only [bmin, bmax]; rw [dif_pos hne, dif_pos hne]
      exact Finset.min'_le _ _ (Finset.max'_mem _ _))
    (fun s hs hs2 => by
      have hne1 := (Finset.mem_filter.mp hs).2; have hne2 := (Finset.mem_filter.mp hs2).2
      dsimp only [bmin, bmax]; rw [dif_pos hne1, dif_pos hne2]
      obtain ⟨i1, hi1, hmax_eq⟩ := Finset.mem_image.mp (Finset.max'_mem ((Ds s).image Fin.val) (hne1.image _))
      obtain ⟨i2, hi2, hmin_eq⟩ := Finset.mem_image.mp (Finset.min'_mem ((Ds (s + 2)).image Fin.val) (hne2.image _))
      rw [← hmax_eq, ← hmin_eq]
      exact hBs (i1, s - (i1.val : ZMod L1)) (Finset.mem_filter.mp hi1).2
        (i2, (s + 2) - (i2.val : ZMod L1)) (Finset.mem_filter.mp hi2).2 (by ring))).2
  -- Step 3: Doubleton count across ALL `(i0, t)` (`i0 ∈ Dt t` and `i0 + 1 ∈ Dt t`) is `<= (NEs.filter (· + 2 ∈ NEs)).card <= L1 - 2 * z0`!
  let Dbl : Finset (Fin H × ZMod L1) := Finset.univ.filter fun p =>
    p.1 ∈ Dt p.2 ∧ ∃ h : p.1.val + 1 < H, (⟨p.1.val + 1, h⟩ : Fin H) ∈ Dt p.2
  have hDbl_le : Dbl.card ≤ (NEs.filter fun s => s + 2 ∈ NEs).card := by
    refine Finset.card_le_card_of_injOn (fun p : Fin H × ZMod L1 => (2 * p.1.val : ZMod L1) - p.2) ?_ ?_
    · intro p hp; rw [Finset.mem_coe, Finset.mem_filter] at hp
      obtain ⟨hp1, hlt, hp2⟩ := hp.2
      have he1 : (p.1, (p.1.val : ZMod L1) - p.2) ∈ E := (Finset.mem_filter.mp hp1).2
      have he2 : (⟨p.1.val + 1, hlt⟩, ((p.1.val + 1 : ℕ) : ZMod L1) - p.2) ∈ E := (Finset.mem_filter.mp hp2).2
      set s0 : ZMod L1 := (2 * p.1.val : ZMod L1) - p.2
      have hs0_mem : p.1 ∈ Ds s0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by convert he1 using 2; dsimp only [s0]; ring⟩
      have hs2_mem : (⟨p.1.val + 1, hlt⟩ : Fin H) ∈ Ds (s0 + 2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by convert he2 using 2; dsimp only [s0]; push_cast; ring⟩
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p.1, hs0_mem⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨p.1.val + 1, hlt⟩, hs2_mem⟩⟩⟩)
    · intro p1 hp1 p2 hp2 heq
      rw [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
      obtain ⟨h1a, hlt1, h1b⟩ := hp1.2; obtain ⟨h2a, hlt2, h2b⟩ := hp2.2
      set s0 : ZMod L1 := (2 * p1.1.val : ZMod L1) - p1.2
      have he1a : (p1.1, (p1.1.val : ZMod L1) - p1.2) ∈ E := (Finset.mem_filter.mp h1a).2
      have he1b : (⟨p1.1.val + 1, hlt1⟩, ((p1.1.val + 1 : ℕ) : ZMod L1) - p1.2) ∈ E := (Finset.mem_filter.mp h1b).2
      have he2a : (p2.1, (p2.1.val : ZMod L1) - p2.2) ∈ E := (Finset.mem_filter.mp h2a).2
      have he2b : (⟨p2.1.val + 1, hlt2⟩, ((p2.1.val + 1 : ℕ) : ZMod L1) - p2.2) ∈ E := (Finset.mem_filter.mp h2b).2
      -- Rule B on `(s0, s0 + 2)` forces `p1.1.val < p2.1.val + 1` AND `p2.1.val < p1.1.val + 1`, hence `p1.1 = p2.1`!
      have hlt12 : p1.1.val < p2.1.val + 1 :=
        hBs _ he1a _ he2b (by push_cast; linear_combination -heq)
      have hlt21 : p2.1.val < p1.1.val + 1 :=
        hBs _ he2a _ he1b (by push_cast; linear_combination heq)
      have h1eq : p1.1 = p2.1 := Fin.ext (by omega)
      have h2eq : p1.2 = p2.2 := by
        have hv : (p1.1.val : ZMod L1) = (p2.1.val : ZMod L1) := congrArg (fun x : Fin H => (x.val : ZMod L1)) h1eq
        linear_combination -heq + 2 * hv
      exact Prod.ext h1eq h2eq
  -- Step 4: Per-`t` 2-shift identity! For EVERY `t ∈ NEt`,
  --   `2 * (Dt t).card <= |I_t^circ| + (b_max + 1) + (Dbl.filter (·.2 = t)).card`!
  -- Wait: WHY?! Let's check that super elementary 1D interval lemma:
  -- For ANY nonempty `A ⊆ Fin H` with `lo = min A <= hi = max A`,
  --   `2 * |A| <= (hi - lo + 2) + #{i ∈ A | i + 1 ∈ A}`!
  -- PROOF (3 LINES!!):
  --   Let `non_dbl = {i ∈ A | i + 1 ∉ A}` (`|non_dbl| = |A| - |dbl|`).
  --   Every `i ∈ A` has `i ∈ [lo, hi]`, and every `i ∈ non_dbl \ {hi}` has `i + 1 ∈ [lo, hi] \ A`!
  --   Wait: `{i + 1 | i ∈ non_dbl, i < hi}` is a subset of `[lo, hi] \ A` of size `|non_dbl| - 1` (since `hi ∈ non_dbl`)!
  --   So `|A| + (|non_dbl| - 1) <= hi - lo + 1`, i.e., `|A| + |A| - |dbl| - 1 <= hi - lo + 1`,
  --   i.e., **`2 * |A| <= (hi - lo + 2) + |dbl|`**!!
  -- **WHOA!! STOP EVERYTHING!! THAT'S A 5-LINE PROOF WITHOUT EVEN MENTIONING 2-ROW STRIPS `u ∈ {0, 1}`!!**
  have h1D_dbl : ∀ (A : Finset (Fin H)) (hAne : A.Nonempty),
      let lo := (A.image Fin.val).min' (hAne.image _)
      let hi := (A.image Fin.val).max' (hAne.image _)
      let dbl := A.filter fun i => ∃ h : i.val + 1 < H, (⟨i.val + 1, h⟩ : Fin H) ∈ A
      2 * A.card ≤ (hi - lo + 2) + dbl.card := by
    intro A hAne lo hi dbl
    let AV : Finset ℕ := A.image Fin.val
    have hAV_card : AV.card = A.card := Finset.card_image_of_injective A Fin.val_injective
    have hlo_mem : lo ∈ AV := Finset.min'_mem AV (hAne.image _)
    have hhi_mem : hi ∈ AV := Finset.max'_mem AV (hAne.image _)
    let ND : Finset ℕ := (AV.erase hi).filter fun x => x + 1 ∉ AV
    have hND_disj : Disjoint AV (ND.image (· + 1)) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz2
      exact (Finset.mem_filter.mp hx).2 hz1
    have hND_sub : AV ∪ ND.image (· + 1) ⊆ Finset.Icc lo hi := by
      intro z hz; rw [Finset.mem_Icc]
      rcases Finset.mem_union.mp hz with h | h
      · exact ⟨Finset.min'_le AV z h, Finset.le_max' AV z h⟩
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
        have hxe := (Finset.mem_filter.mp hx).1
        have hxA := Finset.mem_of_mem_erase hxe
        have hxne := Finset.ne_of_mem_erase hxe
        have hle : x ≤ hi := Finset.le_max' AV x hxA
        have hge : lo ≤ x := Finset.min'_le AV x hxA
        omega
    have hND_dbl : (AV.erase hi).card = ND.card + dbl.card := by
      have h1 : (AV.erase hi).card = ND.card + ((AV.erase hi).filter fun x => x + 1 ∈ AV).card := by
        have h := card_filter_split (AV.erase hi) (fun x => x + 1 ∈ AV)
        dsimp only [ND]; omega
      have h2 : ((AV.erase hi).filter fun x => x + 1 ∈ AV).card = dbl.card := by
        refine Finset.card_bij (fun x _ => if h : x < H then ⟨x, h⟩ else ⟨0, by omega⟩) ?_ ?_ ?_
        · intro x hx; rw [Finset.mem_filter] at hx
          obtain ⟨i, hiA, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hx.1)
          obtain ⟨j, hjA, hj_eq⟩ := Finset.mem_image.mp hx.2
          rw [dif_pos i.isLt]
          refine Finset.mem_filter.mpr ⟨hiA, by have := j.isLt; rw [← hj_eq]; exact j.isLt, ?_⟩
          convert hjA using 1; exact Fin.ext hj_eq.symm
        · intro x1 hx1 x2 hx2 heq
          obtain ⟨i1, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hx1).1)
          obtain ⟨i2, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hx2).1)
          rw [dif_pos i1.isLt, dif_pos i2.isLt] at heq; exact Fin.mk.inj heq
        · intro i hi; rw [Finset.mem_filter] at hi
          obtain ⟨hiA, hlt, hi1A⟩ := hi
          refine ⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_image.mpr ⟨i, hiA, rfl⟩⟩,
            Finset.mem_image.mpr ⟨⟨i.val + 1, hlt⟩, hi1A, rfl⟩⟩, by rw [dif_pos i.isLt]⟩
          intro heq; have hle : i.val + 1 ≤ hi := Finset.le_max' AV (i.val + 1) (Finset.mem_image.mpr ⟨⟨i.val + 1, hlt⟩, hi1A, rfl⟩); omega
      omega
    have hu := Finset.card_le_card hND_sub
    rw [Finset.card_union_of_disjoint hND_disj, Finset.card_image_of_injective ND (fun a b h => Nat.add_right_cancel h),
      Nat.card_Icc] at hu
    have herase : (AV.erase hi).card = AV.card - 1 := Finset.card_erase_of_mem hhi_mem
    have hpos : 1 ≤ AV.card := Finset.card_pos.mpr (hAne.image _)
    omega
  -- Step 5: Sum `2 * (Dt t).card` over `t ∈ NEt`!
  let Icirc (t : ZMod L1) : Finset (Fin H) :=
    if t ∈ NEt then Finset.univ.filter fun i => amin t ≤ i.val ∧ i.val + b_max ≤ amax t else ∅
  have hIcirc_card : ∀ t ∈ NEt, (amax t - amin t + 2) ≤ (Icirc t).card + (b_max + 1) := by
    intro t ht; dsimp only [Icirc]; rw [if_pos ht]
    have hne := (Finset.mem_filter.mp ht).2
    have hlo_le : amin t ≤ amax t := by
      dsimp only [amin, amax]; rw [dif_pos hne, dif_pos hne]; exact Finset.min'_le _ _ (Finset.max'_mem _ _)
    have hhi_lt : amax t < H := by
      dsimp only [amax]; rw [dif_pos hne]
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.max'_mem ((Dt t).image Fin.val) (hne.image _)); have := i.isLt; omega
    by_cases hspan : amin t + b_max ≤ amax t
    · have hbij : (Finset.univ.filter fun i : Fin H => amin t ≤ i.val ∧ i.val + b_max ≤ amax t).card =
          amax t - b_max - amin t + 1 := by
        have : (Finset.univ.filter fun i : Fin H => amin t ≤ i.val ∧ i.val + b_max ≤ amax t).card =
            (Finset.Icc (amin t) (amax t - b_max)).card := by
          refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
          · intro i hi; rw [Finset.mem_filter] at hi; exact Finset.mem_Icc.mpr (by omega)
          · intro i1 _ i2 _ h; exact Fin.ext h
          · intro x hx; rw [Finset.mem_Icc] at hx
            exact ⟨⟨x, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩, rfl⟩
        rw [this, Nat.card_Icc]; omega
      omega
    · omega
  have hsum_Icirc : ∑ t ∈ NEt, (Icirc t).card ≤ H * alphaF := by
    have hswap : ∑ t ∈ NEt, (Icirc t).card =
        ∑ i : Fin H, (NEt.filter fun t => i ∈ Icirc t).card := by
      have h1 : ∀ t, (Icirc t).card = ∑ i : Fin H, if i ∈ Icirc t then 1 else 0 := fun t => by
        rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_boole, Nat.cast_id]
    rw [hswap]
    have hle_each : ∀ i : Fin H, (NEt.filter fun t => i ∈ Icirc t).card ≤ alphaF := fun i => by
      refine le_trans (Finset.card_le_card ?_) (hAlpha i)
      intro t ht; rw [Finset.mem_filter] at ht
      have htNE := ht.1; have hne := (Finset.mem_filter.mp htNE).2
      have hiI := ht.2; dsimp only [Icirc] at hiI; rw [if_pos htNE, Finset.mem_filter] at hiI
      dsimp only [amin, amax] at hiI; rw [dif_pos hne, dif_pos hne] at hiI
      obtain ⟨i1, hi1, hmin_eq⟩ := Finset.mem_image.mp (Finset.min'_mem ((Dt t).image Fin.val) (hne.image _))
      obtain ⟨i2, hi2, hmax_eq⟩ := Finset.mem_image.mp (Finset.max'_mem ((Dt t).image Fin.val) (hne.image _))
      have hle1 : i1.val ≤ i.val := hmin_eq ▸ hiI.2.1
      have hle2 : i.val + b_max ≤ i2.val := hmax_eq ▸ hiI.2.2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨(i1, (i1.val : ZMod L1) - t), (Finset.mem_filter.mp hi1).2, by ring, hle1⟩,
        ⟨(i2, (i2.val : ZMod L1) - t), (Finset.mem_filter.mp hi2).2, by ring, hle2⟩⟩
    calc _ ≤ ∑ _i : Fin H, alphaF := Finset.sum_le_sum fun i _ => hle_each i
      _ = H * alphaF := by simp
  have hE_eq : E.card = ∑ t ∈ NEt, (Dt t).card := by
    have h1 : E.card = ∑ t : ZMod L1, (Dt t).card := by
      have hbi : E.card = ((Finset.univ : Finset (ZMod L1)).biUnion fun t =>
          (Dt t).image fun i => (i, (i.val : ZMod L1) - t)).card := by
        congr 1; ext ⟨i, p⟩; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Dt, Finset.mem_filter]
        exact ⟨fun h => ⟨(i.val : ZMod L1) - p, i, by convert h using 2; ring, Prod.ext rfl (by ring)⟩,
          fun ⟨t, i', hi', heq⟩ => by rw [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩; exact hi'⟩
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun t _ => Finset.card_image_of_injective _ (fun a b h => (Prod.mk.injEq _ _ _ _).mp h |>.1)
      · intro t1 _ t2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro z hz1 hz2
        obtain ⟨i1, _, rfl⟩ := Finset.mem_image.mp hz1
        obtain ⟨i2, _, heq⟩ := Finset.mem_image.mp hz2; rw [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, hp⟩; exact hne (by linear_combination hp)
    rw [h1, ← Finset.sum_subset (Finset.subset_univ NEt)]
    intro t _ ht; simp only [NEt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_nonempty_iff_eq_empty] at ht
    rw [ht, Finset.card_empty]
  have hDbl_sum : ∑ t ∈ NEt, ((Dt t).filter fun i => ∃ h : i.val + 1 < H, (⟨i.val + 1, h⟩ : Fin H) ∈ Dt t).card ≤ Dbl.card := by
    have h1 : ∑ t ∈ NEt, ((Dt t).filter fun i => ∃ h : i.val + 1 < H, (⟨i.val + 1, h⟩ : Fin H) ∈ Dt t).card =
        (NEt.biUnion fun t => ((Dt t).filter fun i => ∃ h : i.val + 1 < H, (⟨i.val + 1, h⟩ : Fin H) ∈ Dt t).image fun i => (i, t)).card := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun t _ => (Finset.card_image_of_injective _ (fun a b h => (Prod.mk.injEq _ _ _ _).mp h |>.1)).symm
      · intro t1 _ t2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro z hz1 hz2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hz1; obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hz2
        exact hne (congrArg Prod.snd heq).symm
    rw [h1]; refine Finset.card_le_card fun p hp => ?_
    obtain ⟨t, _, hz⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mp hi⟩
  have h2E : 2 * E.card ≤ (∑ t ∈ NEt, (Icirc t).card) + NEt.card * (b_max + 1) + Dbl.card := by
    rw [hE_eq, Finset.mul_sum]
    calc ∑ t ∈ NEt, 2 * (Dt t).card
        ≤ ∑ t ∈ NEt, ((Icirc t).card + (b_max + 1) +
            ((Dt t).filter fun i => ∃ h : i.val + 1 < H, (⟨i.val + 1, h⟩ : Fin H) ∈ Dt t).card) := by
          refine Finset.sum_le_sum fun t ht => ?_
          have hne := (Finset.mem_filter.mp ht).2
          have h1 := h1D_dbl (Dt t) hne
          have h2 := hIcirc_card t ht
          dsimp only [amin, amax] at h2; rw [dif_pos hne, dif_pos hne] at h2; omega
      _ = (∑ t ∈ NEt, (Icirc t).card) + (∑ _t ∈ NEt, (b_max + 1)) +
          (∑ t ∈ NEt, ((Dt t).filter fun i => ∃ h : i.val + 1 < H, (⟨i.val + 1, h⟩ : Fin H) ∈ Dt t).card) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ ≤ (∑ t ∈ NEt, (Icirc t).card) + NEt.card * (b_max + 1) + Dbl.card := by
          rw [Finset.sum_const, smul_eq_mul]; omega
  -- Combine: `NEt.card <= L1 - z0`, `Dbl.card <= L1 - 2 * z0`, `∑ |Icirc| <= H * alphaF`!
  have hmul : NEt.card * (b_max + 1) ≤ (L1 - z0) * (b_max + 1) := Nat.mul_le_mul_right _ (by omega)
  have hcalc : (L1 - z0) * (b_max + 1) + (L1 - 2 * z0) = (b_max + 2) * L1 - (b_max + 3) * z0 := by
    have hzL : 2 * z0 ≤ L1 := by dsimp only [z0]; split_ifs <;> omega
    zify [show z0 ≤ L1 by omega, hzL, show (b_max + 3) * z0 ≤ (b_max + 2) * L1 by nlinarith]
    ring
  have hDbl_bound : Dbl.card ≤ L1 - 2 * z0 := by omega
  have hsub_ok : (b_max + 3) * z0 ≤ (b_max + 2) * L1 := by
    have hzL : 2 * z0 ≤ L1 := by dsimp only [z0]; split_ifs <;> omega
    nlinarith
  calc 2 * E.card
      ≤ (∑ t ∈ NEt, (Icirc t).card) + NEt.card * (b_max + 1) + Dbl.card := h2E
    _ ≤ H * alphaF + (L1 - z0) * (b_max + 1) + (L1 - 2 * z0) := by linarith
    _ = H * alphaF + ((L1 - z0) * (b_max + 1) + (L1 - 2 * z0)) := by ring
    _ = H * alphaF + ((b_max + 2) * L1 - (b_max + 3) * z0) := by rw [hcalc]
    _ = H * alphaF + (b_max + 2) * L1 - (b_max + 3) * z0 := by omega

private lemma zmod_forb23_le {L : ℕ} [NeZero L] (hL : 7 ≤ L) (S : Finset (ZMod L))
    (h2 : ∀ x ∈ S, x + 2 ∉ S) (h3 : ∀ x ∈ S, x + 3 ∉ S) : S.card ≤ (2 * L) / 5 := by
  obtain ⟨k, hk⟩ : ∃ k, L = k + 2 := ⟨L - 2, by omega⟩
  subst hk
  have hb := zmod_forb_d_ge2_sharp (m := k) (d := 2) (by omega) le_rfl S (fun x hx t ht1 ht2 => by
    rcases (show t = 2 ∨ t = 3 by omega) with rfl | rfl
    · simpa using h2 x hx
    · simpa using h3 x hx)
  split_ifs at hb <;> omega

/-- Part 4 of `CrossAndChordEngines`: Theorem H3-2 Doubleton Cylinder 2-Row Cross-Cycle Bound (`1 <= d1 < d2`). -/
private theorem engine_cross_H3_2 :
    ∀ (m d1 d2 : ℕ) (_hm : 5 ≤ m) (_hd1 : 1 ≤ d1) (_hd12 : d1 < d2),
      let L1 := m + d1
      let L2 := m + d2
      let H := L1 - d1 - 1
      4 < H →
      ∀ G : SimpleGraph (Fin (L1 + L2) ⊕ Fin (L1 + L2)),
        (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
        (∀ i : Fin L1, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) →
        (∀ i : Fin L1, G.Adj (Sum.inr ⟨i.val, by omega⟩)
          (Sum.inl ⟨(i.val + 1) % L1, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L1); omega⟩)) →
        (∀ i : Fin L2, G.Adj (Sum.inl ⟨L1 + i.val, by omega⟩) (Sum.inr ⟨L1 + i.val, by omega⟩)) →
        (∀ i : Fin L2, G.Adj (Sum.inr ⟨L1 + i.val, by omega⟩)
          (Sum.inl ⟨L1 + (i.val + 1) % L2, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L2); omega⟩)) →
        (∀ k : ℕ, m ≤ k → k < L1 → ¬ (cycleGraph (2 * k) ⊑ G)) →
        let z0 := if L1 % 2 = 0 then 2 else 1
        let e12 := (Finset.univ.filter fun p : Fin (L1 + L2) × Fin (L1 + L2) =>
          ((p.1.val < L1 ∧ L1 ≤ p.2.val) ∨ (L1 ≤ p.1.val ∧ p.2.val < L1)) ∧
            G.Adj (Sum.inl p.1) (Sum.inr p.2)).card
        e12 ≤ 2 * ((L2 * ((H * dCSharp m d1 + 2 * L1 - 3 * z0) / 2)) / H) ∧
        (d1 = 1 → d2 = 2 → 3 ≤ H - 1 →
          e12 ≤ 2 * ((L2 * ((H * ((2 * L1) / 5) + 5 * L1 - 6 * z0) / 2)) / H)) ∧
        (d1 = 1 → d2 = 3 → 4 ≤ H - 1 →
          let ac24 := if L1 % 2 = 0 then 2 * (L1 / 6) else L1 / 3
          e12 ≤ 2 * ((L2 * ((H * ac24 + 6 * L1 - 7 * z0) / 2)) / H)) := by
  intro m d1 d2 hm hd1 hd12 L1 L2 H hH4 G _ h1a h1b h2a h2b hno z0 e12
  haveI : NeZero L1 := ⟨by omega⟩
  have hH_eq : H = m - 1 := by omega
  have hH_le_L2 : H ≤ L2 := by omega
  -- Helper: given ANY `(b_max, alphaF)` such that every cyclic window of height `H` satisfies `hAlpha`,
  -- averaging over all `L2` cyclic shifts gives `e12 <= 2 * ((L2 * ((H * alphaF + (b_max + 2) * L1 - (b_max + 3) * z0) / 2)) / H)`!
  have havg : ∀ (b_max alphaF : ℕ),
      (∀ (G' : SimpleGraph (Fin (L1 + L2) ⊕ Fin (L1 + L2))),
        (∀ i : Fin L1, G'.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) →
        (∀ i : Fin L1, G'.Adj (Sum.inr ⟨i.val, by omega⟩)
          (Sum.inl ⟨(i.val + 1) % L1, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L1); omega⟩)) →
        (∀ i : Fin L2, G'.Adj (Sum.inl ⟨L1 + i.val, by omega⟩) (Sum.inr ⟨L1 + i.val, by omega⟩)) →
        (∀ i : Fin L2, G'.Adj (Sum.inr ⟨L1 + i.val, by omega⟩)
          (Sum.inl ⟨L1 + (i.val + 1) % L2, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L2); omega⟩)) →
        (∀ k : ℕ, m ≤ k → k < L1 → ¬ (cycleGraph (2 * k) ⊑ G')) →
        ∀ (shift : Fin L2),
          let E : Finset (Fin H × ZMod L1) := Finset.univ.filter fun q =>
            G'.Adj (Sum.inl ⟨L1 + (shift.val + q.1.val) % L2, by have := Nat.mod_lt (shift.val + q.1.val) (by omega : 0 < L2); omega⟩)
              (Sum.inr ⟨q.2.val, by have := q.2.val_lt; omega⟩)
          (∀ i : Fin H,
            (Finset.univ.filter fun t : ZMod L1 =>
              (∃ p1 ∈ E, ((p1.1.val : ZMod L1) - p1.2) = t ∧ p1.1.val ≤ i.val) ∧
              (∃ p2 ∈ E, ((p2.1.val : ZMod L1) - p2.2) = t ∧ i.val + b_max ≤ p2.1.val)).card ≤ alphaF)) →
      e12 ≤ 2 * ((L2 * ((H * alphaF + (b_max + 2) * L1 - (b_max + 3) * z0) / 2)) / H) := by
    intro b_max alphaF hA
    refine cross_dual_double (by omega) (by omega) G h1a h1b h2a h2b _ ?_
    intro G' h1a' h1b' h2a' h2b' hsub
    have hno' : ∀ k : ℕ, m ≤ k → k < L1 → ¬ (cycleGraph (2 * k) ⊑ G') := fun k h1 h2 hc => hno k h1 h2 (hsub _ hc)
    -- Bound every window `E(shift)` using `doubleton_cylinder_window`!
    let Ew (shift : Fin L2) : Finset (Fin H × ZMod L1) := Finset.univ.filter fun q =>
      G'.Adj (Sum.inl ⟨L1 + (shift.val + q.1.val) % L2, by have := Nat.mod_lt (shift.val + q.1.val) (by omega : 0 < L2); omega⟩)
        (Sum.inr ⟨q.2.val, by have := q.2.val_lt; omega⟩)
    -- Helper: Rule B on `t`-diagonals (`a ∈ [2, d1 + 1]`) and `s`-diagonals (`a = 2`) for ANY `shift`!
    have hRuleB_t : ∀ (shift : Fin L2) (p1 p2 : Fin H × ZMod L1) (a : ℕ), 2 ≤ a → a ≤ d1 + 1 →
        p1 ∈ Ew shift → p2 ∈ Ew shift →
        ((p2.1.val : ZMod L1) - p2.2) = ((p1.1.val : ZMod L1) - p1.2) + (a : ZMod L1) → p1.1.val < p2.1.val := by
      intro shift p1 p2 a ha1 ha2 hp1 hp2 hteq
      by_contra hle; push Not at hle
      have he1 := (Finset.mem_filter.mp hp1).2; have he2 := (Finset.mem_filter.mp hp2).2
      set x1 : Fin L2 := ⟨(shift.val + p1.1.val) % L2, Nat.mod_lt _ (by omega)⟩
      set x2 : Fin L2 := ⟨(shift.val + p2.1.val) % L2, Nat.mod_lt _ (by omega)⟩
      set y1 : Fin L1 := ⟨p1.2.val, p1.2.val_lt⟩
      set y2 : Fin L1 := ⟨p2.2.val, p2.2.val_lt⟩
      -- `dx = p1.1 - p2.1 ∈ [0, H - 1]`, `p1.2 - p2.2 = dx + a (mod L1)` with `2 <= dx + a <= L1 - 1`!
      -- Apply `two_cross_edges_cycle` on `(x2, y2)` and `(x1, y1)` with `cw2 = true` (len `dx`) and `cw1 = false` (len `L1 - (dx + a)`):
      -- Cycle len = `2 * (dx + (L1 - (dx + a)) + 1) = 2 * (L1 + 1 - a)` with `m <= L1 + 1 - a < L1`!
      have hdx : (x1.val + L2 - x2.val) % L2 = p1.1.val - p2.1.val := by
        haveI : NeZero L2 := ⟨by omega⟩
        have hc : ((x1.val + L2 - x2.val : ℕ) : ZMod L2) = ((p1.1.val - p2.1.val : ℕ) : ZMod L2) := by
          rw [Nat.cast_sub (by have := x2.isLt; omega), Nat.cast_add, ZMod.natCast_self]
          dsimp only [x1, x2]; rw [ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_sub hle]; push_cast; ring
        have hv := congrArg ZMod.val hc
        rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt (by have := p1.1.isLt; omega)] at hv
      have hdy : (y2.val + L1 - y1.val) % L1 = L1 - ((p1.1.val - p2.1.val) + a) := by
        have hc : ((y2.val + L1 - y1.val : ℕ) : ZMod L1) = ((L1 - ((p1.1.val - p2.1.val) + a) : ℕ) : ZMod L1) := by
          have hy1 : (y1.val : ZMod L1) = p1.2 := ZMod.natCast_zmod_val p1.2
          have hy2 : (y2.val : ZMod L1) = p2.2 := ZMod.natCast_zmod_val p2.2
          have hsub_le : (p1.1.val - p2.1.val) + a ≤ L1 := by have := p1.1.isLt; omega
          rw [Nat.cast_sub (by have := y1.isLt; omega), Nat.cast_add, ZMod.natCast_self, hy1, hy2,
            Nat.cast_sub hsub_le, ZMod.natCast_self, Nat.cast_add, Nat.cast_sub hle]
          linear_combination -hteq
        have hv := congrArg ZMod.val hc
        rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt (by omega)] at hv
      have hcyc := two_cross_edges_cycle (by omega) (by omega) G' h1a' h1b' h2a' h2b' x2 x1 y2 y1 he2 he1 true false
      dsimp only at hcyc; rw [if_pos rfl, if_neg (by decide), hdx, hdy] at hcyc
      have hlen_eq : p1.1.val - p2.1.val + (L1 - (p1.1.val - p2.1.val + a)) + 1 = L1 + 1 - a := by have := p1.1.isLt; omega
      rw [hlen_eq] at hcyc
      exact hno' (L1 + 1 - a) (by omega) (by omega) (hcyc (by omega))
    have hRuleB_s : ∀ (shift : Fin L2) (p1 p2 : Fin H × ZMod L1),
        p1 ∈ Ew shift → p2 ∈ Ew shift →
        ((p2.1.val : ZMod L1) + p2.2) = ((p1.1.val : ZMod L1) + p1.2) + 2 → p1.1.val < p2.1.val := by
      intro shift p1 p2 hp1 hp2 hseq
      by_contra hle; push Not at hle
      have he1 := (Finset.mem_filter.mp hp1).2; have he2 := (Finset.mem_filter.mp hp2).2
      set x1 : Fin L2 := ⟨(shift.val + p1.1.val) % L2, Nat.mod_lt _ (by omega)⟩
      set x2 : Fin L2 := ⟨(shift.val + p2.1.val) % L2, Nat.mod_lt _ (by omega)⟩
      set y1 : Fin L1 := ⟨p1.2.val, p1.2.val_lt⟩
      set y2 : Fin L1 := ⟨p2.2.val, p2.2.val_lt⟩
      have hdx : (x1.val + L2 - x2.val) % L2 = p1.1.val - p2.1.val := by
        haveI : NeZero L2 := ⟨by omega⟩
        have hc : ((x1.val + L2 - x2.val : ℕ) : ZMod L2) = ((p1.1.val - p2.1.val : ℕ) : ZMod L2) := by
          rw [Nat.cast_sub (by have := x2.isLt; omega), Nat.cast_add, ZMod.natCast_self]
          dsimp only [x1, x2]; rw [ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_sub hle]; push_cast; ring
        have hv := congrArg ZMod.val hc
        rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt (by have := p1.1.isLt; omega)] at hv
      -- Here `p2.2 - p1.2 = (p1.1 - p2.1) + 2 = dx + 2`, so `y1 - y2 = L1 - (dx + 2)` (`cw1 = true`)!
      have hdy : (y1.val + L1 - y2.val) % L1 = L1 - ((p1.1.val - p2.1.val) + 2) := by
        have hc : ((y1.val + L1 - y2.val : ℕ) : ZMod L1) = ((L1 - ((p1.1.val - p2.1.val) + 2) : ℕ) : ZMod L1) := by
          have hy1 : (y1.val : ZMod L1) = p1.2 := ZMod.natCast_zmod_val p1.2
          have hy2 : (y2.val : ZMod L1) = p2.2 := ZMod.natCast_zmod_val p2.2
          have hsub_le : (p1.1.val - p2.1.val) + 2 ≤ L1 := by have := p1.1.isLt; omega
          rw [Nat.cast_sub (by have := y2.isLt; omega), Nat.cast_add, ZMod.natCast_self, hy1, hy2,
            Nat.cast_sub hsub_le, ZMod.natCast_self, Nat.cast_add, Nat.cast_sub hle]
          push_cast; linear_combination -hseq
        have hv := congrArg ZMod.val hc
        rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt (by omega)] at hv
      have hcyc := two_cross_edges_cycle (by omega) (by omega) G' h1a' h1b' h2a' h2b' x2 x1 y2 y1 he2 he1 true true
      dsimp only at hcyc; rw [if_pos rfl, if_pos rfl, hdx, hdy] at hcyc
      have hlen_eq : p1.1.val - p2.1.val + (L1 - (p1.1.val - p2.1.val + 2)) + 1 = L1 - 1 := by have := p1.1.isLt; omega
      rw [hlen_eq] at hcyc
      exact hno' (L1 - 1) (by omega) (by omega) (hcyc (by omega))
    have hwin_le : ∀ shift : Fin L2, (Ew shift).card ≤ (H * alphaF + (b_max + 2) * L1 - (b_max + 3) * z0) / 2 := fun shift => by
      have h2 := doubleton_cylinder_window (by omega) hH4 (Ew shift)
        (fun p1 hp1 p2 hp2 h => hRuleB_t shift p1 p2 2 le_rfl (by omega) hp1 hp2 (by simpa using h))
        (fun p1 hp1 p2 hp2 h => hRuleB_s shift p1 p2 hp1 hp2 h)
        (hA G' h1a' h1b' h2a' h2b' hno' shift)
      dsimp only [z0] at h2 ⊢; omega
    -- Double-count `∑ shift : Fin L2, (Ew shift).card = H * |E1|`!
    let E1 := Finset.univ.filter fun p : Fin L2 × Fin L1 =>
      G'.Adj (Sum.inl ⟨L1 + p.1.val, by omega⟩) (Sum.inr ⟨p.2.val, by omega⟩)
    have hdouble : H * E1.card = ∑ shift : Fin L2, (Ew shift).card := by
      have h1 : ∑ shift : Fin L2, (Ew shift).card =
          ∑ p : Fin H × ZMod L1, (Finset.univ.filter fun shift : Fin L2 => p ∈ Ew shift).card := by
        have h0 : ∀ s : Fin L2, (Ew s).card = ∑ p : Fin H × ZMod L1, if p ∈ Ew s then 1 else 0 := fun s => by
          rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
        simp_rw [h0]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_boole, Nat.cast_id]
      rw [h1, Fintype.sum_prod_type]
      have hinner : ∀ i : Fin H, (∑ y : ZMod L1, (Finset.univ.filter fun shift : Fin L2 => (i, y) ∈ Ew shift).card) = E1.card := by
        intro i
        have hbi : (Finset.univ.biUnion fun y : ZMod L1 =>
            (Finset.univ.filter fun shift : Fin L2 => (i, y) ∈ Ew shift).image fun shift =>
              ((⟨(shift.val + i.val) % L2, Nat.mod_lt _ (by omega)⟩ : Fin L2), (⟨y.val, y.val_lt⟩ : Fin L1))).card = E1.card := by
          congr 1; ext ⟨x, y⟩
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_filter, Ew, E1]
          constructor
          · rintro ⟨yz, shift, hadj, heq⟩; rw [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩; exact hadj
          · intro hadj
            refine ⟨(y.val : ZMod L1), ⟨(x.val + L2 - i.val) % L2, Nat.mod_lt _ (by omega)⟩, ?_, ?_⟩
            · have hx_eq : ((x.val + L2 - i.val) % L2 + i.val) % L2 = x.val := by
                simp only [Nat.mod_add_mod, Nat.add_mod_mod]
                have : x.val + L2 - i.val + i.val = L2 + x.val := by have := i.isLt; omega
                rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt x.isLt]
              have hy_eq : ((y.val : ZMod L1)).val = y.val := ZMod.val_natCast_of_lt y.isLt
              convert hadj using 2 <;> (apply Fin.ext; dsimp; omega)
            · apply Prod.ext
              · apply Fin.ext; dsimp
                simp only [Nat.mod_add_mod, Nat.add_mod_mod]
                have : x.val + L2 - i.val + i.val = L2 + x.val := by have := i.isLt; omega
                rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt x.isLt]
              · apply Fin.ext; dsimp; exact ZMod.val_natCast_of_lt y.isLt
        rw [← hbi, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun y _ => (Finset.card_image_of_injOn fun s1 _ s2 _ h => ?_).symm
          have h1 := Fin.mk.inj (congrArg Prod.fst h)
          dsimp only at h1
          haveI : NeZero L2 := ⟨by omega⟩
          have hc : ((s1.val + i.val : ℕ) : ZMod L2) = ((s2.val + i.val : ℕ) : ZMod L2) := by
            rw [← ZMod.natCast_mod (s1.val + i.val) L2, h1, ZMod.natCast_mod]
          push_cast at hc; have hs : (s1.val : ZMod L2) = (s2.val : ZMod L2) := by linear_combination hc
          have hv := congrArg ZMod.val hs
          rw [ZMod.val_natCast_of_lt s1.isLt, ZMod.val_natCast_of_lt s2.isLt] at hv; exact Fin.ext hv
        · intro y1 _ y2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro z hz1 hz2
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hz1; obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hz2
          exact hne (ZMod.val_injective L1 (Fin.mk.inj (congrArg Prod.snd heq)).symm)
      simp_rw [hinner]; simp
    have hsum_le : ∑ shift : Fin L2, (Ew shift).card ≤
        L2 * ((H * alphaF + (b_max + 2) * L1 - (b_max + 3) * z0) / 2) := by
      calc _ ≤ ∑ _shift : Fin L2, ((H * alphaF + (b_max + 2) * L1 - (b_max + 3) * z0) / 2) :=
              Finset.sum_le_sum fun s _ => hwin_le s
        _ = L2 * _ := by simp
    have : E1.card * H ≤ L2 * ((H * alphaF + (b_max + 2) * L1 - (b_max + 3) * z0) / 2) := by
      rw [Nat.mul_comm, hdouble]; exact hsum_le
    exact (Nat.le_div_iff_mul_le (by omega : 0 < H)).mpr this
  -- Helper: Rule B and Rule A forbid shifts on `A_i^circ`!
  have hAi_forbB : ∀ (G' : SimpleGraph (Fin (L1 + L2) ⊕ Fin (L1 + L2))),
      (∀ i : Fin L1, G'.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) →
      (∀ i : Fin L1, G'.Adj (Sum.inr ⟨i.val, by omega⟩)
        (Sum.inl ⟨(i.val + 1) % L1, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L1); omega⟩)) →
      (∀ i : Fin L2, G'.Adj (Sum.inl ⟨L1 + i.val, by omega⟩) (Sum.inr ⟨L1 + i.val, by omega⟩)) →
      (∀ i : Fin L2, G'.Adj (Sum.inr ⟨L1 + i.val, by omega⟩)
        (Sum.inl ⟨L1 + (i.val + 1) % L2, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L2); omega⟩)) →
      (∀ k : ℕ, m ≤ k → k < L1 → ¬ (cycleGraph (2 * k) ⊑ G')) →
      ∀ (shift : Fin L2) (b_max : ℕ) (i : Fin H),
      let E : Finset (Fin H × ZMod L1) := Finset.univ.filter fun q =>
        G'.Adj (Sum.inl ⟨L1 + (shift.val + q.1.val) % L2, by have := Nat.mod_lt (shift.val + q.1.val) (by omega : 0 < L2); omega⟩)
          (Sum.inr ⟨q.2.val, by have := q.2.val_lt; omega⟩)
      let Ai := Finset.univ.filter fun t : ZMod L1 =>
        (∃ p1 ∈ E, ((p1.1.val : ZMod L1) - p1.2) = t ∧ p1.1.val ≤ i.val) ∧
        (∃ p2 ∈ E, ((p2.1.val : ZMod L1) - p2.2) = t ∧ i.val + b_max ≤ p2.1.val)
      (∀ t ∈ Ai, ∀ a : ℕ, 2 ≤ a → a ≤ d1 + 1 → t + (a : ZMod L1) ∉ Ai) ∧
      (∀ t ∈ Ai, ∀ b : ℕ, (d2 - d1) + 2 ≤ b → b ≤ d2 + 1 → b ≤ b_max → t + (b : ZMod L1) ∉ Ai) := by
    intro G' h1a' h1b' h2a' h2b' hno' shift b_max i E Ai
    constructor
    · intro t ht a ha1 ha2 hta
      obtain ⟨_, ⟨p2, hp2E, htp2, hge2⟩⟩ := (Finset.mem_filter.mp ht).2
      obtain ⟨⟨p1, hp1E, htp1, hle1⟩, _⟩ := (Finset.mem_filter.mp hta).2
      -- `p1.1.val <= i.val <= p2.1.val`, `t(p1) = t(p2) + a`, contradicts Rule B!
      have he1 := (Finset.mem_filter.mp hp1E).2; have he2 := (Finset.mem_filter.mp hp2E).2
      set x1 : Fin L2 := ⟨(shift.val + p1.1.val) % L2, Nat.mod_lt _ (by omega)⟩
      set x2 : Fin L2 := ⟨(shift.val + p2.1.val) % L2, Nat.mod_lt _ (by omega)⟩
      set y1 : Fin L1 := ⟨p1.2.val, p1.2.val_lt⟩; set y2 : Fin L1 := ⟨p2.2.val, p2.2.val_lt⟩
      have hle : p1.1.val ≤ p2.1.val := by omega
      have hdx : (x2.val + L2 - x1.val) % L2 = p2.1.val - p1.1.val := by
        haveI : NeZero L2 := ⟨by omega⟩
        have hc : ((x2.val + L2 - x1.val : ℕ) : ZMod L2) = ((p2.1.val - p1.1.val : ℕ) : ZMod L2) := by
          rw [Nat.cast_sub (by have := x1.isLt; omega), Nat.cast_add, ZMod.natCast_self]
          dsimp only [x1, x2]; rw [ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_sub hle]; push_cast; ring
        have hv := congrArg ZMod.val hc
        rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt (by have := p2.1.isLt; omega)] at hv
      have hdy : (y1.val + L1 - y2.val) % L1 = L1 - ((p2.1.val - p1.1.val) + a) := by
        have hc : ((y1.val + L1 - y2.val : ℕ) : ZMod L1) = ((L1 - ((p2.1.val - p1.1.val) + a) : ℕ) : ZMod L1) := by
          have hy1 : (y1.val : ZMod L1) = p1.2 := ZMod.natCast_zmod_val p1.2
          have hy2 : (y2.val : ZMod L1) = p2.2 := ZMod.natCast_zmod_val p2.2
          have hsub_le : (p2.1.val - p1.1.val) + a ≤ L1 := by have := p2.1.isLt; omega
          rw [Nat.cast_sub (by have := y2.isLt; omega), Nat.cast_add, ZMod.natCast_self, hy1, hy2,
            Nat.cast_sub hsub_le, ZMod.natCast_self, Nat.cast_add, Nat.cast_sub hle]
          linear_combination htp2 - htp1
        have hv := congrArg ZMod.val hc
        rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt (by omega)] at hv
      have hcyc := two_cross_edges_cycle (by omega) (by omega) G' h1a' h1b' h2a' h2b' x1 x2 y1 y2 he1 he2 true false
      dsimp only at hcyc; rw [if_pos rfl, if_neg (by decide), hdx, hdy] at hcyc
      have hlen_eq : p2.1.val - p1.1.val + (L1 - (p2.1.val - p1.1.val + a)) + 1 = L1 + 1 - a := by have := p2.1.isLt; omega
      rw [hlen_eq] at hcyc; exact hno' (L1 + 1 - a) (by omega) (by omega) (hcyc (by omega))
    · intro t ht b hb1 hb2 hbm htb
      -- Rule A: `p1` on `t` has `p1.1 <= i`, `p2` on `t + b` has `p2.1 >= i + b_max >= p1.1 + b`!
      -- Use LONG arc on `C_2` (`L2 - dx`, `cw2 = false`) + SHORT arc on `C_1` (`dx - b`, `cw1 = true`)!
      -- Cycle len = `2 * ((L2 - dx) + (dx - b) + 1) = 2 * (L2 + 1 - b)` with `m <= L2 + 1 - b < L1`!
      obtain ⟨⟨p1, hp1E, htp1, hle1⟩, _⟩ := (Finset.mem_filter.mp ht).2
      obtain ⟨_, ⟨p2, hp2E, htp2, hge2⟩⟩ := (Finset.mem_filter.mp htb).2
      have he1 := (Finset.mem_filter.mp hp1E).2; have he2 := (Finset.mem_filter.mp hp2E).2
      set x1 : Fin L2 := ⟨(shift.val + p1.1.val) % L2, Nat.mod_lt _ (by omega)⟩
      set x2 : Fin L2 := ⟨(shift.val + p2.1.val) % L2, Nat.mod_lt _ (by omega)⟩
      set y1 : Fin L1 := ⟨p1.2.val, p1.2.val_lt⟩; set y2 : Fin L1 := ⟨p2.2.val, p2.2.val_lt⟩
      have hdx_ge : b ≤ p2.1.val - p1.1.val := by omega
      have hdx_lt : p2.1.val - p1.1.val < L2 := by have := p2.1.isLt; omega
      have hdx_ccw : (x1.val + L2 - x2.val) % L2 = L2 - (p2.1.val - p1.1.val) := by
        haveI : NeZero L2 := ⟨by omega⟩
        have hc : ((x1.val + L2 - x2.val : ℕ) : ZMod L2) = ((L2 - (p2.1.val - p1.1.val) : ℕ) : ZMod L2) := by
          rw [Nat.cast_sub (by have := x2.isLt; omega), Nat.cast_add, ZMod.natCast_self]
          dsimp only [x1, x2]; rw [ZMod.natCast_mod, ZMod.natCast_mod,
            Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_sub (by omega)]; push_cast; ring
        have hv := congrArg ZMod.val hc
        rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt (by omega)] at hv
      have hdy_cw : (y2.val + L1 - y1.val) % L1 = (p2.1.val - p1.1.val) - b := by
        have hc : ((y2.val + L1 - y1.val : ℕ) : ZMod L1) = (((p2.1.val - p1.1.val) - b : ℕ) : ZMod L1) := by
          have hy1 : (y1.val : ZMod L1) = p1.2 := ZMod.natCast_zmod_val p1.2
          have hy2 : (y2.val : ZMod L1) = p2.2 := ZMod.natCast_zmod_val p2.2
          rw [Nat.cast_sub (by have := y1.isLt; omega), Nat.cast_add, ZMod.natCast_self, hy1, hy2,
            Nat.cast_sub hdx_ge, Nat.cast_sub (by omega)]
          linear_combination htp1 - htp2
        have hv := congrArg ZMod.val hc
        rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt (by have := p2.1.isLt; omega)] at hv
      have hcyc := two_cross_edges_cycle (by omega) (by omega) G' h1a' h1b' h2a' h2b' x1 x2 y1 y2 he1 he2 false true
      dsimp only at hcyc; rw [if_neg (by decide), if_pos rfl, hdx_ccw, hdy_cw] at hcyc
      have hlen_eq : L2 - (p2.1.val - p1.1.val) + (p2.1.val - p1.1.val - b) + 1 = L2 + 1 - b := by omega
      rw [hlen_eq] at hcyc; exact hno' (L2 + 1 - b) (by omega) (by omega) (hcyc (by omega))
  refine ⟨?_, ?_, ?_⟩
  · -- Bound 1: `b_max = 0`, `F = {2..d1+1}`, `alphaF = dCSharp m d1`!
    exact havg 0 (dCSharp m d1)
      (fun G' h1a' h1b' h2a' h2b' hno' shift i =>
        engine_dCSharp m d1 hm hd1 _ (hAi_forbB G' h1a' h1b' h2a' h2b' hno' shift 0 i).1)
  · -- Bound 2: `d1 = 1, d2 = 2, b_max = 3`, `F = {2, 3}`, `alphaF = (2 * L1) / 5`!
    intro hd1_1 hd2_2 _
    subst hd1_1; subst hd2_2
    exact havg 3 ((2 * L1) / 5) (fun G' h1a' h1b' h2a' h2b' hno' shift i =>
      let hf := hAi_forbB G' h1a' h1b' h2a' h2b' hno' shift 3 i
      zmod_forb23_le (by dsimp only [H, L1] at hH4; omega) _
        (fun x hx => by simpa using hf.1 x hx 2 le_rfl (by omega))
        (fun x hx => by simpa using hf.2 x hx 3 (by omega) (by omega) le_rfl))
  · -- Bound 3: `d1 = 1, d2 = 3, b_max = 4`, `F = {2, 4}`, `alphaF = ac24`!
    intro hd1_1 hd2_3 _
    subst hd1_1; subst hd2_3
    exact havg 4 (if L1 % 2 = 0 then 2 * (L1 / 6) else L1 / 3)
      (fun G' h1a' h1b' h2a' h2b' hno' shift i =>
        let hf := hAi_forbB G' h1a' h1b' h2a' h2b' hno' shift 4 i
        zmod_forb24_sharp (by omega) _
          (fun x hx => by simpa using hf.1 x hx 2 le_rfl (by omega))
          (fun x hx => by simpa using hf.2 x hx 4 (by omega) (by omega) le_rfl))

/-- Helper for `H3-1` and `H4-1C'`: equal-length heavy diagonal kills shifts `+2..+(d+1)`! -/
private lemma equal_heavy_diag_kills {m d : ℕ} (hm : 5 ≤ m) (hd : 1 ≤ d)
    (G : SimpleGraph (Fin ((m + d) + (m + d)) ⊕ Fin ((m + d) + (m + d))))
    (h1a : ∀ i : Fin (m + d), G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩))
    (h1b : ∀ i : Fin (m + d), G.Adj (Sum.inr ⟨i.val, by omega⟩)
      (Sum.inl ⟨(i.val + 1) % (m + d), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m + d); omega⟩))
    (h2a : ∀ i : Fin (m + d), G.Adj (Sum.inl ⟨(m + d) + i.val, by omega⟩) (Sum.inr ⟨(m + d) + i.val, by omega⟩))
    (h2b : ∀ i : Fin (m + d), G.Adj (Sum.inr ⟨(m + d) + i.val, by omega⟩)
      (Sum.inl ⟨(m + d) + (i.val + 1) % (m + d), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < m + d); omega⟩))
    (hno : ∀ k : ℕ, m ≤ k → k < m + d → ¬ (cycleGraph (2 * k) ⊑ G)) :
    let L := m + d
    haveI : NeZero L := ⟨by omega⟩
    let E1 : Finset (ZMod L × ZMod L) := Finset.univ.filter fun p =>
      G.Adj (Sum.inl ⟨L + p.1.val, by have := p.1.val_lt; omega⟩) (Sum.inr ⟨p.2.val, by have := p.2.val_lt; omega⟩)
    (∀ s : ZMod L, d + 1 ≤ (E1.filter fun p => p.1 + p.2 = s).card →
      ∀ r : ℕ, 2 ≤ r → r ≤ d + 1 → (E1.filter fun p => p.1 + p.2 = s + (r : ZMod L)).card = 0) ∧
    (∀ t : ZMod L, d + 1 ≤ (E1.filter fun p => p.1 - p.2 = t).card →
      ∀ r : ℕ, 2 ≤ r → r ≤ d + 1 → (E1.filter fun p => p.1 - p.2 = t + (r : ZMod L)).card = 0) := by
  intro L E1
  haveI : NeZero L := ⟨by omega⟩
  have hkill_s : ∀ s : ZMod L, d + 1 ≤ (E1.filter fun p => p.1 + p.2 = s).card →
      ∀ r : ℕ, 2 ≤ r → r ≤ d + 1 → (E1.filter fun p => p.1 + p.2 = s + (r : ZMod L)).card = 0 := by
    intro s hs r hr1 hr2
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p0 hp0
    have hp0E := (Finset.mem_filter.mp hp0).1; have hp0s := (Finset.mem_filter.mp hp0).2
    have he0 := (Finset.mem_filter.mp hp0E).2
    -- Map `p ∈ Ds` to `dx = (p0.1 - p.1).val` (injective on `Ds` since `p.2 = s - p.1`!).
    let Ds := E1.filter fun p => p.1 + p.2 = s
    let badDx := Finset.Icc 1 (r - 1)
    have hbad_card : badDx.card = r - 1 := by simp [badDx]
    have hex : ∃ p ∈ Ds, (p0.1 - p.1).val ∉ badDx := by
      by_contra hall; push Not at hall
      have hle : Ds.card ≤ badDx.card := by
        refine Finset.card_le_card_of_injOn (fun p : ZMod L × ZMod L => (p0.1 - p.1).val)
          (fun p hp => Finset.mem_coe.mpr (hall p hp)) ?_
        intro p1 hp1 p2 hp2 heq
        have h1eq : p1.1 = p2.1 := by
          have := ZMod.val_injective L heq; linear_combination -this
        have hs1 := (Finset.mem_filter.mp hp1).2; have hs2 := (Finset.mem_filter.mp hp2).2
        exact Prod.ext h1eq (by linear_combination hs1 - hs2 - h1eq)
      change d + 1 ≤ Ds.card at hs; omega
    obtain ⟨p, hpD, hnotbad⟩ := hex
    have hpE := (Finset.mem_filter.mp hpD).1; have hps := (Finset.mem_filter.mp hpD).2
    have he := (Finset.mem_filter.mp hpE).2
    set x0 : Fin L := ⟨p0.1.val, p0.1.val_lt⟩; set y0 : Fin L := ⟨p0.2.val, p0.2.val_lt⟩
    set x : Fin L := ⟨p.1.val, p.1.val_lt⟩; set y : Fin L := ⟨p.2.val, p.2.val_lt⟩
    set dx := (p0.1 - p.1).val; set dy := (p0.2 - p.2).val
    have hdx_lt : dx < L := (p0.1 - p.1).val_lt; have hdy_lt : dy < L := (p0.2 - p.2).val_lt
    have hsum_mod : ((dx + dy : ℕ) : ZMod L) = (r : ZMod L) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; linear_combination hp0s - hps
    have hsum_cases : dx + dy = r ∨ dx + dy = L + r := by
      have hv := congrArg ZMod.val hsum_mod
      rw [ZMod.val_natCast, ZMod.val_natCast_of_lt (by omega : r < L)] at hv
      have : dx + dy < 2 * L := by omega
      by_cases hlt : dx + dy < L
      · left; rwa [Nat.mod_eq_of_lt hlt] at hv
      · right; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hdx_not : dx = 0 ∨ r ≤ dx := by
      simp only [badDx, Finset.mem_Icc] at hnotbad; omega
    have hdx_cw : (x0.val + L - x.val) % L = dx := by
      have hc : ((x0.val + L - x.val : ℕ) : ZMod L) = (dx : ZMod L) := by
        rw [Nat.cast_sub (by have := x.isLt; omega), Nat.cast_add, ZMod.natCast_self,
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
      have hv := congrArg ZMod.val hc; rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt hdx_lt] at hv
    have hdy_cw : (y0.val + L - y.val) % L = dy := by
      have hc : ((y0.val + L - y.val : ℕ) : ZMod L) = (dy : ZMod L) := by
        rw [Nat.cast_sub (by have := y.isLt; omega), Nat.cast_add, ZMod.natCast_self,
          ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
      have hv := congrArg ZMod.val hc; rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt hdy_lt] at hv
    -- Use `two_cross_edges_cycle` with `(cw2, cw1) = (false, false)` on `(x, y)` and `(x0, y0)`!
    -- Wait: `(x.val + L - x0.val) % L = if dx = 0 then 0 else L - dx`, `(y.val + L - y0.val) % L = if dy = 0 then 0 else L - dy`!
    have hdx_ccw : (x.val + L - x0.val) % L = if dx = 0 then 0 else L - dx := by
      by_cases h0 : dx = 0
      · rw [if_pos h0]
        have hx_eq : x0 = x := Fin.ext (congrArg ZMod.val (sub_eq_zero.mp (ZMod.val_injective L (h0.trans ZMod.val_zero.symm))))
        rw [hx_eq]; simp
      · rw [if_neg h0]
        have hc : ((x.val + L - x0.val : ℕ) : ZMod L) = ((L - dx : ℕ) : ZMod L) := by
          rw [Nat.cast_sub (by have := x0.isLt; omega), Nat.cast_add, ZMod.natCast_self,
            Nat.cast_sub (by omega), ZMod.natCast_self,
            ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
        have hv := congrArg ZMod.val hc; rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt (by omega)] at hv
    have hdy_ccw : (y.val + L - y0.val) % L = if dy = 0 then 0 else L - dy := by
      by_cases h0 : dy = 0
      · rw [if_pos h0]
        have hy_eq : y0 = y := Fin.ext (congrArg ZMod.val (sub_eq_zero.mp (ZMod.val_injective L (h0.trans ZMod.val_zero.symm))))
        rw [hy_eq]; simp
      · rw [if_neg h0]
        have hc : ((y.val + L - y0.val : ℕ) : ZMod L) = ((L - dy : ℕ) : ZMod L) := by
          rw [Nat.cast_sub (by have := y0.isLt; omega), Nat.cast_add, ZMod.natCast_self,
            Nat.cast_sub (by omega), ZMod.natCast_self,
            ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
        have hv := congrArg ZMod.val hc; rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt (by omega)] at hv
    have hcyc := two_cross_edges_cycle (by omega) (by omega) G h1a h1b h2a h2b x x0 y y0 he he0 false false
    dsimp only at hcyc; rw [if_neg (by decide), if_neg (by decide), hdx_ccw, hdy_ccw] at hcyc
    -- In ALL 3 cases (`dx = 0`, `dy = 0`, or `dx + dy = L + r` with `dx > 0, dy > 0`), the sum is `L - r` => cycle `2 * (L + 1 - r)`!
    have hlen : (if dx = 0 then 0 else L - dx) + (if dy = 0 then 0 else L - dy) + 1 = L + 1 - r := by
      rcases hsum_cases with h | h <;> rcases hdx_not with h0 | hge <;> split_ifs <;> omega
    rw [hlen] at hcyc
    exact hno (L + 1 - r) (by omega) (by omega) (hcyc (by omega))
  have hkill_t : ∀ t : ZMod L, d + 1 ≤ (E1.filter fun p => p.1 - p.2 = t).card →
      ∀ r : ℕ, 2 ≤ r → r ≤ d + 1 → (E1.filter fun p => p.1 - p.2 = t + (r : ZMod L)).card = 0 := by
    intro t ht r hr1 hr2
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p0 hp0
    have hp0E := (Finset.mem_filter.mp hp0).1; have hp0t := (Finset.mem_filter.mp hp0).2
    have he0 := (Finset.mem_filter.mp hp0E).2
    let Dt := E1.filter fun p => p.1 - p.2 = t
    let badDx := Finset.Icc 1 (r - 1)
    have hbad_card : badDx.card = r - 1 := by simp [badDx]
    have hex : ∃ p ∈ Dt, (p0.1 - p.1).val ∉ badDx := by
      by_contra hall; push Not at hall
      have hle : Dt.card ≤ badDx.card := by
        refine Finset.card_le_card_of_injOn (fun p : ZMod L × ZMod L => (p0.1 - p.1).val)
          (fun p hp => Finset.mem_coe.mpr (hall p hp)) ?_
        intro p1 hp1 p2 hp2 heq
        have h1eq : p1.1 = p2.1 := by have := ZMod.val_injective L heq; linear_combination -this
        have ht1 := (Finset.mem_filter.mp hp1).2; have ht2 := (Finset.mem_filter.mp hp2).2
        exact Prod.ext h1eq (by linear_combination h1eq - ht1 + ht2)
      change d + 1 ≤ Dt.card at ht; omega
    obtain ⟨p, hpD, hnotbad⟩ := hex
    have hpE := (Finset.mem_filter.mp hpD).1; have hpt := (Finset.mem_filter.mp hpD).2
    have he := (Finset.mem_filter.mp hpE).2
    set x0 : Fin L := ⟨p0.1.val, p0.1.val_lt⟩; set y0 : Fin L := ⟨p0.2.val, p0.2.val_lt⟩
    set x : Fin L := ⟨p.1.val, p.1.val_lt⟩; set y : Fin L := ⟨p.2.val, p.2.val_lt⟩
    set dx := (p0.1 - p.1).val; set dy := (p.2 - p0.2).val
    have hdx_lt : dx < L := (p0.1 - p.1).val_lt; have hdy_lt : dy < L := (p.2 - p0.2).val_lt
    have hsum_mod : ((dx + dy : ℕ) : ZMod L) = (r : ZMod L) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; linear_combination hp0t - hpt
    have hsum_cases : dx + dy = r ∨ dx + dy = L + r := by
      have hv := congrArg ZMod.val hsum_mod
      rw [ZMod.val_natCast, ZMod.val_natCast_of_lt (by omega : r < L)] at hv
      by_cases hlt : dx + dy < L
      · left; rwa [Nat.mod_eq_of_lt hlt] at hv
      · right; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hdx_not : dx = 0 ∨ r ≤ dx := by simp only [badDx, Finset.mem_Icc] at hnotbad; omega
    have hdx_ccw : (x.val + L - x0.val) % L = if dx = 0 then 0 else L - dx := by
      by_cases h0 : dx = 0
      · rw [if_pos h0]
        have hx_eq : x0 = x := Fin.ext (congrArg ZMod.val (sub_eq_zero.mp (ZMod.val_injective L (h0.trans ZMod.val_zero.symm))))
        rw [hx_eq]; simp
      · rw [if_neg h0]
        have hc : ((x.val + L - x0.val : ℕ) : ZMod L) = ((L - dx : ℕ) : ZMod L) := by
          rw [Nat.cast_sub (by have := x0.isLt; omega), Nat.cast_add, ZMod.natCast_self,
            Nat.cast_sub (by omega), ZMod.natCast_self,
            ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
        have hv := congrArg ZMod.val hc; rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt (by omega)] at hv
    have hdy_cw : (y0.val + L - y.val) % L = if dy = 0 then 0 else L - dy := by
      by_cases h0 : dy = 0
      · rw [if_pos h0]
        have hy_eq : y0 = y := Fin.ext (congrArg ZMod.val (sub_eq_zero.mp (ZMod.val_injective L (h0.trans ZMod.val_zero.symm))).symm)
        rw [hy_eq]; simp
      · rw [if_neg h0]
        have hc : ((y0.val + L - y.val : ℕ) : ZMod L) = ((L - dy : ℕ) : ZMod L) := by
          rw [Nat.cast_sub (by have := y.isLt; omega), Nat.cast_add, ZMod.natCast_self,
            Nat.cast_sub (by omega), ZMod.natCast_self,
            ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
        have hv := congrArg ZMod.val hc; rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt (by omega)] at hv
    have hcyc := two_cross_edges_cycle (by omega) (by omega) G h1a h1b h2a h2b x x0 y y0 he he0 false true
    dsimp only at hcyc; rw [if_neg (by decide), if_pos rfl, hdx_ccw, hdy_cw] at hcyc
    have hlen : (if dx = 0 then 0 else L - dx) + (if dy = 0 then 0 else L - dy) + 1 = L + 1 - r := by
      rcases hsum_cases with h | h <;> rcases hdx_not with h0 | hge <;> split_ifs <;> omega
    rw [hlen] at hcyc
    exact hno (L + 1 - r) (by omega) (by omega) (hcyc (by omega))
  exact ⟨hkill_s, hkill_t⟩

private lemma foldl_max_ge_of_mem {l : List ℕ} {init x : ℕ} (hx : x ∈ l) : x ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · have hge : ∀ (ys : List ℕ) (acc : ℕ), acc ≤ ys.foldl max acc := by
        intro ys; induction ys with
        | nil => intro acc; exact le_rfl
        | cons y ys' ih' => intro acc; simp only [List.foldl_cons]; exact le_trans (le_max_left _ _) (ih' _)
      exact le_trans (le_max_right _ _) (hge as _)
    · exact ih hmem

/-- Forced-zero lower bound for `{2..d+1}`-free `S ⊆ ZMod L` (`d >= 2`):
the set `Z = {x + r | x ∈ S, r ∈ [2, d+1]}` is disjoint from `S` and has `|Z| >= ((d + 1) * |S| + 1) / 2`! -/
private lemma forced_zeros_d_ge2 {L d : ℕ} [NeZero L] (hL : d + 5 ≤ L) (hd : 2 ≤ d)
    (S : Finset (ZMod L))
    (hforb : ∀ x ∈ S, ∀ r : ℕ, 2 ≤ r → r ≤ d + 1 → x + (r : ZMod L) ∉ S) :
    let Z : Finset (ZMod L) := S.biUnion fun x => (Finset.Icc (2 : ℕ) (d + 1)).image fun r : ℕ => x + (r : ZMod L)
    Disjoint S Z ∧ ((d + 1) * S.card + 1) / 2 ≤ Z.card := by
  intro Z
  have hdisj : Disjoint S Z := by
    rw [Finset.disjoint_left]; intro z hzS hzZ
    obtain ⟨x, hxS, hz_im⟩ := Finset.mem_biUnion.mp hzZ
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz_im
    rw [Finset.mem_Icc] at hr
    exact hforb x hxS r hr.1 hr.2 hzS
  -- Reuse the `Heads` / `S1` decomposition from `zmod_forb_d_ge2_sharp`!
  let S1 : Finset (ZMod L) := S.filter fun x => x + 1 ∈ S
  let Heads : Finset (ZMod L) := S.filter fun x => x - 1 ∉ S
  have hS1_sub : S1 ⊆ Heads := fun x hx => by
    have hxS := (Finset.mem_filter.mp hx).1; have hx1 := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨hxS, fun hm1 => hforb (x - 1) hm1 2 le_rfl (by omega) (by convert hx1 using 1; ring)⟩
  have hS_sub : S ⊆ Heads ∪ S1.image (· + 1) := fun x hx => by
    by_cases hm1 : x - 1 ∈ S
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x - 1, Finset.mem_filter.mpr ⟨hm1, by simpa using hx⟩, by ring⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hm1⟩)
  have hScard_le : S.card ≤ Heads.card + S1.card := by
    calc S.card ≤ (Heads ∪ S1.image (· + 1)).card := Finset.card_le_card hS_sub
      _ ≤ Heads.card + (S1.image (· + 1)).card := Finset.card_union_le _ _
      _ = Heads.card + S1.card := by rw [Finset.card_image_of_injective S1 (add_left_injective _)]
  -- For each `h ∈ Heads`:
  --   if `h ∈ S1` (pair `{h, h+1}`): `{h + j | j ∈ Icc 2 (d + 2)}` ⊆ `Z` (size `d + 1`)!
  --   if `h ∉ S1` (singleton `{h}`): `{h + j | j ∈ Icc 2 (d + 1)}` ⊆ `Z` (size `d`)!
  -- Wait: these sets are subsets of the disjoint blocks `B h` from `zmod_forb_d_ge2_sharp`!
  let Zb : ZMod L → Finset (ZMod L) := fun h =>
    (Finset.Icc 2 (if h ∈ S1 then d + 2 else d + 1)).image (fun j : ℕ => h + (j : ZMod L))
  have hZb_sub : Heads.biUnion Zb ⊆ Z := by
    intro z hz
    obtain ⟨h, hh, hz'⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz'
    rw [Finset.mem_Icc] at hj
    have hhS := (Finset.mem_filter.mp hh).1
    by_cases hs1 : h ∈ S1
    · rw [if_pos hs1] at hj
      by_cases htop : j = d + 2
      · subst htop
        refine Finset.mem_biUnion.mpr ⟨h + 1, (Finset.mem_filter.mp hs1).2,
          Finset.mem_image.mpr ⟨d + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by push_cast; ring⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨h, hhS, Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj.1, by omega⟩, rfl⟩⟩
    · rw [if_neg hs1] at hj
      exact Finset.mem_biUnion.mpr ⟨h, hhS, Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr hj, rfl⟩⟩
  have hZb_card : ∀ h ∈ Heads, (Zb h).card = if h ∈ S1 then d + 1 else d := fun h _ => by
    dsimp only [Zb]; rw [Finset.card_image_of_injOn]
    · rw [Nat.card_Icc]; split_ifs <;> omega
    · intro j1 hj1 j2 hj2 heq; rw [Finset.mem_coe, Finset.mem_Icc] at hj1 hj2
      have h1 : j1 < L := by split_ifs at hj1 <;> omega
      have h2 : j2 < L := by split_ifs at hj2 <;> omega
      have hv := congrArg ZMod.val (add_left_cancel heq)
      rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
  have hZb_disj : (Heads : Set (ZMod L)).PairwiseDisjoint Zb := by
    intro h1 hh1 h2 hh2 hne; rw [Finset.mem_coe] at hh1 hh2; change Disjoint _ _; rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨j1, hj1, rfl⟩ := Finset.mem_image.mp hz1; obtain ⟨j2, hj2, heq⟩ := Finset.mem_image.mp hz2
    rw [Finset.mem_Icc] at hj1 hj2
    have h1S := (Finset.mem_filter.mp hh1).1; have h2S := (Finset.mem_filter.mp hh2).1
    have h1m := (Finset.mem_filter.mp hh1).2; have h2m := (Finset.mem_filter.mp hh2).2
    by_cases hlt : j1 < j2
    · have hdiff : h2 + ((j2 - j1 : ℕ) : ZMod L) = h1 := by rw [Nat.cast_sub (by omega)]; linear_combination heq
      have hmax : j2 - j1 ≤ d := by split_ifs at hj2 <;> omega
      by_cases h1eq : j2 - j1 = 1
      · exact h1m (by have : h1 - 1 = h2 := (by rw [h1eq] at hdiff; linear_combination -hdiff); exact this ▸ h2S)
      · exact hforb h2 h2S (j2 - j1) (by omega) (by omega) (hdiff ▸ h1S)
    · have hgt : j2 < j1 := by by_contra hle; have : j1 = j2 := (by omega); subst this; exact hne (add_right_cancel heq).symm
      have hdiff : h1 + ((j1 - j2 : ℕ) : ZMod L) = h2 := by rw [Nat.cast_sub (by omega)]; linear_combination -heq
      have hmax : j1 - j2 ≤ d := by split_ifs at hj1 <;> omega
      by_cases h1eq : j1 - j2 = 1
      · exact h2m (by have : h2 - 1 = h1 := (by rw [h1eq] at hdiff; linear_combination -hdiff); exact this ▸ h1S)
      · exact hforb h1 h1S (j1 - j2) (by omega) (by omega) (hdiff ▸ h2S)
  have hZ_ge : Heads.card * d + S1.card ≤ Z.card := by
    have h1 := Finset.card_le_card hZb_sub
    rw [Finset.card_biUnion hZb_disj, Finset.sum_congr rfl hZb_card] at h1
    have h2 : ∑ h ∈ Heads, (if h ∈ S1 then d + 1 else d) = Heads.card * d + S1.card := by
      have hs : ∑ h ∈ Heads, (if h ∈ S1 then d + 1 else d) =
          (∑ _h ∈ Heads, d) + (∑ h ∈ Heads, if h ∈ S1 then 1 else 0) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun h _ => ?_; split_ifs <;> omega
      rw [hs, Finset.sum_const, smul_eq_mul, Finset.sum_boole]
      have hf : Heads.filter (fun h => h ∈ S1) = S1 := by
        ext x; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hS1_sub h, h⟩⟩
      rw [hf]; simp
    omega
  have hS1_le : S1.card ≤ Heads.card := Finset.card_le_card hS1_sub
  -- Check: `2 * (Heads.card * d + S1.card) >= (d + 1) * (Heads.card + S1.card) >= (d + 1) * S.card`!
  -- Wait: `2 * (H * d + S1) - (d + 1) * (H + S1) = (d - 1) * (H - S1) >= 0`!
  -- And if `(d + 1) * S.card` is odd (`H > S1`? Wait: if `S.card = 2 * S1` is even, `(d+1)*S.card` is even so `((d+1)*S.card + 1)/2 = (d+1)*S.card/2 <= H*d + S1`!
  -- If `S.card` is odd, `H + S1 >= S.card`, so `H - S1 >= 1`, hence `2*(H*d + S1) >= (d+1)*S.card + (d - 1) >= (d+1)*S.card + 1`!!)!
  have h2Z : (d + 1) * S.card + (if ((d + 1) * S.card) % 2 = 1 then 1 else 0) ≤ 2 * Z.card := by
    by_cases hodd : ((d + 1) * S.card) % 2 = 1
    · rw [if_pos hodd]
      by_cases hHgt : S1.card + 1 ≤ Heads.card
      · have h1 : (d + 1) * (Heads.card + S1.card) + 1 ≤ 2 * (Heads.card * d + S1.card) := by
          have : (d + 1) * (Heads.card + S1.card) + (d - 1) ≤ 2 * (Heads.card * d + S1.card) := by
            zify [show 1 ≤ d by omega]; nlinarith
          omega
        have h2 : (d + 1) * S.card ≤ (d + 1) * (Heads.card + S1.card) := Nat.mul_le_mul_left _ hScard_le
        omega
      · have hEq : Heads.card = S1.card := by omega
        have hSlt : S.card + 1 ≤ 2 * S1.card := by
          by_contra hge; have hS2 : S.card = 2 * S1.card := by omega
          rw [hS2] at hodd
          have hev : ((d + 1) * (2 * S1.card)) % 2 = 0 := by
            rw [show (d + 1) * (2 * S1.card) = 2 * ((d + 1) * S1.card) by ring, Nat.mul_mod_right]
          omega
        have ha : (d + 1) * (S.card + 1) ≤ (d + 1) * (2 * S1.card) := Nat.mul_le_mul_left _ hSlt
        have hb : 2 * (Heads.card * d + S1.card) = (d + 1) * (2 * S1.card) := by rw [hEq]; ring
        have hc : (d + 1) * (S.card + 1) = (d + 1) * S.card + d + 1 := by ring
        linarith
    · rw [if_neg hodd, add_zero]
      have : (d + 1) * (Heads.card + S1.card) ≤ 2 * (Heads.card * d + S1.card) := by nlinarith
      have : (d + 1) * S.card ≤ (d + 1) * (Heads.card + S1.card) := Nat.mul_le_mul_left _ hScard_le
      omega
  refine ⟨hdisj, ?_⟩
  generalize hN : (d + 1) * S.card = N at h2Z ⊢
  split_ifs at h2Z <;> omega

private lemma rearr2_nat_le (s0 s1 t0 t1 A1 B1 A2 B2 : ℕ)
    (hs0 : s0 ≤ A1) (hs1 : s1 ≤ A1) (ht0 : t0 ≤ A2) (ht1 : t1 ≤ A2)
    (hS : s0 + s1 = A1 + B1) (hT : t0 + t1 = A2 + B2) :
    s0 * t0 + s1 * t1 ≤ A1 * A2 + B1 * B2 := by
  have hmax : s0 * t0 + s1 * t1 ≤ max s0 s1 * max t0 t1 + min s0 s1 * min t0 t1 := by
    rcases le_total s0 s1 with hs | hs <;> rcases le_total t0 t1 with ht | ht
    · rw [max_eq_right hs, max_eq_right ht, min_eq_left hs, min_eq_left ht]; linarith
    · rw [max_eq_right hs, max_eq_left ht, min_eq_left hs, min_eq_right ht]; nlinarith
    · rw [max_eq_left hs, max_eq_right ht, min_eq_right hs, min_eq_left ht]; nlinarith
    · rw [max_eq_left hs, max_eq_left ht, min_eq_right hs, min_eq_right ht]
  set sm := max s0 s1; set sn := min s0 s1
  set tm := max t0 t1; set tn := min t0 t1
  have hsm : sm ≤ A1 := max_le hs0 hs1
  have htm : tm ≤ A2 := max_le ht0 ht1
  have hS' : sm + sn = A1 + B1 := by omega
  have hT' : tm + tn = A2 + B2 := by omega
  have hsn : sn ≤ sm := min_le_max
  have htn : tn ≤ tm := min_le_max
  have hB1 : B1 ≤ A1 := by omega
  nlinarith

/-- Part 5a of `CrossAndChordEngines`: Theorem H3-1 General Equal-Length Cross-Cycle Bound (`d >= 2`). -/
private theorem engine_cross_H3_1_gen :
    ∀ (m d : ℕ) (_hm : 5 ≤ m) (_hd : 2 ≤ d),
      let L := m + d
      ∀ G : SimpleGraph (Fin (L + L) ⊕ Fin (L + L)),
        (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
        (∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) →
        (∀ i : Fin L, G.Adj (Sum.inr ⟨i.val, by omega⟩)
          (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
        (∀ i : Fin L, G.Adj (Sum.inl ⟨L + i.val, by omega⟩) (Sum.inr ⟨L + i.val, by omega⟩)) →
        (∀ i : Fin L, G.Adj (Sum.inr ⟨L + i.val, by omega⟩)
          (Sum.inl ⟨L + (i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
        (∀ k : ℕ, m ≤ k → k < L → ¬ (cycleGraph (2 * k) ⊑ G)) →
        (Finset.univ.filter fun p : Fin (L + L) × Fin (L + L) =>
          ((p.1.val < L ∧ L ≤ p.2.val) ∨ (L ≤ p.1.val ∧ p.2.val < L)) ∧
            G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
          eC1C2EqualGen m d := by
  intro m d hm hd L G _ h1a h1b h2a h2b hno
  unfold eC1C2EqualGen
  refine cross_dual_double (by omega) (by omega) G h1a h1b h2a h2b _ ?_
  intro G' h1a' h1b' h2a' h2b' hsub
  haveI : NeZero L := ⟨by omega⟩
  have hno' : ∀ k : ℕ, m ≤ k → k < L → ¬ (cycleGraph (2 * k) ⊑ G') := fun k h1 h2 hc => hno k h1 h2 (hsub _ hc)
  let E1 : Finset (ZMod L × ZMod L) := Finset.univ.filter fun p =>
    G'.Adj (Sum.inl ⟨L + p.1.val, by have := p.1.val_lt; omega⟩) (Sum.inr ⟨p.2.val, by have := p.2.val_lt; omega⟩)
  have hE1_eq : (Finset.univ.filter fun p : Fin L × Fin L =>
      G'.Adj (Sum.inl ⟨L + p.1.val, by omega⟩) (Sum.inr ⟨p.2.val, by omega⟩)).card = E1.card := by
    refine Finset.card_bij (fun p _ => ((p.1.val : ZMod L), (p.2.val : ZMod L))) ?_ ?_ ?_
    · intro p hp; rw [Finset.mem_filter] at hp
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simpa [ZMod.val_natCast_of_lt p.1.isLt, ZMod.val_natCast_of_lt p.2.isLt] using hp.2
    · intro p1 _ p2 _ heq; rw [Prod.mk.injEq] at heq
      have h1 := congrArg ZMod.val heq.1; have h2 := congrArg ZMod.val heq.2
      rw [ZMod.val_natCast_of_lt p1.1.isLt, ZMod.val_natCast_of_lt p2.1.isLt] at h1
      rw [ZMod.val_natCast_of_lt p1.2.isLt, ZMod.val_natCast_of_lt p2.2.isLt] at h2
      exact Prod.ext (Fin.ext h1) (Fin.ext h2)
    · intro q hq; rw [Finset.mem_filter] at hq
      exact ⟨(⟨q.1.val, q.1.val_lt⟩, ⟨q.2.val, q.2.val_lt⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.2⟩,
        Prod.ext (ZMod.natCast_zmod_val _) (ZMod.natCast_zmod_val _)⟩
  rw [hE1_eq]
  have hkill := equal_heavy_diag_kills hm (by omega : 1 ≤ d) G' h1a' h1b' h2a' h2b' hno'
  dsimp only at hkill
  let Ss : Finset (ZMod L) := Finset.univ.filter fun s => d + 1 ≤ (E1.filter fun p => p.1 + p.2 = s).card
  let Tt : Finset (ZMod L) := Finset.univ.filter fun t => d + 1 ≤ (E1.filter fun p => p.1 - p.2 = t).card
  have hSs_forb : ∀ s ∈ Ss, ∀ r : ℕ, 2 ≤ r → r ≤ d + 1 → s + (r : ZMod L) ∉ Ss := fun s hs r hr1 hr2 hsr => by
    have hz : (E1.filter fun p => p.1 + p.2 = s + (r : ZMod L)).card = 0 := hkill.1 s (Finset.mem_filter.mp hs).2 r hr1 hr2
    have hge := (Finset.mem_filter.mp hsr).2; omega
  have hTt_forb : ∀ t ∈ Tt, ∀ r : ℕ, 2 ≤ r → r ≤ d + 1 → t + (r : ZMod L) ∉ Tt := fun t ht r hr1 hr2 htr => by
    have hz : (E1.filter fun p => p.1 - p.2 = t + (r : ZMod L)).card = 0 := hkill.2 t (Finset.mem_filter.mp ht).2 r hr1 hr2
    have hge := (Finset.mem_filter.mp htr).2; omega
  have hSs_le : Ss.card ≤ dCSharp m d :=
    engine_dCSharp m d hm (by omega) Ss hSs_forb
  have hTt_le : Tt.card ≤ dCSharp m d :=
    engine_dCSharp m d hm (by omega) Tt hTt_forb
  have hZs := forced_zeros_d_ge2 (by omega) hd Ss hSs_forb
  have hZt := forced_zeros_d_ge2 (by omega) hd Tt hTt_forb
  set Zs := Ss.biUnion fun x => (Finset.Icc (2 : ℕ) (d + 1)).image fun r : ℕ => x + (r : ZMod L)
  set Zt := Tt.biUnion fun x => (Finset.Icc (2 : ℕ) (d + 1)).image fun r : ℕ => x + (r : ZMod L)
  have hZs_zero : ∀ s ∈ Zs, (E1.filter fun p => p.1 + p.2 = s).card = 0 := fun s hs => by
    obtain ⟨x, hx, him⟩ := Finset.mem_biUnion.mp hs
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp him; rw [Finset.mem_Icc] at hr
    exact hkill.1 x (Finset.mem_filter.mp hx).2 r hr.1 hr.2
  have hZt_zero : ∀ t ∈ Zt, (E1.filter fun p => p.1 - p.2 = t).card = 0 := fun t ht => by
    obtain ⟨x, hx, him⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp him; rw [Finset.mem_Icc] at hr
    exact hkill.2 x (Finset.mem_filter.mp hx).2 r hr.1 hr.2
  -- Partition `E1` into:
  --   `E_core = {p ∈ E1 | p.1 + p.2 ∈ Ss ∧ p.1 - p.2 ∈ Tt}`
  --   `E_remS = {p ∈ E1 | p.1 + p.2 ∉ Ss}` (at most `d * (L - Ss.card - Zs.card)`!)
  --   `E_remT = {p ∈ E1 | p.1 - p.2 ∉ Tt}` (at most `d * (L - Tt.card - Zt.card)`!)
  let E_core := E1.filter fun p => p.1 + p.2 ∈ Ss ∧ p.1 - p.2 ∈ Tt
  let E_remS := E1.filter fun p => p.1 + p.2 ∉ Ss
  let E_remT := E1.filter fun p => p.1 - p.2 ∉ Tt
  have hE1_sub : E1 ⊆ E_core ∪ E_remS ∪ E_remT := fun p hp => by
    simp only [E_core, E_remS, E_remT, Finset.mem_union, Finset.mem_filter]
    by_cases hs : p.1 + p.2 ∈ Ss
    · by_cases ht : p.1 - p.2 ∈ Tt
      · exact Or.inl (Or.inl ⟨hp, hs, ht⟩)
      · exact Or.inr ⟨hp, ht⟩
    · exact Or.inl (Or.inr ⟨hp, hs⟩)
  have hremS_le : E_remS.card ≤ d * (L - (Ss.card + ((d + 1) * Ss.card + 1) / 2)) := by
    let RemS := Finset.univ \ (Ss ∪ Zs)
    have hRemS_card : RemS.card ≤ L - (Ss.card + ((d + 1) * Ss.card + 1) / 2) := by
      have : RemS.card = L - (Ss ∪ Zs).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card]
      rw [this, Finset.card_union_of_disjoint hZs.1]; omega
    have hpart : E_remS.card = ∑ s ∈ RemS, (E1.filter fun p => p.1 + p.2 = s).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext p; simp only [E_remS, RemS, Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨hpE, hnotS⟩
          refine ⟨p.1 + p.2, ?_, hpE, rfl⟩
          rintro (hS | hZ)
          · exact hnotS hS
          · have h0 := hZs_zero (p.1 + p.2) hZ
            have hmem : p ∈ E1.filter (fun q => q.1 + q.2 = p.1 + p.2) := Finset.mem_filter.mpr ⟨hpE, rfl⟩
            exact absurd h0 (Finset.card_ne_zero.mpr ⟨p, hmem⟩)
        · rintro ⟨s, hnot, hpE, rfl⟩; exact ⟨hpE, fun hS => hnot (Or.inl hS)⟩
      · intro s1 _ s2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart]
    calc ∑ s ∈ RemS, (E1.filter fun p => p.1 + p.2 = s).card
        ≤ ∑ _s ∈ RemS, d := Finset.sum_le_sum fun s hs => by
          have hnotS : s ∉ Ss := fun hS => (Finset.mem_sdiff.mp hs).2 (Finset.mem_union_left _ hS)
          simp only [Ss, Finset.mem_filter, Finset.mem_univ, true_and] at hnotS; omega
      _ = RemS.card * d := by simp
      _ ≤ d * (L - (Ss.card + ((d + 1) * Ss.card + 1) / 2)) := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left d hRemS_card
  have hremT_le : E_remT.card ≤ d * (L - (Tt.card + ((d + 1) * Tt.card + 1) / 2)) := by
    let RemT := Finset.univ \ (Tt ∪ Zt)
    have hRemT_card : RemT.card ≤ L - (Tt.card + ((d + 1) * Tt.card + 1) / 2) := by
      have : RemT.card = L - (Tt ∪ Zt).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card]
      rw [this, Finset.card_union_of_disjoint hZt.1]; omega
    have hpart : E_remT.card = ∑ t ∈ RemT, (E1.filter fun p => p.1 - p.2 = t).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext p; simp only [E_remT, RemT, Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨hpE, hnotT⟩
          refine ⟨p.1 - p.2, ?_, hpE, rfl⟩
          rintro (hT | hZ)
          · exact hnotT hT
          · have h0 := hZt_zero (p.1 - p.2) hZ
            have hmem : p ∈ E1.filter (fun q => q.1 - q.2 = p.1 - p.2) := Finset.mem_filter.mpr ⟨hpE, rfl⟩
            exact absurd h0 (Finset.card_ne_zero.mpr ⟨p, hmem⟩)
        · rintro ⟨t, hnot, hpE, rfl⟩; exact ⟨hpE, fun hT => hnot (Or.inl hT)⟩
      · intro t1 _ t2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart]
    calc ∑ t ∈ RemT, (E1.filter fun p => p.1 - p.2 = t).card
        ≤ ∑ _t ∈ RemT, d := Finset.sum_le_sum fun t ht => by
          have hnotT : t ∉ Tt := fun hT => (Finset.mem_sdiff.mp ht).2 (Finset.mem_union_left _ hT)
          simp only [Tt, Finset.mem_filter, Finset.mem_univ, true_and] at hnotT; omega
      _ = RemT.card * d := by simp
      _ ≤ d * (L - (Tt.card + ((d + 1) * Tt.card + 1) / 2)) := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left d hRemT_card
  -- Bound `E_core.card`!
  set a1 := min Ss.card (L / 4); set b1 := Ss.card - a1
  set a2 := min Tt.card (L / 4); set b2 := Tt.card - a2
  have hcore_le : E_core.card ≤ if L % 2 = 1 then Ss.card * Tt.card else 2 * (a1 * a2 + b1 * b2) := by
    by_cases hodd : L % 2 = 1
    · rw [if_pos hodd]
      -- When `L` is odd, `p ↦ (p.1 + p.2, p.1 - p.2)` is INJECTIVE on `ZMod L × ZMod L`!
      have hinj : Function.Injective (fun p : ZMod L × ZMod L => (p.1 + p.2, p.1 - p.2)) := by
        intro p1 p2 h; rw [Prod.mk.injEq] at h
        have h2x : (2 : ZMod L) * (p1.1 - p2.1) = 0 := by linear_combination h.1 + h.2
        have h2y : (2 : ZMod L) * (p1.2 - p2.2) = 0 := by linear_combination h.1 - h.2
        have hcop : Nat.Coprime 2 L := by
          have h1 : Nat.gcd 2 L ∣ 2 := Nat.gcd_dvd_left 2 L
          have h2 : Nat.gcd 2 L ∣ L := Nat.gcd_dvd_right 2 L
          have hne2 : Nat.gcd 2 L ≠ 2 := by intro hc; rw [hc] at h2; omega
          have hle2 : Nat.gcd 2 L ≤ 2 := Nat.le_of_dvd (by omega) h1
          have hpos : 0 < Nat.gcd 2 L := Nat.gcd_pos_of_pos_left L (by omega)
          omega
        have hu := (ZMod.isUnit_iff_coprime 2 L).mpr hcop
        have hx0 : p1.1 - p2.1 = 0 := hu.mul_right_eq_zero.mp (by simpa using h2x)
        have hy0 : p1.2 - p2.2 = 0 := hu.mul_right_eq_zero.mp (by simpa using h2y)
        exact Prod.ext (by linear_combination hx0) (by linear_combination hy0)
      have hsub : E_core.image (fun p => (p.1 + p.2, p.1 - p.2)) ⊆ Ss ×ˢ Tt := fun z hz => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
        exact Finset.mem_product.mpr (Finset.mem_filter.mp hp).2
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective E_core hinj, Finset.card_product] at hc; exact hc
    · rw [if_neg hodd]
      -- When `L` is even, `(p.1 + p.2).val % 2 = (p.1 - p.2).val % 2`, AND each `(s, t)` with same parity has `<= 2` preimages!
      -- Moreover, `Ss` split by parity into `Ss0, Ss1` (`|Ss0| <= L/4`, `|Ss1| <= L/4`, `|Ss0| + |Ss1| = |Ss|`),
      -- and similarly `Tt0, Tt1` (`|Tt0|, |Tt1| <= L/4`). By rearrangement `s0*t0 + s1*t1 <= a1*a2 + b1*b2`!
      let Ss0 := Ss.filter fun s => s.val % 2 = 0; let Ss1 := Ss.filter fun s => s.val % 2 = 1
      let Tt0 := Tt.filter fun t => t.val % 2 = 0; let Tt1 := Tt.filter fun t => t.val % 2 = 1
      have hpar_eq : ∀ p : ZMod L × ZMod L, (p.1 + p.2).val % 2 = (p.1 - p.2).val % 2 := fun p => by
        have h1 : (p.1 + p.2).val = (p.1.val + p.2.val) % L := ZMod.val_add p.1 p.2
        have h2 : (p.1 - p.2).val = (p.1.val + L - p.2.val) % L := by
          have hc : ((p.1.val + L - p.2.val : ℕ) : ZMod L) = p.1 - p.2 := by
            rw [Nat.cast_sub (by have := p.2.val_lt; omega), Nat.cast_add, ZMod.natCast_self,
              ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
          rw [← hc, ZMod.val_natCast]
        rw [h1, h2]
        have hmod2 : ∀ n : ℕ, (n % L) % 2 = n % 2 := fun n => by
          have hdvd : 2 ∣ L := by omega
          exact Nat.mod_mod_of_dvd n hdvd
        rw [hmod2, hmod2]; have := p.2.val_lt; omega
      -- Each fiber of `(p.1 + p.2, p.1 - p.2)` has size `<= 2`!
      have hfiber_le2 : ∀ s t : ZMod L, (E_core.filter fun p => p.1 + p.2 = s ∧ p.1 - p.2 = t).card ≤ 2 := by
        intro s t
        by_cases hne : (E_core.filter fun p => p.1 + p.2 = s ∧ p.1 - p.2 = t).Nonempty
        · obtain ⟨p0, hp0⟩ := hne
          have hp0f := (Finset.mem_filter.mp hp0).2
          have hsub : (E_core.filter fun p => p.1 + p.2 = s ∧ p.1 - p.2 = t) ⊆
              {p0, (p0.1 + ((L / 2 : ℕ) : ZMod L), p0.2 + ((L / 2 : ℕ) : ZMod L))} := by
            intro p hp; have hpf := (Finset.mem_filter.mp hp).2
            have h2x : (2 : ZMod L) * (p.1 - p0.1) = 0 := by linear_combination hpf.1 + hpf.2 - hp0f.1 - hp0f.2
            have h2val : (2 * (p.1 - p0.1).val) % L = 0 := by
              have hv := congrArg ZMod.val h2x
              rw [ZMod.val_mul, zmod_val_two (by omega), ZMod.val_zero] at hv; exact hv
            have hlt := (p.1 - p0.1).val_lt
            have hcases : (p.1 - p0.1).val = 0 ∨ (p.1 - p0.1).val = L / 2 := by
              by_cases hlt2 : 2 * (p.1 - p0.1).val < L
              · rw [Nat.mod_eq_of_lt hlt2] at h2val; omega
              · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h2val; omega
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases hcases with h0 | hhalf
            · left
              have hx : p.1 = p0.1 := sub_eq_zero.mp (ZMod.val_injective L (h0.trans ZMod.val_zero.symm))
              exact Prod.ext hx (by linear_combination hpf.1 - hp0f.1 - hx)
            · right
              have hx : p.1 = p0.1 + ((L / 2 : ℕ) : ZMod L) :=
                eq_add_of_sub_eq' (ZMod.val_injective L (hhalf.trans (ZMod.val_natCast_of_lt (by omega : L / 2 < L)).symm))
              have h2L2 : ((L / 2 : ℕ) : ZMod L) + ((L / 2 : ℕ) : ZMod L) = 0 := by
                have : L / 2 + L / 2 = L := by omega
                have hcast : ((L / 2 + L / 2 : ℕ) : ZMod L) = 0 := by rw [this, ZMod.natCast_self]
                simpa using hcast
              exact Prod.ext hx (by linear_combination hpf.1 - hp0f.1 - hx - h2L2)
          exact le_trans (Finset.card_le_card hsub) (by exact le_trans (Finset.card_insert_le _ _) (by simp))
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
      have hcore_fib : E_core.card ≤ 2 * (Ss0.card * Tt0.card + Ss1.card * Tt1.card) := by
        let Pairs := (Ss0 ×ˢ Tt0) ∪ (Ss1 ×ˢ Tt1)
        have hpart : E_core.card = ∑ st ∈ Pairs, (E_core.filter fun p => p.1 + p.2 = st.1 ∧ p.1 - p.2 = st.2).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext p; simp only [Finset.mem_biUnion, Finset.mem_filter, Pairs, Finset.mem_union, Finset.mem_product, Ss0, Ss1, Tt0, Tt1]
            constructor
            · intro hp; have hpf := (Finset.mem_filter.mp hp).2
              refine ⟨(p.1 + p.2, p.1 - p.2), ?_, hp, rfl, rfl⟩
              have hpeq := hpar_eq p
              by_cases h0 : (p.1 + p.2).val % 2 = 0
              · left; exact ⟨⟨hpf.1, h0⟩, ⟨hpf.2, by dsimp; omega⟩⟩
              · right; exact ⟨⟨hpf.1, by dsimp; omega⟩, ⟨hpf.2, by dsimp; omega⟩⟩
            · rintro ⟨_, _, hp, _, _⟩; exact hp
          · intro st1 _ st2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
            have h1f := (Finset.mem_filter.mp h1).2; have h2f := (Finset.mem_filter.mp h2).2
            exact hne (Prod.ext (h1f.1.symm.trans h2f.1) (h1f.2.symm.trans h2f.2))
        rw [hpart]
        calc ∑ st ∈ Pairs, (E_core.filter fun p => p.1 + p.2 = st.1 ∧ p.1 - p.2 = st.2).card
            ≤ ∑ _st ∈ Pairs, 2 := Finset.sum_le_sum fun st _ => hfiber_le2 st.1 st.2
          _ = Pairs.card * 2 := by simp
          _ ≤ (Ss0.card * Tt0.card + Ss1.card * Tt1.card) * 2 := by
              have hu := Finset.card_union_le (Ss0 ×ˢ Tt0) (Ss1 ×ˢ Tt1)
              rw [Finset.card_product, Finset.card_product] at hu; exact Nat.mul_le_mul_right 2 hu
          _ = 2 * (Ss0.card * Tt0.card + Ss1.card * Tt1.card) := by ring
      -- Bound `Ss0.card, Ss1.card, Tt0.card, Tt1.card <= L / 4` (since each is `{2}`-free on a `+2`-cycle of length `L / 2`!)
      have hpar_le : ∀ (X : Finset (ZMod L)), (∀ x ∈ X, x + 2 ∉ X) →
          (X.filter fun x => x.val % 2 = 0).card ≤ L / 4 ∧ (X.filter fun x => x.val % 2 = 1).card ≤ L / 4 := by
        intro X hX2
        set k := L / 2; haveI : NeZero k := ⟨by omega⟩
        have h0 : (X.filter fun x => x.val % 2 = 0).card ≤ k / 2 := by
          let X0 : Finset (ZMod k) := (X.filter fun x => x.val % 2 = 0).image fun x => ((x.val / 2 : ℕ) : ZMod k)
          have hX0c : X0.card = (X.filter fun x => x.val % 2 = 0).card := Finset.card_image_of_injOn fun a ha b hb h => by
            rw [Finset.mem_coe, Finset.mem_filter] at ha hb
            have hv := congrArg ZMod.val h
            rw [ZMod.val_natCast_of_lt (by have := a.val_lt; omega), ZMod.val_natCast_of_lt (by have := b.val_lt; omega)] at hv
            exact ZMod.val_injective L (by omega)
          have hX0f : ∀ j ∈ X0, ∀ r : ℕ, 1 ≤ r → r ≤ 1 → j + (r : ZMod k) ∉ X0 := by
            intro j hj r hr1 hr2 hjr; have : r = 1 := (by omega); subst this
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hj
            obtain ⟨b, hb, hbeq⟩ := Finset.mem_image.mp hjr
            have haf := Finset.mem_filter.mp ha; have hbf := Finset.mem_filter.mp hb
            have hab : a + 2 = b := by
              have hv := congrArg ZMod.val hbeq
              rw [ZMod.val_natCast_of_lt (by have := b.val_lt; omega), ZMod.val_add,
                ZMod.val_natCast_of_lt (by have := a.val_lt; omega), ZMod.val_natCast_of_lt (by omega : 1 < k)] at hv
              apply ZMod.val_injective L
              rw [ZMod.val_add, zmod_val_two (by omega)]
              have ha' := a.val_lt; have hb' := b.val_lt
              by_cases hlt : a.val / 2 + 1 < k
              · rw [Nat.mod_eq_of_lt hlt] at hv; rw [Nat.mod_eq_of_lt (by omega)]; omega
              · have : a.val / 2 + 1 = k := by omega
                rw [this, Nat.mod_self] at hv
                have : a.val + 2 = L := by omega
                rw [this, Nat.mod_self]; omega
            exact hX2 a haf.1 (hab ▸ hbf.1)
          have hb := zmod_forb_1_to_r_le (r := 1) le_rfl (by omega : 2 ≤ k) X0 hX0f; omega
        have h1 : (X.filter fun x => x.val % 2 = 1).card ≤ k / 2 := by
          let X1 : Finset (ZMod k) := (X.filter fun x => x.val % 2 = 1).image fun x => ((x.val / 2 : ℕ) : ZMod k)
          have hX1c : X1.card = (X.filter fun x => x.val % 2 = 1).card := Finset.card_image_of_injOn fun a ha b hb h => by
            rw [Finset.mem_coe, Finset.mem_filter] at ha hb
            have hv := congrArg ZMod.val h
            rw [ZMod.val_natCast_of_lt (by have := a.val_lt; omega), ZMod.val_natCast_of_lt (by have := b.val_lt; omega)] at hv
            exact ZMod.val_injective L (by omega)
          have hX1f : ∀ j ∈ X1, ∀ r : ℕ, 1 ≤ r → r ≤ 1 → j + (r : ZMod k) ∉ X1 := by
            intro j hj r hr1 hr2 hjr; have : r = 1 := (by omega); subst this
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hj
            obtain ⟨b, hb, hbeq⟩ := Finset.mem_image.mp hjr
            have haf := Finset.mem_filter.mp ha; have hbf := Finset.mem_filter.mp hb
            have hab : a + 2 = b := by
              have hv := congrArg ZMod.val hbeq
              rw [ZMod.val_natCast_of_lt (by have := b.val_lt; omega), ZMod.val_add,
                ZMod.val_natCast_of_lt (by have := a.val_lt; omega), ZMod.val_natCast_of_lt (by omega : 1 < k)] at hv
              apply ZMod.val_injective L
              rw [ZMod.val_add, zmod_val_two (by omega)]
              have ha' := a.val_lt; have hb' := b.val_lt
              by_cases hlt : a.val / 2 + 1 < k
              · rw [Nat.mod_eq_of_lt hlt] at hv; rw [Nat.mod_eq_of_lt (by omega)]; omega
              · have : a.val / 2 + 1 = k := by omega
                rw [this, Nat.mod_self] at hv
                have : a.val + 2 = L + 1 := by omega
                rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
            exact hX2 a haf.1 (hab ▸ hbf.1)
          have hb := zmod_forb_1_to_r_le (r := 1) le_rfl (by omega : 2 ≤ k) X1 hX1f; omega
        exact ⟨by omega, by omega⟩
      have hSpar := hpar_le Ss (fun x hx => by simpa using hSs_forb x hx 2 le_rfl (by omega))
      have hTpar := hpar_le Tt (fun x hx => by simpa using hTt_forb x hx 2 le_rfl (by omega))
      have hSsum : Ss0.card + Ss1.card = Ss.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext x; simp only [Ss0, Ss1, Finset.mem_union, Finset.mem_filter]; constructor
          · rintro (h | h) <;> exact h.1
          · intro hx; by_cases h0 : x.val % 2 = 0
            · left; exact ⟨hx, h0⟩
            · right; exact ⟨hx, by omega⟩
        · rw [Finset.disjoint_left]; intro x h0 h1; have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
      have hTsum : Tt0.card + Tt1.card = Tt.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext x; simp only [Tt0, Tt1, Finset.mem_union, Finset.mem_filter]; constructor
          · rintro (h | h) <;> exact h.1
          · intro hx; by_cases h0 : x.val % 2 = 0
            · left; exact ⟨hx, h0⟩
            · right; exact ⟨hx, by omega⟩
        · rw [Finset.disjoint_left]; intro x h0 h1; have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
      -- Pure arithmetic: if `s0 + s1 = S`, `t0 + t1 = T`, `s0, s1, t0, t1 <= M`, then `s0*t0 + s1*t1 <= a1*a2 + b1*b2`!
      have hrearr : Ss0.card * Tt0.card + Ss1.card * Tt1.card ≤ a1 * a2 + b1 * b2 := by
        have h1 : Ss0.card ≤ a1 := le_min (by omega) hSpar.1
        have h2 : Ss1.card ≤ a1 := le_min (by omega) hSpar.2
        have h3 : Tt0.card ≤ a2 := le_min (by omega) hTpar.1
        have h4 : Tt1.card ≤ a2 := le_min (by omega) hTpar.2
        have hb1 : a1 + b1 = Ss.card := by dsimp only [a1, b1]; omega
        have hb2 : a2 + b2 = Tt.card := by dsimp only [a2, b2]; omega
        exact rearr2_nat_le Ss0.card Ss1.card Tt0.card Tt1.card a1 b1 a2 b2 h1 h2 h3 h4 (by omega) (by omega)
      omega
  have hE1_le : E1.card ≤ (if L % 2 = 1 then Ss.card * Tt.card else 2 * (a1 * a2 + b1 * b2)) +
      d * (L - (Ss.card + ((d + 1) * Ss.card + 1) / 2) + (L - (Tt.card + ((d + 1) * Tt.card + 1) / 2))) := by
    have hu := Finset.card_le_card hE1_sub
    have hu2 := Finset.card_union_le (E_core ∪ E_remS) E_remT
    have hu3 := Finset.card_union_le E_core E_remS
    have hmul : d * (L - (Ss.card + ((d + 1) * Ss.card + 1) / 2)) + d * (L - (Tt.card + ((d + 1) * Tt.card + 1) / 2)) =
        d * (L - (Ss.card + ((d + 1) * Ss.card + 1) / 2) + (L - (Tt.card + ((d + 1) * Tt.card + 1) / 2))) := by ring
    omega
  refine le_trans hE1_le (foldl_max_ge_of_mem ?_)
  rw [List.mem_flatMap]
  refine ⟨Ss.card, List.mem_range.mpr (by omega), ?_⟩
  rw [List.mem_map]
  exact ⟨Tt.card, List.mem_range.mpr (by omega), rfl⟩

/-- Unique max `{2}`-free set on odd `ZMod (2*M + 1)`: any `{2}`-free `S ⊆ ZMod (2*M + 1)` of size `M`
is a shift of `S_0 = {4 * j | j ∈ range M}`! -/
private lemma odd_max_forb2_unique {M : ℕ} (hM : 2 ≤ M)
    (S : Finset (ZMod (2 * M + 1))) (hcard : S.card = M)
    (hforb : ∀ x ∈ S, x + 2 ∉ S) :
    ∃ a : ZMod (2 * M + 1), S = (Finset.range M).image fun j : ℕ => a + ((4 * j : ℕ) : ZMod (2 * M + 1)) := by
  let L := 2 * M + 1
  haveI : NeZero L := ⟨by omega⟩
  have hdisj : Disjoint S (S.image (· + 2)) := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz2; exact hforb x hx hz1
  have hu_card : (S ∪ S.image (· + 2)).card = 2 * M := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective S (add_left_injective _), hcard]; omega
  -- Hence there is a UNIQUE uncovered element `c ∉ S ∪ (S + 2)`!
  have hcomp_ne : (Finset.univ \ (S ∪ S.image (· + 2))).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have hcard_d := Finset.card_sdiff_of_subset (Finset.subset_univ (S ∪ S.image (· + 2)))
    rw [hemp, Finset.card_empty, Finset.card_univ, ZMod.card, hu_card] at hcard_d; omega
  obtain ⟨c, hc⟩ := hcomp_ne
  have hc_notS : c ∉ S := fun h => (Finset.mem_sdiff.mp hc).2 (Finset.mem_union_left _ h)
  have hc_notS2 : c ∉ S.image (· + 2) := fun h => (Finset.mem_sdiff.mp hc).2 (Finset.mem_union_right _ h)
  have hcover : ∀ z : ZMod L, z ≠ c → z ∈ S ∨ z - 2 ∈ S := fun z hne => by
    have hmem : z ∈ S ∪ S.image (· + 2) := by
      by_contra hnot
      have hpair : ({c, z} : Finset (ZMod L)) ⊆ Finset.univ \ (S ∪ S.image (· + 2)) := by
        intro w hw; simp at hw; rcases hw with rfl | rfl
        · exact hc
        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
      have h1 := Finset.card_le_card hpair
      rw [Finset.card_pair hne.symm, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card, hu_card] at h1; omega
    rcases Finset.mem_union.mp hmem with hS | hS2
    · exact Or.inl hS
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hS2; exact Or.inr (by simpa using hx)
  -- Induction: for all `j < M`, `c + 2 + 4 * j ∈ S` AND `c + 4 + 4 * j ∉ S`!
  -- First note: for `0 <= k < 2*M`, `c + 2*(k+1) ≠ c` (since `gcd(2, L) = 1` and `1 <= k + 1 <= 2*M < L`)!
  have hstep_ne : ∀ k : ℕ, 1 ≤ k → k < L → c + ((2 * k : ℕ) : ZMod L) ≠ c := by
    intro k hk1 hkL heq
    have h2k : (2 : ZMod L) * (k : ZMod L) = 0 := by push_cast at heq; linear_combination heq
    have hcop : Nat.Coprime 2 L := by
      have h1 : Nat.gcd 2 L ∣ 2 := Nat.gcd_dvd_left 2 L
      have h2 : Nat.gcd 2 L ∣ L := Nat.gcd_dvd_right 2 L
      have hne2 : Nat.gcd 2 L ≠ 2 := by intro h; rw [h] at h2; omega
      have hle2 : Nat.gcd 2 L ≤ 2 := Nat.le_of_dvd (by omega) h1
      have hpos : 0 < Nat.gcd 2 L := Nat.gcd_pos_of_pos_left L (by omega)
      omega
    have hk0 : (k : ZMod L) = 0 := ((ZMod.isUnit_iff_coprime 2 L).mpr hcop).mul_right_eq_zero.mp (by simpa using h2k)
    have hv := congrArg ZMod.val hk0; rw [ZMod.val_natCast_of_lt hkL, ZMod.val_zero] at hv; omega
  have hinS : ∀ j : ℕ, j < M → c + 2 + ((4 * j : ℕ) : ZMod L) ∈ S := by
    intro j; induction j with
    | zero =>
      intro _; simp only [Nat.mul_zero, Nat.cast_zero, add_zero]
      rcases hcover (c + 2) (by convert hstep_ne 1 le_rfl (by omega) using 1; norm_num) with h | h
      · exact h
      · exact absurd (by simpa using h) hc_notS
    | succ j ih =>
      intro hj
      have hj_in := ih (by omega)
      have hnot_mid : c + 2 + ((4 * j : ℕ) : ZMod L) + 2 ∉ S := hforb _ hj_in
      have hne : c + 2 + ((4 * (j + 1) : ℕ) : ZMod L) ≠ c := by
        convert hstep_ne (2 * j + 3) (by omega) (by omega) using 1; push_cast; ring
      rcases hcover _ hne with h | h
      · exact h
      · exact absurd (by convert h using 1; push_cast; ring) hnot_mid
  refine ⟨c + 2, (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
  · intro z hz; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
    exact hinS j (Finset.mem_range.mp hj)
  · rw [hcard, Finset.card_image_of_injOn]
    · simp
    · intro j1 hj1 j2 hj2 heq; rw [Finset.mem_coe, Finset.mem_range] at hj1 hj2
      have h4 : ((4 * j1 : ℕ) : ZMod L) = ((4 * j2 : ℕ) : ZMod L) := add_left_cancel heq
      have hcop4 : Nat.Coprime 4 L := by
        have h1 : Nat.gcd 4 L ∣ 4 := Nat.gcd_dvd_left 4 L
        have h2 : Nat.gcd 4 L ∣ L := Nat.gcd_dvd_right 4 L
        have hle4 : Nat.gcd 4 L ≤ 4 := Nat.le_of_dvd (by omega) h1
        have hpos : 0 < Nat.gcd 4 L := Nat.gcd_pos_of_pos_left L (by omega)
        have hodd_g : Nat.gcd 4 L % 2 = 1 := by
          by_contra he; have hd2 : 2 ∣ Nat.gcd 4 L := by omega
          rcases dvd_trans hd2 h2 with ⟨q, hq⟩; dsimp only [L] at hq; omega
        have hne3 : Nat.gcd 4 L ≠ 3 := by intro h; rw [h] at h1; norm_num at h1
        omega
      have hj : (j1 : ZMod L) = (j2 : ZMod L) := by
        have h' : (4 : ZMod L) * ((j1 : ZMod L) - (j2 : ZMod L)) = 0 := by push_cast at h4; linear_combination h4
        have h0 := ((ZMod.isUnit_iff_coprime 4 L).mpr hcop4).mul_right_eq_zero.mp (by simpa using h')
        linear_combination h0
      have hv := congrArg ZMod.val hj
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv

private lemma tri_sum_eq (M W : ℕ) (hM : 1 ≤ M) :
    (∑ r ∈ Finset.range (2 * M - 1), min (if r < M then r + 1 else 2 * M - 1 - r) W) =
    M * M - (M - W) * (M - W) := by
  have hstep : ∀ k : ℕ, (∑ r ∈ Finset.range k, min (r + 1) W) =
      if k ≤ W then k * (k + 1) / 2 else W * k - W * (W - 1) / 2 := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      split_ifs with h1 h2 h2'
      · have hsum : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
        have hmin : min (k + 1) W = k + 1 := min_eq_left (by omega)
        rw [hmin, hsum, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
      · have hkW : k = W := by omega
        subst hkW; rw [min_eq_right (by omega)]
        rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · have h1 : (t + t) * (t + t + 1) / 2 = t * (2 * t + 1) := by
            have : (t + t) * (t + t + 1) = 2 * (t * (2 * t + 1)) := by ring
            rw [this, Nat.mul_div_right _ (by omega)]
          have h2 : (t + t) * (t + t - 1) / 2 = t * (2 * t - 1) := by
            rcases t with _ | t'
            · simp
            · have : (t' + 1 + (t' + 1)) * (t' + 1 + (t' + 1) - 1) = 2 * ((t' + 1) * (2 * (t' + 1) - 1)) := by
                zify [show 1 ≤ t' + 1 + (t' + 1) by omega, show 1 ≤ 2 * (t' + 1) by omega]; ring
              rw [this, Nat.mul_div_right _ (by omega)]
          rw [h1, h2]; rcases t with _ | t'
          · simp
          · zify [show 1 ≤ 2 * (t' + 1) by omega,
              show (t' + 1) * (2 * (t' + 1) - 1) ≤ (t' + 1 + (t' + 1)) * (t' + 1 + (t' + 1) + 1) from
                Nat.mul_le_mul (by omega) (by omega)]; ring
        · have h1 : (2 * t + 1) * (2 * t + 1 + 1) / 2 = (2 * t + 1) * (t + 1) := by
            have : (2 * t + 1) * (2 * t + 1 + 1) = 2 * ((2 * t + 1) * (t + 1)) := by ring
            rw [this, Nat.mul_div_right _ (by omega)]
          have h2 : (2 * t + 1) * (2 * t + 1 - 1) / 2 = (2 * t + 1) * t := by
            have : (2 * t + 1) * (2 * t + 1 - 1) = 2 * ((2 * t + 1) * t) := by rw [Nat.add_sub_cancel]; ring
            rw [this, Nat.mul_div_right _ (by omega)]
          rw [h1, h2]
          zify [show (2 * t + 1) * t ≤ (2 * t + 1) * (2 * t + 1 + 1) by nlinarith]; ring
      · omega
      · rw [min_eq_right (by omega)]
        have : W * (W - 1) / 2 ≤ W * k := by
          have h1 : W * (W - 1) ≤ 2 * (W * k) := by
            calc W * (W - 1) ≤ W * (2 * k) := Nat.mul_le_mul_left W (by omega)
              _ = 2 * (W * k) := by ring
          omega
        have hmul : W * (k + 1) = W * k + W := by ring
        omega
  have hsplit : (∑ r ∈ Finset.range (2 * M - 1), min (if r < M then r + 1 else 2 * M - 1 - r) W) =
      (∑ r ∈ Finset.range M, min (r + 1) W) + (∑ r ∈ Finset.range (M - 1), min (r + 1) W) := by
    have hunion : Finset.range (2 * M - 1) = Finset.range M ∪ Finset.Ico M (2 * M - 1) := by
      ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range M) (Finset.Ico M (2 * M - 1)) := by
      rw [Finset.disjoint_left]; intro r h1 h2; rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
    rw [hunion, Finset.sum_union hdisj]
    have hs1 : ∑ r ∈ Finset.range M, min (if r < M then r + 1 else 2 * M - 1 - r) W =
        ∑ r ∈ Finset.range M, min (r + 1) W := Finset.sum_congr rfl fun r hr => by rw [if_pos (Finset.mem_range.mp hr)]
    have hs2 : ∑ r ∈ Finset.Ico M (2 * M - 1), min (if r < M then r + 1 else 2 * M - 1 - r) W =
        ∑ r ∈ Finset.range (M - 1), min (r + 1) W := by
      refine Finset.sum_bij (fun r _ => 2 * M - 2 - r) ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_Ico] at hr; exact Finset.mem_range.mpr (by omega)
      · intro r1 hr1 r2 hr2 h; rw [Finset.mem_Ico] at hr1 hr2; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨2 * M - 2 - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro r hr; rw [Finset.mem_Ico] at hr; rw [if_neg (by omega)]; congr 1; omega
    rw [hs1, hs2]
  rw [hsplit, hstep M, hstep (M - 1)]
  have htri_id : ∀ n : ℕ, n * (n + 1) / 2 + (n - 1) * n / 2 = n * n := fun n => by
    rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have h1 : (t + t) * (t + t + 1) / 2 = t * (2 * t + 1) := by
        have : (t + t) * (t + t + 1) = 2 * (t * (2 * t + 1)) := by ring
        rw [this, Nat.mul_div_right _ (by omega)]
      have h2 : (t + t - 1) * (t + t) / 2 = (2 * t - 1) * t := by
        rcases t with _ | t'
        · simp
        · have : (t' + 1 + (t' + 1) - 1) * (t' + 1 + (t' + 1)) = 2 * ((2 * (t' + 1) - 1) * (t' + 1)) := by
            zify [show 1 ≤ t' + 1 + (t' + 1) by omega, show 1 ≤ 2 * (t' + 1) by omega]; ring
          rw [this, Nat.mul_div_right _ (by omega)]
      rw [h1, h2]; rcases t with _ | t'
      · simp
      · zify [show 1 ≤ 2 * (t' + 1) by omega]; ring
    · have h1 : (2 * t + 1) * (2 * t + 1 + 1) / 2 = (2 * t + 1) * (t + 1) := by
        have : (2 * t + 1) * (2 * t + 1 + 1) = 2 * ((2 * t + 1) * (t + 1)) := by ring
        rw [this, Nat.mul_div_right _ (by omega)]
      have h2 : (2 * t + 1 - 1) * (2 * t + 1) / 2 = t * (2 * t + 1) := by
        have : (2 * t + 1 - 1) * (2 * t + 1) = 2 * (t * (2 * t + 1)) := by rw [Nat.add_sub_cancel]; ring
        rw [this, Nat.mul_div_right _ (by omega)]
      rw [h1, h2]; ring
  have hM1 : M - 1 + 1 = M := by omega
  rw [hM1]
  split_ifs with h1 h2 h2'
  · have hMW : M - W = 0 := by omega
    rw [hMW, Nat.zero_mul, Nat.sub_zero]; exact htri_id M
  · omega
  · have hW : W = M - 1 := by omega
    subst hW
    have hdiff : (M - 1) * M = (M - 1) * (M - 1 - 1) + 2 * (M - 1) := by
      rcases M with _ | (_ | M') <;> simp_all <;> ring
    have hdiv : (M - 1) * M / 2 = (M - 1) * (M - 1 - 1) / 2 + (M - 1) := by
      rw [hdiff, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]
    have h3' : M * M - 1 = (M - 1) * M + (M - 1) := by
      zify [show 1 ≤ M by omega, show 1 ≤ M * M by nlinarith]; ring
    have h4' : (M - 1) * (M - 1 - 1) / 2 ≤ (M - 1) * M := by
      have : (M - 1) * (M - 1 - 1) ≤ 2 * ((M - 1) * M) := by
        calc (M - 1) * (M - 1 - 1) ≤ (M - 1) * (2 * M) := Nat.mul_le_mul_left _ (by omega)
          _ = 2 * ((M - 1) * M) := by ring
      omega
    have h5' : M - (M - 1) = 1 := by omega
    rw [h5', one_mul, h3', hdiv]; omega
  · have hevenW : 2 * (W * (W - 1) / 2) = W * (W - 1) := by
      rcases Nat.even_or_odd W with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · rcases t with _ | t'
        · simp
        · have : (t' + 1 + (t' + 1)) * (t' + 1 + (t' + 1) - 1) = 2 * ((t' + 1) * (2 * (t' + 1) - 1)) := by
            zify [show 1 ≤ t' + 1 + (t' + 1) by omega, show 1 ≤ 2 * (t' + 1) by omega]; ring
          rw [this, Nat.mul_div_cancel_left _ (by omega)]
      · have : (2 * t + 1) * (2 * t + 1 - 1) = 2 * ((2 * t + 1) * t) := by rw [Nat.add_sub_cancel]; ring
        rw [this, Nat.mul_div_cancel_left _ (by omega)]
    have hle1 : W * (W - 1) / 2 ≤ W * M := by
      have : W * (W - 1) ≤ 2 * (W * M) := by
        calc W * (W - 1) ≤ W * (2 * M) := Nat.mul_le_mul_left W (by omega)
          _ = 2 * (W * M) := by ring
      omega
    have hle2 : W * (W - 1) / 2 ≤ W * (M - 1) := by
      have : W * (W - 1) ≤ 2 * (W * (M - 1)) := by
        calc W * (W - 1) ≤ W * (2 * (M - 1)) := Nat.mul_le_mul_left W (by omega)
          _ = 2 * (W * (M - 1)) := by ring
      omega
    have halg : W * M + W * (M - 1) + (M - W) * (M - W) = M * M + W * (W - 1) := by
      rcases W with _ | W'
      · simp
      · zify [show W' + 1 ≤ M by omega, show 1 ≤ M by omega, show 1 ≤ W' + 1 by omega]; ring
    omega

/-- Part 5b of `CrossAndChordEngines`: Theorem H4-1C' Rotated-Grid Odd-`L` Degree-Cap Bound (`d = 1`, odd `L = 2*M + 1`). -/
private theorem engine_cross_H4_1C_prime :
    ∀ (m W1 W2 : ℕ) (_hm : 6 ≤ m) (_hodd : (m + 1) % 2 = 1),
      let L := m + 1
      let M := (L - 1) / 2
      ∀ G : SimpleGraph (Fin (L + L) ⊕ Fin (L + L)),
        (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
        (∀ i : Fin L, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) →
        (∀ i : Fin L, G.Adj (Sum.inr ⟨i.val, by omega⟩)
          (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
        (∀ i : Fin L, G.Adj (Sum.inl ⟨L + i.val, by omega⟩) (Sum.inr ⟨L + i.val, by omega⟩)) →
        (∀ i : Fin L, G.Adj (Sum.inr ⟨L + i.val, by omega⟩)
          (Sum.inl ⟨L + (i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
        ¬ (cycleGraph (2 * m) ⊑ G) →
        (∀ x : Fin L, (Finset.univ.filter fun y : Fin L =>
          G.Adj (Sum.inl ⟨L + x.val, by omega⟩) (Sum.inr ⟨y.val, by omega⟩)).card ≤ W1) →
        (∀ y : Fin L, (Finset.univ.filter fun x : Fin L =>
          G.Adj (Sum.inl ⟨L + x.val, by omega⟩) (Sum.inr ⟨y.val, by omega⟩)).card ≤ W2) →
        (∀ x : Fin L, (Finset.univ.filter fun y : Fin L =>
          G.Adj (Sum.inl ⟨x.val, by omega⟩) (Sum.inr ⟨L + y.val, by omega⟩)).card ≤ W2) →
        (∀ y : Fin L, (Finset.univ.filter fun x : Fin L =>
          G.Adj (Sum.inl ⟨x.val, by omega⟩) (Sum.inr ⟨L + y.val, by omega⟩)).card ≤ W1) →
        (Finset.univ.filter fun p : Fin (L + L) × Fin (L + L) =>
          ((p.1.val < L ∧ L ≤ p.2.val) ∨ (L ≤ p.1.val ∧ p.2.val < L)) ∧
            G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
          2 * max (h41cPrimeCaseA L)
            (M * M - (M - min W1 W2) * (M - min W1 W2)) := by
  intro m W1 W2 hm hodd L M G _ h1a h1b h2a h2b hno hW1_21 hW2_21 hW2_12 hW1_12
  have hLM : L = 2 * M + 1 := by omega
  have hM3 : 3 ≤ M := by omega
  haveI : NeZero L := ⟨by omega⟩
  -- Helper proving the single-direction bound for any `G'` with row-cap `Wr` and col-cap `Wc`:
  have hsingle : ∀ (Wr Wc : ℕ) (G' : SimpleGraph (Fin (L + L) ⊕ Fin (L + L))),
      (∀ i : Fin L, G'.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) →
      (∀ i : Fin L, G'.Adj (Sum.inr ⟨i.val, by omega⟩)
        (Sum.inl ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      (∀ i : Fin L, G'.Adj (Sum.inl ⟨L + i.val, by omega⟩) (Sum.inr ⟨L + i.val, by omega⟩)) →
      (∀ i : Fin L, G'.Adj (Sum.inr ⟨L + i.val, by omega⟩)
        (Sum.inl ⟨L + (i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩)) →
      ¬ (cycleGraph (2 * m) ⊑ G') →
      (∀ x : Fin L, (Finset.univ.filter fun y : Fin L =>
        G'.Adj (Sum.inl ⟨L + x.val, by omega⟩) (Sum.inr ⟨y.val, by omega⟩)).card ≤ Wr) →
      (∀ y : Fin L, (Finset.univ.filter fun x : Fin L =>
        G'.Adj (Sum.inl ⟨L + x.val, by omega⟩) (Sum.inr ⟨y.val, by omega⟩)).card ≤ Wc) →
      (Finset.univ.filter fun p : Fin L × Fin L =>
        G'.Adj (Sum.inl ⟨L + p.1.val, by omega⟩) (Sum.inr ⟨p.2.val, by omega⟩)).card ≤
        max (h41cPrimeCaseA L)
          (M * M - (M - min Wr Wc) * (M - min Wr Wc)) := by
    intro Wr Wc G' h1a' h1b' h2a' h2b' hno' hWr hWc
    let E1 : Finset (ZMod L × ZMod L) := Finset.univ.filter fun p =>
      G'.Adj (Sum.inl ⟨L + p.1.val, by have := p.1.val_lt; omega⟩) (Sum.inr ⟨p.2.val, by have := p.2.val_lt; omega⟩)
    have hE1_eq : (Finset.univ.filter fun p : Fin L × Fin L =>
        G'.Adj (Sum.inl ⟨L + p.1.val, by omega⟩) (Sum.inr ⟨p.2.val, by omega⟩)).card = E1.card := by
      refine Finset.card_bij (fun p _ => ((p.1.val : ZMod L), (p.2.val : ZMod L))) ?_ ?_ ?_
      · intro p hp; rw [Finset.mem_filter] at hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [ZMod.val_natCast_of_lt p.1.isLt, ZMod.val_natCast_of_lt p.2.isLt] using hp.2⟩
      · intro p1 _ p2 _ heq; rw [Prod.mk.injEq] at heq
        have h1 := congrArg ZMod.val heq.1; have h2 := congrArg ZMod.val heq.2
        rw [ZMod.val_natCast_of_lt p1.1.isLt, ZMod.val_natCast_of_lt p2.1.isLt] at h1
        rw [ZMod.val_natCast_of_lt p1.2.isLt, ZMod.val_natCast_of_lt p2.2.isLt] at h2
        exact Prod.ext (Fin.ext h1) (Fin.ext h2)
      · intro q hq; rw [Finset.mem_filter] at hq
        exact ⟨(⟨q.1.val, q.1.val_lt⟩, ⟨q.2.val, q.2.val_lt⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.2⟩,
          Prod.ext (ZMod.natCast_zmod_val q.1) (ZMod.natCast_zmod_val q.2)⟩
    rw [hE1_eq]
    have hno_all : ∀ k : ℕ, m ≤ k → k < L → ¬ (cycleGraph (2 * k) ⊑ G') := fun k hk1 hk2 => by
      have : k = m := (by omega); subst this; exact hno'
    have hkill := equal_heavy_diag_kills (by omega) le_rfl G' h1a' h1b' h2a' h2b' hno_all
    dsimp only at hkill
    let Ss : Finset (ZMod L) := Finset.univ.filter fun s => 2 ≤ (E1.filter fun p => p.1 + p.2 = s).card
    let Tt : Finset (ZMod L) := Finset.univ.filter fun t => 2 ≤ (E1.filter fun p => p.1 - p.2 = t).card
    have hSs_forb : ∀ s ∈ Ss, s + 2 ∉ Ss := fun s hs hs2 => by
      have hz : (E1.filter fun p => p.1 + p.2 = s + ((2 : ℕ) : ZMod L)).card = 0 :=
        hkill.1 s (Finset.mem_filter.mp hs).2 2 le_rfl le_rfl
      rw [Nat.cast_ofNat] at hz
      have hge := (Finset.mem_filter.mp hs2).2; omega
    have hTt_forb : ∀ t ∈ Tt, t + 2 ∉ Tt := fun t ht ht2 => by
      have hz : (E1.filter fun p => p.1 - p.2 = t + ((2 : ℕ) : ZMod L)).card = 0 :=
        hkill.2 t (Finset.mem_filter.mp ht).2 2 le_rfl le_rfl
      rw [Nat.cast_ofNat] at hz
      have hge := (Finset.mem_filter.mp ht2).2; omega
    have hSs_leM : Ss.card ≤ M := by
      have h := zmod_forb2_sharp (by omega) Ss hSs_forb; split_ifs at h <;> omega
    have hTt_leM : Tt.card ≤ M := by
      have h := zmod_forb2_sharp (by omega) Tt hTt_forb; split_ifs at h <;> omega
    -- Also `s ∈ Ss` kills BOTH `s + 2` AND `s - 2`!
    -- Wait: why does `|D_s| >= 2` ALSO kill `D_{s - 2}`?!
    -- Because `(x0, y0) ∈ D_{s - 2}` and `(x, y) ∈ D_s`: swapping `(x0, y0) <-> (x, y)` gives `(dx + dy) = 2`!
    -- Even easier: if `D_{s - 2}` is nonempty, pick `p0 ∈ D_{s - 2}`! Among `>= 2` elements of `D_s`, at most `1` has `(p.1 - p0.1) = 1`, so the other has `(p.1 - p0.1) != 1`, giving `C_{2m}`!
    have hkill_neg : ∀ (X : Finset (ZMod L)), (∀ x ∈ X, x + 2 ∉ X) →
        let Z := X.image (· + 2) ∪ X.image (· - 2)
        Disjoint X Z ∧ (if X.card ≥ 1 then X.card + 1 else 0) ≤ Z.card := by
      intro X hXf Z
      have hdisj : Disjoint X Z := by
        rw [Finset.disjoint_left]; intro z hzX hzZ
        rcases Finset.mem_union.mp hzZ with h | h
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h; exact hXf x hx hzX
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h; exact hXf (x - 2) hzX (by simpa using hx)
      refine ⟨hdisj, ?_⟩
      split_ifs with hpos
      · -- If `X` is nonempty and `|X| <= M < L`, then `X.image (· + 2) ≠ X.image (· - 2)` (else `X + 4 = X`, impossible since `gcd(4, L) = 1`!)
        have hne : X.image (· + 2) ≠ X.image (· - 2) := by
          intro heq
          have hshift4 : ∀ x ∈ X, x + 4 ∈ X := fun x hx => by
            have hmem : x + 2 ∈ X.image (· - 2) := heq ▸ Finset.mem_image.mpr ⟨x, hx, rfl⟩
            obtain ⟨y, hy, hyeq⟩ := Finset.mem_image.mp hmem
            have : y = x + 4 := by linear_combination hyeq
            exact this ▸ hy
          obtain ⟨x0, hx0⟩ := Finset.card_pos.mp hpos
          have hall : ∀ k : ℕ, x0 + ((4 * k : ℕ) : ZMod L) ∈ X := fun k => by
            induction k with
            | zero => simpa using hx0
            | succ k ih => have : x0 + ((4 * (k + 1) : ℕ) : ZMod L) = (x0 + ((4 * k : ℕ) : ZMod L)) + 4 := by push_cast; ring
                           rw [this]; exact hshift4 _ ih
          have hcop4 : Nat.Coprime 4 L := by
            have h1 : Nat.gcd 4 L ∣ 4 := Nat.gcd_dvd_left 4 L; have h2 : Nat.gcd 4 L ∣ L := Nat.gcd_dvd_right 4 L
            have hle4 : Nat.gcd 4 L ≤ 4 := Nat.le_of_dvd (by omega) h1
            have hpos4 : 0 < Nat.gcd 4 L := Nat.gcd_pos_of_pos_left L (by omega)
            have hodd_g : Nat.gcd 4 L % 2 = 1 := by
              by_contra he; have hd2 : 2 ∣ Nat.gcd 4 L := by omega
              rcases dvd_trans hd2 h2 with ⟨q, hq⟩; omega
            have hne3 : Nat.gcd 4 L ≠ 3 := by intro h; rw [h] at h1; norm_num at h1
            omega
          have hX_full : L ≤ X.card := by
            have hsub : (Finset.range L).image (fun k : ℕ => x0 + ((4 * k : ℕ) : ZMod L)) ⊆ X := fun z hz => by
              obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hz; exact hall k
            have hc := Finset.card_le_card hsub
            rw [Finset.card_image_of_injOn] at hc
            · simpa using hc
            · intro j1 hj1 j2 hj2 hjeq; rw [Finset.mem_coe, Finset.mem_range] at hj1 hj2
              have h4 : (4 : ZMod L) * ((j1 : ZMod L) - (j2 : ZMod L)) = 0 := by
                have := add_left_cancel hjeq; push_cast at this; linear_combination this
              have hj := ((ZMod.isUnit_iff_coprime 4 L).mpr hcop4).mul_right_eq_zero.mp (by simpa using h4)
              have hv := congrArg ZMod.val (show (j1 : ZMod L) = (j2 : ZMod L) by linear_combination hj)
              rwa [ZMod.val_natCast_of_lt hj1, ZMod.val_natCast_of_lt hj2] at hv
          have hXle := zmod_forb2_sharp (by omega) X hXf; split_ifs at hXle <;> omega
        have hlt : (X.image (· + 2)).card < Z.card := by
          apply Finset.card_lt_card
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, fun heq => hne ?_⟩
          have hsub : X.image (· - 2) ⊆ X.image (· + 2) := heq ▸ Finset.subset_union_right
          exact (Finset.eq_of_subset_of_card_le hsub (by
            rw [Finset.card_image_of_injective X (add_left_injective _),
              Finset.card_image_of_injective X sub_left_injective])).symm
        rw [Finset.card_image_of_injective X (add_left_injective _)] at hlt; omega
      · omega
    -- Also show `s - 2` is killed when `s ∈ Ss` (and `t - 2` when `t ∈ Tt`)!
    have hkill_s_m2 : ∀ s ∈ Ss, (E1.filter fun p => p.1 + p.2 = s - 2).card = 0 := fun s hs => by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro p0 hp0
      have hp0E := (Finset.mem_filter.mp hp0).1; have hp0s := (Finset.mem_filter.mp hp0).2
      have he0 := (Finset.mem_filter.mp hp0E).2
      let Ds := E1.filter fun p => p.1 + p.2 = s
      have hDs2 : 2 ≤ Ds.card := (Finset.mem_filter.mp hs).2
      have hex : ∃ p ∈ Ds, (p.1 - p0.1).val ≠ 1 := by
        by_contra hall; push Not at hall
        have hsub : Ds.card ≤ 1 := by
          have : Ds ⊆ {(p0.1 + 1, s - (p0.1 + 1))} := fun p hp => by
            have h1 := hall p hp; have hps := (Finset.mem_filter.mp hp).2
            have hx : p.1 = p0.1 + 1 := eq_add_of_sub_eq' (ZMod.val_injective L (h1.trans (zmod_val_one (by omega)).symm))
            exact Finset.mem_singleton.mpr (Prod.ext hx (by linear_combination hps - hx))
          exact le_trans (Finset.card_le_card this) (by simp)
        omega
      obtain ⟨p, hpD, hne1⟩ := hex
      have he := (Finset.mem_filter.mp (Finset.mem_filter.mp hpD).1).2
      have hps := (Finset.mem_filter.mp hpD).2
      set x0 : Fin L := ⟨p0.1.val, p0.1.val_lt⟩; set y0 : Fin L := ⟨p0.2.val, p0.2.val_lt⟩
      set x : Fin L := ⟨p.1.val, p.1.val_lt⟩; set y : Fin L := ⟨p.2.val, p.2.val_lt⟩
      set dx := (p.1 - p0.1).val; set dy := (p.2 - p0.2).val
      change dx ≠ 1 at hne1
      have hdx_lt : dx < L := (p.1 - p0.1).val_lt
      have hdy_lt : dy < L := (p.2 - p0.2).val_lt
      have hsum_mod : ((dx + dy : ℕ) : ZMod L) = (2 : ZMod L) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; linear_combination hps - hp0s
      have hsum_cases : dx + dy = 2 ∨ dx + dy = L + 2 := by
        have hv := congrArg ZMod.val hsum_mod
        rw [ZMod.val_natCast, zmod_val_two (by omega)] at hv
        have h1 := (p.1 - p0.1).val_lt; have h2 := (p.2 - p0.2).val_lt
        by_cases hlt : dx + dy < L
        · left; rwa [Nat.mod_eq_of_lt hlt] at hv
        · right; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
      have hdx_ccw : (x0.val + L - x.val) % L = if dx = 0 then 0 else L - dx := by
        by_cases h0 : dx = 0
        · rw [if_pos h0]; have hx : x = x0 := Fin.ext (congrArg ZMod.val (sub_eq_zero.mp (ZMod.val_injective L (h0.trans ZMod.val_zero.symm))))
          rw [hx]; simp
        · rw [if_neg h0]
          have hc : ((x0.val + L - x.val : ℕ) : ZMod L) = ((L - dx : ℕ) : ZMod L) := by
            rw [Nat.cast_sub (by have := x.isLt; omega), Nat.cast_add, ZMod.natCast_self,
              Nat.cast_sub (by have := (p.1 - p0.1).val_lt; omega), ZMod.natCast_self,
              ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
          have hv := congrArg ZMod.val hc; rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt (by omega)] at hv
      have hdy_ccw : (y0.val + L - y.val) % L = if dy = 0 then 0 else L - dy := by
        by_cases h0 : dy = 0
        · rw [if_pos h0]; have hy : y = y0 := Fin.ext (congrArg ZMod.val (sub_eq_zero.mp (ZMod.val_injective L (h0.trans ZMod.val_zero.symm))))
          rw [hy]; simp
        · rw [if_neg h0]
          have hc : ((y0.val + L - y.val : ℕ) : ZMod L) = ((L - dy : ℕ) : ZMod L) := by
            rw [Nat.cast_sub (by have := y.isLt; omega), Nat.cast_add, ZMod.natCast_self,
              Nat.cast_sub (by have := (p.2 - p0.2).val_lt; omega), ZMod.natCast_self,
              ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
          have hv := congrArg ZMod.val hc; rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt (by omega)] at hv
      have hcyc := two_cross_edges_cycle (by omega) (by omega) G' h1a' h1b' h2a' h2b' x0 x y0 y he0 he false false
      dsimp only at hcyc; rw [if_neg (by decide), if_neg (by decide), hdx_ccw, hdy_ccw] at hcyc
      have hlen : (if dx = 0 then 0 else L - dx) + (if dy = 0 then 0 else L - dy) + 1 = m := by
        rcases hsum_cases with h | h <;> split_ifs <;> omega
      rw [hlen] at hcyc; exact hno' (hcyc (by omega))
    have hkill_t_m2 : ∀ t ∈ Tt, (E1.filter fun p => p.1 - p.2 = t - 2).card = 0 := fun t ht => by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro p0 hp0
      have hp0E := (Finset.mem_filter.mp hp0).1; have hp0t := (Finset.mem_filter.mp hp0).2
      have he0 := (Finset.mem_filter.mp hp0E).2
      let Dt := E1.filter fun p => p.1 - p.2 = t
      have hDt2 : 2 ≤ Dt.card := (Finset.mem_filter.mp ht).2
      have hex : ∃ p ∈ Dt, (p.1 - p0.1).val ≠ 1 := by
        by_contra hall; push Not at hall
        have hsub : Dt.card ≤ 1 := by
          have : Dt ⊆ {(p0.1 + 1, p0.1 + 1 - t)} := fun p hp => by
            have h1 := hall p hp; have hpt := (Finset.mem_filter.mp hp).2
            have hx : p.1 = p0.1 + 1 := eq_add_of_sub_eq' (ZMod.val_injective L (h1.trans (zmod_val_one (by omega)).symm))
            exact Finset.mem_singleton.mpr (Prod.ext hx (by linear_combination hx - hpt))
          exact le_trans (Finset.card_le_card this) (by simp)
        omega
      obtain ⟨p, hpD, hne1⟩ := hex
      have he := (Finset.mem_filter.mp (Finset.mem_filter.mp hpD).1).2
      have hpt := (Finset.mem_filter.mp hpD).2
      set x0 : Fin L := ⟨p0.1.val, p0.1.val_lt⟩; set y0 : Fin L := ⟨p0.2.val, p0.2.val_lt⟩
      set x : Fin L := ⟨p.1.val, p.1.val_lt⟩; set y : Fin L := ⟨p.2.val, p.2.val_lt⟩
      set dx := (p.1 - p0.1).val; set dy := (p0.2 - p.2).val
      change dx ≠ 1 at hne1
      have hdx_lt : dx < L := (p.1 - p0.1).val_lt
      have hdy_lt : dy < L := (p0.2 - p.2).val_lt
      have hsum_mod : ((dx + dy : ℕ) : ZMod L) = (2 : ZMod L) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; linear_combination hpt - hp0t
      have hsum_cases : dx + dy = 2 ∨ dx + dy = L + 2 := by
        have hv := congrArg ZMod.val hsum_mod
        rw [ZMod.val_natCast, zmod_val_two (by omega)] at hv
        have h1 := (p.1 - p0.1).val_lt; have h2 := (p0.2 - p.2).val_lt
        by_cases hlt : dx + dy < L
        · left; rwa [Nat.mod_eq_of_lt hlt] at hv
        · right; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
      have hdx_ccw : (x0.val + L - x.val) % L = if dx = 0 then 0 else L - dx := by
        by_cases h0 : dx = 0
        · rw [if_pos h0]; have hx : x = x0 := Fin.ext (congrArg ZMod.val (sub_eq_zero.mp (ZMod.val_injective L (h0.trans ZMod.val_zero.symm))))
          rw [hx]; simp
        · rw [if_neg h0]
          have hc : ((x0.val + L - x.val : ℕ) : ZMod L) = ((L - dx : ℕ) : ZMod L) := by
            rw [Nat.cast_sub (by have := x.isLt; omega), Nat.cast_add, ZMod.natCast_self,
              Nat.cast_sub (by have := (p.1 - p0.1).val_lt; omega), ZMod.natCast_self,
              ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
          have hv := congrArg ZMod.val hc; rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt (by omega)] at hv
      have hdy_cw : (y.val + L - y0.val) % L = if dy = 0 then 0 else L - dy := by
        by_cases h0 : dy = 0
        · rw [if_pos h0]; have hy : y = y0 := Fin.ext (congrArg ZMod.val (sub_eq_zero.mp (ZMod.val_injective L (h0.trans ZMod.val_zero.symm))).symm)
          rw [hy]; simp
        · rw [if_neg h0]
          have hc : ((y.val + L - y0.val : ℕ) : ZMod L) = ((L - dy : ℕ) : ZMod L) := by
            rw [Nat.cast_sub (by have := y0.isLt; omega), Nat.cast_add, ZMod.natCast_self,
              Nat.cast_sub (by have := (p0.2 - p.2).val_lt; omega), ZMod.natCast_self,
              ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
          have hv := congrArg ZMod.val hc; rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt (by omega)] at hv
      have hcyc := two_cross_edges_cycle (by omega) (by omega) G' h1a' h1b' h2a' h2b' x0 x y0 y he0 he false true
      dsimp only at hcyc; rw [if_neg (by decide), if_pos rfl, hdx_ccw, hdy_cw] at hcyc
      have hlen : (if dx = 0 then 0 else L - dx) + (if dy = 0 then 0 else L - dy) + 1 = m := by
        rcases hsum_cases with h | h <;> split_ifs <;> omega
      rw [hlen] at hcyc; exact hno' (hcyc (by omega))
    have hcop2 : Nat.Coprime 2 L := by
      have h1 : Nat.gcd 2 L ∣ 2 := Nat.gcd_dvd_left 2 L; have h2 : Nat.gcd 2 L ∣ L := Nat.gcd_dvd_right 2 L
      have hne2 : Nat.gcd 2 L ≠ 2 := by intro hc; rw [hc] at h2; rcases h2 with ⟨q, hq⟩; omega
      have hle2 : Nat.gcd 2 L ≤ 2 := Nat.le_of_dvd (by omega) h1
      have hpos : 0 < Nat.gcd 2 L := Nat.gcd_pos_of_pos_left L (by omega); omega
    have hu2 := (ZMod.isUnit_iff_coprime 2 L).mpr hcop2
    have hmul2_zero : ∀ z : ZMod L, (2 : ZMod L) * z = 0 → z = 0 := fun z hz =>
      hu2.mul_right_eq_zero.mp (by simpa using hz)
    have hst_inj : Function.Injective (fun p : ZMod L × ZMod L => (p.1 + p.2, p.1 - p.2)) := fun p1 p2 h => by
      rw [Prod.mk.injEq] at h
      have hx0 : p1.1 - p2.1 = 0 := hmul2_zero _ (by linear_combination h.1 + h.2)
      have hy0 : p1.2 - p2.2 = 0 := hmul2_zero _ (by linear_combination h.1 - h.2)
      exact Prod.ext (by linear_combination hx0) (by linear_combination hy0)
    have hZs := hkill_neg Ss hSs_forb; have hZt := hkill_neg Tt hTt_forb
    set Zs := Ss.image (· + 2) ∪ Ss.image (· - 2)
    set Zt := Tt.image (· + 2) ∪ Tt.image (· - 2)
    have hZs_zero : ∀ s ∈ Zs, (E1.filter fun p => p.1 + p.2 = s).card = 0 := fun s hs => by
      rcases Finset.mem_union.mp hs with h | h
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h; exact hkill.1 x (Finset.mem_filter.mp hx).2 2 le_rfl le_rfl
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h; exact hkill_s_m2 x hx
    have hZt_zero : ∀ t ∈ Zt, (E1.filter fun p => p.1 - p.2 = t).card = 0 := fun t ht => by
      rcases Finset.mem_union.mp ht with h | h
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h; exact hkill.2 x (Finset.mem_filter.mp hx).2 2 le_rfl le_rfl
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h; exact hkill_t_m2 x hx
    -- Split Case A (`¬ (Ss.card = M ∧ Tt.card = M)`) vs Case B (`Ss.card = M ∧ Tt.card = M`)!
    by_cases hB : Ss.card = M ∧ Tt.card = M
    · -- **CASE B (`|Ss| = M`, `|Tt| = M`):** `rem_s = rem_t = 0`, so EVERY `p ∈ E1` lies in `Ss × Tt`!
      refine le_trans ?_ (le_max_right _ _)
      have hE1_in_ST : ∀ p ∈ E1, p.1 + p.2 ∈ Ss ∧ p.1 - p.2 ∈ Tt := fun p hp => by
        have hSuZ : (Ss ∪ Zs).card = L := by
          have hle : (Ss ∪ Zs).card ≤ L := by
            have := Finset.card_le_card (Finset.subset_univ (Ss ∪ Zs)); rwa [Finset.card_univ, ZMod.card] at this
          rw [Finset.card_union_of_disjoint hZs.1] at hle ⊢
          have := hZs.2; rw [if_pos (by omega)] at this; omega
        have hTuZ : (Tt ∪ Zt).card = L := by
          have hle : (Tt ∪ Zt).card ≤ L := by
            have := Finset.card_le_card (Finset.subset_univ (Tt ∪ Zt)); rwa [Finset.card_univ, ZMod.card] at this
          rw [Finset.card_union_of_disjoint hZt.1] at hle ⊢
          have := hZt.2; rw [if_pos (by omega)] at this; omega
        have hSuZ_u : Ss ∪ Zs = Finset.univ := Finset.eq_univ_of_card _ (by rw [ZMod.card]; exact hSuZ)
        have hTuZ_u : Tt ∪ Zt = Finset.univ := Finset.eq_univ_of_card _ (by rw [ZMod.card]; exact hTuZ)
        constructor
        · rcases Finset.mem_union.mp (hSuZ_u ▸ Finset.mem_univ (p.1 + p.2)) with h | h
          · exact h
          · exact absurd (hZs_zero _ h) (Finset.card_ne_zero.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩)
        · rcases Finset.mem_union.mp (hTuZ_u ▸ Finset.mem_univ (p.1 - p.2)) with h | h
          · exact h
          · exact absurd (hZt_zero _ h) (Finset.card_ne_zero.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩)
      -- By `odd_max_forb2_unique` via `ZMod.ringEquivCongr hLM`, `Ss = {aL + 4j}`, `Tt = {bL + 4k}`!
      haveI : NeZero (2 * M + 1) := ⟨by omega⟩
      let eLM : ZMod L ≃+* ZMod (2 * M + 1) := ZMod.ringEquivCongr hLM
      have htrans_forb : ∀ (X : Finset (ZMod L)), X.card = M → (∀ x ∈ X, x + 2 ∉ X) →
          ∃ aL : ZMod L, X = (Finset.range M).image fun j : ℕ => aL + ((4 * j : ℕ) : ZMod L) := fun X hXc hXf => by
        obtain ⟨a, ha⟩ := odd_max_forb2_unique (by omega) (X.image eLM)
          (by rw [Finset.card_image_of_injective X eLM.injective]; exact hXc)
          (by
            intro y hy hy2
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
            obtain ⟨x', hx', hxe⟩ := Finset.mem_image.mp hy2
            have hcast : eLM (x + 2) = eLM x' := by rw [map_add, map_ofNat, hxe]
            exact hXf x hx (eLM.injective hcast ▸ hx'))
        refine ⟨eLM.symm a, ?_⟩
        ext z
        constructor
        · intro hz
          have hm : eLM z ∈ (Finset.range M).image fun j : ℕ => a + ((4 * j : ℕ) : ZMod (2 * M + 1)) :=
            ha ▸ Finset.mem_image.mpr ⟨z, hz, rfl⟩
          obtain ⟨j, hj, hje⟩ := Finset.mem_image.mp hm
          refine Finset.mem_image.mpr ⟨j, hj, ?_⟩
          apply eLM.injective
          rw [map_add, eLM.apply_symm_apply, map_natCast]; exact hje
        · intro hz; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
          have hm : eLM (eLM.symm a + ((4 * j : ℕ) : ZMod L)) ∈ X.image eLM := by
            rw [ha, map_add, eLM.apply_symm_apply, map_natCast]
            exact Finset.mem_image.mpr ⟨j, hj, rfl⟩
          obtain ⟨w, hw, hwe⟩ := Finset.mem_image.mp hm
          exact eLM.injective hwe ▸ hw
      obtain ⟨aL, hSs_eq⟩ := htrans_forb Ss hB.1 hSs_forb
      obtain ⟨bL, hTt_eq⟩ := htrans_forb Tt hB.2 hTt_forb
      -- Solve `2 * x0 = aL + bL`, `2 * y0 = aL - bL` via unit `2⁻¹` in `ZMod L`!
      have hu2' := hu2; obtain ⟨u2, hu2_eq⟩ := hu2'
      set x0 : ZMod L := (u2⁻¹ : (ZMod L)ˣ) * (aL + bL)
      set y0 : ZMod L := (u2⁻¹ : (ZMod L)ˣ) * (aL - bL)
      have hx0_2 : 2 * x0 = aL + bL := by
        dsimp only [x0]
        rw [show (2 : ZMod L) = (u2 : ZMod L) by simpa using hu2_eq.symm, ← mul_assoc, Units.mul_inv, one_mul]
      have hy0_2 : 2 * y0 = aL - bL := by
        dsimp only [y0]
        rw [show (2 : ZMod L) = (u2 : ZMod L) by simpa using hu2_eq.symm, ← mul_assoc, Units.mul_inv, one_mul]
      -- Helper: for any `W`, capping the triangle distribution `1, 2, ..., M, ..., 2, 1` at `W` gives `M^2 - (M - W)^2`!
      have htri_sum : ∀ W : ℕ,
          (∑ r ∈ Finset.range (2 * M - 1), min (if r < M then r + 1 else 2 * M - 1 - r) W) =
          M * M - (M - W) * (M - W) := fun W => tri_sum_eq M W (by omega)
      -- Now prove BOTH `E1.card <= M^2 - (M - Wr)^2` (via rows `x0 + 2 * r`) AND `E1.card <= M^2 - (M - Wc)^2` (via cols `y0 + 2 * (j - k)`)!
      have hcap_row : E1.card ≤ M * M - (M - Wr) * (M - Wr) := by
        rw [← htri_sum Wr]
        -- Partition `E1` by `r = j + k ∈ range (2*M - 1)` where `p.1 = x0 + 2*r`!
        let rx (r : ℕ) : ZMod L := x0 + ((2 * r : ℕ) : ZMod L)
        have hrx_inj : Set.InjOn rx (Finset.range (2 * M - 1) : Set ℕ) := by
          intro r1 hr1 r2 hr2 heq; rw [Finset.mem_coe, Finset.mem_range] at hr1 hr2
          have h2 : (2 : ZMod L) * ((r1 : ZMod L) - (r2 : ZMod L)) = 0 := by
            have := add_left_cancel heq; push_cast at this; linear_combination this
          have hr : (r1 : ZMod L) = (r2 : ZMod L) := sub_eq_zero.mp (hmul2_zero _ h2)
          have hv := congrArg ZMod.val hr
          rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
        have hE1_rows : ∀ p ∈ E1, ∃ r ∈ Finset.range (2 * M - 1), p.1 = rx r := fun p hp => by
          obtain ⟨hs, ht⟩ := hE1_in_ST p hp
          rw [hSs_eq] at hs; rw [hTt_eq] at ht
          obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hs; obtain ⟨k, hk, hkeq⟩ := Finset.mem_image.mp ht
          rw [Finset.mem_range] at hj hk
          refine ⟨j + k, Finset.mem_range.mpr (by omega), ?_⟩
          have h2p : (2 : ZMod L) * (p.1 - rx (j + k)) = 0 := by
            dsimp only [rx]; push_cast at hjeq hkeq ⊢
            linear_combination -hjeq - hkeq - hx0_2
          exact sub_eq_zero.mp (hmul2_zero _ h2p)
        have hpart : E1.card = ∑ r ∈ Finset.range (2 * M - 1), (E1.filter fun p => p.1 = rx r).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext p; simp only [Finset.mem_biUnion, Finset.mem_filter]
            exact ⟨fun hp => by obtain ⟨r, hr, hrx⟩ := hE1_rows p hp; exact ⟨r, hr, hp, hrx⟩, fun ⟨_, _, hp, _⟩ => hp⟩
          · intro r1 hr1 r2 hr2 hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
            exact hne (hrx_inj hr1 hr2 ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
        rw [hpart]
        refine Finset.sum_le_sum fun r hr => le_min ?_ ?_
        · -- Row `rx r` has `<= (if r < M then r + 1 else 2 * M - 1 - r)` elements in `Ss × Tt`!
          have hsub : (E1.filter fun p => p.1 = rx r).card ≤
              ((Finset.range M).filter fun j => j ≤ r ∧ r - j < M).card := by
            refine Finset.card_le_card_of_injOn (fun p : ZMod L × ZMod L =>
              if h : p.1 + p.2 ∈ Ss then (Finset.mem_image.mp (hSs_eq ▸ h)).choose else 0) ?_ ?_
            · intro p hp; rw [Finset.mem_coe, Finset.mem_filter] at hp
              have hST := hE1_in_ST p hp.1
              simp only [dif_pos hST.1]
              set j := (Finset.mem_image.mp (hSs_eq ▸ hST.1)).choose
              have hj_spec := (Finset.mem_image.mp (hSs_eq ▸ hST.1)).choose_spec
              obtain ⟨k, hk, hkeq⟩ := Finset.mem_image.mp (hTt_eq ▸ hST.2)
              rw [Finset.mem_range] at hk
              have hj_lt : j < M := Finset.mem_range.mp hj_spec.1
              have hjk : j + k = r := by
                have h2eq : (2 : ZMod L) * ((j + k : ℕ) : ZMod L) = (2 : ZMod L) * (r : ZMod L) := by
                  have hjs : aL + ((4 * j : ℕ) : ZMod L) = p.1 + p.2 := hj_spec.2
                  have h1 : (2 : ZMod L) * p.1 = (aL + bL) + 4 * ((j + k : ℕ) : ZMod L) := by
                    push_cast at hjs hkeq ⊢; linear_combination -hjs - hkeq
                  have h2 : (2 : ZMod L) * p.1 = (aL + bL) + 4 * (r : ZMod L) := by
                    rw [hp.2]; dsimp only [rx]; push_cast; linear_combination hx0_2
                  have h4 : (4 : ZMod L) * (((j + k : ℕ) : ZMod L) - (r : ZMod L)) = 0 := by linear_combination h2 - h1
                  have h2' : (2 : ZMod L) * ((2 : ZMod L) * (((j + k : ℕ) : ZMod L) - (r : ZMod L))) = 0 := by linear_combination h4
                  have h0 := hmul2_zero _ h2'
                  linear_combination h0
                have hr' : ((j + k : ℕ) : ZMod L) = (r : ZMod L) :=
                  sub_eq_zero.mp (hmul2_zero _ (by linear_combination h2eq))
                have hv := congrArg ZMod.val hr'
                rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by rw [Finset.mem_range] at hr; omega)] at hv; exact hv
              exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, by omega, by omega⟩)
            · intro p1 hp1 p2 hp2 heq; rw [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
              have hST1 := hE1_in_ST p1 hp1.1; have hST2 := hE1_in_ST p2 hp2.1
              simp only [dif_pos hST1.1, dif_pos hST2.1] at heq
              have h1s := (Finset.mem_image.mp (hSs_eq ▸ hST1.1)).choose_spec.2
              have h2s := (Finset.mem_image.mp (hSs_eq ▸ hST2.1)).choose_spec.2
              rw [heq] at h1s
              have hs_eq : p1.1 + p1.2 = p2.1 + p2.2 := h1s.symm.trans h2s
              have hx_eq : p1.1 = p2.1 := hp1.2.trans hp2.2.symm
              exact Prod.ext hx_eq (by linear_combination hs_eq - hx_eq)
          refine le_trans hsub ?_
          rw [Finset.mem_range] at hr
          by_cases hrM : r < M
          · rw [if_pos hrM]
            have : (Finset.range M).filter (fun j => j ≤ r ∧ r - j < M) = Finset.range (r + 1) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
            rw [this, Finset.card_range]
          · rw [if_neg hrM]
            have : (Finset.range M).filter (fun j => j ≤ r ∧ r - j < M) = Finset.Ico (r + 1 - M) M := by
              ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
            rw [this, Nat.card_Ico]; omega
        · -- Row degree cap `<= Wr`:
          have hle := hWr ⟨(rx r).val, (rx r).val_lt⟩
          refine le_trans ?_ hle
          refine Finset.card_le_card_of_injOn (fun p : ZMod L × ZMod L => (⟨p.2.val, p.2.val_lt⟩ : Fin L)) ?_ ?_
          · intro p hp; rw [Finset.mem_coe, Finset.mem_filter] at hp
            have hadj := (Finset.mem_filter.mp hp.1).2; simp only [hp.2] at hadj
            exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)
          · intro p1 hp1 p2 hp2 heq; rw [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
            exact Prod.ext (hp1.2.trans hp2.2.symm) (ZMod.val_injective L (Fin.mk.inj heq))
      have hcap_col : E1.card ≤ M * M - (M - Wc) * (M - Wc) := by
        rw [← htri_sum Wc]
        -- Partition `E1` by `r = j + (M - 1 - k) ∈ range (2*M - 1)` where `p.2 = y0 + 2*(j - k) = (y0 - 2*(M - 1)) + 2*r`!
        let cy (r : ℕ) : ZMod L := y0 - ((2 * (M - 1) : ℕ) : ZMod L) + ((2 * r : ℕ) : ZMod L)
        have hcy_inj : Set.InjOn cy (Finset.range (2 * M - 1) : Set ℕ) := by
          intro r1 hr1 r2 hr2 heq; rw [Finset.mem_coe, Finset.mem_range] at hr1 hr2
          have h2 : (2 : ZMod L) * ((r1 : ZMod L) - (r2 : ZMod L)) = 0 := by
            have := add_left_cancel heq; push_cast at this; linear_combination this
          have hr : (r1 : ZMod L) = (r2 : ZMod L) := sub_eq_zero.mp (hmul2_zero _ h2)
          have hv := congrArg ZMod.val hr
          rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
        have hE1_cols : ∀ p ∈ E1, ∃ r ∈ Finset.range (2 * M - 1), p.2 = cy r := fun p hp => by
          obtain ⟨hs, ht⟩ := hE1_in_ST p hp
          rw [hSs_eq] at hs; rw [hTt_eq] at ht
          obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hs; obtain ⟨k, hk, hkeq⟩ := Finset.mem_image.mp ht
          rw [Finset.mem_range] at hj hk
          refine ⟨j + (M - 1 - k), Finset.mem_range.mpr (by omega), ?_⟩
          have h2p : (2 : ZMod L) * (p.2 - cy (j + (M - 1 - k))) = 0 := by
            dsimp only [cy]
            have hsub : ((M - 1 - k : ℕ) : ZMod L) = ((M - 1 : ℕ) : ZMod L) - (k : ZMod L) := Nat.cast_sub (by omega)
            push_cast at hjeq hkeq ⊢; rw [hsub]
            linear_combination -hjeq + hkeq - hy0_2
          exact sub_eq_zero.mp (hmul2_zero _ h2p)
        have hpart : E1.card = ∑ r ∈ Finset.range (2 * M - 1), (E1.filter fun p => p.2 = cy r).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext p; simp only [Finset.mem_biUnion, Finset.mem_filter]
            exact ⟨fun hp => by obtain ⟨r, hr, hcy⟩ := hE1_cols p hp; exact ⟨r, hr, hp, hcy⟩, fun ⟨_, _, hp, _⟩ => hp⟩
          · intro r1 hr1 r2 hr2 hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
            exact hne (hcy_inj hr1 hr2 ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
        rw [hpart]
        refine Finset.sum_le_sum fun r hr => le_min ?_ ?_
        · have hsub : (E1.filter fun p => p.2 = cy r).card ≤
              ((Finset.range M).filter fun j => j ≤ r ∧ r - j < M).card := by
            refine Finset.card_le_card_of_injOn (fun p : ZMod L × ZMod L =>
              if h : p.1 + p.2 ∈ Ss then (Finset.mem_image.mp (hSs_eq ▸ h)).choose else 0) ?_ ?_
            · intro p hp; rw [Finset.mem_coe, Finset.mem_filter] at hp
              have hST := hE1_in_ST p hp.1; simp only [dif_pos hST.1]
              set j := (Finset.mem_image.mp (hSs_eq ▸ hST.1)).choose
              have hj_spec := (Finset.mem_image.mp (hSs_eq ▸ hST.1)).choose_spec
              obtain ⟨k, hk, hkeq⟩ := Finset.mem_image.mp (hTt_eq ▸ hST.2)
              rw [Finset.mem_range] at hk
              have hj_lt : j < M := Finset.mem_range.mp hj_spec.1
              have hjk : j + (M - 1 - k) = r := by
                have h2eq : (2 : ZMod L) * ((j + (M - 1 - k) : ℕ) : ZMod L) = (2 : ZMod L) * (r : ZMod L) := by
                  have hsub : ((M - 1 - k : ℕ) : ZMod L) = ((M - 1 : ℕ) : ZMod L) - (k : ZMod L) := Nat.cast_sub (by omega)
                  have hjs : aL + ((4 * j : ℕ) : ZMod L) = p.1 + p.2 := hj_spec.2
                  have h1 : (2 : ZMod L) * p.2 = (aL - bL) - 4 * ((M - 1 : ℕ) : ZMod L) + 4 * ((j + (M - 1 - k) : ℕ) : ZMod L) := by
                    push_cast at hjs hkeq ⊢; rw [hsub]; linear_combination -hjs + hkeq
                  have h2 : (2 : ZMod L) * p.2 = (aL - bL) - 4 * ((M - 1 : ℕ) : ZMod L) + 4 * (r : ZMod L) := by
                    rw [hp.2]; dsimp only [cy]; push_cast; linear_combination hy0_2
                  have h4 : (4 : ZMod L) * (((j + (M - 1 - k) : ℕ) : ZMod L) - (r : ZMod L)) = 0 := by linear_combination h2 - h1
                  have h0 := hmul2_zero _ (show (2 : ZMod L) * ((2 : ZMod L) * (((j + (M - 1 - k) : ℕ) : ZMod L) - (r : ZMod L))) = 0 by linear_combination h4)
                  linear_combination h0
                have hr' : ((j + (M - 1 - k) : ℕ) : ZMod L) = (r : ZMod L) :=
                  sub_eq_zero.mp (hmul2_zero _ (by linear_combination h2eq))
                have hv := congrArg ZMod.val hr'
                rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by rw [Finset.mem_range] at hr; omega)] at hv; exact hv
              exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, by omega, by omega⟩)
            · intro p1 hp1 p2 hp2 heq; rw [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
              have hST1 := hE1_in_ST p1 hp1.1; have hST2 := hE1_in_ST p2 hp2.1
              simp only [dif_pos hST1.1, dif_pos hST2.1] at heq
              have h1s := (Finset.mem_image.mp (hSs_eq ▸ hST1.1)).choose_spec.2
              have h2s := (Finset.mem_image.mp (hSs_eq ▸ hST2.1)).choose_spec.2
              rw [heq] at h1s
              have hs_eq : p1.1 + p1.2 = p2.1 + p2.2 := h1s.symm.trans h2s
              have hy_eq : p1.2 = p2.2 := hp1.2.trans hp2.2.symm
              exact Prod.ext (by linear_combination hs_eq - hy_eq) hy_eq
          refine le_trans hsub ?_
          rw [Finset.mem_range] at hr
          by_cases hrM : r < M
          · rw [if_pos hrM]
            have : (Finset.range M).filter (fun j => j ≤ r ∧ r - j < M) = Finset.range (r + 1) := by
              ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
            rw [this, Finset.card_range]
          · rw [if_neg hrM]
            have : (Finset.range M).filter (fun j => j ≤ r ∧ r - j < M) = Finset.Ico (r + 1 - M) M := by
              ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
            rw [this, Nat.card_Ico]; omega
        · have hle := hWc ⟨(cy r).val, (cy r).val_lt⟩
          refine le_trans ?_ hle
          refine Finset.card_le_card_of_injOn (fun p : ZMod L × ZMod L => (⟨p.1.val, p.1.val_lt⟩ : Fin L)) ?_ ?_
          · intro p hp; rw [Finset.mem_coe, Finset.mem_filter] at hp
            have hadj := (Finset.mem_filter.mp hp.1).2; simp only [hp.2] at hadj
            exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)
          · intro p1 hp1 p2 hp2 heq; rw [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
            exact Prod.ext (ZMod.val_injective L (Fin.mk.inj heq)) (hp1.2.trans hp2.2.symm)
      rcases le_total Wr Wc with hrc | hcr
      · rw [min_eq_left hrc]; exact hcap_row
      · rw [min_eq_right hcr]; exact hcap_col
    · -- **CASE A (`¬ (Ss.card = M ∧ Tt.card = M)`):** `E1.card <= Ss.card * Tt.card + rem_s + rem_t <= h41cPrimeCaseA L`!
      refine le_trans ?_ (le_max_left _ _)
      let E_core := E1.filter fun p => p.1 + p.2 ∈ Ss ∧ p.1 - p.2 ∈ Tt
      let E_remS := E1.filter fun p => p.1 + p.2 ∉ Ss
      let E_remT := E1.filter fun p => p.1 - p.2 ∉ Tt
      have hE1_sub : E1 ⊆ E_core ∪ E_remS ∪ E_remT := fun p hp => by
        simp only [E_core, E_remS, E_remT, Finset.mem_union, Finset.mem_filter]
        by_cases hs : p.1 + p.2 ∈ Ss
        · by_cases ht : p.1 - p.2 ∈ Tt
          · exact Or.inl (Or.inl ⟨hp, hs, ht⟩)
          · exact Or.inr ⟨hp, ht⟩
        · exact Or.inl (Or.inr ⟨hp, hs⟩)
      have hcore_le : E_core.card ≤ Ss.card * Tt.card := by
        have hsub : E_core.image (fun p => (p.1 + p.2, p.1 - p.2)) ⊆ Ss ×ˢ Tt := fun z hz => by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz; exact Finset.mem_product.mpr (Finset.mem_filter.mp hp).2
        have hc := Finset.card_le_card hsub
        rwa [Finset.card_image_of_injective E_core hst_inj, Finset.card_product] at hc
      have hremS_le : E_remS.card ≤ L - (Ss.card + if Ss.card ≥ 1 then Ss.card + 1 else 0) := by
        let RemS := Finset.univ \ (Ss ∪ Zs)
        have hRemS_card : RemS.card ≤ L - (Ss.card + if Ss.card ≥ 1 then Ss.card + 1 else 0) := by
          have : RemS.card = L - (Ss ∪ Zs).card := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card]
          rw [this, Finset.card_union_of_disjoint hZs.1]; have := hZs.2; omega
        have hpart : E_remS.card = ∑ s ∈ RemS, (E1.filter fun p => p.1 + p.2 = s).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext p; simp only [E_remS, RemS, Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_univ, true_and,
              Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro ⟨hpE, hnotS⟩; refine ⟨p.1 + p.2, ?_, hpE, rfl⟩
              rintro (hS | hZ)
              · exact hnotS hS
              · exact absurd (hZs_zero _ hZ) (Finset.card_ne_zero.mpr ⟨p, Finset.mem_filter.mpr ⟨hpE, rfl⟩⟩)
            · rintro ⟨s, hnot, hpE, rfl⟩; exact ⟨hpE, fun hS => hnot (Or.inl hS)⟩
          · intro s1 _ s2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        rw [hpart]
        calc _ ≤ ∑ _s ∈ RemS, 1 := Finset.sum_le_sum fun s hs => by
              have hnotS : s ∉ Ss := fun hS => (Finset.mem_sdiff.mp hs).2 (Finset.mem_union_left _ hS)
              simp only [Ss, Finset.mem_filter, Finset.mem_univ, true_and] at hnotS; omega
          _ = RemS.card := by simp
          _ ≤ _ := hRemS_card
      have hremT_le : E_remT.card ≤ L - (Tt.card + if Tt.card ≥ 1 then Tt.card + 1 else 0) := by
        let RemT := Finset.univ \ (Tt ∪ Zt)
        have hRemT_card : RemT.card ≤ L - (Tt.card + if Tt.card ≥ 1 then Tt.card + 1 else 0) := by
          have : RemT.card = L - (Tt ∪ Zt).card := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card]
          rw [this, Finset.card_union_of_disjoint hZt.1]; have := hZt.2; omega
        have hpart : E_remT.card = ∑ t ∈ RemT, (E1.filter fun p => p.1 - p.2 = t).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext p; simp only [E_remT, RemT, Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_univ, true_and,
              Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro ⟨hpE, hnotT⟩; refine ⟨p.1 - p.2, ?_, hpE, rfl⟩
              rintro (hT | hZ)
              · exact hnotT hT
              · exact absurd (hZt_zero _ hZ) (Finset.card_ne_zero.mpr ⟨p, Finset.mem_filter.mpr ⟨hpE, rfl⟩⟩)
            · rintro ⟨t, hnot, hpE, rfl⟩; exact ⟨hpE, fun hT => hnot (Or.inl hT)⟩
          · intro t1 _ t2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro p h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        rw [hpart]
        calc _ ≤ ∑ _t ∈ RemT, 1 := Finset.sum_le_sum fun t ht => by
              have hnotT : t ∉ Tt := fun hT => (Finset.mem_sdiff.mp ht).2 (Finset.mem_union_left _ hT)
              simp only [Tt, Finset.mem_filter, Finset.mem_univ, true_and] at hnotT; omega
          _ = RemT.card := by simp
          _ ≤ _ := hRemT_card
      have hE1_le : E1.card ≤ Ss.card * Tt.card +
          (L - (Ss.card + if Ss.card ≥ 1 then Ss.card + 1 else 0)) +
          (L - (Tt.card + if Tt.card ≥ 1 then Tt.card + 1 else 0)) := by
        have h1 := Finset.card_le_card hE1_sub
        have h2 := Finset.card_union_le (E_core ∪ E_remS) E_remT
        have h3 := Finset.card_union_le E_core E_remS; omega
      unfold h41cPrimeCaseA
      refine le_trans hE1_le (foldl_max_ge_of_mem ?_)
      rw [List.mem_flatMap]
      refine ⟨Ss.card, List.mem_range.mpr (by omega), ?_⟩
      rw [List.mem_map]
      refine ⟨Tt.card, List.mem_range.mpr (by omega), ?_⟩
      have hB' : ¬ (Ss.card = (L - 1) / 2 ∧ Tt.card = (L - 1) / 2) := hB
      simp only [if_neg hB']
  -- Combine both directions (`E_21` directly + `E_12` via `revIdx`/`swapEmb`, which swaps `W1 <-> W2`, keeping `min W1 W2` identical!)
  let revIdx : Fin (L + L) → Fin (L + L) := fun x =>
    if h : x.val < L then ⟨L - 1 - x.val, by omega⟩ else ⟨L + (L - 1 - (x.val - L)), by have := x.isLt; omega⟩
  have hrev_inv : ∀ x, revIdx (revIdx x) = x := fun x => by
    have hx := x.isLt; dsimp only [revIdx]; split_ifs with h1 h2 h2'
    · exact Fin.ext (by dsimp; omega)
    · dsimp at h2; omega
    · dsimp at h2'; omega
    · exact Fin.ext (by dsimp; omega)
  let swapEmb : Fin (L + L) ⊕ Fin (L + L) → Fin (L + L) ⊕ Fin (L + L) := fun
    | Sum.inl x => Sum.inr (revIdx x)
    | Sum.inr y => Sum.inl (revIdx y)
  have hswap_inj : Function.Injective swapEmb := fun u v h => by
    cases u <;> cases v <;> simp [swapEmb] at h
    · exact congrArg Sum.inl (Function.LeftInverse.injective hrev_inv h)
    · exact congrArg Sum.inr (Function.LeftInverse.injective hrev_inv h)
  let G' : SimpleGraph (Fin (L + L) ⊕ Fin (L + L)) := G.comap swapEmb
  have hdir1 := hsingle W1 W2 G h1a h1b h2a h2b hno hW1_21 hW2_21
  have hdir2 : (Finset.univ.filter fun p : Fin L × Fin L =>
      G'.Adj (Sum.inl ⟨L + p.1.val, by omega⟩) (Sum.inr ⟨p.2.val, by omega⟩)).card ≤
      max (h41cPrimeCaseA L)
        (M * M - (M - min W1 W2) * (M - min W1 W2)) := by
    refine hsingle W1 W2 G' ?_ ?_ ?_ ?_ (fun ⟨c⟩ => hno ⟨⟨⟨swapEmb ∘ c.toHom, fun h => c.toHom.map_rel h⟩, hswap_inj.comp c.injective⟩⟩) ?_ ?_
    · intro i; change G.Adj (Sum.inr (revIdx ⟨i.val, by omega⟩)) (Sum.inl (revIdx ⟨i.val, by omega⟩))
      dsimp only [revIdx]; rw [dif_pos i.isLt]; exact (h1a ⟨L - 1 - i.val, by omega⟩).symm
    · intro i; have hi := i.isLt
      change G.Adj (Sum.inl (revIdx ⟨i.val, by omega⟩))
        (Sum.inr (revIdx ⟨(i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩))
      dsimp only [revIdx]; rw [dif_pos hi, dif_pos (Nat.mod_lt _ (by omega))]
      have hstep := h1b ⟨L - 1 - (i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩
      convert hstep.symm using 2; apply Fin.ext; dsimp
      by_cases hlast : i.val + 1 = L
      · rw [hlast, Nat.mod_self, Nat.sub_zero, Nat.sub_add_cancel (by omega), Nat.mod_self]; omega
      · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < L)]
        have : L - 1 - (i.val + 1) + 1 = L - 1 - i.val := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
    · intro i; change G.Adj (Sum.inr (revIdx ⟨L + i.val, by omega⟩)) (Sum.inl (revIdx ⟨L + i.val, by omega⟩))
      dsimp only [revIdx]; rw [dif_neg (by omega)]
      convert (h2a ⟨L - 1 - i.val, by omega⟩).symm using 2 <;> (apply Fin.ext; dsimp; omega)
    · intro i; have hi := i.isLt
      change G.Adj (Sum.inl (revIdx ⟨L + i.val, by omega⟩))
        (Sum.inr (revIdx ⟨L + (i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩))
      dsimp only [revIdx]; rw [dif_neg (by omega), dif_neg (by omega)]
      have hstep := h2b ⟨L - 1 - (i.val + 1) % L, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L); omega⟩
      convert hstep.symm using 2
      · apply Fin.ext; dsimp
        by_cases hlast : i.val + 1 = L
        · rw [hlast, Nat.mod_self, Nat.sub_zero, Nat.sub_add_cancel (by omega), Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < L)]
          have : L - 1 - (i.val + 1) + 1 = L - 1 - i.val := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]; omega
      · apply Fin.ext; dsimp; omega
    · -- Row degree in `G'` = col degree of `E_12` in `G` (`<= W1`? Wait: check!)
      -- `G'.Adj (inl (L + x)) (inr y)` = `G.Adj (inr (L + (L - 1 - x))) (inl (L - 1 - y))` = `G.Adj (inl (L - 1 - y)) (inr (L + (L - 1 - x)))`!
      -- Fixing `x` (so `y' = L - 1 - x` on `C_2` right side!) counts `x' = L - 1 - y` on `C_1` left side -> bounded by `hW1_12` (`<= W1`)!
      -- Fixing `y` (so `x' = L - 1 - y` on `C_1` left side!) counts `y' = L - 1 - x` on `C_2` right side -> bounded by `hW2_12` (`<= W2`)!
      -- OH! So `(Wr, Wc) = (W1, W2)` AGAIN (even cleaner, no `min_comm` needed — just pass `W1 W2`!)
      intro x; refine le_trans ?_ (hW1_12 ⟨L - 1 - x.val, by omega⟩)
      refine Finset.card_le_card_of_injOn (fun y : Fin L => (⟨L - 1 - y.val, by omega⟩ : Fin L)) ?_ ?_
      · intro y hy; rw [Finset.mem_coe, Finset.mem_filter] at hy
        have hadj : G.Adj (Sum.inr (revIdx ⟨L + x.val, by omega⟩)) (Sum.inl (revIdx ⟨y.val, by omega⟩)) := hy.2
        dsimp only [revIdx] at hadj; rw [dif_neg (by omega), dif_pos y.isLt] at hadj
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        convert hadj.symm using 2; apply Fin.ext; dsimp; omega
      · intro y1 _ y2 _ h; have := Fin.mk.inj h; exact Fin.ext (by have := y1.isLt; have := y2.isLt; omega)
    · intro y; refine le_trans ?_ (hW2_12 ⟨L - 1 - y.val, by omega⟩)
      refine Finset.card_le_card_of_injOn (fun x : Fin L => (⟨L - 1 - x.val, by omega⟩ : Fin L)) ?_ ?_
      · intro x hx; rw [Finset.mem_coe, Finset.mem_filter] at hx
        have hadj : G.Adj (Sum.inr (revIdx ⟨L + x.val, by omega⟩)) (Sum.inl (revIdx ⟨y.val, by omega⟩)) := hx.2
        dsimp only [revIdx] at hadj; rw [dif_neg (by omega), dif_pos y.isLt] at hadj
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        convert hadj.symm using 2; apply Fin.ext; dsimp; omega
      · intro x1 _ x2 _ h; have := Fin.mk.inj h; exact Fin.ext (by have := x1.isLt; have := x2.isLt; omega)
  -- Glue `E_21` and `E_12` just like `cross_dual_double`!
  let Eall := Finset.univ.filter fun p : Fin (L + L) × Fin (L + L) =>
    ((p.1.val < L ∧ L ≤ p.2.val) ∨ (L ≤ p.1.val ∧ p.2.val < L)) ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
  let E_12 := Finset.univ.filter fun p : Fin (L + L) × Fin (L + L) =>
    p.1.val < L ∧ L ≤ p.2.val ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
  let E_21 := Finset.univ.filter fun p : Fin (L + L) × Fin (L + L) =>
    L ≤ p.1.val ∧ p.2.val < L ∧ G.Adj (Sum.inl p.1) (Sum.inr p.2)
  have hsub : Eall ⊆ E_12 ∪ E_21 := fun p hp => by
    simp only [Eall, E_12, E_21, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rcases hp.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨h1, h2, hp.2⟩
    · right; exact ⟨h1, h2, hp.2⟩
  have hE21_le : E_21.card ≤ (Finset.univ.filter fun p : Fin L × Fin L =>
      G.Adj (Sum.inl ⟨L + p.1.val, by omega⟩) (Sum.inr ⟨p.2.val, by omega⟩)).card := by
    refine Finset.card_le_card_of_injOn (fun p : Fin (L + L) × Fin (L + L) =>
      if h : L ≤ p.1.val ∧ p.2.val < L then (⟨p.1.val - L, by have := p.1.isLt; omega⟩, ⟨p.2.val, h.2⟩)
      else (⟨0, by omega⟩, ⟨0, by omega⟩)) ?_ ?_
    · intro p hp; rw [Finset.mem_coe, Finset.mem_filter] at hp
      have hc : L ≤ p.1.val ∧ p.2.val < L := ⟨hp.2.1, hp.2.2.1⟩
      simp only [dif_pos hc, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      convert hp.2.2.2 using 2; apply Fin.ext; dsimp; omega
    · intro p1 hp1 p2 hp2 heq; rw [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
      have hc1 : L ≤ p1.1.val ∧ p1.2.val < L := ⟨hp1.2.1, hp1.2.2.1⟩
      have hc2 : L ≤ p2.1.val ∧ p2.2.val < L := ⟨hp2.2.1, hp2.2.2.1⟩
      simp only [dif_pos hc1, dif_pos hc2, Prod.mk.injEq] at heq
      exact Prod.ext (Fin.ext (by have := Fin.mk.inj heq.1; omega)) (Fin.ext (Fin.mk.inj heq.2))
  have hE12_le : E_12.card ≤ (Finset.univ.filter fun p : Fin L × Fin L =>
      G'.Adj (Sum.inl ⟨L + p.1.val, by omega⟩) (Sum.inr ⟨p.2.val, by omega⟩)).card := by
    refine Finset.card_le_card_of_injOn (fun p : Fin (L + L) × Fin (L + L) =>
      if h : p.1.val < L ∧ L ≤ p.2.val then (⟨L - 1 - (p.2.val - L), by have := p.2.isLt; omega⟩, ⟨L - 1 - p.1.val, by omega⟩)
      else (⟨0, by omega⟩, ⟨0, by omega⟩)) ?_ ?_
    · intro p hp; rw [Finset.mem_coe, Finset.mem_filter] at hp
      have hc : p.1.val < L ∧ L ≤ p.2.val := ⟨hp.2.1, hp.2.2.1⟩
      simp only [dif_pos hc, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      change G.Adj (Sum.inr (revIdx ⟨L + (L - 1 - (p.2.val - L)), by have := p.2.isLt; omega⟩))
        (Sum.inl (revIdx ⟨L - 1 - p.1.val, by omega⟩))
      dsimp only [revIdx]; rw [dif_neg (by omega), dif_pos (by omega)]
      convert hp.2.2.2.symm using 2
      · apply Fin.ext; dsimp; have := p.2.isLt; omega
      · apply Fin.ext; dsimp; omega
    · intro p1 hp1 p2 hp2 heq; rw [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
      have hc1 : p1.1.val < L ∧ L ≤ p1.2.val := ⟨hp1.2.1, hp1.2.2.1⟩
      have hc2 : p2.1.val < L ∧ L ≤ p2.2.val := ⟨hp2.2.1, hp2.2.2.1⟩
      simp only [dif_pos hc1, dif_pos hc2, Prod.mk.injEq] at heq
      have := p1.2.isLt; have := p2.2.isLt
      exact Prod.ext (Fin.ext (by have := Fin.mk.inj heq.2; omega)) (Fin.ext (by have := Fin.mk.inj heq.1; omega))
  have htot := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  change Eall.card ≤ _; omega

/- ### Part 6: Universal Pure-`Int` Tensor-Product PSD Delsarte Bound -/

/-- Part 6 of `CrossAndChordEngines`: Universal Pure-`Int` Tensor-Product PSD Delsarte Bound! -/
private theorem engine_delsarte_tensor :
    ∀ (m d1 d2 : ℕ) (_hm : 5 ≤ m) (_hd1 : 1 ≤ d1) (_hd12 : d1 ≤ d2),
      let L1 := m + d1
      let L2 := m + d2
      ∀ G : SimpleGraph (Fin (L1 + L2) ⊕ Fin (L1 + L2)),
        (∀ u v, G.Adj u v → (u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) →
        (∀ i : Fin L1, G.Adj (Sum.inl ⟨i.val, by omega⟩) (Sum.inr ⟨i.val, by omega⟩)) →
        (∀ i : Fin L1, G.Adj (Sum.inr ⟨i.val, by omega⟩)
          (Sum.inl ⟨(i.val + 1) % L1, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L1); omega⟩)) →
        (∀ i : Fin L2, G.Adj (Sum.inl ⟨L1 + i.val, by omega⟩) (Sum.inr ⟨L1 + i.val, by omega⟩)) →
        (∀ i : Fin L2, G.Adj (Sum.inr ⟨L1 + i.val, by omega⟩)
          (Sum.inl ⟨L1 + (i.val + 1) % L2, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < L2); omega⟩)) →
        (∀ k : ℕ, m ≤ k → k < L1 → ¬ (cycleGraph (2 * k) ⊑ G)) →
        ∀ (terms : List ((Fin L2 → ℤ) × (Fin L2 → ℤ) × (Fin L1 → ℤ) × (Fin L1 → ℤ) × ℕ))
          (D_hi M1 : ℤ), 0 < M1 →
          (∀ (x : Fin L2) (y : Fin L1),
            (terms.map fun t => (t.2.2.2.2 : ℤ) *
              (t.1 x * t.1 x + t.2.1 x * t.2.1 x) *
              (t.2.2.1 y * t.2.2.1 y + t.2.2.2.1 y * t.2.2.2.1 y)).sum ≤ D_hi) →
          (∀ (x x' : Fin L2) (y y' : Fin L1),
            (x ≠ x' ∨ y ≠ y') →
            isForbDelsarte m d1 d2
              ((x.val + L2 - x'.val) % L2) ((y.val + L1 - y'.val) % L1) = false →
            (terms.map fun t => (t.2.2.2.2 : ℤ) *
              (t.1 x * t.1 x' + t.2.1 x * t.2.1 x') *
              (t.2.2.1 y * t.2.2.1 y' + t.2.2.2.1 y * t.2.2.2.1 y')).sum ≤ -M1) →
          (Finset.univ.filter fun p : Fin (L1 + L2) × Fin (L1 + L2) =>
            ((p.1.val < L1 ∧ L1 ≤ p.2.val) ∨ (L1 ≤ p.1.val ∧ p.2.val < L1)) ∧
              G.Adj (Sum.inl p.1) (Sum.inr p.2)).card ≤
            2 * (1 + (D_hi / M1).toNat) := by
  intro m d1 d2 hm hd1 hd12 L1 L2 G _ h1a h1b h2a h2b hno terms D_hi M1 hM1 hdiag hoff
  refine cross_dual_double (by omega) (by omega) G h1a h1b h2a h2b (1 + (D_hi / M1).toNat) ?_
  intro G' h1a' h1b' h2a' h2b' hsub
  have hno' : ∀ k : ℕ, m ≤ k → k < L1 → ¬ (cycleGraph (2 * k) ⊑ G') := fun k h1 h2 hc => hno k h1 h2 (hsub _ hc)
  let E1 : Finset (Fin L2 × Fin L1) := Finset.univ.filter fun p =>
    G'.Adj (Sum.inl ⟨L1 + p.1.val, by omega⟩) (Sum.inr ⟨p.2.val, by omega⟩)
  -- Step 1: Any two distinct `(x, y), (x', y') ∈ E1` have `isForbDelsarte = false`!
  have hno_forb : ∀ p ∈ E1, ∀ q ∈ E1, p ≠ q →
      isForbDelsarte m d1 d2
        ((p.1.val + L2 - q.1.val) % L2) ((p.2.val + L1 - q.2.val) % L1) = false := by
    intro p hp q hq hpq
    have hep := (Finset.mem_filter.mp hp).2; have heq := (Finset.mem_filter.mp hq).2
    set dx := (p.1.val + L2 - q.1.val) % L2; set dy := (p.2.val + L1 - q.2.val) % L1
    have hdx_lt : dx < L2 := Nat.mod_lt _ (by omega); have hdy_lt : dy < L1 := Nat.mod_lt _ (by omega)
    have hdx_ccw : (q.1.val + L2 - p.1.val) % L2 = if dx = 0 then 0 else L2 - dx := by
      haveI : NeZero L2 := ⟨by omega⟩
      by_cases h0 : dx = 0
      · rw [if_pos h0]
        have hpeq : p.1 = q.1 := by
          have hc : ((p.1.val + L2 - q.1.val : ℕ) : ZMod L2) = 0 := by
            rw [← ZMod.natCast_mod, show (p.1.val + L2 - q.1.val) % L2 = 0 from h0]; simp
          rw [Nat.cast_sub (by have := q.1.isLt; omega), Nat.cast_add, ZMod.natCast_self] at hc
          have hv := congrArg ZMod.val (show (p.1.val : ZMod L2) = (q.1.val : ZMod L2) by linear_combination hc)
          rw [ZMod.val_natCast_of_lt p.1.isLt, ZMod.val_natCast_of_lt q.1.isLt] at hv; exact Fin.ext hv
        rw [hpeq]; simp
      · rw [if_neg h0]
        have hc : ((q.1.val + L2 - p.1.val : ℕ) : ZMod L2) = ((L2 - dx : ℕ) : ZMod L2) := by
          rw [Nat.cast_sub (by have := p.1.isLt; omega), Nat.cast_add, ZMod.natCast_self,
            Nat.cast_sub (by omega), ZMod.natCast_self]
          have hdxz : (dx : ZMod L2) = (p.1.val : ZMod L2) - (q.1.val : ZMod L2) := by
            dsimp only [dx]; rw [ZMod.natCast_mod, Nat.cast_sub (by have := q.1.isLt; omega), Nat.cast_add, ZMod.natCast_self]; ring
          rw [hdxz]; ring
        have hv := congrArg ZMod.val hc; rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt (by omega)] at hv
    have hdy_ccw : (q.2.val + L1 - p.2.val) % L1 = if dy = 0 then 0 else L1 - dy := by
      haveI : NeZero L1 := ⟨by omega⟩
      by_cases h0 : dy = 0
      · rw [if_pos h0]
        have hpeq : p.2 = q.2 := by
          have hc : ((p.2.val + L1 - q.2.val : ℕ) : ZMod L1) = 0 := by
            rw [← ZMod.natCast_mod, show (p.2.val + L1 - q.2.val) % L1 = 0 from h0]; simp
          rw [Nat.cast_sub (by have := q.2.isLt; omega), Nat.cast_add, ZMod.natCast_self] at hc
          have hv := congrArg ZMod.val (show (p.2.val : ZMod L1) = (q.2.val : ZMod L1) by linear_combination hc)
          rw [ZMod.val_natCast_of_lt p.2.isLt, ZMod.val_natCast_of_lt q.2.isLt] at hv; exact Fin.ext hv
        rw [hpeq]; simp
      · rw [if_neg h0]
        have hc : ((q.2.val + L1 - p.2.val : ℕ) : ZMod L1) = ((L1 - dy : ℕ) : ZMod L1) := by
          rw [Nat.cast_sub (by have := p.2.isLt; omega), Nat.cast_add, ZMod.natCast_self,
            Nat.cast_sub (by omega), ZMod.natCast_self]
          have hdyz : (dy : ZMod L1) = (p.2.val : ZMod L1) - (q.2.val : ZMod L1) := by
            dsimp only [dy]; rw [ZMod.natCast_mod, Nat.cast_sub (by have := q.2.isLt; omega), Nat.cast_add, ZMod.natCast_self]; ring
          rw [hdyz]; ring
        have hv := congrArg ZMod.val hc; rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt (by omega)] at hv
    have htt := two_cross_edges_cycle (by omega) (by omega) G' h1a' h1b' h2a' h2b' q.1 p.1 q.2 p.2 heq hep true true
    have htf := two_cross_edges_cycle (by omega) (by omega) G' h1a' h1b' h2a' h2b' q.1 p.1 q.2 p.2 heq hep true false
    have hft := two_cross_edges_cycle (by omega) (by omega) G' h1a' h1b' h2a' h2b' q.1 p.1 q.2 p.2 heq hep false true
    have hff := two_cross_edges_cycle (by omega) (by omega) G' h1a' h1b' h2a' h2b' q.1 p.1 q.2 p.2 heq hep false false
    dsimp only at htt htf hft hff
    rw [if_pos rfl, if_pos rfl] at htt
    rw [if_pos rfl, if_neg (by decide)] at htf
    rw [if_neg (by decide), if_pos rfl] at hft
    rw [if_neg (by decide), if_neg (by decide)] at hff
    rw [hdy_ccw] at htf hff
    rw [hdx_ccw] at hft hff
    change 3 ≤ dx + dy + 1 → cycleGraph (2 * (dx + dy + 1)) ⊑ G' at htt
    change 3 ≤ dx + (if dy = 0 then 0 else L1 - dy) + 1 → cycleGraph (2 * (dx + (if dy = 0 then 0 else L1 - dy) + 1)) ⊑ G' at htf
    change 3 ≤ (if dx = 0 then 0 else L2 - dx) + dy + 1 → cycleGraph (2 * ((if dx = 0 then 0 else L2 - dx) + dy + 1)) ⊑ G' at hft
    unfold isForbDelsarte
    dsimp only
    split_ifs with h00 hdx0 hdy0
    · rfl
    · simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      have hdy_pos : dy ≠ 0 := by omega
      rw [hdx0] at htt htf
      rw [if_neg hdy_pos] at htf
      refine ⟨fun ⟨h1, h2⟩ => hno' (1 + dy) h1 h2 (by rw [show 1 + dy = 0 + dy + 1 by omega]; exact htt (by omega)),
              fun ⟨h1, h2⟩ => hno' (1 + L1 - dy) h1 h2 (by rw [show 1 + L1 - dy = 0 + (L1 - dy) + 1 by omega]; exact htf (by omega))⟩
    · simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      have hdx_pos : dx ≠ 0 := by omega
      rw [hdy0] at htt hft
      rw [if_neg hdx_pos] at hft
      refine ⟨fun ⟨h1, h2⟩ => hno' (1 + dx) h1 h2 (by rw [show 1 + dx = dx + 0 + 1 by omega]; exact htt (by omega)),
              fun ⟨h1, h2⟩ => hno' (1 + L2 - dx) h1 h2 (by rw [show 1 + L2 - dx = L2 - dx + 0 + 1 by omega]; exact hft (by omega))⟩
    · simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      rw [if_neg hdy0] at htf hff
      rw [if_neg hdx0] at hft hff
      refine ⟨⟨⟨fun ⟨h1, h2⟩ => hno' (1 + dx + dy) h1 h2 (by rw [show 1 + dx + dy = dx + dy + 1 by omega]; exact htt (by omega)),
                fun ⟨h1, h2⟩ => hno' (1 + dx + L1 - dy) h1 h2 (by rw [show 1 + dx + L1 - dy = dx + (L1 - dy) + 1 by omega]; exact htf (by omega))⟩,
               fun ⟨h1, h2⟩ => hno' (1 + L2 - dx + dy) h1 h2 (by rw [show 1 + L2 - dx + dy = L2 - dx + dy + 1 by omega]; exact hft (by omega))⟩,
              fun ⟨h1, h2⟩ => hno' (1 + L2 - dx + L1 - dy) h1 h2 (by rw [show 1 + L2 - dx + L1 - dy = L2 - dx + (L1 - dy) + 1 by omega]; exact hff (by omega))⟩
  -- Step 2: Pure-`Int` sum-of-4-squares PSD inequality!
  let K (p q : Fin L2 × Fin L1) : ℤ :=
    (terms.map fun t => (t.2.2.2.2 : ℤ) *
      (t.1 p.1 * t.1 q.1 + t.2.1 p.1 * t.2.1 q.1) *
      (t.2.2.1 p.2 * t.2.2.1 q.2 + t.2.2.2.1 p.2 * t.2.2.2.1 q.2)).sum
  have hPSD : 0 ≤ ∑ p ∈ E1, ∑ q ∈ E1, K p q := by
    -- Prove by induction on `terms`!
    dsimp only [K]; clear hdiag hoff K
    induction terms with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons]
      simp_rw [Finset.sum_add_distrib]
      have hterm : 0 ≤ ∑ p ∈ E1, ∑ q ∈ E1, (t.2.2.2.2 : ℤ) *
          (t.1 p.1 * t.1 q.1 + t.2.1 p.1 * t.2.1 q.1) *
          (t.2.2.1 p.2 * t.2.2.1 q.2 + t.2.2.2.1 p.2 * t.2.2.2.1 q.2) := by
        set S1 := ∑ p ∈ E1, t.1 p.1 * t.2.2.1 p.2
        set S2 := ∑ p ∈ E1, t.1 p.1 * t.2.2.2.1 p.2
        set S3 := ∑ p ∈ E1, t.2.1 p.1 * t.2.2.1 p.2
        set S4 := ∑ p ∈ E1, t.2.1 p.1 * t.2.2.2.1 p.2
        have hsq : ∑ p ∈ E1, ∑ q ∈ E1, (t.2.2.2.2 : ℤ) *
            (t.1 p.1 * t.1 q.1 + t.2.1 p.1 * t.2.1 q.1) *
            (t.2.2.1 p.2 * t.2.2.1 q.2 + t.2.2.2.1 p.2 * t.2.2.2.1 q.2) =
            (t.2.2.2.2 : ℤ) * (S1 * S1 + S2 * S2 + S3 * S3 + S4 * S4) := by
          have h1 : S1 * S1 = ∑ p ∈ E1, ∑ q ∈ E1, (t.1 p.1 * t.2.2.1 p.2) * (t.1 q.1 * t.2.2.1 q.2) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => by rw [Finset.mul_sum]
          have h2 : S2 * S2 = ∑ p ∈ E1, ∑ q ∈ E1, (t.1 p.1 * t.2.2.2.1 p.2) * (t.1 q.1 * t.2.2.2.1 q.2) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => by rw [Finset.mul_sum]
          have h3 : S3 * S3 = ∑ p ∈ E1, ∑ q ∈ E1, (t.2.1 p.1 * t.2.2.1 p.2) * (t.2.1 q.1 * t.2.2.1 q.2) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => by rw [Finset.mul_sum]
          have h4 : S4 * S4 = ∑ p ∈ E1, ∑ q ∈ E1, (t.2.1 p.1 * t.2.2.2.1 p.2) * (t.2.1 q.1 * t.2.2.2.1 q.2) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => by rw [Finset.mul_sum]
          rw [h1, h2, h3, h4, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by ring
        rw [hsq]
        exact mul_nonneg (Nat.cast_nonneg _)
          (add_nonneg (add_nonneg (add_nonneg (mul_self_nonneg S1) (mul_self_nonneg S2)) (mul_self_nonneg S3)) (mul_self_nonneg S4))
      exact add_nonneg hterm ih
  -- Step 3: Upper-bound `∑ p ∈ E1, ∑ q ∈ E1, K p q <= |E1| * D_hi - |E1| * (|E1| - 1) * M1`!
  have hUB : ∑ p ∈ E1, ∑ q ∈ E1, K p q ≤ (E1.card : ℤ) * D_hi - (E1.card : ℤ) * ((E1.card : ℤ) - 1) * M1 := by
    have hinner : ∀ p ∈ E1, ∑ q ∈ E1, K p q ≤ D_hi - ((E1.card : ℤ) - 1) * M1 := by
      intro p hp
      rw [← Finset.add_sum_erase E1 (K p) hp]
      have hd : K p p ≤ D_hi := hdiag p.1 p.2
      have ho : ∑ q ∈ E1.erase p, K p q ≤ ∑ _q ∈ E1.erase p, (-M1) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hqE := Finset.mem_of_mem_erase hq
        have hne : p ≠ q := (Finset.ne_of_mem_erase hq).symm
        have hne_or : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by by_contra h; push Not at h; exact hne (Prod.ext h.1 h.2)
        exact hoff p.1 q.1 p.2 q.2 hne_or (hno_forb p hp q hqE hne)
      rw [Finset.sum_const, Finset.card_erase_of_mem hp, nsmul_eq_mul] at ho
      have hpos : 1 ≤ E1.card := Finset.card_pos.mpr ⟨p, hp⟩
      have hcast : ((E1.card - 1 : ℕ) : ℤ) = (E1.card : ℤ) - 1 := Nat.cast_sub hpos
      rw [hcast] at ho; linarith
    calc ∑ p ∈ E1, ∑ q ∈ E1, K p q
        ≤ ∑ _p ∈ E1, (D_hi - ((E1.card : ℤ) - 1) * M1) := Finset.sum_le_sum hinner
      _ = (E1.card : ℤ) * (D_hi - ((E1.card : ℤ) - 1) * M1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (E1.card : ℤ) * D_hi - (E1.card : ℤ) * ((E1.card : ℤ) - 1) * M1 := by ring
  by_cases hE0 : E1.card = 0
  · change E1.card ≤ _; rw [hE0]; omega
  · have hpos : (0 : ℤ) < (E1.card : ℤ) := by omega
    have hprod : (E1.card : ℤ) * (((E1.card : ℤ) - 1) * M1) ≤ (E1.card : ℤ) * D_hi := by linarith
    have hdiv : ((E1.card : ℤ) - 1) * M1 ≤ D_hi := le_of_mul_le_mul_left hprod hpos
    have hq : (E1.card : ℤ) - 1 ≤ D_hi / M1 := Int.le_ediv_of_mul_le hM1 hdiv
    change E1.card ≤ 1 + (D_hi / M1).toNat
    omega

end Erdos556EvenFinH2R1H1

end

theorem OMA.solution : OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos556_erdos_556_R1_H3_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1.H1
  exact ⟨Erdos556EvenFinH2R1H1.engine_dCSharp,
   Erdos556EvenFinH2R1H1.engine_eCSharp,
   Erdos556EvenFinH2R1H1.engine_chordkill_d1,
   Erdos556EvenFinH2R1H1.engine_chordkill_d2,
   Erdos556EvenFinH2R1H1.engine_cross_H3_2,
   Erdos556EvenFinH2R1H1.engine_cross_H3_1_gen,
   Erdos556EvenFinH2R1H1.engine_cross_H4_1C_prime,
   Erdos556EvenFinH2R1H1.engine_delsarte_tensor⟩
