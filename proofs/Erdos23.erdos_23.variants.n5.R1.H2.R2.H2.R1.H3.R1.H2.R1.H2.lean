import OMAReductions.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H2_R1

-- Credit: @AvPrince26

/-!
A contradiction from the exterior degree profile. Write R = Bᶜ, t for
degree inside R, s for degree into B and d = t + s. The thirteen rows
have totals 54 for t and m + 27 for d. The neighborhood weight bound
is w = m - 26.

In addition to the total weight of the exterior neighborhoods, we use
their excess over the reference weights 6 on B and c on R. For each
row this excess is paid by the shortfalls of its neighbors. This yields
two inequalities, for c = 9 and c = 10. On each exterior edge the two
supports in B are disjoint, giving a further moment inequality.

The vertices with a profitable single move form a clique, so their
total profit is at most two. We also try removing one vertex b from
B before moving a subset of its neighbors. Finally sum integer
inequalities for the finitely many local degree types. Separate
certificates cover the cases with and without an isolated vertex in R.
-/

open SimpleGraph Finset
open OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H2_R1

namespace Outer27

lemma few_gains (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (R : Finset (Fin 25))
    (tf : G.CliqueFree 3)
    (move : ∀ I : Finset (Fin 25), I ⊆ R →
      (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) →
      (∑ x ∈ I, (2 * (G.neighborFinset x ∩ R).card - G.degree x)) ≤ 1) :
    (∑ x ∈ R, (2 * (G.neighborFinset x ∩ R).card - G.degree x)) ≤ 2 := by
  let g : Fin 25 → ℕ := fun x => 2 * (G.neighborFinset x ∩ R).card - G.degree x
  change (∑ x ∈ R, g x) ≤ 2
  by_cases h : ∃ x ∈ R, g x ≠ 0
  · obtain ⟨x, hx, hg⟩ := h
    have one : g x ≤ 1 := by
      have h₁ : (∑ y ∈ ({x} : Finset (Fin 25)), g y) ≤ 1 :=
        move {x} (singleton_subset_iff.mpr hx) (by simp)
      rwa [sum_singleton] at h₁
    have rest : (∑ y ∈ R \ G.neighborFinset x, g y) = g x := by
      refine sum_eq_single_of_mem x (mem_sdiff.mpr ⟨hx, G.notMem_neighborFinset_self x⟩) ?_
      intro y hy hyx
      obtain ⟨hyR, hyN⟩ := mem_sdiff.mp hy
      have hxy : ¬ G.Adj x y := fun e => hyN ((G.mem_neighborFinset x y).mpr e)
      have hyx' : ¬ G.Adj y x := fun e => hxy e.symm
      have sub : ({y, x} : Finset (Fin 25)) ⊆ R :=
        insert_subset_iff.mpr ⟨hyR, singleton_subset_iff.mpr hx⟩
      have pair : (∑ z ∈ ({y, x} : Finset (Fin 25)), g z) ≤ 1 := by
        refine move {y, x} sub ?_
        intro a ha b hb
        simp only [mem_insert, mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        all_goals first | exact G.irrefl | assumption
      rw [sum_insert (show y ∉ ({x} : Finset (Fin 25)) by simpa using hyx),
        sum_singleton] at pair
      omega
    have near : (∑ y ∈ R ∩ G.neighborFinset x, g y) ≤ 1 := by
      refine move (R ∩ G.neighborFinset x) (fun _ hy => (mem_inter.mp hy).1) ?_
      intro a ha b hb
      exact independent_neighbors G tf x a (mem_inter.mp ha).2 b (mem_inter.mp hb).2
    have split : (∑ y ∈ R \ G.neighborFinset x, g y) +
        (∑ y ∈ R ∩ G.neighborFinset x, g y) = ∑ y ∈ R, g y := by
      rw [← sum_union (disjoint_sdiff_inter _ _), sdiff_union_inter]
    rw [← split, rest]
    exact Nat.add_le_add one near
  · have zero : ∀ x ∈ R, g x = 0 := fun x hx => by
      by_contra hn
      exact h ⟨x, hx, hn⟩
    rw [sum_eq_zero zero]
    exact Nat.zero_le _

-- Delete b before making profitable moves inside its neighborhood.
lemma one_flip (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (B : Finset (Fin 25)) (tf : G.CliqueFree 3)
    (bi : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (bad : ∀ S : Finset (Fin 25), (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤
      G.edgeFinset.card)
    (eq : (∑ b ∈ B, G.degree b) + 27 = G.edgeFinset.card)
    (b : Fin 25) (hb : b ∈ B) :
    (∑ x ∈ G.neighborFinset b, (2 * (G.neighborFinset x ∩ Bᶜ).card + 2 - G.degree x)) ≤
      G.degree b + 1 := by
  let A := B.erase b
  let I := G.neighborFinset b
  have ab : A ⊆ B := erase_subset b B
  have ai : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y :=
    fun x hx y hy => bi x (ab hx) y (ab hy)
  have ii : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := independent_neighbors G tf b
  have ib : I ⊆ Bᶜ := all_outside G B bi b hb
  have sub : I ⊆ Aᶜ := fun x hx => mem_compl.mpr fun h => mem_compl.mp (ib hx) (ab h)
  have bound := moves G A ai bad I sub ii
  have refund : (∑ x ∈ G.neighborFinset b,
      (2 * (G.neighborFinset x ∩ Bᶜ).card + 2 - G.degree x)) =
      ∑ x ∈ I, (2 * (G.neighborFinset x ∩ Aᶜ).card - G.degree x) := by
    refine sum_congr rfl fun x hx => ?_
    have hxb : b ∈ G.neighborFinset x :=
      (G.mem_neighborFinset x b).mpr ((G.mem_neighborFinset b x).mp hx).symm
    have ins : G.neighborFinset x ∩ Aᶜ = insert b (G.neighborFinset x ∩ Bᶜ) := by
      ext y
      by_cases h : y = b
      · subst y
        exact iff_of_true (mem_inter.mpr ⟨hxb, mem_compl.mpr (notMem_erase b B)⟩)
          (mem_insert_self _ _)
      · simp [A, h]
    have out : b ∉ G.neighborFinset x ∩ Bᶜ :=
      fun h => mem_compl.mp (mem_inter.mp h).2 hb
    rw [ins, card_insert_of_notMem out]
    omega
  have paid : (∑ x ∈ A, G.degree x) + G.degree b = ∑ x ∈ B, G.degree x :=
    sum_erase_add B (fun x => G.degree x) hb
  rw [refund]
  omega

lemma reference (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj]
    (B : Finset (Fin 25)) (bi : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (w c : ℕ) (bound : ∀ v, (∑ y ∈ G.neighborFinset v, G.degree y) ≤ w) :
    (∑ x ∈ Bᶜ, (6 * (G.neighborFinset x ∩ B).card +
      c * (G.neighborFinset x ∩ Bᶜ).card - w)) ≤
    (∑ x ∈ Bᶜ, (G.neighborFinset x ∩ Bᶜ).card * (c - G.degree x)) +
    (∑ x ∈ B, G.degree x * (6 - G.degree x)) := by
  have whole (b : Fin 25) (hb : b ∈ B) :
      (G.neighborFinset b ∩ Bᶜ).card = G.degree b := by
    rw [inter_eq_left.mpr (all_outside G B bi b hb), card_neighborFinset_eq_degree]
  have same : (∑ x ∈ B, G.degree x * (6 - G.degree x)) =
      (∑ x ∈ B, (G.neighborFinset x ∩ Bᶜ).card * (6 - G.degree x)) := by
    refine sum_congr rfl fun x hx => ?_
    rw [whole x hx]
  rw [same, ← weighted_flip G Bᶜ Bᶜ (fun x => c - G.degree x),
    ← weighted_flip G Bᶜ B (fun x => 6 - G.degree x), ← sum_add_distrib]
  refine sum_le_sum fun x _ => Nat.sub_le_iff_le_add.mpr ?_
  have split : (∑ y ∈ G.neighborFinset x ∩ Bᶜ, G.degree y) +
      (∑ y ∈ G.neighborFinset x ∩ B, G.degree y) ≤ w := by
    rw [← sum_union (disjoint_left.mpr fun y hy hz =>
      mem_compl.mp (mem_inter.mp hy).2 (mem_inter.mp hz).2)]
    exact le_trans (sum_le_sum_of_subset (union_subset inter_subset_left inter_subset_left)) (bound x)
  have pay (U : Finset (Fin 25)) (a : ℕ) :
      a * U.card ≤ (∑ y ∈ U, (a - G.degree y)) + ∑ y ∈ U, G.degree y := by
    rw [Nat.mul_comm, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    omega
  have left := pay (G.neighborFinset x ∩ B) 6
  have right := pay (G.neighborFinset x ∩ Bᶜ) c
  omega

lemma supports (G : SimpleGraph (Fin 25)) [DecidableRel G.Adj] (B : Finset (Fin 25))
    (tf : G.CliqueFree 3) (size : B.card = 12) :
    (∑ x ∈ Bᶜ, (G.neighborFinset x ∩ Bᶜ).card * ((G.neighborFinset x ∩ B).card - 8)^2) ≤
      ∑ x ∈ Bᶜ, (G.neighborFinset x ∩ Bᶜ).card * (4 - (G.neighborFinset x ∩ B).card)^2 := by
  rw [← weighted_flip G Bᶜ Bᶜ (fun x => ((G.neighborFinset x ∩ B).card - 8)^2)]
  refine sum_le_sum fun x _ => ?_
  rw [← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun y hy => Nat.pow_le_pow_left ?_ 2
  have hxy := (G.mem_neighborFinset x y).mp (mem_inter.mp hy).1
  have sep : Disjoint (G.neighborFinset y ∩ B) (G.neighborFinset x ∩ B) := by
    refine disjoint_left.mpr fun z hyz hxz => ?_
    exact tf {x,y,z} (is3Clique_triple_iff.mpr ⟨hxy,
      (G.mem_neighborFinset x z).mp (mem_inter.mp hxz).1,
      (G.mem_neighborFinset y z).mp (mem_inter.mp hyz).1⟩)
  have h := card_le_card (show (G.neighborFinset y ∩ B) ∪ (G.neighborFinset x ∩ B) ⊆ B from
    union_subset inter_subset_right inter_subset_right)
  rw [card_union_of_disjoint sep, size] at h
  omega

/- The checks are over t = 0,...,6 and d = 0,...,12, not over graphs. -/
set_option maxHeartbeats 2400000 in
lemma obstruction (R B : Finset (Fin 25)) (t s d : Fin 25 → ℕ) (m : ℕ)
    (lo : 97 ≤ m) (hi : m ≤ 99) (nr : R.card = 13) (nb : B.card = 12)
    (total : (∑ x ∈ R, t x) = 54) (degR : (∑ x ∈ R, d x) = m + 27)
    (degB : (∑ x ∈ B, d x) + 27 = m)
    (bounded : ∀ x ∈ B, d x ≤ 8)
    (types : ∀ x ∈ R, t x ≤ d x ∧ d x ≤ 12 ∧ 2 * t x ≤ d x + 1 ∧ s x + t x = d x)
    (wt : (∑ x ∈ R, t x * d x) + (∑ x ∈ B, d x * d x) ≤ 13 * (m - 26))
    (prof : (∑ x ∈ R, (2 * t x - d x)) ≤ 2)
    (swap : (∑ x ∈ R, s x * (2 * t x + 2 - d x)) ≤ m - 15)
    (ref : ∀ c : ℕ, (∑ x ∈ R, (6 * s x + c * t x - (m - 26))) ≤
      (∑ x ∈ R, t x * (c - d x)) + ∑ x ∈ B, d x * (6 - d x))
    (supp : (∑ x ∈ R, t x * (s x - 8)^2) ≤ ∑ x ∈ R, t x * (4 - s x)^2) :
    False := by
  have bcost : 65 * (∑ x ∈ B, d x) + 2 * (∑ x ∈ B, d x * (6 - d x)) ≤
      5 * (∑ x ∈ B, d x * d x) + 2520 := by
    have small : ∀ j : Fin 9, 65 * j.val + 2 * (j.val * (6 - j.val)) ≤
        5 * (j.val * j.val) + 210 := by decide
    have h : (∑ x ∈ B, (65 * d x + 2 * (d x * (6 - d x)))) ≤
        ∑ x ∈ B, (5 * (d x * d x) + 210) :=
      sum_le_sum fun x hx => small ⟨d x, Nat.lt_succ_of_le (bounded x hx)⟩
    simpa only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, nb] using h
  have line (r w a b c k h i l u v z : ℕ) (hw : m - 26 = w) (step : ∀ x ∈ R, r ≤ t x)
      (check : ∀ T : Fin 7, ∀ D : Fin 13,
        let j := T.val
        let n := D.val
        let p := n - j
        r ≤ j → j ≤ n → 2 * j ≤ n + 1 →
        a * j + b * n + i * (if j = 0 then 1 else 0) +
          u * (j * (9 - n)) + v * (j * (10 - n)) + z * (j * (4 - p)^2) ≤
        c + k * (j * n) + h * (2 * j - n) + l * (p * (2 * j + 2 - n)) +
          u * (6 * p + 9 * j - w) + v * (6 * p + 10 * j - w) + z * (j * (p - 8)^2)) :
      a * 54 + b * (m + 27) + i * (∑ x ∈ R, if t x = 0 then 1 else 0) +
        u * (∑ x ∈ R, t x * (9 - d x)) + v * (∑ x ∈ R, t x * (10 - d x)) +
        z * (∑ x ∈ R, t x * (4 - s x)^2) ≤
      13 * c + k * (∑ x ∈ R, t x * d x) + h * (∑ x ∈ R, (2 * t x - d x)) +
        l * (∑ x ∈ R, s x * (2 * t x + 2 - d x)) +
        u * (∑ x ∈ R, (6 * s x + 9 * t x - (m - 26))) +
        v * (∑ x ∈ R, (6 * s x + 10 * t x - (m - 26))) +
        z * (∑ x ∈ R, t x * (s x - 8)^2) := by
    have hsum : (∑ x ∈ R, (a * t x + b * d x + i * (if t x = 0 then 1 else 0) +
          u * (t x * (9 - d x)) + v * (t x * (10 - d x)) + z * (t x * (4 - s x)^2))) ≤
        ∑ x ∈ R, (c + k * (t x * d x) + h * (2 * t x - d x) +
          l * (s x * (2 * t x + 2 - d x)) + u * (6 * s x + 9 * t x - w) +
          v * (6 * s x + 10 * t x - w) + z * (t x * (s x - 8)^2)) := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨lt,up,twice,eq⟩ := types x hx
      rw [show s x = d x - t x by omega]
      exact check ⟨t x, by omega⟩ ⟨d x, by omega⟩ (step x hx) lt twice
    rw [hw]
    simpa only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, nr, total, degR] using hsum
  have nine := ref 9
  have ten := ref 10
  have zero : ∀ x ∈ R, 0 ≤ t x := fun _ _ => Nat.zero_le _
  by_cases iso : ∃ x ∈ R, t x = 0
  · obtain ⟨x,hx,h0⟩ := iso
    have count : 1 ≤ ∑ y ∈ R, if t y = 0 then 1 else 0 := by
      have h := single_le_sum (f := fun y => if t y = 0 then (1 : ℕ) else 0)
        (fun _ _ => Nat.zero_le _) hx
      simpa only [h0, if_true] using h
    rcases (show m = 97 ∨ m = 98 ∨ m = 99 by omega) with e | e | e
    · have h := line 0 71 108 12 344 5 25 200 5 0 2 0 (by omega) zero (by decide)
      omega
    · have h := line 0 72 108 12 344 5 25 200 5 0 2 0 (by omega) zero (by decide)
      omega
    · have h := line 0 73 88 19 336 5 22 108 3 0 2 0 (by omega) zero (by decide)
      omega
  · have nz : ∀ x ∈ R, 1 ≤ t x := by
      intro x hx
      have ne : t x ≠ 0 := fun h => iso ⟨x,hx,h⟩
      omega
    rcases (show m = 97 ∨ m = 98 ∨ m = 99 by omega) with e | e | e
    · have h := line 1 71 917 448 4872 80 171 0 0 19 13 36 (by omega) nz (by decide)
      omega
    · have h := line 1 72 917 448 4904 80 171 0 0 19 13 36 (by omega) nz (by decide)
      omega
    · have h := line 1 73 917 448 4936 80 171 0 0 19 13 36 (by omega) nz (by decide)
      omega

end Outer27

open Outer27

theorem OMA.solution : OMA.R_Erdos23_erdos_23_variants_n5_R1_H2_R2_H2_R1_H3_R1_H2_R1.H2 := by
  classical
  intro G _ B tf _sat lo hi _sparse nb bi independent eq small _large move
  by_contra fail
  let m := G.edgeFinset.card
  let t (x : Fin 25) := (G.neighborFinset x ∩ Bᶜ).card
  let s (x : Fin 25) := (G.neighborFinset x ∩ B).card
  change _ + 27 = m at eq
  have bad (S : Finset (Fin 25)) : (∑ x ∈ S, (G.neighborFinset x ∩ Sᶜ).card) + 26 ≤ m :=
    Nat.le_of_not_gt fun h => fail ⟨S, by change m ≤ _; omega⟩
  have wt (v : Fin 25) : (∑ x ∈ G.neighborFinset v, G.degree x) ≤ m - 26 :=
    Nat.le_sub_of_add_le (independent _ (independent_neighbors G tf v)).2
  have order : Bᶜ.card = 13 := by rw [card_compl, Fintype.card_fin, nb]
  have split (x : Fin 25) : s x + t x = G.degree x := by
    have e : G.neighborFinset x ∩ Bᶜ = G.neighborFinset x \ B := by ext; simp
    unfold s t
    rw [add_comm, e, card_sdiff_add_card_inter, card_neighborFinset_eq_degree]
  have types (x : Fin 25) (hx : x ∈ Bᶜ) :
      t x ≤ G.degree x ∧ G.degree x ≤ 12 ∧ 2 * t x ≤ G.degree x + 1 ∧
        s x + t x = G.degree x := by
    have up := (independent _ (independent_neighbors G tf x)).1
    rw [card_neighborFinset_eq_degree] at up
    have one := move {x} (singleton_subset_iff.mpr hx) (by simp)
    rw [sum_singleton] at one
    change 2 * t x - G.degree x ≤ 1 at one
    have := split x
    exact ⟨by omega,up,by omega,this⟩
  have cross : (∑ x ∈ Bᶜ, s x) = ∑ b ∈ B, G.degree b := by
    unfold s
    rw [sum_flip G Bᶜ B]
    refine sum_congr rfl fun b hb => ?_
    rw [inter_eq_left.mpr (all_outside G B bi b hb), card_neighborFinset_eq_degree]
  have ds : (∑ x ∈ Bᶜ, G.degree x) = m + 27 := by
    have whole := sum_add_sum_compl B (fun v => G.degree v)
    rw [sum_degrees_eq_twice_card_edges] at whole
    change _ = 2 * m at whole
    omega
  have ts : (∑ x ∈ Bᶜ, t x) = 54 := by
    have h : (∑ x ∈ Bᶜ, s x) + (∑ x ∈ Bᶜ, t x) = ∑ x ∈ Bᶜ, G.degree x := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun x _ => split x
    omega
  have cost : (∑ x ∈ Bᶜ, t x * G.degree x) + (∑ b ∈ B, G.degree b * G.degree b) ≤
      13 * (m - 26) := by
    have h : (∑ x ∈ Bᶜ, ∑ y ∈ G.neighborFinset x ∩ univ, G.degree y) ≤
        ∑ _x ∈ Bᶜ, (m - 26) := by
      simp only [inter_univ]
      exact sum_le_sum fun x _ => wt x
    rw [weighted_flip, ← sum_add_sum_compl B, sum_const, smul_eq_mul, order] at h
    have left : (∑ b ∈ B, (G.neighborFinset b ∩ Bᶜ).card * G.degree b) =
        ∑ b ∈ B, G.degree b * G.degree b := by
      refine sum_congr rfl fun b hb => ?_
      rw [inter_eq_left.mpr (all_outside G B bi b hb), card_neighborFinset_eq_degree]
    rw [left, add_comm] at h
    exact h
  have swap : (∑ x ∈ Bᶜ, s x * (2 * t x + 2 - G.degree x)) ≤ m - 15 := by
    have h : (∑ b ∈ B, ∑ x ∈ G.neighborFinset b ∩ Bᶜ, (2 * t x + 2 - G.degree x)) ≤
        ∑ b ∈ B, (G.degree b + 1) := by
      refine sum_le_sum fun b hb => ?_
      rw [inter_eq_left.mpr (all_outside G B bi b hb)]
      exact one_flip G B tf bi bad eq b hb
    rw [weighted_flip, sum_add_distrib, sum_const, smul_eq_mul, nb] at h
    unfold s
    omega
  exact obstruction Bᶜ B t s (fun x => G.degree x) m lo hi order nb ts ds eq small types cost
    (few_gains G Bᶜ tf move) swap (fun c => reference G B bi _ c wt) (supports G B tf nb)
