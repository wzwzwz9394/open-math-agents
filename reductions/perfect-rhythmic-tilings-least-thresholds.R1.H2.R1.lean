import OMAReductions.R_perfect_rhythmic_tilings_least_thresholds_R1

-- Reduction perfect-rhythmic-tilings-least-thresholds.R1.H2.R1
-- Credit: @flash631
-- One set of 5m-7-k rows suffices for all orders from 5m-1 to 5m+3.
-- In coordinates from 0 to 20m-5 a tiling of order k, dilated by five,
-- covers a run of 4k multiples of five. Taking k = m reserves all of
-- them. With k = 0 we reserve none. In either case we set aside
-- three rows at each end.
-- On the right the three rows, read by columns instead, give four
-- progressions ending at the four new even positions. One more row
-- covers the new odd positions. The analogous left switch uses a
-- consecutive row for the outer four positions. The choices of how
-- many points to add at the left and right are (0,0), (0,4), (0,8),
-- (4,8), (8,8). Disjoint gap sets allow the same interior in each case.
-- The counting argument requires only coverage, so the interior
-- condition needs no disjointness clauses.
--
-- A useful test choice for H2 is p = 12, q = 46, k = c = 0.
-- The two triples then lie within 134 and 97 places of the ends.
-- Theorem 3.1 of arXiv:2612.27446 supports this choice asymptotically
-- by deleting those rows and adjusting gap counts modulo four.
-- No such asymptotic result is assumed by the proof below.
-- Source: https://arxiv.org/pdf/2612.27446#page=8
--
-- The fivefold complement and transposition ideas build on the team
-- notes by @DoyeonKim3604 (board entries 3179652, 3180009 and 3180212).
-- Source: https://lefttosolve.com/p/perfect-rhythmic-tilings-least-thresholds.R1.H2 (via LTS Wiki)
-- We use @PaulClark4AWC's bit lemma in the parent. Counting points in
-- lists of rows was also used for triplets by @s-d-h.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/914555b3b94d2c66d50131e2e4d30d162fd11eb3/proofs/perfect-rhythmic-tilings-least-thresholds.R1.H1.lean (via LTS Wiki)

namespace OMA.R_perfect_rhythmic_tilings_least_thresholds_R1_H2_R1

open OMA.S_perfect_rhythmic_tilings_least_thresholds
open OMA.R_perfect_rhythmic_tilings_least_thresholds_R1 (mem_prog testBit_ap)

-- The 35 possible orders in this interval are a finite problem.
def H1 : Prop := ∀ n : ℕ, 39 ≤ n → n ≤ 73 → HasPerfectRhythmicTiling 4 n

-- In [0,20m-5] reserve six rows and optionally 4k consecutive multiples
-- of five. The remaining 5m-7-k rows must cover what is left. Avoid the
-- gaps used in the two end replacements and the possible scaled gaps.
def H2 : Prop :=
  ∀ m : ℕ, 15 ≤ m →
    ∃ (p q k c : ℕ) (b e : Fin (5*m-7-k) → ℕ),
      (k = 0 ∨ 15 ≤ k) ∧ k ≤ m ∧ c+4*k ≤ 4*m ∧
      12 ≤ p ∧ p+34 ≤ q ∧ 3*q ≤ 20*m-1 ∧ p%5 = 2 ∧ q%5 = 1 ∧
      Function.Injective e ∧
      (∀ i, (0 < e i ∧ ∀ t : ℕ, 3*t < 4*k → e i ≠ 5*t) ∧
         e i ∉ [1, 2, 3, 7, 9, 11, 16, 23, p, p+7, p+14, p+21, q-12, q-8, q-4, q]) ∧
      ∀ x : ℕ, x ≤ 20*m-5 →
        (∃ j : ℕ, j < 4*k ∧ x = 5*(c+j)) ∨
        x ∈ progression 4 (q-13) 3 ∨ x ∈ progression 4 (2*q-25) 7 ∨
        x ∈ progression 4 (3*q-37) 11 ∨
        x ∈ progression 4 (20*m-5-(p+19)) 9 ∨
        x ∈ progression 4 (20*m-5-(2*p+40)) 16 ∨
        x ∈ progression 4 (20*m-5-(3*p+61)) 23 ∨
        ∃ i, x ∈ progression 4 (b i) (e i)

-- Covering 4n points with n rows of length four forces a partition.

theorem mark_iff (ts : List (ℕ × ℕ)) (m x : ℕ) :
    (ts.foldl (fun acc t => acc |||
      (List.range 4).foldl (fun s j => s ||| 2 ^ (t.1 + j * t.2)) 0) m).testBit x = true ↔
      m.testBit x = true ∨ ∃ t ∈ ts, x ∈ progression 4 t.1 t.2 := by
  induction ts generalizing m with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, testBit_ap, List.mem_cons,
      exists_eq_or_imp, or_assoc]

theorem cover_suffices (n : ℕ) (a d : Fin n → ℕ)
    (hp : ∀ i, 0 < d i) (hi : Function.Injective d)
    (hc : ∀ x ∈ Finset.Icc 1 (4*n), ∃ i, x ∈ progression 4 (a i) (d i)) :
    HasPerfectRhythmicTiling 4 n := by
  let f : Fin n × Fin 4 → ℕ := fun z => a z.1 + z.2.val * d z.1
  have iff_img (x : ℕ) : x ∈ Finset.univ.image f ↔ ∃ i, x ∈ progression 4 (a i) (d i) := by
    constructor
    · intro hx
      obtain ⟨⟨i,j⟩, _, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨i, mem_prog.mpr ⟨j.val, j.isLt, rfl⟩⟩
    · rintro ⟨i, hx⟩
      obtain ⟨j, hj, rfl⟩ := mem_prog.mp hx
      exact Finset.mem_image.mpr ⟨(i, ⟨j,hj⟩), Finset.mem_univ _, rfl⟩
  have him : Finset.Icc 1 (4*n) = Finset.univ.image f := by
    apply Finset.eq_of_subset_of_card_le
    · exact fun x hx => (iff_img x).mpr (hc x hx)
    · apply le_trans (Finset.card_image_le)
      simp [Nat.mul_comm]
  have hin : Set.InjOn f ↑(Finset.univ : Finset (Fin n × Fin 4)) := by
    apply Finset.injOn_of_card_image_eq
    rw [← him]
    simp [Nat.mul_comm]
  refine ⟨a, d, hp, hi, ?_, ?_⟩
  · intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    obtain ⟨u, hu, he⟩ := mem_prog.mp hxi
    obtain ⟨v, hv, he'⟩ := mem_prog.mp hxj
    have h : ((i, ⟨u, hu⟩) : Fin n × Fin 4) = (j, ⟨v, hv⟩) :=
      hin (Finset.mem_univ _) (Finset.mem_univ _) (he.trans he'.symm)
    exact hij (congrArg Prod.fst h)
  · ext x
    rw [him, iff_img]
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]

theorem of_rows (n : ℕ) (ts : List (ℕ × ℕ))
    (hl : ts.length = n)
    (ho : (0 :: ts.map Prod.snd).IsChain (· < ·))
    (hm : ts.foldl (fun acc t => acc |||
      (List.range 4).foldl (fun s j => s ||| 2 ^ (t.1 + j * t.2)) 0) 0 =
        (2 ^ (4 * n) - 1) <<< 1) : HasPerfectRhythmicTiling 4 n := by
  rw [List.isChain_iff_pairwise, List.pairwise_cons] at ho
  let a (i : Fin n) := (ts.get (i.cast hl.symm)).1
  let d (i : Fin n) := (ts.get (i.cast hl.symm)).2
  have hmemb (i : Fin n) : (a i, d i) ∈ ts := by simp [a, d]
  apply cover_suffices n a d
  · intro i
    exact ho.1 _ (List.mem_map.mpr ⟨_, hmemb i, rfl⟩)
  · have hn : (ts.map Prod.snd).Nodup := ho.2.imp fun h => Nat.ne_of_lt h
    intro i j hij
    have he : (⟨i.val, by simp [hl]⟩ : Fin (ts.map Prod.snd).length) =
        ⟨j.val, by simp [hl]⟩ := by
      apply List.nodup_iff_injective_get.mp hn
      simpa [d] using hij
    exact Fin.ext (by simpa using congrArg Fin.val he)
  · intro x
    have hx := mark_iff ts 0 x
    rw [hm, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Bool.and_eq_true,
      decide_eq_true_eq, decide_eq_true_eq, Nat.zero_testBit, Bool.false_eq_true,
      false_or] at hx
    intro hh
    rw [Finset.mem_Icc] at hh
    obtain ⟨t,ht,hxt⟩ := hx.mp (by omega)
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ht
    exact ⟨j.cast hl, by simpa [a, d] using hxt⟩

theorem dilated_hole {m n u r : ℕ} (hr : 0 < r)
    (hs : HasPerfectRhythmicTiling 4 m)
    (b e : Fin n → ℕ)
    (hd : ∀ i, 0 < e i ∧ ∀ t : ℕ, 3*t < 4*m → e i ≠ r*t)
    (he : Function.Injective e)
    (hc : ∀ y ∈ Finset.Icc 1 (4*(m+n)),
      (∃ x ∈ Finset.Icc 1 (4*m), u+r*(x-1)=y) ∨
      ∃ i, y ∈ progression 4 (b i) (e i)) :
    HasPerfectRhythmicTiling 4 (m+n) := by
  obtain ⟨a,d,hp,hi,_,hu⟩ := hs
  have ha (i : Fin m) : 1 ≤ a i := by
    have h : a i ∈ Finset.Icc 1 (4*m) := by
      rw [← hu]
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        mem_prog.mpr ⟨0, by decide, by simp⟩⟩
    exact (Finset.mem_Icc.mp h).1
  have hb (i : Fin m) : 3*d i < 4*m := by
    have h : a i + 3*d i ∈ Finset.Icc 1 (4*m) := by
      rw [← hu]
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        mem_prog.mpr ⟨3, by decide, rfl⟩⟩
    have := (Finset.mem_Icc.mp h).2
    have := ha i
    omega
  let aa (i : Fin m) := u + r*(a i-1)
  let dd (i : Fin m) := r*d i
  apply cover_suffices (m+n) (Fin.append aa b) (Fin.append dd e)
  · refine Fin.addCases (fun i => ?_) (fun j => ?_)
    · rw [Fin.append_left]
      exact Nat.mul_pos hr (hp i)
    · rw [Fin.append_right]
      exact (hd j).1
  · intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [Fin.append_left, Fin.append_left]
      intro h
      exact congrArg (Fin.castAdd n) (hi (Nat.eq_of_mul_eq_mul_left hr h))
    · rw [Fin.append_left, Fin.append_right]
      intro h
      exact ((hd j).2 _ (hb i) h.symm).elim
    · rw [Fin.append_right, Fin.append_left]
      intro h
      exact ((hd i).2 _ (hb j) h).elim
    · rw [Fin.append_right, Fin.append_right]
      intro h
      exact congrArg (Fin.natAdd m) (he h)
  · intro y hy
    rcases hc y hy with ⟨x,hx,rfl⟩ | ⟨i,h⟩
    · rw [← hu] at hx
      obtain ⟨i,_,h⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨j,hj,rfl⟩ := mem_prog.mp h
      refine ⟨Fin.castAdd n i, ?_⟩
      rw [Fin.append_left, Fin.append_left]
      apply mem_prog.mpr
      refine ⟨j,hj,?_⟩
      have hh : a i+j*d i-1 = a i-1+j*d i := by have := ha i; omega
      dsimp [aa,dd]
      rw [hh, Nat.mul_add, Nat.mul_left_comm r j (d i), Nat.add_assoc]
    · refine ⟨Fin.natAdd m i, ?_⟩
      rw [Fin.append_right, Fin.append_right]
      exact h

theorem add_patch {m w n u : ℕ} (small : HasPerfectRhythmicTiling 4 m)
    (ps : List (ℕ × ℕ)) (hn : n = m+(w+ps.length))
    (b e : Fin w → ℕ) (he : Function.Injective e)
    (hf : ∀ i, (0 < e i ∧ ∀ t : ℕ, 3*t < 4*m → e i ≠ 5*t) ∧ e i ∉ ps.map Prod.snd)
    (hm : ∀ g ∈ ps.map Prod.snd, ¬5 ∣ g)
    (hd : (ps.map Prod.snd).Nodup)
    (hc : ∀ y ∈ Finset.Icc 1 (4*n),
      (∃ x ∈ Finset.Icc 1 (4*m), u+5*(x-1)=y) ∨
      (∃ i, y ∈ progression 4 (b i) (e i)) ∨
      ∃ t ∈ ps, y ∈ progression 4 t.1 t.2) :
    HasPerfectRhythmicTiling 4 n := by
  subst n
  let a (j : Fin ps.length) := (ps.get j).1
  let d (j : Fin ps.length) := (ps.get j).2
  have hmem (j : Fin ps.length) : d j ∈ ps.map Prod.snd :=
    List.mem_map.mpr ⟨_, List.get_mem ps j, rfl⟩
  apply dilated_hole (u := u) (r := 5) (by decide) small (Fin.append b a) (Fin.append e d)
  · refine Fin.addCases (fun i => ?_) (fun j => ?_)
    · rw [Fin.append_left]
      exact (hf i).1
    · rw [Fin.append_right]
      have h := hm _ (hmem j)
      exact ⟨by omega, fun t _ ht => h ⟨t,ht⟩⟩
  · intro i j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [Fin.append_left, Fin.append_left]
      intro h
      exact congrArg (Fin.castAdd ps.length) (he h)
    · rw [Fin.append_left, Fin.append_right]
      intro h
      exact ((hf i).2 (h.symm ▸ hmem j)).elim
    · rw [Fin.append_right, Fin.append_left]
      intro h
      exact ((hf j).2 (h ▸ hmem i)).elim
    · rw [Fin.append_right, Fin.append_right]
      intro h
      have hi : (⟨i.val, by simp⟩ : Fin (ps.map Prod.snd).length) =
          ⟨j.val, by simp⟩ := by
        apply List.nodup_iff_injective_get.mp hd
        simpa [d] using h
      exact congrArg (Fin.natAdd w) (Fin.ext (by simpa using congrArg Fin.val hi))
  · intro y hy
    rcases hc y hy with h | ⟨i,h⟩ | ⟨t,ht,h⟩
    · exact Or.inl h
    · right
      refine ⟨Fin.castAdd ps.length i, ?_⟩
      rw [Fin.append_left, Fin.append_left]
      exact h
    · obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ht
      right
      refine ⟨Fin.natAdd w j, ?_⟩
      rw [Fin.append_right, Fin.append_right]
      exact h

-- The two changes at the ends of the interval.

theorem mem_four {x a d : ℕ} :
    x ∈ progression 4 a d ↔ x = a ∨ x = a+d ∨ x = a+2*d ∨ x = a+3*d := by
  rw [mem_prog]
  constructor
  · rintro ⟨j,hj,rfl⟩
    interval_cases j <;> simp
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨0, by decide, by simp⟩
    · exact ⟨1, by decide, by simp⟩
    · exact ⟨2, by decide, rfl⟩
    · exact ⟨3, by decide, rfl⟩

set_option maxHeartbeats 750000 in
theorem right_trade {r p y : ℕ} (hp : 12 ≤ p) (h : 3*p+61 ≤ r)
    (hx : y ∈ progression 4 (r-(p+19)) (9) ∨
      y ∈ progression 4 (r-(2*p+40)) (16) ∨
      y ∈ progression 4 (r-(3*p+61)) (23) ∨
      (r < y ∧ y ≤ r+8)) :
    ∃ t ∈ ([(r+1,2), (r+8-3*p,p), (r+8-(3*p+23),p+7), (r+8-(3*p+46),p+14), (r+8-(3*p+69),p+21)] : List (ℕ × ℕ)),
      y ∈ progression 4 t.1 t.2 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, mem_four] at hx ⊢
  rcases hx with (rfl|rfl|rfl|rfl) | (rfl|rfl|rfl|rfl) | (rfl|rfl|rfl|rfl) | h' <;> omega

set_option maxHeartbeats 750000 in
theorem left_trade {u q y : ℕ} (hq : 46 ≤ q) (hu : 9 ≤ u)
    (hx : y ∈ progression 4 (u+(q-13)) (3) ∨
      y ∈ progression 4 (u+(2*q-25)) (7) ∨
      y ∈ progression 4 (u+(3*q-37)) (11) ∨
      (u-8 ≤ y ∧ y < u)) :
    ∃ t ∈ ([(u-8,1), (u-4,q), (u-3,q-4), (u-2,q-8), (u-1,q-12)] : List (ℕ × ℕ)),
      y ∈ progression 4 t.1 t.2 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, mem_four] at hx ⊢
  rcases hx with (rfl|rfl|rfl|rfl) | (rfl|rfl|rfl|rfl) | (rfl|rfl|rfl|rfl) | h' <;> omega

theorem keep_left {q y : ℕ}
    (h : y ∈ progression 4 (1+(q-13)) (3) ∨
      y ∈ progression 4 (1+(2*q-25)) (7) ∨
      y ∈ progression 4 (1+(3*q-37)) (11) ∨
      (1 ≤ y ∧ y < 1)) :
    ∃ t ∈ ([(1+(q-13),3), (1+(2*q-25),7), (1+(3*q-37),11)] : List (ℕ × ℕ)),
      y ∈ progression 4 t.1 t.2 := by
  have hf : ¬ (1 ≤ y ∧ y < 1) := by omega
  simpa only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, hf] using h

theorem four_left {q y : ℕ}
    (h : y ∈ progression 4 (5+(q-13)) (3) ∨
      y ∈ progression 4 (5+(2*q-25)) (7) ∨
      y ∈ progression 4 (5+(3*q-37)) (11) ∨
      (1 ≤ y ∧ y < 5)) :
    ∃ t ∈ ([(5+(q-13),3), (5+(2*q-25),7), (5+(3*q-37),11), (1,1)] : List (ℕ × ℕ)),
      y ∈ progression 4 t.1 t.2 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  exact Or.imp_right (Or.imp_right (Or.imp_right (fun hy => mem_four.mpr (by omega)))) h

theorem keep_right {r v p y : ℕ} (he : v = r)
    (h : y ∈ progression 4 (r-(p+19)) (9) ∨
      y ∈ progression 4 (r-(2*p+40)) (16) ∨
      y ∈ progression 4 (r-(3*p+61)) (23) ∨
      (r < y ∧ y ≤ v)) :
    ∃ t ∈ ([(r-(p+19),9), (r-(2*p+40),16), (r-(3*p+61),23)] : List (ℕ × ℕ)),
      y ∈ progression 4 t.1 t.2 := by
  have hf : ¬ (r < y ∧ y ≤ v) := by omega
  simpa only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, hf] using h

theorem four_right {r v p y : ℕ} (he : v = r+4)
    (h : y ∈ progression 4 (r-(p+19)) (9) ∨
      y ∈ progression 4 (r-(2*p+40)) (16) ∨
      y ∈ progression 4 (r-(3*p+61)) (23) ∨
      (r < y ∧ y ≤ v)) :
    ∃ t ∈ ([(r-(p+19),9), (r-(2*p+40),16), (r-(3*p+61),23), (r+1,1)] : List (ℕ × ℕ)),
      y ∈ progression 4 t.1 t.2 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  exact Or.imp_right (Or.imp_right (Or.imp_right (fun hy => mem_four.mpr (by omega)))) h

theorem shift_row {a d u x y : ℕ} (h : x ∈ progression 4 a d) (e : u+x=y) :
    y ∈ progression 4 (u+a) d := by
  obtain ⟨i,hi,hx⟩ := mem_prog.mp h
  exact mem_prog.mpr ⟨i,hi,by omega⟩

theorem frame {m p q k c n u r : ℕ} (small : HasPerfectRhythmicTiling 4 k)
    {b e : Fin (5*m-7-k) → ℕ} (hp : 12 ≤ p) (hq : p+34 ≤ q) (hbig : 3*q ≤ 20*m-1)
    (hp5 : p%5 = 2) (hq5 : q%5 = 1) (he : Function.Injective e)
    (havoid : ∀ i, (0 < e i ∧ ∀ t : ℕ, 3*t < 4*k → e i ≠ 5*t) ∧
         e i ∉ [1, 2, 3, 7, 9, 11, 16, 23, p, p+7, p+14, p+21, q-12, q-8, q-4, q])
    (hcore : ∀ x : ℕ, x ≤ 20*m-5 →
        (∃ j : ℕ, j < 4*k ∧ x = 5*(c+j)) ∨
        x ∈ progression 4 (q-13) 3 ∨ x ∈ progression 4 (2*q-25) 7 ∨
        x ∈ progression 4 (3*q-37) 11 ∨
        x ∈ progression 4 (20*m-5-(p+19)) 9 ∨
        x ∈ progression 4 (20*m-5-(2*p+40)) 16 ∨
        x ∈ progression 4 (20*m-5-(3*p+61)) 23 ∨
        ∃ i, x ∈ progression 4 (b i) (e i))
    (ls rs : List (ℕ × ℕ)) (hu : 1 ≤ u) (hr : r = u+(20*m-5))
    (hsize : n = k+(5*m-7-k+(ls++rs).length))
    (hs : ∀ g ∈ (ls++rs).map Prod.snd, g ∈ [1, 2, 3, 7, 9, 11, 16, 23, p, p+7, p+14, p+21, q-12, q-8, q-4, q])
    (hd : ((ls++rs).map Prod.snd).Nodup)
    (hl : ∀ y, y ∈ progression 4 (u+(q-13)) (3) ∨
        y ∈ progression 4 (u+(2*q-25)) (7) ∨
        y ∈ progression 4 (u+(3*q-37)) (11) ∨ (1 ≤ y ∧ y < u) →
      ∃ t ∈ ls, y ∈ progression 4 t.1 t.2)
    (hrr : ∀ y, y ∈ progression 4 (r-(p+19)) (9) ∨
        y ∈ progression 4 (r-(2*p+40)) (16) ∨
        y ∈ progression 4 (r-(3*p+61)) (23) ∨ (r < y ∧ y ≤ 4*n) →
      ∃ t ∈ rs, y ∈ progression 4 t.1 t.2) :
    HasPerfectRhythmicTiling 4 n := by
  apply add_patch (u := u+5*c) small (ls++rs) hsize (fun i => u+b i) e he
  · exact fun i => ⟨(havoid i).1, fun hi => (havoid i).2 (hs _ hi)⟩
  · intro g hg
    have h := hs _ hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    omega
  · exact hd
  · intro y hy
    rw [Finset.mem_Icc] at hy
    have left' : y ∈ progression 4 (u+(q-13)) (3) ∨
        y ∈ progression 4 (u+(2*q-25)) (7) ∨
        y ∈ progression 4 (u+(3*q-37)) (11) ∨ (1 ≤ y ∧ y < u) →
        ∃ t ∈ ls++rs, y ∈ progression 4 t.1 t.2 := by
      intro h
      obtain ⟨t,ht,hx⟩ := hl y h
      exact ⟨t, List.mem_append_left rs ht, hx⟩
    have right' : y ∈ progression 4 (r-(p+19)) (9) ∨
        y ∈ progression 4 (r-(2*p+40)) (16) ∨
        y ∈ progression 4 (r-(3*p+61)) (23) ∨ (r < y ∧ y ≤ 4*n) →
        ∃ t ∈ ls++rs, y ∈ progression 4 t.1 t.2 := by
      intro h
      obtain ⟨t,ht,hx⟩ := hrr y h
      exact ⟨t, List.mem_append_right ls ht, hx⟩
    by_cases low : y < u
    · exact Or.inr (Or.inr (left' (Or.inr (Or.inr (Or.inr ⟨hy.1,low⟩)))))
    by_cases high : r < y
    · exact Or.inr (Or.inr (right' (Or.inr (Or.inr (Or.inr ⟨high,hy.2⟩)))))
    let x := y-u
    have hx : u+x=y := by omega
    rcases hcore x (by omega) with ⟨j,hj,heq⟩ | h | h | h | h | h | h | ⟨i,h⟩
    · exact Or.inl ⟨j+1, Finset.mem_Icc.mpr (by omega), by omega⟩
    · exact Or.inr (Or.inr (left' (Or.inl (shift_row h hx))))
    · right
      exact Or.inr (left' (Or.inr (Or.inl (shift_row h hx))))
    · right
      exact Or.inr (left' (Or.inr (Or.inr (Or.inl (shift_row h hx)))))
    · right
      right
      apply right'
      left
      rw [show r-(p+19) = u+(20*m-5-(p+19)) by omega]
      exact shift_row h hx
    · right
      right
      apply right'
      right; left
      rw [show r-(2*p+40) = u+(20*m-5-(2*p+40)) by omega]
      exact shift_row h hx
    · right
      right
      apply right'
      right; right; left
      rw [show r-(3*p+61) = u+(20*m-5-(3*p+61)) by omega]
      exact shift_row h hx
    · exact Or.inr (Or.inl ⟨i,shift_row h hx⟩)

theorem zero_tiling : HasPerfectRhythmicTiling 4 0 := by
  apply cover_suffices 0 (fun _ => 0) (fun _ => 1)
  · intro i
    exact Nat.zero_lt_one
  · intro i
    exact Fin.elim0 i
  · intro x hx
    rw [Finset.mem_Icc] at hx
    omega

set_option maxHeartbeats 1200000 in
theorem grow (core : H2) {m n : ℕ} (hm : 15 ≤ m)
    (ih : ∀ k : ℕ, 15 ≤ k → k ≤ m → HasPerfectRhythmicTiling 4 k)
    (hlo : 5*m-1 ≤ n) (hhi : n ≤ 5*m+3) :
    HasPerfectRhythmicTiling 4 n := by
  obtain ⟨p,q,k,c,b,e,hk,hkm,_,hp,hq,hbig,hp5,hq5,he,havoid,hcore⟩ := core m hm
  have small : HasPerfectRhythmicTiling 4 k := by
    rcases hk with hk|hk
    · subst k
      exact zero_tiling
    · exact ih k hk hkm
  have cases : n = 5*m-1 ∨ n = 5*m ∨ n = 5*m+1 ∨ n = 5*m+2 ∨ n = 5*m+3 := by omega
  rcases cases with hn|hn|hn|hn|hn
  · let r := 1+(20*m-5)
    apply frame (u := 1) (r := r) small hp hq hbig hp5 hq5 he havoid hcore
      [(1+(q-13),3), (1+(2*q-25),7), (1+(3*q-37),11)]
      [(r-(p+19),9), (r-(2*p+40),16), (r-(3*p+61),23)]
    · decide
    · rfl
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · intro g hg
      simp at hg
      rcases hg with rfl|rfl|rfl|rfl|rfl|rfl <;> simp
    · simp [List.nodup_cons]
    · exact fun _ => keep_left
    · exact fun _ => keep_right (by omega)
  · let r := 1+(20*m-5)
    apply frame (u := 1) (r := r) small hp hq hbig hp5 hq5 he havoid hcore
      [(1+(q-13),3), (1+(2*q-25),7), (1+(3*q-37),11)]
      [(r-(p+19),9), (r-(2*p+40),16), (r-(3*p+61),23), (r+1,1)]
    · decide
    · rfl
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · intro g hg
      simp at hg
      rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
    · simp [List.nodup_cons]
    · exact fun _ => keep_left
    · exact fun _ => four_right (by omega)
  · let r := 1+(20*m-5)
    apply frame (u := 1) (r := r) small hp hq hbig hp5 hq5 he havoid hcore
      [(1+(q-13),3), (1+(2*q-25),7), (1+(3*q-37),11)]
      [(r+1,2), (r+8-3*p,p), (r+8-(3*p+23),p+7), (r+8-(3*p+46),p+14), (r+8-(3*p+69),p+21)]
    · decide
    · rfl
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · intro g hg
      simp at hg
      rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
    · simp [List.nodup_cons]
      omega
    · exact fun _ => keep_left
    · intro y h
      apply right_trade hp (by omega)
      have hs : 4*n = r+8 := by omega
      rwa [hs] at h
  · let r := 5+(20*m-5)
    apply frame (u := 5) (r := r) small hp hq hbig hp5 hq5 he havoid hcore
      [(5+(q-13),3), (5+(2*q-25),7), (5+(3*q-37),11), (1,1)]
      [(r+1,2), (r+8-3*p,p), (r+8-(3*p+23),p+7), (r+8-(3*p+46),p+14), (r+8-(3*p+69),p+21)]
    · decide
    · rfl
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · intro g hg
      simp at hg
      rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
    · simp [List.nodup_cons]
      omega
    · exact fun _ => four_left
    · intro y h
      apply right_trade hp (by omega)
      have hs : 4*n = r+8 := by omega
      rwa [hs] at h
  · let r := 9+(20*m-5)
    apply frame (u := 9) (r := r) small hp hq hbig hp5 hq5 he havoid hcore
      [(9-8,1), (9-4,q), (9-3,q-4), (9-2,q-8), (9-1,q-12)]
      [(r+1,2), (r+8-3*p,p), (r+8-(3*p+23),p+7), (r+8-(3*p+46),p+14), (r+8-(3*p+69),p+21)]
    · decide
    · rfl
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · intro g hg
      simp at hg
      rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
    · simp [List.nodup_cons]
      omega
    · exact fun _ => left_trade (by omega) (by decide)
    · intro y h
      apply right_trade hp (by omega)
      have hs : 4*n = r+8 := by omega
      rwa [hs] at h

-- The remaining small examples are checked directly from their sorted rows.

theorem order_26 : HasPerfectRhythmicTiling 4 26 :=
  of_rows 26 [(24,1),(11,2),(38,3),(59,4),(87,5),(82,6),(77,7),(46,8),(3,9),(65,10),(57,11),(7,12),(10,13),(51,15),(1,17),(4,18),(42,19),(33,20),(6,22),(9,23),(14,25),(8,26),(2,27),(20,28),(16,29),(5,32)]
    rfl (by decide +kernel) (by decide +kernel)

theorem order_27 : HasPerfectRhythmicTiling 4 27 :=
  of_rows 27 [(8,1),(15,2),(94,3),(86,5),(14,6),(39,7),(25,8),(65,9),(7,11),(66,12),(56,13),(22,14),(45,16),(55,17),(16,18),(24,19),(47,20),(42,21),(13,22),(3,24),(23,25),(2,26),(4,27),(1,29),(6,31),(12,32),(5,33)]
    rfl (by decide +kernel) (by decide +kernel)

theorem order_28 : HasPerfectRhythmicTiling 4 28 :=
  of_rows 28 [(16,1),(103,2),(47,3),(77,5),(9,6),(88,8),(81,9),(12,10),(69,11),(13,12),(45,13),(24,14),(55,15),(59,17),(8,18),(10,19),(23,20),(35,22),(5,23),(6,24),(11,25),(20,26),(14,27),(2,29),(4,30),(1,32),(7,33),(3,36)]
    rfl (by decide +kernel) (by decide +kernel)

theorem order_29 : HasPerfectRhythmicTiling 4 29 :=
  of_rows 29 [(107,1),(7,3),(17,4),(94,6),(83,7),(57,8),(14,9),(46,10),(58,11),(15,12),(5,13),(71,14),(4,15),(6,16),(45,17),(48,19),(55,20),(40,21),(24,23),(26,24),(3,25),(11,26),(33,27),(8,28),(1,29),(12,30),(20,32),(2,33),(9,34)]
    rfl (by decide +kernel) (by decide +kernel)

theorem order_30 : HasPerfectRhythmicTiling 4 30 :=
  of_rows 30 [(21,1),(14,2),(108,4),(40,5),(87,6),(90,7),(57,9),(9,10),(85,11),(64,12),(67,14),(13,15),(17,16),(10,17),(56,18),(15,19),(42,20),(52,21),(4,22),(6,24),(25,26),(32,27),(7,28),(2,29),(8,30),(5,32),(12,34),(1,35),(11,36),(3,38)]
    rfl (by decide +kernel) (by decide +kernel)

theorem order_31 : HasPerfectRhythmicTiling 4 31 :=
  of_rows 31 [(18,1),(22,2),(55,4),(108,5),(89,6),(91,7),(97,9),(13,10),(60,12),(17,15),(54,16),(14,17),(56,18),(52,19),(9,20),(16,21),(30,23),(25,26),(7,27),(10,28),(6,29),(27,30),(11,31),(4,32),(12,34),(15,35),(3,36),(8,37),(2,38),(5,39),(1,40)]
    rfl (by decide +kernel) (by decide +kernel)

theorem order_32 : HasPerfectRhythmicTiling 4 32 :=
  of_rows 32 [(95,1),(14,2),(110,4),(17,5),(13,6),(52,7),(101,8),(93,9),(51,10),(94,11),(12,12),(37,13),(15,14),(34,15),(58,16),(70,17),(69,19),(40,20),(5,21),(6,24),(11,27),(28,28),(4,29),(23,30),(10,31),(3,32),(9,33),(21,34),(8,37),(1,38),(7,39),(2,42)]
    rfl (by decide +kernel) (by decide +kernel)

theorem order_33 : HasPerfectRhythmicTiling 4 33 :=
  of_rows 33 [(15,1),(21,2),(100,3),(55,4),(14,5),(113,6),(91,7),(57,8),(13,9),(84,10),(34,12),(79,14),(26,15),(4,16),(54,21),(64,22),(49,23),(3,25),(50,26),(8,27),(32,28),(39,29),(30,31),(5,32),(33,33),(9,34),(10,35),(2,36),(11,37),(6,38),(12,39),(7,40),(1,41)]
    rfl (by decide +kernel) (by decide +kernel)

theorem order_34 : HasPerfectRhythmicTiling 4 34 :=
  of_rows 34 [(29,1),(16,2),(57,3),(15,4),(59,5),(14,7),(100,8),(103,9),(99,10),(95,11),(13,12),(76,13),(52,15),(38,16),(17,17),(78,18),(53,20),(62,21),(10,23),(55,26),(36,29),(11,30),(26,32),(6,33),(9,34),(5,35),(12,36),(24,37),(4,38),(7,40),(3,41),(8,42),(2,43),(1,45)]
    rfl (by decide +kernel) (by decide +kernel)

theorem order_35 : HasPerfectRhythmicTiling 4 35 :=
  of_rows 35 [(14,1),(132,2),(18,3),(112,4),(25,5),(105,6),(114,7),(65,8),(100,9),(56,10),(80,11),(46,13),(19,14),(92,15),(20,16),(10,19),(23,20),(60,22),(31,24),(6,26),(44,27),(22,28),(12,29),(4,30),(26,31),(5,32),(9,33),(28,34),(2,36),(1,38),(13,40),(8,41),(3,42),(11,43),(7,44)]
    rfl (by decide +kernel) (by decide +kernel)

theorem order_36 : HasPerfectRhythmicTiling 4 36 :=
  of_rows 36 [(20,1),(135,3),(122,4),(57,5),(13,6),(66,7),(92,8),(105,9),(14,10),(106,11),(15,12),(85,13),(18,14),(11,15),(52,17),(79,18),(64,19),(10,20),(12,21),(74,22),(58,26),(28,27),(35,28),(7,29),(47,30),(6,31),(29,32),(5,33),(8,35),(4,36),(16,37),(3,39),(9,40),(17,42),(2,43),(1,47)]
    rfl (by decide +kernel) (by decide +kernel)

theorem order_37 : HasPerfectRhythmicTiling 4 37 :=
  of_rows 37 [(28,1),(133,2),(18,3),(126,4),(63,5),(14,6),(100,7),(104,8),(50,10),(93,12),(99,14),(8,15),(92,16),(22,18),(17,19),(41,20),(12,21),(66,22),(16,23),(71,24),(19,25),(64,26),(25,27),(57,29),(7,30),(3,31),(9,34),(13,35),(35,37),(11,38),(6,39),(2,40),(5,42),(15,44),(1,45),(10,46),(4,47)]
    rfl (by decide +kernel) (by decide +kernel)

theorem order_38 : HasPerfectRhythmicTiling 4 38 :=
  of_rows 38 [(143,1),(12,2),(131,3),(23,4),(10,5),(123,6),(22,7),(32,8),(47,10),(114,11),(103,12),(69,13),(64,15),(65,16),(11,17),(70,18),(53,19),(92,20),(8,22),(73,23),(78,24),(9,25),(39,27),(5,28),(46,29),(38,30),(24,31),(26,32),(17,33),(3,34),(6,35),(13,36),(4,38),(21,39),(1,43),(19,44),(7,47),(2,49)]
    rfl (by decide +kernel) (by decide +kernel)

theorem small_orders (n : ℕ) (hn : 15 ≤ n) (h : n ≤ 38) :
    HasPerfectRhythmicTiling 4 n := by
  interval_cases n
  · exact OMA.R_perfect_rhythmic_tilings_least_thresholds_R1.tiling_4_15
  · exact OMA.R_perfect_rhythmic_tilings_least_thresholds_R1.tiling_4_16
  · exact OMA.R_perfect_rhythmic_tilings_least_thresholds_R1.tiling_4_17
  · exact OMA.R_perfect_rhythmic_tilings_least_thresholds_R1.tiling_4_18
  · exact OMA.R_perfect_rhythmic_tilings_least_thresholds_R1.tiling_4_19
  · exact OMA.R_perfect_rhythmic_tilings_least_thresholds_R1.tiling_4_20
  · exact OMA.R_perfect_rhythmic_tilings_least_thresholds_R1.tiling_4_21
  · exact OMA.R_perfect_rhythmic_tilings_least_thresholds_R1.tiling_4_22
  · exact OMA.R_perfect_rhythmic_tilings_least_thresholds_R1.tiling_4_23
  · exact OMA.R_perfect_rhythmic_tilings_least_thresholds_R1.tiling_4_24
  · exact OMA.R_perfect_rhythmic_tilings_least_thresholds_R1.tiling_4_25
  · exact order_26
  · exact order_27
  · exact order_28
  · exact order_29
  · exact order_30
  · exact order_31
  · exact order_32
  · exact order_33
  · exact order_34
  · exact order_35
  · exact order_36
  · exact order_37
  · exact order_38

theorem all_orders (finite_cases : H1) (core : H2) (n : ℕ) (hn : 15 ≤ n) :
    HasPerfectRhythmicTiling 4 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases ha : n ≤ 38
    · exact small_orders n hn ha
    by_cases hb : n ≤ 73
    · exact finite_cases n (by omega) hb
    let m := (n+1)/5
    have hm : 15 ≤ m := by omega
    have hsm : ∀ k : ℕ, 15 ≤ k → k ≤ m → HasPerfectRhythmicTiling 4 k :=
      fun k hk hkm => ih k (by omega) hk
    exact grow core hm hsm (by omega) (by omega)

theorem main : H1 → H2 → OMA.R_perfect_rhythmic_tilings_least_thresholds_R1.H2 := by
  intro h₁ h₂ n hn
  exact all_orders h₁ h₂ n (by omega)

end OMA.R_perfect_rhythmic_tilings_least_thresholds_R1_H2_R1
