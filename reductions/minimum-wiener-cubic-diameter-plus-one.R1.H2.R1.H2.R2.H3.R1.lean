import OMAReductions.R_minimum_wiener_cubic_diameter_plus_one_R1_H2_R1_H2_R2

-- Reduction minimum-wiener-cubic-diameter-plus-one.R1.H2.R1.H2.R2.H3.R1 of step minimum-wiener-cubic-diameter-plus-one.R1.H2.R1.H2.R2.H3
-- Credit: @drdedge

namespace OMA.R_minimum_wiener_cubic_diameter_plus_one_R1_H2_R1_H2_R2_H3_R1

-- Source: https://arxiv.org/abs/2612.04745, Question 7.1.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/382057
-- Credit: @bigdog69-lab for the six witness tables, the lexicographic
-- descent argument and the comparison thresholds used here.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/382863
-- The earlier packed ball checker is widened to seven bits per vertex.

open OMA.S_minimum_wiener_cubic_diameter_plus_one SimpleGraph Finset
open scoped Classical
open OMA.R_minimum_wiener_cubic_diameter_plus_one_R1_H2_R1_H2_R2
variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- Necessary condition from two-edge switches for arbitrary geodesic choices. -/
def H1 : Prop :=
  ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), ConnCubic G →
    (∀ C : SimpleGraph (Fin n), ConnCubic C → wiener G ≤ wiener C) →
    ∀ a c, 4 ≤ G.dist a c →
      ∃ b z, G.Adj a b ∧ G.Adj c z ∧ ∀ d, G.Adj c d → d ≠ z →
        ∀ p : ∀ x y, G.Walk x y, (∀ x y, (p x y).length = G.dist x y) →
        let gain := fun x y =>
          if s(a,b) ∉ (p x a).edges ∧ s(c,d) ∉ (p c y).edges
          then G.dist x y - (G.dist x a + 1 + G.dist c y) else 0
        2 * (∑ x, ∑ y, gain x y) ≤
          ∑ x, ∑ y, if gain x y + gain y x = 0 then
            (if ∀ q : G.Walk x y, q.length = G.dist x y →
              (s(a,b) ∈ q.edges ↔ s(c,d) ∉ q.edges) then G.dist a c - 1 else 0)
          else 0

/-- The three exceptional orders require many vertices with ideal profiles. -/
def H2 : Prop :=
  ∀ n w k : ℕ, ((n = 72 ∧ w = 9998 ∧ k = 30) ∨ (n = 74 ∧ w = 10640 ∧ k = 42) ∨
    (n = 76 ∧ w = 11315 ∧ k = 28)) → D n = 5 →
    ∀ G : SimpleGraph (Fin n), ConnCubic G → G.diam = 7 → wiener G < w →
    k ≤ #{v | (46 - #{u | G.dist v u ≤ 4}) + (∑ u, (G.dist v u - 5)) = 0} →
    (∀ a c, 4 ≤ G.dist a c →
      ∃ b z, G.Adj a b ∧ G.Adj c z ∧ ∀ d, G.Adj c d → d ≠ z →
        ∀ p : ∀ x y, G.Walk x y, (∀ x y, (p x y).length = G.dist x y) →
        let gain := fun x y =>
          if s(a,b) ∉ (p x a).edges ∧ s(c,d) ∉ (p c y).edges
          then G.dist x y - (G.dist x a + 1 + G.dist c y) else 0
        2 * (∑ x, ∑ y, gain x y) ≤
          ∑ x, ∑ y, if gain x y + gain y x = 0 then
            (if ∀ q : G.Walk x y, q.length = G.dist x y →
              (s(a,b) ∈ q.edges ↔ s(c,d) ∉ q.edges) then G.dist a c - 1 else 0)
          else 0) →
    ∃ C : SimpleGraph (Fin n), ConnCubic C ∧
      (wiener C < wiener G ∨ (wiener C = wiener G ∧ C.diam < G.diam))

/-- It suffices to find descent under the congestion inequalities. -/
def H3 : Prop :=
  ∀ n : ℕ, Even n → 78 ≤ n → ∀ G : SimpleGraph (Fin n), ConnCubic G →
    D n + 1 < G.diam →
    (∀ a c, 4 ≤ G.dist a c →
      ∃ b z, G.Adj a b ∧ G.Adj c z ∧ ∀ d, G.Adj c d → d ≠ z →
        ∀ p : ∀ x y, G.Walk x y, (∀ x y, (p x y).length = G.dist x y) →
        let gain := fun x y =>
          if s(a,b) ∉ (p x a).edges ∧ s(c,d) ∉ (p c y).edges
          then G.dist x y - (G.dist x a + 1 + G.dist c y) else 0
        2 * (∑ x, ∑ y, gain x y) ≤
          ∑ x, ∑ y, if gain x y + gain y x = 0 then
            (if ∀ q : G.Walk x y, q.length = G.dist x y →
              (s(a,b) ∈ q.edges ↔ s(c,d) ∉ q.edges) then G.dist a c - 1 else 0)
          else 0) →
    ∃ C : SimpleGraph (Fin n), ConnCubic C ∧
      (wiener C < wiener G ∨ (wiener C = wiener G ∧ C.diam < G.diam))

lemma zeros (f : Fin n → ℕ) {x y : Fin n} (ne : x ≠ y) (a : 5 ≤ f x) (b : 5 ≤ f y) :
    n + 8 ≤ (∑ v, f v) + #{v | f v = 0} := by
  have e (v : Fin n) : 1 + (if v = x then 4 else 0) + (if v = y then 4 else 0) ≤
      f v + (if f v = 0 then 1 else 0) := by
    by_cases h : v = x
    · subst v; simp [ne]; omega
    by_cases g : v = y
    · subst v; simp [h]; omega
    simp only [if_neg h, if_neg g]
    split <;> omega
  have t := sum_le_sum (s:=univ) fun v _ => e v
  simp [sum_add_distrib] at t
  omega

lemma row_budget (h : ConnCubic G) :
    n*(n*5) + (∑ u, ((46 - #{w | G.dist u w ≤ 4}) + ∑ w, (G.dist u w - 5))) ≤ 2*wiener G + n*83 := by
  have row (i : Fin n) : (∑ k ∈ range 5, #{v | G.dist i v ≤ k}) + (46 - #{z | G.dist i z ≤ 4}) ≤ 83 := by
    have a := ball_cap h i 0
    have b := ball_cap h i 1
    have c := ball_cap h i 2
    have d := ball_cap h i 3
    have e := ball_cap h i 4
    norm_num [sum_range_succ] at a b c d e ⊢
    omega
  have eq := sum_le_sum (s := univ) fun i _ => row i
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at eq
  have hl := layers G 5
  rw [twice_dist] at hl
  simp only [sum_add_distrib]
  omega

lemma heavy (h : ConnCubic G) {x y : Fin n} (hd : 7 ≤ G.dist x y) :
    5 ≤ ((46 - #{w | G.dist x w ≤ 4}) + ∑ w, (G.dist x w - 5)) := by
  have hh : (∑ _z ∈ G.neighborFinset y, 1 : ℕ) ≤
      ∑ z ∈ G.neighborFinset y, (G.dist x z - 5) := by
    refine sum_le_sum fun z hz => ?_
    have ht := h.1.dist_triangle (u:=x) (v:=z) (w:=y)
    rw [dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset y z).mp hz).symm] at ht
    omega
  simp only [sum_const, card_neighborFinset_eq_degree,h.2,smul_eq_mul] at hh
  have b := sum_le_sum_of_subset (f:=fun z => G.dist x z - 5)
    (subset_univ (insert y (G.neighborFinset y)))
  rw [sum_insert (by simp)] at b
  omega

lemma perfect_mass (h : ConnCubic G) (hd : 7 ≤ G.diam) :
    n*(n*5) + n + 8 ≤ 2*wiener G + n*83 + #{v | ((46 - #{w | G.dist v w ≤ 4}) + ∑ w, (G.dist v w - 5)) = 0} := by
  have : Nonempty (Fin n) := h.1.nonempty
  obtain ⟨x,y,he⟩ := G.exists_dist_eq_diam
  have a := heavy h (hd.trans_eq he.symm)
  have b := heavy h (x:=y) (y:=x) (by rw [SimpleGraph.dist_comm, he]; exact hd)
  have ne : x ≠ y := by rintro rfl; simp at he; omega
  have t := zeros (fun u : Fin n => (46 - #{w | G.dist u w ≤ 4}) + ∑ w, (G.dist u w - 5)) ne a b
  have := row_budget h
  omega

lemma plus_ten (h : ConnCubic G) {x y : Fin n} (hd : 8 ≤ G.dist x y) :
    #{z | G.dist y z ≤ 2} + 5 ≤ ∑ z, (G.dist x z - 5) := by
  have hh : (∑ _z ∈ G.neighborFinset y, 1 : ℕ) ≤
      ∑ z ∈ G.neighborFinset y, (G.dist x z - 6) := by
    refine sum_le_sum fun z hz => ?_
    have ht := h.1.dist_triangle (u:=x) (v:=z) (w:=y)
    rw [dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset y z).mp hz).symm] at ht
    omega
  simp only [sum_const, card_neighborFinset_eq_degree,h.2,smul_eq_mul] at hh
  have b := sum_le_sum_of_subset (f:=fun z => G.dist x z - 6)
    (subset_univ (insert y (G.neighborFinset y)))
  rw [sum_insert (by simp)] at b
  have e (z : Fin n) : (if G.dist y z ≤ 2 then 1 else 0) + (G.dist x z - 6) ≤ G.dist x z - 5 := by
    have t := h.1.dist_triangle (u:=x) (v:=z) (w:=y)
    rw [SimpleGraph.dist_comm (u:=z)] at t
    split <;> omega
  have t := sum_le_sum (s:=univ) fun z _ => e z
  simp [sum_add_distrib] at t
  omega

lemma sixty (h : ConnCubic G) (hd : 8 ≤ G.diam) :
    n*(n*5) + 60 ≤ 2*wiener G + n*83 := by
  have : Nonempty (Fin n) := h.1.nonempty
  obtain ⟨u,v,he⟩ := G.exists_dist_eq_diam
  let B := fun x => insert x (G.neighborFinset x)
  have block (x y : Fin n) (e : 8 ≤ G.dist x y) :
      30 + #{z | G.dist y z ≤ 2} ≤
        (∑ i ∈ B x, ((46 - #{w | G.dist i w ≤ 4}) + ∑ w, (G.dist i w - 5))) + #{z | G.dist x z ≤ 2} := by
    have hN : (∑ _i ∈ G.neighborFinset x, 5 : ℕ) ≤ ∑ i ∈ G.neighborFinset x, ((46 - #{w | G.dist i w ≤ 4}) + ∑ w, (G.dist i w - 5)) := by
      refine sum_le_sum fun i hi => heavy h (y:=y) ?_
      have t := h.1.dist_triangle (u:=x) (v:=i) (w:=y)
      rw [dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset x i).mp hi)] at t
      omega
    simp only [sum_const,card_neighborFinset_eq_degree,h.2,smul_eq_mul] at hN
    have t := plus_ten h e
    have r := ball_step h x 2
    have s := ball_step h x 3
    have c := ball_cap h x 2
    norm_num at r s c
    unfold B
    rw [sum_insert (by simp)]
    omega
  have disj : Disjoint (B u) (B v) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have one (a b : Fin n) (m : b ∈ B a) : G.dist a b ≤ 1 := by
      rcases mem_insert.mp m with rfl | f
      · simp
      exact (dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset _ _).mp f)).le
    have t := h.1.dist_triangle (u:=u) (v:=i) (w:=v)
    rw [SimpleGraph.dist_comm (u:=i)] at t
    have := one u i hi
    have := one v i hj
    omega
  have t := sum_le_sum_of_subset (f:=(fun u : Fin n => (46 - #{w | G.dist u w ≤ 4}) + ∑ w, (G.dist u w - 5))) (subset_univ (B u ∪ B v))
  rw [sum_union disj] at t
  have a := block u v (hd.trans_eq he.symm)
  have b := block v u (by rw [SimpleGraph.dist_comm, he]; exact hd)
  have := row_budget h
  omega
/-- Among all Wiener minimizers choose one of least diameter. -/
lemma best_pair (H : SimpleGraph (Fin n)) (hh : ConnCubic H) :
    ∃ M : SimpleGraph (Fin n), ConnCubic M ∧
      (∀ C : SimpleGraph (Fin n), ConnCubic C → wiener M ≤ wiener C) ∧
      (∀ C : SimpleGraph (Fin n), ConnCubic C → wiener C = wiener M → M.diam ≤ C.diam) := by
  let W := {w | ∃ C : SimpleGraph (Fin n), ConnCubic C ∧ wiener C = w}
  obtain ⟨A,hA,ha⟩ := Nat.sInf_mem (s := W) ⟨_,H,hh,rfl⟩
  let E := {d | ∃ C : SimpleGraph (Fin n), ConnCubic C ∧ wiener C = sInf W ∧ C.diam = d}
  obtain ⟨M,hM,hw,hd⟩ := Nat.sInf_mem (s := E) ⟨_,A,hA,ha,rfl⟩
  exact ⟨M,hM,fun C hc => hw.le.trans (Nat.sInf_le (s := W) ⟨C,hc,rfl⟩),
    fun C hc h => hd.le.trans (Nat.sInf_le (s := E) ⟨C,hc,h.trans hw,rfl⟩)⟩


lemma five_le (h : ConnCubic G) (lo : 64 ≤ n) : 5 ≤ D n := by
  have hD : ∃ H : SimpleGraph (Fin n), ConnCubic H ∧ H.diam = D n :=
    Nat.sInf_mem (s := {d | ∃ H : SimpleGraph (Fin n), ConnCubic H ∧ H.diam = d})
      ⟨G.diam,G,h,rfl⟩
  obtain ⟨H,hh,he⟩ := hD
  by_contra! small
  have : Nonempty (Fin n) := hh.1.nonempty
  obtain ⟨x⟩ := hh.1.nonempty
  have cap := ball_cap hh x 4
  have full : ∀ y, H.dist x y ≤ 4 := fun y =>
    (H.dist_le_diam (connected_iff_ediam_ne_top.mp hh.1)).trans (by omega)
  simp [full] at cap
  omega

/-- A reachable vertex j is marked by the bit at position 7j.
Modulo 127 each mark contributes one since 2^7 = 128. Thus the remainder
is a certified lower bound for the size of the marked set. -/
lemma count_marks (m : ℕ) (s : Finset (Fin n))
    (h : ∀ i, m.testBit i → ∃ v ∈ s, 7 * v.val = i) : m % 127 ≤ #s := by
  have sub : m.bitIndices.toFinset ⊆ s.image (fun v => 7 * v.val) := by
    intro i hi
    exact mem_image.mpr (h i (Nat.mem_bitIndices.mp (List.mem_toFinset.mp hi)))
  have hm : (∑ i ∈ m.bitIndices.toFinset, 2 ^ i) ≡
      (∑ _i ∈ m.bitIndices.toFinset, 1) [MOD 127] := by
    apply Nat.ModEq.sum
    intro i hi
    obtain ⟨v, _, rfl⟩ := mem_image.mp (sub hi)
    rw [pow_mul]
    simpa only [one_pow] using (show (2 : ℕ)^7 ≡ 1 [MOD 127] by decide).pow v.val
  rw [List.sum_toFinset _ Nat.bitIndices_nodup, Nat.sum_map_two_pow_bitIndices] at hm
  simp only [sum_const, smul_eq_mul, mul_one] at hm
  exact le_trans (le_of_eq hm) ((Nat.mod_le _ _).trans ((card_le_card sub).trans card_image_le))

/-- Starting at a vertex, mark its ball by taking the union of the
three neighbouring balls of the previous radius and the vertex itself.
Checking all marks at the final radius certifies connectivity. The sums
of earlier marks bound the total distance by the layer formula. -/
lemma marked_cubic [NeZero n] (a b c : Fin n → Fin n) (r W : ℕ)
    (rows : ∀ i, a i < b i ∧ b i < c i ∧ i ≠ a i ∧ i ≠ b i ∧ i ≠ c i ∧
      (i = a (a i) ∨ i = b (a i) ∨ i = c (a i)) ∧
      (i = a (b i) ∨ i = b (b i) ∨ i = c (b i)) ∧
      (i = a (c i) ∨ i = b (c i) ∨ i = c (c i)))
    (check :
    let mark : ℕ → Fin n → ℕ := Nat.rec (motive := fun _ => Fin n → ℕ)
      (fun v => 2 ^ (7 * v.val))
      (fun _ prev v => 2 ^ (7 * v.val) ||| prev (a v) ||| prev (b v) ||| prev (c v))
    (∀ u, n ≤ mark r u % 127) ∧
    n * (n * r) ≤ W + ∑ u, ∑ k ∈ range r, mark k u % 127) :
    ∃ G : SimpleGraph (Fin n), ConnCubic G ∧ G.diam ≤ r ∧ (∑ i, ∑ j, G.dist i j) ≤ W := by
  classical
  let K : SimpleGraph (Fin n) := {
    Adj i j := j = a i ∨ j = b i ∨ j = c i
    symm := ⟨by
      intro i j hij
      obtain ⟨_, _, _, _, _, ha, hb, hc⟩ := rows i
      rcases hij with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc⟩
    loopless := ⟨by
      intro i h
      obtain ⟨_, _, ha, hb, hc, _⟩ := rows i
      exact h.elim ha (Or.rec hb hc)⟩ }
  let mark : ℕ → Fin n → ℕ := Nat.rec (motive := fun _ => Fin n → ℕ)
    (fun v => 2 ^ (7 * v.val))
    (fun _ prev v => 2 ^ (7 * v.val) ||| prev (a v) ||| prev (b v) ||| prev (c v))
  have seen (k : ℕ) (i : Fin n) (l : ℕ) (hl : (mark k i).testBit l) :
      ∃ j : Fin n, (K.Reachable i j ∧ K.dist i j ≤ k) ∧ 7 * j.val = l := by
    induction k generalizing i with
    | zero =>
      change (2 ^ (7 * i.val)).testBit l at hl
      rw [Nat.testBit_two_pow] at hl
      exact ⟨i, ⟨.refl i, (SimpleGraph.dist_self).le⟩, of_decide_eq_true hl⟩
    | succ k ih =>
      have via (t : Fin n) (e : K.Adj i t) (ht : (mark k t).testBit l) :
          ∃ j : Fin n, (K.Reachable i j ∧ K.dist i j ≤ k+1) ∧ 7 * j.val = l := by
        obtain ⟨j, ⟨p, h⟩, eq⟩ := ih t ht
        refine ⟨j, ⟨e.reachable.trans p, ?_⟩, eq⟩
        exact (e.reachable.dist_triangle_left j).trans (by rw [dist_eq_one_iff_adj.mpr e]; omega)
      change (2 ^ (7 * i.val) ||| mark k (a i) ||| mark k (b i) ||| mark k (c i)).testBit l at hl
      simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at hl
      rcases hl with ((eq | ha) | hb) | hc
      · exact ⟨i, ⟨.refl i, by simp⟩, eq⟩
      · exact via _ (.inl rfl) ha
      · exact via _ (.inr (.inl rfl)) hb
      · exact via _ (.inr (.inr rfl)) hc
  have cover (i j : Fin n) : K.Reachable i j ∧ K.dist i j ≤ r := by
    let s := univ.filter fun v => K.Reachable i v ∧ K.dist i v ≤ r
    have sub : n ≤ #s := by
      refine (check.1 i).trans (count_marks _ _ ?_)
      intro l hl
      obtain ⟨v, hv, eq⟩ := seen r i l hl
      exact ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩, eq⟩
    have full : s = univ :=
      eq_of_subset_of_card_le (subset_univ _) (by simpa using sub)
    exact (mem_filter.mp (show j ∈ s from full.symm ▸ mem_univ j)).2
  refine ⟨K, ⟨⟨fun i j => (cover i j).1⟩, ?_⟩, ?_, ?_⟩
  · intro i
    obtain ⟨hab, hbc, _⟩ := rows i
    rw [← card_neighborFinset_eq_degree]
    trans #({a i, b i, c i} : Finset (Fin n))
    · congr 1
      ext j
      simp only [mem_neighborFinset, mem_insert, mem_singleton]
      rfl
    · simp [hab.ne, hbc.ne, (hab.trans hbc).ne]
  · obtain ⟨x,y,he⟩ := K.exists_dist_eq_diam
    exact he ▸ (cover x y).2
  · have bound : (∑ i, ∑ k ∈ range r, mark k i % 127) ≤
        ∑ i, ∑ k ∈ range r, #{j | K.dist i j ≤ k} := by
      refine sum_le_sum fun i _ => sum_le_sum fun k _ => count_marks _ _ ?_
      intro l hl
      obtain ⟨v, hv, eq⟩ := seen k i l hl
      exact ⟨v, mem_filter.mpr ⟨mem_univ _, hv.2⟩, eq⟩
    have zero : (∑ i, ∑ j, (K.dist i j - r)) = 0 :=
      sum_eq_zero fun i _ => sum_eq_zero fun j _ => Nat.sub_eq_zero_of_le (cover i j).2
    have eq := layers K r
    rw [zero, add_zero] at eq
    exact Nat.le_of_add_le_add_right (eq.trans_le (check.2.trans (Nat.add_le_add_left bound W)))
/-- In base 100, the three successive digits for vertex i are the
labels of its neighbours in increasing order. Read from left to right
starting at vertex zero. The underscores separate vertices. -/
lemma table [NeZero n] (r W data : ℕ) (valid :
    let row := fun i : Fin n => data / 1_000_000 ^ (n - 1 - i.val) % 1_000_000
    let a := fun i => Fin.ofNat n (row i / 10_000)
    let b := fun i => Fin.ofNat n (row i / 100 % 100)
    let c := fun i => Fin.ofNat n (row i % 100)
    (∀ i, a i < b i ∧ b i < c i ∧ i ≠ a i ∧ i ≠ b i ∧ i ≠ c i ∧
      (i = a (a i) ∨ i = b (a i) ∨ i = c (a i)) ∧
      (i = a (b i) ∨ i = b (b i) ∨ i = c (b i)) ∧
      (i = a (c i) ∨ i = b (c i) ∨ i = c (c i))) ∧
    (let mark : ℕ → Fin n → ℕ := Nat.rec (motive := fun _ => Fin n → ℕ)
      (fun v => 2 ^ (7 * v.val))
      (fun _ prev v => 2 ^ (7 * v.val) ||| prev (a v) ||| prev (b v) ||| prev (c v))
    (∀ u, n ≤ mark r u % 127) ∧
    n * (n * r) ≤ W + ∑ u, ∑ k ∈ range r, mark k u % 127)) :
    ∃ G : SimpleGraph (Fin n), ConnCubic G ∧ G.diam ≤ r ∧ (∑ i, ∑ j, G.dist i j) ≤ W := by
  let row := fun i : Fin n => data / 1_000_000 ^ (n - 1 - i.val) % 1_000_000
  let a := fun i => Fin.ofNat n (row i / 10_000)
  let b := fun i => Fin.ofNat n (row i / 100 % 100)
  let c := fun i => Fin.ofNat n (row i % 100)
  exact marked_cubic a b c r W valid.1 valid.2


set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma witness64 :
    ∃ G : SimpleGraph (Fin 64), ConnCubic G ∧ G.diam ≤ 6 ∧
      (∑ i, ∑ j, G.dist i j) ≤ 15184 := by
  exact table 6 15184
    (((((223235_214260_175153_272938_242836_152452_084454_133040_061550_305361_121655_223457 * 1_000_000^12 +
      104758_071621_203762_050821_101329_025559_253258_485163_143360_011315_001163_273644) * 1_000_000^12 +
      040558_183846_414557_032356_043740_031639_070935_333952_001842_203143_113754_003043) * 1_000_000^12 +
      042345_142834_032562_293157_072848_265061_013259_333544_062343_263659_254850_124961) * 1_000_000^12 +
      194046_475660_084146_021952_053151_020962_063455_101754_274963_112639_121824_174245) * 1_000_000^4 +
      012049_094147_143853_192256)
    (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma witness66 :
    ∃ G : SimpleGraph (Fin 66), ConnCubic G ∧ G.diam ≤ 6 ∧
      (∑ i, ∑ j, G.dist i j) ≤ 16318 := by
  exact table 6 16318
    (((((525364_031126_162359_012838_050914_042742_143152_183056_194048_042263_435460_012344 * 1_000_000^12 +
      313647_305964_040641_182634_025065_265360_071535_082049_194355_344648_093365_021137) * 1_000_000^12 +
      293952_454651_011517_053740_035563_244449_071357_061238_363761_224760_152141_183961) * 1_000_000^12 +
      123246_232732_033158_243565_082753_143462_055456_102062_112945_254454_212536_123357) * 1_000_000^12 +
      082150_192957_164858_256364_000624_001740_104245_202861_074258_304749_385056_021362) * 1_000_000^6 +
      101733_323555_414359_092851_001351_162239)
    (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma witness68 :
    ∃ G : SimpleGraph (Fin 68), ConnCubic G ∧ G.diam ≤ 6 ∧
      (∑ i, ∑ j, G.dist i j) ≤ 17486 := by
  exact table 6 17486
    (((((213459_293842_274052_071259_195458_444863_093543_032464_286266_061130_333945_094562 * 1_000_000^12 +
      031467_464765_123038_273248_182667_525360_163955_043649_343757_003552_253444_373849) * 1_000_000^12 +
      074054_222958_164466_021531_083740_012531_091448_272939_154661_106063_002022_062141) * 1_000_000^12 +
      195661_202328_011423_101831_022428_354256_014147_065455_052226_101150_133257_134264) * 1_000_000^12 +
      051530_192360_455961_586265_021721_176567_042443_184357_364166_204655_042551_000350) * 1_000_000^8 +
      173349_323650_081151_053364_074763_135153_082656_121653)
    (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma witness72 :
    ∃ G : SimpleGraph (Fin 72), ConnCubic G ∧ G.diam ≤ 6 ∧
      (∑ i, ∑ j, G.dist i j) ≤ 19996 := by
  exact table 6 19996
    (((((495269_354367_404556_305962_274071_394771_315870_214455_515263_122442_214864_173239 * 1_000_000^12 +
      091644_183134_496165_164669_121532_112950_132660_225465_234163_071030_192459_204647) * 1_000_000^12 +
      092235_405869_183353_044260_294270_172868_032171_061367_111636_265059_134461_012452) * 1_000_000^12 +
      323757_363862_374561_051167_020425_206270_092728_014566_071234_023843_152353_052365) * 1_000_000^12 +
      105457_001468_173356_085760_000835_264666_194858_075663_025055_364851_062554_032233) * 1_000_000^12 +
      182751_143438_033741_082055_106668_141947_435364_013139_294964_001525_062841_040530)
    (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma witness74 :
    ∃ G : SimpleGraph (Fin 74), ConnCubic G ∧ G.diam ≤ 6 ∧
      (∑ i, ∑ j, G.dist i j) ≤ 21280 := by
  exact table 6 21280
    ((((((022152_253346_001725_287071_253151_152732_105672_124870_184063_244467_063857_414569 * 1_000_000^12 +
      075357_223239_202866_053138_244965_024858_083342_233660_144773_005668_132667_193065) * 1_000_000^12 +
      091651_010204_223446_053559_031431_535462_233452_041528_051363_011837_263066_274149) * 1_000_000^12 +
      193843_334155_101536_135862_086570_113537_184473_364445_094243_114348_012657_205872) * 1_000_000^12 +
      071745_163572_535973_042454_003059_122950_295161_376071_062164_101246_173947_275052) * 1_000_000^12 +
      195562_546469_293960_083264_566163_162340_143469_092268_216771_116166_030740_035568) * 1_000_000^2 +
      064749_204250)
    (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
lemma witness76 :
    ∃ G : SimpleGraph (Fin 76), ConnCubic G ∧ G.diam ≤ 6 ∧
      (∑ i, ∑ j, G.dist i j) ≤ 22630 := by
  exact table 6 22630
    ((((((282930_031464_051928_014656_060744_026375_046266_041430_215460_244475_213169_131864 * 1_000_000^12 +
      424366_114359_010723_263967_264573_213053_114775_023846_415260_081017_444871_143740) * 1_000_000^12 +
      096769_425471_151650_293536_000273_002732_000717_106574_295159_526170_376173_274255) * 1_000_000^12 +
      275667_233449_196668_155768_235558_205962_122535_121349_040922_166265_031974_187072) * 1_000_000^12 +
      225174_374369_265464_324857_203356_176870_082550_354072_033652_395158_405763_133241) * 1_000_000^12 +
      082063_333471_064145_055860_011150_314572_061238_152436_383953_102449_334753_222561) * 1_000_000^4 +
      475565_162834_314648_050918)
    (by decide +kernel)

theorem main : H1 → H2 → H3 → OMA.R_minimum_wiener_cubic_diameter_plus_one_R1_H2_R1_H2_R2.H3 := by
  intro paid finite large n he lo skip H hh high G hg _
  obtain ⟨M,hm,best,tie⟩ := best_pair G hg
  by_cases ok : M.diam ≤ H.diam + 1
  · exact ⟨M,hm,ok,best G hg⟩
  have stop (q : ∃ C : SimpleGraph (Fin n), ConnCubic C ∧
      (wiener C < wiener M ∨ (wiener C = wiener M ∧ C.diam < M.diam))) : False := by
    obtain ⟨C,hc,lt | ⟨eq,lt⟩⟩ := q
    · exact (best C hc).not_gt lt
    exact (tie C hc eq).not_gt lt
  have bound : D n ≤ H.diam :=
    Nat.sInf_le (s := {d | ∃ A : SimpleGraph (Fin n), ConnCubic A ∧ A.diam = d}) ⟨H,hh,rfl⟩
  have flow := paid n M hm best
  by_cases big : 78 ≤ n
  · exact False.elim (stop (large n he big M hm (by omega) flow))
  have far : 7 ≤ M.diam := by omega
  have floor := five_le hm lo
  have mass := deficit_budget hm far
  have weak : n*(n*5)+16 ≤ 2*wiener M+n*83 := by omega
  have sharp := perfect_mass hm far
  have excess := sixty hm
  clear mass
  obtain ⟨k,hk⟩ := he
  have sizes : n = 64 ∨ n = 66 ∨ n = 68 ∨ n = 72 ∨ n = 74 ∨ n = 76 := by omega
  rcases sizes with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨C,hc,dc,wc⟩ := witness64
    rw [twice_dist] at wc
    exact ⟨C,hc,by omega,by have := best G hg; omega⟩
  · obtain ⟨C,hc,dc,wc⟩ := witness66
    rw [twice_dist] at wc
    exact ⟨C,hc,by omega,by have := best G hg; omega⟩
  · obtain ⟨C,hc,dc,wc⟩ := witness68
    rw [twice_dist] at wc
    exact ⟨C,hc,by omega,by have := best G hg; omega⟩
  · obtain ⟨C,hc,dc,wc⟩ := witness72
    rw [twice_dist] at wc
    by_cases cheap : wiener M < 9998
    · have d : M.diam = 7 := by by_contra! e; have := excess (by omega); omega
      exact False.elim (stop (finite 72 9998 30 (by decide) (by omega) M hm d cheap (by omega) flow))
    exact ⟨C,hc,by omega,by have := best G hg; omega⟩
  · obtain ⟨C,hc,dc,wc⟩ := witness74
    rw [twice_dist] at wc
    by_cases cheap : wiener M < 10640
    · have d : M.diam = 7 := by by_contra! e; have := excess (by omega); omega
      exact False.elim (stop (finite 74 10640 42 (by decide) (by omega) M hm d cheap (by omega) flow))
    exact ⟨C,hc,by omega,by have := best G hg; omega⟩
  · obtain ⟨C,hc,dc,wc⟩ := witness76
    rw [twice_dist] at wc
    by_cases cheap : wiener M < 11315
    · have d : M.diam = 7 := by by_contra! e; have := excess (by omega); omega
      exact False.elim (stop (finite 76 11315 28 (by decide) (by omega) M hm d cheap (by omega) flow))
    exact ⟨C,hc,by omega,by have := best G hg; omega⟩
end OMA.R_minimum_wiener_cubic_diameter_plus_one_R1_H2_R1_H2_R2_H3_R1
