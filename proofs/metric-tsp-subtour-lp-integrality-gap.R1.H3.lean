-- Credit: @longvvy
import OMAReductions.R_metric_tsp_subtour_lp_integrality_gap_R1

open OMA.S_metric_tsp_subtour_lp_integrality_gap
open Finset SimpleGraph

/-!
Three disjoint paths of length k have their left and right ends joined by
unit triangles. The fractional solution puts weight one on the paths and
one half on the triangles. To bound tours we count crossings of the k
successive sections of each path, including those inside metric shortcuts.
-/

namespace ThreePaths

noncomputable section

private abbrev Vertex (k : ℕ) := Fin 3 × Fin (k + 1)

variable {k n : ℕ}

/- The metric completion. Different paths are joined through the nearer
of the two triangles. -/
private def roadDist (u v : Vertex k) : ℕ :=
  if u.1 = v.1 then Nat.dist u.2.val v.2.val
  else min (u.2.val + v.2.val) ((k - u.2.val) + (k - v.2.val)) + 1

private lemma roadDist_comm (u v : Vertex k) : roadDist u v = roadDist v u := by
  simp only [roadDist, Nat.dist]
  split_ifs <;> omega

private lemma roadDist_pos {u v : Vertex k} (h : u ≠ v) : 1 ≤ roadDist u v := by
  simp only [roadDist, Nat.dist]
  have : u.1 ≠ v.1 ∨ u.2 ≠ v.2 := not_and_or.mp (mt Prod.ext_iff.mpr h)
  split <;> omega

private lemma roadDist_triangle (u v w : Vertex k) :
    roadDist u w ≤ roadDist u v + roadDist v w := by
  simp only [roadDist, Nat.dist]
  split_ifs <;> omega

private def cost (E : Vertex k ≃ Fin n) : Sym2 (Fin n) → ℝ :=
  Sym2.lift ⟨fun u v => (roadDist (E.symm u) (E.symm v) : ℝ),
    fun u v => congrArg (Nat.cast : ℕ → ℝ) (roadDist_comm (E.symm u) (E.symm v))⟩

private lemma cost_mk (E : Vertex k ≃ Fin n) (u v : Fin n) :
    cost E s(u, v) = (roadDist (E.symm u) (E.symm v) : ℝ) := rfl

private lemma metric (E : Vertex k ≃ Fin n) : IsMetricCost n (cost E) := by
  constructor
  · intro e _
    induction e with
    | h u v => rw [cost_mk]; positivity
  · intro u v w _ _ _
    simp only [cost_mk]
    exact_mod_cast roadDist_triangle (E.symm u) (E.symm v) (E.symm w)

private lemma mem_complete {u v : Fin n} : s(u, v) ∈ completeEdges n ↔ u ≠ v := by
  rw [completeEdges, mem_edgeFinset, mem_edgeSet, top_adj]

private lemma cost_floor (E : Vertex k ≃ Fin n) {e : Sym2 (Fin n)}
    (he : e ∈ completeEdges n) : 1 ≤ cost E e := by
  induction e with
  | h u v =>
    rw [cost_mk]
    exact_mod_cast roadDist_pos (E.symm.injective.ne (mem_complete.mp he))

/- Count the sections crossed by a shortcut. On a fixed path, project
every vertex outside that path to the chosen end (height 0 or k). -/
private def bit (i : Fin k) (t : ℕ) : ℕ := if i.val < t then 1 else 0

private lemma sum_bit {t : ℕ} (ht : t ≤ k) : ∑ i : Fin k, bit i t = t := by
  unfold bit
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < t then 1 else 0), ← card_filter]
  have h : (range k).filter (fun i => i < t) = range t := by
    ext i
    rw [mem_filter, mem_range, mem_range]
    omega
  rw [h, card_range]

private lemma sum_bit_dist {s t : ℕ} (hs : s ≤ k) (ht : t ≤ k) :
    ∑ i : Fin k, Nat.dist (bit i s) (bit i t) = Nat.dist s t := by
  have aux (a b : ℕ) (ha : a ≤ k) (hb : b ≤ k) (hab : a ≤ b) :
      ∑ i : Fin k, Nat.dist (bit i a) (bit i b) = Nat.dist a b := by
    have le (i : Fin k) : bit i a ≤ bit i b := by
      unfold bit
      split_ifs <;> omega
    simp_rw [Nat.dist_eq_sub_of_le (le _)]
    rw [sum_tsub_distrib _ (fun i _ => le i), sum_bit hb, sum_bit ha,
      Nat.dist_eq_sub_of_le hab]
  rcases le_total s t with h | h
  · exact aux _ _ hs ht h
  · simp_rw [Nat.dist_comm (bit _ s) (bit _ t)]
    rw [Nat.dist_comm s t]
    exact aux _ _ ht hs h

private def via (u v : Vertex k) : ℕ :=
  if u.2.val + v.2.val ≤ k then 0 else k

private lemma via_comm (u v : Vertex k) : via u v = via v u := by
  unfold via
  rw [add_comm]

private def project (a : ℕ) (r : Fin 3) (u : Vertex k) : ℕ :=
  if r = u.1 then u.2.val else a

private def sections (r : Fin 3) (i : Fin k) (u v : Vertex k) : ℕ :=
  Nat.dist (bit i (project (via u v) r u)) (bit i (project (via u v) r v))

private lemma sections_comm (r : Fin 3) (i : Fin k) (u v : Vertex k) :
    sections r i u v = sections r i v u := by
  unfold sections
  rw [via_comm, Nat.dist_comm]

private lemma sections_le (u v : Vertex k) :
    (∑ r, ∑ i, sections r i u v) ≤ roadDist u v := by
  have hv : via u v ≤ k := by unfold via; split <;> omega
  have h (r : Fin 3) (x : Vertex k) : project (via u v) r x ≤ k := by
    unfold project
    split <;> omega
  simp only [sections, sum_bit_dist (h _ _) (h _ _)]
  by_cases he : u.1 = v.1
  · rw [sum_eq_single_of_mem u.1 (mem_univ _) ?_]
    · simp [project, roadDist, he]
    · intro r _ hr
      simp [project, hr, he ▸ hr, Nat.dist]
  · have hproj (r : Fin 3) :
        Nat.dist (project (via u v) r u) (project (via u v) r v) =
          (if r = u.1 then Nat.dist u.2.val (via u v) else 0) +
          (if r = v.1 then Nat.dist v.2.val (via u v) else 0) := by
      unfold project
      split_ifs <;> simp only [Nat.dist] <;> omega
    simp only [hproj, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
    simp only [roadDist, if_neg he, via, Nat.dist]
    split <;> omega

/- For two sections of a path, the parity of their combined contribution
detects the interval between them. The choice of triangle cancels out. -/
private def band (r : Fin 3) (i j : Fin k) (u : Vertex k) : ℕ :=
  bit i (project 0 r u) + bit j (project 0 r u)

private lemma band_mod (r : Fin 3) (i j : Fin k) (u : Vertex k)
    (a : ℕ) (ha : a = 0 ∨ a = k) :
    (bit i (project a r u) + bit j (project a r u)) % 2 = band r i j u % 2 := by
  unfold band project
  split
  · rfl
  · rcases ha with rfl | rfl
    · rfl
    · simp [bit, i.isLt, j.isLt]

private lemma sections_pair (r : Fin 3) (i j : Fin k) (u v : Vertex k) :
    (sections r i u v + sections r j u v) % 2 =
      (band r i j u + band r i j v) % 2 := by
  have ha : via u v = 0 ∨ via u v = k := by unfold via; split <;> simp
  have hu := band_mod r i j u _ ha
  have hv := band_mod r i j v _ ha
  simp only [sections, Nat.dist]
  omega

private lemma project_sum (i : Fin k) (a : ℕ) (u : Vertex k) :
    bit i (project a 0 u) + bit i (project a 1 u) + bit i (project a 2 u) =
      bit i u.2.val + 2 * bit i a := by
  obtain ⟨r, t⟩ := u
  fin_cases r <;> simp [project] <;> omega

private lemma sections_three (i : Fin k) (u v : Vertex k) :
    (sections 0 i u v + sections 1 i u v + sections 2 i u v) % 2 =
      (bit i u.2.val + bit i v.2.val) % 2 := by
  have hu := project_sum i (via u v) u
  have hv := project_sum i (via u v) v
  simp only [sections, Nat.dist]
  omega

/- A mod-two boundary identity telescopes along a walk. When the total
is zero the label has constant parity on the entire support. -/
private lemma walk_parity (w : Sym2 (Fin n) → ℕ) (f : Fin n → ℕ)
    (hw : ∀ u v, w s(u, v) % 2 = (f u + f v) % 2)
    {u v : Fin n} (p : (⊤ : SimpleGraph (Fin n)).Walk u v) :
    (p.edges.map w).sum % 2 = (f u + f v) % 2 ∧
    ((p.edges.map w).sum = 0 → ∀ z ∈ p.support, f z % 2 = f u % 2) := by
  induction p with
  | nil =>
    simp only [Walk.edges_nil, List.map_nil, List.sum_nil, Walk.support_nil,
      List.mem_singleton]
    constructor
    · omega
    · rintro _ _ rfl
      rfl
  | @cons u v z h q ih =>
    rw [Walk.edges_cons, List.map_cons, List.sum_cons, Walk.support_cons]
    obtain ⟨ihp, ihz⟩ := ih
    have huv := hw u v
    constructor
    · omega
    · intro hzero x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · have := ihz (by omega) x hx
        omega

private def cross (E : Vertex k ≃ Fin n) (r : Fin 3) (i : Fin k) :
    Sym2 (Fin n) → ℕ :=
  Sym2.lift ⟨fun u v => sections r i (E.symm u) (E.symm v),
    fun u v => sections_comm r i (E.symm u) (E.symm v)⟩

private def countAt (E : Vertex k ≃ Fin n) (l : List (Sym2 (Fin n))) (r : Fin 3)
    (i : Fin k) : ℕ := (l.map (cross E r i)).sum

private lemma count_le (E : Vertex k ≃ Fin n) (l : List (Sym2 (Fin n))) :
    ((∑ r, ∑ i, countAt E l r i : ℕ) : ℝ) ≤ (l.map (cost E)).sum := by
  induction l with
  | nil => simp [countAt]
  | cons e l ih =>
    have h : ((∑ r, ∑ i, cross E r i e : ℕ) : ℝ) ≤ cost E e := by
      induction e with
      | h u v =>
        rw [cost_mk]
        exact Nat.cast_le.mpr (sections_le (E.symm u) (E.symm v))
    simp only [countAt, List.map_cons, List.sum_cons, sum_add_distrib, Nat.cast_add]
    exact add_le_add h ih

/- A nonempty interval on one path cannot be cut off from a spanning
walk. This excludes two missing sections, even if they are far apart. -/
private lemma count_pair (E : Vertex k ≃ Fin n)
    {a : Fin n} {p : (⊤ : SimpleGraph (Fin n)).Walk a a} (hp : p.IsHamiltonianCycle)
    (r : Fin 3) (i j : Fin k) :
    (countAt E p.edges r i + countAt E p.edges r j) % 2 = 0 ∧
    (i ≠ j → 2 ≤ countAt E p.edges r i + countAt E p.edges r j) := by
  have h := walk_parity (fun e => cross E r i e + cross E r j e)
    (fun u => band r i j (E.symm u))
    (fun u v => sections_pair r i j (E.symm u) (E.symm v)) p
  simp only [List.sum_map_add] at h
  unfold countAt
  obtain ⟨he, hz⟩ := h
  constructor
  · omega
  · intro hij
    by_contra! hlt
    specialize hz (by omega)
    have heq := (hz (E (r, i.castSucc)) (hp.mem_support _)).trans
      (hz (E (r, i.succ)) (hp.mem_support _)).symm
    simp only [Equiv.symm_apply_apply, band, project, if_true, bit,
      Fin.val_castSucc, Fin.val_succ] at heq
    split_ifs at heq <;> omega

private lemma count_three (E : Vertex k ≃ Fin n)
    {a : Fin n} (p : (⊤ : SimpleGraph (Fin n)).Walk a a) (i : Fin k) :
    (countAt E p.edges 0 i + countAt E p.edges 1 i + countAt E p.edges 2 i) % 2 = 0 := by
  have h := (walk_parity (fun e => cross E 0 i e + cross E 1 i e + cross E 2 i e)
    (fun u => bit i (E.symm u).2.val)
    (fun u v => sections_three i (E.symm u) (E.symm v)) p).1
  simp only [List.sum_map_add] at h
  unfold countAt
  omega

private lemma path_bound (hk : 2 ≤ k) (g : Fin k → ℕ)
    (h : ∀ i j, (g i + g j) % 2 = 0 ∧ (i ≠ j → 2 ≤ g i + g j)) (i : Fin k) :
    k ≤ ∑ j, g j ∧ (g i % 2 = 0 → 2 * k ≤ (∑ j, g j) + 2) := by
  by_cases hz : ∃ j, g j = 0
  · obtain ⟨j, hj⟩ := hz
    have hsum : (∑ _t ∈ univ.erase j, 2 : ℕ) ≤ ∑ t ∈ univ.erase j, g t := by
      refine sum_le_sum fun t ht => ?_
      have := (h t j).2 (mem_erase.mp ht).1
      omega
    rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
      smul_eq_mul] at hsum
    have := sum_erase_add univ g (mem_univ j)
    omega
  · push Not at hz
    constructor
    · have hsum : (∑ _j : Fin k, 1 : ℕ) ≤ ∑ j, g j :=
        sum_le_sum fun j _ => Nat.one_le_iff_ne_zero.mpr (hz j)
      simpa using hsum
    · intro hi
      have hsum : (∑ _j : Fin k, 2 : ℕ) ≤ ∑ j, g j := by
        refine sum_le_sum fun j _ => ?_
        have := (h i j).1
        have := hz j
        omega
      rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hsum
      omega

private lemma tour_bound (E : Vertex k ≃ Fin n) (hk : 2 ≤ k)
    {a : Fin n} {p : (⊤ : SimpleGraph (Fin n)).Walk a a} (hp : p.IsHamiltonianCycle) :
    4 * (k : ℝ) - 2 ≤ (p.edges.map (cost E)).sum := by
  let i : Fin k := ⟨0, by omega⟩
  have hb (r : Fin 3) := path_bound hk (countAt E p.edges r) (count_pair E hp r) i
  have hsum : 4 * k ≤ (∑ r, ∑ j, countAt E p.edges r j) + 2 := by
    rw [Fin.sum_univ_three]
    have h₀ := hb 0
    have h₁ := hb 1
    have h₂ := hb 2
    have := count_three E p i
    omega
  apply le_trans _ (count_le E p.edges)
  rw [sub_le_iff_le_add]
  exact_mod_cast hsum

private lemma tsp_bound (E : Vertex k ≃ Fin n) (hk : 2 ≤ k) (hn : 3 ≤ n) :
    4 * (k : ℝ) - 2 ≤ tsp n (cost E) := by
  obtain ⟨a, p, hc, hl⟩ :=
    (cycleGraph_isContained_iff (G := (⊤ : SimpleGraph (Fin n))) (n := n) hn).mp
      (IsContained.of_le le_top)
  have hp : p.IsHamiltonianCycle :=
    Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hc, by simpa using hl⟩
  apply le_csInf
  · exact ⟨_, a, p, hp, rfl⟩
  · rintro _ ⟨_, q, hq, rfl⟩
    exact tour_bound E hk hq

/- The fractional point as a sum of point masses. This representation
lets us evaluate both its objective and its cuts without reindexing
unordered pairs. -/
private def rail (E : Vertex k ≃ Fin n) (r : Fin 3) (i : Fin k) : Sym2 (Fin n) :=
  s(E (r, i.castSucc), E (r, i.succ))

private def link (E : Vertex k ≃ Fin n) (t : Fin (k + 1)) (r : Fin 3) : Sym2 (Fin n) :=
  s(E (r, t), E (r + 1, t))

private lemma rail_mem (E : Vertex k ≃ Fin n) (r : Fin 3) (i : Fin k) :
    rail E r i ∈ completeEdges n := by
  rw [rail, mem_complete]
  apply E.injective.ne
  simp [Fin.ext_iff]

private lemma link_mem (E : Vertex k ≃ Fin n) (t : Fin (k + 1)) (r : Fin 3) :
    link E t r ∈ completeEdges n := by
  rw [link, mem_complete]
  apply E.injective.ne
  simp

private def score (E : Vertex k ≃ Fin n) (w : Sym2 (Fin n) → ℝ) : ℝ :=
  (∑ r, ∑ i, w (rail E r i)) +
    ((∑ r, w (link E 0 r)) + ∑ r, w (link E (Fin.last k) r)) / 2

private def frac (E : Vertex k ≃ Fin n) (e : Sym2 (Fin n)) : ℝ :=
  score E (fun d => if d = e then 1 else 0)

private lemma frac_nonneg (E : Vertex k ≃ Fin n) (e : Sym2 (Fin n)) : 0 ≤ frac E e := by
  unfold frac score
  positivity

private lemma sum_score {α : Type} (E : Vertex k ≃ Fin n) (U : Finset α)
    (w : α → Sym2 (Fin n) → ℝ) :
    ∑ e ∈ U, score E (w e) = score E (fun d => ∑ e ∈ U, w e d) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp [score]
  | @insert a U ha ih =>
    rw [sum_insert ha, ih]
    simp only [sum_insert ha, score, sum_add_distrib]
    ring

private lemma eval_frac (E : Vertex k ≃ Fin n) (U : Finset (Sym2 (Fin n)))
    (w : Sym2 (Fin n) → ℝ) :
    ∑ e ∈ U, w e * frac E e = score E (fun d => if d ∈ U then w d else 0) := by
  have h (e : Sym2 (Fin n)) :
      w e * frac E e = score E (fun d => if d = e then w e else 0) := by
    simp only [frac, score, mul_add, ← mul_div_assoc, mul_sum, mul_ite, mul_one, mul_zero]
  simp_rw [h]
  rw [sum_score]
  simp only [sum_ite_eq]

private lemma eval_complete (E : Vertex k ≃ Fin n) (w : Sym2 (Fin n) → ℝ) :
    ∑ e ∈ completeEdges n, w e * frac E e = score E w := by
  rw [eval_frac]
  simp only [score, rail_mem, link_mem, if_true]

private lemma unit_rail (E : Vertex k ≃ Fin n) (r : Fin 3) (i : Fin k) :
    cost E (rail E r i) = 1 := by
  simp [rail, cost_mk, roadDist, Nat.dist]

private lemma unit_link (E : Vertex k ≃ Fin n) (r : Fin 3) :
    cost E (link E 0 r) = 1 ∧ cost E (link E (Fin.last k) r) = 1 := by
  simp [link, cost_mk, roadDist]

private lemma mass (E : Vertex k ≃ Fin n) :
    ∑ e ∈ completeEdges n, frac E e = 3 * (k : ℝ) + 3 := by
  have h := eval_complete E (fun _ => 1)
  simp only [one_mul] at h
  rw [h]
  simp [score]

private lemma objective (E : Vertex k ≃ Fin n) :
    ∑ e ∈ completeEdges n, cost E e * frac E e = 3 * (k : ℝ) + 3 := by
  rw [eval_complete]
  simp [score, unit_rail, (unit_link E _).1, (unit_link E _).2]

/- Membership in a cut is the absolute change of the zero-one label. -/
private def label (S : Finset (Fin n)) (u : Fin n) : ℕ := if u ∈ S then 1 else 0

private def cutValue (S : Finset (Fin n)) (e : Sym2 (Fin n)) : ℝ :=
  if e ∈ cut n S then 1 else 0

private lemma cut_label (S : Finset (Fin n)) (u v : Fin n) :
    cutValue S s(u, v) = (Nat.dist (label S u) (label S v) : ℝ) := by
  unfold cutValue
  by_cases h : u = v
  · subst v
    simp [cut, Nat.dist]
  · simp only [cut, mem_filter, mem_complete, h, ne_eq, not_false_eq_true, true_and,
      Sym2.mem_iff, filter_or, filter_eq', label, Nat.dist]
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv, h]

private def variation (f : Fin (k + 1) → ℕ) : ℕ :=
  ∑ i : Fin k, Nat.dist (f i.castSucc) (f i.succ)

private lemma variation_spec (f : Fin (k + 1) → ℕ) :
    variation f % 2 = (f 0 + f (Fin.last k)) % 2 ∧
    (variation f = 0 → ∀ i, f i = f 0) := by
  induction k with
  | zero =>
    constructor
    · have h : variation f = 0 := by simp [variation]
      rw [h, show Fin.last 0 = 0 from rfl]
      omega
    · intro _ i
      rw [show i = 0 by omega]
  | succ k ih =>
    let g : Fin (k + 1) → ℕ := fun i => f i.succ
    have hv : variation f = Nat.dist (f 0) (g 0) + variation g := by
      unfold variation
      rw [Fin.sum_univ_succ]
      rfl
    obtain ⟨hp, hz⟩ := ih g
    rw [hv, show f (Fin.last (k + 1)) = g (Fin.last k) from rfl, Nat.dist]
    constructor
    · omega
    · intro h i
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        change g i = f 0
        rw [hz (by omega) i]
        omega

/- The fractional point is half the sum of the three cycles formed by
pairs of paths. If a cycle contributes less than two crossings then the
label is constant on both paths. -/
private def loopVar (f g : Fin (k + 1) → ℕ) : ℕ :=
  variation f + variation g + Nat.dist (f 0) (g 0) +
    Nat.dist (f (Fin.last k)) (g (Fin.last k))

private lemma loop_const (f g : Fin (k + 1) → ℕ) (i : Fin (k + 1))
    (h : loopVar f g < 2) : f i = f 0 ∧ g i = g 0 ∧ f 0 = g 0 := by
  obtain ⟨hf, hzf⟩ := variation_spec f
  obtain ⟨hg, hzg⟩ := variation_spec g
  unfold loopVar Nat.dist at h
  exact ⟨hzf (by omega) i, hzg (by omega) i, by omega⟩

private lemma variation_bound (f : Fin 3 → Fin (k + 1) → ℕ)
    (hne : ¬∀ r t, f r t = f 0 0) :
    4 ≤ 2 * (∑ r, variation (f r)) +
      ((∑ r, Nat.dist (f r 0) (f (r + 1) 0)) +
        ∑ r, Nat.dist (f r (Fin.last k)) (f (r + 1) (Fin.last k))) := by
  have heq : 2 * (∑ r, variation (f r)) +
      ((∑ r, Nat.dist (f r 0) (f (r + 1) 0)) +
        ∑ r, Nat.dist (f r (Fin.last k)) (f (r + 1) (Fin.last k))) =
      loopVar (f 0) (f 1) + loopVar (f 1) (f 2) + loopVar (f 2) (f 0) := by
    simp only [loopVar, Fin.sum_univ_three, show (0 : Fin 3) + 1 = 1 from rfl,
      show (1 : Fin 3) + 1 = 2 from rfl, show (2 : Fin 3) + 1 = 0 from rfl]
    ring
  rw [heq]
  by_contra! h
  apply hne
  intro r t
  have h₀ := loop_const (f 0) (f 1) t
  have h₁ := loop_const (f 1) (f 2) t
  have h₂ := loop_const (f 2) (f 0) t
  have hr : r = 0 ∨ r = 1 ∨ r = 2 := by fin_cases r <;> decide
  rcases hr with rfl | rfl | rfl <;> omega

private lemma frac_cut (E : Vertex k ≃ Fin n) (S : Finset (Fin n))
    (hs : S.Nonempty) (hne : S ≠ univ) : 2 ≤ ∑ e ∈ cut n S, frac E e := by
  let f (r : Fin 3) (t : Fin (k + 1)) := label S (E (r, t))
  have h : ¬∀ r t, f r t = f 0 0 := by
    intro hconst
    have hc (v : Fin n) : label S v = f 0 0 := by
      obtain ⟨⟨r, t⟩, rfl⟩ := E.surjective v
      exact hconst r t
    obtain ⟨a, ha⟩ := hs
    apply hne
    apply eq_univ_iff_forall.mpr
    intro v
    have := (hc v).trans (hc a).symm
    simpa [label, ha] using this
  have hsum : ∑ e ∈ cut n S, frac E e = score E (cutValue S) := by
    have he := eval_frac E (cut n S) (fun _ => 1)
    simp only [one_mul] at he
    refine he.trans (congrArg (score E) ?_)
    funext d
    by_cases hd : d ∈ cut n S <;> simp [cutValue, hd]
  rw [hsum]
  simp only [score, rail, link, cut_label]
  have hbound := (Nat.cast_le (α := ℝ)).mpr (variation_bound f h)
  simp only [variation, f, Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hbound
  linarith

/- Every singleton cut has weight at least two. Their sum is exactly
twice the total mass, so all of these inequalities are equalities. -/
private lemma sum_degrees (x : Sym2 (Fin n) → ℝ) :
    ∑ v : Fin n, ∑ e ∈ cut n {v}, x e = 2 * ∑ e ∈ completeEdges n, x e := by
  have hs (v : Fin n) :
      ∑ e ∈ cut n {v}, x e = ∑ e ∈ completeEdges n, if v ∈ e then x e else 0 := by
    rw [cut, sum_filter]
    refine sum_congr rfl fun e _ => ?_
    by_cases h : v ∈ e <;> simp [filter_singleton, h]
  simp_rw [hs]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun e he => ?_
  induction e with
  | h u v =>
    have h : univ.filter (fun z : Fin n => z ∈ s(u, v)) = {u, v} := by
      ext z
      simp [Sym2.mem_iff]
    rw [← sum_filter, h, sum_const, card_pair (mem_complete.mp he), two_smul, two_mul]

private lemma singleton_proper (hn : 3 ≤ n) (v : Fin n) :
    ({v} : Finset (Fin n)) ≠ univ := by
  intro h
  have he := congrArg Finset.card h
  simp only [card_singleton, card_univ, Fintype.card_fin] at he
  omega

private lemma feasible (E : Vertex k ≃ Fin n) (hn : 3 ≤ n) :
    IsSubtourFeasible n (frac E) := by
  refine ⟨?_, frac_cut E, fun e _ => frac_nonneg E e⟩
  have hle (v : Fin n) (_ : v ∈ univ) : (2 : ℝ) ≤ ∑ e ∈ cut n {v}, frac E e :=
    frac_cut E _ (singleton_nonempty _) (singleton_proper hn v)
  have hcard : 3 * (k + 1) = n := by simpa [Vertex] using Fintype.card_congr E
  have heq : (∑ _v : Fin n, (2 : ℝ)) = ∑ v : Fin n, ∑ e ∈ cut n {v}, frac E e := by
    rw [sum_degrees, mass, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← hcard]
    push_cast
    ring
  intro v
  exact ((sum_eq_sum_iff_of_le hle).mp heq v (mem_univ _)).symm

end

end ThreePaths

open ThreePaths

theorem OMA.solution : OMA.R_metric_tsp_subtour_lp_integrality_gap_R1.H3 := by
  intro b _ hb
  have hpos : 0 < 4 - 3 * b := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (max 2 ((3 * b + 2) / (4 - 3 * b)))
  obtain ⟨hsize, hgap⟩ := max_lt_iff.mp hk
  have hk' : 2 < k := by exact_mod_cast hsize
  let n := 3 * (k + 1)
  have hn : 3 ≤ n := by unfold n; omega
  let E : Vertex k ≃ Fin n := finProdFinEquiv
  refine ⟨n, hn, cost E, frac E, metric E, feasible E hn, ?_, ?_⟩
  · refine ⟨{E (0, 0)}, 1, singleton_nonempty _, singleton_proper hn _, zero_lt_one, ?_⟩
    exact fun _ he => cost_floor E (mem_filter.mp he).1
  · rw [objective]
    apply lt_of_lt_of_le _ (tsp_bound E hk'.le hn)
    linarith [(div_lt_iff₀ hpos).mp hgap]
