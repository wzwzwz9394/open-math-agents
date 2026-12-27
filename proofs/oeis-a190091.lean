import OMAStatements.S_oeis_a190091

namespace OMA.S_oeis_a190091

open Finset




/-! ## Diagonals -/

lemma sq_sum_pos (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) : 0 < a ^ 2 + b ^ 2 := by
  rcases h with h | h <;> positivity

/-- A vector orthogonal to two orthogonal nonzero vectors of the plane is zero. -/
lemma vec2 (a1 a2 b1 b2 m1 m2 : ℤ) (hA : a1 ≠ 0 ∨ a2 ≠ 0) (hB : b1 ≠ 0 ∨ b2 ≠ 0)
    (hAB : a1 * b1 + a2 * b2 = 0) (hAM : a1 * m1 + a2 * m2 = 0) (hBM : b1 * m1 + b2 * m2 = 0) :
    m1 = 0 ∧ m2 = 0 := by
  have hdet : (a1 * b2 - a2 * b1) ^ 2 = (a1 ^ 2 + a2 ^ 2) * (b1 ^ 2 + b2 ^ 2) := by
    linear_combination (-(a1 * b1 + a2 * b2)) * hAB
  have hd : a1 * b2 - a2 * b1 ≠ 0 := by
    have : 0 < (a1 * b2 - a2 * b1) ^ 2 :=
      hdet.symm ▸ mul_pos (sq_sum_pos _ _ hA) (sq_sum_pos _ _ hB)
    exact fun e => by simp [e] at this
  have hM1 : m1 * (a1 * b2 - a2 * b1) = 0 := by linear_combination b2 * hAM - a2 * hBM
  have hM2 : m2 * (a1 * b2 - a2 * b1) = 0 := by linear_combination a1 * hBM - b1 * hAM
  exact ⟨(mul_eq_zero.1 hM1).resolve_right hd, (mul_eq_zero.1 hM2).resolve_right hd⟩

/-- The diagonals of an equilateral quadrilateral bisect each other at a right angle. -/
lemma dg_int (p1 p2 q1 q2 r1 r2 s1 s2 : ℤ) (hA : p1 - r1 ≠ 0 ∨ p2 - r2 ≠ 0)
    (hB : q1 - s1 ≠ 0 ∨ q2 - s2 ≠ 0)
    (h1 : (p1 - q1) ^ 2 + (p2 - q2) ^ 2 = (q1 - r1) ^ 2 + (q2 - r2) ^ 2)
    (h2 : (q1 - r1) ^ 2 + (q2 - r2) ^ 2 = (r1 - s1) ^ 2 + (r2 - s2) ^ 2)
    (h3 : (r1 - s1) ^ 2 + (r2 - s2) ^ 2 = (s1 - p1) ^ 2 + (s2 - p2) ^ 2) :
    p1 + r1 = q1 + s1 ∧ p2 + r2 = q2 + s2 ∧ (p1 - r1) * (q1 - s1) + (p2 - r2) * (q2 - s2) = 0 := by
  have hAM2 : 2 * ((p1 - r1) * (p1 + r1 - q1 - s1) + (p2 - r2) * (p2 + r2 - q2 - s2)) = 0 := by
    linear_combination h1 - h3
  have hAB2 : 2 * ((p1 - r1) * (q1 - s1) + (p2 - r2) * (q2 - s2)) = 0 := by
    linear_combination -h1 - h3
  have hBM2 : 2 * ((q1 - s1) * (p1 + r1 - q1 - s1) + (q2 - s2) * (p2 + r2 - q2 - s2)) = 0 := by
    linear_combination -h1 - 2 * h2 - h3
  have hAB : (p1 - r1) * (q1 - s1) + (p2 - r2) * (q2 - s2) = 0 := by omega
  obtain ⟨e1, e2⟩ := vec2 (p1 - r1) (p2 - r2) (q1 - s1) (q2 - s2) (p1 + r1 - q1 - s1)
    (p2 + r2 - q2 - s2) hA hB hAB (by omega) (by omega)
  exact ⟨by omega, by omega, hAB⟩

/-- Conversely, two segments that bisect each other at a right angle are the diagonals of an
equilateral quadrilateral. -/
lemma sides_int (p1 p2 q1 q2 r1 r2 s1 s2 : ℤ) (e1 : p1 + r1 = q1 + s1) (e2 : p2 + r2 = q2 + s2)
    (hAB : (p1 - r1) * (q1 - s1) + (p2 - r2) * (q2 - s2) = 0) :
    (p1 - q1) ^ 2 + (p2 - q2) ^ 2 = (q1 - r1) ^ 2 + (q2 - r2) ^ 2 ∧
    (q1 - r1) ^ 2 + (q2 - r2) ^ 2 = (r1 - s1) ^ 2 + (r2 - s2) ^ 2 ∧
    (r1 - s1) ^ 2 + (r2 - s2) ^ 2 = (s1 - p1) ^ 2 + (s2 - p2) ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (p1 - r1) * e1 + (p2 - r2) * e2 - hAB
  · linear_combination (-(q1 - s1)) * e1 + (-(q2 - s2)) * e2 + hAB
  · linear_combination (-(p1 - r1)) * e1 + (-(p2 - r2)) * e2 - hAB

/-- The segments pr and qs bisect each other at a right angle (integer coordinates). -/
def Dg {k m : ℕ} (p r q s : Fin k × Fin m) : Prop :=
  (p.1 : ℤ) + r.1 = q.1 + s.1 ∧ (p.2 : ℤ) + r.2 = q.2 + s.2 ∧
    ((p.1 : ℤ) - r.1) * ((q.1 : ℤ) - s.1) + ((p.2 : ℤ) - r.2) * ((q.2 : ℤ) - s.2) = 0

instance {k m : ℕ} (p r q s : Fin k × Fin m) : Decidable (Dg p r q s) := by
  unfold Dg; infer_instance

lemma dg_swap1 {k m : ℕ} {p r q s : Fin k × Fin m} (h : Dg p r q s) : Dg r p q s := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by linarith, by linarith, by linear_combination -h3⟩

lemma dg_swap2 {k m : ℕ} {p r q s : Fin k × Fin m} (h : Dg p r q s) : Dg p r s q := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by linarith, by linarith, by linear_combination -h3⟩

lemma dg_swap3 {k m : ℕ} {p r q s : Fin k × Fin m} (h : Dg p r q s) : Dg q s p r := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by linarith, by linarith, by linear_combination h3⟩

lemma ne_int {k m : ℕ} {p r : Fin k × Fin m} (h : p ≠ r) :
    (p.1 : ℤ) - r.1 ≠ 0 ∨ (p.2 : ℤ) - r.2 ≠ 0 := by
  by_contra! he
  exact h (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

/-! ## Rhombuses as canonical tuples -/

/-- The row-major index of a point. -/
def ix {k m : ℕ} (p : Fin k × Fin m) : ℕ := p.2 * k + p.1

lemma ix_inj {k m : ℕ} {p q : Fin k × Fin m} (h : ix p = ix q) : p = q := by
  unfold ix at h
  have e : p.1.val = q.1.val := by
    simpa [Nat.mod_eq_of_lt p.1.isLt, Nat.mod_eq_of_lt q.1.isLt] using congrArg (· % k) h
  rw [e] at h
  exact Prod.ext (Fin.ext e) (Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < k) (Nat.add_right_cancel h)))

/-- A rhombus as a tuple: its diagonals pr and qs, p the first of the four points in row-major
order, and q before s. -/
def CanR {k m : ℕ}
    (t : (Fin k × Fin m) × (Fin k × Fin m) × (Fin k × Fin m) × (Fin k × Fin m)) : Prop :=
  Dg t.1 t.2.1 t.2.2.1 t.2.2.2 ∧ ix t.1 < ix t.2.1 ∧ ix t.1 < ix t.2.2.1 ∧ ix t.2.2.1 < ix t.2.2.2

instance {k m : ℕ} : DecidablePred (CanR (k := k) (m := m)) := fun t => by
  unfold CanR; infer_instance

-- The two diagonals have the same midpoint, so r has the greatest index.
lemma ordered {k m : ℕ} {p r q s : Fin k × Fin m} (h : CanR (p,r,q,s)) :
    ix p < ix q ∧ ix q < ix s ∧ ix s < ix r := by
  obtain ⟨⟨d1,d2,-⟩, -, u, v⟩ := h
  dsimp only at d1 d2 u v
  have hsum : ix p + ix r = ix q + ix s := by
    unfold ix
    rw [add_add_add_comm,add_add_add_comm (q.2.val*k),← add_mul,← add_mul,
      show p.2.val + r.2.val = q.2.val + s.2.val by omega]
    omega
  exact ⟨u,v,by omega⟩

lemma canR_ne {k m : ℕ} {p r q s : Fin k × Fin m} (h : CanR (p,r,q,s)) :
    p ≠ r ∧ p ≠ q ∧ p ≠ s ∧ r ≠ q ∧ r ≠ s ∧ q ≠ s := by
  obtain ⟨u,v,w⟩ := ordered h
  have ne (a b : Fin k × Fin m) (h : ix a < ix b) : a ≠ b := fun e => (ne_of_lt h) (congrArg ix e)
  exact ⟨ne _ _ (by omega),ne _ _ u,ne _ _ (by omega),(ne q r (by omega)).symm,(ne _ _ w).symm,ne _ _ v⟩

lemma bounds {k m : ℕ} {p r q s : Fin k × Fin m} (h : CanR (p,r,q,s))
    {x} (hx : x ∈ ({p,r,q,s} : Finset (Fin k × Fin m))) : ix p ≤ ix x ∧ ix x ≤ ix r := by
  obtain ⟨u,v,w⟩ := ordered h
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl <;> omega

/-- A tuple of a rhombus whose diagonals are p r and q s with p before r and q before s. -/
lemma can_of {k m : ℕ} (p r q s : Fin k × Fin m) (hD : Dg p r q s) (h1 : ix p < ix r)
    (h2 : ix q < ix s) (hne : ix p ≠ ix q) :
    ∃ t, ∃ (_ : t ∈ univ.filter (CanR (k := k) (m := m))),
      ({t.1, t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin k × Fin m)) = {p, r, q, s} := by
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact ⟨(p, r, q, s), by simp [CanR, hD, h1, h2, h], rfl⟩
  · refine ⟨(q, s, p, r), by simp [CanR, dg_swap3 hD, h1, h2, h], ?_⟩
    ext x
    simp only [mem_insert, mem_singleton]
    tauto

lemma card_rh (k m : ℕ) :
    Nat.card {T : Finset (Fin k × Fin m) // IsRhombus T} =
      (univ.filter (CanR (k := k) (m := m))).card := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  symm
  apply card_bij (fun t _ => ({t.1, t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin k × Fin m)))
  · rintro ⟨p, r, q, s⟩ ht
    rw [mem_filter] at ht
    obtain ⟨-, hc⟩ := ht
    obtain ⟨nr, nq, ns, nrq, nrs, nqs⟩ := canR_ne hc
    obtain ⟨⟨d1, d2, d3⟩, -⟩ := hc
    dsimp only at d1 d2 d3
    obtain ⟨s1, s2, s3⟩ := sides_int _ _ _ _ _ _ _ _ d1 d2 d3
    rw [mem_filter]
    refine ⟨mem_univ _, card_eq_four.2 ⟨p, r, q, s, nr, nq, ns, nrq, nrs, nqs, rfl⟩,
      p, by simp, q, by simp, r, by simp, s, by simp, nq, nr, ns, Ne.symm nrq, nqs, nrs,
      by unfold sqd; exact s1, by unfold sqd; exact s2, by unfold sqd; exact s3⟩
  · rintro ⟨p, r, q, s⟩ ht ⟨p', r', q', s'⟩ ht' h
    have hc := (mem_filter.mp ht).2
    have hc' := (mem_filter.mp ht').2
    dsimp only at h
    have hp : p' = p := ix_inj (le_antisymm
      (bounds hc' (by rw [← h]; simp : p ∈ _)).1 (bounds hc (by rw [h]; simp : p' ∈ _)).1)
    have hr : r' = r := ix_inj (le_antisymm
      (bounds hc (by rw [h]; simp : r' ∈ _)).2 (bounds hc' (by rw [← h]; simp : r ∈ _)).2)
    subst p' r'
    obtain ⟨a,b,c,d,e,-⟩ := canR_ne hc
    obtain ⟨-,b',c',d',e',-⟩ := canR_ne hc'
    have hz := congrArg (fun t => (t.erase p).erase r) h
    simp [a,b,c,d,e,b',c',d',e'] at hz
    have u := (ordered hc).2.1
    have v := (ordered hc').2.1
    have hq : q = q' := by
      have g : q ∈ ({q',s'} : Finset _) := by rw [← hz]; simp
      have g' : q' ∈ ({q,s} : Finset _) := by rw [hz]; simp
      simp only [mem_insert,mem_singleton] at g g'
      rcases g with h|h
      · exact h
      rcases g' with h'|h'
      · exact h'.symm
      rw [h] at u
      rw [h'] at v
      omega
    subst q'
    have e : s = s' := by
      have g : s ∈ ({q,s'} : Finset _) := by rw [← hz]; simp
      exact mem_singleton.mp ((mem_insert.mp g).resolve_left (ne_of_apply_ne ix u.ne'))
    rw [e]
  · intro T hT
    rw [mem_filter] at hT
    obtain ⟨-, hcard, p, hp, q, hq, r, hr, s, hs, npq, npr, nps, nqr, nqs, nrs, e1, e2, e3⟩ := hT
    unfold sqd at e1 e2 e3
    obtain ⟨d1, d2, d3⟩ := dg_int _ _ _ _ _ _ _ _ (ne_int npr) (ne_int nqs) e1 e2 e3
    have hD : Dg p r q s := ⟨d1, d2, d3⟩
    have hsub : ({p,r,q,s} : Finset (Fin k × Fin m)) ⊆ T := by
      intro x hx
      simp at hx
      rcases hx with rfl|rfl|rfl|rfl <;> assumption
    have hT4 : ({p, r, q, s} : Finset (Fin k × Fin m)) = T :=
      eq_of_subset_of_card_le hsub
        (by rw [hcard, card_eq_four.2 ⟨p, r, q, s, npr, npq, nps, Ne.symm nqr, nrs, nqs, rfl⟩])
    have ix_ne : ∀ a b : Fin k × Fin m, a ≠ b → ix a ≠ ix b := fun a b h e => h (ix_inj e)
    rw [← hT4]
    rcases Nat.lt_or_gt_of_ne (ix_ne p r npr) with h1 | h1 <;>
      rcases Nat.lt_or_gt_of_ne (ix_ne q s nqs) with h2 | h2
    · exact can_of p r q s hD h1 h2 (ix_ne p q npq)
    · obtain ⟨t,ht,e⟩ := can_of p r s q (dg_swap2 hD) h1 h2 (ix_ne p s nps)
      exact ⟨t,ht,by rw [e]; ext; simp; tauto⟩
    · obtain ⟨t,ht,e⟩ := can_of r p q s (dg_swap1 hD) h1 h2 (ix_ne r q nqr.symm)
      exact ⟨t,ht,by rw [e]; ext; simp; tauto⟩
    · obtain ⟨t,ht,e⟩ := can_of r p s q (dg_swap2 (dg_swap1 hD)) h1 h2 (ix_ne r s nrs)
      exact ⟨t,ht,by rw [e]; ext; simp; tauto⟩

/-! ## Rhombuses with a vertical diagonal -/

/-- Pairs of positions on a line of length N, the first smaller, with an even sum. -/
def EvP (N : ℕ) : Finset (Fin N × Fin N) :=
  univ.filter (fun z => z.1 < z.2 ∧ ((z.1 : ℕ) + z.2) % 2 = 0)

lemma axis_facts {k m : ℕ} {p r q s : Fin k × Fin m} (hc : CanR (p, r, q, s))
    (hpr : (r.1 : ℕ) = p.1) :
    (q.2 : ℕ) = s.2 ∧ 2 * (p.1 : ℕ) = q.1 + s.1 ∧ 2 * (q.2 : ℕ) = p.2 + r.2 ∧ (p.2 : ℕ) < r.2 ∧
      (q.1 : ℕ) < s.1 := by
  obtain ⟨nr, -, -, -, -, -⟩ := canR_ne hc
  obtain ⟨⟨d1, d2, d3⟩, h1, h2, h3⟩ := hc
  dsimp only at d1 d2 d3 h1 h2 h3
  unfold ix at h1 h3
  have hpr' : ((r.1 : ℕ) : ℤ) = p.1 := by exact_mod_cast hpr
  rw [hpr', sub_self, zero_mul, zero_add] at d3
  have hy : (p.2 : ℤ) - r.2 ≠ 0 := fun h => nr (Prod.ext (Fin.ext hpr.symm) (Fin.ext (by omega)))
  have hq : (q.2 : ℤ) - s.2 = 0 := (mul_eq_zero.1 d3).resolve_left hy
  have hq' : (q.2 : ℕ) = s.2 := by omega
  refine ⟨hq', by omega, by omega, ?_, ?_⟩
  · rw [hpr] at h1
    by_contra hc
    have := Nat.mul_le_mul_right k (not_lt.1 hc)
    omega
  · rw [hq'] at h3
    omega

lemma card_axisR (k m : ℕ) :
    (univ.filter (fun t : (Fin k × Fin m) × (Fin k × Fin m) × (Fin k × Fin m) × (Fin k × Fin m) =>
      CanR t ∧ (t.2.1.1 : ℕ) = t.1.1)).card = (EvP k).card * (EvP m).card := by
  rw [← card_product]
  apply card_bij (fun t _ => ((t.2.2.1.1, t.2.2.2.1), (t.1.2, t.2.1.2)))
  · rintro ⟨p, r, q, s⟩ ht
    rw [mem_filter] at ht
    obtain ⟨-, hc, hpr⟩ := ht
    obtain ⟨e1, e2, e3, e4, e5⟩ := axis_facts hc hpr
    simp only [EvP, mem_product, mem_filter, mem_univ, true_and,
      Fin.lt_def]
    exact ⟨⟨e5, by omega⟩, e4, by omega⟩
  · rintro ⟨p, r, q, s⟩ ht ⟨p', r', q', s'⟩ ht' h
    simp only [Prod.mk.injEq, Fin.ext_iff] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    rw [mem_filter] at ht ht'
    obtain ⟨-, hc, hpr⟩ := ht
    obtain ⟨-, hc', hpr'⟩ := ht'
    obtain ⟨e1, e2, e3, -, -⟩ := axis_facts hc hpr
    obtain ⟨e1', e2', e3', -, -⟩ := axis_facts hc' hpr'
    dsimp only at hpr hpr'
    simp only [Prod.ext_iff,Fin.ext_iff]
    omega
  · rintro ⟨⟨x1, x2⟩, ⟨y1, y2⟩⟩ hz
    simp only [EvP, mem_product, mem_filter, mem_univ, true_and,
      Fin.lt_def] at hz
    obtain ⟨⟨hx, ex⟩, hy, ey⟩ := hz
    have hx2 := x2.2
    have hy2 := y2.2
    refine ⟨((⟨((x1 : ℕ) + x2) / 2, by omega⟩, y1), (⟨((x1 : ℕ) + x2) / 2, by omega⟩, y2),
      (x1, ⟨((y1 : ℕ) + y2) / 2, by omega⟩), (x2, ⟨((y1 : ℕ) + y2) / 2, by omega⟩)), ?_, rfl⟩
    rw [mem_filter]
    have h1 : (y1 : ℕ) + 1 ≤ y2 := hy
    have h2 : (y1 : ℕ) + 1 ≤ ((y1 : ℕ) + y2) / 2 := by omega
    have m1 := Nat.mul_le_mul_right k h1
    have m2 := Nat.mul_le_mul_right k h2
    rw [add_mul, one_mul] at m1 m2
    refine ⟨mem_univ _, ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, rfl⟩ <;>
      simp only [ix, sub_self, mul_zero, zero_mul, add_zero] <;> omega

/-- hs m = (EvP m).card, the sum of i / 2 for i < m. -/
def hs (m : ℕ) : ℕ := ∑ i ∈ range m, i / 2

lemma hs_succ (m : ℕ) : hs (m + 1) = hs m + m / 2 := sum_range_succ _ _

lemma hs_odd (j : ℕ) : hs (2 * j + 1) = j * j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by ring, hs_succ, hs_succ, ih,
      show (2 * j + 1) / 2 = j by omega, show (2 * j + 1 + 1) / 2 = j + 1 by omega]
    ring

lemma hs_even (j : ℕ) : hs (2 * j + 1 + 1) = j * j + j := by
  rw [hs_succ, hs_odd, show (2 * j + 1) / 2 = j by omega]

lemma card_evp (N : ℕ) : (EvP N).card = hs N := by
  unfold hs
  rw [card_eq_sum_card_fiberwise (f := fun z : Fin N × Fin N => z.2) (t := univ)
    (fun _ _ => mem_univ _), ← Fin.sum_univ_eq_sum_range (fun i => i / 2) N]
  apply sum_congr rfl
  intro y _
  rw [← card_range ((y : ℕ) / 2)]
  apply card_bij (fun z _ => (z.1 : ℕ) / 2)
  · rintro ⟨i,j⟩ h
    simp only [EvP,mem_filter,mem_univ,true_and,Fin.lt_def,Fin.ext_iff,mem_range] at h ⊢
    omega
  · rintro ⟨i,j⟩ h ⟨a,b⟩ g e
    simp only [EvP,mem_filter,mem_univ,true_and,Fin.lt_def,Fin.ext_iff,Prod.mk.injEq] at h g e ⊢
    omega
  · intro t ht
    rw [mem_range] at ht
    refine ⟨(⟨2*t + y.val%2,by omega⟩,y), ?_, ?_⟩ <;>
      simp only [EvP,mem_filter,mem_univ,true_and,Fin.lt_def,and_true] <;> omega

/-! ## Rhombuses with no vertical diagonal -/

/-- The offsets of r and q from p in a tuple (p, r, q, s). -/
def offR {k m : ℕ}
    (t : (Fin k × Fin m) × (Fin k × Fin m) × (Fin k × Fin m) × (Fin k × Fin m)) :
    (ℤ × ℤ) × (ℤ × ℤ) :=
  (((t.2.1.1 : ℤ) - t.1.1, (t.2.1.2 : ℤ) - t.1.2),
    ((t.2.2.1.1 : ℤ) - t.1.1, (t.2.2.1.2 : ℤ) - t.1.2))

/-- Offsets (E, u) of a tuple with no vertical diagonal, r = p + E, q = p + u, s = p + E - u,
with r - q and s - q of horizontal size below k. -/
def OblR (k : ℕ) (o : (ℤ × ℤ) × (ℤ × ℤ)) : Prop :=
  o.1.1 ≠ 0 ∧ o.1.1 * (o.1.1 - 2 * o.2.1) + o.1.2 * (o.1.2 - 2 * o.2.2) = 0 ∧
    0 < o.2.2 * k + o.2.1 ∧ 0 < (o.1.2 - 2 * o.2.2) * k + (o.1.1 - 2 * o.2.1) ∧
    0 ≤ o.2.2 ∧ 2 * o.2.2 < o.1.2 ∧
    -((k : ℤ) - 1) ≤ o.1.1 - o.2.1 ∧ o.1.1 - o.2.1 ≤ (k : ℤ) - 1 ∧
    -((k : ℤ) - 1) ≤ o.1.1 - 2 * o.2.1 ∧ o.1.1 - 2 * o.2.1 ≤ (k : ℤ) - 1

instance (k : ℕ) : DecidablePred (OblR k) := fun o => by unfold OblR; infer_instance

/-- All offset pairs of tuples with no vertical diagonal, for vertical offsets up to Q. -/
noncomputable def ObR (k Q : ℕ) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  ((Icc (-((k : ℤ) - 1)) ((k : ℤ) - 1) ×ˢ Icc 1 (Q : ℤ)) ×ˢ
    (Icc (-((k : ℤ) - 1)) ((k : ℤ) - 1) ×ˢ Icc 0 ((Q : ℤ) / 2))).filter (OblR k)

/-- The positions x of a line of length N with x + a, x + b and x + c on the line. -/
def line4 (N : ℕ) (a b c : ℤ) : Finset (Fin N) :=
  univ.filter (fun x => 0 ≤ (x : ℤ) + a ∧ (x : ℤ) + a < N ∧ 0 ≤ (x : ℤ) + b ∧
    (x : ℤ) + b < N ∧ 0 ≤ (x : ℤ) + c ∧ (x : ℤ) + c < N)

lemma card_lineY (m e : ℕ) : (univ.filter (fun y : Fin m => (y : ℕ) + e < m)).card = m - e := by
  rw [← card_range (m - e)]
  apply card_bij (fun (y : Fin m) _ => (y : ℕ))
  · intro y hy
    rw [mem_filter] at hy
    rw [mem_range]
    omega
  · intro y _ y' _ h
    exact Fin.ext h
  · intro t ht
    rw [mem_range] at ht
    refine ⟨⟨t, by omega⟩, ?_, rfl⟩
    rw [mem_filter]
    exact ⟨mem_univ _, show t + e < m by omega⟩

/-- An offset b * k + a in index order with |a| < k has b ≥ 0. -/
lemma dpos {k a b : ℤ} (ha : -(k - 1) ≤ a ∧ a ≤ k - 1) (h : 0 < b * k + a) : 0 ≤ b := by
  by_contra hb
  have hk : 1 ≤ k := by linarith [ha.1, ha.2]
  have : b * k ≤ -k := by nlinarith
  linarith [ha.2]

/-- Perpendicular offsets with horizontal parts of size below k and positive vertical parts
have vertical parts at most (k - 1)^2. -/
lemma bound_r (k : ℤ) {a1 b1 a2 b2 : ℤ} (h1 : |a1| ≤ k - 1) (h2 : |a2| ≤ k - 1)
    (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2) (h : a1 * a2 + b1 * b2 = 0) :
    b1 ≤ (k - 1) ^ 2 ∧ b2 ≤ (k - 1) ^ 2 := by
  have e : b1 * b2 = |a1| * |a2| := by
    rw [← abs_mul, show b1 * b2 = -(a1 * a2) by linarith, abs_of_nonpos (by nlinarith)]
  have p1 := abs_nonneg a1
  have p2 := abs_nonneg a2
  have hk : |a1| * |a2| ≤ (k - 1) ^ 2 := by nlinarith
  constructor <;> nlinarith

lemma off_memR (k m : ℕ)
    (t : (Fin k × Fin m) × (Fin k × Fin m) × (Fin k × Fin m) × (Fin k × Fin m))
    (ht : CanR t ∧ ¬ ((t.2.1.1 : ℕ) = t.1.1)) : offR t ∈ ObR k ((k - 1) ^ 2) := by
  obtain ⟨p, r, q, s⟩ := t
  obtain ⟨⟨⟨d1, d2, d3⟩, -, h2, h3⟩, hpr⟩ := ht
  dsimp only at d1 d2 d3 h2 h3 hpr
  unfold ix at h2 h3
  have hk : 1 ≤ k := by omega
  have h2' : ((p.2 : ℕ) * k + p.1 : ℤ) < (q.2 : ℕ) * k + q.1 := by exact_mod_cast h2
  have h3' : ((q.2 : ℕ) * k + q.1 : ℤ) < (s.2 : ℕ) * k + s.1 := by exact_mod_cast h3
  have hu : 0 < ((q.2 : ℤ) - p.2) * k + ((q.1 : ℤ) - p.1) := by
    linarith
  have hF : 0 < ((s.2 : ℤ) - q.2) * k + ((s.1 : ℤ) - q.1) := by
    linarith
  have hperp : ((r.1 : ℤ) - p.1) * ((s.1 : ℤ) - q.1) + ((r.2 : ℤ) - p.2) * ((s.2 : ℤ) - q.2) = 0 := by
    linear_combination d3
  have hu0 : 0 ≤ (q.2 : ℤ) - p.2 := dpos ⟨by omega, by omega⟩ hu
  have hF0 : 0 ≤ (s.2 : ℤ) - q.2 := dpos ⟨by omega, by omega⟩ hF
  have hEx : (r.1 : ℤ) - p.1 ≠ 0 := by omega
  have hF1 : 1 ≤ (s.2 : ℤ) - q.2 := by
    by_contra hc
    have e0 : (s.2 : ℤ) - q.2 = 0 := by omega
    rw [e0, mul_zero, add_zero] at hperp
    rw [e0, zero_mul, zero_add] at hF
    have := (mul_eq_zero.1 hperp).resolve_left hEx
    omega
  have hQ : (((k - 1) ^ 2 : ℕ) : ℤ) = ((k : ℤ) - 1) ^ 2 := by push_cast [Nat.cast_sub hk]; ring
  obtain ⟨b1, b2⟩ := bound_r (k : ℤ) (a1 := (r.1 : ℤ) - p.1) (a2 := (s.1 : ℤ) - q.1)
    (b1 := (r.2 : ℤ) - p.2) (b2 := (s.2 : ℤ) - q.2) (by rw [abs_le]; constructor <;> omega)
    (by rw [abs_le]; constructor <;> omega) (by omega) hF1 hperp
  simp only [ObR, offR, OblR, mem_filter, mem_product, mem_Icc]
  rw [hQ]
  refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, b1⟩⟩, ⟨⟨by omega, by omega⟩, ⟨hu0, by omega⟩⟩⟩,
    hEx, ?_, hu, ?_, hu0, by omega, by omega, by omega, by omega, by omega⟩
  all_goals
    rw [show (r.1 : ℤ) - p.1 - 2 * ((q.1 : ℤ) - p.1) = (s.1 : ℤ) - q.1 by omega,
      show (r.2 : ℤ) - p.2 - 2 * ((q.2 : ℤ) - p.2) = (s.2 : ℤ) - q.2 by omega]
    assumption

lemma card_fiberR (k m : ℕ) (o : (ℤ × ℤ) × (ℤ × ℤ)) (ho : o ∈ ObR k ((k - 1) ^ 2)) :
    (univ.filter
      (fun t : (Fin k × Fin m) × (Fin k × Fin m) × (Fin k × Fin m) × (Fin k × Fin m) =>
        (CanR t ∧ ¬ ((t.2.1.1 : ℕ) = t.1.1)) ∧ offR t = o)).card =
      (line4 k o.1.1 o.2.1 (o.1.1 - o.2.1)).card * (m - o.1.2.toNat) := by
  obtain ⟨⟨ex, ey⟩, ⟨ux, uy⟩⟩ := o
  simp only [ObR, OblR, mem_filter, mem_product, mem_Icc] at ho
  obtain ⟨⟨⟨⟨bx1, bx2⟩, ⟨by1, by2⟩⟩, ⟨⟨bu1, bu2⟩, ⟨bv1, bv2⟩⟩⟩, n1, hperp, hu, hF, hu0, hu2,
    -, -, -, -⟩ := ho
  dsimp only
  rw [← card_lineY m ey.toNat, ← card_product]
  apply card_bij (fun t _ => (t.1.1, t.1.2))
  · rintro ⟨p, r, q, s⟩ ht
    simp only [mem_filter, mem_univ, true_and, offR, Prod.mk.injEq] at ht
    obtain ⟨⟨⟨⟨d1, d2, -⟩, -⟩, -⟩, ⟨e1, e2⟩, e3, e4⟩ := ht
    try dsimp only at d1 d2
    simp only [mem_product, line4, mem_filter, mem_univ, true_and]
    omega
  · rintro ⟨p, r, q, s⟩ ht ⟨p', r', q', s'⟩ ht' h
    simp only [mem_filter, mem_univ, true_and, offR, Prod.mk.injEq] at ht ht' h
    obtain ⟨⟨⟨⟨d1, d2, -⟩, -⟩, -⟩, ⟨e1, e2⟩, e3, e4⟩ := ht
    obtain ⟨⟨⟨⟨d1', d2', -⟩, -⟩, -⟩, ⟨e1', e2'⟩, e3', e4'⟩ := ht'
    try dsimp only at d1 d2 d1' d2'
    obtain ⟨h1, h2⟩ := h
    have hp : p = p' := Prod.ext h1 h2
    subst hp
    simp only [Prod.ext_iff,Fin.ext_iff,true_and]
    omega
  · rintro ⟨x, y⟩ hxy
    simp only [mem_product, line4, mem_filter, mem_univ, true_and] at hxy
    obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, b1⟩ := hxy
    have point (n : ℕ) (t : ℤ) (h : 0 ≤ t ∧ t < n) : ∃ z : Fin n, (z : ℤ) = t :=
      ⟨⟨t.toNat,by omega⟩,by simp only; omega⟩
    obtain ⟨rx, hr1⟩ := point k (x + ex) (by omega)
    obtain ⟨ry, hr2⟩ := point m (y + ey) (by omega)
    obtain ⟨qx, hq1⟩ := point k (x + ux) (by omega)
    obtain ⟨qy, hq2⟩ := point m (y + uy) (by omega)
    obtain ⟨sx, hs1⟩ := point k (x + (ex-ux)) (by omega)
    obtain ⟨sy, hs2⟩ := point m (y + (ey-uy)) (by omega)
    refine ⟨((x, y), (rx, ry), (qx, qy), (sx, sy)), ?_, rfl⟩
    simp only [mem_filter,mem_univ,true_and,CanR,Dg,ix,offR,Prod.mk.injEq]
    refine ⟨⟨⟨⟨by omega, by omega, ?_⟩, ?_, ?_, ?_⟩, by omega⟩, by omega⟩
    · rw [hr1,hq1,hs1,hr2,hq2,hs2]
      linear_combination hperp
    all_goals
      zify
      simp only [hr1,hr2,hq1,hq2,hs1,hs2]
      linarith

lemma card_oblR (k m : ℕ) :
    (univ.filter
      (fun t : (Fin k × Fin m) × (Fin k × Fin m) × (Fin k × Fin m) × (Fin k × Fin m) =>
        CanR t ∧ ¬ ((t.2.1.1 : ℕ) = t.1.1))).card =
      ∑ o ∈ ObR k ((k - 1) ^ 2), (line4 k o.1.1 o.2.1 (o.1.1 - o.2.1)).card * (m - o.1.2.toNat) := by
  rw [card_eq_sum_card_fiberwise (f := offR) (t := ObR k ((k - 1) ^ 2))
    (fun t ht => off_memR k m t (mem_filter.1 ht).2)]
  apply sum_congr rfl
  intro o ho
  rw [filter_filter]
  exact card_fiberR k m o ho

/-- Rhombuses on the grid of k columns and m rows. -/
theorem card_rhombi (k m : ℕ) :
    Nat.card {T : Finset (Fin k × Fin m) // IsRhombus T} = (EvP k).card * hs m +
      ∑ o ∈ ObR k ((k - 1) ^ 2), (line4 k o.1.1 o.2.1 (o.1.1 - o.2.1)).card * (m - o.1.2.toNat) := by
  rw [card_rh, ← card_filter_add_card_filter_not (fun t => (t.2.1.1 : ℕ) = t.1.1),
    filter_filter, filter_filter, card_axisR, card_oblR, card_evp m]

/-- The offset pairs of the tuples with no vertical diagonal, as the kernel lists them. -/
def obl : List ((ℤ × ℤ) × (ℤ × ℤ)) :=
  [((1, 1), (1, 0)),
   ((2, 2), (2, 0))]

lemma ob_eq : ObR 3 ((3 - 1) ^ 2) = obl.toFinset := by
  decide +kernel

lemma obl_nodup : obl.Nodup := by
  decide +kernel

lemma obl_w : obl.map (fun o => ((line4 3 o.1.1 o.2.1 (o.1.1 - o.2.1)).card, o.1.2.toNat)) =
    [(2, 1), (1, 2)] := by
  decide +kernel

lemma evp_k : (EvP 3).card = 1 := by
  decide +kernel

/-- a(n) from the rhombuses with a vertical diagonal and the others. -/
theorem a_expand (n : ℕ) : a n = 1 * hs (n + 1) + (2 * (n + 1 - 1) + (1 * (n + 1 - 2) + 0)) := by
  unfold a
  rw [card_rhombi, evp_k, ob_eq, List.sum_toFinset _ obl_nodup]
  have e : obl.map (fun o => (line4 3 o.1.1 o.2.1 (o.1.1 - o.2.1)).card * (n + 1 - o.1.2.toNat)) =
      (obl.map (fun o => ((line4 3 o.1.1 o.2.1 (o.1.1 - o.2.1)).card, o.1.2.toNat))).map
        (fun p : ℕ × ℕ => p.1 * (n + 1 - p.2)) := by
    rw [List.map_map]
    rfl
  rw [e, obl_w]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

/-- Barker's closed form for even n > 0. -/
theorem even_form : (∀ n : ℕ, 0 < n → Even n → (a n : ℚ) = ((n : ℚ) ^ 2 + 12 * (n : ℚ) - 4) / 4) := by
  intro n hn he
  obtain ⟨j, rfl⟩ := he
  rw [← two_mul,a_expand,hs_odd]
  simp (disch := omega) only [Nat.cast_sub, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  ring

/-- Barker's closed form for odd n > 0. -/
theorem odd_form : (∀ n : ℕ, 0 < n → Odd n → (a n : ℚ) = ((n : ℚ) ^ 2 + 12 * (n : ℚ) - 5) / 4) := by
  intro n hn he
  obtain ⟨j, rfl⟩ := he
  rw [a_expand, hs_even]
  simp (disch := omega) only [Nat.cast_sub, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  ring

/-- The values a(0..T), from the explicit count. -/
theorem small : a 0 = 0 ∧ a 1 = 2 ∧ a 2 = 6 ∧ a 3 = 10 ∧ a 4 = 15 ∧ a 5 = 20 ∧ a 6 = 26 ∧ a 7 = 32 ∧ a 8 = 39 ∧ a 9 = 46 ∧ a 10 = 54 ∧ a 11 = 62 ∧ a 12 = 71 := by
  simp only [a_expand]
  decide +kernel

/-- a(n) = 2 a(n-1) - 2 a(n-3) + a(n-4) for n ≥ 5. -/
theorem rec4 (n : ℕ) (hn : 5 ≤ n) : (a n : ℤ) = 2 * a (n - 1) - 2 * a (n - 3) + a (n - 4) := by
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 4 := ⟨n - 4, by omega⟩
  change (a (p + 4) : ℤ) = 2 * a (p + 3) - 2 * a (p + 1) + a p
  simp only [a_expand]
  have h1 := hs_succ (p + 1)
  have h2 := hs_succ (p + 2)
  have h3 := hs_succ (p + 3)
  have h4 := hs_succ (p + 4)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h1 h2 h3 h4 ⊢
  omega

end OMA.S_oeis_a190091

open PowerSeries OMA.S_oeis_a190091 in
theorem OMA.solution : type_of% @OMA.S_oeis_a190091.main := by
  refine ⟨?_, even_form, odd_form⟩
  ring_nf
  ext n
  simp only [map_add, map_sub, ← map_ofNat C, coeff_mul_C,
    coeff_mul_X_pow', coeff_X_pow, coeff_X, coeff_mk]
  rcases Nat.lt_or_ge n 13 with h|h
  · interval_cases n <;> simp [small]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    simp (disch := omega) only [coeff_succ_mul_X, coeff_mk, if_neg, if_pos]
    rw [← show m+13-1=m+12 by rfl]
    linear_combination rec4 (m+13) (by omega)
