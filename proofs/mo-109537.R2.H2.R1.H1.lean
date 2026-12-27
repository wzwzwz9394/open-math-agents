import OMAReductions.R_mo_109537_R2_H2_R1

-- Step mo-109537.R2.H2.R1.H1: hypothesis H1 of reduction mo-109537.R2.H2.R1
-- Credit: @benfavre

open OMA.S_mo_109537 Filter Finset
open scoped Classical

namespace OMA.PercolationDuality

/-- Horizontal edge between `(x, y)` and `(x+1, y)` in `grid w h`. -/
def hEdge {w h : ℕ} (x : Fin w) (y : Fin (h + 1)) : Sym2 (Vertex w h) :=
  s((x.castSucc, y), (x.succ, y))

/-- Vertical edge between `(x, y)` and `(x, y+1)` in `grid w h`. -/
def vEdge {w h : ℕ} (x : Fin (w + 1)) (y : Fin h) : Sym2 (Vertex w h) :=
  s((x, y.castSucc), (x, y.succ))

lemma hEdge_mem {w h : ℕ} (x : Fin w) (y : Fin (h + 1)) :
    hEdge x y ∈ (grid w h).edgeFinset := by
  rw [SimpleGraph.mem_edgeFinset]
  change (grid w h).Adj (x.castSucc, y) (x.succ, y)
  simp [grid, Nat.dist]

lemma vEdge_mem {w h : ℕ} (x : Fin (w + 1)) (y : Fin h) :
    vEdge x y ∈ (grid w h).edgeFinset := by
  rw [SimpleGraph.mem_edgeFinset]
  change (grid w h).Adj (x, y.castSucc) (x, y.succ)
  simp [grid, Nat.dist]

lemma grid_adj_cases {w h : ℕ} {u v : Vertex w h} (hadj : (grid w h).Adj u v) :
    (u.2 = v.2 ∧ ((u.1.val + 1 = v.1.val) ∨ (v.1.val + 1 = u.1.val))) ∨
    (u.1 = v.1 ∧ ((u.2.val + 1 = v.2.val) ∨ (v.2.val + 1 = u.2.val))) := by
  change Nat.dist u.1.val v.1.val + Nat.dist u.2.val v.2.val = 1 at hadj
  have hd1 : Nat.dist u.1.val v.1.val = 1 ∧ Nat.dist u.2.val v.2.val = 0 ∨
      Nat.dist u.1.val v.1.val = 0 ∧ Nat.dist u.2.val v.2.val = 1 := by omega
  rcases hd1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    refine ⟨Fin.ext (by unfold Nat.dist at h2; omega), ?_⟩
    unfold Nat.dist at h1
    omega
  · right
    refine ⟨Fin.ext (by unfold Nat.dist at h1; omega), ?_⟩
    unfold Nat.dist at h2
    omega

/-- Dual vertices of `grid w h`: `x' ∈ Fin w` and `y' ∈ Fin (h + 2)` where `y' = 0` is below
row `0` and `y' = h + 1` is above row `h`. -/
abbrev DualVertex (w h : ℕ) := Fin w × Fin (h + 2)

/-- Dual adjacency in configuration `ω`: two dual vertices are adjacent iff they share a
primal edge that is closed (absent from `ω`). -/
def dualAdj {w h : ℕ} (ω : Configuration w h) (a b : DualVertex w h) : Prop :=
  (a.1 = b.1 ∧
    ((∃ hlt : a.2.val < h + 1, a.2.val + 1 = b.2.val ∧ hEdge a.1 ⟨a.2.val, hlt⟩ ∉ ω) ∨
     (∃ hlt : b.2.val < h + 1, b.2.val + 1 = a.2.val ∧ hEdge a.1 ⟨b.2.val, hlt⟩ ∉ ω))) ∨
  (a.2 = b.2 ∧ ∃ (h1 : 1 ≤ a.2.val) (h2 : a.2.val ≤ h),
    ((∃ hlt : b.1.val < w + 1, a.1.val + 1 = b.1.val ∧
        vEdge ⟨b.1.val, hlt⟩ ⟨a.2.val - 1, by omega⟩ ∉ ω) ∨
     (∃ hlt : a.1.val < w + 1, b.1.val + 1 = a.1.val ∧
        vEdge ⟨a.1.val, hlt⟩ ⟨a.2.val - 1, by omega⟩ ∉ ω)))

def dualGraph {w h : ℕ} (ω : Configuration w h) : SimpleGraph (DualVertex w h) where
  Adj := dualAdj ω
  symm := ⟨fun a b hab => by
    rcases hab with ⟨hx, ⟨hlt, heq, hnot⟩ | ⟨hlt, heq, hnot⟩⟩ |
      ⟨hy, h1, h2, ⟨hlt, heq, hnot⟩ | ⟨hlt, heq, hnot⟩⟩
    · left; refine ⟨hx.symm, Or.inr ⟨hlt, heq, ?_⟩⟩; rwa [← hx]
    · left; refine ⟨hx.symm, Or.inl ⟨hlt, heq, ?_⟩⟩; rwa [← hx]
    · right; refine ⟨hy.symm, by rw [← hy]; exact h1, by rw [← hy]; exact h2, Or.inr ⟨hlt, heq, ?_⟩⟩
      simpa [← hy] using hnot
    · right; refine ⟨hy.symm, by rw [← hy]; exact h1, by rw [← hy]; exact h2, Or.inl ⟨hlt, heq, ?_⟩⟩
      simpa [← hy] using hnot⟩
  loopless := ⟨fun a ha => by
    rcases ha with ⟨_, ⟨_, heq, _⟩ | ⟨_, heq, _⟩⟩ | ⟨_, _, _, ⟨_, heq, _⟩ | ⟨_, heq, _⟩⟩ <;> omega⟩

def DualCrosses {w h : ℕ} (ω : Configuration w h) : Prop :=
  ∃ d0 d1 : DualVertex w h, d0.2.val = 0 ∧ d1.2.val = h + 1 ∧ (dualGraph ω).Reachable d0 d1

/-! ### Link 2: Disjointness of Primal LR Crossing and Dual TB Crossing via Bool XOR Telescoping -/

private def stepCrossesHoriz {w h : ℕ} (x y : ℕ) (a b : DualVertex w h) : Bool :=
  decide (a.2 = b.2 ∧ a.2.val ≤ y ∧
    ((a.1.val + 1 = x ∧ b.1.val = x) ∨ (b.1.val + 1 = x ∧ a.1.val = x)))

private def walkCrosses {w h : ℕ} {ω : Configuration w h} (x y : ℕ) :
    ∀ {a b : DualVertex w h}, (dualGraph ω).Walk a b → Bool
  | _, _, .nil => false
  | a, _, .cons (v := c) _ rest => xor (stepCrossesHoriz x y a c) (walkCrosses x y rest)

private def inBox {w h : ℕ} (x y : ℕ) (d : DualVertex w h) : Bool :=
  decide (d.1.val = x ∧ d.2.val ≤ y)

private lemma walkCrosses_zero {w h : ℕ} {ω : Configuration w h} (y : ℕ)
    {a b : DualVertex w h} (W : (dualGraph ω).Walk a b) :
    walkCrosses 0 y W = false := by
  induction W with
  | nil => rfl
  | cons _ rest ih =>
    simp only [walkCrosses, ih, Bool.xor_false, stepCrossesHoriz, decide_eq_false_iff_not]
    intro h
    omega

private lemma walkCrosses_right {w h : ℕ} {ω : Configuration w h} (y : ℕ)
    {a b : DualVertex w h} (W : (dualGraph ω).Walk a b) :
    walkCrosses w y W = false := by
  induction W with
  | nil => rfl
  | cons _ rest ih =>
    rename_i u c _
    simp only [walkCrosses, ih, Bool.xor_false, stepCrossesHoriz, decide_eq_false_iff_not]
    intro h
    have hu : u.1.val < w := u.1.isLt
    have hc : c.1.val < w := c.1.isLt
    omega

private lemma walkCrosses_vert_inv {w h : ℕ} {ω : Configuration w h}
    (x : Fin (w + 1)) (y : Fin h) (hopen : vEdge x y ∈ ω)
    {a b : DualVertex w h} (W : (dualGraph ω).Walk a b) :
    walkCrosses x.val (y.val + 1) W = walkCrosses x.val y.val W := by
  induction W with
  | nil => rfl
  | cons hstep rest ih =>
    rename_i u c _
    simp only [walkCrosses, ih]
    congr 1
    simp only [stepCrossesHoriz, decide_eq_decide]
    constructor
    · rintro ⟨hy, hle, hlr⟩
      refine ⟨hy, ?_, hlr⟩
      by_contra hgt
      have hy_eq : u.2.val = y.val + 1 := by omega
      rcases hstep with ⟨hx, ⟨_, heq, _⟩ | ⟨_, heq, _⟩⟩ |
        ⟨_, _, _, ⟨hlt, heq, hnot⟩ | ⟨hlt, heq, hnot⟩⟩
      · omega
      · omega
      · have hcx : c.1.val = x.val := by omega
        have he_eq : vEdge ⟨c.1.val, hlt⟩ ⟨u.2.val - 1, by omega⟩ = vEdge x y := by
          unfold vEdge
          rw [Sym2.eq_iff]; left
          constructor <;> (ext <;> simp [hcx, hy_eq])
        exact hnot (he_eq ▸ hopen)
      · have hux : u.1.val = x.val := by omega
        have he_eq : vEdge ⟨u.1.val, hlt⟩ ⟨u.2.val - 1, by omega⟩ = vEdge x y := by
          unfold vEdge
          rw [Sym2.eq_iff]; left
          constructor <;> (ext <;> simp [hux, hy_eq])
        exact hnot (he_eq ▸ hopen)
    · rintro ⟨hy, hle, hlr⟩
      exact ⟨hy, by omega, hlr⟩

private lemma step_box_xor {w h : ℕ} {ω : Configuration w h}
    (x : Fin w) (y : Fin (h + 1)) (hopen : hEdge x y ∈ ω)
    {a b : DualVertex w h} (hstep : dualAdj ω a b) :
    xor (inBox x.val y.val a) (inBox x.val y.val b) =
      xor (stepCrossesHoriz x.val y.val a b) (stepCrossesHoriz (x.val + 1) y.val a b) := by
  rcases hstep with ⟨hx, ⟨hlt, heq, hnot⟩ | ⟨hlt, heq, hnot⟩⟩ |
    ⟨hy, _, _, ⟨_, heq, _⟩ | ⟨_, heq, _⟩⟩
  · have hne : a.2 ≠ b.2 := fun h => by have := congrArg Fin.val h; omega
    have hrhs1 : stepCrossesHoriz x.val y.val a b = false := by
      simp [stepCrossesHoriz, hne]
    have hrhs2 : stepCrossesHoriz (x.val + 1) y.val a b = false := by
      simp [stepCrossesHoriz, hne]
    rw [hrhs1, hrhs2, Bool.xor_false]
    by_cases hax : a.1.val = x.val
    · have hbx : b.1.val = x.val := by rw [← hx]; exact hax
      have hne_y : a.2.val ≠ y.val := by
        intro hy_eq
        have he_eq : hEdge a.1 ⟨a.2.val, hlt⟩ = hEdge x y := by
          unfold hEdge
          have ha1 : a.1 = x := Fin.ext hax
          have ha2 : (⟨a.2.val, hlt⟩ : Fin (h + 1)) = y := Fin.ext hy_eq
          rw [ha1, ha2]
        exact hnot (he_eq ▸ hopen)
      by_cases hle : a.2.val ≤ y.val
      · have hle2 : b.2.val ≤ y.val := by omega
        simp [inBox, hax, hbx, hle, hle2]
      · have hle2 : ¬ b.2.val ≤ y.val := by omega
        simp [inBox, hax, hbx, hle, hle2]
    · have hbx : b.1.val ≠ x.val := by rw [← hx]; exact hax
      simp [inBox, hax, hbx]
  · have hne : a.2 ≠ b.2 := fun h => by have := congrArg Fin.val h; omega
    have hrhs1 : stepCrossesHoriz x.val y.val a b = false := by
      simp [stepCrossesHoriz, hne]
    have hrhs2 : stepCrossesHoriz (x.val + 1) y.val a b = false := by
      simp [stepCrossesHoriz, hne]
    rw [hrhs1, hrhs2, Bool.xor_false]
    by_cases hax : a.1.val = x.val
    · have hbx : b.1.val = x.val := by rw [← hx]; exact hax
      have hne_y : b.2.val ≠ y.val := by
        intro hy_eq
        have he_eq : hEdge a.1 ⟨b.2.val, hlt⟩ = hEdge x y := by
          unfold hEdge
          have ha1 : a.1 = x := Fin.ext hax
          have hb2 : (⟨b.2.val, hlt⟩ : Fin (h + 1)) = y := Fin.ext hy_eq
          rw [ha1, hb2]
        exact hnot (he_eq ▸ hopen)
      by_cases hle : b.2.val ≤ y.val
      · have hle1 : a.2.val ≤ y.val := by omega
        simp [inBox, hax, hbx, hle, hle1]
      · have hle1 : ¬ a.2.val ≤ y.val := by omega
        simp [inBox, hax, hbx, hle, hle1]
    · have hbx : b.1.val ≠ x.val := by rw [← hx]; exact hax
      simp [inBox, hax, hbx]
  · cases h1 : inBox x.val y.val a <;> cases h2 : inBox x.val y.val b <;>
      cases h3 : stepCrossesHoriz x.val y.val a b <;>
      cases h4 : stepCrossesHoriz (x.val + 1) y.val a b <;>
      simp only [inBox, stepCrossesHoriz, decide_eq_true_eq, decide_eq_false_iff_not, hy,
        eq_self, true_and] at h1 h2 h3 h4 ⊢ <;>
      try rfl
    all_goals omega
  · cases h1 : inBox x.val y.val a <;> cases h2 : inBox x.val y.val b <;>
      cases h3 : stepCrossesHoriz x.val y.val a b <;>
      cases h4 : stepCrossesHoriz (x.val + 1) y.val a b <;>
      simp only [inBox, stepCrossesHoriz, decide_eq_true_eq, decide_eq_false_iff_not, hy,
        eq_self, true_and] at h1 h2 h3 h4 ⊢ <;>
      try rfl
    all_goals omega

private lemma walk_box_xor {w h : ℕ} {ω : Configuration w h}
    (x : Fin w) (y : Fin (h + 1)) (hopen : hEdge x y ∈ ω)
    {a b : DualVertex w h} (W : (dualGraph ω).Walk a b) :
    xor (inBox x.val y.val a) (inBox x.val y.val b) =
      xor (walkCrosses x.val y.val W) (walkCrosses (x.val + 1) y.val W) := by
  induction W with
  | nil => simp [walkCrosses]
  | cons hstep rest ih =>
    rename_i u c b'
    simp only [walkCrosses]
    have hs := step_box_xor x y hopen hstep
    revert hs ih
    generalize inBox x.val y.val u = b1
    generalize inBox x.val y.val c = b2
    generalize inBox x.val y.val b' = b3
    generalize stepCrossesHoriz x.val y.val u c = b4
    generalize stepCrossesHoriz (x.val + 1) y.val u c = b5
    generalize walkCrosses x.val y.val rest = b6
    generalize walkCrosses (x.val + 1) y.val rest = b7
    cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;> decide

lemma not_crosses_and_dualCrosses {w h : ℕ} {ω : Configuration w h}
    (hω : ω ⊆ (grid w h).edgeFinset) :
    ¬ (Crosses ω ∧ DualCrosses ω) := by
  rintro ⟨⟨u, v, hu, hv, hreach⟩, ⟨d0, d1, hd0, hd1, hdreach⟩⟩
  obtain ⟨D⟩ := hdreach
  let chi : Vertex w h → Bool := fun p =>
    xor (decide (d0.1.val < p.1.val)) (walkCrosses p.1.val p.2.val D)
  have hchi_adj : ∀ p q : Vertex w h, (openGraph ω).Adj p q → chi p = chi q := by
    intro p q hpq
    have hmem : s(p, q) ∈ ω := by
      have := (SimpleGraph.fromEdgeSet_adj (s := (ω : Set (Sym2 (Vertex w h))))).mp hpq
      exact this.1
    have hgrid : (grid w h).Adj p q := by
      have h2 := hω hmem
      rwa [SimpleGraph.mem_edgeFinset] at h2
    rcases grid_adj_cases hgrid with ⟨hy, hx1 | hx2⟩ | ⟨hx, hy1 | hy2⟩
    · have hqlt := q.1.isLt
      let x : Fin w := ⟨p.1.val, by omega⟩
      have he_eq : s(p, q) = hEdge x p.2 := by
        unfold hEdge
        rw [Sym2.eq_iff]; left
        constructor <;> (ext <;> simp [x, hx1, hy])
      have hopen : hEdge x p.2 ∈ ω := he_eq ▸ hmem
      have hbox := walk_box_xor x p.2 hopen D
      have hb0 : inBox x.val p.2.val d0 = decide (d0.1.val = x.val) := by
        simp [inBox, hd0]
      have hb1 : inBox x.val p.2.val d1 = false := by
        have := p.2.isLt
        have : ¬ h + 1 ≤ p.2.val := by omega
        simp [inBox, hd1, this]
      rw [hb0, hb1, Bool.xor_false] at hbox
      have hq1 : q.1.val = x.val + 1 := by dsimp [x]; omega
      have hq2 : q.2 = p.2 := hy.symm
      dsimp only [chi]
      rw [hq1, hq2]
      have hlt_xor : xor (decide (d0.1.val < x.val)) (decide (d0.1.val < x.val + 1)) =
          decide (d0.1.val = x.val) := by
        cases h1 : decide (d0.1.val < x.val) <;>
          cases h2 : decide (d0.1.val < x.val + 1) <;>
          cases h3 : decide (d0.1.val = x.val) <;>
          simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h1 h2 h3 <;>
          try rfl
        all_goals omega
      change xor (decide (d0.1.val < x.val)) (walkCrosses x.val p.2.val D) =
        xor (decide (d0.1.val < x.val + 1)) (walkCrosses (x.val + 1) p.2.val D)
      revert hbox hlt_xor
      generalize decide (d0.1.val < x.val) = b1
      generalize decide (d0.1.val < x.val + 1) = b2
      generalize decide (d0.1.val = x.val) = b3
      generalize walkCrosses x.val p.2.val D = b4
      generalize walkCrosses (x.val + 1) p.2.val D = b5
      cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide
    · have hplt := p.1.isLt
      let x : Fin w := ⟨q.1.val, by omega⟩
      have he_eq : s(p, q) = hEdge x q.2 := by
        unfold hEdge
        rw [Sym2.eq_iff]; right
        constructor <;> (ext <;> simp [x, hx2, hy])
      have hopen : hEdge x q.2 ∈ ω := he_eq ▸ hmem
      have hbox := walk_box_xor x q.2 hopen D
      have hb0 : inBox x.val q.2.val d0 = decide (d0.1.val = x.val) := by
        simp [inBox, hd0]
      have hb1 : inBox x.val q.2.val d1 = false := by
        have := q.2.isLt
        have : ¬ h + 1 ≤ q.2.val := by omega
        simp [inBox, hd1, this]
      rw [hb0, hb1, Bool.xor_false] at hbox
      have hp1 : p.1.val = x.val + 1 := by dsimp [x]; omega
      have hp2 : p.2 = q.2 := hy
      dsimp only [chi]
      rw [hp1, hp2]
      have hlt_xor : xor (decide (d0.1.val < x.val)) (decide (d0.1.val < x.val + 1)) =
          decide (d0.1.val = x.val) := by
        cases h1 : decide (d0.1.val < x.val) <;>
          cases h2 : decide (d0.1.val < x.val + 1) <;>
          cases h3 : decide (d0.1.val = x.val) <;>
          simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h1 h2 h3 <;>
          try rfl
        all_goals omega
      change xor (decide (d0.1.val < x.val + 1)) (walkCrosses (x.val + 1) q.2.val D) =
        xor (decide (d0.1.val < x.val)) (walkCrosses x.val q.2.val D)
      revert hbox hlt_xor
      generalize decide (d0.1.val < x.val) = b1
      generalize decide (d0.1.val < x.val + 1) = b2
      generalize decide (d0.1.val = x.val) = b3
      generalize walkCrosses x.val q.2.val D = b4
      generalize walkCrosses (x.val + 1) q.2.val D = b5
      cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide
    · have hqlt := q.2.isLt
      let y : Fin h := ⟨p.2.val, by omega⟩
      have he_eq : s(p, q) = vEdge p.1 y := by
        unfold vEdge
        rw [Sym2.eq_iff]; left
        constructor <;> (ext <;> simp [y, hy1, hx])
      have hopen : vEdge p.1 y ∈ ω := he_eq ▸ hmem
      have hinv := walkCrosses_vert_inv p.1 y hopen D
      dsimp only [chi]
      rw [← hx, ← hy1]
      exact congrArg (xor (decide (d0.1.val < p.1.val))) hinv.symm
    · have hplt := p.2.isLt
      let y : Fin h := ⟨q.2.val, by omega⟩
      have he_eq : s(p, q) = vEdge q.1 y := by
        unfold vEdge
        rw [Sym2.eq_iff]; right
        constructor <;> (ext <;> simp [y, hy2, hx])
      have hopen : vEdge q.1 y ∈ ω := he_eq ▸ hmem
      have hinv := walkCrosses_vert_inv q.1 y hopen D
      dsimp only [chi]
      dsimp only [y] at hinv
      rw [hx, ← hy2]
      exact congrArg (xor (decide (d0.1.val < q.1.val))) hinv
  have hchi_eq : chi u = chi v := by
    obtain ⟨W⟩ := hreach
    clear hu hv
    induction W with
    | nil => rfl
    | cons hstep _ ih => exact (hchi_adj _ _ hstep).trans ih
  have hchi_u : chi u = false := by
    dsimp only [chi]
    rw [hu, walkCrosses_zero]
    simp
  have hchi_v : chi v = true := by
    dsimp only [chi]
    rw [hv, walkCrosses_right]
    have hlt : d0.1.val < w := d0.1.isLt
    simp [hlt]
  rw [hchi_u, hchi_v] at hchi_eq
  exact Bool.false_ne_true hchi_eq

/-! ### Link 3: Existence of Dual TB Crossing when no Primal LR Crossing (Handshaking Lemma) -/

private def cutAdj {w h : ℕ} (C : Vertex w h → Bool) (a b : DualVertex w h) : Prop :=
  (a.1 = b.1 ∧
    ((∃ hlt : a.2.val < h + 1, a.2.val + 1 = b.2.val ∧
        C (a.1.castSucc, ⟨a.2.val, hlt⟩) ≠ C (a.1.succ, ⟨a.2.val, hlt⟩)) ∨
     (∃ hlt : b.2.val < h + 1, b.2.val + 1 = a.2.val ∧
        C (a.1.castSucc, ⟨b.2.val, hlt⟩) ≠ C (a.1.succ, ⟨b.2.val, hlt⟩)))) ∨
  (a.2 = b.2 ∧ ∃ (h1 : 1 ≤ a.2.val) (h2 : a.2.val ≤ h),
    ((∃ hlt : b.1.val < w + 1, a.1.val + 1 = b.1.val ∧
        C (⟨b.1.val, hlt⟩, ⟨a.2.val - 1, by omega⟩) ≠ C (⟨b.1.val, hlt⟩, ⟨a.2.val, by omega⟩)) ∨
     (∃ hlt : a.1.val < w + 1, b.1.val + 1 = a.1.val ∧
        C (⟨a.1.val, hlt⟩, ⟨a.2.val - 1, by omega⟩) ≠ C (⟨a.1.val, hlt⟩, ⟨a.2.val, by omega⟩))))

private def cutGraph {w h : ℕ} (C : Vertex w h → Bool) : SimpleGraph (DualVertex w h) where
  Adj := cutAdj C
  symm := ⟨fun a b hab => by
    rcases hab with ⟨hx, ⟨hlt, heq, hne⟩ | ⟨hlt, heq, hne⟩⟩ |
      ⟨hy, h1, h2, ⟨hlt, heq, hne⟩ | ⟨hlt, heq, hne⟩⟩
    · left; refine ⟨hx.symm, Or.inr ⟨hlt, heq, ?_⟩⟩; rwa [← hx]
    · left; refine ⟨hx.symm, Or.inl ⟨hlt, heq, ?_⟩⟩; rwa [← hx]
    · right; refine ⟨hy.symm, by rw [← hy]; exact h1, by rw [← hy]; exact h2, Or.inr ⟨hlt, heq, ?_⟩⟩
      simpa [← hy] using hne
    · right; refine ⟨hy.symm, by rw [← hy]; exact h1, by rw [← hy]; exact h2, Or.inl ⟨hlt, heq, ?_⟩⟩
      simpa [← hy] using hne⟩
  loopless := ⟨fun a ha => by
    rcases ha with ⟨_, ⟨_, heq, _⟩ | ⟨_, heq, _⟩⟩ | ⟨_, _, _, ⟨_, heq, _⟩ | ⟨_, heq, _⟩⟩ <;> omega⟩

private lemma bool_line_parity (w : ℕ) (f : Fin (w + 1) → Bool) :
    (∑ x : Fin w, if f x.castSucc ≠ f x.succ then (1 : ℕ) else 0) % 2 =
      if f 0 ≠ f (Fin.last w) then 1 else 0 := by
  induction w with
  | zero =>
    have h0 : (0 : Fin 1) = Fin.last 0 := rfl
    rw [h0]
    simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hih := ih (fun i => f i.castSucc)
    have h0 : (0 : Fin (k + 1)).castSucc = (0 : Fin (k + 2)) := rfl
    rw [h0] at hih
    have hlast : (Fin.last k).succ = Fin.last (k + 1) := rfl
    rw [hlast]
    cases ha : f 0 <;> cases hb : f (Fin.last k).castSucc <;> cases hc : f (Fin.last (k + 1)) <;>
      simp_all <;> omega

private lemma sum_deg_even_of_closed {V : Type*} [Fintype V] (G : SimpleGraph V)
    (R : Finset V) (hclosed : ∀ u ∈ R, ∀ v, G.Adj u v → v ∈ R) :
    Even (∑ u ∈ R, (Finset.univ.filter (fun v => G.Adj u v)).card) := by
  let H := G.induce (R : Set V)
  have hsum_eq : ∑ u ∈ R, (Finset.univ.filter (fun v => G.Adj u v)).card =
      ∑ u : R, H.degree u := by
    rw [← Finset.sum_coe_sort R]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [SimpleGraph.degree]
    apply Finset.card_bij (fun v hv => ⟨v, hclosed u.1 u.2 v (Finset.mem_filter.mp hv).2⟩)
    · intro v hv
      exact (SimpleGraph.mem_neighborFinset H u _).mpr (Finset.mem_filter.mp hv).2
    · intro v1 _ v2 _ h
      exact congrArg Subtype.val h
    · intro v hv
      exact ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (SimpleGraph.mem_neighborFinset H u v).mp hv⟩, by ext; rfl⟩
  have hhand : ∑ u : R, H.degree u = 2 * H.edgeFinset.card := by
    convert H.sum_degrees_eq_twice_card_edges
  rw [hsum_eq, hhand]
  exact ⟨H.edgeFinset.card, by ring⟩

private lemma cutGraph_int_deg_even {w h : ℕ} (C : Vertex w h → Bool)
    (hleft : ∀ y : Fin (h + 1), C (0, y) = true)
    (hright : ∀ y : Fin (h + 1), C (Fin.last w, y) = false)
    (d : DualVertex w h) (h1 : 1 ≤ d.2.val) (h2 : d.2.val ≤ h) :
    Even (Finset.univ.filter (fun b => (cutGraph C).Adj d b)).card := by
  let y0 : Fin (h + 1) := ⟨d.2.val - 1, by omega⟩
  let y1 : Fin (h + 1) := ⟨d.2.val, by omega⟩
  let a := C (d.1.castSucc, y0)
  let b := C (d.1.succ, y0)
  let c := C (d.1.succ, y1)
  let e := C (d.1.castSucc, y1)
  let dDown : DualVertex w h := (d.1, ⟨d.2.val - 1, by omega⟩)
  let dUp : DualVertex w h := (d.1, ⟨d.2.val + 1, by omega⟩)
  let cand : Finset (DualVertex w h) :=
    (if a ≠ b then {dDown} else ∅) ∪
    (if c ≠ e then {dUp} else ∅) ∪
    (if hx : 0 < d.1.val then
      if e ≠ a then {(⟨d.1.val - 1, by omega⟩, d.2)} else ∅ else ∅) ∪
    (if hx : d.1.val + 1 < w then
      if b ≠ c then {(⟨d.1.val + 1, hx⟩, d.2)} else ∅ else ∅)
  have hd1lt := d.1.isLt
  have hd2lt := d.2.isLt
  have hfilt_eq : Finset.univ.filter (fun v => (cutGraph C).Adj d v) = cand := by
    ext v
    have hv1lt := v.1.isLt
    have hv2lt := v.2.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, cand, Finset.mem_union]
    constructor
    · intro hadj
      rcases hadj with ⟨hx, ⟨hlt, heq, hne⟩ | ⟨hlt, heq, hne⟩⟩ |
        ⟨hy, _, _, ⟨hlt, heq, hne⟩ | ⟨hlt, heq, hne⟩⟩
      · left; left; right
        have hce : c ≠ e := by
          intro heq_ce
          apply hne
          have h1' : (⟨d.2.val, hlt⟩ : Fin (h + 1)) = y1 := Fin.ext rfl
          rw [h1']
          exact heq_ce.symm
        rw [if_pos hce, Finset.mem_singleton]
        exact Prod.ext hx.symm (Fin.ext heq.symm)
      · left; left; left
        have hab : a ≠ b := by
          intro heq_ab
          apply hne
          have h0' : (⟨v.2.val, hlt⟩ : Fin (h + 1)) = y0 := Fin.ext (by dsimp [y0]; omega)
          rw [h0']
          exact heq_ab
        rw [if_pos hab, Finset.mem_singleton]
        exact Prod.ext hx.symm (Fin.ext (by dsimp [dDown]; omega))
      · right
        have hwx : d.1.val + 1 < w := by omega
        have hbc : b ≠ c := by
          intro heq_bc
          apply hne
          have hv1 : (⟨v.1.val, hlt⟩ : Fin (w + 1)) = d.1.succ := Fin.ext (by simp; omega)
          rw [hv1]
          exact heq_bc
        rw [dif_pos hwx, if_pos hbc, Finset.mem_singleton]
        exact Prod.ext (Fin.ext heq.symm) hy.symm
      · left; right
        have hx0 : 0 < d.1.val := by omega
        have hea : e ≠ a := by
          intro heq_ea
          apply hne
          have hd1 : (⟨d.1.val, hlt⟩ : Fin (w + 1)) = d.1.castSucc := Fin.ext rfl
          rw [hd1]
          exact heq_ea.symm
        rw [dif_pos hx0, if_pos hea, Finset.mem_singleton]
        exact Prod.ext (Fin.ext (by dsimp; omega)) hy.symm
    · intro hmem
      rcases hmem with ((hmem | hmem) | hmem) | hmem
      · split_ifs at hmem with hab
        · rw [Finset.mem_singleton] at hmem
          subst hmem
          left
          refine ⟨rfl, Or.inr ⟨by dsimp [dDown]; omega, by dsimp [dDown]; omega, ?_⟩⟩
          exact hab
        · simp at hmem
      · split_ifs at hmem with hce
        · rw [Finset.mem_singleton] at hmem
          subst hmem
          left
          refine ⟨rfl, Or.inl ⟨by omega, rfl, ?_⟩⟩
          exact hce.symm
        · simp at hmem
      · split_ifs at hmem with hx0 hea
        · rw [Finset.mem_singleton] at hmem
          subst hmem
          right
          refine ⟨rfl, h1, h2, Or.inr ⟨by omega, by simp; omega, ?_⟩⟩
          exact hea.symm
        · simp at hmem
        · simp at hmem
      · split_ifs at hmem with hwx hbc
        · rw [Finset.mem_singleton] at hmem
          subst hmem
          right
          refine ⟨rfl, h1, h2, Or.inl ⟨by omega, rfl, ?_⟩⟩
          exact hbc
        · simp at hmem
        · simp at hmem
  rw [hfilt_eq]
  have hd12 : Disjoint (if a ≠ b then ({dDown} : Finset (DualVertex w h)) else ∅)
      (if c ≠ e then {dUp} else ∅) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    split_ifs at hv1 <;> split_ifs at hv2
    · rw [Finset.mem_singleton] at hv1 hv2
      have h1' := congrArg (fun p : DualVertex w h => p.2.val) (hv1.symm.trans hv2)
      dsimp [dDown, dUp] at h1'; omega
    all_goals simp at hv1 hv2
  have hd3 : Disjoint ((if a ≠ b then ({dDown} : Finset (DualVertex w h)) else ∅) ∪
      (if c ≠ e then {dUp} else ∅))
      (if hx : 0 < d.1.val then
        if e ≠ a then {(⟨d.1.val - 1, by omega⟩, d.2)} else ∅ else ∅) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    split_ifs at hv2
    · rw [Finset.mem_singleton] at hv2
      rw [Finset.mem_union] at hv1
      rcases hv1 with hv1 | hv1 <;> split_ifs at hv1
      · rw [Finset.mem_singleton] at hv1
        have h1' := congrArg (fun p : DualVertex w h => p.2.val) (hv1.symm.trans hv2)
        dsimp [dDown] at h1'; omega
      · simp at hv1
      · rw [Finset.mem_singleton] at hv1
        have h1' := congrArg (fun p : DualVertex w h => p.2.val) (hv1.symm.trans hv2)
        dsimp [dUp] at h1'; omega
      · simp at hv1
    · simp at hv2
    · simp at hv2
  have hd4 : Disjoint (((if a ≠ b then ({dDown} : Finset (DualVertex w h)) else ∅) ∪
      (if c ≠ e then {dUp} else ∅)) ∪
      (if hx : 0 < d.1.val then
        if e ≠ a then {(⟨d.1.val - 1, by omega⟩, d.2)} else ∅ else ∅))
      (if hx : d.1.val + 1 < w then
        if b ≠ c then {(⟨d.1.val + 1, hx⟩, d.2)} else ∅ else ∅) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    split_ifs at hv2
    · rw [Finset.mem_singleton] at hv2
      rw [Finset.mem_union] at hv1
      rcases hv1 with hv1 | hv1
      · rw [Finset.mem_union] at hv1
        rcases hv1 with hv1 | hv1 <;> split_ifs at hv1
        · rw [Finset.mem_singleton] at hv1
          have h1' := congrArg (fun p : DualVertex w h => p.2.val) (hv1.symm.trans hv2)
          dsimp [dDown] at h1'; omega
        · simp at hv1
        · rw [Finset.mem_singleton] at hv1
          have h1' := congrArg (fun p : DualVertex w h => p.2.val) (hv1.symm.trans hv2)
          dsimp [dUp] at h1'; omega
        · simp at hv1
      · split_ifs at hv1
        · rw [Finset.mem_singleton] at hv1
          have h1' := congrArg (fun p : DualVertex w h => p.1.val) (hv1.symm.trans hv2)
          dsimp at h1'; omega
        · simp at hv1
        · simp at hv1
    · simp at hv2
    · simp at hv2
  dsimp only [cand]
  rw [Finset.card_union_of_disjoint hd4, Finset.card_union_of_disjoint hd3,
    Finset.card_union_of_disjoint hd12]
  have hc1 : (if a ≠ b then ({dDown} : Finset (DualVertex w h)) else ∅).card =
      if a ≠ b then 1 else 0 := by split_ifs <;> simp
  have hc2 : (if c ≠ e then ({dUp} : Finset (DualVertex w h)) else ∅).card =
      if c ≠ e then 1 else 0 := by split_ifs <;> simp
  have hc3 : (if hx : 0 < d.1.val then
      if e ≠ a then ({(⟨d.1.val - 1, by omega⟩, d.2)} : Finset (DualVertex w h)) else ∅ else ∅).card =
      if e ≠ a then 1 else 0 := by
    by_cases hx : 0 < d.1.val
    · simp only [hx, ↓reduceDIte]
      split_ifs <;> simp
    · have hx0 : d.1.castSucc = 0 := Fin.ext (by simp; omega)
      have ha_t : a = true := by dsimp only [a]; rw [hx0]; exact hleft y0
      have he_t : e = true := by dsimp only [e]; rw [hx0]; exact hleft y1
      simp [hx, ha_t, he_t]
  have hc4 : (if hx : d.1.val + 1 < w then
      if b ≠ c then ({(⟨d.1.val + 1, hx⟩, d.2)} : Finset (DualVertex w h)) else ∅ else ∅).card =
      if b ≠ c then 1 else 0 := by
    by_cases hx : d.1.val + 1 < w
    · simp only [hx, ↓reduceDIte]
      split_ifs <;> simp
    · have hxw : d.1.succ = Fin.last w := Fin.ext (by simp [Fin.last]; omega)
      have hb_f : b = false := by dsimp only [b]; rw [hxw]; exact hright y0
      have hc_f : c = false := by dsimp only [c]; rw [hxw]; exact hright y1
      simp [hx, hb_f, hc_f]
  rw [hc1, hc2, hc3, hc4]
  cases a <;> cases b <;> cases c <;> cases e <;> decide

lemma not_crosses_imp_dualCrosses {w h : ℕ} {ω : Configuration w h}
    (_hw : 1 ≤ w) (hnc : ¬ Crosses ω) : DualCrosses ω := by
  let C : Vertex w h → Bool := fun v =>
    decide (∃ u : Vertex w h, u.1.val = 0 ∧ (openGraph ω).Reachable u v)
  have hleft : ∀ y : Fin (h + 1), C (0, y) = true := by
    intro y
    simp only [C, decide_eq_true_eq]
    exact ⟨(0, y), rfl, SimpleGraph.Reachable.refl _⟩
  have hright : ∀ y : Fin (h + 1), C (Fin.last w, y) = false := by
    intro y
    simp only [C, decide_eq_false_iff_not]
    rintro ⟨u, hu, hreach⟩
    exact hnc ⟨u, (Fin.last w, y), hu, rfl, hreach⟩
  have hC_adj : ∀ u v : Vertex w h, s(u, v) ∈ ω → u ≠ v → C u = C v := by
    intro u v hmem hne
    have hadj : (openGraph ω).Adj u v :=
      (SimpleGraph.fromEdgeSet_adj (s := (ω : Set (Sym2 (Vertex w h))))).mpr ⟨hmem, hne⟩
    simp only [C, decide_eq_decide]
    constructor
    · rintro ⟨l, hl, hr⟩
      exact ⟨l, hl, hr.trans hadj.reachable⟩
    · rintro ⟨l, hl, hr⟩
      exact ⟨l, hl, hr.trans hadj.symm.reachable⟩
  have hsub : ∀ a b : DualVertex w h, (cutGraph C).Adj a b → (dualGraph ω).Adj a b := by
    intro a b hab
    rcases hab with ⟨hx, ⟨hlt, heq, hne⟩ | ⟨hlt, heq, hne⟩⟩ |
      ⟨hy, h1, h2, ⟨hlt, heq, hne⟩ | ⟨hlt, heq, hne⟩⟩
    · left
      refine ⟨hx, Or.inl ⟨hlt, heq, fun hmem => hne (hC_adj _ _ hmem ?_)⟩⟩
      intro he; have := congrArg (fun p : Vertex w h => p.1.val) he; simp at this
    · left
      refine ⟨hx, Or.inr ⟨hlt, heq, fun hmem => hne (hC_adj _ _ hmem ?_)⟩⟩
      intro he; have := congrArg (fun p : Vertex w h => p.1.val) he; simp at this
    · right
      refine ⟨hy, h1, h2, Or.inl ⟨hlt, heq, fun hmem => ?_⟩⟩
      have he_eq : vEdge ⟨b.1.val, hlt⟩ ⟨a.2.val - 1, by omega⟩ =
          s(((⟨b.1.val, hlt⟩, ⟨a.2.val - 1, by omega⟩) : Vertex w h),
            ((⟨b.1.val, hlt⟩, ⟨a.2.val, by omega⟩) : Vertex w h)) := by
        unfold vEdge
        exact Sym2.eq_iff.mpr (Or.inl ⟨Prod.ext rfl (Fin.ext (by simp)),
          Prod.ext rfl (Fin.ext (by simp; omega))⟩)
      have hmem' : s(((⟨b.1.val, hlt⟩, ⟨a.2.val - 1, by omega⟩) : Vertex w h),
          ((⟨b.1.val, hlt⟩, ⟨a.2.val, by omega⟩) : Vertex w h)) ∈ ω := he_eq ▸ hmem
      apply hne (hC_adj _ _ hmem' ?_)
      intro he; have := congrArg (fun p : Vertex w h => p.2.val) he; dsimp at this; omega
    · right
      refine ⟨hy, h1, h2, Or.inr ⟨hlt, heq, fun hmem => ?_⟩⟩
      have he_eq : vEdge ⟨a.1.val, hlt⟩ ⟨a.2.val - 1, by omega⟩ =
          s(((⟨a.1.val, hlt⟩, ⟨a.2.val - 1, by omega⟩) : Vertex w h),
            ((⟨a.1.val, hlt⟩, ⟨a.2.val, by omega⟩) : Vertex w h)) := by
        unfold vEdge
        exact Sym2.eq_iff.mpr (Or.inl ⟨Prod.ext rfl (Fin.ext (by simp)),
          Prod.ext rfl (Fin.ext (by simp; omega))⟩)
      have hmem' : s(((⟨a.1.val, hlt⟩, ⟨a.2.val - 1, by omega⟩) : Vertex w h),
          ((⟨a.1.val, hlt⟩, ⟨a.2.val, by omega⟩) : Vertex w h)) ∈ ω := he_eq ▸ hmem
      apply hne (hC_adj _ _ hmem' ?_)
      intro he; have := congrArg (fun p : Vertex w h => p.2.val) he; dsimp at this; omega
  let H := cutGraph C
  let R : Finset (DualVertex w h) :=
    Finset.univ.filter fun d => ∃ d0 : DualVertex w h, d0.2.val = 0 ∧ H.Reachable d0 d
  have hclosed : ∀ u ∈ R, ∀ v, H.Adj u v → v ∈ R := by
    intro u hu v huv
    rcases (Finset.mem_filter.mp hu).2 with ⟨d0, hd0, hr⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨d0, hd0, hr.trans huv.reachable⟩⟩
  have heven_R : Even (∑ u ∈ R, (Finset.univ.filter (fun v => H.Adj u v)).card) :=
    sum_deg_even_of_closed H R hclosed
  by_contra hno
  have hno_top : ∀ d ∈ R, d.2.val ≠ h + 1 := by
    intro d hd htop
    rcases (Finset.mem_filter.mp hd).2 with ⟨d0, hd0, hr⟩
    have hdr : (dualGraph ω).Reachable d0 d := by
      obtain ⟨W⟩ := hr
      exact ⟨W.mapLe hsub⟩
    exact hno ⟨d0, d, hd0, htop, hdr⟩
  let Rbot := R.filter (fun d => d.2.val = 0)
  let Rint := R.filter (fun d => d.2.val ≠ 0)
  have hsplit : ∑ u ∈ R, (Finset.univ.filter (fun v => H.Adj u v)).card =
      (∑ u ∈ Rbot, (Finset.univ.filter (fun v => H.Adj u v)).card) +
      (∑ u ∈ Rint, (Finset.univ.filter (fun v => H.Adj u v)).card) := by
    rw [← Finset.sum_filter_add_sum_filter_not R (fun d => d.2.val = 0)]
  have heven_int : Even (∑ u ∈ Rint, (Finset.univ.filter (fun v => H.Adj u v)).card) := by
    apply Finset.even_sum
    intro d hd
    have hdR : d ∈ R := (Finset.mem_filter.mp hd).1
    have hd0 : d.2.val ≠ 0 := (Finset.mem_filter.mp hd).2
    have hdt : d.2.val ≠ h + 1 := hno_top d hdR
    have hlt : d.2.val < h + 2 := d.2.isLt
    exact cutGraph_int_deg_even C hleft hright d (by omega) (by omega)
  have hbot_eq : Rbot = Finset.univ.image (fun x : Fin w => ((x, (0 : Fin (h + 2))) : DualVertex w h)) := by
    ext d
    simp only [Rbot, R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨_, hd0⟩
      exact ⟨d.1, Prod.ext rfl (Fin.ext hd0.symm)⟩
    · rintro ⟨x, rfl⟩
      exact ⟨⟨(x, 0), rfl, SimpleGraph.Reachable.refl _⟩, rfl⟩
  have hbot_deg : ∀ x : Fin w,
      (Finset.univ.filter (fun v => H.Adj (x, 0) v)).card =
        if C (x.castSucc, 0) ≠ C (x.succ, 0) then 1 else 0 := by
    intro x
    let dUp : DualVertex w h := (x, ⟨1, by omega⟩)
    have hfeq : Finset.univ.filter (fun v => H.Adj (x, 0) v) =
        if C (x.castSucc, 0) ≠ C (x.succ, 0) then {dUp} else ∅ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hadj
        rcases hadj with ⟨hx, ⟨hlt, heq, hne⟩ | ⟨hlt, heq, hne⟩⟩ | ⟨_, h1, _, _⟩
        · have hne' : C (x.castSucc, 0) ≠ C (x.succ, 0) := hne
          rw [if_pos hne', Finset.mem_singleton]
          exact Prod.ext hx.symm (Fin.ext heq.symm)
        · dsimp at heq; omega
        · dsimp at h1; omega
      · intro hmem
        split_ifs at hmem with hne
        · rw [Finset.mem_singleton] at hmem
          subst hmem
          left
          exact ⟨rfl, Or.inl ⟨by simp, rfl, hne⟩⟩
        · simp at hmem
    rw [hfeq]
    split_ifs <;> simp
  have hodd_bot : Odd (∑ u ∈ Rbot, (Finset.univ.filter (fun v => H.Adj u v)).card) := by
    rw [hbot_eq, Finset.sum_image (fun a _ b _ h => congrArg Prod.fst h)]
    have hsum : ∑ x : Fin w, (Finset.univ.filter (fun v => H.Adj (x, 0) v)).card =
        ∑ x : Fin w, if C (x.castSucc, 0) ≠ C (x.succ, 0) then (1 : ℕ) else 0 :=
      Finset.sum_congr rfl fun x _ => hbot_deg x
    rw [hsum, Nat.odd_iff]
    have hp := bool_line_parity w (fun x => C (x, 0))
    rw [hleft 0, hright 0] at hp
    simpa using hp
  rw [hsplit] at heven_R
  rcases heven_R with ⟨k, hk⟩
  rcases heven_int with ⟨j, hj⟩
  rcases hodd_bot with ⟨m, hm⟩
  omega

/-! ### Link 4: 90-degree Self-Duality on `grid (m + 1) m` -/

private noncomputable def flipEdge {m : ℕ} (e : Sym2 (Vertex (m + 1) m)) : Sym2 (Vertex (m + 1) m) :=
  if h : ∃ (x : Fin (m + 1)) (y : Fin (m + 1)), e = hEdge x y then
    hEdge h.choose_spec.choose h.choose
  else if h' : ∃ (x : Fin (m + 2)) (y : Fin m), 1 ≤ x.val ∧ x.val ≤ m ∧ e = vEdge x y then
    vEdge ⟨h'.choose_spec.choose.val + 1, by omega⟩ ⟨h'.choose.val - 1, by omega⟩
  else e

private lemma hEdge_inj {w h : ℕ} {x1 x2 : Fin w} {y1 y2 : Fin (h + 1)}
    (heq : hEdge x1 y1 = hEdge x2 y2) : x1 = x2 ∧ y1 = y2 := by
  unfold hEdge at heq
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨Fin.ext (congrArg (fun p : Vertex w h => p.1.val) h1),
      congrArg Prod.snd h1⟩
  · have := congrArg (fun p : Vertex w h => p.1.val) h1
    have := congrArg (fun p : Vertex w h => p.1.val) h2
    simp at *
    omega

private lemma vEdge_inj {w h : ℕ} {x1 x2 : Fin (w + 1)} {y1 y2 : Fin h}
    (heq : vEdge x1 y1 = vEdge x2 y2) : x1 = x2 ∧ y1 = y2 := by
  unfold vEdge at heq
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨congrArg Prod.fst h1,
      Fin.ext (congrArg (fun p : Vertex w h => p.2.val) h1)⟩
  · have := congrArg (fun p : Vertex w h => p.2.val) h1
    have := congrArg (fun p : Vertex w h => p.2.val) h2
    simp at *
    omega

private lemma hEdge_ne_vEdge {w h : ℕ} (x1 : Fin w) (y1 : Fin (h + 1))
    (x2 : Fin (w + 1)) (y2 : Fin h) : hEdge x1 y1 ≠ vEdge x2 y2 := by
  intro heq
  unfold hEdge vEdge at heq
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := congrArg (fun p : Vertex w h => p.1.val) h1
    have := congrArg (fun p : Vertex w h => p.1.val) h2
    simp at *
    omega
  · have := congrArg (fun p : Vertex w h => p.1.val) h1
    have := congrArg (fun p : Vertex w h => p.1.val) h2
    simp at *
    omega

private lemma flipEdge_hEdge {m : ℕ} (x y : Fin (m + 1)) :
    flipEdge (hEdge x y) = hEdge y x := by
  unfold flipEdge
  have hex : ∃ (x' : Fin (m + 1)) (y' : Fin (m + 1)), hEdge x y = hEdge x' y' := ⟨x, y, rfl⟩
  rw [dif_pos hex]
  have heq := hex.choose_spec.choose_spec
  obtain ⟨hx, hy⟩ := hEdge_inj heq
  have hy' : hex.choose_spec.choose = y := hy.symm
  rw [hy', ← hx]

private lemma flipEdge_vEdge_int {m : ℕ} (x : Fin (m + 2)) (y : Fin m)
    (h1 : 1 ≤ x.val) (h2 : x.val ≤ m) :
    flipEdge (vEdge x y) = vEdge ⟨y.val + 1, by omega⟩ ⟨x.val - 1, by omega⟩ := by
  unfold flipEdge
  have hnot : ¬ ∃ (x' : Fin (m + 1)) (y' : Fin (m + 1)), vEdge x y = hEdge x' y' := by
    rintro ⟨x', y', heq⟩
    exact hEdge_ne_vEdge x' y' x y heq.symm
  rw [dif_neg hnot]
  have hex : ∃ (x' : Fin (m + 2)) (y' : Fin m), 1 ≤ x'.val ∧ x'.val ≤ m ∧ vEdge x y = vEdge x' y' :=
    ⟨x, y, h1, h2, rfl⟩
  rw [dif_pos hex]
  obtain ⟨_, _, heq⟩ := hex.choose_spec.choose_spec
  obtain ⟨hx, hy⟩ := vEdge_inj heq
  have hy' : hex.choose_spec.choose.val = y.val := congrArg Fin.val hy.symm
  have hx' : hex.choose.val = x.val := congrArg Fin.val hx.symm
  apply congrArg₂ vEdge
  · exact Fin.ext (by dsimp; rw [hy'])
  · exact Fin.ext (by dsimp; rw [hx'])

private lemma flipEdge_involutive (m : ℕ) : Function.Involutive (@flipEdge m) := by
  intro e
  by_cases h : ∃ (x : Fin (m + 1)) (y : Fin (m + 1)), e = hEdge x y
  · rcases h with ⟨x, y, rfl⟩
    rw [flipEdge_hEdge, flipEdge_hEdge]
  · by_cases h' : ∃ (x : Fin (m + 2)) (y : Fin m), 1 ≤ x.val ∧ x.val ≤ m ∧ e = vEdge x y
    · rcases h' with ⟨x, y, h1, h2, rfl⟩
      have hylt := y.isLt
      rw [flipEdge_vEdge_int x y h1 h2, flipEdge_vEdge_int _ _ (by dsimp; omega) (by dsimp; omega)]
      apply congrArg₂ vEdge
      · exact Fin.ext (by dsimp; omega)
      · exact Fin.ext rfl
    · have hfe : flipEdge e = e := by
        unfold flipEdge
        rw [dif_neg h, dif_neg h']
      rw [hfe, hfe]

private lemma flipEdge_mem {m : ℕ} {e : Sym2 (Vertex (m + 1) m)}
    (he : e ∈ (grid (m + 1) m).edgeFinset) :
    flipEdge e ∈ (grid (m + 1) m).edgeFinset := by
  by_cases h : ∃ (x : Fin (m + 1)) (y : Fin (m + 1)), e = hEdge x y
  · rcases h with ⟨x, y, rfl⟩
    rw [flipEdge_hEdge]
    exact hEdge_mem y x
  · by_cases h' : ∃ (x : Fin (m + 2)) (y : Fin m), 1 ≤ x.val ∧ x.val ≤ m ∧ e = vEdge x y
    · rcases h' with ⟨x, y, h1, h2, rfl⟩
      rw [flipEdge_vEdge_int x y h1 h2]
      exact vEdge_mem _ _
    · have hfe : flipEdge e = e := by
        unfold flipEdge
        rw [dif_neg h, dif_neg h']
      rwa [hfe]

private noncomputable def dualMap {m : ℕ} (ω : Configuration (m + 1) m) : Configuration (m + 1) m :=
  ((grid (m + 1) m).edgeFinset \ ω).image flipEdge

private lemma dualMap_mem_iff {m : ℕ} {ω : Configuration (m + 1) m}
    {e : Sym2 (Vertex (m + 1) m)}
    (he : e ∈ (grid (m + 1) m).edgeFinset) :
    e ∈ dualMap ω ↔ flipEdge e ∉ ω := by
  simp only [dualMap, Finset.mem_image, Finset.mem_sdiff]
  constructor
  · rintro ⟨e', ⟨_, hnot⟩, rfl⟩
    rwa [flipEdge_involutive m e']
  · intro hnot
    exact ⟨flipEdge e, ⟨flipEdge_mem he, hnot⟩, flipEdge_involutive m e⟩

private lemma dualMap_involutive {m : ℕ} {ω : Configuration (m + 1) m}
    (hω : ω ⊆ (grid (m + 1) m).edgeFinset) : dualMap (dualMap ω) = ω := by
  ext e
  by_cases he : e ∈ (grid (m + 1) m).edgeFinset
  · rw [dualMap_mem_iff he, dualMap_mem_iff (flipEdge_mem he),
      flipEdge_involutive m e, not_not]
  · constructor
    · intro h
      rcases Finset.mem_image.mp h with ⟨e', he', rfl⟩
      exact absurd (flipEdge_mem (Finset.mem_sdiff.mp he').1) he
    · intro h
      exact absurd (hω h) he

private lemma dualCrosses_imp_crosses_dualMap {m : ℕ} {ω : Configuration (m + 1) m}
    (hd : DualCrosses ω) :
    Crosses (dualMap ω) := by
  rcases hd with ⟨d0, d1, hd0, hd1, hreach⟩
  let τ : DualVertex (m + 1) m → Vertex (m + 1) m := fun d => (d.2, d.1)
  have hstep : ∀ a b : DualVertex (m + 1) m, (dualGraph ω).Adj a b →
      (openGraph (dualMap ω)).Adj (τ a) (τ b) := by
    intro a b hab
    change (SimpleGraph.fromEdgeSet (dualMap ω : Set (Sym2 (Vertex (m + 1) m)))).Adj (τ a) (τ b)
    rw [SimpleGraph.fromEdgeSet_adj]
    rcases hab with ⟨hx, ⟨hlt, heq, hnot⟩ | ⟨hlt, heq, hnot⟩⟩ |
      ⟨hy, h1, h2, ⟨hlt, heq, hnot⟩ | ⟨hlt, heq, hnot⟩⟩
    · refine ⟨?_, fun h => by have := congrArg (fun p : Vertex (m + 1) m => p.1.val) h; simp [τ] at this; omega⟩
      have he_eq : s(τ a, τ b) = hEdge ⟨a.2.val, hlt⟩ a.1 := by
        unfold hEdge τ
        rw [Sym2.eq_iff]; left
        constructor <;> (ext <;> simp [heq, hx])
      rw [he_eq]
      exact (dualMap_mem_iff (hEdge_mem _ _)).mpr (by rw [flipEdge_hEdge]; exact hnot)
    · refine ⟨?_, fun h => by have := congrArg (fun p : Vertex (m + 1) m => p.1.val) h; simp [τ] at this; omega⟩
      have he_eq : s(τ a, τ b) = hEdge ⟨b.2.val, hlt⟩ a.1 := by
        unfold hEdge τ
        rw [Sym2.eq_iff]; right
        constructor <;> (ext <;> simp [hx, heq])
      rw [he_eq]
      exact (dualMap_mem_iff (hEdge_mem _ _)).mpr (by rw [flipEdge_hEdge]; exact hnot)
    · have hb1lt := b.1.isLt
      refine ⟨?_, fun h => by have := congrArg (fun p : Vertex (m + 1) m => p.2.val) h; simp [τ] at this; omega⟩
      have he_eq : s(τ a, τ b) = vEdge a.2 ⟨a.1.val, by omega⟩ := by
        unfold vEdge τ
        rw [Sym2.eq_iff]; left
        constructor <;> (ext <;> simp [heq, hy])
      rw [he_eq]
      have hflip : flipEdge (vEdge a.2 ⟨a.1.val, by omega⟩) =
          vEdge ⟨b.1.val, hlt⟩ ⟨a.2.val - 1, by omega⟩ := by
        rw [flipEdge_vEdge_int a.2 ⟨a.1.val, by omega⟩ h1 h2]
        apply congrArg₂ vEdge
        · exact Fin.ext (by simp [heq])
        · exact Fin.ext (by simp)
      exact (dualMap_mem_iff (vEdge_mem _ _)).mpr (by rw [hflip]; exact hnot)
    · have ha1lt := a.1.isLt
      refine ⟨?_, fun h => by have := congrArg (fun p : Vertex (m + 1) m => p.2.val) h; simp [τ] at this; omega⟩
      have he_eq : s(τ a, τ b) = vEdge a.2 ⟨b.1.val, by omega⟩ := by
        unfold vEdge τ
        rw [Sym2.eq_iff]; right
        constructor <;> (ext <;> simp [hy, heq])
      rw [he_eq]
      have hflip : flipEdge (vEdge a.2 ⟨b.1.val, by omega⟩) =
          vEdge ⟨a.1.val, hlt⟩ ⟨a.2.val - 1, by omega⟩ := by
        rw [flipEdge_vEdge_int a.2 ⟨b.1.val, by omega⟩ h1 h2]
        apply congrArg₂ vEdge
        · exact Fin.ext (by simp [heq])
        · exact Fin.ext (by simp)
      exact (dualMap_mem_iff (vEdge_mem _ _)).mpr (by rw [hflip]; exact hnot)
  obtain ⟨W⟩ := hreach
  exact ⟨τ d0, τ d1, hd0, hd1, ⟨W.map { toFun := τ, map_rel' := fun {a b} h => hstep a b h }⟩⟩

private lemma exists_clean_crossing {w h : ℕ} {ω : Configuration w h}
    (hw : 1 ≤ w) (hc : Crosses ω) :
    ∃ (u' v' : Vertex w h) (Q : (openGraph ω).Walk u' v'),
      u'.1.val = 0 ∧ v'.1.val = w ∧
      ∀ e ∈ Q.edges, ¬ (∃ x y, e = vEdge x y ∧ (x.val = 0 ∨ x.val = w)) := by
  rcases hc with ⟨u, v, hu, hv, ⟨W⟩⟩
  have hgen : ∀ {x y : Vertex w h} (P : (openGraph ω).Walk x y),
      y.1.val = w →
      (∃ (u' v' : Vertex w h) (Q : (openGraph ω).Walk u' v'),
        u'.1.val = 0 ∧ v'.1.val = w ∧
        ∀ e ∈ Q.edges, ¬ (∃ z t, e = vEdge z t ∧ (z.val = 0 ∨ z.val = w))) ∨
      (x.1.val ≠ 0 ∧ ∃ (v' : Vertex w h) (Q : (openGraph ω).Walk x v'),
        v'.1.val = w ∧
        ∀ e ∈ Q.edges, ¬ (∃ z t, e = vEdge z t ∧ (z.val = 0 ∨ z.val = w))) := by
    intro x y P
    induction P with
    | nil =>
      rename_i x'
      intro hy
      right
      exact ⟨by omega, x', SimpleGraph.Walk.nil, hy, by simp⟩
    | cons hxz rest ih =>
      rename_i x' z' y'
      intro hy
      by_cases hx0 : x'.1.val = 0
      · rcases ih hy with hleft | ⟨hz0, v', Q, hv', hQ⟩
        · exact Or.inl hleft
        · left
          refine ⟨x', v', SimpleGraph.Walk.cons hxz Q, hx0, hv', ?_⟩
          intro e he
          rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
          rcases he with rfl | he
          · rintro ⟨xx, yy, heq, _⟩
            unfold vEdge at heq
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have h1' : x'.1.val = xx.val := congrArg (fun p : Vertex w h => p.1.val) h1
              have h2' : z'.1.val = xx.val := congrArg (fun p : Vertex w h => p.1.val) h2
              omega
            · have h1' : x'.1.val = xx.val := congrArg (fun p : Vertex w h => p.1.val) h1
              have h2' : z'.1.val = xx.val := congrArg (fun p : Vertex w h => p.1.val) h2
              omega
          · exact hQ e he
      · by_cases hxw : x'.1.val = w
        · right
          exact ⟨hx0, x', SimpleGraph.Walk.nil, hxw, by simp⟩
        · rcases ih hy with hleft | ⟨hz0, v', Q, hv', hQ⟩
          · exact Or.inl hleft
          · right
            refine ⟨hx0, v', SimpleGraph.Walk.cons hxz Q, hv', ?_⟩
            intro e he
            rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
            rcases he with rfl | he
            · rintro ⟨xx, yy, heq, hxx⟩
              unfold vEdge at heq
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
              · have h1' : x'.1.val = xx.val := congrArg (fun p : Vertex w h => p.1.val) h1; omega
              · have h1' : x'.1.val = xx.val := congrArg (fun p : Vertex w h => p.1.val) h1; omega
            · exact hQ e he
  rcases hgen W hv with hfound | ⟨hneq, _⟩
  · exact hfound
  · exact absurd hu hneq

private lemma crosses_imp_dualCrosses_dualMap {m : ℕ} {ω : Configuration (m + 1) m}
    (hω : ω ⊆ (grid (m + 1) m).edgeFinset) (hc : Crosses ω) :
    DualCrosses (dualMap ω) := by
  obtain ⟨u, v, Q, hu, hv, hclean⟩ := exists_clean_crossing (by omega) hc
  let σ : Vertex (m + 1) m → DualVertex (m + 1) m := fun p => (p.2, p.1)
  have hstep : ∀ {a b : Vertex (m + 1) m} (W : (openGraph ω).Walk a b),
      (∀ e ∈ W.edges, ¬ (∃ x y, e = vEdge x y ∧ (x.val = 0 ∨ x.val = m + 1))) →
      (dualGraph (dualMap ω)).Reachable (σ a) (σ b) := by
    intro a b W
    induction W with
    | nil => intro _; exact SimpleGraph.Reachable.refl _
    | cons hadj rest ih =>
      rename_i a' c' b'
      intro hcl
      have hrest : (dualGraph (dualMap ω)).Reachable (σ c') (σ b') :=
        ih fun e he => hcl e (by simp [he])
      have hnot_bnd : ¬ (∃ x y, s(a', c') = vEdge x y ∧ (x.val = 0 ∨ x.val = m + 1)) :=
        hcl s(a', c') (by simp)
      have hmem : s(a', c') ∈ ω :=
        ((SimpleGraph.fromEdgeSet_adj (s := (ω : Set (Sym2 (Vertex (m + 1) m))))).mp hadj).1
      have hgrid : (grid (m + 1) m).Adj a' c' := by
        have := hω hmem
        rwa [SimpleGraph.mem_edgeFinset] at this
      have hd_adj : (dualGraph (dualMap ω)).Adj (σ a') (σ c') := by
        have ha1lt := a'.1.isLt
        have hc1lt := c'.1.isLt
        have ha2lt := a'.2.isLt
        have hc2lt := c'.2.isLt
        rcases grid_adj_cases hgrid with ⟨hy, hx1 | hx2⟩ | ⟨hx, hy1 | hy2⟩
        · left
          refine ⟨hy, Or.inl ⟨by dsimp [σ]; omega, hx1, ?_⟩⟩
          intro hdm
          have hnot := (dualMap_mem_iff (hEdge_mem _ _)).mp hdm
          rw [flipEdge_hEdge] at hnot
          have he_eq : hEdge ⟨a'.1.val, by omega⟩ a'.2 = s(a', c') := by
            unfold hEdge
            rw [Sym2.eq_iff]; left
            constructor <;> (ext <;> simp [hx1, hy])
          exact hnot (he_eq ▸ hmem)
        · left
          refine ⟨hy, Or.inr ⟨by dsimp [σ]; omega, hx2, ?_⟩⟩
          intro hdm
          have hnot := (dualMap_mem_iff (hEdge_mem _ _)).mp hdm
          rw [flipEdge_hEdge] at hnot
          have he_eq : hEdge ⟨c'.1.val, by omega⟩ a'.2 = s(a', c') := by
            unfold hEdge
            rw [Sym2.eq_iff]; right
            constructor <;> (ext <;> simp [hy, hx2])
          exact hnot (he_eq ▸ hmem)
        · have hx1 : 1 ≤ a'.1.val := by
            by_contra h0
            apply hnot_bnd
            refine ⟨a'.1, ⟨a'.2.val, by omega⟩, ?_, Or.inl (by omega)⟩
            unfold vEdge
            rw [Sym2.eq_iff]; left
            constructor <;> (ext <;> simp [hx, hy1])
          have hx2 : a'.1.val ≤ m := by
            by_contra hbig
            apply hnot_bnd
            refine ⟨a'.1, ⟨a'.2.val, by omega⟩, ?_, Or.inr (by omega)⟩
            unfold vEdge
            rw [Sym2.eq_iff]; left
            constructor <;> (ext <;> simp [hx, hy1])
          right
          refine ⟨hx, hx1, hx2, Or.inl ⟨by dsimp [σ]; omega, hy1, ?_⟩⟩
          intro hdm
          have hnot := (dualMap_mem_iff (vEdge_mem _ _)).mp hdm
          rw [flipEdge_vEdge_int _ _ (by dsimp [σ]; omega) (by dsimp [σ]; omega)] at hnot
          have he_eq : vEdge ⟨(a'.1.val - 1) + 1, by omega⟩ ⟨c'.2.val - 1, by omega⟩ = s(a', c') := by
            unfold vEdge
            rw [Sym2.eq_iff]; left
            constructor <;> (ext <;> simp [hx] <;> omega)
          exact hnot (he_eq ▸ hmem)
        · have hx1 : 1 ≤ a'.1.val := by
            by_contra h0
            apply hnot_bnd
            refine ⟨a'.1, ⟨c'.2.val, by omega⟩, ?_, Or.inl (by omega)⟩
            unfold vEdge
            rw [Sym2.eq_iff]; right
            constructor <;> (ext <;> simp [hx, hy2])
          have hx2 : a'.1.val ≤ m := by
            by_contra hbig
            apply hnot_bnd
            refine ⟨a'.1, ⟨c'.2.val, by omega⟩, ?_, Or.inr (by omega)⟩
            unfold vEdge
            rw [Sym2.eq_iff]; right
            constructor <;> (ext <;> simp [hx, hy2])
          right
          refine ⟨hx, hx1, hx2, Or.inr ⟨by dsimp [σ]; omega, hy2, ?_⟩⟩
          intro hdm
          have hnot := (dualMap_mem_iff (vEdge_mem _ _)).mp hdm
          rw [flipEdge_vEdge_int _ _ (by dsimp [σ]; omega) (by dsimp [σ]; omega)] at hnot
          have he_eq : vEdge ⟨(a'.1.val - 1) + 1, by omega⟩ ⟨a'.2.val - 1, by omega⟩ = s(a', c') := by
            unfold vEdge
            rw [Sym2.eq_iff]; right
            constructor <;> (ext <;> simp [hx] <;> omega)
          exact hnot (he_eq ▸ hmem)
      exact hd_adj.reachable.trans hrest
  exact ⟨σ u, σ v, hu, hv, hstep Q hclean⟩

lemma self_dual_half (m : ℕ) :
    let states := (grid (m + 1) m).edgeFinset.powerset
    states.card ≤ 2 * (states.filter DualCrosses).card := by
  intro states
  have hcard_eq : (states.filter Crosses).card = (states.filter DualCrosses).card := by
    apply Finset.card_bij (fun ω _ => dualMap ω)
    · intro ω hω
      rcases Finset.mem_filter.mp hω with ⟨hsub, hc⟩
      have hsub' : ω ⊆ (grid (m + 1) m).edgeFinset := Finset.mem_powerset.mp hsub
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, crosses_imp_dualCrosses_dualMap hsub' hc⟩
      intro e he
      rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
      exact flipEdge_mem (Finset.mem_sdiff.mp he').1
    · intro ω1 h1 ω2 h2 heq
      have hs1 : ω1 ⊆ (grid (m + 1) m).edgeFinset := Finset.mem_powerset.mp (Finset.mem_filter.mp h1).1
      have hs2 : ω2 ⊆ (grid (m + 1) m).edgeFinset := Finset.mem_powerset.mp (Finset.mem_filter.mp h2).1
      have := congrArg dualMap heq
      rwa [dualMap_involutive hs1, dualMap_involutive hs2] at this
    · intro ω hω
      rcases Finset.mem_filter.mp hω with ⟨hsub, hd⟩
      have hsub' : ω ⊆ (grid (m + 1) m).edgeFinset := Finset.mem_powerset.mp hsub
      refine ⟨dualMap ω, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,
        dualCrosses_imp_crosses_dualMap hd⟩, dualMap_involutive hsub'⟩
      intro e he
      rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
      exact flipEdge_mem (Finset.mem_sdiff.mp he').1
  have hpart : (states.filter Crosses).card + (states.filter (fun ω => ¬ Crosses ω)).card =
      states.card := Finset.card_filter_add_card_filter_not Crosses
  have hsub_nc : states.filter (fun ω => ¬ Crosses ω) ⊆ states.filter DualCrosses := by
    intro ω hω
    rcases Finset.mem_filter.mp hω with ⟨hmem, hnc⟩
    exact Finset.mem_filter.mpr ⟨hmem, not_crosses_imp_dualCrosses (by omega) hnc⟩
  have hnc_le : (states.filter (fun ω => ¬ Crosses ω)).card ≤ (states.filter DualCrosses).card :=
    Finset.card_le_card hsub_nc
  omega

/-! ### Link 5: Top-Row Extension to `grid (m + 1) (m + 1)` giving `4 * #Crosses ≤ 3 * #states` -/

private def liftBotVertex {m : ℕ} (v : Vertex (m + 1) m) : Vertex (m + 1) (m + 1) :=
  (v.1, v.2.castSucc)

private def liftBotEdge {m : ℕ} (e : Sym2 (Vertex (m + 1) m)) : Sym2 (Vertex (m + 1) (m + 1)) :=
  e.map liftBotVertex

private lemma liftBotVertex_inj {m : ℕ} : Function.Injective (@liftBotVertex m) := by
  intro a b h
  ext
  · exact congrArg (fun p : Vertex (m + 1) (m + 1) => p.1.val) h
  · exact congrArg (fun p : Vertex (m + 1) (m + 1) => p.2.val) h

private lemma liftBotEdge_inj {m : ℕ} : Function.Injective (@liftBotEdge m) :=
  Sym2.map.injective liftBotVertex_inj

private lemma liftBotEdge_mem {m : ℕ} {e : Sym2 (Vertex (m + 1) m)}
    (he : e ∈ (grid (m + 1) m).edgeFinset) :
    liftBotEdge e ∈ (grid (m + 1) (m + 1)).edgeFinset := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    simpa [liftBotEdge, liftBotVertex, grid] using he

private lemma top_hEdge_notMem_bot {m : ℕ} (x : Fin (m + 1)) :
    hEdge x (Fin.last (m + 1)) ∉ (grid (m + 1) m).edgeFinset.image liftBotEdge := by
  rw [Finset.mem_image]
  rintro ⟨e, _, heq⟩
  induction e using Sym2.ind with
  | _ u v =>
    unfold liftBotEdge liftBotVertex hEdge at heq
    simp only [Sym2.map_mk, Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · have := congrArg (fun p : Vertex (m + 1) (m + 1) => p.2.val) h1
      simp [Fin.last] at this
      have := u.2.isLt
      omega
    · have := congrArg (fun p : Vertex (m + 1) (m + 1) => p.2.val) h1
      simp [Fin.last] at this
      have := u.2.isLt
      omega

private lemma powerset_split_card {α : Type*} [DecidableEq α] {E E1 : Finset α} (hsub : E1 ⊆ E) :
    (E.powerset).card = (E1.powerset).card * ((E \ E1).powerset).card := by
  simp only [Finset.card_powerset, ← pow_add, Finset.card_sdiff_of_subset hsub]
  have := Finset.card_le_card hsub
  congr 1
  omega

private lemma card_powerset_notMem {α : Type*} [DecidableEq α] {S : Finset α} {e : α} (he : e ∈ S) :
    2 * (S.powerset.filter (fun A => e ∉ A)).card = S.powerset.card := by
  have hfeq : S.powerset.filter (fun A => e ∉ A) = (S.erase e).powerset := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_erase]
  rw [hfeq, Finset.card_powerset, Finset.card_powerset, Finset.card_erase_of_mem he]
  have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨e, he⟩
  calc 2 * 2 ^ (S.card - 1) = 2 ^ (S.card - 1 + 1) := by rw [pow_succ, mul_comm]
    _ = 2 ^ S.card := by congr 1; omega

lemma square_three_fourths (m : ℕ) :
    let states := (grid (m + 1) (m + 1)).edgeFinset.powerset
    4 * (states.filter Crosses).card ≤ 3 * states.card := by
  intro states
  let E := (grid (m + 1) (m + 1)).edgeFinset
  let Ebot := (grid (m + 1) m).edgeFinset.image liftBotEdge
  have hsub_bot : Ebot ⊆ E := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
    exact liftBotEdge_mem he'
  let Etop := E \ Ebot
  let Sbot := (grid (m + 1) m).edgeFinset.powerset
  let GoodBot := Sbot.filter DualCrosses
  -- For each ωb ∈ GoodBot, pick an exit column x_top and pair with any ωt ⊆ Etop avoiding hEdge x_top last
  let pickTop : Configuration (m + 1) m → Fin (m + 1) := fun ωb =>
    if h : DualCrosses ωb then h.choose_spec.choose.1 else 0
  let badPairs : Finset (Configuration (m + 1) m × Configuration (m + 1) (m + 1)) :=
    GoodBot.sigma (fun ωb => Etop.powerset.filter (fun ωt => hEdge (pickTop ωb) (Fin.last (m + 1)) ∉ ωt))
      |>.map ⟨fun p => (p.1, p.2), fun _ _ h => Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h))⟩
  have hbad_card : 2 * badPairs.card = GoodBot.card * Etop.powerset.card := by
    rw [Finset.card_map, Finset.card_sigma, Finset.mul_sum]
    have hterm : ∀ ωb ∈ GoodBot,
        2 * (Etop.powerset.filter (fun ωt => hEdge (pickTop ωb) (Fin.last (m + 1)) ∉ ωt)).card =
        Etop.powerset.card := by
      intro ωb _
      apply card_powerset_notMem
      exact Finset.mem_sdiff.mpr ⟨hEdge_mem _ _, top_hEdge_notMem_bot _⟩
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hmap_into : badPairs.card ≤ (states.filter (fun ω => ¬ Crosses ω)).card := by
    apply Finset.card_le_card_of_injOn (fun p => p.1.image liftBotEdge ∪ p.2)
    · intro p hp
      rcases Finset.mem_map.mp hp with ⟨⟨ωb, ωt⟩, hsig, rfl⟩
      rcases Finset.mem_sigma.mp hsig with ⟨hωb, hωt⟩
      rcases Finset.mem_filter.mp hωb with ⟨hωb_sub, hdual⟩
      rcases Finset.mem_filter.mp hωt with ⟨hωt_sub, hnot_top⟩
      have hω_sub : ωb.image liftBotEdge ∪ ωt ⊆ E := by
        apply Finset.union_subset
        · intro e he
          rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
          exact liftBotEdge_mem (Finset.mem_powerset.mp hωb_sub he')
        · exact (Finset.mem_powerset.mp hωt_sub).trans Finset.sdiff_subset
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hω_sub, ?_⟩
      intro hcross
      apply not_crosses_and_dualCrosses hω_sub
      refine ⟨hcross, ?_⟩
      -- Lift the dual crossing of ωb to grid (m+1) (m+1) and extend by one vertical step at pickTop ωb
      let d0 := hdual.choose
      let d1 := hdual.choose_spec.choose
      have hd0 : d0.2.val = 0 := hdual.choose_spec.choose_spec.1
      have hd1 : d1.2.val = m + 1 := hdual.choose_spec.choose_spec.2.1
      have hreach := hdual.choose_spec.choose_spec.2.2
      let liftD : DualVertex (m + 1) m → DualVertex (m + 1) (m + 1) := fun d => (d.1, d.2.castSucc)
      have hstep : ∀ a b : DualVertex (m + 1) m, (dualGraph ωb).Adj a b →
          (dualGraph (ωb.image liftBotEdge ∪ ωt)).Adj (liftD a) (liftD b) := by
        intro a b hab
        have hnot_mem : ∀ e : Sym2 (Vertex (m + 1) m), e ∈ (grid (m + 1) m).edgeFinset →
            e ∉ ωb → liftBotEdge e ∉ ωb.image liftBotEdge ∪ ωt := by
          intro e he hnot hmem
          rw [Finset.mem_union] at hmem
          rcases hmem with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨e', he', heq⟩
            exact hnot (liftBotEdge_inj heq ▸ he')
          · have h2' : liftBotEdge e ∈ Etop := Finset.mem_powerset.mp hωt_sub h2
            exact (Finset.mem_sdiff.mp h2').2 (Finset.mem_image.mpr ⟨e, he, rfl⟩)
        rcases hab with ⟨hx, ⟨hlt, heq, hnot⟩ | ⟨hlt, heq, hnot⟩⟩ |
          ⟨hy, h1, h2, ⟨hlt, heq, hnot⟩ | ⟨hlt, heq, hnot⟩⟩
        · left
          refine ⟨hx, Or.inl ⟨by dsimp [liftD]; omega, heq, ?_⟩⟩
          have hle : hEdge (liftD a).1 ⟨(liftD a).2.val, by dsimp [liftD]; omega⟩ =
              liftBotEdge (hEdge a.1 ⟨a.2.val, hlt⟩) := rfl
          rw [hle]
          exact hnot_mem _ (hEdge_mem _ _) hnot
        · left
          refine ⟨hx, Or.inr ⟨by dsimp [liftD]; omega, heq, ?_⟩⟩
          have hle : hEdge (liftD a).1 ⟨(liftD b).2.val, by dsimp [liftD]; omega⟩ =
              liftBotEdge (hEdge a.1 ⟨b.2.val, hlt⟩) := rfl
          rw [hle]
          exact hnot_mem _ (hEdge_mem _ _) hnot
        · right
          refine ⟨congrArg Fin.castSucc hy, h1, by dsimp [liftD]; omega, Or.inl ⟨hlt, heq, ?_⟩⟩
          have hle : vEdge ⟨(liftD b).1.val, hlt⟩ ⟨(liftD a).2.val - 1, by dsimp [liftD]; omega⟩ =
              liftBotEdge (vEdge ⟨b.1.val, hlt⟩ ⟨a.2.val - 1, by omega⟩) := rfl
          rw [hle]
          exact hnot_mem _ (vEdge_mem _ _) hnot
        · right
          refine ⟨congrArg Fin.castSucc hy, h1, by dsimp [liftD]; omega, Or.inr ⟨hlt, heq, ?_⟩⟩
          have hle : vEdge ⟨(liftD a).1.val, hlt⟩ ⟨(liftD a).2.val - 1, by dsimp [liftD]; omega⟩ =
              liftBotEdge (vEdge ⟨a.1.val, hlt⟩ ⟨a.2.val - 1, by omega⟩) := rfl
          rw [hle]
          exact hnot_mem _ (vEdge_mem _ _) hnot
      obtain ⟨W⟩ := hreach
      have hreach_lift : (dualGraph (ωb.image liftBotEdge ∪ ωt)).Reachable (liftD d0) (liftD d1) :=
        ⟨W.map { toFun := liftD, map_rel' := fun {a b} h => hstep a b h }⟩
      let dTop : DualVertex (m + 1) (m + 1) := (d1.1, Fin.last (m + 2))
      have hlast_step : (dualGraph (ωb.image liftBotEdge ∪ ωt)).Adj (liftD d1) dTop := by
        left
        refine ⟨rfl, Or.inl ⟨by simp [liftD, hd1], by simp [liftD, dTop, Fin.last, hd1], ?_⟩⟩
        intro hmem
        have hpick : pickTop ωb = d1.1 := dif_pos hdual
        have he_eq : hEdge (liftD d1).1 ⟨(liftD d1).2.val, by simp [liftD, hd1]⟩ =
            hEdge (pickTop ωb) (Fin.last (m + 1)) := by
          rw [hpick]
          congr 1
          ext
          simp [liftD, hd1, Fin.last]
        rw [he_eq, Finset.mem_union] at hmem
        rcases hmem with h1 | h2
        · exact top_hEdge_notMem_bot (pickTop ωb) (Finset.image_subset_image (Finset.mem_powerset.mp hωb_sub) h1)
        · exact hnot_top h2
      exact ⟨liftD d0, dTop, hd0, by simp [dTop, Fin.last], hreach_lift.trans hlast_step.reachable⟩
    · intro p1 hp1 p2 hp2 heq
      rcases Finset.mem_map.mp hp1 with ⟨⟨ωb1, ωt1⟩, hsig1, rfl⟩
      rcases Finset.mem_map.mp hp2 with ⟨⟨ωb2, ωt2⟩, hsig2, rfl⟩
      rcases Finset.mem_sigma.mp hsig1 with ⟨hωb1, hωt1⟩
      rcases Finset.mem_sigma.mp hsig2 with ⟨hωb2, hωt2⟩
      change ωb1.image liftBotEdge ∪ ωt1 = ωb2.image liftBotEdge ∪ ωt2 at heq
      have hs1 : ωb1.image liftBotEdge ⊆ Ebot :=
        Finset.image_subset_image (Finset.mem_powerset.mp (Finset.mem_filter.mp hωb1).1)
      have hs2 : ωb2.image liftBotEdge ⊆ Ebot :=
        Finset.image_subset_image (Finset.mem_powerset.mp (Finset.mem_filter.mp hωb2).1)
      have ht1 : ωt1 ⊆ Etop := Finset.mem_powerset.mp (Finset.mem_filter.mp hωt1).1
      have ht2 : ωt2 ⊆ Etop := Finset.mem_powerset.mp (Finset.mem_filter.mp hωt2).1
      have hdisj_bt : Disjoint Ebot Etop := disjoint_sdiff_self_right
      have himg_eq : ωb1.image liftBotEdge = ωb2.image liftBotEdge := by
        ext e
        constructor
        · intro he
          have hmem : e ∈ ωb2.image liftBotEdge ∪ ωt2 := by
            rw [← heq]; exact Finset.mem_union_left _ he
          rcases Finset.mem_union.mp hmem with h | h
          · exact h
          · exact absurd (ht2 h) (Finset.disjoint_left.mp hdisj_bt (hs1 he))
        · intro he
          have hmem : e ∈ ωb1.image liftBotEdge ∪ ωt1 := by
            rw [heq]; exact Finset.mem_union_left _ he
          rcases Finset.mem_union.mp hmem with h | h
          · exact h
          · exact absurd (ht1 h) (Finset.disjoint_left.mp hdisj_bt (hs2 he))
      have hωb_eq : ωb1 = ωb2 := by
        ext e
        constructor
        · intro he
          have hmem : liftBotEdge e ∈ ωb2.image liftBotEdge := by
            rw [← himg_eq]; exact Finset.mem_image_of_mem _ he
          rcases Finset.mem_image.mp hmem with ⟨e', he', heq'⟩
          exact liftBotEdge_inj heq' ▸ he'
        · intro he
          have hmem : liftBotEdge e ∈ ωb1.image liftBotEdge := by
            rw [himg_eq]; exact Finset.mem_image_of_mem _ he
          rcases Finset.mem_image.mp hmem with ⟨e', he', heq'⟩
          exact liftBotEdge_inj heq' ▸ he'
      have hωt_eq : ωt1 = ωt2 := by
        ext e
        constructor
        · intro he
          have hmem : e ∈ ωb2.image liftBotEdge ∪ ωt2 := by
            rw [← heq]; exact Finset.mem_union_right _ he
          rcases Finset.mem_union.mp hmem with h | h
          · exact absurd (ht1 he) (Finset.disjoint_left.mp hdisj_bt (hs2 h))
          · exact h
        · intro he
          have hmem : e ∈ ωb1.image liftBotEdge ∪ ωt1 := by
            rw [heq]; exact Finset.mem_union_right _ he
          rcases Finset.mem_union.mp hmem with h | h
          · exact absurd (ht2 he) (Finset.disjoint_left.mp hdisj_bt (hs1 h))
          · exact h
      exact Prod.ext hωb_eq hωt_eq
  have hhalf := self_dual_half m
  have hSbot_card : Ebot.powerset.card = Sbot.card := by
    simp only [Ebot, Sbot, Finset.card_powerset, Finset.card_image_of_injective _ liftBotEdge_inj]
  have hsplit := powerset_split_card hsub_bot
  have h4 : states.card ≤ 4 * (states.filter (fun ω => ¬ Crosses ω)).card := by
    calc states.card = Ebot.powerset.card * Etop.powerset.card := hsplit
      _ = Sbot.card * Etop.powerset.card := by rw [hSbot_card]
      _ ≤ (2 * GoodBot.card) * Etop.powerset.card := Nat.mul_le_mul_right _ hhalf
      _ = 2 * (GoodBot.card * Etop.powerset.card) := by ring
      _ = 2 * (2 * badPairs.card) := by rw [hbad_card]
      _ = 4 * badPairs.card := by ring
      _ ≤ 4 * (states.filter (fun ω => ¬ Crosses ω)).card := Nat.mul_le_mul_left 4 hmap_into
  have hpart : (states.filter Crosses).card + (states.filter (fun ω => ¬ Crosses ω)).card =
      states.card := Finset.card_filter_add_card_filter_not Crosses
  omega

/-! ### Link 1: Restrict `grid w n` (`w ≥ n`) to `grid n n` -/

private def liftSqVertex {w n : ℕ} (hle : n ≤ w) (v : Vertex n n) : Vertex w n :=
  (⟨v.1.val, by omega⟩, v.2)

private def liftSqEdge {w n : ℕ} (hle : n ≤ w) (e : Sym2 (Vertex n n)) : Sym2 (Vertex w n) :=
  e.map (liftSqVertex hle)

private lemma liftSqVertex_inj {w n : ℕ} (hle : n ≤ w) : Function.Injective (liftSqVertex hle) := by
  intro a b h
  ext
  · exact congrArg (fun p : Vertex w n => p.1.val) h
  · exact congrArg (fun p : Vertex w n => p.2.val) h

private lemma liftSqEdge_inj {w n : ℕ} (hle : n ≤ w) : Function.Injective (liftSqEdge hle) :=
  Sym2.map.injective (liftSqVertex_inj hle)

private lemma liftSqEdge_mem {w n : ℕ} (hle : n ≤ w) {e : Sym2 (Vertex n n)}
    (he : e ∈ (grid n n).edgeFinset) :
    liftSqEdge hle e ∈ (grid w n).edgeFinset := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    simpa [liftSqEdge, liftSqVertex, grid] using he

private lemma crosses_restrict_sq {w n : ℕ} (hle : n ≤ w) {ω : Configuration w n}
    (hω : ω ⊆ (grid w n).edgeFinset) (hc : Crosses ω) :
    Crosses (((grid n n).edgeFinset).filter (fun e => liftSqEdge hle e ∈ ω)) := by
  rcases hc with ⟨u, v, hu, hv, ⟨W⟩⟩
  let ωsq := ((grid n n).edgeFinset).filter (fun e => liftSqEdge hle e ∈ ω)
  -- Walk induction: from any vertex with x ≤ n to v with v.1 = w ≥ n, find a vertex with x = n
  -- reachable in openGraph ωsq from the starting vertex!
  have hprefix : ∀ {a b : Vertex w n} (P : (openGraph ω).Walk a b)
      (ha : a.1.val ≤ n) (_hb : n ≤ b.1.val),
      ∃ c : Vertex n n, c.1.val = n ∧
        (openGraph ωsq).Reachable (⟨a.1.val, by omega⟩, a.2) c := by
    intro a b P
    induction P with
    | nil =>
      rename_i a'
      intro ha hb
      exact ⟨(⟨a'.1.val, by omega⟩, a'.2), by dsimp; omega, SimpleGraph.Reachable.refl _⟩
    | cons hadj rest ih =>
      rename_i a' c' b'
      intro ha hb
      by_cases han : a'.1.val = n
      · exact ⟨(⟨a'.1.val, by omega⟩, a'.2), han, SimpleGraph.Reachable.refl _⟩
      · have hmem : s(a', c') ∈ ω :=
          ((SimpleGraph.fromEdgeSet_adj (s := (ω : Set (Sym2 (Vertex w n))))).mp hadj).1
        have hgrid : (grid w n).Adj a' c' := by
          have := hω hmem
          rwa [SimpleGraph.mem_edgeFinset] at this
        have hcn : c'.1.val ≤ n := by
          rcases grid_adj_cases hgrid with ⟨_, h1 | h2⟩ | ⟨h1, _⟩
          · omega
          · omega
          · have := congrArg Fin.val h1; omega
        rcases ih hcn hb with ⟨d, hd, hreach⟩
        let a'' : Vertex n n := (⟨a'.1.val, by omega⟩, a'.2)
        let c'' : Vertex n n := (⟨c'.1.val, by omega⟩, c'.2)
        have hadj' : (openGraph ωsq).Adj a'' c'' := by
          change (SimpleGraph.fromEdgeSet (ωsq : Set (Sym2 (Vertex n n)))).Adj a'' c''
          rw [SimpleGraph.fromEdgeSet_adj]
          refine ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
          · rw [SimpleGraph.mem_edgeFinset]
            simpa [grid, a'', c''] using hgrid
          · have heq : liftSqEdge hle s(a'', c'') = s(a', c') := by
              unfold liftSqEdge liftSqVertex a'' c''
              simp
            rwa [heq]
          · intro heq
            exact hadj.ne (by ext; exact congrArg (fun p : Vertex n n => p.1.val) heq; exact congrArg (fun p : Vertex n n => p.2.val) heq)
        exact ⟨d, hd, hadj'.reachable.trans hreach⟩
  rcases hprefix W (by omega) (by omega) with ⟨c, hc_eq, hreach⟩
  exact ⟨(⟨u.1.val, by omega⟩, u.2), c, hu, hc_eq, hreach⟩

lemma rect_three_fourths {w n : ℕ} (hn : 1 ≤ n) (hle : n ≤ w) :
    let states := (grid w n).edgeFinset.powerset
    4 * (states.filter Crosses).card ≤ 3 * states.card := by
  intro states
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let E := (grid w (m + 1)).edgeFinset
  let Esq := (grid (m + 1) (m + 1)).edgeFinset.image (liftSqEdge hle)
  have hsub_sq : Esq ⊆ E := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
    exact liftSqEdge_mem hle he'
  let Erest := E \ Esq
  let Ssq := (grid (m + 1) (m + 1)).edgeFinset.powerset
  let proj : Configuration w (m + 1) →
      Configuration (m + 1) (m + 1) × Configuration w (m + 1) :=
    fun ω => ((grid (m + 1) (m + 1)).edgeFinset.filter (fun e => liftSqEdge hle e ∈ ω), ω ∩ Erest)
  have hcard_le : (states.filter Crosses).card ≤
      (Ssq.filter Crosses).card * Erest.powerset.card := by
    rw [← Finset.card_product]
    apply Finset.card_le_card_of_injOn proj
    · intro ω hω
      rcases Finset.mem_filter.mp hω with ⟨hsub, hc⟩
      have hsub' : ω ⊆ E := Finset.mem_powerset.mp hsub
      refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,
        crosses_restrict_sq hle hsub' hc⟩, Finset.mem_powerset.mpr Finset.inter_subset_right⟩
      exact Finset.filter_subset _ _
    · intro ω1 h1 ω2 h2 heq
      have hs1 : ω1 ⊆ E := Finset.mem_powerset.mp (Finset.mem_filter.mp h1).1
      have hs2 : ω2 ⊆ E := Finset.mem_powerset.mp (Finset.mem_filter.mp h2).1
      have hfst := congrArg Prod.fst heq
      have hsnd := congrArg Prod.snd heq
      ext e
      by_cases he : e ∈ Esq
      · rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
        have h1' : e' ∈ (proj ω1).1 ↔ liftSqEdge hle e' ∈ ω1 := by
          simp [proj, he']
        have h2' : e' ∈ (proj ω2).1 ↔ liftSqEdge hle e' ∈ ω2 := by
          simp [proj, he']
        rw [← h1', ← h2', hfst]
      · by_cases heE : e ∈ E
        · have heR : e ∈ Erest := Finset.mem_sdiff.mpr ⟨heE, he⟩
          have h1' : e ∈ (proj ω1).2 ↔ e ∈ ω1 := by simp [proj, heR]
          have h2' : e ∈ (proj ω2).2 ↔ e ∈ ω2 := by simp [proj, heR]
          rw [← h1', ← h2', hsnd]
        · constructor
          · intro h; exact absurd (hs1 h) heE
          · intro h; exact absurd (hs2 h) heE
  have hsq := square_three_fourths m
  have hEsq_card : Esq.powerset.card = Ssq.card := by
    simp only [Esq, Ssq, Finset.card_powerset, Finset.card_image_of_injective _ (liftSqEdge_inj hle)]
  have hsplit := powerset_split_card hsub_sq
  calc 4 * (states.filter Crosses).card
      ≤ 4 * ((Ssq.filter Crosses).card * Erest.powerset.card) := Nat.mul_le_mul_left 4 hcard_le
    _ = (4 * (Ssq.filter Crosses).card) * Erest.powerset.card := by ring
    _ ≤ (3 * Ssq.card) * Erest.powerset.card := Nat.mul_le_mul_right _ hsq
    _ = 3 * (Esq.powerset.card * Erest.powerset.card) := by rw [hEsq_card]; ring
    _ = 3 * states.card := by rw [← hsplit]

end OMA.PercolationDuality

theorem OMA.solution : OMA.R_mo_109537_R2_H2_R1.H1 := by
  intro a ha
  refine Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩
  have hle : n ≤ ⌊a * (n : ℝ)⌋₊ := by
    rw [Nat.le_floor_iff (by positivity)]
    have hn' : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hnat := OMA.PercolationDuality.rect_three_fourths hn hle
  have hreal : (4 : ℝ) * (((grid ⌊a * (n : ℝ)⌋₊ n).edgeFinset.powerset.filter Crosses).card : ℝ) ≤
      (3 : ℝ) * (((grid ⌊a * (n : ℝ)⌋₊ n).edgeFinset.powerset).card : ℝ) := by
    exact_mod_cast hnat
  linarith
