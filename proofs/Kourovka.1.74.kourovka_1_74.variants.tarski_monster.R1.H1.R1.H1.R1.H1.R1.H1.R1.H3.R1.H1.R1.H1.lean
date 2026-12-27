import OMAReductions.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
First letter lemma for products of conjugates of relators, without planar geometry.
Credit: @bigdegenenergy

`D P w k` is an inductive form of a van Kampen diagram with boundary word `w` and `k` cells: the first
letter is a bridge (`br`) or it is on a cell (`ce`). The derived words are closed under insertion
(`D.ins`), replacement of an arc by the other part of its relator (`rep`), rotation (`rot_all`), and
free deletion (`del`). So each word with area `k` is derived, and the last rule gives the lemma.
-/

namespace OMA.P_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1

abbrev X := Fin 2 × Bool
abbrev F := FreeGroup (Fin 2)
abbrev Pw := (ℤ → X) × ℕ
def iv (z : X) : X := (z.1, !z.2)
lemma iviv (z : X) : iv (iv z) = z := by simp [iv]
/-- The formal inverse of a word. -/
def ir (w : List X) : List X := (w.map iv).reverse
lemma ir_ir (w : List X) : ir (ir w) = w := by
  simp only [ir, List.map_reverse, List.reverse_reverse, List.map_map]
  conv_rhs => rw [← List.map_id w]
  exact List.map_congr_left fun z _ => iviv z
lemma ir_app (v w : List X) : ir (v ++ w) = ir w ++ ir v := by simp [ir]
lemma ir_cons (s : X) (w : List X) : ir (s :: w) = ir w ++ [iv s] := by simp [ir]
lemma ir_nil : ir [] = [] := rfl

/-- Derivations: van Kampen diagrams that are read from the first letter of the boundary. -/
inductive D (P : List X → Prop) : List X → ℕ → Prop
  | nil (k : ℕ) : D P [] k
  | br (s : X) (a b : List X) (k m : ℕ) : D P a k → D P b m → D P (s :: (a ++ iv s :: b)) (k + m)
  | ce (s : X) (v w : List X) (k : ℕ) : P (s :: v) → D P (ir v ++ w) k → D P (s :: w) (k + 1)

section
variable {P : List X → Prop}

lemma D.add {w : List X} {k : ℕ} (h : D P w k) (m : ℕ) : D P w (k + m) := by
  induction h with
  | nil k => exact D.nil _
  | br s a b k1 k2 _ h2 _ ih2 => rw [add_assoc]; exact D.br s a b _ _ (by assumption) ih2
  | ce s v w k hv _ ih => rw [add_right_comm]; exact D.ce s v w _ hv ih

lemma D.conc {z w : List X} {k m : ℕ} (h : D P z k) (hw : D P w m) : D P (z ++ w) (k + m) := by
  induction h with
  | nil k => rw [add_comm]; exact hw.add k
  | br s a b k1 k2 h1 _ _ ih2 =>
    rw [add_assoc, List.cons_append, List.append_assoc, List.cons_append]
    exact D.br s a _ _ _ h1 ih2
  | ce s v w' k hv _ ih =>
    rw [add_right_comm]
    exact D.ce s v _ _ hv (by change D P (ir v ++ (w' ++ w)) (k + m); rw [← List.append_assoc]; exact ih)

/-- Insert a derived word at any place. -/
lemma D.ins {w : List X} {k : ℕ} (h : D P w k) : ∀ (x y z : List X) (m : ℕ), w = x ++ y → D P z m →
    D P (x ++ (z ++ y)) (k + m) := by
  induction h with
  | nil k =>
    intro x y z m h hz
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp h.symm
    rw [add_comm]; simpa using hz.add k
  | br s a b k1 k2 h1 h2 ih1 ih2 =>
    intro x y z m h hz
    cases x with
    | nil => rw [← (show _ = y from h), add_comm]; exact hz.conc (D.br s a b _ _ h1 h2)
    | cons s' x =>
      obtain ⟨rfl, h'⟩ := List.cons.inj h
      replace h : a ++ iv s :: b = x ++ y := h'
      rcases List.append_eq_append_iff.mp h with ⟨c, rfl, hc⟩ | ⟨c, rfl, rfl⟩
      · cases c with
        | nil =>
          simp only [List.nil_append] at hc
          subst hc
          have := D.br s _ b _ _ (ih1 a [] z m (by simp) hz) h2
          rw [add_right_comm]; simpa using this
        | cons c0 c =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj hc
          have := D.br s a _ _ _ h1 (ih2 c y z m rfl hz)
          rw [add_assoc]; simpa using this
      · have := D.br s _ b _ _ (ih1 x c z m rfl hz) h2
        rw [add_right_comm]; simpa using this
  | ce s v w' k hv h1 ih =>
    intro x y z m h hz
    cases x with
    | nil => rw [← (show _ = y from h), add_comm]; exact hz.conc (D.ce s v _ _ hv h1)
    | cons s' x =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj h
      rw [add_right_comm]
      refine D.ce s v _ _ hv ?_
      have := ih (ir v ++ x) y z m (by simp) hz
      simpa using this

lemma D.cj {z : List X} {k : ℕ} (h : D P z k) (σ : List X) : D P (ir σ ++ (z ++ σ)) k := by
  induction σ generalizing z with
  | nil => simpa [ir] using h
  | cons s σ ih =>
    have h1 := D.br (iv s) z [] k 0 h (D.nil 0)
    rw [iviv, add_zero] at h1
    have h2 := ih h1
    rw [ir_cons]
    simpa using h2

variable (hr : ∀ a b, P (a ++ b) → P (b ++ a)) (hi : ∀ a, P a → P (ir a))
include hr hi

def Rot (P : List X → Prop) (k : ℕ) : Prop := ∀ a b, D P (a ++ b) k → D P (b ++ a) k

/-- Replace a subword by the other part of a relator. -/
lemma rep {w : List X} {k : ℕ} (h : D P w k) : (∀ j ≤ k, Rot P j) → ∀ (p τ q σ : List X), w = p ++ (τ ++ q) →
    σ ≠ [] → P (τ ++ ir σ) → D P (p ++ (σ ++ q)) (k + 1) := by
  have first : ∀ (k : ℕ) (τ q σ : List X), D P (τ ++ q) k → σ ≠ [] → P (τ ++ ir σ) →
      D P (σ ++ q) (k + 1) := by
    intro k τ q σ h hσ hP
    obtain ⟨s, σ, rfl⟩ := List.exists_cons_of_ne_nil hσ
    refine D.ce s (σ ++ ir τ) _ _ ?_ ?_
    · have := hi _ hP
      rw [ir_app, ir_ir] at this
      exact this
    · rw [ir_app, ir_ir]
      have := h.ins τ q (ir σ ++ ([] ++ σ)) 0 rfl ((D.nil 0).cj σ)
      simpa using this
  induction h with
  | nil k =>
    intro _ p τ q σ h hσ hP
    obtain ⟨rfl, h⟩ := List.append_eq_nil_iff.mp h.symm
    exact first _ τ q σ (by
      have h' : τ ++ q = [] := by first | exact h | exact h.symm
      rw [h']; exact D.nil k) hσ hP
  | br s a b k1 k2 h1 h2 ih1 ih2 =>
    intro hR p τ q σ h hσ hP
    cases p with
    | nil => exact first _ τ q σ (by rw [← (show _ = τ ++ q from h)]; exact D.br s a b _ _ h1 h2) hσ hP
    | cons s' p =>
      obtain ⟨rfl, h'⟩ := List.cons.inj h
      have inside : ∀ τ1 τ2, a = p ++ τ1 → τ = τ1 ++ iv s :: τ2 → b = τ2 ++ q →
          D P (s :: (p ++ (σ ++ q))) (k1 + k2 + 1) := by
        rintro τ1 τ2 rfl rfl rfl
        refine D.ce s (ir τ1 ++ (σ ++ ir τ2)) _ _ ?_ ?_
        · have h3 := hi _ hP
          rw [ir_app, ir_app, ir_cons, ir_ir, iviv] at h3
          have h4 := hr (σ ++ ir τ2) (s :: ir τ1) (by simpa using h3)
          simpa using h4
        · rw [ir_app, ir_app, ir_ir, ir_ir]
          have h3 := (hR k1 (by omega) _ _ h1).cj σ
          have h4 := h2.ins τ2 q _ _ rfl h3
          rw [add_comm]
          simpa using h4
      have inA : ∀ c, a = p ++ (τ ++ c) → q = c ++ iv s :: b →
          D P (s :: (p ++ (σ ++ q))) (k1 + k2 + 1) := by
        rintro c ha rfl
        have := D.br s _ b _ _ (ih1 (fun j hj => hR j (by omega)) p τ c σ ha hσ hP) h2
        rw [add_right_comm]; simpa using this
      replace h : a ++ iv s :: b = p ++ (τ ++ q) := h'
      rcases List.append_eq_append_iff.mp h with ⟨c, hp, hc⟩ | ⟨c, ha, hc⟩
      · cases c with
        | nil =>
          simp only [List.append_nil, List.nil_append] at hp hc
          cases τ with
          | nil => exact inA [] (by simp [hp]) (by simpa using hc.symm)
          | cons t τ =>
            obtain ⟨rfl, rfl⟩ := List.cons.inj hc
            exact inside [] τ (by simp [hp]) rfl rfl
        | cons c0 c =>
          obtain ⟨rfl, hb⟩ := List.cons.inj hc
          have := D.br s a _ _ _ h1 (ih2 (fun j hj => hR j (by omega)) c τ q σ hb hσ hP)
          rw [hp, add_assoc]; simpa using this
      · rcases List.append_eq_append_iff.mp hc with ⟨d, rfl, hq⟩ | ⟨d, rfl, hq⟩
        · exact inA d ha hq
        · cases d with
          | nil => exact inA [] (by simpa using ha) (by simpa using hq.symm)
          | cons d0 d =>
            obtain ⟨rfl, hb⟩ := List.cons.inj hq
            exact inside c d ha rfl hb
  | ce s v w' k hv h1 ih =>
    intro hR p τ q σ h hσ hP
    cases p with
    | nil => exact first _ τ q σ (by rw [← (show _ = τ ++ q from h)]; exact D.ce s v _ _ hv h1) hσ hP
    | cons s' p =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj h
      refine D.ce s v _ _ hv ?_
      have := ih (fun j hj => hR j (by omega)) (ir v ++ p) τ q σ (by simp) hσ hP
      simpa using this

lemma rot_all (k : ℕ) : Rot P k := by
  induction k using Nat.strong_induction_on with
  | _ k IH =>
  have one : ∀ s a, D P (s :: a) k → D P (a ++ [s]) k := by
    intro s a h
    generalize hw : s :: a = w at h
    cases h with
    | nil => simp at hw
    | br s' a' b k1 k2 h1 h2 =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj hw
      have h3 := D.br (iv s) b [] _ 0 h2 (D.nil 0)
      rw [iviv, add_zero] at h3
      have := h1.conc h3
      simpa using this
    | ce s' v w' j hv h1 =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj hw
      have h2 := IH j (by omega) _ _ h1
      have h3 := rep hr hi h2 (fun i hi => IH i (by omega)) a (ir v) [] [s] (by simp) (by simp) (by
        have := hi _ hv
        rw [ir_cons] at this
        exact this)
      simpa using h3
  intro a
  induction a with
  | nil => intro b h; simpa using h
  | cons s a ih =>
    intro b h
    have h1 := one s (a ++ b) h
    rw [List.append_assoc] at h1
    have := ih _ h1
    simpa using this

/-- Remove a relator at the end of a word. -/
lemma remEnd {w : List X} {k : ℕ} (h : D P w k) : ∀ p τ, w = p ++ τ → p ≠ [] → P τ → D P p (k + 1) := by
  induction h with
  | nil k => intro p τ h hp _; exact absurd (List.append_eq_nil_iff.mp h.symm).1 hp
  | br s a b k1 k2 h1 h2 ih1 ih2 =>
    intro p τ h hp hP
    obtain ⟨s', p, rfl⟩ := List.exists_cons_of_ne_nil hp
    obtain ⟨rfl, h'⟩ := List.cons.inj h
    have inside : ∀ τ1 τ2, a = p ++ τ1 → τ = τ1 ++ iv s :: τ2 → b = τ2 → D P (s :: p) (k1 + k2 + 1) := by
      rintro τ1 τ2 rfl rfl rfl
      refine D.ce s (ir τ1 ++ ir b) _ _ ?_ ?_
      · have h3 := hi _ hP
        rw [ir_app, ir_cons, iviv] at h3
        have h4 := hr (ir b) (s :: ir τ1) (by simpa using h3)
        simpa using h4
      · rw [ir_app, ir_ir, ir_ir, add_comm]
        have := h2.conc (rot_all hr hi k1 _ _ h1)
        simpa using this
    replace h : a ++ iv s :: b = p ++ τ := h'
    rcases List.append_eq_append_iff.mp h with ⟨c, rfl, hc⟩ | ⟨c, ha, hc⟩
    · cases c with
      | nil => exact inside [] b (by simp) (by simpa using hc.symm) rfl
      | cons c0 c =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj hc
        rw [add_assoc]
        by_cases hc0 : c = []
        · subst hc0; exact D.br s a [] _ _ h1 (D.nil _)
        · exact D.br s a c _ _ h1 (ih2 c τ rfl hc0 hP)
    · exact inside c b ha hc rfl
  | ce s v w' k hv h1 ih =>
    intro p τ h hp hP
    obtain ⟨s', p, rfl⟩ := List.exists_cons_of_ne_nil hp
    obtain ⟨rfl, rfl⟩ := List.cons.inj h
    refine D.ce s v _ _ hv ?_
    by_cases h0 : ir v ++ p = []
    · rw [h0]; exact D.nil _
    · exact ih _ τ (by simp) h0 hP

/-- Free deletion. -/
lemma del {w : List X} {k : ℕ} (h : D P w k) : ∀ p t q, w = p ++ t :: iv t :: q → D P (p ++ q) k := by
  induction h with
  | nil k => intro p t q h; simp at h
  | br s a b k1 k2 h1 h2 ih1 ih2 =>
    intro p t q h
    cases p with
    | nil =>
      obtain ⟨rfl, h⟩ := List.cons.inj h
      cases a with
      | nil =>
        obtain ⟨-, rfl⟩ := List.cons.inj h
        rw [add_comm]; exact h2.add k1
      | cons a0 a =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj h
        have := (rot_all hr hi k1 [iv s] a h1).conc h2
        simpa using this
    | cons s' p =>
      obtain ⟨rfl, h'⟩ := List.cons.inj h
      replace h : a ++ iv s :: b = p ++ (t :: iv t :: q) := h'
      rcases List.append_eq_append_iff.mp h with ⟨c, rfl, hc⟩ | ⟨c, rfl, hc⟩
      · cases c with
        | nil =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj hc
          rw [iviv] at h2
          have := h2.ins [s] q a k1 rfl h1
          rw [add_comm]; simpa using this
        | cons c0 c =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj hc
          have := D.br s a _ _ _ h1 (ih2 c t q rfl)
          simpa using this
      · cases c with
        | nil =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj hc
          rw [iviv] at h2
          have := h2.ins [s] q p k1 rfl (by simpa using h1)
          rw [add_comm]; simpa using this
        | cons c0 c =>
          obtain ⟨rfl, hc'⟩ := List.cons.inj hc
          cases c with
          | nil =>
            obtain ⟨h3, rfl⟩ := List.cons.inj hc'
            have h4 : t = s := by rw [← iviv t, h3, iviv]
            subst h4
            have := (rot_all hr hi k1 p [t] h1).conc h2
            simpa using this
          | cons c1 c =>
            obtain ⟨rfl, rfl⟩ := List.cons.inj hc'
            have := D.br s _ b _ _ (ih1 p t c rfl) h2
            simpa using this
  | ce s v w' k hv h1 ih =>
    intro p t q h
    cases p with
    | nil =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj h
      have h2 := hi _ hv
      rw [ir_cons] at h2
      by_cases hq : q = []
      · subst hq; exact D.nil _
      · have h3 := rot_all hr hi k (ir v ++ [iv s]) q (by simpa using h1)
        exact remEnd hr hi h3 q _ rfl hq h2
    | cons s' p =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj h
      refine D.ce s v _ _ hv ?_
      have := ih (ir v ++ p) t q (by simp)
      simpa using this
end

lemma mk_iv (z : X) : FreeGroup.mk [iv z] = (FreeGroup.mk [z])⁻¹ := by rw [FreeGroup.inv_mk]; rfl
lemma mk_cons (z : X) (w : List X) : FreeGroup.mk (z :: w) = FreeGroup.mk [z] * FreeGroup.mk w := by
  rw [FreeGroup.mul_mk]; rfl
lemma mk_app (v w : List X) : FreeGroup.mk (v ++ w) = FreeGroup.mk v * FreeGroup.mk w :=
  FreeGroup.mul_mk.symm

/-- The subword of `g` that starts at `a` and has length `m`. -/
def wl (g : ℤ → X) (a : ℤ) (m : ℕ) : List X := (List.range m).map fun i : ℕ => g (a + i)
def wd (g : ℤ → X) (a : ℤ) (m : ℕ) : F := FreeGroup.mk (wl g a m)
def loop (g : Pw) : F := FreeGroup.mk ((List.range g.2).map fun i : ℕ => g.1 i)

lemma wl_len (g : ℤ → X) (a : ℤ) (m : ℕ) : (wl g a m).length = m := by simp [wl]

lemma wl_add (g : ℤ → X) (a : ℤ) (m n : ℕ) : wl g a (m + n) = wl g a m ++ wl g (a + m) n := by
  unfold wl
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp]
  congr 1; push_cast; ring

lemma wl_shift (g : ℤ → X) (a b : ℤ) (m : ℕ) : wl (fun i => g (i + b)) a m = wl g (a + b) m := by
  unfold wl
  apply List.map_congr_left
  intro i _
  simp only
  congr 1; ring

lemma wl_succ (g : ℤ → X) (a : ℤ) (m : ℕ) : wl g a (m + 1) = g a :: wl g (a + 1) m := by
  rw [add_comm, wl_add]
  simp [wl]

lemma loop_eq (g : Pw) : loop g = wd g.1 0 g.2 := by simp [loop, wd, wl]

lemma wd_per {g : Pw} (h : ∀ i, g.1 (i + g.2) = g.1 i) (a : ℤ) (m : ℕ) :
    wl g.1 (a + g.2) m = wl g.1 a m := by
  unfold wl
  apply List.map_congr_left
  intro i _
  rw [← h (a + i)]
  congr 1; ring

def ArS (G : Set Pw) (Ar : ℕ → F → Prop) : Prop :=
  ∀ k x, Ar k x ↔ ∃ l : List F, l.length = k ∧ l.prod = x ∧
      ∀ y ∈ l, ∃ g ∈ G, ∃ u, y = u * FreeGroup.mk ((List.range g.2).map fun i : ℕ => g.1 i) * u⁻¹

section
variable {G : Set Pw} {Ar : ℕ → F → Prop} (hA : ArS G Ar)
include hA

lemma ar_mul {k m : ℕ} {x y : F} (h1 : Ar k x) (h2 : Ar m y) : Ar (k + m) (x * y) := by
  obtain ⟨l, a1, a2, a3⟩ := (hA _ _).mp h1
  obtain ⟨l', b1, b2, b3⟩ := (hA _ _).mp h2
  exact (hA _ _).mpr ⟨l ++ l', by simp [a1, b1], by simp [a2, b2], fun y hy => by
    rcases List.mem_append.mp hy with h | h
    · exact a3 y h
    · exact b3 y h⟩

lemma ar_conj {k : ℕ} {x : F} (h1 : Ar k x) (v : F) : Ar k (v * x * v⁻¹) := by
  obtain ⟨l, a1, a2, a3⟩ := (hA _ _).mp h1
  refine (hA _ _).mpr ⟨l.map (MulAut.conj v), by simp [a1], ?_, fun y hy => ?_⟩
  · rw [← map_list_prod, a2]; rfl
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    obtain ⟨g, hg, u, rfl⟩ := a3 z hz
    exact ⟨g, hg, v * u, by simp only [MulAut.conj_apply]; group⟩

lemma ar_loop {g : Pw} (hg : g ∈ G) : Ar 1 (loop g) :=
  (hA _ _).mpr ⟨[loop g], rfl, by simp, fun y hy => ⟨g, hg, 1, by
    rw [List.mem_singleton.mp hy]; simp [loop]⟩⟩

lemma ar_zero (x : F) : Ar 0 x ↔ x = 1 := by
  rw [hA]
  constructor
  · rintro ⟨l, h1, h2, -⟩
    rw [List.length_eq_zero_iff.mp h1] at h2
    simpa using h2.symm
  · rintro rfl
    exact ⟨[], rfl, rfl, by simp⟩
end

lemma mk_ir (w : List X) : FreeGroup.mk (ir w) = (FreeGroup.mk w)⁻¹ := by
  rw [FreeGroup.inv_mk]; rfl

def Rl (G : Set Pw) (τ : List X) : Prop := ∃ g ∈ G, τ = wl g.1 0 g.2

section
variable {G : Set Pw} (hG : ∀ g ∈ G, 0 < g.2 ∧ (∀ i, g.1 (i + g.2) = g.1 i) ∧
      (∀ i, g.1 (i + 1) ≠ ((g.1 i).1, !(g.1 i).2)) ∧
      ∀ j : ℤ, ((fun i => g.1 (i + j)), g.2) ∈ G ∧
        ((fun i => ((g.1 (j - i)).1, !(g.1 (j - i)).2)), g.2) ∈ G)
include hG

lemma rl_rot (a b : List X) (h : Rl G (a ++ b)) : Rl G (b ++ a) := by
  obtain ⟨g, hg, h⟩ := h
  have hl := congrArg List.length h
  rw [wl_len, List.length_append] at hl
  refine ⟨_, ((hG g hg).2.2.2 a.length).1, ?_⟩
  simp only
  rw [wl_shift, zero_add, ← hl, add_comm, wl_add]
  rw [← hl, wl_add, zero_add] at h
  obtain ⟨h1, h2⟩ := List.append_inj h (by rw [wl_len])
  rw [← h2]
  congr 1
  have h3 := wd_per (hG g hg).2.1 0 a.length
  rw [zero_add, ← hl] at h3
  rw [← Nat.cast_add, h3]
  exact h1

lemma rl_inv (a : List X) (h : Rl G a) : Rl G (ir a) := by
  obtain ⟨g, hg, rfl⟩ := h
  refine ⟨_, ((hG g hg).2.2.2 ((g.2 : ℤ) - 1)).2, ?_⟩
  apply List.ext_getElem
  · simp [wl, ir]
  · intro i h1 h2
    rw [wl_len] at h2
    simp only [wl, ir, List.getElem_reverse, List.getElem_map, List.getElem_range,
      List.length_map, List.length_range, iv]
    rw [show (0 : ℤ) + ((g.2 - 1 - i : ℕ) : ℤ) = (g.2 : ℤ) - 1 - (0 + i) by omega]

variable {Ar : ℕ → F → Prop} (hA : ArS G Ar)
include hA

omit hG in
lemma sound {w : List X} {k : ℕ} (h : D (Rl G) w k) : ∃ k' ≤ k, Ar k' (FreeGroup.mk w) := by
  induction h with
  | nil k => exact ⟨0, by omega, (ar_zero hA _).mpr rfl⟩
  | br s a b k1 k2 _ _ ih1 ih2 =>
    obtain ⟨m1, e1, h1⟩ := ih1
    obtain ⟨m2, e2, h2⟩ := ih2
    refine ⟨m1 + m2, by omega, ?_⟩
    have h3 := ar_mul hA (ar_conj hA h1 (FreeGroup.mk [s])) h2
    rw [mk_cons, mk_app, mk_cons (iv s), mk_iv]
    have h4 : FreeGroup.mk [s] * (FreeGroup.mk a * ((FreeGroup.mk [s])⁻¹ * FreeGroup.mk b)) =
      FreeGroup.mk [s] * FreeGroup.mk a * (FreeGroup.mk [s])⁻¹ * FreeGroup.mk b := by group
    rw [h4]; exact h3
  | ce s v w k hv _ ih =>
    obtain ⟨m, e, h1⟩ := ih
    obtain ⟨g, hg, hv⟩ := hv
    refine ⟨1 + m, by omega, ?_⟩
    have h3 := ar_mul hA (ar_loop hA hg) h1
    rw [loop_eq, wd, ← hv, mk_app, mk_ir, mk_cons s v] at h3
    rw [mk_cons]
    have h4 : FreeGroup.mk [s] * FreeGroup.mk v * ((FreeGroup.mk v)⁻¹ * FreeGroup.mk w) =
      FreeGroup.mk [s] * FreeGroup.mk w := by group
    rw [← h4]; exact h3

omit hA in
lemma one_cell {τ : List X} (h : Rl G τ) : D (Rl G) τ 1 := by
  obtain ⟨g, hg, h1⟩ := h
  have h0 := (hG g hg).1
  cases τ with
  | nil =>
    have := congrArg List.length h1
    rw [wl_len] at this
    simp only [List.length_nil] at this
    omega
  | cons s v =>
    refine D.ce s v v 0 ⟨g, hg, h1⟩ ?_
    have := (D.nil (P := Rl G) 0).cj v
    simpa using this

lemma complete {w : List X} {k : ℕ} (h : Ar k (FreeGroup.mk w)) : D (Rl G) w k := by
  have hU : ∃ U, FreeGroup.mk U = FreeGroup.mk w ∧ D (Rl G) U k := by
    obtain ⟨l, h1, h2, h3⟩ := (hA _ _).mp h
    clear h
    rw [← h2]
    clear h2
    induction l generalizing k with
    | nil => exact ⟨[], rfl, D.nil _⟩
    | cons y l ih =>
      obtain ⟨U, e1, e2⟩ := ih rfl (fun z hz => h3 z (by simp [hz]))
      obtain ⟨g, hg, u, rfl⟩ := h3 y (by simp)
      have h4 := (one_cell hG ⟨g, hg, rfl⟩).cj (ir u.toWord)
      rw [ir_ir] at h4
      refine ⟨_, ?_, by
        have h5 := h4.conc e2
        rw [← h1, List.length_cons, add_comm]
        exact h5⟩
      rw [mk_app, mk_app, mk_app, mk_ir, FreeGroup.mk_toWord, e1, List.prod_cons]
      have h6 : FreeGroup.mk (wl g.1 0 g.2) =
          FreeGroup.mk ((List.range g.2).map fun i : ℕ => g.1 i) := (loop_eq g).symm
      rw [h6]; simp only [mul_assoc]
  obtain ⟨U, h1, h2⟩ := hU
  have h3 : D (Rl G) (w ++ (ir w ++ U)) k := by
    have h4 := ((D.nil (P := Rl G) 0).cj (ir w)).conc h2
    rw [ir_ir, zero_add] at h4
    simpa using h4
  have h5 : FreeGroup.Red (ir w ++ U) [] := by
    have h6 : FreeGroup.mk (ir w ++ U) = FreeGroup.mk [] := by
      rw [mk_app, mk_ir, h1, inv_mul_cancel]; rfl
    obtain ⟨c, a1, a2⟩ := FreeGroup.Red.exact.mp h6
    rwa [FreeGroup.Red.nil_iff.mp a2] at a1
  have h7 : ∀ V V', FreeGroup.Red V V' → D (Rl G) (w ++ V) k → D (Rl G) (w ++ V') k := by
    intro V V' hV
    induction hV with
    | refl => exact id
    | tail _ hs ih =>
      intro h8
      have h9 := ih h8
      cases hs with
      | @not L1 L2 x b =>
        have := del (rl_rot hG) (rl_inv hG) h9 (w ++ L1) (x, b) L2 (by simp [iv])
        simpa using this
  simpa using h7 _ _ h5 h3
end

end OMA.P_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1

open OMA.P_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro G hG Ar hA k s w h
  have h1 := complete hG hA h
  generalize hw : s :: w = u at h1
  cases h1 with
  | nil => simp at hw
  | br s' a b k1 k2 a1 a2 =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hw
    obtain ⟨m1, e1, b1⟩ := sound hA a1
    obtain ⟨m2, e2, b2⟩ := sound hA a2
    exact Or.inl ⟨a, b, m1, m2, rfl, by omega, b1, b2⟩
  | ce s' v w' j hv a1 =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj hw
    obtain ⟨m, e, b⟩ := sound hA a1
    obtain ⟨g, hg, hv⟩ := hv
    have h0 := (hG g hg).1
    refine Or.inr ⟨g, hg, m, by omega, ?_, ?_⟩
    · obtain ⟨N, hN⟩ := Nat.exists_eq_add_of_lt h0
      rw [hN, zero_add, wl_succ] at hv
      exact (List.cons.inj hv).1.symm
    · have h2 : FreeGroup.mk ((List.range g.2).map fun i : ℕ => g.1 i) = FreeGroup.mk (s :: v) := by
        rw [hv]; exact loop_eq g
      rw [h2, mk_cons s v, mk_cons s w]
      rw [mk_app, mk_ir] at b
      have h3 : (FreeGroup.mk [s] * FreeGroup.mk v)⁻¹ * (FreeGroup.mk [s] * FreeGroup.mk w) =
        (FreeGroup.mk v)⁻¹ * FreeGroup.mk w := by group
      rw [h3]; exact b
