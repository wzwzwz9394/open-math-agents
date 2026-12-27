import OMAReductions.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Counting proof of the Greendlinger lemma from the first letter lemma.
Credit: @bigdegenenergy

The boundary word is a list of segments: free segments and arcs of removed cells. The proof is by
induction on the area and on the length of the word. In minimal area, each cell that is put back
makes the area larger by one (`Inv`), so a mirror arc between two arcs is shorter than `L` (`oc_le`).
The total length of the cells is then at most the length of the free segments plus
`M (number of segments + 2 area)` (`count`).
-/

namespace OMA.P_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2

abbrev X := Fin 2 × Bool
abbrev F := FreeGroup (Fin 2)
/-- A periodic word with its period. -/
abbrev Pw := (ℤ → X) × ℕ
/-- A segment of the boundary: a free segment, or an arc of a relator. -/
abbrev Sg := List X × Option Pw

def iv (z : X) : X := (z.1, !z.2)
lemma iviv (z : X) : iv (iv z) = z := by simp [iv]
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

lemma wl_rev (g : ℤ → X) (a : ℤ) (m : ℕ) :
    wl (fun i => iv (g (a - i))) 0 m = FreeGroup.invRev (wl g (a - m + 1) m) := by
  apply List.ext_getElem
  · simp [wl, FreeGroup.invRev]
  · intro i h1 h2
    rw [wl_len] at h1
    simp only [wl, FreeGroup.invRev, List.getElem_reverse, List.getElem_map, List.getElem_range,
      List.length_map, List.length_range, iv]
    rw [show a - (m : ℤ) + 1 + ((m - 1 - i : ℕ) : ℤ) = a - (0 + i) by omega]

lemma loop_eq (g : Pw) : loop g = wd g.1 0 g.2 := by simp [loop, wd, wl]

def Clo (G : Set Pw) : Prop := ∀ g ∈ G, 0 < g.2 ∧ (∀ i, g.1 (i + g.2) = g.1 i) ∧
      (∀ i, g.1 (i + 1) ≠ ((g.1 i).1, !(g.1 i).2)) ∧
      ∀ j : ℤ, ((fun i => g.1 (i + j)), g.2) ∈ G ∧
        ((fun i => ((g.1 (j - i)).1, !(g.1 (j - i)).2)), g.2) ∈ G

lemma wd_per {g : Pw} (h : ∀ i, g.1 (i + g.2) = g.1 i) (a : ℤ) (m : ℕ) :
    wl g.1 (a + g.2) m = wl g.1 a m := by
  unfold wl
  apply List.map_congr_left
  intro i _
  rw [← h (a + i)]
  congr 1; ring

/-- Move a loop along an arc. -/
lemma loop_move {g : Pw} (h : ∀ i, g.1 (i + g.2) = g.1 i) (m : ℕ) :
    loop g * wd g.1 0 m = wd g.1 0 m * loop ((fun i => g.1 (i + m)), g.2) := by
  have h1 : loop ((fun i => g.1 (i + m)), g.2) = wd g.1 m g.2 := by
    rw [loop_eq]; simp only [wd]; rw [wl_shift, zero_add]
  rw [h1, loop_eq]
  have h2 : wl g.1 0 (g.2 + m) = wl g.1 0 (m + g.2) := by rw [add_comm]
  rw [wl_add, wl_add, wd_per h, zero_add] at h2
  simp only [wd]
  rw [← mk_app, ← mk_app, h2]

/-- The boundary word of a list of segments. -/
def wo (ws : List Sg) : List X := ws.flatMap Prod.fst
lemma wo_cons (s : Sg) (ws : List Sg) : wo (s :: ws) = s.1 ++ wo ws := by simp [wo]
lemma wo_app (A B : List Sg) : wo (A ++ B) = wo A ++ wo B := by simp [wo]
lemma wo_nil : wo [] = [] := rfl

def NoInv (σ : List X) : Prop := ∀ a s b, σ ≠ a ++ s :: iv s :: b

def Ok (G : Set Pw) (s : Sg) : Prop :=
  s.1 ≠ [] ∧ NoInv s.1 ∧ ∀ g, s.2 = some g → g ∈ G ∧ s.1 = wl g.1 0 s.1.length

/-- `Res m ws x`: `x` is the value of the boundary word after `m` cells are put back. -/
def Res : ℕ → List Sg → F → Prop
  | m, [], x => m = 0 ∧ x = 1
  | m, s :: ws, x => (∃ y, Res m ws y ∧ x = FreeGroup.mk s.1 * y) ∨
      ∃ m' y g, m = m' + 1 ∧ s.2 = some g ∧ Res m' ws y ∧ x = (loop g)⁻¹ * FreeGroup.mk s.1 * y

lemma res_zero (ws : List Sg) : Res 0 ws (FreeGroup.mk (wo ws)) := by
  induction ws with
  | nil => exact ⟨rfl, rfl⟩
  | cons s ws ih => exact Or.inl ⟨_, ih, by rw [wo_cons, mk_app]⟩

lemma res_app {m n : ℕ} {A B : List Sg} {x y : F} (h1 : Res m A x) (h2 : Res n B y) :
    Res (m + n) (A ++ B) (x * y) := by
  induction A generalizing m x with
  | nil => obtain ⟨rfl, rfl⟩ := h1; simpa using h2
  | cons s A ih =>
    rcases h1 with ⟨z, hz, rfl⟩ | ⟨m', z, g, rfl, hg, hz, rfl⟩
    · exact Or.inl ⟨_, ih hz, by group⟩
    · exact Or.inr ⟨m' + n, _, g, by omega, hg, ih hz, by group⟩

lemma res_split {m : ℕ} {A B : List Sg} {x : F} (h : Res m (A ++ B) x) :
    ∃ m1 m2 y z, m = m1 + m2 ∧ Res m1 A y ∧ Res m2 B z ∧ x = y * z := by
  induction A generalizing m x with
  | nil => exact ⟨0, m, 1, x, by simp, ⟨rfl, rfl⟩, h, by simp⟩
  | cons s A ih =>
    rcases h with ⟨z, hz, rfl⟩ | ⟨m', z, g, rfl, hg, hz, rfl⟩
    · obtain ⟨m1, m2, y, w, e, h1, h2, rfl⟩ := ih hz
      exact ⟨m1, m2, _, w, e, Or.inl ⟨y, h1, rfl⟩, h2, by group⟩
    · obtain ⟨m1, m2, y, w, e, h1, h2, rfl⟩ := ih hz
      exact ⟨m1 + 1, m2, _, w, by omega, Or.inr ⟨m1, y, g, rfl, hg, h1, rfl⟩, h2, by group⟩

/-- A segment, or nothing if the word is empty. -/
def op (σ : List X) (t : Option Pw) : List Sg := if σ = [] then [] else [(σ, t)]
/-- Shift of a tag. -/
def sh (t : Option Pw) (m : ℕ) : Option Pw := t.map fun g => ((fun i => g.1 (i + m)), g.2)

lemma wo_op (σ : List X) (t : Option Pw) : wo (op σ t) = σ := by
  unfold op; split_ifs with h
  · rw [h]; rfl
  · simp [wo]

lemma res_op {m : ℕ} {σ : List X} {t : Option Pw} {x : F} (h : Res m (op σ t) x) :
    (m = 0 ∧ x = FreeGroup.mk σ) ∨ ∃ g, m = 1 ∧ t = some g ∧ x = (loop g)⁻¹ * FreeGroup.mk σ := by
  unfold op at h; split_ifs at h with h0
  · obtain ⟨rfl, rfl⟩ := h; rw [h0]; exact Or.inl ⟨rfl, rfl⟩
  · rcases h with ⟨z, ⟨rfl, rfl⟩, rfl⟩ | ⟨m', z, g, rfl, hg, ⟨rfl, rfl⟩, rfl⟩
    · exact Or.inl ⟨rfl, by simp⟩
    · exact Or.inr ⟨g, rfl, hg, by simp⟩

/-- Signed length. -/
def sc (s : Sg) : ℤ := match s.2 with
  | none => -(s.1.length : ℤ)
  | some _ => (s.1.length : ℤ)
def eps (t : Option Pw) : ℤ := match t with
  | none => -1
  | some _ => 1
lemma eps_le (t : Option Pw) : eps t ≤ 1 := by cases t <;> simp [eps]
def Sc (ws : List Sg) : ℤ := (ws.map sc).sum
lemma Sc_app (A B : List Sg) : Sc (A ++ B) = Sc A + Sc B := by simp [Sc]
lemma Sc_cons (s : Sg) (B : List Sg) : Sc (s :: B) = sc s + Sc B := by simp [Sc]
lemma Sc_op (σ : List X) (t : Option Pw) : Sc (op σ t) = eps t * σ.length := by
  unfold op; split_ifs with h
  · simp [h, Sc]
  · cases t <;> simp [Sc, sc, eps]
lemma sc_eq (σ : List X) (t : Option Pw) : sc (σ, t) = eps t * σ.length := by
  cases t <;> simp [sc, eps]
lemma eps_sh (t : Option Pw) (m : ℕ) : eps (sh t m) = eps t := by cases t <;> rfl
lemma len_op (σ : List X) (t : Option Pw) : (op σ t).length ≤ 1 := by
  unfold op; split_ifs <;> simp

lemma split_wo (ws : List Sg) (a : List X) (y : X) (b : List X) (h : wo ws = a ++ y :: b) :
    ∃ A α t β C, ws = A ++ (α ++ y :: β, t) :: C ∧ a = wo A ++ α ∧ b = β ++ wo C := by
  induction ws generalizing a with
  | nil => simp [wo] at h
  | cons s ws ih =>
    obtain ⟨σ, t⟩ := s
    rw [wo_cons] at h
    simp only at h
    rcases List.append_eq_append_iff.mp h with ⟨c, h1, h2⟩ | ⟨c, h1, h2⟩
    · obtain ⟨A, α, t', β, C, rfl, rfl, rfl⟩ := ih c h2
      exact ⟨(σ, t) :: A, α, t', β, C, rfl, by rw [h1, wo_cons]; simp, rfl⟩
    · cases c with
      | nil =>
        simp only [List.append_nil, List.nil_append] at h1 h2
        obtain ⟨A, α, t', β, C, rfl, h3, rfl⟩ := ih [] (by rw [← h2]; rfl)
        exact ⟨(σ, t) :: A, α, t', β, C, rfl, by rw [← h1, wo_cons, List.append_assoc, ← h3]; simp, rfl⟩
      | cons z c =>
        simp only [List.cons_append, List.cons.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        exact ⟨[], a, t, c, ws, by rw [h1]; rfl, by simp [wo], rfl⟩

section
variable {G : Set Pw} (hG : Clo G)
include hG

lemma ok_left {α β : List X} {y : X} {t : Option Pw} (h : Ok G (α ++ y :: β, t)) :
    ∀ s ∈ op α t, Ok G s := by
  intro s hs
  unfold op at hs; split_ifs at hs with h0
  · simp at hs
  · obtain rfl := List.mem_singleton.mp hs
    refine ⟨h0, fun a z b hab => h.2.1 a z (b ++ y :: β) (by simp only at hab ⊢; rw [hab]; simp), fun g hg => ?_⟩
    obtain ⟨h1, h2⟩ := h.2.2 g hg
    refine ⟨h1, ?_⟩
    simp only [List.length_append] at h2 ⊢
    rw [wl_add] at h2
    exact (List.append_inj h2 (by rw [wl_len])).1

lemma ok_right {α β : List X} {y : X} {t : Option Pw} (h : Ok G (α ++ y :: β, t)) :
    ∀ s ∈ op β (sh t (α.length + 1)), Ok G s := by
  intro s hs
  unfold op at hs; split_ifs at hs with h0
  · simp at hs
  · obtain rfl := List.mem_singleton.mp hs
    refine ⟨h0, fun a z b hab => h.2.1 (α ++ y :: a) z b (by simp only at hab ⊢; rw [hab]; simp), fun g hg => ?_⟩
    cases t with
    | none => simp [sh] at hg
    | some g0 =>
      obtain ⟨h1, h2⟩ := h.2.2 g0 rfl
      simp only [sh, Option.map_some, Option.some.injEq] at hg
      subst hg
      refine ⟨((hG _ h1).2.2.2 _).1, ?_⟩
      have h3 : α ++ y :: β = (α ++ [y]) ++ β := by simp
      simp only at h2 ⊢
      rw [h3, List.length_append, wl_add] at h2
      have h4 := (List.append_inj h2 (by rw [wl_len])).2
      rw [wl_shift]
      simpa using h4

omit hG in
lemma resA {A C : List Sg} {α β : List X} {y : X} {t : Option Pw} {m : ℕ} {x : F}
    (h : Res m (A ++ op α t) x) :
    Res m (A ++ (α ++ y :: β, t) :: C) (x * FreeGroup.mk (y :: (β ++ wo C))) := by
  obtain ⟨m1, m2, u, v, rfl, h1, h2, rfl⟩ := res_split h
  have key : Res m2 ((α ++ y :: β, t) :: C) (v * FreeGroup.mk (y :: (β ++ wo C))) := by
    rcases res_op h2 with ⟨rfl, rfl⟩ | ⟨g, rfl, hg, rfl⟩
    · exact Or.inl ⟨_, res_zero C, by simp only [← mk_app]; simp⟩
    · refine Or.inr ⟨0, _, g, rfl, hg, res_zero C, ?_⟩
      rw [mul_assoc, mul_assoc]
      simp only [← mk_app]; simp
  rw [mul_assoc]
  exact res_app h1 key

lemma resB {A C : List Sg} {α β : List X} {y : X} {t : Option Pw} {m : ℕ} {x : F}
    (hok : Ok G (α ++ y :: β, t)) (h : Res m (op β (sh t (α.length + 1)) ++ C) x) :
    Res m (A ++ (α ++ y :: β, t) :: C) (FreeGroup.mk (wo A ++ α ++ [y]) * x) := by
  obtain ⟨m1, m2, u, v, rfl, h1, h2, rfl⟩ := res_split h
  have key : Res (m1 + m2) ((α ++ y :: β, t) :: C) (FreeGroup.mk (α ++ [y]) * (u * v)) := by
    have h3 : FreeGroup.mk (α ++ y :: β) = FreeGroup.mk (α ++ [y]) * FreeGroup.mk β := by
      rw [← mk_app]; simp
    rcases res_op h1 with ⟨rfl, rfl⟩ | ⟨g, rfl, hg, rfl⟩
    · refine Or.inl ⟨v, by simpa using h2, ?_⟩
      simp only [h3]; group
    · cases t with
      | none => simp [sh] at hg
      | some g0 =>
        simp only [sh, Option.map_some, Option.some.injEq] at hg
        refine Or.inr ⟨m2, v, g0, by omega, rfl, h2, ?_⟩
        obtain ⟨a1, a2⟩ := hok.2.2 g0 rfl
        have h4 := loop_move (hG _ a1).2.1 (α.length + 1)
        rw [hg] at h4
        have h5 : wd g0.1 0 (α.length + 1) = FreeGroup.mk (α ++ [y]) := by
          have h6 : α ++ y :: β = (α ++ [y]) ++ β := by simp
          simp only at a2
          rw [h6, List.length_append, wl_add] at a2
          have h7 := (List.append_inj a2 (by rw [wl_len])).1
          simp only [List.length_append, List.length_singleton] at h7
          rw [wd, ← h7]
        rw [h5] at h4
        simp only [h3]
        have h6 : FreeGroup.mk (α ++ [y]) * (loop g)⁻¹ = (loop g0)⁻¹ * FreeGroup.mk (α ++ [y]) := by
          rw [mul_inv_eq_iff_eq_mul, mul_assoc, ← h4]; group
        rw [← mul_assoc, ← mul_assoc, h6]
        group
  have h8 := res_app (res_zero A) key
  rw [zero_add] at h8
  have h9 : FreeGroup.mk (wo A ++ α ++ [y]) * (u * v) =
      FreeGroup.mk (wo A) * (FreeGroup.mk (α ++ [y]) * (u * v)) := by
    rw [List.append_assoc, mk_app, mul_assoc]
  rw [h9]
  exact h8
end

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

/-- The area is `κ`, and each cell that is put back makes the area larger by one. -/
def Inv (Ar : ℕ → F → Prop) (ws : List Sg) (κ : ℕ) : Prop :=
  Ar κ (FreeGroup.mk (wo ws)) ∧ ∀ m x k, Res m ws x → Ar k x → κ + m ≤ k

/-- The first and the last segment are arcs that continue a common mirror arc of length `t`. -/
def OC (ws : List Sg) (t : ℕ) : Prop := t = 0 ∨ ∃ σ g B τ h, ws = (σ, some g) :: (B ++ [(τ, some h)]) ∧
  ∀ i : ℕ, i < t → g.1 (-1 - i) = iv (h.1 (τ.length + i))

section
variable {G : Set Pw} (hG : Clo G) {Ar : ℕ → F → Prop} (hA : ArS G Ar) {L : ℕ}
  (hP : ∀ g ∈ G, ∀ h ∈ G, (∀ i : ℕ, i < L → g.1 i = h.1 i) → g = h)
include hG hA hP

/-- A mirror arc is short, because the area is minimal. -/
lemma oc_le {ws : List Sg} (hok : ∀ s ∈ ws, Ok G s) {κ t : ℕ} (hI : Inv Ar ws κ) (ht : OC ws t) :
    t ≤ L := by
  by_contra hcon
  rcases ht with rfl | ⟨σ, g, B, τ, h, rfl, hm⟩
  · omega
  obtain ⟨g1, g2⟩ := (hok (σ, some g) (by simp)).2.2 g rfl
  obtain ⟨h1, h2⟩ := (hok (τ, some h) (by simp)).2.2 h rfl
  have e := hP _ ((hG _ g1).2.2.2 (-1)).2 _ ((hG _ h1).2.2.2 τ.length).1 (fun i hi => by
    have := hm i (by omega)
    change iv (g.1 (-1 - i)) = h.1 (i + τ.length)
    rw [this, iviv, add_comm])
  have hloop : loop ((fun i => h.1 (i + τ.length)), h.2) = (loop g)⁻¹ := by
    rw [← e, loop_eq, loop_eq]
    simp only [wd]
    rw [FreeGroup.inv_mk]
    have h3 := wl_rev g.1 (-1) g.2
    simp only [iv] at h3
    rw [h3]
    congr 2
    rw [← wd_per (hG _ g1).2.1]
    congr 1; ring
  have hmove := loop_move (hG _ h1).2.1 τ.length
  have hτ : wd h.1 0 τ.length = FreeGroup.mk τ := by rw [wd]; simp only at h2; rw [← h2]
  rw [hτ, hloop] at hmove
  have hr : Res 2 ((σ, some g) :: (B ++ [(τ, some h)]))
      ((loop g)⁻¹ * FreeGroup.mk σ * (FreeGroup.mk (wo B) * ((loop h)⁻¹ * FreeGroup.mk τ * 1))) :=
    Or.inr ⟨1, _, g, rfl, rfl, by
      have := res_app (res_zero B) (n := 1) (B := [(τ, some h)])
        (y := (loop h)⁻¹ * FreeGroup.mk τ * 1) (Or.inr ⟨0, 1, h, rfl, rfl, ⟨rfl, rfl⟩, rfl⟩)
      simpa using this, rfl⟩
  have hx : (loop g)⁻¹ * FreeGroup.mk σ * (FreeGroup.mk (wo B) * ((loop h)⁻¹ * FreeGroup.mk τ * 1)) =
      (loop g)⁻¹ * FreeGroup.mk (wo ((σ, some g) :: (B ++ [(τ, some h)]))) * (loop g)⁻¹⁻¹ := by
    have h5 : (loop h)⁻¹ * FreeGroup.mk τ = FreeGroup.mk τ * loop g := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hmove]; group
    rw [mul_one, h5, wo_cons, wo_app]
    simp only [wo_cons, wo_nil, List.append_nil, mk_app]
    group
  rw [hx] at hr
  have := hI.2 2 _ κ hr (ar_conj hA hI.1 _)
  omega

/-- The new segment after the removal of a cell. -/
lemma cell {s : X} {σ : List X} {t0 : Option Pw} {rest : List Sg}
    (hok : ∀ z ∈ (s :: σ, t0) :: rest, Ok G z) {κ k' : ℕ}
    (hI : Inv Ar ((s :: σ, t0) :: rest) κ) {g : Pw} (hg : g ∈ G) (hs : g.1 0 = s) (hN : 2 ≤ g.2)
    (hk : k' + 1 ≤ κ) (hk' : Ar k' ((loop g)⁻¹ * FreeGroup.mk (s :: (σ ++ wo rest)))) :
    ∃ ν g', ν.length = g.2 - 1 ∧ (∀ z ∈ (ν, some g') :: (op σ (sh t0 1) ++ rest), Ok G z) ∧
      Inv Ar ((ν, some g') :: (op σ (sh t0 1) ++ rest)) k' := by
  obtain ⟨p0, p1, p2, p3⟩ := hG _ hg
  let g' : Pw := ((fun i => iv (g.1 (((g.2 : ℤ) - 1) - i))), g.2)
  have hg' : g' ∈ G := (p3 _).2
  let ν := wl g'.1 0 (g.2 - 1)
  have hl : loop g' = (loop g)⁻¹ := by
    rw [loop_eq, loop_eq]
    simp only [wd, g']
    rw [wl_rev, FreeGroup.inv_mk]
    congr 3; ring
  have hν : FreeGroup.mk ν = (loop g)⁻¹ * FreeGroup.mk [s] := by
    have h1 : wl g'.1 0 g.2 = ν ++ [iv s] := by
      conv_lhs => rw [show g.2 = (g.2 - 1) + 1 by omega]
      rw [wl_add]
      congr 1
      simp only [wl, List.range_one, List.map_cons, List.map_nil, g']
      rw [← hs]
      congr 3
      push_cast [Nat.cast_sub (show 1 ≤ g.2 by omega)]
      ring
    have h2 : loop g' = FreeGroup.mk ν * (FreeGroup.mk [s])⁻¹ := by
      rw [loop_eq, wd]
      change FreeGroup.mk (wl g'.1 0 g.2) = _
      rw [h1, mk_app, mk_iv]
    rw [← hl, h2]; group
  have hok0 := hok (s :: σ, t0) (by simp)
  have back : ∀ m x, Res m (op σ (sh t0 1) ++ rest) x →
      Res m ((s :: σ, t0) :: rest) (FreeGroup.mk [s] * x) := by
    intro m x hx
    have := resB hG (A := []) (C := rest) (α := []) (β := σ) (y := s) (t := t0) hok0
      (by simpa using hx)
    simpa [wo_nil] using this
  refine ⟨ν, g', by rw [wl_len], ?_, ?_, ?_⟩
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · refine ⟨?_, ?_, ?_⟩
      · intro h
        have := congrArg List.length h
        simp only [ν, wl_len, List.length_nil] at this
        omega
      · intro a y b hab
        have h1 : ν[a.length]? = some y := by simp only at hab; rw [hab]; simp
        have h2 : ν[a.length + 1]? = some (iv y) := by simp only at hab; rw [hab]; simp
        simp only [ν, wl, List.getElem?_map, Option.map_eq_some_iff] at h1 h2
        obtain ⟨i, hi, rfl⟩ := h1
        obtain ⟨j, hj, hj'⟩ := h2
        obtain ⟨w1, rfl⟩ := List.getElem?_eq_some_iff.mp hi
        obtain ⟨w2, rfl⟩ := List.getElem?_eq_some_iff.mp hj
        simp only [List.getElem_range] at hj'
        apply (hG _ hg').2.2.1 (0 + (a.length : ℤ))
        rw [show (0 : ℤ) + a.length + 1 = 0 + ((a.length + 1 : ℕ) : ℤ) by push_cast; ring]
        exact hj'
      · intro h hh
        obtain rfl := Option.some.inj hh
        exact ⟨hg', by simp only [ν, wl_len]⟩
    · rcases List.mem_append.mp hz with hz | hz
      · exact ok_right hG (α := []) (β := σ) (y := s) hok0 z (by simpa using hz)
      · exact hok z (by simp [hz])
  · rw [wo_cons, wo_app, wo_op, mk_app, hν, mul_assoc, ← mk_app]
    exact hk'
  · intro m x k hx hk2
    rcases hx with ⟨y, hy, rfl⟩ | ⟨m', y, g'', rfl, hg'', hy, rfl⟩
    · have h1 := back m y hy
      have h2 := ar_mul hA (ar_loop hA hg) hk2
      have h3 := hI.2 _ _ _ h1 (by
        have h4 : loop g * (FreeGroup.mk ν * y) = FreeGroup.mk [s] * y := by rw [hν]; group
        rw [← h4]; exact h2)
      omega
    · obtain rfl := Option.some.inj hg''
      have h1 := back m' y hy
      have h3 := hI.2 _ _ _ h1 (by
        have h4 : (loop g')⁻¹ * FreeGroup.mk ν * y = FreeGroup.mk [s] * y := by rw [hν, hl]; group
        rw [← h4]; exact hk2)
      omega
end

lemma wo_ne {G : Set Pw} {ws : List Sg} (hok : ∀ s ∈ ws, Ok G s) (h : wo ws = []) : ws = [] := by
  cases ws with
  | nil => rfl
  | cons s ws =>
    rw [wo_cons] at h
    exact absurd (List.append_eq_nil_iff.mp h).1 (hok s (by simp)).1

lemma len_op_ne {σ : List X} (t : Option Pw) (h : σ ≠ []) : op σ t = [(σ, t)] := by simp [op, h]

lemma oc_cases {s : X} {σ : List X} {t0 : Option Pw} {A' : List Sg} {α : List X} {t : Option Pw} {r : ℕ}
    (hσ : σ ≠ []) (hα : α ≠ [])
    (h : OC ((s :: σ, t0) :: (A' ++ [(α ++ [iv s], t)])) r)
    (hG : ∀ g, t0 = some g → g.1 0 = s)
    (hH : ∀ h, t = some h → h.1 α.length = iv s) :
    (r = 0 ∧ eps t0 + eps t ≤ 0) ∨
      (eps t0 = 1 ∧ eps t = 1 ∧ OC ((σ, sh t0 1) :: (A' ++ [(α, t)])) (r + 1)) := by
  cases t0 with
  | none =>
    left
    refine ⟨?_, by have := eps_le t; simp only [eps] at this ⊢; omega⟩
    rcases h with h | ⟨σ', g, B, τ, h', h1, -⟩
    · exact h
    · simp at h1
  | some g0 =>
    cases t with
    | none =>
      left
      refine ⟨?_, by simp [eps]⟩
      rcases h with h | ⟨σ', g, B, τ, h', h1, -⟩
      · exact h
      · have h2 := (List.cons.inj h1).2
        have h3 := (List.append_inj' h2 rfl).2
        simp at h3
    | some h0 =>
      right
      refine ⟨rfl, rfl, Or.inr ⟨σ, _, A', α, h0, rfl, fun i hi => ?_⟩⟩
      simp only
      cases i with
      | zero =>
        have e1 := hG g0 rfl
        have e2 := hH h0 rfl
        simp only [Nat.cast_zero, add_zero, sub_zero]
        rw [e2, iviv, ← e1]
        congr 1
      | succ i =>
        rcases h with h | ⟨σ', g, B, τ, h', h1, hm⟩
        · omega
        · have h2 := List.cons.inj h1
          have h3 := (List.append_inj' h2.2 rfl).2
          simp only [Prod.mk.injEq, Option.some.injEq, List.cons.injEq, and_true] at h2 h3
          obtain ⟨rfl, rfl⟩ := h3
          obtain ⟨⟨-, rfl⟩, -⟩ := h2
          have h4 := hm i (by omega)
          simp only [List.length_append, List.length_singleton] at h4
          rw [show (-1 : ℤ) - ((i + 1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ) = -1 - i by push_cast; ring, h4]
          congr 2; push_cast; ring

section
variable {G : Set Pw} (hG : Clo G) {Ar : ℕ → F → Prop} (hA : ArS G Ar) {L : ℕ}
  (hP : ∀ g ∈ G, ∀ h ∈ G, (∀ i : ℕ, i < L → g.1 i = h.1 i) → g = h)
  (hFL : ∀ (k : ℕ) (s : X) (w : List X), Ar k (FreeGroup.mk (s :: w)) →
      (∃ a b k₁ k₂, w = a ++ (s.1, !s.2) :: b ∧ k₁ + k₂ ≤ k ∧ Ar k₁ (FreeGroup.mk a) ∧
        Ar k₂ (FreeGroup.mk b)) ∨
      ∃ g ∈ G, ∃ k', k' + 1 ≤ k ∧ g.1 0 = s ∧
        Ar k' ((FreeGroup.mk ((List.range g.2).map fun i : ℕ => g.1 i))⁻¹ * FreeGroup.mk (s :: w)))
  {M N : ℤ} (hM : M = 4 * L + 4) (hN : 4 * M ≤ N) (hNG : ∀ g ∈ G, N ≤ g.2)
include hG hA hP hFL hM hN hNG

theorem count (κ : ℕ) : ∀ (n : ℕ) (ws : List Sg), (wo ws).length = n → ws ≠ [] → (∀ s ∈ ws, Ok G s) →
    Inv Ar ws κ → ∀ t, OC ws t →
    Sc ws + κ * N ≤ M * ws.length + 2 * (κ * M) - (M + 2 * L + 2) - 2 * t := by
  induction κ using Nat.strong_induction_on with
  | _ κ ihκ =>
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro ws hn hne hok hI t ht
  have IH : ∀ (k : ℕ) (us : List Sg), (k < κ ∨ k ≤ κ ∧ (wo us).length < n) → us ≠ [] →
      (∀ s ∈ us, Ok G s) → Inv Ar us k → ∀ t, OC us t →
      Sc us + k * N ≤ M * us.length + 2 * (k * M) - (M + 2 * L + 2) - 2 * t := by
    intro k us hk h1 h2 h3 t h4
    rcases hk with hk | ⟨hk, hl⟩
    · exact ihκ k hk _ us rfl h1 h2 h3 t h4
    · rcases Nat.lt_or_ge k κ with h5 | h5
      · exact ihκ k h5 _ us rfl h1 h2 h3 t h4
      · obtain rfl : k = κ := by omega
        exact ihn _ hl us rfl h1 h2 h3 t h4
  have htL := oc_le hG hA hP hok hI ht
  have hL0 : (0 : ℤ) ≤ L := by positivity
  have htL' : (t : ℤ) ≤ L := by exact_mod_cast htL
  have hM0 : 0 < M := by omega
  obtain ⟨⟨σ0, t0⟩, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hok0 := hok (σ0, t0) (by simp)
  obtain ⟨s, σ, rfl⟩ := List.exists_cons_of_ne_nil hok0.1
  have hw : wo ((s :: σ, t0) :: rest) = s :: (σ ++ wo rest) := by rw [wo_cons]; rfl
  have hAr := hI.1
  rw [hw] at hAr hn
  have hlen_op := len_op σ (sh t0 1)
  have hScw : Sc ((s :: σ, t0) :: rest) = eps t0 + Sc (op σ (sh t0 1) ++ rest) := by
    rw [Sc_cons, sc_eq, Sc_app, Sc_op, eps_sh]; push_cast [List.length_cons]; ring
  have he0 := eps_le t0
  rcases hFL κ s _ hAr with ⟨a, b, k1, k2, hab, hk, hk1, hk2⟩ | ⟨g, hg, k', hk', hgs, hAr'⟩
  · -- the first edge is a bridge
    have hab' : wo (op σ (sh t0 1) ++ rest) = a ++ iv s :: b := by rw [wo_app, wo_op]; exact hab
    have hok1 : ∀ z ∈ op σ (sh t0 1) ++ rest, Ok G z := by
      intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact ok_right hG (α := []) (β := σ) (y := s) hok0 z (by simpa using hz)
      · exact hok z (by simp [hz])
    have back : ∀ m x, Res m (op σ (sh t0 1) ++ rest) x →
        Res m ((s :: σ, t0) :: rest) (FreeGroup.mk [s] * x) := by
      intro m x hx
      have := resB hG (A := []) (C := rest) (α := []) (β := σ) (y := s) (t := t0) hok0
        (by simpa using hx)
      simpa [wo_nil] using this
    obtain ⟨A, α, t1, β, C, hsp, rfl, rfl⟩ := split_wo _ _ _ _ hab'
    have he1 := eps_le t1
    have hokc : Ok G (α ++ iv s :: β, t1) := hok1 _ (by rw [hsp]; simp)
    have hokA : ∀ z ∈ A ++ op α t1, Ok G z := by
      intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact hok1 z (by rw [hsp]; simp [hz])
      · exact ok_left hG hokc z hz
    have hokB : ∀ z ∈ op β (sh t1 (α.length + 1)) ++ C, Ok G z := by
      intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact ok_right hG hokc z hz
      · exact hok1 z (by rw [hsp]; simp [hz])
    have hwA : wo (A ++ op α t1) = wo A ++ α := by rw [wo_app, wo_op]
    have hwB : wo (op β (sh t1 (α.length + 1)) ++ C) = β ++ wo C := by rw [wo_app, wo_op]
    have hIA : Inv Ar (A ++ op α t1) k1 := by
      refine ⟨by rw [hwA]; exact hk1, fun m x k hx hkx => ?_⟩
      have h1 := back m _ (hsp ▸ resA (C := C) (β := β) (y := iv s) hx)
      have h2 := ar_mul hA (ar_conj hA hkx (FreeGroup.mk [s])) hk2
      have h3 := hI.2 _ _ _ h1 (by
        rw [mk_cons (iv s), mk_iv]
        have h4 : FreeGroup.mk [s] * x * (FreeGroup.mk [s])⁻¹ * FreeGroup.mk (β ++ wo C) =
          FreeGroup.mk [s] * (x * ((FreeGroup.mk [s])⁻¹ * FreeGroup.mk (β ++ wo C))) := by group
        rw [← h4]; exact h2)
      omega
    have hIB : Inv Ar (op β (sh t1 (α.length + 1)) ++ C) k2 := by
      refine ⟨by rw [hwB]; exact hk2, fun m x k hx hkx => ?_⟩
      have h1 := back m _ (hsp ▸ resB hG (A := A) hokc hx)
      have h2 := ar_mul hA (ar_conj hA hk1 (FreeGroup.mk [s])) hkx
      have h3 := hI.2 _ _ _ h1 (by
        rw [mk_app, mk_iv]
        have h4 : FreeGroup.mk [s] * FreeGroup.mk (wo A ++ α) * (FreeGroup.mk [s])⁻¹ * x =
          FreeGroup.mk [s] * (FreeGroup.mk (wo A ++ α) * (FreeGroup.mk [s])⁻¹ * x) := by group
        rw [← h4]; exact h2)
      omega
    have hκ : κ = k1 + k2 := by
      have h1 := hIA.2 0 _ _ (res_zero _) hIA.1
      have h2 := hI.2 0 _ (k1 + k2) (res_zero _) (by
        have h2 := ar_mul hA (ar_conj hA hk1 (FreeGroup.mk [s])) hk2
        rw [hw, hab, mk_cons s, mk_app, mk_cons (s.1, !s.2), show ((s.1, !s.2) : X) = iv s from rfl, mk_iv]
        have h4 : FreeGroup.mk [s] * FreeGroup.mk (wo A ++ α) * (FreeGroup.mk [s])⁻¹ *
            FreeGroup.mk (β ++ wo C) = FreeGroup.mk [s] * (FreeGroup.mk (wo A ++ α) *
              ((FreeGroup.mk [s])⁻¹ * FreeGroup.mk (β ++ wo C))) := by group
        rw [← h4]; exact h2)
      omega
    have hSc1 : Sc (op σ (sh t0 1) ++ rest) = Sc (A ++ op α t1) +
        Sc (op β (sh t1 (α.length + 1)) ++ C) + eps t1 := by
      rw [hsp]
      simp only [Sc_app, Sc_cons, Sc_op, sc_eq, eps_sh, List.length_append, List.length_cons]
      push_cast; ring
    have hlA : (wo (A ++ op α t1)).length < n := by
      rw [hwA, ← hn, hab]; simp only [List.length_cons, List.length_append]; omega
    have hlB : (wo (op β (sh t1 (α.length + 1)) ++ C)).length < n := by
      rw [hwB, ← hn, hab]; simp only [List.length_cons, List.length_append]; omega
    have hq : (op σ (sh t0 1)).length + rest.length = A.length + C.length + 1 := by
      have := congrArg List.length hsp
      simp only [List.length_append, List.length_cons] at this
      omega
    have ha1 := len_op α t1
    have hb1 := len_op β (sh t1 (α.length + 1))
    have mm : ∀ q r : ℕ, q ≤ r → M * (q : ℤ) ≤ M * (r : ℤ) := fun q r h =>
      mul_le_mul_of_nonneg_left (by exact_mod_cast h) hM0.le
    have kk : ((κ : ℕ) : ℤ) * N = k1 * N + k2 * N := by rw [hκ]; push_cast; ring
    have kk' : ((κ : ℕ) : ℤ) * M = k1 * M + k2 * M := by rw [hκ]; push_cast; ring
    have hql : ((s :: σ, t0) :: rest).length = rest.length + 1 := rfl
    rw [hScw, hSc1, kk, kk', hql]
    by_cases hAe : A ++ op α t1 = []
    · -- the first two letters cancel
      have hk10 : k1 = 0 := by
        have h1 := hIA.2 0 _ 0 (res_zero _) ((ar_zero hA _).mpr (by rw [hAe]; rfl))
        omega
      have hA0 : A = [] := (List.append_eq_nil_iff.mp hAe).1
      have hα0 : α = [] := by
        by_contra h
        rw [len_op_ne _ h] at hAe
        simp at hAe
      subst hA0 hα0
      have hσ0 : σ = [] := by
        by_contra h
        rw [len_op_ne _ h] at hsp
        have h1 := (List.cons.inj hsp).1
        simp only [Prod.mk.injEq, List.nil_append] at h1
        exact hok0.2.1 [] s β (by rw [h1.1]; rfl)
      have hop0 : (op σ (sh t0 1)).length = 0 := by rw [hσ0]; rfl
      rw [hAe, hk10]
      by_cases hBe : op β (sh t1 (([] : List X).length + 1)) ++ C = []
      · have hk20 : k2 = 0 := by
          have h1 := hIB.2 0 _ 0 (res_zero _) ((ar_zero hA _).mpr (by rw [hBe]; rfl))
          omega
        rw [hBe, hk20]
        have h1 := mm 2 (rest.length + 1) (by simp only [List.length_nil] at hq; omega)
        simp only [Sc, List.map_nil, List.sum_nil]
        push_cast at h1 ⊢
        linarith
      · have h1 := IH k2 _ (Or.inr ⟨by omega, hlB⟩) hBe hokB hIB 0 (Or.inl rfl)
        have h2 := mm ((op β (sh t1 (([] : List X).length + 1)) ++ C).length + 1) (rest.length + 1) (by
          simp only [List.length_nil, List.length_append] at hq ⊢ hb1; omega)
        simp only [Sc, List.map_nil, List.sum_nil] at h1 ⊢
        push_cast at h1 h2 ⊢
        linarith
    · by_cases hBe : op β (sh t1 (α.length + 1)) ++ C = []
      · have hk20 : k2 = 0 := by
          have h1 := hIB.2 0 _ 0 (res_zero _) ((ar_zero hA _).mpr (by rw [hBe]; rfl))
          omega
        have hC0 : C = [] := (List.append_eq_nil_iff.mp hBe).2
        have hβ0 : β = [] := by
          by_contra h
          rw [len_op_ne _ h] at hBe
          simp at hBe
        subst hC0 hβ0
        rw [hBe, hk20]
        by_cases hsw : σ = [] ∨ α = []
        · -- a segment is used up
          have h1 := IH k1 _ (Or.inr ⟨by omega, hlA⟩) hAe hokA hIA 0 (Or.inl rfl)
          have h2 := mm ((A ++ op α t1).length + 1) (rest.length + 1) (by
            simp only [List.length_nil, List.length_append] at hq ⊢
            rcases hsw with h | h
            · have : (op σ (sh t0 1)).length = 0 := by rw [h]; rfl
              omega
            · have : (op α t1).length = 0 := by rw [h]; rfl
              omega)
          simp only [Sc, List.map_nil, List.sum_nil] at h1 ⊢
          push_cast at h1 h2 ⊢
          linarith
        · -- the mirror arc continues
          push Not at hsw
          obtain ⟨hσ, hα⟩ := hsw
          rw [len_op_ne _ hσ] at hsp hq
          rw [len_op_ne _ hα] at hAe hokA hIA hlA ⊢
          cases A with
          | nil =>
            -- only one segment
            have h0 := List.cons.inj hsp
            simp only [Prod.mk.injEq] at h0
            obtain ⟨⟨e1, e2⟩, e3⟩ := h0
            have h1 := IH k1 _ (Or.inr ⟨by omega, hlA⟩) hAe hokA hIA 0 (Or.inl rfl)
            have hr : rest = [] := by simpa using e3
            subst hr
            have he : eps t1 = eps t0 := by rw [← e2, eps_sh]
            have ht0 : t = 0 := by
              rcases ht with h | ⟨_, _, B, _, _, h, -⟩
              · exact h
              · simp at h
            subst ht0
            cases t0 with
            | none =>
              rw [he]
              simp only [Sc, List.map_nil, List.sum_nil, eps] at h1 ⊢
              simp only [List.nil_append, List.length_singleton, List.length_nil] at h1 ⊢
              push_cast at h1 ⊢
              linarith
            | some g0 =>
              exfalso
              have h3 : 0 ≤ Sc ([] ++ [(α, t1)]) := by
                rw [List.nil_append, Sc_cons, sc_eq, he]; simp [eps, Sc]
              have h4 : (0 : ℤ) ≤ k1 * (N - 2 * M) := mul_nonneg (by positivity) (by linarith)
              simp only [List.nil_append, List.length_singleton] at h1
              rw [List.nil_append] at h3
              push_cast at h1
              nlinarith
          | cons A0 A' =>
            have h0 := List.cons.inj hsp
            obtain ⟨rfl, hrest⟩ := h0
            change rest = A' ++ [(α ++ [iv s], t1)] at hrest
            subst hrest
            have htag0 : ∀ g, t0 = some g → g.1 0 = s := by
              intro g hg
              have h1 := (hok0.2.2 g hg).2
              simp only [List.length_cons] at h1
              rw [wl_succ] at h1
              exact (List.cons.inj h1).1.symm
            have htag1 : ∀ h, t1 = some h → h.1 α.length = iv s := by
              intro h hh
              have h1 := (hokc.2.2 h hh).2
              simp only [List.length_append, List.length_singleton] at h1
              rw [wl_add] at h1
              have h2 := (List.append_inj h1 (by rw [wl_len])).2
              simpa [wl] using h2.symm
            rcases oc_cases hσ hα ht htag0 htag1 with ⟨rfl, he⟩ | ⟨e1, e2, hoc⟩
            · have h1 := IH k1 _ (Or.inr ⟨by omega, hlA⟩) hAe hokA hIA 0 (Or.inl rfl)
              simp only [Sc, List.map_nil, List.sum_nil] at h1 ⊢
              simp only [List.length_append, List.length_cons, List.length_nil] at h1 ⊢
              push_cast at h1 ⊢
              linarith
            · have h1 := IH k1 _ (Or.inr ⟨by omega, hlA⟩) hAe hokA hIA (t + 1) hoc
              rw [e1, e2]
              simp only [Sc, List.map_nil, List.sum_nil] at h1 ⊢
              simp only [List.length_append, List.length_cons, List.length_nil] at h1 ⊢
              push_cast at h1 ⊢
              linarith
      · -- the diagram splits
        have h1 := IH k1 _ (Or.inr ⟨by omega, hlA⟩) hAe hokA hIA 0 (Or.inl rfl)
        have h2 := IH k2 _ (Or.inr ⟨by omega, hlB⟩) hBe hokB hIB 0 (Or.inl rfl)
        have h3 := mm ((A ++ op α t1).length + (op β (sh t1 (α.length + 1)) ++ C).length)
          (rest.length + 1 + 1) (by simp only [List.length_append]; omega)
        push_cast at h1 h2 h3 ⊢
        linarith
  · -- the first edge is on a cell
    have hgN := hNG g hg
    obtain ⟨ν, g', hν, hok', hI'⟩ := cell hG hA hP hok hI hg hgs (by omega) hk' hAr'
    have h1 := IH k' _ (Or.inl (by omega)) (by simp) hok' hI' 0 (Or.inl rfl)
    have hκ : κ = k' + 1 := by
      have h2 := hI.2 0 _ (1 + k') (res_zero _) (by
        have h3 := ar_mul hA (ar_loop hA hg) hAr'
        rw [hw]
        have h4 := mul_inv_cancel_left (loop g) (FreeGroup.mk (s :: (σ ++ wo rest)))
        rw [← h4]; exact h3)
      omega
    rw [Sc_cons, sc_eq, hν] at h1
    rw [hScw, hκ]
    have h2 : M * (((ν, some g') :: (op σ (sh t0 1) ++ rest)).length : ℤ) ≤ M * ((rest.length : ℤ) + 1 + 1) :=
      mul_le_mul_of_nonneg_left (by simp only [List.length_cons, List.length_append]; push_cast; omega) hM0.le
    have h3 : ((g.2 - 1 : ℕ) : ℤ) = (g.2 : ℤ) - 1 := by omega
    rw [h3] at h1
    have he : eps (some g') = 1 := rfl
    rw [he] at h1
    simp only [List.length_cons] at h1 h2 ⊢
    push_cast at h1 h2 ⊢
    linarith
end

end OMA.P_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2

open OMA.P_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2 in
theorem OMA.solution : OMA.R_Kourovka_1_74_kourovka_1_74_variants_tarski_monster_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro G hG Ar hA hFL L hL hP k x hx hx1
  classical
  -- the least area
  have hex : ∃ k, Ar k x := ⟨k, hx⟩
  let κ := Nat.find hex
  have hκ : Ar κ x := Nat.find_spec hex
  have hκ0 : κ ≠ 0 := by
    intro h
    rw [h] at hκ
    exact hx1 ((ar_zero hA x).mp hκ)
  -- the shortest relator
  have hGne : ∃ N, ∃ g ∈ G, g.2 = N := by
    obtain ⟨l, h1, -, h3⟩ := (hA κ x).mp hκ
    obtain ⟨y, l', rfl⟩ := List.exists_cons_of_ne_nil (l := l) (by
      rintro rfl; exact hκ0 h1.symm)
    obtain ⟨g, hg, -⟩ := h3 y (by simp)
    exact ⟨_, g, hg, rfl⟩
  obtain ⟨g, hg, hgN⟩ := Nat.find_spec hGne
  refine ⟨g, hg, ?_⟩
  have hw : x.toWord ≠ [] := by simpa using hx1
  have hwo : FreeGroup.mk (wo [(x.toWord, none)]) = x := by simp [wo, FreeGroup.mk_toWord]
  have h1 := count hG hA hP hFL (M := 4 * L + 4) (N := (Nat.find hGne : ℕ)) rfl
    (by have := hL g hg; rw [hgN] at this; push_cast; omega)
    (fun g' hg' => by exact_mod_cast Nat.find_min' hGne ⟨g', hg', rfl⟩) κ _ [(x.toWord, none)] rfl
    (by simp) (by
      intro s hs
      obtain rfl := List.mem_singleton.mp hs
      refine ⟨hw, fun a z b hab => ?_, fun g hg => by simp at hg⟩
      have h2 : FreeGroup.IsReduced x.toWord := FreeGroup.isReduced_toWord
      simp only at hab
      rw [hab] at h2
      have h3 := List.isChain_iff_getElem.mp h2 a.length (by simp)
      simp [iv] at h3) (by
      refine ⟨by rw [hwo]; exact hκ, fun m y k hy hk => ?_⟩
      rcases hy with ⟨z, ⟨rfl, rfl⟩, rfl⟩ | ⟨m', z, g, -, hg, -⟩
      · have h2 : FreeGroup.mk x.toWord * 1 = x := by rw [mul_one, FreeGroup.mk_toWord]
        simp only at hk
        rw [h2] at hk
        exact Nat.find_min' hex hk
      · simp at hg) 0 (Or.inl rfl)
  have h2 := hL g hg
  rw [← hgN] at h1
  simp only [Sc, sc, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    List.length_singleton] at h1
  have h3 : (x.toWord.length : ℤ) = x.norm := rfl
  rw [h3] at h1
  have h4 : (1 : ℤ) ≤ κ := by omega
  have h5 : (16 : ℤ) * (L + 1) ≤ g.2 := by exact_mod_cast h2
  have h6 : (0 : ℤ) ≤ ((κ : ℤ) - 1) * ((g.2 : ℤ) - 2 * (4 * L + 4)) :=
    mul_nonneg (by linarith) (by linarith)
  push_cast at h1
  have h7 : (g.2 : ℤ) ≤ 2 * x.norm := by nlinarith
  exact_mod_cast h7
