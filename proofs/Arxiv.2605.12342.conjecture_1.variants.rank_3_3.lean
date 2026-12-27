import FormalConjectures.Arxiv.«2605.12342».Conjecture1

/-! Verify the six-element d carriers directly. They contain either
two given generators, or an even generator and an odd generator. The original
d proof is credited to @jlgmaarav. -/

-- Shortening: @mnewlin; original proof credit retained above.
namespace OMA.Rank33

open Equiv Equiv.Perm Arxiv.«2605.12342»

abbrev G := Perm (Fin 3) × Perm (Fin 3)
abbrev E (x : G) := sign x.1 = 1 ∧ sign x.2 = 1
abbrev O (x : G) := sign x.1 = -1 ∧ sign x.2 = -1

def t (r a : G) : List G := [1, a, a * a, r, r * a, r * a * a]

set_option maxRecDepth 4096 in
theorem c : ∀ r a : G, O r → E a →
    (t r a).all (fun x => decide (x⁻¹ ∈ t r a)) = true ∧
    (t r a).all (fun x => (t r a).all (fun y => decide (x * y ∈ t r a))) = true ∧
    ∃ b : G, E b ∧ b ∉ t r a := by decide +kernel

lemma q : ∀ r : G, O r → r * r = 1 := by decide
lemma X : ∃ r : G, O r := by decide

lemma m {x : G} : x ∈ gammaSubgroup 3 3 ↔ sign x.1 = sign x.2 := by
  simp [gammaSubgroup, signDiffHom, mul_eq_one_iff_eq_inv]

lemma s (x : gammaSubgroup 3 3) : E x.val ∨ O x.val := by
  have hx := m.1 x.property
  cases Int.units_eq_one_or (sign x.val.1) <;> simp_all [E, O]

def F : Subgroup G :=
  (sign.comp (MonoidHom.fst _ _)).ker ⊓
    (sign.comp (MonoidHom.snd _ _)).ker

def d (r a : G) (hr : O r) (ha : E a) : Subgroup G where
  carrier := {x | x ∈ t r a}
  one_mem' := by simp [t]
  mul_mem' := fun {x y} hx hy => of_decide_eq_true <|
    List.all_eq_true.1 (List.all_eq_true.1 (c r a hr ha).2.1 x hx) y hy
  inv_mem' := fun {x} hx => of_decide_eq_true <| List.all_eq_true.1 (c r a hr ha).1 x hx

lemma P (L : Subgroup G) (u v : gammaSubgroup 3 3) (hu : u.val ∈ L) (hv : v.val ∈ L)
    (b : gammaSubgroup 3 3) (hb : b.val ∉ L) : Subgroup.closure {u, v} ≠ ⊤ := by
  intro h
  exact hb ((Subgroup.closure_le (K := L.comap (gammaSubgroup 3 3).subtype)).2 (by rintro x (rfl | rfl) <;> assumption) (h ▸ Subgroup.mem_top b))

lemma K (r a : G) (hr : O r) (ha : E a)
    (u v : gammaSubgroup 3 3) (hu : u.val ∈ t r a) (hv : v.val ∈ t r a) :
    Subgroup.closure {u, v} ≠ ⊤ := by
  have ⟨b, hb, hn⟩ := (c r a hr ha).2.2
  exact P (d r a hr ha) u v hu hv ⟨b, m.2 (hb.1.trans hb.2.symm)⟩ hn

end OMA.Rank33

open OMA.Rank33 Equiv.Perm in
theorem OMA.solution : type_of% @Arxiv.«2605.12342».conjecture_1.variants.rank_3_3 := by
  intro u v
  rcases s u with hu | hu <;> rcases s v with hv | hv
  · obtain ⟨b, hb⟩ := X
    apply P F u v hu hv ⟨b, m.2 (hb.1.trans hb.2.symm)⟩
    exact fun he => (by decide : (1 : ℤˣ) ≠ -1) (he.1.symm.trans hb.1)
  · apply K _ _ hv hu <;> simp [t]
  · apply K _ _ hu hv <;> simp [t]
  · have ha : E (u.val * v.val) := by
      simp [E, Equiv.Perm.sign_mul, hu.1, hu.2, hv.1, hv.2]
    apply K u.val (u.val * v.val) hu ha <;> simp [t, ← mul_assoc, q _ hu]
