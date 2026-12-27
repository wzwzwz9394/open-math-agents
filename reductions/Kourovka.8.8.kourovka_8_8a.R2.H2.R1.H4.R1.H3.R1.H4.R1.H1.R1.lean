import OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1
import Mathlib

open private word area Letters SignedWord tripleLetter presentation cyclicWords SmallCancellation
  from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1

open private HalfGeodesic HasOverlap
  from OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1

-- Credit: @bigdegenenergy

namespace OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1

noncomputable section

open Classical Monoid.Coprod

private def evalGLetter {G : Type} [Group G] {A : Type} (X : A → G)
    (a : A × Bool) : G :=
  let g : G := X a.1
  cond a.2 g g⁻¹

private def evalG {G : Type} [Group G] {A : Type} (X : A → G)
    (l : List (A × Bool)) : G :=
  (l.map (evalGLetter X)).prod

private def relDist {G : Type} [Group G] {A : Type} (X : A → G)
    (x y : G) : ℕ :=
  sInf {k : ℕ | ∃ l : List (A × Bool), l.length = k ∧ x * evalG X l = y}

private def Geod {V : Type} (d : V → V → ℕ) (u v : V) (γ : Fin (d u v + 1) → V) : Prop :=
  γ 0 = u ∧ γ (Fin.last _) = v ∧
    ∀ i j, d (γ i) (γ j) = Int.natAbs ((i : ℤ) - (j : ℤ))

private def walkVerts {G : Type} [Group G] {A : Type} (X : A → G)
    (g : G) : List (A × Bool) → List G
  | [] => [g]
  | a :: rest => g :: walkVerts X (g * evalGLetter X a) rest

private abbrev Chain1 (G : Type) := Sym2 G →₀ ZMod 2

private def edge {G : Type} (u v : G) : Chain1 G :=
  if u = v then 0 else Finsupp.single s(u, v) 1

private def walkChain {G : Type} [Group G] {A : Type}
    (X : A → G) (g : G) : List (A × Bool) → Chain1 G
  | [] => 0
  | a :: rest => edge g (g * evalGLetter X a) + walkChain X (g * evalGLetter X a) rest

private abbrev Cell (G : Type) := Chain1 G × List G

private def bdryEdge {G : Type} (e : Sym2 G) : G →₀ ZMod 2 :=
  Sym2.lift ⟨fun u v => Finsupp.single u (1 : ZMod 2) + Finsupp.single v 1,
    fun _ _ => add_comm _ _⟩ e

private def bdry {G : Type} (c : Chain1 G) : G →₀ ZMod 2 :=
  c.sum fun e a => a • bdryEdge e


private def Thin {A G : Type} [Group G] (X : A → G) : Prop :=
  ∃ δ : ℕ, ∀ (a b c : G) (ab : Fin (relDist X a b + 1) → G)
    (ac : Fin (relDist X a c + 1) → G) (bc : Fin (relDist X b c + 1) → G),
    Geod (relDist X) a b ab → Geod (relDist X) a c ac → Geod (relDist X) b c bc →
    ∀ i : Fin (relDist X a b + 1),
      (∃ j : Fin (relDist X a c + 1), relDist X (ab i) (ac j) ≤ δ) ∨
      (∃ j : Fin (relDist X b c + 1), relDist X (ab i) (bc j) ≤ δ)

/-- A closed relative walk is a sum of a linear number of bounded edge cycles. -/
private def LinearCycleFilling {A G : Type} [Group G] (X : A → G) : Prop :=
  ∃ C M : ℕ, 1 ≤ M ∧
    ∀ (g : G) (l : SignedWord A), evalG X l = 1 →
      ∃ cells : List (Cell G), cells.length ≤ C * l.length ∧
        walkChain X g l = (cells.map Prod.fst).sum ∧
        ∀ c ∈ cells,
          bdry c.1 = 0 ∧ c.1.support.card ≤ M ∧
          (∀ u ∈ c.2, ∀ v ∈ c.2, relDist X u v ≤ M) ∧
          (∀ e ∈ c.1.support,
            (∀ v ∈ e, v ∈ c.2) ∧ ∃ u v, e = s(u, v) ∧ relDist X u v ≤ 1)
lemma relDist_nonempty {G : Type} [Group G] {A : Type} (X : A → G)
    (hsurj : Function.Surjective (evalG X))
    (x y : G) :
    ({k : ℕ | ∃ l : List ((A) × Bool), l.length = k ∧ x * evalG X l = y}).Nonempty := by
  obtain ⟨l, hl⟩ := hsurj (x⁻¹ * y)
  exact ⟨l.length, l, rfl, by rw [hl, mul_inv_cancel_left]⟩

lemma relDist_exists_word {G : Type} [Group G] {A : Type} (X : A → G)
    (hsurj : Function.Surjective (evalG X))
    (x y : G) :
    ∃ l : List ((A) × Bool), l.length = relDist X x y ∧ x * evalG X l = y :=
  Nat.sInf_mem (relDist_nonempty X hsurj x y)

private theorem word_append {W A : Type} [Group W] (a : A → W)
    (l m : SignedWord A) : word a (l ++ m) = word a l * word a m := by
  simp [word, List.prod_append]

private theorem word_relabel {W V A B : Type} [Group W] [Group V] (a : A → W) (b : B → V)
    (f : W →* V) (e : A → B) (he : ∀ i, b (e i) = f (a i)) (l : SignedWord A) :
    word b (l.map fun (i, sign) => (e i, sign)) = f (word a l) := by
  induction l with
  | nil => simp [word]
  | cons head tail ih =>
    obtain ⟨i, sign⟩ := head
    simp only [word, List.map_cons, List.prod_cons, List.map_map, map_mul] at ih ⊢
    cases sign <;> simp [he, ih]

private theorem word_coprod {M N A B : Type} [Group M] [Group N]
    (a : A → M) (b : B → N) (ha : Function.Surjective (word a))
    (hb : Function.Surjective (word b)) :
    Function.Surjective (word fun s : A ⊕ B => s.elim (fun i => inl (a i)) (fun i => inr (b i))) := by
  intro z
  induction z using Monoid.Coprod.induction_on with
  | inl x =>
    obtain ⟨l, rfl⟩ := ha x
    exact ⟨l.map fun (i, sign) => (Sum.inl i, sign), word_relabel a
      (fun s : A ⊕ B => s.elim (fun i => inl (a i)) (fun i => inr (b i)))
      (inl : M →* Monoid.Coprod M N) Sum.inl (fun _ => rfl) l⟩
  | inr x =>
    obtain ⟨l, rfl⟩ := hb x
    exact ⟨l.map fun (i, sign) => (Sum.inr i, sign), word_relabel b
      (fun s : A ⊕ B => s.elim (fun i => inl (a i)) (fun i => inr (b i)))
      (inr : N →* Monoid.Coprod M N) Sum.inr (fun _ => rfl) l⟩
  | mul x y hx hy =>
    obtain ⟨l, rfl⟩ := hx
    obtain ⟨m, rfl⟩ := hy
    exact ⟨l ++ m, word_append _ l m⟩

private theorem word_id {M : Type} [Group M] : Function.Surjective (word (id : M → M)) := by
  intro z
  exact ⟨[(z, true)], by simp [word]⟩

private theorem word_free {A : Type} : Function.Surjective (word (FreeGroup.of : A → FreeGroup A)) := by
  intro z
  induction z using FreeGroup.induction_on with
  | C1 => exact ⟨[], rfl⟩
  | of i => exact ⟨[(i, true)], by simp [word]⟩
  | inv_of i _ => exact ⟨[(i, false)], by simp [word]⟩
  | mul x y hx hy =>
    obtain ⟨l, rfl⟩ := hx
    obtain ⟨m, rfl⟩ := hy
    exact ⟨l ++ m, word_append _ l m⟩

private theorem triple_word_surjective {G : Type} [Group G] (H : Subgroup G) (x y : G) (m : ℕ) :
    Function.Surjective (word (tripleLetter m H x y)) :=
  word_coprod _ _ (word_coprod _ _ (word_coprod _ _ word_free word_id) word_id) word_id


/-- A relative area bound yields bounded cycle fillings. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] (H : Subgroup G) (x y : G) (m : ℕ) (X : Fin m → G),
    let p := presentation H x y X
    let a := tripleLetter m H x y
    area p a → LinearCycleFilling (p ∘ a)

/-- Bounded cycle fillings give uniformly thin geodesic triangles. -/
def H2 : Prop :=
  ∀ (A G : Type) [Group G] (X : A → G),
    Function.Surjective (evalG X) → LinearCycleFilling X → Thin X

/-- The metric conclusion of Osin 2010, Lemma 4.4. Use piece ratio one over 256
and record the two endpoints of the contiguity arc. -/
def H3 : Prop :=
  ∀ (A G : Type) [Group G] (X : A → G), Function.Surjective (evalG X) → Thin X →
    ∃ ε ρ : ℕ, ∀ r : SignedWord A, SmallCancellation (evalG X) 255 ε ρ r →
      ∀ l, HalfGeodesic (evalG X) l → evalG X l ≠ 1 →
        evalG X l ∈ Subgroup.normalClosure {evalG X r} →
        ∃ (pre front rest s arc rem : SignedWord A) (v : G),
          l = pre ++ front ++ rest ∧ s ∈ cyclicWords r ∧ s = arc ++ rem ∧
          16 * rem.length < s.length ∧
          relDist X (evalG X pre) v ≤ ε ∧
          relDist X (v * evalG X arc) (evalG X pre * evalG X front) ≤ ε

private theorem eval_comp {W G A : Type} [Group W] [Group G] (p : W →* G) (a : A → W)
    (l : SignedWord A) : evalG (p ∘ a) l = p (word a l) := by
  rw [evalG, word, map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  rintro ⟨i, b⟩ _
  cases b <;> simp [evalGLetter]

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1.H1 := by
  intro h₁ h₂ h₃ G inst H x y m X
  dsimp only
  intro ha
  let p := presentation H x y X
  let a := tripleLetter m H x y
  let Y := p ∘ a
  have hsurj : Function.Surjective (evalG Y) := by
    intro g
    obtain ⟨u, hu⟩ := ha.choose_spec.choose_spec.1 g
    obtain ⟨l, hl⟩ := triple_word_surjective H x y m u
    exact ⟨l, (eval_comp p a l).trans (by rw [hl, hu])⟩
  have heval : evalG Y = fun w => p (word a w) := funext (eval_comp p a)
  obtain ⟨ε, ρ, hoverlap⟩ := h₃ _ G Y hsurj (h₂ _ G Y hsurj (h₁ G H x y m X ha))
  refine ⟨255, ε, ρ, ?_⟩
  intro r hr l hl hn hkernel
  change SmallCancellation (fun w => p (word a w)) 255 ε ρ r at hr
  change HalfGeodesic (fun w => p (word a w)) l at hl
  change p (word a l) ≠ 1 at hn
  change p (word a l) ∈ Subgroup.normalClosure {p (word a r)} at hkernel
  rw [← heval] at hr hl
  rw [← eval_comp p a l] at hn hkernel
  rw [← eval_comp p a r] at hkernel
  obtain ⟨pre, front, rest, s, arc, rem, v, he, hs, hsar, hlen, hleft, hright⟩ :=
    hoverlap r hr l hl hn hkernel
  obtain ⟨u, hu, heu⟩ := relDist_exists_word Y hsurj (evalG Y pre) v
  obtain ⟨w, hw, hew⟩ :=
    relDist_exists_word Y hsurj (v * evalG Y arc) (evalG Y pre * evalG Y front)
  change HasOverlap (fun w => p (word a w)) ε r l
  rw [← heval]
  refine ⟨pre, front ++ rest, front, rest ++ pre, s, arc, rem, u, w,
    by simpa [List.append_assoc] using he.symm, List.append_assoc .., hs, hsar,
    by omega, hu.le.trans hleft, hw.le.trans hright, ?_⟩
  apply mul_left_cancel (a := evalG Y pre)
  rw [← mul_assoc, ← mul_assoc, heu, hew]

end

end OMA.R_Kourovka_8_8_kourovka_8_8a_R2_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1
