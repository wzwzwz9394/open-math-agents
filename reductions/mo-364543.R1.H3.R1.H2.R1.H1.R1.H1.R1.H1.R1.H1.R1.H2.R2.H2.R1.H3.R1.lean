import OMAReductions.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
open OMA.S_mo_364543

namespace OMA.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H3_R1

private noncomputable def projection (d x : E) : ℝ := @inner ℝ E _ d x

open Classical in
private noncomputable def below (S : Finset E) (d : E) (t : ℝ) : Finset E :=
  S.filter fun x => projection d x < t

open Classical in
private noncomputable def above (S : Finset E) (d : E) (t : ℝ) : Finset E :=
  S.filter fun x => t ≤ projection d x

open Classical in
private noncomputable def negativeCrossing (S : Finset E) (w : E → E → ℝ) (d : E) (t : ℝ) :
    Finset (E × E) :=
  ((below S d t) ×ˢ (above S d t)).filter fun p => w p.1 p.2 < 0

private def balanced (S : Finset E) (w : E → E → ℝ) : Prop :=
  ∀ x ∈ S, ∑ y ∈ S, w y x • direction y x = 0

private def cutBound (S : Finset E) (w : E → E → ℝ) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ∀ t : ℝ,
    projection (direction u v) u < t → t ≤ projection (direction u v) v →
    w u v ≤ (negativeCrossing S w (direction u v) t).card

open Classical in
private noncomputable def edgeCount (γ : List E) (x y : E) : ℕ :=
  ((γ.zip γ.tail).map fun p => if (p.1 = x ∧ p.2 = y) ∨ (p.1 = y ∧ p.2 = x) then 1 else 0).sum

private def integralHead (a p q s : E) : Prop :=
  ∃ (N : ℕ), 0 < N ∧ ∃ (A P Q Z : Fin 3 → ℤ),
    (∀ j, (A j : ℝ) = (N : ℝ) * a j) ∧
    (∀ j, (P j : ℝ) = (N : ℝ) * p j) ∧
    (∀ j, (Q j : ℝ) = (N : ℝ) * q j) ∧
    (∀ j, (Z j : ℝ) = (N : ℝ) * s j)

open Classical in
private noncomputable def vertexDegree (S : Finset E) (m : E → E → ℕ) (v : E) : ℕ :=
  ∑ u ∈ S.erase v, m u v

open Classical in
private noncomputable def dropsAt (γ : List E) (m : E → E → ℕ) (v : E) : ℕ :=
  ∑ u ∈ γ.toFinset.erase v, if m u v = 0 ∧ 0 < edgeCount γ u v then 1 else 0

open Classical in
private noncomputable def drops (γ : List E) (m : E → E → ℕ) : ℕ :=
  ((γ.zip γ.tail).map fun r => if m r.1 r.2 = 0 then 1 else 0).sum

private noncomputable def stress (γ : List E) (m : E → E → ℕ) : E → E → ℝ :=
  fun u v => (m u v : ℝ) - (edgeCount γ u v : ℝ)

open Classical in
private noncomputable def coneWeight (γ : List E) (m : E → E → ℕ) : ℕ :=
  ∑ x ∈ γ.toFinset, if dropsAt γ m x = 1 then 3 else if dropsAt γ m x = 2 then 4 else 0

private def exposed (γ : List E) (x : E) : Prop :=
  ∃ L : E →ₗ[ℝ] ℝ, ∀ y ∈ γ, y ≠ x → L y < L x


private def strictCutBound (S : Finset E) (w : E → E → ℝ) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ∀ t : ℝ,
    projection (direction u v) u < t → t ≤ projection (direction u v) v →
    0 < w u v → w u v < (negativeCrossing S w (direction u v) t).card

def H1 : Prop :=
  ∀ (γ : List E) (w : E → E → ℝ), IsGeneric γ →
    (∀ x y, w x y = w y x) → (∀ x y, -1 ≤ w x y) →
    balanced γ.toFinset w → strictCutBound γ.toFinset w

private def coneBudget : Prop :=
  ∀ (S : Finset E) (rays : E → List E) (k : E → ℕ) (b : E),
    b ∈ S → k b = 1 → 4 ≤ (rays b).length →
    (∀ v ∈ S, ∀ d ∈ rays v, ‖d‖ = 1 ∧
      ∀ n : E, (∀ u ∈ S, @inner ℝ E _ n u ≤ @inner ℝ E _ n v) →
        0 ≤ @inner ℝ E _ n d) →
    (∀ v ∈ S, 0 < (rays v).length ∧ k v ≤ 2 ∧ ‖(rays v).sum‖ ≤ (k v : ℝ) ∧
      (k v = 1 → 3 ≤ (rays v).length) ∧ (k v = 2 → 4 ≤ (rays v).length)) →
    12 < ∑ v ∈ S, k v

def H2 : Prop := coneBudget

open Classical in
def H3 : Prop :=
  ∀ (γ : List E) (hg : 7 ≤ γ.length) (m : E → E → ℕ) (p q : E),
    let S := γ.toFinset
    let b := γ[0]'(by omega)
    let e := γ[γ.length - 1]'(by omega)
    let x := γ[1]'(by omega)
    let w := stress γ m
    IsRope γ → IsGeneric γ →
    (∀ u v, m u v = m v u) → (∀ u, m u u = 0) →
    p ∈ S → q ∈ S → p ≠ b → q ≠ b → p ≠ e → q ≠ e →
    p ≠ q → p ≠ x → q ≠ x →
    m b e = 2 → m b p = 1 → m b q = 1 → m b x = 0 →
    vertexDegree S m b = 4 → exposed γ b → ¬ exposed γ e →
    6 ≤ vertexDegree S m e → vertexDegree S m e ≤ 2 * drops γ m →
    (∀ v ∈ S, 2 ≤ vertexDegree S m v ∧ vertexDegree S m v % 2 = 0) →
    7 ≤ drops γ m → 1 ≤ m (γ[γ.length - 2]'(by omega)) e →
    (∀ r ∈ γ.zip γ.tail, m r.1 r.2 = 0 →
      4 ≤ vertexDegree S m r.1 ∧ 4 ≤ vertexDegree S m r.2) →
    25 ≤ coneWeight γ m →
    (∀ u ∈ S, ∀ v ∈ S, m u v ≤ drops γ m + 1) →
    balanced S w → strictCutBound S w →
    (2 : ℝ) • direction e b + direction p b + direction q b = direction x b →
    (¬ integralHead (direction e b) (direction p b) (direction q b) (direction x b)) →
    False

open Classical in
private noncomputable def edgeDeg (γ : List E) (z : E) : ℕ :=
  ((γ.zip γ.tail).map fun p => if z = p.1 ∨ z = p.2 then 1 else 0).sum

private lemma mem_of_mem_zip_tail {α : Type*} {l : List α} {p : α × α}
    (hp : p ∈ l.zip l.tail) : p.1 ∈ l ∧ p.2 ∈ l := by
  have h1 := List.of_mem_zip hp
  exact ⟨h1.1, List.mem_of_mem_tail h1.2⟩

private lemma edgeCount_symm (l : List E) (x y : E) : edgeCount l x y = edgeCount l y x := by
  classical
  simp only [edgeCount]
  congr 1
  apply List.map_congr_left
  intro p _
  by_cases h : (p.1 = x ∧ p.2 = y) ∨ (p.1 = y ∧ p.2 = x)
  · have h' : (p.1 = y ∧ p.2 = x) ∨ (p.1 = x ∧ p.2 = y) := h.symm
    simp [h, h']
  · have h' : ¬ ((p.1 = y ∧ p.2 = x) ∨ (p.1 = x ∧ p.2 = y)) := fun hc => h hc.symm
    simp [h, h']

private lemma edgeCount_cons_cons (a b : E) (l : List E) (x y : E) :
    edgeCount (a :: b :: l) x y =
      (if (a = x ∧ b = y) ∨ (a = y ∧ b = x) then 1 else 0) + edgeCount (b :: l) x y := by
  classical
  simp only [edgeCount, List.tail_cons, List.zip_cons_cons, List.map_cons, List.sum_cons]

private lemma edgeCount_eq_zero_of_not_mem {l : List E} {x y : E} (hx : x ∉ l) :
    edgeCount l x y = 0 := by
  classical
  simp only [edgeCount]
  apply List.sum_eq_zero
  intro v hv
  rcases List.mem_map.mp hv with ⟨p, hp, rfl⟩
  have hm := mem_of_mem_zip_tail hp
  have h1 : p.1 ≠ x := fun h => hx (h ▸ hm.1)
  have h2 : p.2 ≠ x := fun h => hx (h ▸ hm.2)
  simp [h1, h2]

private lemma edgeCount_le_one_of_nodup {l : List E} (hnd : l.Nodup) (x y : E) :
    edgeCount l x y ≤ 1 := by
  classical
  induction l with
  | nil => simp [edgeCount]
  | cons a rest ih =>
    cases rest with
    | nil => simp [edgeCount]
    | cons b tl =>
      have hnd1 := List.nodup_cons.mp hnd
      have ha_not : a ∉ b :: tl := hnd1.1
      have hih := ih hnd1.2
      rw [edgeCount_cons_cons]
      by_cases h : (a = x ∧ b = y) ∨ (a = y ∧ b = x)
      · rw [if_pos h]
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [edgeCount_eq_zero_of_not_mem ha_not]
        · rw [edgeCount_symm, edgeCount_eq_zero_of_not_mem ha_not]
      · rw [if_neg h, zero_add]
        exact hih

private lemma edgeCount_pos_iff_mem_zip {l : List E} (x y : E) :
    0 < edgeCount l x y ↔ (x, y) ∈ l.zip l.tail ∨ (y, x) ∈ l.zip l.tail := by
  classical
  constructor
  · intro hpos
    by_contra hnot
    push Not at hnot
    have h0 : edgeCount l x y = 0 := by
      simp only [edgeCount]
      apply List.sum_eq_zero
      intro v hv
      rcases List.mem_map.mp hv with ⟨p, hp, rfl⟩
      have hcond : ¬ ((p.1 = x ∧ p.2 = y) ∨ (p.1 = y ∧ p.2 = x)) := by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · apply hnot.1; cases p; simp only at h1 h2; subst h1; subst h2; exact hp
        · apply hnot.2; cases p; simp only at h1 h2; subst h1; subst h2; exact hp
      simp [hcond]
    omega
  · rintro (h | h)
    · have h1 : (1 : ℕ) ∈ (l.zip l.tail).map (fun p => if (p.1 = x ∧ p.2 = y) ∨ (p.1 = y ∧ p.2 = x) then 1 else 0) :=
        List.mem_map.mpr ⟨(x, y), h, by simp⟩
      have hle := List.le_sum_of_mem h1
      change 1 ≤ edgeCount l x y at hle
      omega
    · have h1 : (1 : ℕ) ∈ (l.zip l.tail).map (fun p => if (p.1 = x ∧ p.2 = y) ∨ (p.1 = y ∧ p.2 = x) then 1 else 0) :=
        List.mem_map.mpr ⟨(y, x), h, by simp⟩
      have hle := List.le_sum_of_mem h1
      change 1 ≤ edgeCount l x y at hle
      omega

private lemma edgeDeg_eq_zero_of_not_mem {l : List E} {z : E} (hz : z ∉ l) :
    edgeDeg l z = 0 := by
  classical
  simp only [edgeDeg]
  apply List.sum_eq_zero
  intro v hv
  rcases List.mem_map.mp hv with ⟨p, hp, rfl⟩
  have hm := mem_of_mem_zip_tail hp
  have h1 : z ≠ p.1 := fun h => hz (h ▸ hm.1)
  have h2 : z ≠ p.2 := fun h => hz (h ▸ hm.2)
  simp [h1, h2]

private lemma edgeDeg_le_one_of_head_nodup {a : E} {tl : List E} (hnd : (a :: tl).Nodup) :
    edgeDeg (a :: tl) a ≤ 1 := by
  classical
  cases tl with
  | nil => simp [edgeDeg]
  | cons b rest =>
    have hnd1 := List.nodup_cons.mp hnd
    have hstep : edgeDeg (a :: b :: rest) a =
        (if a = a ∨ a = b then 1 else 0) + edgeDeg (b :: rest) a := by
      simp [edgeDeg]
    rw [hstep, edgeDeg_eq_zero_of_not_mem hnd1.1]
    simp

private lemma edgeDeg_le_two_of_nodup {l : List E} (hnd : l.Nodup) (z : E) :
    edgeDeg l z ≤ 2 := by
  classical
  induction l with
  | nil => simp [edgeDeg]
  | cons a rest ih =>
    cases rest with
    | nil => simp [edgeDeg]
    | cons b tl =>
      have hnd1 := List.nodup_cons.mp hnd
      have hstep : edgeDeg (a :: b :: tl) z =
          (if z = a ∨ z = b then 1 else 0) + edgeDeg (b :: tl) z := by
        simp [edgeDeg]
      rw [hstep]
      by_cases hza : z = a
      · subst hza
        rw [edgeDeg_eq_zero_of_not_mem hnd1.1]
        simp
      · by_cases hzb : z = b
        · subst hzb
          have h1 := edgeDeg_le_one_of_head_nodup hnd1.2
          simp only [or_true, ↓reduceIte]
          omega
        · simp only [hza, hzb, or_self, ↓reduceIte, zero_add]
          exact ih hnd1.2

private lemma edgeDeg_eq_sum_edgeCount {l : List E} (hl : IsRope l) {S : Finset E}
    (hS : ∀ x ∈ l, x ∈ S) {v : E} (_hv : v ∈ S) :
    edgeDeg l v = ∑ u ∈ S.erase v, edgeCount l u v := by
  classical
  induction l with
  | nil => simp [edgeDeg, edgeCount]
  | cons a rest ih =>
    cases rest with
    | nil => simp [edgeDeg, edgeCount]
    | cons b tl =>
      have hab : a ≠ b := hl 0 (by simp)
      have htl : IsRope (b :: tl) := fun i hi => hl (i + 1) (by simp at hi ⊢; omega)
      have hStl : ∀ x ∈ b :: tl, x ∈ S := fun x hx => hS x (List.mem_cons_of_mem a hx)
      have hih := ih htl hStl
      have hstep : edgeDeg (a :: b :: tl) v = (if v = a ∨ v = b then 1 else 0) + edgeDeg (b :: tl) v := by
        simp [edgeDeg]
      rw [hstep, hih]
      have hsum_step : ∑ u ∈ S.erase v, edgeCount (a :: b :: tl) u v =
          (∑ u ∈ S.erase v, if (a = u ∧ b = v) ∨ (a = v ∧ b = u) then 1 else 0) +
          ∑ u ∈ S.erase v, edgeCount (b :: tl) u v := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro u _
        exact edgeCount_cons_cons a b tl u v
      rw [hsum_step]
      congr 1
      by_cases hva : v = a
      · subst hva
        have hb_mem : b ∈ S.erase v := Finset.mem_erase.mpr ⟨hab.symm, hS b (by simp)⟩
        have hconv : ∑ u ∈ S.erase v, (if (v = u ∧ b = v) ∨ (v = v ∧ b = u) then (1 : ℕ) else 0) =
            ∑ u ∈ S.erase v, if u = b then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro u _
          by_cases hub : u = b
          · subst hub; simp
          · have hbu : b ≠ u := Ne.symm hub
            simp [hub, hbu, hab.symm]
        rw [hconv, Finset.sum_ite_eq']
        simp [hb_mem]
      · by_cases hvb : v = b
        · subst hvb
          have ha_mem : a ∈ S.erase v := Finset.mem_erase.mpr ⟨hab, hS a (by simp)⟩
          have hconv : ∑ u ∈ S.erase v, (if (a = u ∧ v = v) ∨ (a = v ∧ v = u) then (1 : ℕ) else 0) =
              ∑ u ∈ S.erase v, if u = a then 1 else 0 := by
            apply Finset.sum_congr rfl
            intro u _
            by_cases hua : u = a
            · subst hua; simp
            · have hau : a ≠ u := Ne.symm hua
              simp [hua, hau, hab]
          rw [hconv, Finset.sum_ite_eq']
          simp [ha_mem]
        · have hzero : ∑ u ∈ S.erase v, (if (a = u ∧ b = v) ∨ (a = v ∧ b = u) then (1 : ℕ) else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro u _
            have hav : a ≠ v := Ne.symm hva
            have hbv : b ≠ v := Ne.symm hvb
            simp [hav, hbv]
          rw [hzero]
          simp [hva, hvb]

private lemma edgeDeg_getElem_zero_le_one {l : List E} (hnd : l.Nodup) (hpos : 0 < l.length) :
    edgeDeg l (l[0]'hpos) ≤ 1 := by
  cases l with
  | nil => simp at hpos
  | cons a tl => exact edgeDeg_le_one_of_head_nodup hnd

open Classical in
private lemma card_ordered_dropped_eq_two_mul {γ : List E} (hγ : IsRope γ) (hgen : IsGeneric γ)
    (m : E → E → ℕ) (hm : ∀ u v, m u v = m v u) :
    let S := γ.toFinset
    (∑ x ∈ S, ∑ u ∈ S.erase x, if m u x = 0 ∧ 0 < edgeCount γ u x then 1 else 0) =
      2 * drops γ m := by
  classical
  dsimp only
  set S := γ.toFinset
  have haux : ∀ (l : List E), IsRope l → l.Nodup → (∀ z ∈ l, z ∈ S) →
      (∑ x ∈ S, ∑ u ∈ S.erase x, if m u x = 0 ∧ 0 < edgeCount l u x then 1 else 0) =
        2 * ((l.zip l.tail).map fun p => if m p.1 p.2 = 0 then 1 else 0).sum := by
    intro l hl hnd hsub
    induction l with
    | nil => simp [edgeCount]
    | cons a rest ih =>
      cases rest with
      | nil => simp [edgeCount]
      | cons b tl =>
        have hab : a ≠ b := hl 0 (by simp)
        have hnd1 := List.nodup_cons.mp hnd
        have ha_not : a ∉ b :: tl := hnd1.1
        have htl_rope : IsRope (b :: tl) := fun i hi => hl (i + 1) (by simp at hi ⊢; omega)
        have htl_sub : ∀ z ∈ b :: tl, z ∈ S := fun z hz => hsub z (List.mem_cons_of_mem a hz)
        have hih := ih htl_rope hnd1.2 htl_sub
        have hstep_rhs : ((a :: b :: tl).zip (a :: b :: tl).tail).map
            (fun p => if m p.1 p.2 = 0 then 1 else 0) =
            (if m a b = 0 then 1 else 0) ::
            ((b :: tl).zip (b :: tl).tail).map (fun p => if m p.1 p.2 = 0 then 1 else 0) := by
          simp
        rw [hstep_rhs, List.sum_cons, mul_add, ← hih]
        have hsplit_lhs : ∀ x ∈ S, ∀ u ∈ S.erase x,
            (if m u x = 0 ∧ 0 < edgeCount (a :: b :: tl) u x then (1 : ℕ) else 0) =
            (if m u x = 0 ∧ ((a = u ∧ b = x) ∨ (a = x ∧ b = u)) then 1 else 0) +
            (if m u x = 0 ∧ 0 < edgeCount (b :: tl) u x then 1 else 0) := by
          intro x _ u _
          rw [edgeCount_cons_cons]
          by_cases hpair : (a = u ∧ b = x) ∨ (a = x ∧ b = u)
          · have hrest0 : edgeCount (b :: tl) u x = 0 := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact edgeCount_eq_zero_of_not_mem ha_not
              · rw [edgeCount_symm]; exact edgeCount_eq_zero_of_not_mem ha_not
            rw [if_pos hpair, hrest0]
            by_cases h0 : m u x = 0 <;> simp [h0, hpair]
          · rw [if_neg hpair, zero_add]
            simp [hpair]
        have hsum_add : (∑ x ∈ S, ∑ u ∈ S.erase x,
            if m u x = 0 ∧ 0 < edgeCount (a :: b :: tl) u x then 1 else 0) =
            (∑ x ∈ S, ∑ u ∈ S.erase x,
              if m u x = 0 ∧ ((a = u ∧ b = x) ∨ (a = x ∧ b = u)) then 1 else 0) +
            (∑ x ∈ S, ∑ u ∈ S.erase x,
              if m u x = 0 ∧ 0 < edgeCount (b :: tl) u x then 1 else 0) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro x hx
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro u hu
          exact hsplit_lhs x hx u hu
        rw [hsum_add]
        congr 1
        have haS : a ∈ S := hsub a (by simp)
        have hbS : b ∈ S := hsub b (by simp)
        have hinner : ∀ x ∈ S,
            (∑ u ∈ S.erase x, if m u x = 0 ∧ ((a = u ∧ b = x) ∨ (a = x ∧ b = u)) then 1 else 0) =
            (if x = b ∧ m a b = 0 then 1 else 0) +
            (if x = a ∧ m a b = 0 then 1 else 0) := by
          intro x _
          by_cases hxb : x = b
          · rw [hxb]
            have ha_in : a ∈ S.erase b := Finset.mem_erase.mpr ⟨hab, haS⟩
            rw [Finset.sum_eq_single a]
            · simp [hab.symm]
            · intro u _ hua
              have : ¬ ((a = u ∧ b = b) ∨ (a = b ∧ b = u)) := by
                rintro (⟨h1, _⟩ | ⟨h1, _⟩)
                · exact hua h1.symm
                · exact hab h1
              rw [if_neg (fun h => this h.2)]
            · intro hnm; exact absurd ha_in hnm
          · by_cases hxa : x = a
            · rw [hxa]
              have hb_in : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hbS⟩
              rw [Finset.sum_eq_single b]
              · simp [hab, hm b a]
              · intro u _ hub
                have : ¬ ((a = u ∧ b = a) ∨ (a = a ∧ b = u)) := by
                  rintro (⟨_, h2⟩ | ⟨_, h2⟩)
                  · exact hab h2.symm
                  · exact hub h2.symm
                rw [if_neg (fun h => this h.2)]
              · intro hnm; exact absurd hb_in hnm
            · have h0 : ∑ u ∈ S.erase x,
                  (if m u x = 0 ∧ ((a = u ∧ b = x) ∨ (a = x ∧ b = u)) then 1 else 0) = 0 := by
                apply Finset.sum_eq_zero
                intro u _
                have h1 : b ≠ x := Ne.symm hxb
                have h2 : a ≠ x := Ne.symm hxa
                simp [h1, h2]
              rw [h0]
              simp [hxb, hxa]
        rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
        by_cases h0 : m a b = 0
        · simp [h0, haS, hbS]
        · simp [h0]
  exact haux γ hγ hgen.1 (fun z hz => List.mem_toFinset.mpr hz)

private lemma direction_norm_eq_one {a b : E} (h : a ≠ b) : ‖direction a b‖ = 1 := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr h.symm
  have hpos : 0 < ‖b - a‖ := norm_pos_iff.mpr hne
  simp only [direction, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos]
  exact inv_mul_cancel₀ (ne_of_gt hpos)

private lemma direction_swap (a b : E) : direction b a = -direction a b := by
  simp only [direction]
  rw [← neg_sub b a, norm_neg, smul_neg]


private lemma ray_list_sum {α : Type*} (l : List α) (f : α → List E) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

private lemma drop_budget (budget : coneBudget) (γ : List E) (hg : 7 ≤ γ.length)
    (m : E → E → ℕ) (hrope : IsRope γ) (hgen : IsGeneric γ)
    (hSym : ∀ u v, m u v = m v u)
    (hbx : m (γ[0]'(by omega)) (γ[1]'(by omega)) = 0)
    (hb4 : vertexDegree γ.toFinset m (γ[0]'(by omega)) = 4)
    (hdropDeg : ∀ r ∈ γ.zip γ.tail, m r.1 r.2 = 0 →
      4 ≤ vertexDegree γ.toFinset m r.1 ∧ 4 ≤ vertexDegree γ.toFinset m r.2)
    (hbal : balanced γ.toFinset (stress γ m)) : 7 ≤ drops γ m := by
  classical
  let S := γ.toFinset
  let b := γ[0]'(by omega)
  let x := γ[1]'(by omega)
  let k := dropsAt γ m
  let P (u v : E) := m u v - edgeCount γ u v
  let active := S.filter (fun v => ∃ u ∈ S.erase v, m u v ≠ edgeCount γ u v)
  let rays (v : E) := (S.erase v).toList.flatMap
    (fun u => List.replicate (P u v) (direction u v))
  have hb : b ∈ S := List.mem_toFinset.mpr (List.getElem_mem _)
  have hx : x ∈ S := List.mem_toFinset.mpr (List.getElem_mem _)
  have hxb : x ≠ b := (hrope 0 (by omega)).symm
  have hbx_zip : (b, x) ∈ γ.zip γ.tail := by
    rw [List.mem_iff_getElem]
    refine ⟨0, by simp; omega, ?_⟩
    simp [List.getElem_zip, List.getElem_tail, b, x]
  have hxCount : 0 < edgeCount γ x b := (edgeCount_pos_iff_mem_zip x b).mpr (Or.inr hbx_zip)
  have hxDrop : m x b = 0 := (hSym x b).trans hbx
  have hba : b ∈ active :=
    Finset.mem_filter.mpr ⟨hb, x, Finset.mem_erase.mpr ⟨hxb, hx⟩, by omega⟩
  have hdeg_eq (v : E) (hv : v ∈ S) :
      edgeDeg γ v = ∑ u ∈ S.erase v, edgeCount γ u v :=
    edgeDeg_eq_sum_edgeCount hrope (fun u hu => List.mem_toFinset.mpr hu) hv
  have hk_le (v : E) (hv : v ∈ S) : k v ≤ edgeDeg γ v := by
    rw [hdeg_eq v hv]
    apply Finset.sum_le_sum
    intro u _
    split_ifs with h0
    · exact h0.2
    · exact Nat.zero_le _
  have hkb : k b = 1 := by
    have hlo := Finset.single_le_sum
      (f := fun u => if m u b = 0 ∧ 0 < edgeCount γ u b then (1 : ℕ) else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hxb, hx⟩)
    rw [if_pos ⟨hxDrop, hxCount⟩] at hlo
    have hhi := edgeDeg_getElem_zero_le_one hgen.1 (by omega : 0 < γ.length)
    change 1 ≤ k b at hlo
    change edgeDeg γ b ≤ 1 at hhi
    exact le_antisymm ((hk_le b hb).trans hhi) hlo
  have hlen (v : E) : (rays v).length = ∑ u ∈ S.erase v, P u v := by
    simp [rays, List.length_flatMap, Finset.sum_map_toList]
  have hlen_eq (v : E) (hv : v ∈ S) :
      (rays v).length + edgeDeg γ v = vertexDegree S m v + k v := by
    rw [hlen, hdeg_eq v hv]
    change (∑ u ∈ S.erase v, P u v) + (∑ u ∈ S.erase v, edgeCount γ u v) =
      (∑ u ∈ S.erase v, m u v) +
      (∑ u ∈ S.erase v, if m u v = 0 ∧ 0 < edgeCount γ u v then 1 else 0)
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hc := edgeCount_le_one_of_nodup hgen.1 u v
    dsimp only [P]
    split_ifs <;> omega
  have hcard (v : E) (hv : v ∈ S) : k v ≤ 2 :=
    (hk_le v hv).trans (edgeDeg_le_two_of_nodup hgen.1 v)
  have hlen_b : 4 ≤ (rays b).length := by
    have h := hlen_eq b hb
    have hdeg := edgeDeg_getElem_zero_le_one hgen.1 (by omega : 0 < γ.length)
    change edgeDeg γ b ≤ 1 at hdeg
    change vertexDegree S m b = 4 at hb4
    rw [hb4, hkb] at h
    omega
  have hdrop4 (v : E) (hv : v ∈ S) (hk : 0 < k v) : 4 ≤ vertexDegree S m v := by
    have hx : ∃ u ∈ S.erase v, m u v = 0 ∧ 0 < edgeCount γ u v := by
      by_contra hno
      have hz : k v = 0 := by
        apply Finset.sum_eq_zero
        intro u hu
        exact if_neg (fun h => hno ⟨u, hu, h⟩)
      omega
    obtain ⟨u, _, hu0, hp⟩ := hx
    rcases (edgeCount_pos_iff_mem_zip u v).mp hp with h | h
    · exact (hdropDeg _ h hu0).2
    · exact (hdropDeg _ h ((hSym v u).trans hu0)).1
  have hnorm (v : E) (hv : v ∈ S) : ‖(rays v).sum‖ ≤ (k v : ℝ) := by
    have hr : (rays v).sum = ∑ u ∈ S.erase v, (P u v : ℝ) • direction u v := by
      simp [rays, ray_list_sum, List.sum_replicate, ← Nat.cast_smul_eq_nsmul ℝ, Finset.sum_map_toList]
    let neg (u : E) : ℕ := if m u v = 0 ∧ 0 < edgeCount γ u v then 1 else 0
    have he (u : E) : (P u v : ℝ) - (neg u : ℝ) = stress γ m u v := by
      have hc := edgeCount_le_one_of_nodup hgen.1 u v
      have hz : P u v + edgeCount γ u v = m u v + neg u := by
        dsimp only [P, neg]
        split_ifs <;> omega
      have hr : (P u v : ℝ) + (edgeCount γ u v : ℝ) =
          (m u v : ℝ) + (neg u : ℝ) := by exact_mod_cast hz
      dsimp only [stress]
      linarith
    have hb0 := hbal v hv
    rw [← Finset.sum_erase_add _ _ hv] at hb0
    simp only [direction, sub_self, smul_zero, add_zero] at hb0
    have hvec : (∑ u ∈ S.erase v, (P u v : ℝ) • direction u v) =
        ∑ u ∈ S.erase v, (neg u : ℝ) • direction u v := by
      apply sub_eq_zero.mp
      rw [← Finset.sum_sub_distrib]
      simpa only [← sub_smul, he, direction] using hb0
    rw [hr, hvec]
    calc
      _ ≤ ∑ u ∈ S.erase v, ‖(neg u : ℝ) • direction u v‖ := norm_sum_le _ _
      _ = (k v : ℝ) := by
        change _ = ((∑ u ∈ S.erase v, neg u : ℕ) : ℝ)
        rw [Nat.cast_sum]
        apply Finset.sum_congr rfl
        intro u hu
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
          direction_norm_eq_one (Finset.mem_erase.mp hu).1, mul_one]
  have hlen_pos (v : E) (hv : v ∈ active) : 0 < (rays v).length := by
    obtain ⟨hvS, u, hu, hneq⟩ := Finset.mem_filter.mp hv
    by_cases h : k v = 0
    · have hp : 0 < P u v := by
        have hc := edgeCount_le_one_of_nodup hgen.1 u v
        have hno : ¬ (m u v = 0 ∧ 0 < edgeCount γ u v) := by
          intro hn
          have h' := Finset.single_le_sum
            (f := fun z => if m z v = 0 ∧ 0 < edgeCount γ z v then (1 : ℕ) else 0)
            (fun _ _ => Nat.zero_le _) hu
          rw [if_pos hn] at h'
          change 1 ≤ k v at h'
          omega
        dsimp only [P]
        omega
      rw [hlen v]
      exact hp.trans_le (Finset.single_le_sum (f := fun z => P z v) (fun _ _ => Nat.zero_le _) hu)
    · have hd4 := hdrop4 v hvS (by omega)
      have hs := hlen_eq v hvS
      have hd2 := edgeDeg_le_two_of_nodup hgen.1 v
      omega
  have hsum := budget active rays k b hba hkb hlen_b
    (by
      intro v hv d hd
      simp only [rays, List.mem_flatMap, Finset.mem_toList] at hd
      obtain ⟨u, hu, hd⟩ := hd
      have hp : 0 < P u v := by
        by_contra! hz
        have h0 : P u v = 0 := by omega
        simp [h0] at hd
      have he : direction u v = d := by
        exact ((List.mem_replicate.mp hd).2).symm
      subst d
      have hune := (Finset.mem_erase.mp hu).1
      have hvS := (Finset.mem_filter.mp hv).1
      have hua : u ∈ active := by
        refine Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hu).2, v,
          Finset.mem_erase.mpr ⟨hune.symm, hvS⟩, ?_⟩
        rw [hSym v u, edgeCount_symm γ v u]
        dsimp only [P] at hp
        omega
      refine ⟨direction_norm_eq_one hune, fun n hn => ?_⟩
      have h := hn u hua
      simp only [direction, inner_smul_right, inner_sub_right]
      exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (sub_nonneg.mpr h))
    (by
      intro v hv
      have hvS := (Finset.mem_filter.mp hv).1
      have hs := hlen_eq v hvS
      have hd2 := edgeDeg_le_two_of_nodup hgen.1 v
      refine ⟨hlen_pos v hv, hcard v hvS, hnorm v hvS, ?_, ?_⟩
      · intro hk1
        have h := hdrop4 v hvS (by omega)
        omega
      · intro hk2
        have h := hdrop4 v hvS (by omega)
        omega)
  have hsub : active ⊆ S := Finset.filter_subset _ _
  have hle := Finset.sum_le_sum_of_subset hsub (f := k)
  have hd := card_ordered_dropped_eq_two_mul hrope hgen m hSym
  change (∑ v ∈ S, k v) = 2 * drops γ m at hd
  omega

open Classical in
theorem main : H1 → H2 → H3 → OMA.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1.H3 := by
  intro hcut hbudget hmatrix γ hg m p q
  dsimp only
  intro hrope hgen hsym hdiag hp hq hpb hqb hpe hqe hpq hpx hqx
    hbe hbp hbq hbx hb4 hbexp heexp he6 hemax hall _hdrop htail hdd hcone
    hbound hbal _ hhead hnonintegral
  have hmin : ∀ a b, -1 ≤ stress γ m a b := by
    intro a b
    have hc := edgeCount_le_one_of_nodup hgen.1 a b
    have hcr : (edgeCount γ a b : ℝ) ≤ 1 := by exact_mod_cast hc
    have hm : 0 ≤ (m a b : ℝ) := Nat.cast_nonneg _
    dsimp only [stress]
    linarith
  have hs : ∀ a b, stress γ m a b = stress γ m b a := by
    intro a b
    simp only [stress, hsym a b, edgeCount_symm γ a b]
  have hdrop7 := drop_budget hbudget γ hg m hrope hgen hsym hbx hb4 hdd hbal
  exact hmatrix γ hg m p q hrope hgen hsym hdiag hp hq hpb hqb hpe hqe hpq hpx hqx
    hbe hbp hbq hbx hb4 hbexp heexp he6 hemax hall hdrop7 htail hdd hcone
    hbound hbal (hcut γ (stress γ m) hgen hs hmin hbal) hhead hnonintegral

end OMA.R_mo_364543_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H2_R1_H3_R1
