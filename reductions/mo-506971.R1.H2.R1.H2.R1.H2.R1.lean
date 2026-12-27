import OMAReductions.R_mo_506971_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_506971
open OMA.R_mo_506971_R1_H2_R1 (holds_andF holds_exR)
open private CodeLanguage Presentation Presentation.mk PresentedCode Orbit Atom tag atomHolds
  Slot Slot.mk rebind rebind_holds andF exR
  from OMAReductions.R_mo_506971_R1_H2_R1
open private Arithmetic from OMAReductions.R_mo_506971_R1_H2_R1_H2_R1

namespace OMA.R_mo_506971_R1_H2_R1_H2_R1_H2_R1

private abbrev ProfileLanguage : List ℕ := [1, 2, 3, 2, 2]
private abbrev Full : List ℕ := 3 :: 3 :: 2 :: CodeLanguage

private def join {A B : List ℕ} (U : Relations ℕ A) (V : Relations ℕ B) :
    Relations ℕ (A ++ B) :=
  match A with
  | [] => V
  | _ :: _ => pushRelation (U 0) (join (fun i => U i.succ) V)

private def tupleCode (e : ℕ ≃ ℕ) {n : ℕ} (x : Fin n → ℕ) : ℕ :=
  e (Encodable.encode (List.ofFn (e.symm ∘ x)))

theorem tupleCode_injective (e : ℕ ≃ ℕ) :
    Function.Injective (fun x : Σ n : ℕ, Fin n → ℕ => tupleCode e x.2) := by
  rintro ⟨n, x⟩ ⟨m, y⟩ h
  have he := Encodable.encode_injective (e.injective h)
  have hn : n = m := by simpa using congrArg List.length he
  subst m
  congr 1
  funext i
  apply e.symm.injective
  have hi := congrArg (fun l : List ℕ => l[i.val]?) he
  simpa [Function.comp_def] using hi

theorem tupleCode_surjective (e : ℕ ≃ ℕ) :
    Function.Surjective (fun x : Σ n : ℕ, Fin n → ℕ => tupleCode e x.2) := by
  intro z
  let l := Denumerable.ofNat (List ℕ) (e.symm z)
  refine ⟨⟨l.length, e ∘ l.get⟩, ?_⟩
  simp [tupleCode, Function.comp_def, l, Denumerable.encode_ofNat]

private def prep (e : ℕ ≃ ℕ) (a u v : ℕ) : Prop :=
  ∃ (n : ℕ) (x : Fin n → ℕ), u = tupleCode e x ∧ v = tupleCode e (Fin.cons a x)

private def sameOrbit {L : List ℕ} (e : ℕ ≃ ℕ) (R : Relations ℕ L) (u v : ℕ) : Prop :=
  ∃ (n : ℕ) (x y : Fin n → ℕ), u = tupleCode e x ∧ v = tupleCode e y ∧ Orbit R x y

private def hasFlag {L : List ℕ} (e : ℕ ≃ ℕ) (R : Relations ℕ L) (u t : ℕ) : Prop :=
  ∃ (n : ℕ) (x : Fin n → ℕ) (p : Atom L n),
    u = tupleCode e x ∧ t = e (tag L ⟨n, p⟩) ∧ atomHolds R x p

private def profile {L : List ℕ} (e : ℕ ≃ ℕ) (R : Relations ℕ L) :
    Relations ℕ ProfileLanguage :=
  pushRelation (fun t => t 0 = e 0)
    (pushRelation (fun t => e.symm (t 1) = e.symm (t 0) + 1)
      (pushRelation (fun t => prep e (t 0) (t 1) (t 2))
        (pushRelation (fun t => sameOrbit e R (t 0) (t 1))
          (pushRelation (fun t => hasFlag e R (t 0) (t 1)) (fun i => Fin.elim0 i)))))

private def Matches (U : Relations ℕ ProfileLanguage) (T : Relations ℕ CodeLanguage) : Prop :=
  ∃ l r : ℕ → ℕ,
    Function.Injective l ∧
    (∀ a u, l a ≠ r u) ∧
    (∀ u v, r u = r v ↔ U 3 ![u, v]) ∧
    (∀ w, (∃ a, l a = w) ∨ ∃ u, r u = w) ∧
    (∀ w, T 0 ![w] ↔ ∃ z, U 0 ![z] ∧ l z = w) ∧
    (∀ w v, T 1 ![w, v] ↔ ∃ i j, U 1 ![i, j] ∧ l i = w ∧ l j = v) ∧
    (∀ w, T 2 ![w] ↔ ∃ z, U 0 ![z] ∧ r z = w) ∧
    (∀ w v, T 3 ![w, v] ↔ ∃ a i j, U 2 ![a, i, j] ∧ r i = w ∧ r j = v) ∧
    (∀ w v, T 4 ![w, v] ↔ ∃ i j, U 4 ![i, j] ∧ r i = w ∧ l j = v)

private def Coordinates (e : ℕ ≃ ℕ) (s : (Fin 2 → ℕ) → Prop)
    (a m : (Fin 3 → ℕ) → Prop) : Prop :=
  (∀ x y, s ![x, y] ↔ e.symm y = e.symm x + 1) ∧
  (∀ x y z, a ![x, y, z] ↔ e.symm z = e.symm x + e.symm y) ∧
  (∀ x y z, m ![x, y, z] ↔ e.symm z = e.symm x * e.symm y)

private noncomputable def tupleEquiv (e : ℕ ≃ ℕ) : (Σ n : ℕ, Fin n → ℕ) ≃ ℕ :=
  Equiv.ofBijective _ ⟨tupleCode_injective e, tupleCode_surjective e⟩

private theorem tupleCode_nil (e : ℕ ≃ ℕ) : tupleCode e (Fin.elim0 : Fin 0 → ℕ) = e 0 := by
  simp [tupleCode]

private def render (U : Relations ℕ ProfileLanguage) (l r : ℕ → ℕ) : Relations ℕ CodeLanguage :=
  pushRelation (fun t => ∃ z, U 0 ![z] ∧ l z = t 0)
    (pushRelation (fun t => ∃ i j, U 1 ![i, j] ∧ l i = t 0 ∧ l j = t 1)
      (pushRelation (fun t => ∃ z, U 0 ![z] ∧ r z = t 0)
        (pushRelation (fun t => ∃ a i j, U 2 ![a, i, j] ∧ r i = t 0 ∧ r j = t 1)
          (pushRelation (fun t => ∃ i j, U 4 ![i, j] ∧ r i = t 0 ∧ l j = t 1)
            (fun i => Fin.elim0 i)))))

private theorem matches_iff_render (U : Relations ℕ ProfileLanguage) (T : Relations ℕ CodeLanguage) :
    Matches U T ↔ ∃ l r : ℕ → ℕ,
      Function.Injective l ∧ (∀ a u, l a ≠ r u) ∧
      (∀ u v, r u = r v ↔ U 3 ![u, v]) ∧
      (∀ w, (∃ a, l a = w) ∨ ∃ u, r u = w) ∧ T = render U l r := by
  constructor
  · rintro ⟨l, r, hi, hd, hk, hc, h0, h1, h2, h3, h4⟩
    refine ⟨l, r, hi, hd, hk, hc, ?_⟩
    funext i t
    apply propext
    fin_cases i
    · change Fin 1 → ℕ at t
      have ht : t = ![t 0] := by funext j; fin_cases j; rfl
      conv_lhs => rw [ht]
      exact h0 _
    · change Fin 2 → ℕ at t
      have ht : t = ![t 0, t 1] := by funext j; fin_cases j <;> rfl
      conv_lhs => rw [ht]
      exact h1 _ _
    · change Fin 1 → ℕ at t
      have ht : t = ![t 0] := by funext j; fin_cases j; rfl
      conv_lhs => rw [ht]
      exact h2 _
    · change Fin 2 → ℕ at t
      have ht : t = ![t 0, t 1] := by funext j; fin_cases j <;> rfl
      conv_lhs => rw [ht]
      exact h3 _ _
    · change Fin 2 → ℕ at t
      have ht : t = ![t 0, t 1] := by funext j; fin_cases j <;> rfl
      conv_lhs => rw [ht]
      exact h4 _ _
  · rintro ⟨l, r, hi, hd, hk, hc, rfl⟩
    exact ⟨l, r, hi, hd, hk, hc, fun _ => Iff.rfl, fun _ _ => Iff.rfl,
      fun _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

private theorem render_profile {L : List ℕ} (e : ℕ ≃ ℕ) (R : Relations ℕ L) (l r : ℕ → ℕ) :
    render (profile e R) l r =
      PresentedCode R (l ∘ e) (fun _ x => r (tupleCode e x)) := by
  funext i t
  apply propext
  fin_cases i
  · change Fin 1 → ℕ at t
    change (∃ z, z = e 0 ∧ l z = t 0) ↔ t 0 = l (e 0)
    simp [eq_comm]
  · change Fin 2 → ℕ at t
    change (∃ x y, e.symm y = e.symm x + 1 ∧ l x = t 0 ∧ l y = t 1) ↔
      ∃ n, t 0 = l (e n) ∧ t 1 = l (e (n + 1))
    constructor
    · rintro ⟨x, y, h, hx, hy⟩
      refine ⟨e.symm x, ?_, ?_⟩
      · simpa using hx.symm
      · simpa only [← h, e.apply_symm_apply] using hy.symm
    · rintro ⟨n, hx, hy⟩
      exact ⟨e n, e (n + 1), by simp, hx.symm, hy.symm⟩
  · change Fin 1 → ℕ at t
    change (∃ z, z = e 0 ∧ r z = t 0) ↔ t 0 = r (tupleCode e Fin.elim0)
    simp [tupleCode_nil, eq_comm]
  · change Fin 2 → ℕ at t
    change (∃ a u v, prep e a u v ∧ r u = t 0 ∧ r v = t 1) ↔
      ∃ (n : ℕ) (x : Fin n → ℕ) (a : ℕ),
        t 0 = r (tupleCode e x) ∧ t 1 = r (tupleCode e (Fin.cons a x))
    constructor
    · rintro ⟨a, _, _, ⟨n, x, rfl, rfl⟩, hu, hv⟩
      exact ⟨n, x, a, hu.symm, hv.symm⟩
    · rintro ⟨n, x, a, hu, hv⟩
      exact ⟨a, _, _, ⟨n, x, rfl, rfl⟩, hu.symm, hv.symm⟩
  · change Fin 2 → ℕ at t
    change (∃ u v, hasFlag e R u v ∧ r u = t 0 ∧ l v = t 1) ↔
      ∃ (n : ℕ) (x : Fin n → ℕ) (p : Atom L n),
        t 0 = r (tupleCode e x) ∧ t 1 = l (e (tag L ⟨n, p⟩)) ∧ atomHolds R x p
    constructor
    · rintro ⟨_, _, ⟨n, x, p, rfl, rfl, hp⟩, hu, hv⟩
      exact ⟨n, x, p, hu.symm, hv.symm, hp⟩
    · rintro ⟨n, x, p, hu, hv, hp⟩
      exact ⟨_, _, ⟨n, x, p, rfl, rfl, hp⟩, hu.symm, hv.symm⟩

private theorem code_eq_iff {L : List ℕ} (e : ℕ ≃ ℕ) (R : Relations ℕ L)
    {n m : ℕ} (x : Fin n → ℕ) (y : Fin m → ℕ) :
    sameOrbit e R (tupleCode e x) (tupleCode e y) ↔
      ∃ h : n = m, Orbit R x (y ∘ Fin.cast h) := by
  constructor
  · rintro ⟨k, u, v, hu, hv, ho⟩
    have h₁ : (⟨n, x⟩ : Σ n, Fin n → ℕ) = ⟨k, u⟩ := tupleCode_injective e hu
    have h₂ : (⟨m, y⟩ : Σ n, Fin n → ℕ) = ⟨k, v⟩ := tupleCode_injective e hv
    cases h₁
    cases h₂
    exact ⟨rfl, ho⟩
  · rintro ⟨rfl, h⟩
    exact ⟨n, x, y, rfl, rfl, h⟩

theorem matches_profile {L : List ℕ} (e : ℕ ≃ ℕ) (R : Relations ℕ L)
    (T : Relations ℕ CodeLanguage) :
    Matches (profile e R) T ↔ Nonempty (Presentation R T) := by
  rw [matches_iff_render]
  constructor
  · rintro ⟨l, r, hi, hd, hk, hc, ht⟩
    refine ⟨Presentation.mk (l ∘ e) (fun _ x => r (tupleCode e x))
      (hi.comp e.injective) (fun a n x => hd _ _) ?_ ?_ ?_ ?_⟩
    · intro n m x y h
      exact ((code_eq_iff e R x y).mp ((hk _ _).mp h)).choose
    · intro n x y
      exact (hk _ _).trans ((code_eq_iff e R x y).trans
        ⟨fun ⟨h, hh⟩ => hh, fun h => ⟨rfl, h⟩⟩)
    · intro w
      rcases hc w with ⟨a, ha⟩ | ⟨u, hu⟩
      · exact Or.inl ⟨e.symm a, by simpa using ha⟩
      · obtain ⟨⟨n, x⟩, rfl⟩ := tupleCode_surjective e u
        exact Or.inr ⟨n, x, hu⟩
    · exact ht.trans (render_profile e R l r)
  · rintro ⟨⟨label, rep, hInjective, hDisjoint, hLevel, hKernel, hCovers, hRelations⟩⟩
    let l := label ∘ e.symm
    let r := fun u => let x := (tupleEquiv e).symm u; rep x.1 x.2
    have hl (i : ℕ) : l (e i) = label i := by simp [l]
    have hr (n : ℕ) (x : Fin n → ℕ) : r (tupleCode e x) = rep n x := by
      change (let y := (tupleEquiv e).symm ((tupleEquiv e) ⟨n, x⟩); rep y.1 y.2) = _
      rw [Equiv.symm_apply_apply]
    refine ⟨l, r, hInjective.comp e.symm.injective, ?_, ?_, ?_, ?_⟩
    · intro a u
      obtain ⟨⟨n, x⟩, rfl⟩ := tupleCode_surjective e u
      rw [hr]
      exact hDisjoint _ _ _
    · intro u v
      obtain ⟨⟨n, x⟩, rfl⟩ := tupleCode_surjective e u
      obtain ⟨⟨m, y⟩, rfl⟩ := tupleCode_surjective e v
      change r (tupleCode e x) = r (tupleCode e y) ↔
        sameOrbit e R (tupleCode e x) (tupleCode e y)
      rw [hr, hr, code_eq_iff]
      constructor
      · intro h
        obtain rfl := hLevel _ _ _ _ h
        exact ⟨rfl, (hKernel _ _ _).mp h⟩
      · rintro ⟨rfl, h⟩
        exact (hKernel _ _ _).mpr h
    · intro w
      rcases hCovers w with ⟨a, ha⟩ | ⟨n, x, hx⟩
      · exact Or.inl ⟨e a, (hl a).trans ha⟩
      · exact Or.inr ⟨tupleCode e x, (hr n x).trans hx⟩
    · rw [render_profile, hRelations]
      congr 1
      · exact funext fun i => (hl i).symm
      · exact funext fun n => funext fun x => (hr n x).symm


private def closePrefix {L B : List ℕ} :
    {A : List ℕ} → Formula L 0 (A ++ B) → Formula L 0 B
  | [], f => f
  | _ :: _, f => closePrefix (exR f)

private theorem closePrefix_holds {L A B : List ℕ} (R : Relations ℕ L) (V : Relations ℕ B)
    (f : Formula L 0 (A ++ B)) :
    (closePrefix f).holds R Fin.elim0 V ↔ ∃ U : Relations ℕ A, f.holds R Fin.elim0 (join U V) := by
  induction A with
  | nil => exact ⟨fun h => ⟨fun i => Fin.elim0 i, h⟩, fun ⟨_, h⟩ => h⟩
  | cons a A ih =>
    rw [closePrefix, ih]
    simp only [holds_exR]
    constructor
    · rintro ⟨U, u, h⟩
      exact ⟨pushRelation u U, h⟩
    · rintro ⟨U, h⟩
      exact ⟨fun i => U i.succ, U 0, h⟩

private def slots : ∀ i : Fin (ProfileLanguage ++ CodeLanguage).length,
    Slot (ProfileLanguage ++ Full) ((ProfileLanguage ++ CodeLanguage).get i) :=
  Fin.cases (Slot.mk ⟨0, by decide⟩ rfl) (Fin.cases (Slot.mk ⟨1, by decide⟩ rfl)
    (Fin.cases (Slot.mk ⟨2, by decide⟩ rfl) (Fin.cases (Slot.mk ⟨3, by decide⟩ rfl)
      (Fin.cases (Slot.mk ⟨4, by decide⟩ rfl) (Fin.cases (Slot.mk ⟨8, by decide⟩ rfl)
        (Fin.cases (Slot.mk ⟨9, by decide⟩ rfl) (Fin.cases (Slot.mk ⟨10, by decide⟩ rfl)
          (Fin.cases (Slot.mk ⟨11, by decide⟩ rfl) (Fin.cases (Slot.mk ⟨12, by decide⟩ rfl) (fun i => Fin.elim0 i))))))))))

def H1 : Prop :=
  ∀ L : List ℕ, ∃ p : Formula L 0 (ProfileLanguage ++ Full),
    ∀ (R : Relations ℕ L) (T : Relations ℕ CodeLanguage)
      (s : (Fin 2 → ℕ) → Prop) (a m : (Fin 3 → ℕ) → Prop)
      (e : ℕ ≃ ℕ) (U : Relations ℕ ProfileLanguage),
      Coordinates e s a m →
      (p.holds R Fin.elim0 (join U (pushRelation m (pushRelation a (pushRelation s T)))) ↔
        U = profile e R)

def H2 : Prop :=
  ∃ q : Formula [] 0 (ProfileLanguage ++ CodeLanguage),
    ∀ (U : Relations ℕ ProfileLanguage) (T : Relations ℕ CodeLanguage),
      q.holds (fun i : Fin 0 => Fin.elim0 i) Fin.elim0 (join U T) ↔ Matches U T


theorem main : H1 → H2 → OMA.R_mo_506971_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ L
  obtain ⟨p, hp⟩ := h₁ L
  obtain ⟨q, hq⟩ := h₂
  let q' : Formula L 0 (ProfileLanguage ++ Full) :=
    rebind q (fun i => Fin.elim0 i) slots
  refine ⟨closePrefix (A := ProfileLanguage) (andF p q'), ?_⟩
  intro R T s a m h
  obtain ⟨e, he⟩ := h
  let V : Relations ℕ Full := pushRelation m (pushRelation a (pushRelation s T))
  have hq' (U : Relations ℕ ProfileLanguage) :
      q'.holds R Fin.elim0 (join U V) ↔ Matches U T := by
    refine (rebind_holds (C := []) R (fun i => Fin.elim0 i) q (fun i => Fin.elim0 i) slots Fin.elim0
      (join U T) (join U V) (fun i => Fin.elim0 i) ?_).trans (hq U T)
    intro i x
    fin_cases i <;> exact Iff.rfl
  rw [closePrefix_holds, ← matches_profile e R T]
  simp only [holds_andF]
  constructor
  · rintro ⟨U, hU, hm⟩
    rw [← (hp R T s a m e U he).mp hU]
    exact (hq' U).mp hm
  · intro hm
    exact ⟨profile e R, (hp R T s a m e _ he).mpr rfl, (hq' _).mpr hm⟩

end OMA.R_mo_506971_R1_H2_R1_H2_R1_H2_R1
