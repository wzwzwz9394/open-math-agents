import OMAReductions.R_mo_506971_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

section

open OMA.S_mo_506971
open OMA.R_mo_506971_R1_H2_R1 (holds_andF holds_exR)
open private CodeLanguage Presentation Presentation.mk PresentedCode Orbit Atom tag atomHolds
  Slot Slot.mk rebind rebind_holds andF exR
  from OMAReductions.R_mo_506971_R1_H2_R1
open private Arithmetic from OMAReductions.R_mo_506971_R1_H2_R1_H2_R1

namespace OMA.P_mo_506971_R1_H2_R1_H2_R1_H2.PresentationBridge

abbrev ProfileLanguage : List ℕ := [1, 2, 3, 2, 2]
abbrev Full : List ℕ := 3 :: 3 :: 2 :: CodeLanguage

def join {A B : List ℕ} (U : Relations ℕ A) (V : Relations ℕ B) :
    Relations ℕ (A ++ B) :=
  match A with
  | [] => V
  | _ :: _ => pushRelation (U 0) (join (fun i => U i.succ) V)

def tupleCode (e : ℕ ≃ ℕ) {n : ℕ} (x : Fin n → ℕ) : ℕ :=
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

def prep (e : ℕ ≃ ℕ) (a u v : ℕ) : Prop :=
  ∃ (n : ℕ) (x : Fin n → ℕ), u = tupleCode e x ∧ v = tupleCode e (Fin.cons a x)

def sameOrbit {L : List ℕ} (e : ℕ ≃ ℕ) (R : Relations ℕ L) (u v : ℕ) : Prop :=
  ∃ (n : ℕ) (x y : Fin n → ℕ), u = tupleCode e x ∧ v = tupleCode e y ∧ Orbit R x y

def hasFlag {L : List ℕ} (e : ℕ ≃ ℕ) (R : Relations ℕ L) (u t : ℕ) : Prop :=
  ∃ (n : ℕ) (x : Fin n → ℕ) (p : Atom L n),
    u = tupleCode e x ∧ t = e (tag L ⟨n, p⟩) ∧ atomHolds R x p

def profile {L : List ℕ} (e : ℕ ≃ ℕ) (R : Relations ℕ L) :
    Relations ℕ ProfileLanguage :=
  pushRelation (fun t => t 0 = e 0)
    (pushRelation (fun t => e.symm (t 1) = e.symm (t 0) + 1)
      (pushRelation (fun t => prep e (t 0) (t 1) (t 2))
        (pushRelation (fun t => sameOrbit e R (t 0) (t 1))
          (pushRelation (fun t => hasFlag e R (t 0) (t 1)) (fun i => Fin.elim0 i)))))

def Matches (U : Relations ℕ ProfileLanguage) (T : Relations ℕ CodeLanguage) : Prop :=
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

def Coordinates (e : ℕ ≃ ℕ) (s : (Fin 2 → ℕ) → Prop)
    (a m : (Fin 3 → ℕ) → Prop) : Prop :=
  (∀ x y, s ![x, y] ↔ e.symm y = e.symm x + 1) ∧
  (∀ x y z, a ![x, y, z] ↔ e.symm z = e.symm x + e.symm y) ∧
  (∀ x y z, m ![x, y, z] ↔ e.symm z = e.symm x * e.symm y)

noncomputable def tupleEquiv (e : ℕ ≃ ℕ) : (Σ n : ℕ, Fin n → ℕ) ≃ ℕ :=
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

end OMA.P_mo_506971_R1_H2_R1_H2_R1_H2.PresentationBridge

end

section

open OMA.S_mo_506971
open OMA.R_mo_506971_R1_H2_R1 (holds_andF holds_exR)
open private CodeLanguage andF exR from OMAReductions.R_mo_506971_R1_H2_R1
open OMA.P_mo_506971_R1_H2_R1_H2_R1_H2.PresentationBridge (ProfileLanguage Full join tupleCode prep sameOrbit hasFlag profile Coordinates)

namespace OMA.P_mo_506971_R1_H2_R1_H2_R1_H2.ProfileBridge

abbrev A : List ℕ := ProfileLanguage ++ Full
abbrev Reads : List ℕ := 3 :: 2 :: A

def lengthOf (e : ℕ ≃ ℕ) (u n : ℕ) : Prop :=
  ∃ (k : ℕ) (x : Fin k → ℕ), u = tupleCode e x ∧ n = e k

def entry (e : ℕ ≃ ℕ) (u i a : ℕ) : Prop :=
  ∃ (k : ℕ) (x : Fin k → ℕ) (j : Fin k), u = tupleCode e x ∧ i = e j ∧ a = x j

def core (e : ℕ ≃ ℕ) (U : Relations ℕ ProfileLanguage)
    (Len : (Fin 2 → ℕ) → Prop) (At : (Fin 3 → ℕ) → Prop) : Prop :=
  (∀ z, U 0 ![z] ↔ z = e 0) ∧
  (∀ x y, U 1 ![x, y] ↔ e.symm y = e.symm x + 1) ∧
  (∀ a u v, U 2 ![a, u, v] ↔ prep e a u v) ∧
  (∀ u n, Len ![u, n] ↔ lengthOf e u n) ∧
  (∀ u i a, At ![u, i, a] ↔ entry e u i a)

def orbitClause {L : List ℕ} (e : ℕ ≃ ℕ) (R : Relations ℕ L)
    (U : Relations ℕ ProfileLanguage) : Prop :=
  ∀ u v, U 3 ![u, v] ↔ sameOrbit e R u v

def flagClause {L : List ℕ} (e : ℕ ≃ ℕ) (R : Relations ℕ L)
    (U : Relations ℕ ProfileLanguage) : Prop :=
  ∀ u t, U 4 ![u, t] ↔ hasFlag e R u t

def appendFull (U : Relations ℕ ProfileLanguage) (T : Relations ℕ CodeLanguage)
    (s : (Fin 2 → ℕ) → Prop) (a m : (Fin 3 → ℕ) → Prop) : Relations ℕ A :=
  join U (pushRelation m (pushRelation a (pushRelation s T)))

def readEnv (U : Relations ℕ ProfileLanguage) (T : Relations ℕ CodeLanguage)
    (s : (Fin 2 → ℕ) → Prop) (a m : (Fin 3 → ℕ) → Prop)
    (Len : (Fin 2 → ℕ) → Prop) (At : (Fin 3 → ℕ) → Prop) : Relations ℕ Reads :=
  pushRelation At (pushRelation Len (appendFull U T s a m))

private theorem etaOne (t : Fin 1 → ℕ) : t = ![t 0] := by
  funext j
  fin_cases j
  rfl

private theorem etaTwo (t : Fin 2 → ℕ) : t = ![t 0, t 1] := by
  funext j
  fin_cases j <;> rfl

private theorem etaThree (t : Fin 3 → ℕ) : t = ![t 0, t 1, t 2] := by
  funext j
  fin_cases j <;> rfl

private theorem eq_profile {L : List ℕ} (e : ℕ ≃ ℕ) (R : Relations ℕ L)
    (U : Relations ℕ ProfileLanguage) (Len : (Fin 2 → ℕ) → Prop)
    (At : (Fin 3 → ℕ) → Prop) (hc : core e U Len At)
    (ho : orbitClause e R U) (hf : flagClause e R U) : U = profile e R := by
  funext i t
  apply propext
  fin_cases i
  · change Fin 1 → ℕ at t
    conv_lhs => rw [etaOne t]
    exact hc.1 _
  · change Fin 2 → ℕ at t
    conv_lhs => rw [etaTwo t]
    exact hc.2.1 _ _
  · change Fin 3 → ℕ at t
    conv_lhs => rw [etaThree t]
    exact hc.2.2.1 _ _ _
  · change Fin 2 → ℕ at t
    conv_lhs => rw [etaTwo t]
    exact ho _ _
  · change Fin 2 → ℕ at t
    conv_lhs => rw [etaTwo t]
    exact hf _ _

def H1 : Prop :=
  ∀ L : List ℕ, ∃ p : Formula L 0 Reads,
    ∀ (R : Relations ℕ L) (T : Relations ℕ CodeLanguage)
      (s : (Fin 2 → ℕ) → Prop) (a m : (Fin 3 → ℕ) → Prop)
      (e : ℕ ≃ ℕ) (U : Relations ℕ ProfileLanguage) Len At,
      Coordinates e s a m →
      (p.holds R Fin.elim0 (readEnv U T s a m Len At) ↔ core e U Len At)

def H2 : Prop :=
  ∀ L : List ℕ, ∃ p : Formula L 0 Reads,
    ∀ (R : Relations ℕ L) (T : Relations ℕ CodeLanguage)
      (s : (Fin 2 → ℕ) → Prop) (a m : (Fin 3 → ℕ) → Prop)
      (e : ℕ ≃ ℕ) (U : Relations ℕ ProfileLanguage) Len At,
      Coordinates e s a m → core e U Len At →
      (p.holds R Fin.elim0 (readEnv U T s a m Len At) ↔ orbitClause e R U)

def H3 : Prop :=
  ∀ L : List ℕ, ∃ p : Formula L 0 Reads,
    ∀ (R : Relations ℕ L) (T : Relations ℕ CodeLanguage)
      (s : (Fin 2 → ℕ) → Prop) (a m : (Fin 3 → ℕ) → Prop)
      (e : ℕ ≃ ℕ) (U : Relations ℕ ProfileLanguage) Len At,
      Coordinates e s a m → core e U Len At →
      (p.holds R Fin.elim0 (readEnv U T s a m Len At) ↔ flagClause e R U)

theorem main : H1 → H2 → H3 → OMA.P_mo_506971_R1_H2_R1_H2_R1_H2.PresentationBridge.H1 := by
  intro h₁ h₂ h₃ L
  obtain ⟨p, hp⟩ := h₁ L
  obtain ⟨q, hq⟩ := h₂ L
  obtain ⟨f, hf⟩ := h₃ L
  refine ⟨exR (exR (andF p (andF q f))), ?_⟩
  intro R T s a m e U he
  simp only [holds_exR, holds_andF]
  constructor
  · rintro ⟨Len, At, hp', hq', hf'⟩
    have hc := (hp R T s a m e U Len At he).mp hp'
    exact eq_profile e R U Len At hc
      ((hq R T s a m e U Len At he hc).mp hq')
      ((hf R T s a m e U Len At he hc).mp hf')
  · rintro rfl
    let Len : (Fin 2 → ℕ) → Prop := fun t => lengthOf e (t 0) (t 1)
    let At : (Fin 3 → ℕ) → Prop := fun t => entry e (t 0) (t 1) (t 2)
    have hc : core e (profile e R) Len At :=
      ⟨fun _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ _ => Iff.rfl,
        fun _ _ _ => Iff.rfl⟩
    exact ⟨Len, At, (hp R T s a m e _ Len At he).mpr hc,
      (hq R T s a m e _ Len At he hc).mpr (fun _ _ => Iff.rfl),
      (hf R T s a m e _ Len At he hc).mpr (fun _ _ => Iff.rfl)⟩

end OMA.P_mo_506971_R1_H2_R1_H2_R1_H2.ProfileBridge

end

section

open OMA.S_mo_506971
open OMA.R_mo_506971_R1_H2_R1 (holds_andF holds_notF holds_exR)
open private CodeLanguage andF notF exR from OMAReductions.R_mo_506971_R1_H2_R1
open OMA.P_mo_506971_R1_H2_R1_H2_R1_H2.PresentationBridge (ProfileLanguage Matches join)

namespace OMA.P_mo_506971_R1_H2_R1_H2_R1_H2.PresentationCertificate

private abbrev Base : List ℕ := ProfileLanguage ++ CodeLanguage
private abbrev Bound : List ℕ := [2, 2, 1, 2, 3, 2, 2, 1, 2, 1, 2, 2]
private abbrev empty : Relations ℕ [] := fun i => Fin.elim0 i
private abbrev env (U : Relations ℕ ProfileLanguage) (T : Relations ℕ CodeLanguage)
    (F G : (Fin 2 → ℕ) → Prop) : Relations ℕ Bound :=
  pushRelation G (pushRelation F (join U T))

private def exI {L A : List ℕ} {n : ℕ} (f : Formula L (n + 1) A) : Formula L n A :=
  notF (.allIndividuals (notF f))

private theorem holds_exI {L A : List ℕ} {n : ℕ} (R : Relations ℕ L) (v : Fin n → ℕ)
    (rs : Relations ℕ A) (f : Formula L (n + 1) A) :
    (exI f).holds R v rs ↔ ∃ x, f.holds R (Fin.cons x v) rs := by
  classical
  change (¬ ∀ x, ¬ f.holds R (Fin.cons x v) rs) ↔ _
  simp only [not_forall, not_not]

private def iffF {L A : List ℕ} {n : ℕ} (f g : Formula L n A) : Formula L n A :=
  andF (.implies f g) (.implies g f)

private theorem holds_iffF {L A : List ℕ} {n : ℕ} (R : Relations ℕ L) (v : Fin n → ℕ)
    (rs : Relations ℕ A) (f g : Formula L n A) :
    (iffF f g).holds R v rs ↔ (f.holds R v rs ↔ g.holds R v rs) := by
  rw [iffF, holds_andF]
  exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₁, h₂⟩, fun h => ⟨h.mp, h.mpr⟩⟩

private def orF {L A : List ℕ} {n : ℕ} (f g : Formula L n A) : Formula L n A :=
  .implies (notF f) g

private theorem holds_orF {L A : List ℕ} {n : ℕ} (R : Relations ℕ L) (v : Fin n → ℕ)
    (rs : Relations ℕ A) (f g : Formula L n A) :
    (orF f g).holds R v rs ↔ f.holds R v rs ∨ g.holds R v rs := by
  classical
  change (¬ f.holds R v rs → g.holds R v rs) ↔ _
  tauto

private theorem pushAt0 {A : List ℕ} {a : ℕ}
    (p : (Fin a → ℕ) → Prop) (rs : Relations ℕ A) (t : Fin a → ℕ) :
    pushRelation p rs 0 t = p t := rfl

private theorem pushAtSucc {A : List ℕ} {a : ℕ}
    (p : (Fin a → ℕ) → Prop) (rs : Relations ℕ A) (i : Fin A.length)
    (t : Fin (A.get i) → ℕ) : pushRelation p rs i.succ t = rs i t := rfl

private theorem applyVec1 {X Y : Type} (f : X → Y) (x : X) :
    f ∘ ![x] = ![f x] := by
  funext i
  fin_cases i
  rfl

private theorem applyVec2 {X Y : Type} (f : X → Y) (x y : X) :
    f ∘ ![x, y] = ![f x, f y] := by
  funext i
  fin_cases i <;> rfl

private theorem applyVec3 {X Y : Type} (f : X → Y) (x y z : X) :
    f ∘ ![x, y, z] = ![f x, f y, f z] := by
  funext i
  fin_cases i <;> rfl

private def b1 {L A : List ℕ} {n : ℕ} (i : Fin A.length) (h : A.get i = 1)
    (x : Fin n) : Formula L n A :=
  .boundRelation i (![x] ∘ Fin.cast h)

private def b2 {L A : List ℕ} {n : ℕ} (i : Fin A.length) (h : A.get i = 2)
    (x y : Fin n) : Formula L n A :=
  .boundRelation i (![x, y] ∘ Fin.cast h)

private def b3 {L A : List ℕ} {n : ℕ} (i : Fin A.length) (h : A.get i = 3)
    (x y z : Fin n) : Formula L n A :=
  .boundRelation i (![x, y, z] ∘ Fin.cast h)

private theorem holds_b1 {L A : List ℕ} {n : ℕ} (R : Relations ℕ L) (v : Fin n → ℕ)
    (rs : Relations ℕ A) (i : Fin A.length) (h : A.get i = 1) (x : Fin n) :
    (b1 i h x).holds R v rs ↔ rs i (![v x] ∘ Fin.cast h) := by
  change rs i (v ∘ (![x] ∘ Fin.cast h)) ↔ _
  rw [← Function.comp_assoc, applyVec1]

private theorem holds_b2 {L A : List ℕ} {n : ℕ} (R : Relations ℕ L) (v : Fin n → ℕ)
    (rs : Relations ℕ A) (i : Fin A.length) (h : A.get i = 2) (x y : Fin n) :
    (b2 i h x y).holds R v rs ↔ rs i (![v x, v y] ∘ Fin.cast h) := by
  change rs i (v ∘ (![x, y] ∘ Fin.cast h)) ↔ _
  rw [← Function.comp_assoc, applyVec2]

private theorem holds_b3 {L A : List ℕ} {n : ℕ} (R : Relations ℕ L) (v : Fin n → ℕ)
    (rs : Relations ℕ A) (i : Fin A.length) (h : A.get i = 3) (x y z : Fin n) :
    (b3 i h x y z).holds R v rs ↔ rs i (![v x, v y, v z] ∘ Fin.cast h) := by
  change rs i (v ∘ (![x, y, z] ∘ Fin.cast h)) ↔ _
  rw [← Function.comp_assoc, applyVec3]

private def labelTotal : Formula [] 0 Bound :=
  .allIndividuals (exI (b2 (Fin.succ 0) rfl (Fin.succ 0) 0))

private theorem holds_labelTotal (U : Relations ℕ ProfileLanguage) (T : Relations ℕ CodeLanguage)
    (F G : (Fin 2 → ℕ) → Prop) :
    labelTotal.holds empty Fin.elim0 (env U T F G) ↔
      (∀ a : ℕ, (∃ u : ℕ, (F ![a, u]))) := by
  simp only [labelTotal, holds_exI, holds_orF, holds_iffF, holds_andF, holds_notF,
    Formula.holds, holds_b1, holds_b2, holds_b3, Fin.cast_refl, Function.comp_id, env, join,
    pushAt0, pushAtSucc, Fin.cons_zero, Fin.cons_succ] <;> rfl

private def repTotal : Formula [] 0 Bound :=
  .allIndividuals (exI (b2 0 rfl (Fin.succ 0) 0))

private theorem holds_repTotal (U : Relations ℕ ProfileLanguage) (T : Relations ℕ CodeLanguage)
    (F G : (Fin 2 → ℕ) → Prop) :
    repTotal.holds empty Fin.elim0 (env U T F G) ↔
      (∀ a : ℕ, (∃ u : ℕ, (G ![a, u]))) := by
  simp only [repTotal, holds_exI, holds_orF, holds_iffF, holds_andF, holds_notF,
    Formula.holds, holds_b1, holds_b2, holds_b3, Fin.cast_refl, Function.comp_id, env, join,
    pushAt0, pushAtSucc, Fin.cons_zero, Fin.cons_succ] <;> rfl

private def labelFunction : Formula [] 0 Bound :=
  .allIndividuals (.allIndividuals (.allIndividuals (.implies (b2 (Fin.succ 0) rfl (Fin.succ (Fin.succ 0)) (Fin.succ 0)) (.implies (b2 (Fin.succ 0) rfl (Fin.succ (Fin.succ 0)) 0) (.equal (Fin.succ 0) 0)))))

private theorem holds_labelFunction (U : Relations ℕ ProfileLanguage) (T : Relations ℕ CodeLanguage)
    (F G : (Fin 2 → ℕ) → Prop) :
    labelFunction.holds empty Fin.elim0 (env U T F G) ↔
      (∀ a u v : ℕ, ((F ![a, u]) → ((F ![a, v]) → (u = v)))) := by
  simp only [labelFunction, holds_exI, holds_orF, holds_iffF, holds_andF, holds_notF,
    Formula.holds, holds_b1, holds_b2, holds_b3, Fin.cast_refl, Function.comp_id, env, join,
    pushAt0, pushAtSucc, Fin.cons_zero, Fin.cons_succ] <;> rfl

private def repFunction : Formula [] 0 Bound :=
  .allIndividuals (.allIndividuals (.allIndividuals (.implies (b2 0 rfl (Fin.succ (Fin.succ 0)) (Fin.succ 0)) (.implies (b2 0 rfl (Fin.succ (Fin.succ 0)) 0) (.equal (Fin.succ 0) 0)))))

private theorem holds_repFunction (U : Relations ℕ ProfileLanguage) (T : Relations ℕ CodeLanguage)
    (F G : (Fin 2 → ℕ) → Prop) :
    repFunction.holds empty Fin.elim0 (env U T F G) ↔
      (∀ a u v : ℕ, ((G ![a, u]) → ((G ![a, v]) → (u = v)))) := by
  simp only [repFunction, holds_exI, holds_orF, holds_iffF, holds_andF, holds_notF,
    Formula.holds, holds_b1, holds_b2, holds_b3, Fin.cast_refl, Function.comp_id, env, join,
    pushAt0, pushAtSucc, Fin.cons_zero, Fin.cons_succ] <;> rfl

private def labelInjective : Formula [] 0 Bound :=
  .allIndividuals (.allIndividuals (.allIndividuals (.implies (b2 (Fin.succ 0) rfl (Fin.succ (Fin.succ 0)) 0) (.implies (b2 (Fin.succ 0) rfl (Fin.succ 0) 0) (.equal (Fin.succ (Fin.succ 0)) (Fin.succ 0))))))

private theorem holds_labelInjective (U : Relations ℕ ProfileLanguage) (T : Relations ℕ CodeLanguage)
    (F G : (Fin 2 → ℕ) → Prop) :
    labelInjective.holds empty Fin.elim0 (env U T F G) ↔
      (∀ a b w : ℕ, ((F ![a, w]) → ((F ![b, w]) → (a = b)))) := by
  simp only [labelInjective, holds_exI, holds_orF, holds_iffF, holds_andF, holds_notF,
    Formula.holds, holds_b1, holds_b2, holds_b3, Fin.cast_refl, Function.comp_id, env, join,
    pushAt0, pushAtSucc, Fin.cons_zero, Fin.cons_succ] <;> rfl

private def disjointImages : Formula [] 0 Bound :=
  .allIndividuals (.allIndividuals (.allIndividuals (.implies (b2 (Fin.succ 0) rfl (Fin.succ (Fin.succ 0)) 0) (notF (b2 0 rfl (Fin.succ 0) 0)))))

private theorem holds_disjointImages (U : Relations ℕ ProfileLanguage) (T : Relations ℕ CodeLanguage)
    (F G : (Fin 2 → ℕ) → Prop) :
    disjointImages.holds empty Fin.elim0 (env U T F G) ↔
      (∀ a b w : ℕ, ((F ![a, w]) → (¬ (G ![b, w])))) := by
  simp only [disjointImages, holds_exI, holds_orF, holds_iffF, holds_andF, holds_notF,
    Formula.holds, holds_b1, holds_b2, holds_b3, Fin.cast_refl, Function.comp_id, env, join,
    pushAt0, pushAtSucc, Fin.cons_zero, Fin.cons_succ] <;> rfl

private def repKernel : Formula [] 0 Bound :=
  .allIndividuals (.allIndividuals (.allIndividuals (.allIndividuals (.implies (b2 0 rfl (Fin.succ (Fin.succ (Fin.succ 0))) (Fin.succ 0)) (.implies (b2 0 rfl (Fin.succ (Fin.succ 0)) 0) (iffF (.equal (Fin.succ 0) 0) (b2 (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))))) rfl (Fin.succ (Fin.succ (Fin.succ 0))) (Fin.succ (Fin.succ 0)))))))))

private theorem holds_repKernel (U : Relations ℕ ProfileLanguage) (T : Relations ℕ CodeLanguage)
    (F G : (Fin 2 → ℕ) → Prop) :
    repKernel.holds empty Fin.elim0 (env U T F G) ↔
      (∀ a b u v : ℕ, ((G ![a, u]) → ((G ![b, v]) → ((u = v) ↔ (U 3 ![a, b]))))) := by
  simp only [repKernel, holds_exI, holds_orF, holds_iffF, holds_andF, holds_notF,
    Formula.holds, holds_b1, holds_b2, holds_b3, Fin.cast_refl, Function.comp_id, env, join,
    pushAt0, pushAtSucc, Fin.cons_zero, Fin.cons_succ] <;> rfl

private def imageCover : Formula [] 0 Bound :=
  .allIndividuals (orF (exI (b2 (Fin.succ 0) rfl 0 (Fin.succ 0))) (exI (b2 0 rfl 0 (Fin.succ 0))))

private theorem holds_imageCover (U : Relations ℕ ProfileLanguage) (T : Relations ℕ CodeLanguage)
    (F G : (Fin 2 → ℕ) → Prop) :
    imageCover.holds empty Fin.elim0 (env U T F G) ↔
      (∀ w : ℕ, ((∃ i : ℕ, (F ![i, w])) ∨ (∃ i : ℕ, (G ![i, w])))) := by
  simp only [imageCover, holds_exI, holds_orF, holds_iffF, holds_andF, holds_notF,
    Formula.holds, holds_b1, holds_b2, holds_b3, Fin.cast_refl, Function.comp_id, env, join,
    pushAt0, pushAtSucc, Fin.cons_zero, Fin.cons_succ] <;> rfl

private def outputZero : Formula [] 0 Bound :=
  .allIndividuals (iffF (b1 (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))))))) rfl 0) (exI (andF (b1 (Fin.succ (Fin.succ 0)) rfl 0) (b2 (Fin.succ 0) rfl 0 (Fin.succ 0)))))

private theorem holds_outputZero (U : Relations ℕ ProfileLanguage) (T : Relations ℕ CodeLanguage)
    (F G : (Fin 2 → ℕ) → Prop) :
    outputZero.holds empty Fin.elim0 (env U T F G) ↔
      (∀ w : ℕ, ((T 0 ![w]) ↔ (∃ z : ℕ, ((U 0 ![z]) ∧ (F ![z, w]))))) := by
  simp only [outputZero, holds_exI, holds_orF, holds_iffF, holds_andF, holds_notF,
    Formula.holds, holds_b1, holds_b2, holds_b3, Fin.cast_refl, Function.comp_id, env, join,
    pushAt0, pushAtSucc, Fin.cons_zero, Fin.cons_succ] <;> rfl

private def outputSucc : Formula [] 0 Bound :=
  .allIndividuals (.allIndividuals (iffF (b2 (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0)))))))) rfl (Fin.succ 0) 0) (exI (exI (andF (b2 (Fin.succ (Fin.succ (Fin.succ 0))) rfl (Fin.succ 0) 0) (andF (b2 (Fin.succ 0) rfl (Fin.succ 0) (Fin.succ (Fin.succ (Fin.succ 0)))) (b2 (Fin.succ 0) rfl 0 (Fin.succ (Fin.succ 0)))))))))

private theorem holds_outputSucc (U : Relations ℕ ProfileLanguage) (T : Relations ℕ CodeLanguage)
    (F G : (Fin 2 → ℕ) → Prop) :
    outputSucc.holds empty Fin.elim0 (env U T F G) ↔
      (∀ w v : ℕ, ((T 1 ![w, v]) ↔ (∃ i j : ℕ, ((U 1 ![i, j]) ∧ ((F ![i, w]) ∧ (F ![j, v])))))) := by
  simp only [outputSucc, holds_exI, holds_orF, holds_iffF, holds_andF, holds_notF,
    Formula.holds, holds_b1, holds_b2, holds_b3, Fin.cast_refl, Function.comp_id, env, join,
    pushAt0, pushAtSucc, Fin.cons_zero, Fin.cons_succ] <;> rfl

private def outputNil : Formula [] 0 Bound :=
  .allIndividuals (iffF (b1 (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))))))))) rfl 0) (exI (andF (b1 (Fin.succ (Fin.succ 0)) rfl 0) (b2 0 rfl 0 (Fin.succ 0)))))

private theorem holds_outputNil (U : Relations ℕ ProfileLanguage) (T : Relations ℕ CodeLanguage)
    (F G : (Fin 2 → ℕ) → Prop) :
    outputNil.holds empty Fin.elim0 (env U T F G) ↔
      (∀ w : ℕ, ((T 2 ![w]) ↔ (∃ z : ℕ, ((U 0 ![z]) ∧ (G ![z, w]))))) := by
  simp only [outputNil, holds_exI, holds_orF, holds_iffF, holds_andF, holds_notF,
    Formula.holds, holds_b1, holds_b2, holds_b3, Fin.cast_refl, Function.comp_id, env, join,
    pushAt0, pushAtSucc, Fin.cons_zero, Fin.cons_succ] <;> rfl

private def outputCons : Formula [] 0 Bound :=
  .allIndividuals (.allIndividuals (iffF (b2 (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0)))))))))) rfl (Fin.succ 0) 0) (exI (exI (exI (andF (b3 (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0)))) rfl (Fin.succ (Fin.succ 0)) (Fin.succ 0) 0) (andF (b2 0 rfl (Fin.succ 0) (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))))) (b2 0 rfl 0 (Fin.succ (Fin.succ (Fin.succ 0)))))))))))

private theorem holds_outputCons (U : Relations ℕ ProfileLanguage) (T : Relations ℕ CodeLanguage)
    (F G : (Fin 2 → ℕ) → Prop) :
    outputCons.holds empty Fin.elim0 (env U T F G) ↔
      (∀ w v : ℕ, ((T 3 ![w, v]) ↔ (∃ a i j : ℕ, ((U 2 ![a, i, j]) ∧ ((G ![i, w]) ∧ (G ![j, v])))))) := by
  simp only [outputCons, holds_exI, holds_orF, holds_iffF, holds_andF, holds_notF,
    Formula.holds, holds_b1, holds_b2, holds_b3, Fin.cast_refl, Function.comp_id, env, join,
    pushAt0, pushAtSucc, Fin.cons_zero, Fin.cons_succ] <;> rfl

private def outputFlag : Formula [] 0 Bound :=
  .allIndividuals (.allIndividuals (iffF (b2 (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))))))))))) rfl (Fin.succ 0) 0) (exI (exI (andF (b2 (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0)))))) rfl (Fin.succ 0) 0) (andF (b2 0 rfl (Fin.succ 0) (Fin.succ (Fin.succ (Fin.succ 0)))) (b2 (Fin.succ 0) rfl 0 (Fin.succ (Fin.succ 0)))))))))

private theorem holds_outputFlag (U : Relations ℕ ProfileLanguage) (T : Relations ℕ CodeLanguage)
    (F G : (Fin 2 → ℕ) → Prop) :
    outputFlag.holds empty Fin.elim0 (env U T F G) ↔
      (∀ w v : ℕ, ((T 4 ![w, v]) ↔ (∃ i j : ℕ, ((U 4 ![i, j]) ∧ ((G ![i, w]) ∧ (F ![j, v])))))) := by
  simp only [outputFlag, holds_exI, holds_orF, holds_iffF, holds_andF, holds_notF,
    Formula.holds, holds_b1, holds_b2, holds_b3, Fin.cast_refl, Function.comp_id, env, join,
    pushAt0, pushAtSucc, Fin.cons_zero, Fin.cons_succ] <;> rfl

private def checks : Formula [] 0 Bound :=
  andF labelTotal (andF repTotal (andF labelFunction (andF repFunction (andF labelInjective (andF disjointImages (andF repKernel (andF imageCover (andF outputZero (andF outputSucc (andF outputNil (andF outputCons (outputFlag))))))))))))

private def Graph (U : Relations ℕ ProfileLanguage) (T : Relations ℕ CodeLanguage)
    (F G : (Fin 2 → ℕ) → Prop) : Prop :=
  (∀ a : ℕ, (∃ u : ℕ, (F ![a, u]))) ∧
    (∀ a : ℕ, (∃ u : ℕ, (G ![a, u]))) ∧
    (∀ a u v : ℕ, ((F ![a, u]) → ((F ![a, v]) → (u = v)))) ∧
    (∀ a u v : ℕ, ((G ![a, u]) → ((G ![a, v]) → (u = v)))) ∧
    (∀ a b w : ℕ, ((F ![a, w]) → ((F ![b, w]) → (a = b)))) ∧
    (∀ a b w : ℕ, ((F ![a, w]) → (¬ (G ![b, w])))) ∧
    (∀ a b u v : ℕ, ((G ![a, u]) → ((G ![b, v]) → ((u = v) ↔ (U 3 ![a, b]))))) ∧
    (∀ w : ℕ, ((∃ i : ℕ, (F ![i, w])) ∨ (∃ i : ℕ, (G ![i, w])))) ∧
    (∀ w : ℕ, ((T 0 ![w]) ↔ (∃ z : ℕ, ((U 0 ![z]) ∧ (F ![z, w]))))) ∧
    (∀ w v : ℕ, ((T 1 ![w, v]) ↔ (∃ i j : ℕ, ((U 1 ![i, j]) ∧ ((F ![i, w]) ∧ (F ![j, v])))))) ∧
    (∀ w : ℕ, ((T 2 ![w]) ↔ (∃ z : ℕ, ((U 0 ![z]) ∧ (G ![z, w]))))) ∧
    (∀ w v : ℕ, ((T 3 ![w, v]) ↔ (∃ a i j : ℕ, ((U 2 ![a, i, j]) ∧ ((G ![i, w]) ∧ (G ![j, v])))))) ∧
    (∀ w v : ℕ, ((T 4 ![w, v]) ↔ (∃ i j : ℕ, ((U 4 ![i, j]) ∧ ((G ![i, w]) ∧ (F ![j, v]))))))

private theorem holds_checks (U : Relations ℕ ProfileLanguage) (T : Relations ℕ CodeLanguage)
    (F G : (Fin 2 → ℕ) → Prop) :
    checks.holds empty Fin.elim0 (env U T F G) ↔ Graph U T F G := by
  simp only [checks, Graph, holds_andF,
    holds_labelTotal, holds_repTotal, holds_labelFunction, holds_repFunction, holds_labelInjective, holds_disjointImages, holds_repKernel, holds_imageCover, holds_outputZero, holds_outputSucc, holds_outputNil, holds_outputCons, holds_outputFlag]

private def graph (l : ℕ → ℕ) (t : Fin 2 → ℕ) : Prop := l (t 0) = t 1

private theorem graph_matches (U : Relations ℕ ProfileLanguage) (T : Relations ℕ CodeLanguage)
    (l r : ℕ → ℕ) :
    Graph U T (graph l) (graph r) ↔
      Function.Injective l ∧
      (∀ a u, l a ≠ r u) ∧
      (∀ u v, r u = r v ↔ U 3 ![u, v]) ∧
      (∀ w, (∃ a, l a = w) ∨ ∃ u, r u = w) ∧
      (∀ w, T 0 ![w] ↔ ∃ z, U 0 ![z] ∧ l z = w) ∧
      (∀ w v, T 1 ![w, v] ↔ ∃ i j, U 1 ![i, j] ∧ l i = w ∧ l j = v) ∧
      (∀ w, T 2 ![w] ↔ ∃ z, U 0 ![z] ∧ r z = w) ∧
      (∀ w v, T 3 ![w, v] ↔ ∃ a i j, U 2 ![a, i, j] ∧ r i = w ∧ r j = v) ∧
      (∀ w v, T 4 ![w, v] ↔ ∃ i j, U 4 ![i, j] ∧ r i = w ∧ l j = v) := by
  unfold Graph
  simp only [graph, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨_, _, _, _, hi, hd, hk, ht⟩
    exact ⟨fun {_ _} h => hi _ _ _ h rfl, fun _ _ h => hd _ _ _ h rfl,
      fun _ _ => hk _ _ _ _ rfl rfl, ht⟩
  · rintro ⟨hi, hd, hk, ht⟩
    refine ⟨fun a => ⟨l a, rfl⟩, fun a => ⟨r a, rfl⟩,
      fun _ _ _ h₁ h₂ => h₁.symm.trans h₂, fun _ _ _ h₁ h₂ => h₁.symm.trans h₂,
      ?_, ?_, ?_, ht⟩
    · intro a b w h₁ h₂
      exact hi (h₁.trans h₂.symm)
    · intro a b w h₁ h₂
      exact hd a b (h₁.trans h₂.symm)
    · rintro a b _ _ rfl rfl
      exact hk a b

private theorem graph_exists (U : Relations ℕ ProfileLanguage) (T : Relations ℕ CodeLanguage) :
    (∃ F G, Graph U T F G) ↔ Matches U T := by
  constructor
  · rintro ⟨F, G, h⟩
    have hFields := h
    obtain ⟨hF, hG, huF, huG, _⟩ := hFields
    choose l hl using hF
    choose r hr using hG
    have hf : F = graph l := by
      funext t
      have htuple : t = ![t 0, t 1] := by funext i; fin_cases i <;> rfl
      apply propext
      change F t ↔ l (t 0) = t 1
      conv_lhs => rw [htuple]
      exact ⟨fun hh => huF _ _ _ (hl _) hh, fun hh => hh ▸ hl _⟩
    have hg : G = graph r := by
      funext t
      have htuple : t = ![t 0, t 1] := by funext i; fin_cases i <;> rfl
      apply propext
      change G t ↔ r (t 0) = t 1
      conv_lhs => rw [htuple]
      exact ⟨fun hh => huG _ _ _ (hr _) hh, fun hh => hh ▸ hr _⟩
    rw [hf, hg] at h
    exact ⟨l, r, (graph_matches U T l r).mp h⟩
  · rintro ⟨l, r, h⟩
    exact ⟨graph l, graph r, (graph_matches U T l r).mpr h⟩

theorem certificate : OMA.P_mo_506971_R1_H2_R1_H2_R1_H2.PresentationBridge.H2 := by
  refine ⟨exR (exR checks), ?_⟩
  intro U T
  simp only [holds_exR]
  exact (exists_congr fun F => exists_congr fun G => holds_checks U T F G).trans
    (graph_exists U T)

end OMA.P_mo_506971_R1_H2_R1_H2_R1_H2.PresentationCertificate

end

section

open OMA.S_mo_506971
open OMA.R_mo_506971_R1_H2_R1 (holds_andF holds_notF holds_exR)
open private CodeLanguage andF notF exR from OMAReductions.R_mo_506971_R1_H2_R1
open OMA.P_mo_506971_R1_H2_R1_H2_R1_H2.PresentationBridge (ProfileLanguage join tupleCode tupleEquiv prep Coordinates)
open OMA.P_mo_506971_R1_H2_R1_H2_R1_H2.ProfileBridge (Reads core readEnv appendFull lengthOf entry)

namespace OMA.P_mo_506971_R1_H2_R1_H2_R1_H2.TupleCertificate

private abbrev Bound : List ℕ := [3, 2, 1, 2, 3, 2, 2, 3, 3, 2, 1, 2, 1, 2, 2]

private def exI {L A : List ℕ} {n : ℕ} (f : Formula L (n + 1) A) : Formula L n A :=
  notF (.allIndividuals (notF f))

private theorem holds_exI {L A : List ℕ} {n : ℕ} (R : Relations ℕ L) (v : Fin n → ℕ)
    (rs : Relations ℕ A) (f : Formula L (n + 1) A) :
    (exI f).holds R v rs ↔ ∃ x, f.holds R (Fin.cons x v) rs := by
  classical
  change (¬ ∀ x, ¬ f.holds R (Fin.cons x v) rs) ↔ _
  simp only [not_forall, not_not]

private def iffF {L A : List ℕ} {n : ℕ} (f g : Formula L n A) : Formula L n A :=
  andF (.implies f g) (.implies g f)

private theorem holds_iffF {L A : List ℕ} {n : ℕ} (R : Relations ℕ L) (v : Fin n → ℕ)
    (rs : Relations ℕ A) (f g : Formula L n A) :
    (iffF f g).holds R v rs ↔ (f.holds R v rs ↔ g.holds R v rs) := by
  rw [iffF, holds_andF]
  exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₁, h₂⟩, fun h => ⟨h.mp, h.mpr⟩⟩

private def orF {L A : List ℕ} {n : ℕ} (f g : Formula L n A) : Formula L n A :=
  .implies (notF f) g

private theorem holds_orF {L A : List ℕ} {n : ℕ} (R : Relations ℕ L) (v : Fin n → ℕ)
    (rs : Relations ℕ A) (f g : Formula L n A) :
    (orF f g).holds R v rs ↔ f.holds R v rs ∨ g.holds R v rs := by
  classical
  change (¬ f.holds R v rs → g.holds R v rs) ↔ _
  tauto

private theorem pushAt0 {A : List ℕ} {a : ℕ}
    (p : (Fin a → ℕ) → Prop) (rs : Relations ℕ A) (t : Fin a → ℕ) :
    pushRelation p rs 0 t = p t := rfl

private theorem pushAtSucc {A : List ℕ} {a : ℕ}
    (p : (Fin a → ℕ) → Prop) (rs : Relations ℕ A) (i : Fin A.length)
    (t : Fin (A.get i) → ℕ) : pushRelation p rs i.succ t = rs i t := rfl

private theorem applyVec1 {X Y : Type} (f : X → Y) (x : X) :
    f ∘ ![x] = ![f x] := by
  funext i
  fin_cases i
  rfl

private theorem applyVec2 {X Y : Type} (f : X → Y) (x y : X) :
    f ∘ ![x, y] = ![f x, f y] := by
  funext i
  fin_cases i <;> rfl

private theorem applyVec3 {X Y : Type} (f : X → Y) (x y z : X) :
    f ∘ ![x, y, z] = ![f x, f y, f z] := by
  funext i
  fin_cases i <;> rfl

private def b1 {L A : List ℕ} {n : ℕ} (i : Fin A.length) (h : A.get i = 1)
    (x : Fin n) : Formula L n A :=
  .boundRelation i (![x] ∘ Fin.cast h)

private def b2 {L A : List ℕ} {n : ℕ} (i : Fin A.length) (h : A.get i = 2)
    (x y : Fin n) : Formula L n A :=
  .boundRelation i (![x, y] ∘ Fin.cast h)

private def b3 {L A : List ℕ} {n : ℕ} (i : Fin A.length) (h : A.get i = 3)
    (x y z : Fin n) : Formula L n A :=
  .boundRelation i (![x, y, z] ∘ Fin.cast h)

private theorem holds_b1 {L A : List ℕ} {n : ℕ} (R : Relations ℕ L) (v : Fin n → ℕ)
    (rs : Relations ℕ A) (i : Fin A.length) (h : A.get i = 1) (x : Fin n) :
    (b1 i h x).holds R v rs ↔ rs i (![v x] ∘ Fin.cast h) := by
  change rs i (v ∘ (![x] ∘ Fin.cast h)) ↔ _
  rw [← Function.comp_assoc, applyVec1]

private theorem holds_b2 {L A : List ℕ} {n : ℕ} (R : Relations ℕ L) (v : Fin n → ℕ)
    (rs : Relations ℕ A) (i : Fin A.length) (h : A.get i = 2) (x y : Fin n) :
    (b2 i h x y).holds R v rs ↔ rs i (![v x, v y] ∘ Fin.cast h) := by
  change rs i (v ∘ (![x, y] ∘ Fin.cast h)) ↔ _
  rw [← Function.comp_assoc, applyVec2]

private theorem holds_b3 {L A : List ℕ} {n : ℕ} (R : Relations ℕ L) (v : Fin n → ℕ)
    (rs : Relations ℕ A) (i : Fin A.length) (h : A.get i = 3) (x y z : Fin n) :
    (b3 i h x y z).holds R v rs ↔ rs i (![v x, v y, v z] ∘ Fin.cast h) := by
  change rs i (v ∘ (![x, y, z] ∘ Fin.cast h)) ↔ _
  rw [← Function.comp_assoc, applyVec3]

private def zeroCheck {L : List ℕ} : Formula L 0 Bound :=
  .allIndividuals (iffF (b1 (Fin.succ (Fin.succ 0)) rfl 0) (notF (exI (b2 (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))))))))) rfl 0 (Fin.succ 0)))))

private theorem holds_zeroCheck {L : List ℕ} (R : Relations ℕ L) (T : Relations ℕ CodeLanguage)
    (S : (Fin 2 → ℕ) → Prop) (P M : (Fin 3 → ℕ) → Prop)
    (U : Relations ℕ ProfileLanguage) (Len : (Fin 2 → ℕ) → Prop) (At : (Fin 3 → ℕ) → Prop) :
    zeroCheck.holds R Fin.elim0 (readEnv U T S P M Len At) ↔
      (∀ z : ℕ, ((U 0 ![z]) ↔ (¬ (∃ x : ℕ, (S ![x, z]))))) := by
  simp only [zeroCheck, holds_exI, holds_orF, holds_iffF, holds_andF, holds_notF,
    Formula.holds, holds_b1, holds_b2, holds_b3, Fin.cast_refl, Function.comp_id, readEnv, appendFull, join,
    pushAt0, pushAtSucc, Fin.cons_zero, Fin.cons_succ] <;> rfl

private def succCheck {L : List ℕ} : Formula L 0 Bound :=
  .allIndividuals (.allIndividuals (iffF (b2 (Fin.succ (Fin.succ (Fin.succ 0))) rfl (Fin.succ 0) 0) (b2 (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))))))))) rfl (Fin.succ 0) 0)))

private theorem holds_succCheck {L : List ℕ} (R : Relations ℕ L) (T : Relations ℕ CodeLanguage)
    (S : (Fin 2 → ℕ) → Prop) (P M : (Fin 3 → ℕ) → Prop)
    (U : Relations ℕ ProfileLanguage) (Len : (Fin 2 → ℕ) → Prop) (At : (Fin 3 → ℕ) → Prop) :
    succCheck.holds R Fin.elim0 (readEnv U T S P M Len At) ↔
      (∀ x y : ℕ, ((U 1 ![x, y]) ↔ (S ![x, y]))) := by
  simp only [succCheck, holds_exI, holds_orF, holds_iffF, holds_andF, holds_notF,
    Formula.holds, holds_b1, holds_b2, holds_b3, Fin.cast_refl, Function.comp_id, readEnv, appendFull, join,
    pushAt0, pushAtSucc, Fin.cons_zero, Fin.cons_succ] <;> rfl

private def consCheck {L : List ℕ} : Formula L 0 Bound :=
  .allIndividuals (.allIndividuals (.allIndividuals (iffF (b3 (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0)))) rfl (Fin.succ (Fin.succ 0)) (Fin.succ 0) 0) (exI (andF (orF (andF (exI (exI (andF (b2 (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))))))))) rfl (Fin.succ 0) 0) (b3 (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0)))))))) rfl (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))))) 0 (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0)))))))) (exI (andF (b3 (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))))))) rfl (Fin.succ (Fin.succ (Fin.succ 0))) (Fin.succ (Fin.succ (Fin.succ 0))) 0) (b3 (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0)))))))) rfl 0 (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0)))) (Fin.succ 0))))) (andF (notF (exI (exI (andF (b2 (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))))))))) rfl (Fin.succ 0) 0) (b3 (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0)))))))) rfl (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))))) 0 (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))))))))) (exI (exI (andF (b3 (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))))))) rfl (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))))) (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))))) (Fin.succ 0)) (andF (b3 (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0)))))))) rfl (Fin.succ 0) (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))))) 0) (b3 (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0)))))))) rfl 0 (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0)))) (Fin.succ (Fin.succ 0))))))))) (b2 (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))))))))) rfl 0 (Fin.succ 0)))))))

private theorem holds_consCheck {L : List ℕ} (R : Relations ℕ L) (T : Relations ℕ CodeLanguage)
    (S : (Fin 2 → ℕ) → Prop) (P M : (Fin 3 → ℕ) → Prop)
    (U : Relations ℕ ProfileLanguage) (Len : (Fin 2 → ℕ) → Prop) (At : (Fin 3 → ℕ) → Prop) :
    consCheck.holds R Fin.elim0 (readEnv U T S P M Len At) ↔
      (∀ a u v : ℕ, ((U 2 ![a, u, v]) ↔ (∃ c : ℕ, ((((∃ d q : ℕ, ((S ![d, q]) ∧ (P ![a, q, u]))) ∧ (∃ q : ℕ, ((M ![u, u, q]) ∧ (P ![q, a, c])))) ∨ ((¬ (∃ d q : ℕ, ((S ![d, q]) ∧ (P ![a, q, u])))) ∧ (∃ q r : ℕ, ((M ![a, a, q]) ∧ ((P ![q, a, r]) ∧ (P ![r, u, c])))))) ∧ (S ![c, v]))))) := by
  simp only [consCheck, holds_exI, holds_orF, holds_iffF, holds_andF, holds_notF,
    Formula.holds, holds_b1, holds_b2, holds_b3, Fin.cast_refl, Function.comp_id, readEnv, appendFull, join,
    pushAt0, pushAtSucc, Fin.cons_zero, Fin.cons_succ] <;> rfl

private def lenBase {L : List ℕ} : Formula L 0 Bound :=
  .allIndividuals (.allIndividuals (.implies (b1 (Fin.succ (Fin.succ 0)) rfl (Fin.succ 0)) (iffF (b2 (Fin.succ 0) rfl (Fin.succ 0) 0) (.equal 0 (Fin.succ 0)))))

private theorem holds_lenBase {L : List ℕ} (R : Relations ℕ L) (T : Relations ℕ CodeLanguage)
    (S : (Fin 2 → ℕ) → Prop) (P M : (Fin 3 → ℕ) → Prop)
    (U : Relations ℕ ProfileLanguage) (Len : (Fin 2 → ℕ) → Prop) (At : (Fin 3 → ℕ) → Prop) :
    lenBase.holds R Fin.elim0 (readEnv U T S P M Len At) ↔
      (∀ z n : ℕ, ((U 0 ![z]) → ((Len ![z, n]) ↔ (n = z)))) := by
  simp only [lenBase, holds_exI, holds_orF, holds_iffF, holds_andF, holds_notF,
    Formula.holds, holds_b1, holds_b2, holds_b3, Fin.cast_refl, Function.comp_id, readEnv, appendFull, join,
    pushAt0, pushAtSucc, Fin.cons_zero, Fin.cons_succ] <;> rfl

private def atBase {L : List ℕ} : Formula L 0 Bound :=
  .allIndividuals (.allIndividuals (.allIndividuals (.implies (b1 (Fin.succ (Fin.succ 0)) rfl (Fin.succ (Fin.succ 0))) (notF (b3 0 rfl (Fin.succ (Fin.succ 0)) (Fin.succ 0) 0)))))

private theorem holds_atBase {L : List ℕ} (R : Relations ℕ L) (T : Relations ℕ CodeLanguage)
    (S : (Fin 2 → ℕ) → Prop) (P M : (Fin 3 → ℕ) → Prop)
    (U : Relations ℕ ProfileLanguage) (Len : (Fin 2 → ℕ) → Prop) (At : (Fin 3 → ℕ) → Prop) :
    atBase.holds R Fin.elim0 (readEnv U T S P M Len At) ↔
      (∀ z i a : ℕ, ((U 0 ![z]) → (¬ (At ![z, i, a])))) := by
  simp only [atBase, holds_exI, holds_orF, holds_iffF, holds_andF, holds_notF,
    Formula.holds, holds_b1, holds_b2, holds_b3, Fin.cast_refl, Function.comp_id, readEnv, appendFull, join,
    pushAt0, pushAtSucc, Fin.cons_zero, Fin.cons_succ] <;> rfl

private def lenStep {L : List ℕ} : Formula L 0 Bound :=
  .allIndividuals (.allIndividuals (.allIndividuals (.allIndividuals (.implies (b3 (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0)))) rfl (Fin.succ (Fin.succ (Fin.succ 0))) (Fin.succ (Fin.succ 0)) (Fin.succ 0)) (iffF (b2 (Fin.succ 0) rfl (Fin.succ 0) 0) (exI (andF (b2 (Fin.succ 0) rfl (Fin.succ (Fin.succ (Fin.succ 0))) 0) (b2 (Fin.succ (Fin.succ (Fin.succ 0))) rfl 0 (Fin.succ 0)))))))))

private theorem holds_lenStep {L : List ℕ} (R : Relations ℕ L) (T : Relations ℕ CodeLanguage)
    (S : (Fin 2 → ℕ) → Prop) (P M : (Fin 3 → ℕ) → Prop)
    (U : Relations ℕ ProfileLanguage) (Len : (Fin 2 → ℕ) → Prop) (At : (Fin 3 → ℕ) → Prop) :
    lenStep.holds R Fin.elim0 (readEnv U T S P M Len At) ↔
      (∀ a u v n : ℕ, ((U 2 ![a, u, v]) → ((Len ![v, n]) ↔ (∃ k : ℕ, ((Len ![u, k]) ∧ (U 1 ![k, n])))))) := by
  simp only [lenStep, holds_exI, holds_orF, holds_iffF, holds_andF, holds_notF,
    Formula.holds, holds_b1, holds_b2, holds_b3, Fin.cast_refl, Function.comp_id, readEnv, appendFull, join,
    pushAt0, pushAtSucc, Fin.cons_zero, Fin.cons_succ] <;> rfl

private def atStep {L : List ℕ} : Formula L 0 Bound :=
  .allIndividuals (.allIndividuals (.allIndividuals (.allIndividuals (.allIndividuals (.implies (b3 (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0)))) rfl (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0)))) (Fin.succ (Fin.succ (Fin.succ 0))) (Fin.succ (Fin.succ 0))) (iffF (b3 0 rfl (Fin.succ (Fin.succ 0)) (Fin.succ 0) 0) (orF (andF (b1 (Fin.succ (Fin.succ 0)) rfl (Fin.succ 0)) (.equal 0 (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0)))))) (exI (andF (b2 (Fin.succ (Fin.succ (Fin.succ 0))) rfl 0 (Fin.succ (Fin.succ 0))) (b3 0 rfl (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0)))) 0 (Fin.succ 0)))))))))))

private theorem holds_atStep {L : List ℕ} (R : Relations ℕ L) (T : Relations ℕ CodeLanguage)
    (S : (Fin 2 → ℕ) → Prop) (P M : (Fin 3 → ℕ) → Prop)
    (U : Relations ℕ ProfileLanguage) (Len : (Fin 2 → ℕ) → Prop) (At : (Fin 3 → ℕ) → Prop) :
    atStep.holds R Fin.elim0 (readEnv U T S P M Len At) ↔
      (∀ a u v i b : ℕ, ((U 2 ![a, u, v]) → ((At ![v, i, b]) ↔ (((U 0 ![i]) ∧ (b = a)) ∨ (∃ j : ℕ, ((U 1 ![j, i]) ∧ (At ![u, j, b]))))))) := by
  simp only [atStep, holds_exI, holds_orF, holds_iffF, holds_andF, holds_notF,
    Formula.holds, holds_b1, holds_b2, holds_b3, Fin.cast_refl, Function.comp_id, readEnv, appendFull, join,
    pushAt0, pushAtSucc, Fin.cons_zero, Fin.cons_succ] <;> rfl

private def checks {L : List ℕ} : Formula L 0 Bound :=
  andF zeroCheck (andF succCheck (andF consCheck (andF lenBase (andF atBase (andF lenStep (atStep))))))

private def Checks (S : (Fin 2 → ℕ) → Prop) (P M : (Fin 3 → ℕ) → Prop)
    (U : Relations ℕ ProfileLanguage) (Len : (Fin 2 → ℕ) → Prop) (At : (Fin 3 → ℕ) → Prop) : Prop :=
  (∀ z : ℕ, ((U 0 ![z]) ↔ (¬ (∃ x : ℕ, (S ![x, z]))))) ∧
    (∀ x y : ℕ, ((U 1 ![x, y]) ↔ (S ![x, y]))) ∧
    (∀ a u v : ℕ, ((U 2 ![a, u, v]) ↔ (∃ c : ℕ, ((((∃ d q : ℕ, ((S ![d, q]) ∧ (P ![a, q, u]))) ∧ (∃ q : ℕ, ((M ![u, u, q]) ∧ (P ![q, a, c])))) ∨ ((¬ (∃ d q : ℕ, ((S ![d, q]) ∧ (P ![a, q, u])))) ∧ (∃ q r : ℕ, ((M ![a, a, q]) ∧ ((P ![q, a, r]) ∧ (P ![r, u, c])))))) ∧ (S ![c, v]))))) ∧
    (∀ z n : ℕ, ((U 0 ![z]) → ((Len ![z, n]) ↔ (n = z)))) ∧
    (∀ z i a : ℕ, ((U 0 ![z]) → (¬ (At ![z, i, a])))) ∧
    (∀ a u v n : ℕ, ((U 2 ![a, u, v]) → ((Len ![v, n]) ↔ (∃ k : ℕ, ((Len ![u, k]) ∧ (U 1 ![k, n])))))) ∧
    (∀ a u v i b : ℕ, ((U 2 ![a, u, v]) → ((At ![v, i, b]) ↔ (((U 0 ![i]) ∧ (b = a)) ∨ (∃ j : ℕ, ((U 1 ![j, i]) ∧ (At ![u, j, b])))))))

private theorem holds_checks {L : List ℕ} (R : Relations ℕ L) (T : Relations ℕ CodeLanguage)
    (S : (Fin 2 → ℕ) → Prop) (P M : (Fin 3 → ℕ) → Prop)
    (U : Relations ℕ ProfileLanguage) (Len : (Fin 2 → ℕ) → Prop) (At : (Fin 3 → ℕ) → Prop) :
    checks.holds R Fin.elim0 (readEnv U T S P M Len At) ↔ Checks S P M U Len At := by
  simp only [checks, Checks, holds_andF,
    holds_zeroCheck, holds_succCheck, holds_consCheck, holds_lenBase, holds_atBase, holds_lenStep, holds_atStep]
private theorem lengthOf_code (e : ℕ ≃ ℕ) {n : ℕ} (x : Fin n → ℕ) (d : ℕ) :
    lengthOf e (tupleCode e x) d ↔ d = e n := by
  constructor
  · rintro ⟨k, y, hy, rfl⟩
    have h : (⟨n, x⟩ : Σ n, Fin n → ℕ) = ⟨k, y⟩ := (tupleEquiv e).injective hy
    cases h
    rfl
  · rintro rfl
    exact ⟨n, x, rfl, rfl⟩

private theorem entry_code (e : ℕ ≃ ℕ) {n : ℕ} (x : Fin n → ℕ) (i a : ℕ) :
    entry e (tupleCode e x) i a ↔ ∃ j : Fin n, i = e j ∧ a = x j := by
  constructor
  · rintro ⟨k, y, j, hy, hj, ha⟩
    have h : (⟨n, x⟩ : Σ n, Fin n → ℕ) = ⟨k, y⟩ := (tupleEquiv e).injective hy
    cases h
    exact ⟨j, hj, ha⟩
  · rintro ⟨j, hj, ha⟩
    exact ⟨n, x, j, rfl, hj, ha⟩

private theorem code_cons (e : ℕ ≃ ℕ) {n : ℕ} (a : ℕ) (x : Fin n → ℕ) :
    tupleCode e (Fin.cons a x) =
      e (Nat.pair (e.symm a) (e.symm (tupleCode e x)) + 1) := by
  rw [tupleCode, List.ofFn_succ]
  simp [tupleCode, Function.comp_def]

private theorem prep_pair (e : ℕ ≃ ℕ) (a u v : ℕ) :
    prep e a u v ↔ e.symm v = Nat.pair (e.symm a) (e.symm u) + 1 := by
  constructor
  · rintro ⟨n, x, rfl, rfl⟩
    rw [code_cons, Equiv.symm_apply_apply]
  · intro hv
    obtain ⟨⟨n, x⟩, hu⟩ := (tupleEquiv e).surjective u
    change tupleCode e x = u at hu
    exact ⟨n, x, hu.symm, e.symm.injective (by rw [code_cons, Equiv.symm_apply_apply, hu, hv])⟩

private def Next (e : ℕ ≃ ℕ) (i j : ℕ) : Prop := j = e (e.symm i + 1)

private def ReadRules (e : ℕ ≃ ℕ) (Len : ℕ → ℕ → Prop) (At : ℕ → ℕ → ℕ → Prop) : Prop :=
  (∀ n, Len (e 0) n ↔ n = e 0) ∧
  (∀ i a, ¬ At (e 0) i a) ∧
  (∀ a u v, prep e a u v → ∀ n, Len v n ↔ ∃ k, Len u k ∧ Next e k n) ∧
  (∀ a u v, prep e a u v → ∀ i b, At v i b ↔
    (i = e 0 ∧ b = a) ∨ ∃ j, Next e j i ∧ At u j b)

private theorem ReadRules_correct (e : ℕ ≃ ℕ) (Len : ℕ → ℕ → Prop) (At : ℕ → ℕ → ℕ → Prop)
    (h : ReadRules e Len At) :
    Len = lengthOf e ∧ At = entry e := by
  have hnil : tupleCode e (Fin.elim0 : Fin 0 → ℕ) = e 0 := by simp [tupleCode]
  have step {n : ℕ} (x : Fin n → ℕ) :
      (∀ d, Len (tupleCode e x) d ↔ d = e n) ∧
      (∀ i a, At (tupleCode e x) i a ↔ ∃ j : Fin n, i = e j ∧ a = x j) := by
    induction n with
    | zero =>
      have hx : x = Fin.elim0 := Subsingleton.elim _ _
      subst x
      simp only [hnil]
      refine ⟨h.1, fun i a => ⟨fun hh => (h.2.1 i a hh).elim, ?_⟩⟩
      exact fun ⟨j, _⟩ => Fin.elim0 j
    | succ n ih =>
      let y : Fin n → ℕ := Fin.tail x
      have hx : Fin.cons (x 0) y = x := Fin.cons_self_tail x
      have hp : prep e (x 0) (tupleCode e y) (tupleCode e x) :=
        ⟨n, y, rfl, congrArg (tupleCode e) hx.symm⟩
      have hy := ih y
      refine ⟨?_, ?_⟩
      · intro d
        rw [h.2.2.1 _ _ _ hp]
        simp [hy.1, Next]
      · intro i a
        rw [h.2.2.2 _ _ _ hp]
        constructor
        · rintro (⟨rfl, rfl⟩ | ⟨j, hj, ha⟩)
          · exact ⟨0, rfl, rfl⟩
          · obtain ⟨k, rfl, rfl⟩ := (hy.2 j a).mp ha
            exact ⟨k.succ, by simpa [Next] using hj, rfl⟩
        · rintro ⟨j, rfl, rfl⟩
          cases j using Fin.cases with
          | zero => exact Or.inl ⟨rfl, rfl⟩
          | succ j => exact Or.inr ⟨e j, by simp [Next], (hy.2 _ _).mpr ⟨j, rfl, rfl⟩⟩
  constructor
  · funext u d
    obtain ⟨⟨n, x⟩, hu⟩ := (tupleEquiv e).surjective u
    change tupleCode e x = u at hu
    subst u
    exact propext (((step x).1 d).trans (lengthOf_code e x d).symm)
  · funext u i a
    obtain ⟨⟨n, x⟩, hu⟩ := (tupleEquiv e).surjective u
    change tupleCode e x = u at hu
    subst u
    exact propext (((step x).2 i a).trans (entry_code e x i a).symm)

private theorem ReadRules_exist (e : ℕ ≃ ℕ) : ReadRules e (lengthOf e) (entry e) := by
  have hnil : tupleCode e (Fin.elim0 : Fin 0 → ℕ) = e 0 := by simp [tupleCode]
  refine ⟨fun d => hnil ▸ lengthOf_code e Fin.elim0 d, ?_, ?_, ?_⟩
  · intro i a h
    rw [← hnil, entry_code] at h
    exact Fin.elim0 h.choose
  · rintro a _ _ ⟨n, x, rfl, rfl⟩ d
    rw [lengthOf_code]
    simp [lengthOf_code, Next]
  · rintro a _ _ ⟨n, x, rfl, rfl⟩ i b
    rw [entry_code]
    constructor
    · rintro ⟨j, rfl, rfl⟩
      cases j using Fin.cases with
      | zero => exact Or.inl ⟨rfl, rfl⟩
      | succ j =>
        exact Or.inr ⟨e j, by simp [Next], (entry_code e x _ _).mpr ⟨j, rfl, rfl⟩⟩
    · rintro (⟨rfl, rfl⟩ | ⟨k, hk, h⟩)
      · exact ⟨0, rfl, rfl⟩
      · obtain ⟨j, rfl, rfl⟩ := (entry_code e x _ _).mp h
        exact ⟨j.succ, by simpa [Next] using hk, rfl⟩


private theorem noPrevious (e : ℕ ≃ ℕ) (S : (Fin 2 → ℕ) → Prop)
    (hs : ∀ x y, S ![x, y] ↔ e.symm y = e.symm x + 1) (z : ℕ) :
    (¬ ∃ x, S ![x, z]) ↔ z = e 0 := by
  rw [e.symm.injective.eq_iff.symm, e.symm_apply_apply]
  simp only [hs]
  constructor
  · intro h
    cases hz : e.symm z with
    | zero => rfl
    | succ k => exact (h ⟨e k, by simp [hz]⟩).elim
  · rintro h ⟨x, hx⟩
    omega

private theorem arithmetic_iff (e : ℕ ≃ ℕ) (S : (Fin 2 → ℕ) → Prop)
    (P M : (Fin 3 → ℕ) → Prop) (he : Coordinates e S P M) (x y v : ℕ) :
    (∃ c,
      (((∃ (d q : ℕ), S ![d, q] ∧ P ![x, q, y]) ∧
          ∃ q, M ![y, y, q] ∧ P ![q, x, c]) ∨
        ((¬ ∃ (d q : ℕ), S ![d, q] ∧ P ![x, q, y]) ∧
          ∃ q r, M ![x, x, q] ∧ P ![q, x, r] ∧ P ![r, y, c])) ∧ S ![c, v])
       ↔ prep e x y v := by
  obtain ⟨hs, hp, hm⟩ := he
  have hNorm (z k : ℕ) : e.symm z = k ↔ z = e k := by
    constructor
    · intro h
      exact e.symm.injective (h.trans (e.symm_apply_apply k).symm)
    · intro h
      exact (congrArg e.symm h).trans (e.symm_apply_apply k)
  have hSucc a b : S ![a, b] ↔ b = e (e.symm a + 1) := by
    exact (hs _ _).trans (hNorm _ _)
  have hPlus a b c : P ![a, b, c] ↔ c = e (e.symm a + e.symm b) := by
    exact (hp _ _ _).trans (hNorm _ _)
  have hMul a b c : M ![a, b, c] ↔ c = e (e.symm a * e.symm b) := by
    exact (hm _ _ _).trans (hNorm _ _)
  have hLess : (∃ d q, S ![d, q] ∧ P ![x, q, y]) ↔ e.symm x < e.symm y := by
    simp only [hSucc, hp, exists_eq_left, Equiv.symm_apply_apply]
    constructor
    · rintro ⟨d, hd⟩
      omega
    · intro h
      refine ⟨e (e.symm y - e.symm x - 1), ?_⟩
      simp only [Equiv.symm_apply_apply]
      omega
  rw [prep_pair]
  simp only [hLess]
  simp only [hMul, hPlus, hs, exists_eq_left, Equiv.symm_apply_apply]
  by_cases h : e.symm x < e.symm y
  · simp [Nat.pair, h]
  · simp [Nat.pair, h]

private theorem checks_iff_core (e : ℕ ≃ ℕ) (S : (Fin 2 → ℕ) → Prop)
    (P M : (Fin 3 → ℕ) → Prop) (he : Coordinates e S P M)
    (U : Relations ℕ ProfileLanguage) (Len : (Fin 2 → ℕ) → Prop) (At : (Fin 3 → ℕ) → Prop) :
    Checks S P M U Len At ↔ core e U Len At := by
  have hs := he.1
  have hz (z : ℕ) := noPrevious e S hs z
  have hp (a u v : ℕ) := arithmetic_iff e S P M he a u v
  let len := fun u n => Len ![u, n]
  let readAt := fun u i a => At ![u, i, a]
  have hNext (x y : ℕ) : (e.symm y = e.symm x + 1) ↔ Next e x y := by
    unfold Next
    exact ⟨fun h => e.symm.injective (h.trans (e.symm_apply_apply _).symm),
      fun h => (congrArg e.symm h).trans (e.symm_apply_apply _)⟩
  constructor
  · rintro ⟨hZero, hSucc, hCons, hLen0, hAt0, hLenS, hAtS⟩
    have hz' (z : ℕ) := (hZero z).trans (hz z)
    have hs' (x y : ℕ) := (hSucc x y).trans (hs x y)
    have hc' (a u v : ℕ) := (hCons a u v).trans (hp a u v)
    have hRead : ReadRules e len readAt := by
      refine ⟨fun d => hLen0 _ d ((hz' _).mpr rfl), fun i a => hAt0 _ i a ((hz' _).mpr rfl), ?_, ?_⟩
      · intro a u v h n
        simpa only [len, hs', hNext] using hLenS a u v n ((hc' _ _ _).mpr h)
      · intro a u v h i b
        simpa only [readAt, hz', hs', hNext] using hAtS a u v i b ((hc' _ _ _).mpr h)
    obtain ⟨hl, ha⟩ := ReadRules_correct e len readAt hRead
    exact ⟨hz', hs', hc', fun u n => Iff.of_eq (congrFun (congrFun hl u) n),
      fun u i a => Iff.of_eq (congrFun (congrFun (congrFun ha u) i) a)⟩
  · rintro ⟨hZero, hSucc, hCons, hLen, hAt⟩
    have hRead := ReadRules_exist e
    refine ⟨fun z => (hZero z).trans (hz z).symm,
      fun x y => (hSucc x y).trans (hs x y).symm,
      fun a u v => (hCons a u v).trans (hp a u v).symm, ?_, ?_, ?_, ?_⟩
    · intro z n h
      obtain rfl := (hZero z).mp h
      exact (hLen _ _).trans (hRead.1 n)
    · intro z i a h
      obtain rfl := (hZero z).mp h
      exact fun hh => hRead.2.1 i a ((hAt _ _ _).mp hh)
    · intro a u v n h
      simpa only [hLen, hSucc, hNext] using hRead.2.2.1 a u v ((hCons _ _ _).mp h) n
    · intro a u v i b h
      simpa only [hAt, hZero, hSucc, hNext] using hRead.2.2.2 a u v ((hCons _ _ _).mp h) i b

theorem certificate : OMA.P_mo_506971_R1_H2_R1_H2_R1_H2.ProfileBridge.H1 := by
  intro L
  refine ⟨checks, ?_⟩
  intro R T S P M e U Len At he
  exact (holds_checks R T S P M U Len At).trans (checks_iff_core e S P M he U Len At)

end OMA.P_mo_506971_R1_H2_R1_H2_R1_H2.TupleCertificate

end

section

open OMA.S_mo_506971
open OMA.R_mo_506971_R1_H2_R1 (holds_andF holds_notF holds_exR orbit_iff_graph)
open private CodeLanguage andF notF exR AutomorphismGraph from OMAReductions.R_mo_506971_R1_H2_R1
open OMA.P_mo_506971_R1_H2_R1_H2_R1_H2.PresentationBridge (ProfileLanguage join tupleCode tupleEquiv sameOrbit Coordinates)
open OMA.P_mo_506971_R1_H2_R1_H2_R1_H2.ProfileBridge (A Reads core readEnv appendFull lengthOf entry orbitClause)

namespace OMA.P_mo_506971_R1_H2_R1_H2_R1_H2.OrbitCertificate

private abbrev OrbitBound : List ℕ := [2, 3, 2, 1, 2, 3, 2, 2, 3, 3, 2, 1, 2, 1, 2, 2]

private def exI {L A : List ℕ} {n : ℕ} (f : Formula L (n + 1) A) : Formula L n A :=
  notF (.allIndividuals (notF f))

private theorem holds_exI {L A : List ℕ} {n : ℕ} (R : Relations ℕ L) (v : Fin n → ℕ)
    (rs : Relations ℕ A) (f : Formula L (n + 1) A) :
    (exI f).holds R v rs ↔ ∃ x, f.holds R (Fin.cons x v) rs := by
  classical
  change (¬ ∀ x, ¬ f.holds R (Fin.cons x v) rs) ↔ _
  simp only [not_forall, not_not]

private def iffF {L A : List ℕ} {n : ℕ} (f g : Formula L n A) : Formula L n A :=
  andF (.implies f g) (.implies g f)

private theorem holds_iffF {L A : List ℕ} {n : ℕ} (R : Relations ℕ L) (v : Fin n → ℕ)
    (rs : Relations ℕ A) (f g : Formula L n A) :
    (iffF f g).holds R v rs ↔ (f.holds R v rs ↔ g.holds R v rs) := by
  rw [iffF, holds_andF]
  exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₁, h₂⟩, fun h => ⟨h.mp, h.mpr⟩⟩

private def orF {L A : List ℕ} {n : ℕ} (f g : Formula L n A) : Formula L n A :=
  .implies (notF f) g

private theorem holds_orF {L A : List ℕ} {n : ℕ} (R : Relations ℕ L) (v : Fin n → ℕ)
    (rs : Relations ℕ A) (f g : Formula L n A) :
    (orF f g).holds R v rs ↔ f.holds R v rs ∨ g.holds R v rs := by
  classical
  change (¬ f.holds R v rs → g.holds R v rs) ↔ _
  tauto

private theorem pushAt0 {A : List ℕ} {a : ℕ}
    (p : (Fin a → ℕ) → Prop) (rs : Relations ℕ A) (t : Fin a → ℕ) :
    pushRelation p rs 0 t = p t := rfl

private theorem pushAtSucc {A : List ℕ} {a : ℕ}
    (p : (Fin a → ℕ) → Prop) (rs : Relations ℕ A) (i : Fin A.length)
    (t : Fin (A.get i) → ℕ) : pushRelation p rs i.succ t = rs i t := rfl

private theorem applyVec1 {X Y : Type} (f : X → Y) (x : X) :
    f ∘ ![x] = ![f x] := by
  funext i
  fin_cases i
  rfl

private theorem applyVec2 {X Y : Type} (f : X → Y) (x y : X) :
    f ∘ ![x, y] = ![f x, f y] := by
  funext i
  fin_cases i <;> rfl

private theorem applyVec3 {X Y : Type} (f : X → Y) (x y z : X) :
    f ∘ ![x, y, z] = ![f x, f y, f z] := by
  funext i
  fin_cases i <;> rfl

private abbrev BaseBound : List ℕ := [3, 2, 1, 2, 3, 2, 2, 3, 3, 2, 1, 2, 1, 2, 2]

private def b1 {L A : List ℕ} {n : ℕ} (i : Fin A.length) (h : A.get i = 1)
    (x : Fin n) : Formula L n A :=
  .boundRelation i (![x] ∘ Fin.cast h)

private def b2 {L A : List ℕ} {n : ℕ} (i : Fin A.length) (h : A.get i = 2)
    (x y : Fin n) : Formula L n A :=
  .boundRelation i (![x, y] ∘ Fin.cast h)

private def b3 {L A : List ℕ} {n : ℕ} (i : Fin A.length) (h : A.get i = 3)
    (x y z : Fin n) : Formula L n A :=
  .boundRelation i (![x, y, z] ∘ Fin.cast h)

private theorem holds_b1 {L A : List ℕ} {n : ℕ} (R : Relations ℕ L) (v : Fin n → ℕ)
    (rs : Relations ℕ A) (i : Fin A.length) (h : A.get i = 1) (x : Fin n) :
    (b1 i h x).holds R v rs ↔ rs i (![v x] ∘ Fin.cast h) := by
  change rs i (v ∘ (![x] ∘ Fin.cast h)) ↔ _
  rw [← Function.comp_assoc, applyVec1]

private theorem holds_b2 {L A : List ℕ} {n : ℕ} (R : Relations ℕ L) (v : Fin n → ℕ)
    (rs : Relations ℕ A) (i : Fin A.length) (h : A.get i = 2) (x y : Fin n) :
    (b2 i h x y).holds R v rs ↔ rs i (![v x, v y] ∘ Fin.cast h) := by
  change rs i (v ∘ (![x, y] ∘ Fin.cast h)) ↔ _
  rw [← Function.comp_assoc, applyVec2]

private theorem holds_b3 {L A : List ℕ} {n : ℕ} (R : Relations ℕ L) (v : Fin n → ℕ)
    (rs : Relations ℕ A) (i : Fin A.length) (h : A.get i = 3) (x y z : Fin n) :
    (b3 i h x y z).holds R v rs ↔ rs i (![v x, v y, v z] ∘ Fin.cast h) := by
  change rs i (v ∘ (![x, y, z] ∘ Fin.cast h)) ↔ _
  rw [← Function.comp_assoc, applyVec3]

private def totality {L : List ℕ} {n : ℕ} : Formula L n OrbitBound :=
  .allIndividuals (exI (b2 0 rfl (Fin.succ 0) 0))

private theorem holds_totality {L : List ℕ} {n : ℕ} (R : Relations ℕ L) (rs : Relations ℕ Reads) (G : (Fin 2 → ℕ) → Prop)
    (w : Fin n → ℕ)  :
    totality.holds R w (pushRelation G rs) ↔
      ((∀ a : ℕ, (∃ b : ℕ, (G ![a, b])))) := by
  simp only [totality, holds_exI, holds_iffF, holds_andF, Formula.holds, holds_b2, holds_b3, Fin.cast_refl, Function.comp_id, pushAt0, pushAtSucc, Fin.cons_zero, Fin.cons_succ] <;> rfl

private def onto {L : List ℕ} {n : ℕ} : Formula L n OrbitBound :=
  .allIndividuals (exI (b2 0 rfl 0 (Fin.succ 0)))

private theorem holds_onto {L : List ℕ} {n : ℕ} (R : Relations ℕ L) (rs : Relations ℕ Reads) (G : (Fin 2 → ℕ) → Prop)
    (w : Fin n → ℕ)  :
    onto.holds R w (pushRelation G rs) ↔
      ((∀ b : ℕ, (∃ a : ℕ, (G ![a, b])))) := by
  simp only [onto, holds_exI, holds_iffF, holds_andF, Formula.holds, holds_b2, holds_b3, Fin.cast_refl, Function.comp_id, pushAt0, pushAtSucc, Fin.cons_zero, Fin.cons_succ] <;> rfl

private def singleAndInjective {L : List ℕ} {n : ℕ} : Formula L n OrbitBound :=
  .allIndividuals (.allIndividuals (.allIndividuals (.allIndividuals (.implies (b2 0 rfl (Fin.succ (Fin.succ (Fin.succ 0))) (Fin.succ (Fin.succ 0))) (.implies (b2 0 rfl (Fin.succ 0) 0) (iffF (.equal (Fin.succ (Fin.succ (Fin.succ 0))) (Fin.succ 0)) (.equal (Fin.succ (Fin.succ 0)) 0)))))))

private theorem holds_singleAndInjective {L : List ℕ} {n : ℕ} (R : Relations ℕ L) (rs : Relations ℕ Reads) (G : (Fin 2 → ℕ) → Prop)
    (w : Fin n → ℕ)  :
    singleAndInjective.holds R w (pushRelation G rs) ↔
      ((∀ a b c d : ℕ, ((G ![a, b]) → ((G ![c, d]) → ((a = c) ↔ (b = d)))))) := by
  simp only [singleAndInjective, holds_exI, holds_iffF, holds_andF, Formula.holds, holds_b2, holds_b3, Fin.cast_refl, Function.comp_id, pushAt0, pushAtSucc, Fin.cons_zero, Fin.cons_succ] <;> rfl

private def mapsCheck {L : List ℕ} : Formula L 2 OrbitBound :=
  exI (andF (b2 (Fin.succ (Fin.succ 0)) rfl (Fin.succ (Fin.succ 0)) 0) (andF (b2 (Fin.succ (Fin.succ 0)) rfl (Fin.succ 0) 0) (.allIndividuals (.allIndividuals (.allIndividuals (.implies (b3 (Fin.succ 0) rfl (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0))))) (Fin.succ (Fin.succ 0)) (Fin.succ 0)) (.implies (b3 (Fin.succ 0) rfl (Fin.succ (Fin.succ (Fin.succ (Fin.succ 0)))) (Fin.succ (Fin.succ 0)) 0) (b2 0 rfl (Fin.succ 0) 0))))))))

private theorem holds_mapsCheck {L : List ℕ} (R : Relations ℕ L) (rs : Relations ℕ A) (G : (Fin 2 → ℕ) → Prop)
    (w : Fin 2 → ℕ) (Len : (Fin 2 → ℕ) → Prop) (At : (Fin 3 → ℕ) → Prop) :
    mapsCheck.holds R w (pushRelation G (pushRelation At (pushRelation Len rs))) ↔
      (let u := w 1; let v := w 0; (∃ d : ℕ, ((Len ![u, d]) ∧ ((Len ![v, d]) ∧ (∀ i a b : ℕ, ((At ![u, i, a]) → ((At ![v, i, b]) → (G ![a, b])))))))) := by
  simp only [mapsCheck, holds_exI, holds_iffF, holds_andF, Formula.holds, holds_b2, holds_b3, Fin.cast_refl, Function.comp_id, pushAt0, pushAtSucc, Fin.cons_zero, Fin.cons_succ] <;> rfl
private def block {X : Type} {n : ℕ} :
    (k : ℕ) → (Fin k → X) → (Fin n → X) → Fin (n + k) → X
  | 0, _, v => v
  | k + 1, x, v => Fin.cons (x 0) (block k (Fin.tail x) v)

private def oldVars {n : ℕ} : (k : ℕ) → Fin n → Fin (n + k)
  | 0 => id
  | k + 1 => Fin.succ ∘ oldVars k

private def newVars {n : ℕ} : (k : ℕ) → Fin k → Fin (n + k)
  | 0 => Fin.elim0
  | k + 1 => Fin.cons 0 (Fin.succ ∘ newVars k)

private theorem block_old {X : Type} {n : ℕ} (k : ℕ) (x : Fin k → X)
    (v : Fin n → X) : block k x v ∘ oldVars k = v := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih (Fin.tail x)

private theorem block_new {X : Type} {n : ℕ} (k : ℕ) (x : Fin k → X)
    (v : Fin n → X) : block k x v ∘ newVars k = x := by
  induction k with
  | zero => exact Subsingleton.elim _ _
  | succ k ih =>
    funext i
    exact Fin.cases rfl (fun j => congrFun (ih (Fin.tail x)) j) i

private def allMany {L A : List ℕ} {n : ℕ} : (k : ℕ) → Formula L (n + k) A → Formula L n A
  | 0, p => p
  | k + 1, p => allMany k (.allIndividuals p)

private theorem holds_allMany {L A : List ℕ} {n : ℕ} (k : ℕ)
    (R : Relations ℕ L) (rs : Relations ℕ A) (v : Fin n → ℕ) (p : Formula L (n + k) A) :
    (allMany k p).holds R v rs ↔ ∀ x : Fin k → ℕ, p.holds R (block k x v) rs := by
  induction k with
  | zero =>
    exact ⟨fun h _ => h, fun h => h Fin.elim0⟩
  | succ k ih =>
    rw [allMany, ih]
    constructor
    · intro h x
      exact h (Fin.tail x) (x 0)
    · intro h x a
      exact h (Fin.cons a x)

private def andList {L A : List ℕ} {n : ℕ} :
    List (Formula L n A) → Formula L n A
  | [] => .implies .falsum .falsum
  | x :: xs => andF x (andList xs)

private theorem holds_andList {L A : List ℕ} {n : ℕ} (fs : List (Formula L n A))
    (R : Relations ℕ L) (rs : Relations ℕ A) (v : Fin n → ℕ) :
    (andList fs).holds R v rs ↔ ∀ f ∈ fs, f.holds R v rs := by
  induction fs with
  | nil => simp [andList, Formula.holds]
  | cons f fs ih => simp [andList, holds_andF, ih]

private def andFin {L A : List ℕ} {n k : ℕ} (f : Fin k → Formula L n A) : Formula L n A :=
  andList ((List.finRange k).map f)

private theorem holds_andFin {L A : List ℕ} {n k : ℕ} (f : Fin k → Formula L n A)
    (R : Relations ℕ L) (rs : Relations ℕ A) (v : Fin n → ℕ) :
    (andFin f).holds R v rs ↔ ∀ i, (f i).holds R v rs := by
  simp [andFin, holds_andList]

private theorem lengthOf_code (e : ℕ ≃ ℕ) {n : ℕ} (x : Fin n → ℕ) (d : ℕ) :
    lengthOf e (tupleCode e x) d ↔ d = e n := by
  constructor
  · rintro ⟨k, y, hy, rfl⟩
    have h : (⟨n, x⟩ : Σ n, Fin n → ℕ) = ⟨k, y⟩ := (tupleEquiv e).injective hy
    cases h
    rfl
  · rintro rfl
    exact ⟨n, x, rfl, rfl⟩

private theorem entry_code (e : ℕ ≃ ℕ) {n : ℕ} (x : Fin n → ℕ) (i a : ℕ) :
    entry e (tupleCode e x) i a ↔ ∃ j : Fin n, i = e j ∧ a = x j := by
  constructor
  · rintro ⟨k, y, j, hy, hj, ha⟩
    have h : (⟨n, x⟩ : Σ n, Fin n → ℕ) = ⟨k, y⟩ := (tupleEquiv e).injective hy
    cases h
    exact ⟨j, hj, ha⟩
  · rintro ⟨j, hj, ha⟩
    exact ⟨n, x, j, rfl, hj, ha⟩

private def Maps (e : ℕ ≃ ℕ) (At : ℕ → ℕ → ℕ → Prop) (g : ℕ → ℕ → Prop) (u v : ℕ) : Prop :=
  ∃ n, lengthOf e u n ∧ lengthOf e v n ∧
    ∀ i a b, At u i a → At v i b → g a b

private theorem maps_codes (e : ℕ ≃ ℕ) (g : ℕ → ℕ → Prop)
    {n : ℕ} (x y : Fin n → ℕ) :
    Maps e (entry e) g (tupleCode e x) (tupleCode e y) ↔ ∀ j, g (x j) (y j) := by
  constructor
  · rintro ⟨_, _, _, hm⟩ j
    exact hm (e j) (x j) (y j) ⟨n, x, j, rfl, rfl, rfl⟩ ⟨n, y, j, rfl, rfl, rfl⟩
  · intro hm
    refine ⟨e n, ⟨n, x, rfl, rfl⟩, ⟨n, y, rfl, rfl⟩, ?_⟩
    intro i a b ha hb
    obtain ⟨j, rfl, rfl⟩ := (entry_code e x i a).mp ha
    obtain ⟨k, hk, rfl⟩ := (entry_code e y (e j) b).mp hb
    have hj : j = k := Fin.ext (e.injective hk)
    subst k
    exact hm j

private theorem orbit_codes_iff {L : List ℕ} (e : ℕ ≃ ℕ) (R : Relations ℕ L) (u v : ℕ) :
    sameOrbit e R u v ↔ ∃ g, AutomorphismGraph R g ∧ Maps e (entry e) g u v := by
  constructor
  · rintro ⟨n, x, y, rfl, rfl, hxy⟩
    obtain ⟨g, hg, hmap⟩ := orbit_iff_graph.mp hxy
    exact ⟨g, hg, (maps_codes e g x y).mpr hmap⟩
  · rintro ⟨g, hg, n, ⟨k, x, rfl, rfl⟩, hl, hm⟩
    obtain ⟨m, y, rfl, hy⟩ := hl
    have hk : k = m := e.injective hy
    subst m
    refine ⟨k, x, y, rfl, rfl, orbit_iff_graph.mpr ⟨g, hg, ?_⟩⟩
    exact (maps_codes e g x y).mp ⟨e k, ⟨k, x, rfl, rfl⟩, ⟨k, y, rfl, rfl⟩, hm⟩



private def preserveAt {L : List ℕ} {n : ℕ} (i : Fin L.length) : Formula L n OrbitBound :=
  let k := L.get i
  let x : Fin k → Fin ((n + k) + k) := oldVars k ∘ newVars (n := n) k
  let y : Fin k → Fin ((n + k) + k) := newVars k
  allMany k (allMany k (.implies
    (andFin fun j => b2 0 rfl (x j) (y j))
    (iffF (.namedRelation i x) (.namedRelation i y))))

private theorem holds_preserveAt {L : List ℕ} {n : ℕ} (i : Fin L.length)
    (R : Relations ℕ L) (v : Fin n → ℕ) (rs : Relations ℕ Reads) (G : (Fin 2 → ℕ) → Prop) :
    (preserveAt i).holds R v (pushRelation G rs) ↔
      ∀ (x y : Fin (L.get i) → ℕ), (∀ j, G ![x j, y j]) → (R i x ↔ R i y) := by
  unfold preserveAt
  simp only [holds_allMany]
  refine forall_congr' fun x => forall_congr' fun y => ?_
  let k := L.get i
  let w := block k y (block k x v)
  let xx : Fin k → Fin ((n + k) + k) := oldVars k ∘ newVars (n := n) k
  let yy : Fin k → Fin ((n + k) + k) := newVars k
  have hx : w ∘ xx = x := by
    change (block k y (block k x v) ∘ oldVars k) ∘ newVars k = x
    rw [block_old, block_new]
  have hy : w ∘ yy = y := block_new k y (block k x v)
  change (Formula.implies (andFin fun j => b2 (A := OrbitBound) 0 rfl (xx j) (yy j))
    (iffF (.namedRelation i xx) (.namedRelation i yy))).holds R w (pushRelation G rs) ↔ _
  simp only [Formula.holds, holds_andFin, holds_iffF, holds_b2, Fin.cast_refl, Function.comp_id, pushAt0, hx, hy]
  have ha j : w (xx j) = x j := congrFun hx j
  have hb j : w (yy j) = y j := congrFun hy j
  simp only [ha, hb] <;> rfl

private def autoCheck {L : List ℕ} {n : ℕ} : Formula L n OrbitBound :=
  andF totality (andF onto (andF singleAndInjective (andFin preserveAt)))

private theorem holds_autoCheck {L : List ℕ} {n : ℕ} (R : Relations ℕ L) (w : Fin n → ℕ)
    (rs : Relations ℕ Reads) (G : (Fin 2 → ℕ) → Prop) :
    autoCheck.holds R w (pushRelation G rs) ↔ AutomorphismGraph R (fun a b => G ![a, b]) := by
  simp only [autoCheck, holds_andF, holds_andFin, holds_totality, holds_onto, holds_singleAndInjective,
    holds_preserveAt, AutomorphismGraph]

private def orbitCheck {L : List ℕ} : Formula L 2 BaseBound :=
  exR (andF autoCheck mapsCheck)

private theorem holds_orbitCheck {L : List ℕ} (R : Relations ℕ L) (w : Fin 2 → ℕ)
    (rs : Relations ℕ A) (e : ℕ ≃ ℕ) (Len : (Fin 2 → ℕ) → Prop) (At : (Fin 3 → ℕ) → Prop)
    (hLen : ∀ u n, Len ![u, n] ↔ lengthOf e u n)
    (hAt : ∀ u i a, At ![u, i, a] ↔ entry e u i a) :
    orbitCheck.holds R w (pushRelation At (pushRelation Len rs)) ↔
      sameOrbit e R (w 1) (w 0) := by
  rw [orbitCheck, holds_exR, orbit_codes_iff]
  simp only [holds_andF, holds_autoCheck, holds_mapsCheck, hLen, hAt, Maps]
  constructor
  · rintro ⟨G, hG, hm⟩
    exact ⟨fun a b => G ![a, b], hG, hm⟩
  · rintro ⟨g, hg, hm⟩
    exact ⟨fun t => g (t 0) (t 1), hg, hm⟩

private def certificateFormula {L : List ℕ} : Formula L 0 BaseBound :=
  .allIndividuals (.allIndividuals (iffF (b2 (A := BaseBound) 5 rfl 1 0) orbitCheck))

theorem certificate : OMA.P_mo_506971_R1_H2_R1_H2_R1_H2.ProfileBridge.H2 := by
  intro L
  refine ⟨certificateFormula, ?_⟩
  intro R T S P M e U Len At _ hc
  change (∀ u v, (iffF (b2 (A := BaseBound) 5 rfl 1 0) orbitCheck).holds R
      (Fin.cons v (Fin.cons u Fin.elim0)) (readEnv U T S P M Len At)) ↔ _
  unfold orbitClause
  refine forall_congr' fun u => forall_congr' fun v => ?_
  rw [holds_iffF, readEnv, holds_orbitCheck R _ _ e Len At hc.2.2.2.1 hc.2.2.2.2]
  simp only [holds_b2, Fin.cast_refl, Function.comp_id, readEnv, appendFull, join,
    pushAt0, pushAtSucc, Fin.cons_zero, Fin.cons_one] <;> rfl

end OMA.P_mo_506971_R1_H2_R1_H2_R1_H2.OrbitCertificate

end

section

open OMA.S_mo_506971
open OMA.R_mo_506971_R1_H2_R1 (holds_andF holds_notF holds_exR)
open private CodeLanguage andF notF exR Atom tag atomHolds from OMAReductions.R_mo_506971_R1_H2_R1
open OMA.P_mo_506971_R1_H2_R1_H2_R1_H2.PresentationBridge (ProfileLanguage join tupleCode tupleEquiv hasFlag Coordinates)
open OMA.P_mo_506971_R1_H2_R1_H2_R1_H2.ProfileBridge (Reads core readEnv appendFull lengthOf entry flagClause)

namespace OMA.P_mo_506971_R1_H2_R1_H2_R1_H2.FlagCertificate

private abbrev Bound : List ℕ := [3, 2, 1, 2, 3, 2, 2, 3, 3, 2, 1, 2, 1, 2, 2]

private def exI {L A : List ℕ} {n : ℕ} (f : Formula L (n + 1) A) : Formula L n A :=
  notF (.allIndividuals (notF f))

private theorem holds_exI {L A : List ℕ} {n : ℕ} (R : Relations ℕ L) (v : Fin n → ℕ)
    (rs : Relations ℕ A) (f : Formula L (n + 1) A) :
    (exI f).holds R v rs ↔ ∃ x, f.holds R (Fin.cons x v) rs := by
  classical
  change (¬ ∀ x, ¬ f.holds R (Fin.cons x v) rs) ↔ _
  simp only [not_forall, not_not]

private def iffF {L A : List ℕ} {n : ℕ} (f g : Formula L n A) : Formula L n A :=
  andF (.implies f g) (.implies g f)

private theorem holds_iffF {L A : List ℕ} {n : ℕ} (R : Relations ℕ L) (v : Fin n → ℕ)
    (rs : Relations ℕ A) (f g : Formula L n A) :
    (iffF f g).holds R v rs ↔ (f.holds R v rs ↔ g.holds R v rs) := by
  rw [iffF, holds_andF]
  exact ⟨fun ⟨h₁, h₂⟩ => ⟨h₁, h₂⟩, fun h => ⟨h.mp, h.mpr⟩⟩

private def orF {L A : List ℕ} {n : ℕ} (f g : Formula L n A) : Formula L n A :=
  .implies (notF f) g

private theorem holds_orF {L A : List ℕ} {n : ℕ} (R : Relations ℕ L) (v : Fin n → ℕ)
    (rs : Relations ℕ A) (f g : Formula L n A) :
    (orF f g).holds R v rs ↔ f.holds R v rs ∨ g.holds R v rs := by
  classical
  change (¬ f.holds R v rs → g.holds R v rs) ↔ _
  tauto

private theorem pushAt0 {A : List ℕ} {a : ℕ}
    (p : (Fin a → ℕ) → Prop) (rs : Relations ℕ A) (t : Fin a → ℕ) :
    pushRelation p rs 0 t = p t := rfl

private theorem pushAtSucc {A : List ℕ} {a : ℕ}
    (p : (Fin a → ℕ) → Prop) (rs : Relations ℕ A) (i : Fin A.length)
    (t : Fin (A.get i) → ℕ) : pushRelation p rs i.succ t = rs i t := rfl

private theorem applyVec1 {X Y : Type} (f : X → Y) (x : X) :
    f ∘ ![x] = ![f x] := by
  funext i
  fin_cases i
  rfl

private theorem applyVec2 {X Y : Type} (f : X → Y) (x y : X) :
    f ∘ ![x, y] = ![f x, f y] := by
  funext i
  fin_cases i <;> rfl

private theorem applyVec3 {X Y : Type} (f : X → Y) (x y z : X) :
    f ∘ ![x, y, z] = ![f x, f y, f z] := by
  funext i
  fin_cases i <;> rfl

private def b1 {L A : List ℕ} {n : ℕ} (i : Fin A.length) (h : A.get i = 1)
    (x : Fin n) : Formula L n A :=
  .boundRelation i (![x] ∘ Fin.cast h)

private def b2 {L A : List ℕ} {n : ℕ} (i : Fin A.length) (h : A.get i = 2)
    (x y : Fin n) : Formula L n A :=
  .boundRelation i (![x, y] ∘ Fin.cast h)

private def b3 {L A : List ℕ} {n : ℕ} (i : Fin A.length) (h : A.get i = 3)
    (x y z : Fin n) : Formula L n A :=
  .boundRelation i (![x, y, z] ∘ Fin.cast h)

private theorem holds_b1 {L A : List ℕ} {n : ℕ} (R : Relations ℕ L) (v : Fin n → ℕ)
    (rs : Relations ℕ A) (i : Fin A.length) (h : A.get i = 1) (x : Fin n) :
    (b1 i h x).holds R v rs ↔ rs i (![v x] ∘ Fin.cast h) := by
  change rs i (v ∘ (![x] ∘ Fin.cast h)) ↔ _
  rw [← Function.comp_assoc, applyVec1]

private theorem holds_b2 {L A : List ℕ} {n : ℕ} (R : Relations ℕ L) (v : Fin n → ℕ)
    (rs : Relations ℕ A) (i : Fin A.length) (h : A.get i = 2) (x y : Fin n) :
    (b2 i h x y).holds R v rs ↔ rs i (![v x, v y] ∘ Fin.cast h) := by
  change rs i (v ∘ (![x, y] ∘ Fin.cast h)) ↔ _
  rw [← Function.comp_assoc, applyVec2]

private theorem holds_b3 {L A : List ℕ} {n : ℕ} (R : Relations ℕ L) (v : Fin n → ℕ)
    (rs : Relations ℕ A) (i : Fin A.length) (h : A.get i = 3) (x y z : Fin n) :
    (b3 i h x y z).holds R v rs ↔ rs i (![v x, v y, v z] ∘ Fin.cast h) := by
  change rs i (v ∘ (![x, y, z] ∘ Fin.cast h)) ↔ _
  rw [← Function.comp_assoc, applyVec3]

private def block {X : Type} {n : ℕ} :
    (k : ℕ) → (Fin k → X) → (Fin n → X) → Fin (n + k) → X
  | 0, _, v => v
  | k + 1, x, v => Fin.cons (x 0) (block k (Fin.tail x) v)

private def oldVars {n : ℕ} : (k : ℕ) → Fin n → Fin (n + k)
  | 0 => id
  | k + 1 => Fin.succ ∘ oldVars k

private def newVars {n : ℕ} : (k : ℕ) → Fin k → Fin (n + k)
  | 0 => Fin.elim0
  | k + 1 => Fin.cons 0 (Fin.succ ∘ newVars k)

private theorem block_old {X : Type} {n : ℕ} (k : ℕ) (x : Fin k → X)
    (v : Fin n → X) : block k x v ∘ oldVars k = v := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih (Fin.tail x)

private theorem block_new {X : Type} {n : ℕ} (k : ℕ) (x : Fin k → X)
    (v : Fin n → X) : block k x v ∘ newVars k = x := by
  induction k with
  | zero => exact Subsingleton.elim _ _
  | succ k ih =>
    funext i
    exact Fin.cases rfl (fun j => congrFun (ih (Fin.tail x)) j) i

private def allMany {L A : List ℕ} {n : ℕ} : (k : ℕ) → Formula L (n + k) A → Formula L n A
  | 0, p => p
  | k + 1, p => allMany k (.allIndividuals p)

private theorem holds_allMany {L A : List ℕ} {n : ℕ} (k : ℕ)
    (R : Relations ℕ L) (rs : Relations ℕ A) (v : Fin n → ℕ) (p : Formula L (n + k) A) :
    (allMany k p).holds R v rs ↔ ∀ x : Fin k → ℕ, p.holds R (block k x v) rs := by
  induction k with
  | zero =>
    exact ⟨fun h _ => h, fun h => h Fin.elim0⟩
  | succ k ih =>
    rw [allMany, ih]
    constructor
    · intro h x
      exact h (Fin.tail x) (x 0)
    · intro h x a
      exact h (Fin.cons a x)

private def andList {L A : List ℕ} {n : ℕ} :
    List (Formula L n A) → Formula L n A
  | [] => .implies .falsum .falsum
  | x :: xs => andF x (andList xs)

private theorem holds_andList {L A : List ℕ} {n : ℕ} (fs : List (Formula L n A))
    (R : Relations ℕ L) (rs : Relations ℕ A) (v : Fin n → ℕ) :
    (andList fs).holds R v rs ↔ ∀ f ∈ fs, f.holds R v rs := by
  induction fs with
  | nil => simp [andList, Formula.holds]
  | cons f fs ih => simp [andList, holds_andF, ih]

private def andFin {L A : List ℕ} {n k : ℕ} (f : Fin k → Formula L n A) : Formula L n A :=
  andList ((List.finRange k).map f)

private theorem holds_andFin {L A : List ℕ} {n k : ℕ} (f : Fin k → Formula L n A)
    (R : Relations ℕ L) (rs : Relations ℕ A) (v : Fin n → ℕ) :
    (andFin f).holds R v rs ↔ ∀ i, (f i).holds R v rs := by
  simp [andFin, holds_andList]

private theorem lengthOf_code (e : ℕ ≃ ℕ) {n : ℕ} (x : Fin n → ℕ) (d : ℕ) :
    lengthOf e (tupleCode e x) d ↔ d = e n := by
  constructor
  · rintro ⟨k, y, hy, rfl⟩
    have h : (⟨n, x⟩ : Σ n, Fin n → ℕ) = ⟨k, y⟩ := (tupleEquiv e).injective hy
    cases h
    rfl
  · rintro rfl
    exact ⟨n, x, rfl, rfl⟩

private theorem entry_code (e : ℕ ≃ ℕ) {n : ℕ} (x : Fin n → ℕ) (i a : ℕ) :
    entry e (tupleCode e x) i a ↔ ∃ j : Fin n, i = e j ∧ a = x j := by
  constructor
  · rintro ⟨k, y, j, hy, hj, ha⟩
    have h : (⟨n, x⟩ : Σ n, Fin n → ℕ) = ⟨k, y⟩ := (tupleEquiv e).injective hy
    cases h
    exact ⟨j, hj, ha⟩
  · rintro ⟨j, hj, ha⟩
    exact ⟨n, x, j, rfl, hj, ha⟩


private theorem tag_eq (L : List ℕ) (n : ℕ) (i j : Fin n) :
    tag L ⟨n, .inl (i, j)⟩ = Nat.pair n (2 * Nat.pair i j) := rfl

private theorem encode_positions {k n : ℕ} (ys : List (Σ _j : Fin k, Fin n)) :
    Encodable.encode ys = Encodable.encode (ys.map fun p => Nat.pair p.1 p.2) := by
  induction ys with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, Encodable.encode_list_cons, ih]
    rfl

private theorem tag_rel (L : List ℕ) (n : ℕ) (i : Fin L.length)
    (x : Fin (L.get i) → Fin n) :
    tag L ⟨n, .inr ⟨i, x⟩⟩ =
      Nat.pair n (2 * Nat.pair i (Encodable.encode (List.ofFn fun j => Nat.pair j (x j))) + 1) := by
  change Nat.pair n (2 * Nat.pair i (Encodable.encode x) + 1) = _
  have h : Encodable.encode x = Encodable.encode
      (List.Vector.ofFn fun j => (⟨j, x j⟩ : Σ j : Fin (L.get i), Fin n)).toList := rfl
  rw [h, List.Vector.toList_ofFn, encode_positions, List.map_ofFn]
  rfl

private def EqTag (e : ℕ ≃ ℕ) (d i j t : ℕ) : Prop :=
  e.symm t = Nat.pair (e.symm d) (2 * Nat.pair (e.symm i) (e.symm j))

private def RelTag (e : ℕ ≃ ℕ) (d k w t : ℕ) : Prop :=
  e.symm t = Nat.pair (e.symm d) (2 * Nat.pair (e.symm k) (e.symm w) + 1)

private def EqPayload (e : ℕ ≃ ℕ) (u t : ℕ) : Prop :=
  ∃ d i j a, lengthOf e u d ∧ entry e u i a ∧ entry e u j a ∧ EqTag e d i j t

private def Args {L : List ℕ} (e : ℕ ≃ ℕ) (R : Relations ℕ L) (i : Fin L.length)
    (u w : ℕ) : Prop :=
  ∃ x : Fin (L.get i) → ℕ, R i x ∧ ∀ j : Fin (L.get i), ∃ p q,
    entry e w (e j) q ∧ entry e u p (x j) ∧ q = e (Nat.pair j (e.symm p))

private def NamedPayload {L : List ℕ} (e : ℕ ≃ ℕ) (R : Relations ℕ L) (i : Fin L.length)
    (u t : ℕ) : Prop :=
  ∃ d w, lengthOf e u d ∧ lengthOf e w (e (L.get i)) ∧ Args e R i u w ∧ RelTag e d (e i) w t

private theorem flags_on_code {L : List ℕ} (e : ℕ ≃ ℕ) (R : Relations ℕ L)
    {n : ℕ} (x : Fin n → ℕ) (t : ℕ) :
    hasFlag e R (tupleCode e x) t ↔ ∃ p : Atom L n, t = e (tag L ⟨n, p⟩) ∧ atomHolds R x p := by
  constructor
  · rintro ⟨m, y, p, hy, ht, hp⟩
    have h : (⟨n, x⟩ : Σ n, Fin n → ℕ) = ⟨m, y⟩ := (tupleEquiv e).injective hy
    cases h
    exact ⟨p, ht, hp⟩
  · rintro ⟨p, ht, hp⟩
    exact ⟨n, x, p, rfl, ht, hp⟩

private theorem flags_iff {L : List ℕ} (e : ℕ ≃ ℕ) (R : Relations ℕ L) (u t : ℕ) :
    hasFlag e R u t ↔ EqPayload e u t ∨ ∃ i, NamedPayload e R i u t := by
  obtain ⟨⟨n, x⟩, hu⟩ := (tupleEquiv e).surjective u
  change tupleCode e x = u at hu
  subst u
  rw [flags_on_code]
  constructor
  · rintro ⟨p, rfl, hp⟩
    cases p with
    | inl p =>
      obtain ⟨i, j⟩ := p
      change x i = x j at hp
      refine Or.inl ⟨e n, e i, e j, x i, ⟨n, x, rfl, rfl⟩,
        ⟨n, x, i, rfl, rfl, rfl⟩, ⟨n, x, j, rfl, rfl, hp⟩, ?_⟩
      simp [EqTag, tag_eq]
    | inr p =>
      obtain ⟨i, args⟩ := p
      let w := tupleCode e (fun j => e (Nat.pair j (args j)))
      refine Or.inr ⟨i, e n, w, ⟨n, x, rfl, rfl⟩, ⟨L.get i, _, rfl, rfl⟩,
        ⟨x ∘ args, hp, fun j => ⟨e (args j), e (Nat.pair j (args j)), ⟨_, _, j, rfl, rfl, rfl⟩,
          ⟨n, x, args j, rfl, rfl, rfl⟩, by simp⟩⟩, ?_⟩
      simp [RelTag, tag_rel, w, tupleCode, Function.comp_def]
  · rintro (⟨d, i, j, a, hd, hi, hj, ht⟩ | ⟨sym, d, w, hd, hw, hArgs, ht⟩)
    · obtain rfl := (lengthOf_code e x d).mp hd
      obtain ⟨i', rfl, rfl⟩ := (entry_code e x i a).mp hi
      obtain ⟨j', rfl, hj'⟩ := (entry_code e x j (x i')).mp hj
      refine ⟨.inl (i', j'), e.symm.injective ?_, hj'⟩
      simpa [EqTag, tag_eq] using ht
    · obtain rfl := (lengthOf_code e x d).mp hd
      obtain ⟨k, y, rfl, hk⟩ := hw
      have hk' : L.get sym = k := e.injective hk
      subst k
      obtain ⟨z, hz, hArgs⟩ := hArgs
      have found (j : Fin (L.get sym)) : ∃ p : Fin n, y j = e (Nat.pair j p) ∧ z j = x p := by
        obtain ⟨a, q, hq, hx, hp⟩ := hArgs j
        obtain ⟨j', hj, rfl⟩ := (entry_code e y (e j) q).mp hq
        have hj' : j = j' := Fin.ext (e.injective hj)
        subst j'
        obtain ⟨p, rfl, hz⟩ := (entry_code e x a (z j)).mp hx
        exact ⟨p, by simpa only [Equiv.symm_apply_apply] using hp, hz⟩
      choose args harg hval using found
      have hcode : e.symm (tupleCode e y) = Encodable.encode (List.ofFn fun j => Nat.pair j (args j)) := by
        simp only [tupleCode, Equiv.symm_apply_apply]
        congr 2
        funext j
        simp [harg]
      refine ⟨.inr ⟨sym, args⟩, e.symm.injective ?_, ?_⟩
      · simpa [RelTag, tag_rel, hcode] using ht
      · change R sym (x ∘ args)
        rwa [← (show z = x ∘ args from funext hval)]

private structure Data (L : List ℕ) where
  rel : Relations ℕ L
  target : Relations ℕ CodeLanguage
  succ : (Fin 2 → ℕ) → Prop
  add : (Fin 3 → ℕ) → Prop
  mul : (Fin 3 → ℕ) → Prop
  e : ℕ ≃ ℕ
  profile : Relations ℕ ProfileLanguage
  len : (Fin 2 → ℕ) → Prop
  get : (Fin 3 → ℕ) → Prop
  numbers : Coordinates e succ add mul
  reads : core e profile len get

private abbrev Data.env {L : List ℕ} (d : Data L) : Relations ℕ Bound :=
  readEnv d.profile d.target d.succ d.add d.mul d.len d.get

private theorem normalize (e : ℕ ≃ ℕ) (x k : ℕ) : e.symm x = k ↔ x = e k := by
  exact ⟨fun h => e.symm.injective (h.trans (e.symm_apply_apply k).symm),
    fun h => (congrArg e.symm h).trans (e.symm_apply_apply k)⟩

private abbrev getF {L : List ℕ} {n : ℕ} := b3 (L := L) (A := Bound) (n := n) 0 rfl
private abbrev lenF {L : List ℕ} {n : ℕ} := b2 (L := L) (A := Bound) (n := n) 1 rfl
private abbrev zeroF {L : List ℕ} {n : ℕ} := b1 (L := L) (A := Bound) (n := n) 2 rfl
private abbrev succF {L : List ℕ} {n : ℕ} := b2 (L := L) (A := Bound) (n := n) 9 rfl
private abbrev addF {L : List ℕ} {n : ℕ} := b3 (L := L) (A := Bound) (n := n) 8 rfl
private abbrev mulF {L : List ℕ} {n : ℕ} := b3 (L := L) (A := Bound) (n := n) 7 rfl

private theorem holds_getF {L : List ℕ} {n : ℕ} (d : Data L) (w : Fin n → ℕ)
    (x i a : Fin n) : (getF x i a).holds d.rel w d.env ↔ entry d.e (w x) (w i) (w a) := by
  rw [holds_b3]
  exact d.reads.2.2.2.2 _ _ _

private theorem holds_lenF {L : List ℕ} {n : ℕ} (d : Data L) (w : Fin n → ℕ)
    (x k : Fin n) : (lenF x k).holds d.rel w d.env ↔ lengthOf d.e (w x) (w k) := by
  rw [holds_b2]
  exact d.reads.2.2.2.1 _ _

private theorem holds_zeroF {L : List ℕ} {n : ℕ} (d : Data L) (w : Fin n → ℕ)
    (z : Fin n) : (zeroF z).holds d.rel w d.env ↔ w z = d.e 0 := by
  rw [holds_b1]
  exact d.reads.1 _

private theorem holds_succF {L : List ℕ} {n : ℕ} (d : Data L) (w : Fin n → ℕ)
    (x y : Fin n) : (succF x y).holds d.rel w d.env ↔ w y = d.e (d.e.symm (w x) + 1) := by
  rw [holds_b2]
  exact (d.numbers.1 _ _).trans (normalize d.e _ _)

private theorem holds_addF {L : List ℕ} {n : ℕ} (d : Data L) (w : Fin n → ℕ)
    (x y z : Fin n) :
    (addF x y z).holds d.rel w d.env ↔ w z = d.e (d.e.symm (w x) + d.e.symm (w y)) := by
  rw [holds_b3]
  exact (d.numbers.2.1 _ _ _).trans (normalize d.e _ _)

private theorem holds_mulF {L : List ℕ} {n : ℕ} (d : Data L) (w : Fin n → ℕ)
    (x y z : Fin n) :
    (mulF x y z).holds d.rel w d.env ↔ w z = d.e (d.e.symm (w x) * d.e.symm (w y)) := by
  rw [holds_b3]
  exact (d.numbers.2.2 _ _ _).trans (normalize d.e _ _)

private def numeral {L : List ℕ} {n : ℕ} : ℕ → Fin n → Formula L n Bound
  | 0, x => zeroF x
  | k + 1, x => exI (andF (numeral k 0) (succF 0 x.succ))

private theorem holds_numeral {L : List ℕ} (d : Data L) (k : ℕ) :
    ∀ {n : ℕ} (w : Fin n → ℕ) (x : Fin n),
      (numeral k x).holds d.rel w d.env ↔ w x = d.e k := by
  induction k with
  | zero => exact fun _ _ => holds_zeroF d _ _
  | succ k ih =>
    intro n w x
    simp only [numeral, holds_exI, holds_andF, holds_succF, ih, Fin.cons_zero, Fin.cons_succ,
      exists_eq_left, Equiv.symm_apply_apply]

private def lessF {L : List ℕ} {n : ℕ} (x y : Fin n) : Formula L n Bound :=
  exI (exI (andF (succF (Fin.succ 0) 0) (addF x.succ.succ 0 y.succ.succ)))

private theorem holds_lessF {L : List ℕ} {n : ℕ} (d : Data L) (w : Fin n → ℕ) (x y : Fin n) :
    (lessF x y).holds d.rel w d.env ↔ d.e.symm (w x) < d.e.symm (w y) := by
  simp only [lessF, holds_exI, holds_andF, holds_succF, holds_addF, Fin.cons_zero,
    Fin.cons_succ]
  simp only [exists_eq_left, Equiv.symm_apply_apply]
  simp only [← normalize]
  constructor
  · rintro ⟨k, hk⟩
    omega
  · intro h
    refine ⟨d.e (d.e.symm (w y) - d.e.symm (w x) - 1), ?_⟩
    simp only [Equiv.symm_apply_apply]
    omega

private def pairF {L : List ℕ} {n : ℕ} (x y z : Fin n) : Formula L n Bound :=
  orF (andF (lessF x y) (exI (andF (mulF y.succ y.succ 0) (addF 0 x.succ z.succ))))
    (andF (notF (lessF x y)) (exI (exI
      (andF (mulF x.succ.succ x.succ.succ (Fin.succ 0))
        (andF (addF (Fin.succ 0) x.succ.succ 0) (addF 0 y.succ.succ z.succ.succ))))))

private theorem holds_pairF {L : List ℕ} {n : ℕ} (d : Data L) (w : Fin n → ℕ) (x y z : Fin n) :
    (pairF x y z).holds d.rel w d.env ↔ w z = d.e (Nat.pair (d.e.symm (w x)) (d.e.symm (w y))) := by
  simp only [pairF, holds_orF, holds_exI, holds_andF, holds_notF, holds_lessF, holds_addF, holds_mulF,
    Fin.cons_zero, Fin.cons_succ, exists_eq_left, Equiv.symm_apply_apply]
  by_cases h : d.e.symm (w x) < d.e.symm (w y) <;> simp [Nat.pair, h]

private def eqTagF {L : List ℕ} {n : ℕ} (d i j t : Fin n) : Formula L n Bound :=
  exI (andF (pairF i.succ j.succ 0)
    (exI (andF (addF (Fin.succ 0) (Fin.succ 0) 0) (pairF d.succ.succ 0 t.succ.succ))))

private theorem holds_eqTagF {L : List ℕ} {n : ℕ} (d : Data L) (w : Fin n → ℕ)
    (a i j t : Fin n) :
    (eqTagF a i j t).holds d.rel w d.env ↔ EqTag d.e (w a) (w i) (w j) (w t) := by
  simp only [eqTagF, holds_exI, holds_andF, holds_pairF, holds_addF, Fin.cons_zero,
    Fin.cons_succ, exists_eq_left, Equiv.symm_apply_apply, EqTag, two_mul, normalize]

private def relTagF {L : List ℕ} {n : ℕ} (d i w t : Fin n) : Formula L n Bound :=
  exI (andF (pairF i.succ w.succ 0) (exI (andF (addF (Fin.succ 0) (Fin.succ 0) 0)
    (exI (andF (succF (Fin.succ 0) 0) (pairF d.succ.succ.succ 0 t.succ.succ.succ))))))

private theorem holds_relTagF {L : List ℕ} {n : ℕ} (d : Data L) (w : Fin n → ℕ)
    (a i p t : Fin n) :
    (relTagF a i p t).holds d.rel w d.env ↔ RelTag d.e (w a) (w i) (w p) (w t) := by
  simp only [relTagF, holds_exI, holds_andF, holds_pairF, holds_addF, holds_succF, Fin.cons_zero,
    Fin.cons_succ, exists_eq_left, Equiv.symm_apply_apply, RelTag, two_mul, normalize]

private def exMany {L A : List ℕ} {n : ℕ} : (k : ℕ) → Formula L (n + k) A → Formula L n A
  | 0, f => f
  | k + 1, f => exMany k (exI f)

private theorem holds_exMany {L A : List ℕ} {n : ℕ} (k : ℕ)
    (R : Relations ℕ L) (rs : Relations ℕ A) (v : Fin n → ℕ) (p : Formula L (n + k) A) :
    (exMany k p).holds R v rs ↔ ∃ x : Fin k → ℕ, p.holds R (block k x v) rs := by
  induction k with
  | zero =>
    exact ⟨fun h => ⟨Fin.elim0, h⟩, fun ⟨_, h⟩ => h⟩
  | succ k ih =>
    rw [exMany, ih]
    simp only [holds_exI]
    constructor
    · rintro ⟨x, a, h⟩
      exact ⟨Fin.cons a x, h⟩
    · rintro ⟨x, h⟩
      exact ⟨Fin.tail x, x 0, h⟩

private def orList {L A : List ℕ} {n : ℕ} : List (Formula L n A) → Formula L n A
  | [] => .falsum
  | f :: fs => orF f (orList fs)

private theorem holds_orList {L A : List ℕ} {n : ℕ} (fs : List (Formula L n A))
    (R : Relations ℕ L) (rs : Relations ℕ A) (v : Fin n → ℕ) :
    (orList fs).holds R v rs ↔ ∃ f ∈ fs, f.holds R v rs := by
  induction fs with
  | nil => simp [orList, Formula.holds]
  | cons f fs ih => simp [orList, holds_orF, ih]

private def orFin {L A : List ℕ} {n k : ℕ} (f : Fin k → Formula L n A) : Formula L n A :=
  orList ((List.finRange k).map f)

private theorem holds_orFin {L A : List ℕ} {n k : ℕ} (f : Fin k → Formula L n A)
    (R : Relations ℕ L) (rs : Relations ℕ A) (v : Fin n → ℕ) :
    (orFin f).holds R v rs ↔ ∃ i, (f i).holds R v rs := by
  simp [orFin, holds_orList]

private def selectF {L : List ℕ} {n : ℕ} (j : ℕ) (u w x : Fin n) : Formula L n Bound :=
  exI (andF (numeral j 0) (exI (exI (andF
    (getF w.succ.succ.succ (Fin.succ (Fin.succ 0)) 0)
    (andF (getF u.succ.succ.succ (Fin.succ 0) x.succ.succ.succ)
      (pairF (Fin.succ (Fin.succ 0)) (Fin.succ 0) 0))))))

private theorem holds_selectF {L : List ℕ} {n : ℕ} (d : Data L) (v : Fin n → ℕ) (j : ℕ)
    (u w x : Fin n) :
    (selectF j u w x).holds d.rel v d.env ↔
      ∃ p q, entry d.e (v w) (d.e j) q ∧ entry d.e (v u) p (v x) ∧
        q = d.e (Nat.pair j (d.e.symm p)) := by
  simp only [selectF, holds_exI, holds_andF, holds_numeral, holds_getF, holds_pairF, Fin.cons_zero,
    Fin.cons_succ, exists_eq_left, Equiv.symm_apply_apply]

private def argsF {L : List ℕ} {n : ℕ} (i : Fin L.length) (u w : Fin n) : Formula L n Bound :=
  let k := L.get i
  exMany k (andF (.namedRelation i (newVars k))
    (andFin fun j : Fin k => selectF j (oldVars k u) (oldVars k w) (newVars k j)))

private theorem holds_argsF {L : List ℕ} {n : ℕ} (d : Data L) (v : Fin n → ℕ)
    (i : Fin L.length) (u w : Fin n) :
    (argsF i u w).holds d.rel v d.env ↔ Args d.e d.rel i (v u) (v w) := by
  unfold argsF Args
  simp only [holds_exMany, holds_andF, Formula.holds, block_new, holds_andFin, holds_selectF]
  refine exists_congr fun x => and_congr_right fun _ => forall_congr' fun j => ?_
  have hu := congrFun (block_old (L.get i) x v) u
  have hw := congrFun (block_old (L.get i) x v) w
  have hx := congrFun (block_new (L.get i) x v) j
  exact exists_congr fun p => exists_congr fun q => by
    change (entry d.e ((block (L.get i) x v ∘ oldVars (L.get i)) w) (d.e j) q ∧
      entry d.e ((block (L.get i) x v ∘ oldVars (L.get i)) u) p
        ((block (L.get i) x v ∘ newVars (L.get i)) j) ∧ _) ↔ _
    rw [hw, hu, hx]

private def eqFlagF {L : List ℕ} {n : ℕ} (u t : Fin n) : Formula L n Bound :=
  exI (exI (exI (exI (andF (lenF u.succ.succ.succ.succ (Fin.succ (Fin.succ (Fin.succ 0))))
    (andF (getF u.succ.succ.succ.succ (Fin.succ (Fin.succ 0)) 0)
      (andF (getF u.succ.succ.succ.succ (Fin.succ 0) 0)
        (eqTagF (Fin.succ (Fin.succ (Fin.succ 0))) (Fin.succ (Fin.succ 0)) (Fin.succ 0)
          t.succ.succ.succ.succ)))))))

private theorem holds_eqFlagF {L : List ℕ} {n : ℕ} (d : Data L) (v : Fin n → ℕ) (u t : Fin n) :
    (eqFlagF u t).holds d.rel v d.env ↔ EqPayload d.e (v u) (v t) := by
  simp only [eqFlagF, EqPayload, holds_exI, holds_andF, holds_lenF, holds_getF, holds_eqTagF,
    Fin.cons_zero, Fin.cons_succ]

private def namedFlagF {L : List ℕ} {n : ℕ} (i : Fin L.length) (u t : Fin n) : Formula L n Bound :=
  exI (exI (exI (andF (numeral i 0) (exI (andF (numeral (L.get i) 0)
     (andF (lenF u.succ.succ.succ.succ (Fin.succ (Fin.succ (Fin.succ 0))))
       (andF (lenF (Fin.succ (Fin.succ 0)) 0)
         (andF (argsF i u.succ.succ.succ.succ (Fin.succ (Fin.succ 0)))
           (relTagF (Fin.succ (Fin.succ (Fin.succ 0))) (Fin.succ 0) (Fin.succ (Fin.succ 0))
             t.succ.succ.succ.succ)))))))))

private theorem holds_namedFlagF {L : List ℕ} {n : ℕ} (d : Data L) (v : Fin n → ℕ)
    (sym : Fin L.length) (u t : Fin n) :
    (namedFlagF sym u t).holds d.rel v d.env ↔ NamedPayload d.e d.rel sym (v u) (v t) := by
  simp only [namedFlagF, NamedPayload, holds_exI, holds_andF, holds_lenF, holds_numeral, holds_argsF,
    holds_relTagF, Fin.cons_zero, Fin.cons_succ, exists_eq_left]

private def allFlagsF {L : List ℕ} : Formula L 0 Bound :=
  .allIndividuals (.allIndividuals
    (iffF (b2 6 rfl 1 0) (orF (eqFlagF 1 0) (orFin fun i => namedFlagF i 1 0))))

private theorem holds_flag_head {L : List ℕ} (d : Data L) (v : Fin 2 → ℕ) :
    (b2 6 rfl 1 0).holds d.rel v d.env ↔ d.profile 4 ![v 1, v 0] := by
  rw [holds_b2]
  rfl

theorem certificate : OMA.P_mo_506971_R1_H2_R1_H2_R1_H2.ProfileBridge.H3 := by
  intro L
  refine ⟨allFlagsF, ?_⟩
  intro R T S P M e U Len At he hc
  let d : Data L := ⟨R, T, S, P, M, e, U, Len, At, he, hc⟩
  change allFlagsF.holds d.rel Fin.elim0 d.env ↔ _
  simp only [allFlagsF, Formula.holds, holds_iffF, holds_flag_head, holds_orF, holds_orFin,
    holds_eqFlagF, holds_namedFlagF, Fin.cons_zero, Fin.cons_one, flagClause]
  exact forall_congr' fun u => forall_congr' fun t =>
    iff_congr Iff.rfl (flags_iff e R u t).symm

end OMA.P_mo_506971_R1_H2_R1_H2_R1_H2.FlagCertificate

end

theorem OMA.solution : OMA.R_mo_506971_R1_H2_R1_H2_R1.H2 :=
  OMA.P_mo_506971_R1_H2_R1_H2_R1_H2.PresentationBridge.main
    (OMA.P_mo_506971_R1_H2_R1_H2_R1_H2.ProfileBridge.main
      OMA.P_mo_506971_R1_H2_R1_H2_R1_H2.TupleCertificate.certificate
      OMA.P_mo_506971_R1_H2_R1_H2_R1_H2.OrbitCertificate.certificate
      OMA.P_mo_506971_R1_H2_R1_H2_R1_H2.FlagCertificate.certificate)
    OMA.P_mo_506971_R1_H2_R1_H2_R1_H2.PresentationCertificate.certificate
