import OMAStatements.S_mo_353781

section

open OMA.S_mo_353781

variable {A : Type} {E : A → A → Prop}

theorem coinc (φ : Fm) : ∀ v w : ℕ → A, (∀ i ∈ φ.fv, v i = w i) → (φ.sat E v ↔ φ.sat E w) := by
  induction φ with
  | neg _ ih => exact fun v w h => not_congr (ih v w h)
  | and _ _ ih ih' =>
    exact fun v w h => and_congr (ih v w fun i hi => h i (by simp [Fm.fv, hi]))
      (ih' v w fun i hi => h i (by simp [Fm.fv, hi]))
  | ex k _ ih =>
    exact fun v w h => exists_congr fun x => ih _ _ fun i hi => by
      by_cases i = k <;> simp_all [Fm.fv, Function.update_of_ne]
  | _ => intro v w h; simp_all [Fm.sat, Fm.fv]

theorem clo_iff {φ : Fm} (h : φ.fv = ∅) (v : ℕ → A) : Models A E φ ↔ φ.sat E v :=
  ⟨fun H => H v, fun H w => (coinc φ w v (by simp [h])).2 H⟩

/-- Renaming all variables. -/
def rn (f : ℕ → ℕ) : Fm → Fm
  | .eq i j => .eq (f i) (f j)
  | .mem i j => .mem (f i) (f j)
  | .neg φ => .neg (rn f φ)
  | .and φ ψ => .and (rn f φ) (rn f ψ)
  | .ex i φ => .ex (f i) (rn f φ)

theorem rn_sat {f : ℕ → ℕ} (hf : Function.Injective f) (φ : Fm) :
    ∀ v : ℕ → A, (rn f φ).sat E v ↔ φ.sat E (v ∘ f) := by
  induction φ with
  | neg _ ih => exact fun v => not_congr (ih v)
  | and _ _ ih ih' => exact fun v => and_congr (ih v) (ih' v)
  | ex k _ ih => exact fun v => exists_congr fun x => by rw [ih, Function.update_comp_eq_of_injective _ hf]
  | _ => exact fun _ => .rfl

theorem rn_d0 {f : ℕ → ℕ} (hf : Function.Injective f) {φ : Fm} (h : IsD0 φ) : IsD0 (rn f φ) := by
  induction h <;> constructor <;> first | exact hf.ne ‹_› | assumption

theorem rn_fv {f : ℕ → ℕ} (hf : Function.Injective f) (φ : Fm) : (rn f φ).fv = φ.fv.image f := by
  induction φ <;> simp [rn, Fm.fv, Finset.image_union, *]

/-! ### Blocks of quantifiers -/

theorem exs_sat (l : List ℕ) (φ : Fm) : ∀ v : ℕ → A,
    (exs l φ).sat E v ↔ ∃ w : ℕ → A, (∀ i, i ∉ l → w i = v i) ∧ φ.sat E w := by
  induction l with
  | nil => exact fun v => ⟨fun h => ⟨v, fun _ _ => rfl, h⟩, fun ⟨w, h1, h2⟩ => funext (fun i => h1 i (by simp)) ▸ h2⟩
  | cons k l ih =>
    refine fun v => ⟨fun ⟨a, ha⟩ => ?_, fun ⟨w, h1, h2⟩ => ⟨w k, (ih _).2 ⟨w, fun i hi => ?_, h2⟩⟩⟩
    · obtain ⟨w, h1, h2⟩ := (ih _).1 ha
      exact ⟨w, fun i hi => by simp_all [Function.update_of_ne], h2⟩
    · by_cases i = k <;> simp_all

theorem alls_sat (l : List ℕ) (φ : Fm) : ∀ v : ℕ → A,
    (alls l φ).sat E v ↔ ∀ w : ℕ → A, (∀ i, i ∉ l → w i = v i) → φ.sat E w := by
  have : ∀ v : ℕ → A, (alls l φ).sat E v ↔ ¬(exs l φ.neg).sat E v := by
    induction l <;> simp [alls, exs, Fm.sat, *]
  simp [this, exs_sat, Fm.sat]

theorem exs_fv (l : List ℕ) (φ : Fm) (i : ℕ) :
    (i ∈ (exs l φ).fv ↔ i ∈ φ.fv ∧ i ∉ l) ∧ (i ∈ (alls l φ).fv ↔ i ∈ φ.fv ∧ i ∉ l) := by
  induction l <;> simp [exs, alls, Fm.fv, *] <;> tauto

theorem rn_exs (f : ℕ → ℕ) (l : List ℕ) (φ : Fm) :
    rn f (exs l φ) = exs (l.map f) (rn f φ) ∧ rn f (alls l φ) = alls (l.map f) (rn f φ) := by
  induction l <;> simp_all [exs, alls, rn]

/-! ### The implication of a Sigma_2 and a Pi_2 sentence is Pi_2 -/

def ev2 := (2 * ·)
def od2 := (2 * · + 1)

theorem ev2_inj : Function.Injective ev2 := fun _ _ => by simp [ev2]
theorem od2_inj : Function.Injective od2 := fun _ _ => by simp [od2]

/-- Even variables from `a`, odd variables from `b`. -/
def mx (a b : ℕ → A) (i : ℕ) : A := if i % 2 = 0 then a i else b i

theorem mx_ev (a b : ℕ → A) : mx a b ∘ ev2 = a ∘ ev2 := funext fun i => if_pos (by simp [ev2])
theorem mx_od (a b : ℕ → A) : mx a b ∘ od2 = b ∘ od2 := funext fun i => if_neg (by simp only [od2]; omega)

theorem mem_ev {l : List ℕ} {i : ℕ} (h : ¬ i % 2 = 0) : i ∉ l.map ev2 := fun h' => by
  obtain ⟨j, _, rfl⟩ := List.mem_map.1 h'; simp [ev2] at h

theorem mem_od {l : List ℕ} {i : ℕ} (h : i % 2 = 0) : i ∉ l.map od2 := fun h' => by
  obtain ⟨j, _, rfl⟩ := List.mem_map.1 h'; simp only [od2] at h; omega

theorem rn_models {f : ℕ → ℕ} (hf : Function.Injective f) {φ : Fm} (h : φ.fv = ∅) (v : ℕ → A) :
    Models A E φ ↔ (rn f φ).sat E v := by
  rw [rn_sat hf, clo_iff h (v ∘ f)]

theorem imp_pi2 {σ π : Fm} (hσ : IsSigma2 σ) (hπ : IsPi2 π) :
    ∃ χ : Fm, IsPi2 χ ∧ ∀ (A : Type) (E : A → A → Prop), Models A E χ ↔ (Models A E σ → Models A E π) := by
  obtain ⟨cσ, xs, ys, δ, hδ, rfl⟩ := hσ
  obtain ⟨cπ, us, vs, ε, hε, rfl⟩ := hπ
  refine ⟨_, ⟨?_, xs.map ev2 ++ us.map od2, ys.map ev2 ++ vs.map od2, _,
    .neg (.and (rn_d0 ev2_inj hδ) (.neg (rn_d0 od2_inj hε))), rfl⟩, fun A E => ?_⟩
  · ext i
    simp only [exs_fv, Fm.fv, Finset.mem_union, rn_fv ev2_inj, rn_fv od2_inj, Finset.mem_image, List.mem_append,
      Finset.notMem_empty, iff_false]
    rintro ⟨⟨⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩, h1⟩, h2⟩ <;>
      simp_all [Finset.eq_empty_iff_forall_notMem, exs_fv, ev2_inj, od2_inj]
  have kσ := rn_models (E := E) ev2_inj cσ
  have kπ := rn_models (E := E) od2_inj cπ
  simp only [Models, rn_exs, alls_sat, exs_sat, Fm.sat, rn_sat ev2_inj, rn_sat od2_inj, List.mem_append, not_or,
    and_imp, not_and, not_not] at kσ kπ ⊢
  constructor
  · intro H hσ u
    refine (kπ u).2 (fun b _ => ?_) u
    obtain ⟨a, ha, hδa⟩ := (kσ b).1 hσ
    obtain ⟨w, hw, h⟩ := H a a fun _ _ _ => rfl
    exact ⟨mx b w, fun i hi => ite_eq_left_iff.2 fun h' => (hw i (mem_ev h') hi).trans (ha i (mem_ev h')),
      mx_od b w ▸ h (mx_ev w a ▸ hδa (mx w a) fun i hi => ite_eq_right_iff.2 fun h' => hw i hi (mem_od h'))⟩
  · intro H v w hw
    by_contra hn
    push Not at hn
    obtain ⟨b, hb, h⟩ := (kπ w).1 (H ((kσ w).2 ⟨w, fun _ _ => rfl, fun a' ha' => (hn a' fun i hi _ => ha' i hi).1⟩))
      w fun _ _ => rfl
    exact (hn b fun i _ hi => hb i hi).2 h

/-- A false Pi_2 sentence. -/
theorem bot_pi2 : ∃ β : Fm, IsPi2 β ∧ ∀ T, Consistent T ↔ ¬ Entails T β :=
  ⟨alls [0] (exs [] (.neg (.eq 0 0))), ⟨by decide, _, _, _, .neg (.eq 0 0), rfl⟩, fun _ =>
    ⟨fun ⟨A, E, ⟨a⟩, hT⟩ H => H A E ⟨a⟩ hT (fun _ => a) ⟨a, fun h => h rfl⟩,
      fun H => not_not.1 fun H' => H fun A E hA hT => (H' ⟨A, E, hA, hT⟩).elim⟩⟩

/-! ### Satisfaction in a set -/

/-- Relativization to the set in variable 0, the other variables being shifted. -/
def rl : Fm → Fm
  | .eq i j => .eq (i + 1) (j + 1)
  | .mem i j => .mem (i + 1) (j + 1)
  | .neg φ => .neg (rl φ)
  | .and φ ψ => .and (rl φ) (rl ψ)
  | .ex i φ => .ex (i + 1) (.and (.mem (i + 1) 0) (rl φ))

theorem rl_d0 (φ : Fm) : IsD0 (rl φ) := by
  induction φ <;> constructor <;> first | assumption | exact Nat.succ_ne_zero _

theorem rl_fv (φ : Fm) : ∀ i, i + 1 ∈ (rl φ).fv → i ∈ φ.fv := by
  induction φ <;> simp [rl, Fm.fv] <;> aesop

theorem rl_sat (s : A) (φ : Fm) : ∀ (v : ℕ → A) (w : ℕ → {a : A // E a s}), v 0 = s → (∀ i, v (i + 1) = (w i).1) →
    ((rl φ).sat E v ↔ φ.sat (fun a b : {a : A // E a s} => E a.1 b.1) w) := by
  induction φ with
  | neg _ ih => exact fun v w h0 h => not_congr (ih v w h0 h)
  | and _ _ ih ih' => exact fun v w h0 h => and_congr (ih v w h0 h) (ih' v w h0 h)
  | ex k a ih =>
    intro v w h0 h
    have key : ∀ x (hx : E x s), _ ↔ _ := fun x hx => ih (Function.update v (k + 1) x) (Function.update w k ⟨x, hx⟩)
      (by rw [Function.update_of_ne (Nat.succ_ne_zero k).symm, h0]) fun i => by by_cases i = k <;> simp_all
    simp only [rl, Fm.sat, Function.update_self, Function.update_of_ne (Nat.succ_ne_zero k).symm, h0]
    exact ⟨fun ⟨x, hx, h1⟩ => ⟨⟨x, hx⟩, (key x hx).1 h1⟩, fun ⟨⟨x, hx⟩, h1⟩ => ⟨x, hx, (key x hx).2 h1⟩⟩
  | _ => intro v w _ h; simp only [rl, Fm.sat, h, Subtype.ext_iff]

theorem set_model (φ : Fm) (h : φ.fv = ∅) : ∃ σ : Fm, IsSigma2 σ ∧ SaysSetModel σ φ := by
  have hc : (exs [0] (alls [] (.and (.ex 1 (.and (.mem 1 0) (.eq 1 1))) (rl φ)))).fv = ∅ := by
    ext (_ | j)
    · simp [exs, alls, Fm.fv]
    · have := rl_fv φ j; simp_all [exs, alls, Fm.fv]
  refine ⟨_, ⟨hc, _, _, _, .and (.bex (by decide) (.eq 1 1)) (rl_d0 φ), rfl⟩, fun A E ⟨a₀⟩ => ?_⟩
  rw [clo_iff hc fun _ => a₀]
  simp [exs, alls, Fm.sat]
  refine exists_congr fun s => and_congr_right fun ⟨b, hb⟩ => ?_
  rw [clo_iff h (fun _ => ⟨b, hb⟩), ← rl_sat s φ (fun i => if i = 0 then s else b) (fun _ => ⟨b, hb⟩) rfl fun _ => rfl]
  exact coinc _ _ _ fun i hi => by rcases i with _ | j; simp; exact absurd (rl_fv φ j hi) (by simp [h])

theorem OMA.solution : type_of% @OMA.S_mo_353781.main := by
  refine ⟨fun T S h σ hσ => ?_, set_model⟩
  have key : SamePi2 (insert σ T) (insert σ S) := fun π hπ => by
    obtain ⟨χ, hχ, e⟩ := imp_pi2 hσ hπ
    have (T : Set Fm) : Entails (insert σ T) π ↔ Entails T χ :=
      ⟨fun H A E hA hT => (e A E).2 fun hσ => H A E hA (Set.forall_mem_insert.2 ⟨hσ, hT⟩),
        fun H A E hA hT => (e A E).1 (H A E hA (Set.forall_mem_insert.1 hT).2) (Set.forall_mem_insert.1 hT).1⟩
    rw [this, this, h χ hχ]
  obtain ⟨β, hβ, hn⟩ := bot_pi2
  exact ⟨key, by rw [hn, hn, key β hβ]⟩

end
