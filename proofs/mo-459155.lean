import OMAStatements.S_mo_459155

namespace OMA.P459155

open OMA.S_mo_459155 Function

/-! ### ultraproducts -/

section Ultra
variable {ι : Type} (U : Ultrafilter ι) (M : ι → Arith) (𝒮 : ∀ i, Set (Set (M i).C))

def Q : Arith where
  C := Quotient (Filter.productSetoid U fun i => (M i).C)
  zero := ⟦fun i => (M i).zero⟧
  succ := Quotient.map (fun a i => (M i).succ (a i)) fun _ _ h => Filter.Eventually.mono h fun i => congrArg (M i).succ
  add := Quotient.map₂ (fun a b i => (M i).add (a i) (b i)) fun _ _ h _ _ h' =>
    (Filter.Eventually.and h h').mono fun i h => congrArg₂ (M i).add h.1 h.2
  mul := Quotient.map₂ (fun a b i => (M i).mul (a i) (b i)) fun _ _ h _ _ h' =>
    (Filter.Eventually.and h h').mono fun i h => congrArg₂ (M i).mul h.1 h.2

def cl (a : ∀ i, (M i).C) : (Q U M).C := ⟦a⟧

theorem cl_eq {a b : ∀ i, (M i).C} : cl U M a = cl U M b ↔ ∀ᶠ i in U, a i = b i := Quotient.eq

/-- internal sets -/
def int (X : ∀ i, Set (M i).C) : Set (Q U M).C := {q | ∃ a, cl U M a = q ∧ ∀ᶠ i in U, a i ∈ X i}

theorem mem_int {X : ∀ i, Set (M i).C} {a : ∀ i, (M i).C} : cl U M a ∈ int U M X ↔ ∀ᶠ i in U, a i ∈ X i :=
  ⟨fun ⟨_, hb, h⟩ => (((cl_eq U M).1 hb).and h).mono fun _ h => h.1 ▸ h.2, fun h => ⟨a, rfl, h⟩⟩

def ISet : Set (Set (Q U M).C) := Set.range fun A : ∀ i, 𝒮 i => int U M fun i => A i

theorem val_cl (v : ℕ → ∀ i, (M i).C) (t : Tm) :
    t.val (Q U M) (cl U M ∘ v) = cl U M fun i => t.val (M i) (eval i ∘ v) := by
  induction t <;> simp only [Tm.val, *] <;> rfl

theorem epsS {α : Type} {S : Set α} [Nonempty S] (p : α → Prop) (h : p ↑(Classical.epsilon fun A : S => ¬ p A)) (a)
    (ha : a ∈ S) : p a :=
  not_not.1 fun h' => Classical.epsilon_spec (p := fun A : S => ¬ p A) ⟨⟨a, ha⟩, h'⟩ h

theorem los [∀ i, Nonempty (𝒮 i)] (φ : Fm) : ∀ (v : ℕ → ∀ i, (M i).C) (X : ℕ → ∀ i, Set (M i).C),
    Sat (Q U M) (ISet U M 𝒮) φ (cl U M ∘ v) (int U M ∘ X) ↔
      ∀ᶠ i in U, Sat (M i) (𝒮 i) φ (eval i ∘ v) (eval i ∘ X) := by
  induction φ with
  | all k φ ih =>
    intro v X
    simp only [Sat]
    refine ⟨fun h => ?_, fun h q => ?_⟩
    · have h1 := h (cl U M fun i => @Classical.epsilon _ ⟨(M i).zero⟩ fun a =>
        ¬ Sat (M i) (𝒮 i) φ (update (eval i ∘ v) k a) (eval i ∘ X))
      rw [← comp_update, ih] at h1
      exact h1.mono fun i h2 => Classical.byContradiction fun h3 =>
        Classical.epsilon_spec (not_forall.1 h3) (by rwa [comp_update] at h2)
    · obtain ⟨a, rfl⟩ : ∃ a, cl U M a = q := Quotient.exists_rep q
      rw [← comp_update, ih]
      exact h.mono fun i hi => by rw [comp_update]; exact hi (a i)
  | allSet k φ ih =>
    intro v X
    simp only [Sat]
    refine ⟨fun h => ?_, fun h _ ⟨A, hA⟩ => ?_⟩
    · have h1 := h _ ⟨fun i => Classical.epsilon fun A : 𝒮 i =>
        ¬ Sat (M i) (𝒮 i) φ (eval i ∘ v) (update (eval i ∘ X) k A), rfl⟩
      rw [← comp_update, ih] at h1
      exact h1.mono fun i h2 => epsS _ (by rwa [comp_update] at h2)
    · rw [← hA, ← comp_update, ih]
      exact h.mono fun i hi => by rw [comp_update]; exact hi _ (A i).2
  | _ =>
    intro v X
    simp only [Sat, val_cl, cl_eq, mem_int, comp_apply, eval, Ultrafilter.eventually_not, Filter.eventually_and, *]

theorem ultra_model {T Φ : Set Fm} {F : ι → Set Fm} (h : ∀ i, IsModel T (F i) (M i) (𝒮 i))
    (hF : ∀ φ ∈ Φ, ∀ᶠ i in U, φ ∈ F i) : IsModel T Φ (Q U M) (ISet U M 𝒮) := by
  have _ : ∀ i, Nonempty (𝒮 i) := fun i => (h i).1.to_subtype
  have env : ∀ (v : ℕ → (Q U M).C) (E : ℕ → Set (Q U M).C), (∀ n, E n ∈ ISet U M 𝒮) →
      ∃ (v' : ℕ → ∀ i, (M i).C) (X : ℕ → ∀ i, Set (M i).C), (∀ n i, X n i ∈ 𝒮 i) ∧
        v = cl U M ∘ v' ∧ E = int U M ∘ X := by
    intro v E hE
    choose A hA using hE
    choose v' hv' using fun n => Quotient.exists_rep (v n)
    exact ⟨v', fun n i => A n i, fun n i => (A n i).2, funext fun n => (hv' n).symm, funext fun n => (hA n).symm⟩
  refine ⟨Set.range_nonempty _, fun φ hφ v E hE => ?_, fun φ hφ k v E hE => ?_⟩ <;>
    obtain ⟨v', X, hX, rfl, rfl⟩ := env v E hE
  · rw [los]
    exact .of_forall fun i => (h i).2 φ hφ (fun n => v' n i) (fun n => X n i) fun n => hX n i
  · classical
    refine ⟨fun i => if hi : φ ∈ F i then ⟨_, (h i).3 φ hi k (fun n => v' n i) (fun n => X n i) fun n => hX n i⟩
      else Classical.arbitrary _, Set.ext fun q => ?_⟩
    obtain ⟨a, rfl⟩ : ∃ a, cl U M a = q := Quotient.exists_rep q
    refine (mem_int U M).trans ?_
    rw [Set.mem_setOf_eq, ← comp_update, los]
    exact Filter.eventually_congr ((hF φ hφ).mono fun i hi => by
      simp only [dif_pos hi, comp_update, Set.mem_setOf_eq] <;> rfl)

end Ultra

theorem cmono {T Φ Ψ : Set Fm} (h : Φ ⊆ Ψ) : Consistent T Ψ → Consistent T Φ :=
  fun ⟨M, 𝒮, hM⟩ => ⟨M, 𝒮, hM.1, hM.2, fun φ hφ => hM.3 φ (h hφ)⟩

theorem compact (T Φ : Set Fm) : Consistent T Φ ↔ ∀ F : Finset Fm, (F : Set Fm) ⊆ Φ → Consistent T F := by
  classical
  refine ⟨fun h F hF => cmono hF h, fun h => ?_⟩
  choose M 𝒮 hM using fun F : Finset Fm => h (F.filter (· ∈ Φ)) fun φ hφ => (Finset.mem_filter.1 hφ).2
  exact ⟨_, _, ultra_model (.of .atTop) M 𝒮 hM fun φ hφ => Ultrafilter.of_le _
    (Filter.eventually_atTop.2 ⟨{φ}, fun F hF => Finset.mem_filter.2 ⟨hF (Finset.mem_singleton_self φ), hφ⟩⟩)⟩

/-! ### definable sets -/

def Tm.ren (f : ℕ → ℕ) : Tm → Tm
  | .var i => .var (f i)
  | .zero => .zero
  | .succ t => .succ (Tm.ren f t)
  | .add t s => .add (Tm.ren f t) (Tm.ren f s)
  | .mul t s => .mul (Tm.ren f t) (Tm.ren f s)

def Fm.ren (f : ℕ → ℕ) : Fm → Fm
  | .eq t s => .eq (Tm.ren f t) (Tm.ren f s)
  | .mem t i => .mem (Tm.ren f t) i
  | .neg φ => .neg (Fm.ren f φ)
  | .and φ ψ => .and (Fm.ren f φ) (Fm.ren f ψ)
  | .all i φ => .all (f i) (Fm.ren f φ)
  | .allSet i φ => .allSet i (Fm.ren f φ)

variable {M : Arith} {α : Type}

theorem val_ren (f : ℕ → ℕ) (v : ℕ → M.C) (t : Tm) : (Tm.ren f t).val M v = t.val M (v ∘ f) := by
  induction t <;> simp only [Tm.ren, Tm.val, *] <;> rfl

theorem sat_ren {f : ℕ → ℕ} (hf : Injective f) {𝒮 : Set (Set M.C)} (φ : Fm) : ∀ (v : ℕ → M.C) E,
    Sat M 𝒮 (Fm.ren f φ) v E ↔ Sat M 𝒮 φ (v ∘ f) E := by
  induction φ <;> intro v E <;> simp only [Fm.ren, Sat, val_ren, update_comp_eq_of_injective _ hf, *]

theorem fo_ren (f : ℕ → ℕ) (φ : Fm) : φ.FirstOrder → (Fm.ren f φ).FirstOrder := by
  induction φ <;> simp_all [Fm.ren, Fm.FirstOrder]

theorem fo_indep {𝒮 : Set (Set M.C)} (φ : Fm) : φ.FirstOrder → ∀ v E, Sat M 𝒮 φ v E ↔ Sat M ∅ φ v fun _ => ∅ := by
  induction φ <;> intro h v E <;> simp_all [Sat, Fm.FirstOrder]

theorem fo_level (φ : Fm) : φ.FirstOrder → φ.setQuantifiers = 0 := by
  induction φ <;> intro h <;> simp_all [Fm.FirstOrder, Fm.setQuantifiers]

/-- merge two assignments: even places from `v`, odd places from `w` -/
def mg (v w : ℕ → α) (n : ℕ) : α := if n % 2 = 0 then v (n / 2) else w (n / 2)

theorem mg_even (v w : ℕ → α) : mg v w ∘ (2 * ·) = v := by
  funext n; simp only [comp, mg]; split_ifs <;> first | omega | (congr 1; omega)

theorem mg_odd (v w : ℕ → α) : mg v w ∘ (2 * · + 1) = w := by
  funext n; simp only [comp, mg]; split_ifs <;> first | omega | (congr 1; omega)

theorem mg_upd_even (v w : ℕ → α) (i : ℕ) (a : α) : update (mg v w) (2 * i) a = mg (update v i a) w := by
  funext n; simp only [mg, update_apply]; split_ifs <;> first | rfl | omega

theorem mg_upd_odd (v w : ℕ → α) (i : ℕ) (a : α) : update (mg v w) (2 * i + 1) a = mg v (update w i a) := by
  funext n; simp only [mg, update_apply]; split_ifs <;> first | rfl | omega

/-- a formula without set quantifiers whose set parameters are definable is equivalent to a first order one -/
theorem eliminate (E : ℕ → Set M.C) (hE : ∀ n, Definable M (E n)) : ∃ w : ℕ → M.C, ∀ φ : Fm,
    φ.setQuantifiers = 0 → ∃ ψ : Fm, ψ.FirstOrder ∧ ∀ v, Sat M {X | Definable M X} φ v E ↔ Sat M ∅ ψ (mg v w) fun _ => ∅ := by
  choose χ hχ j w hw using hE
  have i2 : Injective (2 * ·) := fun a b h => by simpa using h
  have i3 : Injective (2 * · + 1) := fun a b h => by simpa using h
  have ip : ∀ k, Injective (Nat.pair k) := fun k a b h => (Nat.pair_eq_pair.1 h).2
  refine ⟨fun n => w n.unpair.1 n.unpair.2, fun φ => ?_⟩
  induction φ with
  | eq t s => exact fun _ => ⟨Fm.ren (2 * ·) (.eq t s), trivial, fun v => by rw [sat_ren i2, mg_even]; rfl⟩
  | mem t k =>
    refine fun _ => ⟨.all (2 * k.pair (j k) + 1) (.imp (.eq (Tm.ren (2 * · + 1) (Tm.ren k.pair (.var (j k))))
      (Tm.ren (2 * ·) t)) (Fm.ren (2 * · + 1) (Fm.ren k.pair (χ k)))), ⟨trivial, fo_ren _ _ (fo_ren _ _ (hχ k))⟩,
      fun v => ?_⟩
    have e : (fun n : ℕ => w n.unpair.1 n.unpair.2) ∘ k.pair = w k := funext fun m => by simp
    simp only [hw, Set.mem_setOf_eq, Fm.imp, Sat, Tm.val, sat_ren i3, sat_ren (ip k), val_ren, mg_upd_odd, mg_even,
      mg_odd, update_comp_eq_of_injective _ (ip k), e, update_self, not_and, not_not, forall_eq]
  | neg φ ih =>
    intro h
    obtain ⟨ψ, hψ, H⟩ := ih h
    exact ⟨.neg ψ, hψ, fun v => not_congr (H v)⟩
  | and φ φ' ih ih' =>
    intro h
    simp only [Fm.setQuantifiers, Nat.add_eq_zero_iff] at h
    obtain ⟨ψ, hψ, H⟩ := ih h.1
    obtain ⟨ψ', hψ', H'⟩ := ih' h.2
    exact ⟨.and ψ ψ', ⟨hψ, hψ'⟩, fun v => and_congr (H v) (H' v)⟩
  | all i φ ih =>
    intro h
    obtain ⟨ψ, hψ, H⟩ := ih h
    exact ⟨.all (2 * i) ψ, hψ, fun v => forall_congr' fun a => by rw [mg_upd_even]; exact H _⟩
  | allSet i φ ih => intro h; simp [Fm.setQuantifiers] at h

theorem basic_fo : ∀ φ ∈ basic, φ.FirstOrder := by
  simp [basic, Fm.FirstOrder, Fm.imp]

theorem sat_induction {𝒮 : Set (Set M.C)} (v : ℕ → M.C) (E : ℕ → Set M.C) :
    Sat M 𝒮 induction v E ↔ (M.zero ∈ E 0 → (∀ a ∈ E 0, M.succ a ∈ E 0) → ∀ a, a ∈ E 0) := by
  simp only [induction, Fm.imp, Sat, Tm.val, update_self, not_and, not_not, and_imp]

theorem expand (hM : IsPA M) : IsModel ∅ (level 0) M {X | Definable M X} where
  nonempty := ⟨_, .eq .zero .zero, trivial, 0, fun _ => M.zero, rfl⟩
  ax := by
    rintro φ ((hφ | rfl) | hφ) v E hE
    · exact (fo_indep φ (basic_fo φ hφ) v E).2 (hM.1 φ hφ v)
    · rw [sat_induction]; exact hM.2 _ (hE 0)
    · exact absurd hφ (Set.notMem_empty φ)
  comprehension := by
    intro φ hφ i v E hE
    obtain ⟨w, hw⟩ := eliminate E hE
    obtain ⟨ψ, hψ, h⟩ := hw φ (Nat.le_zero.1 hφ)
    exact ⟨ψ, hψ, 2 * i, mg v w, Set.ext fun a => by simp only [Set.mem_setOf_eq, h, mg_upd_even]⟩

theorem reduct {𝒮 : Set (Set M.C)} (h : IsModel ∅ (level 0) M 𝒮) : IsPA M := by
  obtain ⟨A, hA⟩ := h.1
  refine ⟨fun φ hφ v => (fo_indep φ (basic_fo φ hφ) v _).1 (h.2 φ (Or.inl (Or.inl hφ)) v (fun _ => A) fun _ => hA), ?_⟩
  rintro X ⟨φ, hφ, i, v, rfl⟩
  have := h.2 induction (Or.inl (Or.inr rfl)) v _ fun _ => h.3 φ (fo_level φ hφ).le i v (fun _ => A) fun _ => hA
  simpa only [Set.mem_setOf_eq, sat_induction, fo_indep (𝒮 := 𝒮) φ hφ] using this

end OMA.P459155

open OMA.S_mo_459155 OMA.P459155 in
theorem OMA.solution : type_of% @OMA.S_mo_459155.main := by
  refine ⟨compact, fun T h0 h1 => ?_, fun _ => expand, fun φ hφ => ⟨fun h M hM v => (fo_indep φ hφ v _).1
    (h M _ (expand hM) v fun _ => ∅), fun h M 𝒮 hM v E => (fo_indep φ hφ v E).2 (h M (reduct hM) v)⟩, ?_⟩
  · classical
    have hex : ∃ n, ¬ Consistent T (level n) := not_forall.1 fun hn => h1 ((compact T _).2 fun F _ =>
      cmono (fun φ hφ => Finset.le_sup (f := Fm.setQuantifiers) hφ) (hn _))
    obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n + 1 := Nat.exists_eq_succ_of_ne_zero fun h => Nat.find_spec hex (h ▸ h0)
    have hs := hn ▸ Nat.find_spec hex
    refine ⟨n, fun m => ⟨fun h => not_lt.1 fun hlt => hs (cmono (fun φ hφ =>
      le_trans (show φ.setQuantifiers ≤ n + 1 from hφ) hlt) h), fun h => not_not.1 (Nat.find_min hex (by omega))⟩, ?_⟩
    rw [compact] at hs
    push Not at hs
    obtain ⟨F, hF, hF'⟩ := hs
    refine ⟨F.filter fun φ => φ.setQuantifiers = n + 1, fun φ h => (Finset.mem_filter.1 h).2, fun M 𝒮 hM => ?_⟩
    by_contra hc
    push Not at hc
    refine hF' ⟨M, 𝒮, hM.1, hM.2, fun φ hφ i v E hE => ?_⟩
    by_cases hq : φ.setQuantifiers = n + 1
    · exact hc φ (Finset.mem_filter.2 ⟨hφ, hq⟩) i v E hE
    · exact hM.3 φ (show φ.setQuantifiers ≤ n by have : φ.setQuantifiers ≤ n + 1 := hF hφ; omega) i v E hE
  · refine ⟨⟨ℕ, 0, Nat.succ, Nat.add, Nat.mul⟩, Set.univ, ⟨∅, trivial⟩, ?_, fun _ _ _ _ _ _ => trivial⟩
    rintro φ (((rfl | rfl | rfl | rfl | rfl | rfl) | rfl) | h) v E -
    all_goals first
      | exact rfl
      | exact absurd h (Set.notMem_empty φ)
      | (rw [sat_induction]; exact fun h1 h2 a => Nat.rec h1 (fun n hn => h2 n hn) a)
      | simp [Sat, Fm.imp, Tm.val]
