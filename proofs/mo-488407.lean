import OMAStatements.S_mo_488407

/-!
Source: https://mathoverflow.net/questions/488407
Credit: @Kay0k1

Separation from an injective replacement scheme: send each element x of a to x when it is wanted
and to x ∪ {a} otherwise, then intersect the image with a.
Replacement for maps that are not injective: replace the fibres, which are subsets of a.
Definable relations are handled through parameters `u : M → M`, uniformly in the places of the
variables, so that substituting variables and parameters is definitional.
-/

namespace OMA.S_mo_488407

open FirstOrder Language Sum

/-! ### Definability toolkit -/

section Tool

variable {M : Type} [Lset.Structure M] {α : Type}

def D (P : (α → M) → Prop) : Prop := ∃ φ : Lset.Formula α, ∀ v, φ.Realize v ↔ P v

variable {P Q : (α → M) → Prop}

lemma D_imp : D P → D Q → D fun v => P v → Q v
  | ⟨φ, h⟩, ⟨ψ, k⟩ => ⟨φ.imp ψ, fun v => imp_congr (h v) (k v)⟩

lemma D_not : D P → D fun v => ¬P v
  | ⟨φ, h⟩ => ⟨φ.not, fun v => not_congr (h v)⟩

lemma D_and (hP : D P) (hQ : D Q) : D fun v => P v ∧ Q v := by
  simpa using D_not (D_imp hP (D_not hQ))

lemma D_or (hP : D P) (hQ : D Q) : D fun v => P v ∨ Q v := by
  simpa only [or_iff_not_imp_left] using D_imp (D_not hP) hQ

lemma D_iff (hP : D P) (hQ : D Q) : D fun v => (P v ↔ Q v) := by
  simpa only [iff_iff_implies_and_implies] using D_and (D_imp hP hQ) (D_imp hQ hP)

lemma D_all {P : (α → M) → M → Prop} : D (fun w : α ⊕ Unit → M => P (w ∘ inl) (w (inr ()))) →
    D fun v => ∀ x, P v x
  | ⟨φ, h⟩ => ⟨φ.iAlls Unit, fun _ => Formula.realize_iAlls.trans
      ⟨fun H x => (h _).1 (H fun _ => x), fun H u => (h _).2 (H (u ()))⟩⟩

lemma D_ex {P : (α → M) → M → Prop} (hP : D fun w : α ⊕ Unit → M => P (w ∘ inl) (w (inr ()))) :
    D fun v => ∃ x, P v x := by
  simpa using D_not (D_all (P := fun v x => ¬P v x) (D_not hP))

lemma D_me (a b : α) : D fun v : α → M => me (v a) (v b) :=
  ⟨Relations.formula₂ (L := Lset) MemRel.mem (.var a) (.var b), fun _ => Formula.realize_rel₂⟩

lemma D_eqv (a b : α) : D fun v : α → M => v a = v b :=
  ⟨(Term.var a).equal (.var b), fun _ => Iff.rfl⟩

/-- a relation with parameters that is definable wherever its variables and parameters are put -/
lemma toDef {S : (M → M) → M → M → Prop}
    (hS : ∀ {γ : Type} (e : M → γ) (i j : γ), D fun w : γ → M => S (w ∘ e) (w i) (w j)) :
    Def (S id) :=
  let ⟨φ, hφ⟩ := hS (fun c => inl ⟨c, trivial⟩ : M → (Set.univ : Set M) ⊕ Fin 2) (inr 0) (inr 1)
  Set.definable_iff_exists_formula_sum.2 ⟨φ, Set.ext fun v => (hφ (Sum.elim (↑) v)).symm⟩

lemma ofDef {R : M → M → Prop} (hR : Def R) : ∃ Q : (M → M) → M → M → Prop,
    (∀ {γ : Type} (e : M → γ) (i j : γ), D fun w : γ → M => Q (w ∘ e) (w i) (w j)) ∧ R = Q id :=
  let ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.1 hR
  ⟨fun u x y => φ.Realize (Sum.elim (u ∘ (↑)) ![x, y]), fun e i j =>
    ⟨φ.relabel (Sum.elim (e ∘ (↑)) ![i, j]), fun w => Formula.realize_relabel.trans
      (iff_of_eq (congrArg φ.Realize (funext <| by rintro (_ | k); rfl; fin_cases k <;> rfl)))⟩,
    congrArg (fun s x y => ![x, y] ∈ s) hφ⟩

end Tool

/-! ### Stratified formulas -/

section Strat

variable {M : Type} [Lset.Structure M]

/-- P is given by a stratified formula with these types of the variables -/
def SD {n : ℕ} (ta : ℕ → ℤ) (tb : Fin n → ℤ) (P : (ℕ → M) → (Fin n → M) → Prop) : Prop :=
  ∃ φ : Lset.BoundedFormula ℕ n, Strat ta tb φ ∧ ∀ v xs, φ.Realize v xs ↔ P v xs

variable {n : ℕ} {ta : ℕ → ℤ} {tb : Fin n → ℤ} {P Q : (ℕ → M) → (Fin n → M) → Prop}

lemma SD.imp : SD ta tb P → SD ta tb Q → SD ta tb fun v xs => P v xs → Q v xs
  | ⟨φ, h, h'⟩, ⟨ψ, k, k'⟩ => ⟨φ.imp ψ, ⟨h, k⟩, fun v xs => imp_congr (h' v xs) (k' v xs)⟩

lemma SD.not (hP : SD ta tb P) : SD ta tb fun v xs => ¬ P v xs :=
  hP.imp ⟨.falsum, trivial, fun _ _ => Iff.rfl⟩

lemma SD.or (hP : SD ta tb P) (hQ : SD ta tb Q) : SD ta tb fun v xs => P v xs ∨ Q v xs := by
  simpa only [or_iff_not_imp_left] using hP.not.imp hQ

lemma SD.and (hP : SD ta tb P) (hQ : SD ta tb Q) : SD ta tb fun v xs => P v xs ∧ Q v xs := by
  simpa only [Classical.not_imp, not_not] using (hP.imp hQ.not).not

lemma SD.all {R : (ℕ → M) → (Fin n → M) → M → Prop} (k : ℤ) :
    SD ta (Fin.snoc tb k : Fin (n + 1) → ℤ) (fun v xs => R v (Fin.init xs) (xs (Fin.last n))) →
    SD ta tb fun v xs => ∀ x, R v xs x
  | ⟨φ, h, h'⟩ => ⟨φ.all, ⟨k, h⟩, fun v xs => forall_congr' fun x => by simp [h']⟩

lemma SD.ex {R : (ℕ → M) → (Fin n → M) → M → Prop} (k : ℤ)
    (h : SD ta (Fin.snoc tb k : Fin (n + 1) → ℤ) fun v xs => R v (Fin.init xs) (xs (Fin.last n))) :
    SD ta tb fun v xs => ∃ x, R v xs x := by
  simpa using (SD.all (R := fun v xs x => ¬ R v xs x) k h.not).not

lemma SD.mem (s u : ℕ ⊕ Fin n) (h : Sum.elim ta tb u = Sum.elim ta tb s + 1) :
    SD (M := M) ta tb fun v xs => me (Sum.elim v xs s) (Sum.elim v xs u) :=
  ⟨Relations.boundedFormula₂ (L := Lset) MemRel.mem (.var s) (.var u), h,
    fun _ _ => BoundedFormula.realize_rel₂⟩

lemma SD.eq (s u : ℕ ⊕ Fin n) (h : Sum.elim ta tb s = Sum.elim ta tb u) :
    SD (M := M) ta tb fun v xs => Sum.elim v xs s = Sum.elim v xs u :=
  ⟨.equal (.var s) (.var u), h, fun _ _ => Iff.rfl⟩

end Strat

/-! ### Sets in NF -/

section Sets

variable {M : Type} [Lset.Structure M] (h : NF M)

include h

lemma comp_of {P : (ℕ → M) → (Fin 1 → M) → Prop} {ta : ℕ → ℤ} {tb : Fin 1 → ℤ} :
    SD ta tb P → ∀ v : ℕ → M, ∃ b, ∀ x, me x b ↔ P v fun _ => x
  | ⟨φ, h1, h2⟩, v => (h.comp φ ta tb h1 v).imp fun _ hb x => (hb x).trans (h2 _ _)

lemma pair_ex (a b : M) : ∃ c, ∀ x, me x c ↔ x = a ∨ x = b :=
  comp_of h (ta := fun _ => 0) (tb := fun _ => 0)
    (SD.or (SD.eq (inr 0) (inl 0) rfl) (SD.eq (inr 0) (inl 1) rfl)) fun n => if n = 0 then a else b

lemma adj_ex (a b : M) : ∃ c, ∀ x, me x c ↔ me x a ∨ x = b :=
  comp_of h (ta := fun n => if n = 0 then 1 else 0) (tb := fun _ => 0)
    (SD.or (SD.mem (inr 0) (inl 0) rfl) (SD.eq (inr 0) (inl 1) rfl)) fun n => if n = 0 then a else b

lemma inter_ex (a b : M) : ∃ c, ∀ x, me x c ↔ me x a ∧ me x b :=
  comp_of h (ta := fun _ => 1) (tb := fun _ => 0)
    (SD.and (SD.mem (inr 0) (inl 0) rfl) (SD.mem (inr 0) (inl 1) rfl)) fun n => if n = 0 then a else b

lemma union_ex (a : M) : ∃ c, ∀ x, me x c ↔ ∃ y, me y a ∧ me x y :=
  comp_of h (ta := fun _ => 2) (tb := fun _ => 0) (P := fun v xs => ∃ y, me y (v 0) ∧ me (xs 0) y)
    (SD.ex 1 (SD.and (SD.mem (inr 1) (inl 0) rfl) (SD.mem (inr 0) (inr 1) rfl))) fun _ => a

lemma wf_iff (a : M) : wf a ↔ ∀ x, me x a → wf x := by
  refine ⟨fun ha x hx ⟨y, hxy, hy⟩ => ?_, fun ha ⟨y, hay, hy⟩ =>
    (hy a hay).elim fun n ⟨hn, hna⟩ => ha n hna ⟨y, hn, hy⟩⟩
  obtain ⟨c, hc⟩ := adj_ex h y a
  refine ha ⟨c, (hc a).2 (.inr rfl), fun m hm => ?_⟩
  rcases (hc m).1 hm with hm | rfl
  · exact (hy m hm).imp fun n hn => ⟨(hc n).2 (.inl hn.1), hn.2⟩
  · exact ⟨x, (hc x).2 (.inl hxy), hx⟩

lemma not_two (a b : M) (ha : wf a) (hb : me b a) : ¬ me a b := fun hab => by
  obtain ⟨c, hc⟩ := pair_ex h a b
  refine ha ⟨c, (hc a).2 (.inl rfl), fun m hm => ?_⟩
  rcases (hc m).1 hm with rfl | rfl
  exacts [⟨b, (hc b).2 (.inr rfl), hb⟩, ⟨a, (hc a).2 (.inl rfl), hab⟩]

lemma proper : ¬ ∃ b : M, ∀ x, me x b ↔ wf x := fun ⟨b, hb⟩ =>
  have hbw := (wf_iff h b).2 fun x => (hb x).1
  not_two h b b hbw ((hb b).2 hbw) ((hb b).2 hbw)

lemma pow_ex (a : M) (ha : wf a) : ∃ c, wf c ∧ ∀ x, me x c ↔ ∀ y, me y x → me y a :=
  let ⟨c, hc⟩ := comp_of h (ta := fun _ => 1) (tb := fun _ => 1)
    (P := fun v xs => ∀ y, me y (xs 0) → me y (v 0))
    (SD.all 0 (SD.imp (SD.mem (inr 1) (inr 0) rfl) (SD.mem (inr 1) (inl 0) rfl))) fun _ => a
  ⟨c, (wf_iff h c).2 fun x hx => (wf_iff h x).2 fun z hz => (wf_iff h a).1 ha z ((hc x).1 hx z hz),
    hc⟩

variable (hR : WFR M)

include hR

lemma sepP {P : (M → M) → M → Prop}
    (hP : ∀ {γ : Type} (e : M → γ) (i : γ), D fun w : γ → M => P (w ∘ e) (w i)) (a : M) (ha : wf a) :
    ∃ b, wf b ∧ ∀ z, me z b ↔ me z a ∧ P id z := by
  have hel := (wf_iff h a).1 ha
  refine (hR _ (toDef (S := fun u x y => me x (u a) ∧ ∀ w, me w y ↔ me w x ∨ ¬P u x ∧ w = u a)
    fun e i j => D_and (D_me _ _) (D_all (D_iff (D_me _ _) (D_or (D_me _ _)
      (D_and (D_not (hP _ _)) (D_eqv _ _)))))) a ?_ ?_).elim fun B hB => ?_
  · rintro x y x' y' ⟨hx, e1⟩ ⟨hx', e2⟩
    refine ⟨⟨?_, ?_⟩, (wf_iff h y).2 fun w hw => ?_⟩
    · rintro rfl
      exact h.ext _ _ fun w => (e1 w).trans (e2 w).symm
    · rintro rfl
      refine h.ext _ _ fun w => ?_
      by_cases hw : w = a
      · subst hw
        exact iff_of_false (not_two h _ _ ha hx) (not_two h _ _ ha hx')
      · simpa [hw] using (e1 w).symm.trans (e2 w)
    · rcases (e1 w).1 hw with hw | ⟨-, rfl⟩
      · exact (wf_iff h x).1 (hel x hx) w hw
      · exact ha
  · intro x hx
    obtain ⟨c, hc⟩ := adj_ex h x a
    by_cases hp : P id x
    · exact ⟨x, hx, fun w => by simp [hp]⟩
    · exact ⟨c, hx, fun w => by simp [hc, hp]⟩
  · obtain ⟨c, hc⟩ := inter_ex h B a
    refine ⟨c, (wf_iff h c).2 fun x hx => hel x ((hc x).1 hx).2, fun z => (hc z).trans
      ⟨fun ⟨hzB, hz⟩ => ?_, fun ⟨hz, hp⟩ => ⟨(hB z).2 ⟨z, hz, hz, fun w => by simp [hp]⟩, hz⟩⟩⟩
    obtain ⟨x, hx, -, e⟩ := (hB z).1 hzB
    by_cases hp : P id x
    · obtain rfl := h.ext z x fun w => by simp [e, hp]
      exact ⟨hz, hp⟩
    · exact (not_two h a z ha hz ((e a).2 (.inr ⟨hp, rfl⟩))).elim

end Sets

end OMA.S_mo_488407

open OMA.S_mo_488407 in
theorem OMA.solution : type_of% @OMA.S_mo_488407.main := by
  intro M _ h hR
  refine ⟨wf_iff h, proper h, ?_, fun a ha ⟨x, hx⟩ => ?_, fun a b ha hb => ?_, fun a ha => ?_,
    pow_ex h, fun R hD p a ha => ?_, fun R hD a ha h1 h2 => ?_⟩
  · rintro ⟨A, R, hD, h1, h2, h3⟩
    obtain ⟨B, hB⟩ := hR R hD A (fun a b c d hab hcd =>
      ⟨⟨fun e => (h2 a (h1 a b hab).1).unique hab (e ▸ hcd),
        fun e => (h3 b (h1 a b hab).2).unique hab (e ▸ hcd)⟩, (h1 a b hab).2⟩)
      fun x hx => (h2 x hx).exists
    exact proper h ⟨B, fun y => (hB y).trans ⟨fun ⟨x, _, hxy⟩ => (h1 x y hxy).2,
      fun hy => (h3 y hy).exists.imp fun x hx => ⟨(h1 x y hx).1, hx⟩⟩⟩
  · by_contra hc
    push Not at hc
    exact (wf_iff h a).1 ha x hx ⟨a, hx, hc⟩
  · obtain ⟨c, hc⟩ := pair_ex h a b
    exact ⟨c, (wf_iff h c).2 fun x hx => by rcases (hc x).1 hx with rfl | rfl <;> assumption, hc⟩
  · obtain ⟨c, hc⟩ := union_ex h a
    refine ⟨c, (wf_iff h c).2 fun x hx => ?_, hc⟩
    obtain ⟨y, hy, hxy⟩ := (hc x).1 hx
    exact (wf_iff h y).1 ((wf_iff h a).1 ha y hy) x hxy
  · obtain ⟨Q, hQ, rfl⟩ := ofDef hD
    exact sepP h hR (P := fun u x => Q u (u p) x) (fun e i => hQ e (e p) i) a ha
  · obtain ⟨Q, hQ, rfl⟩ := ofDef hD
    let G u F y := (∃ x, me x F) ∧ ∀ x, me x F ↔ me x (u a) ∧ Q u x y
    have hG : ∀ {γ : Type} (e : M → γ) (i j : γ), D fun w : γ → M => G (w ∘ e) (w i) (w j) :=
      fun e i j => D_and (D_ex (D_me _ _)) (D_all (D_iff (D_me _ _) (D_and (D_me _ _) (hQ _ _ _))))
    have hfun : ∀ F y F' y', G id F y → G id F' y' → (F = F' ↔ y = y') ∧ wf y := by
      rintro F y F' y' ⟨⟨x, hx⟩, e⟩ ⟨-, e'⟩
      obtain ⟨hxa, hxy⟩ := (e x).1 hx
      refine ⟨⟨?_, ?_⟩, h2 x y hxa hxy⟩ <;> rintro rfl
      · exact (h1 x hxa).unique hxy ((e' x).1 hx).2
      · exact h.ext _ _ fun z => (e z).trans (e' z).symm
    obtain ⟨q, hqw, hq⟩ := pow_ex h a ha
    obtain ⟨A, -, hA⟩ := sepP h hR (P := fun u F => ∃ y, G u F y)
      (fun e i => D_ex (hG (Sum.inl ∘ e) (Sum.inl i) (Sum.inr ()))) q hqw
    obtain ⟨B, hB⟩ := hR _ (toDef (S := G) hG) A hfun fun F hF => ((hA F).1 hF).2
    refine ⟨B, (wf_iff h B).2 fun y hy => ?_, fun y => (hB y).trans ⟨?_, ?_⟩⟩
    · obtain ⟨F, -, hF⟩ := (hB y).1 hy
      exact (hfun F y F y hF hF).2
    · rintro ⟨F, -, ⟨x, hx⟩, e⟩
      exact ⟨x, (e x).1 hx⟩
    · rintro ⟨x, hx, hxy⟩
      obtain ⟨F, -, hF⟩ := sepP h hR (P := fun u z => Q u z (u y)) (fun e i => hQ e i (e y)) a ha
      have hG' : G id F y := ⟨⟨x, (hF x).2 ⟨hx, hxy⟩⟩, hF⟩
      exact ⟨F, (hA F).2 ⟨(hq F).2 fun z hz => ((hF z).1 hz).1, y, hG'⟩, hG'⟩
