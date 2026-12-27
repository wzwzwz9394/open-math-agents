import OMAStatements.S_mo_319231

section
open FirstOrder FirstOrder.Language OMA.S_mo_319231

namespace P319231

variable {L : FirstOrder.Language.{0, 0}} {M : Type} [L.Structure M]

/-- Transfer of a uniform equivalence below c along an elementary embedding. -/
lemma transfer [LinearOrder M] {N : Type} [L.Structure N] [LinearOrder N]
    {lt : L.Formula (Fin 2)} (hltM : ∀ a b : M, lt.Realize ![a, b] ↔ a < b)
    (hltN : ∀ a b : N, lt.Realize ![a, b] ↔ a < b) (j : N ↪ₑ[L] M) {α β : Type} [Finite α]
    (φ : L.Formula (α ⊕ β)) (c : N) (y z : β → N)
    (h : ∀ a : α → N, (∀ i, a i < c) →
      (φ.Realize (Sum.elim a y) ↔ φ.Realize (Sum.elim a z))) :
    ∀ a : α → M, (∀ i, a i < j c) →
      (φ.Realize (Sum.elim a (j ∘ y)) ↔ φ.Realize (Sum.elim a (j ∘ z))) := by
  let ψ : L.Formula (Unit ⊕ (β ⊕ β)) := Formula.iAlls α
    ((Formula.iInf fun i : α => lt.relabel
        (![Sum.inr i, Sum.inl (Sum.inl ())] : Fin 2 → (Unit ⊕ (β ⊕ β)) ⊕ α)) ⟹
      ((φ.relabel (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr ∘ Sum.inl)) :
          L.Formula ((Unit ⊕ (β ⊕ β)) ⊕ α)).iff
        (φ.relabel (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr ∘ Sum.inr)))))
  have key : ∀ {K : Type} [L.Structure K] [LinearOrder K]
      (_ : ∀ a b : K, lt.Realize ![a, b] ↔ a < b) (c : K) (y z : β → K),
      ψ.Realize (Sum.elim (fun _ => c) (Sum.elim y z)) ↔
        ∀ a : α → K, (∀ i, a i < c) →
          (φ.Realize (Sum.elim a y) ↔ φ.Realize (Sum.elim a z)) := by
    intro K _ _ hlt c y z
    simp only [ψ, Formula.realize_iAlls, Formula.realize_imp, Formula.realize_iInf,
      Formula.realize_relabel, Formula.realize_iff, ← FinVec.map_eq, Sum.comp_elim]
    exact forall_congr' fun a => imp_congr (forall_congr' fun i => hlt _ _) Iff.rfl
  have h1 := (key hltN c y z).2 h
  rw [← j.map_formula] at h1
  refine (key hltM _ _ _).1 ?_
  convert h1 using 1
  ext (u | u | u) <;> rfl

lemma iter_transfer [LinearOrder M] (hlt : OrderDefinable L M) (j : M ↪ₑ[L] M) {k : ℕ → M}
    (hk : ∀ n, k (n + 1) = j (k n)) {α : Type} [Finite α] {n : ℕ} (φ : L.Formula (α ⊕ Fin n))
    (s t : Fin n → ℕ)
    (h : ∀ a : α → M, (∀ i, a i < k 0) →
      (φ.Realize (Sum.elim a (k ∘ s)) ↔ φ.Realize (Sum.elim a (k ∘ t)))) (r : ℕ) :
    ∀ a : α → M, (∀ i, a i < k r) →
      (φ.Realize (Sum.elim a (k ∘ (s · + r))) ↔ φ.Realize (Sum.elim a (k ∘ (t · + r)))) := by
  obtain ⟨_, hl⟩ := hlt
  induction r with
  | zero => exact h
  | succ r ih =>
    have e : ∀ w : Fin n → ℕ, j ∘ k ∘ (w · + r) = k ∘ (w · + (r + 1)) :=
      fun w => funext fun i => (hk (w i + r)).symm
    have h1 := transfer hl hl j φ (k r) _ _ ih
    rwa [← hk r, e, e] at h1

lemma good_zero [LinearOrder M] (hlt : OrderDefinable L M) (j : M ↪ₑ[L] M) {k : ℕ → M}
    (hk : ∀ n, k (n + 1) = j (k n)) (hfix : ∀ x < k 0, j x = x) (hmono : StrictMono k) (n : ℕ) :
    ∀ {α : Type} [Finite α] (φ : L.Formula (α ⊕ Fin n)) (s : Fin n → ℕ), StrictMono s →
      ∀ a : α → M, (∀ i, a i < k 0) →
        (φ.Realize (Sum.elim a (k ∘ s)) ↔ φ.Realize (Sum.elim a (k ∘ fun i => (i : ℕ)))) := by
  induction n with
  | zero =>
    intro α _ φ s _ a _
    rw [Subsingleton.elim s (·.1)]
  | succ n ih =>
    intro α _ φ s hs a ha
    let φ' : L.Formula ((α ⊕ Unit) ⊕ Fin n) :=
      φ.relabel (Sum.elim (Sum.inl ∘ Sum.inl) (Fin.cons (Sum.inl (Sum.inr ())) Sum.inr))
    have hφ' : ∀ (x : M) (y : Fin n → M),
        φ'.Realize (Sum.elim (Sum.elim a fun _ => x) y) ↔ φ.Realize (Sum.elim a (Fin.cons x y)) := by
      intro x y
      simp only [φ', Formula.realize_relabel, Sum.comp_elim, Fin.comp_cons]
      rfl
    -- all tails after s 0 give the same truth value
    let v : Fin n → ℕ := fun i => s i.succ - (s 0 + 1)
    have hv : ∀ i, v i + (s 0 + 1) = s i.succ := fun i => Nat.sub_add_cancel (hs i.succ_pos)
    have h1 := iter_transfer hlt j hk φ' v (fun i => (i : ℕ))
      (ih φ' v fun i i' h => Nat.sub_lt_sub_right (hs i.succ_pos) (hs (Fin.succ_lt_succ_iff.2 h)))
      (s 0 + 1) (Sum.elim a fun _ => k (s 0)) (by
        rintro (i | i)
        exacts [(ha i).trans_le (hmono.monotone (Nat.zero_le _)), hmono (Nat.lt_succ_self _)])
    rw [hφ', hφ'] at h1
    have e1 : (Fin.cons (k (s 0)) (k ∘ (v · + (s 0 + 1))) : Fin (n + 1) → M) = k ∘ s := by
      simp only [hv]
      exact Fin.cons_self_tail (k ∘ s)
    have e2 : (Fin.cons (k (s 0)) (k ∘ fun i : Fin n => (i : ℕ) + (s 0 + 1)) : Fin (n + 1) → M) =
        k ∘ fun i : Fin (n + 1) => (i : ℕ) + s 0 := by
      ext u
      refine Fin.cases (by simp) (fun i => ?_) u
      simp only [Fin.cons_succ, Function.comp, Fin.val_succ]
      congr 1; omega
    rw [← e1, h1, e2]
    -- shift back by powers of j
    generalize s 0 = r
    induction r with
    | zero => rfl
    | succ r ihr =>
      refine .trans ?_ ((j.map_formula _ _).trans ihr)
      refine iff_of_eq (congrArg _ ?_)
      ext (u | u)
      exacts [(hfix _ (ha u)).symm, hk (u.1 + r)]

theorem part1 [LinearOrder M] [WellFoundedLT M] (hlt : OrderDefinable L M) (j : M ↪ₑ[L] M)
    (hj : ∃ x, j x ≠ x) :
    ∃ k : ℕ → M, (∀ x < k 0, j x = x) ∧ k 0 < j (k 0) ∧ (∀ n, k (n + 1) = j (k n)) ∧
        GoodIndiscernible L k := by
  have hmj : StrictMono j := by
    obtain ⟨lt, hl⟩ := hlt
    intro a b h
    rw [← hl, ← j.map_formula, ← FinVec.map_eq] at h
    rwa [← hl]
  obtain ⟨c, hc, hc'⟩ := wellFounded_lt.has_min {x | j x ≠ x} hj
  have hmin : ∀ x < c, j x = x := fun x hx => not_not.1 fun h => hc' x h hx
  have hcj : c < j c := (lt_or_gt_of_ne hc).resolve_left fun h => hc (j.injective (hmin _ h))
  let k : ℕ → M := fun n => (j : M → M)^[n] c
  have hk : ∀ n, k (n + 1) = j (k n) := fun n => Function.iterate_succ_apply' _ _ _
  have hmono : StrictMono k := strictMono_nat_of_lt_succ fun n => hmj.iterate n hcj
  refine ⟨k, hmin, hcj, hk, hmono, fun m n φ r a s t hs ht hrs hrt ha => ?_⟩
  have h := iter_transfer hlt j hk φ (s · - r) (t · - r)
    (fun b hb => (good_zero hlt j hk hmin hmono n φ _
      (fun i i' h => Nat.sub_lt_sub_right (hrs i) (hs h)) b hb).trans
      (good_zero hlt j hk hmin hmono n φ _
        (fun i i' h => Nat.sub_lt_sub_right (hrt i) (ht h)) b hb).symm) r a ha
  simpa only [Nat.sub_add_cancel (hrs _), Nat.sub_add_cancel (hrt _)] using h

/-- A formula uses only finitely many of its left variables. -/
lemma finite_left {A γ : Type} (Θ : L.Formula (A ⊕ γ)) :
    ∃ (n : ℕ) (θ : L.Formula (Fin n ⊕ γ)) (e : Fin n → A), ∀ (v : A → M) (g : γ → M),
      Θ.Realize (Sum.elim v g) ↔ θ.Realize (Sum.elim (v ∘ e) g) := by
  classical
  let s := Θ.freeVarFinset.toLeft
  let f : Θ.freeVarFinset → Fin s.card ⊕ γ := fun
    | ⟨Sum.inl a, h⟩ => Sum.inl (s.equivFin ⟨a, Finset.mem_toLeft.2 h⟩)
    | ⟨Sum.inr c, _⟩ => Sum.inr c
  refine ⟨s.card, BoundedFormula.restrictFreeVar Θ f, fun i => (s.equivFin.symm i : A),
    fun v g => (BoundedFormula.realize_restrictFreeVar (Sum.elim v g) ?_).symm⟩
  rintro ⟨a | c, h⟩ <;> simp [f]

/-- Substituting definitions into a formula. -/
lemma combine {γ : Type} {n : ℕ} (ψ : Fin n → L.Formula (ℕ ⊕ Unit)) (θ : L.Formula (Fin n ⊕ γ)) :
    ∃ Θ : L.Formula (ℕ ⊕ γ), ∀ (v : ℕ → M) (g : γ → M), Θ.Realize (Sum.elim v g) ↔
      ∃ z : Fin n → M, (∀ i, (ψ i).Realize (Sum.elim v fun _ => z i)) ∧
        θ.Realize (Sum.elim z g) := by
  refine ⟨Formula.iExs (Fin n) ((Formula.iInf fun i => (ψ i).relabel
      (Sum.elim (Sum.inl ∘ Sum.inl) fun _ => Sum.inr i)) ⊓
      θ.relabel (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr))), fun v g => ?_⟩
  simp only [Formula.realize_iExs, Formula.realize_inf, Formula.realize_iInf,
    Formula.realize_relabel, Sum.comp_elim]
  rfl

lemma indisc_nat [LinearOrder M] {k : ℕ → M} (hk : Indiscernible L k) (Θ : L.Formula (ℕ ⊕ Empty)) :
    Θ.Realize (Sum.elim k Empty.elim) ↔ Θ.Realize (Sum.elim (k ∘ Nat.succ) Empty.elim) := by
  obtain ⟨n, θ, e, he⟩ := finite_left (M := M) Θ
  rw [he, he]
  let N := (Finset.univ.sup e) + 1
  have hN : ∀ i, e i < N := fun i => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i))
  have h := hk.2 N (θ.relabel (Sum.elim (fun i => ⟨e i, hN i⟩) Empty.elim)) Fin.val (·.1 + 1)
    (fun _ _ h => h) (fun _ _ h => Nat.succ_lt_succ h)
  simp only [Formula.realize_relabel] at h
  convert h using 2 <;> ext (u | u) <;> cases u <;> rfl

lemma meets [LinearOrder M] [WellFoundedLT M] (hlt : OrderDefinable L M) (k : ℕ → M) :
    L.MeetsDefinable (Hull L k) := by
  obtain ⟨lt, hlt⟩ := hlt
  intro D hD hdef
  obtain ⟨φ, hφ⟩ := (Set.definable_iff_exists_formula_sum (L := L)).1 hdef
  obtain ⟨n, θ, e, he⟩ := finite_left (M := M) φ
  have hDθ : ∀ y, y ∈ D ↔ θ.Realize (Sum.elim ((↑) ∘ e) fun _ => y) :=
    fun y => (Set.ext_iff.1 hφ fun _ => y).trans (he _ _)
  obtain ⟨y0, hy0, hmin⟩ := wellFounded_lt.has_min D hD
  let θ' : L.Formula (Fin n ⊕ Fin 1) := θ ⊓ Formula.iAlls Unit
    ((lt.relabel (![Sum.inr (), Sum.inl (Sum.inr 0)] : Fin 2 → (Fin n ⊕ Fin 1) ⊕ Unit)) ⟹
      ∼(θ.relabel (Sum.elim (Sum.inl ∘ Sum.inl) fun _ => Sum.inr ())))
  have hθ' : ∀ (z : Fin n → M) (y : M), θ'.Realize (Sum.elim z fun _ => y) ↔
      θ.Realize (Sum.elim z fun _ => y) ∧ ∀ y' < y, ¬ θ.Realize (Sum.elim z fun _ => y') := by
    intro z y
    simp only [θ', Formula.realize_inf, Formula.realize_iAlls, Formula.realize_imp,
      Formula.realize_relabel, Formula.realize_not]
    refine and_congr Iff.rfl ⟨fun h y' hy' => ?_, fun h w hw => ?_⟩
    · convert h (fun _ => y') ?_ using 2
      · ext (u | u) <;> rfl
      · rw [← FinVec.map_eq]
        exact (hlt _ _).2 hy'
    · rw [← FinVec.map_eq] at hw
      convert h (w ()) ((hlt _ _).1 hw) using 2
      ext (u | u) <;> rfl
  choose ψ hψ using fun i => (e i).2
  obtain ⟨Θ, hΘ⟩ := combine (M := M) ψ θ'
  refine ⟨y0, hy0, Θ.relabel (Sum.map id fun _ => ()), fun y => ?_⟩
  rw [Formula.realize_relabel, Sum.elim_comp_map, hΘ]
  constructor
  · rintro ⟨z, hz, hy⟩
    obtain rfl : z = (↑) ∘ e := funext fun i => (hψ i _).1 (hz i)
    obtain ⟨h1, h2⟩ := (hθ' _ y).1 hy
    exact le_antisymm (not_lt.1 fun h => h2 _ h ((hDθ _).1 hy0))
      (not_lt.1 (hmin _ ((hDθ y).2 h1)))
  · rintro rfl
    exact ⟨(↑) ∘ e, fun i => (hψ i _).2 rfl,
      (hθ' _ _).2 ⟨(hDθ _).1 hy0, fun y' h' h => hmin y' ((hDθ _).2 h) h'⟩⟩

theorem part2 [LinearOrder M] [WellFoundedLT M] (hlt : OrderDefinable L M) (k : ℕ → M)
    (hk : Indiscernible L k) :
      ∃ S : L.ElementarySubstructure M, (S : Set M) = Hull L k ∧
        ∃ j : S ↪ₑ[L] S, ∀ (n : ℕ) (x : S), (x : M) = k n → (j x : M) = k (n + 1) := by
  have hm := meets hlt k
  obtain ⟨S, hS⟩ : ∃ S : L.ElementarySubstructure M, (S : Set M) = Hull L k :=
    ⟨hm.toElementarySubstructure, hm.closure_eq_self⟩
  refine ⟨S, hS, ?_⟩
  choose ψ hψ using fun x : S => (Set.ext_iff.1 hS x).1 x.2
  have hex : ∀ x : S, ∃ y, ∀ y', (ψ x).Realize (Sum.elim (k ∘ Nat.succ) fun _ => y') ↔ y' = y := by
    intro x
    have h1 := indisc_nat hk ((Formula.iExsUnique Unit (ψ x)).relabel Sum.inl)
    simp only [Formula.realize_relabel, Sum.elim_comp_inl, Formula.realize_iExsUnique] at h1
    obtain ⟨w, hw, hu⟩ :=
      h1.1 ⟨fun _ => x, (hψ x _).2 rfl, fun w hw => funext fun _ => (hψ x (w ())).1 hw⟩
    exact ⟨w (), fun y' => ⟨fun h => congrFun (hu (fun _ => y') h) (), fun h => h ▸ hw⟩⟩
  choose f hf using hex
  have hfH : ∀ x, f x ∈ S := fun x => (Set.ext_iff.1 hS (f x)).2
    ⟨(ψ x).relabel (Sum.map Nat.succ id), fun y => by
      rw [Formula.realize_relabel, Sum.elim_comp_map]
      exact hf x y⟩
  have key : ∀ (n : ℕ) (θ : L.Formula (Fin n)) (x : Fin n → S),
      θ.Realize (fun i => f (x i)) ↔ θ.Realize fun i => (x i : M) := by
    intro n θ x
    obtain ⟨Θ, hΘ⟩ := combine (M := M) (γ := Empty) (fun i => ψ (x i)) (θ.relabel Sum.inl)
    have h := indisc_nat hk Θ
    simp only [hΘ, Formula.realize_relabel, Sum.elim_comp_inl, hψ, hf, ← funext_iff,
      exists_eq_left] at h
    exact h.symm
  refine ⟨⟨fun x => ⟨f x, hfH x⟩, fun n φ x => ?_⟩, fun n x hx => ?_⟩
  · rw [← S.subtype.map_formula, ← S.subtype.map_formula]
    exact key n φ x
  · have h := indisc_nat hk ((ψ x).relabel (Sum.elim Sum.inl fun _ => Sum.inl n))
    simp only [Formula.realize_relabel, Sum.comp_elim] at h
    exact ((hf x (k (n + 1))).1 (h.1 ((hψ x (k n)).2 hx.symm))).symm

lemma good_indisc [LinearOrder M] {k : ℕ → M} (h : GoodIndiscernible L k) : Indiscernible L k :=
  ⟨h.1, fun n φ s t hs ht => by
    simpa only [Formula.realize_relabel, Sum.elim_comp_inr] using
      h.2 0 n (φ.relabel Sum.inr) 0 finZeroElim s t hs ht (by simp) (by simp) finZeroElim⟩

theorem sub_good [LinearOrder M] [WellFoundedLT M] (hlt : OrderDefinable L M)
    (S : L.ElementarySubstructure M) (j : S ↪ₑ[L] S) (hj : ∃ x, j x ≠ x) :
    ∃ k : ℕ → M, GoodIndiscernible L k := by
  obtain ⟨lt, hl⟩ := hlt
  have hlS : ∀ a b : S, lt.Realize ![a, b] ↔ a < b := by
    intro a b
    rw [← S.subtype.map_formula, ← FinVec.map_eq, ← Subtype.coe_lt_coe]
    exact hl _ _
  obtain ⟨k, -, -, -, hk⟩ := part1 ⟨lt, hlS⟩ j hj
  exact ⟨fun n => k n, fun a b h => hk.1 h, fun m n φ r a s t hs ht hrs hrt ha =>
    transfer hl hlS S.subtype φ (k r) (k ∘ s) (k ∘ t)
      (fun b hb => hk.2 m n φ r b s t hs ht hrs hrt hb) a ha⟩

end P319231

open P319231 in
theorem OMA.solution : type_of% @OMA.S_mo_319231.main := by
  intro L M _ _ _ hlt
  have hback : ∀ k : ℕ → M, Indiscernible L k →
      ∃ (S : L.ElementarySubstructure M) (j : S ↪ₑ[L] S), ∃ x, j x ≠ x := by
    intro k hk
    obtain ⟨S, hS, j, hj⟩ := part2 hlt k hk
    have h0 : k 0 ∈ S := (Set.ext_iff.1 hS (k 0)).2
      ⟨Term.equal (Term.var (Sum.inr ())) (Term.var (Sum.inl 0)), fun y => by simp⟩
    refine ⟨S, j, ⟨k 0, h0⟩, fun h => ?_⟩
    have h1 := hj 0 ⟨k 0, h0⟩ rfl
    rw [h] at h1
    exact absurd h1 (hk.1 one_pos).ne
  exact ⟨part1 hlt, part2 hlt, ⟨fun ⟨S, j, hj⟩ => (sub_good hlt S j hj).imp fun _ => good_indisc,
    fun ⟨k, hk⟩ => hback k hk⟩, fun ⟨k, hk⟩ => let ⟨S, j, hj⟩ := hback k hk; sub_good hlt S j hj,
    Exists.imp fun _ => good_indisc⟩

end
