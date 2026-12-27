import OMAStatements.S_mo_95231

open OMA.S_mo_95231 MeasureTheory

namespace OMA.P95231

@[simp] lemma pair_even (x y : Baire) (n : ℕ) : pair x y (2 * n) = x n := by
  simp [pair]

@[simp] lemma pair_odd (x y : Baire) (n : ℕ) : pair x y (2 * n + 1) = y n := by
  simp [pair, Nat.mul_add_div]

lemma comp_pair (w a b : Baire) (n : ℕ) :
    w (pair a b n) = pair (fun n => w (a n)) (fun n => w (b n)) n :=
  apply_ite w _ _ _

lemma pr_pair {f g : ℕ → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec (pair f g) :=
  Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp .id (.const 2)) (.const 0))
    (hf.comp (Primrec.nat_div.comp .id (.const 2))) (hg.comp (Primrec.nat_div.comp .id (.const 2)))

lemma reindex (k : ℕ) : ∀ A ∈ Light k, ∀ e : ℕ → ℕ, Primrec e →
    {x : Baire | (fun n => x (e n)) ∈ A} ∈ Light k := by
  induction k with
  | zero =>
    rintro _ ⟨g, hg, rfl⟩ e he
    exact ⟨_, hg.option_map (Primrec.list_map .snd
      ((he.comp (Primrec.fst.comp .snd)).pair (Primrec.snd.comp .snd)).to₂).to₂.to_comp,
      by ext; simp [openSet, -Prod.forall, -Prod.exists]⟩
  | succ k ih =>
    rintro _ ⟨B, hB, rfl⟩ e he
    refine ⟨{z | (fun n => z (pair (fun n => 2 * e n) (fun n => 2 * n + 1) n)) ∈ B},
      ih _ hB _ (pr_pair (Primrec.nat_double.comp he) .nat_double_succ), ?_⟩
    ext x
    refine exists_congr fun y => ?_
    simp [comp_pair (pair x y)]

lemma universal (k : ℕ) : ∃ U ∈ Light k, ∀ A ∈ Bold k, ∃ z, ∀ x, x ∈ A ↔ pair z x ∈ U := by
  induction k with
  | zero =>
    let f : List (ℕ × ℕ) → List (ℕ × ℕ) := List.map fun q => (2 * q.1 + 1, q.2)
    let g := fun m : ℕ => (Encodable.decode (α := List (ℕ × ℕ)) m.unpair.2).map fun p =>
      (2 * m.unpair.1, Encodable.encode (some p)) :: f p
    have hf : Primrec f := Primrec.list_map .id
      ((Primrec.nat_double_succ.comp (Primrec.fst.comp .snd)).pair (Primrec.snd.comp .snd)).to₂
    have hg : Primrec g := Primrec.option_map (Primrec.decode.comp (Primrec.snd.comp .unpair))
      (Primrec.list_cons.comp ((Primrec.nat_double.comp (Primrec.fst.comp (Primrec.unpair.comp .fst))).pair
        (Primrec.encode.comp (Primrec.option_some.comp .snd))) (hf.comp .snd))
    refine ⟨_, ⟨g, hg.to_comp, rfl⟩, ?_⟩
    rintro _ ⟨g', -, rfl⟩
    refine ⟨fun n => Encodable.encode (g' n), fun x => ⟨?_, ?_⟩⟩
    · rintro ⟨n, p, hp, h⟩
      exact ⟨Nat.pair n (Encodable.encode p), (2 * n, Encodable.encode (some p)) :: f p,
        by simp [g], by simpa [f, hp, -Prod.forall, -Prod.exists] using h⟩
    · rintro ⟨m, l, hl, h⟩
      obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.1 hl
      exact ⟨m.unpair.1, p, by simpa [f, -Prod.forall, -Prod.exists, -Encodable.encode_some] using h⟩
  | succ k ih =>
    obtain ⟨U, hU, hUA⟩ := ih
    let e := pair (fun n => 2 * (2 * n)) (pair (fun n => 2 * (2 * n + 1)) fun n => 2 * n + 1)
    refine ⟨{w | ∃ y, pair w y ∈ {t : Baire | (fun n => t (e n)) ∈ U}ᶜ}, ⟨_, ?_, rfl⟩, ?_⟩
    · rw [compl_compl]
      exact reindex k U hU e (pr_pair (Primrec.nat_double.comp .nat_double)
        (pr_pair (Primrec.nat_double.comp .nat_double_succ) .nat_double_succ))
    · rintro _ ⟨B, hB, rfl⟩
      obtain ⟨z, hz⟩ := hUA _ hB
      refine ⟨z, fun x => exists_congr fun y => ?_⟩
      rw [Set.mem_compl_iff, Set.mem_ofPred_eq, show (fun n => pair (pair z x) y (e n)) =
        pair z (pair x y) by simp [e, comp_pair (pair (pair z x) y)], ← hz, Set.mem_compl_iff,
        not_not]


/-! ### Boldface sets and sections -/

/-- Substitution of constants and variables. -/
def sub (c : ℕ → ℕ ⊕ ℕ) (x : Baire) : Baire := fun n => Sum.elim id x (c n)

lemma key (x : Baire) (s : ℕ ⊕ ℕ) (v : ℕ) : Sum.elim id x s = v ↔
    ∀ r ∈ Sum.elim (fun w => if w = v then [] else [(0, 0), (0, 1)]) (fun i => [(i, v)]) s,
      x r.1 = r.2 := by
  rcases s with w | i
  · by_cases h : w = v <;> simp [h, -Prod.forall]
    omega
  · simp [-Prod.forall]

lemma sub_mem (k : ℕ) : ∀ A ∈ Bold k, ∀ c : ℕ → ℕ ⊕ ℕ, {x | sub c x ∈ A} ∈ Bold k := by
  induction k with
  | zero =>
    rintro _ ⟨g, -, rfl⟩ c
    refine ⟨fun n => (g n).map (List.flatMap fun q => Sum.elim
      (fun v => if v = q.2 then [] else [(0, 0), (0, 1)]) (fun i => [(i, q.2)]) (c q.1)), trivial, ?_⟩
    ext x
    simp [openSet, sub, ↓List.forall_mem_flatMap, key, -Prod.forall, -Prod.exists]
  | succ k ih =>
    rintro _ ⟨B, hB, rfl⟩ c
    let c' : ℕ → ℕ ⊕ ℕ := fun n => if n % 2 = 0 then Sum.map id (fun i => 2 * i) (c (n / 2))
      else Sum.inr n
    refine ⟨{z | sub c' z ∈ B}, ih _ hB c', ?_⟩
    ext x
    refine exists_congr fun y => ?_
    have : sub c' (pair x y) = pair (sub c x) y := funext fun n => by
      rcases hc : c (n / 2) with v | i <;> by_cases h : n % 2 = 0 <;> simp [sub, c', h, hc, pair]
    simp [this]

lemma light_sub_bold (k : ℕ) : Light k ⊆ Bold k := by
  induction k with
  | zero => rintro _ ⟨g, -, rfl⟩; exact ⟨g, trivial, rfl⟩
  | succ k ih => rintro _ ⟨B, hB, rfl⟩; exact ⟨B, ih hB, rfl⟩

lemma bold_eq (k : ℕ) : Bold k = ⋃ a, Rel a k := by
  obtain ⟨U, hU, hUA⟩ := universal k
  ext A
  rw [Set.mem_iUnion]
  refine ⟨fun hA => (hUA A hA).imp fun z hz => ⟨U, hU, Set.ext hz⟩, ?_⟩
  rintro ⟨a, B, hB, rfl⟩
  let c : ℕ → ℕ ⊕ ℕ := fun n => if n % 2 = 0 then .inl (a (n / 2)) else .inr (n / 2)
  have e : ∀ x, sub c x = pair a x := fun x => funext fun n => by
    by_cases h : n % 2 = 0 <;> simp [c, sub, pair, h]
  simpa only [e] using sub_mem k B (light_sub_bold k hB) c

/-! ### Countability -/

lemma light_countable (k : ℕ) : (Light k).Countable := by
  induction k with
  | zero =>
    refine (Set.countable_range fun f : {f : ℕ → ℕ // Computable f} =>
      openSet fun n => (Encodable.decode (f.1 n)).getD none).mono ?_
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨⟨_, Computable.encode.comp hg⟩, by simp⟩
  | succ k ih =>
    refine (ih.image fun D => {x | ∃ y, pair x y ∈ Dᶜ}).mono ?_
    rintro _ ⟨B, hB, rfl⟩
    exact ⟨Bᶜ, hB, by simp⟩

/-! ### The measure -/

lemma measurable_pair : Measurable fun p : Baire × Baire => pair p.1 p.2 :=
  measurable_pi_iff.2 fun n => by by_cases h : n % 2 = 0 <;> simp [pair, h] <;> fun_prop

lemma prod_range_two (F : ℕ → ENNReal) (N : ℕ) : ∏ i ∈ Finset.range (2 * N), F i =
    (∏ i ∈ Finset.range N, F (2 * i)) * ∏ i ∈ Finset.range N, F (2 * i + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 from rfl, Finset.prod_range_succ, Finset.prod_range_succ,
      ih, Finset.prod_range_succ, Finset.prod_range_succ]
    ring

instance (ν : Measure ℕ) [IsProbabilityMeasure ν] : IsProbabilityMeasure (prodMeas ν) := by
  unfold prodMeas; infer_instance

lemma preserving (ν : Measure ℕ) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun p : Baire × Baire => pair p.1 p.2) ((prodMeas ν).prod (prodMeas ν))
      (prodMeas ν) := by
  classical
  refine ⟨measurable_pair, Measure.eq_infinitePi (μ := fun _ : ℕ => ν) fun s t ht => ?_⟩
  let t' : ℕ → Set ℕ := fun i => if i ∈ s then t i else Set.univ
  have ht' : ∀ i, MeasurableSet (t' i) := fun i => MeasurableSet.of_discrete
  obtain ⟨N, hN⟩ : ∃ N, ∀ i ∈ s, i < 2 * N :=
    ⟨s.sup id + 1, fun i hi => by have : i ≤ s.sup id := Finset.le_sup (f := id) hi; omega⟩
  have e1 : (Set.pi (s : Set ℕ) t : Set Baire) = Set.pi (Finset.range (2 * N) : Set ℕ) t' := by
    ext x
    simp only [Set.mem_pi, Finset.mem_coe, Finset.mem_range, t']
    exact ⟨fun h i _ => by split_ifs with hi; exacts [h i hi, trivial],
      fun h i hi => by simpa [hi] using h i (hN i hi)⟩
  have e2 : ∏ i ∈ s, ν (t i) = ∏ i ∈ Finset.range (2 * N), ν (t' i) := by
    rw [← Finset.prod_subset (s₁ := s) (fun i hi => Finset.mem_range.2 (hN i hi))]
    · exact Finset.prod_congr rfl fun i hi => by simp [t', hi]
    · intro i _ hi
      simp [t', hi]
  have e3 : (fun p : Baire × Baire => pair p.1 p.2) ⁻¹' (Set.pi (Finset.range (2 * N) : Set ℕ) t') =
      (Set.pi (Finset.range N : Set ℕ) fun i => t' (2 * i)) ×ˢ
      (Set.pi (Finset.range N : Set ℕ) fun i => t' (2 * i + 1)) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_range, Set.mem_prod]
    refine ⟨fun h => ⟨fun i hi => by simpa using h (2 * i) (by omega),
      fun i hi => by simpa using h (2 * i + 1) (by omega)⟩, ?_⟩
    rintro ⟨h1, h2⟩ i hi
    rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
    · simpa using h1 j (by omega)
    · simpa using h2 j (by omega)
  rw [e1, e2, Measure.map_apply measurable_pair (.pi (Finset.countable_toSet _) fun i _ => ht' i), e3, Measure.prod_prod, prod_range_two]
  unfold prodMeas
  rw [Measure.infinitePi_pi _ fun i _ => ht' _, Measure.infinitePi_pi _ fun i _ => ht' _]

end OMA.P95231

open OMA.P95231

theorem OMA.solution : type_of% @OMA.S_mo_95231.main := by
  refine ⟨fun ν _ k h => ?_, bold_eq, light_countable⟩
  have h1 : ∀ᵐ a ∂(prodMeas ν), ∀ B ∈ Light k, NullMeasurableSet {x | pair a x ∈ B} (prodMeas ν) :=
    (ae_ball_iff (light_countable k)).2 fun B hB => by
      obtain ⟨t, ht, hBt⟩ := (h B hB).preimage (preserving ν).quasiMeasurePreserving
      filter_upwards [Measure.ae_ae_of_ae_prod (Filter.eventuallyEq_set.1 hBt)] with a ha
      exact (measurable_prodMk_left (x := a) ht).nullMeasurableSet.congr
        (Filter.eventuallyEq_set.2 (ha.mono fun x hx => hx.symm))
  filter_upwards [h1] with a ha
  rintro _ ⟨B, hB, rfl⟩
  exact ha B hB
