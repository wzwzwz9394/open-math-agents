import OMAStatements.S_mo_380059

namespace OMA.P_mo_380059

open OMA.S_mo_380059

lemma lt_listBound {l : List ℕ} {i : ℕ} (hi : i ∈ l) : i < listBound l := by
  induction hi with
  | head => exact lt_max_of_lt_left (Nat.lt_succ_self _)
  | tail _ _ ih => exact lt_max_of_lt_right ih

lemma lt_condBound {σ : FinCond} {e : (ℕ × List ℕ) × Bool} (he : e ∈ σ) {i : ℕ} (hi : i ∈ e.1.2) :
    i < condBound σ := by
  induction he with
  | head => exact lt_max_of_lt_left (lt_listBound hi)
  | tail _ _ ih => exact lt_max_of_lt_right ih

lemma sat_of_finSat {A : Type} {R : ℕ → List A → Prop} {f : ℕ → A} {q : List A} {σ : FinCond}
    (hs : FinSat R q σ) (hf : Extends f q) : Sat R f σ := by
  obtain ⟨hb, g, hg, h⟩ := hs
  intro e he
  have : e.1.2.map f = e.1.2.map g := List.map_congr_left fun i hi => by
    have := (lt_condBound he hi).trans_le hb
    rw [hf i this, hg i this]
  rw [this]
  exact h e he

lemma sat_reindexCond {A : Type} {R : ℕ → List A → Prop} {f : ℕ → A} {φ : ℕ → ℕ} {σ : FinCond} :
    Sat R f (reindexCond φ σ) ↔ Sat R (f ∘ φ) σ := by
  simp only [Sat, reindexCond, List.forall_mem_map, List.map_map]

/-- The first `N` values of `g` form a witness for `FormalSigma1`. -/
lemma fs_of {A : Type} {R : ℕ → List A → Prop} {W : Set (ℕ × FinCond)} {p : List A} {a : A}
    (g : ℕ → A) (N : ℕ) {n : ℕ} {σ : FinCond} (hg : ∀ i j, i < N → j < N → g i = g j → i = j)
    (hp : p.length ≤ N) (hpg : Extends g p) (hn : n < N) (hb : condBound σ ≤ N)
    (hW : (n, σ) ∈ W) (hs : Sat R g σ) (ha : g n = a) : FormalSigma1 R W p a :=
  ⟨List.ofFn fun i : Fin N => g i, n, σ, List.nodup_ofFn.2 fun i j h => Fin.ext (hg _ _ i.2 j.2 h),
    List.prefix_iff_getElem.2 ⟨by simpa, fun i hi => by simp [hpg i hi]⟩, hW, ⟨by simpa, by simpa⟩,
    by simpa, g, fun i hi => by simp, hs⟩

/-- One diagonal step: if `(W, p)` does not define `U`, some extension of `p` kills `W`. -/
lemma diag_step {A : Type} (R : ℕ → List A → Prop) (U : Set A) (W : Set (ℕ × FinCond))
    (p : {l : List A // l.Nodup}) (hp : ¬ ∀ a, a ∈ U ↔ FormalSigma1 R W p.1 a) :
    ∃ q : {l : List A // l.Nodup}, p.1 <+: q.1 ∧
      ∀ f : ℕ ≃ A, Extends f q.1 → ¬ ∀ n, f n ∈ U ↔ ∃ σ, (n, σ) ∈ W ∧ Sat R f σ := by
  obtain ⟨a, ha⟩ := not_forall.1 hp
  by_cases haU : a ∈ U
  · refine ⟨p, List.prefix_refl _, fun f hf h => ha ⟨fun _ => ?_, fun _ => haU⟩⟩
    obtain ⟨σ, hW, hs⟩ := (h (f.symm a)).1 (by simpa)
    exact fs_of f (p.1.length + f.symm a + condBound σ + 1) (fun _ _ _ _ h => f.injective h)
      (by omega) hf (by omega) (by omega) hW hs (by simp)
  · obtain ⟨q, i, σ, hq, hpq, hW, ⟨hi, rfl⟩, hs⟩ := (not_iff.1 ha).1 haU
    exact ⟨⟨q, hq⟩, hpq, fun f hf h => haU (hf i hi ▸ (h i).2 ⟨σ, hW, sat_of_finSat hs hf⟩)⟩

/-- Generic forcing construction: a copy `f` escaping every `G k`. -/
lemma diag {A : Type} (enum : ℕ ≃ A) (G : ℕ → (ℕ ≃ A) → Prop)
    (step : ∀ k (p : {l : List A // l.Nodup}), ∃ q : {l : List A // l.Nodup},
      p.1 <+: q.1 ∧ ∀ f : ℕ ≃ A, Extends f q.1 → ¬ G k f) :
    ∃ f : ℕ ≃ A, ∀ k, ¬ G k f := by
  have : ∀ k (p : {l : List A // l.Nodup}), ∃ q : {l : List A // l.Nodup},
      p.1 <+: q.1 ∧ enum k ∈ q.1 ∧ ∀ f : ℕ ≃ A, Extends f q.1 → ¬ G k f := fun k p => by
    by_cases hk : enum k ∈ p.1
    · obtain ⟨q, hq, h⟩ := step k p
      exact ⟨q, hq, hq.subset hk, h⟩
    · obtain ⟨q, hq, h⟩ := step k ⟨_, p.2.concat hk⟩
      exact ⟨q, (List.prefix_concat _ _).trans hq, hq.subset (by simp), h⟩
  choose d hd using this
  let chain : ℕ → {l : List A // l.Nodup} := Nat.rec ⟨[], List.nodup_nil⟩ d
  have hmono : ∀ {m n}, m ≤ n → (chain m).1 <+: (chain n).1 := fun h => by
    induction h with
    | refl => exact List.prefix_refl _
    | step _ ih => exact ih.trans (hd _ _).1
  have hcover : ∀ {k n}, k < n → enum k ∈ (chain n).1 := fun h => (hmono h).subset (hd _ _).2.1
  have hlen : ∀ n, n ≤ (chain n).1.length := fun n => by
    have : (List.range n).map enum ⊆ (chain n).1 := fun x hx => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
      exact hcover (List.mem_range.1 hk)
    simpa using (List.nodup_range.map enum.injective).length_le_of_subset this
  let ffun : ℕ → A := fun i => (chain (i + 1)).1[i]'(hlen (i + 1))
  have hext : ∀ m, Extends ffun (chain m).1 := fun m i hi => by
    rcases le_total (i + 1) m with h | h
    exacts [(hmono h).getElem _, ((hmono h).getElem hi).symm]
  refine ⟨.ofBijective ffun ⟨fun i j h => ?_, fun a => ?_⟩,
    fun k => (hd k (chain k)).2.2 (.ofBijective ffun _) (hext (k + 1))⟩
  · have := hlen (i + j + 1)
    rw [hext (i + j + 1) i (by omega), hext (i + j + 1) j (by omega)] at h
    exact (chain (i + j + 1)).2.getElem_inj_iff.1 h
  · obtain ⟨i, hi, h⟩ := List.mem_iff_getElem.1 (hcover (Nat.lt_add_one (enum.symm a)))
    exact ⟨i, (hext (enum.symm a + 1) i hi).trans (h.trans (enum.apply_symm_apply a))⟩

lemma isStructAut_symm {A : Type} {R : ℕ → List A → Prop} {π : A ≃ A} (hπ : IsStructAut R π) :
    IsStructAut R π.symm := fun k l => by simpa using (hπ k (l.map π.symm)).symm

lemma aut_forward {A : Type} {R : ℕ → List A → Prop} {W : Set (ℕ × FinCond)} {p : List A}
    {π : A ≃ A} (hπ : IsStructAut R π) (hfix : ∀ x ∈ p, π x = x) {a : A}
    (h : FormalSigma1 R W p a) : FormalSigma1 R W p (π a) := by
  obtain ⟨q, i, σ, hq, hpq, hW, ⟨hi, rfl⟩, hb, g, hg, hs⟩ := h
  refine ⟨q.map π, i, σ, hq.map π.injective, ?_, hW, ⟨by simpa, by simp⟩, by simpa, π ∘ g,
    fun j hj => by simp [hg j (by simpa using hj)], fun e he => by rw [← List.map_map, hπ]; exact hs e he⟩
  simpa [List.map_congr_left hfix] using hpq.map π

end OMA.P_mo_380059

open OMA.S_mo_380059 OMA.P_mo_380059 in
theorem OMA.solution : type_of% @OMA.S_mo_380059.main :=
  by
  refine ⟨⟨fun A R U W hA hr => ?_, fun A R U W hA hr => ?_, fun A R U W p _ hd f n => ?_⟩,
    ⟨fun A R W p π hπ hfix a => ⟨fun h => by simpa using (aut_forward (isStructAut_symm hπ)
      (fun x hx => π.symm_apply_eq.2 (hfix x hx).symm) h), aut_forward hπ hfix⟩, fun A R U => ?_⟩,
    fun κ hκ A S a hS => Cardinal.mk_insert_le.trans_lt
      (Cardinal.add_lt_of_lt hκ hS (Cardinal.one_lt_aleph0.trans_le hκ)),
    fun A P p₀ a₀ hmiss c hcP hc0 hcmono f hfext hfcov hs => ?_⟩
  · -- Σ₁ forcing direction
    by_contra h
    obtain ⟨f, hf⟩ := diag hA.some _ fun e p => diag_step R U (W e) p fun hp => h ⟨e, p.1, p.2, hp⟩
    obtain ⟨e, he⟩ := hr f
    exact hf e he
  · -- Δ₁: diagonalize over pairs `(e₁, e₂)` with a single parameter list
    by_contra h
    obtain ⟨f, hf⟩ := diag hA.some (fun k f => (∀ n, f n ∈ U ↔ ∃ σ, (n, σ) ∈ W k.unpair.1 ∧ Sat R f σ) ∧
        ∀ n, f n ∉ U ↔ ∃ σ, (n, σ) ∈ W k.unpair.2 ∧ Sat R f σ) fun k p => by
      by_cases h1 : ∀ a, a ∈ U ↔ FormalSigma1 R (W k.unpair.1) p.1 a
      · obtain ⟨q, hq, hb⟩ := diag_step R Uᶜ (W k.unpair.2) p fun h2 => h ⟨_, _, p.1, p.2, h1, h2⟩
        exact ⟨q, hq, fun f hf h => hb f hf h.2⟩
      · obtain ⟨q, hq, hb⟩ := diag_step R U _ p h1
        exact ⟨q, hq, fun f hf h => hb f hf h.1⟩
    obtain ⟨⟨e₁, h₁⟩, e₂, h₂⟩ := hr f
    exact hf (Nat.pair e₁ e₂) (by simp only [Nat.unpair_pair]; exact ⟨h₁, h₂⟩)
  · -- converse
    rw [hd (f n)]
    constructor
    · rintro ⟨q, i, σ, hq, hpq, hW, ⟨hi, hget⟩, hs⟩
      let φ : ℕ → ℕ := fun j => if h : j < q.length then f.symm q[j] else 0
      refine ⟨reindexCond φ σ, ⟨i, σ, q.length, φ, hW, hpq.length_le, hi, hs.1, fun j k hj hk h => ?_,
        fun j hj => ?_, by simp [φ, hi, hget]⟩, sat_reindexCond.2 (sat_of_finSat hs fun j hj => by simp [φ, hj])⟩
      · simpa [φ, hj, hk, hq.getElem_inj_iff] using h
      · simp [φ, hj.trans_le hpq.length_le, hpq.getElem hj]
    · rintro ⟨τ, ⟨i, σ, m, φ, hW, hpm, him, hbm, hinj, hpar, ⟨⟩⟩, hs⟩
      exact fs_of (f ∘ φ) m (fun j k hj hk h => hinj j k hj hk (f.injective h)) hpm hpar him hbm hW
        (sat_reindexCond.1 hs) rfl
  · -- automorphically fixed sets are unions of orbits
    refine ⟨fun hfix => Set.ext fun b => ⟨fun hb => Set.mem_biUnion hb ⟨.refl A, fun _ _ => by simp, rfl⟩,
      fun hb => ?_⟩, fun heq => ?_⟩
    · obtain ⟨a, ha, π, hπ, rfl⟩ := Set.mem_iUnion₂.1 hb
      exact (hfix π hπ a).2 ha
    · have key : ∀ π, IsStructAut R π → ∀ a ∈ U, π a ∈ U := fun π hπ a ha =>
        heq ▸ Set.mem_biUnion ha ⟨π, hπ, rfl⟩
      exact fun π hπ a => ⟨fun h => by simpa using key _ (isStructAut_symm hπ) _ h, key π hπ a⟩
  · -- covering failure blocks surjections
    have h : ∀ m, p₀ <+: c m := Nat.rec hc0 fun k ih => ih.trans (hcmono k)
    obtain ⟨n, rfl⟩ := hs a₀
    obtain ⟨m, hm⟩ := hfcov n
    exact hmiss _ (hcP m) (h m) (hfext m n hm ▸ List.getElem_mem hm)
