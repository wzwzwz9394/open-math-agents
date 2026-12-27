import OMAStatements.S_positional_nash_reachability_games

/-!
# Positional Nash equilibria via simultaneous safety regions

Source: Alluwaym, Main and Schewe, MFCS 2026, final open question.
Statement by @nlhoahiep. The coalition split and attractor pruning ideas
are from @Cameron-Lyons's notes on Left to Solve. See also @SirMacke's
note on the three-player case.

Work with a certificate for every player. Either the actual orbit hits
the target, or a region containing the start avoids the target and is
closed under both the profile and every unilateral change.

Minimize the number of edges plus the number of missing target memberships.
This pushes targets backwards through forced moves and freezes any branch
that can take its owner straight to a target. In fact each outgoing edge
at a branch must be the unique exit controlled by that owner from some
safety region containing both the start and the branch. Every remaining active player
can be blocked individually. If a partition permits blocking both coalitions
separately, their opponents' strategies fit together, even off the orbit.
Thus at least three owners of branching vertices are needed.
-/

namespace OMA.R_positional_nash_reachability_games_R1
open OMA.S_positional_nash_reachability_games

/-- The three active owners case. -/
def H1 : Prop :=
  ∀ (m k : ℕ) (G : Game m k) (A : Finset (Fin k)),
    (∀ i, i ∈ A ↔ ∃ v x y, G.owner v = i ∧ G.E v x ∧ G.E v y ∧ x ≠ y) →
    A.card = 3 →
    (∀ i ∈ A, G.start ∉ G.target i) →
    (∀ i v, v ∉ G.target i → ∃ w, G.E v w ∧ w ∉ G.target i) →
    (∀ v w, G.E v w → w ∈ G.target (G.owner v) → v ∈ G.target (G.owner v)) →
    (∀ v x y, G.E v x → G.E v y → x ≠ y →
      ∃ C : Set (Fin m), G.start ∈ C ∧ v ∈ C ∧ y ∉ C ∧ ∀ a ∈ C,
        a ∉ G.target (G.owner v) ∧ (∃ b, G.E a b ∧ b ∈ C) ∧
        (G.owner a = G.owner v → ∀ b, G.E a b → (a = v → b ≠ y) → b ∈ C)) →
    (∀ B : Set (Fin k), ¬ ∀ b : Bool, ∃ C : Set (Fin m), G.start ∈ C ∧
      (∀ i ∈ A, (i ∈ B ↔ b = true) → ∀ v ∈ C, v ∉ G.target i) ∧
      (∀ v ∈ C, (∃ w, G.E v w ∧ w ∈ C) ∧
        (G.owner v ∈ A → (G.owner v ∈ B ↔ b = true) → ∀ w, G.E v w → w ∈ C))) →
    ∃ σ, (∀ v, G.E v (σ v)) ∧ ∀ i, Wins G i (play G σ) ∨
      ∃ C : Set (Fin m), G.start ∈ C ∧ ∀ v ∈ C,
        v ∉ G.target i ∧ σ v ∈ C ∧ (G.owner v = i → ∀ w, G.E v w → w ∈ C)

/-- Four or more active owners. -/
def H2 : Prop :=
  ∀ (m k : ℕ) (G : Game m k) (A : Finset (Fin k)),
    (∀ i, i ∈ A ↔ ∃ v x y, G.owner v = i ∧ G.E v x ∧ G.E v y ∧ x ≠ y) →
    4 ≤ A.card →
    (∀ i ∈ A, G.start ∉ G.target i) →
    (∀ i v, v ∉ G.target i → ∃ w, G.E v w ∧ w ∉ G.target i) →
    (∀ v w, G.E v w → w ∈ G.target (G.owner v) → v ∈ G.target (G.owner v)) →
    (∀ v x y, G.E v x → G.E v y → x ≠ y →
      ∃ C : Set (Fin m), G.start ∈ C ∧ v ∈ C ∧ y ∉ C ∧ ∀ a ∈ C,
        a ∉ G.target (G.owner v) ∧ (∃ b, G.E a b ∧ b ∈ C) ∧
        (G.owner a = G.owner v → ∀ b, G.E a b → (a = v → b ≠ y) → b ∈ C)) →
    (∀ B : Set (Fin k), ¬ ∀ b : Bool, ∃ C : Set (Fin m), G.start ∈ C ∧
      (∀ i ∈ A, (i ∈ B ↔ b = true) → ∀ v ∈ C, v ∉ G.target i) ∧
      (∀ v ∈ C, (∃ w, G.E v w ∧ w ∈ C) ∧
        (G.owner v ∈ A → (G.owner v ∈ B ↔ b = true) → ∀ w, G.E v w → w ∈ C))) →
    ∃ σ, (∀ v, G.E v (σ v)) ∧ ∀ i, Wins G i (play G σ) ∨
      ∃ C : Set (Fin m), G.start ∈ C ∧ ∀ v ∈ C,
        v ∉ G.target i ∧ σ v ∈ C ∧ (G.owner v = i → ∀ w, G.E v w → w ∈ C)

theorem sound {m k : ℕ} (G : Game m k) (σ : Fin m → Fin m)
    (legal : ∀ v, G.E v (σ v))
    (safe : ∀ i, Wins G i (play G σ) ∨
      ∃ C : Set (Fin m), G.start ∈ C ∧ ∀ v ∈ C,
        v ∉ G.target i ∧ σ v ∈ C ∧ (G.owner v = i → ∀ w, G.E v w → w ∈ C)) :
    IsPositionalNash G σ := by
  refine ⟨legal, ?_⟩
  rintro i loss ρ ⟨h0, step⟩ ⟨t, hit⟩
  obtain ⟨C, hs, closed⟩ := (safe i).resolve_left loss
  suffices ρ t ∈ C from (closed _ this).1 hit
  clear hit
  induction t with
  | zero => rwa [h0]
  | succ t ih =>
    by_cases h : G.owner (ρ t) = i
    · exact (closed _ ih).2.2 h _ (step t).1
    rw [(step t).2 h]
    exact (closed _ ih).2.1

/-- It suffices to construct certificates on the remaining subgraphs. -/
theorem prune {m k : ℕ} (root : Game m k)
    (core : ∀ (G : Game m k) (A : Finset (Fin k)),
    G.owner = root.owner → (∀ v w, G.E v w → root.E v w) →
    (∀ i, i ∈ A ↔ ∃ v x y, G.owner v = i ∧ G.E v x ∧ G.E v y ∧ x ≠ y) →
    2 < A.card →
    (∀ i ∈ A, G.start ∉ G.target i) →
    (∀ i v, v ∉ G.target i → ∃ w, G.E v w ∧ w ∉ G.target i) →
    (∀ v w, G.E v w → w ∈ G.target (G.owner v) → v ∈ G.target (G.owner v)) →
    (∀ v x y, G.E v x → G.E v y → x ≠ y →
      ∃ C : Set (Fin m), G.start ∈ C ∧ v ∈ C ∧ y ∉ C ∧ ∀ a ∈ C,
        a ∉ G.target (G.owner v) ∧ (∃ b, G.E a b ∧ b ∈ C) ∧
        (G.owner a = G.owner v → ∀ b, G.E a b → (a = v → b ≠ y) → b ∈ C)) →
    (∀ B : Set (Fin k), ¬ ∀ b : Bool, ∃ C : Set (Fin m), G.start ∈ C ∧
      (∀ i ∈ A, (i ∈ B ↔ b = true) → ∀ v ∈ C, v ∉ G.target i) ∧
      (∀ v ∈ C, (∃ w, G.E v w ∧ w ∈ C) ∧
        (G.owner v ∈ A → (G.owner v ∈ B ↔ b = true) → ∀ w, G.E v w → w ∈ C))) →
    ∃ σ, (∀ v, G.E v (σ v)) ∧ ∀ i, Wins G i (play G σ) ∨
      ∃ C : Set (Fin m), G.start ∈ C ∧ ∀ v ∈ C,
        v ∉ G.target i ∧ σ v ∈ C ∧ (G.owner v = i → ∀ w, G.E v w → w ∈ C)) :
    ∃ σ, IsPositionalNash root σ := by
  classical
  let cert := fun (G : Game m k) => ∃ σ, (∀ v, G.E v (σ v)) ∧ ∀ i, Wins G i (play G σ) ∨
    ∃ C : Set (Fin m), G.start ∈ C ∧ ∀ v ∈ C,
      v ∉ G.target i ∧ σ v ∈ C ∧ (G.owner v = i → ∀ w, G.E v w → w ∈ C)
  suffices cert root by
    obtain ⟨σ, leg, safe⟩ := this
    exact ⟨σ, sound root σ leg safe⟩
  by_contra bad
  let edges := fun (G : Game m k) =>
    Finset.univ.filter fun p : Fin m × Fin m => G.E p.1 p.2
  let missing := fun (G : Game m k) =>
    Finset.univ.filter fun p : Fin k × Fin m => p.2 ∉ G.target p.1
  have edgeMem (F : Game m k) (p) : p ∈ edges F ↔ F.E p.1 p.2 :=
    Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  have missMem (F : Game m k) (p) : p ∈ missing F ↔ p.2 ∉ F.target p.1 :=
    Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  let P := fun (n : ℕ) => ∃ G : Game m k, G.owner = root.owner ∧
    (∀ v w, G.E v w → root.E v w) ∧ ¬ cert G ∧ (edges G).card + (missing G).card = n
  have hex : ∃ n, P n := ⟨_, root, rfl, fun _ _ h => h, bad, rfl⟩
  obtain ⟨G, owners, subset, no, size⟩ := Nat.find_spec hex
  have smaller (F : Game m k) (o : F.owner = G.owner)
      (s : ∀ v w, F.E v w → G.E v w) (lt : (edges F).card + (missing F).card <
      (edges G).card + (missing G).card) : cert F := by
    rw [size] at lt
    by_contra fail
    exact Nat.find_min hex lt ⟨F, o.trans owners, fun v w h => subset v w (s v w h),
      fail, rfl⟩
  let A := Finset.univ.filter fun i =>
    ∃ v x y, G.owner v = i ∧ G.E v x ∧ G.E v y ∧ x ≠ y
  have act (i) : i ∈ A ↔ ∃ v x y, G.owner v = i ∧ G.E v x ∧ G.E v y ∧ x ≠ y :=
    Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  have exit (v x y) (hx : G.E v x) (hy : G.E v y) (ne : x ≠ y) :
      ∃ C : Set (Fin m), G.start ∈ C ∧ v ∈ C ∧ y ∉ C ∧ ∀ a ∈ C,
        a ∉ G.target (G.owner v) ∧ (∃ b, G.E a b ∧ b ∈ C) ∧
        (G.owner a = G.owner v → ∀ b, G.E a b → (a = v → b ≠ y) → b ∈ C) := by
    by_contra fail
    let F : Game m k := { G with
      E := fun a b => G.E a b ∧ (a = v → b ≠ y)
      hasSucc := by
        intro a
        by_cases h : a = v
        · exact ⟨x, h.symm ▸ hx, fun _ => ne⟩
        obtain ⟨b, hb⟩ := G.hasSucc a
        exact ⟨b, hb, fun eq => (h eq).elim⟩ }
    have sub : edges F ⊂ edges G := by
      constructor
      · intro p hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((edgeMem F _).mp hp).1⟩
      · intro h
        have h' : (v,y) ∈ edges G := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
        exact ((edgeMem F _).mp (h h')).2 rfl rfl
    obtain ⟨σ, leg, ok⟩ := smaller F rfl (fun _ _ h => h.1)
      (Nat.add_lt_add_right (Finset.card_lt_card sub) _)
    apply no
    refine ⟨σ, fun a => (leg a).1, ?_⟩
    intro i
    rcases ok i with won | ⟨C, hs, hc⟩
    · exact Or.inl won
    refine Or.inr ⟨C, hs, fun a ha => ⟨(hc a ha).1, (hc a ha).2.1, ?_⟩⟩
    intro own b hb
    by_cases removed : a = v ∧ b = y
    · obtain ⟨av,by'⟩ := removed
      subst a b
      change G.owner v = i at own
      subst i
      by_contra out
      apply fail
      refine ⟨C, hs, ha, out, ?_⟩
      intro u hu
      exact ⟨(hc u hu).1, ⟨σ u, (leg u).1, (hc u hu).2.1⟩,
        fun eq t ht keep => (hc u hu).2.2 eq t ⟨ht,keep⟩⟩
    exact (hc a ha).2.2 own b ⟨hb, fun eq ey => removed ⟨eq,ey⟩⟩
  have start (i) (hi : i ∈ A) : G.start ∉ G.target i := by
    obtain ⟨v,x,y,rfl,hx,hy,ne⟩ := (act i).mp hi
    obtain ⟨C,hs,_,_,hc⟩ := exit v x y hx hy ne
    exact (hc _ hs).1
  -- If every next move hits a target, adding the present vertex is harmless.
  have escape (i v) (hv : v ∉ G.target i) : ∃ w, G.E v w ∧ w ∉ G.target i := by
    by_contra ng
    let F : Game m k := { G with target := fun j => {u | u ∈ G.target j ∨ (i = j ∧ v = u)} }
    have sub : missing F ⊂ missing G := by
      constructor
      · intro p hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun h => (missMem F _).mp hp (.inl h)⟩
      · intro h
        have h' : (i,v) ∈ missing G := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
        exact (missMem F _).mp (h h') (.inr ⟨rfl,rfl⟩)
    obtain ⟨σ, leg, ok⟩ := smaller F rfl (fun _ _ h => h)
      (Nat.add_lt_add_left (Finset.card_lt_card sub) _)
    apply no
    refine ⟨σ, leg, ?_⟩
    intro j
    rcases ok j with ⟨t, hit⟩ | ⟨C, hs, hc⟩
    · left
      change play G σ t ∈ G.target j ∨ (i = j ∧ v = play G σ t) at hit
      rcases hit with h | ⟨rfl, e⟩
      · exact ⟨t,h⟩
      refine ⟨t+1, ?_⟩
      change σ^[t+1] G.start ∈ G.target i
      rw [Function.iterate_succ_apply']
      by_contra miss
      exact ng ⟨_, e.symm ▸ (show G.E (play G σ t) (σ (play G σ t)) from leg _), miss⟩
    · exact Or.inr ⟨C, hs, fun a ha => ⟨fun h => (hc a ha).1 (.inl h), (hc a ha).2⟩⟩
  have back (v w) (hw : G.E v w) (hit : w ∈ G.target (G.owner v)) :
      v ∈ G.target (G.owner v) := by
    by_contra h
    obtain ⟨y, hy, miss⟩ := escape _ _ h
    have ne : w ≠ y := fun eq => miss (eq ▸ hit)
    obtain ⟨C,_,hv,_,hc⟩ := exit v w y hw hy ne
    exact (hc w ((hc v hv).2.2 rfl w hw (fun _ => ne))).1 hit
  have unique (v x y) (hx : G.E v x) (hy : G.E v y) (hn : G.owner v ∉ A) : x = y :=
    Classical.byContradiction fun ne => hn ((act _).mpr ⟨v,x,y,rfl,hx,hy,ne⟩)
  -- Each side controls the moves needed to keep the opposite side out.
  have conflict (B : Set (Fin k)) : ¬ ∀ b : Bool, ∃ C : Set (Fin m), G.start ∈ C ∧
      (∀ i ∈ A, (i ∈ B ↔ b = true) → ∀ v ∈ C, v ∉ G.target i) ∧
      (∀ v ∈ C, (∃ w, G.E v w ∧ w ∈ C) ∧
        (G.owner v ∈ A → (G.owner v ∈ B ↔ b = true) → ∀ w, G.E v w → w ∈ C)) := by
    intro split
    choose C hs avoid stay using split
    have choices (v) : ∃ w, G.E v w ∧ ∀ b, v ∈ C b → w ∈ C b := by
      let d := decide (G.owner v ∈ B)
      have all (w) (hw : G.E v w) (hv : v ∈ C d) : w ∈ C d := by
        by_cases h : G.owner v ∈ A
        · exact (stay d v hv).2 h (by simp [d]) w hw
        obtain ⟨z,hz,hzc⟩ := (stay d v hv).1
        rwa [unique v w z hw hz h]
      have one : ∃ w, G.E v w ∧ (v ∈ C (!d) → w ∈ C (!d)) := by
        by_cases h : v ∈ C (!d)
        · obtain ⟨w, hw, hc⟩ := (stay (!d) v h).1
          exact ⟨w, hw, fun _ => hc⟩
        obtain ⟨w, hw⟩ := G.hasSucc v
        exact ⟨w, hw, fun hv => (h hv).elim⟩
      obtain ⟨w, hw, hc⟩ := one
      refine ⟨w, hw, fun b => ?_⟩
      have casesB : b = d ∨ b = !d := by cases b <;> cases d <;> simp
      rcases casesB with rfl | rfl
      · exact all w hw
      · exact hc
    choose σ leg keep using choices
    apply no
    refine ⟨σ, leg, ?_⟩
    intro i
    by_cases hi : i ∈ A
    · let b := decide (i ∈ B)
      have mem : i ∈ B ↔ b = true := by simp [b]
      refine Or.inr ⟨C b, hs b, fun v hv =>
        ⟨avoid b i hi mem v hv, keep v b hv, fun eq => (stay b v hv).2 ?_ ?_⟩⟩
      · rwa [eq]
      · rwa [eq]
    by_cases win : Wins G i (play G σ)
    · exact Or.inl win
    refine Or.inr ⟨Set.range (play G σ), ⟨0,rfl⟩, ?_⟩
    rintro _ ⟨t,rfl⟩
    have next : σ (play G σ t) ∈ Set.range (play G σ) :=
      ⟨t+1, Function.iterate_succ_apply' σ t G.start⟩
    refine ⟨fun h => win ⟨t,h⟩, next, ?_⟩
    intro e w hw
    rwa [unique _ w _ hw (leg _) (by rwa [e])]
  have large : 2 < A.card := by
    by_contra few
    obtain ⟨B, small⟩ : ∃ B : Set (Fin k), ∀ b : Bool, ∀ i ∈ A, (i ∈ B ↔ b = true) →
        ∀ j ∈ A, (j ∈ B ↔ b = true) → i = j := by
      by_cases h : ∃ a, a ∈ A
      · obtain ⟨a, ha⟩ := h
        refine ⟨{a}, ?_⟩
        intro b i hi bi j hj bj
        by_cases e : b = true
        · exact (show i = a from bi.mpr e).trans (show j = a from bj.mpr e).symm
        exact Classical.byContradiction fun ne => few (Finset.two_lt_card_iff.mpr
          ⟨i,j,a,hi,hj,ha,ne,fun eq => e (bi.mp eq),fun eq => e (bj.mp eq)⟩)
      exact ⟨∅, fun _ i hi => (h ⟨i,hi⟩).elim⟩
    apply conflict B
    intro b
    by_cases h : ∃ i ∈ A, i ∈ B ↔ b = true
    · obtain ⟨i, hi, bi⟩ := h
      refine ⟨{v | v ∉ G.target i}, start i hi, ?_, ?_⟩
      · intro j hj bj v hv
        rwa [small b j hj bj i hi bi]
      intro v hv
      refine ⟨escape i v hv, ?_⟩
      intro ho bo w hw hit
      have eq := small b i hi bi (G.owner v) ho bo
      subst i
      exact hv (back v w hw hit)
    refine ⟨Set.univ, Set.mem_univ _, fun i hi bi => (h ⟨i,hi,bi⟩).elim, ?_⟩
    intro v _
    obtain ⟨w, hw⟩ := G.hasSucc v
    exact ⟨⟨w, hw, Set.mem_univ _⟩, fun _ _ _ _ => Set.mem_univ _⟩
  exact no (core G A owners subset act large start escape back exit conflict)

/-- Any number of players may participate, provided at most two of them
control vertices with more than one legal move. -/
theorem two_active {m k : ℕ} (G : Game m k) (S : Finset (Fin k)) (few : S.card ≤ 2)
    (cover : ∀ v x y, G.E v x → G.E v y → x ≠ y → G.owner v ∈ S) :
    ∃ σ, IsPositionalNash G σ := by
  apply prune G
  intro F A own sub act large
  have inc : A ⊆ S := by
    intro i hi
    obtain ⟨v,x,y,rfl,hx,hy,ne⟩ := (act i).mp hi
    rw [own]
    exact cover v x y (sub _ _ hx) (sub _ _ hy) ne
  exact ((Nat.not_lt_of_le ((Finset.card_le_card inc).trans few)) large).elim

theorem main : H1 → H2 → type_of% @OMA.S_positional_nash_reachability_games.main := by
  intro three many m k root
  apply prune root
  intro G A _ _ act large start escape back exit conflict
  by_cases eq : A.card = 3
  · exact three m k G A act eq start escape back exit conflict
  exact many m k G A act (by omega) start escape back exit conflict

end OMA.R_positional_nash_reachability_games_R1
