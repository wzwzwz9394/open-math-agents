import OMAStatements.S_mo_469841

/-!
# Periodicity of common bounds in the low cumulative hierarchy

Source: https://mathoverflow.net/questions/469841
Credit: @Cameron-Lyons

We identify the tower, including the finite-subset bottom, with the actual
ranks. At odd levels use disjoint copies of the coordinates. Their even
images can overlap only at fixed points, so common trace is sufficient
for assembling a single upper bound. At positive even levels take a finite
sample of singletons from an infinite orbit, alongside an arbitrary trace.
A missing coordinate could be inserted into a singleton without changing
its pullback, which forces surjectivity. The sample size is then invariant
under passing to any upper bound. At level zero cardinality works directly.
-/

section

open OMA.S_mo_469841 Function Set


namespace LowRankChanges

lemma rank0 (x : HF) : x.val.rank < Ordinal.omega0 := by
  simpa [ZFSet.mem_vonNeumann] using x.property

lemma below0 (x : HF) {y : ZFSet} (h : y ∈ x.val) :
    y ∈ ZFSet.vonNeumann (Ordinal.omega0 + (0 : ℕ)) :=
  (ZFSet.isTransitive_vonNeumann _).mem_trans h x.2

lemma finiteMembers (x : HF) : {y : HF | y.val ∈ x.val}.Finite := by
  obtain ⟨a, ha, hx⟩ := ZFSet.mem_vonNeumann'.mp x.property
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp (by simpa using ha)
  have : Finite ↥(ZFSet.vonNeumann.{0} (n : Ordinal)) := by
    rw [← Cardinal.mk_lt_aleph0_iff, ZFSet.cardinalMk_coe_sort, ZFSet.card_vonNeumann,
      Cardinal.preBeth_nat, Cardinal.lift_natCast]
    exact Cardinal.natCast_lt_aleph0
  exact ((Set.finite_coe_iff.1 this).preimage Subtype.val_injective.injOn).subset fun y h => hx h

noncomputable def members (x : HF) : Finset HF := (finiteMembers x).toFinset

lemma in_members (x y : HF) : y ∈ members x ↔ y.val ∈ x.val := by
  simp [members]

lemma members_bijective : Bijective members := by
  classical
  refine ⟨fun x y h => ?_, fun A => ?_⟩
  · ext z
    exact ⟨fun hz => (in_members y ⟨z, below0 x hz⟩).1 (h ▸ (in_members x _).2 hz),
      fun hz => (in_members x ⟨z, below0 y hz⟩).1 (h ▸ (in_members y _).2 hz)⟩
  · induction A using Finset.induction_on with
    | empty => exact ⟨⟨∅, by simp [ZFSet.mem_vonNeumann]⟩, by ext; simp [in_members]⟩
    | @insert a A _ ih =>
      obtain ⟨x, rfl⟩ := ih
      exact ⟨⟨insert a.val x.val, by
        simpa [ZFSet.mem_vonNeumann, ZFSet.rank_insert] using
          And.intro (Ordinal.isSuccLimit_omega0.succ_lt (rank0 a)) (rank0 x)⟩, by ext; simp [in_members]⟩

lemma subsetPrev {n : ℕ} {y : ZFSet.{0}} :
    y ∈ ZFSet.vonNeumann (Ordinal.omega0 + ((n+1 : ℕ) : Ordinal)) ↔
    y ⊆ ZFSet.vonNeumann (Ordinal.omega0 + n) := by
  rw [Nat.cast_succ, ← add_assoc, ZFSet.vonNeumann_add_one, ZFSet.mem_powerset]

def unpack (n : ℕ) (y : RankLevel (n+1)) : Set (RankLevel n) :=
  {x | x.val ∈ y.val}

lemma unpack_bijective (n : ℕ) : Bijective (unpack n) := by
  refine ⟨fun x y h => ?_, fun A => ?_⟩
  · ext z
    exact ⟨fun hz => (Set.ext_iff.1 h ⟨z, subsetPrev.1 x.2 hz⟩).1 hz,
      fun hz => (Set.ext_iff.1 h ⟨z, subsetPrev.1 y.2 hz⟩).2 hz⟩
  · let p z := ∃ x ∈ A, x.val = z
    refine ⟨⟨ZFSet.sep p _, subsetPrev.2 ZFSet.sep_subset⟩, Set.ext fun a => ?_⟩
    change a.val ∈ ZFSet.sep p _ ↔ a ∈ A
    rw [ZFSet.mem_sep]
    exact ⟨fun ⟨_, x, hx, he⟩ => Subtype.ext he ▸ hx, fun ha => ⟨a.2, a, ha, rfl⟩⟩

noncomputable def represent : (n : ℕ) → Level n ≃ RankLevel n
  | 0 => (Equiv.ofBijective members members_bijective).symm
  | n + 1 => (Equiv.ofBijective (preimage (represent n) ∘ unpack n)
      (Bijective.comp ⟨preimage_injective.2 (represent n).surjective,
        preimage_surjective.2 (represent n).injective⟩ (unpack_bijective n))).symm

lemma represented : RepresentsRanks :=
  ⟨represent, fun x A => (in_members (represent 0 A) x).symm.trans
    (Finset.ext_iff.1 ((represent 0).symm_apply_apply A) x),
    fun n x A => Set.ext_iff.1 ((represent (n+1)).symm_apply_apply A) x⟩

noncomputable def atom (n : ℕ) : HF :=
  ⟨ZFSet.vonNeumann (n : Ordinal), ZFSet.vonNeumann_mem_of_lt (by simp)⟩

lemma atom_inj : Injective atom := fun _ _ h =>
  Nat.cast_injective (ZFSet.vonNeumann_injective (congrArg Subtype.val h))

instance : Infinite HF := Infinite.of_injective atom atom_inj

lemma change_id (n : ℕ) : change n id = id := by
  classical
  induction n with
  | zero => funext A; exact Finset.image_id
  | succ n ih => funext A; change change n id ⁻¹' (A : Set (Level n)) = A; rw [ih]; rfl

lemma comp_even (k : ℕ) (f g : HF → HF) :
    change (2*k) (f ∘ g) = change (2*k) f ∘ change (2*k) g := by
  classical
  induction k with
  | zero => funext A; exact Finset.image_image.symm
  | succ k ih =>
    rw [Nat.mul_succ]
    funext A
    change (preimage (change (2*k) (f ∘ g))) ⁻¹' (A : Set (Set (Level (2*k)))) = _
    rw [ih]; rfl

lemma trace_zero (A B : Level 0) : TraceEq 0 A B := fun x h => by
  classical
  obtain ⟨y, hy⟩ := exists_ne x
  simpa [hy] using h _ (Equiv.swap x y).injective

lemma trace_of_red (n : ℕ) (A B : Level n) : Red n A B → TraceEq n A B := by
  rintro ⟨f, hf, rfl⟩
  cases n with
  | zero => exact trace_zero _ _
  | succ n =>
    intro x hx
    let S : Set (Level n) := B
    change change n f x ∈ S ↔ x ∈ S
    rw [hx f hf]

lemma change_inj (k : ℕ) {f : HF → HF} (hf : Injective f) :
    Injective (change (2*k) f) := by
  have hc := comp_even k (invFun f) f
  rw [(leftInverse_invFun hf).id, change_id] at hc
  exact LeftInverse.injective (congrFun hc.symm)

lemma overlap_fixed (k : ℕ) {e f : HF → HF} {A B : Level (2*k)}
    (eq : change (2*k) e A = change (2*k) f B) (disj : ∀ x y, e x ≠ f y) (g : HF → HF) :
    change (2*k) g (change (2*k) e A) = change (2*k) e A := by
  classical
  let t z := if z ∈ range e then g z else z
  have ht : t ∘ e = g ∘ e := funext fun x => if_pos ⟨x, rfl⟩
  have hu : t ∘ f = f := funext fun y => if_neg fun ⟨x, h⟩ => disj _ _ h
  rw [← comp_apply (f := change (2*k) g), ← comp_even, ← ht, comp_even, comp_apply, eq,
    ← comp_apply (f := change (2*k) t), ← comp_even, hu]

/-- An infinite orbit on each even level. At the next even level,
a point becomes the collection of all subsets containing it. -/
lemma orbit (k : ℕ) : ∃ z : ℕ → Level (2*k), Injective z ∧
    ∀ i j, ∃ f : HF → HF, Injective f ∧ change (2*k) f (z i) = z j := by
  classical
  induction k with
  | zero =>
    exact ⟨fun i => ({atom i} : Finset HF), fun _ _ h => atom_inj (Finset.singleton_injective h),
      fun i j => ⟨_, (Equiv.swap (atom i) (atom j)).injective,
        (Finset.image_singleton _ _).trans (by simp)⟩⟩
  | succ k ih =>
    obtain ⟨z, hz, hs⟩ := ih
    rw [Nat.mul_succ]
    exact ⟨fun i => {s : Set (Level (2*k)) | z i ∈ s},
      fun i j h => hz (Eq.symm ((Set.ext_iff.1 h ({z i} : Set _)).1 rfl)),
      fun i j => (hs i j).imp fun f ⟨hf, he⟩ => ⟨hf, Set.ext fun (s : Set (Level (2*k))) =>
        show change (2*k) f (z i) ∈ s ↔ z j ∈ s by rw [he]⟩⟩

def core (k : ℕ) : Set (Set (Level (2*k))) :=
  {P | ∀ f : HF → HF, Injective f → change (2*k) f ⁻¹' P = P}

def sample (k : ℕ) (z : ℕ → Level (2*k)) (i : ℕ) : Set (Set (Level (2*k))) :=
  (fun j => ({z j} : Set (Level (2*k)))) '' Iio (i+2)

end LowRankChanges

open LowRankChanges

theorem OMA.solution : type_of% @OMA.S_mo_469841.main := by
  refine ⟨represented, fun n => ⟨fun A => ⟨id, injective_id, congrFun (change_id n) A⟩, ?_,
    trace_of_red n⟩, fun k F => ⟨fun ⟨B, h⟩ i j x hx =>
      (trace_of_red _ _ _ (h i) x hx).trans (trace_of_red _ _ _ (h j) x hx).symm, fun ht => ?_⟩, ?_⟩
  · rintro A B C ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    exacts [⟨f ∘ g, hf.comp hg, by rw [comp_even]; rfl⟩,
      ⟨g ∘ f, hg.comp hf, by show change (2*k) (g ∘ f) ⁻¹' C = _; rw [comp_even]; rfl⟩]
  · obtain ⟨e⟩ := Cardinal.eq.1 (show Cardinal.mk (HF × HF) = Cardinal.mk HF by
      rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mul_eq_self (Cardinal.aleph0_le_mk HF)])
    let d i a := e (atom i, a)
    have hi (i) : Injective (d i) := fun _ _ h => (Prod.mk.inj (e.injective h)).2
    let S : ℕ → Set (Level (2*k)) := F
    refine ⟨{z | ∃ i, ∃ x ∈ S i, change (2*k) (d i) x = z},
      fun i => ⟨d i, hi i, Set.ext fun x => ⟨?_, fun hx => ⟨i, x, hx, rfl⟩⟩⟩⟩
    rintro ⟨j, y, hy, he⟩
    by_cases h : i = j
    · subst j
      exact change_inj k (hi i) he ▸ hy
    · have fixz := overlap_fixed k he.symm fun _ _ he' =>
        h (atom_inj (Prod.mk.inj (e.injective he')).1)
      rw [change_inj k (hi i) (fixz (d i)).symm]
      exact (ht j i _ fun f _ => fixz f).1 (change_inj k (hi j) (he.trans (fixz (d j)).symm) ▸ hy)
  · rintro (_ | k)
    · classical
      intro A
      refine ⟨fun i => (Finset.range i).map ⟨atom, atom_inj⟩, fun _ => trace_zero _ _, ?_⟩
      rintro i j hij ⟨B, ⟨f, hf, h1⟩, g, hg, h2⟩
      have c1 := (Finset.card_image_of_injective B hf).symm.trans (congrArg Finset.card h1)
      have c2 := (Finset.card_image_of_injective B hg).symm.trans (congrArg Finset.card h2)
      simp at c1 c2
      omega
    · rw [Nat.mul_succ]
      intro A
      obtain ⟨z, hz, hs⟩ := orbit k
      have oo (P : Set (Level (2*k))) (hp : P.Finite) (i) (hi : z i ∈ P) : P ∉ core k :=
        fun he => hp.not_infinite <| (infinite_range_of_injective hz).mono <| by
          rintro _ ⟨j, rfl⟩
          obtain ⟨f, hf, hij⟩ := hs i j
          rw [← he f hf] at hi
          exact hij ▸ hi
      have os (i P) (hm : P ∈ sample k z i) : P ∉ core k := by
        obtain ⟨j, -, rfl⟩ := hm
        exact oo _ (finite_singleton _) j rfl
      refine ⟨fun i => (core k ∩ A ∪ sample k z i : Set (Set (Level (2*k)))), fun i P hp =>
        ⟨fun h => (h.resolve_right fun hm => os i _ hm hp).2, fun h => Or.inl ⟨hp, h⟩⟩, ?_⟩
      rintro i j hij ⟨B, hi, hj⟩
      have bc (i) (B : Set (Set (Level (2*k))))
          (h : Red (2*k+2) (core k ∩ A ∪ sample k z i : Set (Set (Level (2*k)))) B) :
          (B \ core k).ncard = i+2 := by
        obtain ⟨f, hf, he⟩ := h
        let p := preimage (change (2*k) f)
        have hm (Q) : p Q ∈ B ↔ Q ∈ core k ∩ A ∪ sample k z i := Set.ext_iff.1 he Q
        have pi : Injective p := preimage_injective.2 fun x => by
          by_contra hx
          have key (j) (hj : j < i+2) : x = z j := by
            have e : p {z j, x} = p {z j} :=
              Set.ext fun u => by simp [p, show change (2*k) f u ≠ x from fun h => hx ⟨u, h⟩]
            rcases (hm {z j, x}).1 (e ▸ (hm {z j}).2 (Or.inr ⟨j, hj, rfl⟩)) with
              ⟨hc, -⟩ | ⟨l, -, hl⟩
            · exact (oo _ ((finite_singleton x).insert (z j)) j (mem_insert _ _) hc).elim
            · exact ((Set.ext_iff.1 hl x).2 (Or.inr rfl) : x = z l).trans
                ((Set.ext_iff.1 hl (z j)).2 (Or.inl rfl) : z j = z l).symm
          exact Nat.zero_ne_one (hz ((key 0 (by omega)).symm.trans (key 1 (by omega))))
        have ps : Surjective p := preimage_surjective.2 (change_inj k hf)
        have ci (P) : p P ∈ core k ↔ P ∈ core k :=
          ⟨fun hp => pi (hp f hf) ▸ hp, fun hp => (show p P = P from hp f hf).symm ▸ hp⟩
        have hset : B \ core k = p '' sample k z i := by
          ext Q
          obtain ⟨P, rfl⟩ := ps Q
          rw [Set.mem_sdiff, ci, hm, pi.mem_set_image]
          exact ⟨fun ⟨hp, hc⟩ => hp.resolve_left fun h' => hc h'.1,
            fun hm => ⟨Or.inr hm, os i _ hm⟩⟩
        rw [hset, ncard_image_of_injective _ pi]
        exact (ncard_image_of_injective _ (singleton_injective.comp hz)).trans (ncard_Iio_nat _)
      have := bc i B hi
      have := bc j B hj
      omega

end
