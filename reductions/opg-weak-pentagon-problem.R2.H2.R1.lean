import OMAReductions.R_opg_weak_pentagon_problem_R2

/-!
# Weak pentagon reduction by small shores and squares

Credit: @Qwert-ly
The independent cut argument adapts @Deldor14 (R2) and @longvvy (R2.H1).
-/

open SimpleGraph
namespace OMA.R_opg_weak_pentagon_problem_R2_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → G.CliqueFree 3 →
    G.Connected → 12 ≤ Fintype.card V →
    (¬ ∃ b : V → Bool, ∀ x y, G.Adj x y → b x ≠ b y) →
    (¬ ∃ c : V → Fin 5, ∀ x y, G.Adj x y →
      c x + 1 = c y ∨ c y + 1 = c x) →
    (¬ ∃ (S : Set V) (p q : Fin 3 → V),
      Function.Injective p ∧ Function.Injective q ∧
      (∀ i, p i ∈ S) ∧ (∀ i, q i ∉ S) ∧
      (∀ i j, ¬ G.Adj (p i) (p j)) ∧ (∀ i j, ¬ G.Adj (q i) (q j)) ∧
      (∀ x ∈ S, ∀ y ∉ S, G.Adj x y ↔ ∃ i, x = p i ∧ y = q i)) →
    (∃ S : Finset V,
      let k := (Finset.univ.filter (fun e : V × V =>
        e.1 ∈ S ∧ e.2 ∉ S ∧ G.Adj e.1 e.2)).card
      (k = 1 ∧ S.card = 7) ∨ (k = 2 ∧ S.card = 6)) →
    ∃ f : V → Fin 5 → Bool, ∀ x y, G.Adj x y →
      ∃ k : Fin 5, ∀ j, f x j = f y j ↔ j = k

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → G.CliqueFree 3 →
    G.Connected → 12 ≤ Fintype.card V →
    (¬ ∃ b : V → Bool, ∀ x y, G.Adj x y → b x ≠ b y) →
    (¬ ∃ c : V → Fin 5, ∀ x y, G.Adj x y →
      c x + 1 = c y ∨ c y + 1 = c x) →
    (¬ ∃ (S : Set V) (p q : Fin 3 → V),
      Function.Injective p ∧ Function.Injective q ∧
      (∀ i, p i ∈ S) ∧ (∀ i, q i ∉ S) ∧
      (∀ i j, ¬ G.Adj (p i) (p j)) ∧ (∀ i j, ¬ G.Adj (q i) (q j)) ∧
      (∀ x ∈ S, ∀ y ∉ S, G.Adj x y ↔ ∃ i, x = p i ∧ y = q i)) →
    (∀ S : Finset V, 0 < S.card → S.card < Fintype.card V →
      3 ≤ (Finset.univ.filter (fun e : V × V =>
        e.1 ∈ S ∧ e.2 ∉ S ∧ G.Adj e.1 e.2)).card) →
    (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    ∃ f : V → Fin 5 → Bool, ∀ x y, G.Adj x y →
      ∃ k : Fin 5, ∀ j, f x j = f y j ↔ j = k

def H3 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → G.CliqueFree 3 →
    G.Connected → 12 ≤ Fintype.card V →
    (¬ ∃ b : V → Bool, ∀ x y, G.Adj x y → b x ≠ b y) →
    (¬ ∃ c : V → Fin 5, ∀ x y, G.Adj x y →
      c x + 1 = c y ∨ c y + 1 = c x) →
    (¬ ∃ (S : Set V) (p q : Fin 3 → V),
      Function.Injective p ∧ Function.Injective q ∧
      (∀ i, p i ∈ S) ∧ (∀ i, q i ∉ S) ∧
      (∀ i j, ¬ G.Adj (p i) (p j)) ∧ (∀ i j, ¬ G.Adj (q i) (q j)) ∧
      (∀ x ∈ S, ∀ y ∉ S, G.Adj x y ↔ ∃ i, x = p i ∧ y = q i)) →
    (∀ S : Finset V, 0 < S.card → S.card < Fintype.card V →
      3 ≤ (Finset.univ.filter (fun e : V × V =>
        e.1 ∈ S ∧ e.2 ∉ S ∧ G.Adj e.1 e.2)).card) →
    (¬ ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    ∃ f : V → Fin 5 → Bool, ∀ x y, G.Adj x y →
      ∃ k : Fin 5, ∀ j, f x j = f y j ↔ j = k

section Helpers

private theorem align (a b : Fin 3 → Fin 5) :
    ∃ π : Equiv.Perm (Fin 5), ∃ k : Fin 5, ∀ i : Fin 3,
      a i = k ∨ π (b i) = k ∨ a i = π (b i) := by
  by_cases ha : a 1 = a 2
  · refine ⟨Equiv.swap (b 0) (a 0),a 1,?_⟩
    intro i
    fin_cases i <;> simp [ha]
  by_cases hb : b 1 = b 2
  · refine ⟨Equiv.swap (b 2) (a 0),a 0,?_⟩
    intro i
    fin_cases i <;> simp [hb]
  let e := Equiv.swap (b 1) (a 1)
  have he : e (b 1) = a 1 := Equiv.swap_apply_left _ _
  have ne : a 1 ≠ e (b 2) := by
    intro h
    exact hb (e.injective (he.trans h))
  refine ⟨e.trans (Equiv.swap (e (b 2)) (a 2)),a 0,?_⟩
  intro i
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (by
      change a 1 = Equiv.swap (e (b 2)) (a 2) (e (b 1))
      rw [he,Equiv.swap_apply_of_ne_of_ne ne ha]))
  · exact Or.inr (Or.inr (Equiv.swap_apply_left _ _).symm)

private theorem compareBits (u v z : Bool) :
    decide (u = z) = decide (v = z) ↔ u = v := by
  cases u <;> cases v <;> cases z <;> decide

private theorem twist (a b k : Fin 5) (h : a = k ∨ b = k ∨ a = b) :
    ∃ r : Fin 5, ∀ j : Fin 5,
      decide (j = a) = (if j = k then decide (j = b) else !decide (j = b)) ↔ j = r := by
  rcases h with rfl|rfl|rfl
  · refine ⟨b,fun j => ?_⟩
    by_cases h : j = a <;> by_cases u : j = b <;> simp [h,u]
  · refine ⟨a,fun j => ?_⟩
    by_cases h : j = b <;> by_cases u : j = a <;> simp [h,u]
  · refine ⟨k,fun j => ?_⟩
    by_cases h : j = a <;> by_cases u : j = k <;> simp [h,u]

private theorem glue {V : Type} (G : SimpleGraph V) (S : Set V) (p q : Fin 3 → V)
    (hp : ∀ i, p i ∈ S) (hq : ∀ i, q i ∉ S)
    (cut : ∀ x ∈ S, ∀ y ∉ S, G.Adj x y ↔ ∃ i, x = p i ∧ y = q i)
    (f g : V → Fin 5 → Bool) (z w : Fin 5 → Bool)
    (hf : ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → ∃ k, ∀ j, f x j = f y j ↔ j = k)
    (hg : ∀ x ∉ S, ∀ y ∉ S, G.Adj x y → ∃ k, ∀ j, g x j = g y j ↔ j = k)
    (fp : ∀ i, ∃ k, ∀ j, f (p i) j = z j ↔ j = k)
    (gq : ∀ i, ∃ k, ∀ j, g (q i) j = w j ↔ j = k) :
    ∃ h : V → Fin 5 → Bool, ∀ x y, G.Adj x y → ∃ k, ∀ j, h x j = h y j ↔ j = k := by
  classical
  choose a ha using fp
  choose b hb using gq
  obtain ⟨π,k,ok⟩ := align a b
  let L := fun x j => decide (f x j = z j)
  let R := fun y j => decide (g y (π.symm j) = w (π.symm j))
  let h := fun x j => if x ∈ S then L x j else if j = k then R x j else !(R x j)
  have joined (x : V) (hx : x ∈ S) (y : V) (hy : y ∉ S) (e : G.Adj x y) :
      ∃ r, ∀ j, h x j = h y j ↔ j = r := by
    obtain ⟨i,rfl,rfl⟩ := (cut x hx y hy).mp e
    obtain ⟨r,hr⟩ := twist _ _ _ (ok i)
    refine ⟨r,fun j => ?_⟩
    have eq : π.symm j = b i ↔ j = π (b i) := π.symm_apply_eq
    simpa only [h,if_pos (hp i),if_neg (hq i),L,R,ha i,hb i,eq] using hr j
  refine ⟨h,?_⟩
  intro x y he
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ S
    · obtain ⟨r,hr⟩ := hf x hx y hy he
      refine ⟨r,fun j => ?_⟩
      simp only [h,if_pos hx,if_pos hy,L,compareBits,hr]
    · exact joined _ hx _ hy he
  · by_cases hy : y ∈ S
    · obtain ⟨r,hr⟩ := joined _ hy _ hx he.symm
      exact ⟨r,fun j => (eq_comm.trans (hr j))⟩
    · obtain ⟨r,hr⟩ := hg x hx y hy he
      refine ⟨π r,fun j => ?_⟩
      have eq : π.symm j = r ↔ j = π r := π.symm_apply_eq
      by_cases hj : j = k
      · simp only [h,if_neg hx,if_neg hy,if_pos hj,R,compareBits,hr,eq]
      · have flip : ∀ u v : Bool, (!u) = (!v) ↔ u = v := by decide
        simp only [h,if_neg hx,if_neg hy,if_neg hj,flip,R,compareBits,hr,eq]

private theorem cap : OMA.R_opg_weak_pentagon_problem_R2.H1 := by
  classical
  intro V _ G _ hreg htri S p q hp hq hpS hqS hnp hcut
  let W : Type := Option {v : V // v ∈ S}
  let J : SimpleGraph W := {
    Adj := fun a b => match a, b with
      | some x, some y => G.Adj x.1 y.1
      | some x, none => ∃ i : Fin 3, x.1 = p i
      | none, some y => ∃ i : Fin 3, y.1 = p i
      | none, none => False
    symm := ⟨by
      rintro (_ | x) (_ | y) h
      · exact h
      · exact h
      · exact h
      · exact G.adj_comm _ _ |>.mp h⟩
    loopless := ⟨by
      rintro (_ | x) h
      · exact h
      · exact G.loopless.irrefl x.1 h⟩
  }
  have hcardW : Fintype.card W < Fintype.card V := by
    have hdisj : Disjoint (Finset.univ.filter (fun v : V => v ∈ S)) (Finset.univ.image q) := by
      rw [Finset.disjoint_left]
      intro v hvS hvq
      rw [Finset.mem_filter] at hvS
      rw [Finset.mem_image] at hvq
      obtain ⟨i, _, rfl⟩ := hvq
      exact hqS i hvS.2
    have hsum : (Finset.univ.filter (fun v : V => v ∈ S)).card + (Finset.univ.image q).card ≤
        Fintype.card V := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_univ _
    have hqcard : (Finset.univ.image q).card = 3 := by
      rw [Finset.card_image_of_injective _ hq, Finset.card_univ, Fintype.card_fin]
    have hScard : Fintype.card {v : V // v ∈ S} = (Finset.univ.filter (fun v : V => v ∈ S)).card :=
      Fintype.card_subtype _
    change Fintype.card (Option {v : V // v ∈ S}) < Fintype.card V
    rw [Fintype.card_option, hScard]
    omega
  have hJreg : J.IsRegularOfDegree 3 := by
    intro w
    cases w with
    | none =>
      rw [← card_neighborFinset_eq_degree]
      have hset : J.neighborFinset none =
          Finset.univ.image (fun i : Fin 3 => some (⟨p i, hpS i⟩ : {v : V // v ∈ S})) := by
        ext u
        simp only [mem_neighborFinset, Finset.mem_image, Finset.mem_univ, true_and]
        cases u with
        | none => simp [J]
        | some y =>
          constructor
          · rintro ⟨i, hi⟩
            exact ⟨i, congrArg some (Subtype.ext hi.symm)⟩
          · rintro ⟨i, hi⟩
            exact ⟨i, (congrArg Subtype.val (Option.some.inj hi)).symm⟩
      rw [hset, Finset.card_image_of_injective]
      · simp
      · intro i j hij
        exact hp (congrArg Subtype.val (Option.some.inj hij))
    | some x =>
      rw [← card_neighborFinset_eq_degree]
      have hGx : (G.neighborFinset x.1).card = 3 := by
        rw [card_neighborFinset_eq_degree]
        exact hreg x.1
      let inS : Finset V := (G.neighborFinset x.1).filter (fun y => y ∈ S)
      let liftS : Finset W := inS.attach.image (fun y => some ⟨y.1, (Finset.mem_filter.mp y.2).2⟩)
      have hlift_card : liftS.card = inS.card := by
        rw [Finset.card_image_of_injective]
        · exact Finset.card_attach
        · intro a b hab
          have h1 : (⟨a.1, (Finset.mem_filter.mp a.2).2⟩ : {v : V // v ∈ S}) =
              ⟨b.1, (Finset.mem_filter.mp b.2).2⟩ := Option.some.inj hab
          exact Subtype.ext (congrArg (fun t : {v : V // v ∈ S} => t.1) h1)
      have hnone_not_mem : (none : W) ∉ liftS := by
        simp [liftS]
      by_cases hxp : ∃ i : Fin 3, x.1 = p i
      · obtain ⟨i, hxi⟩ := hxp
        have hGsplit : G.neighborFinset x.1 = insert (q i) inS := by
          ext y
          simp only [mem_neighborFinset, Finset.mem_insert, inS, Finset.mem_filter]
          constructor
          · intro hadj
            by_cases hy : y ∈ S
            · exact Or.inr ⟨hadj, hy⟩
            · left
              obtain ⟨j, hxj, hyj⟩ := (hcut x.1 x.2 y hy).mp hadj
              have hij : j = i := hp (hxj.symm.trans hxi)
              subst hij
              exact hyj
          · rintro (rfl | ⟨hadj, _⟩)
            · exact (hcut x.1 x.2 (q i) (hqS i)).mpr ⟨i, hxi, rfl⟩
            · exact hadj
        have hqi_not : q i ∉ inS := by
          simp only [inS, Finset.mem_filter, not_and]
          intro _
          exact hqS i
        have hJsplit : J.neighborFinset (some x) = insert none liftS := by
          ext u
          simp only [mem_neighborFinset, Finset.mem_insert, liftS, Finset.mem_image,
            Finset.mem_attach, true_and, Subtype.exists, inS, Finset.mem_filter]
          cases u with
          | none =>
            exact ⟨fun _ => Or.inl rfl, fun _ => ⟨i, hxi⟩⟩
          | some y =>
            simp only [J, reduceCtorEq, false_or]
            constructor
            · intro hadj
              exact ⟨y.1, ⟨hadj, y.2⟩, rfl⟩
            · rintro ⟨v, ⟨hadj, _⟩, hv⟩
              have hvy : v = y.1 := congrArg Subtype.val (Option.some.inj hv)
              exact hvy ▸ hadj
        rw [hJsplit, Finset.card_insert_of_notMem hnone_not_mem, hlift_card]
        rw [hGsplit, Finset.card_insert_of_notMem hqi_not] at hGx
        exact hGx
      · have hGin : G.neighborFinset x.1 = inS := by
          ext y
          simp only [inS, Finset.mem_filter, mem_neighborFinset]
          refine ⟨fun hadj => ⟨hadj, ?_⟩, fun h => h.1⟩
          by_contra hy
          obtain ⟨i, hxi, _⟩ := (hcut x.1 x.2 y hy).mp hadj
          exact hxp ⟨i, hxi⟩
        have hJeq : J.neighborFinset (some x) = liftS := by
          ext u
          simp only [mem_neighborFinset, liftS, Finset.mem_image, Finset.mem_attach, true_and,
            Subtype.exists, inS, Finset.mem_filter]
          cases u with
          | none =>
            simp only [J, reduceCtorEq, exists_false, iff_false]
            exact hxp
          | some y =>
            simp only [J]
            constructor
            · intro hadj
              exact ⟨y.1, ⟨hadj, y.2⟩, rfl⟩
            · rintro ⟨v, ⟨hadj, _⟩, hv⟩
              have hvy : v = y.1 := congrArg Subtype.val (Option.some.inj hv)
              exact hvy ▸ hadj
        rw [hJeq, hlift_card, ← hGin]
        exact hGx
  have hJtri : J.CliqueFree 3 := by
    intro t ht
    rw [isNClique_iff] at ht
    obtain ⟨hcl, hcard⟩ := ht
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
    have hab' : J.Adj a b := hcl (by simp) (by simp) hab
    have hac' : J.Adj a c := hcl (by simp) (by simp) hac
    have hbc' : J.Adj b c := hcl (by simp) (by simp) hbc
    cases a with
    | none =>
      cases b with
      | none => exact hab rfl
      | some y =>
        cases c with
        | none => exact hac rfl
        | some z =>
          obtain ⟨i, hi⟩ := hab'
          obtain ⟨j, hj⟩ := hac'
          exact hnp i j (hi ▸ hj ▸ hbc')
    | some x =>
      cases b with
      | none =>
        cases c with
        | none => exact hbc rfl
        | some z =>
          obtain ⟨i, hi⟩ := hab'
          obtain ⟨j, hj⟩ := hbc'
          exact hnp i j (hi ▸ hj ▸ hac')
      | some y =>
        cases c with
        | none =>
          obtain ⟨i, hi⟩ := hac'
          obtain ⟨j, hj⟩ := hbc'
          exact hnp i j (hi ▸ hj ▸ hab')
        | some z =>
          have hxy : x.1 ≠ y.1 := fun h => hab (congrArg some (Subtype.ext h))
          have hxz : x.1 ≠ z.1 := fun h => hac (congrArg some (Subtype.ext h))
          have hyz : y.1 ≠ z.1 := fun h => hbc (congrArg some (Subtype.ext h))
          apply htri {x.1, y.1, z.1}
          rw [isNClique_iff]
          refine ⟨?_, ?_⟩
          · intro u hu v hv huv
            simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
              Set.mem_singleton_iff] at hu hv
            rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
            · exact (huv rfl).elim
            · exact hab'
            · exact hac'
            · exact (G.adj_comm _ _).mp hab'
            · exact (huv rfl).elim
            · exact hbc'
            · exact (G.adj_comm _ _).mp hac'
            · exact (G.adj_comm _ _).mp hbc'
            · exact (huv rfl).elim
          · rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
              Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
  refine ⟨W, inferInstance, J, inferInstance, hcardW, hJreg, hJtri,
    fun v => if hv : v ∈ S then some ⟨v, hv⟩ else none, none, ?_, ?_⟩
  · intro x hx y hy hadj
    simp only [dif_pos hx, dif_pos hy]
    exact hadj
  · intro i
    simp only [dif_pos (hpS i)]
    exact ⟨i, rfl⟩

private abbrev Wd := Fin 5 → Bool
private abbrev Link (a b : Wd) := ∃ k, ∀ j, a j = b j ↔ j = k
private theorem rev {a b : Wd} (h : Link a b) : Link b a := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,fun j => eq_comm.trans (hk j)⟩

variable {V : Type} {G : SimpleGraph V}

private def Good (G : SimpleGraph V) := ∃ f : V → Wd, ∀ x y, G.Adj x y → Link (f x) (f y)
private def Smaller (n : ℕ) := ∀ (U : Type) [Fintype U] (J : SimpleGraph U)
  [DecidableRel J.Adj], Fintype.card U < n → J.IsRegularOfDegree 3 → J.CliqueFree 3 → Good J

private lemma tri_free_iff (J : SimpleGraph V) :
    J.CliqueFree 3 ↔ ∀ a b c, J.Adj a b → J.Adj b c → ¬ J.Adj a c := by
  classical
  constructor
  · intro t a b c ab bc ac
    apply t {a,b,c}
    rw [isNClique_iff]
    refine ⟨?_,Finset.card_eq_three.mpr ⟨a,b,c,ab.ne,ac.ne,bc.ne,rfl⟩⟩
    intro x hx y hy ne
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
      first | exact (ne rfl).elim | assumption | exact ab.symm | exact bc.symm | exact ac.symm
  · intro t s h
    rw [isNClique_iff] at h
    obtain ⟨c,hc⟩ := h
    obtain ⟨x,y,z,a,b,d,rfl⟩ := Finset.card_eq_three.mp hc
    exact t x y z (c (by simp) (by simp) a) (c (by simp) (by simp) d)
      (c (by simp) (by simp) b)

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

private abbrev bd (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) :=
  Finset.univ.filter (fun e : V × V => e.1 ∈ s ∧ e.2 ∉ s ∧ G.Adj e.1 e.2)

private lemma flipBd (s : Finset V) : bd G sᶜ = (bd G s).image Prod.swap := by
  ext ⟨x,y⟩
  rw [Finset.mem_image]
  constructor
  · intro e
    obtain ⟨a,b,c⟩ := (show x ∉ s ∧ y ∈ s ∧ G.Adj x y by simpa [bd] using e)
    exact ⟨(y,x),by simp [bd,a,b,c.symm],rfl⟩
  · rintro ⟨⟨u,v⟩,e,h⟩
    change (v,u) = (x,y) at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    simpa [bd,adj_comm,and_comm,and_left_comm,and_assoc] using e

private lemma flipCard (s : Finset V) : (bd G sᶜ).card = (bd G s).card := by
  have inj : Function.Injective (Prod.swap : V × V → V × V) := by
    intro x y e; simpa using congrArg Prod.swap e
  rw [flipBd, Finset.card_image_of_injective _ inj]

private lemma deg3 (reg : G.IsRegularOfDegree 3) (x : V) :
    (G.neighborFinset x).card = 3 := by
  rw [card_neighborFinset_eq_degree]
  exact reg x

private lemma six (reg : G.IsRegularOfDegree 3) (t : G.CliqueFree 3)
    {x y : V} (e : G.Adj x y) {s : Finset V}
    (a : G.neighborFinset x ⊆ s) (b : G.neighborFinset y ⊆ s) : 6 ≤ s.card := by
  have d : Disjoint (G.neighborFinset x) (G.neighborFinset y) := by
    rw [Finset.disjoint_left]
    intro z h k
    exact (tri_free_iff G).mp t x y z e ((G.mem_neighborFinset ..).mp k)
      ((G.mem_neighborFinset ..).mp h)
  have h := Finset.card_le_card (Finset.union_subset a b)
  rwa [Finset.card_union_of_disjoint d,deg3 reg,deg3 reg] at h

private abbrev nb (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) (x : V) :=
  (G.neighborFinset x).filter (· ∈ s)

private lemma mass (reg : G.IsRegularOfDegree 3) (s : Finset V) :
    3*s.card = (∑ x ∈ s, (nb G s x).card) + (bd G s).card := by
  have eq : (bd G s).card =
      ∑ x ∈ s, ((G.neighborFinset x).filter (· ∉ s)).card := by
    unfold bd
    rw [Finset.card_filter,Fintype.sum_prod_type]
    have aux (x : V) : (∑ y : V, if x ∈ s ∧ y ∉ s ∧ G.Adj x y then 1 else 0 : ℕ) =
        if x ∈ s then ((G.neighborFinset x).filter (· ∉ s)).card else 0 := by
      by_cases hx : x ∈ s
      · rw [if_pos hx,← Finset.card_filter]
        congr 1
        ext
        simp [hx,and_comm]
      · simp [hx]
    rw [Finset.sum_congr rfl (fun x _ => aux x),← Finset.sum_filter,
      Finset.filter_mem_eq_inter,Finset.univ_inter]
  rw [eq,← Finset.sum_add_distrib]
  simp only [nb,Finset.card_filter_add_card_filter_not,deg3 reg,Finset.sum_const,
    smul_eq_mul,mul_comm]

private lemma parity (reg : G.IsRegularOfDegree 3) (s : Finset V) :
    ∃ m : ℕ, 3 * s.card = 2*m + (bd G s).card := by
  let J : SimpleGraph ↥s := G.induce (↑s : Set V)
  refine ⟨J.edgeFinset.card,?_⟩
  have h (x : ↥s) : J.degree x = ((G.neighborFinset x.val).filter (· ∈ s)).card := by
    rw [← card_neighborFinset_eq_degree]
    apply Finset.card_bij (fun (y : ↥s) _ => y.val)
    · intro y hy
      exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr
        ((J.mem_neighborFinset ..).mp hy),y.property⟩
    · exact fun _ _ _ _ e => Subtype.ext e
    · intro y hy
      obtain ⟨a,b⟩ := Finset.mem_filter.mp hy
      exact ⟨⟨y,b⟩,(J.mem_neighborFinset ..).mpr ((G.mem_neighborFinset ..).mp a),rfl⟩
  rw [mass reg,← J.sum_degrees_eq_twice_card_edges]
  congr 1
  exact (Finset.sum_attach s (fun x => (nb G s x).card)).symm.trans
    (Finset.sum_congr rfl fun x _ => (h x).symm)

private lemma cross {s : Finset V} {x y : V} :
    (x,y) ∈ bd G s ↔ x ∈ s ∧ y ∉ s ∧ G.Adj x y := by simp [bd]

private lemma bridgeMove (reg : G.IsRegularOfDegree 3) (s : Finset V)
    (x y z : V) (ne : y ≠ z) (h : bd G s = {(x,y),(x,z)}) :
    ∃ u : Finset V, (bd G u).card = 1 := by
  have a := cross.mp (show (x,y) ∈ bd G s by simp [h])
  have b := cross.mp (show (x,z) ∈ bd G s by simp [h])
  have sub : ({y,z} : Finset V) ⊆ G.neighborFinset x := by
    simp [Finset.insert_subset_iff, a.2.2, b.2.2]
  have card : (G.neighborFinset x \ {y,z}).card = 1 := by
    rw [Finset.card_sdiff_of_subset sub,deg3 reg,Finset.card_pair ne]
  obtain ⟨w,hw⟩ := Finset.card_eq_one.mp card
  have u := Finset.mem_sdiff.mp (show w ∈ G.neighborFinset x \ {y,z} by simp [hw])
  have e := (G.mem_neighborFinset ..).mp u.1
  have ws : w ∈ s := by
    by_contra nw
    have v := cross.mpr (show x ∈ s ∧ w ∉ s ∧ G.Adj x w from ⟨a.1,nw,e⟩)
    apply u.2
    simpa [h] using v
  refine ⟨s.erase x, Finset.card_eq_one.mpr ⟨(w,x),?_⟩⟩
  ext ⟨i,j⟩
  rw [cross,Finset.mem_singleton]
  constructor
  · rintro ⟨hi,hj,ij⟩
    obtain ⟨n,m⟩ := Finset.mem_erase.mp hi
    have js : j ∈ s := by
      by_contra v
      have g := cross.mpr (show i ∈ s ∧ j ∉ s ∧ G.Adj i j from ⟨m,v,ij⟩)
      simp [h,n] at g
    have jx : j = x := by by_contra v; exact hj (Finset.mem_erase.mpr ⟨v,js⟩)
    subst j
    have k : i ∈ G.neighborFinset x \ {y,z} := by
      refine Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset ..).mpr ij.symm,?_⟩
      simp only [Finset.mem_insert,Finset.mem_singleton]
      rintro (rfl|rfl)
      · exact a.2.1 m
      · exact b.2.1 m
    rw [hw,Finset.mem_singleton] at k
    rw [k]
  · intro v
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj v
    exact ⟨Finset.mem_erase.mpr ⟨e.symm.ne,ws⟩,by simp,e.symm⟩

private def Shore {k : ℕ} (G : SimpleGraph V) (s : Finset V) (p q : Fin k → V) :=
  Function.Injective p ∧ Function.Injective q ∧ (∀ i, p i ∈ s) ∧ (∀ i, q i ∉ s) ∧
  ∀ x ∈ s, ∀ y ∉ s, G.Adj x y ↔ ∃ i, x = p i ∧ y = q i

private lemma shoreSize {k : ℕ} {s : Finset V} {p q : Fin k → V}
    (reg : G.IsRegularOfDegree 3) (tri : G.CliqueFree 3)
    (h : Shore G s p q) (i : Fin k) (hk : k ≤ 2) : 6 ≤ s.card := by
  obtain ⟨ip,_,hp,hq,cut⟩ := h
  let D := Finset.univ.image p
  have step (x : V) (hx : x ∈ s) : ∃ y ∈ G.neighborFinset x, y ∈ s ∧ y ∉ D := by
    by_contra! bad
    let f := fun j => if x = p j then q j else p j
    have sub : G.neighborFinset x ⊆ Finset.univ.image f := by
      intro y hy
      have e := (G.mem_neighborFinset ..).mp hy
      by_cases ys : y ∈ s
      · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (bad y hy ys)
        exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,if_neg e.ne⟩
      · obtain ⟨j,a,b⟩ := (cut x hx y ys).mp e
        exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,(if_pos a).trans b.symm⟩
    have z := (Finset.card_le_card sub).trans Finset.card_image_le
    rw [deg3 reg,Finset.card_univ,Fintype.card_fin] at z
    omega
  have deep (x : V) (hx : x ∈ s) (nx : x ∉ D) : G.neighborFinset x ⊆ s := by
    intro y hy
    by_contra ys
    obtain ⟨j,a,_⟩ := (cut x hx y ys).mp ((G.mem_neighborFinset ..).mp hy)
    exact nx (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,a.symm⟩)
  obtain ⟨x,_,hx,nx⟩ := step _ (hp i)
  obtain ⟨y,hy,ys,ny⟩ := step x hx
  exact six reg tri ((G.mem_neighborFinset ..).mp hy) (deep x hx nx) (deep y ys ny)

private def Inside (G : SimpleGraph V) (s : Finset V) (f : V → Wd) :=
  ∀ x ∈ s, ∀ y ∈ s, G.Adj x y → Link (f x) (f y)

set_option maxHeartbeats 800000 in
private lemma capped {k m : ℕ} {s : Finset V} {p q : Fin k → V}
    (reg : G.IsRegularOfDegree 3) (tri : G.CliqueFree 3)
    (ih : Smaller (Fintype.card V)) (h : Shore G s p q)
    (R : Fin m → Fin m → Prop) [DecidableRel R] (t : Fin k → Fin m)
    (it : Function.Injective t) (sy : ∀ a b, R a b → R b a) (ir : ∀ a, ¬ R a a)
    (tr : ∀ a b c, R a b → R b c → ¬ R a c)
    (deg : ∀ a, (Finset.univ.filter (R a)).card +
      (Finset.univ.filter (fun i => a = t i)).card = 3)
    (lt : s.card + m < Fintype.card V) :
    ∃ (f : V → Wd) (g : Fin m → Wd), Inside G s f ∧
      (∀ i, Link (f (p i)) (g (t i))) ∧ ∀ a b, R a b → Link (g a) (g b) := by
  classical
  obtain ⟨ip,iq,hp,hq,cut⟩ := h
  let U : Type := ↥s ⊕ Fin m
  let l : ↥s → U := Sum.inl
  let r : Fin m → U := Sum.inr
  let P : Fin k → U := fun i => l ⟨p i,hp i⟩
  let J : SimpleGraph U := {
    Adj := fun a b => match a,b with
      | .inl x,.inl y => G.Adj x.val y.val
      | .inl x,.inr b | .inr b,.inl x => ∃ i, x.val = p i ∧ b = t i
      | .inr a,.inr b => R a b
    symm := ⟨by
      rintro (x|a) (y|b) e
      · exact (G.adj_comm _ _).mp e
      · exact e
      · exact e
      · exact sy _ _ e⟩
    loopless := ⟨by
      rintro (x|a)
      · exact G.loopless.irrefl _
      · exact ir a⟩ }
  have jt : J.CliqueFree 3 := by
    apply (tri_free_iff J).mpr
    have one (x y : ↥s) (a : Fin m) (e : J.Adj (l x) (r a)) (d : J.Adj (l y) (r a)) :
        ¬ J.Adj (l x) (l y) := by
      obtain ⟨i,u,v⟩ := e
      obtain ⟨j,w,z⟩ := d
      have eq := it (v.symm.trans z)
      subst j
      exact fun e => (show G.Adj x.val y.val from e).ne (u.trans w.symm)
    have two (a b : Fin m) (x : ↥s) (e : J.Adj (l x) (r a)) (d : J.Adj (l x) (r b)) :
        ¬ J.Adj (r a) (r b) := by
      obtain ⟨i,u,v⟩ := e
      obtain ⟨j,w,z⟩ := d
      have eq := ip (u.symm.trans w)
      subst j
      exact fun e => e.ne (congrArg r (v.trans z.symm))
    rintro (x|a) (y|b) (z|c) e d w
    · exact (tri_free_iff G).mp tri x.val y.val z.val e d w
    · exact one x y c w d e
    · exact one x z b e d.symm w
    · exact two b c x e w d
    · exact one y z a e.symm w.symm d
    · exact two a c y e.symm d w
    · exact two a b z w.symm d.symm e
    · exact tr a b c e d w
  have jr : J.IsRegularOfDegree 3 := by
    intro v
    rw [← card_neighborFinset_eq_degree]
    have il : Function.Injective l := fun _ _ e => Sum.inl.inj e
    have im : Function.Injective r := fun _ _ e => Sum.inr.inj e
    cases v with
    | inl x =>
      let A := Finset.univ.filter (fun y : ↥s => G.Adj x.val y.val)
      let B := Finset.univ.filter (fun i => x.val = p i)
      have ej : J.neighborFinset (l x) = A.image l ∪ B.image (r ∘ t) := by
        ext u
        rw [J.mem_neighborFinset]
        cases u with
        | inl y =>
          change G.Adj x.val y.val ↔ _
          simp only [Finset.mem_union, Finset.mem_image, A, B, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h
            exact Or.inl ⟨y, h, rfl⟩
          · rintro (⟨z, h, e⟩ | ⟨i, _, e⟩)
            · dsimp only [l] at e
              exact Sum.inl.inj e ▸ h
            · dsimp only [Function.comp_apply, r] at e; cases e
        | inr b =>
          change (∃ i, x.val = p i ∧ b = t i) ↔ _
          simp only [Finset.mem_union, Finset.mem_image, A, B, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, hi, hb⟩
            exact Or.inr ⟨i, hi, congrArg Sum.inr hb.symm⟩
          · rintro (⟨z, _, e⟩ | ⟨i, hi, e⟩)
            · dsimp only [l] at e; cases e
            · dsimp only [Function.comp_apply, r] at e
              exact ⟨i, hi, (Sum.inr.inj e).symm⟩
      have eg : G.neighborFinset x.val = A.image Subtype.val ∪ B.image q := by
        ext y
        simp only [G.mem_neighborFinset,Finset.mem_union,Finset.mem_image,A,B,
          Finset.mem_filter,Finset.mem_univ,true_and]
        constructor
        · intro e
          by_cases u : y ∈ s
          · exact Or.inl ⟨⟨y,u⟩,e,rfl⟩
          · obtain ⟨i,a,b⟩ := (cut _ x.property _ u).mp e
            exact Or.inr ⟨i,a,b.symm⟩
        · rintro (⟨z,e,rfl⟩|⟨i,a,rfl⟩)
          · exact e
          · exact (cut _ x.property _ (hq i)).mpr ⟨i,a,rfl⟩
      have dj : Disjoint (A.image l) (B.image (r ∘ t)) := by
        rw [Finset.disjoint_left]
        rintro _ h1 h2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, e⟩ := Finset.mem_image.mp h2
        dsimp only [Function.comp_apply, l, r] at e
        cases e
      have dg : Disjoint (A.image Subtype.val) (B.image q) := by
        rw [Finset.disjoint_left]
        intro y a b
        obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp a
        obtain ⟨i,_,e⟩ := Finset.mem_image.mp b
        exact hq i (by rw [e]; exact z.property)
      change (J.neighborFinset (l x)).card = 3
      rw [ej,Finset.card_union_of_disjoint dj,Finset.card_image_of_injective _ il,
        Finset.card_image_of_injective _ (im.comp it)]
      have e := deg3 reg x.val
      rwa [eg,Finset.card_union_of_disjoint dg,Finset.card_image_of_injective _ Subtype.val_injective,
        Finset.card_image_of_injective _ iq] at e
    | inr a =>
      let A := Finset.univ.filter (R a)
      let B := Finset.univ.filter (fun i => a = t i)
      have ej : J.neighborFinset (r a) = A.image r ∪ B.image P := by
        ext u
        rw [J.mem_neighborFinset]
        cases u with
        | inl x =>
          change (∃ i, x.val = p i ∧ a = t i) ↔ _
          simp only [Finset.mem_union, Finset.mem_image, B, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, e, d⟩
            exact Or.inr ⟨i, d, congrArg Sum.inl (Subtype.ext e.symm)⟩
          · rintro (⟨y, _, e⟩ | ⟨i, d, e⟩)
            · dsimp only [r] at e; cases e
            · dsimp only [P, l] at e
              exact ⟨i, (congrArg Subtype.val (Sum.inl.inj e)).symm, d⟩
        | inr b =>
          change R a b ↔ _
          simp only [Finset.mem_union, Finset.mem_image, A, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h
            exact Or.inl ⟨b, h, rfl⟩
          · rintro (⟨y, h, e⟩ | ⟨i, _, e⟩)
            · dsimp only [r] at e
              exact Sum.inr.inj e ▸ h
            · dsimp only [P, l] at e; cases e
      have dj : Disjoint (A.image r) (B.image P) := by
        rw [Finset.disjoint_left]
        rintro _ h1 h2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, e⟩ := Finset.mem_image.mp h2
        dsimp only [P, l, r] at e
        cases e
      have inj : Function.Injective P := fun _ _ e => ip (congrArg Subtype.val (il e))
      change (J.neighborFinset (r a)).card = 3
      rw [ej,Finset.card_union_of_disjoint dj,Finset.card_image_of_injective _ im,
        Finset.card_image_of_injective _ inj]
      exact deg a
  have size : Fintype.card U < Fintype.card V := by simpa [U] using lt
  obtain ⟨F,hF⟩ := ih U J size jr jt
  refine ⟨fun x => if h : x ∈ s then F (l ⟨x,h⟩) else fun _ => false,F ∘ r,?_,?_,?_⟩
  · intro x hx y hy e
    simp only [dif_pos hx,dif_pos hy]
    exact hF (l ⟨x,hx⟩) (l ⟨y,hy⟩) e
  · intro i
    simp only [dif_pos (hp i),Function.comp_apply]
    exact hF (P i) (r (t i)) ⟨i,rfl,rfl⟩
  · exact fun a b e => hF (r a) (r b) e

private abbrev base (a b : ℕ) : Prop :=
  ((a < 3 ∧ 3 ≤ b) ∨ (b < 3 ∧ 3 ≤ a)) ∧ (a,b) ≠ (0,3) ∧ (a,b) ≠ (3,0)
private abbrev R6 (a b : Fin 6) := base a.val b.val
private abbrev R7 (a b : Fin 7) := (a.val < 6 ∧ b.val < 6 ∧ base a.val b.val) ∨
  (a = 6 ∧ (b = 0 ∨ b = 3)) ∨ (b = 6 ∧ (a = 0 ∨ a = 3))
private instance decSix : DecidableRel R6 := fun a b => by unfold R6 base; infer_instance
private instance decSeven : DecidableRel R7 := fun a b => by unfold R7 base; infer_instance
private def pin (i : Fin 2) : Fin 6 := if i = 0 then 0 else 3

private lemma join {s : Finset V} {f g : V → Wd} (hf : Inside G s f) (hg : Inside G sᶜ g)
    (h : ∀ x y, (x,y) ∈ bd G s → Link (f x) (g y)) : Good G := by
  refine ⟨fun x => if x ∈ s then f x else g x,?_⟩
  intro x y e
  by_cases a : x ∈ s <;> by_cases b : y ∈ s <;> simp only [a,b,if_true,if_false]
  · exact hf x a y b e
  · exact h _ _ (cross.mpr ⟨a,b,e⟩)
  · exact rev (h _ _ (cross.mpr ⟨b,a,e.symm⟩))
  · exact hg x (Finset.mem_compl.mpr a) y (Finset.mem_compl.mpr b) e

private def move (π : Equiv.Perm (Fin 5)) (z : Wd) (b : Bool) (w : Wd) : Wd :=
  fun j => decide (decide (w (π j) = z (π j)) = (b && decide (j ≠ 1)))

private lemma moved {s : Finset V} {f : V → Wd} (hf : Inside G s f)
    (π : Equiv.Perm (Fin 5)) (z : Wd) (b : Bool) : Inside G s (move π z b ∘ f) := by
  intro x hx y hy e
  obtain ⟨k,h⟩ := hf x hx y hy e
  refine ⟨π.symm k,fun j => ?_⟩
  simp only [Function.comp_apply,move,compareBits,h,π.eq_symm_apply]

private lemma orient {k : ℕ} {s : Finset V} {p q : Fin k → V}
    (ip : Function.Injective p) (iq : Function.Injective q)
    (h : ∀ x y, (x,y) ∈ bd G s ↔ ∃ i, x = p i ∧ y = q i) :
    Shore G s p q ∧ Shore G sᶜ q p := by
  have a i := cross.mp ((h (p i) (q i)).mpr ⟨i,rfl,rfl⟩)
  refine ⟨⟨ip,iq,fun i => (a i).1,fun i => (a i).2.1,?_⟩,
    ⟨iq,ip,fun i => Finset.mem_compl.mpr (a i).2.1,
      fun i e => Finset.mem_compl.mp e (a i).1,?_⟩⟩
  · intro x hx y hy; simpa [cross,hx,hy] using h x y
  · intro y hy x hx
    have u : x ∈ s := by simpa using hx
    rw [adj_comm]
    simpa [cross,u,Finset.mem_compl.mp hy,and_comm] using h x y

set_option maxHeartbeats 1000000 in
private lemma singleSide {s : Finset V} {p q : Fin 1 → V}
    (reg : G.IsRegularOfDegree 3) (tri : G.CliqueFree 3)
    (ih : Smaller (Fintype.card V)) (h : Shore G s p q)
    (lt : s.card + 7 < Fintype.card V) : ∃ f, Inside G s f := by
  obtain ⟨f,_,hf,_⟩ := capped reg tri ih h R7 (fun _ => 6)
    (fun _ _ _ => Subsingleton.elim _ _) (by decide) (by decide) (by decide) (by decide) lt
  exact ⟨f,hf⟩

private abbrev pat (b : Bool) (j : Fin 5) := if b then j.val < 3 else j = 0
private def sw (a b : Fin 5) := (Equiv.swap (3 : Fin 5) a).trans (Equiv.swap 4 b)

set_option maxHeartbeats 1200000 in
private lemma normal (x y z w : Wd) (a : Link x y) (b : Link y z) (c : Link z w) :
    ∃ (π : Equiv.Perm (Fin 5)) (d : Bool), ∀ j, x (π j) = w (π j) ↔ pat d j := by
  obtain ⟨i,hi⟩ := a
  obtain ⟨k,hk⟩ := b
  obtain ⟨l,hl⟩ := c
  have eq (u v r s : Bool) : u = s ↔ ((u = v ↔ v = r) ↔ r = s) := by
    cases u <;> cases v <;> cases r <;> cases s <;> decide
  have aux (j) : x j = w j ↔ ((j = i ↔ j = k) ↔ j = l) := by
    rw [eq (x j) (y j) (z j) (w j),hi,hk,hl]
  have single (u : Fin 5) (e : ∀ j, x j = w j ↔ j = u) :
      ∃ (π : Equiv.Perm (Fin 5)) (d : Bool), ∀ j, x (π j) = w (π j) ↔ pat d j := by
    refine ⟨Equiv.swap 0 u,false,fun j => ?_⟩
    rw [e]
    change Equiv.swap (0 : Fin 5) u j = u ↔ j = 0
    conv_lhs => rhs; rw [← Equiv.swap_apply_left (0 : Fin 5) u]
    exact (Equiv.swap 0 u).injective.eq_iff
  by_cases e : i = k
  · exact single l (by intro j; simp [aux,e])
  by_cases f : k = l
  · exact single i (by intro j; rw [aux,f]; tauto)
  by_cases g : i = l
  · exact single k (by intro j; rw [aux,g]; tauto)
  have tab : ∀ i k l : Fin 5, i ≠ k → k ≠ l → i ≠ l →
      ∃ a b : Fin 5, ∀ j : Fin 5,
      (((sw a b j = i ↔ sw a b j = k) ↔ sw a b j = l) ↔ j.val < 3) := by decide +kernel
  obtain ⟨a,b,t⟩ := tab i k l e f g
  exact ⟨sw a b,true,fun j => (aux _).trans (t j)⟩

set_option maxHeartbeats 1000000 in
private lemma repair {s : Finset V} {p q : Fin 2 → V} (reg : G.IsRegularOfDegree 3)
    (h : Shore G s p q) {f : V → Wd} (hf : Inside G s f) (same : f (p 0) = f (p 1)) :
    ∃ (g : V → Wd) (π : Equiv.Perm (Fin 5)), Inside G s g ∧
      ∀ j, g (p 0) (π j) = g (p 1) (π j) ↔ j.val < 3 := by
  obtain ⟨ip,_,hp,hq,cut⟩ := h
  let x := p 0
  have e := (cut x (hp 0) _ (hq 0)).mpr ⟨0,rfl,rfl⟩
  have card : ((G.neighborFinset x).erase (q 0)).card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset ..).mpr e),deg3 reg]
  obtain ⟨y,z,_,eq⟩ := Finset.card_eq_two.mp card
  have both (u : V) : ∃ i, u ∈ s → G.Adj x u → ∀ j, f x j = f u j ↔ j = i := by
    by_cases a : u ∈ s ∧ G.Adj x u
    · obtain ⟨i,b⟩ := hf x (hp 0) u a.1 a.2
      exact ⟨i,fun _ _ => b⟩
    exact ⟨0,fun b c => (a ⟨b,c⟩).elim⟩
  obtain ⟨i,hi⟩ := both y
  obtain ⟨k,hk⟩ := both z
  let l := if i = k then i + 1 else k
  have il : i ≠ l := by
    unfold l
    split
    · exact (show ∀ u : Fin 5, u ≠ u + 1 by decide) i
    · assumption
  let w : Wd := fun j => if j = i ∨ j = l then !(f x j) else f x j
  let g := fun u => if u = x then w else f u
  have step (u) (hu : u ∈ s) (a : G.Adj x u) : Link w (f u) := by
    have m : u ∈ (G.neighborFinset x).erase (q 0) :=
      Finset.mem_erase.mpr ⟨fun b => hq 0 (b ▸ hu),(G.mem_neighborFinset ..).mpr a⟩
    rw [eq,Finset.mem_insert,Finset.mem_singleton] at m
    have flip : ∀ b c : Bool, (!b) = c ↔ b ≠ c := by decide
    have aux (b : ∀ j, f x j = f u j ↔ j = i) : Link w (f u) := by
      refine ⟨l,fun j => ?_⟩
      by_cases d : j = i
      · subst j; simp [w,flip,Ne,b,il]
      · by_cases v : j = l <;> simp [w,d,v,flip,Ne,b,Ne.symm il]
    rcases m with m|m <;> subst u
    · exact aux (hi hu a)
    · by_cases d : i = k
      · exact aux (by simpa [d] using hk hu a)
      have b : ∀ j, f x j = f z j ↔ j = l := by simpa [l,d] using hk hu a
      refine ⟨i,fun j => ?_⟩
      by_cases v : j = i
      · subst j; simp [w,flip,Ne,b,il]
      · by_cases u : j = l <;> simp [w,v,u,flip,Ne,b,Ne.symm il]
  have tab : ∀ i l : Fin 5, i ≠ l → ∃ a b : Fin 5, ∀ j : Fin 5,
      (¬ (sw a b j = i ∨ sw a b j = l)) ↔ j.val < 3 := by decide
  obtain ⟨a,b,d⟩ := tab i l il
  refine ⟨g,sw a b,?_,?_⟩
  · intro u hu v hv uv
    by_cases ux : u = x
    · subst u; simpa only [g,if_pos rfl,if_neg uv.symm.ne] using step v hv uv
    by_cases vx : v = x
    · subst v; simpa only [g,if_pos rfl,if_neg ux] using rev (step u hu uv.symm)
    simpa only [g,if_neg ux,if_neg vx] using hf u hu v hv uv
  · intro j
    have nx : p 1 ≠ x := fun e => (by decide : (1 : Fin 2) ≠ 0) (ip e)
    change g x (sw a b j) = g (p 1) (sw a b j) ↔ j.val < 3
    change f x = f (p 1) at same
    rw [← d]
    simp only [g,if_pos (rfl : x = x),if_neg nx,← same,w]
    split
    · rename_i v; simp [v]
    · rename_i v; simp [v]

set_option maxHeartbeats 1000000 in
private lemma doubleSide {s : Finset V} {p q : Fin 2 → V}
    (reg : G.IsRegularOfDegree 3) (tri : G.CliqueFree 3)
    (ih : Smaller (Fintype.card V)) (h : Shore G s p q)
    (lt : s.card + 6 < Fintype.card V) :
    ∃ (f : V → Wd) (π : Equiv.Perm (Fin 5)) (b : Bool), Inside G s f ∧
      ∀ j, f (p 0) (π j) = f (p 1) (π j) ↔ pat b j := by
  obtain ⟨f,g,hf,a,b⟩ := capped reg tri ih h R6 pin
    (by unfold Function.Injective; decide) (by decide) (by decide) (by decide) (by decide) lt
  by_cases e : f (p 0) = f (p 1)
  · obtain ⟨u,v,w,d⟩ := repair reg h hf e
    exact ⟨u,v,true,w,d⟩
  have path (x y z w : Wd) (a : Link x y) (b : Link y z) (c : Link z w) :
      Link x w ∨ ∃ t, Link x t ∧ Link t w := by
    obtain ⟨π,d,hπ⟩ := normal x y z w a b c
    cases d
    · left
      refine ⟨π 0,fun j => ?_⟩
      obtain ⟨i,rfl⟩ := π.surjective j
      rw [π.injective.eq_iff]
      exact hπ i
    · right
      refine ⟨fun j => if j = π 3 then x j else !(x j),⟨π 3,?_⟩,⟨π 4,?_⟩⟩
      · intro j; by_cases hj : j = π 3 <;> simp [hj]
      · intro j
        obtain ⟨i,rfl⟩ := π.surjective j
        have flip : ∀ b c : Bool, (!b) = c ↔ b ≠ c := by decide
        simp only [π.injective.eq_iff]
        split <;> simp only [flip,Ne,hπ] <;> simp [pat] <;> omega
  have u : Link (f (p 0)) (g 0) := a 0
  have v : Link (g 3) (f (p 1)) := rev (a 1)
  rcases path _ _ _ _ (b 0 4 (by decide)) (b 4 1 (by decide)) (b 1 3 (by decide)) with d|⟨t,d,r⟩
  · obtain ⟨π,c,j⟩ := normal _ _ _ _ u d v
    exact ⟨f,π,c,hf,j⟩
  rcases path _ _ _ _ u d r with j|⟨z,j,l⟩
  · obtain ⟨i,hi⟩ := j
    obtain ⟨k,hk⟩ := v
    have eq (s) : f (p 0) s = f (p 1) s ↔ (s = i ↔ s = k) := by
      rw [← hi,← hk]
      generalize f (p 0) s = A, g 3 s = B, f (p 1) s = C
      cases A <;> cases B <;> cases C <;> decide
    have ne : i ≠ k := fun d => e (funext fun s => (eq s).mpr (by rw [d]))
    have tab : ∀ i k : Fin 5, i ≠ k → ∃ a b : Fin 5, ∀ j : Fin 5,
        (sw a b j = i ↔ sw a b j = k) ↔ j.val < 3 := by decide
    obtain ⟨a,b,d⟩ := tab i k ne
    exact ⟨f,sw a b,true,hf,fun j => (eq _).trans (d j)⟩
  obtain ⟨π,c,j⟩ := normal _ _ _ _ j l v
  exact ⟨f,π,c,hf,j⟩

private lemma merged {s : Finset V} {p q : Fin 2 → V}
    (h : ∀ x y, (x,y) ∈ bd G s ↔ ∃ i, x = p i ∧ y = q i)
    {f g : V → Wd} {π σ : Equiv.Perm (Fin 5)} {b c : Bool}
    (hf : Inside G s f) (hg : Inside G sᶜ g)
    (a : ∀ j, f (p 0) (π j) = f (p 1) (π j) ↔ pat b j)
    (d : ∀ j, g (q 0) (σ j) = g (q 1) (σ j) ↔ pat c j) : Good G := by
  apply join (moved hf π (f (p 1)) false) (moved hg σ (g (q 1)) true)
  intro x y e
  obtain ⟨i,rfl,rfl⟩ := (h x y).mp e
  have flip : ∀ u v w : Bool, decide (u = false) = decide (v = w) ↔
      ((u = v) ↔ w = false) := by decide
  rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) i with rfl | rfl
  · refine ⟨if b = c then 1 else 2,fun j => ?_⟩
    simp only [Function.comp_apply,move,Bool.false_and,Bool.true_and]
    rw [flip,decide_eq_decide,a,d]
    cases b <;> cases c <;> fin_cases j <;> simp only [pat] <;> decide
  · refine ⟨1,fun j => ?_⟩
    simp [move]

set_option maxHeartbeats 1000000 in
private lemma cuts (reg : G.IsRegularOfDegree 3) (tri : G.CliqueFree 3)
    (ih : Smaller (Fintype.card V))
    (small : ∀ s : Finset V, ((bd G s).card = 1 ∧ s.card = 7) ∨
      ((bd G s).card = 2 ∧ s.card = 6) → Good G)
    (s : Finset V) (pos : 0 < (bd G s).card) (low : (bd G s).card < 3) : Good G := by
  by_cases one : ∃ u : Finset V, (bd G u).card = 1
  · obtain ⟨u,hu⟩ := one
    obtain ⟨⟨x,y⟩,eq⟩ := Finset.card_eq_one.mp hu
    have cut (a b) : (a,b) ∈ bd G u ↔ ∃ _ : Fin 1, a = x ∧ b = y := by simp [eq]
    obtain ⟨l,r⟩ := orient (p := fun _ : Fin 1 => x) (q := fun _ => y)
      (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ _ => Subsingleton.elim _ _) cut
    have big (v : Finset V) (m : (bd G v).card = 1) (h : 6 ≤ v.card) :
        Good G ∨ 7 < v.card := by
      obtain ⟨z,hz⟩ := parity reg v
      by_cases e : v.card = 7
      · exact Or.inl (small v (.inl ⟨m,e⟩))
      right; omega
    rcases big u hu (shoreSize reg tri l 0 (by decide)) with a|a
    · exact a
    rcases big uᶜ ((flipCard u).trans hu) (shoreSize reg tri r 0 (by decide)) with b|b
    · exact b
    have sum := Finset.card_add_card_compl u
    obtain ⟨f,hf⟩ := singleSide reg tri ih l (by omega)
    obtain ⟨g,hg⟩ := singleSide reg tri ih r (by omega)
    apply join (moved hf (Equiv.refl _) (f x) false) (moved hg (Equiv.refl _) (g y) true)
    intro i j e
    obtain ⟨_,rfl,rfl⟩ := (cut i j).mp e
    exact ⟨1,fun j => by simp [move]⟩
  have two : (bd G s).card = 2 := by
    by_contra e; exact one ⟨s,by omega⟩
  obtain ⟨⟨x,y⟩,⟨z,w⟩,ne,eq⟩ := Finset.card_eq_two.mp two
  have a : x ≠ z := by
    intro hx; subst z
    exact one (bridgeMove reg s x y w (fun e => ne (by rw [e])) eq)
  have b : y ≠ w := by
    intro hy; subst w
    exact one (bridgeMove reg sᶜ y x z a (by rw [flipBd,eq]; simp))
  let p : Fin 2 → V := ![x,z]
  let q : Fin 2 → V := ![y,w]
  have cut (i j) : (i,j) ∈ bd G s ↔ ∃ k, i = p k ∧ j = q k := by
    simp [eq,Fin.exists_fin_succ,p,q]
  obtain ⟨l,r⟩ := orient (p := p) (q := q)
    (by intro i j; fin_cases i <;> fin_cases j <;> simp [p,a,Ne.symm a])
    (by intro i j; fin_cases i <;> fin_cases j <;> simp [q,b,Ne.symm b]) cut
  by_cases u : s.card = 6
  · exact small s (.inr ⟨two,u⟩)
  by_cases v : sᶜ.card = 6
  · exact small sᶜ (.inr ⟨(flipCard s).trans two,v⟩)
  have m := shoreSize reg tri l 0 (by decide)
  have n := shoreSize reg tri r 0 (by decide)
  have sum := Finset.card_add_card_compl s
  obtain ⟨f,π,c,hf,d⟩ := doubleSide reg tri ih l (by omega)
  obtain ⟨g,σ,k,hg,e⟩ := doubleSide reg tri ih r (by omega)
  exact merged cut hf hg d e

private lemma closedSide (reg : G.IsRegularOfDegree 3) (tri : G.CliqueFree 3)
    (ih : Smaller (Fintype.card V)) (s : Finset V) (lt : s.card < Fintype.card V)
    (h : bd G s = ∅) : ∃ f, Inside G s f := by
  let J : SimpleGraph ↥s := G.induce (↑s : Set V)
  have jr : J.IsRegularOfDegree 3 := by
    intro x
    rw [← card_neighborFinset_eq_degree,← deg3 reg x.val]
    apply Finset.card_bij (fun (y : ↥s) _ => y.val)
    · exact fun y hy => (G.mem_neighborFinset ..).mpr ((J.mem_neighborFinset ..).mp hy)
    · exact fun _ _ _ _ e => Subtype.ext e
    · intro y hy
      have e := (G.mem_neighborFinset ..).mp hy
      have ys : y ∈ s := by
        by_contra a
        have b : (x.val,y) ∈ bd G s := cross.mpr ⟨x.property,a,e⟩
        simp [h] at b
      exact ⟨⟨y,ys⟩,(J.mem_neighborFinset ..).mpr e,rfl⟩
  obtain ⟨f,hf⟩ := ih ↥s J (by simpa using lt) jr ((tri_free_iff J).mpr
    (fun x y z => (tri_free_iff G).mp tri x.val y.val z.val))
  refine ⟨fun x => if a : x ∈ s then f ⟨x,a⟩ else fun _ => false,?_⟩
  intro x hx y hy e
  simp only [dif_pos hx,dif_pos hy]
  exact hf ⟨x,hx⟩ ⟨y,hy⟩ e

private def bits (n : ℕ) : Wd := fun j => n.testBit j.val
private def pent (i : Fin 5) := bits (![0,30,3,24,15] i)
private lemma pentOK : ∀ i : Fin 5, Link (pent i) (pent (i+1)) := by unfold Link; decide

set_option maxHeartbeats 1000000 in
private lemma findFive [Nonempty V] (reg : G.IsRegularOfDegree 3) (tri : G.CliqueFree 3)
    (size : Fintype.card V < 12)
    (non : ¬ ∃ b : V → Bool, ∀ x y, G.Adj x y → b x ≠ b y) :
    ∃ p : Fin 5 → V, ∀ i, G.Adj (p i) (p (i+1)) := by
  classical
  by_contra no
  let o := Classical.choice (inferInstance : Nonempty V)
  let N := G.neighborFinset o
  let A := N.biUnion (fun v => G.neighborFinset v)
  let B := Aᶜ
  let R := B \ N
  have ind (x) (hx : x ∈ A) (y) (hy : y ∈ A) : ¬ G.Adj x y := by
    obtain ⟨a,ha,ax⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨b,hb,byy⟩ := Finset.mem_biUnion.mp hy
    have u := (G.mem_neighborFinset ..).mp ha
    have v := (G.mem_neighborFinset ..).mp hb
    have d := (G.mem_neighborFinset ..).mp ax
    have e := (G.mem_neighborFinset ..).mp byy
    intro xy
    apply no
    refine ⟨![o,a,x,y,b],?_⟩
    intro i
    fin_cases i
    · exact u
    · exact d
    · exact xy
    · exact e.symm
    · exact v.symm
  have nB : N ⊆ B := by
    intro x hx
    apply Finset.mem_compl.mpr
    intro h
    obtain ⟨a,u,v⟩ := Finset.mem_biUnion.mp h
    exact (tri_free_iff G).mp tri o a x ((G.mem_neighborFinset ..).mp u)
      ((G.mem_neighborFinset ..).mp v) ((G.mem_neighborFinset ..).mp hx)
  have three : N.card = 3 := deg3 reg _
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < N.card by omega)
  have low := Finset.card_le_card (show G.neighborFinset a ⊆ A from
    fun x hx => Finset.mem_biUnion.mpr ⟨a,ha,hx⟩)
  rw [deg3 reg] at low
  have edge : ∃ x ∈ B, ∃ y ∈ B, G.Adj x y := by
    by_contra! h
    apply non
    refine ⟨fun x => decide (x ∈ A),fun x y e => ?_⟩
    by_cases i : x ∈ A <;> by_cases j : y ∈ A
    · exact (ind _ i _ j e).elim
    · simp [i,j]
    · simp [i,j]
    · exact (h _ (Finset.mem_compl.mpr i) _ (Finset.mem_compl.mpr j) e).elim
  have stay (x) (hx : x ∈ B) (y) (hy : y ∈ B) (e : G.Adj x y) : x ∈ R :=
    Finset.mem_sdiff.mpr ⟨hx,fun u => Finset.mem_compl.mp hy
      (Finset.mem_biUnion.mpr ⟨x,u,(G.mem_neighborFinset ..).mpr e⟩)⟩
  obtain ⟨x,hx,y,hy,xy⟩ := edge
  have xr := stay _ hx _ hy xy
  have yr := stay _ hy _ hx xy.symm
  have rb : R ⊆ B := Finset.sdiff_subset
  have sub (z) (hz : z ∈ R) : nb G B z ⊆ R.erase z := by
    intro w hw
    obtain ⟨e,u⟩ := Finset.mem_filter.mp hw
    have d := (G.mem_neighborFinset ..).mp e
    exact Finset.mem_erase.mpr ⟨d.symm.ne,stay _ u _ (rb hz) d.symm⟩
  have ma := mass reg A
  have zero : ∑ z ∈ A, (nb G A z).card = 0 := by
    apply Finset.sum_eq_zero
    intro z hz
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨e,u⟩ := Finset.mem_filter.mp hw
    exact ind _ hz _ u ((G.mem_neighborFinset ..).mp e)
  have mb := mass reg B
  have cut : (bd G B).card = (bd G A).card := flipCard A
  have sr : (∑ z ∈ R, (nb G B z).card) = ∑ z ∈ B, (nb G B z).card := by
    apply Finset.sum_subset rb
    intro z hz nz
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨e,u⟩ := Finset.mem_filter.mp hw
    exact nz (stay _ hz _ u ((G.mem_neighborFinset ..).mp e))
  have count : A.card + B.card = Fintype.card V := Finset.card_add_card_compl A
  have rsize : R.card = B.card - N.card := Finset.card_sdiff_of_subset nB
  obtain ⟨m,h⟩ := parity reg Finset.univ
  rw [Finset.card_univ,show bd G Finset.univ = ∅ by ext; simp [bd],Finset.card_empty] at h
  have bound (z) (hz : z ∈ R) : (nb G B z).card ≤ R.card - 1 := by
    simpa [Finset.card_erase_of_mem hz] using Finset.card_le_card (sub z hz)
  have lo := Finset.card_pos.mpr (show R.Nonempty from ⟨x,xr⟩)
  have total : (∑ z ∈ R, (nb G B z).card) ≤ ∑ _z ∈ R, (R.card - 1) :=
    Finset.sum_le_sum bound
  have positive : 0 < ∑ z ∈ R, (nb G B z).card := by
    have mem : y ∈ nb G B x :=
      Finset.mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr xy,hy⟩
    exact lt_of_lt_of_le (Finset.card_pos.mpr ⟨y,mem⟩)
      (Finset.single_le_sum (f := fun z => (nb G B z).card) (fun _ _ => Nat.zero_le _) xr)
  have ub := total
  rw [Finset.sum_const,smul_eq_mul] at ub
  have rr : R.card = 2 ∨ R.card = 3 ∨ R.card = 4 := by
    have v := Finset.card_le_card (show ({x,y} : Finset V) ⊆ R by simp [Finset.insert_subset_iff, xr, yr])
    rw [Finset.card_pair xy.ne] at v
    omega
  have full : (∑ z ∈ R, (nb G B z).card) = ∑ _z ∈ R, (R.card - 1) := by
    rw [Finset.sum_const,smul_eq_mul]
    rcases rr with e|e|e <;> rw [e] at ub ⊢ <;> omega
  have all (z) (hz : z ∈ R) : nb G B z = R.erase z := by
    apply Finset.eq_of_subset_of_card_le (sub z hz)
    rw [Finset.card_erase_of_mem hz]
    by_contra! lt
    exact (Finset.sum_lt_sum bound ⟨z,hz,lt⟩).ne full
  have r3 : 3 ≤ R.card := by
    by_contra! lt
    have r2 : R.card = 2 := by omega
    rw [r2] at ub
    omega
  have ex : ((R.erase x).erase y).Nonempty := by
    rw [← Finset.card_pos,Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨xy.symm.ne,yr⟩),
      Finset.card_erase_of_mem xr]
    omega
  obtain ⟨z,hz⟩ := ex
  obtain ⟨zy,u⟩ := Finset.mem_erase.mp hz
  have get (v) (hv : v ∈ R) (e : z ∈ R.erase v) : G.Adj v z := by
    rw [← all v hv] at e
    exact (G.mem_neighborFinset ..).mp (Finset.mem_filter.mp e).1
  exact (tri_free_iff G).mp tri x y z xy
    (get y yr (Finset.mem_erase.mpr ⟨zy,(Finset.mem_erase.mp u).2⟩)) (get x xr u)

private abbrev Valid {m : ℕ} (d : Fin 5 → Fin m) (R : Fin m → Fin m → Bool) :=
  (∀ i, (Finset.univ.filter (fun j => R i j = true)).card +
    (Finset.univ.filter (fun j => d j = i)).card = 3) ∧
  (∀ i j k, R i j = true → R j k = true → R i k ≠ true)

private abbrev Paint {m : ℕ} (d : Fin 5 → Fin m) (R : Fin m → Fin m → Bool)
    (w : Fin m → ℕ) :=
  (∀ i, Link (pent i) (bits (w (d i)))) ∧
  ∀ i j, R i j = true → Link (bits (w i)) (bits (w j))

private def Solves {m : ℕ} (d : Fin 5 → Fin m) :=
  ∀ R : Fin m → Fin m → Bool, (∀ i, R i i = false) → (∀ i j, R i j = R j i) →
    Valid d R → ∃ w, Paint d R w

private def mat3 (a b c : Bool) : Fin 3 → Fin 3 → Bool :=
  ![![false,a,b],![a,false,c],![b,c,false]]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private lemma cert0 : Solves (![0,1,0,1,2] : Fin 5 → Fin 3) := by
  intro R ir sy valid
  have h : ∀ a b c : Bool,
      let A := mat3 a b c
      Valid (![0,1,0,1,2] : Fin 5 → Fin 3) A → ∃ w ∈ ([![29,5,18]] : List (Fin 3 → ℕ)), Paint (![0,1,0,1,2] : Fin 5 → Fin 3) A w := by
    decide +kernel
  have e : mat3 (R 0 1) (R 0 2) (R 1 2) = R := by
    funext i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact (ir _).symm | exact sy _ _
  have u := h (R 0 1) (R 0 2) (R 1 2)
  try dsimp only at u
  rw [e] at u
  obtain ⟨w,_,hw⟩ := u valid
  exact ⟨w,hw⟩

private def mat5 (a b c d e f g h i j : Bool) : Fin 5 → Fin 5 → Bool :=
  ![![false,a,b,c,d],![a,false,e,f,g],![b,e,false,h,i],![c,f,h,false,j],![d,g,i,j,false]]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private lemma cert1 : Solves (![0,1,0,1,2] : Fin 5 → Fin 5) := by
  intro R ir sy valid
  have h : ∀ a b c d e f g h i j : Bool,
      let A := mat5 a b c d e f g h i j
      Valid (![0,1,0,1,2] : Fin 5 → Fin 5) A → ∃ w ∈ ([] : List (Fin 5 → ℕ)), Paint (![0,1,0,1,2] : Fin 5 → Fin 5) A w := by
    decide +kernel
  have e : mat5 (R 0 1) (R 0 2) (R 0 3) (R 0 4) (R 1 2) (R 1 3) (R 1 4) (R 2 3) (R 2 4) (R 3 4) = R := by
    funext i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact (ir _).symm | exact sy _ _
  have u := h (R 0 1) (R 0 2) (R 0 3) (R 0 4) (R 1 2) (R 1 3) (R 1 4) (R 2 3) (R 2 4) (R 3 4)
  try dsimp only at u
  rw [e] at u
  obtain ⟨w,_,hw⟩ := u valid
  exact ⟨w,hw⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private lemma cert2 : Solves (![0,1,0,2,3] : Fin 5 → Fin 5) := by
  intro R ir sy valid
  have h : ∀ a b c d e f g h i j : Bool,
      let A := mat5 a b c d e f g h i j
      Valid (![0,1,0,2,3] : Fin 5 → Fin 5) A → ∃ w ∈ ([![29,5,5,24,18],![29,17,15,17,6],![30,9,6,18,9]] : List (Fin 5 → ℕ)), Paint (![0,1,0,2,3] : Fin 5 → Fin 5) A w := by
    decide +kernel
  have e : mat5 (R 0 1) (R 0 2) (R 0 3) (R 0 4) (R 1 2) (R 1 3) (R 1 4) (R 2 3) (R 2 4) (R 3 4) = R := by
    funext i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact (ir _).symm | exact sy _ _
  have u := h (R 0 1) (R 0 2) (R 0 3) (R 0 4) (R 1 2) (R 1 3) (R 1 4) (R 2 3) (R 2 4) (R 3 4)
  try dsimp only at u
  rw [e] at u
  obtain ⟨w,_,hw⟩ := u valid
  exact ⟨w,hw⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private lemma cert3 : Solves (![0,1,2,3,4] : Fin 5 → Fin 5) := by
  intro R ir sy valid
  have h : ∀ a b c d e f g h i j : Bool,
      let A := mat5 a b c d e f g h i j
      Valid (![0,1,2,3,4] : Fin 5 → Fin 5) A → ∃ w ∈ ([![29,3,20,15,0],![29,3,12,6,17],![23,17,12,6,24],![30,9,12,23,17],![27,5,20,15,18],![27,9,30,5,20],![27,5,29,6,18],![27,9,12,23,20],![29,17,12,6,18],![23,9,12,6,17],![27,9,20,5,18],![27,9,12,6,18]] : List (Fin 5 → ℕ)), Paint (![0,1,2,3,4] : Fin 5 → Fin 5) A w := by
    decide +kernel
  have e : mat5 (R 0 1) (R 0 2) (R 0 3) (R 0 4) (R 1 2) (R 1 3) (R 1 4) (R 2 3) (R 2 4) (R 3 4) = R := by
    funext i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact (ir _).symm | exact sy _ _
  have u := h (R 0 1) (R 0 2) (R 0 3) (R 0 4) (R 1 2) (R 1 3) (R 1 4) (R 2 3) (R 2 4) (R 3 4)
  try dsimp only at u
  rw [e] at u
  obtain ⟨w,_,hw⟩ := u valid
  exact ⟨w,hw⟩

private lemma around : ∀ i j : Fin 5, i = j ∨ i+1 = j ∨ j+1 = i ∨
    i+1+1 = j ∨ j+1+1 = i := by decide

private def Frame (G : SimpleGraph V) (p q : Fin 5 → V) :=
  Function.Injective p ∧ (∀ i j, p i ≠ q j) ∧ (∀ i, q i ≠ q (i+1)) ∧
    ∀ i x, G.Adj (p i) x ↔ x = p (i-1) ∨ x = p (i+1) ∨ x = q i

private lemma frame (reg : G.IsRegularOfDegree 3) (tri : G.CliqueFree 3)
    (p : Fin 5 → V) (a : ∀ i, G.Adj (p i) (p (i+1))) : ∃ q, Frame G p q := by
  have t := (tri_free_iff G).mp tri
  have d i := t _ _ _ (a i) (a (i+1))
  have ne (i) : p i ≠ p (i+1+1) := by
    intro h
    have k := d (i+1+1)
    rw [← h,show i+1+1+1+1 = i-1 from (by decide : ∀ j : Fin 5, j+1+1+1+1 = j-1) i] at k
    exact k (by simpa using (a (i-1)).symm)
  have ip : Function.Injective p := by
    intro i j e
    rcases around i j with h|h|h|h|h
    · exact h
    · subst j; exact ((a i).ne e).elim
    · subst i; exact ((a j).ne e.symm).elim
    · subst j; exact (ne i e).elim
    · subst i; exact (ne j e.symm).elim
  have get (i) : ∃ z, (∀ j, p j ≠ z) ∧
      ∀ x, G.Adj (p i) x ↔ x = p (i-1) ∨ x = p (i+1) ∨ x = z := by
    let S := G.neighborFinset (p i)
    have sub : ({p (i-1), p (i+1)} : Finset V) ⊆ S := by
      simp [S, Finset.insert_subset_iff, G.mem_neighborFinset, a i, show G.Adj (p i) (p (i-1)) by simpa using (a (i-1)).symm]
    have diff : p (i-1) ≠ p (i+1) := fun h =>
      (by decide : ∀ j : Fin 5, j-1 ≠ j+1) i (ip h)
    have size : (S \ {p (i-1),p (i+1)}).card = 1 := by
      rw [Finset.card_sdiff_of_subset sub,Finset.card_pair diff,show S.card = 3 from deg3 reg _]
    obtain ⟨z,hz⟩ := Finset.card_eq_one.mp size
    have eq := Finset.sdiff_union_of_subset sub
    rw [hz] at eq
    have inc (x) : G.Adj (p i) x ↔ x = p (i-1) ∨ x = p (i+1) ∨ x = z := by
      change G.Adj (p i) x ↔ _
      rw [← G.mem_neighborFinset]
      change x ∈ S ↔ _
      rw [← eq]
      simp [or_comm,or_left_comm,or_assoc]
    refine ⟨z,?_,inc⟩
    rintro j rfl
    have b := (inc (p j)).mpr (.inr (.inr rfl))
    have c := (Finset.mem_sdiff.mp (show p j ∈ S \ {p (i-1),p (i+1)} by simp [hz])).2
    rcases around i j with h|h|h|h|h
    · exact b.ne (congrArg p h)
    · exact c (by simp [h])
    · exact c (by rw [← h]; simp)
    · exact d i (by rw [h]; exact b)
    · exact d j (by rw [h]; exact b.symm)
  choose q dis inc using get
  refine ⟨q,ip,fun i j => dis j i,?_,inc⟩
  intro i e
  exact t _ _ _ (a i) ((inc _ _).mpr (.inr (.inr e))) ((inc _ _).mpr (.inr (.inr rfl)))

set_option maxHeartbeats 1000000 in
private lemma finish {p q : Fin 5 → V} (reg : G.IsRegularOfDegree 3)
    (tri : G.CliqueFree 3) (fr : Frame G p q) {m : ℕ} {d : Fin 5 → Fin m}
    (sol : Solves d) (u : Fin m → V) (iu : Function.Injective u)
    (dis : ∀ i j, p i ≠ u j) (eq : ∀ i, q i = u (d i))
    (size : Fintype.card V = 5 + m) : Good G := by
  classical
  obtain ⟨ip,_,_,inc⟩ := fr
  let v := Sum.elim p u
  have iv : Function.Injective v := by
    rintro (i|i) (j|j) e
    · exact congrArg Sum.inl (ip e)
    · exact (dis i j e).elim
    · exact (dis j i e.symm).elim
    · exact congrArg Sum.inr (iu e)
  let E := Equiv.ofBijective v ((Fintype.bijective_iff_injective_and_card v).mpr
    ⟨iv,by simp [size]⟩)
  have crossE i j : G.Adj (p i) (u j) ↔ d i = j := by
    rw [inc,eq]
    rw [or_iff_right (Ne.symm (dis (i-1) j)),or_iff_right (Ne.symm (dis (i+1) j)),iu.eq_iff,eq_comm]
  let R := fun i j => decide (G.Adj (u i) (u j))
  have valid : Valid d R := by
    constructor
    · intro i
      let A := Finset.univ.filter (fun j => R i j = true)
      let B := Finset.univ.filter (fun j => d j = i)
      have dj : Disjoint (A.image u) (B.image p) := by
        rw [Finset.disjoint_left]
        intro x a b
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp a
        obtain ⟨l,_,h⟩ := Finset.mem_image.mp b
        exact dis l j h
      have e : G.neighborFinset (u i) = A.image u ∪ B.image p := by
        ext x
        obtain ⟨j,rfl⟩ := E.surjective x
        cases j with
        | inl j =>
          change p j ∈ G.neighborFinset (u i) ↔ p j ∈ A.image u ∪ B.image p
          rw [G.mem_neighborFinset,adj_comm,crossE]
          simp [A,B,ip.eq_iff,fun k => Ne.symm (dis j k)]
        | inr j =>
          change u j ∈ G.neighborFinset (u i) ↔ u j ∈ A.image u ∪ B.image p
          simp [A,B,R,iu.eq_iff,dis]
      have h := deg3 reg (u i)
      rwa [e,Finset.card_union_of_disjoint dj,Finset.card_image_of_injective _ iu,
        Finset.card_image_of_injective _ ip] at h
    · simp only [R,decide_eq_true_eq,ne_eq]
      exact fun i j k => (tri_free_iff G).mp tri (u i) (u j) (u k)
  obtain ⟨w,a,b⟩ := sol R (by intro i; simp [R]) (by intro i j; simp [R,adj_comm]) valid
  let f := Sum.elim pent (bits ∘ w)
  refine ⟨f ∘ E.symm,?_⟩
  intro x y
  obtain ⟨i,rfl⟩ := E.surjective x
  obtain ⟨j,rfl⟩ := E.surjective y
  simp only [Function.comp_apply,Equiv.symm_apply_apply]
  intro h
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      rcases (inc i (p j)).mp h with e|e|e
      · rw [ip e]; change Link (pent i) (pent (i-1))
        exact rev (by simpa using pentOK (i-1))
      · rw [ip e]; exact pentOK i
      · exact (dis j (d i) (e.trans (eq i))).elim
    | inr j => rw [← (crossE i j).mp h]; exact a i
  | inr i =>
    cases j with
    | inl j => rw [← (crossE j i).mp h.symm]; exact rev (a j)
    | inr j => exact b i j (decide_eq_true h)

private lemma rotate {p q : Fin 5 → V} (h : Frame G p q) (k : Fin 5) :
    Frame G (fun i => p (k+i)) (fun i => q (k+i)) := by
  obtain ⟨a,b,c,d⟩ := h
  refine ⟨fun _ _ e => add_left_cancel (a e),fun i j => b _ _,?_,?_⟩
  · intro i; simpa [add_assoc] using c (k+i)
  · intro i x; simpa [add_assoc,sub_eq_add_neg] using d (k+i) x

set_option maxHeartbeats 1000000 in
private lemma smallGraph [Nonempty V] (reg : G.IsRegularOfDegree 3) (tri : G.CliqueFree 3)
    (size : Fintype.card V < 12)
    (non : ¬ ∃ b : V → Bool, ∀ x y, G.Adj x y → b x ≠ b y) : Good G := by
  classical
  obtain ⟨m,even⟩ := parity reg Finset.univ
  rw [Finset.card_univ,show bd G Finset.univ = ∅ by ext; simp [bd],Finset.card_empty] at even
  have pool {p q : Fin 5 → V} (h : Frame G p q) :
      ∃ S : Finset V, S.card + 5 = Fintype.card V ∧ (∀ i, q i ∈ S) ∧
        ∀ x ∈ S, ∀ i, p i ≠ x := by
    let A := Finset.univ.image p
    have a : A.card = 5 := by simp [A,Finset.card_image_of_injective _ h.1]
    refine ⟨Aᶜ,?_,?_,?_⟩
    · have e := Finset.card_add_card_compl A; omega
    · intro i; simp [A,h.2.1]
    · intro x hx i e
      exact Finset.mem_compl.mp hx (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,e⟩)
  have twice {p q : Fin 5 → V} (h : Frame G p q)
      (a : q 0 = q 2) (b : q 1 = q 3) : Good G := by
    obtain ⟨S,c,u,d⟩ := pool h
    have x : q 0 ≠ q 1 := h.2.2.1 0
    have y : q 4 ≠ q 0 := h.2.2.1 4
    have z : q 1 ≠ q 4 := b.symm ▸ (show q 3 ≠ q 4 from h.2.2.1 3)
    let T : Finset V := {q 0,q 1,q 4}
    have st : T ⊆ S := by simp [T, Finset.insert_subset_iff, u]
    have ct : T.card = 3 := Finset.card_eq_three.mpr ⟨_,_,_,x,Ne.symm y,z,rfl⟩
    have l := Finset.card_le_card st
    by_cases e : S.card = 3
    · refine finish reg tri h cert0 ![q 0,q 1,q 4] ?_ ?_ ?_ (by omega)
      · intro i j; fin_cases i <;> fin_cases j <;> simp [x,y,z,Ne.symm x,Ne.symm y,Ne.symm z]
      · intro i j; fin_cases j <;> exact h.2.1 i _
      · intro i; fin_cases i <;> first | rfl | exact a.symm | exact b.symm
    have diff : (S \ T).card = 2 := by rw [Finset.card_sdiff_of_subset st]; omega
    obtain ⟨v,w,vw,r⟩ := Finset.card_eq_two.mp diff
    have vs := Finset.mem_sdiff.mp (show v ∈ S \ T by simp [r])
    have ws := Finset.mem_sdiff.mp (show w ∈ S \ T by simp [r])
    have vn := vs.2
    have wn := ws.2
    simp [T] at vn wn
    refine finish reg tri h cert1 ![q 0,q 1,q 4,v,w] ?_ ?_ ?_ (by omega)
    · intro i j; fin_cases i <;> fin_cases j <;> simp <;> grind
    · intro i j; apply d
      fin_cases j <;> first | exact u _ | exact vs.1 | exact ws.1
    · intro i; fin_cases i <;> first | rfl | exact a.symm | exact b.symm
  obtain ⟨p,ep⟩ := findFive reg tri size non
  obtain ⟨q,h⟩ := frame reg tri p ep
  by_cases rep : ∃ i, q i = q (i+1+1)
  · obtain ⟨k,e⟩ := rep
    let P := fun i => p (k+i)
    let Q := fun i => q (k+i)
    have f : Frame G P Q := rotate h k
    have a : Q 0 = Q 2 := by simpa [Q,add_assoc] using e
    by_cases b : Q 1 = Q 3
    · exact twice f a b
    by_cases c : Q 1 = Q 4
    · exact twice (rotate f 4) c.symm a
    obtain ⟨S,r,u,d⟩ := pool f
    have x : Q 0 ≠ Q 1 := f.2.2.1 0
    have y : Q 4 ≠ Q 0 := f.2.2.1 4
    have z : Q 3 ≠ Q 4 := f.2.2.1 3
    have t : Q 0 ≠ Q 3 := a.symm ▸ (show Q 2 ≠ Q 3 from f.2.2.1 2)
    let T : Finset V := {Q 0,Q 1,Q 3,Q 4}
    have st : T ⊆ S := by simp [T, Finset.insert_subset_iff, u]
    have ct : T.card = 4 := by simp [T,x,t,Ne.symm y,b,c,z]
    have l := Finset.card_le_card st
    have diff : (S \ T).card = 1 := by rw [Finset.card_sdiff_of_subset st]; omega
    obtain ⟨v,hv⟩ := Finset.card_eq_one.mp diff
    have vs := Finset.mem_sdiff.mp (show v ∈ S \ T by simp [hv])
    have vn := vs.2
    simp [T] at vn
    refine finish reg tri f cert2 ![Q 0,Q 1,Q 3,Q 4,v] ?_ ?_ ?_ (by omega)
    · intro i j; fin_cases i <;> fin_cases j <;> simp <;> grind
    · intro i j; apply d
      fin_cases j <;> first | exact u _ | exact vs.1
    · intro i; fin_cases i <;> first | rfl | exact a.symm
  push Not at rep
  have iq : Function.Injective q := by
    intro i j e
    rcases around i j with v|v|v|v|v
    · exact v
    · subst j; exact (h.2.2.1 i e).elim
    · subst i; exact (h.2.2.1 j e.symm).elim
    · subst j; exact (rep i e).elim
    · subst i; exact (rep j e.symm).elim
  obtain ⟨S,c,u,_⟩ := pool h
  have l := Finset.card_le_card (show Finset.univ.image q ⊆ S by simpa [Finset.image_subset_iff] using u)
  rw [Finset.card_image_of_injective _ iq,Finset.card_univ,Fintype.card_fin] at l
  exact finish reg tri h cert3 q iq h.2.1 (by intro i; fin_cases i <;> rfl) (by omega)

set_option maxHeartbeats 1000000 in
private theorem labelAll (h1 : H1) (h2 : H2) (h3 : H3) (n : ℕ) :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → G.IsRegularOfDegree 3 → G.CliqueFree 3 →
      ∃ h : V → Fin 5 → Bool, ∀ x y, G.Adj x y → ∃ k, ∀ j, h x j = h y j ↔ j = k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    classical
    intro V _ G _ size reg tri
    by_cases split : ∃ (S : Set V) (p q : Fin 3 → V),
      Function.Injective p ∧ Function.Injective q ∧
      (∀ i, p i ∈ S) ∧ (∀ i, q i ∉ S) ∧
      (∀ i j, ¬ G.Adj (p i) (p j)) ∧ (∀ i j, ¬ G.Adj (q i) (q j)) ∧
      (∀ x ∈ S, ∀ y ∉ S, G.Adj x y ↔ ∃ i, x = p i ∧ y = q i)
    · obtain ⟨S,p,q,ip,iq,hp,hq,ap,aq,cut⟩ := split
      obtain ⟨W,fw,J,dj,sw,rj,tj,f,z,inside,left⟩ :=
        cap V G reg tri S p q ip iq hp hq ap cut
      obtain ⟨U,fu,K,dk,su,rk,tk,g,w,outside,right⟩ :=
        cap V G reg tri Sᶜ q p iq ip hq (fun i h => h (hp i)) aq (by
          intro y hy x hx
          have hx' : x ∈ S := by simpa using hx
          rw [adj_comm,cut _ hx' _ hy]
          simp only [and_comm])
      obtain ⟨a,ha⟩ := ih _ (sw.trans_eq size) W J rfl rj tj
      obtain ⟨b,hb⟩ := ih _ (su.trans_eq size) U K rfl rk tk
      exact glue G S p q hp hq cut (a ∘ f) (b ∘ g) (a z) (b w)
        (fun x hx y hy e => ha _ _ (inside _ hx _ hy e))
        (fun x hx y hy e => hb _ _ (outside _ hx _ hy e))
        (fun i => ha _ _ (left i)) (fun i => hb _ _ (right i))
    · have sub : Smaller (Fintype.card V) := by
        intro U _ J _ lt
        exact ih _ (lt.trans_eq size) U J rfl
      cases isEmpty_or_nonempty V with
      | inl emp => exact ⟨fun v => isEmptyElim v,fun x => isEmptyElim x⟩
      | inr ne =>
        by_cases bip : ∃ b : V → Bool, ∀ x y, G.Adj x y → b x ≠ b y
        · obtain ⟨b,hb⟩ := bip
          refine ⟨fun x j => if j = 0 then false else b x,fun x y e => ⟨0,?_⟩⟩
          intro j; by_cases a : j = 0 <;> simp [a,hb x y e]
        by_cases cyc : ∃ c : V → Fin 5, ∀ x y, G.Adj x y →
            c x + 1 = c y ∨ c y + 1 = c x
        · obtain ⟨c,hc⟩ := cyc
          refine ⟨pent ∘ c,fun x y e => ?_⟩
          change Link (pent (c x)) (pent (c y))
          rcases hc x y e with a|a
          · rw [← a]; exact pentOK _
          · rw [← a]; exact rev (pentOK _)
        by_cases zero : ∃ s : Finset V, 0 < s.card ∧ s.card < Fintype.card V ∧ bd G s = ∅
        · obtain ⟨s,a,b,c⟩ := zero
          obtain ⟨f,hf⟩ := closedSide reg tri sub s b c
          have sum := Finset.card_add_card_compl s
          obtain ⟨g,hg⟩ := closedSide reg tri sub sᶜ (by omega) (by simp [flipBd,c])
          exact join hf hg (by simp [c])
        have con : G.Connected := by
          have : Nonempty V := ne
          refine SimpleGraph.Connected.mk (fun x y => ?_)
          by_contra h
          let S := Finset.univ.filter (G.Reachable x)
          have a : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,.refl _⟩
          have b : y ∉ S := fun t => h (Finset.mem_filter.mp t).2
          apply zero
          refine ⟨S,Finset.card_pos.mpr ⟨x,a⟩,?_,?_⟩
          · exact Finset.card_lt_univ_of_notMem b
          · apply Finset.eq_empty_iff_forall_notMem.mpr
            rintro ⟨v,w⟩ e
            obtain ⟨u,t,d⟩ := cross.mp e
            exact t (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp u).2.trans d.reachable⟩)
        by_cases big : 12 ≤ Fintype.card V
        · by_cases high : ∀ s : Finset V, 0 < s.card → s.card < Fintype.card V →
              3 ≤ (bd G s).card
          · by_cases sq : ∃ a b c d : V, a ≠ c ∧ b ≠ d ∧
                G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
            · exact h2 V G reg tri con big bip cyc split high sq
            · exact h3 V G reg tri con big bip cyc split high sq
          push Not at high
          obtain ⟨s,a,b,c⟩ := high
          exact cuts reg tri sub (fun u h => h1 V G reg tri con big bip cyc split ⟨u,h⟩)
            s (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr
              (fun d => zero ⟨s,a,b,d⟩))) c
        exact smallGraph reg tri (by omega) bip

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_opg_weak_pentagon_problem_R2.H2 := by
  intro h1 h2 h3 V _ G _ reg tri _
  exact labelAll h1 h2 h3 _ V G rfl reg tri

end OMA.R_opg_weak_pentagon_problem_R2_H2_R1
