import OMAStatements.S_erasure_minimal_synchronizing_dfa_alphabet_size

/-!
# Size of an erasure-minimal synchronizing alphabet

The lower bound uses Weiss's star. For the upper bound we pass to the
strongly connected case, choose independent faces of a stationary-rate
cone, and count the dimensions used by local restrictions of invariant
spaces of columns. A deletion argument on tuples handles axes of arbitrary
multiplicity. Omitting a single axis treats a vector fixed by the trivial
letters. Otherwise we localize a minimal invariant subspace and reserve
a spanning family of linear maps on it.

Mathematical sources on the Left to Solve desk for this problem include
the stationary-rate argument of vavo (3126393), the star construction and
sink reduction discussed by micmor624 (3198814), the independent faces,
nested blocks and sparse axes of JasonZhu314 (3221463, 3221492, 3222442,
3222593), and the localization arguments of IvanTrendafilov (3223227,
3223635, 3223874). We give our own Lean proofs, including a different
counting argument using increments in the number of realized tuples.
-/
-- uses note #3198814
-- uses note #3221463
-- uses note #3221492
-- uses note #3222442
-- uses note #3222593
-- uses note #3223874

section
namespace DFA
open Finset Module
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]

def Syn (F : Finset (α → α)) : Prop :=
  ∃ w : List (α → α), (∀ f ∈ w, f ∈ F) ∧ ∃ c : α, ∀ q : α, w.foldl (fun s f => f s) q = c

def Minimal (F : Finset (α → α)) : Prop :=
  Syn F ∧ ∀ g ∈ F, ¬ Syn (F.erase g)

def Strong (G : Finset (α → α)) (X : Finset α) : Prop :=
  ∀ P : α → Prop, (∃ x ∈ X, P x) → (∀ f ∈ G, ∀ x ∈ X, P x → P (f x)) → ∀ x ∈ X, P x

def block (c : α → α) (x : α) : Finset α := univ.filter (fun y => c x = c y)

def mass (p : α → ℝ) (X : Finset α) : ℝ := ∑ x ∈ X, p x

def clip (X : Finset α) : Module.End ℝ (α → ℝ) where
  toFun p x := if x ∈ X then p x else 0
  map_add' p q := by ext x; by_cases h : x ∈ X <;> simp [h]
  map_smul' a p := by ext x; by_cases h : x ∈ X <;> simp [h]

def pull (f : α → α) : Module.End ℝ (α → ℝ) where
  toFun p x := p (f x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def push (f : α → α) : Module.End ℝ (α → ℝ) where
  toFun p j := ∑ i, if f i = j then p i else 0
  map_add' p q := by
    ext j
    simp only [Pi.add_apply, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    split <;> simp
  map_smul' a p := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    apply sum_congr rfl
    intro i _
    split <;> simp

def D (p : α → ℝ) (f : α → α) : α → ℝ := push f p - p

def drank (p : α → ℝ) (B : Finset (α → α)) : ℕ :=
  finrank ℝ (Submodule.span ℝ (D p '' (B : Set (α → α))))

def gen (G : Finset (α → α)) (w : (α → α) → ℝ) : Module.End ℝ (α → ℝ) :=
  ∑ f ∈ G, w f • (push f - LinearMap.id)

def HasRates (G : Finset (α → α)) (p : α → ℝ) : Prop :=
  ∃ w : (α → α) → ℝ, (∀ f ∈ G, 0 < w f) ∧ gen G w p = 0

@[simp] lemma clip_apply (X : Finset α) (p : α → ℝ) (x : α) :
    clip X p x = if x ∈ X then p x else 0 := rfl

@[simp] lemma pull_apply (f : α → α) (p : α → ℝ) (x : α) :
    pull f p x = p (f x) := rfl

lemma push_apply (f : α → α) (p : α → ℝ) (x : α) :
    push f p x = ∑ i, if f i = x then p i else 0 := rfl

@[simp] lemma mem_block {c : α → α} {x y : α} : y ∈ block c x ↔ c x = c y := by
  simp [block]
end
end DFA
end

section
namespace DFA
open Finset
noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α]
  {F G : Finset (α → α)} {X Y : Finset α}

def sinkRun (w : List (α → α)) (x : α) : α := w.foldl (fun s f => f s) x

def sinkOver (F : Finset (α → α)) (w : List (α → α)) : Prop :=
  ∀ f ∈ w, f ∈ F

lemma sinkRun_append (v w : List (α → α)) (x : α) :
    sinkRun (v ++ w) x = sinkRun w (sinkRun v x) := by
  simp [sinkRun]

lemma sinkOver_append {v w : List (α → α)} (hv : sinkOver F v) (hw : sinkOver F w) :
    sinkOver F (v ++ w) := by
  intro f hf
  exact (List.mem_append.mp hf).elim (hv f) (hw f)

lemma sinkRun_closed {w : List (α → α)} (hw : sinkOver F w)
    (hc : ∀ f ∈ F, ∀ x ∈ X, f x ∈ X) {x : α} (hx : x ∈ X) :
    sinkRun w x ∈ X := by
  induction w generalizing x with
  | nil => exact hx
  | cons f w ih =>
    exact ih (fun g hg => hw g (List.mem_cons_of_mem _ hg))
      (hc f (hw f (by simp)) x hx)

lemma sink_cross (h : Syn F) (hne : X.Nonempty)
    (hc : ∀ f ∈ F, ∀ x ∈ X, f x ∈ X)
    (hs : X ⊆ Y) (hy : Y ≠ univ) :
    ∃ x ∉ Y, ∃ f ∈ F, f x ∈ Y := by
  obtain ⟨w, hw, a, ha⟩ := h
  obtain ⟨s, hsx⟩ := hne
  have hax : a ∈ X := by
    rw [← ha s]
    exact sinkRun_closed hw hc hsx
  by_contra! hbad
  have hall : ∀ b : α, b ∈ Y := by
    intro b
    by_contra hb
    have hkeep : ∀ f ∈ F, ∀ x ∈ univ \ Y, f x ∈ univ \ Y := by
      intro f hf x hx
      exact mem_sdiff.mpr ⟨mem_univ _, hbad x (mem_sdiff.mp hx).2 f hf⟩
    have he := sinkRun_closed hw hkeep (mem_sdiff.mpr ⟨mem_univ b, hb⟩)
    have hres := (mem_sdiff.mp he).2
    have haa : sinkRun w b = a := ha b
    exact hres (haa.symm ▸ hs hax)
  exact hy (Subset.antisymm (subset_univ _) (fun b _ => hall b))

lemma sink_reach_all (h : Syn F) (hne : X.Nonempty)
    (hc : ∀ f ∈ F, ∀ x ∈ X, f x ∈ X) :
    ∃ G ⊆ F, G.card + X.card ≤ Fintype.card α ∧
      ∀ x : α, ∃ w, sinkOver G w ∧ sinkRun w x ∈ X := by
  classical
  let P (Y : Finset α) := X ⊆ Y ∧ ∃ G ⊆ F, G.card + X.card ≤ Y.card ∧
    ∀ x ∈ Y, ∃ w, sinkOver G w ∧ sinkRun w x ∈ X
  let S := univ.filter P
  have hs : S.Nonempty := by
    refine ⟨X, mem_filter.mpr ⟨mem_univ _, Subset.rfl, ∅, empty_subset _, by simp, ?_⟩⟩
    intro x hx
    exact ⟨[], by simp [sinkOver], hx⟩
  obtain ⟨Y, hy, hmax⟩ := exists_max_image S card hs
  obtain ⟨hxy, G, hgf, hg, hw⟩ := (mem_filter.mp hy).2
  by_cases hu : Y = univ
  · subst Y
    rw [card_univ] at hg
    exact ⟨G, hgf, hg, fun x => hw x (mem_univ x)⟩
  obtain ⟨x, hx, f, hf, hfx⟩ := sink_cross h hne hc hxy hu
  have hbig : insert x Y ∈ S := by
    refine mem_filter.mpr ⟨mem_univ _, hxy.trans (subset_insert _ _), insert f G,
      insert_subset hf hgf, ?_, ?_⟩
    · have hle := card_insert_le f G
      rw [card_insert_of_notMem hx]
      omega
    intro y hy'
    rcases mem_insert.mp hy' with heq | hy'
    · subst y
      obtain ⟨w, hw', hmem⟩ := hw (f x) hfx
      refine ⟨f :: w, ?_, hmem⟩
      intro g hgw
      rcases List.mem_cons.mp hgw with rfl | he
      · exact mem_insert_self _ _
      exact mem_insert_of_mem (hw' g he)
    · obtain ⟨w, hw', hmem⟩ := hw y hy'
      exact ⟨w, fun g hg => mem_insert_of_mem (hw' g hg), hmem⟩
  have hb := hmax _ hbig
  rw [card_insert_of_notMem hx] at hb
  omega

lemma sink_drive_all (h : Syn F) (hne : X.Nonempty)
    (hc : ∀ f ∈ F, ∀ x ∈ X, f x ∈ X) :
    ∃ G ⊆ F, G.card + X.card ≤ Fintype.card α ∧
      ∃ w, sinkOver G w ∧ ∀ x : α, sinkRun w x ∈ X := by
  obtain ⟨G, hgf, hg, hw⟩ := sink_reach_all h hne hc
  have hsub : ∀ f ∈ G, ∀ x ∈ X, f x ∈ X := fun f hf => hc f (hgf hf)
  suffices hh : ∀ Y : Finset α, ∃ w, sinkOver G w ∧ ∀ x ∈ Y, sinkRun w x ∈ X by
    obtain ⟨w, wo, wall⟩ := hh univ
    exact ⟨G, hgf, hg, w, wo, fun x => wall x (mem_univ x)⟩
  intro Y
  induction Y using Finset.induction_on with
  | empty => exact ⟨[], by simp [sinkOver], by simp⟩
  | @insert a Y ha ih =>
    obtain ⟨w, wo, wall⟩ := ih
    obtain ⟨v, vo, hv⟩ := hw (sinkRun w a)
    refine ⟨w ++ v, sinkOver_append wo vo, ?_⟩
    intro x hx
    rw [sinkRun_append]
    rcases mem_insert.mp hx with rfl | hxy
    · exact hv
    · exact sinkRun_closed vo hsub (wall x hxy)

def sinkRestrict (hc : ∀ f ∈ F, ∀ x ∈ X, f x ∈ X)
    (f : α → α) (x : X) : X :=
  if hf : f ∈ F then ⟨f x, hc f hf x x.property⟩ else x

lemma sink_run_map (hc : ∀ f ∈ F, ∀ x ∈ X, f x ∈ X)
    {w : List (α → α)} (hw : sinkOver F w) (x : X) :
    (sinkRun (w.map (sinkRestrict hc)) x).val = sinkRun w x.val := by
  induction w generalizing x with
  | nil => rfl
  | cons f w ih =>
    have hf := hw f (by simp)
    have hv : (sinkRestrict hc f x).val = f x := by simp [sinkRestrict, hf]
    rw [List.map_cons]
    change (sinkRun (w.map (sinkRestrict hc)) (sinkRestrict hc f x)).val =
      sinkRun w (f x.val)
    rw [ih (fun g hg => hw g (List.mem_cons_of_mem _ hg)), hv]

lemma sink_syn_restrict (h : Syn F) (hne : X.Nonempty)
    (hc : ∀ f ∈ F, ∀ x ∈ X, f x ∈ X) :
    Syn (F.image (sinkRestrict hc)) := by
  obtain ⟨w, hw, a, ha⟩ := h
  obtain ⟨s, hs⟩ := hne
  have hax : a ∈ X := (ha s) ▸ sinkRun_closed hw hc hs
  refine ⟨w.map (sinkRestrict hc), ?_, ⟨a, hax⟩, ?_⟩
  · intro g hg
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
    exact mem_image.mpr ⟨f, hw f hf, rfl⟩
  intro q
  apply Subtype.ext
  exact (sink_run_map hc hw q).trans (ha q)

lemma sink_exists_minimal (h : Syn F) :
    ∃ G ⊆ F, DFA.Minimal G := by
  classical
  let S := F.powerset.filter Syn
  have he : S.Nonempty :=
    ⟨F, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, h⟩⟩
  obtain ⟨G, hg, hmin⟩ := exists_min_image S card he
  obtain ⟨hsub, hsyn⟩ := mem_filter.mp hg
  have hg' := mem_powerset.mp hsub
  refine ⟨G, hg', hsyn, ?_⟩
  intro g hgf hdel
  have hm := hmin (G.erase g) (mem_filter.mpr
    ⟨mem_powerset.mpr ((erase_subset _ _).trans hg'), hdel⟩)
  exact (not_lt_of_ge hm) (card_erase_lt_of_mem hgf)

lemma sink_minimal_card (h : DFA.Minimal F)
    (hsub : G ⊆ F) (hs : Syn G) : F.card ≤ G.card := by
  apply card_le_card
  intro f hf
  by_contra hn
  obtain ⟨w, hw, hw'⟩ := hs
  refine h.2 f hf ⟨w, ?_, hw'⟩
  intro g hg
  have he : g ≠ f := by rintro rfl; exact hn (hw g hg)
  exact mem_erase.mpr ⟨he, hsub (hw g hg)⟩

lemma sink_syn_lift (hc : ∀ f ∈ F, ∀ x ∈ X, f x ∈ X)
    {L : Finset (X → X)} (hL : L ⊆ F.image (sinkRestrict hc)) (hs : Syn L) :
    ∃ K ⊆ F, K.card ≤ L.card ∧
      ∃ w, sinkOver K w ∧ ∃ c : α, ∀ x ∈ X, sinkRun w x = c := by
  classical
  have hr : ∀ g : X → X, ∃ f : α → α, g ∈ L → f ∈ F ∧ sinkRestrict hc f = g := by
    intro g
    by_cases hg : g ∈ L
    · obtain ⟨f, hf, he⟩ := mem_image.mp (hL hg)
      exact ⟨f, fun _ => ⟨hf, he⟩⟩
    · exact ⟨id, fun h => (hg h).elim⟩
  choose φ hφ using hr
  obtain ⟨v, hv, a, ha⟩ := hs
  have hmap : (v.map φ).map (sinkRestrict hc) = v := by
    rw [List.map_map]
    exact List.map_congr_left (fun g hg => (hφ g (hv g hg)).2) |>.trans (List.map_id v)
  have hsub : L.image φ ⊆ F := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := mem_image.mp hf
    exact (hφ g hg).1
  have hvol : sinkOver (L.image φ) (v.map φ) := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    exact mem_image.mpr ⟨g, hv g hg, rfl⟩
  refine ⟨L.image φ, hsub, card_image_le, v.map φ, hvol, a.val, ?_⟩
  intro x hx
  have hh : sinkOver F (v.map φ) := fun f hf => hsub (hvol f hf)
  have he := sink_run_map hc hh ⟨x, hx⟩
  rw [hmap] at he
  exact he.symm.trans (congrArg Subtype.val (ha ⟨x, hx⟩))

lemma sink_lift_bound (h : DFA.Minimal F) (hne : X.Nonempty)
    (hc : ∀ f ∈ F, ∀ x ∈ X, f x ∈ X)
    (ih : ∀ G : Finset (X → X), DFA.Minimal G → G.card ≤ X.card) :
    F.card ≤ Fintype.card α := by
  obtain ⟨G, hgf, hg, w, wo, wall⟩ := sink_drive_all h.1 hne hc
  obtain ⟨L, hl, hmin⟩ := sink_exists_minimal (sink_syn_restrict h.1 hne hc)
  obtain ⟨K, hkf, hk, v, vo, a, hall⟩ := sink_syn_lift hc hl hmin.1
  have hsyn : Syn (G ∪ K) := by
    refine ⟨w ++ v, ?_, a, ?_⟩
    · intro f hf
      rcases List.mem_append.mp hf with hw | hv
      · exact mem_union.mpr (Or.inl (wo f hw))
      · exact mem_union.mpr (Or.inr (vo f hv))
    intro x
    exact (sinkRun_append w v x).trans (hall _ (wall x))
  have hu := sink_minimal_card h (union_subset hgf hkf) hsyn
  have hs := card_union_le G K
  have hlb := ih L hmin
  omega

lemma bound_of_strong
    (H : ∀ (γ : Type) [Fintype γ] [DecidableEq γ] [Nonempty γ]
      (A : Finset (γ → γ)), DFA.Minimal A → Strong A univ → A.card ≤ Fintype.card γ)
    [Nonempty α] (F : Finset (α → α)) (h : DFA.Minimal F) :
    F.card ≤ Fintype.card α := by
  classical
  suffices hh : ∀ n : ℕ, ∀ (γ : Type) [Fintype γ] [DecidableEq γ] [Nonempty γ],
      Fintype.card γ = n → ∀ A : Finset (γ → γ), DFA.Minimal A → A.card ≤ n by
    exact hh _ α rfl F h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro γ _ _ _ hcard A ha
    rw [← hcard]
    by_cases hstrong : Strong A univ
    · exact H γ A ha hstrong
    unfold Strong at hstrong
    push Not at hstrong
    obtain ⟨P, ⟨x, _, hx⟩, hclosed, y, _, hy⟩ := hstrong
    let Z := univ.filter P
    have hne : Z.Nonempty := ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
    have hcl : ∀ f ∈ A, ∀ q ∈ Z, f q ∈ Z := by
      intro f hf q hq
      exact mem_filter.mpr ⟨mem_univ _, hclosed f hf q (mem_univ _) (mem_filter.mp hq).2⟩
    have hlt : Z.card < n := by
      have hss : Z ⊂ (univ : Finset γ) :=
        ⟨subset_univ _, fun he => hy (mem_filter.mp (he (mem_univ y))).2⟩
      rw [← hcard, ← card_univ]
      exact card_lt_card hss
    letI : Nonempty Z := ⟨⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩⟩
    exact sink_lift_bound ha hne hcl (ih Z.card hlt Z (Fintype.card_coe Z))

end
end DFA
end

section
namespace DFA
open Finset
noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α]

def starLetter (a b i : α) : α → α :=
  if i = a then fun x => if x = b then a else x else Equiv.swap a i

def starAlphabet (a b : α) : Finset (α → α) := univ.image (starLetter a b)

lemma starLetter_move (a b i : α) : starLetter a b i a = i := by
  by_cases h : i = a
  · subst i
    simp [starLetter]
  · simp [starLetter, h]

lemma starAlphabet_card (a b : α) :
    (starAlphabet a b).card = Fintype.card α := by
  have hi : Function.Injective (starLetter a b) := by
    intro i j he
    simpa [starLetter_move] using congrFun he a
  rw [starAlphabet, card_image_of_injective _ hi, card_univ]

lemma starLetter_mem (a b i : α) : starLetter a b i ∈ starAlphabet a b :=
  mem_image.mpr ⟨i, mem_univ _, rfl⟩

lemma star_pair_word {a b : α} (hab : a ≠ b) (x : α) :
    ∃ w, sinkOver (starAlphabet a b) w ∧ sinkRun w a = a ∧ sinkRun w x = a := by
  by_cases he : x = a
  · exact ⟨[], by simp [sinkOver], rfl, he⟩
  by_cases hxb : x = b
  · subst x
    refine ⟨[starLetter a b a], ?_, ?_, ?_⟩
    · simp [sinkOver, starLetter_mem]
    · simp [sinkRun, starLetter]
    · simp [sinkRun, starLetter]
  refine ⟨[starLetter a b x, starLetter a b b, starLetter a b x, starLetter a b a], ?_, ?_, ?_⟩
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> exact starLetter_mem _ _ _
  · simp [sinkRun, starLetter, he, hab.symm, Equiv.swap_apply_of_ne_of_ne he hxb]
  · simp [sinkRun, starLetter, he, hab.symm, Equiv.swap_apply_of_ne_of_ne hab.symm (Ne.symm hxb)]

lemma star_syn {a b : α} (hab : a ≠ b) : Syn (starAlphabet a b) := by
  suffices hh : ∀ X : Finset α, ∃ w, sinkOver (starAlphabet a b) w ∧
      ∀ x ∈ X, sinkRun w x = a by
    obtain ⟨w, hw, hreset⟩ := hh univ
    exact ⟨w, hw, a, fun x => hreset x (mem_univ x)⟩
  intro X
  induction X using Finset.induction_on with
  | empty => exact ⟨[], by simp [sinkOver], by simp⟩
  | @insert x X _ ih =>
    obtain ⟨w, hw, hreset⟩ := ih
    obtain ⟨v, hv, hfix, hxa⟩ := star_pair_word hab (sinkRun w x)
    refine ⟨w ++ v, sinkOver_append hw hv, ?_⟩
    intro y hy
    rw [sinkRun_append]
    rcases mem_insert.mp hy with rfl | hy'
    · exact hxa
    · rw [hreset y hy', hfix]

lemma pair_obstruction {G : Finset (α → α)} (P : α → α → Prop)
    (x y : α) (hxy : P x y) (hne : ∀ a b, P a b → a ≠ b)
    (hf : ∀ f ∈ G, ∀ a b, P a b → P (f a) (f b)) : ¬ Syn G := by
  have hw : ∀ w, sinkOver G w → ∀ a b, P a b → P (sinkRun w a) (sinkRun w b) := by
    intro w
    induction w with
    | nil => exact fun _ _ _ h => h
    | cons f w ih =>
      intro hw a b hab
      exact ih (fun g hg => hw g (List.mem_cons_of_mem _ hg)) (f a) (f b)
        (hf f (hw f (by simp)) a b hab)
  rintro ⟨w, ho, c, hr⟩
  exact hne _ _ (hw w ho x y hxy) ((hr x).trans (hr y).symm)

lemma star_erase {a b d : α} (hab : a ≠ b) (had : a ≠ d) (hdb : d ≠ b)
    (i : α) : ¬ Syn ((starAlphabet a b).erase (starLetter a b i)) := by
  have hh : ∀ f ∈ (starAlphabet a b).erase (starLetter a b i),
      ∃ j, j ≠ i ∧ f = starLetter a b j := by
    intro f hf
    obtain ⟨hne, ha⟩ := mem_erase.mp hf
    obtain ⟨j, _, rfl⟩ := mem_image.mp ha
    exact ⟨j, fun he => hne (congrArg (starLetter a b) he), rfl⟩
  by_cases hia : i = a
  · subst i
    refine pair_obstruction (fun x y => x ≠ y) a b hab (fun _ _ h => h) ?_
    intro f hf x y hxy
    obtain ⟨j, hj, rfl⟩ := hh f hf
    rw [starLetter, if_neg hj]
    exact (Equiv.swap a j).injective.ne hxy
  by_cases hib : i = b
  · subst i
    refine pair_obstruction (fun x y => x ≠ b ∧ y ≠ b ∧ x ≠ y)
      a d ⟨hab, hdb, had⟩ (fun _ _ h => h.2.2) ?_
    intro f hf x y hxy
    obtain ⟨hx, hy, hne⟩ := hxy
    obtain ⟨j, hj, rfl⟩ := hh f hf
    by_cases hja : j = a
    · simpa only [starLetter, if_pos hja, if_neg hx, if_neg hy] using And.intro hx (And.intro hy hne)
    have hb : Equiv.swap a j b = b := Equiv.swap_apply_of_ne_of_ne hab.symm hj.symm
    rw [starLetter, if_neg hja]
    exact ⟨fun h => hx ((Equiv.swap a j).injective (h.trans hb.symm)),
      fun h => hy ((Equiv.swap a j).injective (h.trans hb.symm)),
      (Equiv.swap a j).injective.ne hne⟩
  refine pair_obstruction (fun x y => x = i ∧ y ≠ i) i a ⟨rfl, Ne.symm hia⟩
    (fun _ _ h he => h.2 (he.symm.trans h.1)) ?_
  intro f hf x y hxy
  obtain ⟨heq, hy⟩ := hxy
  subst x
  obtain ⟨j, hj, rfl⟩ := hh f hf
  by_cases hja : j = a
  · simp only [starLetter, if_pos hja, if_neg hib]
    split
    · exact ⟨True.intro, Ne.symm hia⟩
    · exact ⟨True.intro, hy⟩
  have hx : Equiv.swap a j i = i := Equiv.swap_apply_of_ne_of_ne hia hj.symm
  rw [starLetter, if_neg hja]
  exact ⟨hx, fun h => hy ((Equiv.swap a j).injective (h.trans hx.symm))⟩

lemma lower_bound (n : ℕ) (hn : 3 ≤ n) :
    ∃ F : Finset (Fin n → Fin n), DFA.Minimal F ∧ F.card = n := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let d : Fin n := ⟨2, by omega⟩
  have hab : a ≠ b := by simp [a, b]
  have had : a ≠ d := by simp [a, d]
  have hdb : d ≠ b := by simp [d, b]
  refine ⟨starAlphabet a b, ⟨star_syn hab, ?_⟩, ?_⟩
  · intro f hf
    obtain ⟨i, _, rfl⟩ := mem_image.mp hf
    exact star_erase hab had hdb i
  · rw [starAlphabet_card, Fintype.card_fin]

end
end DFA
end

section
namespace DFA
open Finset
noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
  {G : Finset (α → α)}

lemma min_image_word (G : Finset (α → α)) :
    ∃ w, sinkOver G w ∧
      ∀ v, sinkOver G v → (univ.image (sinkRun w)).card ≤ (univ.image (sinkRun v)).card := by
  classical
  let Z := univ.filter (fun S : Finset α =>
    ∃ w, sinkOver G w ∧ univ.image (sinkRun w) = S)
  have hz : Z.Nonempty :=
    ⟨_, mem_filter.mpr ⟨mem_univ _, [], by simp [sinkOver], rfl⟩⟩
  obtain ⟨S, hs, hmin⟩ := exists_min_image Z card hz
  obtain ⟨w, hw, rfl⟩ := (mem_filter.mp hs).2
  refine ⟨w, hw, ?_⟩
  intro v hv
  exact hmin _ (mem_filter.mpr ⟨mem_univ _, v, hv, rfl⟩)

lemma min_image_return {w : List (α → α)} (hw : sinkOver G w)
    (hmin : ∀ v, sinkOver G v → (univ.image (sinkRun w)).card ≤
      (univ.image (sinkRun v)).card)
    {S : Finset α} (hs : S = univ.image (sinkRun w))
    (v : List (α → α)) (hv : sinkOver G v) :
    S.image (sinkRun (v ++ w)) = S ∧ Set.InjOn (sinkRun (v ++ w)) (S : Set α) := by
  have hsub : S.image (sinkRun (v ++ w)) ⊆ S := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := mem_image.mp hx
    rw [hs, sinkRun_append]
    exact mem_image.mpr ⟨_, mem_univ _, rfl⟩
  have hsplit : S.image (sinkRun (v ++ w)) = univ.image (sinkRun (w ++ (v ++ w))) := by
    rw [hs, image_image]
    have he : sinkRun (v ++ w) ∘ sinkRun w = sinkRun (w ++ (v ++ w)) :=
      funext fun x => (sinkRun_append w (v ++ w) x).symm
    rw [he]
  have hle : S.card ≤ (S.image (sinkRun (v ++ w))).card := by
    rw [hsplit, hs]
    exact hmin _ (sinkOver_append hw (sinkOver_append hv hw))
  have he := eq_of_subset_of_card_le hsub hle
  exact ⟨he, card_image_iff.mp (congrArg card he)⟩

def avoidanceSpace (G : Finset (α → α)) (S : Finset α) : Submodule ℝ (α → ℝ) where
  carrier := {u | ∀ w, sinkOver G w → ∑ x ∈ S, u (sinkRun w x) = 0}
  zero_mem' := by
    intro w hw
    simp
  add_mem' := by
    intro a b ha hb w hw
    simp only [Pi.add_apply, sum_add_distrib, ha w hw, hb w hw, add_zero]
  smul_mem' := by
    intro k a ha w hw
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, ha w hw, mul_zero]

lemma exists_avoiding (hn : ¬Syn G) :
    ∃ U : Submodule ℝ (α → ℝ), (∀ f ∈ G, ∀ u ∈ U, pull f u ∈ U) ∧
      (∀ u ∈ U, ∃ x, u x ≤ 0) ∧ ∃ u ∈ U, ∀ x, u x ≠ 0 := by
  obtain ⟨w, hw, hmin⟩ := min_image_word G
  let S := univ.image (sinkRun w)
  have hs : S.Nonempty := univ_nonempty.image (sinkRun w)
  have hk : 1 < S.card := by
    by_contra! hle
    have he : S.card = 1 := le_antisymm hle (card_pos.mpr hs)
    obtain ⟨a, ha⟩ := card_eq_one.mp he
    apply hn
    refine ⟨w, hw, a, ?_⟩
    intro x
    have hx : sinkRun w x ∈ S := mem_image.mpr ⟨x, mem_univ _, rfl⟩
    rw [ha] at hx
    exact mem_singleton.mp hx
  refine ⟨avoidanceSpace G S, ?_, ?_, ?_⟩
  · intro f hf u hu
    change ∀ t, sinkOver G t → ∑ x ∈ S, u (sinkRun t x) = 0 at hu
    intro t ht
    have hf' : sinkOver G [f] := by simp [sinkOver, hf]
    have he := hu (t ++ [f]) (sinkOver_append ht hf')
    simpa only [sinkRun, List.foldl_append, List.foldl_cons, List.foldl_nil, pull_apply] using he
  · intro u hu
    change ∀ t, sinkOver G t → ∑ x ∈ S, u (sinkRun t x) = 0 at hu
    by_contra! hpos
    have he : ∑ x ∈ S, u x = 0 := hu [] (by simp [sinkOver])
    exact (ne_of_gt (sum_pos (fun x _ => hpos x) hs)) he
  obtain ⟨y, hy⟩ := hs
  let φ : α → ℝ := fun z => (if z = y then (S.card : ℝ) else 0) - 1
  refine ⟨fun x => φ (sinkRun w x), ?_, ?_⟩
  · intro v hv
    obtain ⟨hset, hinj⟩ := min_image_return hw hmin (S := S) rfl v hv
    have he : ∑ x ∈ S, φ x = 0 := by
      simp [φ, sum_sub_distrib, hy]
    have hsum : ∑ x ∈ S, φ (sinkRun (v ++ w) x) = 0 := by
      rw [← sum_image hinj, hset, he]
    simpa only [sinkRun_append] using hsum
  intro x
  have hk' : (1 : ℝ) < S.card := by exact_mod_cast hk
  change ((if sinkRun w x = y then (S.card : ℝ) else 0) - 1) ≠ 0
  split
  · exact sub_ne_zero.mpr (ne_of_gt hk')
  · norm_num

end
end DFA
end

section
namespace DFA
open Finset
noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α]

def hits (G : Finset (α → α)) (X : Finset α) : Prop :=
  ∀ P : α → Prop, (∃ x, P x) → (∀ f ∈ G, ∀ x, P x → P (f x)) → ∃ x ∈ X, P x

lemma inv_zero [Nonempty α] {F : Finset (α → α)} {U : Submodule ℝ (α → ℝ)}
    (h : Strong F univ) (hs : Syn F) (hi : ∀ f ∈ F, ∀ u ∈ U, pull f u ∈ U)
    (ha : ∀ u ∈ U, ∃ x, u x ≤ 0) : U = ⊥ := by
  have hr : ∀ w, sinkOver F w → ∀ u ∈ U, (fun x => u (sinkRun w x)) ∈ U := by
    intro w
    induction w with
    | nil => exact fun _ _ hu => hu
    | cons f w ih =>
      intro hw u hu
      have hm := ih (fun g hg => hw g (List.mem_cons_of_mem _ hg)) u hu
      exact hi f (hw f (by simp)) _ hm
  obtain ⟨w, hw, a, hreset⟩ := hs
  let P (x : α) := ∀ u ∈ U, u x ≤ 0
  have hp : P a := by
    intro u hu
    obtain ⟨x, hx⟩ := ha _ (hr w hw u hu)
    change u (sinkRun w x) ≤ 0 at hx
    have he : sinkRun w x = a := hreset x
    rwa [he] at hx
  have hstep : ∀ f ∈ F, ∀ x ∈ univ, P x → P (f x) := by
    intro f hf x _ hp' u hu
    exact hp' (pull f u) (hi f hf _ hu)
  have hall := h P ⟨a, mem_univ _, hp⟩ hstep
  apply le_antisymm _ bot_le
  intro u hu
  rw [Submodule.mem_bot]
  funext x
  have he := hall x (mem_univ _) (-u) (U.neg_mem hu)
  change -u x ≤ 0 at he
  exact le_antisymm (hall x (mem_univ _) u hu) (neg_nonpos.mp he)

lemma hit_cross {F : Finset (α → α)} {c : α → α} (h : Strong F univ)
    (Y : Finset α) (hstart : ∃ a, c a ∈ Y) (hend : ∃ b, c b ∉ Y) :
    ∃ b, c b ∉ Y ∧ ∃ f ∈ F, c (f b) ∈ Y := by
  by_contra! hnone
  obtain ⟨a, ha⟩ := hstart
  obtain ⟨b, hb⟩ := hend
  have hstep : ∀ f ∈ F, ∀ x ∈ univ, c x ∉ Y → c (f x) ∉ Y :=
    fun f hf x _ hx => hnone x hx f hf
  exact h (fun x => c x ∉ Y) ⟨b, mem_univ _, hb⟩ hstep a (mem_univ _) ha

lemma choose_hitting {F J : Finset (α → α)} {c : α → α}
    (h : Strong F univ) (hj : J ⊆ F) (hk : ∀ x, Strong (F \ J) (block c x))
    (hcard : J.card = (univ.image c).card) (x : α) :
    ∃ g ∈ J, hits (F.erase g) (block c x) := by
  classical
  let R (Y : Finset α) :=
    Y ⊆ univ.image c ∧ c x ∈ Y ∧ ∃ K ⊆ J, K.card < Y.card ∧
      ∀ P : α → Prop, (∃ z, c z ∈ Y ∧ P z) →
        (∀ f ∈ (F \ J) ∪ K, ∀ z, P z → P (f z)) → ∃ z ∈ block c x, P z
  let L := univ.filter R
  have hl : L.Nonempty := by
    have hsub : {c x} ⊆ univ.image c :=
      singleton_subset_iff.mpr (mem_image.mpr ⟨x, mem_univ _, rfl⟩)
    refine ⟨{c x}, mem_filter.mpr ⟨mem_univ _, hsub, mem_singleton_self _, ∅, empty_subset _,
      by simp, ?_⟩⟩
    rintro P ⟨z, hz, hp⟩ _
    exact ⟨z, mem_block.mpr (mem_singleton.mp hz).symm, hp⟩
  obtain ⟨Y, hy, hmax⟩ := exists_max_image L card hl
  obtain ⟨hsub, hstart, K, hkj, hkcard, hkeep⟩ := (mem_filter.mp hy).2
  have hall : ∀ z, c z ∈ Y := by
    intro z
    by_contra hz
    obtain ⟨b, hb, f, hf, hfb⟩ := hit_cross h Y ⟨x, hstart⟩ ⟨z, hz⟩
    let K' := (insert f K) ∩ J
    have hkj' : K' ⊆ J := inter_subset_right
    have hinc : (F \ J) ∪ K ⊆ (F \ J) ∪ K' := by
      intro g hg
      rcases mem_union.mp hg with hg' | hg'
      · exact mem_union.mpr (Or.inl hg')
      exact mem_union.mpr (Or.inr (mem_inter.mpr ⟨mem_insert_of_mem hg', hkj hg'⟩))
    have hff : f ∈ (F \ J) ∪ K' := by
      by_cases hjf : f ∈ J
      · exact mem_union.mpr (Or.inr (mem_inter.mpr ⟨mem_insert_self _ _, hjf⟩))
      exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hf, hjf⟩))
    have hmore : insert (c b) Y ∈ L := by
      refine mem_filter.mpr ⟨mem_univ _,
        insert_subset (mem_image.mpr ⟨b, mem_univ _, rfl⟩) hsub,
        mem_insert_of_mem hstart, K', hkj', ?_, ?_⟩
      · have hk' : K'.card ≤ (insert f K).card := card_le_card inter_subset_left
        have hi := card_insert_le f K
        rw [card_insert_of_notMem hb]
        omega
      rintro P ⟨s, hs, hps⟩ hcl
      refine hkeep P ?_ (fun g hg => hcl g (hinc hg))
      rcases mem_insert.mp hs with he | hs'
      · have hpb : P b := hk b P ⟨s, mem_block.mpr he.symm, hps⟩
          (fun g hg v _ => hcl g (mem_union.mpr (Or.inl hg)) v) b (mem_block.mpr rfl)
        exact ⟨f b, hfb, hcl f hff b hpb⟩
      exact ⟨s, hs', hps⟩
    have hle := hmax _ hmore
    rw [card_insert_of_notMem hb] at hle
    omega
  have hn : ¬J ⊆ K := by
    intro hjk
    have h1 := card_le_card hjk
    have h2 := card_le_card hsub
    omega
  obtain ⟨g, hg, hgk⟩ := not_subset.mp hn
  refine ⟨g, hg, ?_⟩
  rintro P ⟨z, hz⟩ hcl
  refine hkeep P ⟨z, hall z, hz⟩ ?_
  intro f hf
  apply hcl f
  rcases mem_union.mp hf with hfj | hfk
  · obtain ⟨hff, hn⟩ := mem_sdiff.mp hfj
    exact mem_erase.mpr ⟨by rintro rfl; exact hn hg, hff⟩
  exact mem_erase.mpr ⟨by rintro rfl; exact hgk hfk, hj (hkj hfk)⟩

end
end DFA
end

section
namespace DFA
open Finset Module
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]
variable {G : Finset (α → α)} {w : (α → α) → ℝ} {X : Finset α} {p v : α → ℝ}

def massL (Y : Finset α) : (α → ℝ) →ₗ[ℝ] ℝ where
  toFun p := mass p Y
  map_add' p q := by simp [mass, sum_add_distrib]
  map_smul' c p := by simp [mass, mul_sum]

lemma massL_def (Y : Finset α) (p : α → ℝ) : massL Y p = mass p Y := rfl

lemma gen_apply_sum (G : Finset (α → α)) (w : (α → α) → ℝ) (p : α → ℝ) :
    gen G w p = ∑ f ∈ G, w f • (push f p - p) := by
  simp [gen, LinearMap.sum_apply]

def flux (G : Finset (α → α)) : ((α → α) → ℝ) →ₗ[ℝ] Module.End ℝ (α → ℝ) where
  toFun := gen G
  map_add' w u := by simp [gen, add_smul, sum_add_distrib]
  map_smul' a w := by simp [gen, smul_sum, mul_smul]

lemma mass_push_label (Y : Finset α) (f : α → α) (v : α → ℝ) :
    mass (push f v) Y = ∑ x, if f x ∈ Y then v x else 0 := by
  simp only [mass, push_apply]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by rw [sum_ite_eq]

lemma mass_label (Y : Finset α) (v : α → ℝ) :
    mass v Y = ∑ x, if x ∈ Y then v x else 0 := by
  simp [mass, ← sum_filter]

lemma mass_gen_sum (G : Finset (α → α)) (w : (α → α) → ℝ) (v : α → ℝ) (Y : Finset α) :
    mass (gen G w v) Y = ∑ f ∈ G, w f * (mass (push f v) Y - mass v Y) := by
  change massL Y _ = _
  rw [gen_apply_sum, map_sum]
  simp only [map_smul, map_sub, smul_eq_mul, massL_def]

lemma mass_gen_zero (hX : ∀ f ∈ G, ∀ x, f x ∈ X ↔ x ∈ X)
    (w : (α → α) → ℝ) (v : α → ℝ) : mass (gen G w v) X = 0 := by
  rw [mass_gen_sum]
  refine sum_eq_zero fun f hf => ?_
  rw [mass_push_label, mass_label X v]
  simp [hX f hf]

lemma clip_gen_eq_gen_clip (hX : ∀ f ∈ G, ∀ x, f x ∈ X ↔ x ∈ X)
    (w : (α → α) → ℝ) (v : α → ℝ) :
    clip X (gen G w v) = gen G w (clip X v) := by
  rw [gen_apply_sum, map_sum, gen_apply_sum]
  refine sum_congr rfl fun f hf => ?_
  rw [map_smul, map_sub]
  congr 2
  ext j
  rw [clip_apply, push_apply, push_apply]
  by_cases hj : j ∈ X
  · rw [if_pos hj]
    refine sum_congr rfl fun x _ => ?_
    by_cases he : f x = j
    · subst j
      simp [(hX f hf x).mp hj]
    · simp [he]
  · rw [if_neg hj]
    symm
    refine sum_eq_zero fun x _ => ?_
    by_cases he : f x = j
    · subst j
      simp [mt (hX f hf x).mpr hj]
    · simp [he]

lemma mass_clip_univ (Y : Finset α) (v : α → ℝ) :
    mass (clip Y v) univ = mass v Y := by
  rw [mass_label Y v]
  rfl

lemma massL_clip_univ (Y : Finset α) (v : α → ℝ) :
    massL univ (clip Y v) = massL Y v := mass_clip_univ Y v

lemma mass_zero_of_gen (hw : ∀ f ∈ G, 0 < w f) (hv : gen G w v = 0)
    (Y : Finset α) (h : ∀ f ∈ G, mass (push f v) Y ≤ mass v Y) :
    ∀ f ∈ G, mass (push f v) Y = mass v Y := by
  have he := mass_gen_sum G w v Y
  rw [hv, show mass (0 : α → ℝ) Y = 0 by simp [mass]] at he
  intro f hf
  have h0 := (sum_eq_zero_iff_of_nonpos (s := G)
    (f := fun g => w g * (mass (push g v) Y - mass v Y))
    (fun g hg => mul_nonpos_of_nonneg_of_nonpos (hw g hg).le (sub_nonpos.mpr (h g hg)))).mp he.symm f hf
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (hw f hf).ne')

lemma stationary_pos_closed (hw : ∀ f ∈ G, 0 < w f) (hv : gen G w v = 0) :
    ∀ f ∈ G, ∀ x, 0 < v x → 0 < v (f x) := by
  let Y := univ.filter (fun x => 0 < v x)
  have he : ∀ x, x ∈ Y ↔ 0 < v x := by simp [Y]
  have hle : ∀ f : α → α, ∀ x, (if f x ∈ Y then v x else 0) ≤ (if x ∈ Y then v x else 0) := by
    intro f x
    simp only [he]
    split <;> split <;> linarith
  have hh : ∀ f ∈ G, mass (push f v) Y ≤ mass v Y := by
    intro f _
    rw [mass_push_label, mass_label Y v]
    exact sum_le_sum fun x _ => hle f x
  intro f hf x hx
  by_contra hn
  have hlt : mass (push f v) Y < mass v Y := by
    rw [mass_push_label, mass_label Y v]
    exact sum_lt_sum (fun y _ => hle f y) ⟨x, mem_univ _, by simp [he, hx, hn]⟩
  exact hlt.ne (mass_zero_of_gen hw hv Y hh f hf)

lemma stationary_zero_mass (hw : ∀ f ∈ G, 0 < w f) (hS : Strong G X)
    (hv : gen G w v = 0) (hm : mass v X = 0) :
    clip X v = 0 := by
  have hn : ∀ x ∈ X, v x ≤ 0 := by
    intro x hx
    by_contra! h
    have hpos := hS (fun i => 0 < v i) ⟨x, hx, h⟩
      (fun f hf i _ hi => stationary_pos_closed hw hv f hf i hi)
    exact (sum_pos hpos ⟨x, hx⟩).ne' hm
  have he := (sum_eq_zero_iff_of_nonpos hn).mp hm
  ext x
  by_cases hx : x ∈ X <;> simp [hx, he]

lemma stationary_unique (hw : ∀ f ∈ G, 0 < w f)
    (hX : ∀ f ∈ G, ∀ x, f x ∈ X ↔ x ∈ X) (hS : Strong G X)
    (hp : ∀ x, 0 < p x) (hstat : gen G w p = 0) (hv : gen G w v = 0) :
    mass p X • clip X v = mass v X • clip X p := by
  let u := massL X p • v - massL X v • p
  have hu : gen G w u = 0 := by simp [u, hv, hstat]
  have hm : massL X u = 0 := by simp [u, mul_comm]
  have h := stationary_zero_mass hw hS hu hm
  rw [show u = mass p X • v - mass v X • p from rfl, map_sub, map_smul, map_smul] at h
  exact sub_eq_zero.mp h

lemma gen_mass_univ (G : Finset (α → α)) (w : (α → α) → ℝ) (v : α → ℝ) :
    massL univ (gen G w v) = 0 := mass_gen_zero (G := G) (X := univ) (by simp) w v

lemma stationary_zero_mass_univ (hw : ∀ f ∈ G, 0 < w f) (hS : Strong G univ)
    (hv : gen G w v = 0) (hm : massL univ v = 0) : v = 0 := by
  ext x
  simpa using congrFun (stationary_zero_mass hw hS hv hm) x

lemma stationary_positive (hw : ∀ f ∈ G, 0 < w f) (hS : Strong G univ)
    (hv : gen G w v = 0) (hm : mass v univ = 1) : ∀ x, 0 < v x := by
  have he : ∃ x ∈ univ, 0 < v x := by
    by_contra! hn
    have h : mass v univ ≤ 0 := sum_nonpos hn
    linarith
  exact fun x => hS _ he (fun f hf i _ hi => stationary_pos_closed hw hv f hf i hi) x (mem_univ _)

end
end DFA
end

section
namespace DFA
open Finset Module
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]
variable {G : Finset (α → α)} {w : (α → α) → ℝ} {X : Finset α} {p v : α → ℝ}

lemma stationary_closed_rev (hw : ∀ f ∈ G, 0 < w f) (hp : ∀ x, 0 < p x)
    (hstat : gen G w p = 0) (P : α → Prop) (hP : ∀ f ∈ G, ∀ x, P x → P (f x)) :
    ∀ f ∈ G, ∀ x, P (f x) → P x := by
  classical
  let Y := univ.filter (fun x => ¬P x)
  have he : ∀ x, x ∈ Y ↔ ¬P x := by simp [Y]
  have hle : ∀ f ∈ G, ∀ x, (if f x ∈ Y then p x else 0) ≤ (if x ∈ Y then p x else 0) := by
    intro f hf x
    by_cases h : P x
    · simp [he, h, hP f hf x h]
    · simp [he, h]
      split <;> simp [(hp x).le]
  have hh : ∀ f ∈ G, mass (push f p) Y ≤ mass p Y := by
    intro f hf
    rw [mass_push_label, mass_label Y p]
    exact sum_le_sum fun x _ => hle f hf x
  intro f hf x hx
  by_contra hn
  have hlt : mass (push f p) Y < mass p Y := by
    rw [mass_push_label, mass_label Y p]
    exact sum_lt_sum (fun y _ => hle f hf y) ⟨x, mem_univ _, by simp [he, hx, hn, hp x]⟩
  exact hlt.ne (mass_zero_of_gen hw hstat Y hh f hf)

lemma stationary_blocks (hp : ∀ x, 0 < p x) (h : HasRates G p) :
    ∃ c : α → α, (∀ f ∈ G, ∀ x, c (f x) = c x) ∧ ∀ x, Strong G (block c x) := by
  classical
  obtain ⟨w, hw, hstat⟩ := h
  let R (x y : α) := ∀ P : α → Prop, (∀ f ∈ G, ∀ a, P a → P (f a)) → (P x ↔ P y)
  let A (x : α) : Set α := {y | R x y}
  have hr : ∀ x, x ∈ A x := fun x _ _ => Iff.rfl
  let r (B : Set α) := fun h : B.Nonempty => Classical.choose h
  let c (x : α) := r (A x) ⟨x, hr x⟩
  have hc : ∀ x, R x (c x) := fun x => Classical.choose_spec (show (A x).Nonempty from ⟨x, hr x⟩)
  have keep : ∀ f ∈ G, ∀ x, c (f x) = c x := by
    intro f hf x
    have e : A (f x) = A x := by
      ext y
      have ex : R (f x) x := fun P hP => ⟨stationary_closed_rev hw hp hstat P hP f hf x, hP f hf x⟩
      exact ⟨fun h P hP => (ex P hP).symm.trans (h P hP), fun h P hP => (ex P hP).trans (h P hP)⟩
    dsimp only [c]
    congr 1
  refine ⟨c, keep, ?_⟩
  intro x P hP hcl y hy
  obtain ⟨z, hz, hpz⟩ := hP
  let Q := fun a => a ∈ block c x ∧ P a
  have hQ : ∀ f ∈ G, ∀ a, Q a → Q (f a) := by
    intro f hf a ha
    exact ⟨mem_block.mpr ((mem_block.mp ha.1).trans (keep f hf a).symm), hcl f hf a ha.1 ha.2⟩
  have hcz : c z = c y := (mem_block.mp hz).symm.trans (mem_block.mp hy)
  have hq : Q (c z) := (hc z Q hQ).mp ⟨hz, hpz⟩
  rw [hcz] at hq
  exact ((hc y Q hQ).mpr hq).2

def augGen (G : Finset (α → α)) (w : (α → α) → ℝ) (b : α → ℝ) :
    Module.End ℝ (α → ℝ) := gen G w + (massL univ).smulRight b

lemma augGen_apply (G : Finset (α → α)) (w : (α → α) → ℝ) (b v : α → ℝ) :
    augGen G w b v = gen G w v + massL univ v • b := rfl

lemma augGen_injective (hw : ∀ f ∈ G, 0 < w f) (hS : Strong G univ)
    {b : α → ℝ} (hb : massL univ b ≠ 0) : Function.Injective (augGen G w b) := by
  intro u v huv
  have he : augGen G w b (u - v) = 0 := by rw [map_sub, huv, sub_self]
  rw [augGen_apply] at he
  have hm := congrArg (massL univ) he
  rw [map_add, gen_mass_univ, map_smul, smul_eq_mul, zero_add, map_zero] at hm
  have hz := (mul_eq_zero.mp hm).resolve_right hb
  rw [hz, zero_smul, add_zero] at he
  exact sub_eq_zero.mp (stationary_zero_mass_univ hw hS he hz)

lemma stationary_initial [Nonempty α] (hS : Strong G univ) :
    ∃ p : α → ℝ, mass p univ = 1 ∧ HasRates G p := by
  let w : (α → α) → ℝ := fun _ => 1
  let b : α → ℝ := fun _ => 1
  have hw : ∀ f ∈ G, 0 < w f := fun _ _ => one_pos
  have hb : massL univ b ≠ 0 := (show 0 < massL univ b from
    sum_pos (fun _ _ => one_pos) univ_nonempty).ne'
  obtain ⟨p, hp⟩ := LinearMap.surjective_of_injective (augGen_injective hw hS hb) b
  rw [augGen_apply] at hp
  have hm := congrArg (massL univ) hp
  rw [map_add, gen_mass_univ, map_smul, smul_eq_mul, zero_add] at hm
  have hz : massL univ p = 1 := mul_right_cancel₀ hb (hm.trans (one_mul _).symm)
  rw [hz, one_smul] at hp
  exact ⟨p, hz, w, hw, add_right_cancel (hp.trans (zero_add b).symm)⟩

end
end DFA
end

section
namespace DFA
open Finset Module
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]

structure Stationary (F : Finset (α → α)) where
  P : Set (α → ℝ)
  p : α → ℝ
  mem : p ∈ P
  pos : ∀ q ∈ P, ∀ x, 0 < q x
  norm : ∀ q ∈ P, mass q univ = 1
  rates : ∀ q ∈ P, HasRates F q
  A : Finset (α → α)
  J : (α → α) → Finset (α → α)
  c : (α → α) → α → α
  sub : ∀ i ∈ A, J i ⊆ F
  rep : ∀ i ∈ A, i ∈ J i
  disj : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (J i) (J j)
  total : A.card + drank p F = F.card
  rank : ∀ T ⊆ A, drank p (F \ T.biUnion J) + ∑ i ∈ T, (J i).card = drank p F + T.card
  keep : ∀ i ∈ A, ∀ f ∈ F \ J i, ∀ x, c i (f x) = c i x
  strong : ∀ i ∈ A, ∀ x, Strong (F \ J i) (block (c i) x)
  axis : ∀ i ∈ A, ∀ q ∈ P, HasRates (F \ J i) q
  bound : ∀ i ∈ A, (J i).card ≤ (univ.image (c i)).card
  tangent : ∀ i ∈ A, (J i).card = (univ.image (c i)).card →
    ∀ x, ∀ q ∈ P, clip (block (c i) x) q - mass q (block (c i) x) • q ∈ tangentConeAt ℝ P q
  restrict : ∀ i ∈ A, (J i).card = (univ.image (c i)).card →
    ∀ x, ∀ q ∈ P, ∀ l : (α → ℝ) →ₗ[ℝ] ℝ, (∀ r ∈ P, l r = 0) → l (clip (block (c i) x) q) = 0

end
end DFA
end

section
namespace DFA
open Finset Module
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]
variable {G : Finset (α → α)} {w : (α → α) → ℝ} {X : Finset α} {p v : α → ℝ}

open LinearMap
lemma rank_null_restrict {E V : Type} [AddCommGroup E] [AddCommGroup V]
    [Module ℝ E] [Module ℝ V] [FiniteDimensional ℝ E] (T : E →ₗ[ℝ] V)
    (S : Submodule ℝ E) :
    finrank ℝ (S.map T) + finrank ℝ (S ⊓ T.ker : Submodule ℝ E) = finrank ℝ S := by
  have h := (T.domRestrict S).finrank_range_add_finrank_ker
  have hker : ((T.domRestrict S).ker.map S.subtype) = S ⊓ T.ker := by
    ext x
    exact ⟨fun ⟨y, hy, he⟩ => he ▸ ⟨y.property, hy⟩, fun h => ⟨⟨x, h.1⟩, h.2, rfl⟩⟩
  rw [range_domRestrict, ← Submodule.finrank_map_subtype_eq S, hker] at h
  exact h

def acts (G : Finset (α → α)) :
    (α → ℝ) →ₗ[ℝ] ((α → α) → ℝ) →ₗ[ℝ] (α → ℝ) := (flux G).flip

lemma acts_apply (G : Finset (α → α)) (p : α → ℝ) (w : (α → α) → ℝ) :
    acts G p w = gen G w p := rfl

lemma acts_single {f : α → α} (hf : f ∈ G) (p : α → ℝ) :
    acts G p (Pi.single f 1) = D p f := by
  rw [acts_apply, gen_apply_sum, Finset.sum_eq_single_of_mem f hf]
  · simp [D]
  · intro g _ h
    simp [Pi.single_eq_of_ne h]

lemma acts_range (G : Finset (α → α)) (p : α → ℝ) :
    (acts G p).range = Submodule.span ℝ (D p '' (G : Set (α → α))) := by
  apply le_antisymm
  · rintro _ ⟨w, rfl⟩
    rw [acts_apply, gen_apply_sum]
    exact Submodule.sum_mem _ fun f hf => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_image_of_mem (D p) hf))
  · apply Submodule.span_le.mpr
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨Pi.single f 1, acts_single hf p⟩

lemma drank_acts (p : α → ℝ) (G : Finset (α → α)) :
    drank p G = finrank ℝ (acts G p).range := by rw [acts_range]; rfl

def ratesSpace {β : Type} (S : Finset β) : Submodule ℝ (β → ℝ) where
  carrier := {u | ∀ i, i ∉ S → u i = 0}
  add_mem' hu hv i hi := by simp [hu i hi, hv i hi]
  zero_mem' _ _ := rfl
  smul_mem' a _ hu i hi := by simp [hu i hi]

lemma ratesSpace_rank {β : Type} [DecidableEq β] (S : Finset β) :
    finrank ℝ (ratesSpace S) = S.card := by
  let e : (ratesSpace S) ≃ₗ[ℝ] (↥S → ℝ) :=
    { toFun := fun u i => (u : β → ℝ) i
      invFun := fun f => ⟨fun i => if h : i ∈ S then f ⟨i,h⟩ else 0,
        fun i hi => by simp [hi]⟩
      left_inv := fun u => by
        ext i
        by_cases hi : i ∈ S
        · simp [hi]
        · simp [hi, u.property i hi]
      right_inv := fun f => by ext i; simp [i.property]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, finrank_pi, Fintype.card_coe]

lemma acts_supported (p : α → ℝ) (hw : w ∈ ratesSpace G) :
    acts univ p w = acts G p w := by
  rw [acts_apply, gen_apply_sum, acts_apply, gen_apply_sum]
  exact (Finset.sum_subset (subset_univ G)
    (fun f _ hf => by simp [show w f = 0 from hw f hf])).symm

lemma acts_supported_range (G : Finset (α → α)) (p : α → ℝ) :
    (ratesSpace G).map (acts univ p) = (acts G p).range := by
  apply le_antisymm
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨w, (acts_supported p hw).symm⟩
  · rw [acts_range]
    apply Submodule.span_le.mpr
    rintro _ ⟨f, hf, rfl⟩
    have hu : Pi.single f (1 : ℝ) ∈ ratesSpace G := by
      intro g hg
      exact Pi.single_eq_of_ne (show g ≠ f from fun h => hg (h ▸ hf)) _
    exact ⟨_, hu, (acts_supported p hu).trans (acts_single hf p)⟩

def rels (G : Finset (α → α)) (p : α → ℝ) : Submodule ℝ ((α → α) → ℝ) :=
  ratesSpace G ⊓ (acts univ p).ker

lemma rank_rels (G : Finset (α → α)) (p : α → ℝ) :
    drank p G + finrank ℝ (rels G p) = G.card := by
  rw [drank_acts, ← acts_supported_range, rels, rank_null_restrict, ratesSpace_rank]

lemma rates_iff_rels (G : Finset (α → α)) (p : α → ℝ) :
    HasRates G p ↔ ∃ w ∈ rels G p, ∀ f ∈ G, 0 < w f := by
  constructor
  · rintro ⟨u, hu, hs⟩
    let w := clip G u
    have hw : w ∈ ratesSpace G := by intro f hf; simp [w,hf]
    refine ⟨w, ⟨hw, ?_⟩, fun f hf => by simpa [w,hf] using hu f hf⟩
    change acts univ p w = 0
    rw [acts_supported p hw, acts_apply, ← hs]
    rw [gen_apply_sum, gen_apply_sum]
    exact Finset.sum_congr rfl fun f hf => by simp [w,hf]
  · rintro ⟨w, hw, hp⟩
    exact ⟨w, hp, (acts_supported p hw.1).symm.trans hw.2⟩

lemma rels_delete {H : Finset (α → α)} (p : α → ℝ) (w : (α → α) → ℝ) :
    w ∈ rels (G \ H) p ↔ w ∈ rels G p ∧ ∀ f ∈ H, w f = 0 := by
  constructor
  · rintro ⟨hs,hk⟩
    exact ⟨⟨fun f hf => hs f (by simp [hf]), hk⟩, fun f hf => hs f (by simp [hf])⟩
  · rintro ⟨⟨hs,hk⟩, h⟩
    refine ⟨fun f hf => ?_, hk⟩
    by_cases hfg : f ∈ G
    · exact h f (by simpa [hfg] using hf)
    · exact hs f hfg

end
end DFA

namespace DFA
open Finset Module
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]
variable {G : Finset (α → α)} {w : (α → α) → ℝ} {X : Finset α} {p v : α → ℝ}

variable {β : Type} [Fintype β] [DecidableEq β] {B S : Finset β} {R : Submodule ℝ (β → ℝ)}
lemma finite_min_sub (S : Finset β) (P : Finset β → Prop) (hS : P S) :
    ∃ B ⊆ S, P B ∧ ∀ i ∈ B, ¬ P (B.erase i) := by
  classical
  let T := S.powerset.filter P
  obtain ⟨B,hB,hmin⟩ := Finset.exists_min_image T Finset.card (show T.Nonempty from
    ⟨S, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hS⟩⟩)
  obtain ⟨hs,hp⟩ := mem_filter.mp hB
  have hb := mem_powerset.mp hs
  refine ⟨B, hb, hp, fun i hi hei => ?_⟩
  have he : B.erase i ∈ T := mem_filter.mpr
    ⟨mem_powerset.mpr ((erase_subset i B).trans hb), hei⟩
  exact (card_erase_lt_of_mem hi).not_ge (hmin _ he)

def forcesNonneg (R : Submodule ℝ (β → ℝ)) (S B : Finset β) : Prop :=
  ∀ v ∈ R, (∀ i ∈ B, 0 ≤ v i) → ∀ i ∈ S, 0 ≤ v i

lemma zero_face_nonneg (hB : forcesNonneg R S B) {i : β} (hi : i ∈ B)
    {y : β → ℝ} (hy : y ∈ R) (hyi : y i = 0)
    (hypos : ∀ j ∈ B.erase i, 0 < y j)
    {v : β → ℝ} (hv : v ∈ R) (hvi : v i = 0)
    {j : β} (hj : j ∈ S) (hyj : y j = 0) : 0 ≤ v j := by
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image B (fun a => -v a / y a) ⟨i,hi⟩
  let c := -v k / y k
  have h : ∀ a ∈ B, 0 ≤ (c • y + v) a := by
    intro a ha
    by_cases e : a = i
    · simp [e, hyi, hvi]
    have h' : -v a ≤ c * y a := (div_le_iff₀ (hypos a (mem_erase.mpr ⟨e,ha⟩))).mp (hk a ha)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  simpa [hyj] using hB _ (R.add_mem (R.smul_mem c hy) hv) h j hj

lemma make_face (hsub : B ⊆ S) (hB : forcesNonneg R S B) {i : β} (hi : i ∈ B) (his : i ∈ S)
    (hmin : ¬forcesNonneg R S (B.erase i))
    {w : β → ℝ} (hw : w ∈ R) (hp : ∀ a ∈ S, 0 < w a) :
    ∃ y ∈ R, y i = 0 ∧ (∀ j ∈ B.erase i, 0 < y j) ∧ (∀ j ∈ S, 0 ≤ y j) ∧
      ∀ v ∈ R, v i = 0 → ∀ j ∈ S, y j = 0 → v j = 0 := by
  unfold forcesNonneg at hmin
  push_neg at hmin
  obtain ⟨z,hz,hzB,k,hk,hzk⟩ := hmin
  have hzi : z i < 0 := by
    by_contra! h
    have H : ∀ j ∈ B, 0 ≤ z j := fun j hj =>
      if e : j = i then e.symm ▸ h else hzB j (mem_erase.mpr ⟨e,hj⟩)
    exact hzk.not_ge (hB _ hz H _ hk)
  let y := w i • z - z i • w
  have hy : y ∈ R := R.sub_mem (R.smul_mem _ hz) (R.smul_mem _ hw)
  have hyi : y i = 0 := by simp [y, mul_comm]
  have hyB : ∀ j ∈ B.erase i, 0 < y j := by
    intro j hj
    exact sub_pos.mpr (lt_of_lt_of_le (mul_neg_of_neg_of_pos hzi
      (hp _ (hsub (mem_erase.mp hj).2))) (mul_nonneg (hp i his).le (hzB _ hj)))
  have hyS := hB y hy (fun j hj => by
    by_cases h : j = i
    · simp [h, hyi]
    · exact (hyB _ (mem_erase.mpr ⟨h,hj⟩)).le)
  refine ⟨y,hy,hyi,hyB,hyS,?_⟩
  intro v hv hvi j hj hyj
  exact le_antisymm
    (neg_nonneg.mp (zero_face_nonneg hB hi hy hyi hyB (R.neg_mem hv) (by simp [hvi]) hj hyj))
    (zero_face_nonneg hB hi hy hyi hyB hv hvi hj hyj)

end
end DFA

namespace DFA
open Finset Module
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]
variable {G : Finset (α → α)} {w : (α → α) → ℝ} {X : Finset α} {p v : α → ℝ}

variable {β : Type} [Fintype β] [DecidableEq β] {B S : Finset β} {R : Submodule ℝ (β → ℝ)}
def forcingZero (R : Submodule ℝ (β → ℝ)) (B : Finset β) : Prop :=
  ∀ v ∈ R, (∀ j ∈ B, v j = 0) → v = 0

def forgetCoord (B : Finset β) : (β → ℝ) →ₗ[ℝ] (↥B → ℝ) where
  toFun w j := w j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma forcingZero_range (hB : forcingZero R B)
    (hmin : ∀ i ∈ B, ¬ forcingZero R (B.erase i)) (h : S ⊆ B) :
    R.map (forgetCoord S) = ⊤ := by
  have hex : ∀ i : ↥S, ∃ v ∈ R, v i ≠ 0 ∧ ∀ j ∈ B.erase i.val, v j = 0 := by
    intro i
    have H := hmin i (h i.property)
    unfold forcingZero at H
    push_neg at H
    obtain ⟨v,hv,he,hne⟩ := H
    refine ⟨v, hv, fun hz => hne (hB v hv ?_), he⟩
    intro j hj
    by_cases hji : j = i
    · exact hji.symm ▸ hz
    · exact he j (mem_erase.mpr ⟨hji, hj⟩)
  choose v hv hne he using hex
  apply top_unique
  intro b _
  refine ⟨∑ i : ↥S, (b i / v i i) • v i, Submodule.sum_mem _ (fun i _ => R.smul_mem _ (hv i)), ?_⟩
  ext j
  change (∑ i : ↥S, (b i / v i i) • v i) j = b j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · exact div_mul_cancel₀ _ (hne j)
  · intro i _ hij
    have hh := he i j (mem_erase.mpr ⟨fun hji => hij (Subtype.ext hji.symm),h j.property⟩)
    simp [hh]
  · simp

lemma forcingZero_rank (hB : forcingZero R B)
    (hmin : ∀ i ∈ B, ¬ forcingZero R (B.erase i)) (h : S ⊆ B) :
    S.card + finrank ℝ (R ⊓ (forgetCoord S).ker : Submodule ℝ (β → ℝ)) = finrank ℝ R := by
  have ht := rank_null_restrict (forgetCoord S) R
  rw [forcingZero_range hB hmin h, finrank_top, finrank_pi, Fintype.card_coe] at ht
  exact ht

lemma forcingZero_card (hB : forcingZero R B)
    (hmin : ∀ i ∈ B, ¬ forcingZero R (B.erase i)) :
    B.card = finrank ℝ R := by
  have hz : R ⊓ (forgetCoord B).ker = ⊥ := by
    refine bot_unique fun v hv => hB v hv.1 ?_
    intro i hi
    exact congrFun (show forgetCoord B v = 0 from hv.2) ⟨i,hi⟩
  have hr := forcingZero_rank hB hmin (Subset.refl B)
  rw [hz, finrank_bot, add_zero] at hr
  exact hr

structure Faces (G : Finset (α → α)) (p : α → ℝ) where
  A : Finset (α → α)
  J : (α → α) → Finset (α → α)
  sub : ∀ i ∈ A, J i ⊆ G
  rep : ∀ i ∈ A, i ∈ J i
  disj : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (J i) (J j)
  total : A.card + drank p G = G.card
  rank : ∀ T ⊆ A, drank p (G \ T.biUnion J) + ∑ i ∈ T, (J i).card = drank p G + T.card
  axis : ∀ i ∈ A, HasRates (G \ J i) p

lemma stationary_faces (hG : HasRates G p) : Nonempty (Faces G p) := by
  classical
  obtain ⟨w, hw, hp⟩ := (rates_iff_rels G p).mp hG
  let R := rels G p
  obtain ⟨B,hBG,hB,hmin⟩ := finite_min_sub G (forcesNonneg R G) (fun _ _ h => h)
  have hz : forcingZero R B := by
    intro v hv h
    have hpos := hB v hv (fun i hi => (h i hi).ge)
    have hneg := hB (-v) (R.neg_mem hv) (fun i hi => by simp [h i hi])
    ext i
    by_cases hi : i ∈ G
    · exact le_antisymm (neg_nonneg.mp (hneg i hi)) (hpos i hi)
    · exact hv.1 i hi
  obtain ⟨A,hAB,hA,hAmin⟩ := finite_min_sub B (forcingZero R) hz
  have hex : ∀ i, ∃ y : (α → α) → ℝ, i ∈ A →
      y ∈ R ∧ y i = 0 ∧ (∀ j ∈ B.erase i, 0 < y j) ∧ (∀ j ∈ G, 0 ≤ y j) ∧
      ∀ v ∈ R, v i = 0 → ∀ j ∈ G, y j = 0 → v j = 0 := by
    intro i
    by_cases hi : i ∈ A
    · have hbi := hAB hi
      obtain ⟨y,hy⟩ := make_face hBG hB hbi (hBG hbi) (hmin _ hbi) hw hp
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose y hy using hex
  let J := fun i => G.filter fun j => y i j = 0
  have hsub : ∀ i ∈ A, J i ⊆ G := fun _ _ => filter_subset _ _
  have hrep : ∀ i ∈ A, i ∈ J i := fun i hi => mem_filter.mpr ⟨hBG (hAB hi), (hy _ hi).2.1⟩
  have hd : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (J i) (J j) := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro k hki hkj
    obtain ⟨hkg,hyk⟩ := mem_filter.mp hki
    have hji := (hy j hj).2.2.1 i (mem_erase.mpr ⟨hij,hAB hi⟩)
    have hi0 := (hy i hi).2.1
    have hx := (hy i hi).2.2.2.2
    have hv := (hy j hj).2.2.2.2
    have e := (hy j hj).1
    let u := w i • y j - y j i • w
    have hu : u ∈ R := R.sub_mem (R.smul_mem _ e) (R.smul_mem _ hw)
    have hui : u i = 0 := by simp [u,mul_comm]
    have huk := hx u hu hui k hkg hyk
    have hjk : y j k = 0 := (mem_filter.mp hkj).2
    have hne := (mul_pos hji (hp _ hkg)).ne'
    simp [u,hjk,hne] at huk
  refine ⟨⟨A,J,hsub,hrep,hd,?_,?_,?_⟩⟩
  · rw [forcingZero_card hA hAmin, add_comm]
    exact rank_rels G p
  · intro T hT
    have hrel : rels (G \ T.biUnion J) p = R ⊓ (forgetCoord T).ker := by
      ext v
      rw [rels_delete]
      constructor
      · rintro ⟨hv, hvz⟩
        refine ⟨hv, ?_⟩
        change forgetCoord T v = 0
        ext i
        exact hvz i (mem_biUnion.mpr ⟨i,i.property,hrep i (hT i.property)⟩)
      · rintro ⟨hv,hvz⟩
        refine ⟨hv, ?_⟩
        intro j hj
        obtain ⟨i,hi,hij⟩ := mem_biUnion.mp hj
        have hvi : v i = 0 := congrFun (show forgetCoord T v = 0 from hvz) ⟨i,hi⟩
        exact (hy i (hT hi)).2.2.2.2 v hv hvi j (hsub _ (hT hi) hij) (mem_filter.mp hij).2
    have h1 := rank_rels (G \ T.biUnion J) p
    have h2 := rank_rels G p
    rw [hrel] at h1
    have h3 := forcingZero_rank hA hAmin hT
    have htg : T.biUnion J ⊆ G := by
      intro j hj
      obtain ⟨i,hi,hij⟩ := mem_biUnion.mp hj
      exact hsub _ (hT hi) hij
    have h4 := Finset.card_sdiff_add_card_eq_card htg
    rw [Finset.card_biUnion (fun i hi j hj hne => hd i (hT hi) j (hT hj) hne)] at h4
    change drank p G + finrank ℝ R = G.card at h2
    omega
  · intro i hi
    obtain ⟨hyi,_,_,hyn,_⟩ := hy i hi
    apply (rates_iff_rels _ _).mpr
    refine ⟨y i, (rels_delete p _).mpr ⟨hyi, fun j hj => (mem_filter.mp hj).2⟩, ?_⟩
    intro j hj
    obtain ⟨hjg,hjn⟩ := mem_sdiff.mp hj
    exact (hyn j hjg).lt_of_ne (fun he => hjn (mem_filter.mpr ⟨hjg,he.symm⟩))

open Filter Topology
section Lift
variable {U E V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma splitting_inverse (L : E →ₗ[ℝ] V) :
    ∃ T : V →ₗ[ℝ] E, ∀ e, L (T (L e)) = L e := by
  obtain ⟨A,hA⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  obtain ⟨B,hB⟩ := L.range.subtype.exists_leftInverse_of_injective L.range.ker_subtype
  refine ⟨A.comp B, fun e => ?_⟩
  have he : B (L e) = L.rangeRestrict e := DFunLike.congr_fun hB (L.rangeRestrict e)
  rw [LinearMap.comp_apply, he]
  exact congrArg Subtype.val (DFunLike.congr_fun hA (L.rangeRestrict e))

lemma lift_kernels (M : U →ₗ[ℝ] E →ₗ[ℝ] V) (x : U) :
    ∃ A : U → E →L[ℝ] E, Tendsto A (𝓝 x) (𝓝 1) ∧
      ∀ᶠ y in 𝓝 x, finrank ℝ (M x).range ≤ finrank ℝ (M y).range ∧
      (finrank ℝ (M y).range = finrank ℝ (M x).range → ∀ e, M x e = 0 → M y (A y e) = 0) := by
  obtain ⟨T,hT⟩ := splitting_inverse (M x)
  let N : U →ₗ[ℝ] Module.End ℝ E :=
    { toFun := fun y => T.comp (M y)
      map_add' := by intro a b; ext z; simp
      map_smul' := by intro a b; ext z; simp }
  let B : U →ₗ[ℝ] (E →L[ℝ] E) := LinearMap.toContinuousLinearMap.toLinearMap.comp N
  let L : U → E →L[ℝ] E := fun y => 1 + (B y - B x)
  have hc : Continuous L := continuous_const.add (B.continuous_of_finiteDimensional.sub continuous_const)
  have hL : Tendsto L (𝓝 x) (𝓝 1) := by simpa [L] using hc.tendsto x
  have hi : ContinuousAt Ring.inverse (1 : E →L[ℝ] E) :=
    NormedRing.inverse_continuousAt 1
  let A := fun y => Ring.inverse (L y)
  have ha : Tendsto A (𝓝 x) (𝓝 1) := by
    simpa [A, Function.comp_def] using hi.tendsto.comp hL
  refine ⟨A,ha,?_⟩
  filter_upwards [hL.eventually (Units.isOpen.eventually_mem (show IsUnit (1 : E →L[ℝ] E) from isUnit_one))] with y hy
  have hla : ∀ e, L y (A y e) = e := by
    intro e
    rw [← ContinuousLinearMap.mul_apply, show L y * A y = 1 from Ring.mul_inverse_cancel _ hy]
    rfl
  let F := (M x).comp (L y).toLinearMap
  have hh : (M y).ker ≤ F.ker := by
    intro e he
    change M y e = 0 at he
    change M x (e + (T (M y e) - T (M x e))) = 0
    simp [map_add, map_sub, he, hT]
  have hr : F.range = (M x).range := LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr (fun z => ⟨A y z, hla z⟩))
  have hf := F.finrank_range_add_finrank_ker
  rw [hr] at hf
  have hm := (M y).finrank_range_add_finrank_ker
  have hd := Submodule.finrank_mono hh
  refine ⟨by omega, fun he e hxe => ?_⟩
  have heq : (M y).ker = F.ker := Submodule.eq_of_le_of_finrank_le hh (by omega)
  change A y e ∈ (M y).ker
  rw [heq]
  change M x (L y (A y e)) = 0
  rwa [hla]
end Lift

lemma pos_near {U : Type} {𝓕 : Filter U} {v : U → (α → α) → ℝ}
    (hw : ∀ f ∈ G, 0 < w f) (ht : Tendsto v 𝓕 (𝓝 w)) :
    ∀ᶠ u in 𝓕, ∀ f ∈ G, 0 < v u f := by
  exact (eventually_all_finite G.finite_toSet).mpr
    (fun f hf => (tendsto_pi_nhds.mp ht f).eventually (eventually_gt_nhds (hw f hf)))

lemma rank_rates_near (G : Finset (α → α)) (p : α → ℝ) :
    ∀ᶠ q in 𝓝 p, drank p G ≤ drank q G ∧
      (drank q G = drank p G → HasRates G p → HasRates G q) := by
  obtain ⟨A,hA,hM⟩ := lift_kernels (acts G) p
  have he : ∀ᶠ q in 𝓝 p, drank p G ≤ drank q G := by
    filter_upwards [hM] with q h
    simpa [drank_acts] using h.1
  by_cases h : HasRates G p
  · obtain ⟨w, hw, hs⟩ := h
    have ht : Tendsto (fun q => A q w) (𝓝 p) (𝓝 w) :=
      ((ContinuousLinearMap.apply ℝ ((α → α) → ℝ) w).continuous.tendsto 1).comp hA
    filter_upwards [he,hM,pos_near hw ht] with q hq hm hp
    refine ⟨hq, fun he _ => ⟨A q w,hp,hm.2 ?_ _ hs⟩⟩
    simpa [drank_acts] using he
  · filter_upwards [he] with q hq
    exact ⟨hq, fun _ hg => (h hg).elim⟩

def feasible (G : Finset (α → α)) : Set (α → ℝ) := {q | mass q univ = 1 ∧ HasRates G q}

def openProfile (G : Finset (α → α)) (p : α → ℝ) : Set (α → ℝ) :=
  {q | q ∈ feasible G ∧ ∀ H, drank q H = drank p H ∧ (HasRates H p → HasRates H q)}

lemma find_profile [Nonempty α] (hG : Strong G univ) :
    ∃ p ∈ feasible G, ∀ q ∈ openProfile G p, ∀ᶠ r in 𝓝 q, r ∈ feasible G → r ∈ openProfile G p := by
  classical
  let score (q : α → ℝ) := ∑ H : Finset (α → α), drank q H
  let N := ∑ H : Finset (α → α), H.card
  let good (n : ℕ) := ∃ q ∈ feasible G, score q = n
  have hN : ∀ q, score q ≤ N := by
    intro q
    exact sum_le_sum fun H _ => by have h := rank_rels H q; omega
  obtain ⟨q0,hq0⟩ := stationary_initial hG
  obtain ⟨p,hp,hscore⟩ := Nat.findGreatest_spec (P := good) (hN q0) ⟨q0,hq0,rfl⟩
  refine ⟨p,hp,?_⟩
  intro q hq
  have hδ : ∀ᶠ r in 𝓝 q, ∀ H, drank q H ≤ drank r H ∧
      (drank r H = drank q H → HasRates H q → HasRates H r) :=
    eventually_all.mpr fun H => rank_rates_near H q
  filter_upwards [hδ] with r hr
  intro hfr
  have hsr : score r ≤ score p :=
    hscore.symm ▸ (show score r ≤ Nat.findGreatest good N from Nat.le_findGreatest (hN r) ⟨r,hfr,rfl⟩)
  have heq : score q = score p := sum_congr rfl fun H _ => (hq.2 H).1
  have hle : ∀ H ∈ univ, drank q H ≤ drank r H := fun H _ => (hr H).1
  have hrs : score q = score r := le_antisymm (sum_le_sum hle) (heq.symm ▸ hsr)
  refine ⟨hfr,fun H => ?_⟩
  have he : drank r H = drank q H := ((sum_eq_sum_iff_of_le hle).mp hrs H (mem_univ _)).symm
  exact ⟨he.trans (hq.2 H).1,fun h => (hr H).2 he ((hq.2 H).2 h)⟩

lemma lift_rates (hs : gen G w p = 0) :
    ∃ B : (α → ℝ) → (α → α) → ℝ, Tendsto B (𝓝 p) (𝓝 w) ∧
    ∀ᶠ q in 𝓝 p, drank q G = drank p G → gen G (B q) q = 0 := by
  obtain ⟨A,hA,hM⟩ := lift_kernels (acts G) p
  have ht : Tendsto (fun q => A q w) (𝓝 p) (𝓝 w) :=
    ((ContinuousLinearMap.apply ℝ ((α → α) → ℝ) w).continuous.tendsto 1).comp hA
  refine ⟨_,ht,?_⟩
  filter_upwards [hM] with q h
  exact fun hr => h.2 (by simpa [drank_acts] using hr) _ hs

lemma cone_image_alg (v : α → ℝ) (c : ℝ) (hs : gen G w (p + v) = 0) :
    gen G w (c • v) ∈ (acts G p).range := by
  rw [map_add] at hs
  have hd : gen G w v = -gen G w p := by
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans hs)
  rw [map_smul,hd]
  have h : gen G w p ∈ (acts G p).range := ⟨w,rfl⟩
  exact (acts G p).range.smul_mem _ ((acts G p).range.neg_mem h)

lemma cone_image_lim {ι : Type} {l : Filter ι} [l.NeBot]
    {u : ι → (α → α) → ℝ} {d : ι → α → ℝ}
    (hu : Tendsto u l (𝓝 w)) (ht : Tendsto d l (𝓝 v))
    (h : ∀ᶠ n in l, gen G (u n) (d n) ∈ (acts G p).range) :
    gen G w v ∈ (acts G p).range := by
  have htend : Tendsto (fun n => gen G (u n) (d n)) l (𝓝 (gen G w v)) := by
    simp_rw [gen_apply_sum]
    exact tendsto_finset_sum _ (fun f _ => (tendsto_pi_nhds.mp hu f).smul
      ((((push f).continuous_of_finiteDimensional.tendsto v).comp ht).sub ht))
  exact (acts G p).range.closed_of_finiteDimensional.mem_of_tendsto htend h

lemma tangent_image {P : Set (α → ℝ)} (hp : p ∈ P)
    (hr : ∀ q ∈ P, drank q G = drank p G)
    (hs : gen G w p = 0) (hv : v ∈ tangentConeAt ℝ P p) :
    gen G w v ∈ (acts G p).range := by
  obtain ⟨A,hA,hM⟩ := lift_rates hs
  obtain ⟨ι,l,hl,c,d,hd,hm,ht⟩ := exists_fun_of_mem_tangentConeAt hv
  have hq : Tendsto (fun n => p + d n) l (𝓝 p) := by
    simpa using (tendsto_const_nhds (x := p)).add hd
  let u := fun n => A (p + d n)
  have hu : Tendsto u l (𝓝 w) := hA.comp hq
  refine cone_image_lim hu ht ?_
  filter_upwards [hm,hq.eventually hM] with n hn hmn
  exact cone_image_alg (d n) (c n) (hmn (hr _ hn))

lemma tangent_linear {P : Set (α → ℝ)} (hp : p ∈ P)
    (hv : v ∈ tangentConeAt ℝ P p) (L : (α → ℝ) →ₗ[ℝ] ℝ)
    (hL : ∀ q ∈ P, L q = 0) : L v = 0 := by
  obtain ⟨ι,l,hl,c,d,hd,hm,ht⟩ := exists_fun_of_mem_tangentConeAt hv
  refine L.ker.closed_of_finiteDimensional.mem_of_tendsto ht ?_
  filter_upwards [hm] with n hn
  have h := hL _ hn
  rw [map_add,hL _ hp,zero_add] at h
  exact L.ker.smul_mem (c n) h

lemma gen_range {G : Finset (α → α)} (hS : Strong G univ)
    (hw : ∀ f ∈ G, 0 < w f) (hn : massL univ p = 1) :
    (gen G w).range = (massL univ).ker := by
  apply le_antisymm
  · rintro _ ⟨u,rfl⟩
    exact gen_mass_univ _ _ _
  · intro v hv
    obtain ⟨u,hu⟩ := LinearMap.surjective_of_injective
      (augGen_injective hw hS (show massL univ p ≠ 0 by rw [hn]; exact one_ne_zero)) v
    rw [augGen_apply] at hu
    have hm := congrArg (massL univ) hu
    change massL univ v = 0 at hv
    rw [map_add, gen_mass_univ, map_smul, hn, smul_eq_mul, mul_one, zero_add,hv] at hm
    rw [hm,zero_smul,add_zero] at hu
    exact ⟨u,hu⟩

lemma vary_prob (hS : Strong G univ) (hw : ∀ f ∈ G, 0 < w f)
    (hn : massL univ p = 1) (hs : gen G w p = 0) :
    ∃ r : ((α → α) → ℝ) → (α → ℝ), Tendsto r (𝓝 w) (𝓝 p) ∧
      ∀ᶠ u in 𝓝 w, (∀ f ∈ G, 0 < u f) ∧ massL univ (r u) = 1 ∧ gen G u (r u) = 0 := by
  obtain ⟨A,hA,hM⟩ := lift_kernels (flux G) w
  have hpos : ∀ᶠ u in 𝓝 w, ∀ f ∈ G, 0 < u f := pos_near hw tendsto_id
  have ht : Tendsto (fun u => A u p) (𝓝 w) (𝓝 p) :=
    ((ContinuousLinearMap.apply ℝ (α → ℝ) p).continuous.tendsto 1).comp hA
  have hm : Tendsto (fun u => massL univ (A u p)) (𝓝 w) (𝓝 1) := by
    rw [← hn]
    exact ((massL univ).continuous_of_finiteDimensional.tendsto p).comp ht
  let r := fun u => (massL univ (A u p))⁻¹ • A u p
  refine ⟨r,by simpa [r] using (hm.inv₀ one_ne_zero).smul ht,?_⟩
  filter_upwards [hpos,hM,hm.eventually (eventually_gt_nhds zero_lt_one)] with u hu hmu hnz
  have he : (flux G u).range = (flux G w).range :=
    (gen_range hS hu hn).trans (gen_range hS hw hn).symm
  have hz : gen G u (A u p) = 0 := hmu.2 (by rw [he]) _ hs
  exact ⟨hu, by simp [r, hnz.ne'], by simp [r,hz]⟩

def velocities (G : Finset (α → α)) (w : (α → α) → ℝ) (p : α → ℝ) :
    Submodule ℝ (α → ℝ) :=
  (massL univ).ker ⊓ (acts G p).range.comap (gen G w)

lemma gen_inverse_mass0 (hS : Strong G univ) (hw : ∀ f ∈ G, 0 < w f)
    (hn : massL univ p = 1) (hm : massL univ v = 0) :
    ∃ z, massL univ z = 0 ∧ gen G w z = v := by
  obtain ⟨u,hu⟩ := LinearMap.surjective_of_injective
    (augGen_injective hw hS (show massL univ p ≠ 0 by rw [hn]; exact one_ne_zero)) v
  rw [augGen_apply] at hu
  have he := congrArg (massL univ) hu
  rw [map_add, gen_mass_univ, map_smul, hn, smul_eq_mul, mul_one, zero_add,hm] at he
  rw [he,zero_smul,add_zero] at hu
  exact ⟨u,he,hu⟩

lemma dimension_velocities (hS : Strong G univ) (hw : ∀ f ∈ G, 0 < w f)
    (hn : massL univ p = 1) :
    finrank ℝ (velocities G w p) = drank p G := by
  have he : (velocities G w p).map (gen G w) = (acts G p).range := by
    apply le_antisymm
    · rintro _ ⟨v,hv,rfl⟩
      exact hv.2
    · rintro _ ⟨u,rfl⟩
      have hm : massL univ (acts G p u) = 0 := gen_mass_univ _ _ _
      obtain ⟨v,hv,he⟩ := gen_inverse_mass0 hS hw hn hm
      exact ⟨v,⟨hv,⟨u,he.symm⟩⟩,he⟩
  have hk : velocities G w p ⊓ (gen G w).ker = ⊥ := by
    exact bot_unique fun v hv => stationary_zero_mass_univ hw hS hv.2 hv.1.1
  have hd := rank_null_restrict (gen G w) (velocities G w p)
  rw [he,hk,finrank_bot,add_zero] at hd
  rw [drank_acts]
  exact hd.symm

lemma gen_slope {t : ℝ} (ht : t ≠ 0) {z : α → ℝ} {a : (α → α) → ℝ}
    (hs : gen G w p = 0) (hn : massL univ p = 1) (hz : massL univ z = 1)
    (he : gen G (w - t • a) z = 0) :
    augGen G w p (t⁻¹ • (z - p)) = gen G a z := by
  change acts G z (w - t • a) = 0 at he
  rw [map_sub,map_smul,acts_apply,acts_apply] at he
  have hzero : massL univ (t⁻¹ • (z - p)) = 0 := by
    rw [map_smul,map_sub,hz,hn,sub_self,smul_zero]
  rw [augGen_apply,hzero,zero_smul,add_zero,map_smul,map_sub,hs,sub_zero,
    sub_eq_zero.mp he,inv_smul_smul₀ ht]

lemma velocities_tangent {P : Set (α → ℝ)}
    (hS : Strong G univ) (hw : ∀ f ∈ G, 0 < w f) (hn : massL univ p = 1)
    (hs : gen G w p = 0) (hP : ∀ᶠ q in 𝓝 p, q ∈ feasible G → q ∈ P)
    (hv : v ∈ velocities G w p) : v ∈ tangentConeAt ℝ P p := by
  obtain ⟨r,hr,hnear⟩ := vary_prob hS hw hn hs
  obtain ⟨a,ha⟩ := (show gen G w v ∈ (acts G p).range from hv.2)
  change gen G a p = gen G w v at ha
  have hm : massL univ v = 0 := hv.1
  let J := augGen G w p
  have hJ : Function.Injective J := augGen_injective hw hS (by rw [hn]; exact one_ne_zero)
  obtain ⟨B,hB⟩ := J.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hJ)
  have he : ∀ x, B (J x) = x := fun x => DFunLike.congr_fun hB x
  have he' : B (gen G a p) = v := by
    rw [ha]
    simpa [J,augGen_apply,hm] using he v
  let l := 𝓝[≠] (0 : ℝ)
  let u := fun t : ℝ => w - t • a
  let z := r ∘ u
  have ht : Tendsto (fun t : ℝ => t) l (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hu : Tendsto u l (𝓝 w) := by
    simpa [u] using (tendsto_const_nhds (x := w)).sub (ht.smul (tendsto_const_nhds (x := a)))
  have hz : Tendsto z l (𝓝 p) := hr.comp hu
  have hd : Tendsto (fun t => z t - p) l (𝓝 0) := by
    simpa using hz.sub (tendsto_const_nhds (x := p))
  refine mem_tangentConeAt_of_seq l (fun t => t⁻¹) _ hd ?_ ?_
  · filter_upwards [hu.eventually hnear,hz.eventually hP] with t hr' hP'
    rw [add_sub_cancel]
    exact hP' ⟨hr'.2.1, u t, hr'.1, hr'.2.2⟩
  · have hlim : Tendsto (fun t => B (gen G a (z t))) l (𝓝 v) := by
      have h := (B.continuous_of_finiteDimensional.tendsto (gen G a p)).comp
        (((gen G a).continuous_of_finiteDimensional.tendsto p).comp hz)
      rw [he'] at h
      exact h
    refine hlim.congr' ?_
    have ht' : ∀ᶠ t in l, t ≠ 0 := self_mem_nhdsWithin
    filter_upwards [ht',hu.eventually hnear] with t ht0 hzt
    have H : J (t⁻¹ • (z t - p)) = gen G a (z t) :=
      gen_slope ht0 hs hn hzt.2.1 hzt.2.2
    exact (congrArg B H.symm).trans (he _)

def kernel0 (G : Finset (α → α)) (w : (α → α) → ℝ) : Submodule ℝ (α → ℝ) :=
  (gen G w).ker ⊓ (massL univ).ker

lemma rank_kernel0 (hn : massL univ p = 1) (hs : gen G w p = 0) :
    1 + finrank ℝ (kernel0 G w) = finrank ℝ (gen G w).ker := by
  have he : (gen G w).ker.map (massL univ) = ⊤ := by
    refine top_unique fun r _ => ⟨r • p, ?_, ?_⟩
    · exact (gen G w).ker.smul_mem r hs
    · simp [hn]
  have h := rank_null_restrict (massL univ) (gen G w).ker
  rw [he,finrank_top,finrank_self] at h
  exact h

def massLabels (c : α → α) : Module.End ℝ (α → ℝ) :=
  LinearMap.pi fun i => massL (univ.filter fun x => i = c x)

lemma dim_kernel_le (hw : ∀ f ∈ G, 0 < w f)
    {c : α → α} (hs : ∀ x, Strong G (block c x)) :
    finrank ℝ (gen G w).ker ≤ (univ.image c).card := by
  have hk : (gen G w).ker ⊓ (massLabels c).ker = ⊥ := by
    refine bot_unique fun v hv => ?_
    have h : massLabels c v = 0 := hv.2
    change v = 0
    ext x
    have hm : mass v (block c x) = 0 := congrFun h (c x)
    simpa using congrFun (stationary_zero_mass hw (hs x) hv.1 hm) x
  have hd := rank_null_restrict (massLabels c) (gen G w).ker
  rw [hk,finrank_bot,add_zero] at hd
  have he : (gen G w).ker.map (massLabels c) ≤ ratesSpace (univ.image c) := by
    rintro _ ⟨u,_,rfl⟩
    intro i hi
    have hz : (univ.filter fun x => i = c x) = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr (fun x hx =>
        hi (mem_image.mpr ⟨x,mem_univ _,(mem_filter.mp hx).2.symm⟩))
    change mass u (univ.filter fun x => i = c x) = 0
    simp [hz,mass]
  rw [← hd,← ratesSpace_rank]
  exact Submodule.finrank_mono he

lemma block_tilt_kernel (hn : massL univ p = 1) (hs : gen G w p = 0)
    {c : α → α} (hk : ∀ f ∈ G, ∀ x, c (f x) = c x) (x : α) :
    clip (block c x) p - mass p (block c x) • p ∈ kernel0 G w := by
  have hX : ∀ f ∈ G, ∀ y, f y ∈ block c x ↔ y ∈ block c x :=
    fun f hf y => by simp [hk f hf y]
  refine ⟨?_,?_⟩
  · change gen G w (clip (block c x) p - mass p (block c x) • p) = 0
    rw [map_sub, map_smul, ← clip_gen_eq_gen_clip hX, hs]
    simp
  · change massL univ (clip (block c x) p - mass p (block c x) • p) = 0
    rw [map_sub, map_smul, massL_clip_univ,hn]
    simp [massL_def]

lemma axis_tangent {P : Set (α → ℝ)} {H : Finset (α → α)}
    (hS : Strong G univ) (hp : p ∈ P) (hP : ∀ᶠ q in 𝓝 p, q ∈ feasible G → q ∈ P)
    (hf : p ∈ feasible G) (hr : ∀ q ∈ P, drank q H = drank p H)
    (hs : HasRates H p) {c : α → α} (hk : ∀ f ∈ H, ∀ x, c (f x) = c x)
    (hc : ∀ x, Strong H (block c x))
    (j : ℕ) (hj : drank p H + j = drank p G + 1) :
    j ≤ (univ.image c).card ∧ (j = (univ.image c).card →
      ∀ x, clip (block c x) p - mass p (block c x) • p ∈ tangentConeAt ℝ P p) := by
  obtain ⟨hn,w,hw,hstat⟩ := hf
  obtain ⟨u,hu,hu'⟩ := hs
  let W := velocities G w p
  let K := W ⊓ (gen H u).ker
  have hd : finrank ℝ W = drank p G := dimension_velocities hS hw hn
  have ht : ∀ v ∈ W, v ∈ tangentConeAt ℝ P p :=
    fun v hv => velocities_tangent hS hw hn hstat hP hv
  have hmap : W.map (gen H u) ≤ (acts H p).range := by
    rintro _ ⟨v,hv,rfl⟩
    exact tangent_image hp hr hu' (ht v hv)
  have he : finrank ℝ (W.map (gen H u)) ≤ drank p H := by
    rw [drank_acts]
    exact Submodule.finrank_mono hmap
  have hrw : finrank ℝ (W.map (gen H u)) + finrank ℝ K = finrank ℝ W :=
    rank_null_restrict _ _
  have hle : K ≤ kernel0 H u := fun v hv => ⟨hv.2,hv.1.1⟩
  have hkr := Submodule.finrank_mono hle
  have h0 := rank_kernel0 hn hu'
  have h1 := dim_kernel_le hu hc
  refine ⟨by omega,fun heq x => ?_⟩
  have heK : K = kernel0 H u := Submodule.eq_of_le_of_finrank_le hle (by omega)
  have hmem : clip (block c x) p - mass p (block c x) • p ∈ K :=
    heK.symm ▸ block_tilt_kernel hn hu' hk x
  exact ht _ hmem.1

lemma feasible_positive (hS : Strong G univ) (hp : p ∈ feasible G) : ∀ x, 0 < p x := by
  obtain ⟨hn,w,hw,hs⟩ := hp
  exact stationary_positive hw hS hs hn

theorem stationary_exists {F : Finset (α → α)} [Nonempty α]
    (hF : Strong F univ) : Nonempty (Stationary F) := by
  classical
  obtain ⟨p,hp,hnear⟩ := find_profile hF
  let P := openProfile F p
  have hpP : p ∈ P := ⟨hp,fun H => ⟨rfl,id⟩⟩
  have hpos : ∀ q ∈ P, ∀ x, 0 < q x := fun q hq => feasible_positive hF hq.1
  obtain ⟨A⟩ := stationary_faces hp.2
  have hex : ∀ i, ∃ c : α → α, i ∈ A.A →
      (∀ f ∈ F \ A.J i, ∀ x, c (f x) = c x) ∧ ∀ x, Strong (F \ A.J i) (block c x) := by
    intro i
    by_cases hi : i ∈ A.A
    · obtain ⟨c,hc⟩ := stationary_blocks (hpos p hpP) (A.axis i hi)
      exact ⟨c,fun _ => hc⟩
    · exact ⟨id,fun h => (hi h).elim⟩
  choose c hc using hex
  have hrates : ∀ i ∈ A.A, ∀ q ∈ P, HasRates (F \ A.J i) q :=
    fun i hi q hq => (hq.2 _).2 (A.axis _ hi)
  have ht : ∀ i ∈ A.A, ∀ q ∈ P, (A.J i).card ≤ (univ.image (c i)).card ∧
      ((A.J i).card = (univ.image (c i)).card → ∀ x,
        clip (block (c i) x) q - mass q (block (c i) x) • q ∈ tangentConeAt ℝ P q) := by
    intro i hi q hq
    have hr : ∀ r ∈ P, drank r (F \ A.J i) = drank q (F \ A.J i) :=
      fun r hr => (hr.2 _).1.trans (hq.2 _).1.symm
    have he : drank q (F \ A.J i) + (A.J i).card = drank q F + 1 := by
      rw [(hq.2 _).1,(hq.2 F).1]
      simpa using A.rank {i} (singleton_subset_iff.mpr hi)
    exact axis_tangent hF hq (hnear _ hq) hq.1 hr (hrates i hi q hq)
      (hc i hi).1 (hc i hi).2 _ he
  refine ⟨⟨P,p,hpP,hpos,fun q hq => hq.1.1,fun q hq => hq.1.2,A.A,A.J,c,
    A.sub,A.rep,A.disj,A.total,A.rank,fun i hi => (hc i hi).1,
    fun i hi => (hc i hi).2,hrates,fun i hi => (ht i hi p hpP).1,
    fun i hi heq x q hq => (ht i hi q hq).2 heq x,?_⟩⟩
  intro i hi heq x q hq l hl
  have hd := tangent_linear hq ((ht i hi q hq).2 heq x) l hl
  simpa [map_sub,map_smul,hl q hq] using hd

end
end DFA
end

section
namespace DFA
open Finset Module
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α] {G : Finset (α → α)}
   {w : (α → α) → ℝ} {p v : α → ℝ} {c : α → α} {U : Submodule ℝ (α → ℝ)}

def invCols (G : Finset (α → α)) (U : Submodule ℝ (α → ℝ)) : Prop :=
  ∀ f ∈ G, ∀ u ∈ U, pull f u ∈ U

def avoidsPos (U : Submodule ℝ (α → ℝ)) : Prop :=
  ∀ u ∈ U, ∃ x, u x ≤ 0

def lap (G : Finset (α → α)) (w : (α → α) → ℝ) : Module.End ℝ (α → ℝ) :=
  ∑ f ∈ G, w f • (pull f - LinearMap.id)

lemma lap_eval (G : Finset (α → α)) (w : (α → α) → ℝ) (u : α → ℝ) (x : α) :
    lap G w u x = ∑ f ∈ G, w f * (u (f x) - u x) := by
  simp [lap, LinearMap.sum_apply, Finset.sum_apply]

lemma lap_mem (h : invCols G U) (hu : v ∈ U) (w : (α → α) → ℝ) : lap G w v ∈ U := by
  simp only [lap, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply]
  exact U.sum_mem fun f hf => U.smul_mem _ (U.sub_mem (h f hf v hu) hu)

lemma pair_push (p u : α → ℝ) (f : α → α) : push f p ⬝ᵥ u = p ⬝ᵥ pull f u := by
  simp only [dotProduct, push_apply, sum_mul]
  rw [sum_comm]
  simp [ite_mul]

lemma pair_gen (p u : α → ℝ) (G : Finset (α → α)) (w : (α → α) → ℝ) :
    gen G w p ⬝ᵥ u = p ⬝ᵥ lap G w u := by
  simp only [gen, lap, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.id_apply, sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul,
    sub_dotProduct, dotProduct_sub, pair_push]

lemma block_self (c : α → α) (x : α) : x ∈ block c x := mem_block.mpr rfl

lemma block_same {x y : α} (e : c x = c y) : block c x = block c y := by
  ext i
  simp [e]

lemma keep_block (h : ∀ f ∈ G, ∀ x, c (f x) = c x) (x : α) :
    ∀ f ∈ G, ∀ y, f y ∈ block c x ↔ y ∈ block c x := by
  intro f hf y
  simp [h f hf]

lemma lap_kernel (hw : ∀ f ∈ G, 0 < w f) (h : ∀ f ∈ G, ∀ x, c (f x) = c x)
    (hs : ∀ x, Strong G (block c x)) (hv : lap G w v = 0) :
    ∀ x y, c x = c y → v x = v y := by
  intro x y he
  obtain ⟨z,hz,hmax⟩ := Finset.exists_max_image (block c x) v ⟨x,block_self c x⟩
  have hh : ∀ a ∈ block c x, v a = v z := by
    refine hs x (fun a => v a = v z) ⟨z,hz,rfl⟩ ?_
    intro f hf a ha e
    have le (g) (hg : g ∈ G) : w g * (v (g a) - v a) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hw g hg).le
        (sub_nonpos.mpr ((hmax _ ((keep_block h x g hg a).mpr ha)).trans_eq e.symm))
    have ev := congrFun hv a
    rw [lap_eval, Pi.zero_apply] at ev
    have hfa := (Finset.sum_eq_zero_iff_of_nonpos le).mp ev f hf
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hfa).resolve_left (hw f hf).ne')).trans e
  exact (hh x (block_self c x)).trans (hh y (mem_block.mpr he)).symm

def avg (p : α → ℝ) (c : α → α) (u : α → ℝ) (x : α) : ℝ :=
  (clip (block c x) p ⬝ᵥ u) / mass p (block c x)

lemma mass_pos_on {X : Finset α} (hp : ∀ x, 0 < p x) (hx : X.Nonempty) :
    0 < mass p X := Finset.sum_pos (fun x _ => hp x) hx

lemma pair_clip (X : Finset α) (p u : α → ℝ) :
    clip X p ⬝ᵥ u = ∑ i ∈ X, p i * u i := by
  simp [dotProduct, ite_mul]

lemma avg_eq (hp : ∀ x, 0 < p x) (hc : ∀ x y, c x = c y → v x = v y) :
    avg p c v = v := by
  funext x
  have hpos := mass_pos_on hp (show (block c x).Nonempty from ⟨x,block_self c x⟩)
  rw [avg, div_eq_iff hpos.ne', mul_comm, pair_clip, mass, Finset.sum_mul]
  exact sum_congr rfl fun y hy => by rw [hc _ _ (mem_block.mp hy)]

lemma avg_lap (hstat : gen G w p = 0) (h : ∀ f ∈ G, ∀ x, c (f x) = c x)
    (u : α → ℝ) (x : α) : clip (block c x) p ⬝ᵥ lap G w u = 0 := by
  rw [← pair_gen, ← clip_gen_eq_gen_clip (keep_block h x), hstat, map_zero, zero_dotProduct]

lemma surj_on_cols (A : Module.End ℝ (α → ℝ)) (T : Submodule ℝ (α → ℝ))
    (hm : ∀ u ∈ T, A u ∈ T) (hk : ∀ u ∈ T, A u = 0 → u = 0)
    (u : α → ℝ) (hu : u ∈ T) : ∃ v ∈ T, A v = u := by
  let L : Module.End ℝ T := A.restrict hm
  have hi : Function.Injective L := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro v hv
    exact Subtype.ext (hk _ v.property (congrArg Subtype.val hv))
  obtain ⟨v,hv⟩ := LinearMap.injective_iff_surjective.mp hi (⟨u,hu⟩ : T)
  exact ⟨v,v.property,congrArg Subtype.val hv⟩

lemma avg_mem (hp : ∀ x, 0 < p x) (hr : HasRates G p) (h : ∀ f ∈ G, ∀ x, c (f x) = c x)
    (hs : ∀ x, Strong G (block c x)) (hU : invCols G U) (hv : v ∈ U) :
    avg p c v ∈ U := by
  obtain ⟨w,hw,hstat⟩ := hr
  let T := U.map (lap G w)
  have ht : T ≤ U := by
    rintro u ⟨z,hz,rfl⟩
    exact lap_mem hU hz w
  have hm : ∀ u ∈ T, lap G w u ∈ T := fun u hu => ⟨u,ht hu,rfl⟩
  have hk : ∀ u ∈ T, lap G w u = 0 → u = 0 := by
    rintro u ⟨z,hz,rfl⟩ he
    rw [← avg_eq hp (lap_kernel hw h hs he)]
    funext x
    rw [avg, avg_lap hstat h, zero_div, Pi.zero_apply]
  obtain ⟨a,ha,he⟩ := surj_on_cols _ T hm hk (lap G w v) ⟨v,hv,rfl⟩
  have hker : lap G w (v-a) = 0 := by rw [map_sub,he,sub_self]
  have hae : avg p c v = v - a := by
    have eq := avg_eq hp (lap_kernel hw h hs hker)
    refine Eq.trans ?_ eq
    obtain ⟨z,_,e⟩ := ha
    funext x
    rw [avg, avg, dotProduct_sub, ← e, avg_lap hstat h, sub_zero]
  rw [hae]
  exact U.sub_mem hv (ht ha)

lemma avg_const (p u : α → ℝ) (c : α → α) {x y : α} (e : c x = c y) :
    avg p c u x = avg p c u y := by
  rw [avg, avg, block_same e]

lemma avoidsPos.const_zero (ha : avoidsPos U) (hv : v ∈ U)
    (hh : ∀ x y, v x = v y) : v = 0 := by
  obtain ⟨x,hx⟩ := ha _ hv
  obtain ⟨y,hy⟩ := ha _ (U.neg_mem hv)
  funext z
  exact le_antisymm ((hh z x).trans_le hx) ((neg_nonpos.mp hy).trans_eq (hh y z))

lemma strong_mean (hp : ∀ x, 0 < p x) (hr : HasRates G p) (hs : Strong G univ)
    (hU : invCols G U) (ha : avoidsPos U) (hv : v ∈ U) : p ⬝ᵥ v = 0 := by
  obtain ⟨i,_⟩ := ha _ hv
  let c : α → α := fun _ => i
  have hX (x : α) : block c x = univ := by ext; simp [c]
  have hm := avg_mem (c := c) hp hr (fun _ _ _ => rfl) (fun x => by rw [hX]; exact hs) hU hv
  have he := congrFun (ha.const_zero hm (fun x y => avg_const _ _ _ rfl)) i
  have hpos := mass_pos_on hp (show (univ : Finset α).Nonempty from ⟨i,mem_univ i⟩)
  rw [avg, hX, Pi.zero_apply, div_eq_iff hpos.ne', zero_mul, pair_clip] at he
  exact he

end
end DFA
end

section
namespace DFA
open Finset Module Filter Topology
noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α] {F G : Finset (α → α)}
   {w : (α → α) → ℝ} {p v : α → ℝ} {c : α → α} {U : Submodule ℝ (α → ℝ)}

lemma pair_clip_cont (X : Finset α) (u : α → ℝ) :
    Continuous (fun p : α → ℝ => clip X p ⬝ᵥ u) := by
  simp only [pair_clip]
  exact continuous_finsetSum _ (fun i _ => (continuous_apply i).mul continuous_const)

lemma mass_cont (X : Finset α) :
    Continuous (fun p : α → ℝ => mass p X) := by
  exact continuous_finsetSum _ (fun i _ => continuous_apply i)

lemma avg_deriv_mem {P : Set (α → ℝ)} {z : α → ℝ}
    (hp : ∀ x, 0 < p x) (ht : z ∈ tangentConeAt ℝ P p)
    (hu : ∀ r ∈ P, avg r c v ∈ U) (hv : ∀ x, clip (block c x) p ⬝ᵥ v = 0) :
    (fun x => (clip (block c x) z ⬝ᵥ v) / mass p (block c x)) ∈ U := by
  obtain ⟨ι,l,hl,a,d,hd,hm,hz⟩ := exists_fun_of_mem_tangentConeAt ht
  have hadd : Tendsto (fun n => p + d n) l (𝓝 p) := by
    simpa using (tendsto_const_nhds (x := p)).add hd
  refine U.closed_of_finiteDimensional.mem_of_tendsto
    (b := l) (f := fun n => a n • avg (p + d n) c v) (tendsto_pi_nhds.mpr ?_) ?_
  · intro x
    have hh := ((pair_clip_cont (block c x) v).continuousAt.tendsto.comp hz).div
      ((mass_cont (block c x)).continuousAt.tendsto.comp hadd)
      (mass_pos_on hp (show (block c x).Nonempty from ⟨x,block_self c x⟩)).ne'
    simpa only [Function.comp_def, avg, Pi.smul_apply, map_add, map_smul,
      add_dotProduct, hv, zero_add, smul_dotProduct, smul_eq_mul, ← mul_div_assoc] using! hh
  · exact hm.mono fun n hn => U.smul_mem _ (hu _ hn)

lemma avoidsPos.hit_zero {X : Finset α} (ha : avoidsPos U) (hi : invCols G U)
    (hh : hits G X) :
    ∃ x ∈ X, ∀ u ∈ U, (∀ y, 0 ≤ u y) → u x = 0 := by
  classical
  let P (x : α) := ∀ u ∈ U, (∀ y, 0 ≤ u y) → u x = 0
  refine hh P ?_ ?_
  · by_contra hn
    have hex (x : α) : ∃ v ∈ U, (∀ y, 0 ≤ v y) ∧ v x ≠ 0 := by
      by_contra! h
      exact hn ⟨x, fun u hu hnn => h u hu hnn⟩
    choose z hz hnn hne using hex
    obtain ⟨x,hx⟩ := ha _ (U.sum_mem (t := univ) (f := z) (fun i _ => hz i))
    rw [Finset.sum_apply] at hx
    exact (not_lt.mpr hx) (Finset.sum_pos' (fun i _ => hnn i x)
      ⟨x,mem_univ _,lt_of_le_of_ne (hnn x x) (hne x).symm⟩)
  · intro f hf x hx u hu hnn
    exact hx _ (hi f hf _ hu) (fun y => hnn (f y))

lemma nested_centered {P : Set (α → ℝ)} {X : Finset α} {x : α}
    (hp : ∀ y, 0 < p y)
    (ht : clip X p - mass p X • p ∈ tangentConeAt ℝ P p)
    (ha : avoidsPos U) (hi : invCols G U)
    (hh : hits G (block c x)) (hX : X ⊆ block c x)
    (hu : ∀ r ∈ P, avg r c v ∈ U) (hv : ∀ y, clip (block c y) p ⬝ᵥ v = 0) :
    clip X p ⬝ᵥ v = 0 := by
  let z := clip X p - mass p X • p
  let d (y : α) := (clip (block c y) z ⬝ᵥ v) / mass p (block c y)
  have hd : d ∈ U := avg_deriv_mem hp ht hu hv
  have he (y : α) : d y = if y ∈ block c x then
      (clip X p ⬝ᵥ v) / mass p (block c x) else 0 := by
    have eq (a : α) : clip (block c a) z ⬝ᵥ v = clip (block c a) (clip X p) ⬝ᵥ v := by
      simp only [z, map_sub, map_smul, sub_dotProduct, smul_dotProduct, hv, smul_zero, sub_zero]
    unfold d
    rw [eq]
    by_cases h : y ∈ block c x
    · have hcl : clip (block c x) (clip X p) = clip X p := by
        funext a
        by_cases ha' : a ∈ X
        · rw [clip_apply, if_pos (hX ha')]
        · simp [ha']
      rw [if_pos h, ← block_same (mem_block.mp h), hcl]
    · have hcl : clip (block c y) (clip X p) = 0 := by
        funext a
        by_cases ha' : a ∈ X
        · have hh' : a ∉ block c y := fun hya =>
            h (mem_block.mpr ((mem_block.mp (hX ha')).trans (mem_block.mp hya).symm))
          rw [clip_apply, if_neg hh', Pi.zero_apply]
        · simp [ha']
      rw [if_neg h,hcl,zero_dotProduct,zero_div]
  obtain ⟨y,hy,hy0⟩ := ha.hit_zero hi hh
  have hy' := hy0 _ (U.smul_mem (d y) hd) (by
    intro a
    simp only [Pi.smul_apply, smul_eq_mul, he a, he y, if_pos hy]
    split
    · exact mul_self_nonneg _
    · simp)
  have he0 : d y = 0 := mul_self_eq_zero.mp hy'
  rw [he y, if_pos hy, div_eq_iff (mass_pos_on hp ⟨x,block_self c x⟩).ne', zero_mul] at he0
  exact he0

def avgMap (p : α → ℝ) (c : α → α) : Module.End ℝ (α → ℝ) where
  toFun := avg p c
  map_add' u v := by
    funext x
    simp only [avg, Pi.add_apply, dotProduct_add, add_div]
  map_smul' a u := by
    funext x
    simp only [avg, Pi.smul_apply, RingHom.id_apply, dotProduct_smul,
      smul_eq_mul, mul_div_assoc]

lemma avgMap_eq (p : α → ℝ) (c : α → α) (u : α → ℝ) :
    avgMap p c u = avg p c u := rfl

lemma avg_zero_iff (hp : ∀ a, 0 < p a) (x : α) :
    avg p c v x = 0 ↔ clip (block c x) p ⬝ᵥ v = 0 := by
  rw [avg, div_eq_iff (mass_pos_on hp ⟨x,block_self c x⟩).ne', zero_mul]

lemma avg_max {x : α} (hp : ∀ a, 0 < p a)
    (hh : hits G (block c x)) (hconst : ∀ a b, c a = c b → v a = v b)
    (hzero : avg p c (lap G 1 v) = 0) : ∀ y, v y ≤ v x := by
  obtain ⟨m,_,hmax⟩ := Finset.exists_max_image (univ : Finset α) v ⟨x,mem_univ _⟩
  have prop : ∀ f ∈ G, ∀ y, v y = v m → v (f y) = v m := by
    intro f hf y hy
    have hh' := (avg_zero_iff (v := lap G 1 v) (c := c) hp y).mp (congrFun hzero y)
    rw [pair_clip] at hh'
    have hle (b : α) (hb : b ∈ block c y) (g : α → α) (_ : g ∈ G) :
        (1 : (α → α) → ℝ) g * (v (g b) - v b) ≤ 0 := by
      rw [Pi.one_apply, one_mul, ← hconst y b (mem_block.mp hb), hy]
      exact sub_nonpos.mpr (hmax _ (mem_univ _))
    have hle' (b : α) (hb : b ∈ block c y) : p b * lap G 1 v b ≤ 0 := by
      rw [lap_eval]
      exact mul_nonpos_of_nonneg_of_nonpos (hp b).le (sum_nonpos (hle b hb))
    have hy' := (sum_eq_zero_iff_of_nonpos hle').mp hh' y (block_self c y)
    have hye := (mul_eq_zero.mp hy').resolve_left (hp y).ne'
    rw [lap_eval] at hye
    have e := (sum_eq_zero_iff_of_nonpos (hle y (block_self c y))).mp hye f hf
    rw [Pi.one_apply, one_mul, sub_eq_zero] at e
    exact e.trans hy
  obtain ⟨z,hz,he⟩ := hh (fun y => v y = v m) ⟨m,rfl⟩ prop
  exact fun y => (hmax y (mem_univ _)).trans_eq ((hconst x z (mem_block.mp hz)).trans he).symm

lemma avg_unique {x : α} (hp : ∀ a, 0 < p a)
    (hh : hits G (block c x)) (hconst : ∀ a b, c a = c b → v a = v b)
    (hzero : avg p c (lap G 1 v) = 0) : ∀ a b, v a = v b := by
  have hz : avg p c (lap G 1 (-v)) = 0 := by
    rw [← avgMap_eq, map_neg, map_neg, avgMap_eq,hzero,neg_zero]
  have hc : ∀ a b, c a = c b → (-v) a = (-v) b := fun a b e => congrArg Neg.neg (hconst _ _ e)
  have he (y : α) : v y = v x :=
    le_antisymm (avg_max hp hh hconst hzero y) (neg_le_neg_iff.mp (avg_max hp hh hc hz y))
  exact fun a b => (he a).trans (he b).symm

lemma avg_sub_centered (hp : ∀ a, 0 < p a) (c : α → α) (u : α → ℝ) (x : α) :
    clip (block c x) p ⬝ᵥ (u - avg p c u) = 0 := by
  apply (avg_zero_iff hp x).mp
  rw [← avgMap_eq, map_sub, avgMap_eq, avgMap_eq,
    avg_eq hp (fun _ _ h => avg_const _ _ _ h), sub_self, Pi.zero_apply]

lemma avg_private {P : Set (α → ℝ)} {X : Finset α} {x : α}
    (hp : ∀ y, 0 < p y) (hmem : p ∈ P)
    (ht : clip X p - mass p X • p ∈ tangentConeAt ℝ P p)
    (ha : avoidsPos U) (hi : invCols G U)
    (hh : hits G (block c x)) (hX : X ⊆ block c x) (hX' : X.Nonempty)
    (hk : ∀ f ∈ G, ∀ y ∈ X, c (f y) = c x)
    (hu : ∀ r ∈ P, ∀ u ∈ U, avg r c u ∈ U)
    (hv : v ∈ U) : clip (block c x) p ⬝ᵥ v = 0 := by
  let T := U.map (avgMap p c)
  have htU : T ≤ U := by
    rintro u ⟨z,hz,rfl⟩
    exact hu p hmem _ hz
  have hc : ∀ u ∈ T, ∀ a b, c a = c b → u a = u b := by
    rintro u ⟨z,_,rfl⟩
    exact fun a b e => avg_const p z c e
  let L := (avgMap p c).comp (lap G 1)
  have hm : ∀ u ∈ T, L u ∈ T := fun u he => ⟨_,lap_mem hi (htU he) 1,rfl⟩
  have hinj : ∀ u ∈ T, L u = 0 → u = 0 := fun u he eq =>
    ha.const_zero (htU he) (avg_unique hp hh (hc _ he) eq)
  obtain ⟨b,hb,he⟩ := surj_on_cols L T hm hinj (avgMap p c v) ⟨v,hv,rfl⟩
  let l := lap G 1 b
  have hl : l ∈ U := lap_mem hi (htU hb) 1
  have eq : avg p c l = avg p c v := he
  have hd := nested_centered hp ht ha hi hh hX
    (fun r hr => hu r hr _ (U.sub_mem hl (hu p hmem _ hl))) (avg_sub_centered hp c l)
  have hly (y : α) (hy : y ∈ X) : l y = 0 := by
    rw [show l = lap G 1 b from rfl, lap_eval]
    exact sum_eq_zero fun f hf => by
      rw [hc _ hb (f y) y ((hk f hf y hy).trans (mem_block.mp (hX hy))),
        sub_self,mul_zero]
  have hval : clip X p ⬝ᵥ (l - avg p c l) = mass p X * (0 - avg p c v x) := by
    rw [pair_clip, mass, sum_mul]
    refine sum_congr rfl ?_
    intro y hy
    rw [Pi.sub_apply,hly y hy,eq,avg_const p v c (mem_block.mp (hX hy)).symm]
  rw [hval] at hd
  apply (avg_zero_iff hp x).mp
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left (mass_pos_on hp hX').ne')).symm

lemma Stationary.private_mean (s : Stationary F) {i j g : α → α} {x : α}
    (hi : i ∈ s.A) (hj : j ∈ s.A) (hne : i ≠ j)
    (hj' : (s.J j).card = (univ.image (s.c j)).card)
    (hx : block (s.c j) x ⊆ block (s.c i) x) (hg : g ∈ s.J i)
    (hh : hits (F.erase g) (block (s.c i) x))
    (hU : invCols (F.erase g) U) (ha : avoidsPos U)
    (hp : p ∈ s.P) (hv : v ∈ U) :
    clip (block (s.c i) x) p ⬝ᵥ v = 0 := by
  have hiU : invCols (F \ s.J i) U := by
    intro f hf
    obtain ⟨hfF,hfj⟩ := mem_sdiff.mp hf
    exact hU _ (mem_erase.mpr ⟨fun h => hfj (h ▸ hg),hfF⟩)
  refine avg_private (s.pos p hp) hp (s.tangent j hj hj' x p hp) ha hU hh hx
    ⟨x,block_self _ _⟩ ?_ ?_ hv
  · intro f hf y hy
    have hF := mem_of_mem_erase hf
    by_cases h : f ∈ s.J i
    · have hfj := mem_sdiff.mpr ⟨hF, Finset.disjoint_left.mp (s.disj i hi j hj hne) h⟩
      exact (mem_block.mp (hx ((keep_block (s.keep j hj) x f hfj y).mpr hy))).symm
    · exact (s.keep i hi f (mem_sdiff.mpr ⟨hF,h⟩) y).trans (mem_block.mp (hx hy)).symm
  · intro r hr u hu
    exact avg_mem (s.pos r hr) (s.axis i hi r hr) (s.keep i hi) (s.strong i hi) hiU hu

end
end DFA
end

section
open Finset
namespace DFA

variable {α β ι : Type} [DecidableEq α] [DecidableEq β] [DecidableEq ι] [Fintype ι]

def profile (c : ι → α → β) (I : Finset ι) (x : α) : ι → Option β :=
  fun i => if i ∈ I then some (c i x) else none

def tupleCount (c : ι → α → β) (I : Finset ι) (X : Finset α) : ℕ :=
  (X.image (profile c I)).card

def axisExcess (c : ι → α → β) (I : Finset ι) (X : Finset α) (i : ι) : ℕ :=
  tupleCount c I X - tupleCount c (I.erase i) X

def singleChange (c : ι → α → β) (I : Finset ι) (x y : α) : Prop :=
  ∀ i ∈ I, c i x ≠ c i y → ∀ j ∈ I, j ≠ i → c j x = c j y

def tupleConnected [Fintype α] (c : ι → α → β) (I : Finset ι) : Prop :=
  ∀ X : Finset α, X.Nonempty → X ≠ univ → ∃ x ∈ X, ∃ y ∉ X, singleChange c I x y

variable {c : ι → α → β} {I J R : Finset ι} {x y : α} {i : ι}

lemma profile_eq_iff :
    profile c I x = profile c I y ↔ ∀ i ∈ I, c i x = c i y := by
  constructor
  · intro h i hi
    simpa [profile, hi] using congrFun h i
  · intro h
    funext j
    by_cases hj : j ∈ I
    · simp [profile, hj, h j hj]
    · simp [profile, hj]

lemma profile_mono (h : J ⊆ I) (e : profile c I x = profile c I y) :
    profile c J x = profile c J y :=
  profile_eq_iff.mpr fun j hj => profile_eq_iff.mp e j (h hj)

lemma profile_erase_eq (h : singleChange c I x y)
    (hi : i ∈ I) (hx : c i x ≠ c i y) :
    profile c (I.erase i) x = profile c (I.erase i) y := by
  apply profile_eq_iff.mpr
  intro j hj
  exact h i hi hx j (mem_erase.mp hj).2 (mem_erase.mp hj).1

lemma tupleCount_mono (c : ι → α → β) (h : J ⊆ I) (X : Finset α) :
    tupleCount c J X ≤ tupleCount c I X := by
  let g : (ι → Option β) → ι → Option β :=
    fun p i => if i ∈ J then p i else none
  have hg : g ∘ profile c I = profile c J := by
    funext a i
    by_cases hi : i ∈ J
    · simp [g, profile, hi, h hi]
    · simp [g, profile, hi]
  unfold tupleCount
  rw [← hg, ← image_image]
  exact card_image_le

lemma tupleCount_insert (c : ι → α → β) (I : Finset ι) (X : Finset α) (y : α) :
    tupleCount c I (insert y X) = tupleCount c I X +
      if profile c I y ∈ X.image (profile c I) then 0 else 1 := by
  unfold tupleCount
  rw [image_insert]
  split
  · rename_i h
    simp [h]
  · rename_i h
    exact card_insert_of_notMem h

lemma axisExcess_insert (c : ι → α → β) (I : Finset ι) (X : Finset α) (y : α) (i : ι) :
    axisExcess c I X i ≤ axisExcess c I (insert y X) i := by
  unfold axisExcess
  rw [tupleCount_insert, tupleCount_insert]
  split
  · rename_i h
    obtain ⟨a, ha, e⟩ := mem_image.mp h
    have h' : profile c (I.erase i) y ∈ X.image (profile c (I.erase i)) :=
      mem_image.mpr ⟨a, ha, profile_mono (erase_subset _ _) e⟩
    simp [h']
  · split <;> omega

lemma tupleConnected.mono [Fintype α] (h : tupleConnected c I) (hJ : J ⊆ I) :
    tupleConnected c J := by
  intro X hx hn
  obtain ⟨a, ha, b, hb, hab⟩ := h X hx hn
  exact ⟨a, ha, b, hb, fun i hi e j hj => hab i (hJ hi) e j (hJ hj)⟩

lemma tupleConnected.grow [Fintype α] (h : tupleConnected c I) (P : Finset α → Prop)
    (base : ∃ X : Finset α, X.Nonempty ∧ P X)
    (step : ∀ X, P X → ∀ x ∈ X, ∀ y ∉ X, singleChange c I x y → P (insert y X)) :
    P univ := by
  classical
  let D := univ.filter (fun X : Finset α => X.Nonempty ∧ P X)
  have hd : D.Nonempty := by
    obtain ⟨X, hx⟩ := base
    exact ⟨X, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
  obtain ⟨X, hX, hmax⟩ := exists_max_image D card hd
  obtain ⟨hx, hpx⟩ := (mem_filter.mp hX).2
  by_cases hu : X = univ
  · exact hu ▸ hpx
  obtain ⟨a, ha, b, hb, hab⟩ := h X hx hu
  have hm := hmax (insert b X)
    (mem_filter.mpr ⟨mem_univ _, insert_nonempty _ _, step X hpx a ha b hb hab⟩)
  rw [card_insert_of_notMem hb] at hm
  omega

lemma tupleConnected.increment [Fintype α] (h : tupleConnected c I)
    (sub : R ⊆ I) {X : Finset α} (hne : X.Nonempty) :
    tupleCount c R univ + ∑ j ∈ R, axisExcess c I X j ≤
      tupleCount c R X + ∑ j ∈ R, axisExcess c I univ j := by
  refine h.grow (fun Y => tupleCount c R Y + ∑ j ∈ R, axisExcess c I X j ≤
    tupleCount c R X + ∑ j ∈ R, axisExcess c I Y j) ⟨X, hne, le_rfl⟩ ?_
  intro Y hp a ha b _ hab
  rw [tupleCount_insert]
  split
  · have hm : (∑ j ∈ R, axisExcess c I Y j) ≤ ∑ j ∈ R, axisExcess c I (insert b Y) j :=
      sum_le_sum fun j _ => axisExcess_insert c I Y b j
    omega
  · rename_i hnew
    have hne' : profile c R a ≠ profile c R b := by
      exact fun he => hnew (mem_image.mpr ⟨a, ha, he⟩)
    have hdiff : ∃ j ∈ R, c j a ≠ c j b := by
      by_contra! hsame
      exact hne' (profile_eq_iff.mpr hsame)
    obtain ⟨j, hj, hj'⟩ := hdiff
    have hone : axisExcess c I (insert b Y) j = axisExcess c I Y j + 1 := by
      have hbig : profile c I b ∉ Y.image (profile c I) := by
        intro hz
        obtain ⟨z, hz', hzz⟩ := mem_image.mp hz
        exact hnew (mem_image.mpr ⟨z, hz', profile_mono sub hzz⟩)
      have hsmall : profile c (I.erase j) b ∈ Y.image (profile c (I.erase j)) :=
        mem_image.mpr ⟨a, ha, profile_erase_eq hab (sub hj) hj'⟩
      have hle := tupleCount_mono c (erase_subset j I) Y
      unfold axisExcess
      rw [tupleCount_insert, tupleCount_insert, if_neg hbig, if_pos hsmall]
      omega
    have hm : (∑ l ∈ R.erase j, axisExcess c I Y l) ≤
        ∑ l ∈ R.erase j, axisExcess c I (insert b Y) l :=
      sum_le_sum fun l _ => axisExcess_insert c I Y b l
    rw [← sum_erase_add R (axisExcess c I Y) hj] at hp
    rw [← sum_erase_add R (axisExcess c I (insert b Y)) hj, hone]
    omega

lemma tupleConnected.upper [Fintype α] [Nonempty α] (h : tupleConnected c I)
    (sub : R ⊆ I) :
    tupleCount c R univ ≤ 1 + ∑ j ∈ R, axisExcess c I univ j := by
  obtain ⟨a⟩ := (inferInstance : Nonempty α)
  simpa [axisExcess, tupleCount] using h.increment sub (singleton_nonempty a)

lemma tupleCount_singleton (c : ι → α → β) (i : ι) (X : Finset α) :
    tupleCount c {i} X = (X.image (c i)).card := by
  let g : β → ι → Option β := fun a j => if j = i then some a else none
  have hg : profile c {i} = g ∘ c i := by
    funext a j
    by_cases hj : j = i
    · subst j
      simp [profile, g]
    · simp [profile, g, hj]
  have hinj : Function.Injective g := by
    intro a b he
    simpa [g] using congrFun he i
  unfold tupleCount
  rw [hg, ← image_image, card_image_of_injective _ hinj]

lemma tupleConnected.axis_le [Fintype α] [Nonempty α] (h : tupleConnected c I)
    (hi : i ∈ I) :
    (univ.image (c i)).card ≤ 1 + axisExcess c I univ i := by
  simpa [tupleCount_singleton] using h.upper (singleton_subset_iff.mpr hi)

lemma tupleConnected.lower [Fintype α] [Nonempty α] (h : tupleConnected c I) :
    1 + ∑ i ∈ I, ((univ.image (c i)).card - 1) ≤ tupleCount c I univ := by
  induction I using Finset.induction_on with
  | empty =>
    simp only [sum_empty, add_zero]
    exact card_pos.mpr (univ_nonempty.image (profile c ∅))
  | @insert i J hi ih =>
    have h0 := h.axis_le (mem_insert_self i J)
    have h1 := ih (h.mono (subset_insert i J))
    have h2 := tupleCount_mono c (subset_insert i J) (univ : Finset α)
    rw [sum_insert hi]
    unfold axisExcess at h0
    rw [erase_insert hi] at h0
    omega

variable [Fintype α]

def sparseOn (c : ι → α → β) (I R : Finset ι) : Prop :=
  R ⊆ I ∧ ∀ j ∈ R, axisExcess c I univ j = (univ.image (c j)).card - 1

lemma sparseOn.mono (h : sparseOn c I R) (sub : J ⊆ R) : sparseOn c I J :=
  ⟨sub.trans h.1, fun j hj => h.2 j (sub hj)⟩

lemma sparseOn.exact_count [Nonempty α] (h : sparseOn c I R)
    (hc : tupleConnected c I) :
    tupleCount c R univ = 1 + ∑ i ∈ R, ((univ.image (c i)).card - 1) := by
  have hu := hc.upper h.1
  rw [sum_congr rfl h.2] at hu
  exact le_antisymm hu (hc.mono h.1).lower

lemma tupleConnected.select [Nonempty α] (h : tupleConnected c I)
    (sub : J ⊆ I) :
    ∃ K ⊆ I, J ⊆ K ∧ sparseOn c K (K \ J) ∧
      I.card + 1 + ∑ i ∈ I, ((univ.image (c i)).card - 1) ≤ tupleCount c I univ + K.card := by
  induction I using Finset.strongInductionOn
  · rename_i I ih
    by_cases ok : sparseOn c I (I \ J)
    · have h0 := h.lower
      exact ⟨I, Subset.rfl, sub, ok, by omega⟩
    · have hf : ¬ ∀ i ∈ I \ J, axisExcess c I univ i =
          (univ.image (c i)).card - 1 :=
        fun he => ok ⟨sdiff_subset, he⟩
      push Not at hf
      obtain ⟨i, hi, hne⟩ := hf
      obtain ⟨hiI, hiJ⟩ := mem_sdiff.mp hi
      have hsub : J ⊆ I.erase i := by
        intro j hj
        exact mem_erase.mpr ⟨by rintro rfl; exact hiJ hj, sub hj⟩
      have hem := h.mono (erase_subset i I)
      obtain ⟨K, hK, hJ, hv, hl⟩ := ih (I.erase i) (erase_ssubset hiI) hem hsub
      refine ⟨K, hK.trans (erase_subset _ _), hJ, hv, ?_⟩
      have h0 := h.axis_le hiI
      have h1 := card_erase_add_one hiI
      have h2 := tupleCount_mono c (erase_subset i I) (univ : Finset α)
      rw [← sum_erase_add I (fun i => (univ.image (c i)).card - 1) hiI]
      unfold axisExcess at h0 hne
      omega

lemma sparseOn.gate (h : sparseOn c I R) (hc : tupleConnected c I)
    (hi : i ∈ R) {a b x y : α}
    (h1 : profile c (I.erase i) a = profile c (I.erase i) b)
    (h2 : profile c (I.erase i) x = profile c (I.erase i) y)
    (h3 : c i a = c i x) (h4 : c i b = c i y) (hne : c i a ≠ c i b) :
    profile c (I.erase i) a = profile c (I.erase i) x := by
  by_contra ht
  let Z : Finset α := {a,b,x,y}
  have hz : Z.Nonempty := ⟨a, by simp [Z]⟩
  have hp := hc.increment (singleton_subset_iff.mpr (h.1 hi)) hz
  rw [tupleCount_singleton, sum_singleton, tupleCount_singleton, sum_singleton, h.2 i hi] at hp
  have ab : profile c I a ≠ profile c I b :=
    fun e => hne (profile_eq_iff.mp e i (h.1 hi))
  have xy : profile c I x ≠ profile c I y :=
    fun e => hne (h3.trans ((profile_eq_iff.mp e i (h.1 hi)).trans h4.symm))
  have ax : profile c I a ≠ profile c I x :=
    fun e => ht (profile_mono (erase_subset _ _) e)
  have ay : profile c I a ≠ profile c I y :=
    fun e => ht ((profile_mono (erase_subset _ _) e).trans h2.symm)
  have bx : profile c I b ≠ profile c I x :=
    fun e => ht (h1.trans (profile_mono (erase_subset _ _) e))
  have by' : profile c I b ≠ profile c I y :=
    fun e => ht (h1.trans ((profile_mono (erase_subset _ _) e).trans h2.symm))
  have hn : tupleCount c I Z = 4 := by
    simp [tupleCount, Z, ab, xy, ax, ay, bx, by']
  have hm : tupleCount c (I.erase i) Z = 2 := by
    simp [tupleCount, Z, ← h1, ← h2, ht]
  have hv : (Z.image (c i)).card = 2 := by
    simp [Z, ← h3, ← h4, hne]
  unfold axisExcess at hp
  have hl : 0 < (univ.image (c i)).card :=
    card_pos.mpr ⟨c i a, mem_image.mpr ⟨a, mem_univ _, rfl⟩⟩
  omega

lemma sparseOn.restrict_axes [Nonempty α] (h : sparseOn c I R)
    (hc : tupleConnected c I) :
    sparseOn c R R := by
  refine ⟨Subset.rfl, ?_⟩
  intro i hi
  unfold axisExcess
  rw [h.exact_count hc, (h.mono (erase_subset i R)).exact_count hc,
    ← sum_erase_add R (fun j => (univ.image (c j)).card - 1) hi]
  omega

lemma sparseOn.restricted_count [Nonempty α] (h : sparseOn c I R)
    (hc : tupleConnected c I) {X : Finset α} (hne : X.Nonempty) :
    1 + ∑ j ∈ R, axisExcess c R X j ≤ tupleCount c R X := by
  have hr := h.restrict_axes hc
  have ha := (hc.mono h.1).increment (Subset.rfl : R ⊆ R) hne
  rw [h.exact_count hc, sum_congr rfl hr.2] at ha
  omega

lemma pair_count_ge_two {i j : ι}
    (h : ∀ a : α, ∃ b, c i a = c i b ∧ c j a ≠ c j b) :
    2 * (univ.image (c i)).card ≤ tupleCount c {i,j} univ := by
  let Z := univ.image (profile c {i,j})
  let V := (univ.image (c i)).image some
  have hcard : V.card = (univ.image (c i)).card :=
    card_image_of_injective _ (fun _ _ h' => Option.some.inj h')
  have hf : 2 * V.card ≤ ∑ v ∈ V, (Z.filter fun p => p i = v).card := by
    have hid : 2 * V.card = ∑ _v ∈ V, (2 : ℕ) := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, sum_add_distrib, Nat.add_mul, Nat.one_mul]
      simp
    rw [hid]
    apply sum_le_sum
    intro v hv
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
    obtain ⟨a, _, rfl⟩ := mem_image.mp hu
    obtain ⟨b, hi, hj⟩ := h a
    have hne : profile c {i,j} a ≠ profile c {i,j} b :=
      fun e => hj (profile_eq_iff.mp e j (by simp))
    have hsub : {profile c {i,j} a, profile c {i,j} b} ⊆
        Z.filter (fun p => p i = some (c i a)) := by
      intro p hp
      rcases mem_insert.mp hp with rfl | hp
      · exact mem_filter.mpr ⟨mem_image.mpr ⟨a, mem_univ _, rfl⟩, by simp [profile]⟩
      · obtain rfl := mem_singleton.mp hp
        exact mem_filter.mpr ⟨mem_image.mpr ⟨b, mem_univ _, rfl⟩, by simp [profile, hi]⟩
    simpa [hne] using card_le_card hsub
  rw [hcard, sum_card_fiberwise_eq_card_filter] at hf
  exact hf.trans (card_filter_le _ _)

lemma sparseOn.private_pair [Nonempty α] (h : sparseOn c I R) (hc : tupleConnected c I)
    {i j : ι} (hi : i ∈ R) (hj : j ∈ R) (hne : i ≠ j) :
    (∃ x : α, ∀ y, c i x = c i y → c j x = c j y) ∨
    (∃ x : α, ∀ y, c j x = c j y → c i x = c i y) := by
  by_contra! hbad
  have h1 := pair_count_ge_two hbad.1
  have h2 := pair_count_ge_two hbad.2
  have hsub : {i,j} ⊆ R := insert_subset hi (singleton_subset_iff.mpr hj)
  have hu := (h.mono hsub).exact_count hc
  rw [Finset.pair_comm j i] at h2
  rw [sum_insert (by simpa using hne), sum_singleton] at hu
  have hi' : 0 < (univ.image (c i)).card :=
    card_pos.mpr (univ_nonempty.image (c i))
  have hj' : 0 < (univ.image (c j)).card :=
    card_pos.mpr (univ_nonempty.image (c j))
  omega

def forgetSite (i : ι) (x : ι → Option β) : ι → Option β :=
  fun j => if j = i then none else x j

lemma forgetSite_profile (c : ι → α → β) (R : Finset ι) (i : ι) (x : α) :
    forgetSite i (profile c R x) = profile c (R.erase i) x := by
  funext j
  by_cases h : j = i
  · subst j
    simp [profile, forgetSite]
  · simp [profile, forgetSite, h]

def cutSites (A D : Finset (ι → Option β)) (i : ι) : Finset (ι → Option β) :=
  D.filter fun x => forgetSite i x ∈ (A \ D).image (forgetSite i)

def twoOutside (A D : Finset (ι → Option β)) (i : ι) : Prop :=
  ∃ x ∈ D, ∃ y ∈ A \ D, ∃ z ∈ A \ D,
    y ≠ z ∧ forgetSite i x = forgetSite i y ∧ forgetSite i x = forgetSite i z

def activeAxes (R : Finset ι) (A : Finset (ι → Option β)) : Finset ι :=
  R.filter fun i => (A.image (forgetSite i)).card < A.card

lemma forget_excess_iff {A : Finset (ι → Option β)} :
    (A.image (forgetSite i)).card < A.card ↔
      ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ forgetSite i x = forgetSite i y := by
  rw [lt_iff_le_and_ne, and_iff_right card_image_le, Ne, card_image_iff]
  constructor
  · intro hn
    by_contra! h
    exact hn fun a ha b hb he => by
      by_contra hh
      exact h a ha b hb hh he
  · rintro ⟨x, hx, y, hy, hne, he⟩ h
    exact hne (h hx hy he)

lemma mem_activeAxes {A : Finset (ι → Option β)} :
    i ∈ activeAxes R A ↔ i ∈ R ∧
      ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ forgetSite i x = forgetSite i y := by
  rw [activeAxes, mem_filter, forget_excess_iff]

def siteSurplus (A : Finset (ι → Option β)) (i : ι) : ℕ :=
  A.card - (A.image (forgetSite i)).card - 1

lemma siteSurplus_mono {A D : Finset (ι → Option β)} (h : D ⊆ A) (i : ι) :
    siteSurplus D i ≤ siteSurplus A i := by
  have hdis : A = D ∪ (A \ D) := (union_sdiff_of_subset h).symm
  have h1 := card_union_le (D.image (forgetSite i)) ((A \ D).image (forgetSite i))
  rw [← image_union, ← hdis] at h1
  have h2 : ((A \ D).image (forgetSite i)).card ≤ (A \ D).card := card_image_le
  have h3 := card_sdiff_add_card_eq_card h
  unfold siteSurplus
  omega

lemma siteSurplus_deletion {A D : Finset (ι → Option β)} (hd : D ⊆ A)
    (ρ : Finset (ι → Option β) → ℕ) (hρ : Monotone ρ) (hi : i ∈ R)
    (step : ρ (D \ cutSites A D i) < ρ D ∨ twoOutside A D i) :
    (D \ cutSites A D i) ⊂ D ∧
      ρ (D \ cutSites A D i) + (A \ (D \ cutSites A D i)).card +
        (∑ j ∈ R, siteSurplus (A \ D) j) ≤
      ρ D + (A \ D).card + ∑ j ∈ R, siteSurplus (A \ (D \ cutSites A D i)) j := by
  let Z := cutSites A D i
  let B := A \ D
  let C := A \ (D \ Z)
  have hz : Z ⊆ D := filter_subset _ _
  have hbc : B ⊆ C := by
    intro x hx
    obtain ⟨ha, hn⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨ha, fun h => hn (mem_sdiff.mp h).1⟩
  have he : C.image (forgetSite i) = B.image (forgetSite i) := by
    apply Subset.antisymm _ (image_mono _ hbc)
    intro z h
    obtain ⟨x, hx, rfl⟩ := mem_image.mp h
    obtain ⟨ha, hn⟩ := mem_sdiff.mp hx
    by_cases hxd : x ∈ D
    · have hxz : x ∈ Z := by
        by_contra hb
        exact hn (mem_sdiff.mpr ⟨hxd, hb⟩)
      exact (mem_filter.mp hxz).2
    · exact mem_image.mpr ⟨x, mem_sdiff.mpr ⟨ha, hxd⟩, rfl⟩
  have hss : (D \ Z) ⊂ D := by
    refine ⟨sdiff_subset, ?_⟩
    intro heq
    rcases step with hs | ⟨x, hx, y, hy, z, hz', _, hxy, _⟩
    · exact (not_lt_of_ge (hρ heq)) hs
    · have hxx : x ∈ Z := mem_filter.mpr ⟨hx, mem_image.mpr ⟨y, hy, hxy.symm⟩⟩
      exact (mem_sdiff.mp (heq hx)).2 hxx
  refine ⟨hss, ?_⟩
  have hother : (∑ j ∈ R.erase i, siteSurplus B j) ≤ ∑ j ∈ R.erase i, siteSurplus C j :=
    sum_le_sum fun j _ => siteSurplus_mono hbc j
  have hm : ρ (D \ Z) ≤ ρ D := hρ hss.1
  have hle : (B.image (forgetSite i)).card ≤ B.card := card_image_le
  have hgain : ρ (D \ Z) + C.card + siteSurplus B i ≤
      ρ D + B.card + siteSurplus C i := by
    unfold siteSurplus
    rw [he]
    rcases step with hs | ⟨x, hx, y, hy, z, hz', hyz, hxy, hxz⟩
    · change ρ (D \ Z) < ρ D at hs
      omega
    · have hlt : (B.image (forgetSite i)).card < B.card :=
        forget_excess_iff.mpr ⟨y, hy, z, hz', hyz, hxy.symm.trans hxz⟩
      omega
  change ρ (D \ Z) + C.card + (∑ j ∈ R, siteSurplus B j) ≤
    ρ D + B.card + ∑ j ∈ R, siteSurplus C j
  rw [← sum_erase_add R (siteSurplus B) hi, ← sum_erase_add R (siteSurplus C) hi]
  omega

lemma siteSurplus_sum (c : ι → α → β) (R : Finset ι) (X : Finset α)
    {A : Finset (ι → Option β)} (hA : A = X.image (profile c R)) :
    (activeAxes R A).card + (∑ i ∈ R, siteSurplus A i) =
      ∑ i ∈ R, axisExcess c R X i := by
  have hcnt : (activeAxes R A).card = ∑ i ∈ R,
      if (A.image (forgetSite i)).card < A.card then (1 : ℕ) else 0 := by
    rw [← sum_filter]
    simp [activeAxes]
  rw [hcnt, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have hcard : (A.image (forgetSite i)).card = tupleCount c (R.erase i) X := by
    rw [hA, image_image]
    have hfun : forgetSite i ∘ profile c R = profile c (R.erase i) :=
      funext (forgetSite_profile c R i)
    rw [hfun]
    rfl
  have hcard' : A.card = tupleCount c R X := by rw [hA]; rfl
  unfold axisExcess siteSurplus
  split <;> omega

lemma sparseOn.rank_bound [Nonempty α] (h : sparseOn c I R) (hc : tupleConnected c I)
    {X : Finset α} (hne : X.Nonempty) {A D₀ : Finset (ι → Option β)}
    (hA : A = X.image (profile c R)) (hD : D₀ ⊆ A)
    (ρ : Finset (ι → Option β) → ℕ) (hρ : Monotone ρ)
    (step : ∀ D ⊆ D₀, D.Nonempty →
      ∃ i ∈ R, ρ (D \ cutSites A D i) < ρ D ∨ twoOutside A D i) :
    1 + (activeAxes R A).card ≤ ρ D₀ + (A \ D₀).card := by
  have endBound := h.restricted_count hc hne
  rw [← siteSurplus_sum c R X hA] at endBound
  have hcard : A.card = tupleCount c R X := by rw [hA]; rfl
  suffices hh : ∀ D ⊆ D₀,
      A.card + (∑ j ∈ R, siteSurplus (A \ D) j) ≤
      ρ D + (A \ D).card + ∑ j ∈ R, siteSurplus A j by
    have ho := hh D₀ Subset.rfl
    omega
  intro D
  induction D using Finset.strongInductionOn
  rename_i D ih
  intro hsub
  by_cases he : D = ∅
  · rw [he, sdiff_empty]
    omega
  obtain ⟨i, hi, hstep⟩ := step D hsub (nonempty_iff_ne_empty.mpr he)
  obtain ⟨hs, hp⟩ := siteSurplus_deletion (hsub.trans hD) ρ hρ hi hstep
  have hprev := ih _ hs (hs.1.trans hsub)
  omega

lemma tupleConnected.choose_sparse [Nonempty α] (h : tupleConnected c I)
    (sub : J ⊆ I) (u : ι → ℕ)
    (hu : ∀ i ∈ I, u i ≤ (univ.image (c i)).card)
    (hstrict : ∀ i ∈ J, u i < (univ.image (c i)).card)
    {n m b z o : ℕ} (hm : m = b + z + ∑ i ∈ I, u i) (hn : n < m) :
    ∃ K ⊆ I, J ⊆ K ∧ sparseOn c K (K \ J) ∧
      n + 2 ≤ tupleCount c I univ + (b - o) + (K \ J).card + z + o := by
  obtain ⟨K, hKI, hJK, hs, hcount⟩ := h.select sub
  refine ⟨K, hKI, hJK, hs, ?_⟩
  have hsums : (∑ i ∈ I, u i) + J.card ≤
      (∑ i ∈ I, ((univ.image (c i)).card - 1)) + I.card := by
    have hstep : ∀ i ∈ I, u i + (if i ∈ J then 1 else 0) ≤
        ((univ.image (c i)).card - 1) + 1 := by
      intro i hi
      by_cases hj : i ∈ J
      · rw [if_pos hj]
        have h1 := hstrict i hj
        omega
      · rw [if_neg hj]
        have h1 := hu i hi
        omega
    have htot := sum_le_sum hstep
    rw [sum_add_distrib, sum_add_distrib, ← sum_filter] at htot
    have hf : I.filter (fun i => i ∈ J) = J := by
      ext i
      simp only [mem_filter]
      exact ⟨And.right, fun h' => ⟨sub h', h'⟩⟩
    rw [hf] at htot
    simpa using htot
  have hK := card_sdiff_add_card_eq_card hJK
  omega

def tupleConnectedOn (c : ι → α → β) (I : Finset ι) (Ω : Finset α) : Prop :=
  ∀ X ⊂ Ω, X.Nonempty → ∃ x ∈ X, ∃ y ∈ Ω \ X, singleChange c I x y

lemma tupleConnected.on_univ (h : tupleConnected c I) : tupleConnectedOn c I univ := by
  intro X hx hne
  obtain ⟨a, ha, b, hb, hab⟩ := h X hne (ne_of_ssubset hx)
  exact ⟨a, ha, b, mem_sdiff.mpr ⟨mem_univ _, hb⟩, hab⟩

lemma tupleConnectedOn.active (sub : R ⊆ I) {Ω : Finset α}
    (h : tupleConnectedOn c I Ω) (hi : i ∈ R)
    (hv : ∃ a ∈ Ω, ∃ b ∈ Ω, c i a ≠ c i b) :
    i ∈ activeAxes R (Ω.image (profile c R)) := by
  obtain ⟨a, ha, b, hb, hab⟩ := hv
  let Z := Ω.filter (fun s => c i a = c i s)
  have hz : Z ⊂ Ω := by
    refine ⟨filter_subset _ _, ?_⟩
    intro hs
    exact hab (mem_filter.mp (hs hb)).2
  obtain ⟨x, hx, y, hy, hxy⟩ := h Z hz ⟨a, mem_filter.mpr ⟨ha,rfl⟩⟩
  obtain ⟨hx', hax⟩ := mem_filter.mp hx
  obtain ⟨hy', hyz⟩ := mem_sdiff.mp hy
  have hne : c i x ≠ c i y :=
    fun he => hyz (mem_filter.mpr ⟨hy', hax.trans he⟩)
  rw [mem_activeAxes]
  refine ⟨hi, _, mem_image.mpr ⟨x, hx', rfl⟩, _, mem_image.mpr ⟨y, hy', rfl⟩,
    fun he => hne (profile_eq_iff.mp he i hi), ?_⟩
  rw [forgetSite_profile, forgetSite_profile]
  exact profile_erase_eq (fun j hj he k hk => hxy j (sub hj) he k (sub hk)) hi hne

lemma tupleConnectedOn.active_except (sub : R ⊆ I) {Ω : Finset α}
    (h : tupleConnectedOn c I Ω) (a : ι)
    (hv : ∀ i ∈ R, i ≠ a → ∃ x ∈ Ω, ∃ y ∈ Ω, c i x ≠ c i y) :
    R.card ≤ (activeAxes R (Ω.image (profile c R))).card + 1 := by
  have hs : R.erase a ⊆ activeAxes R (Ω.image (profile c R)) := by
    intro i hi
    obtain ⟨hne, hir⟩ := mem_erase.mp hi
    exact h.active sub hir (hv i hir hne)
  have hb := card_le_card hs
  by_cases ha : a ∈ R
  · have hc := card_erase_add_one ha
    omega
  · rw [erase_eq_of_notMem ha] at hb
    omega

lemma tupleConnected.active_card (sub : R ⊆ I) (h : tupleConnected c I)
    (hk : ∀ i ∈ R, 2 ≤ (univ.image (c i)).card) :
    (activeAxes R (univ.image (profile c R))).card = R.card := by
  apply le_antisymm (card_le_card (filter_subset _ _))
  apply card_le_card
  intro i hi
  apply h.on_univ.active sub hi
  obtain ⟨x, hx, y, hy, hne⟩ := one_lt_card.mp (hk i hi)
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
  exact ⟨a, ha, b, hb, hne⟩

end DFA
end

section
namespace DFA

open Finset Module
noncomputable section

variable {α β ι τ : Type} [DecidableEq α] [Fintype α]

def fiberColumns (t : α → τ) : Submodule ℝ (α → ℝ) where
  carrier := { v | ∀ x y, t x = t y → v x = v y }
  zero_mem' := fun _ _ _ => rfl
  add_mem' := by
    intro a b ha hb x y hxy
    exact congrArg₂ (· + ·) (ha x y hxy) (hb x y hxy)
  smul_mem' := by
    intro a b hb x y hxy
    exact congrArg (a • ·) (hb x y hxy)

lemma mem_fiberColumns {t : α → τ} {v : α → ℝ} :
    v ∈ fiberColumns t ↔ ∀ x y, t x = t y → v x = v y := Iff.rfl

lemma finrank_fiberColumns [DecidableEq τ] (t : α → τ) :
    finrank ℝ (fiberColumns t) = (univ.image t).card := by
  let Z := univ.image t
  let f : α → Z := fun x => ⟨t x, mem_image.mpr ⟨x, mem_univ _, rfl⟩⟩
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨x, _, he⟩ := mem_image.mp z.property
    exact ⟨x, Subtype.ext he⟩
  let F : (Z → ℝ) →ₗ[ℝ] fiberColumns t := {
    toFun := fun g => ⟨g ∘ f, fun _ _ hxy => congrArg g (Subtype.ext hxy)⟩
    map_add' := by intros; rfl
    map_smul' := by intros; rfl
  }
  have hi : Function.Injective F := by
    intro g h he
    funext z
    obtain ⟨x, rfl⟩ := hf z
    exact congrFun (congrArg Subtype.val he) x
  have hs : Function.Surjective F := by
    intro v
    refine ⟨fun z => v.val (hf z).choose, ?_⟩
    apply Subtype.ext
    funext x
    exact v.property (hf (f x)).choose x (congrArg Subtype.val (hf (f x)).choose_spec)
  have he := (LinearEquiv.ofBijective F ⟨hi, hs⟩).finrank_eq
  rw [← he, Module.finrank_pi, Fintype.card_coe]

variable [DecidableEq ι] [Fintype ι] [DecidableEq β]
  {G : Finset (α → α)} {Ω : Finset α} {c : ι → α → β} {I : Finset ι}

lemma Strong.tupleConnectedOn (h : Strong G Ω)
    (hG : ∀ f ∈ G, ∀ x ∈ Ω, f x ∈ Ω)
    (hc : ∀ f ∈ G, ∀ x ∈ Ω, singleChange c I x (f x)) :
    DFA.tupleConnectedOn c I Ω := by
  classical
  intro X hx hne
  by_contra hb
  apply hx.2
  obtain ⟨x, hxx⟩ := hne
  have hp := h (fun a => a ∈ X) ⟨x, hx.1 hxx, hxx⟩
  have hs : ∀ f ∈ G, ∀ a ∈ Ω, a ∈ X → f a ∈ X := by
    intro f hf a ha hax
    by_contra hn
    exact hb ⟨a, hax, f a, mem_sdiff.mpr ⟨hG f hf a ha, hn⟩, hc f hf a ha⟩
  exact fun a ha => hp hs a ha

lemma Strong.tupleConnected (h : Strong G univ)
    (hc : ∀ f ∈ G, ∀ x : α, singleChange c I x (f x)) :
    DFA.tupleConnected c I := by
  intro X hne hn
  have ht := h.tupleConnectedOn (fun _ _ _ _ => mem_univ _)
    (fun f hf x _ => hc f hf x)
  have hs : X ⊂ (univ : Finset α) :=
    ⟨subset_univ _, fun he => hn (Subset.antisymm (subset_univ _) he)⟩
  obtain ⟨a, ha, b, hb, hab⟩ := ht X hs hne
  exact ⟨a, ha, b, (mem_sdiff.mp hb).2, hab⟩

lemma tupleConnected.ne_blocks {c : ι → α → α} (hc : tupleConnected c I)
    {i j : ι} (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j)
    (hk : 2 ≤ (univ.image (c i)).card) (x : α) :
    block (c i) x ≠ block (c j) x := by
  intro he
  have hn : block (c i) x ≠ univ := by
    intro hu
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hk
    obtain ⟨s, _, rfl⟩ := mem_image.mp ha
    obtain ⟨t, _, rfl⟩ := mem_image.mp hb
    have hs : s ∈ block (c i) x := by rw [hu]; exact mem_univ _
    have ht : t ∈ block (c i) x := by rw [hu]; exact mem_univ _
    exact hab ((mem_block.mp hs).symm.trans (mem_block.mp ht))
  obtain ⟨a, ha, b, hb, hab⟩ := hc (block (c i) x) ⟨x, mem_block.mpr rfl⟩ hn
  have hi' : c i a ≠ c i b :=
    fun ht => hb (mem_block.mpr ((mem_block.mp ha).trans ht))
  rw [he] at ha hb
  exact hb (mem_block.mpr ((mem_block.mp ha).trans (hab i hi hi' j hj hne.symm)))

lemma tupleConnected.maximal_block [Nonempty α] {c : ι → α → α}
    (hc : tupleConnected c I) {K R T : Finset ι}
    (hK : K ⊆ I) (hs : sparseOn c K R) (hR : R ⊆ T) (hT : T ⊆ I)
    (hk : ∀ i ∈ T, 2 ≤ (univ.image (c i)).card) (htwo : 2 ≤ R.card) :
    ∃ i ∈ T, ∃ j ∈ T, i ≠ j ∧ ∃ x : α,
      block (c j) x ⊂ block (c i) x ∧
      ∀ l ∈ T, l ≠ i → ∃ y ∈ block (c i) x, ∃ z ∈ block (c i) x, c l y ≠ c l z := by
  have hinit : ∃ i ∈ T, ∃ j ∈ T, ∃ x : α, block (c j) x ⊂ block (c i) x := by
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp htwo
    rcases hs.private_pair (hc.mono hK) ha hb hab with ⟨x, he⟩ | ⟨x, he⟩
    · have hsub : block (c a) x ⊆ block (c b) x :=
        fun _ hy => mem_block.mpr (he _ (mem_block.mp hy))
      exact ⟨b, hR hb, a, hR ha, x, hsub, fun ht =>
        hc.ne_blocks (hT (hR ha)) (hT (hR hb)) hab (hk a (hR ha)) x
          (Subset.antisymm hsub ht)⟩
    · have hsub : block (c b) x ⊆ block (c a) x :=
        fun _ hy => mem_block.mpr (he _ (mem_block.mp hy))
      exact ⟨a, hR ha, b, hR hb, x, hsub, fun ht =>
        hc.ne_blocks (hT (hR hb)) (hT (hR ha)) hab.symm (hk b (hR hb)) x
          (Subset.antisymm hsub ht)⟩
  obtain ⟨a, ha, j, hj, x, hsub⟩ := hinit
  let L := T.filter (fun i => block (c j) x ⊂ block (c i) x)
  have hL : L.Nonempty := ⟨a, mem_filter.mpr ⟨ha, hsub⟩⟩
  obtain ⟨i, hi, hmax⟩ := exists_max_image L (fun i => (block (c i) x).card) hL
  obtain ⟨hiT, hji⟩ := mem_filter.mp hi
  refine ⟨i, hiT, j, hj, ?_, x, hji, ?_⟩
  · intro he
    subst i
    exact hji.2 Subset.rfl
  intro l hl hne
  by_contra! hbad
  have hinc : block (c i) x ⊆ block (c l) x :=
    fun y hy => mem_block.mpr (hbad x (mem_block.mpr rfl) y hy)
  have hstrict : block (c i) x ⊂ block (c l) x :=
    ⟨hinc, fun ht => hc.ne_blocks (hT hiT) (hT hl) hne.symm (hk i hiT) x
      (Subset.antisymm hinc ht)⟩
  have hl' : l ∈ L := mem_filter.mpr ⟨hl, hji.trans hstrict⟩
  exact (not_lt_of_ge (hmax l hl')) (card_lt_card hstrict)

end
end DFA
end

section
open Module
namespace DFAG
noncomputable section
variable {I V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

lemma reserve_fin (T : Finset I) (M : I → V) :
    ∃ R : Finset I, R ⊆ T ∧ R.card ≤ finrank ℝ V ∧
      ∀ i ∈ T, M i ∈ Submodule.span ℝ (M '' (R : Set I)) := by
  classical
  let L (s : Finset I) := Submodule.span ℝ (M '' (s : Set I))
  let C := T.powerset.filter fun s => s.card ≤ finrank ℝ (L s)
  have hc : C.Nonempty := by
    refine ⟨∅, ?_⟩
    simp [C]
  obtain ⟨R,hr,hmax⟩ := Finset.exists_max_image C Finset.card hc
  obtain ⟨hsub,hcard⟩ := Finset.mem_filter.mp hr
  have hRT := Finset.mem_powerset.mp hsub
  refine ⟨R,hRT,hcard.trans (Submodule.finrank_le _),?_⟩
  intro i hi
  by_contra hv
  have hmi : M i ∈ L (insert i R) :=
    Submodule.subset_span ⟨i, Finset.mem_insert_self i R, rfl⟩
  have hnot : i ∉ R := fun h => hv (Submodule.subset_span ⟨i,h,rfl⟩)
  have hlt : L R < L (insert i R) := by
    apply lt_of_le_not_ge
    · exact Submodule.span_mono (Set.image_mono (show (R : Set I) ⊆ ↑(insert i R : Finset I) from
        fun j hj => Finset.mem_insert_of_mem hj))
    · exact fun h => hv (h hmi)
  have hnew : insert i R ∈ C := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hi hRT), ?_⟩
    rw [Finset.card_insert_of_notMem hnot]
    exact Nat.succ_le_of_lt (lt_of_le_of_lt hcard (Submodule.finrank_lt_finrank_of_lt hlt))
  have hs := hmax _ hnew
  simp [Finset.card_insert_of_notMem hnot] at hs

lemma geom_growth (P E : Submodule ℝ V) (Y : I → Submodule ℝ V) (T : Finset I)
    (he : E ≤ P) (hy : ∀ i ∈ T, Y i ≤ P)
    (hstep : ∀ J : Finset I, J ⊆ T → J.Nonempty →
      ∃ i ∈ J, ¬ Y i ≤ E ⊔ ⨆ k ∈ J, ⨆ (_ : k ≠ i), Y k) :
    finrank ℝ E + T.card ≤ finrank ℝ P := by
  classical
  let L (J : Finset I) := E ⊔ ⨆ i ∈ J, Y i
  have grow (J : Finset I) (hJ : J ⊆ T) : finrank ℝ E + J.card ≤ finrank ℝ (L J) := by
    induction J using Finset.strongInductionOn with
    | _ J ih =>
      by_cases h : J.Nonempty
      · obtain ⟨i,hi,hbad⟩ := hstep J hJ h
        have hle : L (J.erase i) ≤ L J := by
          unfold L
          refine sup_le le_sup_left (le_sup_of_le_right ?_)
          exact iSup₂_le fun k hk => le_iSup₂_of_le k (Finset.mem_of_mem_erase hk) le_rfl
        have hlt : L (J.erase i) < L J := by
          refine lt_of_le_not_ge hle fun hh => hbad ?_
          have hu : Y i ≤ L J := le_sup_of_le_right (le_iSup₂_of_le i hi le_rfl)
          refine (hu.trans hh).trans (sup_le le_sup_left (le_sup_of_le_right ?_))
          refine iSup₂_le ?_
          intro k hk
          have hki := (Finset.mem_erase.mp hk).1
          exact le_iSup₂_of_le k (Finset.mem_of_mem_erase hk) (le_iSup_of_le hki le_rfl)
        have hi' := ih _ (Finset.erase_ssubset hi) ((Finset.erase_subset _ _).trans hJ)
        have hcard := Finset.card_erase_add_one hi
        have hd := Submodule.finrank_lt_finrank_of_lt hlt
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp h]
        simp only [Finset.card_empty, add_zero]
        exact Submodule.finrank_mono le_sup_left
  have hLP : L T ≤ P := sup_le he (iSup₂_le hy)
  exact (grow T (Finset.Subset.refl _)).trans (Submodule.finrank_mono hLP)

lemma geom_hall (P U L : Submodule ℝ V) (Y : I → Submodule ℝ V) (M : I → Module.End ℝ V)
    (T : Finset I) (hu : U ≤ P) (hl : L ≤ P) (hy : ∀ i ∈ T, Y i ≤ P)
    (hMU : ∀ i ∈ T, U ≤ U.comap (M i))
    (hMY : ∀ i ∈ T, ∀ k ∈ T, k ≠ i → Y k ≤ (Y k).comap (M i))
    (hb : ∀ J : Finset I, J ⊆ T → J.Nonempty →
      ∃ i ∈ J, ∃ v ∈ Y i, M i v ∉ U ⊔ ⨆ j ∈ J, Y j)
    (R : Finset I) (hr : R ⊆ T)
    (hrm : ∀ i ∈ T, ∃ f ∈ Submodule.span ℝ (M '' (R : Set I)), ∀ v ∈ L, M i v = f v) :
    finrank ℝ ↥(U ⊔ L) + T.card ≤ finrank ℝ P + R.card := by
  classical
  have hh : finrank ℝ ↥(U ⊔ L) + (T \ R).card ≤ finrank ℝ P := by
    refine geom_growth P _ Y _ (sup_le hu hl) (fun i hi => hy i (Finset.mem_sdiff.mp hi).1) ?_
    intro J hJ hne
    have hJT := hJ.trans (Finset.sdiff_subset : T \ R ⊆ T)
    obtain ⟨i,hi,v,hv,hbad⟩ := hb J hJT hne
    refine ⟨i,hi,fun hle => hbad ?_⟩
    let W := U ⊔ ⨆ j ∈ J, Y j
    have hUW : U ≤ W := le_sup_left
    have hYW (j) (hj : j ∈ J) : Y j ≤ W := le_sup_of_le_right (le_iSup₂_of_le j hj le_rfl)
    obtain ⟨f,hf,hmatch⟩ := hrm i (hJT hi)
    have hfw : ∀ z ∈ W, f z ∈ W := by
      clear hmatch
      induction hf using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨k,hk,rfl⟩ := hx
        have hkt := hr hk
        have aux : W ≤ W.comap (M k) := by
          refine sup_le ((hMU k hkt).trans (Submodule.comap_mono hUW)) (iSup₂_le ?_)
          intro j hj
          have hjk : j ≠ k := fun heq => (Finset.mem_sdiff.mp (hJ hj)).2 (heq.symm ▸ hk)
          exact (hMY k hkt j (hJT hj) hjk).trans (Submodule.comap_mono (hYW _ hj))
        exact fun _ hz => aux hz
      | zero => exact fun _ _ => by simp
      | add f g _ _ hf hg => exact fun z hz => W.add_mem (hf z hz) (hg z hz)
      | smul a f _ hf => exact fun z hz => W.smul_mem a (hf z hz)
    have hs : U ⊔ ⨆ k ∈ J, ⨆ (_ : k ≠ i), Y k ≤ W ⊓ W.comap (M i) := by
      refine sup_le (le_inf hUW ((hMU i (hJT hi)).trans (Submodule.comap_mono hUW))) ?_
      refine iSup₂_le fun k hk => iSup_le fun hki => le_inf (hYW k hk) ?_
      exact (hMY i (hJT hi) k (hJT hk) hki).trans (Submodule.comap_mono (hYW _ hk))
    obtain ⟨u,hu',z,hz,rfl⟩ := Submodule.mem_sup.mp (hle hv)
    obtain ⟨y,hy',l,hl',rfl⟩ := Submodule.mem_sup.mp hu'
    have hz' := hs (Submodule.mem_sup_right hz)
    have hy'' := hs (Submodule.mem_sup_left hy')
    have hwl : l ∈ W := by
      have hh := W.sub_mem (W.sub_mem (hYW i hi hv) hz'.1) hy''.1
      simpa using hh
    rw [map_add, map_add, hmatch _ hl']
    exact W.add_mem (W.add_mem hy''.2 (hfw _ hwl)) hz'.2
  have hc := Finset.card_sdiff_add_card_eq_card hr
  omega

lemma geom_reserve {J : Type} (P : J → Module.End ℝ V)
    (Q S : Submodule ℝ V) (M : I → Module.End ℝ V) (T : Finset I)
    (hq : ∀ i ∈ T, ∀ v ∈ Q, M i v = 0)
    (hs : ∀ i ∈ T, ∀ v ∈ S, M i v ∈ S)
    (hp : ∀ i ∈ T, ∀ j v, M i (P j v) = P j (M i v)) :
    ∃ R : Finset I, R ⊆ T ∧ R.card ≤ finrank ℝ S ^ 2 ∧
      ∀ i ∈ T, ∃ f ∈ Submodule.span ℝ (M '' (R : Set I)),
      ∀ v ∈ Q ⊔ ⨆ j, S.map (P j), M i v = f v := by
  classical
  let A (i : I) : Module.End ℝ S := if h : i ∈ T then (M i).restrict (hs i h) else 0
  have ha (i : I) (hi : i ∈ T) (v : S) : (A i v : V) = M i v := by
    simp [A,hi]
  obtain ⟨R,hr,hcard,hspan⟩ := reserve_fin T A
  refine ⟨R,hr,?_,?_⟩
  · rw [pow_two, ← Module.finrank_linearMap ℝ ℝ S S]
    exact hcard
  intro i hi
  have go : ∀ g ∈ Submodule.span ℝ (A '' (R : Set I)),
      ∃ f ∈ Submodule.span ℝ (M '' (R : Set I)), (∀ v ∈ Q, f v = 0) ∧
        ∀ j (v : S), f (P j v) = P j (g v) := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k,hk,rfl⟩ := hx
      refine ⟨M k,Submodule.subset_span ⟨k,hk,rfl⟩,hq k (hr hk),?_⟩
      intro j v
      rw [hp k (hr hk), ha k (hr hk)]
    | zero => exact ⟨0,Submodule.zero_mem _,by simp,by simp⟩

    | add f g _ _ hf hg =>
      obtain ⟨x,hx,hxq,hxp⟩ := hf
      obtain ⟨y,hy,hyq,hyp⟩ := hg
      exact ⟨x+y,Submodule.add_mem _ hx hy, fun z hz => by simp [hxq z hz,hyq z hz],
        fun j v => by simp [hxp j v,hyp j v]⟩
    | smul a f _ hf =>
      obtain ⟨x,hx,hxq,hxp⟩ := hf
      exact ⟨a • x,Submodule.smul_mem _ a hx, fun z hz => by simp [hxq z hz],
        fun j v => by simp [hxp j v]⟩
  obtain ⟨f,hf,hfq,hfp⟩ := go _ (hspan i hi)
  refine ⟨f,hf,?_⟩
  have eq : Q ⊔ ⨆ j, S.map (P j) ≤ LinearMap.ker (M i - f) := by
    refine sup_le ?_ (iSup_le ?_)
    · intro v hv
      simp [hq i hi v hv,hfq v hv]
    · intro j v hv
      obtain ⟨w,hw,rfl⟩ := hv
      have hh := hfp j ⟨w,hw⟩
      rw [ha i hi] at hh
      simp [hp i hi, hh]
  exact fun v hv => sub_eq_zero.mp (LinearMap.mem_ker.mp (eq hv))

end
end DFAG
end

section
open Module

namespace DFAG
noncomputable section
open DFA Finset
variable {α σ τ ι β γ : Type} [Fintype α]

def cellPure (X : Finset α) (s : α → σ) (t : α → τ) (D : Finset σ) :
    Submodule ℝ (α → ℝ) where
  carrier := {u | ∀ x ∈ X, ∀ y ∈ X, s x ∈ D → t x = t y → u x = u y}
  zero_mem' := fun _ _ _ _ _ _ => rfl
  add_mem' := fun {u v} hu hv x hx y hy hs ht =>
    congrArg₂ (· + ·) (hu x hx y hy hs ht) (hv x hx y hy hs ht)
  smul_mem' := fun c u hu x hx y hy hs ht =>
    congrArg (c • ·) (hu x hx y hy hs ht)

def cellRank (X : Finset α) (s : α → σ) (t : α → τ)
    (U : Submodule ℝ (α → ℝ)) (D : Finset σ) : ℕ :=
  finrank ℝ U - finrank ℝ ↥(U ⊓ cellPure X s t D)

lemma cellPure_anti (X : Finset α) (s : α → σ) (t : α → τ) :
    Antitone (cellPure X s t) :=
  fun _ _ h _ hu x hx y hy hd he => hu x hx y hy (h hd) he

lemma cellRank_mono (X : Finset α) (s : α → σ) (t : α → τ)
    (U : Submodule ℝ (α → ℝ)) : Monotone (cellRank X s t U) :=
  fun _ _ h => Nat.sub_le_sub_left
    (Submodule.finrank_mono (inf_le_inf_left U (cellPure_anti X s t h))) _

lemma cellRank_factor {X : Finset α} {s : α → σ} {t : α → τ}
    {U : Submodule ℝ (α → ℝ)} {D E : Finset σ} (he : E ⊆ D)
    (h : ¬cellRank X s t U E < cellRank X s t U D)
    {u : α → ℝ} (hu : u ∈ U) (hp : u ∈ cellPure X s t E) :
    u ∈ cellPure X s t D := by
  have hle : U ⊓ cellPure X s t D ≤ U ⊓ cellPure X s t E :=
    inf_le_inf_left U (cellPure_anti X s t he)
  have heq : U ⊓ cellPure X s t D = U ⊓ cellPure X s t E := by
    refine le_antisymm hle ?_
    by_contra hn
    have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge hle hn)
    have hbound := Submodule.finrank_mono (show U ⊓ cellPure X s t E ≤ U from inf_le_left)
    unfold cellRank at h
    omega
  have hmem : u ∈ U ⊓ cellPure X s t D := by
    rw [heq]
    exact ⟨hu,hp⟩
  exact hmem.2

end
end DFAG

namespace DFAG
noncomputable section
open DFA Finset Module
variable {α σ τ ι β : Type} [Fintype α] [DecidableEq α] [Nonempty α]
  [DecidableEq β] [DecidableEq ι] [Fintype ι]

structure SiteData (c : ι → α → β) (K R : Finset ι) (t : α → τ) (e : α → σ)
    (G : Finset (α → α)) (X : Finset α) (U Q P : Submodule ℝ (α → ℝ)) : Prop where
  hs : sparseOn c K R
  hc : tupleConnected c K
  hts : ∀ x y, t x = t y → profile c R x = profile c R y
  hes : ∀ x y, e x = e y → profile c R x = profile c R y
  het : ∀ x y, e x = e y → profile c K x = profile c K y → t x = t y
  hzero : ∀ u ∈ U, ∀ x ∈ X, (∀ y ∈ X, e x = e y → u y ≠ 0 → u x = u y) → u x = 0
  hx : X.Nonempty
  hstrong : Strong G X
  hclosed : ∀ f ∈ G, ∀ x ∈ X, f x ∈ X
  hinv : ∀ f ∈ G, ∀ u ∈ U, pull f u ∈ U
  hmove : ∀ f ∈ G, (∀ x ∈ X, profile c R x = profile c R (f x)) ∨
    ∃ i ∈ R, ∀ x ∈ X, profile c (K.erase i) x = profile c (K.erase i) (f x)
  hqp : Q ≤ P
  hup : U ≤ P
  hpure : ∀ v ∈ Q, ∀ x y, t x = t y → v x = v y
  hloc : ∀ x : ι → Option β, ∀ u ∈ U, clip (univ.filter (fun y => profile c R y = x)) u ∈ P

structure HallData (G T : Finset (α → α)) (Y : (α → α) → Submodule ℝ (α → ℝ))
    (U P : Submodule ℝ (α → ℝ)) : Prop where
  ht : T ⊆ G
  hy : ∀ b ∈ T, Y b ≤ P
  hn : ∀ b ∈ T, ¬Y b ≤ U
  hi : ∀ b ∈ T, ∀ f ∈ G, b ≠ f → ∀ u ∈ Y b, pull f u ∈ Y b
  hmax : ∀ W : Submodule ℝ (α → ℝ), U ≤ W → W ≤ U ⊔ ⨆ b ∈ T, Y b →
    (∀ f ∈ G, ∀ u ∈ W, pull f u ∈ W) → W ≤ U

variable {c : ι → α → β} {K R : Finset ι} {t : α → τ} {e : α → σ}
    {G T : Finset (α → α)} {X : Finset α} {U Q P : Submodule ℝ (α → ℝ)}
    {Y : (α → α) → Submodule ℝ (α → ℝ)}

lemma HallData.empty (G : Finset (α → α)) (U P : Submodule ℝ (α → ℝ)) :
    HallData G ∅ (fun _ => ⊥) U P where
  ht := empty_subset _
  hy := by simp
  hn := by simp
  hi := by simp
  hmax := by
    intro W _ hw _
    simpa using hw

lemma profile_join {i : ι} {x y : α}
    (h : profile c (K.erase i) x = profile c (K.erase i) y)
    (hi : c i x = c i y) : profile c K x = profile c K y := by
  refine profile_eq_iff.mpr ?_
  intro j hj
  by_cases e : j = i
  · subst j
    exact hi
  exact profile_eq_iff.mp h j (mem_erase.mpr ⟨e,hj⟩)

lemma SiteData.sparse_vanish (h : SiteData c K R t e G X U Q P)
    {A D : Finset (ι → Option β)} (hA : A = X.image (profile c R))
    {i : ι} (hi : i ∈ R) {f : α → α} (hf : f ∈ G)
    (hfp : ∀ x ∈ X, profile c (K.erase i) x = profile c (K.erase i) (f x))
    (hr : ¬cellRank X (profile c R) t U (D \ cutSites A D i) <
      cellRank X (profile c R) t U D)
    (h2 : ¬twoOutside A D i)
    {v : α → ℝ} (hv : v ∈ U) (hz : ∀ x ∈ X, profile c R x ∈ D → v x = 0) :
    ∀ x ∈ X, profile c R x ∈ D → pull f v x = 0 := by
  have he (x) (hx : x ∈ X) :
      forgetSite i (profile c R x) = forgetSite i (profile c R (f x)) := by
    rw [forgetSite_profile, forgetSite_profile]
    exact profile_mono (erase_subset_erase i h.hs.1) (hfp x hx)
  have hout (x) (hx : x ∈ X) (hne : pull f v x ≠ 0) : profile c R (f x) ∈ A \ D := by
    refine mem_sdiff.mpr ⟨?_,fun hd => hne (hz _ (h.hclosed f hf x hx) hd)⟩
    rw [hA]
    exact mem_image_of_mem _ (h.hclosed f hf x hx)
  have hz' (x) (hx : x ∈ X) (hd : profile c R x ∈ D \ cutSites A D i) :
      pull f v x = 0 := by
    by_contra hn
    obtain ⟨hd,hcut⟩ := mem_sdiff.mp hd
    exact hcut (mem_filter.mpr ⟨hd,mem_image.mpr ⟨_,hout x hx hn,(he x hx).symm⟩⟩)
  have hpur : pull f v ∈ cellPure X (profile c R) t D := by
    refine cellRank_factor sdiff_subset hr (h.hinv f hf v hv) ?_
    intro x hx y hy hd ht
    rw [hz' x hx hd, hz' y hy ((h.hts x y ht) ▸ hd)]
  intro x hx hd
  by_contra hn
  apply hn
  apply h.hzero _ (h.hinv f hf v hv) _ hx
  intro y hy heq hny
  have hs := h.hes x y heq
  have hfxy : profile c R (f x) = profile c R (f y) := by
    by_contra hne
    exact h2 ⟨_,hd,_,hout x hx hn,_,hout y hy hny,hne,he x hx,
      (congrArg (forgetSite i) hs).trans (he y hy)⟩
  have hne : c i x ≠ c i (f x) := by
    intro hx'
    have hxy := profile_mono h.hs.1 (profile_join (hfp x hx) hx')
    exact (mem_sdiff.mp (hout x hx hn)).2 (hxy ▸ hd)
  have hh := profile_eq_iff.mp hs i hi
  have hie := h.hs.gate h.hc hi (hfp x hx) (hfp y hy) hh
    (profile_eq_iff.mp hfxy i hi) hne
  exact hpur x hx y hy hd (h.het x y heq (profile_join hie hh))

lemma SiteData.rank_rule (h : SiteData c K R t e G X U Q P)
    {A D₀ : Finset (ι → Option β)} (hA : A = X.image (profile c R)) (hD : D₀ ⊆ A)
    {v : α → ℝ} (hv : v ∈ U) (hne : ∃ x ∈ X, v x ≠ 0)
    (hz : ∀ x ∈ X, profile c R x ∈ D₀ → v x = 0) :
    1 + (activeAxes R A).card ≤ cellRank X (profile c R) t U D₀ + (A \ D₀).card := by
  apply h.hs.rank_bound h.hc h.hx hA hD _ (cellRank_mono _ _ _ _)
  intro D hsub hneD
  by_contra hb
  let W (x : α) := ∀ u ∈ U, (∀ y ∈ X, profile c R y ∈ D → u y = 0) → u x = 0
  have hw : ∃ x ∈ X, W x := by
    obtain ⟨s,hs⟩ := hneD
    have hmem := hD (hsub hs)
    rw [hA] at hmem
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hmem
    exact ⟨x,hx,fun u _ hu => hu _ hx hs⟩
  have hstep : ∀ f ∈ G, ∀ x ∈ X, W x → W (f x) := by
    intro f hf x _ hwx u hu hzu
    apply hwx _ (h.hinv f hf u hu)
    rcases h.hmove f hf with hfp | ⟨i,hi,hfp⟩
    · exact fun y hy hd => hzu _ (h.hclosed f hf y hy) (hfp y hy ▸ hd)
    · exact h.sparse_vanish hA hi hf hfp
        (fun hr => hb ⟨i,hi,Or.inl hr⟩) (fun h2 => hb ⟨i,hi,Or.inr h2⟩) hu hzu
  obtain ⟨x,hx,hvx⟩ := hne
  exact hvx (h.hstrong W hw hstep x hx v hv (fun y hy hyD => hz _ hy (hsub hyD)))

end
end DFAG
end

section
namespace DFAG
noncomputable section
open DFA Finset Module
variable {α σ τ ι β : Type} [Fintype α] [DecidableEq α] [Nonempty α]
  [DecidableEq β] [DecidableEq ι] [Fintype ι]

variable {c : ι → α → β} {K R : Finset ι} {t : α → τ} {e : α → σ}
    {G T : Finset (α → α)} {X : Finset α} {U Q P : Submodule ℝ (α → ℝ)}
    {Y : (α → α) → Submodule ℝ (α → ℝ)}

lemma map_gain {S L : Submodule ℝ (α → ℝ)} (p : Module.End ℝ (α → ℝ))
    (h : ∀ v ∈ S, p v ∈ L → v = 0) :
    finrank ℝ L + finrank ℝ S ≤ finrank ℝ ↥(L ⊔ S.map p) := by
  have hzero : L ⊓ S.map p = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr ?_
    intro v hv
    obtain ⟨hl, w, hw,rfl⟩ := hv
    rw [h w hw hl,map_zero]
  let r : S →ₗ[ℝ] S.map p := (p.comp S.subtype).codRestrict (S.map p)
    (fun v => ⟨v.val,v.property,rfl⟩)
  have hr : Function.Injective r := by
    intro x y he
    have hh : p x = p y := congrArg Subtype.val he
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply h _ (S.sub_mem x.property y.property)
    rw [map_sub,hh,sub_self]
    exact L.zero_mem
  have hrd := LinearMap.finrank_le_finrank_of_injective hr
  have hd := Submodule.finrank_sup_add_finrank_inf_eq L (S.map p)
  rw [hzero, finrank_bot] at hd
  omega

lemma sup_gain {L : Submodule ℝ (α → ℝ)} {s : α → σ} {D : Finset σ}
    (h : L ≤ cellPure X s t D) :
    finrank ℝ L + cellRank X s t U D ≤ finrank ℝ ↥(U ⊔ L) := by
  have hd := Submodule.finrank_sup_add_finrank_inf_eq U L
  have hi := Submodule.finrank_mono (inf_le_inf_left U h)
  have hi' := Submodule.finrank_mono (show U ⊓ L ≤ U from inf_le_left)
  unfold cellRank
  omega

section
variable [DecidableEq σ]

def localClip (s : α → σ) (i : σ) : Module.End ℝ (α → ℝ) :=
  clip (univ.filter (fun x => s x = i))

@[simp] lemma localClip_apply (s : α → σ) (i : σ) (v : α → ℝ) (x : α) :
    localClip s i v x = if s x = i then v x else 0 := by
  simp [localClip]

def localSpan (s : α → σ) (Q S : Submodule ℝ (α → ℝ)) (C : Finset σ) :
    Submodule ℝ (α → ℝ) := Q ⊔ ⨆ j ∈ C, S.map (localClip s j)

lemma localSpan_pure {s : α → σ} (hs : ∀ x y, t x = t y → s x = s y)
    (hq : ∀ v ∈ Q, ∀ x y, t x = t y → v x = v y)
    {C D : Finset σ} (h : ∀ i ∈ D, i ∉ C)
    (S : Submodule ℝ (α → ℝ)) :
    localSpan s Q S C ≤ cellPure X s t D := by
  refine sup_le ?_ (iSup₂_le ?_)
  · exact fun v hv x _ y _ _ ht => hq v hv x y ht
  intro i hi v hv x _ y _ hd ht
  obtain ⟨v,hv,rfl⟩ := hv
  have hx : s x ≠ i := fun he => h _ hd (he.symm ▸ hi)
  have hy : s y ≠ i := fun he => hx ((hs x y ht).trans he)
  simp [hx,hy]

lemma localSpan_gain {s : α → σ} (hs : ∀ x y, t x = t y → s x = s y)
    (hq : ∀ v ∈ Q, ∀ x y, t x = t y → v x = v y)
    {C : Finset σ} {S : Submodule ℝ (α → ℝ)}
    (h : ∀ i ∈ C, ∀ v ∈ S, v ∈ cellPure X s t {i} → v = 0) :
    finrank ℝ Q + C.card * finrank ℝ S ≤ finrank ℝ (localSpan s Q S C) := by
  induction C using Finset.induction_on with
  | empty =>
    simp only [card_empty,zero_mul,add_zero]
    exact Submodule.finrank_mono le_sup_left
  | @insert i C hi ih =>
    have hsub : localSpan s Q S C ⊔ S.map (localClip s i) ≤ localSpan s Q S (insert i C) := by
      refine sup_le (sup_le le_sup_left (iSup₂_le ?_)) ?_
      · exact fun j hj => le_sup_of_le_right (le_iSup₂_of_le j (mem_insert_of_mem hj) le_rfl)
      · exact le_sup_of_le_right (le_iSup₂_of_le i (mem_insert_self _ _) le_rfl)
    have hpur : localSpan s Q S C ≤ cellPure X s t {i} :=
      localSpan_pure hs hq (by simpa using hi) S
    have hh : ∀ v ∈ S, localClip s i v ∈ localSpan s Q S C → v = 0 := by
      intro v hv hm
      apply h i (mem_insert_self _ _) v hv
      intro x hx y hy hx' ht
      have hh := hpur hm x hx y hy hx' ht
      have he := mem_singleton.mp hx'
      simpa [he, (hs x y ht).symm] using hh
    have hdim := (map_gain _ hh).trans (Submodule.finrank_mono hsub)
    have hold := ih (fun j hj => h j (mem_insert_of_mem hj))
    rw [card_insert_of_notMem hi, Nat.succ_mul]
    omega

end

lemma SiteData.local_gain (h : SiteData c K R t e G X U Q P)
    {A C : Finset (ι → Option β)} (hA : A = X.image (profile c R)) (hC : C ⊆ A)
    {v : α → ℝ} (hv : v ∈ U) (hne : ∃ x ∈ X, v x ≠ 0)
    (hz : ∀ x ∈ X, profile c R x ∈ A \ C → v x = 0)
    {S : Submodule ℝ (α → ℝ)}
    (hi : ∀ i ∈ C, ∀ u ∈ S, u ∈ cellPure X (profile c R) t {i} → u = 0) :
    finrank ℝ Q + 1 + (activeAxes R A).card + C.card * finrank ℝ S ≤
      finrank ℝ ↥(U ⊔ localSpan (profile c R) Q S C) + C.card := by
  have hr := h.rank_rule hA sdiff_subset hv hne hz
  rw [Finset.sdiff_sdiff_eq_self hC] at hr
  have hd := localSpan_gain h.hts h.hpure hi
  have hs := sup_gain (U := U) (X := X) (D := A \ C)
    (localSpan_pure h.hts h.hpure (fun _ hj => (mem_sdiff.mp hj).2) (C := C) S)
  omega

lemma SiteData.local_le (h : SiteData c K R t e G X U Q P)
    {S : Submodule ℝ (α → ℝ)} (hs : S ≤ U) (C : Finset (ι → Option β)) :
    localSpan (profile c R) Q S C ≤ P := by
  refine sup_le h.hqp (iSup₂_le ?_)
  intro i _ v hv
  obtain ⟨u,hu,rfl⟩ := hv
  exact h.hloc i u (hs hu)

def delta (b : α → α) : Module.End ℝ (α → ℝ) := pull b - LinearMap.id

@[simp] lemma delta_apply (b : α → α) (v : α → ℝ) :
    delta b v = pull b v - v := rfl

lemma SiteData.hall (h : SiteData c K R t e G X U Q P)
    (hh : HallData G T Y U P)
    {L : Submodule ℝ (α → ℝ)} (hl : L ≤ P)
    {B : Finset (α → α)} (hb : B ⊆ T)
    (hm : ∀ i ∈ T, ∃ f ∈ Submodule.span ℝ (delta '' (B : Set (α → α))),
      ∀ v ∈ L, delta i v = f v) :
    finrank ℝ ↥(U ⊔ L) + T.card ≤ finrank ℝ P + B.card := by
  refine geom_hall P U L Y delta T h.hup hl hh.hy ?_ ?_ ?_ B hb hm
  · exact fun i hi v hv => U.sub_mem (h.hinv i (hh.ht hi) v hv) hv
  · exact fun i hi k hk hki v hv => (Y k).sub_mem (hh.hi k hk i (hh.ht hi) hki v hv) hv
  intro J hJ hne
  by_contra hn
  let W := U ⊔ ⨆ j ∈ J, Y j
  have hUW : U ≤ W := le_sup_left
  have hYW (j) (hj : j ∈ J) : Y j ≤ W := le_sup_of_le_right (le_iSup₂_of_le j hj le_rfl)
  have hle : W ≤ U := by
    refine hh.hmax W hUW
      (sup_le le_sup_left (le_sup_of_le_right (iSup₂_le
        (fun j hj => le_iSup₂_of_le j (hJ hj) le_rfl)))) ?_
    intro f hf
    suffices h : W ≤ W.comap (pull f) from fun _ hu => h hu
    refine sup_le (fun u hu => hUW (h.hinv f hf u hu)) (iSup₂_le ?_)
    intro j hj v hv
    by_cases hne : j ≠ f
    · exact hYW j hj (hh.hi j (hJ hj) f hf hne v hv)
    have heq : j = f := not_not.mp hne
    subst j
    have hh' : delta f v ∈ W := by
      by_contra hn'
      exact hn ⟨f,hj,v,hv,hn'⟩
    have he := W.add_mem hh' (hYW _ hj hv)
    rw [delta_apply, sub_add_cancel] at he
    exact he
  obtain ⟨j,hj⟩ := hne
  exact hh.hn j (hJ hj) ((hYW j hj).trans hle)

lemma SiteData.hall_fixed (h : SiteData c K R t e G X U Q P)
    (hh : HallData G T Y U P)
    {L : Submodule ℝ (α → ℝ)} (hl : L ≤ P)
    (hm : ∀ i ∈ T, ∀ v ∈ L, pull i v = v) :
    finrank ℝ ↥(U ⊔ L) + T.card ≤ finrank ℝ P := by
  have hz : ∀ i ∈ T, ∃ f ∈ Submodule.span ℝ (delta '' (↑(∅ : Finset (α → α)) : Set (α → α))),
      ∀ v ∈ L, delta i v = f v :=
    fun i hi => ⟨0, Submodule.zero_mem _,fun v hv => by simp [hm i hi v hv]⟩
  simpa using h.hall hh hl (empty_subset _) hz

end
end DFAG
end

section
namespace DFAG
noncomputable section
open DFA Finset Module
variable {α σ τ ι β : Type} [Fintype α] [DecidableEq α] [Nonempty α]
  [DecidableEq β] [DecidableEq ι] [Fintype ι]

variable {c : ι → α → β} {K R : Finset ι} {t : α → τ} {e : α → σ}
    {G T : Finset (α → α)} {X : Finset α} {U Q P : Submodule ℝ (α → ℝ)}
    {Y : (α → α) → Submodule ℝ (α → ℝ)}

lemma SiteData.commute (h : SiteData c K R t e G X U Q P)
    {b : α → α} (hb : ∀ x, t (b x) = t x)
    (j : ι → Option β) (v : α → ℝ) :
    delta b (localClip (profile c R) j v) = localClip (profile c R) j (delta b v) := by
  ext x
  have he := h.hts _ _ (hb x)
  by_cases hx : profile c R x = j <;> simp [he,hx]

lemma SiteData.delta_pure (h : SiteData c K R t e G X U Q P)
    {b : α → α} (hb : ∀ x, t (b x) = t x) {u : α → ℝ} (hu : u ∈ Q) :
    delta b u = 0 := by
  ext x
  exact sub_eq_zero.mpr (h.hpure u hu _ _ (hb x))

lemma SiteData.fixed_local (h : SiteData c K R t e G X U Q P)
    {b : α → α} (hb : ∀ x, t (b x) = t x)
    {S : Submodule ℝ (α → ℝ)} (hs : ∀ v ∈ S, pull b v = v)
    {C : Finset (ι → Option β)} {u : α → ℝ} (hu : u ∈ localSpan (profile c R) Q S C) :
    pull b u = u := by
  have hle : localSpan (profile c R) Q S C ≤ LinearMap.ker (delta b) := by
    refine sup_le (fun _ hv => h.delta_pure hb hv) (iSup₂_le ?_)
    intro i _ v hv
    obtain ⟨v,hv,rfl⟩ := hv
    rw [LinearMap.mem_ker, h.commute hb, delta_apply, hs v hv, sub_self,map_zero]
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hle hu))

theorem fixed_moved (h : SiteData c K R t e G X U Q P) (hh : HallData G T Y U P)
    (hfix : ∀ b ∈ T, ∀ x, t (b x) = t x)
    (q : α → ℝ) (hq : q ∈ U) (hqt : ∀ b ∈ T, pull b q = q)
    (f : α → α) (hf : f ∈ G) (hfq : ∀ x ∈ X, t (f x) = t x)
    (hchange : ∃ x ∈ X, q (f x) ≠ q x) :
    finrank ℝ Q + 1 + (activeAxes R (X.image (profile c R))).card + T.card ≤ finrank ℝ P := by

  classical
  let s := profile c R
  let A := X.image s
  let C := A.filter (fun i => ∃ x ∈ X, s x = i ∧ q (f x) ≠ q x)
  let S := Submodule.span ℝ ({q} : Set (α → ℝ))
  have hC : C ⊆ A := filter_subset _ _
  have hs : S ≤ U := (Submodule.span_singleton_le_iff_mem q U).mpr hq
  have hn : q ≠ 0 := by
    obtain ⟨x,_,hne⟩ := hchange
    rintro rfl
    exact hne rfl
  have hi : ∀ i ∈ C, ∀ v ∈ S, v ∈ cellPure X (profile c R) t {i} → v = 0 := by
    intro i hi v hv hp
    obtain ⟨_,x,hx,rfl,hne⟩ := mem_filter.mp hi
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hv
    have hh := hp x hx (f x) (h.hclosed f hf x hx) (mem_singleton_self _) (hfq x hx).symm
    change a * q x = a * q (f x) at hh
    by_cases ha : a = 0
    · simp [ha]
    exact (hne (mul_left_cancel₀ ha hh.symm)).elim
  have hv : delta f q ∈ U := U.sub_mem (h.hinv f hf q hq) hq
  have hne : ∃ x ∈ X, delta f q x ≠ 0 := by
    obtain ⟨x,hx,hne⟩ := hchange
    exact ⟨x,hx,sub_ne_zero.mpr hne⟩
  have hz : ∀ x ∈ X, s x ∈ A \ C → delta f q x = 0 := by
    intro x hx hd
    apply sub_eq_zero.mpr
    by_contra hn
    obtain ⟨ha,hc⟩ := mem_sdiff.mp hd
    exact hc (mem_filter.mpr ⟨ha,x,hx,rfl,hn⟩)
  have hg := h.local_gain (A := A) rfl hC hv hne hz hi
  have hd : finrank ℝ S = 1 := finrank_span_singleton hn
  rw [hd,mul_one] at hg
  have hm (b) (hb : b ∈ T) : ∀ u ∈ S, pull b u = u := by
    intro u hu
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [map_smul,hqt b hb]
  have hhall := h.hall_fixed hh (h.local_le hs C)
    (fun b hb _ hu => h.fixed_local (hfix b hb) (hm b hb) hu)
  change finrank ℝ Q + 1 + (activeAxes R A).card + T.card ≤ finrank ℝ P
  omega

end
end DFAG
end

section
namespace DFAG
noncomputable section
open DFA Finset Module
variable {α σ τ ι β : Type} [Fintype α] [DecidableEq α] [Nonempty α]
  [DecidableEq β] [DecidableEq ι] [Fintype ι]

variable {c : ι → α → β} {K R : Finset ι} {t : α → τ} {e : α → σ}
    {G T : Finset (α → α)} {X : Finset α} {U Q P : Submodule ℝ (α → ℝ)}
    {Y : (α → α) → Submodule ℝ (α → ℝ)}

def stable (T : Finset (α → α)) (S : Submodule ℝ (α → ℝ)) : Prop :=
  ∀ b ∈ T, ∀ u ∈ S, pull b u ∈ S

structure SimplePart (T : Finset (α → α)) (U S : Submodule ℝ (α → ℝ)) : Prop where
  le : S ≤ U
  ne : S ≠ ⊥
  inv : stable T S
  minimal : ∀ W : Submodule ℝ (α → ℝ), W ≤ S → W ≠ ⊥ → stable T W → W = S

lemma exists_simple (hu : U ≠ ⊥) (hi : stable T U) :
    ∃ S, SimplePart T U S := by
  classical
  let W (d : ℕ) := ∃ S : Submodule ℝ (α → ℝ),
    S ≤ U ∧ S ≠ ⊥ ∧ stable T S ∧ finrank ℝ S = d
  have hw : ∃ d, W d := ⟨_,U,le_rfl,hu,hi,rfl⟩
  obtain ⟨S,hS,hn,hs,hd⟩ := Nat.find_spec hw
  refine ⟨S,hS,hn,hs,?_⟩
  intro L hL hne hst
  by_contra he
  have hl := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hL he)
  have hmin := Nat.find_min' hw (m := finrank ℝ L) ⟨L,hL.trans hS,hne,hst,rfl⟩
  omega

variable {S : Submodule ℝ (α → ℝ)}

lemma SimplePart.ker_zero (hs : SimplePart T U S)
    (L : Submodule ℝ (α → ℝ)) (hi : stable T L)
    {w : α → ℝ} (hw : w ∈ S) (hn : w ∉ L)
    {v : α → ℝ} (hv : v ∈ S) (hl : v ∈ L) : v = 0 := by
  by_contra hne
  have hinv : stable T (S ⊓ L) :=
    fun b hb x hx => ⟨hs.inv b hb x hx.1,hi b hb x hx.2⟩
  have he := hs.minimal _ inf_le_left ((Submodule.ne_bot_iff _).mpr ⟨v,⟨hv,hl⟩,hne⟩) hinv
  have hm : w ∈ S ⊓ L := he.symm ▸ hw
  exact hn hm.2

lemma SimplePart.local_inj [DecidableEq σ] (hs : SimplePart T U S)
    (hno : ∀ q ∈ U, (∀ b ∈ T, pull b q = q) → q = 0)
    (hf : ∀ b ∈ T, ∀ x, t (b x) = t x)
    {s : α → σ} (ht : ∀ x y, t x = t y → s x = s y)
    {i : σ} (h : ∃ w ∈ S, ∃ x, s x = i ∧ w x ≠ 0) :
    ∀ v ∈ S, v ∈ cellPure univ s t {i} → v = 0 := by
  obtain ⟨w,hw,x,hx,hwx⟩ := h
  have he (b) (hb : b ∈ T) (y) : s (b y) = s y := ht _ _ (hf b hb y)
  let L := LinearMap.ker (localClip s i)
  have hn : w ∉ L := by
    intro hm
    have hh := congrFun (LinearMap.mem_ker.mp hm) x
    exact hwx (by simpa [hx] using hh)
  have hi : stable T L := by
    intro b hb u hu
    apply LinearMap.mem_ker.mpr
    ext y
    have hh := congrFun (LinearMap.mem_ker.mp hu) (b y)
    simpa [he b hb y] using hh
  intro v hv hp
  apply hno _ (hs.le hv)
  intro b hb
  apply sub_eq_zero.mp
  apply hs.ker_zero L hi hw hn (S.sub_mem (hs.inv b hb v hv) hv)
  apply LinearMap.mem_ker.mpr
  ext y
  by_cases hy : s y = i
  · have hh := hp y (mem_univ _) (b y) (mem_univ _) (mem_singleton.mpr hy) (hf b hb y).symm
    simp [hy, hh]
  · simp [hy]

lemma SimplePart.some_nonzero (hs : SimplePart T U S) :
    ∃ v ∈ S, ∃ x : α, v x ≠ 0 := by
  obtain ⟨v,hv,hne⟩ := (Submodule.ne_bot_iff _).mp hs.ne
  refine ⟨v,hv,?_⟩
  by_contra hn
  exact hne (funext fun x => by
    by_contra hx
    exact hn ⟨x,hx⟩)

lemma SiteData.reserve_bound (h : SiteData c K R t e G X U Q P)
    (hh : HallData G T Y U P)
    (hfix : ∀ b ∈ T, ∀ x, t (b x) = t x) (hs : SimplePart T U S)
    (C : Finset (ι → Option β)) :
    finrank ℝ ↥(U ⊔ localSpan (profile c R) Q S C) + T.card ≤
      finrank ℝ P + finrank ℝ S ^ 2 := by
  have hi : ∀ b ∈ T, ∀ u ∈ S, delta b u ∈ S :=
    fun b hb u hu => S.sub_mem (hs.inv b hb u hu) hu
  obtain ⟨B,hb,hcard,hspan⟩ := geom_reserve (localClip (profile c R)) Q S delta T
    (fun b hb _ hu => h.delta_pure (hfix b hb) hu) hi
    (fun b hb => h.commute (hfix b hb))
  refine le_trans (h.hall hh (h.local_le hs.le C) hb ?_) (Nat.add_le_add_left hcard _)
  intro b hb
  obtain ⟨f,hf,he⟩ := hspan b hb
  refine ⟨f,hf,fun u hu => he u ?_⟩
  have hle : localSpan (profile c R) Q S C ≤ Q ⊔ ⨆ j, S.map (localClip (profile c R) j) :=
    sup_le le_sup_left (le_sup_of_le_right (iSup₂_le fun j _ => le_iSup_of_le j le_rfl))
  exact hle hu

lemma SiteData.joint_gain (h : SiteData c K R t e G univ U Q P)
    (hs : S ≤ U) {A C : Finset (ι → Option β)} (hc : C.Nonempty)
    (hz : ∀ u ∈ S, ∀ x, profile c R x ∈ A \ C → u x = 0)
    (hi : ∀ i ∈ C, ∀ v ∈ S, v ∈ cellPure univ (profile c R) t {i} → v = 0) :
    finrank ℝ Q + finrank ℝ S + cellRank univ (profile c R) t U (A \ C) ≤
      finrank ℝ ↥(U ⊔ Q) := by
  obtain ⟨i,hi'⟩ := hc
  have hzero : ∀ v ∈ S, (LinearMap.id : Module.End ℝ (α → ℝ)) v ∈ Q → v = 0 := by
    intro v hv hq
    exact hi i hi' v hv (fun x _ y _ _ ht => h.hpure v hq x y ht)
  have hg := map_gain _ hzero
  rw [Submodule.map_id] at hg
  have hp : Q ⊔ S ≤ cellPure univ (profile c R) t (A \ C) := by
    refine sup_le ?_ ?_
    · exact fun v hv x _ y _ _ ht => h.hpure v hv x y ht
    · intro v hv x _ y _ hd ht
      rw [hz _ hv x hd, hz _ hv y (h.hts x y ht ▸ hd)]
  have he : U ⊔ (Q ⊔ S) ≤ U ⊔ Q :=
    sup_le le_sup_left (sup_le le_sup_right (hs.trans le_sup_left))
  exact le_trans (Nat.add_le_add_right hg _)
    ((sup_gain hp).trans (Submodule.finrank_mono he))

lemma reserve_arithmetic {s d : ℕ} (h : 0 < d) (hs : d < s) :
    d ^ 2 + s ≤ 1 + s * d := by
  have hle := Nat.mul_le_mul_right (d - 1) hs
  rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_one, Nat.mul_one, Nat.succ_mul] at hle
  have hm := Nat.mul_le_mul_left s h
  have hm' := Nat.mul_le_mul_left (d + 1) h
  rw [Nat.mul_one] at hm
  rw [Nat.mul_one, Nat.succ_mul] at hm'
  rw [pow_two]
  omega

theorem irreducible_bound (h : SiteData c K R t e G univ U Q P) (hh : HallData G T Y U P)
    (hfix : ∀ b ∈ T, ∀ x, t (b x) = t x)
    (hu : U ≠ ⊥) (hno : ∀ q ∈ U, (∀ b ∈ T, pull b q = q) → q = 0) :
    finrank ℝ Q + (activeAxes R (univ.image (profile c R))).card + T.card ≤ finrank ℝ P := by

  classical
  have hinv : stable T U := fun b hb => h.hinv b (hh.ht hb)
  obtain ⟨S,hs⟩ := exists_simple hu hinv
  obtain ⟨w,hw,x,hx⟩ := hs.some_nonzero
  let s := profile c R
  let A := univ.image s
  let C := A.filter (fun i => ∃ v ∈ S, ∃ y, s y = i ∧ v y ≠ 0)
  have hC : C ⊆ A := filter_subset _ _
  have hc : C.Nonempty :=
    ⟨s x, mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ x), w, hw,x,rfl,hx⟩⟩
  have hi : ∀ i ∈ C, ∀ v ∈ S, v ∈ cellPure univ s t {i} → v = 0 :=
    fun i hi => hs.local_inj hno hfix h.hts (mem_filter.mp hi).2
  have hz : ∀ u ∈ S, ∀ y, s y ∈ A \ C → u y = 0 := by
    intro u hu y hy
    obtain ⟨ha,hc⟩ := mem_sdiff.mp hy
    by_contra hn
    exact hc (mem_filter.mpr ⟨ha,u,hu,y,rfl,hn⟩)
  have hne : ∃ y ∈ univ, w y ≠ 0 := ⟨x,mem_univ x,hx⟩
  have hwz : ∀ y ∈ univ, s y ∈ A \ C → w y = 0 :=
    fun y _ hy => hz w hw y hy
  change finrank ℝ Q + (activeAxes R A).card + T.card ≤ finrank ℝ P
  by_cases hsize : C.card ≤ finrank ℝ S
  · have hg := h.joint_gain hs.le hc hz hi
    have hr := h.rank_rule (A := A) rfl sdiff_subset (hs.le hw) hne hwz
    rw [Finset.sdiff_sdiff_eq_self hC] at hr
    have hhall := h.hall_fixed hh h.hqp
      (fun b hb _ hu => sub_eq_zero.mp (h.delta_pure (hfix b hb) hu))
    omega
  · have hpos : 0 < finrank ℝ S :=
      Nat.pos_of_ne_zero (fun he => hs.ne (Submodule.finrank_eq_zero.mp he))
    have har := reserve_arithmetic hpos (lt_of_not_ge hsize)
    have hg := h.local_gain (A := A) rfl hC (hs.le hw) hne hwz hi
    have hhall := h.reserve_bound hh hfix hs C
    omega

end
end DFAG
end

section
namespace DFA
open Finset Module
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α] {F : Finset (α → α)}

def Stationary.Z (s : Stationary F) : Finset (α → α) :=
  s.A.filter fun i => (univ.image (s.c i)).card = 1

structure Retained (s : Stationary F) (O : Finset (α → α)) where
  I : Finset (α → α)
  T : Finset (α → α)
  K : Finset (α → α)
  R : Finset (α → α)
  B : Finset (α → α)
  hI : ∀ i, i ∈ I ↔ i ∈ s.A ∧ i ∉ s.Z ∧ Disjoint (s.J i) O
  hT : ∀ i, i ∈ T ↔ i ∈ I ∧ (s.J i).card = (univ.image (s.c i)).card
  htR : R ⊆ T
  htI : T ⊆ I
  hK : K ⊆ I
  hTK : I ⊆ T ∪ K
  hs : sparseOn s.c K R
  hc : tupleConnected s.c I
  hB : B ⊆ F
  hz : Disjoint B s.Z
  hBj : ∀ i ∈ I, Disjoint B (s.J i)
  keep : ∀ f ∈ B, ∀ x, profile s.c I (f x) = profile s.c I x
  keepO : ∀ f ∈ O, ∀ x, profile s.c I (f x) = profile s.c I x
  keepZ : ∀ f ∈ s.Z, ∀ x, profile s.c I (f x) = profile s.c I x
  hmove : ∀ f ∈ F, (∀ x, profile s.c R x = profile s.c R (f x)) ∨
    ∃ i ∈ R, ∀ x, profile s.c (K.erase i) x = profile s.c (K.erase i) (f x)
  varying : ∀ i ∈ I, 2 ≤ (univ.image (s.c i)).card
  bound : Fintype.card α + 2 ≤ tupleCount s.c I univ + drank s.p B + R.card + s.Z.card + O.card

lemma Stationary.mem_Z (s : Stationary F) {i : α → α} :
    i ∈ s.Z ↔ i ∈ s.A ∧ (univ.image (s.c i)).card = 1 :=
  mem_filter

lemma Stationary.J_eq_singleton (s : Stationary F) {i : α → α} (hi : i ∈ s.Z) :
    s.J i = {i} := by
  obtain ⟨ha,hc⟩ := s.mem_Z.mp hi
  apply Eq.symm
  apply eq_of_subset_of_card_le (singleton_subset_iff.mpr (s.rep i ha))
  rw [card_singleton,← hc]
  exact s.bound i ha

lemma Stationary.omit_bound (s : Stationary F) {I O : Finset (α → α)}
    (hi : ∀ i, i ∈ I ↔ i ∈ s.A ∧ i ∉ s.Z ∧ Disjoint (s.J i) O) :
    (s.A \ (I ∪ s.Z)).card ≤ O.card := by
  classical
  let L := s.A \ (I ∪ s.Z)
  have he (i) (h : i ∈ L) : ∃ f, f ∈ s.J i ∧ f ∈ O := by
    obtain ⟨ha,hn⟩ := mem_sdiff.mp h
    apply Finset.not_disjoint_iff.mp
    intro hd
    exact hn (mem_union.mpr (Or.inl ((hi i).mpr
      ⟨ha,fun hz => hn (mem_union.mpr (Or.inr hz)),hd⟩)))
  let f (i) := if h : i ∈ L then (he i h).choose else i
  have hf (i) (h : i ∈ L) : f i ∈ s.J i ∧ f i ∈ O := by
    simp only [f,dif_pos h]
    exact (he i h).choose_spec
  apply card_le_card_of_injOn f
  · exact fun i hi => (hf i hi).2
  intro i hi j hj hij
  by_contra hn
  have hd := s.disj i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).1 hn
  exact disjoint_left.mp hd (hf i hi).1 (hij.symm ▸ (hf j hj).1)

lemma Stationary.retained_eq (s : Stationary F) {I : Finset (α → α)}
    (ha : I ⊆ s.A) (hd : Disjoint I s.Z) :
    F.card = drank s.p (F \ (I ∪ s.Z).biUnion s.J) + (s.A \ (I ∪ s.Z)).card
      + s.Z.card + ∑ i ∈ I, (s.J i).card := by
  have hs : I ∪ s.Z ⊆ s.A :=
    union_subset ha (fun _ hz => (s.mem_Z.mp hz).1)
  have hr := s.rank _ hs
  have hz : (∑ i ∈ s.Z, (s.J i).card) = s.Z.card := by
    calc
      _ = ∑ _i ∈ s.Z, 1 := sum_congr rfl fun i hi => by rw [s.J_eq_singleton hi,card_singleton]
      _ = _ := by simp
  rw [sum_union hd,hz] at hr
  have ht := s.total
  have hc := card_sdiff_add_card_eq_card hs
  omega

lemma Stationary.single_change (s : Stationary F) {I : Finset (α → α)} (ha : I ⊆ s.A)
    (f : α → α) (hf : f ∈ F) (x : α) : singleChange s.c I x (f x) := by
  intro i hi hne j hj hji
  have hmi : f ∈ s.J i := by
    by_contra hn
    exact hne (s.keep i (ha hi) f (mem_sdiff.mpr ⟨hf,hn⟩) x).symm
  have hnm : f ∉ s.J j :=
    fun h => disjoint_left.mp (s.disj j (ha hj) i (ha hi) hji) h hmi
  exact (s.keep j (ha hj) f (mem_sdiff.mpr ⟨hf,hnm⟩) x).symm

lemma Stationary.move (s : Stationary F) {K R : Finset (α → α)}
    (hk : K ⊆ s.A) (hr : R ⊆ K) (f : α → α) (hf : f ∈ F) :
    (∀ x, profile s.c R x = profile s.c R (f x)) ∨
      ∃ i ∈ R, ∀ x, profile s.c (K.erase i) x = profile s.c (K.erase i) (f x) := by
  by_cases hm : ∃ i ∈ R, f ∈ s.J i
  · obtain ⟨i,hi,hmi⟩ := hm
    refine Or.inr ⟨i,hi,fun x => profile_eq_iff.mpr ?_⟩
    intro j hj
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    have hn : f ∉ s.J j :=
      fun h => disjoint_left.mp (s.disj j (hk hj) i (hk (hr hi)) hne) h hmi
    exact (s.keep j (hk hj) f (mem_sdiff.mpr ⟨hf,hn⟩) x).symm
  · refine Or.inl (fun x => profile_eq_iff.mpr ?_)
    intro i hi
    have hn : f ∉ s.J i := fun h => hm ⟨i,hi,h⟩
    exact (s.keep i (hk (hr hi)) f (mem_sdiff.mpr ⟨hf,hn⟩) x).symm

theorem exists_retained [Nonempty α] (s : Stationary F) (h : Strong F univ)
    (hn : Fintype.card α < F.card) (O : Finset (α → α)) (hO : O ⊆ F) :
    Nonempty (Retained s O) := by

  classical
  let I := s.A.filter (fun i => i ∉ s.Z ∧ Disjoint (s.J i) O)
  let T := I.filter (fun i => (s.J i).card = (univ.image (s.c i)).card)
  let B := F \ (I ∪ s.Z).biUnion s.J
  have hI (i) : i ∈ I ↔ i ∈ s.A ∧ i ∉ s.Z ∧ Disjoint (s.J i) O := mem_filter
  have hT (i) : i ∈ T ↔ i ∈ I ∧ (s.J i).card = (univ.image (s.c i)).card := mem_filter
  have ha : I ⊆ s.A := filter_subset _ _
  have htI : T ⊆ I := filter_subset _ _
  have hd : Disjoint I s.Z := disjoint_left.mpr fun i hi => ((hI i).mp hi).2.1
  have hc : tupleConnected s.c I := h.tupleConnected (s.single_change ha)
  let o := (s.A \ (I ∪ s.Z)).card
  have ho : o ≤ O.card := s.omit_bound hI
  have hb (i) (hi : i ∈ I) : (s.J i).card ≤ (univ.image (s.c i)).card :=
    s.bound i (ha hi)
  have he (i) (hi : i ∈ I \ T) : (s.J i).card < (univ.image (s.c i)).card := by
    obtain ⟨hi,hni⟩ := mem_sdiff.mp hi
    exact lt_of_le_of_ne (hb i hi) (fun h => hni ((hT i).mpr ⟨hi,h⟩))
  obtain ⟨K,hK,hKi,hs,hcount⟩ := hc.choose_sparse
    (J := I \ T) sdiff_subset (fun i => (s.J i).card) hb he (b := drank s.p B + o)
    (o := o) (s.retained_eq ha hd) hn
  let R := K \ (I \ T)
  have htR : R ⊆ T := by
    intro i hi
    obtain ⟨hik,hin⟩ := mem_sdiff.mp hi
    by_contra ht
    exact hin (mem_sdiff.mpr ⟨hK hik,ht⟩)
  have hTK : I ⊆ T ∪ K := by
    intro i hi
    by_cases ht : i ∈ T
    · exact mem_union.mpr (Or.inl ht)
    exact mem_union.mpr (Or.inr (hKi (mem_sdiff.mpr ⟨hi,ht⟩)))
  have hB : B ⊆ F := sdiff_subset
  have hz : Disjoint B s.Z := by
    refine disjoint_left.mpr ?_
    intro i hi hzi
    exact (mem_sdiff.mp hi).2 (mem_biUnion.mpr
      ⟨i,mem_union.mpr (Or.inr hzi),s.rep i (s.mem_Z.mp hzi).1⟩)
  have hBj (i) (hi : i ∈ I) : Disjoint B (s.J i) := by
    refine disjoint_left.mpr ?_
    intro f hf hfi
    exact (mem_sdiff.mp hf).2 (mem_biUnion.mpr ⟨i,mem_union.mpr (Or.inl hi),hfi⟩)
  refine ⟨I,T,K,R,B,hI,hT,htR,htI,hK,hTK,hs,hc,hB,hz,hBj,?_,?_,?_,
    s.move (hK.trans ha) hs.1,?_,?_⟩
  · intro f hf x
    refine profile_eq_iff.mpr ?_
    intro i hi
    exact s.keep i (ha hi) f (mem_sdiff.mpr ⟨hB hf,disjoint_left.mp (hBj i hi) hf⟩) x
  · intro f hf x
    refine profile_eq_iff.mpr ?_
    intro i hi
    have hdis := ((hI i).mp hi).2.2
    exact s.keep i (ha hi) f (mem_sdiff.mpr
      ⟨hO hf,fun h => disjoint_left.mp hdis h hf⟩) x
  · intro f hf x
    refine profile_eq_iff.mpr ?_
    intro i hi
    have hf' := (s.mem_Z.mp hf).1
    have hm := s.rep f hf'
    have hne : f ≠ i := fun e => disjoint_left.mp hd hi (e ▸ hf)
    have hdis := s.disj f hf' i (ha hi) hne
    exact s.keep i (ha hi) f (mem_sdiff.mpr
      ⟨s.sub f hf' hm,disjoint_left.mp hdis hm⟩) x
  · intro i hi
    have hn : (univ.image (s.c i)).card ≠ 1 :=
      fun h => ((hI i).mp hi).2.1 (s.mem_Z.mpr ⟨ha hi,h⟩)
    have hp : 0 < (univ.image (s.c i)).card :=
      card_pos.mpr (univ_nonempty.image (s.c i))
    omega
  · rw [Nat.add_sub_cancel] at hcount
    exact hcount.trans (Nat.add_le_add_left ho _)

end
end DFA
end

section
namespace DFA
open Finset Module
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {F G : Finset (α → α)}

lemma maximal_avoiding (hn : ¬Syn G) :
    ∃ V : Submodule ℝ (α → ℝ), V ≠ ⊥ ∧ invCols G V ∧ avoidsPos V ∧
      ∀ W, V ≤ W → invCols G W → avoidsPos W → W ≤ V := by
  classical
  obtain ⟨U,hi,ha,v,hv,hne⟩ := exists_avoiding hn
  have hU : U ≠ ⊥ := by
    obtain ⟨x⟩ := ‹Nonempty α›
    intro he
    rw [he, Submodule.mem_bot] at hv
    exact hne x (congrFun hv x)
  let A := (range (Fintype.card α + 1)).filter fun n =>
    ∃ V : Submodule ℝ (α → ℝ), U ≤ V ∧ invCols G V ∧ avoidsPos V ∧ finrank ℝ V = n
  have hm (V : Submodule ℝ (α → ℝ)) (hl : U ≤ V) (hi : invCols G V)
      (ha : avoidsPos V) : finrank ℝ V ∈ A := by
    refine mem_filter.mpr ⟨mem_range.mpr ?_,V,hl,hi,ha,rfl⟩
    have hh := Submodule.finrank_le V
    rw [Module.finrank_pi] at hh
    exact Nat.lt_succ_of_le hh
  obtain ⟨d,hd,hmax⟩ := exists_max_image A id ⟨_,hm U le_rfl hi ha⟩
  obtain ⟨_,V,hUV,hvi,hva,rfl⟩ := mem_filter.mp hd
  refine ⟨V,fun he => hU (eq_bot_iff.mpr (he ▸ hUV)),hvi,hva,?_⟩
  intro W hVW hwi hwa
  by_contra hn
  exact not_lt_of_ge (hmax _ (hm W (hUV.trans hVW) hwi hwa))
    (Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge hVW hn))

lemma Stationary.Z_sub (s : Stationary F) : s.Z ⊆ F := by
  intro i hi
  have ha := (s.mem_Z.mp hi).1
  exact s.sub i ha (s.rep i ha)

lemma Stationary.Z_strong (s : Stationary F) {i : α → α} (hi : i ∈ s.Z) :
    Strong (F.erase i) univ := by
  obtain ⟨ha,hc⟩ := s.mem_Z.mp hi
  obtain ⟨x⟩ := ‹Nonempty α›
  obtain ⟨a,he⟩ := card_eq_one.mp hc
  have hall (z : α) : s.c i z = a := by
    have hz : s.c i z ∈ univ.image (s.c i) := mem_image_of_mem _ (mem_univ z)
    rwa [he,mem_singleton] at hz
  have hb : block (s.c i) x = univ := by
    ext z
    simp [hall]
  have hs := s.strong i ha x
  rwa [s.J_eq_singleton hi, sdiff_singleton_eq_erase, hb] at hs

lemma Stationary.Z_rates (s : Stationary F) {i : α → α} (hi : i ∈ s.Z)
    {p : α → ℝ} (hp : p ∈ s.P) : HasRates (F.erase i) p := by
  have hr := s.axis i (s.mem_Z.mp hi).1 p hp
  rwa [s.J_eq_singleton hi, sdiff_singleton_eq_erase] at hr

lemma Stationary.Z_avoids (s : Stationary F) (hm : Minimal F) :
    ∃ Y : (α → α) → Submodule ℝ (α → ℝ), ∀ b ∈ s.Z,
      Y b ≠ ⊥ ∧ invCols (F.erase b) (Y b) ∧ avoidsPos (Y b) ∧
      ∀ W, Y b ≤ W → invCols (F.erase b) W → avoidsPos W → W ≤ Y b := by
  classical
  have hd (b : α → α) (hb : b ∈ s.Z) := maximal_avoiding (hm.2 b (s.Z_sub hb))
  refine ⟨fun b => if hb : b ∈ s.Z then (hd b hb).choose else ⊥,?_⟩
  intro b hb
  simp only [dif_pos hb]
  exact (hd b hb).choose_spec

lemma Stationary.choose_trivial (s : Stationary F) (h : Strong F univ) (hm : Minimal F)
    (hz : s.Z.Nonempty) :
    ∃ a ∈ s.Z, ∃ Y : (α → α) → Submodule ℝ (α → ℝ),
      Y a ≠ ⊥ ∧ invCols (F.erase a) (Y a) ∧ Strong (F.erase a) univ ∧
      (∀ b ∈ s.Z, ∀ p ∈ s.P, ∀ u ∈ Y b, p ⬝ᵥ u = 0) ∧
      ∀ P : Submodule ℝ (α → ℝ), (∀ b ∈ s.Z, Y b ≤ P) →
        DFAG.HallData (F.erase a) (s.Z.erase a) Y (Y a) P := by

  classical
  obtain ⟨Y,hY⟩ := s.Z_avoids hm
  obtain ⟨a,ha,hmin⟩ := exists_min_image s.Z (fun b => finrank ℝ (Y b)) hz
  obtain ⟨hne,hi,havoid,hmax⟩ := hY a ha
  have hmean (b) (hb : b ∈ s.Z) (p) (hp : p ∈ s.P) : ∀ u ∈ Y b, p ⬝ᵥ u = 0 := by
    obtain ⟨_,hbi,hba,_⟩ := hY b hb
    exact fun _ hu => strong_mean (s.pos p hp) (s.Z_rates hb hp) (s.Z_strong hb) hbi hba hu
  refine ⟨a,ha,Y,hne,hi,s.Z_strong ha,hmean,?_⟩
  intro P hp
  refine ⟨erase_subset_erase a s.Z_sub, fun b hb => hp b (mem_of_mem_erase hb),?_,?_,?_⟩
  · intro b hb hle
    obtain ⟨hba,hb⟩ := mem_erase.mp hb
    have he : Y b = Y a := by
      by_contra hn
      exact not_lt_of_ge (hmin b hb)
        (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hn))
    apply hne
    refine inv_zero h hm.1 ?_ havoid
    intro f hf u hu
    by_cases hfa : f = a
    · have hfb : f ≠ b := hfa ▸ hba.symm
      rw [← he] at hu ⊢
      exact (hY b hb).2.1 f (mem_erase.mpr ⟨hfb,hf⟩) u hu
    exact hi f (mem_erase.mpr ⟨hfa,hf⟩) u hu
  · intro b hb f hf hbf
    exact (hY b (mem_of_mem_erase hb)).2.1 f (mem_erase.mpr ⟨hbf.symm,mem_of_mem_erase hf⟩)
  · intro W hleft hright hinv
    refine hmax W hleft hinv ?_
    let L : (α → ℝ) →ₗ[ℝ] ℝ := {
      toFun := fun u => s.p ⬝ᵥ u
      map_add' := fun _ _ => dotProduct_add _ _ _
      map_smul' := fun _ _ => dotProduct_smul _ _ _
    }
    have hker (b) (hb : b ∈ s.Z) : Y b ≤ LinearMap.ker L :=
      fun u hu => hmean b hb _ s.mem u hu
    have hw : W ≤ LinearMap.ker L := hright.trans (sup_le (hker _ ha)
      (iSup₂_le fun b hb => hker b (mem_of_mem_erase hb)))
    intro u hu
    by_contra hn
    have hpos : 0 < s.p ⬝ᵥ u := by
      exact sum_pos (fun x _ => mul_pos (s.pos _ s.mem x)
        (lt_of_not_ge (fun hx => hn ⟨x,hx⟩))) univ_nonempty
    exact hpos.ne' (hw hu)

end
end DFA
end

section
namespace DFA
open Finset
noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
  {G F : Finset (α → α)} {p : α → ℝ} {a b : α → α}
  {U W : Submodule ℝ (α → ℝ)}

lemma private_moved {c : α → α} {x : α} {u : α → ℝ}
    (hg : Strong G (block c x)) (hp : ∀ y, 0 < p y)
    (hu : clip (block c x) p ⬝ᵥ u = 0) (hne : u x ≠ 0) :
    ∃ f ∈ G, ∃ y ∈ block c x, u (f y) ≠ u y := by
  by_contra! hfix
  have hconst : ∀ y ∈ block c x, u y = u x := by
    apply hg (fun y => u y = u x) ⟨x, block_self c x, rfl⟩
    intro f hf y hy he
    exact (hfix f hf y hy).trans he
  have he : clip (block c x) p ⬝ᵥ u = mass p (block c x) * u x := by
    rw [pair_clip, mass, sum_mul]
    exact sum_congr rfl fun y hy => by rw [hconst y hy]
  rw [he] at hu
  exact hne ((mul_eq_zero.mp hu).resolve_left (mass_pos_on hp ⟨x,block_self c x⟩).ne')

lemma Stationary.private_witness (s : Stationary F) (h : Strong F univ)
    (hm : DFA.Minimal F) {i j : α → α} {x : α}
    (hi : i ∈ s.A) (hj : j ∈ s.A) (hne : i ≠ j)
    (hi' : (s.J i).card = (univ.image (s.c i)).card)
    (hj' : (s.J j).card = (univ.image (s.c j)).card)
    (hx : block (s.c j) x ⊆ block (s.c i) x) :
    ∃ U : Submodule ℝ (α → ℝ), invCols (F \ s.J i) U ∧
      (∀ r ∈ s.P, ∀ v ∈ U, r ⬝ᵥ v = 0) ∧
      (∀ v ∈ U, ∀ y, v y ≠ 0 → y ∈ block (s.c i) x) ∧
      ∃ q ∈ U, ∃ f ∈ F \ s.J i, ∃ y ∈ block (s.c i) x, q (f y) ≠ q y := by
  obtain ⟨g, hg, hh⟩ := choose_hitting h (s.sub i hi) (s.strong i hi) hi' x
  obtain ⟨V, hvi, hva, u, hu, hu'⟩ := exists_avoiding (hm.2 g (s.sub i hi hg))
  let B := block (s.c i) x
  let U := V.map (clip B)
  have hzero : ∀ r ∈ s.P, ∀ v ∈ V, clip B r ⬝ᵥ v = 0 :=
    fun r hr _ hv => s.private_mean hi hj hne hj' hx hg hh hvi hva hr hv
  have hc : ∀ f ∈ F \ s.J i, ∀ y, f y ∈ B ↔ y ∈ B :=
    keep_block (s.keep i hi) x
  have hclosed : invCols (F \ s.J i) U := by
    rintro f hf v ⟨w, hw, rfl⟩
    obtain ⟨hff, hfj⟩ := mem_sdiff.mp hf
    have hfg : f ∈ F.erase g :=
      mem_erase.mpr ⟨fun he => hfj (he.symm ▸ hg), hff⟩
    refine ⟨pull f w, hvi _ hfg _ hw, ?_⟩
    funext y
    simp only [pull_apply, clip_apply, hc f hf y]
  refine ⟨U, hclosed, ?_, ?_, clip B u, ⟨u, hu, rfl⟩, ?_⟩
  · rintro r hr v ⟨w, hw, rfl⟩
    have he := hzero _ hr _ hw
    rw [pair_clip] at he
    simpa [dotProduct, mul_ite] using he
  · rintro v ⟨w, hw, rfl⟩ y hy
    by_contra hn
    exact hy (by rw [clip_apply, if_neg hn])
  obtain ⟨f, hf, y, hy, he⟩ :=
    private_moved (s.strong i hi x) (s.pos _ s.mem) (hzero _ s.mem _ hu) (hu' x)
  refine ⟨f, hf, y, hy, ?_⟩
  rw [clip_apply, clip_apply, if_pos ((hc f hf y).mpr hy), if_pos hy]
  exact he

end
end DFA
end

section
namespace DFA
open Finset Module
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α] {F G B O : Finset (α → α)}
   {p u : α → ℝ} {U : Submodule ℝ (α → ℝ)} {X : Finset α} {s : Stationary F}

def killed (p : α → ℝ) (B : Finset (α → α)) : Submodule ℝ (α → ℝ) where
  carrier := {u | ∀ f ∈ B, D p f ⬝ᵥ u = 0}
  zero_mem' := fun f _ => dotProduct_zero _
  add_mem' := fun {u v} hu hv f hf => by rw [dotProduct_add,hu f hf,hv f hf,add_zero]
  smul_mem' := fun a u hu f hf => by rw [dotProduct_smul,hu f hf,smul_zero]

lemma mem_killed :
    u ∈ killed p B ↔ ∀ f ∈ B, p ⬝ᵥ pull f u = p ⬝ᵥ u := by
  change (∀ f ∈ B, D p f ⬝ᵥ u = 0) ↔ _
  simp only [D,sub_dotProduct,pair_push,sub_eq_zero]

lemma killed_rank (p : α → ℝ) (B : Finset (α → α)) :
    finrank ℝ (killed p B) + drank p B ≤ Fintype.card α := by
  let L := Submodule.span ℝ (D p '' (B : Set (α → α)))
  have hz : killed p B ⊓ L = ⊥ := by
    refine eq_bot_iff.mpr ?_
    intro u hu
    have hu' : ∀ f ∈ B, D p f ⬝ᵥ u = 0 := hu.1
    have hv (v : α → ℝ) (h : v ∈ L) : v ⬝ᵥ u = 0 := by
      induction h using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨f,hf,rfl⟩ := hx
        exact hu' f hf
      | zero => exact zero_dotProduct _
      | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, zero_add]
      | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]
    have he := hv u hu.2
    rw [Submodule.mem_bot]
    funext x
    exact mul_self_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
      (s := univ) (f := fun i => u i * u i) (fun i _ => mul_self_nonneg _)).mp he x (mem_univ _))
  have hr := Submodule.finrank_sup_add_finrank_inf_eq (killed p B) L
  rw [hz,finrank_bot,add_zero] at hr
  change finrank ℝ (killed p B) + finrank ℝ L ≤ _
  rw [← hr]
  simpa using Submodule.finrank_le (killed p B ⊔ L)

def pairForm (v : α → ℝ) : (α → ℝ) →ₗ[ℝ] ℝ where
  toFun p := p ⬝ᵥ v
  map_add' _ _ := add_dotProduct _ _ _
  map_smul' _ _ := smul_dotProduct _ _ _

lemma clip_pair_swap (p u : α → ℝ) (X : Finset α) :
    p ⬝ᵥ clip X u = clip X p ⬝ᵥ u := by
  rw [dotProduct_comm, pair_clip, pair_clip]
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma clipped_zero (s : Stationary F) (R : Retained s O)
    (hu : ∀ r ∈ s.P, r ⬝ᵥ u = 0)
    (I : Finset (α → α)) (hi : I ⊆ R.T) (x : α) (hq : p ∈ s.P) :
    p ⬝ᵥ clip (univ.filter fun y => profile s.c I y = profile s.c I x) u = 0 := by
  induction I using Finset.induction_on generalizing p with
  | empty => simpa [profile_eq_iff, dotProduct] using hu p hq
  | @insert i I hni ih =>
    obtain ⟨hit,hsub⟩ := insert_subset_iff.mp hi
    obtain ⟨hiI,he⟩ := (R.hT i).mp hit
    have ha := ((R.hI i).mp hiI).1
    let C := (univ.filter fun y => profile s.c I y = profile s.c I x)
    have h := s.restrict i ha he x p hq (pairForm (clip C u)) (fun r hr => ih hsub hr)
    change clip (block (s.c i) x) p ⬝ᵥ clip C u = 0 at h
    rw [← clip_pair_swap] at h
    refine Eq.trans ?_ h
    apply congrArg (fun v => p ⬝ᵥ v)
    funext y
    simp only [C,clip_apply,mem_filter,mem_univ,true_and,profile_eq_iff,mem_block,
      Finset.forall_mem_insert, ← ite_and]
    simp only [eq_comm]

lemma Retained.cell_mean (R : Retained s O)
    (hu : ∀ r ∈ s.P, r ⬝ᵥ u = 0)
    (I : Finset (α → α)) (hi : I ⊆ R.T) (z : (α → α) → Option α) :
    s.p ⬝ᵥ clip (univ.filter fun y => profile s.c I y = z) u = 0 := by
  by_cases h : ∃ x, profile s.c I x = z
  · obtain ⟨x,rfl⟩ := h
    exact clipped_zero s R hu I hi x s.mem
  · push Not at h
    simp [dotProduct,h]

lemma Retained.cell_pure_zero (R : Retained s O)
    (hu : ∀ r ∈ s.P, r ⬝ᵥ u = 0) (x : α)
    (h : ∀ y, profile s.c R.T x = profile s.c R.T y → u y ≠ 0 → u x = u y) :
    u x = 0 := by
  let C := (univ.filter fun y => profile s.c R.T y = profile s.c R.T x)
  have he := R.cell_mean hu _ (Finset.Subset.refl _) (profile s.c R.T x)
  rw [clip_pair_swap,pair_clip] at he
  have hn (y : α) (hy : y ∈ C) : 0 ≤ s.p y * u y * u x := by
    by_cases hz : u y = 0
    · simp [hz]
    rw [h _ (mem_filter.mp hy).2.symm hz,mul_assoc]
    exact mul_nonneg (s.pos _ s.mem y).le (mul_self_nonneg _)
  have hz : ∑ y ∈ C, s.p y * u y * u x = 0 := by rw [← sum_mul,he,zero_mul]
  have hx : x ∈ C := by simp [C]
  have hv := (sum_eq_zero_iff_of_nonneg hn).mp hz x hx
  rw [mul_assoc] at hv
  exact mul_self_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left (s.pos _ s.mem x).ne')

lemma Retained.hallcap (R : Retained s O) :
    finrank ℝ (killed s.p R.B) + 2 ≤
      finrank ℝ (fiberColumns (profile s.c R.I)) + R.R.card + s.Z.card + O.card := by
  rw [finrank_fiberColumns]
  have h := R.bound
  unfold tupleCount at h
  have := killed_rank s.p R.B
  omega

lemma Retained.q_le (R : Retained s O) :
    fiberColumns (profile s.c R.I) ≤ killed s.p R.B := by
  intro u hu
  refine mem_killed.mpr fun f hf => ?_
  have he : pull f u = u := funext fun x => mem_fiberColumns.mp hu _ _ (R.keep f hf x)
  rw [he]

lemma Retained.u_le (R : Retained s O) (hb : R.B ⊆ G) (hi : invCols G U)
    (hz : ∀ p ∈ s.P, ∀ v ∈ U, p ⬝ᵥ v = 0) : U ≤ killed s.p R.B := by
  intro v hv
  refine mem_killed.mpr fun f hf => ?_
  rw [hz _ s.mem _ (hi _ (hb hf) _ hv),hz _ s.mem _ hv]

lemma Retained.as_site (R : Retained s O)
    (hg : G ⊆ F) (hb : R.B ⊆ G) (hx : X.Nonempty)
    (hs : Strong G X) (hc : ∀ f ∈ G, ∀ x ∈ X, f x ∈ X)
    (hi : invCols G U) (hz : ∀ p ∈ s.P, ∀ v ∈ U, p ⬝ᵥ v = 0)
    (hup : ∀ v ∈ U, ∀ y, v y ≠ 0 → y ∈ X) :
    DFAG.SiteData s.c R.K R.R (profile s.c R.I) (profile s.c R.T) G X U
      (fiberColumns (profile s.c R.I)) (killed s.p R.B) := by
  have hri := R.htR.trans R.htI
  refine ⟨R.hs, R.hc.mono R.hK, fun _ _ e => profile_mono hri e,
    fun _ _ e => profile_mono R.htR e, ?_, ?_, hx,hs,hc,hi,?_,R.q_le, R.u_le hb hi hz,
    fun _ hv => mem_fiberColumns.mp hv,?_⟩
  · intro x y he hk
    refine profile_eq_iff.mpr fun i hi' => ?_
    rcases mem_union.mp (R.hTK hi') with h | h
    · exact profile_eq_iff.mp he i h
    · exact profile_eq_iff.mp hk i h
  · intro v hv x _ h
    refine R.cell_pure_zero (fun r hr => hz r hr v hv) x ?_
    exact fun y hy en => h y (hup _ hv _ en) hy en
  · intro f hf
    rcases R.hmove f (hg hf) with h | ⟨i,hi',he⟩
    · exact Or.inl fun x _ => h x
    · exact Or.inr ⟨i,hi',fun x _ => he x⟩
  · intro z v hv
    let C := univ.filter fun y => profile s.c R.R y = z
    refine mem_killed.mpr ?_
    intro f hf
    have he : pull f (clip C v) = clip C (pull f v) := by
      funext y
      simp only [pull_apply,clip_apply,C,mem_filter,mem_univ,profile_mono hri (R.keep f hf y)]
    rw [he,R.cell_mean (fun p hp => hz p hp _ (hi f (hb hf) v hv)) _ R.htR,
      R.cell_mean (fun p hp => hz p hp _ hv) _ R.htR]

lemma Retained.active (R : Retained s O) :
    (activeAxes R.R (univ.image (profile s.c R.R))).card = R.R.card := by
  have hr := R.htR.trans R.htI
  exact R.hc.active_card hr (fun i hi => R.varying i (hr hi))

lemma Retained.move_nonzero (R : Retained s O)
    (hs : Strong G X) (hu : ∀ p ∈ s.P, p ⬝ᵥ u = 0)
    (hsup : ∀ y, u y ≠ 0 → y ∈ X) (hne : u ≠ 0) :
    ∃ f ∈ G, ∃ y ∈ X, u (f y) ≠ u y := by
  by_contra! h
  apply hne
  funext x
  by_contra hn
  have hx := hsup x hn
  have all : ∀ y ∈ X, u x = u y :=
    hs (fun y => u x = u y) ⟨x,hx,rfl⟩ (fun f hf a ha e => e.trans (h f hf a ha).symm)
  exact hn (R.cell_pure_zero hu x (fun y _ hy => all y (hsup y hy)))

variable [Nonempty α]

lemma Stationary.no_trivial_case (s : Stationary F) (h : Strong F univ)
    (hm : Minimal F) (hn : Fintype.card α < F.card) (hz : s.Z.Nonempty) : False := by
  classical
  obtain ⟨a,ha,Y,hne,hi,hs,hmean,hall⟩ := s.choose_trivial h hm hz
  have sub {O} (R : Retained s O) : R.B ⊆ F.erase a := by
    intro f hf
    exact mem_erase.mpr ⟨fun e => disjoint_left.mp R.hz hf (e ▸ ha),R.hB hf⟩
  have hall' {O} (R : Retained s O) :=
    hall (killed s.p R.B) (by
      intro b hb
      by_cases e : b = a
      · subst b
        exact R.u_le (sub R) hi (hmean a ha)
      have hd := hall ⊤ (fun _ _ => le_top)
      have hbi : invCols R.B (Y b) := fun f hf =>
        hd.hi b (mem_erase.mpr ⟨e,hb⟩) f (sub R hf)
          (fun en => disjoint_left.mp R.hz hf (en ▸ hb))
      exact R.u_le (Subset.refl _) hbi (hmean b hb))
  have site {O} (R : Retained s O) :=
    R.as_site (erase_subset a F) (sub R) univ_nonempty hs
      (fun _ _ _ _ => mem_univ _) hi (hmean a ha) (fun _ _ _ _ => mem_univ _)
  have ht := card_erase_add_one ha
  obtain ⟨R⟩ := exists_retained s h hn ∅ (empty_subset _)
  have hno : ∀ q ∈ Y a, (∀ b ∈ s.Z.erase a, pull b q = q) → q = 0 := by
    intro q hq hfix
    by_contra hq0
    obtain ⟨f,hf,hchange⟩ := R.move_nonzero hs (fun p hp => hmean a ha p hp q hq)
      (fun _ _ => mem_univ _) hq0
    obtain ⟨R'⟩ := exists_retained s h hn {f} (singleton_subset_iff.mpr (mem_of_mem_erase hf))
    have hg := DFAG.fixed_moved (site R') (hall' R')
      (fun b hb => R'.keepZ b (mem_of_mem_erase hb))
      q hq hfix f hf (fun x _ => R'.keepO f (mem_singleton_self f) x) hchange
    rw [R'.active] at hg
    have hc := R'.hallcap
    rw [card_singleton] at hc
    omega
  have hg := DFAG.irreducible_bound (site R) (hall' R)
    (fun b hb => R.keepZ b (mem_of_mem_erase hb)) hne hno
  rw [R.active] at hg
  have hc := R.hallcap
  rw [card_empty] at hc
  omega

lemma Stationary.no_private_case (s : Stationary F) (h : Strong F univ)
    (hm : Minimal F) (hn : Fintype.card α < F.card) (hz : s.Z = ∅) : False := by
  classical
  obtain ⟨R⟩ := exists_retained s h hn ∅ (empty_subset _)
  have htwo : 2 ≤ R.R.card := by
    have hc := R.hallcap
    rw [hz,card_empty] at hc
    have hl := Submodule.finrank_mono R.q_le
    omega
  obtain ⟨i,hit,j,hjt,hne,x,hx,hvar⟩ := R.hc.maximal_block R.hK R.hs R.htR R.htI
    (fun k hk => R.varying k (R.htI hk)) htwo
  obtain ⟨hii,hic⟩ := (R.hT i).mp hit
  obtain ⟨hji,hjc⟩ := (R.hT j).mp hjt
  have hi := ((R.hI i).mp hii).1
  have hj := ((R.hI j).mp hji).1
  let G := F \ s.J i
  let X := block (s.c i) x
  have hs : Strong G X := s.strong i hi x
  have hk : ∀ f ∈ G, ∀ y, f y ∈ X ↔ y ∈ X := keep_block (s.keep i hi) x
  have hc : ∀ f ∈ G, ∀ y ∈ X, f y ∈ X := fun f hf y => (hk _ hf y).mpr
  obtain ⟨V,hinv,hmean,hsupp,q,hq,f,hf,hchange⟩ :=
    s.private_witness h hm hi hj hne hic hjc hx.1
  have hfF := (mem_sdiff.mp hf).1
  obtain ⟨R'⟩ := exists_retained s h hn {f} (singleton_subset_iff.mpr hfF)
  have hkeep : i ∈ R'.I := (R'.hI i).mpr
    ⟨hi,((R.hI i).mp hii).2.1,disjoint_singleton_right.mpr (mem_sdiff.mp hf).2⟩
  have hBG : R'.B ⊆ G := by
    intro k hk'
    exact mem_sdiff.mpr ⟨R'.hB hk',disjoint_left.mp (R'.hBj i hkeep) hk'⟩
  have hGF : G ⊆ F := sdiff_subset
  have hd := R'.as_site hGF hBG ⟨x,block_self _ _⟩ hs hc hinv hmean hsupp
  have lower := DFAG.fixed_moved hd (DFAG.HallData.empty _ _ _)
    (by simp) _ hq (by simp) f hf
    (fun y _ => R'.keepO _ (mem_singleton_self f) y) hchange
  have hsub : R'.T ⊆ R.T := by
    intro l hl
    obtain ⟨hli,hlc⟩ := (R'.hT l).mp hl
    obtain ⟨hla,hlz,_⟩ := (R'.hI l).mp hli
    exact (R.hT l).mpr ⟨(R.hI l).mpr ⟨hla,hlz,disjoint_empty_right _⟩,hlc⟩
  have hii' : R'.I ⊆ s.A := fun k h => ((R'.hI k).mp h).1
  have hcon := hs.tupleConnectedOn hc (fun g hg y _ => s.single_change hii' g (hGF hg) y)
  have hact := hcon.active_except (R'.htR.trans R'.htI) i
    (fun l hl => hvar l (hsub (R'.htR hl)))
  have cap := R'.hallcap
  rw [card_empty] at lower
  dsimp only [X] at hact
  rw [hz,card_empty,card_singleton] at cap
  omega

lemma bound_under_stationary (s : Stationary F) (h : Strong F univ)
    (hm : Minimal F) : F.card ≤ Fintype.card α := by
  by_contra! hn
  by_cases hz : s.Z.Nonempty
  · exact s.no_trivial_case h hm hn hz
  · exact s.no_private_case h hm hn (not_nonempty_iff_eq_empty.mp hz)

end
end DFA
end

section
namespace DFA
open OMA.S_erasure_minimal_synchronizing_dfa_alphabet_size
open Finset

lemma source_syn_iff {n : ℕ} (hn : 3 ≤ n) (F : Finset (Fin n → Fin n)) :
    IsSynchronizing F ↔ Syn F := by
  constructor
  · rintro ⟨w, _, hw, y, hy⟩
    exact ⟨w, hw, y, hy⟩
  rintro ⟨w, hw, y, hy⟩
  refine ⟨w, ?_, hw, y, hy⟩
  rintro rfl
  have he : (⟨0, by omega⟩ : Fin n) = ⟨1, by omega⟩ :=
    (hy _).trans (hy _).symm
  have hv := congrArg Fin.val he
  contradiction

lemma source_minimal_iff {n : ℕ} (hn : 3 ≤ n) (F : Finset (Fin n → Fin n)) :
    IsErasureMinimal F ↔ DFA.Minimal F := by
  simp only [IsErasureMinimal, DFA.Minimal, source_syn_iff hn]

lemma solution_of_strong
    (H : ∀ (γ : Type) [Fintype γ] [DecidableEq γ] [Nonempty γ]
      (A : Finset (γ → γ)), DFA.Minimal A → Strong A univ → A.card ≤ Fintype.card γ) :
    ∀ n : ℕ, 3 ≤ n →
      IsGreatest {k : ℕ | ∃ F : Finset (Fin n → Fin n), IsErasureMinimal F ∧ F.card = k} n := by
  intro n hn
  constructor
  · obtain ⟨F, hf, he⟩ := lower_bound n hn
    exact ⟨F, (source_minimal_iff hn F).mpr hf, he⟩
  rintro k ⟨F, hf, rfl⟩
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  simpa only [Fintype.card_fin] using bound_of_strong H F ((source_minimal_iff hn F).mp hf)

end DFA
end

theorem OMA.solution : type_of% @OMA.S_erasure_minimal_synchronizing_dfa_alphabet_size.main := by
  apply DFA.solution_of_strong
  intro α _ _ _ F hm hs
  obtain ⟨s⟩ := DFA.stationary_exists hs
  exact DFA.bound_under_stationary s hs hm
