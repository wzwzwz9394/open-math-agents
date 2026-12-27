import OMAReductions.R_arxiv_2502_05875_R1_H2_R2_H1_R1_H4_R1

/-!
# Rank three under finite strict separation

We order the roots by height, allowing any order on ties. In rank three,
the two simple roots reached after moving an adjacent pair to the base
of a chamber allow only one weak side for the remaining roots. This
gives the fourth corner needed to propagate a forced sign through a
finite arrangement. A conic rule at the arrival of each root is then
consistent and computes the required complete lattice.

The proof also gives the semidistributive identities and separating
finite complete quotients. The present step uses only the lattice.

For the theorem about weakly separable colourings see the discussion in
Barkley, Defant, Hersh, McCammond, McConville and Speyer, arXiv 2610.38849,
section 9. The separation hypothesis itself is left to the other steps.

Joint work of the theoretical, computational and independent researchers.
Order transport follows the argument of @bigdegenenergy in the first
reduction. The definitions in Spec162 reproduce the public statement.
-/

-- Spec162
section
namespace Spec162
abbrev RootSpace (I : Type*) := I →₀ ℝ
noncomputable def simpleRoot {I : Type*} (i : I) : RootSpace I := by
  classical
  exact Finsupp.single i 1
noncomputable def cartan {I : Type*} (M : CoxeterMatrix I) (i j : I) : ℝ :=
  if M i j = 0 then -2 else -2 * Real.cos (Real.pi / (M i j : ℝ))
noncomputable def reflect {I : Type*} (M : CoxeterMatrix I) (v : RootSpace I) (i : I) :
    RootSpace I :=
  v - (v.sum fun j z => z * cartan M j i) • simpleRoot i
def positiveRoots {I : Type*} (M : CoxeterMatrix I) : Set (RootSpace I) :=
  {v | (∀ i : I, 0 ≤ v i) ∧
    ∃ (i : I) (w : List I), w.foldl (reflect M) (simpleRoot i) = v}
def ClosedInRoots {I : Type*} (R B : Set (RootSpace I)) : Prop :=
  ∀ (u v : RootSpace I), u ∈ B → v ∈ B → ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b →
    a • u + b • v ∈ R → a • u + b • v ∈ B
abbrev Biclosed {I : Type*} (M : CoxeterMatrix I) :=
  {B : Set (RootSpace I) // B ⊆ positiveRoots M ∧
    ClosedInRoots (positiveRoots M) B ∧
    ClosedInRoots (positiveRoots M) (positiveRoots M \ B)}
def IsSemidistributive (L : Type*) [Lattice L] : Prop :=
  (∀ x y z : L, x ⊔ y = x ⊔ z → x ⊔ (y ⊓ z) = x ⊔ y) ∧
  (∀ x y z : L, x ⊓ y = x ⊓ z → x ⊓ (y ⊔ z) = x ⊓ y)
def HasSeparatingFiniteQuotients (L : Type*) [CompleteLattice L] : Prop :=
  ∀ x y : L, x ≠ y →
    ∃ (k : ℕ) (F : CompleteLattice (Fin k)),
      letI := F
      ∃ f : CompleteLatticeHom L (Fin k), Function.Surjective f ∧ f x ≠ f y
end Spec162
end

-- Traces161
section
namespace Traces161
variable {α : Type*}
def Closed (R : α → α → α → Prop) (F W : Set α) : Prop :=
  ∀ ⦃a b r⦄, a ∈ W → b ∈ W → r ∈ F → R a b r → r ∈ W
def Bi (R : α → α → α → Prop) (F W : Set α) : Prop :=
  W ⊆ F ∧ Closed R F W ∧ Closed R F (F \ W)
def cl (R : α → α → α → Prop) (F U : Set α) : Set α :=
  {r | ∀ W, U ⊆ W → Closed R F W → r ∈ W}
def Demand (R : α → α → α → Prop) (W : Set α) (x : α) : Prop :=
  ∃ a ∈ W, ∃ b ∈ W, R a b x
def Sources (R : α → α → α → Prop) (Ω F W : Set α) : Set α :=
  {r | r ∈ F ∧ ∃ Y, Bi R Ω Y ∧ Y ∩ F ⊆ W ∧ r ∈ Y}
def Obstruction (R : α → α → α → Prop) (Ω F : Set α) (x : α) (W : Set α) : Prop :=
  Bi R F W ∧ Demand R W x ∧ Demand R (F \ W) x ∧ W ⊆ cl R F (Sources R Ω F W)
variable {R : α → α → α → Prop} {F G U W V Ω : Set α} {x : α}
structure Regular (R : α → α → α → Prop) (F : Set α) (x : α) : Prop where
  fresh : x ∉ F
  symm : ∀ ⦃a b r⦄, R a b r → R b a r
  diag : ∀ ⦃a r⦄, R a a r → False
  extend : ∀ ⦃a p⦄, a ∈ F → p ∈ F → R a x p →
    ∃ b ∈ F, R a b p ∧ R a b x ∧ R p b x
theorem include_cl (R : α → α → α → Prop) (F U : Set α) :
    U ⊆ cl R F U := fun _ h _ he _ => he h
theorem cl_le (sub : U ⊆ W) (h : Closed R F W) : cl R F U ⊆ W :=
  fun _ hr => hr W sub h
theorem cl_closed (R : α → α → α → Prop) (F U : Set α) :
    Closed R F (cl R F U) := by
  intro a b r ha hb hr eq W sub close
  exact close (ha W sub close) (hb W sub close) hr eq
theorem cl_sub (R : α → α → α → Prop) (sub : U ⊆ F) :
    cl R F U ⊆ F := cl_le sub (fun _ _ _ _ _ h _ => h)
theorem cl_mono (sub : U ⊆ V) (incl : F ⊆ G) :
    cl R F U ⊆ cl R G V := by
  apply cl_le (sub.trans (include_cl R G V))
  exact fun _ _ _ ha hb hr h => cl_closed R G V ha hb (incl hr) h
theorem cl_id (R : α → α → α → Prop) (F U : Set α) :
    cl R F (cl R F U) = cl R F U :=
  Set.Subset.antisymm (cl_le Set.Subset.rfl (cl_closed R F U)) (include_cl _ _ _)
theorem Bi.flip (h : Bi R F W) : Bi R F (F \ W) := by
  refine ⟨(fun _ h => h.1), h.2.2, ?_⟩
  have eq : F \ (F \ W) = W := by
    apply Set.Subset.antisymm
    · intro r hr
      by_contra hn
      exact hr.2 ⟨hr.1, hn⟩
    · exact fun _ hr => ⟨h.1 hr, fun neg => neg.2 hr⟩
  rw [eq]
  exact h.2.1
theorem Bi.restrict (h : Bi R G W) (sub : F ⊆ G) : Bi R F (W ∩ F) := by
  refine ⟨Set.inter_subset_right, ?_, ?_⟩
  · intro a b r ha hb hr rel
    exact ⟨h.2.1 ha.1 hb.1 (sub hr) rel, hr⟩
  · intro a b r ha hb hr rel
    refine ⟨hr, fun mem => ?_⟩
    exact (@h.2.2 a b r ⟨sub ha.1,fun v => ha.2 ⟨v,ha.1⟩⟩
      ⟨sub hb.1,fun v => hb.2 ⟨v,hb.1⟩⟩ (sub hr) rel).2 mem.1
theorem Bi.no_both (h : Bi R G V) (s : F ⊆ G) (hx : x ∈ G)
    (pos : Demand R (V ∩ F) x) (neg : Demand R (F \ (V ∩ F)) x) : False := by
  obtain ⟨a,ha,b,hb,ab⟩ := pos
  obtain ⟨c,hc,d,hd,cd⟩ := neg
  exact (@h.2.2 c d x ⟨s hc.1, fun p => hc.2 ⟨p,hc.1⟩⟩
    ⟨s hd.1, fun p => hd.2 ⟨p,hd.1⟩⟩ hx cd).2 (h.2.1 ha.1 hb.1 hx ab)
end Traces161
end

-- Deletion161
section
namespace Traces161
variable {α : Type*} {R : α → α → α → Prop} {F W Q U Ω : Set α} {x y : α}
structure Cut (R : α → α → α → Prop) (F W Q : Set α) : Prop where
  low : Closed R F Q
  strict : Q ⊂ W
  top : ∀ ⦃V⦄, Closed R F V → Q ⊆ V → V ⊆ W → V ⊆ Q ∨ W ⊆ V
theorem Cut.from_one (q : Cut R F W Q) (hc : Closed R F W) (p : x ∈ W \ Q) :
    cl R F (insert x Q) = W := by
  have sub : insert x Q ⊆ W := Set.insert_subset p.1 q.strict.1
  have le := cl_le sub hc
  refine Set.Subset.antisymm le ?_
  rcases q.top (cl_closed _ _ _) ((Set.subset_insert x Q).trans (include_cl _ _ _)) le
    with h | h
  · exact (p.2 (h (include_cl _ _ _ (Set.mem_insert x Q)))).elim
  · exact h
theorem Cut.has_exit (q : Cut R F W Q) (hc : Closed R F W)
    (p : x ∈ W \ Q) (p' : y ∈ W \ Q) (ne : y ≠ x)
    (symm : ∀ ⦃a b r⦄, R a b r → R b a r) (diag : ∀ ⦃a r⦄, R a a r → False) :
    ∃ r ∈ W \ Q, r ≠ x ∧ ∃ a ∈ Q, R a x r := by
  by_contra hn
  have step : ∀ ⦃a r⦄, a ∈ Q → r ∈ F → R a x r → r ∈ insert x Q := by
    intro a r ha hr rel
    by_contra no
    apply hn
    exact ⟨r,⟨hc (q.strict.1 ha) p.1 hr rel,
      fun k => no (Set.mem_insert_of_mem _ k)⟩,
      fun e => no (Set.mem_insert_iff.mpr (.inl e)),a,ha,rel⟩
  have ok : Closed R F (insert x Q) := by
    intro a b r ha hb hr rel
    rcases Set.mem_insert_iff.mp ha with e | a' <;>
      rcases Set.mem_insert_iff.mp hb with f | b'
    · subst a
      subst b
      exact (diag rel).elim
    · subst a
      exact step b' hr (symm rel)
    · subst b
      exact step a' hr rel
    · exact Set.mem_insert_of_mem _ (q.low a' b' hr rel)
  have incl := cl_le Set.Subset.rfl ok
  rw [q.from_one hc p] at incl
  exact p'.2 ((Set.mem_insert_iff.mp (incl p'.1)).resolve_left ne)
theorem cuts_hit (fin : W.Finite) (hc : Closed R F W) (incl : U ⊆ W) :
    W ⊆ cl R F U ↔ ∀ Q, Cut R F W Q → ¬ U ⊆ Q := by
  constructor
  · exact fun sub _ q small => q.strict.2 (sub.trans (cl_le small q.low))
  intro all
  by_contra failure
  let S : Set (Set α) := {Q | Closed R F Q ∧ Q ⊂ W ∧ U ⊆ Q}
  have fs : S.Finite := fin.powerset.subset (fun _ q => q.2.1.1)
  have ns : S.Nonempty :=
    ⟨cl R F U,cl_closed _ _ _,⟨cl_le incl hc,failure⟩,include_cl _ _ _⟩
  obtain ⟨Q,hq⟩ := fs.exists_maximal ns
  have h : Q ∈ S := hq.1
  apply all Q _ h.2.2
  refine ⟨h.1,h.2.1,?_⟩
  intro V l sub le
  by_cases same : W ⊆ V
  · exact Or.inr same
  · exact Or.inl (hq.2 (show V ∈ S from ⟨l,⟨le,same⟩,h.2.2.trans sub⟩) sub)
theorem cut_test (fin : F.Finite) (bi : Bi R F W) :
    W ⊆ cl R F (Sources R Ω F W) ↔
      ∀ Q, Cut R F W Q → ∃ Y, Bi R Ω Y ∧ Y ∩ F ⊆ W ∧ ¬ Y ∩ F ⊆ Q := by
  have sub : Sources R Ω F W ⊆ W := by
    rintro r ⟨mem,Y,_,hy,hr⟩
    exact hy ⟨hr,mem⟩
  rw [cuts_hit (fin.subset bi.1) bi.2.1 sub]
  constructor
  · intro test Q q
    by_contra hn
    apply test Q q
    rintro r ⟨mem,Y,hy,le,hr⟩
    by_contra missing
    exact hn ⟨Y,hy,le,fun h => missing (h ⟨hr,mem⟩)⟩
  · intro test Q q forbidden
    obtain ⟨Y,hy,le,no⟩ := test Q q
    exact no (fun _ r => forbidden ⟨r.2,Y,hy,le,r.1⟩)
end Traces161
end

-- Extreme161
section
namespace Extreme161
open Traces161
variable {α : Type*} {R : α → α → α → Prop} {F W Q U : Set α} {r : α}
def Ex (R : α → α → α → Prop) (W : Set α) : Set α :=
  {r | r ∈ W ∧ ¬ Demand R W r}
theorem ex_subset (R : α → α → α → Prop) (W : Set α) : Ex R W ⊆ W :=
  fun _ h => h.1
theorem closed_diff_singleton_of_ex (hc : Closed R F W) (hr : r ∈ Ex R W) :
    Closed R F (W \ {r}) := by
  intro a b z ha hb hz rel
  refine ⟨hc ha.1 hb.1 hz rel, ?_⟩
  intro hzr
  have hzr' : z = r := Set.mem_singleton_iff.mp hzr
  subst hzr'
  exact hr.2 ⟨a, ha.1, b, hb.1, rel⟩
theorem mem_ex_of_closed_diff_singleton (hsub : W ⊆ F) (hr : r ∈ W)
    (hdiff : Closed R F (W \ {r}))
    (hsymm : ∀ ⦃a b z⦄, R a b z → R b a z)
    (hno_end : ∀ ⦃a b⦄, R a b a → False) :
    r ∈ Ex R W := by
  refine ⟨hr, ?_⟩
  rintro ⟨a, ha, b, hb, rel⟩
  by_cases har : a = r
  · subst har
    exact hno_end rel
  by_cases hbr : b = r
  · subst hbr
    exact hno_end (hsymm rel)
  exact (hdiff ⟨ha, har⟩ ⟨hb, hbr⟩ (hsub hr) rel).2 (Set.mem_singleton r)
theorem cut_diff_singleton_of_ex (hc : Closed R F W) (hr : r ∈ Ex R W) :
    Cut R F W (W \ {r}) := by
  refine ⟨closed_diff_singleton_of_ex hc hr, ?_, ?_⟩
  · refine ⟨Set.sdiff_subset, ?_⟩
    intro hsub
    exact (hsub hr.1).2 (Set.mem_singleton r)
  · intro V _ hqv hvw
    by_cases hrv : r ∈ V
    · right
      intro x hx
      by_cases hxr : x = r
      · exact hxr ▸ hrv
      · exact hqv ⟨hx, hxr⟩
    · left
      intro x hx
      refine ⟨hvw hx, ?_⟩
      intro hxr
      exact hrv (Set.mem_singleton_iff.mp hxr ▸ hx)
theorem ex_subset_of_cl (hc : Closed R F W) (hUW : U ⊆ W) (hgen : W ⊆ cl R F U) :
    Ex R W ⊆ U := by
  intro r hr
  by_contra hru
  have hsub : U ⊆ W \ {r} := fun x hx =>
    ⟨hUW hx, fun hxr => hru (Set.mem_singleton_iff.mp hxr ▸ hx)⟩
  exact ((cl_le hsub (closed_diff_singleton_of_ex hc hr)) (hgen hr.1)).2 (Set.mem_singleton r)
theorem cl_ex_eq_iff_cuts_singleton (fin : W.Finite) (hc : Closed R F W) (hsub : W ⊆ F)
    (hsymm : ∀ ⦃a b z⦄, R a b z → R b a z) (hno_end : ∀ ⦃a b⦄, R a b a → False) :
    cl R F (Ex R W) = W ↔ ∀ Q, Cut R F W Q → ∃ r ∈ W, Q = W \ {r} := by
  have heq : cl R F (Ex R W) = W ↔ W ⊆ cl R F (Ex R W) :=
    ⟨fun h => h.symm.subset, fun h => Set.Subset.antisymm (cl_le (ex_subset R W) hc) h⟩
  rw [heq, cuts_hit fin hc (ex_subset R W)]
  constructor
  · intro hall Q hQ
    have hnot : ¬ Ex R W ⊆ Q := hall Q hQ
    have hex : ∃ r, r ∈ Ex R W ∧ r ∉ Q := by
      by_contra h
      apply hnot
      intro r hr
      by_contra hrq
      exact h ⟨r, hr, hrq⟩
    obtain ⟨r, hr, hrq⟩ := hex
    refine ⟨r, hr.1, ?_⟩
    have hsubQ : Q ⊆ W \ {r} := fun x hx =>
      ⟨hQ.strict.1 hx, fun hxr => hrq (Set.mem_singleton_iff.mp hxr ▸ hx)⟩
    rcases hQ.top (closed_diff_singleton_of_ex hc hr) hsubQ Set.sdiff_subset with hle | hge
    · exact Set.Subset.antisymm hsubQ hle
    · exact ((hge hr.1).2 (Set.mem_singleton r)).elim
  · intro hsing Q hQ hExQ
    obtain ⟨r, hrW, rfl⟩ := hsing Q hQ
    have hrEx : r ∈ Ex R W := mem_ex_of_closed_diff_singleton hsub hrW hQ.low hsymm hno_end
    exact (hExQ hrEx).2 (Set.mem_singleton r)
theorem cl_ex_of_rank_decrease (hc : Closed R F W) (hsub : W ⊆ F) (φ : α → ℕ)
    (hdec : ∀ r ∈ W, Demand R W r → ∃ a ∈ W, ∃ b ∈ W, R a b r ∧ φ a < φ r ∧ φ b < φ r) :
    cl R F (Ex R W) = W := by
  refine Set.Subset.antisymm (cl_le (ex_subset R W) hc) ?_
  suffices key : ∀ n : ℕ, ∀ r ∈ W, φ r ≤ n → r ∈ cl R F (Ex R W) from
    fun r hr => key (φ r) r hr le_rfl
  intro n
  induction n with
  | zero =>
    intro r hr hle
    by_cases hdem : Demand R W r
    · obtain ⟨a, _, _, _, _, ha, _⟩ := hdec r hr hdem
      exact (Nat.not_lt_zero _ (lt_of_lt_of_le ha hle)).elim
    · exact include_cl R F (Ex R W) ⟨hr, hdem⟩
  | succ k ih =>
    intro r hr hle
    by_cases hdem : Demand R W r
    · obtain ⟨a, haW, b, hbW, habr, hfa, hfb⟩ := hdec r hr hdem
      have ha_cl : a ∈ cl R F (Ex R W) := ih a haW (Nat.le_of_lt_succ (lt_of_lt_of_le hfa hle))
      have hb_cl : b ∈ cl R F (Ex R W) := ih b hbW (Nat.le_of_lt_succ (lt_of_lt_of_le hfb hle))
      exact cl_closed R F (Ex R W) ha_cl hb_cl (hsub hr) habr
    · exact include_cl R F (Ex R W) ⟨hr, hdem⟩
theorem cl_ex_of_rank_increase (fin : W.Finite) (hc : Closed R F W) (hsub : W ⊆ F) (φ : α → ℕ)
    (hinc : ∀ r ∈ W, Demand R W r → ∃ a ∈ W, ∃ b ∈ W, R a b r ∧ φ r < φ a ∧ φ r < φ b) :
    cl R F (Ex R W) = W := by
  by_cases hne : W.Nonempty
  · have himg : (φ '' W).Finite := fin.image φ
    have himg_ne : (φ '' W).Nonempty := hne.image φ
    obtain ⟨M, _, hMmax⟩ := himg.exists_maximal himg_ne
    have hbound : ∀ x ∈ W, φ x ≤ M := by
      intro x hx
      by_contra hlt
      have hgt : M < φ x := Nat.lt_of_not_le hlt
      exact absurd (hMmax (Set.mem_image_of_mem φ hx) (Nat.le_of_lt hgt)) (Nat.not_le_of_gt hgt)
    refine cl_ex_of_rank_decrease hc hsub (fun x => M - φ x) ?_
    intro r hr hdem
    obtain ⟨a, haW, b, hbW, habr, hfa, hfb⟩ := hinc r hr hdem
    refine ⟨a, haW, b, hbW, habr, ?_, ?_⟩
    · exact Nat.sub_lt_sub_left (lt_of_lt_of_le hfa (hbound a haW)) hfa
    · exact Nat.sub_lt_sub_left (lt_of_lt_of_le hfb (hbound b hbW)) hfb
  · have hW : W = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    subst hW
    exact Set.Subset.antisymm (cl_le (ex_subset R ∅) hc) (Set.empty_subset _)
end Extreme161
end

-- AdditiveEx161
section
namespace AdditiveEx161
open Traces161 Extreme161
section Cone
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
def StrictPosBracket (a b r : V) : Prop :=
  (∀ t : ℝ, 0 < t → b ≠ t • a) ∧ ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ r = c • a + d • b
theorem StrictPosBracket.symm {a b r : V} (h : StrictPosBracket a b r) :
    StrictPosBracket b a r := by
  refine ⟨?_, ?_⟩
  · intro t ht hab
    have hinv : 0 < t⁻¹ := inv_pos.mpr ht
    apply h.1 t⁻¹ hinv
    rw [hab, inv_smul_smul₀ (ne_of_gt ht)]
  · obtain ⟨c, d, hc, hd, hr⟩ := h.2
    exact ⟨d, c, hd, hc, by rw [hr, add_comm]⟩
theorem StrictPosBracket.diag {a r : V} (h : StrictPosBracket a a r) : False :=
  h.1 1 one_pos (one_smul ℝ a).symm
theorem StrictPosBracket.no_end {φ : V →ₗ[ℝ] ℝ} {a b : V}
    (ha : 0 < φ a) (hb : 0 < φ b) (h : StrictPosBracket a b a) : False := by
  obtain ⟨c, d, hc, hd, hr⟩ := h.2
  by_cases hc1 : c < 1
  · have h1c : 0 < 1 - c := sub_pos.mpr hc1
    have hdiv : 0 < (1 - c) / d := div_pos h1c hd
    apply h.1 ((1 - c) / d) hdiv
    have hsub : (1 - c) • a = d • b := by
      rw [sub_smul, one_smul]
      exact sub_eq_of_eq_add' hr
    calc
      b = d⁻¹ • (d • b) := (inv_smul_smul₀ (ne_of_gt hd) b).symm
      _ = d⁻¹ • ((1 - c) • a) := by rw [hsub]
      _ = ((1 - c) / d) • a := by rw [smul_smul, div_eq_inv_mul]
  · have hge : 1 ≤ c := le_of_not_gt hc1
    have hφ : φ a = c * φ a + d * φ b := by
      have := congrArg φ hr
      simpa only [map_add, map_smul, smul_eq_mul] using this
    have hca : φ a ≤ c * φ a := le_mul_of_one_le_left (le_of_lt ha) hge
    have hdb : 0 < d * φ b := mul_pos hd hb
    exact lt_irrefl (φ a) (by
      calc φ a ≤ c * φ a := hca
        _ < c * φ a + d * φ b := lt_add_of_pos_right _ hdb
        _ = φ a := hφ.symm)
theorem cl_ex_of_unit_coeffs {F W : Set V} (fin : W.Finite)
    (hc : Closed StrictPosBracket F W) (hsub : W ⊆ F)
    (φ : V →ₗ[ℝ] ℝ) (hpos : ∀ x ∈ W, 0 < φ x)
    (hunit : ∀ a ∈ W, ∀ b ∈ W, ∀ r ∈ W, StrictPosBracket a b r →
      ∃ c d : ℝ, 1 ≤ c ∧ 1 ≤ d ∧ r = c • a + d • b) :
    cl StrictPosBracket F (Ex StrictPosBracket W) = W := by
  classical
  let Wfin : Finset V := fin.toFinset
  let rk : V → ℕ := fun x => (Wfin.filter (fun y => φ y < φ x)).card
  have hrk_lt : ∀ x ∈ W, ∀ y ∈ W, φ x < φ y → rk x < rk y := by
    intro x hx y hy hxy
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨?_, ?_⟩
    · intro z hz
      rw [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, lt_trans hz.2 hxy⟩
    · intro heq
      have hx_in : x ∈ Wfin.filter (fun z => φ z < φ y) := by
        rw [Finset.mem_filter]
        exact ⟨fin.mem_toFinset.mpr hx, hxy⟩
      rw [← heq, Finset.mem_filter] at hx_in
      exact lt_irrefl _ hx_in.2
  refine cl_ex_of_rank_decrease hc hsub rk ?_
  intro r hr hdem
  obtain ⟨a, haW, b, hbW, habr⟩ := hdem
  obtain ⟨c, d, hc1, hd1, heq⟩ := hunit a haW b hbW r hr habr
  have hφr : φ r = c * φ a + d * φ b := by
    have := congrArg φ heq
    simpa only [map_add, map_smul, smul_eq_mul] using this
  have hfa : φ a < φ r := by
    have h1 : φ a ≤ c * φ a := le_mul_of_one_le_left (le_of_lt (hpos a haW)) hc1
    have h2 : 0 < d * φ b := mul_pos (lt_of_lt_of_le zero_lt_one hd1) (hpos b hbW)
    calc φ a ≤ c * φ a := h1
      _ < c * φ a + d * φ b := lt_add_of_pos_right _ h2
      _ = φ r := hφr.symm
  have hfb : φ b < φ r := by
    have h1 : φ b ≤ d * φ b := le_mul_of_one_le_left (le_of_lt (hpos b hbW)) hd1
    have h2 : 0 < c * φ a := mul_pos (lt_of_lt_of_le zero_lt_one hc1) (hpos a haW)
    calc φ b ≤ d * φ b := h1
      _ < c * φ a + d * φ b := lt_add_of_pos_left _ h2
      _ = φ r := hφr.symm
  exact ⟨a, haW, b, hbW, habr, hrk_lt a haW r hr hfa, hrk_lt b hbW r hr hfb⟩
theorem cycle_coeff_prod_lt_one {k : ℕ} (φ : V →ₗ[ℝ] ℝ)
    (u p : Fin (k + 1) → V) (a b : Fin (k + 1) → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hu : ∀ i, 0 < φ (u i)) (hp : ∀ i, 0 < φ (p i))
    (hstep : ∀ i : Fin (k + 1),
      u ⟨(i.val + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ = a i • p i + b i • u i) :
    (∏ i : Fin (k + 1), b i) < 1 := by
  let succFin : Fin (k + 1) → Fin (k + 1) :=
    fun i => ⟨(i.val + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
  have hbij : Function.Bijective succFin := by
    refine (Finite.injective_iff_bijective).mp ?_
    intro i j hij
    have hval : (i.val + 1) % (k + 1) = (j.val + 1) % (k + 1) := congrArg Fin.val hij
    apply Fin.ext
    have hi : i.val < k + 1 := i.isLt
    have hj : j.val < k + 1 := j.isLt
    by_cases hi' : i.val + 1 < k + 1 <;> by_cases hj' : j.val + 1 < k + 1
    · rw [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at hval; omega
    · have hj_eq : j.val + 1 = k + 1 := by omega
      rw [Nat.mod_eq_of_lt hi', hj_eq, Nat.mod_self] at hval; omega
    · have hi_eq : i.val + 1 = k + 1 := by omega
      rw [hi_eq, Nat.mod_self, Nat.mod_eq_of_lt hj'] at hval; omega
    · omega
  have hlt : ∀ i : Fin (k + 1), b i * φ (u i) < φ (u (succFin i)) := by
    intro i
    have hφ : φ (u (succFin i)) = a i * φ (p i) + b i * φ (u i) := by
      have := congrArg φ (hstep i)
      simpa only [map_add, map_smul, smul_eq_mul] using this
    have hap : 0 < a i * φ (p i) := mul_pos (ha i) (hp i)
    calc b i * φ (u i) < a i * φ (p i) + b i * φ (u i) := lt_add_of_pos_left _ hap
      _ = φ (u (succFin i)) := hφ.symm
  have hprod_lt : (∏ i : Fin (k + 1), (b i * φ (u i))) < ∏ i : Fin (k + 1), φ (u (succFin i)) := by
    apply Finset.prod_lt_prod
    · intro i _; exact mul_pos (hb i) (hu i)
    · intro i _; exact le_of_lt (hlt i)
    · exact ⟨⟨0, Nat.succ_pos k⟩, Finset.mem_univ _, hlt ⟨0, Nat.succ_pos k⟩⟩
  have hperm : (∏ i : Fin (k + 1), φ (u (succFin i))) = ∏ i : Fin (k + 1), φ (u i) :=
    Fintype.prod_bijective succFin hbij _ _ (fun _ => rfl)
  rw [Finset.prod_mul_distrib, hperm] at hprod_lt
  have hUpos : 0 < ∏ i : Fin (k + 1), φ (u i) :=
    Finset.prod_pos (fun i _ => hu i)
  have hlt1 : (∏ i : Fin (k + 1), b i) * (∏ i : Fin (k + 1), φ (u i)) <
      1 * (∏ i : Fin (k + 1), φ (u i)) := by
    simpa only [one_mul] using hprod_lt
  exact lt_of_mul_lt_mul_right hlt1 (le_of_lt hUpos)
theorem exists_coeff_lt_one_of_cycle {k : ℕ} (φ : V →ₗ[ℝ] ℝ)
    (u p : Fin (k + 1) → V) (a b : Fin (k + 1) → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hu : ∀ i, 0 < φ (u i)) (hp : ∀ i, 0 < φ (p i))
    (hstep : ∀ i : Fin (k + 1),
      u ⟨(i.val + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ = a i • p i + b i • u i) :
    ∃ i : Fin (k + 1), b i < 1 := by
  by_contra h
  have hall : ∀ i : Fin (k + 1), 1 ≤ b i := fun i => le_of_not_gt (fun hi => h ⟨i, hi⟩)
  have hge : (1 : ℝ) ≤ ∏ i : Fin (k + 1), b i := by
    have := Finset.prod_le_prod (s := (Finset.univ : Finset (Fin (k + 1))))
      (f := fun _ => (1 : ℝ)) (g := b) (fun _ _ => zero_le_one) (fun i _ => hall i)
    simpa only [Finset.prod_const_one] using this
  exact not_lt_of_ge hge (cycle_coeff_prod_lt_one φ u p a b ha hb hu hp hstep)
end Cone
end AdditiveEx161
end

-- Slice159
section
noncomputable section
namespace Hidden159
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
def Closed (R A : Set V) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
    a • x + b • y ∈ R → a • x + b • y ∈ A
def Bi (R A : Set V) : Prop :=
  A ⊆ R ∧ Closed R A ∧ Closed R (R \ A)
def ties (R : Set V) (f : V →ₗ[ℝ] ℝ) : Set V := {x | x ∈ R ∧ f x = 0}
def addSide (R : Set V) (f : V →ₗ[ℝ] ℝ) (A : Set V) : Set V :=
  {x | x ∈ R ∧ (0 < f x ∨ x ∈ A)}
variable {R A : Set V} {f : V →ₗ[ℝ] ℝ}
theorem close_side (nz : (0 : V) ∉ R) (sub : A ⊆ ties R f)
    (cl : Closed (ties R f) A) : Closed R (addSide R f A) := by
  intro x hx y hy a b ha hb hr
  have nonneg {z} (hz : z ∈ addSide R f A) : 0 ≤ f z :=
    hz.2.elim le_of_lt (fun h => (sub h).2.ge)
  have nx := nonneg hx
  have ny := nonneg hy
  have lin : f (a • x + b • y) = a * f x + b * f y := by simp
  by_cases pos : 0 < f (a • x + b • y)
  · exact ⟨hr,Or.inl pos⟩
  have z : a * f x + b * f y = 0 :=
    le_antisymm (lin ▸ not_lt.mp pos) (add_nonneg (mul_nonneg ha nx) (mul_nonneg hb ny))
  have ht : a • x + b • y ∈ ties R f := ⟨hr,lin.trans z⟩
  refine ⟨hr,Or.inr ?_⟩
  have X (hp : 0 < a) : x ∈ A :=
    hx.2.resolve_left (fun h => (add_pos_of_pos_of_nonneg (mul_pos hp h) (mul_nonneg hb ny)).ne' z)
  have Y (hp : 0 < b) : y ∈ A :=
    hy.2.resolve_left (fun h => (add_pos_of_nonneg_of_pos (mul_nonneg ha nx) (mul_pos hp h)).ne' z)
  rcases ha.eq_or_lt with rfl|pa
  · rcases hb.eq_or_lt with rfl|pb
    · exact (nz (by simpa using hr)).elim
    · simpa only [zero_smul,zero_add] using
        cl y (Y pb) y (Y pb) 0 b le_rfl hb (by simpa only [zero_smul,zero_add] using ht)
  · rcases hb.eq_or_lt with rfl|pb
    · simpa only [zero_smul,add_zero] using
        cl x (X pa) x (X pa) a 0 ha le_rfl (by simpa only [zero_smul,add_zero] using ht)
    exact cl x (X pa) y (Y pb) a b ha hb ht
theorem bi_side (nz : (0 : V) ∉ R) (h : Bi (ties R f) A) : Bi R (addSide R f A) := by
  refine ⟨fun _ hx => hx.1,close_side nz h.1 h.2.1,?_⟩
  have e : R \ addSide R f A = addSide R (-f) (ties R f \ A) := by
    ext x
    simp only [addSide,ties,Set.mem_sdiff,Set.mem_ofPred_eq,LinearMap.neg_apply,neg_pos]
    have k (ha : x ∈ A) := (h.1 ha).2
    constructor
    · rintro ⟨hr,hn⟩
      rcases lt_or_eq_of_le (not_lt.mp (fun hp => hn ⟨hr,Or.inl hp⟩)) with hn'|hz
      · exact ⟨hr,Or.inl hn'⟩
      exact ⟨hr,Or.inr ⟨⟨hr,hz⟩,fun ha => hn ⟨hr,Or.inr ha⟩⟩⟩
    · rintro ⟨hr,hx⟩
      refine ⟨hr,fun hh => ?_⟩
      rcases hx with hn|⟨⟨-,hz⟩,hna⟩
      · exact hh.2.elim (not_lt.mpr hn.le) (fun ha => hn.ne (k ha))
      exact hh.2.elim (not_lt.mpr hz.le) hna
  rw [e]
  apply close_side nz
  · intro x hx
    exact ⟨hx.1.1,by simp [hx.1.2]⟩
  · have et : ties R (-f) = ties R f := by ext; simp [ties]
    rw [et]
    exact h.2.2
theorem restrict_bi {T : Set V} (ts : T ⊆ R) (h : Bi R A) : Bi T (T ∩ A) := by
  refine ⟨Set.inter_subset_left,?_,?_⟩
  · exact fun x hx y hy a b ha hb ht => ⟨ht,h.2.1 x hx.2 y hy.2 a b ha hb (ts ht)⟩
  intro x hx y hy a b ha hb ht
  have cx : x ∈ R \ A := ⟨ts hx.1,fun H => hx.2 ⟨hx.1,H⟩⟩
  have cy : y ∈ R \ A := ⟨ts hy.1,fun H => hy.2 ⟨hy.1,H⟩⟩
  exact ⟨ht,fun m => (h.2.2 x cx y cy a b ha hb (ts ht)).2 m.2⟩
end Hidden159
end
end

-- Window159
section
noncomputable section
namespace Hidden159
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
def core (R : Set V) (f g : V →ₗ[ℝ] ℝ) : Set V := ties (ties R f) g
def front (R : Set V) (f g : V →ₗ[ℝ] ℝ) : Set V :=
  addSide R f (addSide (ties R f) g ∅)
variable {R A T H : Set V} {f g : V →ₗ[ℝ] ℝ}
theorem mem_front {p : V} :
    p ∈ front R f g ↔ p ∈ R ∧ (0 < f p ∨ (f p = 0 ∧ 0 < g p)) := by
  simp only [front,addSide,ties,Set.mem_ofPred_eq,Set.notMem_empty,or_false]
  constructor
  · rintro ⟨h,hp|⟨⟨-,hf⟩,hg⟩⟩
    · exact ⟨h,Or.inl hp⟩
    exact ⟨h,Or.inr ⟨hf,hg⟩⟩
  rintro ⟨h,hp|⟨hf,hg⟩⟩
  · exact ⟨h,Or.inl hp⟩
  exact ⟨h,Or.inr ⟨⟨h,hf⟩,hg⟩⟩
theorem not_front {p : V} (hp : p ∈ core R f g) : p ∉ front R f g := by
  rw [mem_front]
  exact fun h => h.2.elim (not_lt.mpr hp.1.2.le) (fun k => (not_lt.mpr hp.2.le) k.2)
theorem refine_core (nz : (0 : V) ∉ R) (h : Bi (core R f g) A) :
    Bi R (front R f g ∪ A) := by
  have nzt : (0 : V) ∉ ties R f := fun hh => nz hh.1
  have e : front R f g ∪ A = addSide R f (addSide (ties R f) g A) := by
    ext x
    constructor
    · rintro (hp|ha)
      · exact ⟨hp.1,hp.2.imp_right fun h' => ⟨h'.1,h'.2.imp_right (fun k => k.elim)⟩⟩
      exact ⟨(h.1 ha).1.1,Or.inr ⟨(h.1 ha).1,Or.inr ha⟩⟩
    rintro ⟨hr,hp|⟨ht,hg|ha⟩⟩
    · exact Or.inl ⟨hr,Or.inl hp⟩
    · exact Or.inl ⟨hr,Or.inr ⟨ht,Or.inl hg⟩⟩
    exact Or.inr ha
  rw [e]
  exact bi_side nz (bi_side nzt h)
variable {U : V ≃ₗ[ℝ] V}
theorem image_mem (U : V ≃ₗ[ℝ] V) {z : V} {D : Set V} :
    U z ∈ U '' D ↔ z ∈ D := by
  constructor
  · rintro ⟨x,hx,e⟩
    rwa [← U.injective e]
  exact fun hz => ⟨z,hz,rfl⟩
theorem transfer_closed (e : ∀ x, x ∈ H ↔ U x ∈ T) (cl : Closed H A) :
    Closed T (U '' A) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb h
  have eq : U (a • x + b • y) = a • U x + b • U y := by simp
  exact ⟨_,cl x hx y hy a b ha hb ((e _).mpr (eq ▸ h : U (a • x + b • y) ∈ T)),eq⟩
theorem transfer (e : ∀ x, x ∈ H ↔ U x ∈ T) (h : Bi H A) : Bi T (U '' A) := by
  have eq : T \ U '' A = U '' (H \ A) := by
    ext y
    obtain ⟨x,rfl⟩ := U.surjective y
    simp only [Set.mem_sdiff,image_mem U,e x]
  refine ⟨?_,transfer_closed e h.2.1,eq.symm ▸ transfer_closed e h.2.2⟩
  rintro _ ⟨x,hx,rfl⟩
  exact (e x).mp (h.1 hx)
abbrev allBi (H : Set V) := {A : Set V // Bi H A}
abbrev window (R : Set V) (f g : V →ₗ[ℝ] ℝ) :=
  {A : Set V // Bi R A ∧ front R f g ⊆ A ∧ A ⊆ front R f g ∪ core R f g}
theorem mem_pull (e : ∀ x, x ∈ H ↔ U x ∈ core R f g)
    (h : Bi R A) : Bi H (H ∩ U ⁻¹' A) := by
  have e' : ∀ y, y ∈ core R f g ↔ U.symm y ∈ H := by
    intro y
    rw [e,U.apply_symm_apply]
  have s : core R f g ⊆ R := fun _ h => h.1.1
  have q := transfer e' (restrict_bi s h)
  have he : U.symm '' (core R f g ∩ A) = H ∩ U ⁻¹' A := by
    ext x
    rw [← U.symm_apply_apply x, image_mem U.symm,
      U.symm_apply_apply]
    exact and_congr (e x).symm Iff.rfl
  rwa [he] at q
end Hidden159
end
end

-- Iso159
section
noncomputable section
namespace Hidden159
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {H R : Set V} {U : V ≃ₗ[ℝ] V} {f g : V →ₗ[ℝ] ℝ}
theorem mem_lift (e : ∀ x, x ∈ H ↔ U x ∈ core R f g)
    {A : Set V} {x : V} (hx : x ∈ H) :
    U x ∈ front R f g ∪ U '' A ↔ x ∈ A :=
  (or_iff_right (not_front ((e _).mp hx))).trans (image_mem U)
def realize (nz : (0 : V) ∉ R) (e : ∀ x, x ∈ H ↔ U x ∈ core R f g)
    (A : allBi H) : window R f g :=
  ⟨front R f g ∪ U '' A.val,refine_core nz (transfer e A.property),Set.subset_union_left,
    Set.union_subset_union (Set.Subset.refl _) (transfer e A.property).1⟩
def intervalIso (nz : (0 : V) ∉ R) (e : ∀ x, x ∈ H ↔ U x ∈ core R f g) :
    allBi H ≃o window R f g where
  toFun := realize nz e
  invFun A := ⟨_,mem_pull e A.property.1⟩
  left_inv := by
    intro A
    apply Subtype.ext
    ext x
    change x ∈ H ∩ U ⁻¹' (front R f g ∪ U '' A.val) ↔ x ∈ A.val
    exact ⟨fun h => (mem_lift e h.1).mp h.2,fun ha =>
      ⟨A.property.1 ha,(mem_lift e (A.property.1 ha)).mpr ha⟩⟩
  right_inv := by
    intro A
    apply Subtype.ext
    ext y
    change y ∈ front R f g ∪ U '' (H ∩ U ⁻¹' A.val) ↔ y ∈ A.val
    constructor
    · rintro (hp|⟨x,hx,rfl⟩)
      · exact A.property.2.1 hp
      exact hx.2
    intro hy
    rcases A.property.2.2 hy with hp|ht
    · exact Or.inl hp
    obtain ⟨x,rfl⟩ := U.surjective y
    exact Or.inr ⟨x,⟨(e x).mpr ht,hy⟩,rfl⟩
  map_rel_iff' := by
    intro A B
    change (front R f g ∪ U '' A.val ⊆ front R f g ∪ U '' B.val) ↔ A.val ⊆ B.val
    constructor
    · intro hab x hx
      exact (mem_lift e (A.property.1 hx)).mp (hab (Or.inr ⟨x,hx,rfl⟩))
    exact fun h => Set.union_subset_union (Set.Subset.refl _) (Set.image_mono h)
theorem hidden {I : Set V}
    (protect : ∀ p ∈ I, p ∈ core R f g →
      (∃ x ∈ I, x ∈ front R f g) ∧ (∃ y ∈ I, y ∉ front R f g ∪ core R f g))
    (A B : window R f g) :
    (I ⊆ A.val ↔ I ⊆ B.val) ∧ (I ⊆ R \ A.val ↔ I ⊆ R \ B.val) := by
  have pos (X Y : window R f g) (h : I ⊆ X.val) : I ⊆ Y.val := by
    intro p hp
    rcases X.property.2.2 (h hp) with hf|ht
    · exact Y.property.2.1 hf
    obtain ⟨y,hy,hn⟩ := (protect p hp ht).2
    exact (hn (X.property.2.2 (h hy))).elim
  have neg (X Y : window R f g) (h : I ⊆ R \ X.val) : I ⊆ R \ Y.val := by
    intro p hp
    refine ⟨(h hp).1,fun hy => ?_⟩
    rcases Y.property.2.2 hy with hf|ht
    · exact (h hp).2 (X.property.2.1 hf)
    obtain ⟨x,hx,he⟩ := (protect p hp ht).1
    exact (h hx).2 (X.property.2.1 he)
  exact ⟨⟨pos A B,pos B A⟩,⟨neg A B,neg B A⟩⟩
end Hidden159
end
end

-- TitsExchange159
section
noncomputable section
namespace TitsExchange159
open CoxeterSystem Finset
open scoped Classical
section TitsRep
variable {B : Type*} [Fintype B]
def cEntry (M : CoxeterMatrix B) (i j : B) : ℝ :=
  if i = j then 1
  else if M i j = 0 then -1
  else -Real.cos (Real.pi / (M i j : ℝ))
omit [Fintype B] in
lemma cEntry_self (M : CoxeterMatrix B) (i : B) : cEntry M i i = 1 := by
  simp [cEntry]
omit [Fintype B] in
lemma cEntry_symm (M : CoxeterMatrix B) (i j : B) : cEntry M i j = cEntry M j i := by
  unfold cEntry
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := Ne.symm h
    simp [h, h', M.symmetric i j]
def bilin (M : CoxeterMatrix B) (i : B) (v : B → ℝ) : ℝ :=
  ∑ j : B, cEntry M i j * v j
lemma bilin_add (M : CoxeterMatrix B) (i : B) (v w : B → ℝ) :
    bilin M i (v + w) = bilin M i v + bilin M i w := by
  simp [bilin, mul_add, Finset.sum_add_distrib]
lemma bilin_smul (M : CoxeterMatrix B) (i : B) (a : ℝ) (v : B → ℝ) :
    bilin M i (a • v) = a * bilin M i v := by
  simp only [bilin, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring
lemma bilin_single (M : CoxeterMatrix B) (i j : B) :
    bilin M i (Pi.single j (1 : ℝ)) = cEntry M i j := by
  simp [bilin, Pi.single_apply]
def sRefl (M : CoxeterMatrix B) (i : B) : Module.End ℝ (B → ℝ) where
  toFun v := v - (2 * bilin M i v) • Pi.single i (1 : ℝ)
  map_add' v w := by
    ext k
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, bilin_add]
    ring
  map_smul' a v := by
    ext k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, bilin_smul]
    ring
lemma sRefl_apply (M : CoxeterMatrix B) (i : B) (v : B → ℝ) :
    sRefl M i v = v - (2 * bilin M i v) • Pi.single i (1 : ℝ) := rfl
lemma bilin_sRefl (M : CoxeterMatrix B) (i j : B) (v : B → ℝ) :
    bilin M j (sRefl M i v) = bilin M j v - 2 * cEntry M j i * bilin M i v := by
  have hsub : bilin M j (v - (2 * bilin M i v) • Pi.single i (1 : ℝ)) =
      bilin M j v - bilin M j ((2 * bilin M i v) • Pi.single i (1 : ℝ)) := by
    rw [sub_eq_add_neg, bilin_add]
    have hneg : bilin M j (-((2 * bilin M i v) • Pi.single i (1 : ℝ))) =
        -bilin M j ((2 * bilin M i v) • Pi.single i (1 : ℝ)) := by
      have := bilin_smul M j (-1) ((2 * bilin M i v) • Pi.single i (1 : ℝ))
      simpa using this
    rw [hneg, sub_eq_add_neg]
  rw [sRefl_apply, hsub, bilin_smul, bilin_single]
  ring
lemma bilin_sRefl_self (M : CoxeterMatrix B) (i : B) (v : B → ℝ) :
    bilin M i (sRefl M i v) = -bilin M i v := by
  rw [bilin_sRefl, cEntry_self]
  ring
lemma sRefl_mul_self (M : CoxeterMatrix B) (i : B) :
    sRefl M i * sRefl M i = 1 := by
  apply LinearMap.ext; intro v; ext k
  change sRefl M i (sRefl M i v) k = v k
  rw [sRefl_apply, bilin_sRefl_self, sRefl_apply]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring
def chebS (θ : ℝ) (r : ℤ) : ℝ :=
  Real.sin ((r : ℝ) * θ) / Real.sin θ
lemma chebS_rec (θ : ℝ) (hsin : Real.sin θ ≠ 0) (r : ℤ) :
    chebS θ (r + 1) + chebS θ (r - 1) = 2 * Real.cos θ * chebS θ r := by
  unfold chebS
  field_simp [hsin]
  have h1 : ((r + 1 : ℤ) : ℝ) * θ = (r : ℝ) * θ + θ := by push_cast; ring
  have h2 : θ * ((r - 1 : ℤ) : ℝ) = (r : ℝ) * θ - θ := by push_cast; ring
  have h3 : θ * (r : ℝ) = (r : ℝ) * θ := by ring
  rw [h1, h2, h3, Real.sin_add, Real.sin_sub]
  ring
lemma chebS_zero (θ : ℝ) : chebS θ 0 = 0 := by simp [chebS]
lemma chebS_one (θ : ℝ) (hsin : Real.sin θ ≠ 0) : chebS θ 1 = 1 := by
  simp [chebS, hsin]
lemma chebS_neg_one (θ : ℝ) (hsin : Real.sin θ ≠ 0) : chebS θ (-1) = -1 := by
  simp [chebS, hsin]
omit [Fintype B] in
lemma coxeter_two_le (M : CoxeterMatrix B) {i j : B} (hij : i ≠ j) (hm : M i j ≠ 0) :
    2 ≤ M i j := by
  have h1 : M i j ≠ 1 := M.off_diagonal i j hij
  omega
lemma bilin_pow_sRefl_mul (M : CoxeterMatrix B) {i j : B} (hij : i ≠ j)
    (hm : M i j ≠ 0) (v : B → ℝ) (k : ℕ) :
    let θ := Real.pi / (M i j : ℝ)
    bilin M i (((sRefl M i * sRefl M j) ^ k) v) =
      -chebS θ (2 * (k : ℤ) - 1) * bilin M i v - chebS θ (2 * (k : ℤ)) * bilin M j v ∧
    bilin M j (((sRefl M i * sRefl M j) ^ k) v) =
      chebS θ (2 * (k : ℤ)) * bilin M i v + chebS θ (2 * (k : ℤ) + 1) * bilin M j v := by
  have hm2 : 2 ≤ M i j := coxeter_two_le M hij hm
  set m := M i j
  set θ := Real.pi / (m : ℝ)
  have hθ_pos : 0 < θ := div_pos Real.pi_pos (by positivity)
  have hθ_lt : θ < Real.pi := by
    have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
    exact div_lt_self Real.pi_pos hm1
  have hsin : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt)
  have hc_ij : cEntry M i j = -Real.cos θ := by simp [cEntry, hij, hm, θ, m]
  have hc_ji : cEntry M j i = -Real.cos θ := by rw [cEntry_symm, hc_ij]
  induction k with
  | zero =>
    simp [chebS_neg_one θ hsin, chebS_zero, chebS_one θ hsin]
  | succ k ih =>
    rcases ih with ⟨ih1, ih2⟩
    have hpow : ((sRefl M i * sRefl M j) ^ (k + 1)) v =
        sRefl M i (sRefl M j (((sRefl M i * sRefl M j) ^ k) v)) := by
      rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply]
    dsimp only
    rw [hpow]
    set w := ((sRefl M i * sRefl M j) ^ k) v
    have hb1 : bilin M i (sRefl M i (sRefl M j w)) =
        -(bilin M i w + 2 * Real.cos θ * bilin M j w) := by
      rw [bilin_sRefl_self, bilin_sRefl, hc_ij]; ring
    have hb2 : bilin M j (sRefl M i (sRefl M j w)) =
        2 * Real.cos θ * bilin M i w + (4 * (Real.cos θ) ^ 2 - 1) * bilin M j w := by
      rw [bilin_sRefl, hc_ji, bilin_sRefl_self, bilin_sRefl, hc_ij]; ring
    have hr1 := chebS_rec θ hsin (2 * (k : ℤ))
    have hr2 := chebS_rec θ hsin (2 * (k : ℤ) + 1)
    have hr3 := chebS_rec θ hsin (2 * (k : ℤ) + 2)
    have hz1 : (2 * ((k + 1 : ℕ) : ℤ) - 1) = 2 * (k : ℤ) + 1 := by push_cast; ring
    have hz2 : (2 * ((k + 1 : ℕ) : ℤ)) = 2 * (k : ℤ) + 2 := by push_cast; ring
    have hz3 : (2 * (k : ℤ) + 2 + 1) = 2 * (k : ℤ) + 3 := by ring
    have he1 : 2 * (k : ℤ) + 1 + 1 = 2 * (k : ℤ) + 2 := by ring
    have he2 : 2 * (k : ℤ) + 1 - 1 = 2 * (k : ℤ) := by ring
    have he3 : 2 * (k : ℤ) + 2 + 1 = 2 * (k : ℤ) + 3 := by ring
    have he4 : 2 * (k : ℤ) + 2 - 1 = 2 * (k : ℤ) + 1 := by ring
    rw [he1, he2] at hr2
    rw [he3, he4] at hr3
    rw [hz1, hz2, hz3]
    constructor
    · rw [hb1, ih1, ih2]
      linear_combination (bilin M i v) * hr1 + (bilin M j v) * hr2
    · rw [hb2, ih1, ih2]
      linear_combination -(2 * Real.cos θ * bilin M i v) * hr1 -
        (2 * Real.cos θ * bilin M j v) * hr2 - (bilin M i v) * hr2 - (bilin M j v) * hr3
lemma sRefl_mul_pow_eq_one (M : CoxeterMatrix B) (i j : B) :
    (sRefl M i * sRefl M j) ^ (M i j) = 1 := by
  by_cases hij : i = j
  · subst hij
    rw [M.diagonal i, pow_one, sRefl_mul_self]
  by_cases hm : M i j = 0
  · rw [hm, pow_zero]
  have hm2 : 2 ≤ M i j := coxeter_two_le M hij hm
  set m := M i j
  set θ := Real.pi / (m : ℝ)
  have hθ_pos : 0 < θ := div_pos Real.pi_pos (by positivity)
  have hθ_lt : θ < Real.pi := div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < m))
  have hsin : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt)
  have hc_ij : cEntry M i j = -Real.cos θ := by simp [cEntry, hij, hm, θ, m]
  apply LinearMap.ext; intro v; ext t
  change ((sRefl M i * sRefl M j) ^ m) v t = v t
  have hstep : ∀ k : ℕ, ((sRefl M i * sRefl M j) ^ (k + 1)) v t -
      ((sRefl M i * sRefl M j) ^ k) v t =
      -2 * (chebS θ (2 * (k : ℤ) + 1) * bilin M i v + chebS θ (2 * (k : ℤ) + 2) * bilin M j v) *
        (if t = i then 1 else 0) -
      2 * (chebS θ (2 * (k : ℤ)) * bilin M i v + chebS θ (2 * (k : ℤ) + 1) * bilin M j v) *
        (if t = j then 1 else 0) := by
    intro k
    have hpow : ((sRefl M i * sRefl M j) ^ (k + 1)) v =
        sRefl M i (sRefl M j (((sRefl M i * sRefl M j) ^ k) v)) := by
      rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply]
    rw [hpow]
    set w := ((sRefl M i * sRefl M j) ^ k) v
    have h1 : bilin M i w =
        -chebS θ (2 * (k : ℤ) - 1) * bilin M i v - chebS θ (2 * (k : ℤ)) * bilin M j v :=
      (bilin_pow_sRefl_mul M hij hm v k).1
    have h2 : bilin M j w =
        chebS θ (2 * (k : ℤ)) * bilin M i v + chebS θ (2 * (k : ℤ) + 1) * bilin M j v :=
      (bilin_pow_sRefl_mul M hij hm v k).2
    have hbi : bilin M i (sRefl M j w) = bilin M i w + 2 * Real.cos θ * bilin M j w := by
      rw [bilin_sRefl, hc_ij]; ring
    have hr1 := chebS_rec θ hsin (2 * (k : ℤ))
    have hr2 := chebS_rec θ hsin (2 * (k : ℤ) + 1)
    have he1 : 2 * (k : ℤ) + 1 + 1 = 2 * (k : ℤ) + 2 := by ring
    have he2 : 2 * (k : ℤ) + 1 - 1 = 2 * (k : ℤ) := by ring
    rw [he1, he2] at hr2
    have hbi' : bilin M i (sRefl M j w) =
        chebS θ (2 * (k : ℤ) + 1) * bilin M i v + chebS θ (2 * (k : ℤ) + 2) * bilin M j v := by
      rw [hbi, h1, h2]
      linear_combination -(bilin M i v) * hr1 - (bilin M j v) * hr2
    rw [sRefl_apply, hbi', sRefl_apply]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    rw [h2]
    ring
  have hteles : ((sRefl M i * sRefl M j) ^ m) v t - v t =
      ∑ k ∈ Finset.range m,
        (((sRefl M i * sRefl M j) ^ (k + 1)) v t - ((sRefl M i * sRefl M j) ^ k) v t) := by
    rw [Finset.sum_range_sub (fun k => ((sRefl M i * sRefl M j) ^ k) v t)]
    simp
  have hsum_cheb : ∀ a : ℤ, ∑ k ∈ Finset.range m, chebS θ (2 * (k : ℤ) + a) = 0 := by
    intro a
    have hterm : ∀ k : ℕ, 2 * Real.sin θ * Real.sin ((2 * (k : ℤ) + a : ℤ) * θ) =
        Real.cos (((2 * (k : ℤ) + a - 1 : ℤ) : ℝ) * θ) -
        Real.cos (((2 * ((k + 1 : ℕ) : ℤ) + a - 1 : ℤ) : ℝ) * θ) := by
      intro k
      have hL : (((2 * (k : ℤ) + a - 1 : ℤ) : ℝ) * θ) = ((2 * (k : ℤ) + a : ℤ) : ℝ) * θ - θ := by
        push_cast; ring
      have hR : (((2 * ((k + 1 : ℕ) : ℤ) + a - 1 : ℤ) : ℝ) * θ) =
          ((2 * (k : ℤ) + a : ℤ) : ℝ) * θ + θ := by
        push_cast; ring
      rw [hL, hR, Real.cos_sub, Real.cos_add]
      ring
    have hmul : 2 * Real.sin θ * (∑ k ∈ Finset.range m, Real.sin ((2 * (k : ℤ) + a : ℤ) * θ)) = 0 := by
      rw [Finset.mul_sum]
      calc ∑ k ∈ Finset.range m, 2 * Real.sin θ * Real.sin ((2 * (k : ℤ) + a : ℤ) * θ)
        _ = ∑ k ∈ Finset.range m, (Real.cos (((2 * (k : ℤ) + a - 1 : ℤ) : ℝ) * θ) -
              Real.cos (((2 * ((k + 1 : ℕ) : ℤ) + a - 1 : ℤ) : ℝ) * θ)) :=
            Finset.sum_congr rfl fun k _ => hterm k
        _ = Real.cos (((a - 1 : ℤ) : ℝ) * θ) -
            Real.cos (((2 * (m : ℤ) + a - 1 : ℤ) : ℝ) * θ) := by
            rw [Finset.sum_range_sub' (fun k => Real.cos (((2 * (k : ℤ) + a - 1 : ℤ) : ℝ) * θ))]
            simp
        _ = 0 := by
            have h2m : (((2 * (m : ℤ) + a - 1 : ℤ) : ℝ) * θ) =
                (((a - 1 : ℤ) : ℝ) * θ) + 2 * Real.pi := by
              have hm0 : (m : ℝ) ≠ 0 := by positivity
              simp only [θ]; push_cast; field_simp [hm0]; ring
            rw [h2m, Real.cos_add_two_pi, sub_self]
    have h2s : 2 * Real.sin θ ≠ 0 := mul_ne_zero two_ne_zero hsin
    have hsum0 : ∑ k ∈ Finset.range m, Real.sin ((2 * (k : ℤ) + a : ℤ) * θ) = 0 :=
      (mul_eq_zero.mp hmul).resolve_left h2s
    simp only [chebS, ← Finset.sum_div, hsum0, zero_div]
  have hdiff : ((sRefl M i * sRefl M j) ^ m) v t - v t = 0 := by
    rw [hteles]
    simp_rw [hstep]
    rw [Finset.sum_sub_distrib]
    have hA : ∑ k ∈ Finset.range m,
        -2 * (chebS θ (2 * (k : ℤ) + 1) * bilin M i v + chebS θ (2 * (k : ℤ) + 2) * bilin M j v) *
          (if t = i then (1 : ℝ) else 0) = 0 := by
      have : ∀ k, -2 * (chebS θ (2 * (k : ℤ) + 1) * bilin M i v +
          chebS θ (2 * (k : ℤ) + 2) * bilin M j v) * (if t = i then (1 : ℝ) else 0) =
          (-2 * bilin M i v * (if t = i then 1 else 0)) * chebS θ (2 * (k : ℤ) + 1) +
          (-2 * bilin M j v * (if t = i then 1 else 0)) * chebS θ (2 * (k : ℤ) + 2) := fun k => by ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_cheb 1, hsum_cheb 2]
      ring
    have hB : ∑ k ∈ Finset.range m,
        2 * (chebS θ (2 * (k : ℤ)) * bilin M i v + chebS θ (2 * (k : ℤ) + 1) * bilin M j v) *
          (if t = j then (1 : ℝ) else 0) = 0 := by
      have : ∀ k : ℕ, 2 * (chebS θ (2 * (k : ℤ)) * bilin M i v +
          chebS θ (2 * (k : ℤ) + 1) * bilin M j v) * (if t = j then (1 : ℝ) else 0) =
          (2 * bilin M i v * (if t = j then 1 else 0)) * chebS θ (2 * (k : ℤ) + 0) +
          (2 * bilin M j v * (if t = j then 1 else 0)) * chebS θ (2 * (k : ℤ) + 1) := fun k => by
        simp only [add_zero]; split_ifs <;> ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_cheb 0, hsum_cheb 1]
      ring
    rw [hA, hB, sub_zero]
  linarith
def titsRep {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) : W →* Module.End ℝ (B → ℝ) :=
  cs.lift ⟨sRefl M, fun i j => sRefl_mul_pow_eq_one M i j⟩
lemma titsRep_simple {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (i : B) :
    titsRep cs (cs.simple i) = sRefl M i :=
  cs.lift_apply_simple _ i
def IsPosVec (v : B → ℝ) : Prop :=
  (∀ k : B, 0 ≤ v k) ∧ v ≠ 0
omit [Fintype B] in
lemma isPosVec_single (i : B) : IsPosVec (Pi.single i (1 : ℝ)) := by
  refine ⟨fun k => ?_, ?_⟩
  · by_cases h : k = i <;> simp [h]
  · intro h0
    have := congrFun h0 i
    simp at this
omit [Fintype B] in
lemma isPosVec_add_smul {u v : B → ℝ} (hu : IsPosVec u) (hv : IsPosVec v)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a ∨ 0 < b) :
    IsPosVec (a • u + b • v) := by
  refine ⟨fun k => add_nonneg (mul_nonneg ha (hu.1 k)) (mul_nonneg hb (hv.1 k)), ?_⟩
  intro h0
  rcases hab with ha' | hb'
  · apply hu.2; ext k
    have hk := congrFun h0 k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
    have h1 : 0 ≤ a * u k := mul_nonneg (le_of_lt ha') (hu.1 k)
    have h2 : 0 ≤ b * v k := mul_nonneg hb (hv.1 k)
    have h3 : a * u k = 0 := by linarith
    exact (mul_eq_zero.mp h3).resolve_left (ne_of_gt ha')
  · apply hv.2; ext k
    have hk := congrFun h0 k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
    have h1 : 0 ≤ a * u k := mul_nonneg ha (hu.1 k)
    have h2 : 0 ≤ b * v k := mul_nonneg (le_of_lt hb') (hv.1 k)
    have h3 : b * v k = 0 := by linarith
    exact (mul_eq_zero.mp h3).resolve_left (ne_of_gt hb')
lemma titsRep_alternatingWord_pos {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {i j : B} (hij : i ≠ j) {k : ℕ}
    (hk : M i j = 0 ∨ k < M i j) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ (0 < a ∨ 0 < b) ∧
      titsRep cs (cs.wordProd (alternatingWord i j k)) (Pi.single i 1) =
        a • Pi.single i (1 : ℝ) + b • Pi.single j (1 : ℝ) := by
  by_cases hm : M i j = 0
  ·
    have hcij : cEntry M i j = -1 := by simp [cEntry, hij, hm]
    have hcji : cEntry M j i = -1 := by rw [cEntry_symm, hcij]
    suffices hrec : ∀ r : ℕ,
        titsRep cs (cs.wordProd (alternatingWord i j r)) (Pi.single i 1) =
          (if Even r then ((r + 1 : ℕ) : ℝ) • Pi.single i 1 + (r : ℝ) • Pi.single j 1
           else (r : ℝ) • Pi.single i 1 + ((r + 1 : ℕ) : ℝ) • Pi.single j 1) by
      rw [hrec k]
      by_cases he : Even k
      · refine ⟨(k + 1 : ℕ), k, by positivity, by positivity, Or.inl (by positivity), ?_⟩
        simp [he]
      · refine ⟨k, (k + 1 : ℕ), by positivity, by positivity, Or.inr (by positivity), ?_⟩
        simp [he]
    intro r
    induction r with
    | zero => simp [alternatingWord]
    | succ r ih =>
      rw [alternatingWord_succ', wordProd_cons, map_mul, Module.End.mul_apply, titsRep_simple, ih]
      by_cases he : Even r
      · have he' : ¬ Even (r + 1) := by simpa [Nat.even_add_one] using he
        simp only [he, he', ↓reduceIte]
        rw [sRefl_apply, bilin_add, bilin_smul, bilin_smul,
          bilin_single, bilin_single, hcji, cEntry_self]
        ext t
        by_cases hti : t = i <;> by_cases htj : t = j
        · exfalso; exact hij (hti.symm.trans htj)
        · simp [hti, hij]
        · simp [htj, Ne.symm hij]; ring
        · simp [hti, htj]
      · have he' : Even (r + 1) := by simpa [Nat.even_add_one] using he
        simp only [he, he', ↓reduceIte]
        rw [sRefl_apply, bilin_add, bilin_smul, bilin_smul,
          bilin_single, bilin_single, hcij, cEntry_self]
        ext t
        by_cases hti : t = i <;> by_cases htj : t = j
        · exfalso; exact hij (hti.symm.trans htj)
        · simp [hti, hij]; ring
        · simp [htj, Ne.symm hij]
        · simp [hti, htj]
  ·
    have hkm : k < M i j := hk.resolve_left hm
    have hm2 : 2 ≤ M i j := coxeter_two_le M hij hm
    set m := M i j
    set θ := Real.pi / (m : ℝ)
    have hθ_pos : 0 < θ := div_pos Real.pi_pos (by positivity)
    have hθ_lt : θ < Real.pi := div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < m))
    have hsin : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt)
    have hcij : cEntry M i j = -Real.cos θ := by simp [cEntry, hij, hm, θ, m]
    have hcji : cEntry M j i = -Real.cos θ := by rw [cEntry_symm, hcij]
    suffices hrec : ∀ r : ℕ,
        titsRep cs (cs.wordProd (alternatingWord i j r)) (Pi.single i 1) =
          (if Even r then chebS θ (r + 1 : ℤ) • Pi.single i 1 + chebS θ (r : ℤ) • Pi.single j 1
           else chebS θ (r : ℤ) • Pi.single i 1 + chebS θ (r + 1 : ℤ) • Pi.single j 1) by
      rw [hrec k]
      have hnonneg : ∀ r : ℕ, r ≤ m → 0 ≤ chebS θ (r : ℤ) := by
        intro r hr
        unfold chebS
        apply div_nonneg
        · apply Real.sin_nonneg_of_nonneg_of_le_pi
          · positivity
          · have : ((r : ℤ) : ℝ) * θ = ((r : ℝ) / (m : ℝ)) * Real.pi := by simp [θ]; ring
            rw [this]
            have hle : (r : ℝ) / (m : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hr)
            nlinarith [Real.pi_pos]
        · exact Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt hθ_pos) (le_of_lt hθ_lt)
      have hpos : ∀ r : ℕ, 0 < r → r < m → 0 < chebS θ (r : ℤ) := by
        intro r hr0 hrm
        unfold chebS
        apply div_pos
        · apply Real.sin_pos_of_pos_of_lt_pi
          · positivity
          · have : ((r : ℤ) : ℝ) * θ = ((r : ℝ) / (m : ℝ)) * Real.pi := by simp [θ]; ring
            rw [this]
            have hlt : (r : ℝ) / (m : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hrm)
            nlinarith [Real.pi_pos]
        · exact Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
      have h_or : 0 < chebS θ (k : ℤ) ∨ 0 < chebS θ ((k + 1 : ℕ) : ℤ) := by
        by_cases hk0 : k = 0
        · right; subst hk0; exact hpos 1 (by omega) (by omega)
        · left; exact hpos k (by omega) hkm
      have hk_cast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; rfl
      by_cases he : Even k
      · refine ⟨chebS θ (k + 1 : ℤ), chebS θ (k : ℤ),
          by rw [← hk_cast]; exact hnonneg (k + 1) (by omega),
          hnonneg k (by omega),
          by rw [← hk_cast]; exact h_or.symm, ?_⟩
        simp [he]
      · refine ⟨chebS θ (k : ℤ), chebS θ (k + 1 : ℤ),
          hnonneg k (by omega),
          by rw [← hk_cast]; exact hnonneg (k + 1) (by omega),
          by rw [← hk_cast]; exact h_or, ?_⟩
        simp [he]
    intro r
    induction r with
    | zero => simp [alternatingWord, chebS_one θ hsin, chebS_zero]
    | succ r ih =>
      rw [alternatingWord_succ', wordProd_cons, map_mul, Module.End.mul_apply, titsRep_simple, ih]
      have hrec_step := chebS_rec θ hsin (r + 1 : ℤ)
      have he1 : ((r + 1 : ℤ) + 1) = (((r + 1 : ℕ) : ℤ) + 1) := by push_cast; ring
      have he2 : ((r + 1 : ℤ) - 1) = (r : ℤ) := by ring
      rw [he1, he2] at hrec_step
      have hrc : ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 := by push_cast; rfl
      by_cases he : Even r
      · have he' : ¬ Even (r + 1) := by simpa [Nat.even_add_one] using he
        simp only [he, he', ↓reduceIte]
        rw [sRefl_apply, bilin_add, bilin_smul, bilin_smul,
          bilin_single, bilin_single, hcji, cEntry_self]
        ext t
        by_cases hti : t = i <;> by_cases htj : t = j
        · exfalso; exact hij (hti.symm.trans htj)
        · simp [hti, hij, hrc]
        · simp [htj, Ne.symm hij]; rw [← he1] at hrec_step; linarith
        · simp [hti, htj]
      · have he' : Even (r + 1) := by simpa [Nat.even_add_one] using he
        simp only [he, he', ↓reduceIte]
        rw [sRefl_apply, bilin_add, bilin_smul, bilin_smul,
          bilin_single, bilin_single, hcij, cEntry_self]
        ext t
        by_cases hti : t = i <;> by_cases htj : t = j
        · exfalso; exact hij (hti.symm.trans htj)
        · simp [hti, hij]; rw [← he1] at hrec_step; linarith
        · simp [htj, Ne.symm hij, hrc]
        · simp [hti, htj]
omit [Fintype B] in
lemma peel_dihedral {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {i j : B} (hij : i ≠ j) (w : W)
    (hni : ¬ cs.IsRightDescent w i) :
    ∃ (u : W) (k : ℕ),
      w = u * cs.wordProd (alternatingWord i j k) ∧
      cs.length w = cs.length u + k ∧
      ¬ cs.IsRightDescent u i ∧ ¬ cs.IsRightDescent u j ∧
      (M i j = 0 ∨ k < M i j) := by
  suffices hgen : ∀ n : ℕ, ∀ (i j : B), i ≠ j → ∀ w : W, cs.length w = n →
      ¬ cs.IsRightDescent w i →
      ∃ (u : W) (k : ℕ),
        w = u * cs.wordProd (alternatingWord i j k) ∧
        cs.length w = cs.length u + k ∧
        ¬ cs.IsRightDescent u i ∧ ¬ cs.IsRightDescent u j ∧
        (M i j = 0 ∨ k < M i j) from hgen (cs.length w) i j hij w rfl hni
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i j hij w hlen hni
    by_cases hnj : ¬ cs.IsRightDescent w j
    · refine ⟨w, 0, by simp [alternatingWord], by simp, hni, hnj, ?_⟩
      by_cases hm : M i j = 0
      · exact Or.inl hm
      · exact Or.inr (Nat.pos_of_ne_zero hm)
    · push Not at hnj
      set w' := w * cs.simple j
      have hlen' : cs.length w' + 1 = cs.length w := cs.isRightDescent_iff.mp hnj
      have hnj' : ¬ cs.IsRightDescent w' j :=
        (cs.isRightDescent_iff_not_isRightDescent_mul).mp hnj
      obtain ⟨u, k, hw', hlu', hnu_j, hnu_i, _⟩ :=
        ih (cs.length w') (by omega) j i (Ne.symm hij) w' rfl hnj'
      have hw : w = u * cs.wordProd (alternatingWord i j (k + 1)) := by
        have h1 : w = w' * cs.simple j := by simp [w', mul_assoc]
        rw [h1, hw', mul_assoc, ← wordProd_concat, alternatingWord_succ]
      have hlu : cs.length w = cs.length u + (k + 1) := by omega
      have hkm : M i j = 0 ∨ k + 1 < M i j := by
        by_cases hm : M i j = 0
        · exact Or.inl hm
        · right
          by_contra hge
          push Not at hge
          have hred : cs.IsReduced (alternatingWord i j (k + 1)) := by
            unfold CoxeterSystem.IsReduced
            have hle := cs.length_wordProd_le (alternatingWord i j (k + 1))
            have hlen_alt := length_alternatingWord i j (k + 1)
            have hge' : cs.length w ≤ cs.length u + cs.length (cs.wordProd (alternatingWord i j (k + 1))) := by
              rw [hw]; exact cs.length_mul_le _ _
            omega
          by_cases hgt : M i j < k + 1
          · exact cs.not_isReduced_alternatingWord i j hm hgt hred
          · have heq : k + 1 = M i j := by omega
            have hbraid : cs.wordProd (alternatingWord i j (k + 1)) =
                cs.wordProd (alternatingWord j i (M i j)) := by
              rw [heq]; simpa [braidWord, M.symmetric i j] using cs.wordProd_braidWord_eq i j
            have hmpos : 0 < M i j := Nat.pos_of_ne_zero hm
            have hwi : w * cs.simple i = u * cs.wordProd (alternatingWord i j (M i j - 1)) := by
              rw [hw, hbraid, mul_assoc]
              congr 1
              have hsucc : M i j = (M i j - 1) + 1 := by omega
              conv_lhs => rw [hsucc, alternatingWord_succ, wordProd_concat]
              simp [mul_assoc]
            have hlt : cs.length (w * cs.simple i) < cs.length w := by
              rw [hwi]
              calc cs.length (u * cs.wordProd (alternatingWord i j (M i j - 1)))
                _ ≤ cs.length u + cs.length (cs.wordProd (alternatingWord i j (M i j - 1))) :=
                    cs.length_mul_le _ _
                _ ≤ cs.length u + (alternatingWord i j (M i j - 1)).length :=
                    Nat.add_le_add_left (cs.length_wordProd_le _) _
                _ = cs.length u + (M i j - 1) := by rw [length_alternatingWord]
                _ < cs.length u + (k + 1) := by omega
                _ = cs.length w := hlu.symm
            exact hni hlt
      exact ⟨u, k + 1, hw, hlu, hnu_i, hnu_j, hkm⟩
theorem titsRep_pos_of_not_isRightDescent {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (w : W) (i : B) (hni : ¬ cs.IsRightDescent w i) :
    IsPosVec (titsRep cs w (Pi.single i 1)) := by
  suffices hgen : ∀ n : ℕ, ∀ w : W, cs.length w = n → ∀ i : B,
      ¬ cs.IsRightDescent w i → IsPosVec (titsRep cs w (Pi.single i 1)) from
    hgen (cs.length w) w rfl i hni
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hlen i hni
    by_cases hw1 : w = 1
    · subst hw1; simpa using isPosVec_single i
    · obtain ⟨j, hj⟩ := cs.exists_rightDescent_of_ne_one hw1
      have hij : i ≠ j := fun h => hni (h ▸ hj)
      obtain ⟨u, k, hw, hlu, hnu_i, hnu_j, hkm⟩ := peel_dihedral cs hij w hni
      have hk_pos : 0 < k := by
        by_contra hk0
        have hk0' : k = 0 := by omega
        subst hk0'
        simp [alternatingWord] at hw
        exact hnu_j (hw ▸ hj)
      have hlu_lt : cs.length u < n := by omega
      have hpi : IsPosVec (titsRep cs u (Pi.single i 1)) := ih (cs.length u) hlu_lt u rfl i hnu_i
      have hpj : IsPosVec (titsRep cs u (Pi.single j 1)) := ih (cs.length u) hlu_lt u rfl j hnu_j
      obtain ⟨a, b, ha, hb, hab, halt⟩ := titsRep_alternatingWord_pos cs hij hkm
      rw [hw, map_mul, Module.End.mul_apply, halt, map_add, map_smul, map_smul]
      exact isPosVec_add_smul hpi hpj ha hb hab
theorem titsRep_injective {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) : Function.Injective (titsRep cs) := by
  intro w₁ w₂ h
  suffices hker : ∀ w : W, titsRep cs w = 1 → w = 1 by
    have h1 : titsRep cs (w₁ * w₂⁻¹) = 1 := by
      rw [map_mul, h]
      have : titsRep cs w₂ * titsRep cs w₂⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      exact this
    exact eq_of_mul_inv_eq_one (hker _ h1)
  intro w hw
  by_contra hw1
  obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hw1
  set w' := w * cs.simple i
  have hni' : ¬ cs.IsRightDescent w' i :=
    (cs.isRightDescent_iff_not_isRightDescent_mul).mp hi
  have hpos := titsRep_pos_of_not_isRightDescent cs w' i hni'
  have hneg : titsRep cs w' (Pi.single i 1) = -(Pi.single i (1 : ℝ)) := by
    have h1 : titsRep cs w' = titsRep cs w * sRefl M i := by
      rw [show w' = w * cs.simple i from rfl, map_mul, titsRep_simple]
    rw [h1, hw, one_mul, sRefl_apply, bilin_single, cEntry_self]
    ext k; simp [Pi.single_apply]; split_ifs <;> ring
  rw [hneg] at hpos
  have hi_nonneg := hpos.1 i
  simp at hi_nonneg
  linarith
def IsNegVec (v : B → ℝ) : Prop :=
  IsPosVec (-v)
lemma eq_smul_single_of_pos_of_sRefl_neg (M : CoxeterMatrix B) {a : B} {v : B → ℝ}
    (hp : IsPosVec v) (hn : IsNegVec (sRefl M a v)) :
    ∃ c : ℝ, 0 < c ∧ v = c • Pi.single a (1 : ℝ) := by
  have hzero : ∀ k : B, k ≠ a → v k = 0 := by
    intro k hka
    have h1 : 0 ≤ v k := hp.1 k
    have h2 : 0 ≤ -(sRefl M a v k) := hn.1 k
    simp only [sRefl_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      if_neg hka, mul_zero, sub_zero] at h2
    linarith
  have hva_pos : 0 < v a := by
    by_contra hle
    push Not at hle
    have hva0 : v a = 0 := le_antisymm hle (hp.1 a)
    apply hp.2; ext k
    by_cases hka : k = a
    · exact hka ▸ hva0
    · exact hzero k hka
  refine ⟨v a, hva_pos, ?_⟩
  ext k
  by_cases hka : k = a
  · subst hka; simp
  · simp [hka, hzero k hka]
lemma sRefl_single_self (M : CoxeterMatrix B) (b : B) :
    sRefl M b (Pi.single b (1 : ℝ)) = -(Pi.single b (1 : ℝ)) := by
  rw [sRefl_apply, bilin_single, cEntry_self]
  ext k; simp [Pi.single_apply]; split_ifs <;> ring
lemma titsRep_root_pos_or_neg {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (u : W) (b : B) :
    IsPosVec (titsRep cs u (Pi.single b 1)) ∨ IsNegVec (titsRep cs u (Pi.single b 1)) := by
  by_cases h : cs.IsRightDescent u b
  · right
    set u' := u * cs.simple b
    have hni' : ¬ cs.IsRightDescent u' b :=
      (cs.isRightDescent_iff_not_isRightDescent_mul).mp h
    have hpos := titsRep_pos_of_not_isRightDescent cs u' b hni'
    have heq : -(titsRep cs u (Pi.single b 1)) = titsRep cs u' (Pi.single b 1) := by
      have hu : u' = u * cs.simple b := rfl
      rw [hu, map_mul, Module.End.mul_apply, titsRep_simple, sRefl_single_self, map_neg]
    unfold IsNegVec
    rw [heq]
    exact hpos
  · left; exact titsRep_pos_of_not_isRightDescent cs u b h
lemma eq_conj_of_titsRep_smul {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {u w : W} {b a : B} {c : ℝ} (_hc : c ≠ 0)
    (heq : titsRep cs w (Pi.single a 1) = c • titsRep cs u (Pi.single b 1)) :
    w * cs.simple a * w⁻¹ = u * cs.simple b * u⁻¹ := by
  set z := u⁻¹ * w
  have hz : titsRep cs z (Pi.single a 1) = c • Pi.single b (1 : ℝ) := by
    have hmul : titsRep cs u (titsRep cs z (Pi.single a 1)) =
        titsRep cs u (c • Pi.single b (1 : ℝ)) := by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left, map_smul, heq]
    have h1 := congrArg (titsRep cs u⁻¹) hmul
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at h1
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at h1
    exact h1
  have hB_sRefl : ∀ (k : B) (v y : B → ℝ),
      (∑ i : B, sRefl M k v i * bilin M i (sRefl M k y)) =
      ∑ i : B, v i * bilin M i y := by
    intro k v y
    have h1 : ∀ i, sRefl M k v i * bilin M i (sRefl M k y) =
        v i * bilin M i y - 2 * cEntry M i k * v i * bilin M k y -
        (if i = k then 2 * bilin M k v * bilin M k y - 4 * cEntry M k k * bilin M k v * bilin M k y else 0) := by
      intro i
      rw [sRefl_apply, bilin_sRefl]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      by_cases hik : i = k
      · subst hik; rw [if_pos rfl, if_pos rfl, cEntry_self]; ring
      · rw [if_neg hik, if_neg hik]; ring
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, cEntry_self]
    have hsum : ∑ i : B, 2 * cEntry M i k * v i * bilin M k y = 2 * bilin M k v * bilin M k y := by
      calc ∑ i : B, 2 * cEntry M i k * v i * bilin M k y
        _ = (∑ i : B, cEntry M k i * v i) * (2 * bilin M k y) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [cEntry_symm]; ring
        _ = 2 * bilin M k v * bilin M k y := by unfold bilin; ring
    rw [hsum]; ring
  have hB_tits : ∀ (x : W) (v y : B → ℝ),
      (∑ i : B, titsRep cs x v i * bilin M i (titsRep cs x y)) =
      ∑ i : B, v i * bilin M i y := by
    intro x
    obtain ⟨ω, rfl⟩ := cs.wordProd_surjective x
    induction ω with
    | nil => simp
    | cons k ω ih =>
      intro v y
      rw [wordProd_cons, map_mul, Module.End.mul_apply, Module.End.mul_apply, titsRep_simple]
      rw [hB_sRefl, ih]
  have hc2 : c * c = 1 := by
    have h := hB_tits z (Pi.single a 1) (Pi.single a 1)
    rw [hz] at h
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, bilin_smul,
      bilin_single, cEntry_self] at h
    linarith
  have hBz : ∀ y : B → ℝ, c * bilin M b (titsRep cs z y) = bilin M a y := by
    intro y
    have h := hB_tits z (Pi.single a 1) y
    rw [hz] at h
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    simpa [one_mul] using h
  have hcomm : titsRep cs (z * cs.simple a) = titsRep cs (cs.simple b * z) := by
    rw [map_mul (titsRep cs) z, map_mul (titsRep cs) (cs.simple b), titsRep_simple, titsRep_simple]
    apply LinearMap.ext; intro y; ext k
    change (titsRep cs z) (sRefl M a y) k = (sRefl M b) ((titsRep cs z) y) k
    rw [sRefl_apply, map_sub, map_smul, hz, sRefl_apply]
    have hb := hBz y
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : 2 * bilin M a y * (c * (Pi.single b (1 : ℝ) : B → ℝ) k) =
        2 * bilin M b (titsRep cs z y) * (Pi.single b (1 : ℝ) : B → ℝ) k := by
      rw [← hb]; linear_combination 2 * bilin M b (titsRep cs z y) * (Pi.single b (1 : ℝ) : B → ℝ) k * hc2
    linarith
  have hz_eq := titsRep_injective cs hcomm
  have hmul : w * cs.simple a = u * cs.simple b * u⁻¹ * w := by
    have h1 := congrArg (u * ·) hz_eq
    simpa [z, mul_assoc] using h1
  calc w * cs.simple a * w⁻¹ = u * cs.simple b * u⁻¹ * w * w⁻¹ := by rw [hmul]
    _ = u * cs.simple b * u⁻¹ := by group
theorem strong_exchange_left {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (ω : List B) {t : W} (ht : cs.IsLeftInversion (cs.wordProd ω) t) :
    ∃ k : ℕ, ∃ hk : k < ω.length,
      (cs.leftInvSeq ω)[k]'(by simp [hk]) = t ∧
      t * cs.wordProd ω = cs.wordProd (ω.eraseIdx k) := by
  rcases ht with ⟨⟨u, b, rfl⟩, hlt⟩
  have hpos_rep : ∃ u' : W, u' * cs.simple b * u'⁻¹ = u * cs.simple b * u⁻¹ ∧
      IsPosVec (titsRep cs u' (Pi.single b 1)) := by
    by_cases hd : cs.IsRightDescent u b
    · refine ⟨u * cs.simple b, by simp [mul_assoc], ?_⟩
      have hnd : ¬ cs.IsRightDescent (u * cs.simple b) b :=
        (cs.isRightDescent_iff_not_isRightDescent_mul).mp hd
      exact titsRep_pos_of_not_isRightDescent cs _ b hnd
    · exact ⟨u, rfl, titsRep_pos_of_not_isRightDescent cs u b hd⟩
  obtain ⟨u', hu'eq, hβ_pos⟩ := hpos_rep
  rw [← hu'eq] at hlt ⊢
  set w := cs.wordProd ω
  have hneg_end : IsNegVec (titsRep cs (w⁻¹ * u') (Pi.single b 1)) := by
    suffices hdir : ∀ (x : W) (v : W), IsPosVec (titsRep cs v (Pi.single b 1)) →
        IsNegVec (titsRep cs (x⁻¹ * v) (Pi.single b 1)) →
        cs.length ((v * cs.simple b * v⁻¹) * x) < cs.length x by
      have hnotpos : ¬ IsPosVec (titsRep cs (w⁻¹ * u') (Pi.single b 1)) := by
        intro hpos_w
        set t' := u' * cs.simple b * u'⁻¹
        have hneg_tw : IsNegVec (titsRep cs ((t' * w)⁻¹ * u') (Pi.single b 1)) := by
          have heq : (t' * w)⁻¹ * u' = w⁻¹ * u' * cs.simple b := by
            simp only [t', mul_inv_rev, inv_simple, mul_assoc]; group
          rw [heq, map_mul, Module.End.mul_apply, titsRep_simple, sRefl_single_self, map_neg]
          unfold IsNegVec
          simpa using hpos_w
        have hlt2 := hdir (t' * w) u' hβ_pos hneg_tw
        have htt : t' * (t' * w) = w := by
          simp only [t', mul_assoc, inv_mul_cancel_left, cs.simple_mul_simple_cancel_left,
            mul_inv_cancel_left]
        rw [htt] at hlt2
        omega
      exact (titsRep_root_pos_or_neg cs (w⁻¹ * u') b).resolve_left hnotpos
    intro x v hv_pos hxv_neg
    obtain ⟨η, hη_red, rfl⟩ := cs.exists_isReduced x
    have hex : ∃ k : ℕ, ∃ hk : k < η.length,
        IsPosVec (titsRep cs ((cs.wordProd (η.take k))⁻¹ * v) (Pi.single b 1)) ∧
        IsNegVec (titsRep cs ((cs.wordProd (η.take (k + 1)))⁻¹ * v) (Pi.single b 1)) := by
      have hfind : ∀ m : ℕ, m ≤ η.length →
          IsNegVec (titsRep cs ((cs.wordProd (η.take m))⁻¹ * v) (Pi.single b 1)) →
          ∃ k < m,
            IsPosVec (titsRep cs ((cs.wordProd (η.take k))⁻¹ * v) (Pi.single b 1)) ∧
            IsNegVec (titsRep cs ((cs.wordProd (η.take (k + 1)))⁻¹ * v) (Pi.single b 1)) := by
        intro m
        induction m with
        | zero =>
          intro _ h0
          simp only [List.take_zero, wordProd_nil, inv_one, one_mul] at h0
          exfalso; apply hv_pos.2; ext t_i
          have a1 : 0 ≤ titsRep cs v (Pi.single b 1) t_i := hv_pos.1 t_i
          have a2 : 0 ≤ -(titsRep cs v (Pi.single b 1) t_i) := h0.1 t_i
          change titsRep cs v (Pi.single b 1) t_i = 0
          linarith
        | succ m ihm =>
          intro hm hneg_m
          rcases titsRep_root_pos_or_neg cs ((cs.wordProd (η.take m))⁻¹ * v) b with hp | hn
          · exact ⟨m, Nat.lt_succ_self m, hp, hneg_m⟩
          · obtain ⟨k, hkm, h1, h2⟩ := ihm (by omega) hn
            exact ⟨k, by omega, h1, h2⟩
      obtain ⟨k, hkl, h1, h2⟩ := hfind η.length le_rfl (by simpa using hxv_neg)
      exact ⟨k, hkl, h1, h2⟩
    obtain ⟨k, hk, hpos_k, hneg_k1⟩ := hex
    have hstep : titsRep cs ((cs.wordProd (η.take (k + 1)))⁻¹ * v) (Pi.single b 1) =
        sRefl M η[k] (titsRep cs ((cs.wordProd (η.take k))⁻¹ * v) (Pi.single b 1)) := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, wordProd_append,
        wordProd_singleton, mul_inv_rev, inv_simple, mul_assoc, map_mul, Module.End.mul_apply,
        titsRep_simple]
    rw [hstep] at hneg_k1
    obtain ⟨c, hc_pos, hc_eq⟩ := eq_smul_single_of_pos_of_sRefl_neg M hpos_k hneg_k1
    have hconj_vec : titsRep cs (cs.wordProd (η.take k)) (Pi.single η[k] 1) =
        c⁻¹ • titsRep cs v (Pi.single b 1) := by
      have h1 := congrArg (titsRep cs (cs.wordProd (η.take k))) hc_eq
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left, map_smul] at h1
      have h2 := congrArg (c⁻¹ • ·) h1
      simpa [smul_smul, inv_mul_cancel₀ (ne_of_gt hc_pos)] using h2.symm
    have hteq : cs.wordProd (η.take k) * cs.simple η[k] * (cs.wordProd (η.take k))⁻¹ =
        v * cs.simple b * v⁻¹ :=
      eq_conj_of_titsRep_smul cs (inv_ne_zero (ne_of_gt hc_pos)) hconj_vec
    have hlis : (cs.leftInvSeq η).getD k 1 = v * cs.simple b * v⁻¹ := by
      rw [List.getD_eq_getElem _ 1 (by simp [hk]), cs.getElem_leftInvSeq η k hk, hteq]
    have herase : (v * cs.simple b * v⁻¹) * cs.wordProd η = cs.wordProd (η.eraseIdx k) := by
      rw [← hlis, cs.getD_leftInvSeq_mul_wordProd η k]
    rw [herase]
    calc cs.length (cs.wordProd (η.eraseIdx k))
      _ ≤ (η.eraseIdx k).length := cs.length_wordProd_le _
      _ < η.length := by rw [← List.length_eraseIdx_add_one hk]; exact lt_add_one _
      _ = cs.length (cs.wordProd η) := hη_red.symm
  have hfind : ∀ m : ℕ, m ≤ ω.length →
      IsNegVec (titsRep cs ((cs.wordProd (ω.take m))⁻¹ * u') (Pi.single b 1)) →
      ∃ k < m,
        IsPosVec (titsRep cs ((cs.wordProd (ω.take k))⁻¹ * u') (Pi.single b 1)) ∧
        IsNegVec (titsRep cs ((cs.wordProd (ω.take (k + 1)))⁻¹ * u') (Pi.single b 1)) := by
    intro m
    induction m with
    | zero =>
      intro _ h0
      simp only [List.take_zero, wordProd_nil, inv_one, one_mul] at h0
      exfalso; apply hβ_pos.2; ext t_i
      have a1 : 0 ≤ titsRep cs u' (Pi.single b 1) t_i := hβ_pos.1 t_i
      have a2 : 0 ≤ -(titsRep cs u' (Pi.single b 1) t_i) := h0.1 t_i
      change titsRep cs u' (Pi.single b 1) t_i = 0
      linarith
    | succ m ihm =>
      intro hm hneg_m
      rcases titsRep_root_pos_or_neg cs ((cs.wordProd (ω.take m))⁻¹ * u') b with hp | hn
      · exact ⟨m, Nat.lt_succ_self m, hp, hneg_m⟩
      · obtain ⟨k, hkm, h1, h2⟩ := ihm (by omega) hn
        exact ⟨k, by omega, h1, h2⟩
  obtain ⟨k, hk, hpos_k, hneg_k1⟩ := hfind ω.length le_rfl (by simpa [w] using hneg_end)
  have hstep : titsRep cs ((cs.wordProd (ω.take (k + 1)))⁻¹ * u') (Pi.single b 1) =
      sRefl M ω[k] (titsRep cs ((cs.wordProd (ω.take k))⁻¹ * u') (Pi.single b 1)) := by
    rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, wordProd_append,
      wordProd_singleton, mul_inv_rev, inv_simple, mul_assoc, map_mul, Module.End.mul_apply,
      titsRep_simple]
  rw [hstep] at hneg_k1
  obtain ⟨c, hc_pos, hc_eq⟩ := eq_smul_single_of_pos_of_sRefl_neg M hpos_k hneg_k1
  have hconj_vec : titsRep cs (cs.wordProd (ω.take k)) (Pi.single ω[k] 1) =
      c⁻¹ • titsRep cs u' (Pi.single b 1) := by
    have h1 := congrArg (titsRep cs (cs.wordProd (ω.take k))) hc_eq
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left, map_smul] at h1
    have h2 := congrArg (c⁻¹ • ·) h1
    simpa [smul_smul, inv_mul_cancel₀ (ne_of_gt hc_pos)] using h2.symm
  have hteq : cs.wordProd (ω.take k) * cs.simple ω[k] * (cs.wordProd (ω.take k))⁻¹ =
      u' * cs.simple b * u'⁻¹ :=
    eq_conj_of_titsRep_smul cs (inv_ne_zero (ne_of_gt hc_pos)) hconj_vec
  refine ⟨k, hk, ?_, ?_⟩
  · rw [cs.getElem_leftInvSeq ω k hk, hteq]
  · have hlis : (cs.leftInvSeq ω).getD k 1 = u' * cs.simple b * u'⁻¹ := by
      rw [List.getD_eq_getElem _ 1 (by simp [hk]), cs.getElem_leftInvSeq ω k hk, hteq]
    rw [← hlis, cs.getD_leftInvSeq_mul_wordProd ω k]
theorem exists_reduced_sublist {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (ω : List B) :
    ∃ ω' : List B, ω'.Sublist ω ∧ cs.IsReduced ω' ∧ cs.wordProd ω' = cs.wordProd ω := by
  suffices hgen : ∀ n : ℕ, ∀ ω : List B, ω.length = n →
      ∃ ω' : List B, ω'.Sublist ω ∧ cs.IsReduced ω' ∧ cs.wordProd ω' = cs.wordProd ω from
    hgen ω.length ω rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro ω hlen
    by_cases hred : cs.IsReduced ω
    · exact ⟨ω, List.Sublist.refl ω, hred, rfl⟩
    ·
      have hlt : cs.length (cs.wordProd ω) < ω.length :=
        lt_of_le_of_ne (cs.length_wordProd_le ω) hred
      have hex : ∃ j : ℕ, ∃ hj : j < ω.length,
          cs.length (cs.simple ω[j] * cs.wordProd (ω.drop (j + 1))) <
          cs.length (cs.wordProd (ω.drop (j + 1))) := by
        by_contra hno
        push Not at hno
        have hstep : ∀ m : ℕ, m ≤ ω.length →
            cs.length (cs.wordProd (ω.drop (ω.length - m))) = m := by
          intro m
          induction m with
          | zero => intro _; simp
          | succ m ihm =>
            intro hm
            have hidx : ω.length - (m + 1) < ω.length := by omega
            have hdrop : ω.drop (ω.length - (m + 1)) =
                ω[ω.length - (m + 1)] :: ω.drop (ω.length - m) := by
              rw [List.drop_eq_getElem_cons hidx]
              congr 2; omega
            rw [hdrop, wordProd_cons]
            have hge := hno (ω.length - (m + 1)) hidx
            have hsub : ω.length - (m + 1) + 1 = ω.length - m := by omega
            rw [hsub] at hge
            have hchoice := cs.length_simple_mul (cs.wordProd (ω.drop (ω.length - m))) ω[ω.length - (m + 1)]
            have ihm' := ihm (by omega)
            omega
        have := hstep ω.length le_rfl
        simp at this
        omega
      obtain ⟨j, hj, hdrop_lt⟩ := hex
      have hinv : cs.IsLeftInversion (cs.wordProd (ω.drop (j + 1))) (cs.simple ω[j]) :=
        ⟨cs.isReflection_simple ω[j], hdrop_lt⟩
      obtain ⟨k, hk, _, herase⟩ := strong_exchange_left cs (ω.drop (j + 1)) hinv
      set ω₁ := ω.take j ++ (ω.drop (j + 1)).eraseIdx k
      have hsub1 : ω₁.Sublist ω := by
        have hsplit : ω = ω.take j ++ ω[j] :: ω.drop (j + 1) := by
          have := (List.take_append_drop j ω).symm
          rwa [List.drop_eq_getElem_cons hj] at this
        rw [hsplit]
        refine List.Sublist.append (List.Sublist.refl _) ?_
        exact List.Sublist.trans (List.eraseIdx_sublist _ _) (List.sublist_cons_self _ _)
      have hprod1 : cs.wordProd ω₁ = cs.wordProd ω := by
        have hsplit : ω = ω.take j ++ ω[j] :: ω.drop (j + 1) := by
          have := (List.take_append_drop j ω).symm
          rwa [List.drop_eq_getElem_cons hj] at this
        conv_rhs => rw [hsplit]
        rw [wordProd_append, wordProd_append, wordProd_cons, ← herase]
      have hlen1 : ω₁.length < n := by
        have h1 : (ω.drop (j + 1)).length = ω.length - (j + 1) := List.length_drop
        have h2 : ((ω.drop (j + 1)).eraseIdx k).length = (ω.drop (j + 1)).length - 1 :=
          List.length_eraseIdx_of_lt hk
        have h3 : (ω.take j).length = j := List.length_take_of_le (by omega)
        simp only [ω₁, List.length_append, h3, h2, h1]
        omega
      obtain ⟨ω', hsub', hred', hprod'⟩ := ih ω₁.length hlen1 ω₁ rfl
      exact ⟨ω', hsub'.trans hsub1, hred', hprod'.trans hprod1⟩
def parSub {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (K : Finset B) : Subgroup W :=
  Subgroup.closure (cs.simple '' (K : Set B))
lemma exists_isReduced_in_K {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (K : Finset B) {v : W} (hv : v ∈ parSub cs K) :
    ∃ ω : List B, (∀ b ∈ ω, b ∈ K) ∧ cs.IsReduced ω ∧ cs.wordProd ω = v := by
  have hword : ∃ η : List B, (∀ b ∈ η, b ∈ K) ∧ cs.wordProd η = v := by
    refine Subgroup.closure_induction (p := fun u _ => ∃ η : List B, (∀ b ∈ η, b ∈ K) ∧ cs.wordProd η = u)
      ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨b, hb, rfl⟩
      exact ⟨[b], by simpa using hb, by simp⟩
    · exact ⟨[], by simp, by simp⟩
    · rintro x y _ _ ⟨η₁, h1, rfl⟩ ⟨η₂, h2, rfl⟩
      exact ⟨η₁ ++ η₂, fun b hb => (List.mem_append.mp hb).elim (h1 b) (h2 b), cs.wordProd_append η₁ η₂⟩
    · rintro x _ ⟨η, h1, rfl⟩
      exact ⟨η.reverse, fun b hb => h1 b (List.mem_reverse.mp hb), cs.wordProd_reverse η⟩
  obtain ⟨η, hηK, rfl⟩ := hword
  obtain ⟨ω, hsub, hred, hprod⟩ := exists_reduced_sublist cs η
  exact ⟨ω, fun b hb => hηK b (hsub.subset hb), hred, hprod⟩
lemma strong_exchange_right {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (ω : List B) {t : W} (ht : cs.IsRightInversion (cs.wordProd ω) t) :
    ∃ k : ℕ, k < ω.length ∧ cs.wordProd ω * t = cs.wordProd (ω.eraseIdx k) := by
  have hli : cs.IsLeftInversion (cs.wordProd ω.reverse) t := by
    rw [cs.wordProd_reverse]
    exact cs.isLeftInversion_inv_iff.mpr ht
  obtain ⟨j, hj, _, herase⟩ := strong_exchange_left cs ω.reverse hli
  have hj' : j < ω.length := by simpa using hj
  refine ⟨ω.length - 1 - j, by omega, ?_⟩
  have hrev_eq : (ω.reverse.eraseIdx j).reverse = ω.eraseIdx (ω.length - 1 - j) := by
    rw [List.eraseIdx_eq_take_drop_succ, List.eraseIdx_eq_take_drop_succ, List.reverse_append,
      List.take_reverse, List.drop_reverse, List.reverse_reverse, List.reverse_reverse]
    congr 1
    · congr 1; omega
    · congr 1; omega
  have h1 := congrArg Inv.inv herase
  rw [mul_inv_rev, ht.1.inv, cs.wordProd_reverse, inv_inv, ← cs.wordProd_reverse, hrev_eq] at h1
  exact h1
lemma length_mul_of_coset_min {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (K : Finset B) {x : W}
    (hmin : ∀ v ∈ parSub cs K, cs.length x ≤ cs.length (x * v))
    {v : W} (hv : v ∈ parSub cs K) :
    cs.length (x * v) = cs.length x + cs.length v := by
  obtain ⟨ω, hωK, hωred, rfl⟩ := exists_isReduced_in_K cs K hv
  induction ω using List.reverseRecOn with
  | nil => simp
  | append_singleton ω b ih =>
    have hωred' : cs.IsReduced ω := by
      simpa [List.take_left] using hωred.take ω.length
    have hωK' : ∀ a ∈ ω, a ∈ K := fun a ha => hωK a (List.mem_append_left _ ha)
    have hbK : b ∈ K := hωK b (List.mem_append_right _ (List.mem_singleton_self b))
    have hω_mem : cs.wordProd ω ∈ parSub cs K := by
      have h1 : ∀ l : List B, (∀ a ∈ l, a ∈ K) → cs.wordProd l ∈ parSub cs K := by
        intro l hl
        induction l with
        | nil => simp
        | cons a t iht =>
          rw [wordProd_cons]
          exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨a, hl a (by simp), rfl⟩)
            (iht fun c hc => hl c (by simp [hc]))
      exact h1 ω hωK'
    have hih := ih hωK' hωred' hω_mem
    have hlen_wb : cs.length (cs.wordProd (ω ++ [b])) = cs.length (cs.wordProd ω) + 1 := by
      rw [hωred, hωred', List.length_append, List.length_singleton]
    rw [wordProd_append, wordProd_singleton, ← mul_assoc]
    have hchoice := cs.length_mul_simple (x * cs.wordProd ω) b
    rcases hchoice with hinc | hdec
    · rw [hinc, hih, ← wordProd_singleton (cs := cs) b, ← wordProd_append, hlen_wb]; omega
    ·
      exfalso
      obtain ⟨η, hηred, rfl⟩ := cs.exists_isReduced x
      have hri : cs.IsRightInversion (cs.wordProd (η ++ ω)) (cs.simple b) := by
        rw [wordProd_append]
        exact ⟨cs.isReflection_simple b, by omega⟩
      obtain ⟨k, hk, herase⟩ := strong_exchange_right cs (η ++ ω) hri
      rw [List.length_append] at hk
      by_cases hkη : k < η.length
      ·
        rw [List.eraseIdx_append_of_lt_length hkη, wordProd_append, wordProd_append] at herase
        have hrel : cs.wordProd (η.eraseIdx k) =
            cs.wordProd η * (cs.wordProd ω * cs.simple b * (cs.wordProd ω)⁻¹) := by
          have := congrArg (· * (cs.wordProd ω)⁻¹) herase
          simpa [mul_assoc] using this.symm
        have hconj_mem : cs.wordProd ω * cs.simple b * (cs.wordProd ω)⁻¹ ∈ parSub cs K :=
          Subgroup.mul_mem _ (Subgroup.mul_mem _ hω_mem
            (Subgroup.subset_closure ⟨b, hbK, rfl⟩)) (Subgroup.inv_mem _ hω_mem)
        have hle := hmin _ hconj_mem
        rw [← hrel] at hle
        have hlt : cs.length (cs.wordProd (η.eraseIdx k)) < cs.length (cs.wordProd η) := by
          calc cs.length (cs.wordProd (η.eraseIdx k))
            _ ≤ (η.eraseIdx k).length := cs.length_wordProd_le _
            _ < η.length := by rw [← List.length_eraseIdx_add_one hkη]; exact lt_add_one _
            _ = cs.length (cs.wordProd η) := hηred.symm
        omega
      ·
        push Not at hkη
        rw [List.eraseIdx_append_of_length_le hkη, wordProd_append, wordProd_append, mul_assoc] at herase
        have hcancel := mul_left_cancel herase
        have hlt : cs.length (cs.wordProd (ω ++ [b])) < (ω ++ [b]).length := by
          rw [wordProd_append, wordProd_singleton, hcancel]
          calc cs.length (cs.wordProd (ω.eraseIdx (k - η.length)))
            _ ≤ (ω.eraseIdx (k - η.length)).length := cs.length_wordProd_le _
            _ < ω.length := by
                rw [← List.length_eraseIdx_add_one (by omega : k - η.length < ω.length)]
                exact lt_add_one _
            _ < (ω ++ [b]).length := by simp
        rw [hωred] at hlt
        exact lt_irrefl _ hlt
theorem existsUnique_minimal_coset_rep {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (K : Finset B) (w : W) :
    ∃! x : W, x⁻¹ * w ∈ parSub cs K ∧ (∀ b ∈ K, ¬ cs.IsRightDescent x b) := by
  have hne : {n : ℕ | ∃ y : W, y⁻¹ * w ∈ parSub cs K ∧ cs.length y = n}.Nonempty :=
    ⟨cs.length w, w, by simp, rfl⟩
  obtain ⟨x, hxmem, hxlen⟩ := Nat.sInf_mem hne
  have hmin : ∀ v ∈ parSub cs K, cs.length x ≤ cs.length (x * v) := by
    intro v hv
    rw [hxlen]
    apply Nat.sInf_le
    refine ⟨x * v, ?_, rfl⟩
    have h1 : (x * v)⁻¹ * w = v⁻¹ * (x⁻¹ * w) := by group
    rw [h1]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hv) hxmem
  have hnd : ∀ b ∈ K, ¬ cs.IsRightDescent x b := by
    intro b hb hdesc
    have hle := hmin (cs.simple b) (Subgroup.subset_closure ⟨b, hb, rfl⟩)
    unfold IsRightDescent at hdesc
    omega
  refine ⟨x, ⟨hxmem, hnd⟩, ?_⟩
  rintro y ⟨hymem, hynd⟩
  set v := x⁻¹ * y
  have hvmem : v ∈ parSub cs K := by
    have h1 : v = (x⁻¹ * w) * (y⁻¹ * w)⁻¹ := by simp only [v]; group
    rw [h1]
    exact Subgroup.mul_mem _ hxmem (Subgroup.inv_mem _ hymem)
  by_contra hne_xy
  have hv1 : v ≠ 1 := by
    intro hv1
    apply hne_xy
    have := congrArg (x * ·) hv1
    simpa [v] using this
  obtain ⟨ω, hωK, hωred, hωprod⟩ := exists_isReduced_in_K cs K hvmem
  have hωne : ω ≠ [] := by
    intro h0; subst h0; simp at hωprod; exact hv1 hωprod.symm
  have hex_last : ∃ ω' b, ω = ω' ++ [b] := by
    cases hrev : ω.reverse with
    | nil => exact (hωne (List.reverse_eq_nil_iff.mp hrev)).elim
    | cons b t =>
      refine ⟨t.reverse, b, ?_⟩
      have := congrArg List.reverse hrev
      simpa using this
  obtain ⟨ω', b, rfl⟩ := hex_last
  have hbK : b ∈ K := hωK b (by simp)
  have hvs_mem : v * cs.simple b ∈ parSub cs K :=
    Subgroup.mul_mem _ hvmem (Subgroup.subset_closure ⟨b, hbK, rfl⟩)
  have hvs_len : cs.length (v * cs.simple b) < cs.length v := by
    have hmul_b : v * cs.simple b = cs.wordProd ω' := by
      rw [← hωprod, wordProd_append, wordProd_singleton, mul_assoc,
        cs.simple_mul_simple_self, mul_one]
    calc cs.length (v * cs.simple b)
      _ = cs.length (cs.wordProd ω') := by rw [hmul_b]
      _ ≤ ω'.length := cs.length_wordProd_le _
      _ < (ω' ++ [b]).length := by simp
      _ = cs.length (cs.wordProd (ω' ++ [b])) := hωred.symm
      _ = cs.length v := by rw [hωprod]
  have hy_eq : y = x * v := by simp [v]
  have hdesc : cs.IsRightDescent y b := by
    unfold IsRightDescent
    rw [hy_eq, mul_assoc, length_mul_of_coset_min cs K hmin hvs_mem,
      length_mul_of_coset_min cs K hmin hvmem]
    omega
  exact hynd b hbK hdesc
lemma length_mul_of_not_rightDescent {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (K : Finset B) {x : W}
    (hnd : ∀ b ∈ K, ¬ cs.IsRightDescent x b) {v : W} (hv : v ∈ parSub cs K) :
    cs.length (x * v) = cs.length x + cs.length v := by
  have hne : {n : ℕ | ∃ y : W, y⁻¹ * x ∈ parSub cs K ∧ cs.length y = n}.Nonempty :=
    ⟨cs.length x, x, by simp, rfl⟩
  obtain ⟨x₀, hx₀mem, hx₀len⟩ := Nat.sInf_mem hne
  have hmin : ∀ u ∈ parSub cs K, cs.length x₀ ≤ cs.length (x₀ * u) := by
    intro u hu
    rw [hx₀len]
    apply Nat.sInf_le
    refine ⟨x₀ * u, ?_, rfl⟩
    have h1 : (x₀ * u)⁻¹ * x = u⁻¹ * (x₀⁻¹ * x) := by group
    rw [h1]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hu) hx₀mem
  have hx₀nd : ∀ b ∈ K, ¬ cs.IsRightDescent x₀ b := by
    intro b hb hdesc
    have hle := hmin (cs.simple b) (Subgroup.subset_closure ⟨b, hb, rfl⟩)
    unfold IsRightDescent at hdesc
    omega
  have hx_eq : x = x₀ := by
    obtain ⟨u, _, huniq⟩ := existsUnique_minimal_coset_rep cs K x
    have h1 : x = u := huniq x ⟨by simp, hnd⟩
    have h2 : x₀ = u := huniq x₀ ⟨hx₀mem, hx₀nd⟩
    exact h1.trans h2.symm
  rw [hx_eq]
  exact length_mul_of_coset_min cs K hmin hv
theorem length_mul_sub_of_all_rightDescent {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (K : Finset B) {u : W}
    (hdesc : ∀ k ∈ K, cs.IsRightDescent u k) {v : W} (hv : v ∈ parSub cs K) :
    cs.length (u * v) + cs.length v = cs.length u := by
  obtain ⟨ω, hωK, hωred, rfl⟩ := exists_isReduced_in_K cs K hv
  have hsupp : ∀ (l : List B), (∀ a ∈ l, a ∈ K) → ∀ (v₀ : B → ℝ),
      (∀ r ∉ K, v₀ r = 0) → ∀ r ∉ K, titsRep cs (cs.wordProd l) v₀ r = 0 := by
    intro l
    induction l with
    | nil => intro _ v₀ hv₀ r hr; simpa using hv₀ r hr
    | cons a t iht =>
      intro hl v₀ hv₀ r hr
      rw [wordProd_cons, map_mul, Module.End.mul_apply, titsRep_simple, sRefl_apply]
      have haK : a ∈ K := hl a (by simp)
      have hra : r ≠ a := fun h => hr (h ▸ haK)
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, if_neg hra, mul_zero,
        sub_zero]
      exact iht (fun c hc => hl c (by simp [hc])) v₀ hv₀ r hr
  have hu_neg : ∀ k ∈ K, IsNegVec (titsRep cs u (Pi.single k 1)) := by
    intro k hk
    rcases titsRep_root_pos_or_neg cs u k with hp | hn
    · exfalso
      have hni : ¬ cs.IsRightDescent (u * cs.simple k) k :=
        (cs.isRightDescent_iff_not_isRightDescent_mul).mp (hdesc k hk)
      have hpos2 := titsRep_pos_of_not_isRightDescent cs (u * cs.simple k) k hni
      have heq : titsRep cs (u * cs.simple k) (Pi.single k 1) = -(titsRep cs u (Pi.single k 1)) := by
        rw [map_mul, Module.End.mul_apply, titsRep_simple, sRefl_single_self, map_neg]
      rw [heq] at hpos2
      apply hp.2; ext r
      have a1 : 0 ≤ titsRep cs u (Pi.single k 1) r := hp.1 r
      have a2 : 0 ≤ -(titsRep cs u (Pi.single k 1) r) := hpos2.1 r
      change titsRep cs u (Pi.single k 1) r = 0
      linarith
    · exact hn
  suffices htake : ∀ m : ℕ, m ≤ ω.length →
      cs.length (u * cs.wordProd (ω.take m)) + m = cs.length u by
    have := htake ω.length le_rfl
    rw [hωred.eq]
    simpa using this
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ihm =>
    intro hm
    have hmlt : m < ω.length := by omega
    have htake_succ : ω.take (m + 1) = ω.take m ++ [ω[m]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hmlt, Option.toList_some]
    set b := ω[m]
    have hbK : b ∈ K := hωK b (List.getElem_mem hmlt)
    have hred_m1 : cs.IsReduced (ω.take (m + 1)) := hωred.take (m + 1)
    have hred_m : cs.IsReduced (ω.take m) := hωred.take m
    have hnotdesc_m : ¬ cs.IsRightDescent (cs.wordProd (ω.take m)) b := by
      intro hd
      unfold IsRightDescent at hd
      have h1 : cs.length (cs.wordProd (ω.take (m + 1))) = m + 1 := by
        rw [hred_m1, List.length_take_of_le hm]
      have h2 : cs.length (cs.wordProd (ω.take m)) = m := by
        rw [hred_m, List.length_take_of_le (by omega)]
      rw [htake_succ, wordProd_append, wordProd_singleton] at h1
      omega
    set y := titsRep cs (cs.wordProd (ω.take m)) (Pi.single b 1)
    have hy_pos : IsPosVec y := titsRep_pos_of_not_isRightDescent cs _ b hnotdesc_m
    have hy_supp : ∀ r ∉ K, y r = 0 := by
      apply hsupp (ω.take m) (fun a ha => hωK a (List.mem_of_mem_take ha))
      intro r hr
      have hrb : r ≠ b := fun h => hr (h ▸ hbK)
      simp [hrb]
    have hy_exp : y = ∑ k ∈ K, y k • Pi.single k (1 : ℝ) := by
      ext r
      rw [Finset.sum_apply]
      by_cases hrK : r ∈ K
      · rw [Finset.sum_eq_single r]
        · simp
        · intro k _ hkr; simp [Ne.symm hkr]
        · intro hr'; exact (hr' hrK).elim
      · rw [hy_supp r hrK]
        symm
        refine Finset.sum_eq_zero fun k hk => ?_
        have hrk : r ≠ k := fun h => hrK (h ▸ hk)
        simp [hrk]
    have huy_neg : IsNegVec (titsRep cs (u * cs.wordProd (ω.take m)) (Pi.single b 1)) := by
      rw [map_mul, Module.End.mul_apply]
      change IsNegVec (titsRep cs u y)
      rw [hy_exp, map_sum]
      refine ⟨fun r => ?_, ?_⟩
      · simp only [Pi.neg_apply, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_nonneg fun k hk => ?_
        have h1 : 0 ≤ y k := hy_pos.1 k
        have h2 : 0 ≤ -(titsRep cs u (Pi.single k 1) r) := (hu_neg k hk).1 r
        nlinarith
      · intro h0
        have hneg0 : titsRep cs u y = 0 := by
          rw [hy_exp, map_sum]
          simpa using neg_eq_zero.mp h0
        have hy0 : y = 0 := by
          have := congrArg (titsRep cs u⁻¹) hneg0
          rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply,
            map_zero] at this
          exact this
        exact hy_pos.2 hy0
    have hdesc_step : cs.IsRightDescent (u * cs.wordProd (ω.take m)) b := by
      by_contra hnd
      have hp := titsRep_pos_of_not_isRightDescent cs (u * cs.wordProd (ω.take m)) b hnd
      apply hp.2; ext r
      have a1 : 0 ≤ titsRep cs (u * cs.wordProd (ω.take m)) (Pi.single b 1) r := hp.1 r
      have a2 : 0 ≤ -(titsRep cs (u * cs.wordProd (ω.take m)) (Pi.single b 1) r) := huy_neg.1 r
      change titsRep cs (u * cs.wordProd (ω.take m)) (Pi.single b 1) r = 0
      linarith
    have hstep_len := cs.isRightDescent_iff.mp hdesc_step
    have hih := ihm (by omega)
    rw [htake_succ, wordProd_append, wordProd_singleton, ← mul_assoc]
    omega
theorem parSub_finite_of_rightDescent {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (K : Finset B) {u : W}
    (hdesc : ∀ k ∈ K, cs.IsRightDescent u k) :
    (parSub cs K : Set W).Finite := by
  have hle : ∀ v ∈ parSub cs K, cs.length v ≤ cs.length u := fun v hv => by
    have := length_mul_sub_of_all_rightDescent cs K hdesc hv
    omega
  suffices hball : ∀ L : ℕ, {v : W | cs.length v ≤ L}.Finite from
    (hball (cs.length u)).subset hle
  intro L
  induction L with
  | zero =>
    apply (Set.finite_singleton (1 : W)).subset
    intro v hv
    exact cs.length_eq_zero_iff.mp (Nat.le_zero.mp hv)
  | succ L ih =>
    have hsub : {v : W | cs.length v ≤ L + 1} ⊆
        {v : W | cs.length v ≤ L} ∪
        (fun p : W × B => p.1 * cs.simple p.2) '' ({v : W | cs.length v ≤ L} ×ˢ Set.univ) := by
      intro v hv
      change cs.length v ≤ L + 1 at hv
      by_cases hL : cs.length v ≤ L
      · exact Or.inl hL
      · right
        have hv1 : v ≠ 1 := by intro h; subst h; simp at hL
        obtain ⟨b, hb⟩ := cs.exists_rightDescent_of_ne_one hv1
        have hlen := cs.isRightDescent_iff.mp hb
        refine ⟨(v * cs.simple b, b), ⟨by change cs.length (v * cs.simple b) ≤ L; omega, trivial⟩, ?_⟩
        simp [mul_assoc]
    exact (ih.union ((ih.prod Set.finite_univ).image _)).subset hsub
theorem existsUnique_parabolic_longest {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (K : Finset B) (hfin : (parSub cs K : Set W).Finite) :
    ∃! u : W, u ∈ parSub cs K ∧ ∀ k ∈ K, cs.IsRightDescent u k := by
  classical
  let S := hfin.toFinset
  have hne : S.Nonempty := ⟨1, hfin.mem_toFinset.mpr (Subgroup.one_mem _)⟩
  obtain ⟨u, huS, humax⟩ := S.exists_max_image cs.length hne
  have humem : u ∈ parSub cs K := hfin.mem_toFinset.mp huS
  have hudesc : ∀ k ∈ K, cs.IsRightDescent u k := by
    intro k hk
    have huk : u * cs.simple k ∈ parSub cs K :=
      Subgroup.mul_mem _ humem (Subgroup.subset_closure ⟨k, hk, rfl⟩)
    have hle := humax (u * cs.simple k) (hfin.mem_toFinset.mpr huk)
    have hne_len := cs.length_mul_simple_ne u k
    exact lt_of_le_of_ne hle hne_len
  refine ⟨u, ⟨humem, hudesc⟩, ?_⟩
  rintro v ⟨hvmem, hvdesc⟩
  have h1 := length_mul_sub_of_all_rightDescent cs K hudesc (Subgroup.inv_mem _ hvmem)
  have h2 := length_mul_sub_of_all_rightDescent cs K hvdesc (Subgroup.inv_mem _ humem)
  have hinv_len : cs.length (u * v⁻¹) = cs.length (v * u⁻¹) := by
    rw [← cs.length_inv (u * v⁻¹), mul_inv_rev, inv_inv]
  rw [cs.length_inv] at h1 h2
  have h0 : cs.length (u * v⁻¹) = 0 := by omega
  exact (eq_of_mul_inv_eq_one (cs.length_eq_zero_iff.mp h0)).symm
end TitsRep
end TitsExchange159
end
end

-- Descent158
section
noncomputable section
namespace Descent158
open Finset
open scoped Classical
variable {S W : Type*} [Fintype S] [Group W]
  {M : CoxeterMatrix S} (cs : CoxeterSystem M W)
def up (w : W) : Finset S :=
  univ.filter (fun i => ¬ cs.IsRightDescent w i)
def down (w : W) : Finset S :=
  univ.filter (cs.IsRightDescent w)
theorem mem_up {w : W} {i : S} :
    i ∈ up cs w ↔ cs.length (w * cs.simple i) = cs.length w + 1 := by
  simp only [up, mem_filter, mem_univ, true_and, cs.not_isRightDescent_iff]
theorem mem_down {w : W} {i : S} :
    i ∈ down cs w ↔ cs.length (w * cs.simple i) + 1 = cs.length w := by
  simp only [down, mem_filter, mem_univ, true_and, cs.isRightDescent_iff]
theorem exists_down {w : W} (hw : w ≠ 1) : (down cs w).Nonempty := by
  obtain ⟨i,hi⟩ := cs.exists_rightDescent_of_ne_one hw
  exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
def sphere : ℕ → Finset W
  | 0 => {1}
  | n+1 => (sphere n).biUnion fun w => (up cs w).image (fun i => w * cs.simple i)
@[simp] theorem mem_sphere (n : ℕ) {w : W} : w ∈ sphere cs n ↔ cs.length w = n := by
  induction n generalizing w with
  | zero => simp [sphere, cs.length_eq_zero_iff]
  | succ n ih =>
    rw [sphere]
    constructor
    · intro h
      obtain ⟨u,hu,hw⟩ := mem_biUnion.mp h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
      rw [(mem_up cs).mp hi, ih.mp hu]
    · intro hw
      have ne : w ≠ 1 := by
        intro e
        simp [e] at hw
      obtain ⟨i,hi⟩ := exists_down cs ne
      have step := (mem_down cs).mp hi
      have e : cs.length (w * cs.simple i) = n := Nat.succ.inj (step.trans hw)
      refine mem_biUnion.mpr ⟨_, ih.mpr e, mem_image.mpr ⟨i, (mem_up cs).mpr ?_, ?_⟩⟩
      · rw [cs.simple_mul_simple_cancel_right, step]
      · exact cs.simple_mul_simple_cancel_right i
variable {K : Type*} [Field K]
theorem sum_arcs (n : ℕ) (H : W → S → K) :
    (∑ w ∈ sphere cs n, ∑ i ∈ up cs w, H (w * cs.simple i) i) =
    ∑ w ∈ sphere cs (n+1), ∑ i ∈ down cs w, H w i := by
  simp only [up, down, sum_filter]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter, ← sum_filter]
  refine sum_bij' (fun w _ => w * cs.simple i) (fun w _ => w * cs.simple i)
    ?_ ?_ (fun _ _ => cs.simple_mul_simple_cancel_right i)
    (fun _ _ => cs.simple_mul_simple_cancel_right i) (fun _ _ => rfl)
  · intro w hw
    obtain ⟨h,h'⟩ := mem_filter.mp hw
    have e := cs.not_isRightDescent_iff.mp h'
    refine mem_filter.mpr ⟨(mem_sphere cs _).mpr ?_, cs.isRightDescent_iff.mpr ?_⟩
    · rw [e, (mem_sphere cs n).mp h]
    · rw [cs.simple_mul_simple_cancel_right, e]
  · intro w hw
    obtain ⟨h,h'⟩ := mem_filter.mp hw
    have e := cs.isRightDescent_iff.mp h'
    refine mem_filter.mpr ⟨(mem_sphere cs _).mpr ?_, cs.not_isRightDescent_iff.mpr ?_⟩
    · exact Nat.succ.inj (e.trans ((mem_sphere cs (n+1)).mp h))
    · rw [cs.simple_mul_simple_cancel_right, e]
def normal (b : S → K) (w : W) : K := ∑ i ∈ down cs w, b i
theorem normal_one (w : W) :
    normal cs (fun _ => (1 : K)) w = ((down cs w).card : K) := by
  simp [normal]
variable [LinearOrder K] [IsStrictOrderedRing K]
theorem normal_pos (b : S → K) (hb : ∀ i, 0 < b i) {w : W} (h : w ≠ 1) :
    0 < normal cs b w := sum_pos (fun i _ => hb i) (exists_down cs h)
def run (b : S → K) (f : W → K) : ℕ → W → K
  | 0, w => f w
  | n+1, w => ∑ i ∈ up cs w,
      b i / normal cs b (w * cs.simple i) * run b f n (w * cs.simple i)
theorem layer (b : S → K) (hb : ∀ i, 0 < b i) (n : ℕ) (f : W → K) :
    (∑ w ∈ sphere cs n, ∑ i ∈ up cs w,
        b i / normal cs b (w * cs.simple i) * f (w * cs.simple i)) =
    ∑ w ∈ sphere cs (n+1), f w := by
  rw [sum_arcs cs n (fun v i => b i / normal cs b v * f v)]
  refine sum_congr rfl fun v hv => ?_
  have h : v ≠ 1 := by
    intro e
    simp [e] at hv
  have ne := (normal_pos cs b hb h).ne'
  rw [← sum_mul, ← Finset.sum_div]
  change normal cs b v / normal cs b v * f v = _
  rw [div_self ne, one_mul]
theorem run_sum (b : S → K) (hb : ∀ i, 0 < b i) (f : W → K) (k n : ℕ) :
    ∑ w ∈ sphere cs n, run cs b f k w = ∑ w ∈ sphere cs (n+k), f w := by
  induction k generalizing n with
  | zero => simp [run]
  | succ k ih =>
    simp only [run]
    rw [layer cs b hb n (run cs b f k), ih, show n+1+k = n+(k+1) by omega]
theorem run_one (b : S → K) (hb : ∀ i, 0 < b i) (f : W → K) (n : ℕ) :
    run cs b f n 1 = ∑ w ∈ sphere cs n, f w := by
  simpa only [sphere, sum_singleton, Nat.zero_add] using run_sum cs b hb f n 0
theorem single_mass (b : S → K) (hb : ∀ i, 0 < b i) (v : W) :
    run cs b (fun w => if w = v then 1 else 0) (cs.length v) 1 = 1 := by
  rw [run_one cs b hb]
  simp
end Descent158
end
end

-- SingleDescent159
section
noncomputable section
namespace SingleDescent159
open CoxeterSystem Finset TitsExchange159
open scoped Classical
variable {S W : Type*} [Fintype S] [Group W] {M : CoxeterMatrix S}
  (cs : CoxeterSystem M W)
theorem titsRep_apply_eq_of_mem_parSub_erase (i : S) {v : W}
    (hv : v ∈ parSub cs (univ.erase i)) (x : S → ℝ) :
    titsRep cs v x i = x i := by
  refine Subgroup.closure_induction
    (p := fun u _ => ∀ y : S → ℝ, titsRep cs u y i = y i) ?_ ?_ ?_ ?_ hv x
  · rintro _ ⟨j, hj, rfl⟩ y
    have hji : i ≠ j := (mem_erase.mp hj).1.symm
    rw [titsRep_simple, sRefl_apply]
    simp [hji]
  · intro y; simp
  · intro u₁ u₂ _ _ ih₁ ih₂ y
    rw [map_mul, Module.End.mul_apply, ih₁, ih₂]
  · intro u _ ih y
    have h1 := ih (titsRep cs u⁻¹ y)
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at h1
    exact h1.symm
theorem not_isRightDescent_of_mem_parSub_erase (i : S) {v : W}
    (hv : v ∈ parSub cs (univ.erase i)) : ¬ cs.IsRightDescent v i := by
  intro hd
  have hni : ¬ cs.IsRightDescent (v * cs.simple i) i :=
    (cs.isRightDescent_iff_not_isRightDescent_mul).mp hd
  have hpos := titsRep_pos_of_not_isRightDescent cs (v * cs.simple i) i hni
  have heq : titsRep cs (v * cs.simple i) (Pi.single i 1) =
      -(titsRep cs v (Pi.single i 1)) := by
    rw [map_mul, Module.End.mul_apply, titsRep_simple, sRefl_single_self, map_neg]
  have h0 := hpos.1 i
  rw [heq, Pi.neg_apply] at h0
  have h1 : titsRep cs v (Pi.single i 1) i = 1 := by
    simpa using titsRep_apply_eq_of_mem_parSub_erase cs i hv (Pi.single i 1)
  linarith
theorem eq_one_of_forall_mem_parSub_erase {v : W}
    (hv : ∀ i : S, v ∈ parSub cs (univ.erase i)) : v = 1 := by
  by_contra hv1
  obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hv1
  exact not_isRightDescent_of_mem_parSub_erase cs i (hv i) hi
lemma exists_factor_parSub_erase {K : ℕ}
    (htwo : ∀ w : W, K ≤ cs.length w → 2 ≤ (Descent158.down cs w).card)
    (i : S) (w : W) :
    ∃ u : W, cs.length u < K ∧ u⁻¹ * w ∈ parSub cs (univ.erase i) := by
  suffices hgen : ∀ n : ℕ, ∀ w : W, cs.length w = n →
      ∃ u : W, cs.length u < K ∧ u⁻¹ * w ∈ parSub cs (univ.erase i) from
    hgen (cs.length w) w rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hlen
    by_cases hlt : cs.length w < K
    · exact ⟨w, hlt, by simp⟩
    · have hge : K ≤ cs.length w := Nat.le_of_not_lt hlt
      have hcard : 2 ≤ (Descent158.down cs w).card := htwo w hge
      have hne : ((Descent158.down cs w).erase i).Nonempty := by
        rw [← Finset.card_pos]
        have h1 := Finset.card_erase_le (s := Descent158.down cs w) (a := i)
        by_cases hi : i ∈ Descent158.down cs w
        · rw [Finset.card_erase_of_mem hi]; omega
        · rw [Finset.erase_eq_of_notMem hi]; omega
      obtain ⟨j, hj⟩ := hne
      have hji : j ≠ i := (mem_erase.mp hj).1
      have hjd : j ∈ Descent158.down cs w := (mem_erase.mp hj).2
      have hstep : cs.length (w * cs.simple j) + 1 = cs.length w :=
        (Descent158.mem_down cs).mp hjd
      obtain ⟨u, huK, humem⟩ := ih (cs.length (w * cs.simple j)) (by omega) (w * cs.simple j) rfl
      refine ⟨u, huK, ?_⟩
      have hrew : u⁻¹ * w = (u⁻¹ * (w * cs.simple j)) * cs.simple j := by
        rw [mul_assoc, mul_assoc, cs.simple_mul_simple_self, mul_one]
      rw [hrew]
      exact Subgroup.mul_mem _ humem
        (Subgroup.subset_closure ⟨j, mem_erase.mpr ⟨hji, mem_univ j⟩, rfl⟩)
theorem exists_length_ge_card_down_eq_one [Infinite W] (K : ℕ) :
    ∃ w : W, K ≤ cs.length w ∧ (Descent158.down cs w).card = 1 := by
  by_contra hno
  push Not at hno
  set K' := max K 1
  have htwo : ∀ w : W, K' ≤ cs.length w → 2 ≤ (Descent158.down cs w).card := by
    intro w hw
    have hw1 : w ≠ 1 := by
      intro h; subst h; simp only [cs.length_one] at hw; omega
    have hpos : 1 ≤ (Descent158.down cs w).card :=
      Finset.card_pos.mpr (Descent158.exists_down cs hw1)
    have hne1 : (Descent158.down cs w).card ≠ 1 := hno w (le_trans (le_max_left K 1) hw)
    omega
  let ball : Finset W := (Finset.range K').biUnion (Descent158.sphere cs)
  have hball : ∀ u : W, cs.length u < K' → u ∈ ball := by
    intro u hu
    exact mem_biUnion.mpr ⟨cs.length u, mem_range.mpr hu, (Descent158.mem_sphere cs _).mpr rfl⟩
  let f : W → (S → {u : W // u ∈ ball}) := fun w i =>
    let h := exists_factor_parSub_erase cs htwo i w
    ⟨Classical.choose h, hball _ (Classical.choose_spec h).1⟩
  obtain ⟨w₁, w₂, hne, hfeq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hmem_all : ∀ i : S, w₁⁻¹ * w₂ ∈ parSub cs (univ.erase i) := by
    intro i
    have h1 := Classical.choose_spec (exists_factor_parSub_erase cs htwo i w₁)
    have h2 := Classical.choose_spec (exists_factor_parSub_erase cs htwo i w₂)
    have hu : Classical.choose (exists_factor_parSub_erase cs htwo i w₁) =
        Classical.choose (exists_factor_parSub_erase cs htwo i w₂) := by
      have hi := congrFun hfeq i
      exact congrArg Subtype.val hi
    have hrew : w₁⁻¹ * w₂ =
        ((Classical.choose (exists_factor_parSub_erase cs htwo i w₁))⁻¹ * w₁)⁻¹ *
        ((Classical.choose (exists_factor_parSub_erase cs htwo i w₂))⁻¹ * w₂) := by
      rw [← hu]; group
    rw [hrew]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ h1.2) h2.2
  have h1 : w₁⁻¹ * w₂ = 1 := eq_one_of_forall_mem_parSub_erase cs hmem_all
  exact hne (eq_of_inv_mul_eq_one h1)
theorem single_descent_of_unbounded
    (hunb : ∀ N : ℕ, ∃ w : W, N ≤ cs.length w) (K : ℕ) :
    ∃ w : W, K ≤ cs.length w ∧ (Descent158.down cs w).card = 1 := by
  have : Infinite W := by
    by_contra hnot
    rw [not_infinite_iff_finite] at hnot
    have : Fintype W := Fintype.ofFinite W
    have hne : (univ : Finset W).Nonempty := ⟨1, mem_univ 1⟩
    obtain ⟨m, _, hm⟩ := (univ : Finset W).exists_max_image cs.length hne
    obtain ⟨w, hw⟩ := hunb (cs.length m + 1)
    have hle := hm w (mem_univ w)
    omega
  exact exists_length_ge_card_down_eq_one cs K
end SingleDescent159
end
end

-- Transfer158
section
noncomputable section
namespace Descent158
open Finset Matrix
open scoped Classical
variable {S W : Type*} [Fintype S] [Group W] {M : CoxeterMatrix S}
  (cs : CoxeterSystem M W)
structure Machine (Q : Type*) where
  state : W → Q
  avail : Q → Finset S
  step : Q → S → Q
  letters : ∀ w, avail (state w) = up cs w
  advance : ∀ w i, i ∈ up cs w → step (state w) i = state (w * cs.simple i)
namespace Machine
variable {cs} {Q K : Type*} (A : Machine cs Q) [Field K]
def missing (q : Q) : Finset S := univ.filter (fun i => i ∉ A.avail q)
theorem missing_eq (v : W) : A.missing (A.state v) = down cs v := by
  ext i
  simp [missing, A.letters, up, down]
def mass (b : S → K) (q : Q) : K := ∑ i ∈ A.missing q, b i
theorem mass_state (b : S → K) (v : W) :
    A.mass b (A.state v) = normal cs b v := by rw [mass, missing_eq, normal]
def transfer (k : Q → S → K) : Matrix Q Q K :=
  Matrix.of fun q r => ∑ i ∈ A.avail q, if A.step q i = r then k q i else 0
def biased (b : S → K) : Matrix Q Q K :=
  A.transfer fun q i => b i / A.mass b (A.step q i)
variable [Fintype Q] [DecidableEq Q]
theorem transfer_apply (k : Q → S → K) (x : Q → K) (q : Q) :
    (A.transfer k *ᵥ x) q = ∑ i ∈ A.avail q, k q i * x (A.step q i) := by
  simp only [transfer, mulVec, dotProduct, of_apply, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp [ite_mul]
theorem weighted (b : S → K) (f : Q → K) (n : ℕ) (w : W) :
    (A.biased b ^ n *ᵥ f) (A.state w) =
    run cs b (fun v => f (A.state v)) n w := by
  induction n generalizing w with
  | zero => simp [run]
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, biased, transfer_apply, A.letters, run]
    refine sum_congr rfl fun i hi => ?_
    rw [A.advance _ _ hi, A.mass_state]
    exact congrArg (fun x => b i / normal cs b (w * cs.simple i) * x) (ih _)
variable [LinearOrder K] [IsStrictOrderedRing K]
theorem at_start (b : S → K) (hb : ∀ i, 0 < b i) (f : Q → K) (n : ℕ) :
    (A.biased b ^ n *ᵥ f) (A.state 1) = ∑ w ∈ sphere cs n, f (A.state w) := by
  rw [weighted, run_one cs b hb]
theorem count_elements (b : S → K) (hb : ∀ i, 0 < b i) (n : ℕ) :
    (A.biased b ^ n *ᵥ (fun _ => 1)) (A.state 1) = ((sphere cs n).card : K) := by
  rw [at_start A b hb]
  simp
theorem reciprocal (n : ℕ) :
    ((A.transfer fun q i => (((A.missing (A.step q i)).card : K))⁻¹) ^ n *ᵥ
      (fun _ => 1)) (A.state 1) = ((sphere cs n).card : K) := by
  simpa [biased, mass] using
    A.count_elements (fun _ => (1 : K)) (fun _ => one_pos) n
end Machine
end Descent158
end
end

-- Words158
section
noncomputable section
namespace Descent158
open Finset
open scoped Classical
variable {S W : Type*} [Fintype S] [Group W] {M : CoxeterMatrix S}
  (cs : CoxeterSystem M W) {K : Type*} [Field K]
def words (S : Type*) [Fintype S] : ℕ → Finset (List S)
  | 0 => {[]}
  | n+1 => ((univ : Finset S) ×ˢ words S n).image (fun p => p.1 :: p.2)
@[simp] theorem mem_words (n : ℕ) {a : List S} : a ∈ words S n ↔ a.length = n := by
  induction n generalizing a with
  | zero => simp [words]
  | succ n ih =>
    cases a with
    | nil => simp [words]
    | cons i l => simp [words, ih]
theorem sum_cons (f : List S → K) (n : ℕ) :
    ∑ a ∈ words S (n+1), f a = ∑ i : S, ∑ a ∈ words S n, f (i :: a) := by
  rw [words, sum_image, sum_product]
  intro a _ b _ h
  exact Prod.ext (List.cons.inj h).1 (List.cons.inj h).2
def legal (w : W) (a : List S) : Prop :=
  cs.length (w * cs.wordProd a) = cs.length w + a.length
theorem legal_cons (w : W) (i : S) (a : List S) :
    legal cs w (i :: a) ↔ i ∈ up cs w ∧ legal cs (w * cs.simple i) a := by
  rw [mem_up]
  simp only [legal, cs.wordProd_cons, ← mul_assoc, List.length_cons]
  have h := cs.length_mul_le (w * cs.simple i) (cs.wordProd a)
  have k := cs.length_wordProd_le a
  have l := cs.length_mul_simple w i
  omega
omit [Fintype S] in
@[simp] theorem legal_one (a : List S) : legal cs 1 a ↔ cs.IsReduced a := by
  simp [legal, CoxeterSystem.IsReduced]
def price (b : S → K) : W → List S → K
  | _, [] => 1
  | w, i :: a => b i / normal cs b (w * cs.simple i) * price b (w * cs.simple i) a
theorem run_words (b : S → K) (f : W → K) (n : ℕ) (w : W) :
    run cs b f n w = ∑ a ∈ words S n,
      if legal cs w a then price cs b w a * f (w * cs.wordProd a) else 0 := by
  induction n generalizing w with
  | zero => simp [run, words, legal, price]
  | succ n ih =>
    rw [run, sum_cons]
    rw [show up cs w = univ.filter (fun i => i ∈ up cs w) by ext; simp, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : i ∈ up cs w
    · rw [if_pos h, ih, mul_sum]
      apply sum_congr rfl
      intro a _
      simp [legal_cons, h, price, cs.wordProd_cons, ← mul_assoc]
    · simp [legal_cons, h]
variable [LinearOrder K] [IsStrictOrderedRing K]
theorem sum_reduced (b : S → K) (hb : ∀ i, 0 < b i) (f : W → K) (n : ℕ) :
    (∑ a ∈ (words S n).filter cs.IsReduced,
      price cs b 1 a * f (cs.wordProd a)) = ∑ w ∈ sphere cs n, f w := by
  simpa only [sum_filter, legal_one, one_mul] using
    (run_words cs b f n 1).symm.trans (run_one cs b hb f n)
theorem expression_mass (b : S → K) (hb : ∀ i, 0 < b i) (v : W) :
    (∑ a ∈ (words S (cs.length v)).filter (fun a => cs.wordProd a = v),
      price cs b 1 a) = 1 := by
  have H := sum_reduced cs b hb (fun w => if w = v then 1 else 0) (cs.length v)
  simp only [sum_filter] at H ⊢
  rw [← single_mass cs b hb v, run_one cs b hb, ← H]
  apply sum_congr rfl
  intro a ha
  by_cases e : cs.wordProd a = v
  · have h : cs.IsReduced a := by
      rw [CoxeterSystem.IsReduced, e, (mem_words _).mp ha]
    simp [e, h]
  · simp [e]
end Descent158
end
end

-- Counts158
section
noncomputable section
namespace Descent158.Machine
open Finset Matrix
open scoped Classical
variable {S W : Type*} [Fintype S] [Group W] {M : CoxeterMatrix S}
  {cs : CoxeterSystem M W} {Q K : Type*} (A : Machine cs Q) [Field K]
  [Fintype Q] [DecidableEq Q]
theorem plain (f : Q → K) (n : ℕ) (w : W) :
    (A.transfer (fun _ _ => (1 : K)) ^ n *ᵥ f) (A.state w) =
    ∑ a ∈ words S n, if legal cs w a then f (A.state (w * cs.wordProd a)) else 0 := by
  induction n generalizing w with
  | zero => simp [words, legal]
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, transfer_apply, A.letters, sum_cons]
    rw [show up cs w = univ.filter (fun i => i ∈ up cs w) by ext; simp, sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : i ∈ up cs w
    · rw [if_pos h, A.advance w i h, one_mul, ih]
      simp only [legal_cons, h, true_and, cs.wordProd_cons, ← mul_assoc]
    · simp [legal_cons, h]
theorem count_expressions (n : ℕ) :
    (A.transfer (fun _ _ => (1 : K)) ^ n *ᵥ (fun _ => 1)) (A.state 1) =
    (((words S n).filter cs.IsReduced).card : K) := by
  rw [plain]
  simp
omit [Fintype Q] in
theorem support_eq [LinearOrder K] [IsStrictOrderedRing K]
    (b : S → K) (hb : ∀ i, 0 < b i) (w : W) (q : Q) :
    0 < A.biased b (A.state w) q ↔
      0 < A.transfer (fun _ _ => (1 : K)) (A.state w) q := by
  have P (i) (hi : i ∈ A.avail (A.state w)) :
      0 < b i / A.mass b (A.step (A.state w) i) := by
    rw [A.letters] at hi
    rw [A.advance _ _ hi, mass_state]
    refine div_pos (hb i) (normal_pos cs b hb ?_)
    intro hz
    have := (mem_up cs).mp hi
    rw [hz, cs.length_one] at this
    omega
  simp only [biased, transfer, of_apply, ← sum_filter]
  by_cases h : ((A.avail (A.state w)).filter (fun i => A.step (A.state w) i = q)).Nonempty
  · exact iff_of_true (sum_pos (fun j hj => P j (mem_filter.mp hj).1) h)
      (sum_pos (fun _ _ => one_pos) h)
  · rw [not_nonempty_iff_eq_empty] at h
    simp [h]
end Descent158.Machine
end
end

-- Paths158
section
noncomputable section
namespace Descent158.Machine
open Finset Matrix
open scoped Classical
variable {S W : Type*} [Fintype S] [Group W] {M : CoxeterMatrix S}
  {cs : CoxeterSystem M W} {Q : Type*} (A : Machine cs Q)
def path : ℕ → Q → Q → Prop
  | 0, q, j => q = j
  | n+1, q, j => ∃ s ∈ A.avail q, path n (A.step q s) j
def common (k : ℕ) : Prop := ∀ i j z, A.path k i z → A.path k j z
variable [Fintype Q] [DecidableEq Q] {w : Q → S → ℝ}
  (hw : ∀ q, ∀ i ∈ A.avail q, 0 < w q i)
include hw
theorem positive_mono : Monotone (A.transfer w).mulVecLin := by
  intro x y le q
  rw [mulVecLin_apply, mulVecLin_apply, A.transfer_apply, A.transfer_apply]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (le _) (hw q i hi).le
theorem positive_rows (live : ∀ q, (A.avail q).Nonempty) (q : Q) :
    0 < (A.transfer w).mulVecLin 1 q := by
  rw [mulVecLin_apply, A.transfer_apply]
  exact sum_pos (fun i hi => mul_pos (hw q i hi) one_pos) (live q)
theorem path_test (x : Q → ℝ) (hx : 0 ≤ x) (k : ℕ) (q : Q) :
    0 ≤ ((A.transfer w).mulVecLin ^ k) x q ∧
    (0 < ((A.transfer w).mulVecLin ^ k) x q ↔ ∃ z, A.path k q z ∧ 0 < x z) := by
  induction k generalizing q with
  | zero => simpa [path] using hx q
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, mulVecLin_apply, transfer_apply]
    have hn (s : S) (hs : s ∈ A.avail q) :
        0 ≤ w q s * ((A.transfer w).mulVecLin ^ k) x (A.step q s) :=
      mul_nonneg (hw q s hs).le (ih _).1
    refine ⟨sum_nonneg hn,?_⟩
    rw [Finset.sum_pos_iff_of_nonneg hn]
    constructor
    · rintro ⟨s,hs,h⟩
      obtain ⟨z,hz,hp⟩ := (ih _).2.mp (pos_of_mul_pos_right h (hw q s hs).le)
      exact ⟨z,⟨s,hs,hz⟩,hp⟩
    · rintro ⟨z,⟨s,hs,hz⟩,hp⟩
      exact ⟨s,hs,mul_pos (hw q s hs) ((ih _).2.mpr ⟨z,hz,hp⟩)⟩
theorem mix_of_common {k : ℕ} (h : A.common k) (x : Q → ℝ) (hx : 0 ≤ x) :
    ((A.transfer w).mulVecLin ^ k) x = 0 ∨
      ∀ i, 0 < ((A.transfer w).mulVecLin ^ k) x i := by
  by_cases e : ∃ q z, A.path k q z ∧ 0 < x z
  · obtain ⟨q,z,hz,p⟩ := e
    exact Or.inr fun i => (A.path_test hw x hx k i).2.mpr ⟨z,h q i z hz,p⟩
  refine Or.inl (funext fun q => ?_)
  have p := A.path_test hw x hx k q
  exact le_antisymm (le_of_not_gt fun hq => e ⟨q,p.2.mp hq⟩) p.1
end Descent158.Machine
end
end

-- Grid158
section
noncomputable section
namespace Descent158
open Finset
open scoped Classical
variable {S W : Type*} [Fintype S] [Group W] {M : CoxeterMatrix S}
  (cs : CoxeterSystem M W)
def Straight (h : W) : Prop := ∀ n : ℕ, cs.length (h ^ n) = n * cs.length h
theorem grid {h : W} (st : Straight cs h) (t : W)
    {B : ℕ} (bd : ∀ n, (sphere cs n).card ≤ B) :
    ∃ i j p q : ℕ, p < i ∧ h ^ i * t * h ^ j = h ^ p * t * h ^ q
      ∨ j ≠ q ∧ i = p ∧ h ^ i * t * h ^ j = h ^ p * t * h ^ q := by
  let L := 2 * cs.length h + cs.length t + 1
  let N := L * B + 1
  let A := (range N) ×ˢ (range N)
  let F : ℕ × ℕ → W := fun a => h ^ a.1 * t * h ^ a.2
  have P : (A.image F).card < A.card := by
    let ball := (range (N * L)).biUnion (sphere cs)
    have sub : A.image F ⊆ ball := by
      intro w hw
      obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hw
      simp only [A,mem_product,mem_range] at hij
      refine mem_biUnion.mpr ⟨_,mem_range.mpr ?_, (mem_sphere cs _).mpr rfl⟩
      change cs.length (h ^ i * t * h ^ j) < N * L
      have u := cs.length_mul_le (h ^ i * t) (h ^ j)
      have v := cs.length_mul_le (h ^ i) t
      rw [st j] at u
      rw [st i] at v
      have hN : 1 ≤ N := by unfold N; omega
      unfold L
      nlinarith [Nat.mul_le_mul_right (cs.length h) (Nat.le_of_lt hij.1),
        Nat.mul_le_mul_right (cs.length h) (Nat.le_of_lt hij.2),
        Nat.mul_le_mul_right (cs.length t) hN]
    have hball : ball.card ≤ ∑ _ ∈ range (N*L), B :=
      (card_biUnion_le).trans (sum_le_sum fun i _ => bd i)
    refine lt_of_le_of_lt ((card_le_card sub).trans hball) ?_
    simp only [sum_const,card_range, smul_eq_mul, A, card_product]
    rw [Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (show L*B < N by unfold N;omega) (by unfold N;omega)
  obtain ⟨⟨i,j⟩,_,⟨p,q⟩,_,ne,eq⟩ := exists_ne_map_eq_of_card_image_lt P
  change h ^ i * t * h ^ j = h ^ p * t * h ^ q at eq
  rcases lt_trichotomy p i with lt|rfl|gt
  · exact ⟨i,j,p,q,Or.inl ⟨lt,eq⟩⟩
  · exact ⟨p,j,p,q,Or.inr ⟨fun h => ne (Prod.ext rfl h), rfl,eq⟩⟩
  · exact ⟨p,q,i,j,Or.inl ⟨gt,eq.symm⟩⟩
end Descent158
end
end

-- Loops158
section
noncomputable section
namespace Descent158.Machine
open Finset
variable {S W : Type*} [Fintype S] [Group W] {M : CoxeterMatrix S}
  {cs : CoxeterSystem M W} {Q : Type*} (A : Machine cs Q)
theorem read_path {k : ℕ} {q j : Q} (p : A.path k q j) :
    ∃ h : W, cs.length h ≤ k ∧ ∀ w : W, A.state w = q →
      cs.length (w*h) = cs.length w + k ∧ A.state (w*h) = j := by
  induction k generalizing q with
  | zero =>
    change q = j at p
    subst q
    exact ⟨1,by simp,fun w hw => by simp [hw]⟩
  | succ k ih =>
    obtain ⟨s,hs,r⟩ := p
    obtain ⟨b,lb,hb⟩ := ih r
    refine ⟨cs.simple s * b,?_,?_⟩
    · have h := cs.length_mul_le (cs.simple s) b
      rw [cs.length_simple] at h
      omega
    intro w hw
    subst q
    rw [A.letters] at hs
    obtain ⟨l,e⟩ := hb _ (A.advance _ _ hs).symm
    rw [← mul_assoc]
    exact ⟨by rw [l, (mem_up cs).mp hs];omega, e⟩
theorem straight_of_loop {k : ℕ} {w : W} (p : A.path k (A.state w) (A.state w)) :
    ∃ h : W, Straight cs h ∧ cs.length h = k := by
  obtain ⟨h,hi,hh⟩ := A.read_path p
  have E (m : ℕ) : cs.length (w * h ^ m) = cs.length w + m*k ∧
      A.state (w * h ^ m) = A.state w := by
    induction m with
    | zero => simp
    | succ m ih =>
      obtain ⟨l,t⟩ := hh _ ih.2
      rw [pow_succ,← mul_assoc]
      exact ⟨by rw [l,ih.1,Nat.succ_mul,add_assoc],t⟩
  have lo (m : ℕ) : m*k ≤ cs.length (h ^ m) := by
    have := cs.length_mul_le w (h ^ m)
    rw [(E m).1] at this
    omega
  have he : cs.length h = k := le_antisymm hi (by simpa using lo 1)
  refine ⟨h,?_,he⟩
  intro n
  rw [he]
  refine le_antisymm ?_ (lo n)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (cs.length_mul_le _ _).trans (Nat.add_le_add ih hi)
theorem odd_straight (live : ∀ q, (A.avail q).Nonempty)
    {k : ℕ} (same : A.common k) :
    ∃ h : W, Straight cs h ∧ cs.length h % 2 = 1 := by
  have reach (n : ℕ) (q : Q) : ∃ j, A.path n q j := by
    induction n generalizing q with
    | zero => exact ⟨q,rfl⟩
    | succ n ih =>
      obtain ⟨s,hs⟩ := live q
      obtain ⟨j,hj⟩ := ih (A.step q s)
      exact ⟨j,s,hs,hj⟩
  obtain ⟨q,p⟩ := reach k (A.state 1)
  obtain ⟨w,_,hw⟩ := A.read_path p
  obtain ⟨_,rfl⟩ := hw 1 rfl
  by_cases odd : k%2=1
  · obtain ⟨h,st,l⟩ := A.straight_of_loop (same _ (A.state (1*w)) _ p)
    exact ⟨h,st,by omega⟩
  · obtain ⟨s,hs⟩ := live (A.state (1*w))
    have r : A.path (k+1) (A.state (1*w)) (A.state (1*w)) :=
      ⟨s,hs,same _ _ _ p⟩
    obtain ⟨h,st,l⟩ := A.straight_of_loop r
    exact ⟨h,st,by omega⟩
end Descent158.Machine
end
end

-- DescentPersist159
section
noncomputable section
namespace DescentPersist159
open CoxeterSystem Finset TitsExchange159 SingleDescent159
open scoped Classical
variable {S W : Type*} [Fintype S] [Group W] {M : CoxeterMatrix S}
  (cs : CoxeterSystem M W)
omit [Fintype S] in
lemma cEntry_nonpos_of_ne (M : CoxeterMatrix S) {s i : S} (hsi : s ≠ i) :
    cEntry M s i ≤ 0 := by
  unfold cEntry
  rw [if_neg hsi]
  by_cases hm : M s i = 0
  · simp [hm]
  · rw [if_neg hm]
    have hm2 : 2 ≤ M s i := coxeter_two_le M hsi hm
    have hcos : 0 ≤ Real.cos (Real.pi / (M s i : ℝ)) := by
      apply Real.cos_nonneg_of_mem_Icc
      constructor
      · have hpos : 0 < Real.pi / (M s i : ℝ) := div_pos Real.pi_pos (by positivity)
        linarith [Real.pi_pos]
      · have hm2r : (2 : ℝ) ≤ (M s i : ℝ) := by exact_mod_cast hm2
        exact div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by positivity) hm2r
    linarith
omit [Fintype S] in
lemma cEntry_eq_zero_of_two (M : CoxeterMatrix S) {a b : S} (hab : a ≠ b) (h2 : M a b = 2) :
    cEntry M a b = 0 := by
  unfold cEntry
  rw [if_neg hab, if_neg (by omega), h2]
  simp [Real.cos_pi_div_two]
lemma isNegVec_titsRep_of_isRightDescent {x : W} {i : S} (hi : cs.IsRightDescent x i) :
    IsNegVec (titsRep cs x (Pi.single i 1)) := by
  have hni : ¬ cs.IsRightDescent (x * cs.simple i) i :=
    (cs.isRightDescent_iff_not_isRightDescent_mul).mp hi
  have hpos := titsRep_pos_of_not_isRightDescent cs (x * cs.simple i) i hni
  have heq : -(titsRep cs x (Pi.single i 1)) = titsRep cs (x * cs.simple i) (Pi.single i 1) := by
    rw [map_mul, Module.End.mul_apply, titsRep_simple, sRefl_single_self, map_neg]
  unfold IsNegVec
  rw [heq]
  exact hpos
lemma isRightDescent_of_isNegVec_titsRep {x : W} {i : S}
    (hn : IsNegVec (titsRep cs x (Pi.single i 1))) :
    cs.IsRightDescent x i := by
  by_contra hni
  have hp := titsRep_pos_of_not_isRightDescent cs x i hni
  apply hp.2; ext r
  have h1 : 0 ≤ titsRep cs x (Pi.single i 1) r := hp.1 r
  have h2 : 0 ≤ -(titsRep cs x (Pi.single i 1) r) := hn.1 r
  change titsRep cs x (Pi.single i 1) r = 0
  linarith
theorem isRightDescent_mul_of_ne {x : W} {i s : S} (his : i ≠ s)
    (hi : cs.IsRightDescent x i) (hs : cs.IsRightDescent x s) :
    cs.IsRightDescent (x * cs.simple s) i := by
  apply isRightDescent_of_isNegVec_titsRep cs
  have hni : IsNegVec (titsRep cs x (Pi.single i 1)) := isNegVec_titsRep_of_isRightDescent cs hi
  have hns : IsNegVec (titsRep cs x (Pi.single s 1)) := isNegVec_titsRep_of_isRightDescent cs hs
  have hs_act : sRefl M s (Pi.single i (1 : ℝ)) =
      (1 : ℝ) • Pi.single i (1 : ℝ) + (-2 * cEntry M s i) • Pi.single s (1 : ℝ) := by
    rw [sRefl_apply, bilin_single]
    ext k
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hneg : -(titsRep cs (x * cs.simple s) (Pi.single i 1)) =
      (1 : ℝ) • (-(titsRep cs x (Pi.single i 1))) +
      (-2 * cEntry M s i) • (-(titsRep cs x (Pi.single s 1))) := by
    rw [map_mul, Module.End.mul_apply, titsRep_simple, hs_act, map_add, map_smul, map_smul]
    ext k
    simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hc : 0 ≤ -2 * cEntry M s i := by
    have := cEntry_nonpos_of_ne M his.symm
    linarith
  unfold IsNegVec
  rw [hneg]
  exact isPosVec_add_smul hni hns zero_le_one hc (Or.inl zero_lt_one)
theorem down_erase_subset_down_mul {x : W} {s : S} (hs : s ∈ Descent158.down cs x) :
    (Descent158.down cs x).erase s ⊆ Descent158.down cs (x * cs.simple s) := by
  intro i hi
  have his : i ≠ s := (mem_erase.mp hi).1
  have hix : cs.IsRightDescent x i := (mem_filter.mp (mem_erase.mp hi).2).2
  have hsx : cs.IsRightDescent x s := (mem_filter.mp hs).2
  exact mem_filter.mpr ⟨mem_univ i, isRightDescent_mul_of_ne cs his hix hsx⟩
omit [Fintype S] in
lemma simple_comm_of_bond_two {a b : S} (h2 : M a b = 2) :
    cs.simple a * cs.simple b = cs.simple b * cs.simple a := by
  have h1 : (cs.simple a * cs.simple b) * (cs.simple a * cs.simple b) = 1 := by
    simpa [pow_two, h2] using cs.simple_mul_simple_pow a b
  have h2' := congrArg (cs.simple a * ·) h1
  simp only [← mul_assoc, cs.simple_mul_simple_self, one_mul, mul_one] at h2'
  have h3 := congrArg (cs.simple b * ·) h2'
  simp only [← mul_assoc, cs.simple_mul_simple_self, one_mul] at h3
  exact h3
theorem simple_mul_comm_of_isRightDescent {x : W} {i s : S} (his : i ≠ s)
    (hbond : M i s = 2 ∨ M i s = 0)
    (hi : cs.IsRightDescent x i) (hs : cs.IsRightDescent x s) :
    cs.simple i * cs.simple s = cs.simple s * cs.simple i := by
  have hm2 : M i s = 2 := by
    rcases hbond with h2 | h0
    · exact h2
    · exfalso
      have hfin : (parSub cs ({i, s} : Finset S) : Set W).Finite := by
        apply parSub_finite_of_rightDescent cs ({i, s} : Finset S) (u := x)
        intro k hk
        rcases mem_insert.mp hk with rfl | hks
        · exact hi
        · rw [mem_singleton.mp hks]; exact hs
      let seq : ℕ → W := fun n => cs.wordProd (alternatingWord i s (2 * n))
      have hmem : ∀ n : ℕ, seq n ∈ parSub cs ({i, s} : Finset S) := by
        intro n
        have hall : ∀ l : List S, (∀ a ∈ l, a ∈ ({i, s} : Finset S)) →
            cs.wordProd l ∈ parSub cs ({i, s} : Finset S) := by
          intro l hl
          induction l with
          | nil => simp
          | cons a t iht =>
            rw [wordProd_cons]
            exact Subgroup.mul_mem _
              (Subgroup.subset_closure ⟨a, hl a (by simp), rfl⟩)
              (iht fun c hc => hl c (by simp [hc]))
        apply hall
        intro a ha
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
        have hk' : k < 2 * n := by simpa [length_alternatingWord] using hk
        rw [getElem_alternatingWord i s (2 * n) k hk']
        split_ifs <;> simp
      have hcoord : ∀ n : ℕ, titsRep cs (seq n) (Pi.single i 1) i = ((2 * n + 1 : ℕ) : ℝ) := by
        intro n
        have hcij : cEntry M i s = -1 := by simp [cEntry, his, h0]
        have hcji : cEntry M s i = -1 := by rw [cEntry_symm, hcij]
        have hrec : ∀ r : ℕ,
            titsRep cs (cs.wordProd (alternatingWord i s r)) (Pi.single i 1) =
              (if Even r then ((r + 1 : ℕ) : ℝ) • Pi.single i 1 + (r : ℝ) • Pi.single s 1
               else (r : ℝ) • Pi.single i 1 + ((r + 1 : ℕ) : ℝ) • Pi.single s 1) := by
          intro r
          induction r with
          | zero => simp [alternatingWord]
          | succ r ih =>
            rw [alternatingWord_succ', wordProd_cons, map_mul, Module.End.mul_apply,
              titsRep_simple, ih]
            by_cases he : Even r
            · have he' : ¬ Even (r + 1) := by simpa [Nat.even_add_one] using he
              simp only [he, he', ↓reduceIte]
              rw [sRefl_apply, bilin_add, bilin_smul, bilin_smul,
                bilin_single, bilin_single, hcji, cEntry_self]
              ext t
              by_cases hti : t = i <;> by_cases hts : t = s
              · exfalso; exact his (hti.symm.trans hts)
              · simp [hti, his]
              · simp [hts, his.symm]; ring
              · simp [hti, hts]
            · have he' : Even (r + 1) := by simpa [Nat.even_add_one] using he
              simp only [he, he', ↓reduceIte]
              rw [sRefl_apply, bilin_add, bilin_smul, bilin_smul,
                bilin_single, bilin_single, hcij, cEntry_self]
              ext t
              by_cases hti : t = i <;> by_cases hts : t = s
              · exfalso; exact his (hti.symm.trans hts)
              · simp [hti, his]; ring
              · simp [hts, his.symm]
              · simp [hti, hts]
        have he : Even (2 * n) := even_two_mul n
        have h := congrFun (hrec (2 * n)) i
        simp [he, his] at h
        simpa [seq] using h
      have hinj : Function.Injective seq := by
        intro n₁ n₂ h
        have hc1 := hcoord n₁
        have hc2 := hcoord n₂
        rw [h] at hc1
        have hnat : 2 * n₁ + 1 = 2 * n₂ + 1 := by exact_mod_cast (hc1.symm.trans hc2)
        omega
      have hinf : (Set.range seq).Infinite := Set.infinite_range_of_injective hinj
      exact hinf (hfin.subset (by rintro _ ⟨n, rfl⟩; exact hmem n))
  exact simple_comm_of_bond_two cs hm2
lemma titsRep_eq_single_of_comm_parSub {J : Finset S} {a : S}
    (haJ : a ∉ J) (hcomm : ∀ b ∈ J, M a b = 2) {v : W} (hv : v ∈ parSub cs J) :
    titsRep cs v (Pi.single a 1) = Pi.single a 1 := by
  refine Subgroup.closure_induction
    (p := fun u _ => titsRep cs u (Pi.single a 1) = Pi.single a 1) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨b, hbJ, rfl⟩
    have hba : b ≠ a := fun h => haJ (h ▸ hbJ)
    have h0 : cEntry M b a = 0 := cEntry_eq_zero_of_two M hba (by rw [M.symmetric]; exact hcomm b hbJ)
    rw [titsRep_simple, sRefl_apply, bilin_single, h0]
    simp
  · simp
  · intro u₁ u₂ _ _ ih₁ ih₂
    rw [map_mul, Module.End.mul_apply, ih₂, ih₁]
  · intro u _ ih
    have h1 := congrArg (titsRep cs u⁻¹) ih
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at h1
    exact h1.symm
lemma factor_disconnected {I J : Finset S} (hcov : I ∪ J = univ)
    (hcomm : ∀ a ∈ I, ∀ b ∈ J, M a b = 2) (w : W) :
    ∃ u ∈ parSub cs I, ∃ v ∈ parSub cs J, w = u * v := by
  obtain ⟨ω, rfl⟩ := cs.wordProd_surjective w
  induction ω with
  | nil => exact ⟨1, Subgroup.one_mem _, 1, Subgroup.one_mem _, by simp⟩
  | cons s t ih =>
    obtain ⟨u, huI, v, hvJ, hprod⟩ := ih
    rw [wordProd_cons, hprod]
    have hmem : s ∈ I ∪ J := by rw [hcov]; exact mem_univ s
    rcases mem_union.mp hmem with hsI | hsJ
    · refine ⟨cs.simple s * u, Subgroup.mul_mem _
        (Subgroup.subset_closure ⟨s, hsI, rfl⟩) huI, v, hvJ, by group⟩
    · have hsu : cs.simple s * u = u * cs.simple s := by
        refine Subgroup.closure_induction
          (p := fun x _ => cs.simple s * x = x * cs.simple s) ?_ ?_ ?_ ?_ huI
        · rintro _ ⟨a, haI, rfl⟩
          exact (simple_comm_of_bond_two cs (hcomm a haI s hsJ)).symm
        · simp
        · intro x y _ _ ihx ihy
          calc cs.simple s * (x * y) = (cs.simple s * x) * y := by group
            _ = x * (cs.simple s * y) := by rw [ihx]; group
            _ = (x * y) * cs.simple s := by rw [ihy]; group
        · intro x _ ihx
          have h1 := congrArg (fun z => x⁻¹ * z * x⁻¹) ihx
          simpa [mul_assoc] using h1.symm
      refine ⟨u, huI, cs.simple s * v,
        Subgroup.mul_mem _ (Subgroup.subset_closure ⟨s, hsJ, rfl⟩) hvJ, ?_⟩
      calc cs.simple s * (u * v) = (cs.simple s * u) * v := by group
        _ = u * (cs.simple s * v) := by rw [hsu]; group
lemma path_of_isReduced {Q : Type*} (A : Descent158.Machine cs Q)
    (ω : List S) (hred : cs.IsReduced ω) :
    A.path ω.length (A.state 1) (A.state (cs.wordProd ω)) := by
  suffices hgen : ∀ (l : List S) (x : W),
      cs.length (x * cs.wordProd l) = cs.length x + l.length →
      A.path l.length (A.state x) (A.state (x * cs.wordProd l)) by
    have h1 := hgen ω 1 (by simpa using hred.eq)
    simpa using h1
  intro l
  induction l with
  | nil =>
    intro x _
    simp [Descent158.Machine.path]
  | cons s t ih =>
    intro x hlen
    rw [List.length_cons, wordProd_cons, ← mul_assoc] at hlen ⊢
    have hle1 : cs.length (x * cs.simple s) ≤ cs.length x + 1 := by
      have := cs.length_mul_le x (cs.simple s)
      rwa [cs.length_simple] at this
    have hle2 : cs.length (x * cs.simple s * cs.wordProd t) ≤
        cs.length (x * cs.simple s) + t.length :=
      (cs.length_mul_le _ _).trans (Nat.add_le_add_left (cs.length_wordProd_le t) _)
    have hstep : cs.length (x * cs.simple s) = cs.length x + 1 := by omega
    have htail : cs.length (x * cs.simple s * cs.wordProd t) =
        cs.length (x * cs.simple s) + t.length := by omega
    have hs_up : s ∈ Descent158.up cs x := (Descent158.mem_up cs).mpr hstep
    have hs_av : s ∈ A.avail (A.state x) := by rwa [A.letters]
    refine ⟨s, hs_av, ?_⟩
    rw [A.advance x s hs_up]
    exact ih (x * cs.simple s) htail
theorem not_common_of_disconnected_infinite
    {Q : Type*} (A : Descent158.Machine cs Q)
    (I J : Finset S) (hI : I.Nonempty) (hIJ : Disjoint I J) (hcov : I ∪ J = univ)
    (hcomm : ∀ a ∈ I, ∀ b ∈ J, M a b = 2)
    (hJinf : (parSub cs J : Set W).Infinite)
    {k : ℕ} : ¬ A.common k := by
  intro same
  have hex_long : ∃ x ∈ parSub cs J, k ≤ cs.length x := by
    by_contra hbd
    push Not at hbd
    let ball : Finset W := (Finset.range k).biUnion (Descent158.sphere cs)
    have hsub : (parSub cs J : Set W) ⊆ (ball : Set W) := by
      intro x hx
      have hlt : cs.length x < k := hbd x hx
      exact mem_coe.mpr (mem_biUnion.mpr ⟨cs.length x, mem_range.mpr hlt,
        (Descent158.mem_sphere cs _).mpr rfl⟩)
    exact hJinf (ball.finite_toSet.subset hsub)
  obtain ⟨x, hxJ, hxk⟩ := hex_long
  obtain ⟨ω, hωJ, hωred, rfl⟩ := exists_isReduced_in_K cs J hxJ
  have hklen : k ≤ ω.length := by rwa [← hωred.eq]
  set ω' := ω.take k
  have hω'red : cs.IsReduced ω' := hωred.take k
  have hω'len : ω'.length = k := List.length_take_of_le hklen
  have hω'J : ∀ s ∈ ω', s ∈ J := fun s hs => hωJ s (List.mem_of_mem_take hs)
  set b := cs.wordProd ω'
  have hbJ : b ∈ parSub cs J := by
    have hall : ∀ l : List S, (∀ s ∈ l, s ∈ J) → cs.wordProd l ∈ parSub cs J := by
      intro l hl
      induction l with
      | nil => simp
      | cons s t iht =>
        rw [wordProd_cons]
        exact Subgroup.mul_mem _ (Subgroup.subset_closure ⟨s, hl s (by simp), rfl⟩)
          (iht fun c hc => hl c (by simp [hc]))
    exact hall ω' hω'J
  have hpath1 : A.path k (A.state 1) (A.state b) := by
    have hp := path_of_isReduced cs A ω' hω'red
    rwa [hω'len] at hp
  have hI_avail : ∀ a ∈ I, a ∈ A.avail (A.state b) := by
    intro a haI
    have hJsub : J ⊆ univ.erase a := by
      intro s hsJ
      exact mem_erase.mpr ⟨fun h => (Finset.disjoint_left.mp hIJ haI) (h ▸ hsJ), mem_univ s⟩
    have hb_er : b ∈ parSub cs (univ.erase a) :=
      Subgroup.closure_mono (Set.image_mono (Finset.coe_subset.mpr hJsub)) hbJ
    have hnd : ¬ cs.IsRightDescent b a := not_isRightDescent_of_mem_parSub_erase cs a hb_er
    rw [A.letters]
    exact mem_filter.mpr ⟨mem_univ a, hnd⟩
  obtain ⟨a₀, ha₀I⟩ := hI
  have hpath2 : A.path k (A.state (cs.simple a₀)) (A.state b) := same _ _ _ hpath1
  obtain ⟨v, hvle, hvspec⟩ := A.read_path hpath2
  obtain ⟨hlen_av, hstate_av⟩ := hvspec (cs.simple a₀) rfl
  rw [cs.length_simple] at hlen_av
  obtain ⟨vI, hvI, vJ, hvJ, rfl⟩ := factor_disconnected cs hcov hcomm v
  set u := cs.simple a₀ * vI
  have huI : u ∈ parSub cs I :=
    Subgroup.mul_mem _ (Subgroup.subset_closure ⟨a₀, ha₀I, rfl⟩) hvI
  have hu_ne : u ≠ 1 := by
    intro hu1
    have hvI_eq : vI = cs.simple a₀ := by
      have h1 := congrArg (cs.simple a₀ * ·) hu1
      simpa [u, ← mul_assoc, cs.simple_mul_simple_self] using h1
    have hprod_eq : cs.simple a₀ * (vI * vJ) = vJ := by
      rw [← mul_assoc]; exact by rw [show cs.simple a₀ * vI = 1 from hu1, one_mul]
    have hJsub : J ⊆ univ.erase a₀ := by
      intro s hsJ
      exact mem_erase.mpr ⟨fun h => (Finset.disjoint_left.mp hIJ ha₀I) (h ▸ hsJ), mem_univ s⟩
    have hvJ_inv : vJ⁻¹ ∈ parSub cs (univ.erase a₀) :=
      Subgroup.inv_mem _ (Subgroup.closure_mono (Set.image_mono (Finset.coe_subset.mpr hJsub)) hvJ)
    have hnd_inv : ¬ cs.IsRightDescent vJ⁻¹ a₀ :=
      not_isRightDescent_of_mem_parSub_erase cs a₀ hvJ_inv
    have hnd_left : ¬ cs.IsLeftDescent vJ a₀ := by
      rwa [cs.isRightDescent_inv_iff] at hnd_inv
    have hlen_v : cs.length (vI * vJ) = cs.length vJ + 1 := by
      rw [hvI_eq]
      exact cs.not_isLeftDescent_iff.mp hnd_left
    rw [hprod_eq] at hlen_av
    omega
  obtain ⟨a₁, ha₁_desc⟩ := cs.exists_rightDescent_of_ne_one hu_ne
  have ha₁I : a₁ ∈ I := by
    have hmem : a₁ ∈ I ∪ J := by rw [hcov]; exact mem_univ a₁
    rcases mem_union.mp hmem with h | ha₁J
    · exact h
    · exfalso
      have hIsub : I ⊆ univ.erase a₁ := by
        intro s hsI
        exact mem_erase.mpr ⟨fun h => (Finset.disjoint_left.mp hIJ hsI) (h ▸ ha₁J), mem_univ s⟩
      have hu_er : u ∈ parSub cs (univ.erase a₁) :=
        Subgroup.closure_mono (Set.image_mono (Finset.coe_subset.mpr hIsub)) huI
      exact not_isRightDescent_of_mem_parSub_erase cs a₁ hu_er ha₁_desc
  have ha₁_notJ : a₁ ∉ J := Finset.disjoint_left.mp hIJ ha₁I
  have htits_vJ : titsRep cs vJ (Pi.single a₁ 1) = Pi.single a₁ 1 :=
    titsRep_eq_single_of_comm_parSub cs ha₁_notJ (fun b hbJ => hcomm a₁ ha₁I b hbJ) hvJ
  have hdesc_uv : cs.IsRightDescent (cs.simple a₀ * (vI * vJ)) a₁ := by
    rw [← mul_assoc]
    apply isRightDescent_of_isNegVec_titsRep cs
    rw [map_mul, Module.End.mul_apply, htits_vJ]
    exact isNegVec_titsRep_of_isRightDescent cs ha₁_desc
  have hav : a₁ ∈ A.avail (A.state (cs.simple a₀ * (vI * vJ))) := by
    rw [hstate_av]; exact hI_avail a₁ ha₁I
  rw [A.letters] at hav
  exact (mem_filter.mp hav).2 hdesc_uv
theorem not_common_of_disconnected [Infinite W]
    {Q : Type*} (A : Descent158.Machine cs Q)
    (I J : Finset S) (hI : I.Nonempty) (hJ : J.Nonempty)
    (hIJ : Disjoint I J) (hcov : I ∪ J = univ)
    (hcomm : ∀ a ∈ I, ∀ b ∈ J, M a b = 2)
    {k : ℕ} : ¬ A.common k := by
  by_cases hJinf : (parSub cs J : Set W).Infinite
  · exact not_common_of_disconnected_infinite cs A I J hI hIJ hcov hcomm hJinf
  · rw [Set.not_infinite] at hJinf
    have hIinf : (parSub cs I : Set W).Infinite := by
      intro hIfin
      have hWfin : (Set.univ : Set W).Finite := by
        have hsub : (Set.univ : Set W) ⊆
            (fun p : W × W => p.1 * p.2) '' ((parSub cs I : Set W) ×ˢ (parSub cs J : Set W)) := by
          intro w _
          obtain ⟨u, hu, v, hv, rfl⟩ := factor_disconnected cs hcov hcomm w
          exact ⟨(u, v), ⟨hu, hv⟩, rfl⟩
        exact ((hIfin.prod hJinf).image _).subset hsub
      exact Set.infinite_univ hWfin
    exact not_common_of_disconnected_infinite cs A J I hJ hIJ.symm
      (by rw [Finset.union_comm]; exact hcov)
      (fun b hb a ha => by rw [M.symmetric]; exact hcomm a ha b hb) hIinf
theorem not_common_of_live_disconnected
    {Q : Type*} (A : Descent158.Machine cs Q)
    (I J : Finset S) (hI : I.Nonempty) (hJ : J.Nonempty)
    (hIJ : Disjoint I J) (hcov : I ∪ J = univ)
    (hcomm : ∀ a ∈ I, ∀ b ∈ J, M a b = 2)
    (live : ∀ q, (A.avail q).Nonempty)
    {k : ℕ} : ¬ A.common k := by
  have hunb : ∀ n : ℕ, ∃ w : W, cs.length w = n := by
    intro n
    induction n with
    | zero => exact ⟨1, cs.length_one⟩
    | succ n ih =>
      obtain ⟨w, hw⟩ := ih
      obtain ⟨s, hs⟩ := live (A.state w)
      rw [A.letters] at hs
      exact ⟨w * cs.simple s, by rw [(Descent158.mem_up cs).mp hs, hw]⟩
  have : Infinite W := by
    by_contra hnot
    rw [not_infinite_iff_finite] at hnot
    have : Fintype W := Fintype.ofFinite W
    obtain ⟨m, _, hm⟩ := (univ : Finset W).exists_max_image cs.length ⟨1, mem_univ 1⟩
    obtain ⟨w, hw⟩ := hunb (cs.length m + 1)
    have hle := hm w (mem_univ w)
    omega
  exact not_common_of_disconnected cs A I J hI hJ hIJ hcov hcomm
end DescentPersist159
end
end

-- Roots159
section
noncomputable section
namespace Hidden159
open TitsExchange159 DescentPersist159
open scoped Classical
variable {S W : Type*} [Fintype S] [Group W] {M : CoxeterMatrix S}
  (cs : CoxeterSystem M W)
def roots : Set (S → ℝ) :=
  {v | IsPosVec v ∧ ∃ (w : W) (i : S), titsRep cs w (Pi.single i 1) = v}
def inv (w : W) : Set (S → ℝ) :=
  {v | v ∈ roots cs ∧ IsNegVec (titsRep cs w v)}
def small (a b : S) : Set (S → ℝ) :=
  {q | q ∈ roots cs ∧ q a = 0 ∧ q b = 0}
theorem roots_nz : (0 : S → ℝ) ∉ roots cs := fun h => h.1.2 rfl
theorem single_pos (i : S) : Pi.single i (1 : ℝ) ∈ roots cs :=
  ⟨isPosVec_single i,1,i,by rw [map_one]; rfl⟩
def act (w : W) : (S → ℝ) ≃ₗ[ℝ] (S → ℝ) where
  toLinearMap := titsRep cs w
  invFun := titsRep cs w⁻¹
  left_inv v := by
    change titsRep cs w⁻¹ (titsRep cs w v) = v
    rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one]; rfl
  right_inv v := by
    change titsRep cs w (titsRep cs w⁻¹ v) = v
    rw [← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one]; rfl
theorem act_root (w : W) {v : S → ℝ} (h : v ∈ roots cs) (hp : IsPosVec (act cs w v)) :
    act cs w v ∈ roots cs := by
  obtain ⟨x,i,rfl⟩ := h.2
  exact ⟨hp,w*x,i,by rw [map_mul,Module.End.mul_apply]; rfl⟩
def turn (a b : S) := act cs (cs.simple a * cs.simple b)
def firstCut (a b : S) : (S → ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.proj b - (3 : ℝ) • LinearMap.proj a : (S → ℝ) →ₗ[ℝ] ℝ).comp (turn cs a b).symm.toLinearMap
def nextCut (a b : S) : (S → ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.proj a).comp (turn cs a b).symm.toLinearMap
theorem first_turn (a b : S) (q : S → ℝ) :
    firstCut cs a b (turn cs a b q) = q b - 3 * q a := by
  change (turn cs a b).symm (turn cs a b q) b -
    3 * (turn cs a b).symm (turn cs a b q) a = _
  rw [LinearEquiv.symm_apply_apply]
theorem next_turn (a b : S) (q : S → ℝ) :
    nextCut cs a b (turn cs a b q) = q a := by
  change (turn cs a b).symm (turn cs a b q) a = _
  rw [LinearEquiv.symm_apply_apply]
theorem turn_eq (a b : S) (q : S → ℝ) :
    turn cs a b q = sRefl M a (sRefl M b q) := by
  change titsRep cs _ _ = _
  rw [map_mul,Module.End.mul_apply,titsRep_simple,titsRep_simple]
omit [Fintype S] in
theorem pos_of_fixed {a b : S} {q v : S → ℝ} (h : IsPosVec v)
    (nq : q ≠ 0) (qa : q a = 0) (qb : q b = 0)
    (fix : ∀ i, i ≠ a → i ≠ b → v i = q i) : IsPosVec q := by
  refine ⟨fun i => ?_,nq⟩
  by_cases ha : i = a
  · exact (ha ▸ qa : q i = 0).ge
  by_cases hb : i = b
  · exact (hb ▸ qb : q i = 0).ge
  exact (fix i ha hb) ▸ h.1 i
theorem turn_fixed (a b : S) (q : S → ℝ) (i : S) (ha : i ≠ a) (hb : i ≠ b) :
    turn cs a b q i = q i := by
  simp [turn_eq,sRefl_apply,ha,hb]
theorem small_core (a b : S) (q : S → ℝ) :
    q ∈ small cs a b ↔
      turn cs a b q ∈ core (roots cs) (firstCut cs a b) (nextCut cs a b) := by
  constructor
  · rintro ⟨hr,qa,qb⟩
    refine ⟨⟨?_,by rw [first_turn,qa,qb]; simp⟩,by rw [next_turn,qa]⟩
    apply act_root cs _ hr
    change IsPosVec (turn cs a b q)
    obtain ⟨v,i,hvi⟩ := hr.2
    have sc := titsRep_root_pos_or_neg cs (cs.simple a * cs.simple b * v) i
    rw [map_mul,Module.End.mul_apply,hvi] at sc
    change IsPosVec (turn cs a b q) ∨ IsNegVec (turn cs a b q) at sc
    refine sc.resolve_right (fun hn => hr.1.2 ?_)
    ext k
    by_cases hka : k = a
    · exact hka ▸ qa
    by_cases hkb : k = b
    · exact hkb ▸ qb
    have hk : 0 ≤ -turn cs a b q k := hn.1 k
    rw [turn_fixed cs a b q k hka hkb] at hk
    exact le_antisymm (neg_nonneg.mp hk) (hr.1.1 k)
  rintro ⟨⟨hr,hf⟩,hg⟩
  rw [next_turn] at hg
  rw [first_turn,hg,mul_zero,sub_zero] at hf
  have hn : q ≠ 0 := by
    intro he
    exact hr.1.2 (by rw [he,map_zero])
  have hp := pos_of_fixed hr.1 hn hg hf (turn_fixed cs a b q)
  refine ⟨?_,hg,hf⟩
  let w := cs.simple a * cs.simple b
  have e : act cs w⁻¹ (turn cs a b q) = q := (turn cs a b).symm_apply_apply q
  exact e ▸ act_root cs w⁻¹ hr (e.symm ▸ hp)
end Hidden159
end
end

-- Guards159
section
noncomputable section
namespace Hidden159
open TitsExchange159 DescentPersist159
open scoped Classical
variable {S W : Type*} [Fintype S] [Group W] {M : CoxeterMatrix S}
  (cs : CoxeterSystem M W)
open SingleDescent159
variable {a b : S}
theorem left_guard (hab : a ≠ b) (h0 : M a b = 0) :
    Pi.single a (1 : ℝ) ∈ front (roots cs) (firstCut cs a b) (nextCut cs a b) := by
  refine mem_front.mpr ⟨single_pos cs a,Or.inl ?_⟩
  have hc : cEntry M b a = -1 := by rw [cEntry_symm]; simp [cEntry,hab,h0]
  have invq : (turn cs a b).symm (Pi.single a (1 : ℝ)) = - sRefl M b (Pi.single a 1) := by
    change titsRep cs (cs.simple a * cs.simple b)⁻¹ (Pi.single a 1) = _
    rw [mul_inv_rev,cs.inv_simple,cs.inv_simple,map_mul,Module.End.mul_apply,
      titsRep_simple,titsRep_simple,sRefl_single_self,map_neg]
  change 0 < (turn cs a b).symm (Pi.single a 1) b - 3 * (turn cs a b).symm (Pi.single a 1) a
  rw [invq,sRefl_apply,bilin_single,hc]
  norm_num [hab,hab.symm]
def rightGuard (a b : S) := titsRep cs (cs.simple a) (Pi.single b 1)
theorem right_pos (hab : a ≠ b) : rightGuard cs a b ∈ roots cs := by
  have h : cs.simple a ∈ parSub cs (Finset.univ.erase b) :=
    Subgroup.subset_closure ⟨a,Finset.mem_erase.mpr ⟨hab,Finset.mem_univ _⟩,rfl⟩
  exact ⟨titsRep_pos_of_not_isRightDescent cs _ _
    (not_isRightDescent_of_mem_parSub_erase cs b h),cs.simple a,b,rfl⟩
theorem right_guard (hab : a ≠ b) :
    rightGuard cs a b ∉ front (roots cs) (firstCut cs a b) (nextCut cs a b) ∪
      core (roots cs) (firstCut cs a b) (nextCut cs a b) := by
  have e : turn cs a b (-Pi.single b (1 : ℝ)) = rightGuard cs a b := by
    rw [turn_eq,map_neg,sRefl_single_self,neg_neg,rightGuard,titsRep_simple]
  have neg : firstCut cs a b (rightGuard cs a b) < 0 := by
    rw [← e,first_turn]
    norm_num [hab]
  rintro (hp|ht)
  · exact hp.2.elim (not_lt.mpr neg.le) (fun h => neg.ne h.1.2)
  exact neg.ne ht.1.2
theorem find_descent (w : W) {q : S → ℝ} (pos : IsPosVec q)
    (neg : IsNegVec (titsRep cs w q)) :
    ∃ i, 0 < q i ∧ cs.IsRightDescent w i := by
  by_contra! h
  have exp : q = ∑ i : S, q i • Pi.single i (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply,Pi.single_apply]
  apply neg.2
  ext k
  change -(titsRep cs w q k) = 0
  refine le_antisymm (neg_nonpos.mpr ?_) (neg.1 k)
  rw [exp,map_sum,Finset.sum_apply]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [map_smul,Pi.smul_apply,smul_eq_mul]
  rcases (pos.1 i).eq_or_lt with hz|hp
  · rw [← hz,zero_mul]
  exact mul_nonneg hp.le ((titsRep_pos_of_not_isRightDescent cs w i (h i hp)).1 k)
end Hidden159
end
end

-- SupportRestriction159
section
noncomputable section
namespace SupportRestriction159
open CoxeterSystem Finset TitsExchange159 DescentPersist159
open scoped Classical
variable {S W : Type*} [Fintype S] [Group W] {M : CoxeterMatrix S}
  (cs : CoxeterSystem M W)
theorem not_joint_descent_of_zero {x : W} {a b : S} (hab : a ≠ b) (h0 : M a b = 0)
    (ha : cs.IsRightDescent x a) (hb : cs.IsRightDescent x b) : False := by
  have hcomm : cs.simple a * cs.simple b = cs.simple b * cs.simple a :=
    simple_mul_comm_of_isRightDescent cs hab (Or.inr h0) ha hb
  have hrep := congrArg (fun u => titsRep cs u (Pi.single a (1 : ℝ)) b) hcomm
  have hcab : cEntry M a b = -1 := by simp [cEntry, hab, h0]
  have hcba : cEntry M b a = -1 := by rw [cEntry_symm, hcab]
  simp only [map_mul, Module.End.mul_apply, titsRep_simple] at hrep
  have hlhs : sRefl M a (sRefl M b (Pi.single a (1 : ℝ))) b = 2 := by
    rw [sRefl_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_eq_of_ne hab.symm, mul_zero, sub_zero,
      sRefl_apply, bilin_single, hcba, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_eq_of_ne hab.symm, Pi.single_eq_same]
    ring
  have hrhs : sRefl M b (sRefl M a (Pi.single a (1 : ℝ))) b = -2 := by
    rw [sRefl_single_self, map_neg, Pi.neg_apply, sRefl_apply, bilin_single, hcba,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hab.symm, Pi.single_eq_same]
    ring
  linarith
def bilinForm (M : CoxeterMatrix S) (v y : S → ℝ) : ℝ :=
  ∑ i : S, v i * bilin M i y
lemma bilinForm_sRefl (M : CoxeterMatrix S) (k : S) (v y : S → ℝ) :
    bilinForm M (sRefl M k v) (sRefl M k y) = bilinForm M v y := by
  unfold bilinForm
  have h1 : ∀ i : S, sRefl M k v i * bilin M i (sRefl M k y) =
      v i * bilin M i y - 2 * cEntry M i k * v i * bilin M k y -
      (if i = k then 2 * bilin M k v * bilin M k y -
        4 * cEntry M k k * bilin M k v * bilin M k y else 0) := by
    intro i
    rw [sRefl_apply, bilin_sRefl]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hik : i = k
    · subst hik; rw [if_pos rfl, if_pos rfl, cEntry_self]; ring
    · rw [if_neg hik, if_neg hik]; ring
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    cEntry_self]
  have hsum : ∑ i : S, 2 * cEntry M i k * v i * bilin M k y = 2 * bilin M k v * bilin M k y := by
    calc ∑ i : S, 2 * cEntry M i k * v i * bilin M k y
      _ = (∑ i : S, cEntry M k i * v i) * (2 * bilin M k y) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [cEntry_symm]; ring
      _ = 2 * bilin M k v * bilin M k y := by unfold bilin; ring
  rw [hsum]; ring
theorem bilinForm_titsRep (x : W) (v y : S → ℝ) :
    bilinForm M (titsRep cs x v) (titsRep cs x y) = bilinForm M v y := by
  obtain ⟨ω, rfl⟩ := cs.wordProd_surjective x
  induction ω generalizing v y with
  | nil => simp
  | cons k ω ih =>
    rw [wordProd_cons, map_mul, Module.End.mul_apply, Module.End.mul_apply, titsRep_simple]
    rw [bilinForm_sRefl, ih]
lemma bilinForm_single_self (M : CoxeterMatrix S) (i : S) :
    bilinForm M (Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ)) = 1 := by
  unfold bilinForm
  simp [Pi.single_apply, bilin_single, cEntry_self]
lemma bilinForm_root (w : W) (i : S) :
    bilinForm M (titsRep cs w (Pi.single i 1)) (titsRep cs w (Pi.single i 1)) = 1 := by
  rw [bilinForm_titsRep, bilinForm_single_self]
theorem exists_parSub_root_of_support {w : W} {i : S} (J : Finset S)
    (hpos : IsPosVec (titsRep cs w (Pi.single i 1)))
    (hsupp : ∀ j ∉ J, titsRep cs w (Pi.single i 1) j = 0) :
    ∃ h ∈ parSub cs J, ∃ k ∈ J,
      titsRep cs w (Pi.single i 1) = titsRep cs h (Pi.single k 1) := by
  suffices hgen : ∀ n : ℕ, ∀ (w : W) (i : S),
      IsPosVec (titsRep cs w (Pi.single i 1)) →
      (∀ j ∉ J, titsRep cs w (Pi.single i 1) j = 0) →
      (∃ v : W, cs.length v = n ∧ IsNegVec (titsRep cs v (titsRep cs w (Pi.single i 1)))) →
      ∃ h ∈ parSub cs J, ∃ k ∈ J,
        titsRep cs w (Pi.single i 1) = titsRep cs h (Pi.single k 1) by
    refine hgen (cs.length (cs.simple i * w⁻¹)) w i hpos hsupp
      ⟨cs.simple i * w⁻¹, rfl, ?_⟩
    have heq : titsRep cs (cs.simple i * w⁻¹) (titsRep cs w (Pi.single i 1)) =
        -(Pi.single i (1 : ℝ)) := by
      rw [← Module.End.mul_apply, ← map_mul, mul_assoc, inv_mul_cancel, mul_one,
        titsRep_simple, sRefl_single_self]
    rw [heq]
    unfold IsNegVec
    simpa using isPosVec_single i
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w i hpos hsupp ⟨v, hvlen, hvneg⟩
    set q := titsRep cs w (Pi.single i 1)
    have hv1 : v ≠ 1 := by
      intro h1
      subst h1
      simp only [map_one, Module.End.one_apply] at hvneg
      apply hpos.2
      ext r
      have h1 : 0 ≤ q r := hpos.1 r
      have h2 : 0 ≤ -(q r) := hvneg.1 r
      change q r = 0
      linarith
    obtain ⟨t, ht⟩ := cs.exists_rightDescent_of_ne_one hv1
    set z := v * cs.simple t
    have hzl : cs.length z + 1 = cs.length v := cs.isRightDescent_iff.mp ht
    have hzt : ¬ cs.IsRightDescent z t :=
      (cs.isRightDescent_iff_not_isRightDescent_mul).mp ht
    have hvz : v = z * cs.simple t := by simp [z, mul_assoc]
    have hzv : titsRep cs z (sRefl M t q) = titsRep cs v q := by
      rw [← titsRep_simple cs t, ← Module.End.mul_apply, ← map_mul, ← hvz]
    by_cases htJ : t ∈ J
    ·
      have hq'eq : sRefl M t q = titsRep cs (cs.simple t * w) (Pi.single i 1) := by
        rw [map_mul, Module.End.mul_apply, titsRep_simple]
      rcases titsRep_root_pos_or_neg cs (cs.simple t * w) i with hq'_pos | hq'_neg
      · have hq'_supp : ∀ j ∉ J, titsRep cs (cs.simple t * w) (Pi.single i 1) j = 0 := by
          intro j hjJ
          have hjt : j ≠ t := fun h => hjJ (h ▸ htJ)
          rw [← hq'eq, sRefl_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            Pi.single_eq_of_ne hjt, mul_zero, sub_zero]
          exact hsupp j hjJ
        have hvneg' : IsNegVec (titsRep cs z (titsRep cs (cs.simple t * w) (Pi.single i 1))) := by
          rwa [← hq'eq, hzv]
        obtain ⟨h', hh'J, k, hkJ, hrep'⟩ :=
          ih (cs.length z) (by omega) (cs.simple t * w) i hq'_pos hq'_supp ⟨z, rfl, hvneg'⟩
        refine ⟨cs.simple t * h',
          Subgroup.mul_mem _ (Subgroup.subset_closure ⟨t, htJ, rfl⟩) hh'J, k, hkJ, ?_⟩
        calc q = sRefl M t (sRefl M t q) := by
                rw [← Module.End.mul_apply, sRefl_mul_self, Module.End.one_apply]
          _ = titsRep cs (cs.simple t) (titsRep cs h' (Pi.single k 1)) := by
                rw [titsRep_simple, hq'eq, hrep']
          _ = titsRep cs (cs.simple t * h') (Pi.single k 1) := by
                rw [map_mul, Module.End.mul_apply]
      ·
        rw [← hq'eq] at hq'_neg
        obtain ⟨c, hcpos, hqc⟩ := eq_smul_single_of_pos_of_sRefl_neg M hpos hq'_neg
        have hnorm : bilinForm M q q = 1 := bilinForm_root cs w i
        have hc2 : c * c = 1 := by
          rw [hqc] at hnorm
          unfold bilinForm at hnorm
          simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
            ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, bilin_smul,
            bilin_single, cEntry_self] at hnorm
          linarith
        have hc1 : c = 1 := by nlinarith
        refine ⟨1, Subgroup.one_mem _, t, htJ, ?_⟩
        rw [hqc, hc1, one_smul, map_one, Module.End.one_apply]
    ·
      have hbilin_le : bilin M t q ≤ 0 := by
        unfold bilin
        refine Finset.sum_nonpos fun j _ => ?_
        by_cases hjt : j = t
        · subst hjt
          rw [hsupp j htJ, mul_zero]
        · exact mul_nonpos_of_nonpos_of_nonneg (cEntry_nonpos_of_ne M (Ne.symm hjt)) (hpos.1 j)
      have hc : 0 ≤ -2 * bilin M t q := by linarith
      have hzq_neg : IsNegVec (titsRep cs z q) := by
        have hdecomp : -(titsRep cs z q) =
            (1 : ℝ) • (-(titsRep cs v q)) +
            (-2 * bilin M t q) • titsRep cs z (Pi.single t 1) := by
          have hs : sRefl M t q = q + (-2 * bilin M t q) • Pi.single t 1 := by
            rw [sRefl_apply]
            ext r
            simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            ring
          have h1 : titsRep cs v q =
              titsRep cs z q + (-2 * bilin M t q) • titsRep cs z (Pi.single t 1) := by
            rw [← hzv, hs, map_add, map_smul]
          ext r
          have h1r := congrFun h1 r
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1r
          simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          linarith
        unfold IsNegVec
        rw [hdecomp]
        exact isPosVec_add_smul hvneg (titsRep_pos_of_not_isRightDescent cs z t hzt)
          zero_le_one hc (Or.inl zero_lt_one)
      exact ih (cs.length z) (by omega) w i hpos hsupp ⟨z, rfl, hzq_neg⟩
end SupportRestriction159
end
end

-- Hidden159
section
noncomputable section
namespace Hidden159
open TitsExchange159 DescentPersist159
open scoped Classical
variable {S W : Type*} [Fintype S] [Group W] {M : CoxeterMatrix S}
  (cs : CoxeterSystem M W)
open SupportRestriction159 SingleDescent159
variable {a b : S}
def remaining (a b : S) : Finset S := Finset.univ.filter fun i => i ≠ a ∧ i ≠ b
def parRoots (J : Finset S) : Set (S → ℝ) :=
  {v | IsPosVec v ∧ ∃ x ∈ parSub cs J, ∃ i ∈ J, v = titsRep cs x (Pi.single i 1)}
theorem small_eq (a b : S) :
    small cs a b = parRoots cs (remaining a b) := by
  ext q
  constructor
  · rintro ⟨⟨hp,w,i,rfl⟩,ha,hb⟩
    refine ⟨hp,exists_parSub_root_of_support cs (remaining a b) hp ?_⟩
    intro k hk
    by_cases h : k = a
    · exact h ▸ ha
    by_cases g : k = b
    · exact g ▸ hb
    exact (hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,g⟩)).elim
  rintro ⟨hp,x,hx,i,hi,rfl⟩
  have coord (j : S) (hj : j = a ∨ j = b) : titsRep cs x (Pi.single i 1) j = 0 := by
    have exc (k : S) (hk : k ∈ remaining a b) : k ≠ j := by
      obtain ⟨_,h,g⟩ := Finset.mem_filter.mp hk
      rcases hj with rfl|rfl
      · exact h
      · exact g
    have mem : x ∈ parSub cs (Finset.univ.erase j) := by
      refine Subgroup.closure_mono (Set.image_mono ?_) hx
      exact fun k hk => Finset.mem_erase.mpr ⟨exc k hk,Finset.mem_univ _⟩
    rw [titsRep_apply_eq_of_mem_parSub_erase cs j mem]
    simp [(exc i hi).symm]
  exact ⟨⟨hp,x,i,rfl⟩,coord a (Or.inl rfl),coord b (Or.inr rfl)⟩
abbrev slice (a b : S) := window (roots cs) (firstCut cs a b) (nextCut cs a b)
def parabolicIso (a b : S) :
    allBi (parRoots cs (remaining a b)) ≃o slice cs a b :=
  intervalIso (U := turn cs a b) (roots_nz cs) (by rw [← small_eq]; exact small_core cs a b)
theorem forced (hab : a ≠ b) (star : ∀ i, i ≠ b → M b i = 0) (w : W)
    (p : S → ℝ) (hp : p ∈ inv cs w)
    (ht : p ∈ core (roots cs) (firstCut cs a b) (nextCut cs a b)) :
    Pi.single a (1 : ℝ) ∈ inv cs w ∧ rightGuard cs a b ∈ inv cs w := by
  obtain ⟨q,rfl⟩ := (turn cs a b).surjective p
  have hs := (small_core cs a b q).mpr ht
  have hn : IsNegVec (titsRep cs (w * cs.simple a * cs.simple b) q) := by
    rw [mul_assoc,map_mul,Module.End.mul_apply]
    exact hp.2
  obtain ⟨i,hi,di⟩ := find_descent cs _ hs.1.1 hn
  have ib : i ≠ b := by rintro rfl; exact hi.ne' hs.2.2
  have db : cs.IsRightDescent (w * cs.simple a) b :=
    cs.isRightDescent_iff_not_isRightDescent_mul.mpr
      (fun h => not_joint_descent_of_zero cs ib.symm (star i ib) h di)
  have da : cs.IsRightDescent w a :=
    cs.isRightDescent_iff_not_isRightDescent_mul.mpr
      (fun h => not_joint_descent_of_zero cs hab.symm (star a hab) db h)
  have neg := isNegVec_titsRep_of_isRightDescent cs db
  rw [map_mul,Module.End.mul_apply] at neg
  exact ⟨⟨single_pos cs a,isNegVec_titsRep_of_isRightDescent cs da⟩,right_pos cs hab,neg⟩
theorem invisible (hab : a ≠ b) (star : ∀ i, i ≠ b → M b i = 0) (w : W)
    (A B : slice cs a b) :
    (inv cs w ⊆ A.val ↔ inv cs w ⊆ B.val) ∧
    (inv cs w ⊆ roots cs \ A.val ↔ inv cs w ⊆ roots cs \ B.val) := by
  refine hidden ?_ A B
  intro p hp ht
  obtain ⟨l,r⟩ := forced cs hab star w p hp ht
  exact ⟨⟨_,l,left_guard cs hab (by rw [M.symmetric]; exact star a hab)⟩,
    ⟨_,r,right_guard cs hab⟩⟩
end Hidden159
end
end

-- Observe159
section
noncomputable section
namespace Hidden159
open TitsExchange159 DescentPersist159
open scoped Classical
variable {S W : Type*} [Fintype S] [Group W] {M : CoxeterMatrix S}
  (cs : CoxeterSystem M W)
omit [Fintype S] in
theorem incompatible {q : S → ℝ} (p : IsPosVec q) (n : IsNegVec q) : False := by
  apply p.2
  ext i
  exact le_antisymm (neg_nonneg.mp (n.1 i)) (p.1 i)
theorem inv_one : inv cs 1 = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro q h
  have hn := h.2
  rw [map_one,Module.End.one_apply] at hn
  exact incompatible h.1.1 hn
theorem inv_up {x : W} {i : S} (ha : ¬cs.IsRightDescent x i) :
    inv cs x⁻¹ ⊆ inv cs (x * cs.simple i)⁻¹ := by
  rintro p ⟨hp,hn⟩
  refine ⟨hp,?_⟩
  rw [mul_inv_rev,cs.inv_simple,map_mul,Module.End.mul_apply,titsRep_simple]
  obtain ⟨w,j,rfl⟩ := hp.2
  have h := titsRep_root_pos_or_neg cs (cs.simple i * (x⁻¹ * w)) j
  rw [map_mul,Module.End.mul_apply,titsRep_simple,map_mul,Module.End.mul_apply] at h
  refine h.resolve_left fun hpos => ?_
  have hminus : IsNegVec (sRefl M i (-(titsRep cs x⁻¹ (titsRep cs w (Pi.single j 1))))) := by
    rwa [IsNegVec,map_neg,neg_neg]
  obtain ⟨c,hc,e⟩ := eq_smul_single_of_pos_of_sRefl_neg M hn hminus
  have eq := congrArg (titsRep cs x) e
  rw [map_neg,← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,Module.End.one_apply,
    map_smul] at eq
  have hxi := titsRep_pos_of_not_isRightDescent cs x i ha
  have hq := hp.1
  apply hq.2
  ext k
  have z := congrFun eq k
  rw [Pi.neg_apply,Pi.smul_apply,smul_eq_mul] at z
  exact le_antisymm (neg_nonneg.mp (z.symm ▸ mul_nonneg hc.le (hxi.1 k))) (hq.1 k)
def ideal (B : Set (S → ℝ)) : Set W := {x | inv cs x⁻¹ ⊆ B}
theorem accessible {x : W} {i : S} {B : Set (S → ℝ)}
    (d : cs.IsRightDescent x i) (h : x ∈ ideal cs B) :
    x * cs.simple i ∈ ideal cs B := by
  have hs := inv_up cs (cs.isRightDescent_iff_not_isRightDescent_mul.mp d)
  rw [cs.simple_mul_simple_cancel_right] at hs
  exact hs.trans h
end Hidden159
end
end

-- Inversions159
section
noncomputable section
namespace Double159
open Hidden159 TitsExchange159 DescentPersist159 SupportRestriction159 Finset
open scoped Classical
variable {S W : Type*} [Fintype S] [Group W] {M : CoxeterMatrix S}
  (cs : CoxeterSystem M W)
theorem norm {q : S → ℝ} (h : q ∈ roots cs) : bilinForm M q q = 1 := by
  obtain ⟨w,i,rfl⟩ := h.2
  exact bilinForm_root cs w i
theorem signs {q : S → ℝ} (h : q ∈ roots cs) (x : W) :
    IsPosVec (titsRep cs x q) ∨ IsNegVec (titsRep cs x q) := by
  obtain ⟨w,i,rfl⟩ := h.2
  rw [← Module.End.mul_apply,← map_mul]
  exact titsRep_root_pos_or_neg cs _ i
theorem flips {q : S → ℝ} (h : q ∈ roots cs) {a : S} (e : IsNegVec (sRefl M a q)) :
    q = Pi.single a 1 := by
  obtain ⟨c,hc,rfl⟩ := eq_smul_single_of_pos_of_sRefl_neg M h.1 e
  have E := norm cs h
  simp [bilinForm,Pi.single_apply,bilin_smul,bilin_single,cEntry_self] at E
  have eq : c = 1 := by nlinarith
  rw [eq,one_smul]
theorem finite_inv (w : W) : (Hidden159.inv cs w).Finite := by
  obtain ⟨l,rfl⟩ := cs.wordProd_surjective w
  induction l with
  | nil =>
    apply Set.finite_empty.subset
    intro q h
    obtain ⟨hq,hn⟩ := h
    simp only [cs.wordProd_nil,map_one,Module.End.one_apply] at hn
    exact (hq.1.2 (by
      ext k
      exact le_antisymm (neg_nonneg.mp (hn.1 k)) (hq.1.1 k))).elim
  | cons a l ih =>
    let x := cs.wordProd l
    apply (ih.insert ((act cs x).symm (Pi.single a 1))).subset
    intro q hq
    obtain ⟨hr,hn⟩ := hq
    rcases signs cs hr x with hp|hm
    · left
      apply (act cs x).injective
      rw [LinearEquiv.apply_symm_apply]
      apply flips cs (act_root cs x hr hp)
      rw [cs.wordProd_cons,map_mul,Module.End.mul_apply,titsRep_simple] at hn
      exact hn
    · exact Or.inr ⟨hr,hm⟩
end Double159
end
end

-- CommTrack160
section
noncomputable section
namespace CommTrack160
open Hidden159 Double159 TitsExchange159 DescentPersist159
open scoped Classical
variable {S W : Type*} [Fintype S] [Group W] {M : CoxeterMatrix S}
  (cs : CoxeterSystem M W)
def Dominates (b q : S → ℝ) : Prop :=
  ∀ y : W, b ∈ Hidden159.inv cs y → q ∈ Hidden159.inv cs y
def Elementary (b : S → ℝ) : Prop :=
  b ∈ roots cs ∧ ∀ q ∈ roots cs, Dominates cs b q → q = b
theorem simple_elementary (i : S) : Elementary cs (Pi.single i (1 : ℝ)) := by
  refine ⟨single_pos cs i, fun q hq hdom => ?_⟩
  have hsi : Pi.single i (1 : ℝ) ∈ Hidden159.inv cs (cs.simple i) := by
    refine ⟨single_pos cs i, ?_⟩
    rw [titsRep_simple, sRefl_single_self]
    unfold IsNegVec
    simpa using isPosVec_single i
  have hqinv : q ∈ Hidden159.inv cs (cs.simple i) := hdom (cs.simple i) hsi
  have hneg := hqinv.2
  rw [titsRep_simple] at hneg
  exact flips cs hq hneg
lemma inv_subset_simple_mul {u : W} {i : S} (hlen : cs.length (cs.simple i * u) = cs.length u + 1) :
    Hidden159.inv cs u ⊆ Hidden159.inv cs (cs.simple i * u) := by
  have hnd : ¬ cs.IsRightDescent u⁻¹ i := by
    intro hd
    have h1 := cs.isRightDescent_iff.mp hd
    have h2 : cs.length (u⁻¹ * cs.simple i) = cs.length (cs.simple i * u) := by
      rw [← cs.length_inv (cs.simple i * u), mul_inv_rev, cs.inv_simple]
    rw [cs.length_inv] at h1
    omega
  have hup := Hidden159.inv_up cs hnd
  rw [inv_inv, mul_inv_rev, cs.inv_simple, inv_inv] at hup
  exact hup
theorem inv_subset_mul_of_length_add {w u : W}
    (hlen : cs.length (w * u) = cs.length w + cs.length u) :
    Hidden159.inv cs u ⊆ Hidden159.inv cs (w * u) := by
  suffices h : ∀ n : ℕ, ∀ w u : W, cs.length w = n →
      cs.length (w * u) = cs.length w + cs.length u →
      Hidden159.inv cs u ⊆ Hidden159.inv cs (w * u) from h (cs.length w) w u rfl hlen
  intro n
  induction n with
  | zero =>
    intro w u hw _
    rw [cs.length_eq_zero_iff.mp hw, one_mul]
  | succ n ih =>
    intro w u hw hadd
    have hw1 : w ≠ 1 := by intro h0; subst h0; simp at hw
    obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hw1
    set w' := w * cs.simple i
    have hw'l : cs.length w' = n := by
      have := cs.isRightDescent_iff.mp hi
      change cs.length (w * cs.simple i) = n
      omega
    have hwu_eq : w * u = w' * (cs.simple i * u) := by
      simp [w', mul_assoc]
    have hstep_le : cs.length (cs.simple i * u) ≤ cs.length u + 1 := by
      calc cs.length (cs.simple i * u)
        _ ≤ cs.length (cs.simple i) + cs.length u := cs.length_mul_le _ _
        _ = cs.length u + 1 := by rw [cs.length_simple]; omega
    have hmul_le : cs.length (w' * (cs.simple i * u)) ≤ cs.length w' + cs.length (cs.simple i * u) :=
      cs.length_mul_le _ _
    have hstep_eq : cs.length (cs.simple i * u) = cs.length u + 1 := by
      rw [hwu_eq] at hadd; omega
    have hadd' : cs.length (w' * (cs.simple i * u)) = cs.length w' + cs.length (cs.simple i * u) := by
      rw [hwu_eq] at hadd; omega
    rw [hwu_eq]
    exact (inv_subset_simple_mul cs hstep_eq).trans (ih w' (cs.simple i * u) hw'l hadd')
private lemma neg_of_dom_simple_image {b q : S → ℝ} (hb : b ∈ roots cs) (hq : q ∈ roots cs)
    (hne : q ≠ b) (hdom : Dominates cs b q) {x : W} {k : S} {τ : ℝ} (hτ : τ = 1 ∨ τ = -1)
    (hxb : titsRep cs x b = τ • Pi.single k (1 : ℝ)) :
    IsNegVec (titsRep cs x q) := by
  rcases hτ with rfl | rfl
  ·
    have hbinv : b ∈ Hidden159.inv cs (cs.simple k * x) := by
      refine ⟨hb, ?_⟩
      rw [map_mul, Module.End.mul_apply, hxb, one_smul, titsRep_simple, sRefl_single_self]
      unfold IsNegVec
      simpa using isPosVec_single k
    have hqinv : q ∈ Hidden159.inv cs (cs.simple k * x) := hdom (cs.simple k * x) hbinv
    have hsq : IsNegVec (sRefl M k (titsRep cs x q)) := by
      have h := hqinv.2
      rwa [map_mul, Module.End.mul_apply, titsRep_simple] at h
    rcases signs cs hq x with hpos | hneg
    · exfalso
      have hxq_root : titsRep cs x q ∈ roots cs := act_root cs x hq hpos
      have hxq_eq : titsRep cs x q = Pi.single k 1 := flips cs hxq_root hsq
      have hxeq : titsRep cs x q = titsRep cs x b := by rw [hxq_eq, hxb, one_smul]
      exact hne ((act cs x).injective hxeq)
    · exact hneg
  ·
    have hbinv : b ∈ Hidden159.inv cs x := by
      refine ⟨hb, ?_⟩
      rw [hxb, neg_one_smul]
      unfold IsNegVec
      simpa using isPosVec_single k
    exact (hdom x hbinv).2
theorem elementary_prefix {w u : W} (hlen : cs.length (w * u) = cs.length w + cs.length u)
    {s j : S} {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (ht : titsRep cs (w * u) (Pi.single s 1) = ε • Pi.single j 1)
    {b : S → ℝ} (hb : b ∈ roots cs) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hbw : titsRep cs w⁻¹ (Pi.single j 1) = σ • b) :
    Elementary cs b := by
  refine ⟨hb, fun q hq hdom => ?_⟩
  by_contra hne
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hwb : titsRep cs w b = σ • Pi.single j (1 : ℝ) := by
    have h1 := congrArg (titsRep cs w) hbw
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply,
      map_smul] at h1
    have h2 := congrArg (fun v : S → ℝ => σ • v) h1
    simp only [smul_smul, hσ2, one_smul] at h2
    exact h2.symm
  have hub : titsRep cs u⁻¹ b = (σ * ε) • Pi.single s (1 : ℝ) := by
    have h1 := congrArg (titsRep cs (w * u)⁻¹) ht
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply,
      map_smul, mul_inv_rev, map_mul, Module.End.mul_apply, hbw, map_smul, smul_smul] at h1
    have h2 := congrArg (fun v : S → ℝ => (σ * ε) • v) h1
    have hsq : (σ * ε) * (ε * σ) = 1 := by
      calc (σ * ε) * (ε * σ) = (σ * σ) * (ε * ε) := by ring
        _ = 1 := by rw [hσ2, hε2]; ring
    simp only [smul_smul, hsq, one_smul] at h2
    exact h2.symm
  have hσε : σ * ε = 1 ∨ σ * ε = -1 := by
    rcases hσ with rfl | rfl <;> rcases hε with rfl | rfl <;> norm_num
  have hwq_neg : IsNegVec (titsRep cs w q) :=
    neg_of_dom_simple_image cs hb hq hne hdom hσ hwb
  have huq_neg : IsNegVec (titsRep cs u⁻¹ q) :=
    neg_of_dom_simple_image cs hb hq hne hdom hσε hub
  set p : S → ℝ := -(titsRep cs u⁻¹ q)
  have hp_root : p ∈ roots cs := by
    refine ⟨huq_neg, ?_⟩
    obtain ⟨z, a, rfl⟩ := hq.2
    refine ⟨u⁻¹ * z * cs.simple a, a, ?_⟩
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, titsRep_simple,
      sRefl_single_self, map_neg, map_neg]
  have hp_inv_u : p ∈ Hidden159.inv cs u := by
    refine ⟨hp_root, ?_⟩
    have hup : titsRep cs u p = -q := by
      simp only [p, map_neg]
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    rw [hup]
    unfold IsNegVec
    simpa using hq.1
  have hp_inv_wu : p ∈ Hidden159.inv cs (w * u) :=
    inv_subset_mul_of_length_add cs hlen hp_inv_u
  have hwu_p_pos : IsPosVec (titsRep cs (w * u) p) := by
    have hwup : titsRep cs (w * u) p = -(titsRep cs w q) := by
      simp only [p, map_neg]
      rw [← Module.End.mul_apply, ← map_mul, mul_assoc, mul_inv_cancel, mul_one]
    rw [hwup]
    exact hwq_neg
  exact incompatible hwu_p_pos hp_inv_wu.2
def sgn (b : Bool) : ℝ := if b then 1 else -1
lemma sgn_eq_one_or_neg_one (b : Bool) : sgn b = 1 ∨ sgn b = -1 := by
  cases b <;> simp [sgn]
lemma sgn_not (b : Bool) : sgn (!b) = -sgn b := by
  cases b <;> simp [sgn]
lemma sgn_injective {a b : Bool} (h : sgn a = sgn b) : a = b := by
  cases a <;> cases b <;> simp [sgn] at h ⊢ <;> norm_num at h
def step (s : S) : Option ((S → ℝ) × Bool) → Option ((S → ℝ) × Bool)
  | none => none
  | some (b, σ) =>
      if b = Pi.single s (1 : ℝ) then
        some (Pi.single s (1 : ℝ), !σ)
      else if Elementary cs (sRefl M s b) then
        some (sRefl M s b, σ)
      else
        none
def track (l : List S) (st : Option ((S → ℝ) × Bool)) : Option ((S → ℝ) × Bool) :=
  l.foldl (fun acc s => step cs s acc) st
lemma track_none (l : List S) : track cs l none = none := by
  induction l with
  | nil => rfl
  | cons a t ih => simpa [track, step] using ih
theorem track_sound (l : List S) {b b' : S → ℝ} {σ σ' : Bool}
    (hb : b ∈ roots cs)
    (htr : track cs l (some (b, σ)) = some (b', σ')) :
    b' ∈ roots cs ∧ titsRep cs (cs.wordProd l)⁻¹ (sgn σ • b) = sgn σ' • b' := by
  induction l generalizing b σ with
  | nil =>
    simp only [track, List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at htr
    rcases htr with ⟨rfl, rfl⟩
    exact ⟨hb, by simp [cs.wordProd_nil]⟩
  | cons a t ih =>
    simp only [track, List.foldl_cons] at htr
    change track cs t (step cs a (some (b, σ))) = some (b', σ') at htr
    dsimp only [step] at htr
    by_cases hba : b = Pi.single a (1 : ℝ)
    · rw [if_pos hba] at htr
      obtain ⟨hb', himg⟩ := ih (single_pos cs a) htr
      refine ⟨hb', ?_⟩
      rw [cs.wordProd_cons, mul_inv_rev, cs.inv_simple, map_mul, Module.End.mul_apply,
        titsRep_simple, map_smul, hba, sRefl_single_self, smul_neg, ← neg_smul, ← sgn_not]
      exact himg
    · rw [if_neg hba] at htr
      by_cases hel : Elementary cs (sRefl M a b)
      · rw [if_pos hel] at htr
        obtain ⟨hb', himg⟩ := ih hel.1 htr
        refine ⟨hb', ?_⟩
        rw [cs.wordProd_cons, mul_inv_rev, cs.inv_simple, map_mul, Module.End.mul_apply,
          titsRep_simple, map_smul]
        exact himg
      · rw [if_neg hel, track_none] at htr
        cases htr
theorem track_exact {l : List S} (hred : cs.IsReduced l) {s j : S} {σ : Bool} :
    titsRep cs (cs.wordProd l) (Pi.single s 1) = sgn σ • Pi.single j 1 ↔
    track cs l (some (Pi.single j 1, true)) = some (Pi.single s 1, σ) := by
  constructor
  · intro ht
    suffices hpref : ∀ k ≤ l.length,
        ∃ b ∈ roots cs, ∃ τ : Bool,
          track cs (l.take k) (some (Pi.single j 1, true)) = some (b, τ) ∧
          titsRep cs (cs.wordProd (l.take k))⁻¹ (Pi.single j 1) = sgn τ • b by
      obtain ⟨b, hb, τ, htr, himg⟩ := hpref l.length le_rfl
      rw [List.take_length] at htr himg
      have h1 := congrArg (titsRep cs (cs.wordProd l)⁻¹) ht
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply,
        map_smul, himg, smul_smul] at h1
      have hτ2 : sgn σ * sgn τ = 1 ∨ sgn σ * sgn τ = -1 := by
        cases σ <;> cases τ <;> simp [sgn]
      rcases hτ2 with hpos | hneg
      · rw [hpos, one_smul] at h1
        have hσ_eq : τ = σ := by
          cases σ <;> cases τ <;> simp [sgn] at hpos ⊢ <;> norm_num at hpos
        rw [← h1, hσ_eq] at htr
        exact htr
      · exfalso
        rw [hneg, neg_one_smul] at h1
        have hbneg : IsNegVec b := by
          unfold IsNegVec
          rw [← h1]
          exact isPosVec_single s
        exact incompatible hb.1 hbneg
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨Pi.single j 1, single_pos cs j, true, rfl, ?_⟩
      simp [cs.wordProd_nil, sgn]
    | succ k ih =>
      intro hk
      obtain ⟨b, hb, τ, htr, himg⟩ := ih (by omega)
      have hklt : k < l.length := by omega
      set a := l[k]
      have htake : l.take (k + 1) = l.take k ++ [a] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hklt, Option.toList_some]
      have htrack_step : track cs (l.take (k + 1)) (some (Pi.single j 1, true)) =
          step cs a (some (b, τ)) := by
        rw [htake, track, List.foldl_append]
        change step cs a (track cs (l.take k) (some (Pi.single j 1, true))) = _
        rw [htr]
      have hnext_img : titsRep cs (cs.wordProd (l.take (k + 1)))⁻¹ (Pi.single j 1) =
          sgn τ • sRefl M a b := by
        rw [htake, cs.wordProd_append, cs.wordProd_singleton, mul_inv_rev, cs.inv_simple,
          map_mul, Module.End.mul_apply, himg, map_smul, titsRep_simple]
      set w := cs.wordProd (l.take (k + 1))
      set u := cs.wordProd (l.drop (k + 1))
      have hwu : w * u = cs.wordProd l := by
        rw [← cs.wordProd_append, List.take_append_drop]
      have hlen : cs.length (w * u) = cs.length w + cs.length u := by
        have hr1 : cs.IsReduced (l.take (k + 1)) := hred.take (k + 1)
        have hr2 : cs.IsReduced (l.drop (k + 1)) := hred.drop (k + 1)
        rw [hwu, hred, hr1, hr2, List.length_take_of_le hk, List.length_drop]
        omega
      by_cases hba : b = Pi.single a (1 : ℝ)
      · refine ⟨Pi.single a 1, single_pos cs a, !τ, ?_, ?_⟩
        · rw [htrack_step, step, if_pos hba]
        · rw [hnext_img, hba, sRefl_single_self, smul_neg, ← neg_smul, ← sgn_not]
      · have hsb_root : sRefl M a b ∈ roots cs := by
          rcases signs cs hb (cs.simple a) with hp | hn
          · have hact := act_root cs (cs.simple a) hb hp
            simpa [act, titsRep_simple] using hact
          · rw [titsRep_simple] at hn
            exact (hba (flips cs hb hn)).elim
        have hsb_el : Elementary cs (sRefl M a b) :=
          elementary_prefix cs hlen (sgn_eq_one_or_neg_one σ) (hwu.symm ▸ ht)
            hsb_root (sgn_eq_one_or_neg_one τ) hnext_img
        refine ⟨sRefl M a b, hsb_root, τ, ?_, hnext_img⟩
        rw [htrack_step, step, if_neg hba, if_pos hsb_el]
  · intro htr
    obtain ⟨_, himg⟩ := track_sound cs l (single_pos cs j) htr
    rw [show sgn true = 1 from rfl, one_smul] at himg
    have h1 := congrArg (titsRep cs (cs.wordProd l)) himg
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply,
      map_smul] at h1
    have h2 := congrArg (fun v : S → ℝ => sgn σ • v) h1
    have hsq : sgn σ * sgn σ = 1 := by cases σ <;> simp [sgn]
    rw [smul_smul, hsq, one_smul] at h2
    exact h2.symm
theorem track_comm_descent {l : List S} (hred : cs.IsReduced l) (s : S) :
    titsRep cs (cs.wordProd l) (Pi.single s 1) = -(Pi.single s (1 : ℝ)) ↔
    track cs l (some (Pi.single s 1, true)) = some (Pi.single s 1, false) := by
  have h := track_exact cs hred (s := s) (j := s) (σ := false)
  simpa [sgn] using h
theorem track_palindrome_step (a : S) (l : List S) (st : Option ((S → ℝ) × Bool)) :
    track cs ([a] ++ l ++ [a]) st = step cs a (track cs l (step cs a st)) := by
  simp [track, List.foldl_append]
end CommTrack160
end
end

-- Bridge160
section
noncomputable section
namespace Bridge160
open Hidden159 Double159 TitsExchange159 DescentPersist159 SupportRestriction159 CommTrack160
open scoped Classical
variable {S W : Type*} [Fintype S] [Group W] {M : CoxeterMatrix S}
  (cs : CoxeterSystem M W)
def FarSide (a : S → ℝ) : Set W :=
  {x : W | a ∈ Hidden159.inv cs x⁻¹}
def Crosses (a b : S → ℝ) : Prop :=
  (FarSide cs a ∩ FarSide cs b).Nonempty ∧
  (FarSide cs a ∩ (FarSide cs b)ᶜ).Nonempty ∧
  ((FarSide cs a)ᶜ ∩ FarSide cs b).Nonempty ∧
  ((FarSide cs a)ᶜ ∩ (FarSide cs b)ᶜ).Nonempty
lemma one_notMem_farSide (a : S → ℝ) : (1 : W) ∉ FarSide cs a := by
  simp [FarSide, _root_.inv_one, Hidden159.inv_one]
lemma exists_root_refl {a : S → ℝ} (ha : a ∈ roots cs) :
    ∃ r : W, r * r = 1 ∧ ∀ x : S → ℝ, titsRep cs r x = x - (2 * bilinForm M a x) • a := by
  obtain ⟨w, i, rfl⟩ := ha.2
  refine ⟨w * cs.simple i * w⁻¹, ?_, ?_⟩
  · calc (w * cs.simple i * w⁻¹) * (w * cs.simple i * w⁻¹)
      _ = w * (cs.simple i * (w⁻¹ * w) * cs.simple i) * w⁻¹ := by group
      _ = 1 := by rw [inv_mul_cancel, mul_one, cs.simple_mul_simple_self, mul_one, mul_inv_cancel]
  · intro x
    have hbil : bilinForm M (titsRep cs w (Pi.single i 1)) x = bilin M i (titsRep cs w⁻¹ x) := by
      have h1 := bilinForm_titsRep cs w⁻¹ (titsRep cs w (Pi.single i 1)) x
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at h1
      rw [← h1]
      unfold bilinForm
      simp [Pi.single_apply]
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, titsRep_simple, sRefl_apply,
      map_sub, map_smul, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Module.End.one_apply, hbil]
private lemma bilinForm_symm (x y : S → ℝ) : bilinForm M x y = bilinForm M y x := by
  unfold bilinForm bilin
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [cEntry_symm]; ring
private lemma bilinForm_add_left (x y z : S → ℝ) :
    bilinForm M (x + y) z = bilinForm M x z + bilinForm M y z := by
  unfold bilinForm
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
private lemma bilinForm_sub_left (x y z : S → ℝ) :
    bilinForm M (x - y) z = bilinForm M x z - bilinForm M y z := by
  unfold bilinForm
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
private lemma bilinForm_smul_left (c : ℝ) (x y : S → ℝ) :
    bilinForm M (c • x) y = c * bilinForm M x y := by
  unfold bilinForm
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
private lemma bilinForm_add_right (x y z : S → ℝ) :
    bilinForm M x (y + z) = bilinForm M x y + bilinForm M x z := by
  rw [bilinForm_symm, bilinForm_add_left, bilinForm_symm, bilinForm_symm (M := M) z x]
private lemma bilinForm_sub_right (x y z : S → ℝ) :
    bilinForm M x (y - z) = bilinForm M x y - bilinForm M x z := by
  rw [bilinForm_symm, bilinForm_sub_left, bilinForm_symm, bilinForm_symm (M := M) z x]
private lemma bilinForm_smul_right (c : ℝ) (x y : S → ℝ) :
    bilinForm M x (c • y) = c * bilinForm M x y := by
  rw [bilinForm_symm, bilinForm_smul_left, bilinForm_symm]
private def chebP (t : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * t * chebP t (n + 1) - chebP t n
private lemma chebP_strict_inc {t : ℝ} (ht : 1 ≤ t) (n : ℕ) :
    chebP t n < chebP t (n + 1) ∧ 0 ≤ chebP t n := by
  induction n with
  | zero => simp [chebP]
  | succ k ih =>
    rcases ih with ⟨hinc, hnn⟩
    refine ⟨?_, by linarith⟩
    change chebP t (k + 1) < 2 * t * chebP t (k + 1) - chebP t k
    nlinarith
theorem not_both_inv_of_bilin_le_neg_one {a b : S → ℝ}
    (ha : a ∈ roots cs) (hb : b ∈ roots cs) (hle : bilinForm M a b ≤ -1)
    (w : W) : ¬ (a ∈ Hidden159.inv cs w ∧ b ∈ Hidden159.inv cs w) := by
  rintro ⟨haw, hbw⟩
  set t := -bilinForm M a b
  have ht : 1 ≤ t := by linarith
  have hba : bilinForm M b a = -t := by rw [bilinForm_symm]; linarith
  have hab : bilinForm M a b = -t := by linarith
  have haa : bilinForm M a a = 1 := Double159.norm cs ha
  have hbb : bilinForm M b b = 1 := Double159.norm cs hb
  obtain ⟨ra, hra_sq, hra⟩ := exists_root_refl cs ha
  obtain ⟨rb, hrb_sq, hrb⟩ := exists_root_refl cs hb
  let z : ℕ → S → ℝ := fun n => chebP t (n + 1) • a + chebP t n • b
  have hz_pos : ∀ n, IsPosVec (z n) := fun n => by
    have h1 := (chebP_strict_inc ht (n + 1)).2
    have h2 := (chebP_strict_inc ht n).2
    have hpos1 : 0 < chebP t (n + 1) := by
      have := (chebP_strict_inc ht n).1
      linarith
    exact isPosVec_add_smul ha.1 hb.1 hpos1.le h2 (Or.inl hpos1)
  have hz_root_pair : ∀ n, z n ∈ roots cs ∧ z (n + 1) ∈ roots cs ∧
      bilinForm M (z n) (z (n + 1)) = t := by
    intro n
    induction n with
    | zero =>
      have hz0 : z 0 = a := by simp [z, chebP]
      have hz1 : z 1 = titsRep cs ra b := by
        rw [hra b, hab]
        ext i; simp [z, chebP]; ring
      have hz1_mem : z 1 ∈ roots cs := by
        rw [hz1]
        exact act_root cs ra hb (by change IsPosVec (titsRep cs ra b); rw [← hz1]; exact hz_pos 1)
      refine ⟨hz0 ▸ ha, hz1_mem, ?_⟩
      rw [hz0, hz1, hra b, bilinForm_sub_right, bilinForm_smul_right, haa, hab]
      ring
    | succ k ih =>
      rcases ih with ⟨hk, hk1, hpair⟩
      refine ⟨hk1, ?_, ?_⟩
      ·
        obtain ⟨rz, _, hrz⟩ := exists_root_refl cs hk1
        have hstep : z (k + 2) = -(titsRep cs rz (z k)) := by
          rw [hrz (z k), bilinForm_symm, hpair]
          ext i
          simp only [z, chebP, Pi.neg_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        refine ⟨hz_pos (k + 2), ?_⟩
        obtain ⟨u, j, hu⟩ := hk.2
        refine ⟨rz * u * cs.simple j, j, ?_⟩
        rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, titsRep_simple,
          sRefl_single_self, map_neg, map_neg, hu, ← hstep]
      ·
        have hrec : z (k + 2) = (2 * t) • z (k + 1) - z k := by
          ext i
          simp only [z, chebP, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        rw [hrec, bilinForm_sub_right, bilinForm_smul_right, Double159.norm cs hk1,
          bilinForm_symm, hpair]
        ring
  have hz_inv : ∀ n, z n ∈ Hidden159.inv cs w := fun n => by
    refine ⟨(hz_root_pair n).1, ?_⟩
    have hpos1 : 0 < chebP t (n + 1) := by
      have h1 := (chebP_strict_inc ht n).1
      have h2 := (chebP_strict_inc ht n).2
      linarith
    have hnn2 : 0 ≤ chebP t n := (chebP_strict_inc ht n).2
    have himg : -(titsRep cs w (z n)) =
        chebP t (n + 1) • (-(titsRep cs w a)) + chebP t n • (-(titsRep cs w b)) := by
      simp only [z, map_add, map_smul, neg_add, smul_neg]
    unfold IsNegVec
    rw [himg]
    exact isPosVec_add_smul haw.2 hbw.2 hpos1.le hnn2 (Or.inl hpos1)
  have hsum_pos : 0 < ∑ i : S, a i := by
    obtain ⟨i, hi⟩ : ∃ i, 0 < a i := by
      by_contra! hall
      exact ha.1.2 (funext fun j => le_antisymm (hall j) (ha.1.1 j))
    exact Finset.sum_pos' (fun j _ => ha.1.1 j) ⟨i, Finset.mem_univ i, hi⟩
  have hsum_b : 0 ≤ ∑ i : S, b i := Finset.sum_nonneg fun j _ => hb.1.1 j
  have hz_sum_inc : StrictMono (fun n => ∑ i : S, z n i) := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    have h1 := (chebP_strict_inc ht (n + 1)).1
    have h2 := (chebP_strict_inc ht n).1
    simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    nlinarith
  have hz_inj : Function.Injective z := fun m n hmn =>
    hz_sum_inc.injective (by simp [hmn])
  have hinf : (Set.range z).Infinite := Set.infinite_range_of_injective hz_inj
  have hsub : Set.range z ⊆ Hidden159.inv cs w := by
    rintro _ ⟨n, rfl⟩; exact hz_inv n
  exact hinf ((Double159.finite_inv cs w).subset hsub)
lemma disjoint_farSide_of_bilin_le_neg_one {a b : S → ℝ}
    (ha : a ∈ roots cs) (hb : b ∈ roots cs) (hle : bilinForm M a b ≤ -1) :
    Disjoint (FarSide cs a) (FarSide cs b) := by
  rw [Set.disjoint_left]
  intro x hxa hxb
  exact not_both_inv_of_bilin_le_neg_one cs ha hb hle x⁻¹ ⟨hxa, hxb⟩
theorem abs_bilin_lt_one_of_crosses {a b : S → ℝ}
    (ha : a ∈ roots cs) (hb : b ∈ roots cs) (hcr : Crosses cs a b) :
    |bilinForm M a b| < 1 := by
  rw [abs_lt]
  constructor
  · by_contra hle
    push Not at hle
    obtain ⟨x, hxa, hxb⟩ := hcr.1
    exact not_both_inv_of_bilin_le_neg_one cs ha hb hle x⁻¹ ⟨hxa, hxb⟩
  · by_contra hge
    push Not at hge
    obtain ⟨u, hua, hub⟩ := hcr.2.1
    obtain ⟨v, hva, hvb⟩ := hcr.2.2.1
    have hua_neg : IsNegVec (titsRep cs u⁻¹ a) := hua.2
    have hub_pos : IsPosVec (titsRep cs u⁻¹ b) := (signs cs hb u⁻¹).resolve_right (fun hn => hub ⟨hb, hn⟩)
    have hva_pos : IsPosVec (titsRep cs v⁻¹ a) := (signs cs ha v⁻¹).resolve_right (fun hn => hva ⟨ha, hn⟩)
    have hvb_neg : IsNegVec (titsRep cs v⁻¹ b) := hvb.2
    set a' := -(titsRep cs u⁻¹ a)
    set b' := titsRep cs u⁻¹ b
    have ha'_root : a' ∈ roots cs := by
      refine ⟨hua_neg, ?_⟩
      obtain ⟨z, i, rfl⟩ := ha.2
      refine ⟨u⁻¹ * z * cs.simple i, i, ?_⟩
      rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, titsRep_simple,
        sRefl_single_self, map_neg, map_neg]
    have hb'_root : b' ∈ roots cs := act_root cs u⁻¹ hb hub_pos
    have hpair : bilinForm M a' b' ≤ -1 := by
      have h1 : bilinForm M a' b' = -bilinForm M (titsRep cs u⁻¹ a) (titsRep cs u⁻¹ b) := by
        have ha' : a' = (-1 : ℝ) • titsRep cs u⁻¹ a := by simp [a']
        rw [ha', bilinForm_smul_left]; ring
      rw [h1, bilinForm_titsRep]
      linarith
    have ha'_inv : a' ∈ Hidden159.inv cs (v⁻¹ * u) := by
      refine ⟨ha'_root, ?_⟩
      have h1 : titsRep cs (v⁻¹ * u) a' = -(titsRep cs v⁻¹ a) := by
        simp only [a', map_neg]
        rw [← Module.End.mul_apply, ← map_mul, mul_assoc, mul_inv_cancel, mul_one]
      rw [h1]
      unfold IsNegVec
      simpa using hva_pos
    have hb'_inv : b' ∈ Hidden159.inv cs (v⁻¹ * u) := by
      refine ⟨hb'_root, ?_⟩
      have h1 : titsRep cs (v⁻¹ * u) b' = titsRep cs v⁻¹ b := by
        dsimp only [b']
        rw [← Module.End.mul_apply, ← map_mul, mul_assoc, mul_inv_cancel, mul_one]
      rw [h1]
      exact hvb_neg
    exact not_both_inv_of_bilin_le_neg_one cs ha'_root hb'_root hpair (v⁻¹ * u) ⟨ha'_inv, hb'_inv⟩
theorem four_sector_crossing_or_sub {q a : S → ℝ}
    (h1 : (FarSide cs q ∩ FarSide cs a).Nonempty)
    (h2 : (FarSide cs q ∩ (FarSide cs a)ᶜ).Nonempty) :
    Crosses cs q a ∨ FarSide cs a ⊆ FarSide cs q := by
  by_cases h3 : ((FarSide cs q)ᶜ ∩ FarSide cs a).Nonempty
  · left
    exact ⟨h1, h2, h3, ⟨1, one_notMem_farSide cs q, one_notMem_farSide cs a⟩⟩
  · right
    intro x hxa
    by_contra hxq
    exact h3 ⟨x, hxq, hxa⟩
lemma geodesic_endpoint_mem_farSide {x z' y : W} {q : S → ℝ} (hq : q ∈ roots cs)
    (hgeo : cs.length (x⁻¹ * y) = cs.length (x⁻¹ * z') + cs.length (z'⁻¹ * y))
    (hz' : z' ∈ FarSide cs q) :
    x ∈ FarSide cs q ∨ y ∈ FarSide cs q := by
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hx, hy⟩
  have hxq : IsPosVec (titsRep cs x⁻¹ q) := (signs cs hq x⁻¹).resolve_right (fun hn => hx ⟨hq, hn⟩)
  have hyq : IsPosVec (titsRep cs y⁻¹ q) := (signs cs hq y⁻¹).resolve_right (fun hn => hy ⟨hq, hn⟩)
  have hlen_inv : cs.length ((z'⁻¹ * y)⁻¹ * (x⁻¹ * z')⁻¹) =
      cs.length (z'⁻¹ * y)⁻¹ + cs.length (x⁻¹ * z')⁻¹ := by
    have heq : (z'⁻¹ * y)⁻¹ * (x⁻¹ * z')⁻¹ = (x⁻¹ * y)⁻¹ := by group
    rw [heq, cs.length_inv, cs.length_inv, cs.length_inv]
    omega
  have hq'_root : titsRep cs x⁻¹ q ∈ roots cs := act_root cs x⁻¹ hq hxq
  have hq'_inv : titsRep cs x⁻¹ q ∈ Hidden159.inv cs (x⁻¹ * z')⁻¹ := by
    refine ⟨hq'_root, ?_⟩
    rw [mul_inv_rev, inv_inv, ← Module.End.mul_apply, ← map_mul, mul_assoc, mul_inv_cancel, mul_one]
    exact hz'.2
  have hq'_inv_all := inv_subset_mul_of_length_add cs hlen_inv hq'_inv
  have hprod_eq : (z'⁻¹ * y)⁻¹ * (x⁻¹ * z')⁻¹ = (x⁻¹ * y)⁻¹ := by group
  rw [hprod_eq] at hq'_inv_all
  have himg : titsRep cs (x⁻¹ * y)⁻¹ (titsRep cs x⁻¹ q) = titsRep cs y⁻¹ q := by
    rw [← Module.End.mul_apply, ← map_mul]
    have h1 : (x⁻¹ * y)⁻¹ * x⁻¹ = y⁻¹ := by group
    rw [h1]
  exact incompatible hyq (himg ▸ hq'_inv_all.2)
theorem exists_crossing_edge {M_w : S → ℝ} (_hM : M_w ∈ roots cs)
    {x y : W} (hx : x ∈ FarSide cs M_w) (hy : y ∉ FarSide cs M_w) :
    ∃ (z' z : W) (i : S),
      z = z' * cs.simple i ∧
      z' ∈ FarSide cs M_w ∧ z ∉ FarSide cs M_w ∧
      cs.length (x⁻¹ * y) = cs.length (x⁻¹ * z') + 1 + cs.length (z⁻¹ * y) ∧
      cs.length (x⁻¹ * y) = cs.length (x⁻¹ * z') + cs.length (z'⁻¹ * y) ∧
      cs.length (x⁻¹ * y) = cs.length (x⁻¹ * z) + cs.length (z⁻¹ * y) := by
  suffices h : ∀ n : ℕ, ∀ x y : W, cs.length (x⁻¹ * y) = n →
      x ∈ FarSide cs M_w → y ∉ FarSide cs M_w →
      ∃ (z' z : W) (i : S),
        z = z' * cs.simple i ∧
        z' ∈ FarSide cs M_w ∧ z ∉ FarSide cs M_w ∧
        cs.length (x⁻¹ * y) = cs.length (x⁻¹ * z') + 1 + cs.length (z⁻¹ * y) ∧
        cs.length (x⁻¹ * y) = cs.length (x⁻¹ * z') + cs.length (z'⁻¹ * y) ∧
        cs.length (x⁻¹ * y) = cs.length (x⁻¹ * z) + cs.length (z⁻¹ * y) from
    h (cs.length (x⁻¹ * y)) x y rfl hx hy
  intro n
  induction n with
  | zero =>
    intro x y h0 hx hy
    have hxy : x⁻¹ * y = 1 := cs.length_eq_zero_iff.mp h0
    have heq : x = y := by
      calc x = x * 1 := (mul_one x).symm
        _ = x * (x⁻¹ * y) := by rw [hxy]
        _ = y := by group
    exact (hy (heq ▸ hx)).elim
  | succ n ih =>
    intro x y hlen hx hy
    have hne : x⁻¹ * y ≠ 1 := by intro h; rw [h, cs.length_one] at hlen; omega
    obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one (show (x⁻¹ * y)⁻¹ ≠ 1 by rwa [inv_ne_one])
    set x1 := x * cs.simple i
    have hx1_len : cs.length (x1⁻¹ * y) = n := by
      have h1 := cs.isRightDescent_iff.mp hi
      have h2 : (x⁻¹ * y)⁻¹ * cs.simple i = (x1⁻¹ * y)⁻¹ := by
        simp only [x1, mul_inv_rev, cs.inv_simple]; group
      rw [h2, cs.length_inv, cs.length_inv] at h1
      omega
    by_cases hx1 : x1 ∈ FarSide cs M_w
    · obtain ⟨z', z, j, hz, hz', hzn, h1, h2, h3⟩ := ih x1 y hx1_len hx1 hy
      have hxz'_le : cs.length (x⁻¹ * z') ≤ 1 + cs.length (x1⁻¹ * z') := by
        have heq : x⁻¹ * z' = cs.simple i * (x1⁻¹ * z') := by
          simp only [x1, mul_inv_rev, cs.inv_simple]
          calc x⁻¹ * z' = (cs.simple i * cs.simple i) * x⁻¹ * z' := by
                rw [cs.simple_mul_simple_self, one_mul]
            _ = cs.simple i * (cs.simple i * x⁻¹ * z') := by group
        rw [heq]
        calc cs.length (cs.simple i * (x1⁻¹ * z'))
          _ ≤ cs.length (cs.simple i) + cs.length (x1⁻¹ * z') := cs.length_mul_le _ _
          _ = 1 + cs.length (x1⁻¹ * z') := by rw [cs.length_simple]
      have hxz_le : cs.length (x⁻¹ * z) ≤ 1 + cs.length (x1⁻¹ * z) := by
        have heq : x⁻¹ * z = cs.simple i * (x1⁻¹ * z) := by
          simp only [x1, mul_inv_rev, cs.inv_simple]
          calc x⁻¹ * z = (cs.simple i * cs.simple i) * x⁻¹ * z := by
                rw [cs.simple_mul_simple_self, one_mul]
            _ = cs.simple i * (cs.simple i * x⁻¹ * z) := by group
        rw [heq]
        calc cs.length (cs.simple i * (x1⁻¹ * z))
          _ ≤ cs.length (cs.simple i) + cs.length (x1⁻¹ * z) := cs.length_mul_le _ _
          _ = 1 + cs.length (x1⁻¹ * z) := by rw [cs.length_simple]
      have htri1 : cs.length (x⁻¹ * y) ≤ cs.length (x⁻¹ * z') + cs.length (z'⁻¹ * y) := by
        have heq : x⁻¹ * y = (x⁻¹ * z') * (z'⁻¹ * y) := by group
        rw [heq]; exact cs.length_mul_le _ _
      have htri2 : cs.length (x⁻¹ * y) ≤ cs.length (x⁻¹ * z) + cs.length (z⁻¹ * y) := by
        have heq : x⁻¹ * y = (x⁻¹ * z) * (z⁻¹ * y) := by group
        rw [heq]; exact cs.length_mul_le _ _
      have htri3 : cs.length (z'⁻¹ * y) ≤ 1 + cs.length (z⁻¹ * y) := by
        have heq : z'⁻¹ * y = cs.simple j * (z⁻¹ * y) := by
          rw [hz, mul_inv_rev, cs.inv_simple]
          calc z'⁻¹ * y = (cs.simple j * cs.simple j) * z'⁻¹ * y := by
                rw [cs.simple_mul_simple_self, one_mul]
            _ = cs.simple j * (cs.simple j * z'⁻¹ * y) := by group
        rw [heq]
        calc cs.length (cs.simple j * (z⁻¹ * y))
          _ ≤ cs.length (cs.simple j) + cs.length (z⁻¹ * y) := cs.length_mul_le _ _
          _ = 1 + cs.length (z⁻¹ * y) := by rw [cs.length_simple]
      refine ⟨z', z, j, hz, hz', hzn, by omega, by omega, by omega⟩
    · refine ⟨x, x1, i, rfl, hx, hx1, ?_, ?_, ?_⟩
      · simp [hx1_len, hlen]; omega
      · simp
      · have hxx1 : x⁻¹ * x1 = cs.simple i := by simp [x1]
        rw [hxx1, cs.length_simple, hx1_len, hlen]; omega
theorem bridge_inv_subset {A M_w B : S → ℝ}
    (hsub : FarSide cs A ⊆ FarSide cs M_w)
    (hdisj : Disjoint (FarSide cs M_w) (FarSide cs B))
    {wA wM wB : W} (hwA : wA ∈ FarSide cs A) (hwM : wM ∈ FarSide cs M_w)
    (hwB : wB ∈ FarSide cs B)
    {x y z' z : W} {i : S}
    (hx : x ∈ FarSide cs A) (hy : y ∈ FarSide cs B)
    (hz : z = z' * cs.simple i)
    (hz'M : z' ∈ FarSide cs M_w) (hzM : z ∉ FarSide cs M_w)
    (hgeo_z : cs.length (x⁻¹ * y) = cs.length (x⁻¹ * z) + cs.length (z⁻¹ * y)) :
    Hidden159.inv cs z⁻¹ ⊆
      Hidden159.inv cs wA⁻¹ ∪ Hidden159.inv cs wM⁻¹ ∪ Hidden159.inv cs wB⁻¹ ∪
      {q ∈ roots cs | Crosses cs q M_w ∧ Crosses cs q A} ∪
      {q ∈ roots cs | Crosses cs q M_w ∧ Crosses cs q B} := by
  intro q hqz
  have hq : q ∈ roots cs := hqz.1
  have hz_mem : z ∈ FarSide cs q := hqz
  have hq_ne_M : q ≠ M_w := fun h => hzM (h ▸ hz_mem)
  have hz'_mem : z' ∈ FarSide cs q := by
    by_contra hnot
    have hz'q_pos : IsPosVec (titsRep cs z'⁻¹ q) :=
      (signs cs hq z'⁻¹).resolve_right (fun hn => hnot ⟨hq, hn⟩)
    have hzq_neg : IsNegVec (sRefl M i (titsRep cs z'⁻¹ q)) := by
      have h := hz_mem.2
      rw [hz, mul_inv_rev, cs.inv_simple, map_mul, Module.End.mul_apply, titsRep_simple] at h
      exact h
    have hq_eq_e : titsRep cs z'⁻¹ q = Pi.single i 1 :=
      flips cs (act_root cs z'⁻¹ hq hz'q_pos) hzq_neg
    have hM_root : M_w ∈ roots cs := hz'M.1
    have hzM_pos : IsPosVec (sRefl M i (titsRep cs z'⁻¹ M_w)) := by
      have h := (signs cs hM_root z⁻¹).resolve_right (fun hn => hzM ⟨hM_root, hn⟩)
      rw [hz, mul_inv_rev, cs.inv_simple, map_mul, Module.End.mul_apply, titsRep_simple] at h
      exact h
    have hnegM_root : -(titsRep cs z'⁻¹ M_w) ∈ roots cs := by
      refine ⟨hz'M.2, ?_⟩
      obtain ⟨u, j, rfl⟩ := hM_root.2
      refine ⟨z'⁻¹ * u * cs.simple j, j, ?_⟩
      rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, titsRep_simple,
        sRefl_single_self, map_neg, map_neg]
    have hnegM_neg : IsNegVec (sRefl M i (-(titsRep cs z'⁻¹ M_w))) := by
      rw [map_neg]
      unfold IsNegVec
      rwa [neg_neg]
    have hM_eq_e : -(titsRep cs z'⁻¹ M_w) = Pi.single i 1 := flips cs hnegM_root hnegM_neg
    have hopp : q = -M_w := by
      have h1 : titsRep cs z'⁻¹ q = titsRep cs z'⁻¹ (-M_w) := by
        rw [map_neg, hq_eq_e, hM_eq_e]
      exact (act cs z'⁻¹).injective h1
    exact incompatible hq.1 (by unfold IsNegVec; rw [hopp, neg_neg]; exact hM_root.1)
  have hend : x ∈ FarSide cs q ∨ y ∈ FarSide cs q :=
    geodesic_endpoint_mem_farSide cs hq hgeo_z hz_mem
  rcases four_sector_crossing_or_sub cs ⟨z', hz'_mem, hz'M⟩ ⟨z, hz_mem, hzM⟩ with hqM | hMsub
  ·
    rcases hend with hxq | hyq
    · have hzA : z ∉ FarSide cs A := fun h => hzM (hsub h)
      rcases four_sector_crossing_or_sub cs ⟨x, hxq, hx⟩ ⟨z, hz_mem, hzA⟩ with hqA | hAsub
      · left; right; exact ⟨hq, hqM, hqA⟩
      · left; left; left; left; exact hAsub hwA
    · have hz'B : z' ∉ FarSide cs B := fun h => Set.disjoint_left.mp hdisj hz'M h
      rcases four_sector_crossing_or_sub cs ⟨y, hyq, hy⟩ ⟨z', hz'_mem, hz'B⟩ with hqB | hBsub
      · right; exact ⟨hq, hqM, hqB⟩
      · left; left; right; exact hBsub hwB
  ·
    left; left; left; right; exact hMsub hwM
theorem length_le_card_inv (w : W) :
    cs.length w ≤ (Double159.finite_inv cs w⁻¹).toFinset.card := by
  suffices h : ∀ n : ℕ, ∀ w : W, cs.length w = n →
      n ≤ (Double159.finite_inv cs w⁻¹).toFinset.card from h (cs.length w) w rfl
  intro n
  induction n with
  | zero => intro _ _; omega
  | succ n ih =>
    intro w hlen
    have hw1 : w ≠ 1 := by intro h; subst h; simp at hlen
    obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hw1
    set u := w * cs.simple i
    have hul : cs.length u = n := by
      have := cs.isRightDescent_iff.mp hi; change cs.length (w * cs.simple i) = n; omega
    have hnd : ¬ cs.IsRightDescent u i :=
      (cs.isRightDescent_iff_not_isRightDescent_mul).mp hi
    have hsub : Hidden159.inv cs u⁻¹ ⊆ Hidden159.inv cs w⁻¹ := by
      have := Hidden159.inv_up cs hnd
      rwa [show u * cs.simple i = w by simp [u, mul_assoc]] at this
    set r := titsRep cs u (Pi.single i 1)
    have hr_pos : IsPosVec r := titsRep_pos_of_not_isRightDescent cs u i hnd
    have hr_root : r ∈ roots cs := ⟨hr_pos, u, i, rfl⟩
    have hr_in_w : r ∈ Hidden159.inv cs w⁻¹ := by
      refine ⟨hr_root, ?_⟩
      have h1 : w⁻¹ * u = cs.simple i := by simp [u]
      rw [show titsRep cs w⁻¹ r = titsRep cs (w⁻¹ * u) (Pi.single i 1) by
            rw [map_mul, Module.End.mul_apply],
          h1, titsRep_simple, sRefl_single_self]
      unfold IsNegVec
      simpa using isPosVec_single i
    have hr_not_u : r ∉ Hidden159.inv cs u⁻¹ := by
      intro hmem
      have h1 : titsRep cs u⁻¹ r = Pi.single i 1 := by
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
      exact incompatible (isPosVec_single i) (h1 ▸ hmem.2)
    have hss : (Double159.finite_inv cs u⁻¹).toFinset ⊂ (Double159.finite_inv cs w⁻¹).toFinset := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨r, (Set.Finite.mem_toFinset _).mpr hr_in_w,
          fun hm => hr_not_u ((Set.Finite.mem_toFinset _).mp hm)⟩
      · intro q hq
        exact (Set.Finite.mem_toFinset _).mpr (hsub ((Set.Finite.mem_toFinset _).mp hq))
    have hlt := Finset.card_lt_card hss
    have hih := ih u hul
    omega
theorem bridge_length_bound {A M_w B : S → ℝ}
    (hM : M_w ∈ roots cs)
    (hsub : FarSide cs A ⊆ FarSide cs M_w)
    (hdisj : Disjoint (FarSide cs M_w) (FarSide cs B))
    (hneA : (FarSide cs A).Nonempty)
    (hneB : (FarSide cs B).Nonempty)
    (hfinMA : {q ∈ roots cs | Crosses cs q M_w ∧ Crosses cs q A}.Finite)
    (hfinMB : {q ∈ roots cs | Crosses cs q M_w ∧ Crosses cs q B}.Finite) :
    ∃ R : ℕ, ∀ x ∈ FarSide cs A, ∀ y ∈ FarSide cs B,
      ∃ z : W,
        cs.length (x⁻¹ * y) = cs.length (x⁻¹ * z) + cs.length (z⁻¹ * y) ∧
        cs.length z ≤ R := by
  obtain ⟨wA, hwA⟩ := hneA
  obtain ⟨wB, hwB⟩ := hneB
  have hwM : wA ∈ FarSide cs M_w := hsub hwA
  let U : Set (S → ℝ) :=
    Hidden159.inv cs wA⁻¹ ∪ Hidden159.inv cs wA⁻¹ ∪ Hidden159.inv cs wB⁻¹ ∪
    {q ∈ roots cs | Crosses cs q M_w ∧ Crosses cs q A} ∪
    {q ∈ roots cs | Crosses cs q M_w ∧ Crosses cs q B}
  have hfinU : U.Finite :=
    ((((Double159.finite_inv cs wA⁻¹).union (Double159.finite_inv cs wA⁻¹)).union
      (Double159.finite_inv cs wB⁻¹)).union hfinMA).union hfinMB
  refine ⟨hfinU.toFinset.card, fun x hx y hy => ?_⟩
  have hyM : y ∉ FarSide cs M_w := fun h => Set.disjoint_left.mp hdisj h hy
  obtain ⟨z', z, i, hz, hz'M, hzM, _, _, hgeo_z⟩ :=
    exists_crossing_edge cs hM (hsub hx) hyM
  have hinc : Hidden159.inv cs z⁻¹ ⊆ U :=
    bridge_inv_subset cs hsub hdisj hwA hwM hwB hx hy hz hz'M hzM hgeo_z
  refine ⟨z, hgeo_z, ?_⟩
  calc cs.length z ≤ (Double159.finite_inv cs z⁻¹).toFinset.card := length_le_card_inv cs z
    _ ≤ hfinU.toFinset.card := Finset.card_le_card fun q hq =>
        hfinU.mem_toFinset.mpr (hinc ((Set.Finite.mem_toFinset _).mp hq))
end Bridge160
end
end

-- DihedralBruhat161
section
noncomputable section
namespace DihedralBruhat161
open Traces161 Extreme161 AdditiveEx161
open Hidden159 Double159 TitsExchange159 DescentPersist159 SupportRestriction159 Bridge160
open scoped Classical
variable {S W : Type*} [Fintype S] [Group W] {M : CoxeterMatrix S}
  (cs : CoxeterSystem M W)
def rootRefl (a : S → ℝ) : W :=
  if h : a ∈ roots cs then (Classical.choose h.2) * cs.simple (Classical.choose (Classical.choose_spec h.2)) *
    (Classical.choose h.2)⁻¹ else 1
lemma rootRefl_eq_of_titsRep {a : S → ℝ} (ha : a ∈ roots cs) {u : W} {i : S}
    (heq : a = titsRep cs u (Pi.single i 1)) :
    rootRefl cs a = u * cs.simple i * u⁻¹ := by
  unfold rootRefl
  rw [dif_pos ha]
  set w₀ := Classical.choose ha.2
  set i₀ := Classical.choose (Classical.choose_spec ha.2)
  have hw₀ : a = titsRep cs w₀ (Pi.single i₀ 1) := (Classical.choose_spec (Classical.choose_spec ha.2)).symm
  have hcomb : titsRep cs w₀ (Pi.single i₀ 1) = (1 : ℝ) • titsRep cs u (Pi.single i 1) := by
    rw [one_smul, ← hw₀, heq]
  exact eq_conj_of_titsRep_smul cs one_ne_zero hcomb
lemma rootRefl_mul_self {a : S → ℝ} (ha : a ∈ roots cs) :
    rootRefl cs a * rootRefl cs a = 1 := by
  obtain ⟨u, i, rfl⟩ := ha.2
  rw [rootRefl_eq_of_titsRep cs ha rfl]
  calc (u * cs.simple i * u⁻¹) * (u * cs.simple i * u⁻¹)
      _ = u * (cs.simple i * (u⁻¹ * u) * cs.simple i) * u⁻¹ := by group
      _ = 1 := by rw [inv_mul_cancel, mul_one, cs.simple_mul_simple_self, mul_one, mul_inv_cancel]
lemma rootRefl_inv {a : S → ℝ} (ha : a ∈ roots cs) :
    (rootRefl cs a)⁻¹ = rootRefl cs a :=
  inv_eq_of_mul_eq_one_right (rootRefl_mul_self cs ha)
lemma titsRep_rootRefl {a : S → ℝ} (ha : a ∈ roots cs) (x : S → ℝ) :
    titsRep cs (rootRefl cs a) x = x - (2 * bilinForm M a x) • a := by
  obtain ⟨u, i, rfl⟩ := ha.2
  rw [rootRefl_eq_of_titsRep cs ha rfl]
  have hbil : bilinForm M (titsRep cs u (Pi.single i 1)) x = bilin M i (titsRep cs u⁻¹ x) := by
    have h1 := bilinForm_titsRep cs u⁻¹ (titsRep cs u (Pi.single i 1)) x
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at h1
    rw [← h1]
    unfold bilinForm
    simp [Pi.single_apply]
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, titsRep_simple, sRefl_apply,
    map_sub, map_smul, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
    Module.End.one_apply, hbil]
lemma titsRep_rootRefl_self {a : S → ℝ} (ha : a ∈ roots cs) :
    titsRep cs (rootRefl cs a) a = -a := by
  rw [titsRep_rootRefl cs ha, Double159.norm cs ha]
  ext s; simp; ring
lemma rootRefl_conj {a : S → ℝ} (ha : a ∈ roots cs) (g : W)
    (hga : IsPosVec (titsRep cs g a)) :
    g * rootRefl cs a * g⁻¹ = rootRefl cs (titsRep cs g a) := by
  obtain ⟨u, i, rfl⟩ := ha.2
  have hga_eq : titsRep cs g (titsRep cs u (Pi.single i 1)) =
      titsRep cs (g * u) (Pi.single i 1) := by
    rw [map_mul, Module.End.mul_apply]
  have hga_root : titsRep cs g (titsRep cs u (Pi.single i 1)) ∈ roots cs :=
    ⟨hga, g * u, i, hga_eq.symm⟩
  rw [rootRefl_eq_of_titsRep cs ha rfl, rootRefl_eq_of_titsRep cs hga_root hga_eq]
  group
lemma root_eq_of_pos_smul {a b : S → ℝ} (ha : a ∈ roots cs) (hb : b ∈ roots cs)
    {c : ℝ} (hc : 0 < c) (heq : b = c • a) : b = a := by
  have h1 := Double159.norm cs ha
  have h2 := Double159.norm cs hb
  have hscale : bilinForm M (c • a) (c • a) = c * c * bilinForm M a a := by
    unfold bilinForm
    simp only [Pi.smul_apply, smul_eq_mul, bilin_smul]
    have hmul : ∀ i : S, c * a i * (c * bilin M i a) = (c * c) * (a i * bilin M i a) := fun i => by ring
    simp_rw [hmul, ← Finset.mul_sum]
  rw [heq, hscale, h1, mul_one] at h2
  have hc1 : c = 1 := by nlinarith
  rw [heq, hc1, one_smul]
theorem length_rootRefl_mul_lt {w : W} {x : S → ℝ} (hx : x ∈ Hidden159.inv cs w⁻¹) :
    cs.length (rootRefl cs x * w) < cs.length w := by
  obtain ⟨ω, hred, hw⟩ := cs.exists_isReduced w
  have hneg_end : IsNegVec (titsRep cs (cs.wordProd (ω.take ω.length))⁻¹ x) := by
    rw [List.take_length, ← hw]
    exact hx.2
  have hfind : ∀ m : ℕ, m ≤ ω.length →
      IsNegVec (titsRep cs (cs.wordProd (ω.take m))⁻¹ x) →
      ∃ k : ℕ, ∃ hk : k < ω.length,
        IsPosVec (titsRep cs (cs.wordProd (ω.take k))⁻¹ x) ∧
        IsNegVec (titsRep cs (cs.wordProd (ω.take (k + 1)))⁻¹ x) := by
    intro m
    induction m with
    | zero =>
      intro _ hn
      simp only [List.take_zero, cs.wordProd_nil, _root_.inv_one, map_one,
        Module.End.one_apply] at hn
      exact (incompatible hx.1.1 hn).elim
    | succ m ih =>
      intro hm hn
      rcases Double159.signs cs hx.1 (cs.wordProd (ω.take m))⁻¹ with hp | hnm
      · exact ⟨m, by omega, hp, hn⟩
      · exact ih (by omega) hnm
  obtain ⟨k, hk, hpos_k, hneg_k1⟩ := hfind ω.length le_rfl hneg_end
  set g := cs.wordProd (ω.take k)
  set q := titsRep cs g⁻¹ x
  have hq_root : q ∈ roots cs := by
    obtain ⟨u, i, hxi⟩ := hx.1.2
    exact ⟨hpos_k, g⁻¹ * u, i, by rw [map_mul, Module.End.mul_apply, hxi]⟩
  have htake_succ : cs.wordProd (ω.take (k + 1)) = g * cs.simple ω[k] := by
    rw [List.take_succ_eq_append_getElem hk, cs.wordProd_append, cs.wordProd_singleton]
  have hsrefl_neg : IsNegVec (sRefl M ω[k] q) := by
    rw [← titsRep_simple cs ω[k], ← Module.End.mul_apply, ← map_mul]
    have hinv : cs.simple ω[k] * g⁻¹ = (cs.wordProd (ω.take (k + 1)))⁻¹ := by
      rw [htake_succ, mul_inv_rev, inv_eq_of_mul_eq_one_right (cs.simple_mul_simple_self _)]
    rwa [hinv]
  have hq_eq : q = Pi.single ω[k] 1 := Double159.flips cs hq_root hsrefl_neg
  have hx_eq : x = titsRep cs g (Pi.single ω[k] 1) := by
    rw [← hq_eq, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have ht_eq : rootRefl cs x = (cs.leftInvSeq ω).getD k 1 := by
    rw [rootRefl_eq_of_titsRep cs hx.1 hx_eq, List.getD_eq_getElem _ _ (by simp [hk]),
      cs.getElem_leftInvSeq ω k hk]
  have hmul : rootRefl cs x * w = cs.wordProd (ω.eraseIdx k) := by
    rw [ht_eq, hw, cs.getD_leftInvSeq_mul_wordProd ω k]
  calc cs.length (rootRefl cs x * w)
      _ = cs.length (cs.wordProd (ω.eraseIdx k)) := by rw [hmul]
      _ ≤ (ω.eraseIdx k).length := cs.length_wordProd_le _
      _ < ω.length := by rw [List.length_eraseIdx_of_lt hk]; omega
      _ = cs.length w := by rw [hw]; exact hred.symm
def hLin : (S → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ s : S, v s
  map_add' u v := by simp [Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.mul_sum]
lemma hLin_pos {v : S → ℝ} (hv : IsPosVec v) : 0 < hLin v := by
  have hne : ∃ s : S, 0 < v s := by
    by_contra h
    apply hv.2
    ext s
    exact le_antisymm (le_of_not_gt fun hs => h ⟨s, hs⟩) (hv.1 s)
  obtain ⟨s₀, hs₀⟩ := hne
  exact Finset.sum_pos' (fun s _ => hv.1 s) ⟨s₀, Finset.mem_univ _, hs₀⟩
lemma roots_linIndep {a b : S → ℝ} (ha : a ∈ roots cs) (hb : b ∈ roots cs) (hne : a ≠ b)
    {c d : ℝ} (hcd : c • a + d • b = 0) : c = 0 ∧ d = 0 := by
  have hha : 0 < hLin a := hLin_pos ha.1
  have hhb : 0 < hLin b := hLin_pos hb.1
  have hsum : c * hLin a + d * hLin b = 0 := by
    have := congrArg hLin hcd
    simpa only [map_add, map_smul, smul_eq_mul, map_zero] using this
  by_cases hc : c = 0
  · subst hc
    exact ⟨rfl, by nlinarith⟩
  · exfalso
    have hd : d ≠ 0 := by
      intro hd0; subst hd0
      exact mul_ne_zero hc (ne_of_gt hha) (by linarith)
    have hratio : 0 < (-c / d) := by
      rcases lt_or_gt_of_ne hc with hc_lt | hc_gt
      · exact div_pos (neg_pos.mpr hc_lt) (by nlinarith)
      · exact div_pos_of_neg_of_neg (neg_neg_of_pos hc_gt) (by nlinarith)
    have hba : b = (-c / d) • a := by
      have h1 : d • b = (-c) • a := by
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hcd
      calc b = d⁻¹ • (d • b) := (inv_smul_smul₀ hd b).symm
        _ = d⁻¹ • ((-c) • a) := by rw [h1]
        _ = (-c / d) • a := by rw [smul_smul, div_eq_inv_mul]
    exact hne (root_eq_of_pos_smul cs ha hb hratio hba).symm
def planeCoord (a b v : S → ℝ) : ℝ :=
  if h : ∃ α β : ℝ, v = α • a + β • b then
    (Classical.choose (Classical.choose_spec h)) * hLin b / hLin v
  else 0
lemma planeCoord_spec {a b v : S → ℝ} (ha : a ∈ roots cs) (hb : b ∈ roots cs) (hne : a ≠ b)
    (hv_pos : IsPosVec v) {α β : ℝ} (hv : v = α • a + β • b) :
    planeCoord a b v = β * hLin b / hLin v ∧
    (hLin v)⁻¹ • v = (1 - planeCoord a b v) • ((hLin a)⁻¹ • a) +
      planeCoord a b v • ((hLin b)⁻¹ • b) := by
  have hex : ∃ α' β' : ℝ, v = α' • a + β' • b := ⟨α, β, hv⟩
  have hpc : planeCoord a b v = β * hLin b / hLin v := by
    unfold planeCoord
    rw [dif_pos hex]
    set α' := Classical.choose hex
    set β' := Classical.choose (Classical.choose_spec hex)
    have hv' : v = α' • a + β' • b := Classical.choose_spec (Classical.choose_spec hex)
    have hdiff : (α' - α) • a + (β' - β) • b = 0 := by
      rw [sub_smul, sub_smul]
      have : α' • a + β' • b = α • a + β • b := hv'.symm.trans hv
      calc α' • a - α • a + (β' • b - β • b)
          _ = (α' • a + β' • b) - (α • a + β • b) := by abel
          _ = 0 := sub_eq_zero.mpr this
    have ⟨_, hβ⟩ := roots_linIndep cs ha hb hne hdiff
    rw [sub_eq_zero.mp hβ]
  have hha : hLin a ≠ 0 := ne_of_gt (hLin_pos ha.1)
  have hhb : hLin b ≠ 0 := ne_of_gt (hLin_pos hb.1)
  have hhv : hLin v ≠ 0 := ne_of_gt (hLin_pos hv_pos)
  have hsum : α * hLin a + β * hLin b = hLin v := by
    have := congrArg hLin hv
    simpa only [map_add, map_smul, smul_eq_mul] using this.symm
  refine ⟨hpc, ?_⟩
  rw [hpc]
  conv_lhs => arg 2; rw [hv]
  rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  · congr 1; field_simp [hha, hhv]; linarith
  · congr 1; field_simp [hhb, hhv]
lemma planeCoord_swap {a b z : S → ℝ} (ha : a ∈ roots cs) (hb : b ∈ roots cs) (hne : a ≠ b)
    (hz : z ∈ roots cs) (hzP : z ∈ Submodule.span ℝ ({a, b} : Set (S → ℝ))) :
    planeCoord b a z = 1 - planeCoord a b z := by
  rw [Submodule.mem_span_pair] at hzP
  obtain ⟨α, β, hz_eq⟩ := hzP
  have h1 := (planeCoord_spec cs ha hb hne hz.1 hz_eq.symm).1
  have h2 := (planeCoord_spec cs hb ha hne.symm hz.1 (by rw [add_comm]; exact hz_eq.symm)).1
  have hsum : α * hLin a + β * hLin b = hLin z := by
    have := congrArg hLin hz_eq.symm
    simpa only [map_add, map_smul, smul_eq_mul] using this.symm
  rw [h1, h2]
  have hhz : hLin z ≠ 0 := ne_of_gt (hLin_pos hz.1)
  field_simp [hhz]; linarith
lemma planeCoord_inj {a b x y : S → ℝ} (ha : a ∈ roots cs) (hb : b ∈ roots cs) (hne : a ≠ b)
    (hx : x ∈ roots cs) (hy : y ∈ roots cs)
    (hxP : x ∈ Submodule.span ℝ ({a, b} : Set (S → ℝ)))
    (hyP : y ∈ Submodule.span ℝ ({a, b} : Set (S → ℝ)))
    (heq : planeCoord a b x = planeCoord a b y) : x = y := by
  rw [Submodule.mem_span_pair] at hxP hyP
  obtain ⟨αx, βx, hxv⟩ := hxP
  obtain ⟨αy, βy, hyv⟩ := hyP
  have hsx := (planeCoord_spec cs ha hb hne hx.1 hxv.symm).2
  have hsy := (planeCoord_spec cs ha hb hne hy.1 hyv.symm).2
  rw [heq] at hsx
  have hu : (hLin x)⁻¹ • x = (hLin y)⁻¹ • y := hsx.trans hsy.symm
  have hx_eq : x = (hLin x / hLin y) • y := by
    have h1 := congrArg (fun v => hLin x • v) hu
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt (hLin_pos hx.1)), one_smul, smul_smul,
      ← div_eq_mul_inv] at h1
    exact h1
  exact root_eq_of_pos_smul cs hy hx (div_pos (hLin_pos hx.1) (hLin_pos hy.1)) hx_eq
theorem strictPosBracket_iff_between {a b x y z : S → ℝ}
    (ha : a ∈ roots cs) (hb : b ∈ roots cs) (hne : a ≠ b)
    (hx : x ∈ roots cs) (hy : y ∈ roots cs) (hz : z ∈ roots cs)
    (hxP : x ∈ Submodule.span ℝ ({a, b} : Set (S → ℝ)))
    (hyP : y ∈ Submodule.span ℝ ({a, b} : Set (S → ℝ)))
    (hzP : z ∈ Submodule.span ℝ ({a, b} : Set (S → ℝ))) :
    StrictPosBracket x y z ↔
      (planeCoord a b x < planeCoord a b z ∧ planeCoord a b z < planeCoord a b y) ∨
      (planeCoord a b y < planeCoord a b z ∧ planeCoord a b z < planeCoord a b x) := by
  rw [Submodule.mem_span_pair] at hxP hyP hzP
  obtain ⟨αx, βx, hxv⟩ := hxP
  obtain ⟨αy, βy, hyv⟩ := hyP
  obtain ⟨αz, βz, hzv⟩ := hzP
  have hsx := (planeCoord_spec cs ha hb hne hx.1 hxv.symm).2
  have hsy := (planeCoord_spec cs ha hb hne hy.1 hyv.symm).2
  have hsz := (planeCoord_spec cs ha hb hne hz.1 hzv.symm).2
  set lx := planeCoord a b x
  set ly := planeCoord a b y
  set lz := planeCoord a b z
  have hhx : 0 < hLin x := hLin_pos hx.1
  have hhy : 0 < hLin y := hLin_pos hy.1
  have hhz : 0 < hLin z := hLin_pos hz.1
  constructor
  · intro hbr
    obtain ⟨c, d, hc, hd, hcomb⟩ := hbr.2
    have hsum : c * hLin x + d * hLin y = hLin z := by
      have := congrArg hLin hcomb
      simpa only [map_add, map_smul, smul_eq_mul] using this.symm
    set px := c * hLin x / hLin z
    set py := d * hLin y / hLin z
    have hpx : 0 < px := div_pos (mul_pos hc hhx) hhz
    have hpy : 0 < py := div_pos (mul_pos hd hhy) hhz
    have hpxy : px + py = 1 := by
      dsimp only [px, py]; rw [← add_div, hsum, div_self (ne_of_gt hhz)]
    have huz : (hLin z)⁻¹ • z = px • ((hLin x)⁻¹ • x) + py • ((hLin y)⁻¹ • y) := by
      conv_lhs => arg 2; rw [hcomb]
      rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
      congr 1
      · congr 1; dsimp only [px]; field_simp [ne_of_gt hhx, ne_of_gt hhz]
      · congr 1; dsimp only [py]; field_simp [ne_of_gt hhy, ne_of_gt hhz]
    rw [hsx, hsy, hsz] at huz
    have hlin : (((1 - lz) - (px * (1 - lx) + py * (1 - ly))) * (hLin a)⁻¹) • a +
        ((lz - (px * lx + py * ly)) * (hLin b)⁻¹) • b = 0 := by
      ext s
      have hs := congrFun huz s
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hs ⊢
      linarith
    have ⟨_, hcoeff⟩ := roots_linIndep cs ha hb hne hlin
    have hlz_eq : lz = px * lx + py * ly := by
      have hhb : (hLin b)⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt (hLin_pos hb.1))
      have : (lz - (px * lx + py * ly)) = 0 := (mul_eq_zero.mp hcoeff).resolve_right hhb
      linarith
    have hne_xy : x ≠ y := fun h => (h ▸ hbr).diag
    have hne_l : lx ≠ ly := fun h => hne_xy (planeCoord_inj cs ha hb hne hx hy
      (Submodule.mem_span_pair.mpr ⟨αx, βx, hxv⟩)
      (Submodule.mem_span_pair.mpr ⟨αy, βy, hyv⟩) h)
    rcases lt_or_gt_of_ne hne_l with hlt | hgt
    · left; refine ⟨?_, ?_⟩
      · have h1 : 0 < py * (ly - lx) := mul_pos hpy (sub_pos.mpr hlt)
        have h2 : lz - lx = py * (ly - lx) := by
          rw [hlz_eq]
          calc px * lx + py * ly - lx = (px + py - 1) * lx + py * (ly - lx) := by ring
            _ = py * (ly - lx) := by rw [hpxy]; ring
        linarith
      · have h1 : 0 < px * (ly - lx) := mul_pos hpx (sub_pos.mpr hlt)
        have h2 : ly - lz = px * (ly - lx) := by
          rw [hlz_eq]
          calc ly - (px * lx + py * ly) = (1 - (px + py)) * ly + px * (ly - lx) := by ring
            _ = px * (ly - lx) := by rw [hpxy]; ring
        linarith
    · right; refine ⟨?_, ?_⟩
      · have h1 : 0 < px * (lx - ly) := mul_pos hpx (sub_pos.mpr hgt)
        have h2 : lz - ly = px * (lx - ly) := by
          rw [hlz_eq]
          calc px * lx + py * ly - ly = (px + py - 1) * ly + px * (lx - ly) := by ring
            _ = px * (lx - ly) := by rw [hpxy]; ring
        linarith
      · have h1 : 0 < py * (lx - ly) := mul_pos hpy (sub_pos.mpr hgt)
        have h2 : lx - lz = py * (lx - ly) := by
          rw [hlz_eq]
          calc lx - (px * lx + py * ly) = (1 - (px + py)) * lx + py * (lx - ly) := by ring
            _ = py * (lx - ly) := by rw [hpxy]; ring
        linarith
  · intro hbet
    have hne_l : lx ≠ ly := by rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    have hne_xy : x ≠ y := fun h => hne_l (by dsimp [lx, ly]; rw [h])
    have hnonprop : ∀ t : ℝ, 0 < t → y ≠ t • x := fun t ht hyx =>
      hne_xy (root_eq_of_pos_smul cs hx hy ht hyx).symm
    have hcomb_between : ∀ (u v : S → ℝ) (lu lv : ℝ),
        u ∈ roots cs → v ∈ roots cs →
        (hLin u)⁻¹ • u = (1 - lu) • ((hLin a)⁻¹ • a) + lu • ((hLin b)⁻¹ • b) →
        (hLin v)⁻¹ • v = (1 - lv) • ((hLin a)⁻¹ • a) + lv • ((hLin b)⁻¹ • b) →
        lu < lz → lz < lv →
        ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ z = c • u + d • v := by
      intro u v lu lv hu hv hsu hsv h1 h2
      set t := (lz - lu) / (lv - lu)
      have ht0 : 0 < t := div_pos (sub_pos.mpr h1) (sub_pos.mpr (lt_trans h1 h2))
      have ht1 : 0 < 1 - t := by
        have : t < 1 := (div_lt_one (sub_pos.mpr (lt_trans h1 h2))).mpr (by linarith)
        linarith
      have hcomb_u : (hLin z)⁻¹ • z = (1 - t) • ((hLin u)⁻¹ • u) + t • ((hLin v)⁻¹ • v) := by
        rw [hsz, hsu, hsv]
        have hlv : lv - lu ≠ 0 := ne_of_gt (sub_pos.mpr (lt_trans h1 h2))
        have hA : (1 - t) * (1 - lu) + t * (1 - lv) = 1 - lz := by
          dsimp only [t]; field_simp [hlv]; ring
        have hB : (1 - t) * lu + t * lv = lz := by
          dsimp only [t]; field_simp [hlv]; ring
        ext s
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc (1 - lz) * ((hLin a)⁻¹ * a s) + lz * ((hLin b)⁻¹ * b s)
            _ = ((1 - t) * (1 - lu) + t * (1 - lv)) * ((hLin a)⁻¹ * a s) +
                ((1 - t) * lu + t * lv) * ((hLin b)⁻¹ * b s) := by rw [hA, hB]
            _ = _ := by ring
      refine ⟨(1 - t) * hLin z / hLin u, t * hLin z / hLin v,
        div_pos (mul_pos ht1 hhz) (hLin_pos hu.1),
        div_pos (mul_pos ht0 hhz) (hLin_pos hv.1), ?_⟩
      have hmul := congrArg (fun w => hLin z • w) hcomb_u
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hhz), one_smul, smul_add,
        smul_smul, smul_smul, smul_smul, smul_smul] at hmul
      conv_lhs => rw [hmul]
      congr 1
      · congr 1; field_simp [ne_of_gt (hLin_pos hu.1)]
      · congr 1; field_simp [ne_of_gt (hLin_pos hv.1)]
    refine ⟨hnonprop, ?_⟩
    rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hcomb_between x y lx ly hx hy hsx hsy h1 h2
    · obtain ⟨c, d, hc, hd, heq⟩ := hcomb_between y x ly lx hy hx hsy hsx h1 h2
      exact ⟨d, c, hd, hc, by rw [heq, add_comm]⟩
theorem refl_extreme_preserves_pos {a b p z : S → ℝ}
    (ha : a ∈ roots cs) (hb : b ∈ roots cs) (hne : a ≠ b)
    (hp : p ∈ roots cs) (hz : z ∈ roots cs)
    (hpP : p ∈ Submodule.span ℝ ({a, b} : Set (S → ℝ)))
    (hzP : z ∈ Submodule.span ℝ ({a, b} : Set (S → ℝ)))
    (hmin : ∀ y ∈ roots cs, y ∈ Submodule.span ℝ ({a, b} : Set (S → ℝ)) →
      planeCoord a b p ≤ planeCoord a b y)
    (hzp : z ≠ p) :
    titsRep cs (rootRefl cs p) z ∈ roots cs ∧
    titsRep cs (rootRefl cs p) z ∈ Submodule.span ℝ ({a, b} : Set (S → ℝ)) ∧
    titsRep cs (rootRefl cs p) z ≠ p := by
  have hP : titsRep cs (rootRefl cs p) z ∈ Submodule.span ℝ ({a, b} : Set (S → ℝ)) := by
    rw [titsRep_rootRefl cs hp]
    exact Submodule.sub_mem _ hzP (Submodule.smul_mem _ _ hpP)
  have hne_p : titsRep cs (rootRefl cs p) z ≠ p := by
    intro h
    have h1 := congrArg (titsRep cs (rootRefl cs p)) h
    rw [← Module.End.mul_apply, ← map_mul, rootRefl_mul_self cs hp, map_one,
      Module.End.one_apply, titsRep_rootRefl_self cs hp] at h1
    exact incompatible hz.1 (h1 ▸ (show IsNegVec (-p) from by simpa [IsNegVec] using hp.1))
  refine ⟨?_, hP, hne_p⟩
  rcases Double159.signs cs hz (rootRefl cs p) with hpos | hneg
  · obtain ⟨u, i, rfl⟩ := hz.2
    exact ⟨hpos, rootRefl cs p * u, i, by rw [map_mul, Module.End.mul_apply]⟩
  · exfalso
    set y := -(titsRep cs (rootRefl cs p) z)
    have hy_root : y ∈ roots cs := by
      obtain ⟨u, i, hzu⟩ := hz.2
      exact ⟨hneg, rootRefl cs p * u * cs.simple i, i, by
        simp only [y, hzu, map_mul, Module.End.mul_apply, titsRep_simple, sRefl_single_self, map_neg]⟩
    have hyP : y ∈ Submodule.span ℝ ({a, b} : Set (S → ℝ)) := Submodule.neg_mem _ hP
    have hyz_sum : y + z = (2 * bilinForm M p z) • p := by
      dsimp only [y]; rw [titsRep_rootRefl cs hp]; abel
    have h2b_pos : 0 < 2 * bilinForm M p z := by
      have h1 := congrArg hLin hyz_sum
      simp only [map_add, map_smul, smul_eq_mul] at h1
      have hhy : 0 < hLin y := hLin_pos hy_root.1
      have hhz : 0 < hLin z := hLin_pos hz.1
      have hhp : 0 < hLin p := hLin_pos hp.1
      nlinarith
    have hyz_ne : y ≠ z := by
      intro hyz
      rw [hyz] at hyz_sum
      have hz_smul : z = bilinForm M p z • p := by
        have h2 : (2 : ℝ) • z = (2 * bilinForm M p z) • p := by rw [two_smul]; exact hyz_sum
        have := congrArg (fun v => (2 : ℝ)⁻¹ • v) h2
        rw [smul_smul, smul_smul] at this
        have h2ne : (2 : ℝ) ≠ 0 := by norm_num
        field_simp [h2ne] at this
        simpa using this
      exact hzp (root_eq_of_pos_smul cs hp hz (by linarith) hz_smul)
    have hbr : StrictPosBracket y z p := by
      refine ⟨fun t ht hzy => hyz_ne (root_eq_of_pos_smul cs hy_root hz ht hzy).symm,
        (2 * bilinForm M p z)⁻¹, (2 * bilinForm M p z)⁻¹,
        inv_pos.mpr h2b_pos, inv_pos.mpr h2b_pos, ?_⟩
      rw [← smul_add, hyz_sum, smul_smul, inv_mul_cancel₀ (ne_of_gt h2b_pos), one_smul]
    have hbet := (strictPosBracket_iff_between cs ha hb hne hy_root hz hp hyP hzP hpP).mp hbr
    have hpy := hmin y hy_root hyP
    have hpz := hmin z hz hzP
    rcases hbet with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
theorem refl_extreme_reverses_order {a b p y z : S → ℝ}
    (ha : a ∈ roots cs) (hb : b ∈ roots cs) (hne : a ≠ b)
    (hp : p ∈ roots cs) (hy : y ∈ roots cs) (hz : z ∈ roots cs)
    (hpP : p ∈ Submodule.span ℝ ({a, b} : Set (S → ℝ)))
    (hyP : y ∈ Submodule.span ℝ ({a, b} : Set (S → ℝ)))
    (hzP : z ∈ Submodule.span ℝ ({a, b} : Set (S → ℝ)))
    (hmin : ∀ x ∈ roots cs, x ∈ Submodule.span ℝ ({a, b} : Set (S → ℝ)) →
      planeCoord a b p ≤ planeCoord a b x)
    (hyp : y ≠ p) (hlt : planeCoord a b y < planeCoord a b z) :
    planeCoord a b (titsRep cs (rootRefl cs p) z) <
      planeCoord a b (titsRep cs (rootRefl cs p) y) := by
  have hpy : planeCoord a b p < planeCoord a b y :=
    lt_of_le_of_ne (hmin y hy hyP) (fun h => hyp (planeCoord_inj cs ha hb hne hp hy hpP hyP h).symm)
  have hzp : z ≠ p := fun h => by subst h; linarith [hmin y hy hyP]
  have hy' := refl_extreme_preserves_pos cs ha hb hne hp hy hpP hyP hmin hyp
  have hz' := refl_extreme_preserves_pos cs ha hb hne hp hz hpP hzP hmin hzp
  have hbr : StrictPosBracket p z y :=
    (strictPosBracket_iff_between cs ha hb hne hp hz hy hpP hzP hyP).mpr (Or.inl ⟨hpy, hlt⟩)
  obtain ⟨c, d, hc, hd, heq⟩ := hbr.2
  have hact := congrArg (titsRep cs (rootRefl cs p)) heq
  rw [map_add, map_smul, map_smul, titsRep_rootRefl_self cs hp] at hact
  have hz'_eq : titsRep cs (rootRefl cs p) z =
      (c / d) • p + (1 / d) • titsRep cs (rootRefl cs p) y := by
    have hd0 : d ≠ 0 := ne_of_gt hd
    have h1 : d • titsRep cs (rootRefl cs p) z = c • p + titsRep cs (rootRefl cs p) y := by
      rw [hact, smul_neg]; abel
    calc titsRep cs (rootRefl cs p) z
        _ = d⁻¹ • (d • titsRep cs (rootRefl cs p) z) := (inv_smul_smul₀ hd0 _).symm
        _ = d⁻¹ • (c • p + titsRep cs (rootRefl cs p) y) := by rw [h1]
        _ = (c / d) • p + (1 / d) • titsRep cs (rootRefl cs p) y := by
          rw [smul_add, smul_smul, div_eq_inv_mul, one_div]
  have hbr' : StrictPosBracket p (titsRep cs (rootRefl cs p) y) (titsRep cs (rootRefl cs p) z) :=
    ⟨fun t ht h => hy'.2.2 (root_eq_of_pos_smul cs hp hy'.1 ht h),
      c / d, 1 / d, div_pos hc hd, div_pos one_pos hd, hz'_eq⟩
  have hbet' := (strictPosBracket_iff_between cs ha hb hne hp hy'.1 hz'.1 hpP hy'.2.1 hz'.2.1).mp hbr'
  have hpz' : planeCoord a b p ≤ planeCoord a b (titsRep cs (rootRefl cs p) z) :=
    hmin _ hz'.1 hz'.2.1
  rcases hbet' with ⟨_, h2⟩ | ⟨_, h2⟩
  · exact h2
  · linarith
def altProd (x y : W) : ℕ → W
  | 0 => 1
  | m + 1 => x * altProd y x m
def altRoot (p q : S → ℝ) : ℕ → S → ℝ
  | 0 => p
  | m + 1 => titsRep cs (rootRefl cs p) (altRoot q p m)
lemma altProd_mul_last {x y : W} :
    ∀ m : ℕ, altProd x y (m + 1) = altProd x y m * (if m % 2 = 0 then x else y)
  | 0 => by simp [altProd]
  | m + 1 => by
    rw [altProd, altProd_mul_last (x := y) (y := x) m, altProd, mul_assoc]
    congr 1
    by_cases h : m % 2 = 0
    · have h1 : (m + 1) % 2 ≠ 0 := by omega
      simp [h, h1]
    · have h1 : (m + 1) % 2 = 0 := by omega
      simp [h, h1]
lemma altProd_inv {x y : W} (hx : x * x = 1) (hy : y * y = 1) :
    ∀ m : ℕ, (altProd x y m)⁻¹ =
      if m % 2 = 0 then altProd y x m else altProd x y m
  | 0 => by simp [altProd]
  | m + 1 => by
    rw [altProd, mul_inv_rev, inv_eq_of_mul_eq_one_right hx, altProd_inv hy hx m]
    by_cases h : m % 2 = 0
    · have h1 : (m + 1) % 2 ≠ 0 := by omega
      simp only [h, h1, ↓reduceIte]
      have hlast := altProd_mul_last (x := x) (y := y) m
      simp only [h, ↓reduceIte] at hlast
      rw [← hlast, altProd]
    · have h1 : (m + 1) % 2 = 0 := by omega
      simp only [h, h1, ↓reduceIte]
      have hlast := altProd_mul_last (x := y) (y := x) m
      simp only [h, ↓reduceIte] at hlast
      rw [← hlast, altProd]
lemma altRoot_eq_titsRep (p q : S → ℝ) :
    ∀ j : ℕ, altRoot cs p q j =
      titsRep cs (altProd (rootRefl cs p) (rootRefl cs q) j) (if j % 2 = 0 then p else q)
  | 0 => by simp [altRoot, altProd]
  | j + 1 => by
    rw [altRoot, altRoot_eq_titsRep q p j, altProd, map_mul, Module.End.mul_apply]
    congr 1
    by_cases h : j % 2 = 0
    · have h1 : (j + 1) % 2 ≠ 0 := by omega
      simp [h, h1]
    · have h1 : (j + 1) % 2 = 0 := by omega
      simp [h, h1]
lemma rootRefl_altRoot {p q : S → ℝ} (hp : p ∈ roots cs) (hq : q ∈ roots cs) :
    ∀ j : ℕ, (∀ i ≤ j, altRoot cs p q i ∈ roots cs) →
      (∀ i < j, altRoot cs q p i ∈ roots cs) →
      rootRefl cs (altRoot cs p q j) =
        altProd (rootRefl cs p) (rootRefl cs q) (2 * j + 1) := by
  intro j
  induction j generalizing p q with
  | zero => intro _ _; simp [altRoot, altProd]
  | succ j ih =>
    intro hpos hpos'
    have hq_j : altRoot cs q p j ∈ roots cs := hpos' j (Nat.lt_succ_self j)
    have hih := ih hq hp (fun i hi => hpos' i (Nat.lt_succ_of_le hi))
      (fun i hi => hpos i (Nat.le_of_lt (Nat.lt_succ_of_lt hi)))
    have hpj1 : altRoot cs p q (j + 1) ∈ roots cs := hpos (j + 1) le_rfl
    have hconj := rootRefl_conj cs hq_j (rootRefl cs p) hpj1.1
    rw [altRoot, ← hconj, hih, rootRefl_inv cs hp]
    have h1 : altProd (rootRefl cs p) (rootRefl cs q) (2 * (j + 1) + 1) =
        altProd (rootRefl cs p) (rootRefl cs q) (2 * j + 2) * rootRefl cs p := by
      have := altProd_mul_last (x := rootRefl cs p) (y := rootRefl cs q) (2 * j + 2)
      have hmod : (2 * j + 2) % 2 = 0 := by omega
      simpa [hmod, show 2 * (j + 1) + 1 = 2 * j + 2 + 1 by omega] using this
    have h2 : altProd (rootRefl cs p) (rootRefl cs q) (2 * j + 2) =
        rootRefl cs p * altProd (rootRefl cs q) (rootRefl cs p) (2 * j + 1) := by
      rw [show 2 * j + 2 = (2 * j + 1) + 1 by omega, altProd]
    rw [h1, h2]
lemma altProd_cancel_left {x y : W} (hx : x * x = 1) (hy : y * y = 1) :
    ∀ (j k : ℕ), j < k →
      altProd x y (2 * j + 1) * altProd x y k =
        if 2 * j + 1 ≤ k then
          (if (2 * j + 1) % 2 = 0 then altProd x y (k - (2 * j + 1))
           else altProd y x (k - (2 * j + 1)))
        else
          altProd x y (2 * j + 1 - k) := by
  intro j
  induction j generalizing x y with
  | zero =>
    intro k hk
    cases k with
    | zero => omega
    | succ k' =>
      have hodd1 : (1 : ℕ) % 2 ≠ 0 := by omega
      simp only [Nat.mul_zero, Nat.zero_add, Nat.succ_le_succ_iff, Nat.zero_le, ↓reduceIte,
        hodd1, Nat.add_sub_cancel, altProd]
      rw [mul_one, ← mul_assoc, hx, one_mul]
  | succ j ih =>
    intro k hk
    cases k with
    | zero => omega
    | succ k' =>
      cases k' with
      | zero => omega
      | succ k'' =>
        have hstep1 : altProd x y (2 * (j + 1) + 1) =
            x * (altProd y x (2 * j + 1) * x) := by
          have := altProd_mul_last (x := x) (y := y) (2 * j + 2)
          have hmod : (2 * j + 2) % 2 = 0 := by omega
          rw [show 2 * (j + 1) + 1 = 2 * j + 2 + 1 by omega, this]
          simp only [hmod, ↓reduceIte]
          rw [show 2 * j + 2 = (2 * j + 1) + 1 by omega, altProd, mul_assoc]
        have hprod : altProd x y (2 * (j + 1) + 1) * altProd x y (k'' + 2) =
            x * (altProd y x (2 * j + 1) * altProd y x (k'' + 1)) := by
          rw [hstep1, show k'' + 2 = (k'' + 1) + 1 by omega, altProd]
          calc x * (altProd y x (2 * j + 1) * x) * (x * altProd y x (k'' + 1))
              _ = x * (altProd y x (2 * j + 1) * ((x * x) * altProd y x (k'' + 1))) := by group
              _ = x * (altProd y x (2 * j + 1) * altProd y x (k'' + 1)) := by rw [hx, one_mul]
        rw [hprod, ih hy hx (k'' + 1) (by omega)]
        by_cases hle : 2 * j + 1 ≤ k'' + 1
        · have hodd : (2 * j + 1) % 2 ≠ 0 := by omega
          simp only [hle, hodd, ↓reduceIte]
          by_cases hle2 : 2 * (j + 1) + 1 ≤ k'' + 2
          · have hodd2 : (2 * (j + 1) + 1) % 2 ≠ 0 := by omega
            simp only [hle2, hodd2, ↓reduceIte]
            have hlen : k'' + 1 - (2 * j + 1) = (k'' + 2 - (2 * (j + 1) + 1)) + 1 := by omega
            rw [hlen, altProd, ← mul_assoc, hx, one_mul]
          · have h0 : k'' + 1 - (2 * j + 1) = 0 := by omega
            have h1 : 2 * (j + 1) + 1 - (k'' + 2) = 1 := by omega
            simp only [hle2, ↓reduceIte, h0, h1, altProd, mul_one]
        · have hle2 : ¬ (2 * (j + 1) + 1 ≤ k'' + 2) := by omega
          simp only [hle, hle2, ↓reduceIte]
          have hlen : 2 * (j + 1) + 1 - (k'' + 2) = (2 * j + 1 - (k'' + 1)) + 1 := by omega
          rw [hlen, altProd]
lemma altProd_cancel_interior {x y : W} (hx : x * x = 1) (hy : y * y = 1)
    {j k : ℕ} (hj0 : 0 < j) (hjk : j + 1 < k) :
    ∃ m : ℕ, m + 3 ≤ k ∧
      (altProd x y (2 * j + 1) * altProd x y k = altProd x y m ∨
       altProd x y (2 * j + 1) * altProd x y k = altProd y x m) := by
  rw [altProd_cancel_left hx hy j k (by omega)]
  by_cases hle : 2 * j + 1 ≤ k
  · have hodd : (2 * j + 1) % 2 ≠ 0 := by omega
    simp only [hle, hodd, ↓reduceIte]
    exact ⟨k - (2 * j + 1), by omega, Or.inr rfl⟩
  · simp only [hle, ↓reduceIte]
    exact ⟨2 * j + 1 - k, by omega, Or.inl rfl⟩
lemma altProd_cancel_zero {x y : W} (hx : x * x = 1) (k : ℕ) (hk : 1 ≤ k) :
    altProd x y 1 * altProd x y k = altProd y x (k - 1) := by
  cases k with
  | zero => omega
  | succ k' => simp [altProd, ← mul_assoc, hx]
lemma altProd_cancel_last {x y : W} (hx : x * x = 1) (hy : y * y = 1) (k : ℕ) (hk : 1 ≤ k) :
    altProd x y (2 * (k - 1) + 1) * altProd x y k = altProd x y (k - 1) := by
  rw [altProd_cancel_left hx hy (k - 1) k (by omega)]
  by_cases hk1 : k = 1
  · subst hk1; simp [altProd]
  · have hnot : ¬ (2 * (k - 1) + 1 ≤ k) := by omega
    simp only [hnot, ↓reduceIte]
    congr 1; omega
theorem bi_invSet (w : W) : Bi StrictPosBracket (roots cs) (Hidden159.inv cs w⁻¹) := by
  refine ⟨fun _ h => h.1, ?_, ?_⟩
  · intro a b r ha hb hr hbr
    obtain ⟨c, d, hc, hd, heq⟩ := hbr.2
    refine ⟨hr, ?_⟩
    rw [heq, map_add, map_smul, map_smul]
    show IsPosVec (-(c • titsRep cs w⁻¹ a + d • titsRep cs w⁻¹ b))
    have hneg_eq : -(c • titsRep cs w⁻¹ a + d • titsRep cs w⁻¹ b) =
        c • (-(titsRep cs w⁻¹ a)) + d • (-(titsRep cs w⁻¹ b)) := by
      rw [neg_add, smul_neg, smul_neg]
    rw [hneg_eq]
    exact isPosVec_add_smul ha.2 hb.2 (le_of_lt hc) (le_of_lt hd) (Or.inl hc)
  · intro a b r ha hb hr hbr
    obtain ⟨c, d, hc, hd, heq⟩ := hbr.2
    refine ⟨hr, ?_⟩
    intro hr_inv
    have hpa : IsPosVec (titsRep cs w⁻¹ a) :=
      (Double159.signs cs ha.1 w⁻¹).resolve_right (fun hn => ha.2 ⟨ha.1, hn⟩)
    have hpb : IsPosVec (titsRep cs w⁻¹ b) :=
      (Double159.signs cs hb.1 w⁻¹).resolve_right (fun hn => hb.2 ⟨hb.1, hn⟩)
    have hpr : IsPosVec (titsRep cs w⁻¹ r) := by
      rw [heq, map_add, map_smul, map_smul]
      exact isPosVec_add_smul hpa hpb (le_of_lt hc) (le_of_lt hd) (Or.inl hc)
    exact incompatible hpr hr_inv.2
private theorem dihedral_factor_from_extreme :
    ∀ k : ℕ, 1 ≤ k →
      ∀ (a b : S → ℝ) (_ha : a ∈ roots cs) (_hb : b ∈ roots cs) (_hne : a ≠ b) (w : W),
      let P : Set (S → ℝ) := (Submodule.span ℝ ({a, b} : Set (S → ℝ)) : Set (S → ℝ))
      ∀ hfin : (Hidden159.inv cs w⁻¹ ∩ P).Finite, hfin.toFinset.card = k →
      ∀ p₀ ∈ Hidden159.inv cs w⁻¹ ∩ P,
      (∀ z ∈ roots cs, z ∈ P → planeCoord a b p₀ ≤ planeCoord a b z) →
      ∃ q : S → ℝ, q ∈ roots cs ∧ q ∈ P ∧
        (2 ≤ k → ∀ z ∈ roots cs, z ∈ P → planeCoord a b z ≤ planeCoord a b q) ∧
        ∃ u : W, Hidden159.inv cs u⁻¹ ∩ P = ∅ ∧
          w = altProd (rootRefl cs p₀) (rootRefl cs q) k * u ∧
          (∀ j < k, altRoot cs p₀ q j ∈ Hidden159.inv cs w⁻¹ ∩ P) ∧
          (∀ r ∈ Hidden159.inv cs w⁻¹ ∩ P, ∃ j < k, r = altRoot cs p₀ q j) ∧
          (∀ j : ℕ, j + 1 < k → altRoot cs q p₀ j ∈ roots cs ∩ P) ∧
          (∀ j₁ j₂ : ℕ, j₁ < j₂ → j₂ < k →
            planeCoord a b (altRoot cs p₀ q j₁) < planeCoord a b (altRoot cs p₀ q j₂)) := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _ a b ha hb hne w P hfin hcard p₀ hp₀ hmin_p₀
    cases k with
    | zero =>
      have hsing : Hidden159.inv cs w⁻¹ ∩ P = {p₀} := by
        have hsub : {p₀} ⊆ hfin.toFinset := Finset.singleton_subset_iff.mpr (hfin.mem_toFinset.mpr hp₀)
        have hEq := Finset.eq_of_subset_of_card_le hsub (by simp [hcard])
        ext x
        rw [← hfin.mem_toFinset, ← hEq, Finset.mem_singleton, Set.mem_singleton_iff]
      set u := rootRefl cs p₀ * w
      have hu_empty : Hidden159.inv cs u⁻¹ ∩ P = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hx_inv hxP
        have hxp₀ : x ≠ p₀ := by
          intro h
          have hneg := hx_inv.2
          rw [h, show u⁻¹ = w⁻¹ * rootRefl cs p₀ by simp [u, mul_inv_rev, rootRefl_inv cs hp₀.1.1],
            map_mul, Module.End.mul_apply, titsRep_rootRefl_self cs hp₀.1.1, map_neg] at hneg
          exact incompatible hp₀.1.2 hneg
        have htp_x := refl_extreme_preserves_pos cs ha hb hne hp₀.1.1 hx_inv.1 hp₀.2 hxP hmin_p₀ hxp₀
        have htp_in : titsRep cs (rootRefl cs p₀) x ∈ Hidden159.inv cs w⁻¹ ∩ P := by
          refine ⟨⟨htp_x.1, ?_⟩, htp_x.2.1⟩
          have := hx_inv.2
          rwa [show u⁻¹ = w⁻¹ * rootRefl cs p₀ by simp [u, mul_inv_rev, rootRefl_inv cs hp₀.1.1],
            map_mul, Module.End.mul_apply] at this
        rw [hsing, Set.mem_singleton_iff] at htp_in
        exact htp_x.2.2 htp_in
      refine ⟨a, ha, Submodule.subset_span (Set.mem_insert a {b}), fun h => by omega,
        u, hu_empty, ?_, ?_, ?_, ?_, ?_⟩
      · simp [altProd, u, ← mul_assoc, rootRefl_mul_self cs hp₀.1.1]
      · intro j hj; have hj0 : j = 0 := by omega
        subst hj0; simpa [altRoot] using hp₀
      · intro r hr; rw [hsing, Set.mem_singleton_iff] at hr
        exact ⟨0, by omega, by simpa [altRoot] using hr⟩
      · intro j hj; omega
      · intro j₁ j₂ h1 h2; omega
    | succ k' =>
      set tp := rootRefl cs p₀
      set w' := tp * w
      have htp_inv : tp⁻¹ = tp := rootRefl_inv cs hp₀.1.1
      have htp_sq : tp * tp = 1 := rootRefl_mul_self cs hp₀.1.1
      have hmap_I : Hidden159.inv cs w'⁻¹ ∩ P =
          titsRep cs tp '' ((Hidden159.inv cs w⁻¹ ∩ P) \ {p₀}) := by
        ext y
        constructor
        · rintro ⟨hy_inv, hyP⟩
          have hyp₀ : y ≠ p₀ := by
            intro h; subst h
            have hneg := hy_inv.2
            rw [show w'⁻¹ = w⁻¹ * tp by simp [w', mul_inv_rev, htp_inv],
              map_mul, Module.End.mul_apply, titsRep_rootRefl_self cs hp₀.1.1, map_neg] at hneg
            exact incompatible hp₀.1.2 hneg
          have hty := refl_extreme_preserves_pos cs ha hb hne hp₀.1.1 hy_inv.1 hp₀.2 hyP hmin_p₀ hyp₀
          refine ⟨titsRep cs tp y, ⟨⟨⟨hty.1, ?_⟩, hty.2.1⟩, hty.2.2⟩, ?_⟩
          · have hneg := hy_inv.2
            rwa [show w'⁻¹ = w⁻¹ * tp by simp [w', mul_inv_rev, htp_inv],
              map_mul, Module.End.mul_apply] at hneg
          · rw [← Module.End.mul_apply, ← map_mul, htp_sq, map_one, Module.End.one_apply]
        · rintro ⟨x, ⟨⟨hx_inv, hxP⟩, hxp₀⟩, rfl⟩
          have htx := refl_extreme_preserves_pos cs ha hb hne hp₀.1.1 hx_inv.1 hp₀.2 hxP hmin_p₀ hxp₀
          refine ⟨⟨htx.1, ?_⟩, htx.2.1⟩
          rw [show w'⁻¹ = w⁻¹ * tp by simp [w', mul_inv_rev, htp_inv],
            ← Module.End.mul_apply, ← map_mul, mul_assoc, htp_sq, mul_one]
          exact hx_inv.2
      have hfin' : (Hidden159.inv cs w'⁻¹ ∩ P).Finite :=
        (Double159.finite_inv cs w'⁻¹).subset Set.inter_subset_left
      have hcard' : hfin'.toFinset.card = k' + 1 := by
        have htp_inj : Function.Injective (titsRep cs tp) := fun x y hxy => by
          have := congrArg (titsRep cs tp) hxy
          simpa only [← Module.End.mul_apply, ← map_mul, htp_sq, map_one,
            Module.End.one_apply] using this
        have hset_eq : hfin'.toFinset = (hfin.toFinset.erase p₀).image (titsRep cs tp) := by
          ext y
          simp only [Set.Finite.mem_toFinset, Finset.mem_image, Finset.mem_erase]
          rw [hmap_I]
          simp only [Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
          exact ⟨fun ⟨x, ⟨hx, hne_x⟩, h⟩ => ⟨x, ⟨hne_x, hx⟩, h⟩,
                 fun ⟨x, ⟨hne_x, hx⟩, h⟩ => ⟨x, ⟨hx, hne_x⟩, h⟩⟩
        rw [hset_eq, Finset.card_image_of_injective _ htp_inj,
          Finset.card_erase_of_mem (hfin.mem_toFinset.mpr hp₀), hcard]
        omega
      have hne_er : (hfin.toFinset.erase p₀).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem (hfin.mem_toFinset.mpr hp₀), hcard]
        omega
      obtain ⟨r₁, hr₁_mem, hr₁_le⟩ :=
        Finset.exists_min_image (hfin.toFinset.erase p₀) (planeCoord a b) hne_er
      have hr₁_ne : r₁ ≠ p₀ := (Finset.mem_erase.mp hr₁_mem).1
      have hr₁_I : r₁ ∈ Hidden159.inv cs w⁻¹ ∩ P := hfin.mem_toFinset.mp (Finset.mem_erase.mp hr₁_mem).2
      set q₀ := titsRep cs tp r₁
      have hq₀_props := refl_extreme_preserves_pos cs ha hb hne hp₀.1.1 hr₁_I.1.1 hp₀.2 hr₁_I.2 hmin_p₀ hr₁_ne
      have hq₀_I' : q₀ ∈ Hidden159.inv cs w'⁻¹ ∩ P := by
        rw [hmap_I]; exact ⟨r₁, ⟨hr₁_I, hr₁_ne⟩, rfl⟩
      have hmax_q₀ : ∀ z ∈ roots cs, z ∈ P → planeCoord a b z ≤ planeCoord a b q₀ := by
        intro z hz hzP
        by_contra hlt
        have hqz : planeCoord a b q₀ < planeCoord a b z := lt_of_not_ge hlt
        have hzp₀ : z ≠ p₀ := by
          intro h; subst h; linarith [hmin_p₀ q₀ hq₀_props.1 hq₀_props.2.1]
        have htz := refl_extreme_preserves_pos cs ha hb hne hp₀.1.1 hz hp₀.2 hzP hmin_p₀ hzp₀
        have hrev := refl_extreme_reverses_order cs ha hb hne hp₀.1.1 hq₀_props.1 hz
          hp₀.2 hq₀_props.2.1 hzP hmin_p₀ hq₀_props.2.2 hqz
        have htp_q₀ : titsRep cs tp q₀ = r₁ := by
          dsimp only [q₀]; rw [← Module.End.mul_apply, ← map_mul, htp_sq, map_one, Module.End.one_apply]
        rw [htp_q₀] at hrev
        have hp_lt_tz : planeCoord a b p₀ < planeCoord a b (titsRep cs tp z) :=
          lt_of_le_of_ne (hmin_p₀ _ htz.1 htz.2.1)
            (fun h => htz.2.2 (planeCoord_inj cs ha hb hne hp₀.1.1 htz.1 hp₀.2 htz.2.1 h).symm)
        have hbr_z : StrictPosBracket p₀ r₁ (titsRep cs tp z) :=
          (strictPosBracket_iff_between cs ha hb hne hp₀.1.1 hr₁_I.1.1 htz.1
            hp₀.2 hr₁_I.2 htz.2.1).mpr (Or.inl ⟨hp_lt_tz, hrev⟩)
        have htz_in : titsRep cs tp z ∈ Hidden159.inv cs w⁻¹ :=
          (bi_invSet cs w).2.1 hp₀.1 hr₁_I.1 htz.1 hbr_z
        have htz_er : titsRep cs tp z ∈ hfin.toFinset.erase p₀ :=
          Finset.mem_erase.mpr ⟨htz.2.2, hfin.mem_toFinset.mpr ⟨htz_in, htz.2.1⟩⟩
        linarith [hr₁_le _ htz_er]
      have hP_swap : (Submodule.span ℝ ({b, a} : Set (S → ℝ)) : Set (S → ℝ)) = P := by
        dsimp only [P]; rw [Set.pair_comm]
      have hfin'_sw : (Hidden159.inv cs w'⁻¹ ∩ (Submodule.span ℝ ({b, a} : Set (S → ℝ)) : Set (S → ℝ))).Finite := by
        rwa [hP_swap]
      have hcard'_sw : hfin'_sw.toFinset.card = k' + 1 := by
        convert hcard' using 2; ext x; simp [hP_swap]
      have hmin_q₀_sw : ∀ z ∈ roots cs, z ∈ (Submodule.span ℝ ({b, a} : Set (S → ℝ)) : Set (S → ℝ)) →
          planeCoord b a q₀ ≤ planeCoord b a z := by
        intro z hz hzP
        have hzP' : z ∈ P := hP_swap ▸ hzP
        rw [planeCoord_swap cs ha hb hne hq₀_props.1 hq₀_props.2.1,
            planeCoord_swap cs ha hb hne hz hzP']
        linarith [hmax_q₀ z hz hzP']
      obtain ⟨p', hp'_root, hp'_Psw, hp'_max_sw, u, hu_empty_sw, hw'_eq,
        halt'_in, halt'_surj, halt'_op, halt'_ord⟩ :=
        ih (by omega) b a hb ha hne.symm w' hfin'_sw hcard'_sw q₀ (hP_swap.symm ▸ hq₀_I') hmin_q₀_sw
      have hu_empty : Hidden159.inv cs u⁻¹ ∩ P = ∅ := hP_swap ▸ hu_empty_sw
      have hreplace : w' = altProd (rootRefl cs q₀) (rootRefl cs p₀) (k' + 1) * u ∧
          (∀ j < k' + 1, altRoot cs q₀ p₀ j ∈ Hidden159.inv cs w'⁻¹ ∩ P) ∧
          (∀ r ∈ Hidden159.inv cs w'⁻¹ ∩ P, ∃ j < k' + 1, r = altRoot cs q₀ p₀ j) ∧
          (∀ j : ℕ, j + 1 < k' + 1 → altRoot cs p₀ q₀ j ∈ roots cs ∩ P) ∧
          (∀ j₁ j₂ : ℕ, j₁ < j₂ → j₂ < k' + 1 →
            planeCoord a b (altRoot cs q₀ p₀ j₂) < planeCoord a b (altRoot cs q₀ p₀ j₁)) := by
        cases k' with
        | zero =>
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · simpa [altProd] using hw'_eq
          · intro j hj; have hj0 : j = 0 := by omega
            subst hj0; simpa [altRoot] using hq₀_I'
          · intro r hr
            obtain ⟨j, hj, hrj⟩ := halt'_surj r (hP_swap.symm ▸ hr)
            have hj0 : j = 0 := by omega
            subst hj0; exact ⟨0, by omega, by simpa [altRoot] using hrj⟩
          · intro j hj; omega
          · intro j₁ j₂ h1 h2; omega
        | succ k'' =>
          have hp'_P : p' ∈ P := hP_swap ▸ hp'_Psw
          have hp'_eq_p₀ : p' = p₀ := by
            have h1 := hp'_max_sw (by omega) p₀ hp₀.1.1 (hP_swap.symm ▸ hp₀.2)
            rw [planeCoord_swap cs ha hb hne hp₀.1.1 hp₀.2,
                planeCoord_swap cs ha hb hne hp'_root hp'_P] at h1
            have h2 := hmin_p₀ p' hp'_root hp'_P
            exact planeCoord_inj cs ha hb hne hp'_root hp₀.1.1 hp'_P hp₀.2 (by linarith)
          subst hp'_eq_p₀
          refine ⟨hw'_eq,
            fun j hj => hP_swap ▸ halt'_in j hj,
            fun r hr => halt'_surj r (hP_swap.symm ▸ hr),
            fun j hj => hP_swap ▸ halt'_op j hj,
            ?_⟩
          intro j₁ j₂ h1 h2
          have hj₁_in := hP_swap ▸ halt'_in j₁ (lt_trans h1 h2)
          have hj₂_in := hP_swap ▸ halt'_in j₂ h2
          have hord := halt'_ord j₁ j₂ h1 h2
          rw [planeCoord_swap cs ha hb hne hj₁_in.1.1 hj₁_in.2,
              planeCoord_swap cs ha hb hne hj₂_in.1.1 hj₂_in.2] at hord
          linarith
      obtain ⟨hw'_eq', halt'_in', halt'_surj', _, halt'_ord'⟩ := hreplace
      refine ⟨q₀, hq₀_props.1, hq₀_props.2.1, fun _ => hmax_q₀, u, hu_empty, ?_, ?_, ?_, ?_, ?_⟩
      ·
        calc w = tp * w' := by simp [w', ← mul_assoc, htp_sq]
          _ = tp * (altProd (rootRefl cs q₀) tp (k' + 1) * u) := by rw [hw'_eq']
          _ = altProd tp (rootRefl cs q₀) (k' + 2) * u := by rw [← mul_assoc]; rfl
      ·
        intro j hj
        cases j with
        | zero => simpa [altRoot] using hp₀
        | succ j' =>
          have hmem' := halt'_in' j' (by omega)
          rw [hmap_I] at hmem'
          obtain ⟨x, ⟨hx_I, _⟩, hx_eq⟩ := hmem'
          have hxeq : altRoot cs p₀ q₀ (j' + 1) = x := by
            rw [altRoot, ← hx_eq, ← Module.End.mul_apply, ← map_mul, htp_sq, map_one,
              Module.End.one_apply]
          exact hxeq ▸ hx_I
      ·
        intro r hr
        by_cases hrp : r = p₀
        · exact ⟨0, by omega, by simpa [altRoot] using hrp⟩
        · have htr : titsRep cs tp r ∈ Hidden159.inv cs w'⁻¹ ∩ P := by
            rw [hmap_I]; exact ⟨r, ⟨hr, hrp⟩, rfl⟩
          obtain ⟨j', hj', heq'⟩ := halt'_surj' _ htr
          refine ⟨j' + 1, by omega, ?_⟩
          rw [altRoot, ← heq', ← Module.End.mul_apply, ← map_mul, htp_sq, map_one,
            Module.End.one_apply]
      ·
        intro j hj
        have hmem := halt'_in' j (by omega)
        exact ⟨hmem.1.1, hmem.2⟩
      ·
        intro j₁ j₂ h1 h2
        cases j₁ with
        | zero =>
          cases j₂ with
          | zero => omega
          | succ j₂' =>
            have hj₂_in : altRoot cs p₀ q₀ (j₂' + 1) ∈ Hidden159.inv cs w⁻¹ ∩ P := by
              have hm := halt'_in' j₂' (by omega)
              rw [hmap_I] at hm
              obtain ⟨x, ⟨hxI, _⟩, hxe⟩ := hm
              have : altRoot cs p₀ q₀ (j₂' + 1) = x := by
                rw [altRoot, ← hxe, ← Module.End.mul_apply, ← map_mul, htp_sq, map_one,
                  Module.End.one_apply]
              exact this ▸ hxI
            have hne_j₂ : altRoot cs p₀ q₀ (j₂' + 1) ≠ p₀ := by
              have hm := halt'_in' j₂' (by omega)
              rw [hmap_I] at hm
              obtain ⟨x, ⟨_, hne_x⟩, hxe⟩ := hm
              have : altRoot cs p₀ q₀ (j₂' + 1) = x := by
                rw [altRoot, ← hxe, ← Module.End.mul_apply, ← map_mul, htp_sq, map_one,
                  Module.End.one_apply]
              exact this ▸ hne_x
            rw [altRoot]
            exact lt_of_le_of_ne (hmin_p₀ _ hj₂_in.1.1 hj₂_in.2)
              (fun h => hne_j₂ (planeCoord_inj cs ha hb hne hp₀.1.1 hj₂_in.1.1 hp₀.2 hj₂_in.2 h).symm)
        | succ j₁' =>
          cases j₂ with
          | zero => omega
          | succ j₂' =>
            have hm₁ := halt'_in' j₁' (by omega)
            have hm₂ := halt'_in' j₂' (by omega)
            have hord' := halt'_ord' j₁' j₂' (by omega) (by omega)
            have hne₂ : altRoot cs q₀ p₀ j₂' ≠ p₀ := by
              rw [hmap_I] at hm₂
              obtain ⟨x, ⟨hxI, hne_x⟩, hxe⟩ := hm₂
              exact hxe ▸ (refl_extreme_preserves_pos cs ha hb hne hp₀.1.1 hxI.1.1 hp₀.2 hxI.2 hmin_p₀ hne_x).2.2
            exact refl_extreme_reverses_order cs ha hb hne hp₀.1.1 hm₂.1.1 hm₁.1.1
              hp₀.2 hm₂.2 hm₁.2 hmin_p₀ hne₂ hord'
private theorem length_altProd_strict_mono {p q : S → ℝ} {u : W} {P : Set (S → ℝ)} {k : ℕ}
    (hp : p ∈ roots cs) (hq : q ∈ roots cs) (hpP : p ∈ P) (hqP : q ∈ P)
    (hu_empty : Hidden159.inv cs u⁻¹ ∩ P = ∅)
    (hp_roots : ∀ j < k, altRoot cs p q j ∈ roots cs ∩ P)
    (hq_roots : ∀ j : ℕ, j + 1 < k → altRoot cs q p j ∈ roots cs ∩ P) :
    ∀ n : ℕ, n < k → ∀ m : ℕ, m < n →
      cs.length (altProd (rootRefl cs p) (rootRefl cs q) m * u) <
        cs.length (altProd (rootRefl cs p) (rootRefl cs q) n * u) ∧
      cs.length (altProd (rootRefl cs q) (rootRefl cs p) m * u) <
        cs.length (altProd (rootRefl cs p) (rootRefl cs q) n * u) ∧
      cs.length (altProd (rootRefl cs p) (rootRefl cs q) m * u) <
        cs.length (altProd (rootRefl cs q) (rootRefl cs p) n * u) ∧
      cs.length (altProd (rootRefl cs q) (rootRefl cs p) m * u) <
        cs.length (altProd (rootRefl cs q) (rootRefl cs p) n * u) := by
  set tp := rootRefl cs p
  set tq := rootRefl cs q
  have htp_sq : tp * tp = 1 := rootRefl_mul_self cs hp
  have htq_sq : tq * tq = 1 := rootRefl_mul_self cs hq
  have hu_pos : ∀ x : S → ℝ, x ∈ roots cs → x ∈ P → IsPosVec (titsRep cs u⁻¹ x) := by
    intro x hx hxP
    rcases Double159.signs cs hx u⁻¹ with hpos | hneg
    · exact hpos
    · exfalso
      have hmem : x ∈ Hidden159.inv cs u⁻¹ ∩ P := ⟨⟨hx, hneg⟩, hxP⟩
      rw [hu_empty] at hmem; exact hmem
  have hstep_pq_left : ∀ s : ℕ, 1 ≤ s → s < k →
      cs.length (altProd tq tp (s - 1) * u) < cs.length (altProd tp tq s * u) := by
    intro s hs1 hsk
    have hinv_p : p ∈ Hidden159.inv cs (altProd tp tq s * u)⁻¹ := by
      refine ⟨hp, ?_⟩
      cases s with
      | zero => omega
      | succ s' =>
        have h1 : (altProd tp tq (s' + 1) * u)⁻¹ = u⁻¹ * (altProd tq tp s')⁻¹ * tp := by
          rw [altProd, mul_inv_rev, mul_inv_rev, rootRefl_inv cs hp, mul_assoc]
        rw [h1, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
          titsRep_rootRefl_self cs hp, map_neg, map_neg]
        show IsPosVec (-( -(titsRep cs u⁻¹ (titsRep cs (altProd tq tp s')⁻¹ p))))
        rw [neg_neg]
        rw [altProd_inv htq_sq htp_sq s']
        by_cases hev : s' % 2 = 0
        · simp only [hev, ↓reduceIte]
          have heq : titsRep cs (altProd tp tq s') p = altRoot cs p q s' := by
            rw [altRoot_eq_titsRep cs p q s']; simp [hev, tp, tq]
          rw [heq]
          have hmem := hp_roots s' (by omega)
          exact hu_pos _ hmem.1 hmem.2
        · simp only [hev, ↓reduceIte]
          have heq : titsRep cs (altProd tq tp s') p = altRoot cs q p s' := by
            rw [altRoot_eq_titsRep cs q p s']; simp [hev, tp, tq]
          rw [heq]
          have hmem := hq_roots s' (by omega)
          exact hu_pos _ hmem.1 hmem.2
    have hlt := length_rootRefl_mul_lt cs hinv_p
    have hcancel : tp * (altProd tp tq s * u) = altProd tq tp (s - 1) * u := by
      rw [← mul_assoc]
      congr 1
      have := altProd_cancel_zero (x := tp) (y := tq) htp_sq s hs1
      simpa [altProd] using this
    rwa [hcancel] at hlt
  have hstep_qp_left : ∀ s : ℕ, 1 ≤ s → s < k →
      cs.length (altProd tp tq (s - 1) * u) < cs.length (altProd tq tp s * u) := by
    intro s hs1 hsk
    have hinv_q : q ∈ Hidden159.inv cs (altProd tq tp s * u)⁻¹ := by
      refine ⟨hq, ?_⟩
      cases s with
      | zero => omega
      | succ s' =>
        have h1 : (altProd tq tp (s' + 1) * u)⁻¹ = u⁻¹ * (altProd tp tq s')⁻¹ * tq := by
          rw [altProd, mul_inv_rev, mul_inv_rev, rootRefl_inv cs hq, mul_assoc]
        rw [h1, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
          titsRep_rootRefl_self cs hq, map_neg, map_neg]
        show IsPosVec (-(-(titsRep cs u⁻¹ (titsRep cs (altProd tp tq s')⁻¹ q))))
        rw [neg_neg]
        rw [altProd_inv htp_sq htq_sq s']
        by_cases hev : s' % 2 = 0
        · simp only [hev, ↓reduceIte]
          have heq : titsRep cs (altProd tq tp s') q = altRoot cs q p s' := by
            rw [altRoot_eq_titsRep cs q p s']; simp [hev, tp, tq]
          rw [heq]
          have hmem := hq_roots s' (by omega)
          exact hu_pos _ hmem.1 hmem.2
        · simp only [hev, ↓reduceIte]
          have heq : titsRep cs (altProd tp tq s') q = altRoot cs p q s' := by
            rw [altRoot_eq_titsRep cs p q s']; simp [hev, tp, tq]
          rw [heq]
          have hmem := hp_roots s' (by omega)
          exact hu_pos _ hmem.1 hmem.2
    have hlt := length_rootRefl_mul_lt cs hinv_q
    have hcancel : tq * (altProd tq tp s * u) = altProd tp tq (s - 1) * u := by
      rw [← mul_assoc]
      congr 1
      have := altProd_cancel_zero (x := tq) (y := tp) htq_sq s hs1
      simpa [altProd] using this
    rwa [hcancel] at hlt
  have hstep_pq_right : ∀ s : ℕ, 1 ≤ s → s < k →
      cs.length (altProd tp tq (s - 1) * u) < cs.length (altProd tp tq s * u) := by
    intro s hs1 hsk
    set rlast := altRoot cs p q (s - 1)
    have hrl_mem := hp_roots (s - 1) (by omega)
    have hrl_refl : rootRefl cs rlast = altProd tp tq (2 * (s - 1) + 1) :=
      rootRefl_altRoot cs hp hq (s - 1) (fun i hi => (hp_roots i (by omega)).1)
        (fun i hi => (hq_roots i (by omega)).1)
    have hrl_inv : rlast ∈ Hidden159.inv cs (altProd tp tq s * u)⁻¹ := by
      refine ⟨hrl_mem.1, ?_⟩
      have hmul_eq : altProd tp tq s = rootRefl cs rlast * altProd tp tq (s - 1) := by
        have h1 := altProd_cancel_last htp_sq htq_sq s hs1
        rw [← hrl_refl] at h1
        calc altProd tp tq s = (rootRefl cs rlast * rootRefl cs rlast) * altProd tp tq s := by
              rw [rootRefl_mul_self cs hrl_mem.1, one_mul]
          _ = rootRefl cs rlast * (rootRefl cs rlast * altProd tp tq s) := by group
          _ = rootRefl cs rlast * altProd tp tq (s - 1) := by rw [h1]
      have h2 : (altProd tp tq s * u)⁻¹ = u⁻¹ * (altProd tp tq (s - 1))⁻¹ * rootRefl cs rlast := by
        rw [hmul_eq, mul_assoc, mul_inv_rev, mul_inv_rev, rootRefl_inv cs hrl_mem.1, mul_assoc]
      rw [h2, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
        titsRep_rootRefl_self cs hrl_mem.1, map_neg, map_neg]
      show IsPosVec (-(-(titsRep cs u⁻¹ (titsRep cs (altProd tp tq (s - 1))⁻¹ rlast))))
      rw [neg_neg]
      have h3 : titsRep cs (altProd tp tq (s - 1))⁻¹ rlast =
          if (s - 1) % 2 = 0 then p else q := by
        dsimp only [rlast]
        rw [altRoot_eq_titsRep cs p q (s - 1), ← Module.End.mul_apply, ← map_mul,
          inv_mul_cancel, map_one, Module.End.one_apply]
      rw [h3]
      split_ifs
      · exact hu_pos p hp hpP
      · exact hu_pos q hq hqP
    have hlt := length_rootRefl_mul_lt cs hrl_inv
    have hcancel : rootRefl cs rlast * (altProd tp tq s * u) = altProd tp tq (s - 1) * u := by
      rw [← mul_assoc, hrl_refl, altProd_cancel_last htp_sq htq_sq s hs1]
    rwa [hcancel] at hlt
  have hstep_qp_right : ∀ s : ℕ, 1 ≤ s → s < k →
      cs.length (altProd tq tp (s - 1) * u) < cs.length (altProd tq tp s * u) := by
    intro s hs1 hsk
    set rlast := altRoot cs q p (s - 1)
    have hrl_mem := hq_roots (s - 1) (by omega)
    have hrl_refl : rootRefl cs rlast = altProd tq tp (2 * (s - 1) + 1) :=
      rootRefl_altRoot cs hq hp (s - 1) (fun i hi => (hq_roots i (by omega)).1)
        (fun i hi => (hp_roots i (by omega)).1)
    have hrl_inv : rlast ∈ Hidden159.inv cs (altProd tq tp s * u)⁻¹ := by
      refine ⟨hrl_mem.1, ?_⟩
      have hmul_eq : altProd tq tp s = rootRefl cs rlast * altProd tq tp (s - 1) := by
        have h1 := altProd_cancel_last htq_sq htp_sq s hs1
        rw [← hrl_refl] at h1
        calc altProd tq tp s = (rootRefl cs rlast * rootRefl cs rlast) * altProd tq tp s := by
              rw [rootRefl_mul_self cs hrl_mem.1, one_mul]
          _ = rootRefl cs rlast * (rootRefl cs rlast * altProd tq tp s) := by group
          _ = rootRefl cs rlast * altProd tq tp (s - 1) := by rw [h1]
      have h2 : (altProd tq tp s * u)⁻¹ = u⁻¹ * (altProd tq tp (s - 1))⁻¹ * rootRefl cs rlast := by
        rw [hmul_eq, mul_assoc, mul_inv_rev, mul_inv_rev, rootRefl_inv cs hrl_mem.1, mul_assoc]
      rw [h2, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
        titsRep_rootRefl_self cs hrl_mem.1, map_neg, map_neg]
      show IsPosVec (-(-(titsRep cs u⁻¹ (titsRep cs (altProd tq tp (s - 1))⁻¹ rlast))))
      rw [neg_neg]
      have h3 : titsRep cs (altProd tq tp (s - 1))⁻¹ rlast =
          if (s - 1) % 2 = 0 then q else p := by
        dsimp only [rlast]
        rw [altRoot_eq_titsRep cs q p (s - 1), ← Module.End.mul_apply, ← map_mul,
          inv_mul_cancel, map_one, Module.End.one_apply]
      rw [h3]
      split_ifs
      · exact hu_pos q hq hqP
      · exact hu_pos p hp hpP
    have hlt := length_rootRefl_mul_lt cs hrl_inv
    have hcancel : rootRefl cs rlast * (altProd tq tp s * u) = altProd tq tp (s - 1) * u := by
      rw [← mul_assoc, hrl_refl, altProd_cancel_last htq_sq htp_sq s hs1]
    rwa [hcancel] at hlt
  intro n
  induction n with
  | zero => intro _ m hm; omega
  | succ n' ih =>
    intro hnk m hm
    by_cases hmn : m = n'
    · subst hmn
      exact ⟨hstep_pq_right (m + 1) (by omega) hnk,
             hstep_pq_left (m + 1) (by omega) hnk,
             hstep_qp_left (m + 1) (by omega) hnk,
             hstep_qp_right (m + 1) (by omega) hnk⟩
    · have hmn' : m < n' := by omega
      obtain ⟨h1, h2, h3, h4⟩ := ih (by omega) m hmn'
      exact ⟨lt_trans h1 (hstep_pq_right (n' + 1) (by omega) hnk),
             lt_trans h2 (hstep_pq_right (n' + 1) (by omega) hnk),
             lt_trans h1 (hstep_qp_left (n' + 1) (by omega) hnk),
             lt_trans h2 (hstep_qp_left (n' + 1) (by omega) hnk)⟩
theorem dihedral_interior_length_lt {w : W} {a b r : S → ℝ}
    (ha : a ∈ Hidden159.inv cs w⁻¹) (hb : b ∈ Hidden159.inv cs w⁻¹) (hr : r ∈ Hidden159.inv cs w⁻¹)
    (hbr : StrictPosBracket a b r) :
    ∃ a' ∈ Hidden159.inv cs w⁻¹, ∃ b' ∈ Hidden159.inv cs w⁻¹,
      StrictPosBracket a' b' r ∧
      cs.length (rootRefl cs r * w) < cs.length (rootRefl cs a' * w) ∧
      cs.length (rootRefl cs r * w) < cs.length (rootRefl cs b' * w) := by
  have hne : a ≠ b := fun h => (h ▸ hbr).diag
  set P : Set (S → ℝ) := (Submodule.span ℝ ({a, b} : Set (S → ℝ)) : Set (S → ℝ))
  have haP : a ∈ P := Submodule.subset_span (Set.mem_insert a {b})
  have hbP : b ∈ P := Submodule.subset_span (Set.mem_insert_of_mem a (Set.mem_singleton b))
  have hrP : r ∈ P := by
    obtain ⟨c, d, _, _, heq⟩ := hbr.2
    rw [heq]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ haP) (Submodule.smul_mem _ _ hbP)
  have hfin : (Hidden159.inv cs w⁻¹ ∩ P).Finite :=
    (Double159.finite_inv cs w⁻¹).subset Set.inter_subset_left
  set k := hfin.toFinset.card
  have har : a ≠ r := fun h =>
    StrictPosBracket.no_end (φ := hLin) (hLin_pos ha.1.1) (hLin_pos hb.1.1) (h ▸ hbr)
  have hbr_ne : b ≠ r := fun h =>
    StrictPosBracket.no_end (φ := hLin) (hLin_pos hb.1.1) (hLin_pos ha.1.1) (h ▸ hbr.symm)
  have hk3 : 3 ≤ k := by
    have hsub : ({a, b, r} : Finset (S → ℝ)) ⊆ hfin.toFinset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [hfin.mem_toFinset]
      rcases hx with rfl | rfl | rfl
      · exact ⟨ha, haP⟩
      · exact ⟨hb, hbP⟩
      · exact ⟨hr, hrP⟩
    have hcard3 : ({a, b, r} : Finset (S → ℝ)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hbr_ne]
      · simp [hne, har]
    exact hcard3 ▸ Finset.card_le_card hsub
  have hne_I : hfin.toFinset.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨rmin, hrmin_mem, hrmin_le⟩ :=
    Finset.exists_min_image hfin.toFinset (planeCoord a b) hne_I
  obtain ⟨rmax, hrmax_mem, hrmax_ge⟩ :=
    Finset.exists_max_image hfin.toFinset (planeCoord a b) hne_I
  have hrmin_I : rmin ∈ Hidden159.inv cs w⁻¹ ∩ P := hfin.mem_toFinset.mp hrmin_mem
  have hrmax_I : rmax ∈ Hidden159.inv cs w⁻¹ ∩ P := hfin.mem_toFinset.mp hrmax_mem
  have hextr : (∀ z ∈ roots cs, z ∈ P → planeCoord a b rmin ≤ planeCoord a b z) ∨
      (∀ z ∈ roots cs, z ∈ P → planeCoord a b z ≤ planeCoord a b rmax) := by
    by_contra hboth
    have h1 : ∃ z₁ ∈ roots cs, z₁ ∈ P ∧ planeCoord a b z₁ < planeCoord a b rmin := by
      by_contra h; apply hboth; left; intro z hz hzP
      exact le_of_not_gt fun hlt => h ⟨z, hz, hzP, hlt⟩
    have h2 : ∃ z₂ ∈ roots cs, z₂ ∈ P ∧ planeCoord a b rmax < planeCoord a b z₂ := by
      by_contra h; apply hboth; right; intro z hz hzP
      exact le_of_not_gt fun hlt => h ⟨z, hz, hzP, hlt⟩
    obtain ⟨z₁, hz₁, hz₁P, hlt₁⟩ := h1
    obtain ⟨z₂, hz₂, hz₂P, hlt₂⟩ := h2
    have hnot₁ : z₁ ∉ Hidden159.inv cs w⁻¹ := fun hm =>
      not_lt_of_ge (hrmin_le z₁ (hfin.mem_toFinset.mpr ⟨hm, hz₁P⟩)) hlt₁
    have hnot₂ : z₂ ∉ Hidden159.inv cs w⁻¹ := fun hm =>
      not_lt_of_ge (hrmax_ge z₂ (hfin.mem_toFinset.mpr ⟨hm, hz₂P⟩)) hlt₂
    have hle_mm : planeCoord a b rmin ≤ planeCoord a b rmax := hrmin_le rmax hrmax_mem
    have hbr_m : StrictPosBracket z₁ z₂ rmin :=
      (strictPosBracket_iff_between cs ha.1 hb.1 hne hz₁ hz₂ hrmin_I.1.1 hz₁P hz₂P hrmin_I.2).mpr
        (Or.inl ⟨hlt₁, lt_of_le_of_lt hle_mm hlt₂⟩)
    exact ((bi_invSet cs w).2.2 ⟨hz₁, hnot₁⟩ ⟨hz₂, hnot₂⟩ hrmin_I.1.1 hbr_m).2 hrmin_I.1
  have horient : ∃ a₁ b₁ p₀ : S → ℝ, a₁ ∈ roots cs ∧ b₁ ∈ roots cs ∧ a₁ ≠ b₁ ∧
      (Submodule.span ℝ ({a₁, b₁} : Set (S → ℝ)) : Set (S → ℝ)) = P ∧
      p₀ ∈ Hidden159.inv cs w⁻¹ ∩ P ∧
      (∀ z ∈ roots cs, z ∈ P → planeCoord a₁ b₁ p₀ ≤ planeCoord a₁ b₁ z) := by
    rcases hextr with hmin_ext | hmax_ext
    · exact ⟨a, b, rmin, ha.1, hb.1, hne, rfl, hrmin_I, hmin_ext⟩
    · refine ⟨b, a, rmax, hb.1, ha.1, hne.symm, by dsimp only [P]; rw [Set.pair_comm], hrmax_I, ?_⟩
      intro z hz hzP
      rw [planeCoord_swap cs ha.1 hb.1 hne hrmax_I.1.1 hrmax_I.2,
          planeCoord_swap cs ha.1 hb.1 hne hz hzP]
      linarith [hmax_ext z hz hzP]
  obtain ⟨a₁, b₁, p₀, ha₁, hb₁, hne₁, hP₁, hp₀, hmin_p₀⟩ := horient
  have hfin₁ : (Hidden159.inv cs w⁻¹ ∩ (Submodule.span ℝ ({a₁, b₁} : Set (S → ℝ)) : Set (S → ℝ))).Finite := by
    rwa [hP₁]
  have hcard₁ : hfin₁.toFinset.card = k := by
    dsimp only [k]; congr 1; ext x; simp [hP₁]
  obtain ⟨q₀, hq₀_root, hq₀_P₁, _, u, hu_empty₁, hw_eq, halt_in₁, halt_surj₁, halt_op₁, halt_ord₁⟩ :=
    dihedral_factor_from_extreme cs k (by omega) a₁ b₁ ha₁ hb₁ hne₁ w hfin₁ hcard₁
      p₀ (hP₁.symm ▸ hp₀) (fun z hz hzP => hmin_p₀ z hz (hP₁ ▸ hzP))
  obtain ⟨ja, hja, ha_eq⟩ := halt_surj₁ a (hP₁.symm ▸ ⟨ha, haP⟩)
  obtain ⟨jb, hjb, hb_eq⟩ := halt_surj₁ b (hP₁.symm ▸ ⟨hb, hbP⟩)
  obtain ⟨jr, hjr, hr_eq⟩ := halt_surj₁ r (hP₁.symm ▸ ⟨hr, hrP⟩)
  have haP₁ : a ∈ Submodule.span ℝ ({a₁, b₁} : Set (S → ℝ)) := by
    change a ∈ (Submodule.span ℝ ({a₁, b₁} : Set (S → ℝ)) : Set (S → ℝ)); rwa [hP₁]
  have hbP₁ : b ∈ Submodule.span ℝ ({a₁, b₁} : Set (S → ℝ)) := by
    change b ∈ (Submodule.span ℝ ({a₁, b₁} : Set (S → ℝ)) : Set (S → ℝ)); rwa [hP₁]
  have hrP₁ : r ∈ Submodule.span ℝ ({a₁, b₁} : Set (S → ℝ)) := by
    change r ∈ (Submodule.span ℝ ({a₁, b₁} : Set (S → ℝ)) : Set (S → ℝ)); rwa [hP₁]
  have hbet_r := (strictPosBracket_iff_between cs ha₁ hb₁ hne₁ ha.1 hb.1 hr.1 haP₁ hbP₁ hrP₁).mp hbr
  have hjr0 : 0 < jr := by
    by_contra h0
    have hjr_eq : jr = 0 := by omega
    subst hjr_eq
    have hle_a : planeCoord a₁ b₁ r ≤ planeCoord a₁ b₁ a := by
      rw [hr_eq, ha_eq]
      by_cases h0a : ja = 0
      · subst h0a; exact le_rfl
      · exact le_of_lt (halt_ord₁ 0 ja (by omega) hja)
    have hle_b : planeCoord a₁ b₁ r ≤ planeCoord a₁ b₁ b := by
      rw [hr_eq, hb_eq]
      by_cases h0b : jb = 0
      · subst h0b; exact le_rfl
      · exact le_of_lt (halt_ord₁ 0 jb (by omega) hjb)
    rcases hbet_r with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  have hjrk : jr + 1 < k := by
    by_contra htop
    have hjr_eq : jr = k - 1 := by omega
    subst hjr_eq
    have hge_a : planeCoord a₁ b₁ a ≤ planeCoord a₁ b₁ r := by
      rw [hr_eq, ha_eq]
      by_cases hka : ja = k - 1
      · subst hka; exact le_rfl
      · exact le_of_lt (halt_ord₁ ja (k - 1) (by omega) (by omega))
    have hge_b : planeCoord a₁ b₁ b ≤ planeCoord a₁ b₁ r := by
      rw [hr_eq, hb_eq]
      by_cases hkb : jb = k - 1
      · subst hkb; exact le_rfl
      · exact le_of_lt (halt_ord₁ jb (k - 1) (by omega) (by omega))
    rcases hbet_r with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
  set a' := altRoot cs p₀ q₀ 0
  set b' := altRoot cs p₀ q₀ (k - 1)
  have ha'_in := halt_in₁ 0 (by omega)
  have hb'_in := halt_in₁ (k - 1) (by omega)
  have hbr' : StrictPosBracket a' b' r := by
    rw [strictPosBracket_iff_between cs ha₁ hb₁ hne₁ ha'_in.1.1 hb'_in.1.1 hr.1
      ha'_in.2 hb'_in.2 hrP₁]
    left
    rw [hr_eq]
    exact ⟨halt_ord₁ 0 jr hjr0 hjr, halt_ord₁ jr (k - 1) (by omega) (by omega)⟩
  have hp_roots : ∀ j < k, altRoot cs p₀ q₀ j ∈ roots cs ∩
      (Submodule.span ℝ ({a₁, b₁} : Set (S → ℝ)) : Set (S → ℝ)) :=
    fun j hj => ⟨(halt_in₁ j hj).1.1, (halt_in₁ j hj).2⟩
  have hr_refl : rootRefl cs r = altProd (rootRefl cs p₀) (rootRefl cs q₀) (2 * jr + 1) := by
    rw [hr_eq]
    exact rootRefl_altRoot cs hp₀.1.1 hq₀_root jr
      (fun i hi => (hp_roots i (by omega)).1) (fun i hi => (halt_op₁ i (by omega)).1)
  have ha'_refl : rootRefl cs a' = altProd (rootRefl cs p₀) (rootRefl cs q₀) 1 := by
    simp [a', altRoot, altProd]
  have hb'_refl : rootRefl cs b' = altProd (rootRefl cs p₀) (rootRefl cs q₀) (2 * (k - 1) + 1) :=
    rootRefl_altRoot cs hp₀.1.1 hq₀_root (k - 1)
      (fun i hi => (hp_roots i (by omega)).1) (fun i hi => (halt_op₁ i (by omega)).1)
  have htp_sq : rootRefl cs p₀ * rootRefl cs p₀ = 1 := rootRefl_mul_self cs hp₀.1.1
  have htq_sq : rootRefl cs q₀ * rootRefl cs q₀ = 1 := rootRefl_mul_self cs hq₀_root
  obtain ⟨m, hm_le, hm_eq⟩ := altProd_cancel_interior htp_sq htq_sq hjr0 hjrk
  have hlen_cmp := length_altProd_strict_mono cs hp₀.1.1 hq₀_root (hP₁.symm ▸ hp₀.2) hq₀_P₁
    hu_empty₁ hp_roots halt_op₁ (k - 1) (by omega) m (by omega)
  have hwa' : rootRefl cs a' * w = altProd (rootRefl cs q₀) (rootRefl cs p₀) (k - 1) * u := by
    rw [ha'_refl, hw_eq, ← mul_assoc, altProd_cancel_zero htp_sq k (by omega)]
  have hwb' : rootRefl cs b' * w = altProd (rootRefl cs p₀) (rootRefl cs q₀) (k - 1) * u := by
    rw [hb'_refl, hw_eq, ← mul_assoc, altProd_cancel_last htp_sq htq_sq k (by omega)]
  refine ⟨a', ha'_in.1, b', hb'_in.1, hbr', ?_, ?_⟩
  · rw [hwa', hr_refl, hw_eq, ← mul_assoc]
    rcases hm_eq with h1 | h2
    · rw [h1]; exact hlen_cmp.2.2.1
    · rw [h2]; exact hlen_cmp.2.2.2
  · rw [hwb', hr_refl, hw_eq, ← mul_assoc]
    rcases hm_eq with h1 | h2
    · rw [h1]; exact hlen_cmp.1
    · rw [h2]; exact hlen_cmp.2.1
end DihedralBruhat161
end
end

-- Compare162
section
noncomputable section
namespace Spec162
open Hidden159 TitsExchange159 SupportRestriction159
open scoped Classical
variable {S W : Type*} [Fintype S] [Group W] {M : CoxeterMatrix S}
  (cs : CoxeterSystem M W)
abbrev col (S : Type*) [Fintype S] : RootSpace S ≃ₗ[ℝ] (S → ℝ) :=
  Finsupp.linearEquivFunOnFinite ℝ ℝ S
lemma simple_col (i : S) : col S (simpleRoot i) = Pi.single i (1:ℝ) :=
  Finsupp.linearEquivFunOnFinite_single ℝ ℝ S i 1
omit [Fintype S] in
lemma coefficient (M : CoxeterMatrix S) (i j : S) :
    cartan M j i = 2 * cEntry M i j := by
  by_cases eq : i = j
  · subst j
    simp [cartan,cEntry]
  rw [cEntry_symm]
  unfold cartan cEntry
  rw [if_neg (Ne.symm eq)]
  split <;> ring
lemma col_refl (M : CoxeterMatrix S) (v : RootSpace S) (i : S) :
    col S (reflect M v i) = sRefl M i (col S v) := by
  unfold reflect
  rw [map_sub,map_smul,simple_col,sRefl_apply,
    Finsupp.sum_fintype _ _ (by simp)]
  have sum : (∑ j, v j * cartan M j i) = 2 * bilin M i (col S v) := by
    unfold bilin
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change v j * cartan M j i = 2 * (cEntry M i j * v j)
    rw [coefficient]
    ring
  rw [sum]
lemma col_fold (v : RootSpace S) (l : List S) :
    col S (l.foldl (reflect M) v) = titsRep cs (cs.wordProd l.reverse) (col S v) := by
  induction l generalizing v with
  | nil => rw [List.reverse_nil,cs.wordProd_nil,map_one]; rfl
  | cons i l ih =>
    rw [List.foldl_cons,ih,col_refl,List.reverse_cons,cs.wordProd_append,
      cs.wordProd_singleton,map_mul,Module.End.mul_apply,titsRep_simple]
theorem root_iff (v : RootSpace S) : v ∈ positiveRoots M ↔ col S v ∈ roots cs := by
  constructor
  · rintro ⟨le,i,l,e⟩
    have d : titsRep cs (cs.wordProd l.reverse) (Pi.single i (1:ℝ)) = col S v := by
      rw [← simple_col,← col_fold,e]
    refine ⟨⟨le,?_⟩,_,i,d⟩
    intro z
    have q := bilinForm_root cs (cs.wordProd l.reverse) i
    rw [d,z] at q
    simp [bilinForm] at q
  · rintro ⟨pos,w,i,e⟩
    obtain ⟨l,rfl⟩ := cs.wordProd_surjective w
    refine ⟨pos.1,i,l.reverse,(col S).injective ?_⟩
    rw [col_fold cs,List.reverse_reverse,simple_col,e]
end Spec162
end
end

-- First161
section
namespace Traces161
variable {α : Type*} {R : α → α → α → Prop} {U B W Q F E Ω : Set α} {x : α}
theorem first_hit (sub : U ⊆ F \ B) (h : x ∈ cl R F U) (p : x ∈ B) :
    ∃ r ∈ F ∩ B, Demand R (cl R (F \ B) U) r := by
  by_contra miss
  have stable : Closed R F (cl R (F \ B) U) := by
    intro a b r ha hb hr rel
    have away : r ∉ B := fun bad => miss ⟨r,⟨hr,bad⟩,a,ha,b,hb,rel⟩
    exact cl_closed _ _ _ ha hb ⟨hr,away⟩ rel
  exact (cl_sub R sub (cl_le (include_cl _ _ _) stable h)).2 p
def Flat (R : α → α → α → Prop) (E : Set α) :=
  ∀ ⦃a b r⦄, R a b r → r ∈ E → (a ∈ E ↔ b ∈ E)
theorem external (flat : Flat R E) (hc : Closed R (F ∩ E) Q)
    (sub : U ⊆ F) (inside : U ∩ E ⊆ Q)
    (h : x ∈ cl R F U) (new : x ∈ E \ Q) :
    ∃ r ∈ (F ∩ E) \ Q, Demand R (cl R (F \ (E \ Q)) U \ E) r := by
  have safe : U ⊆ F \ (E \ Q) := fun _ p => ⟨sub p,fun k => k.2 (inside ⟨p,k.1⟩)⟩
  obtain ⟨r,⟨mem,e,no⟩,a,ha,b,hb,ab⟩ := first_hit safe h new
  have off : a ∉ E := by
    intro u
    have v := (flat ab e).mp u
    apply no
    apply hc _ _ ⟨mem,e⟩ ab
    · by_contra n
      exact (cl_sub R safe ha).2 ⟨u,n⟩
    · by_contra n
      exact (cl_sub R safe hb).2 ⟨v,n⟩
  exact ⟨r,⟨⟨mem,e⟩,no⟩,a,⟨ha,off⟩,b,⟨hb,fun v => off ((flat ab e).mpr v)⟩,ab⟩
theorem sources_flat (R : α → α → α → Prop) (Ω F W E : Set α) :
    Sources R Ω F W ∩ E ⊆ Sources R (Ω ∩ E) (F ∩ E) (W ∩ E) := by
  rintro r ⟨⟨hr,Y,y,s,u⟩,e⟩
  exact ⟨⟨hr,e⟩,Y ∩ (Ω ∩ E),y.restrict Set.inter_subset_left,
    fun _ m => ⟨s ⟨m.1.1,m.2.1⟩,m.2.2⟩,u,y.1 u,e⟩
def localPart (R : α → α → α → Prop) (Ω F W E : Set α) :=
  cl R (F ∩ E) (Sources R (Ω ∩ E) (F ∩ E) (W ∩ E))
theorem Obstruction.spill (bad : Obstruction R Ω F x W) (flat : Flat R E)
    (p : Demand R (W ∩ E) x) (q : Demand R ((F \ W) ∩ E) x)
    (good : ¬ Obstruction R (Ω ∩ E) (F ∩ E) x (W ∩ E)) :
    ∃ r ∈ (F ∩ E) \ localPart R Ω F W E,
      Demand R (cl R (F \ (E \ localPart R Ω F W E)) (Sources R Ω F W) \ E) r := by
  have blocked : ¬ W ∩ E ⊆ localPart R Ω F W E := by
    intro h
    apply good
    have eq : W ∩ (F ∩ E) = W ∩ E := Set.Subset.antisymm
      (fun _ z => ⟨z.1,z.2.2⟩) (fun _ z => ⟨z.1,bad.1.1 z.1,z.2⟩)
    have hbi := bad.1.restrict (show F ∩ E ⊆ F from Set.inter_subset_left)
    rw [eq] at hbi
    refine ⟨hbi,p,?_,h⟩
    obtain ⟨a,ha,b,hb,rel⟩ := q
    exact ⟨a,⟨⟨ha.1.1,ha.2⟩,fun k => ha.1.2 k.1⟩,b,
      ⟨⟨hb.1.1,hb.2⟩,fun k => hb.1.2 k.1⟩,rel⟩
  by_contra no
  apply blocked
  intro r mr
  by_contra out
  exact no (external flat (cl_closed _ _ _) (fun _ m => m.1)
    ((sources_flat R Ω F W E).trans (include_cl _ _ _)) (bad.2.2.2 mr.1) ⟨mr.2,out⟩)
end Traces161
end

-- Fresh161
section
namespace Traces161
variable {α : Type*} {R : α → α → α → Prop} {F W Ω : Set α} {x : α}
theorem Regular.can_add (g : Regular R F x) (h : Bi R F W)
    (ok : ¬ Demand R (F \ W) x) :
    Bi R (insert x F) (insert x W) := by
  have one : ∀ ⦃a p⦄, a ∈ W → p ∈ F → R a x p → p ∈ W := by
    intro a p ha hp rel
    obtain ⟨b,hb,ab,_,pb⟩ := g.extend (h.1 ha) hp rel
    by_contra hn
    exact ok ⟨p,⟨hp,hn⟩,b,⟨hb,fun hw => hn (h.2.1 ha hw hp ab)⟩,pb⟩
  have sub : insert x W ⊆ insert x F := by
    intro a ha
    exact (Set.mem_insert_iff.mp ha).elim (fun e => Set.mem_insert_iff.mpr (.inl e))
      (fun p => Set.mem_insert_iff.mpr (.inr (h.1 p)))
  have eq : insert x F \ insert x W = F \ W := by
    apply Set.Subset.antisymm
    · intro a ha
      refine ⟨?_,fun u => ha.2 (Set.mem_insert_iff.mpr (.inr u))⟩
      exact (Set.mem_insert_iff.mp ha.1).resolve_left
        (fun e => ha.2 (Set.mem_insert_iff.mpr (.inl e)))
    · intro a ha
      exact ⟨Set.mem_insert_iff.mpr (.inr ha.1),
        fun u => (Set.mem_insert_iff.mp u).elim (fun e => g.fresh (e ▸ ha.1)) ha.2⟩
  refine ⟨sub, ?_, ?_⟩
  · intro a b r ha hb hr rel
    rcases Set.mem_insert_iff.mp hr with e | hr'
    · exact Set.mem_insert_iff.mpr (.inl e)
    apply Set.mem_insert_iff.mpr
    right
    rcases Set.mem_insert_iff.mp ha with ea | ha' <;>
      rcases Set.mem_insert_iff.mp hb with eb | hb'
    · subst a
      subst b
      exact (g.diag rel).elim
    · subst a
      exact one hb' hr' (g.symm rel)
    · subst b
      exact one ha' hr' rel
    · exact h.2.1 ha' hb' hr' rel
  · rw [eq]
    intro a b r ha hb hr rel
    rcases Set.mem_insert_iff.mp hr with rfl | hr
    · exact (ok ⟨a,ha,b,hb,rel⟩).elim
    · exact h.2.2 ha hb hr rel
theorem Regular.can_omit (g : Regular R F x) (h : Bi R F W)
    (ok : ¬ Demand R W x) : Bi R (insert x F) W := by
  have eq : F \ (F \ W) = W := by
    apply Set.Subset.antisymm
    · intro r hr
      by_contra hn
      exact hr.2 ⟨hr.1, hn⟩
    · exact fun _ hr => ⟨h.1 hr, fun neg => neg.2 hr⟩
  have t := (g.can_add h.flip (by rw [eq]; exact ok)).flip
  have e : insert x F \ insert x (F \ W) = W := by
    apply Set.Subset.antisymm
    · intro r hr
      rw [← eq]
      exact ⟨(Set.mem_insert_iff.mp hr.1).resolve_left
        (fun u => hr.2 (Set.mem_insert_iff.mpr (.inl u))),
        fun u => hr.2 (Set.mem_insert_iff.mpr (.inr u))⟩
    · intro r hr
      exact ⟨Set.mem_insert_iff.mpr (.inr (h.1 hr)),fun u =>
        (Set.mem_insert_iff.mp u).elim (fun e => g.fresh (e ▸ h.1 hr)) (fun v => v.2 hr)⟩
  rwa [e] at t
end Traces161
end

-- Forward161
section
namespace Traces161
variable {α : Type*} {R : α → α → α → Prop} {F G W U V Ω : Set α} {x : α}
def Seeds (R : α → α → α → Prop) (Ω U : Set α) : Prop :=
  ∀ ⦃r⦄, r ∈ U → ∃ Y, Bi R Ω Y ∧ Y ⊆ U ∧ r ∈ Y
def output (R : α → α → α → Prop) (F U : Set α) := cl R F (U ∩ F)
theorem output_le (R : α → α → α → Prop) (F U : Set α) :
    output R F U ⊆ F := cl_sub R Set.inter_subset_right
theorem output_mono (s : F ⊆ G) (t : U ⊆ V) :
    output R F U ⊆ output R G V :=
  cl_mono (fun _ h => ⟨t h.1, s h.2⟩) s
theorem from_sources (t : Seeds R Ω U) :
    output R F U ⊆ cl R F (Sources R Ω F (output R F U)) := by
  apply cl_mono _ Set.Subset.rfl
  intro r hr
  obtain ⟨Y,hY,sub,mem⟩ := t hr.1
  exact ⟨hr.2,Y,hY,fun _ h => include_cl R F _ ⟨sub h.1,h.2⟩,mem⟩
theorem Seeds.compatible (t : Seeds R Ω U) (s : F ⊆ Ω) (hx : x ∈ U) :
    ¬ Demand R (F \ output R F U) x := by
  obtain ⟨Y,hY,sub,mem⟩ := t hx
  rintro ⟨a,ha,b,hb,ab⟩
  exact (@hY.2.2 a b x ⟨s ha.1,fun v => ha.2 (include_cl R F _ ⟨sub v,ha.1⟩)⟩
    ⟨s hb.1,fun v => hb.2 (include_cl R F _ ⟨sub v,hb.1⟩)⟩ (hY.1 mem) ab).2 mem
theorem Regular.step (g : Regular R F x) (s : F ⊆ Ω)
    (t : Seeds R Ω U) (b : Bi R F (output R F U))
    (ok : ¬ Obstruction R Ω F x (output R F U)) :
    Bi R (insert x F) (output R (insert x F) U) ∧
    output R (insert x F) U ∩ F = output R F U ∧
    (x ∈ output R (insert x F) U ↔ x ∈ U ∨ Demand R (output R F U) x) := by
  have le : F ⊆ insert x F := fun _ h => Set.mem_insert_iff.mpr (.inr h)
  have old : output R F U ⊆ output R (insert x F) U :=
    output_mono le Set.Subset.rfl
  have new : x ∈ insert x F := Set.mem_insert _ _
  by_cases pos : x ∈ U ∨ Demand R (output R F U) x
  · have no : ¬ Demand R (F \ output R F U) x := by
      rcases pos with u | d
      · exact t.compatible s u
      · exact fun hn => ok ⟨b,d,hn,from_sources t⟩
    have bi := g.can_add b no
    have eq : output R (insert x F) U = insert x (output R F U) := by
      apply Set.Subset.antisymm
      · apply cl_le _ bi.2.1
        intro a ha
        rcases Set.mem_insert_iff.mp ha.2 with e | k
        · exact Set.mem_insert_iff.mpr (.inl e)
        · exact Set.mem_insert_iff.mpr (.inr (include_cl R F _ ⟨ha.1,k⟩))
      · intro a ha
        rcases Set.mem_insert_iff.mp ha with rfl | k
        · rcases pos with u | ⟨p,hp,q,hq,pq⟩
          · exact include_cl _ _ _ ⟨u,new⟩
          · exact cl_closed _ _ _ (old hp) (old hq) new pq
        · exact old k
    rw [eq]
    refine ⟨bi,Set.Subset.antisymm ?_ ?_,⟨fun _ => pos,fun _ => Set.mem_insert _ _⟩⟩
    · exact fun _ h => (Set.mem_insert_iff.mp h.1).resolve_left (fun e => g.fresh (e ▸ h.2))
    · exact fun _ h => ⟨Set.mem_insert_iff.mpr (.inr h), b.1 h⟩
  · have bi := g.can_omit b (fun d => pos (.inr d))
    have eq : output R (insert x F) U = output R F U := by
      refine Set.Subset.antisymm (cl_le ?_ bi.2.1) old
      intro a ha
      exact include_cl _ _ _ ⟨ha.1,(Set.mem_insert_iff.mp ha.2).resolve_left
        (fun e => pos (.inl (e ▸ ha.1)))⟩
    rw [eq]
    exact ⟨bi,Set.Subset.antisymm Set.inter_subset_left (fun _ h => ⟨h,b.1 h⟩),
      ⟨fun h => (g.fresh (b.1 h)).elim,fun h => (pos h).elim⟩⟩
end Traces161
end

-- Liftable161
section
namespace Traces161
variable {α : Type*} {R : α → α → α → Prop} {F G U W Ω : Set α} {x : α}
def Liftable (R : α → α → α → Prop) (Ω F : Set α) : Prop :=
  ∀ U, Seeds R Ω U → ∃ V, Bi R Ω V ∧ V ∩ F = output R F U
def envelope (R : α → α → α → Prop) (Ω F W : Set α) : Set α :=
  {r | ∃ Y, Bi R Ω Y ∧ Y ∩ F ⊆ W ∧ r ∈ Y}
theorem envelope_seeds (R : α → α → α → Prop) (Ω F W : Set α) :
    Seeds R Ω (envelope R Ω F W) := by
  rintro r ⟨Y,hY,le,p⟩
  exact ⟨Y,hY,fun _ q => ⟨Y,hY,le,q⟩,p⟩
theorem envelope_trace (R : α → α → α → Prop) (Ω F W : Set α) :
    envelope R Ω F W ∩ F = Sources R Ω F W :=
  Set.ext fun _ => ⟨fun h => ⟨h.2,h.1⟩, fun h => ⟨h.2,h.1⟩⟩
theorem envelope_eq (h : Bi R F W) (hit : W ⊆ cl R F (Sources R Ω F W)) :
    output R F (envelope R Ω F W) = W := by
  unfold output
  rw [envelope_trace]
  refine Set.Subset.antisymm (cl_le ?_ h.2.1) hit
  rintro r ⟨mem,Y,_,hy,hr⟩
  exact hy ⟨hr,mem⟩
theorem Liftable.exclude (h : Liftable R Ω F) (s : F ⊆ Ω) (hx : x ∈ Ω) :
    ∀ W, ¬ Obstruction R Ω F x W := by
  rintro W ⟨b,pos,neg,hit⟩
  obtain ⟨V,hV,e⟩ := h _ (envelope_seeds R Ω F W)
  rw [envelope_eq b hit] at e
  apply hV.no_both s hx <;> rwa [e]
theorem liftable_iff (incl : F ⊆ Ω) :
    Liftable R Ω F ↔
      (∀ U, Seeds R Ω U → Bi R F (output R F U)) ∧
      (∀ W, Bi R F W → W ⊆ cl R F (Sources R Ω F W) →
        ∃ V, Bi R Ω V ∧ V ∩ F = W) := by
  constructor
  · intro h
    constructor
    · intro U u
      obtain ⟨V,hV,e⟩ := h U u
      rw [← e]
      exact hV.restrict incl
    · intro W b hit
      rw [← envelope_eq b hit]
      exact h _ (envelope_seeds _ _ _ _)
  · exact fun h U u => h.2 _ (h.1 U u) (from_sources u)
end Traces161
end

-- Kernel161
section
namespace Traces161
variable {α : Type*} {R : α → α → α → Prop} {W F E T Ω : Set α}
    {C : Set (Set α)} {x : α}
def core (R : α → α → α → Prop) (Ω F W : Set α) (C : Set (Set α)) : Set α :=
  {p | p ∈ W ∧ ∀ E ∈ C, p ∈ E → p ∈ localPart R Ω F W E}
theorem core_sources (R : α → α → α → Prop) (Ω F W : Set α) (C : Set (Set α)) :
    Sources R Ω F W ⊆ core R Ω F W C := by
  intro p h
  refine ⟨?_,fun E _ e => include_cl _ _ _ (sources_flat R Ω F W E ⟨h,e⟩)⟩
  obtain ⟨m,Y,_,s,a⟩ := h
  exact s ⟨a,m⟩
theorem core_exact (b : Bi R F W) (p : Liftable R Ω F) :
    cl R F (Sources R Ω F W) = Sources R Ω F W := by
  obtain ⟨V,v,e⟩ := p _ (envelope_seeds R Ω F W)
  unfold output at e
  rw [envelope_trace] at e
  have own : V ∩ F ⊆ W := by
    rw [e]
    refine cl_le ?_ b.2.1
    rintro r ⟨m,Y,_,q,u⟩
    exact q ⟨u,m⟩
  refine Set.Subset.antisymm ?_ (include_cl _ _ _)
  intro r hr
  rw [← e] at hr
  exact ⟨hr.2,V,v,own,hr.1⟩
theorem restrict_bi (b : Bi R F W) (E : Set α) : Bi R (F ∩ E) (W ∩ E) := by
  have e : W ∩ (F ∩ E) = W ∩ E := Set.Subset.antisymm
    (fun _ z => ⟨z.1,z.2.2⟩) (fun _ z => ⟨z.1,b.1 z.1,z.2⟩)
  have a := b.restrict (show F ∩ E ⊆ F from Set.inter_subset_left)
  rwa [e] at a
theorem first_trap (bad : Obstruction R Ω F x W)
    (test : E ∈ C) (good : ¬ Obstruction R (Ω ∩ E) (F ∩ E) x (W ∩ E))
    (p : Demand R (W ∩ E) x) (q : Demand R ((F \ W) ∩ E) x) :
    ∃ r ∈ W, r ∉ core R Ω F W C ∧ Demand R (core R Ω F W C) r := by
  by_contra fails
  have closed : Closed R F (core R Ω F W C) := by
    intro a b r ha hb hr rel
    by_contra out
    exact fails ⟨r,bad.1.2.1 ha.1 hb.1 hr rel,out,a,ha,b,hb,rel⟩
  have all := bad.2.2.2.trans (cl_le (core_sources _ _ _ _ C) closed)
  apply good
  refine ⟨restrict_bi bad.1 E,p,?_,fun _ m => (all m.1).2 E test m.2⟩
  obtain ⟨a,ha,b,hb,rel⟩ := q
  exact ⟨a,⟨⟨ha.1.1,ha.2⟩,fun k => ha.1.2 k.1⟩,b,
    ⟨⟨hb.1.1,hb.2⟩,fun k => hb.1.2 k.1⟩,rel⟩
theorem trap_outer {r a b : α} (ha : a ∈ core R Ω F W C)
    (hb : b ∈ core R Ω F W C) (h : R a b r)
    (hr : r ∈ F) (e : r ∈ E) (test : E ∈ C) (flat : Flat R E)
    (out : r ∉ localPart R Ω F W E) : a ∉ E ∧ b ∉ E := by
  have no : a ∉ E := fun u => out (cl_closed _ _ _ (ha.2 E test u)
    (hb.2 E test ((flat h e).mp u)) ⟨hr,e⟩ h)
  exact ⟨no,fun v => no ((flat h e).mpr v)⟩
end Traces161
end

-- Tower161
section
namespace Traces161
variable {α : Type*} {R : α → α → α → Prop} {U Ω : Set α} {F : ℕ → Set α}
structure Tower (R : α → α → α → Prop) (Ω : Set α) (F : ℕ → Set α) : Prop where
  start : F 0 = ∅
  within : ∀ i, F i ⊆ Ω
  exhaust : ∀ ⦃r⦄, r ∈ Ω → ∃ i, r ∈ F i
  growth : ∀ i, F (i+1) = F i ∨ ∃ x, Regular R (F i) x ∧ F (i+1) = insert x (F i)
def Pass (R : α → α → α → Prop) (Ω : Set α) (F : ℕ → Set α) : Prop :=
  ∀ i x, x ∈ F (i+1) \ F i → ∀ W, ¬ Obstruction R Ω (F i) x W
def Clear (R : α → α → α → Prop) (Ω : Set α) (F : ℕ → Set α) (U : Set α) : Prop :=
  ∀ i x, x ∈ F (i+1) \ F i → ¬ Obstruction R Ω (F i) x (output R (F i) U)
theorem Pass.clear (h : Pass R Ω F) (U : Set α) : Clear R Ω F U :=
  fun i x hx => h i x hx _
theorem Tower.incl (t : Tower R Ω F) (i : ℕ) : F i ⊆ F (i+1) := by
  rcases t.growth i with e | ⟨x,_,e⟩
  · rw [e]
  · rw [e]
    exact Set.subset_insert _ _
theorem Tower.mono (t : Tower R Ω F) {m n : ℕ} (le : m ≤ n) : F m ⊆ F n := by
  induction n, le using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ n _ ih => exact ih.trans (t.incl n)
theorem Tower.next (t : Tower R Ω F) (ok : Clear R Ω F U) (u : Seeds R Ω U)
    (i : ℕ) (b : Bi R (F i) (output R (F i) U)) :
    Bi R (F (i+1)) (output R (F (i+1)) U) ∧
    output R (F (i+1)) U ∩ F i = output R (F i) U := by
  rcases t.growth i with e | ⟨x,g,e⟩
  · rw [e]
    exact ⟨b,Set.Subset.antisymm Set.inter_subset_left (fun _ h => ⟨h,b.1 h⟩)⟩
  · have no := ok i x ⟨e.symm ▸ Set.mem_insert x (F i),g.fresh⟩
    rw [e]
    have a := g.step (t.within i) u b no
    exact ⟨a.1,a.2.1⟩
theorem Tower.local_bi (t : Tower R Ω F) (ok : Clear R Ω F U) (u : Seeds R Ω U)
    (i : ℕ) : Bi R (F i) (output R (F i) U) := by
  induction i with
  | zero =>
    rw [t.start]
    exact ⟨output_le _ _ _, fun _ _ _ _ _ h _ => h.elim,
      fun _ _ _ _ _ h _ => h.elim⟩
  | succ i ih => exact (t.next ok u i ih).1
theorem Tower.compatible (t : Tower R Ω F) (ok : Clear R Ω F U) (u : Seeds R Ω U)
    {m n : ℕ} (le : m ≤ n) : output R (F n) U ∩ F m = output R (F m) U := by
  refine Set.Subset.antisymm ?_ (fun _ h => ⟨output_mono (t.mono le) Set.Subset.rfl h,
    output_le _ _ _ h⟩)
  induction n, le using Nat.le_induction with
  | base => exact Set.inter_subset_left
  | succ n h ih =>
    intro r hr
    apply ih
    refine ⟨?_, hr.2⟩
    rw [← (t.next ok u n (t.local_bi ok u n)).2]
    exact ⟨hr.1,t.mono h hr.2⟩
end Traces161
end

-- RankStep161
section
namespace Traces161
variable {α : Type*} {R : α → α → α → Prop} {W F E T Ω : Set α}
    {C D : Set (Set α)} {x : α}
def below (C : Set (Set α)) (T : Set α) := {E | E ∈ C ∧ E ⊆ T}
theorem absorb {A : Set α} (e : E ⊆ T) : A ∩ T ∩ E = A ∩ E :=
  Set.Subset.antisymm (fun _ q => ⟨q.1.1,q.2⟩) (fun _ q => ⟨⟨q.1,e q.2⟩,q.2⟩)
theorem local_eq (R : α → α → α → Prop) (Ω F W : Set α) (e : E ⊆ T) :
    localPart R (Ω ∩ T) (F ∩ T) (W ∩ T) E = localPart R Ω F W E := by
  unfold localPart
  rw [absorb e,absorb e,absorb e]
theorem core_restrict (R : α → α → α → Prop) (Ω F W T : Set α) (C : Set (Set α)) :
    core R Ω F W C ∩ T ⊆ core R (Ω ∩ T) (F ∩ T) (W ∩ T) (below C T) := by
  intro r hr
  refine ⟨⟨hr.1.1,hr.2⟩,?_⟩
  intro E e p
  rw [local_eq _ _ _ _ e.2]
  exact hr.1.2 E e.1 p
def Enlarges (R : α → α → α → Prop) (Ω : Set α) (C D : Set (Set α)) : Prop :=
  ∀ E ∈ C, ∀ r ∈ E, ∀ a ∈ Ω, ∀ b ∈ Ω, R a b r →
    ∃ T ∈ D, E ⊆ T ∧ a ∈ T ∧ b ∈ T
theorem core_transfer (b : Bi R F W) (s : F ⊆ Ω) (step : Enlarges R Ω C D)
    (test : ∀ T ∈ D, Closed R (F ∩ T)
      (core R (Ω ∩ T) (F ∩ T) (W ∩ T) (below C T))) :
    Closed R F (core R Ω F W C) := by
  intro a d r ha hd hr rel
  refine ⟨b.2.1 ha.1 hd.1 hr rel,?_⟩
  intro E e p
  obtain ⟨T,td,et,u,v⟩ := step E e r p a (s (b.1 ha.1)) d (s (b.1 hd.1)) rel
  have t := test T td (core_restrict R Ω F W T C ⟨ha,u⟩)
    (core_restrict R Ω F W T C ⟨hd,v⟩) ⟨hr,et p⟩ rel
  rw [← local_eq R Ω F W et]
  exact t.2 E ⟨e,et⟩ p
def Sees (R : α → α → α → Prop) (F : Set α) (x : α) (C : Set (Set α)) : Prop :=
  ∀ a ∈ F, ∀ b ∈ F, R a b x → ∀ c ∈ F, ∀ d ∈ F, R c d x →
    ∃ E ∈ C, x ∈ E ∧ a ∈ E ∧ b ∈ E ∧ c ∈ E ∧ d ∈ E
theorem rank_step (s : F ⊆ Ω) (hx : x ∈ Ω) (step : Enlarges R Ω C D)
    (vis : Sees R F x C)
    (lower : ∀ E ∈ C, Liftable R (Ω ∩ E) (F ∩ E))
    (test : ∀ T ∈ D, ∀ V, Bi R (F ∩ T) V →
      Closed R (F ∩ T) (core R (Ω ∩ T) (F ∩ T) V (below C T))) :
    ∀ W, ¬ Obstruction R Ω F x W := by
  intro W bad
  have b := bad.1
  obtain ⟨a,ha,j,hj,pos⟩ := bad.2.1
  obtain ⟨c,hc,d,hd,neg⟩ := bad.2.2.1
  obtain ⟨E,e,u,ea,ej,ec,ed⟩ := vis a (b.1 ha) j (b.1 hj) pos c hc.1 d hd.1 neg
  have no := (lower E e).exclude (fun _ h => ⟨s h.1,h.2⟩) (x := x) ⟨hx,u⟩ (W ∩ E)
  obtain ⟨r,hr,miss,p,hp,q,hq,pq⟩ := first_trap bad e no
    ⟨a,⟨ha,ea⟩,j,⟨hj,ej⟩,pos⟩ ⟨c,⟨hc,ec⟩,d,⟨hd,ed⟩,neg⟩
  exact miss (core_transfer b s step (fun T k => test T k _ (restrict_bi b T))
    hp hq (b.1 hr) pq)
end Traces161
end

-- Patch161
section
namespace Traces161
variable {α : Type*} {R : α → α → α → Prop} {W F E T Ω G : Set α}
    {C D : Set (Set α)} {x : α}
def View (R : α → α → α → Prop) (Ω F W E : Set α) :=
  ∃ Y, Bi R (Ω ∩ E) Y ∧ ∀ r ∈ F, r ∈ E → (r ∈ Y ↔ r ∈ W)
def Local (R : α → α → α → Prop) (Ω F W : Set α) (C : Set (Set α)) :=
  W ⊆ F ∧ ∀ E ∈ C, View R Ω F W E
def Extend (R : α → α → α → Prop) (Ω F : Set α) (x : α) (C : Set (Set α)) :=
  ∀ W, Local R Ω F W C →
    Local R Ω (insert x F) W C ∨ Local R Ω (insert x F) (insert x W) C
theorem View.drop (v : View R Ω G W E) (s : F ⊆ G) :
    View R Ω F (W ∩ F) E := by
  obtain ⟨Y,y,h⟩ := v
  exact ⟨Y,y,fun r hr e => ⟨fun m => ⟨(h r (s hr) e).mp m,hr⟩,
    fun m => (h r (s hr) e).mpr m.1⟩⟩
theorem Local.drop (v : Local R Ω G W C) (s : F ⊆ G) :
    Local R Ω F (W ∩ F) C :=
  ⟨Set.inter_subset_right, fun E e => (v.2 E e).drop s⟩
theorem View.off (v : View R Ω F W E) (h : x ∉ E) :
    View R Ω (insert x F) W E ∧ View R Ω (insert x F) (insert x W) E := by
  obtain ⟨Y,y,f⟩ := v
  constructor
  · refine ⟨Y,y,?_⟩
    intro r hr re
    exact f r ((Set.mem_insert_iff.mp hr).resolve_left (fun e => h (e ▸ re))) re
  · refine ⟨Y,y,?_⟩
    intro r hr re
    have ne : r ≠ x := fun e => h (e ▸ re)
    rw [Set.mem_insert_iff, or_iff_right ne]
    exact f r ((Set.mem_insert_iff.mp hr).resolve_left ne) re
theorem Local.restrict (h : Local R Ω F W C) (T : Set α) :
    Local R (Ω ∩ T) (F ∩ T) (W ∩ T) (below C T) := by
  refine ⟨fun _ m => ⟨h.1 m.1,m.2⟩,?_⟩
  intro E e
  obtain ⟨Y,y,f⟩ := h.2 E e.1
  refine ⟨Y,?_,?_⟩
  · rw [absorb e.2]
    exact y
  · intro r hr m
    exact ⟨fun p => ⟨(f r hr.1 m).mp p,hr.2⟩,fun p => (f r hr.1 m).mpr p.1⟩
theorem unrestrict (inside : E ⊆ T)
    (v : View R (Ω ∩ T) (F ∩ T) (W ∩ T) E) : View R Ω F W E := by
  obtain ⟨Y,y,f⟩ := v
  rw [absorb inside] at y
  refine ⟨Y,y,?_⟩
  intro r hr m
  have a := f r ⟨hr,inside m⟩ m
  exact ⟨fun p => (a.mp p).1,fun p => a.mpr ⟨p,inside m⟩⟩
theorem inter_insert (hx : x ∈ T) (F : Set α) :
    insert x F ∩ T = insert x (F ∩ T) := by
  apply Set.Subset.antisymm
  · rintro a ⟨h,t⟩
    rcases Set.mem_insert_iff.mp h with e|m
    · exact Set.mem_insert_iff.mpr (.inl e)
    · exact Set.mem_insert_of_mem _ ⟨m,t⟩
  · intro a h
    rcases Set.mem_insert_iff.mp h with e|m
    · subst a
      exact ⟨Set.mem_insert _ _,hx⟩
    · exact ⟨Set.mem_insert_of_mem _ m.1,m.2⟩
theorem patch_step
    (enlarge : ∀ E ∈ C, ∀ L ∈ C, x ∈ E → x ∈ L →
      ∃ T ∈ D, E ⊆ T ∧ L ⊆ T)
    (test : ∀ T ∈ D, x ∈ T → Extend R (Ω ∩ T) (F ∩ T) x (below C T)) :
    Extend R Ω F x C := by
  intro W w
  by_cases zero : ∀ E ∈ C, View R Ω (insert x F) W E
  · exact Or.inl ⟨w.1.trans (Set.subset_insert x F),zero⟩
  obtain ⟨E,h⟩ := Classical.not_forall.mp zero
  have ec : E ∈ C := by
    by_contra e
    exact h (fun u => (e u).elim)
  have miss : ¬ View R Ω (insert x F) W E := fun f => h (fun _ => f)
  have xe : x ∈ E := by
    by_contra off
    exact miss ((w.2 E ec).off off).1
  right
  refine ⟨Set.insert_subset (Set.mem_insert _ _) (w.1.trans (Set.subset_insert x F)),?_⟩
  intro L l
  by_cases xl : x ∈ L
  · obtain ⟨T,k,et,lt⟩ := enlarge E ec L l xe xl
    have xt := et xe
    rcases test T k xt _ (w.restrict T) with no|yes
    · apply (miss _).elim
      apply unrestrict et
      rw [inter_insert xt]
      exact no.2 E ⟨ec,et⟩
    · apply unrestrict lt
      rw [inter_insert xt,inter_insert xt]
      exact yes.2 L ⟨l,lt⟩
  · exact ((w.2 L l).off xl).2
end Traces161
end

-- Cofinal161
section
namespace Traces161
variable {α : Type*} {R : α → α → α → Prop} {W Ω : Set α} {F : ℕ → Set α} {i : ℕ}
def Often (R : α → α → α → Prop) (F : ℕ → Set α) (i : ℕ) (W : Set α) : Prop :=
  ∀ n : ℕ, ∃ j ≥ n, ∃ Y, Bi R (F j) Y ∧ Y ∩ F i = W
theorem Often.bi (h : Often R F i W) (t : Tower R Ω F) : Bi R (F i) W := by
  obtain ⟨j,l,Y,y,e⟩ := h i
  rw [← e]
  exact y.restrict (t.mono l)
theorem Often.extend (h : Often R F i W) (t : Tower R Ω F) :
    ∃ V, Often R F (i+1) V ∧ V ∩ F i = W := by
  have sub := (h.bi t).1
  have eq : W ∩ F i = W := Set.Subset.antisymm Set.inter_subset_left
    (fun _ q => ⟨q,sub q⟩)
  rcases t.growth i with e | ⟨x,g,e⟩
  · exact ⟨W,fun n => by simpa only [e] using h n,eq⟩
  by_cases a : Often R F (i+1) W
  · exact ⟨W,a,eq⟩
  have stop : ∃ n : ℕ, ¬ ∃ j ≥ n, ∃ Y, Bi R (F j) Y ∧ Y ∩ F (i+1) = W :=
    Classical.not_forall.mp a
  obtain ⟨n,no⟩ := stop
  refine ⟨insert x W, ?_, ?_⟩
  · intro m
    obtain ⟨j,le,Y,y,hY⟩ := h (max m n)
    have mem : x ∈ Y := by
      by_contra miss
      apply no
      refine ⟨j,(Nat.le_max_right _ _).trans le,Y,y,?_⟩
      rw [e,← hY]
      refine Set.Subset.antisymm ?_ (fun _ z => ⟨z.1,Set.mem_insert_of_mem _ z.2⟩)
      intro r hr
      exact ⟨hr.1,(Set.mem_insert_iff.mp hr.2).resolve_left (fun f => miss (f ▸ hr.1))⟩
    refine ⟨j,(Nat.le_max_left _ _).trans le,Y,y,?_⟩
    rw [e,← hY]
    apply Set.Subset.antisymm
    · intro r hr
      rcases Set.mem_insert_iff.mp hr.2 with f | q
      · exact Set.mem_insert_iff.mpr (.inl f)
      · exact Set.mem_insert_of_mem _ ⟨hr.1,q⟩
    · intro r hr
      rcases Set.mem_insert_iff.mp hr with f | q
      · subst r
        exact ⟨mem,Set.mem_insert _ _⟩
      · exact ⟨q.1,Set.mem_insert_of_mem _ q.2⟩
  · refine Set.Subset.antisymm ?_ (fun _ q => ⟨Set.mem_insert_of_mem _ q,sub q⟩)
    exact fun _ hr => (Set.mem_insert_iff.mp hr.1).resolve_left (fun f => g.fresh (f ▸ hr.2))
theorem Often.chain (h : Often R F i W) (t : Tower R Ω F) :
    ∃ A : ℕ → Set α, A 0 = W ∧ (∀ k, Bi R (F (i+k)) (A k)) ∧
      ∀ k, A (k+1) ∩ F (i+k) = A k := by
  classical
  let T (k : ℕ) := {V // Often R F (i+k) V}
  let follow (k : ℕ) (V : T k) : T (k+1) :=
    ⟨(V.2.extend t).choose,(V.2.extend t).choose_spec.1⟩
  let B : (k : ℕ) → T k := Nat.rec (motive := T) (⟨W,h⟩ : T 0) follow
  exact ⟨fun k => (B k).1,rfl,fun k => (B k).2.bi t,fun k =>
    ((B k).2.extend t).choose_spec.2⟩
end Traces161
end

-- Glue161
section
namespace Traces161
variable {α : Type*} {R : α → α → α → Prop} {W Ω : Set α} {F : ℕ → Set α} {i : ℕ}
theorem Tower.detect_bi (t : Tower R Ω F) (s : W ⊆ Ω)
    (b : ∀ k, Bi R (F (i+k)) (W ∩ F (i+k))) : Bi R Ω W := by
  have large : ∀ ⦃a c r⦄, a ∈ Ω → c ∈ Ω → r ∈ Ω →
      ∃ k, a ∈ F (i+k) ∧ c ∈ F (i+k) ∧ r ∈ F (i+k) := by
    intro a c r ha hc hr
    obtain ⟨u,hu⟩ := t.exhaust ha
    obtain ⟨v,hv⟩ := t.exhaust hc
    obtain ⟨w,hw⟩ := t.exhaust hr
    let k := max (max u v) w
    have le : k ≤ i+k := Nat.le_add_left _ _
    exact ⟨k,t.mono (((Nat.le_max_left _ _).trans (Nat.le_max_left _ _)).trans le) hu,
      t.mono (((Nat.le_max_right _ _).trans (Nat.le_max_left _ _)).trans le) hv,
      t.mono ((Nat.le_max_right _ _).trans le) hw⟩
  refine ⟨s,?_,?_⟩
  · intro a c r ha hc hr rel
    obtain ⟨k,u,v,w⟩ := large (s ha) (s hc) hr
    exact (@(b k).2.1 a c r ⟨ha,u⟩ ⟨hc,v⟩ w rel).1
  · intro a c r ha hc hr rel
    obtain ⟨k,u,v,w⟩ := large ha.1 hc.1 hr
    exact ⟨hr,fun h => (@(b k).2.2 a c r ⟨u,fun z => ha.2 z.1⟩
      ⟨v,fun z => hc.2 z.1⟩ w rel).2 ⟨h,w⟩⟩
theorem Often.realize (h : Often R F i W) (t : Tower R Ω F) :
    ∃ V, Bi R Ω V ∧ V ∩ F i = W := by
  obtain ⟨A,z,b,s⟩ := h.chain t
  let V : Set α := {r | ∃ k, r ∈ A k}
  have sub : V ⊆ Ω := by
    rintro r ⟨k,hk⟩
    exact t.within _ ((b k).1 hk)
  have project (m : ℕ) : V ∩ F (i+m) = A m := by
    refine Set.Subset.antisymm ?_ (fun _ q => ⟨⟨m,q⟩,(b m).1 q⟩)
    rintro r ⟨⟨k,hk⟩,hr⟩
    rcases Nat.le_total m k with l | l
    · induction k, l using Nat.le_induction with
      | base => exact hk
      | succ k le ih =>
        apply ih
        rw [← s k]
        exact ⟨hk,t.mono (Nat.add_le_add_left le i) hr⟩
    · clear hr
      induction m, l using Nat.le_induction with
      | base => exact hk
      | succ n _ ih =>
        have u : r ∈ A (n+1) ∩ F (i+n) := (s n).symm ▸ ih
        exact u.1
  refine ⟨V,t.detect_bi (i := i) sub ?_,(project 0).trans z⟩
  intro k
  rw [project]
  exact b k
theorem Tower.eventual_iff (t : Tower R Ω F) :
    Often R F i W ↔ ∃ V, Bi R Ω V ∧ V ∩ F i = W := by
  refine ⟨fun h => h.realize t, ?_⟩
  rintro ⟨V,v,e⟩ n
  refine ⟨max n i,Nat.le_max_left _ _,V ∩ F (max n i),v.restrict (t.within _),?_⟩
  rw [← e]
  exact Set.Subset.antisymm (fun _ q => ⟨q.1.1,q.2⟩)
    (fun _ q => ⟨⟨q.1,t.mono (Nat.le_max_right _ _) q.2⟩,q.2⟩)
end Traces161
end

-- Realize161
section
namespace Traces161
variable {α : Type*} {R : α → α → α → Prop} {W U G Ω : Set α}
    {C : Set (Set α)} {F : ℕ → Set α} {i : ℕ}
def Tested (R : α → α → α → Prop) (Ω : Set α) (C : Set (Set α)) :=
  ∀ a ∈ Ω, ∀ b ∈ Ω, ∀ r ∈ Ω, R a b r → ∃ E ∈ C, a ∈ E ∧ b ∈ E ∧ r ∈ E
theorem Local.bi (h : Local R Ω G W C) (small : G ⊆ Ω) (all : Tested R Ω C) :
    Bi R G W := by
  refine ⟨h.1,?_,?_⟩
  · intro a b r ha hb hr rel
    obtain ⟨E,k,e,f,g⟩ := all _ (small (h.1 ha)) _ (small (h.1 hb)) _ (small hr) rel
    obtain ⟨Y,y,v⟩ := h.2 E k
    exact (v r hr g).mp (y.2.1 ((v a (h.1 ha) e).mpr ha)
      ((v b (h.1 hb) f).mpr hb) ⟨small hr,g⟩ rel)
  · intro a b r ha hb hr rel
    obtain ⟨E,k,e,f,g⟩ := all _ (small ha.1) _ (small hb.1) _ (small hr) rel
    obtain ⟨Y,y,v⟩ := h.2 E k
    have no := @y.2.2 a b r ⟨⟨small ha.1,e⟩,fun p => ha.2 ((v a ha.1 e).mp p)⟩
      ⟨⟨small hb.1,f⟩,fun p => hb.2 ((v b hb.1 f).mp p)⟩ ⟨small hr,g⟩ rel
    exact ⟨hr,fun m => no.2 ((v r hr g).mpr m)⟩
theorem Bi.local_trace (b : Bi R Ω W) (G : Set α) (C : Set (Set α)) :
    Local R Ω G (W ∩ G) C := by
  refine ⟨Set.inter_subset_right,?_⟩
  intro E _
  refine ⟨W ∩ E,restrict_bi b E,?_⟩
  intro r hr re
  exact ⟨fun p => ⟨p.1,hr⟩,fun p => ⟨p.1,re⟩⟩
def Patches (R : α → α → α → Prop) (Ω : Set α) (F : ℕ → Set α)
    (C : Set (Set α)) :=
  ∀ i x, x ∈ F (i+1) \ F i → Extend R Ω (F i) x C
theorem Tower.lift_local (t : Tower R Ω F) (p : Patches R Ω F C)
    (w : Local R Ω (F i) W C) :
    ∃ V, Local R Ω (F (i+1)) V C ∧ V ∩ F i = W := by
  have eq : W ∩ F i = W := Set.Subset.antisymm Set.inter_subset_left
    (fun _ m => ⟨m,w.1 m⟩)
  rcases t.growth i with e | ⟨x,g,e⟩
  · rw [e]
    exact ⟨W,w,eq⟩
  have ok := p i x ⟨e.symm ▸ Set.mem_insert _ _,g.fresh⟩ W w
  rw [e]
  rcases ok with a|b
  · exact ⟨W,a,eq⟩
  · refine ⟨insert x W,b,Set.Subset.antisymm ?_
      (fun _ m => ⟨Set.mem_insert_of_mem _ m,w.1 m⟩)⟩
    exact fun _ m => (Set.mem_insert_iff.mp m.1).resolve_left (fun f => g.fresh (f ▸ m.2))
theorem Tower.realize_local (t : Tower R Ω F) (all : Tested R Ω C)
    (p : Patches R Ω F C) (w : Local R Ω (F i) W C) :
    ∃ V, Bi R Ω V ∧ V ∩ F i = W := by
  have grow (n : ℕ) (l : i ≤ n) : ∃ U, Local R Ω (F n) U C ∧ U ∩ F i = W := by
    induction n, l using Nat.le_induction with
    | base => exact ⟨W,w,Set.Subset.antisymm Set.inter_subset_left
        (fun _ m => ⟨m,w.1 m⟩)⟩
    | succ n le ih =>
      obtain ⟨U,u,f⟩ := ih
      obtain ⟨V,v,e⟩ := t.lift_local p u
      exact ⟨V,v,(absorb (A := V) (t.mono le)).symm.trans (by rw [e,f])⟩
  apply t.eventual_iff.mp
  intro m
  obtain ⟨U,u,f⟩ := grow (max i m) (Nat.le_max_left _ _)
  exact ⟨_,Nat.le_max_right _ _,U,u.bi (t.within _) all,f⟩
theorem Tower.patches_iff (t : Tower R Ω F) (all : Tested R Ω C) :
    Patches R Ω F C ↔ ∀ i W, Local R Ω (F i) W C → ∃ V, Bi R Ω V ∧ V ∩ F i = W := by
  refine ⟨fun p _ _ w => t.realize_local all p w,?_⟩
  intro h i x _ W w
  obtain ⟨V,v,f⟩ := h i W w
  have b := v.local_trace (insert x (F i)) C
  rw [← f]
  by_cases hx : x ∈ V
  · right
    rw [Set.inter_comm,← inter_insert hx,Set.inter_comm]
    exact b
  · left
    have e : V ∩ insert x (F i) = V ∩ F i := by
      exact Set.Subset.antisymm
        (fun _ q => ⟨q.1,(Set.mem_insert_iff.mp q.2).resolve_left (fun u => hx (u ▸ q.1))⟩)
        (fun _ q => ⟨q.1,Set.mem_insert_of_mem _ q.2⟩)
    rwa [e] at b
end Traces161
end

-- Limit161
section
namespace Traces161
variable {α : Type*} {R : α → α → α → Prop} {U Ω : Set α} {x : α} {F : ℕ → Set α}
theorem Tower.detect (t : Tower R Ω F) :
    x ∈ output R Ω U ↔ ∃ n, x ∈ output R (F n) U := by
  constructor
  · have s : U ∩ Ω ⊆ {r | ∃ n, r ∈ output R (F n) U} := by
      intro r hr
      obtain ⟨i,hi⟩ := t.exhaust hr.2
      exact ⟨i,include_cl _ _ _ ⟨hr.1,hi⟩⟩
    have g : Closed R Ω {r | ∃ n, r ∈ output R (F n) U} := by
      rintro a b r ⟨i,hi⟩ ⟨j,hj⟩ hr rel
      obtain ⟨k,hk⟩ := t.exhaust hr
      let n := max (max i j) k
      have left : i ≤ n := (Nat.le_max_left i j).trans (Nat.le_max_left _ _)
      have right : j ≤ n := (Nat.le_max_right i j).trans (Nat.le_max_left _ _)
      exact ⟨n,cl_closed R (F n) (U ∩ F n)
        (output_mono (t.mono left) Set.Subset.rfl hi)
        (output_mono (t.mono right) Set.Subset.rfl hj)
        (t.mono (Nat.le_max_right _ _) hk) rel⟩
    exact fun h => cl_le s g h
  · rintro ⟨i,hi⟩
    exact output_mono (t.within i) Set.Subset.rfl hi
theorem Tower.project (t : Tower R Ω F) (ok : Clear R Ω F U)
    (u : Seeds R Ω U) (m : ℕ) :
    output R Ω U ∩ F m = output R (F m) U := by
  refine Set.Subset.antisymm ?_ (fun _ h =>
    ⟨output_mono (t.within m) Set.Subset.rfl h,output_le _ _ _ h⟩)
  intro r hr
  obtain ⟨i,hi⟩ := t.detect.mp hr.1
  rw [← t.compatible ok u (Nat.le_max_right i m)]
  exact ⟨output_mono (t.mono (Nat.le_max_left i m)) Set.Subset.rfl hi,hr.2⟩
theorem Tower.global_bi (t : Tower R Ω F) (ok : Clear R Ω F U) (u : Seeds R Ω U) :
    Bi R Ω (output R Ω U) := by
  refine ⟨output_le _ _ _,cl_closed _ _ _,?_⟩
  intro a b r ha hb hr rel
  obtain ⟨i,hi⟩ := t.exhaust ha.1
  obtain ⟨j,hj⟩ := t.exhaust hb.1
  obtain ⟨k,hk⟩ := t.exhaust hr
  let n := max (max i j) k
  have left : i ≤ n := (Nat.le_max_left i j).trans (Nat.le_max_left _ _)
  have right : j ≤ n := (Nat.le_max_right i j).trans (Nat.le_max_left _ _)
  have mem : r ∈ F n := t.mono (Nat.le_max_right _ _) hk
  have B := t.local_bi ok u n
  rw [← t.project ok u n] at B
  exact ⟨hr,fun h => (@B.2.2 a b r ⟨t.mono left hi,fun m => ha.2 m.1⟩
    ⟨t.mono right hj,fun m => hb.2 m.1⟩ mem rel).2 ⟨h,mem⟩⟩
theorem Tower.pass_iff (t : Tower R Ω F) :
    Pass R Ω F ↔ ∀ i, Liftable R Ω (F i) := by
  constructor
  · exact fun ok i U u => ⟨output R Ω U,t.global_bi (ok.clear U) u,t.project (ok.clear U) u i⟩
  · exact fun h i _ hx => (h i).exclude (t.within i) (t.within (i+1) hx.1)
theorem Tower.exact (t : Tower R Ω F) :
    Pass R Ω F ↔ ∀ U, Seeds R Ω U →
      Bi R Ω (output R Ω U) ∧ ∀ i, output R Ω U ∩ F i = output R (F i) U := by
  constructor
  · exact fun h _ u => ⟨t.global_bi (h.clear _) u,t.project (h.clear _) u⟩
  · exact fun h => t.pass_iff.mpr (fun i U u => ⟨_,(h U u).1,(h U u).2 i⟩)
end Traces161
end

-- Buffer161
section
namespace Traces161
variable {α : Type*} {R : α → α → α → Prop} {U W Ω : Set α} {x : α} {F : ℕ → Set α}
theorem uniform {A : Type*} (P : A → ℕ → Prop) {s : Set A}
    (fin : s.Finite) (h : ∀ a ∈ s, ∃ n, ∀ j ≥ n, P a j) :
    ∃ n, ∀ j ≥ n, ∀ a ∈ s, P a j := by
  induction s, fin using Set.Finite.induction_on with
  | empty => exact ⟨0,fun _ _ _ e => e.elim⟩
  | @insert a s _ _ ih =>
    obtain ⟨n,hn⟩ := h a (Set.mem_insert _ _)
    obtain ⟨m,hm⟩ := ih (fun b hb => h b (Set.mem_insert_of_mem _ hb))
    refine ⟨max m n,?_⟩
    intro j le b hb
    rcases Set.mem_insert_iff.mp hb with e | old
    · subst b
      exact hn j ((Nat.le_max_right _ _).trans le)
    · exact hm j ((Nat.le_max_left _ _).trans le) b old
theorem Tower.finite (t : Tower R Ω F) (i : ℕ) : (F i).Finite := by
  induction i with
  | zero => rw [t.start]; exact Set.finite_empty
  | succ i ih =>
    rcases t.growth i with e | ⟨x,_,e⟩
    · rw [e]; exact ih
    · rw [e]; exact ih.insert x
theorem Tower.buffer (t : Tower R Ω F) (i : ℕ) :
    ∃ n, ∀ j ≥ n, ∀ Y, Bi R (F j) Y →
      ∃ V, Bi R Ω V ∧ V ∩ F i = Y ∩ F i := by
  let P (W : Set α) (j : ℕ) := (∃ Y, Bi R (F j) Y ∧ Y ∩ F i = W) →
    ∃ V, Bi R Ω V ∧ V ∩ F i = W
  have point : ∀ W ∈ 𝒫 (F i), ∃ n, ∀ j ≥ n, P W j := by
    intro W _
    by_cases h : Often R F i W
    · exact ⟨0,fun _ _ _ => h.realize t⟩
    · obtain ⟨n,stop⟩ := Classical.not_forall.mp h
      exact ⟨n,fun j le y => (stop ⟨j,le,y⟩).elim⟩
  obtain ⟨n,hn⟩ := uniform P (t.finite i).powerset point
  exact ⟨n,fun j le Y y => hn j le (Y ∩ F i) Set.inter_subset_right ⟨Y,y,rfl⟩⟩
theorem sources_restrict {F G : Set α} (small : F ⊆ G) (big : G ⊆ Ω) :
    Sources R Ω F W ⊆ Sources R G F W := by
  rintro r ⟨hr,Y,y,le,mem⟩
  exact ⟨hr,Y ∩ G,y.restrict big,fun _ h => le ⟨h.1.1,h.2⟩,mem,small hr⟩
theorem Tower.buffer_sources (t : Tower R Ω F) (i : ℕ) :
    ∃ n, ∀ j ≥ n, ∀ W, Sources R (F j) (F i) W = Sources R Ω (F i) W := by
  obtain ⟨n,hn⟩ := t.buffer i
  refine ⟨max i n,?_⟩
  intro j le W
  refine Set.Subset.antisymm ?_
    (sources_restrict (t.mono ((Nat.le_max_left _ _).trans le)) (t.within j))
  rintro r ⟨hr,Y,y,sub,mem⟩
  obtain ⟨V,v,e⟩ := hn j ((Nat.le_max_right _ _).trans le) Y y
  exact ⟨hr,V,v,e.symm ▸ sub,(show r ∈ V ∩ F i by rw [e]; exact ⟨mem,hr⟩).1⟩
theorem Tower.buffer_test (t : Tower R Ω F) :
    Pass R Ω F ↔ ∀ i, ∃ j > i, ∀ x ∈ F (i+1) \ F i, ∀ W,
      ¬ Obstruction R (F j) (F i) x W := by
  constructor
  · intro p i
    obtain ⟨n,hn⟩ := t.buffer_sources i
    refine ⟨max (i+1) n,Nat.le_max_left _ _,?_⟩
    intro x hx W obs
    unfold Obstruction at obs
    rw [hn _ (Nat.le_max_right _ _) W] at obs
    exact p i x hx W obs
  · rintro pass i x hx W ⟨b,a,d,hit⟩
    obtain ⟨j,hj,no⟩ := pass i
    exact no x hx W ⟨b,a,d,hit.trans
      (cl_mono (sources_restrict (t.mono (Nat.le_of_lt hj)) (t.within j)) Set.Subset.rfl)⟩
end Traces161
end

-- Pair161
section
namespace Traces161
variable {α : Type*} {R : α → α → α → Prop} {U X Y G Ω : Set α} {F : ℕ → Set α}
def PairTest (R : α → α → α → Prop) (Ω : Set α) (F : ℕ → Set α) : Prop :=
  ∀ X Y, Bi R Ω X → Bi R Ω Y → Clear R Ω F (X ∪ Y)
theorem Bi.seeds_union (a : Bi R Ω X) (b : Bi R Ω Y) : Seeds R Ω (X ∪ Y) := by
  intro r hr
  rcases hr with h | h
  · exact ⟨X,a,fun _ z => Or.inl z,h⟩
  · exact ⟨Y,b,fun _ z => Or.inr z,h⟩
theorem bi_empty (R : α → α → α → Prop) (Ω : Set α) : Bi R Ω ∅ := by
  exact ⟨fun _ h => h.elim,fun _ _ _ a _ _ _ => a.elim,
    fun _ _ _ _ _ r _ => ⟨r, fun h => h.elim⟩⟩
theorem binary_lift (fin : G.Finite) (sub : G ⊆ Ω)
    (pair : ∀ X Y, Bi R Ω X → Bi R Ω Y →
      ∃ V, Bi R Ω V ∧ V ∩ G = output R G (X ∪ Y)) :
    Liftable R Ω G := by
  intro U u
  have build (P : Set α) (fp : P.Finite) (le : P ⊆ U ∩ G) :
      ∃ V, Bi R Ω V ∧ P ⊆ V ∧ V ∩ G ⊆ output R G U := by
    induction P, fp using Set.Finite.induction_on with
    | empty => exact ⟨∅,bi_empty _ _,Set.Subset.rfl,fun _ h => h.1.elim⟩
    | @insert r P _ _ ih =>
      have mem := le (Set.mem_insert _ _)
      obtain ⟨X,a,old,x⟩ := ih ((Set.subset_insert r P).trans le)
      obtain ⟨Y,b,y,new⟩ := u mem.1
      obtain ⟨V,v,e⟩ := pair X Y a b
      have step : (X ∪ Y) ∩ G ⊆ V ∩ G := by
        rw [e]
        exact include_cl _ _ _
      refine ⟨V,v,?_,?_⟩
      · intro q hq
        have g := (le hq).2
        apply (show q ∈ X ∪ Y → q ∈ V from fun z => (step ⟨z,g⟩).1)
        rcases Set.mem_insert_iff.mp hq with h | h
        · exact Or.inr (h.symm ▸ new)
        · exact Or.inl (old h)
      · rw [e]
        apply cl_le _ (cl_closed _ _ _)
        rintro q ⟨l|l,g⟩
        · exact x ⟨l,g⟩
        · exact include_cl _ _ _ ⟨y l,g⟩
  obtain ⟨V,v,all,upper⟩ := build (U ∩ G) (fin.subset Set.inter_subset_right) Set.Subset.rfl
  exact ⟨V,v,Set.Subset.antisymm upper
    (cl_le (fun _ z => ⟨all z,z.2⟩) (v.restrict sub).2.1)⟩
theorem Tower.pairs (t : Tower R Ω F) :
    Pass R Ω F ↔ PairTest R Ω F := by
  refine ⟨fun h _ _ _ _ => h.clear _,?_⟩
  intro h
  apply t.pass_iff.mpr
  intro i
  apply binary_lift (t.finite i) (t.within i)
  intro X Y a b
  have u := a.seeds_union b
  exact ⟨_,t.global_bi (h X Y a b) u,t.project (h X Y a b) u i⟩
end Traces161
end

-- Raise161
section
namespace Traces161
variable {α : Type*} {R : α → α → α → Prop} {W U V G E Ω : Set α}
    {C : Set (Set α)} {F : ℕ → Set α} {i : ℕ} {x : α}
def Raises (R : α → α → α → Prop) (Ω G : Set α) (x : α) (E : Set α) :=
  ∀ Y Z, Bi R (Ω ∩ E) Y → Bi R (Ω ∩ E) Z → x ∈ Y → Y ∩ G ⊆ Z →
    ∃ V, Bi R (Ω ∩ E) V ∧ x ∈ V ∧ V ∩ G = Z ∩ G
theorem raises_of_projection (subG : G ∩ E ⊆ Ω ∩ E)
    (join : ∀ A B, Bi R (Ω ∩ E) A → Bi R (Ω ∩ E) B → ∃ V,
      Bi R (Ω ∩ E) V ∧ A ⊆ V ∧ B ⊆ V ∧ V ∩ (G ∩ E) = output R (G ∩ E) (A ∪ B)) :
    Raises R Ω G x E := by
  intro Y Z y z hx sub
  obtain ⟨V,v,a,b,e⟩ := join Y Z y z
  have up : output R (G ∩ E) (Y ∪ Z) ⊆ Z :=
    cl_le (by
      rintro r ⟨u|u,m,_⟩
      · exact sub ⟨u,m⟩
      · exact u) (fun _ _ _ l k r h => z.2.1 l k
        (subG r) h)
  refine ⟨V,v,a hx,Set.Subset.antisymm ?_ (fun _ h => ⟨b h.1,h.2⟩)⟩
  intro r hr
  have m : r ∈ V ∩ (G ∩ E) := ⟨hr.1,hr.2,(v.1 hr.1).2⟩
  rw [e] at m
  exact ⟨up m,hr.2⟩
theorem Tower.raises (t : Tower R (Ω ∩ E) (fun n => F n ∩ E))
    (p : Pass R (Ω ∩ E) (fun n => F n ∩ E)) : Raises R Ω (F i) x E := by
  apply raises_of_projection (t.within i)
  intro A B a b
  have u := a.seeds_union b
  exact ⟨_,t.global_bi (p.clear _) u,
    fun _ m => include_cl _ _ _ ⟨Or.inl m,a.1 m⟩,
    fun _ m => include_cl _ _ _ ⟨Or.inr m,b.1 m⟩,t.project (p.clear _) u i⟩
def Upward (R : α → α → α → Prop) (Ω : Set α) (F : ℕ → Set α)
    (C : Set (Set α)) :=
  ∀ i x, x ∈ F (i+1) \ F i → ∀ E ∈ C, Raises R Ω (F i) x E
theorem push (old : Local R Ω G W C)
    (full : Local R Ω (insert x G) U C)
    (can : ∀ E ∈ C, Raises R Ω G x E)
    (mem : x ∈ U) (le : U ∩ G ⊆ W) (fresh : x ∉ G) :
    Local R Ω (insert x G) (insert x W) C := by
  refine ⟨Set.insert_subset (Set.mem_insert _ _) (old.1.trans (Set.subset_insert _ _)),?_⟩
  intro E k
  by_cases xe : x ∈ E
  · obtain ⟨Y,y,f⟩ := full.2 E k
    obtain ⟨Z,z,h⟩ := old.2 E k
    have sub : Y ∩ G ⊆ Z := by
      intro r hr
      have re := (y.1 hr.1).2
      exact (h _ hr.2 re).mpr (le ⟨(f _ (Set.mem_insert_of_mem _ hr.2) re).mp hr.1,hr.2⟩)
    obtain ⟨V,v,m,e⟩ := can E k Y Z y z ((f _ (Set.mem_insert _ _) xe).mpr mem) sub
    refine ⟨V,v,?_⟩
    intro r hr re
    rcases Set.mem_insert_iff.mp hr with l|u
    · subst r
      exact ⟨fun _ => Set.mem_insert _ _,fun _ => m⟩
    · have ne : r ≠ x := fun a => fresh (a ▸ u)
      rw [Set.mem_insert_iff,or_iff_right ne,← h r u re]
      exact ⟨fun t => (show r ∈ Z ∩ G by rw [← e]; exact ⟨t,u⟩).1,
        fun t => (show r ∈ V ∩ G by rw [e]; exact ⟨t,u⟩).1⟩
  · exact ((old.2 E k).off xe).2
end Traces161
end

-- Upper161
section
namespace Traces161
variable {α : Type*} {R : α → α → α → Prop} {W U V G Ω : Set α}
    {C : Set (Set α)} {F : ℕ → Set α} {i : ℕ} {x : α}
structure Least (R : α → α → α → Prop) (Ω G U W : Set α) (C : Set (Set α)) : Prop where
  valid : Local R Ω G W C
  bound : U ∩ G ⊆ W
  small : ∀ ⦃V⦄, Local R Ω G V C → U ∩ G ⊆ V → W ⊆ V
theorem Least.unique (u : Least R Ω G U W C) (v : Least R Ω G U V C) : W = V :=
  Set.Subset.antisymm (u.small v.valid v.bound) (v.small u.valid u.bound)
theorem Least.more (b : Least R Ω G U W C)
    (u : Seeds R Ω U) (fresh : x ∉ G) (merge : Extend R Ω G x C)
    (can : ∀ E ∈ C, Raises R Ω G x E) :
    ∃ V, Least R Ω (insert x G) U V C ∧ V ∩ G = W := by
  have lower : ∀ V, Local R Ω (insert x G) V C → U ∩ insert x G ⊆ V → W ⊆ V := by
    intro V v h
    have old := v.drop (Set.subset_insert x G)
    have cover : U ∩ G ⊆ V ∩ G :=
      fun _ p => ⟨h ⟨p.1,Set.mem_insert_of_mem _ p.2⟩,p.2⟩
    exact (b.small old cover).trans Set.inter_subset_left
  by_cases zero : x ∉ U ∧ Local R Ω (insert x G) W C
  · have ub : U ∩ insert x G ⊆ W := fun _ h => b.bound
      ⟨h.1,(Set.mem_insert_iff.mp h.2).resolve_left (fun e => zero.1 (e ▸ h.1))⟩
    exact ⟨W,⟨zero.2,ub,fun _ => lower _⟩,Set.Subset.antisymm Set.inter_subset_left
      (fun _ m => ⟨m,b.valid.1 m⟩)⟩
  have valid : Local R Ω (insert x G) (insert x W) C := by
    by_cases inU : x ∈ U
    · obtain ⟨Y,y,s,p⟩ := u inU
      apply push b.valid (y.local_trace (insert x G) C) can ⟨p,Set.mem_insert _ _⟩ _ fresh
      exact fun _ h => b.bound ⟨s h.1.1,h.2⟩
    · exact (merge W b.valid).resolve_left (fun v => zero ⟨inU,v⟩)
  have ub : U ∩ insert x G ⊆ insert x W := by
    intro r h
    rcases Set.mem_insert_iff.mp h.2 with e|l
    · exact Set.mem_insert_iff.mpr (.inl e)
    · exact Set.mem_insert_of_mem _ (b.bound ⟨h.1,l⟩)
  refine ⟨insert x W,⟨valid,ub,?_⟩,Set.Subset.antisymm ?_
    (fun _ h => ⟨Set.mem_insert_of_mem _ h,b.valid.1 h⟩)⟩
  · intro V v h
    have incl := lower V v h
    apply Set.insert_subset _ incl
    by_contra miss
    apply zero
    refine ⟨fun p => miss (h ⟨p,Set.mem_insert _ _⟩),?_⟩
    refine ⟨b.valid.1.trans (Set.subset_insert _ _),?_⟩
    intro E k
    have wb := b.valid.2 E k
    by_cases xe : x ∈ E
    · obtain ⟨Y,y,f⟩ := wb
      obtain ⟨Z,z,m⟩ := v.2 E k
      by_cases a : x ∈ Y
      ·
        have neg : x ∈ (Ω ∩ E) \ Z :=
          ⟨y.1 a,fun c => miss ((m _ (Set.mem_insert _ _) xe).mp c)⟩
        have rev : ((Ω ∩ E) \ Z) ∩ G ⊆ (Ω ∩ E) \ Y := by
          intro r h'
          have re := h'.1.1.2
          exact ⟨h'.1.1,fun p => h'.1.2
            ((m r (Set.mem_insert_of_mem _ h'.2) re).mpr (incl ((f _ h'.2 re).mp p)))⟩
        obtain ⟨J,j,jx,je⟩ := can E k _ _ z.flip y.flip neg rev
        refine ⟨_,j.flip,?_⟩
        intro r hr re
        rcases Set.mem_insert_iff.mp hr with e|g
        · subst r
          exact ⟨fun p => (p.2 jx).elim,fun p => (fresh (b.valid.1 p)).elim⟩
        · constructor
          · intro p
            apply (f r g re).mp
            by_contra no
            exact p.2 (show r ∈ J ∩ G by rw [je]; exact ⟨⟨p.1,no⟩,g⟩).1
          · intro p
            have y' := (f r g re).mpr p
            exact ⟨y.1 y',fun u' => (show r ∈ ((Ω ∩ E) \ Y) ∩ G by
              rw [← je]; exact ⟨u',g⟩).1.2 y'⟩
      exact ⟨Y,y,by
        intro r hr re
        rcases Set.mem_insert_iff.mp hr with e | g
        · subst r
          exact ⟨fun p => (a p).elim,fun p => (fresh (b.valid.1 p)).elim⟩
        · exact f r g re⟩
    · exact (wb.off xe).1
  · exact fun _ m => (Set.mem_insert_iff.mp m.1).resolve_left (fun e => fresh (e ▸ m.2))
end Traces161
end

-- Assemble161
section
namespace Traces161
variable {α : Type*} {R : α → α → α → Prop} {W U V G Ω : Set α}
    {C : Set (Set α)} {F : ℕ → Set α} {i : ℕ} {x : α}
theorem Tower.advance (t : Tower R Ω F) (p : Patches R Ω F C) (a : Upward R Ω F C)
    (u : Seeds R Ω U) (l : Least R Ω (F i) U W C) :
    ∃ V, Least R Ω (F (i+1)) U V C ∧ V ∩ F i = W := by
  rcases t.growth i with e|⟨x,g,e⟩
  · rw [e]
    exact ⟨W,l,Set.Subset.antisymm Set.inter_subset_left (fun _ z => ⟨z,l.valid.1 z⟩)⟩
  · have m : x ∈ F (i+1) \ F i := ⟨e.symm ▸ Set.mem_insert _ _,g.fresh⟩
    rw [e]
    exact l.more u g.fresh (p i x m) (a i x m)
theorem Tower.chain_least (t : Tower R Ω F) (p : Patches R Ω F C) (a : Upward R Ω F C)
    (u : Seeds R Ω U) :
    ∃ A : ℕ → Set α, (∀ i, Least R Ω (F i) U (A i) C) ∧
      ∀ i, A (i+1) ∩ F i = A i := by
  have init : Least R Ω (F 0) U ∅ C := by
    rw [t.start]
    refine ⟨⟨Set.Subset.rfl,?_⟩,fun _ h => h.2,fun _ _ _ _ h => h.elim⟩
    exact fun _ _ => ⟨∅,bi_empty _ _,fun _ h _ => h.elim⟩
  let T (k : ℕ) := {V // Least R Ω (F k) U V C}
  let follow (k : ℕ) (V : T k) : T (k+1) :=
    ⟨(t.advance p a u V.2).choose,(t.advance p a u V.2).choose_spec.1⟩
  let A : (k : ℕ) → T k := Nat.rec (motive := T) (⟨∅,init⟩ : T 0) follow
  exact ⟨fun k => (A k).1,fun k => (A k).2,fun k => (t.advance p a u (A k).2).choose_spec.2⟩
theorem Tower.unite (t : Tower R Ω F) (all : Tested R Ω C)
    {A : ℕ → Set α} (b : ∀ i, Least R Ω (F i) U (A i) C)
    (s : ∀ i, A (i+1) ∩ F i = A i) :
    ∃ V, Bi R Ω V ∧ ∀ i, V ∩ F i = A i := by
  let V : Set α := {r | ∃ k, r ∈ A k}
  have sub : V ⊆ Ω := by
    rintro r ⟨k,hk⟩
    exact t.within _ ((b k).valid.1 hk)
  have project (m : ℕ) : V ∩ F m = A m := by
    refine Set.Subset.antisymm ?_ (fun _ q => ⟨⟨m,q⟩,(b m).valid.1 q⟩)
    rintro r ⟨⟨k,hk⟩,hr⟩
    rcases Nat.le_total m k with l | l
    · induction k, l using Nat.le_induction with
      | base => exact hk
      | succ k le ih =>
        apply ih
        rw [← s k]
        exact ⟨hk,t.mono le hr⟩
    · clear hr
      induction m, l using Nat.le_induction with
      | base => exact hk
      | succ n _ ih =>
        have z : r ∈ A (n+1) ∩ F n := (s n).symm ▸ ih
        exact z.1
  refine ⟨V,t.detect_bi (i := 0) sub ?_,project⟩
  intro k
  rw [project]
  exact (b _).valid.bi (t.within _) all
theorem Tower.least (t : Tower R Ω F) (all : Tested R Ω C)
    (p : Patches R Ω F C) (a : Upward R Ω F C) (u : Seeds R Ω U) :
    ∃ V, Bi R Ω V ∧ U ⊆ V ∧ (∀ X, Bi R Ω X → U ⊆ X → V ⊆ X) ∧
      ∀ i, Least R Ω (F i) U (V ∩ F i) C := by
  obtain ⟨A,b,s⟩ := t.chain_least p a u
  obtain ⟨V,v,e⟩ := t.unite all b s
  refine ⟨V,v,?_,?_,fun i => (e i).symm ▸ b i⟩
  · intro r hr
    obtain ⟨Y,y,_,m⟩ := u hr
    obtain ⟨i,k⟩ := t.exhaust (y.1 m)
    exact (show r ∈ V ∩ F i by rw [e i]; exact (b i).bound ⟨hr,k⟩).1
  · intro X l incl r hr
    obtain ⟨i,k⟩ := t.exhaust (v.1 hr)
    have h := (b i).small (l.local_trace _ _) (fun _ z => ⟨incl z.1,z.2⟩)
    exact (h (show r ∈ A i by rw [← e i]; exact ⟨hr,k⟩)).1
end Traces161
end

-- Project161
section
namespace Traces161
variable {α : Type*} {R : α → α → α → Prop} {W U V Ω : Set α}
    {C : Set (Set α)} {F : ℕ → Set α}
structure Join (R : α → α → α → Prop) (Ω : Set α) (F : ℕ → Set α) (U V : Set α) : Prop where
  valid : Bi R Ω V
  bound : U ⊆ V
  least : ∀ ⦃W⦄, Bi R Ω W → U ⊆ W → V ⊆ W
  project : ∀ i, ∀ ⦃W⦄, Bi R Ω W → U ∩ F i ⊆ W → V ∩ F i ⊆ W
def Projective (R : α → α → α → Prop) (Ω : Set α) (F : ℕ → Set α) : Prop :=
  ∀ U, Seeds R Ω U → ∃ V, Join R Ω F U V
theorem Tower.patch_projective (t : Tower R Ω F) (all : Tested R Ω C)
    (p : Patches R Ω F C) (a : Upward R Ω F C) : Projective R Ω F := by
  intro U u
  obtain ⟨V,v,h,j,b⟩ := t.least all p a u
  refine ⟨V,v,h,fun _ => j _,?_⟩
  intro i W w s
  exact ((b i).small (w.local_trace _ _) (fun _ m => ⟨s m,m.2⟩)).trans Set.inter_subset_left
theorem Tower.pass_projective (t : Tower R Ω F) (h : Pass R Ω F) :
    Projective R Ω F := by
  intro U u
  have within : U ⊆ Ω := by
    intro r hr
    obtain ⟨Y,y,_,m⟩ := u hr
    exact y.1 m
  refine ⟨output R Ω U,t.global_bi (h.clear _) u,
    fun _ m => include_cl _ _ _ ⟨m,within m⟩,?_,?_⟩
  · intro W w s
    exact cl_le (Set.inter_subset_left.trans s) w.2.1
  · intro i W w s
    rw [t.project (h.clear _) u]
    exact cl_le s (fun _ _ _ k l r rel => w.2.1 k l (t.within i r) rel)
structure Lower (R : α → α → α → Prop) (Ω : Set α) (A : Set (Set α)) (V : Set α) : Prop where
  valid : Bi R Ω V
  bound : ∀ ⦃W⦄, W ∈ A → V ⊆ W
  greatest : ∀ ⦃W⦄, Bi R Ω W → (∀ ⦃Y⦄, Y ∈ A → W ⊆ Y) → W ⊆ V
theorem Projective.lower (p : Projective R Ω F) {A : Set (Set α)}
    (family : ∀ ⦃Y⦄, Y ∈ A → Bi R Ω Y) :
    ∃ V, Lower R Ω A V ∧
      ∀ i, ∀ W, Bi R Ω W → (∀ ⦃Y⦄, Y ∈ A → W ∩ F i ⊆ Y) → W ∩ F i ⊆ V := by
  let U := {r | ∃ Y ∈ A, r ∈ Ω \ Y}
  have u : Seeds R Ω U := by
    rintro r ⟨Y,y,h⟩
    exact ⟨Ω \ Y,(family y).flip,fun _ k => ⟨Y,y,k⟩,h⟩
  obtain ⟨J,j⟩ := p _ u
  refine ⟨Ω \ J,⟨j.valid.flip,?_,?_⟩,?_⟩
  · intro Y y r m
    by_contra no
    exact m.2 (j.bound ⟨Y,y,m.1,no⟩)
  · intro W w h r m
    have le : U ⊆ Ω \ W := by
      rintro s ⟨Y,y,k,n⟩
      exact ⟨k,fun z => n (h y z)⟩
    exact ⟨w.1 m,fun k => (j.least w.flip le k).2 m⟩
  · intro i W w h r m
    have le : U ∩ F i ⊆ Ω \ W := by
      rintro s ⟨⟨Y,y,k,n⟩,e⟩
      exact ⟨k,fun z => n (h y ⟨z,e⟩)⟩
    exact ⟨w.1 m.1,fun k => (j.project i w.flip le ⟨k,m.2⟩).2 m.1⟩
end Traces161
end

-- Retain161
section
namespace Traces161
variable {α : Type*} {R : α → α → α → Prop} {A : Set (Set α)} {W M Ω : Set α}
    {F : ℕ → Set α} {x s : α}
structure Change (R : α → α → α → Prop) (Ω : Set α) (s : α) where
  act : Set α → Set α
  pos : α → α
  valid : ∀ ⦃W⦄, Bi R Ω W → Bi R Ω (act W)
  off : ∀ ⦃W⦄, Bi R Ω W → ∀ ⦃r⦄, r ∈ Ω → r ≠ s → (pos r ∈ act W ↔ r ∈ W)
  flip : ∀ ⦃W⦄, Bi R Ω W → (s ∈ act W ↔ s ∉ W)
  singleton : Bi R Ω {s}
  back : ∀ ⦃W⦄, Bi R Ω W → act (act W) = W
  mono : ∀ ⦃U V⦄, Bi R Ω U → Bi R Ω V → (s ∈ U ↔ s ∈ V) → U ⊆ V → act U ⊆ act V
def Agrees (A : Set (Set α)) (s : α) :=
  ∀ ⦃X⦄, X ∈ A → ∀ ⦃Y⦄, Y ∈ A → (s ∈ X ↔ s ∈ Y)
theorem Lower.simple (m : Lower R Ω A M) (one : Bi R Ω {s})
    (same : Agrees A s) (w : W ∈ A) : s ∈ M ↔ s ∈ W := by
  refine ⟨fun h => m.bound w h,fun h => ?_⟩
  have sub : {s} ⊆ M := m.greatest one (fun _ y => Set.singleton_subset_iff.mpr ((same w y).mp h))
  exact sub (Set.mem_singleton _)
theorem Change.image_lower (g : Change R Ω s) (p : Projective R Ω F)
    (family : ∀ ⦃Y⦄, Y ∈ A → Bi R Ω Y) (ne : A.Nonempty)
    (same : Agrees A s) (m : Lower R Ω A M) :
    Lower R Ω (g.act '' A) (g.act M) := by
  obtain ⟨W,w⟩ := ne
  obtain ⟨B,h,_⟩ := p.lower (A := g.act '' A) (by
    rintro _ ⟨Y,y,rfl⟩
    exact g.valid (family y))
  have agree : Agrees (g.act '' A) s := by
    rintro _ ⟨X,x,rfl⟩ _ ⟨Y,y,rfl⟩
    rw [g.flip (family x),g.flip (family y),same x y]
  have sub : ∀ ⦃Y⦄, Y ∈ A → g.act M ⊆ g.act Y :=
    fun _ y => g.mono m.valid (family y) (m.simple g.singleton same y) (m.bound y)
  have st : g.act B ⊆ M := by
    apply m.greatest (g.valid h.valid)
    intro Y y
    have mem : g.act Y ∈ g.act '' A := ⟨Y,y,rfl⟩
    have le := g.mono h.valid (g.valid (family y)) (h.simple g.singleton agree mem) (h.bound mem)
    rwa [g.back (family y)] at le
  have e : s ∈ g.act B ↔ s ∈ M := by
    rw [g.flip h.valid, h.simple g.singleton agree (show g.act W ∈ g.act '' A from ⟨W,w,rfl⟩),
      g.flip (family w),not_not,m.simple g.singleton same w]
  have high := g.mono (g.valid h.valid) m.valid e st
  rw [g.back h.valid] at high
  refine ⟨g.valid m.valid,?_,fun _ y k => (h.greatest y k).trans high⟩
  rintro _ ⟨Y,y,rfl⟩
  exact sub y
end Traces161
end

-- Route161
section
namespace Traces161
variable {α : Type*} {R : α → α → α → Prop} {A : Set (Set α)}
    {W M Ω D : Set α} {F : ℕ → Set α} {x s : α}
inductive Route (R : α → α → α → Prop) (Ω : Set α) : Set α → α → Prop
  | done {D : Set α} {x : α} (simple : Bi R Ω {x}) : Route R Ω D x
  | move {D : Set α} {x s : α} (g : Change R Ω s)
      (here : x ∈ Ω) (away : x ≠ s) (use : s ∈ D)
      (tail : Route R Ω (g.pos '' {r | r ∈ D ∧ r ∈ Ω ∧ r ≠ s}) (g.pos x)) :
      Route R Ω D x
theorem Route.keep (p : Projective R Ω F) (route : Route R Ω D x)
    (family : ∀ ⦃Y⦄, Y ∈ A → Bi R Ω Y) (ne : A.Nonempty)
    (same : ∀ r ∈ D, Agrees A r) (m : Lower R Ω A M)
    (all : ∀ ⦃Y⦄, Y ∈ A → x ∈ Y) : x ∈ M := by
  induction route generalizing A M with
  | done simple =>
    exact m.greatest simple (fun _ y => Set.singleton_subset_iff.mpr (all y)) (Set.mem_singleton _)
  | move g here away use _ ih =>
    have mm := g.image_lower p family ne (same _ use) m
    apply (g.off m.valid here away).mp
    refine ih ?_ ?_ ?_ mm ?_
    · rintro _ ⟨Y,y,rfl⟩
      exact g.valid (family y)
    · obtain ⟨Y,y⟩ := ne
      exact ⟨_,Y,y,rfl⟩
    · rintro _ ⟨r,⟨d,k,n⟩,rfl⟩ _ ⟨X,u,rfl⟩ _ ⟨Y,v,rfl⟩
      rw [g.off (family u) k n,g.off (family v) k n]
      exact same r d u v
    · rintro _ ⟨Y,y,rfl⟩
      exact (g.off (family y) here away).mpr (all y)
def Before (R : α → α → α → Prop) (G : Set α) (x : α) : Set α :=
  {a | a ∈ G ∧ ∃ b ∈ G, R a b x}
def Guided (R : α → α → α → Prop) (Ω : Set α) (F : ℕ → Set α) :=
  ∀ i x, x ∈ F (i+1) \ F i → Route R Ω (Before R (F i) x) x
theorem agreement {V G : Set α} (s : G ⊆ Ω) (k : Bi R Ω V) (x0 : x ∉ V) (here : x ∈ Ω)
    (family : ∀ ⦃Y⦄, Y ∈ A → Bi R Ω Y) (present : ∀ ⦃Y⦄, Y ∈ A → x ∈ Y)
    (small : ∀ ⦃Y⦄, Y ∈ A → Y ∩ G ⊆ V) :
    ∀ r ∈ Before R G x, Agrees A r := by
  rintro r ⟨hr,b,hb,ab⟩
  have eq : ∀ ⦃Y⦄, Y ∈ A → (r ∈ Y ↔ r ∈ V) := by
    intro Y y
    refine ⟨fun a => small y ⟨a,hr⟩,fun a => ?_⟩
    by_contra miss
    have boff : b ∉ Y := fun z => x0 (k.2.1 a (small y ⟨z,hb⟩) here ab)
    exact (@(family y).2.2 r b x ⟨s hr,miss⟩ ⟨s hb,boff⟩ here ab).2 (present y)
  exact fun _ u _ v => (eq u).trans (eq v).symm
end Traces161
end

-- Semilaw161
section
namespace Traces161
variable {α : Type*} {R : α → α → α → Prop} {A : Set (Set α)}
    {X M K J Ω S : Set α} {F : ℕ → Set α}
theorem Tower.semidistrib (t : Tower R Ω F) (p : Projective R Ω F)
    (g : Guided R Ω F) (cut : ∀ i x, x ∈ S → x ∈ F (i+1) \ F i → F (i+1) ⊆ S)
    (family : ∀ ⦃Y⦄, Y ∈ A → Bi R Ω Y) (ne : A.Nonempty)
    (m : Lower R Ω A M)
    (same : ∀ ⦃Y⦄, Y ∈ A → ∃ V, Join R Ω F (X ∪ Y) V ∧ V ∩ S = J)
    (j : Join R Ω F (X ∪ M) K) : K ∩ S = J := by
  obtain ⟨B,b⟩ := ne
  obtain ⟨V,v,e⟩ := same b
  have le : K ⊆ V := j.least v.valid (by
    rintro r (u|w)
    · exact v.bound (Or.inl u)
    · exact v.bound (Or.inr (m.bound b w)))
  have through (i : ℕ) : J ∩ F i ⊆ K := by
    induction i with
    | zero =>
      rw [t.start]
      exact fun _ h => h.2.elim
    | succ i ih =>
      intro x hx
      by_cases was : x ∈ F i
      · exact ih ⟨hx.1,was⟩
      have new : x ∈ F (i+1) \ F i := ⟨hx.2,was⟩
      have xs := (show x ∈ V ∩ S from e.symm ▸ hx.1).2
      have old : F i ⊆ S := (t.incl i).trans (cut i x xs new)
      have small : ∀ ⦃Y⦄, Y ∈ A → Y ∩ F i ⊆ K := by
        intro Y y r hr
        obtain ⟨L,l,f⟩ := same y
        exact ih ⟨show r ∈ J by rw [← f]; exact ⟨l.bound (.inr hr.1),old hr.2⟩,hr.2⟩
      by_contra miss
      have must : ∀ ⦃Y⦄, Y ∈ A → x ∈ Y := by
        intro Y y
        obtain ⟨L,l,f⟩ := same y
        by_contra no
        have sub : (X ∪ Y) ∩ F (i+1) ⊆ K := by
          rintro r ⟨u|w,z⟩
          · exact j.bound (.inl u)
          · apply small y
            refine ⟨w,?_⟩
            rcases t.growth i with stay|⟨a,_,step⟩
            · exact stay ▸ z
            · have samex : x = a := (Set.mem_insert_iff.mp
                (show x ∈ insert a (F i) by rw [← step]; exact hx.2)).resolve_right was
              rw [step,← samex] at z
              exact (Set.mem_insert_iff.mp z).resolve_left (fun eq => no (eq ▸ w))
        have v' : x ∈ L := (show x ∈ L ∩ S from f.symm ▸ hx.1).1
        exact miss (l.project (i+1) j.valid sub ⟨v',hx.2⟩)
      have same_old := agreement (t.within i) j.valid miss (t.within (i+1) hx.2)
        family must small
      have xm := (g i x new).keep p family ⟨B,b⟩ same_old m must
      exact miss (j.bound (Or.inr xm))
  rw [← e]
  refine Set.Subset.antisymm (fun _ q => ⟨le q.1,q.2⟩) ?_
  intro r hr
  obtain ⟨i,u⟩ := t.exhaust (v.valid.1 hr.1)
  exact ⟨through i ⟨e ▸ hr,u⟩,hr.2⟩
theorem Tower.prefix_cut (t : Tower R Ω F) (n i : ℕ) (x : α)
    (m : x ∈ F n) (h : x ∈ F (i+1) \ F i) : F (i+1) ⊆ F n := by
  rcases Nat.lt_or_ge i n with yes|no
  · exact t.mono yes
  · exact (h.2 (t.mono no m)).elim
end Traces161
end

-- Quotient162
section
noncomputable section
namespace Traces161
variable {A B : Type*} [CompleteLattice A] [PartialOrder B]
def Separates (A : Type*) [CompleteLattice A] : Prop :=
  ∀ x y : A, x ≠ y →
    ∃ (k : ℕ) (Q : CompleteLattice (Fin k)),
      letI := Q
      ∃ f : CompleteLatticeHom A (Fin k), Function.Surjective f ∧ f x ≠ f y
structure Projects (f : A → B) : Prop where
  onto : Function.Surjective f
  mono : Monotone f
  upper : ∀ (T : Set A) (b : B), (∀ a ∈ T, f a ≤ b) → f (sSup T) ≤ b
  lower : ∀ (T : Set A) (b : B), (∀ a ∈ T, b ≤ f a) → b ≤ f (sInf T)
variable {f : A → B}
theorem Projects.lub (p : Projects f) (T : Set A) :
    IsLUB (f '' T) (f (sSup T)) := by
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    exact p.mono (le_sSup hx)
  · intro b hb
    exact p.upper T b fun a h => hb (Set.mem_image_of_mem f h)
theorem Projects.glb (p : Projects f) (T : Set A) :
    IsGLB (f '' T) (f (sInf T)) := by
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    exact p.mono (sInf_le hx)
  · intro b hb
    exact p.lower T b fun a h => hb (Set.mem_image_of_mem f h)
abbrev Projects.lattice (p : Projects f) : CompleteLattice B := by
  letI : SupSet B := ⟨fun U => f (sSup (f ⁻¹' U))⟩
  apply completeLatticeOfSup
  intro U
  have eq : f '' (f ⁻¹' U) = U := Set.image_preimage_eq _ p.onto
  change IsLUB U (f (sSup (f ⁻¹' U)))
  have h := p.lub (f ⁻¹' U)
  rw [eq] at h
  exact h
def Projects.hom (p : Projects f) :
    letI := p.lattice
    CompleteLatticeHom A B := by
  letI := p.lattice
  exact
    { toFun := f
      map_sSup' := fun T => (p.lub T).unique (isLUB_sSup _)
      map_sInf' := fun T => (p.glb T).unique (isGLB_sInf _) }
theorem Projects.along (p : Projects f) {x y : A} (ne : f x ≠ f y)
    {D : Type*} (e : D ≃ B) :
    ∃ Q : CompleteLattice D, letI := Q
      ∃ h : CompleteLatticeHom A D, Function.Surjective h ∧ h x ≠ h y := by
  let _ := p.lattice
  let Q := e.completeLattice
  let _ := Q
  let iso : D ≃o B := { e with map_rel_iff' := Iff.rfl }
  let g := CompleteLatticeHom.OrderIso.toCompleteLatticeHom iso.symm
  refine ⟨Q,g.comp p.hom,iso.symm.surjective.comp p.onto,?_⟩
  exact fun h => ne (iso.symm.injective h)
theorem Projects.distinguish [Finite B] (p : Projects f) {x y : A} (ne : f x ≠ f y) :
    ∃ (k : ℕ) (Q : CompleteLattice (Fin k)),
      letI := Q
      ∃ h : CompleteLatticeHom A (Fin k), Function.Surjective h ∧ h x ≠ h y := by
  classical
  let _ := Fintype.ofFinite B
  exact ⟨_,p.along ne (Fintype.equivFin B).symm⟩
end Traces161
end
end

-- ColorLattice162
section
noncomputable section
namespace Traces161
variable {α : Type*} {R : α → α → α → Prop} {Ω : Set α} {F : ℕ → Set α}
abbrev Coloring (R : α → α → α → Prop) (Ω : Set α) :=
  {V : Set α // Bi R Ω V}
def coverOf (T : Set (Coloring R Ω)) : Set α :=
  {r | ∃ Y ∈ T, r ∈ Y.val}
theorem coverOf_seeds (T : Set (Coloring R Ω)) : Seeds R Ω (coverOf T) := by
  rintro r ⟨Y,h,m⟩
  exact ⟨Y.val,Y.property,fun _ v => ⟨Y,h,v⟩,m⟩
def Projective.atTop (p : Projective R Ω F) (T : Set (Coloring R Ω)) :
    Coloring R Ω :=
  ⟨(p _ (coverOf_seeds T)).choose,(p _ (coverOf_seeds T)).choose_spec.valid⟩
theorem Projective.topSpec (p : Projective R Ω F) (T : Set (Coloring R Ω)) :
    Join R Ω F (coverOf T) (p.atTop T).val :=
  (p _ (coverOf_seeds T)).choose_spec
abbrev Projective.lattice (p : Projective R Ω F) : CompleteLattice (Coloring R Ω) := by
  letI : SupSet (Coloring R Ω) := ⟨p.atTop⟩
  apply completeLatticeOfSup
  intro T
  have q := p.topSpec T
  refine ⟨?_,?_⟩
  · intro Y y r hr
    exact q.bound ⟨Y,y,hr⟩
  · intro Y y
    apply q.least Y.property
    rintro r ⟨Z,z,m⟩
    exact (show Z.val ⊆ Y.val from y z) m
lemma Projective.sSupSpec (p : Projective R Ω F) (T : Set (Coloring R Ω)) :
    letI := p.lattice
    Join R Ω F (coverOf T) (sSup T).val :=
  p.topSpec T
def visible (S : Set α) (W : Coloring R Ω) := W.val ∩ S
abbrev Traces (R : α → α → α → Prop) (Ω S : Set α) :=
  Set.range (visible (R := R) (Ω := Ω) S)
def restrictColor (S : Set α) (W : Coloring R Ω) : Traces R Ω S :=
  ⟨visible S W,W,rfl⟩
theorem finite_traces {S : Set α} (small : S.Finite) : Finite (Traces R Ω S) := by
  have le : Set.range (visible (R := R) (Ω := Ω) S) ⊆ 𝒫 S := by
    rintro _ ⟨x,rfl⟩
    exact Set.inter_subset_right
  exact small.powerset.subset le
def colors (T : Set (Coloring R Ω)) := Subtype.val '' T
lemma colors_good (T : Set (Coloring R Ω)) : ∀ ⦃W⦄, W ∈ colors T → Bi R Ω W := by
  rintro _ ⟨Y,_,rfl⟩
  exact Y.property
lemma Projective.sInfSpec (p : Projective R Ω F) (T : Set (Coloring R Ω)) :
    letI := p.lattice
    Lower R Ω (colors T) (sInf T).val := by
  let _ := p.lattice
  refine ⟨(sInf T).property,?_,?_⟩
  · rintro _ ⟨Y,y,rfl⟩
    exact (show sInf T ≤ Y from sInf_le y)
  intro W w h
  have cmp : (⟨W,w⟩ : Coloring R Ω) ≤ sInf T :=
    le_sInf fun Y y => h ⟨Y,y,rfl⟩
  exact cmp
lemma Projective.sInfProjects (p : Projective R Ω F) (T : Set (Coloring R Ω)) (i : ℕ)
    (W : Coloring R Ω) (h : ∀ Y ∈ T, W.val ∩ F i ⊆ Y.val) :
    letI := p.lattice
    W.val ∩ F i ⊆ (sInf T).val := by
  let _ := p.lattice
  obtain ⟨V,l,k⟩ := p.lower (colors_good T)
  apply Set.Subset.trans _ ((p.sInfSpec T).greatest l.valid l.bound)
  apply k i _ W.property
  rintro _ ⟨Y,y,rfl⟩
  exact h Y y
theorem Projective.projects (p : Projective R Ω F) (i : ℕ) :
    letI := p.lattice
    Projects (restrictColor (R := R) (Ω := Ω) (F i)) := by
  let _ := p.lattice
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨_,Y,rfl⟩
    exact ⟨Y,rfl⟩
  · intro U V le r h
    exact ⟨le h.1,h.2⟩
  · rintro T ⟨_,Y,rfl⟩ h r m
    refine ⟨(p.sSupSpec T).project i Y.property ?_ m,m.2⟩
    rintro z ⟨⟨X,x,k⟩,u⟩
    exact (h X x (show z ∈ visible (F i) X from ⟨k,u⟩)).1
  · rintro T ⟨_,Y,rfl⟩ h r m
    refine ⟨p.sInfProjects T i Y ?_ m,m.2⟩
    intro X x a b
    exact (h X x b).1
theorem Tower.separates (t : Tower R Ω F) (p : Projective R Ω F) :
    letI := p.lattice
    Separates (Coloring R Ω) := by
  let _ := p.lattice
  intro X Y neq
  have unique : ∃ i, restrictColor (F i) X ≠ restrictColor (F i) Y := by
    by_contra! h
    apply neq
    apply Subtype.ext
    ext r
    by_cases hr : r ∈ Ω
    · obtain ⟨i,l⟩ := t.exhaust hr
      have eq : X.val ∩ F i = Y.val ∩ F i := congrArg Subtype.val (h i)
      exact ⟨fun a => (show r ∈ Y.val ∩ F i from eq ▸ ⟨a,l⟩).1,
             fun a => (show r ∈ X.val ∩ F i from eq.symm ▸ ⟨a,l⟩).1⟩
    exact iff_of_false (fun a => hr (X.property.1 a)) (fun a => hr (Y.property.1 a))
  obtain ⟨i,d⟩ := unique
  let _ : Finite (Traces R Ω (F i)) := finite_traces (t.finite i)
  exact (p.projects i).distinguish d
end Traces161
end
end

-- Sets162
section
noncomputable section
namespace Spec162
open Hidden159 TitsExchange159 SupportRestriction159
open Traces161 AdditiveEx161 DihedralBruhat161
open scoped Classical
variable {S W : Type*} [Fintype S] [Group W] {M : CoxeterMatrix S}
  (cs : CoxeterSystem M W)
lemma col_image_iff {v : RootSpace S} {A : Set (RootSpace S)} :
    col S v ∈ col S '' A ↔ v ∈ A := by
  constructor
  · rintro ⟨x,hx,e⟩
    rwa [← (col S).injective e]
  exact Set.mem_image_of_mem _
theorem roots_image : col S '' positiveRoots M = roots cs := by
  ext r
  obtain ⟨v,rfl⟩ := (col S).surjective r
  rw [col_image_iff,root_iff cs]
lemma segment {x y r : S → ℝ} (hx : x ∈ roots cs) (hy : y ∈ roots cs)
    (hr : r ∈ roots cs) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (e : r = a • x + b • y) : r = x ∨ r = y ∨ StrictPosBracket x y r := by
  rcases ha.eq_or_lt with zero|pa
  · rw [← zero,zero_smul,zero_add] at e
    rcases hb.eq_or_lt with z|pb
    · rw [← z,zero_smul] at e
      exact (hr.1.2 e).elim
    exact .inr (.inl (root_eq_of_pos_smul cs hy hr pb e))
  rcases hb.eq_or_lt with zero|pb
  · rw [← zero,zero_smul,add_zero] at e
    exact .inl (root_eq_of_pos_smul cs hx hr pa e)
  by_cases same : x = y
  · rw [← same,← add_smul] at e
    exact .inl (root_eq_of_pos_smul cs hx hr (add_pos pa pb) e)
  exact .inr (.inr ⟨fun _ h f => same (root_eq_of_pos_smul cs hx hy h f).symm,a,b,pa,pb,e⟩)
theorem closed_iff {B : Set (RootSpace S)} (sub : B ⊆ positiveRoots M) :
    ClosedInRoots (positiveRoots M) B ↔
      Closed StrictPosBracket (roots cs) (col S '' B) := by
  constructor
  · rintro closed _ _ r ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ hr h
    obtain ⟨a,b,ha,hb,e⟩ := h.2
    have eq : col S (a • x + b • y) = r := by
      rw [map_add,map_smul,map_smul,e]
    refine ⟨_,closed x y hx hy a b ha.le hb.le ?_,eq⟩
    rwa [root_iff cs,eq]
  intro closed x y hx hy a b ha hb hr
  have h := segment cs ((root_iff cs _).mp (sub hx)) ((root_iff cs _).mp (sub hy))
    ((root_iff cs _).mp hr) ha hb (by rw [map_add,map_smul,map_smul])
  rcases h with h|h|h
  · rw [(col S).injective h]
    exact hx
  · rw [(col S).injective h]
    exact hy
  exact (col_image_iff).mp
    (closed (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hy) ((root_iff cs _).mp hr) h)
theorem bi_iff (B : Set (RootSpace S)) :
    (B ⊆ positiveRoots M ∧ ClosedInRoots (positiveRoots M) B ∧
      ClosedInRoots (positiveRoots M) (positiveRoots M \ B)) ↔
      Bi StrictPosBracket (roots cs) (col S '' B) := by
  have le : col S '' B ⊆ roots cs ↔ B ⊆ positiveRoots M := by
    rw [← roots_image cs,Set.image_subset_image_iff (col S).injective]
  have co := closed_iff cs (B := positiveRoots M \ B) Set.sdiff_subset
  rw [Set.image_sdiff (col S).injective,roots_image cs] at co
  exact ⟨fun h => ⟨le.mpr h.1,(closed_iff cs h.1).mp h.2.1,co.mp h.2.2⟩,
    fun h => ⟨le.mp h.1,(closed_iff cs (le.mp h.1)).mpr h.2.1,co.mpr h.2.2⟩⟩
def paint (B : Biclosed M) : Coloring StrictPosBracket (roots cs) :=
  ⟨_,(bi_iff cs _).mp B.property⟩
theorem paint_le (B D : Biclosed M) : (paint cs B).val ⊆ (paint cs D).val ↔ B.val ⊆ D.val :=
  Set.image_subset_image_iff (col S).injective
def correspondence : Biclosed M ≃ Coloring StrictPosBracket (roots cs) :=
  Equiv.ofBijective (paint cs) (by
    constructor
    · intro B D e
      exact Subtype.ext (Set.Subset.antisymm
        ((paint_le cs B D).mp (by rw [e])) ((paint_le cs D B).mp (by rw [e])))
    · intro V
      have eq := Set.image_preimage_eq V.val (col S).surjective
      have b := (bi_iff cs ((col S) ⁻¹' V.val)).mpr (by rw [eq]; exact V.property)
      exact ⟨⟨_,b⟩,Subtype.ext eq⟩)
end Spec162
end
end

-- ColorLaw162
section
noncomputable section
namespace Traces161
variable {α : Type*} {R : α → α → α → Prop} {Ω : Set α} {F : ℕ → Set α}
def SemiLaw (D : Type*) [Lattice D] : Prop :=
  (∀ x y z : D, x ⊔ y = x ⊔ z → x ⊔ (y ⊓ z) = x ⊔ y) ∧
  (∀ x y z : D, x ⊓ y = x ⊓ z → x ⊓ (y ⊔ z) = x ⊓ y)
def Objective (D : Type*) (le : D → D → Prop) : Prop :=
  ∃ L : CompleteLattice D,
    (∀ a b, L.le a b ↔ le a b) ∧ @SemiLaw D L.toLattice ∧ @Separates D L
def other (W : Coloring R Ω) : Coloring R Ω := ⟨_,W.property.flip⟩
theorem other_twice (W : Coloring R Ω) : other (other W) = W := by
  apply Subtype.ext
  apply Set.Subset.antisymm
  · intro r hr
    by_contra no
    exact hr.2 ⟨hr.1,no⟩
  exact fun _ h => ⟨W.property.1 h,fun u => u.2 h⟩
theorem other_rev : Antitone (@other α R Ω) := by
  intro X Y le r hr
  exact ⟨hr.1,fun v => hr.2 (le v)⟩
theorem other_inj : Function.Injective (@other α R Ω) :=
  Function.LeftInverse.injective other_twice
lemma Projective.otherSup (p : Projective R Ω F) (X Y : Coloring R Ω) :
    letI := p.lattice
    other (X ⊔ Y) = other X ⊓ other Y := by
  let _ := p.lattice
  apply le_antisymm (le_inf (other_rev le_sup_left) (other_rev le_sup_right))
  have a : X ≤ other (other X ⊓ other Y) := by
    simpa only [other_twice] using
      other_rev (show other X ⊓ other Y ≤ other X from inf_le_left)
  have b : Y ≤ other (other X ⊓ other Y) := by
    simpa only [other_twice] using
      other_rev (show other X ⊓ other Y ≤ other Y from inf_le_right)
  simpa only [other_twice] using other_rev (sup_le a b)
lemma Projective.otherInf (p : Projective R Ω F) (X Y : Coloring R Ω) :
    letI := p.lattice
    other (X ⊓ Y) = other X ⊔ other Y := by
  let _ := p.lattice
  have h := congrArg other (p.otherSup (other X) (other Y))
  simpa only [other_twice] using h.symm
lemma Projective.binary (p : Projective R Ω F) (X Y : Coloring R Ω) :
    letI := p.lattice
    Join R Ω F (X.val ∪ Y.val) (X ⊔ Y).val := by
  let _ := p.lattice
  have eq : coverOf ({X,Y} : Set (Coloring R Ω)) = X.val ∪ Y.val := by
    ext r
    simp [coverOf]
  rw [← eq,← sSup_pair]
  exact p.sSupSpec _
theorem Tower.infLaw (t : Tower R Ω F) (p : Projective R Ω F)
    (g : Guided R Ω F) (X B : Coloring R Ω) (T : Set (Coloring R Ω))
    (ne : T.Nonempty) :
    letI := p.lattice
    (∀ Y ∈ T, X ⊔ Y = B) → X ⊔ sInf T = B := by
  let _ := p.lattice
  intro same
  obtain ⟨Y,y⟩ := ne
  have nn : (colors T).Nonempty := ⟨Y.val,Y,y,rfl⟩
  have s : ∀ ⦃W⦄, W ∈ colors T →
      ∃ V, Join R Ω F (X.val ∪ W) V ∧ V ∩ Ω = B.val := by
    rintro _ ⟨Z,z,rfl⟩
    refine ⟨_,p.binary X Z,?_⟩
    rw [same Z z,Set.inter_eq_self_of_subset_left B.property.1]
  have h := t.semidistrib p g (fun i _ _ _ => t.within (i+1))
    (colors_good T) nn (p.sInfSpec T) s (p.binary X (sInf T))
  rw [Set.inter_eq_self_of_subset_left (X ⊔ sInf T).property.1] at h
  exact Subtype.ext h
theorem Tower.laws (t : Tower R Ω F) (p : Projective R Ω F)
    (g : Guided R Ω F) :
    letI := p.lattice
    SemiLaw (Coloring R Ω) := by
  let _ := p.lattice
  have join (X Y Z : Coloring R Ω) (h : X ⊔ Y = X ⊔ Z) :
      X ⊔ (Y ⊓ Z) = X ⊔ Y := by
    rw [← sInf_pair]
    apply t.infLaw p g X _ _ ⟨Y,by simp⟩
    intro W w
    rcases Set.mem_insert_iff.mp w with rfl|e
    · rfl
    · rw [Set.mem_singleton_iff.mp e,h]
  refine ⟨join,?_⟩
  intro X Y Z h
  apply other_inj
  have z := congrArg other h
  simp only [p.otherInf] at z
  rw [p.otherInf,p.otherSup,p.otherInf]
  exact join _ _ _ z
theorem Tower.objective (t : Tower R Ω F) (p : Projective R Ω F)
    (g : Guided R Ω F) : Objective (Coloring R Ω) (fun A B => A.val ⊆ B.val) :=
  ⟨p.lattice,fun _ _ => Iff.rfl,t.laws p g,t.separates p⟩
end Traces161
end
end

-- Peel161
section
namespace Traces161
variable {α : Type*} {R : α → α → α → Prop} {N V Ω D : Set α} {x s : α}
def Wall (R : α → α → α → Prop) (Ω N : Set α) (x : α) : Prop :=
  Bi R Ω N ∧ Bi R Ω (insert x N) ∧ x ∉ N
theorem Wall.here (m : Wall R Ω N x) : x ∈ Ω :=
  m.2.1.1 (Set.mem_insert _ _)
def Peels (R : α → α → α → Prop) (Ω : Set α) :=
  ∀ N, Bi R Ω N → N.Finite → N.Nonempty → ∃ s ∈ N, ∃ g : Change R Ω s,
    ∀ V, Bi R Ω V → s ∈ V → g.act V = g.pos '' (V \ {s})
theorem Wall.route (m : Wall R Ω N x) (peel : Peels R Ω) (h : N.Finite) (d : N ⊆ D) :
    Route R Ω D x := by
  suffices ∀ k : ℕ, ∀ {N D : Set α} {x : α}, Wall R Ω N x → N.Finite → N ⊆ D →
      N.ncard ≤ k → Route R Ω D x from this _ m h d le_rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro N D x w fin sub cap
    rcases N.eq_empty_or_nonempty with e|ne
    · subst N
      have there : insert x (∅ : Set α) = {x} := by ext z; simp
      exact .done (there ▸ w.2.1)
    obtain ⟨s,u,g,act⟩ := peel _ w.1 fin ne
    have away : x ≠ s := fun e => w.2.2 (e.symm ▸ u)
    have shrink : (N \ {s}).ncard < N.ncard :=
      Set.ncard_lt_ncard (show N \ {s} ⊂ N from ⟨Set.sdiff_subset,
        fun bad => (bad u).2 rfl⟩) fin
    have less : (g.act N).ncard < k := by
      rw [act N w.1 u]
      exact lt_of_le_of_lt (Set.ncard_image_le (fin.sdiff)) (lt_of_lt_of_le shrink cap)
    have eq : g.act (insert x N) = insert (g.pos x) (g.act N) := by
      rw [act _ w.2.1 (Set.mem_insert_of_mem _ u),act N w.1 u]
      have a : insert x N \ {s} = insert x (N \ {s}) := by
        ext z
        simp only [Set.mem_sdiff,Set.mem_insert_iff,Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl|v,y⟩
          · exact .inl rfl
          · exact .inr ⟨v,y⟩
        · rintro (rfl|⟨v,y⟩)
          · exact ⟨.inl rfl,away⟩
          · exact ⟨.inr v,y⟩
      rw [a,Set.image_insert_eq]
    refine .move g w.here away (sub u) (ih _ less
      ⟨g.valid w.1,eq ▸ g.valid w.2.1,fun v => w.2.2 ((g.off w.1 w.here away).mp v)⟩
      ?_ ?_ le_rfl)
    · rw [act N w.1 u]
      exact fin.sdiff.image _
    · rw [act N w.1 u]
      rintro _ ⟨r,⟨p,q⟩,rfl⟩
      exact ⟨r,⟨sub p,w.1.1 p,q⟩,rfl⟩
end Traces161
end

-- Slice161
section
namespace Traces161
variable {α : Type*} {R : α → α → α → Prop} {N A B Ω D : Set α} {x : α}
def Side (R : α → α → α → Prop) (Ω A B : Set α) :=
  ∀ ⦃a b r⦄, a ∈ Ω \ B → b ∈ Ω \ B → r ∈ Ω → R a b r →
    r ∉ B ∧ (a ∈ A ∨ b ∈ A → r ∈ A)
structure Slice (R : α → α → α → Prop) (Ω A B : Set α) : Prop where
  left : A ⊆ Ω \ B
  right : B ⊆ Ω \ A
  low : Side R Ω A B
  high : Side R Ω B A
def tint (A B N : Set α) := A ∪ (N \ B)
theorem Slice.swap (g : Slice R Ω A B) : Slice R Ω B A :=
  ⟨g.right,g.left,g.high,g.low⟩
theorem Slice.closed (g : Slice R Ω A B) (p : N ⊆ Ω) (q : Closed R Ω N) :
    Closed R Ω (tint A B N) := by
  have within : tint A B N ⊆ Ω \ B := by
    rintro r (a|⟨d,k⟩)
    · exact g.left a
    · exact ⟨p d,k⟩
  intro a b r s t u w
  obtain ⟨miss,h⟩ := g.low (within s) (within t) u w
  rcases s with c|⟨c,_⟩
  · exact .inl (h (.inl c))
  rcases t with d|⟨d,_⟩
  · exact .inl (h (.inr d))
  exact .inr ⟨q c d u w,miss⟩
theorem Slice.biclosure (g : Slice R Ω A B) (n : Bi R Ω N) : Bi R Ω (tint A B N) := by
  have flip : Ω \ tint A B N = tint B A (Ω \ N) := by
    apply Set.Subset.antisymm
    · rintro r ⟨k,h⟩
      by_cases b : r ∈ B
      · exact .inl b
      · exact .inr ⟨⟨k,fun m => h (.inr ⟨m,b⟩)⟩,fun v => h (.inl v)⟩
    · rintro r (b|⟨⟨k,h⟩,a⟩)
      · exact ⟨(g.right b).1,fun v => v.elim (g.right b).2 (fun p => p.2 b)⟩
      · exact ⟨k,fun v => v.elim a (fun p => h p.1)⟩
  refine ⟨?_,g.closed n.1 n.2.1,flip.symm ▸ g.swap.closed n.flip.1 n.flip.2.1⟩
  rintro r (a|z)
  · exact (g.left a).1
  · exact n.1 z.1
theorem Slice.wall (g : Slice R Ω A B) (p : x ∉ A) (q : x ∉ B) (w : Wall R Ω N x) :
    Wall R Ω (tint A B N) x := by
  have eq : tint A B (insert x N) = insert x (tint A B N) := by
    apply Set.Subset.antisymm
    · rintro r (a|⟨u,b⟩)
      · exact .inr (.inl a)
      · rcases u with h|k
        · exact .inl h
        · exact .inr (.inr ⟨k,b⟩)
    · rintro r (h|a|u)
      · subst r
        exact .inr ⟨Set.mem_insert _ _,q⟩
      · exact .inl a
      · exact .inr ⟨Set.mem_insert_of_mem _ u.1,u.2⟩
  exact ⟨g.biclosure w.1,eq ▸ g.biclosure w.2.1,fun h => h.elim p (fun m => w.2.2 m.1)⟩
theorem Slice.route (g : Slice R Ω A B) (p : x ∉ A) (q : x ∉ B) (w : Wall R Ω N x)
    (peel : Peels R Ω) (fin : D.Finite) (bound : Ω \ B ⊆ insert x D) :
    Route R Ω D x := by
  have mid := g.wall p q w
  have le : tint A B N ⊆ D := by
    intro r h
    have mem : r ∈ Ω \ B := h.elim (fun a => g.left a) (fun u => ⟨w.1.1 u.1,u.2⟩)
    exact (Set.mem_insert_iff.mp (bound mem)).resolve_left (fun e => mid.2.2 (e ▸ h))
  exact mid.route peel (fin.subset le) le
end Traces161
end

-- LineForm161
section
namespace Traces161
variable {α : Type*} {R : α → α → α → Prop} {Ω : Set α} {x : α}
    {f H : α → ℝ} {B : α → α → ℝ}
def Chordal (R : α → α → α → Prop) (Ω : Set α) (f : α → ℝ) :=
  ∀ ⦃a b r⦄, a ∈ Ω → b ∈ Ω → r ∈ Ω → R a b r →
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ f r = c * f a + d * f b
theorem Chordal.side (g : Chordal R Ω f) :
    Side R Ω {r ∈ Ω | f r < 0} {r ∈ Ω | 0 < f r} := by
  intro a b r ha hb hr rel
  obtain ⟨c,d,u,v,e⟩ := g ha.1 hb.1 hr rel
  have p := mul_nonpos_of_nonneg_of_nonpos u.le (show f a ≤ 0 from
    le_of_not_gt fun m => ha.2 ⟨ha.1,m⟩)
  have q := mul_nonpos_of_nonneg_of_nonpos v.le (show f b ≤ 0 from
    le_of_not_gt fun m => hb.2 ⟨hb.1,m⟩)
  refine ⟨fun h => (not_lt_of_ge (show f r ≤ 0 by rw [e]; exact add_nonpos p q)) h.2,?_⟩
  intro z
  refine ⟨hr,?_⟩
  rw [e]
  rcases z with k|k
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg u k.2) q
  · exact add_neg_of_nonpos_of_neg p (mul_neg_of_pos_of_neg v k.2)
theorem Chordal.slice (g : Chordal R Ω f) :
    Slice R Ω {r ∈ Ω | f r < 0} {r ∈ Ω | 0 < f r} := by
  have opp : Chordal R Ω (fun r => -f r) := by
    intro a b r ha hb hr rel
    obtain ⟨c,d,u,v,e⟩ := g ha hb hr rel
    refine ⟨c,d,u,v,?_⟩
    change -f r = c * -f a + d * -f b
    rw [e]
    ring
  exact ⟨fun _ h => ⟨h.1,fun v => (not_lt_of_ge h.2.le) v.2⟩,
    fun _ h => ⟨h.1,fun v => (not_lt_of_ge h.2.le) v.2⟩,g.side,
    by simpa only [neg_lt_zero,neg_pos] using opp.side⟩
theorem line_norm {a b k : ℝ} (p : a * b < 0) (m : k ≤ 0) :
    0 < a^2 + b^2 + 2*k*a*b := by
  have nz : a ≠ 0 := by intro z; rw [z,zero_mul] at p; exact lt_irrefl _ p
  have g : 0 ≤ k * (a*b) := mul_nonneg_of_nonpos_of_nonpos m p.le
  nlinarith only [g,sq_pos_of_ne_zero nz,sq_nonneg b]
theorem line_earlier {u v t : ℝ} (p : 0 < v) (q : 0 < u)
    (norm : 0 < u^2 + v^2 - 2*u*v*t) (nonpos : v - u*t ≤ 0) :
    v < u ∧ 0 < t := by
  constructor
  · by_contra! h
    have d := mul_nonpos_of_nonneg_of_nonpos p.le nonpos
    have e := mul_nonneg (sub_nonneg.mpr h) (add_nonneg p.le q.le)
    nlinarith only [norm,d,e]
  · by_contra! h
    linarith only [mul_nonpos_of_nonneg_of_nonpos q.le h,p,nonpos]
end Traces161
end

-- PlaneRoute161
section
namespace Traces161
variable {α : Type*} {R : α → α → α → Prop} {Ω : Set α} {x : α}
    {H : α → ℝ} {B : α → α → ℝ} {F : ℕ → Set α}
structure Planes (R : α → α → α → Prop) (Ω : Set α)
    (H : α → ℝ) (B : α → α → ℝ) : Prop where
  pos : ∀ ⦃r⦄, r ∈ Ω → 0 < H r
  unit : ∀ ⦃r⦄, r ∈ Ω → B r r = 1
  coord : ∀ ⦃x r⦄, x ∈ Ω → r ∈ Ω → r ≠ x → ∃ a b k : ℝ,
    a*b < 0 ∧ k ≤ 0 ∧ H x^2 + H r^2 - 2*H x*H r*B x r = a^2 + b^2 + 2*k*a*b
  brack : ∀ ⦃x r⦄, x ∈ Ω → r ∈ Ω → H r < H x → 0 < B x r →
    ∃ b ∈ Ω, H b < H x ∧ R r b x
  linear : ∀ ⦃x⦄, x ∈ Ω → Chordal R Ω (fun r => H r - H x * B x r)
def ByHeight (H : α → ℝ) (Ω : Set α) (F : ℕ → Set α) :=
  ∀ i x, x ∈ F (i+1) \ F i → ∀ r ∈ Ω, H r < H x → r ∈ F i
theorem Planes.near (h : Planes R Ω H B) (o : ByHeight H Ω F)
    (i : ℕ) (u : x ∈ Ω) (step : x ∈ F (i+1) \ F i) :
    Ω \ {r ∈ Ω | 0 < H r - H x * B x r} ⊆ insert x (Before R (F i) x) := by
  rintro r ⟨m,n⟩
  by_cases same : r = x
  · exact .inl same
  obtain ⟨a,b,k,d,z,e⟩ := h.coord u m same
  have norm : 0 < H x^2 + H r^2 - 2*H x*H r*B x r := by rw [e]; exact line_norm d z
  have nonpos : H r - H x * B x r ≤ 0 := le_of_not_gt fun lt => n ⟨m,lt⟩
  obtain ⟨earlier,positive⟩ := line_earlier (h.pos m) (h.pos u) norm nonpos
  obtain ⟨y,v,l,w⟩ := h.brack u m earlier positive
  exact .inr ⟨o i x step _ m earlier,y,o i x step _ v l,w⟩
theorem Planes.guided (h : Planes R Ω H B) (t : Tower R Ω F) (o : ByHeight H Ω F)
    (peel : Peels R Ω) (walls : ∀ x ∈ Ω, ∃ N, Wall R Ω N x) :
    Guided R Ω F := by
  intro i x step
  have u := t.within _ step.1
  obtain ⟨N,w⟩ := walls x u
  refine (h.linear u).slice.route ?_ ?_ w peel
    ((t.finite i).subset (fun _ z => z.1)) (h.near o i u step)
  · intro p
    have q := p.2
    rw [h.unit u,mul_one,sub_self] at q
    exact lt_irrefl _ q
  · intro p
    have q := p.2
    rw [h.unit u,mul_one,sub_self] at q
    exact lt_irrefl _ q
end Traces161
end

-- Rank162
section
namespace Traces161
variable {α : Type*} {R : α → α → α → Prop} {Ω : Set α} {H : α → ℝ}
def HeightSteps (R : α → α → α → Prop) (Ω : Set α) (H : α → ℝ) : Prop :=
  ∀ ⦃G : Set α⦄ ⦃x⦄, G ⊆ Ω → x ∈ Ω → x ∉ G →
    (∀ y ∈ Ω, H y < H x → y ∈ G) → (∀ y ∈ G, H y ≤ H x) → Regular R G x
theorem ranked_tower (reg : HeightSteps R Ω H) (rank : α → ℕ)
    (inj : Set.InjOn rank Ω)
    (inc : ∀ ⦃a b⦄, a ∈ Ω → b ∈ Ω → H a < H b → rank a < rank b) :
    ∃ F, Tower R Ω F ∧ ByHeight H Ω F ∧
      ∀ i, F i = {x ∈ Ω | rank x < i} := by
  let F : ℕ → Set α := fun i => {x ∈ Ω | rank x < i}
  have sub (i : ℕ) : F i ⊆ Ω := fun _ h => h.1
  have add (i : ℕ) (x : α) (step : x ∈ F (i+1) \ F i) : rank x = i :=
    le_antisymm (Nat.le_of_lt_succ step.1.2) (le_of_not_gt fun h => step.2 ⟨step.1.1,h⟩)
  have old : ByHeight H Ω F := by
    intro i x h y hy lt
    exact ⟨hy,(inc hy h.1.1 lt).trans_le (add i x h).le⟩
  refine ⟨F,⟨?_,sub,?_,?_⟩,old,fun _ => rfl⟩
  · exact Set.eq_empty_of_forall_notMem fun _ h => Nat.not_lt_zero _ h.2
  · exact fun x hx => ⟨rank x + 1,hx,Nat.lt_succ_self _⟩
  intro i
  have le : F i ⊆ F (i+1) := fun _ h => ⟨h.1,Nat.lt_succ_of_lt h.2⟩
  by_cases fixed : F (i+1) ⊆ F i
  · exact Or.inl (Set.Subset.antisymm fixed le)
  obtain ⟨x,hx,nx⟩ := Set.not_subset.mp fixed
  have step : x ∈ F (i+1) \ F i := ⟨hx,nx⟩
  have upper : ∀ y ∈ F i, H y ≤ H x := by
    intro y hy
    apply le_of_not_gt
    intro bad
    exact nx ⟨hx.1,(inc hx.1 hy.1 bad).trans hy.2⟩
  refine Or.inr ⟨x,reg (sub i) hx.1 nx (old i x step) upper,?_⟩
  apply Set.Subset.antisymm
  · intro y hy
    by_cases yy : y ∈ F i
    · exact Or.inr yy
    exact Or.inl (inj hy.1 hx.1 ((add i y ⟨hy,yy⟩).trans (add i x step).symm))
  exact Set.insert_subset hx le
theorem ordered_tower [LinearOrder α] (reg : HeightSteps R Ω H)
    (finite : ∀ C, {x ∈ Ω | H x ≤ C}.Finite) :
    ∃ F, Tower R Ω F ∧ ByHeight H Ω F ∧
      ∀ i x, x ∈ F (i+1) \ F i → ∀ y ∈ Ω, H y = H x → (y ∈ F i ↔ y < x) := by
  let L : α → α → Prop := fun a b => H a < H b ∨ (H a = H b ∧ a < b)
  let P : α → Set α := fun x => {y ∈ Ω | L y x}
  have earlier {x y : α} (hx : x ∈ Ω) (xy : L x y) : (P x).ncard < (P y).ncard := by
    apply Set.ncard_lt_ncard
    · refine ⟨?_,fun sub => ?_⟩
      · rintro a ⟨ha,h⟩
        refine ⟨ha,?_⟩
        rcases h with l|⟨e,l⟩ <;> rcases xy with r|⟨f,r⟩
        · exact Or.inl (l.trans r)
        · exact Or.inl (l.trans_le f.le)
        · exact Or.inl (e.le.trans_lt r)
        · exact Or.inr ⟨e.trans f,l.trans r⟩
      · have bad : L x x := (sub (show x ∈ P y from ⟨hx,xy⟩)).2
        exact bad.elim (lt_irrefl _) fun e => (lt_irrefl x) e.2
    · apply (finite (H y)).subset
      rintro a ⟨ha,h⟩
      exact ⟨ha,h.elim (fun l => l.le) (fun e => e.1.le)⟩
  have inj : Set.InjOn (fun x => (P x).ncard) Ω := by
    intro x hx y hy e
    rcases lt_trichotomy (H x) (H y) with l|eq|l
    · exact ((earlier hx (.inl l)).ne e).elim
    · rcases lt_trichotomy x y with q|q|q
      · exact ((earlier hx (.inr ⟨eq,q⟩)).ne e).elim
      · exact q
      · exact ((earlier hy (.inr ⟨eq.symm,q⟩)).ne e.symm).elim
    · exact ((earlier hy (.inl l)).ne e.symm).elim
  obtain ⟨F,t,o,k⟩ := ranked_tower reg _ inj (fun _ _ h _ lt => earlier h (.inl lt))
  refine ⟨F,t,o,?_⟩
  intro i x step y hy eq
  rw [k,k] at step
  rw [k]
  have ix : (P x).ncard = i := le_antisymm (Nat.le_of_lt_succ step.1.2)
    (le_of_not_gt fun h => step.2 ⟨step.1.1,h⟩)
  constructor
  · intro old
    rcases lt_trichotomy y x with h|h|h
    · exact h
    · exact (step.2 (h ▸ old)).elim
    · exact ((ix.ge.trans (earlier step.1.1 (.inr ⟨eq.symm,h⟩)).le).not_gt old.2).elim
  · exact fun h => ⟨hy,(earlier hy (.inr ⟨eq,h⟩)).trans_le ix.le⟩
theorem height_tower (reg : HeightSteps R Ω H)
    (finite : ∀ C, {x ∈ Ω | H x ≤ C}.Finite) :
    ∃ F, Tower R Ω F ∧ ByHeight H Ω F := by
  classical
  let _ : LinearOrder α := linearOrderOfSTO WellOrderingRel
  obtain ⟨F,t,o,_⟩ := ordered_tower reg finite
  exact ⟨F,t,o⟩
end Traces161
end

-- Metric162
section
noncomputable section
namespace Tower162
open Traces161 Hidden159 TitsExchange159 SupportRestriction159 Double159
open AdditiveEx161 DihedralBruhat161
open scoped Classical
variable {S W : Type*} [Fintype S] [Group W] {M : CoxeterMatrix S}
  (cs : CoxeterSystem M W) (H : (S → ℝ) →ₗ[ℝ] ℝ)
def Ends : Prop :=
  ∀ ⦃x r : S → ℝ⦄, x ∈ roots cs → r ∈ roots cs → x ≠ r →
    ∃ u ∈ roots cs, ∃ v ∈ roots cs,
      u ∈ Submodule.span ℝ ({x,r} : Set (S → ℝ)) ∧
      v ∈ Submodule.span ℝ ({x,r} : Set (S → ℝ)) ∧
      u ≠ v ∧ bilinForm M u v ≤ 0 ∧
      (∀ p ∈ roots cs, p ∈ Submodule.span ℝ ({x,r} : Set (S → ℝ)) →
        p = u ∨ p = v ∨ (∃ c d : ℝ, 1 ≤ c ∧ 1 ≤ d ∧ p = c • u + d • v))
lemma form_swap (x y : S → ℝ) : bilinForm M x y = bilinForm M y x := by
  unfold bilinForm bilin
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [cEntry_symm]
  ring
lemma form_right (x y z : S → ℝ) (a b : ℝ) :
    bilinForm M x (a • y + b • z) = a * bilinForm M x y + b * bilinForm M x z := by
  unfold bilinForm
  simp only [bilin_add,bilin_smul,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring
lemma norm_pair {x y : S → ℝ} (hx : x ∈ roots cs) (hy : y ∈ roots cs) (a b : ℝ) :
    bilinForm M (a • x + b • y) (a • x + b • y) =
      a^2 + b^2 + 2 * bilinForm M x y * a * b := by
  rw [form_right,form_swap _ x,form_swap _ y,form_right,form_right,
    Double159.norm cs hx,Double159.norm cs hy,form_swap (M := M) y x]
  ring
omit [Fintype S] in
lemma xy_span (x r : S → ℝ) :
    x ∈ Submodule.span ℝ ({x,r} : Set (S → ℝ)) ∧
    r ∈ Submodule.span ℝ ({x,r} : Set (S → ℝ)) :=
  ⟨Submodule.subset_span (by simp),Submodule.subset_span (by simp)⟩
omit [Fintype S] in
lemma on_segment {p u v : S → ℝ}
    (e : p = u ∨ p = v ∨ (∃ c d : ℝ, 1 ≤ c ∧ 1 ≤ d ∧ p = c • u + d • v)) :
    p ∈ Submodule.span ℝ ({u,v} : Set (S → ℝ)) := by
  rcases e with rfl|rfl|⟨c,d,_,_,e⟩
  · exact (xy_span _ _).1
  · exact (xy_span _ _).2
  exact Submodule.mem_span_pair.mpr ⟨c,d,e.symm⟩
lemma opposite {a b h k : ℝ} (hu : 0 < h) (hv : 0 < k)
    (e : a*h + b*k = 0) (nz : a ≠ 0 ∨ b ≠ 0) : a*b < 0 := by
  rcases lt_trichotomy a 0 with l|l|l
  · exact mul_neg_of_neg_of_pos l ((mul_pos_iff_of_pos_right hv).mp
      (by linarith [mul_neg_of_neg_of_pos l hu]))
  · rw [l,zero_mul,zero_add] at e
    exact (nz.elim (fun n => n l) (fun n => n ((mul_eq_zero.mp e).resolve_right hv.ne'))).elim
  · apply mul_neg_of_pos_of_neg l
    by_contra! bad
    exact (add_pos_of_pos_of_nonneg (mul_pos l hu) (mul_nonneg bad hv.le)).ne' e
theorem metric (e : Ends cs) (pos : ∀ p ∈ roots cs, 0 < H p)
    {x r : S → ℝ} (hx : x ∈ roots cs) (hr : r ∈ roots cs) (ne : r ≠ x) :
    ∃ a b k : ℝ, a*b < 0 ∧ k ≤ 0 ∧
      H x^2 + H r^2 - 2*H x*H r*bilinForm M x r = a^2 + b^2 + 2*k*a*b := by
  obtain ⟨u,hu,v,hv,_,_,_,le,seg⟩ := e hx hr ne.symm
  let P := Submodule.span ℝ ({u,v} : Set (S → ℝ))
  have xx : x ∈ P := on_segment (seg _ hx (xy_span _ _).1)
  have rr : r ∈ P := on_segment (seg _ hr (xy_span _ _).2)
  have mem : H r • x + (-H x) • r ∈ P :=
    P.add_mem (P.smul_mem _ xx) (P.smul_mem _ rr)
  obtain ⟨a,b,t⟩ := Submodule.mem_span_pair.mp mem
  have vanish : a * H u + b * H v = 0 := by
    have d := congrArg H t
    simp only [map_add,map_smul,smul_eq_mul] at d
    rw [d]
    ring
  have nz : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h
    rw [h.1,h.2,zero_smul,zero_smul,add_zero,neg_smul,← sub_eq_add_neg] at t
    have q := sub_eq_zero.mp t.symm
    have s : r = (H r / H x) • x := by
      rw [div_eq_inv_mul, mul_smul,q,inv_smul_smul₀ (pos x hx).ne']
    exact ne (root_eq_of_pos_smul cs hx hr (div_pos (pos _ hr) (pos _ hx)) s)
  refine ⟨a,b,bilinForm M u v,opposite (pos _ hu) (pos _ hv) vanish nz,le,?_⟩
  rw [← norm_pair cs hu hv,t,norm_pair cs hx hr]
  ring
end Tower162
end
end

-- Chords162
section
noncomputable section
namespace Tower162
open Traces161 Hidden159 TitsExchange159 SupportRestriction159 Double159
open AdditiveEx161 DihedralBruhat161
open scoped Classical
variable {S W : Type*} [Fintype S] [Group W] {M : CoxeterMatrix S}
  (cs : CoxeterSystem M W) (H : (S → ℝ) →ₗ[ℝ] ℝ)
lemma higher {u v x : S → ℝ} (pos : ∀ p ∈ roots cs, 0 < H p)
    (hu : u ∈ roots cs) (hv : v ∈ roots cs)
    {c d : ℝ} (hc : 1 ≤ c) (hd : 1 ≤ d) (eq : x = c • u + d • v) :
    H u < H x ∧ H v < H x := by
  rw [eq,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have h := pos u hu
  have k := pos v hv
  have a : H u ≤ c * H u := le_mul_of_one_le_left h.le hc
  have b : H v ≤ d * H v := le_mul_of_one_le_left k.le hd
  constructor <;> linarith
theorem bracket (e : Ends cs) (pos : ∀ p ∈ roots cs, 0 < H p)
    {x r : S → ℝ} (hx : x ∈ roots cs) (hr : r ∈ roots cs)
    (lt : H r < H x) (pair : 0 < bilinForm M x r) :
    ∃ b ∈ roots cs, H b < H x ∧ StrictPosBracket r b x := by
  have ne : x ≠ r := fun eq => lt.ne (congrArg H eq.symm)
  obtain ⟨u,hu,v,hv,up,vp,uv,le,seg⟩ := e hx hr ne
  obtain ⟨xp,rp⟩ := xy_span x r
  have short : x ≠ u ∧ x ≠ v := by
    rcases seg r hr rp with er|er|⟨c,d,hc,hd,er⟩
    · refine ⟨fun f => ne (f.trans er.symm),fun f => ?_⟩
      rw [er,f,form_swap] at pair
      exact le.not_gt pair
    · refine ⟨fun f => ?_,fun f => ne (f.trans er.symm)⟩
      rw [er,f] at pair
      exact le.not_gt pair
    · have h := higher cs H pos hu hv hc hd er
      exact ⟨fun f => (h.1.trans lt).ne (congrArg H f.symm),
             fun f => (h.2.trans lt).ne (congrArg H f.symm)⟩
  obtain ⟨c,d,hc,hd,eq⟩ := ((seg x hx xp).resolve_left short.1).resolve_left short.2
  obtain ⟨lo,hi⟩ := higher cs H pos hu hv hc hd eq
  have mid : StrictPosBracket u v x :=
    ⟨fun _ ht f => uv (root_eq_of_pos_smul cs hu hv ht f).symm,
     c,d,by linarith,by linarith,eq⟩
  have nd : planeCoord x r x ≠ planeCoord x r r :=
    fun k => ne (planeCoord_inj cs hx hr ne hx hr xp rp k)
  have st := (strictPosBracket_iff_between cs hx hr ne hu hv hx up vp xp).mp mid
  have left := (strictPosBracket_iff_between cs hx hr ne hr hu hx rp up xp).mpr
  have right := (strictPosBracket_iff_between cs hx hr ne hr hv hx rp vp xp).mpr
  rcases st with ⟨a,b⟩|⟨a,b⟩ <;> rcases lt_or_gt_of_ne nd with z|z
  · exact ⟨u,hu,lo,left (.inr ⟨a,z⟩)⟩
  · exact ⟨v,hv,hi,right (.inl ⟨z,b⟩)⟩
  · exact ⟨v,hv,hi,right (.inr ⟨a,z⟩)⟩
  · exact ⟨u,hu,lo,left (.inl ⟨z,b⟩)⟩
theorem planes (e : Ends cs) (pos : ∀ p ∈ roots cs, 0 < H p) :
    Planes StrictPosBracket (roots cs) H (bilinForm M) := by
  refine ⟨fun _ h => pos _ h,fun _ h => Double159.norm cs h,
    fun _ _ h g => metric cs H e pos h g,
    fun _ _ h g => bracket cs H e pos h g,?_⟩
  intro x _ a b r _ _ _ rel
  obtain ⟨c,d,hc,hd,f⟩ := rel.2
  refine ⟨c,d,hc,hd,?_⟩
  simp only [f,map_add,map_smul,smul_eq_mul,form_right]
  ring
end Tower162
end
end

-- Desc162
section
noncomputable section
namespace Tower162
open Hidden159 TitsExchange159 SupportRestriction159 Double159
open scoped Classical
section Steps
variable {α ι : Type*} [Finite ι] {Ω : Set α} {H : α → ℝ} {M δ : ℝ}
theorem finite_steps (E : Set α) (small : E.Finite) (moves : ι → α → α)
    (pos : ∀ x ∈ Ω, 0 < H x) (gap : 0 < δ)
    (down : ∀ x ∈ Ω, H x ≤ M → x ∉ E →
      ∃ i y, y ∈ Ω ∧ H y + δ ≤ H x ∧ moves i y = x) :
    {x ∈ Ω | H x ≤ M}.Finite := by
  let L : ℕ → Set α := fun n => {x ∈ Ω | H x ≤ M ∧ H x ≤ (n:ℝ)*δ}
  have fin (n) : (L n).Finite := by
    induction n with
    | zero =>
      apply Set.finite_empty.subset
      rintro x ⟨hx,_,le⟩
      exact ((not_lt_of_ge (show H x ≤ 0 by simpa using le)) (pos x hx)).elim
    | succ n ih =>
      have s : (⋃ i, moves i '' L n).Finite := Set.finite_iUnion fun i => ih.image (moves i)
      apply (small.union s).subset
      rintro x ⟨hx,b,c⟩
      by_cases test : x ∈ E
      · exact Or.inl test
      obtain ⟨i,y,hy,d,e⟩ := down x hx b test
      refine Or.inr (Set.mem_iUnion.mpr ⟨i,y,⟨hy,?_,?_⟩,e⟩)
      · linarith
      · rw [Nat.cast_succ,add_mul,one_mul] at c
        linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (M/δ)
  exact (fin n).subset fun _ h => ⟨h.1,h.2,h.2.trans ((div_lt_iff₀ gap).mp hn).le⟩
end Steps
variable {S W : Type*} [Fintype S] [Group W] {M : CoxeterMatrix S}
  (cs : CoxeterSystem M W) (H : (S → ℝ) →ₗ[ℝ] ℝ)
def line (i : S) : S → ℝ := Pi.single i 1
omit [Fintype S] in
lemma positive_lower {f : S → ℝ} [Finite S] (hf : ∀ i, 0 < f i) :
    ∃ a : ℝ, 0 < a ∧ ∀ i, a ≤ f i := by
  let _ := Fintype.ofFinite S
  cases isEmpty_or_nonempty S with
  | inl empty => exact ⟨1,one_pos,fun i => (empty.false i).elim⟩
  | inr ne =>
    obtain ⟨i,_,h⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
    exact ⟨f i,hf i,fun j => h j (Finset.mem_univ j)⟩
lemma weight_sum (x : S → ℝ) :
    (∑ i, x i * H (line i)) = H x := by
  have e : ∑ i, x i • line i = x := by
    ext j
    simp [Finset.sum_apply,line,Pi.single_apply]
  simpa only [map_sum,map_smul,smul_eq_mul] using congrArg H e
lemma big_pairing {a C t : ℝ} {x : S → ℝ}
    (hx : x ∈ roots cs) (hc : H x ≤ C) (ht : 0 < t) (apos : 0 < a)
    (scale : t*C < a) (ha : ∀ i, a ≤ H (line i)) :
    ∃ i : S, t < bilin M i x := by
  by_contra! deny
  have norm' : (∑ i, x i * bilin M i x) = 1 := Double159.norm cs hx
  have impossible : a ≤ t * C := by
    calc
      a = a * (∑ i, x i * bilin M i x) := by rw [norm',mul_one]
      _ ≤ t * (∑ i, x i * H (line i)) := by
        rw [Finset.mul_sum,Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have h : a * bilin M i x ≤ t * H (line i) := by
          nlinarith [mul_le_mul_of_nonneg_left (deny i) apos.le,
            mul_le_mul_of_nonneg_left (ha i) ht.le]
        rw [mul_left_comm a (x i),mul_left_comm t (x i)]
        exact mul_le_mul_of_nonneg_left h (hx.1.1 i)
      _ ≤ t * C := by rw [weight_sum]; exact mul_le_mul_of_nonneg_left hc ht.le
  exact scale.not_ge impossible
theorem finite_sublevel (pos : ∀ x ∈ roots cs, 0 < H x) (C : ℝ) :
    {x ∈ roots cs | H x ≤ C}.Finite := by
  obtain ⟨a,ha,lower⟩ := positive_lower (f := fun i => H (line i))
    (fun i => pos _ (single_pos cs i))
  let D := max C 1
  have hD : 0 < D := one_pos.trans_le (le_max_right C 1)
  let t := a / (2 * D)
  have ht : 0 < t := div_pos ha (by positivity)
  have eq : t * D = a / 2 := by unfold t; field_simp
  have scale : t * C < a :=
    (mul_le_mul_of_nonneg_left (le_max_left C 1) ht.le).trans_lt (by linarith)
  apply finite_steps (Set.range (@line S)) (Set.finite_range _) (fun i => sRefl M i)
    pos (show 0 < 2*t*a from by positivity)
  intro x hx le ns
  obtain ⟨i,hi⟩ := big_pairing cs H hx le ht ha scale lower
  have plus : sRefl M i x ∈ roots cs := by
    rcases signs cs hx (cs.simple i) with h|h
    · have r := act_root cs (cs.simple i) hx h
      change titsRep cs (cs.simple i) x ∈ roots cs at r
      rwa [titsRep_simple] at r
    · rw [titsRep_simple] at h
      exact (ns ⟨i,(flips cs hx h).symm⟩).elim
  refine ⟨i,sRefl M i x,plus,?_,?_⟩
  · rw [sRefl_apply,map_sub,map_smul,smul_eq_mul]
    have m : (2*t)*a ≤ (2*bilin M i x)*H (line i) :=
      mul_le_mul (by linarith) (lower i) ha.le (by linarith)
    unfold line at m
    linarith
  · rw [← Module.End.mul_apply,sRefl_mul_self,Module.End.one_apply]
end Tower162
end
end

-- Ends162
section
noncomputable section
namespace Ends162
open Traces161 AdditiveEx161 DihedralBruhat161
open Hidden159 Double159 TitsExchange159 DescentPersist159 SupportRestriction159 Bridge160
open scoped Classical
variable {S W : Type*} [Fintype S] [Group W] {M : CoxeterMatrix S}
  (cs : CoxeterSystem M W)
private lemma bilinForm_symm (u v : S → ℝ) : bilinForm M u v = bilinForm M v u := by
  unfold bilinForm bilin
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [cEntry_symm]; ring
private lemma bilinForm_add_left (u v w : S → ℝ) :
    bilinForm M (u + v) w = bilinForm M u w + bilinForm M v w := by
  unfold bilinForm
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
private lemma bilinForm_sub_left (u v w : S → ℝ) :
    bilinForm M (u - v) w = bilinForm M u w - bilinForm M v w := by
  unfold bilinForm
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
private lemma bilinForm_smul_left (c : ℝ) (u v : S → ℝ) :
    bilinForm M (c • u) v = c * bilinForm M u v := by
  unfold bilinForm
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
private lemma bilinForm_add_right (u v w : S → ℝ) :
    bilinForm M u (v + w) = bilinForm M u v + bilinForm M u w := by
  rw [bilinForm_symm, bilinForm_add_left, bilinForm_symm, bilinForm_symm (M := M) w u]
private lemma bilinForm_smul_right (c : ℝ) (u v : S → ℝ) :
    bilinForm M u (c • v) = c * bilinForm M u v := by
  rw [bilinForm_symm, bilinForm_smul_left, bilinForm_symm]
private lemma isPosVec_add_smul {u v : S → ℝ} (hu : IsPosVec u) (hv : IsPosVec v)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : IsPosVec (a • u + b • v) := by
  refine ⟨fun s => add_nonneg (mul_nonneg (le_of_lt ha) (hu.1 s))
    (mul_nonneg (le_of_lt hb) (hv.1 s)), ?_⟩
  intro h0
  have hsum := congrArg hLin h0
  simp only [map_add, map_smul, smul_eq_mul, map_zero] at hsum
  have hhu : 0 < hLin u := hLin_pos hu
  have hhv : 0 < hLin v := hLin_pos hv
  nlinarith
omit [Fintype S] in
private lemma mem_span_pair_of_strictPosBracket {a b c : S → ℝ} (h : StrictPosBracket a b c) :
    c ∈ Submodule.span ℝ ({a, b} : Set (S → ℝ)) := by
  obtain ⟨α, β, _, _, hEq⟩ := h.2
  rw [Submodule.mem_span_pair]
  exact ⟨α, β, hEq.symm⟩
private lemma exists_plane_min {x r : S → ℝ} (hx : x ∈ roots cs) (hr : r ∈ roots cs) (hne : x ≠ r) :
    let P : Set (S → ℝ) := (Submodule.span ℝ ({x, r} : Set (S → ℝ)) : Set (S → ℝ))
    ∃ u ∈ roots cs, u ∈ P ∧ ∀ p ∈ roots cs, p ∈ P → planeCoord x r u ≤ planeCoord x r p := by
  intro P
  have hxP : x ∈ P := Submodule.subset_span (Set.mem_insert x {r})
  set L : Set (S → ℝ) := {p | p ∈ roots cs ∧ p ∈ P ∧ planeCoord x r p < planeCoord x r x}
  by_cases hLempty : L = ∅
  · refine ⟨x, hx, hxP, fun p hp hpP => ?_⟩
    by_contra hlt
    have : p ∈ L := ⟨hp, hpP, lt_of_not_ge hlt⟩
    rw [hLempty] at this
    exact this
  · have hLne : L.Nonempty := Set.nonempty_iff_ne_empty.mpr hLempty
    by_cases hsub : L ⊆ Hidden159.inv cs (rootRefl cs x)
    · have hfin : L.Finite := (Double159.finite_inv cs (rootRefl cs x)).subset hsub
      have hfne : hfin.toFinset.Nonempty := by
        obtain ⟨y, hy⟩ := hLne
        exact ⟨y, hfin.mem_toFinset.mpr hy⟩
      obtain ⟨u, hu_mem, hu_min⟩ := hfin.toFinset.exists_min_image (planeCoord x r) hfne
      have huL : u ∈ L := hfin.mem_toFinset.mp hu_mem
      refine ⟨u, huL.1, huL.2.1, fun p hp hpP => ?_⟩
      by_cases hlt : planeCoord x r p < planeCoord x r x
      · exact hu_min p (hfin.mem_toFinset.mpr ⟨hp, hpP, hlt⟩)
      · exact le_trans (le_of_lt huL.2.2) (le_of_not_gt hlt)
    ·
      have hex_z0 : ∃ z₀ ∈ L, z₀ ∉ Hidden159.inv cs (rootRefl cs x) := by
        by_contra h
        apply hsub
        intro y hy
        by_contra hni
        exact h ⟨y, hy, hni⟩
      obtain ⟨z₀, hz₀L, hz₀_ni⟩ := hex_z0
      have hz₀_sx_pos : IsPosVec (titsRep cs (rootRefl cs x) z₀) := by
        rcases Double159.signs cs hz₀L.1 (rootRefl cs x) with hpos | hneg
        · exact hpos
        · exact absurd ⟨hz₀L.1, hneg⟩ hz₀_ni
      have hex_z : ∃ z ∈ L, bilinForm M z x ≤ 0 := by
        by_cases hb : bilinForm M z₀ x ≤ 0
        · exact ⟨z₀, hz₀L, hb⟩
        · have hbpos : 0 < bilinForm M z₀ x := lt_of_not_ge hb
          set z := titsRep cs (rootRefl cs x) z₀
          have hz_root : z ∈ roots cs := by
            obtain ⟨w, i, hw⟩ := hz₀L.1.2
            exact ⟨hz₀_sx_pos, rootRefl cs x * w, i, by rw [map_mul, Module.End.mul_apply, hw]⟩
          have hzP : z ∈ P := by
            dsimp only [z]; rw [titsRep_rootRefl cs hx]
            exact Submodule.sub_mem _ hz₀L.2.1 (Submodule.smul_mem _ _ hxP)
          have hbzx : bilinForm M z x = -bilinForm M z₀ x := by
            dsimp only [z]
            rw [titsRep_rootRefl cs hx, bilinForm_sub_left, bilinForm_smul_left,
              Double159.norm cs hx, bilinForm_symm (M := M) x z₀]
            ring
          have hz_ne_x : z ≠ x := by
            intro hzx
            have h1 := Double159.norm cs hx
            rw [← hzx] at h1
            have h2 : bilinForm M z x = 1 := by rw [hzx]; exact Double159.norm cs hx
            linarith
          have hz₀_eq : z₀ = (1 : ℝ) • z + (2 * bilinForm M x z₀) • x := by
            dsimp only [z]; rw [one_smul, titsRep_rootRefl cs hx]; abel
          have hbr : StrictPosBracket z x z₀ := by
            refine ⟨fun t ht hxz => hz_ne_x (root_eq_of_pos_smul cs hz_root hx ht hxz).symm,
              1, 2 * bilinForm M x z₀, one_pos, ?_, hz₀_eq⟩
            rw [bilinForm_symm (M := M) x z₀]; linarith
          have hbet := (strictPosBracket_iff_between cs hx hr hne hz_root hx hz₀L.1 hzP hxP hz₀L.2.1).mp hbr
          have hz_lt : planeCoord x r z < planeCoord x r x := by
            rcases hbet with ⟨h1, h2⟩ | ⟨h1, _⟩
            · exact lt_trans h1 h2
            · linarith [hz₀L.2.2]
          exact ⟨z, ⟨hz_root, hzP, hz_lt⟩, by linarith⟩
      obtain ⟨z, hzL, hbzx⟩ := hex_z
      set T : Set (S → ℝ) := {p | p ∈ roots cs ∧ p ∈ P ∧ planeCoord x r p < planeCoord x r z}
      have hTsub : T ⊆ Hidden159.inv cs (rootRefl cs z) := by
        intro p hpT
        have hbr : StrictPosBracket p x z :=
          (strictPosBracket_iff_between cs hx hr hne hpT.1 hx hzL.1 hpT.2.1 hxP hzL.2.1).mpr
            (Or.inl ⟨hpT.2.2, hzL.2.2⟩)
        obtain ⟨c₁, c₂, hc₁, hc₂, hz_eq⟩ := hbr.2
        set α := c₁⁻¹
        set β := c₂ / c₁
        have hα : 0 < α := inv_pos.mpr hc₁
        have hβ : 0 < β := div_pos hc₂ hc₁
        have hp_eq : p = α • z - β • x := by
          have h1 : c₁ • p = z - c₂ • x := eq_sub_of_add_eq hz_eq.symm
          have h2 := congrArg (fun v => c₁⁻¹ • v) h1
          rw [smul_smul, inv_mul_cancel₀ (ne_of_gt hc₁), one_smul, smul_sub, smul_smul,
            ← div_eq_inv_mul] at h2
          exact h2
        have hneg_vec : -(titsRep cs (rootRefl cs z) p) =
            (α - 2 * β * bilinForm M z x) • z + β • x := by
          rw [hp_eq, map_sub, map_smul, map_smul, titsRep_rootRefl_self cs hzL.1,
            titsRep_rootRefl cs hzL.1 x]
          ext s
          simp only [Pi.neg_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        have hcoef : 0 < α - 2 * β * bilinForm M z x := by
          have : 2 * β * bilinForm M z x ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by linarith) hbzx
          linarith
        have hneg_sz : IsNegVec (titsRep cs (rootRefl cs z) p) := by
          change IsPosVec (-(titsRep cs (rootRefl cs z) p))
          rw [hneg_vec]
          exact isPosVec_add_smul hzL.1.1 hx.1 hcoef hβ
        exact ⟨hpT.1, hneg_sz⟩
      have hTfin : T.Finite := (Double159.finite_inv cs (rootRefl cs z)).subset hTsub
      by_cases hTempty : T = ∅
      · refine ⟨z, hzL.1, hzL.2.1, fun p hp hpP => ?_⟩
        by_contra hlt
        have : p ∈ T := ⟨hp, hpP, lt_of_not_ge hlt⟩
        rw [hTempty] at this
        exact this
      · have hTne : hTfin.toFinset.Nonempty := by
          obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hTempty
          exact ⟨y, hTfin.mem_toFinset.mpr hy⟩
        obtain ⟨u, hu_mem, hu_min⟩ := hTfin.toFinset.exists_min_image (planeCoord x r) hTne
        have huT : u ∈ T := hTfin.mem_toFinset.mp hu_mem
        refine ⟨u, huT.1, huT.2.1, fun p hp hpP => ?_⟩
        by_cases hlt : planeCoord x r p < planeCoord x r z
        · exact hu_min p (hTfin.mem_toFinset.mpr ⟨hp, hpP, hlt⟩)
        · exact le_trans (le_of_lt huT.2.2) (le_of_not_gt hlt)
private lemma exists_plane_max {x r : S → ℝ} (hx : x ∈ roots cs) (hr : r ∈ roots cs) (hne : x ≠ r) :
    let P : Set (S → ℝ) := (Submodule.span ℝ ({x, r} : Set (S → ℝ)) : Set (S → ℝ))
    ∃ v ∈ roots cs, v ∈ P ∧ ∀ p ∈ roots cs, p ∈ P → planeCoord x r p ≤ planeCoord x r v := by
  intro P
  have hspan : (Submodule.span ℝ ({r, x} : Set (S → ℝ)) : Set (S → ℝ)) = P := by
    dsimp only [P]; rw [Set.pair_comm]
  obtain ⟨v, hv, hvP', hvmin⟩ := exists_plane_min cs hr hx hne.symm
  rw [hspan] at hvP'
  refine ⟨v, hv, hvP', fun p hp hpP => ?_⟩
  have h1 := hvmin p hp (by rwa [hspan])
  rw [planeCoord_swap cs hx hr hne hv hvP', planeCoord_swap cs hx hr hne hp hpP] at h1
  linarith
theorem endpoints_coord {x r : S → ℝ} (hx : x ∈ roots cs) (hr : r ∈ roots cs) (hne : x ≠ r) :
    let P : Set (S → ℝ) := (Submodule.span ℝ ({x, r} : Set (S → ℝ)) : Set (S → ℝ))
    ∃ u ∈ roots cs, ∃ v ∈ roots cs,
      u ∈ P ∧ v ∈ P ∧ u ≠ v ∧ bilinForm M u v ≤ 0 ∧
      (∀ p ∈ roots cs, p ∈ P → planeCoord x r u ≤ planeCoord x r p ∧ planeCoord x r p ≤ planeCoord x r v) ∧
      (∀ p ∈ roots cs, p ∈ P → p = u ∨ p = v ∨ (∃ c d : ℝ, 1 ≤ c ∧ 1 ≤ d ∧ p = c • u + d • v)) := by
  intro P
  obtain ⟨u, hu, huP, hmin⟩ := exists_plane_min cs hx hr hne
  obtain ⟨v, hv, hvP, hmax⟩ := exists_plane_max cs hx hr hne
  have hxP : x ∈ P := Submodule.subset_span (Set.mem_insert x {r})
  have hrP : r ∈ P := Submodule.subset_span (Set.mem_insert_of_mem x (Set.mem_singleton r))
  have huv_lt : planeCoord x r u < planeCoord x r v := by
    have hne_xr : planeCoord x r x ≠ planeCoord x r r := fun heq =>
      hne (planeCoord_inj cs hx hr hne hx hr hxP hrP heq)
    have h1 := hmin x hx hxP
    have h2 := hmin r hr hrP
    have h3 := hmax x hx hxP
    have h4 := hmax r hr hrP
    rcases lt_or_gt_of_ne hne_xr with hlt | hgt <;> linarith
  have huv : u ≠ v := fun h => ne_of_lt huv_lt (by rw [h])
  have hbuv : bilinForm M u v ≤ 0 := by
    by_contra hpos
    have hpos' : 0 < bilinForm M u v := lt_of_not_ge hpos
    have hw := refl_extreme_preserves_pos cs hx hr hne hu hv huP hvP hmin huv.symm
    set w := titsRep cs (rootRefl cs u) v
    have hv_eq : v = (1 : ℝ) • w + (2 * bilinForm M u v) • u := by
      dsimp only [w]; rw [one_smul, titsRep_rootRefl cs hu]; abel
    have hbr : StrictPosBracket w u v :=
      ⟨fun t ht huw => hw.2.2 (root_eq_of_pos_smul cs hw.1 hu ht huw).symm,
        1, 2 * bilinForm M u v, one_pos, by linarith, hv_eq⟩
    have hbet := (strictPosBracket_iff_between cs hx hr hne hw.1 hu hv hw.2.1 huP hvP).mp hbr
    have hwm := hmin w hw.1 hw.2.1
    have hwM := hmax w hw.1 hw.2.1
    rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  have hge_one_right : ∀ (p : S → ℝ), p ∈ roots cs → p ∈ P →
      ∀ c d : ℝ, 0 < c → 0 < d → p = c • u + d • v → 1 ≤ d := by
    intro p hp hpP c d hc hd hp_eq
    have hpu : p ≠ u := by
      intro h
      have h0 : (c - 1) • u + d • v = 0 := by
        rw [sub_smul, one_smul]
        calc c • u - u + d • v = (c • u + d • v) - u := by abel
          _ = p - u := by rw [← hp_eq]
          _ = 0 := sub_eq_zero.mpr h
      exact ne_of_gt hd (roots_linIndep cs hu hv huv h0).2
    have hq := refl_extreme_preserves_pos cs hx hr hne hu hp huP hpP hmin hpu
    set q := titsRep cs (rootRefl cs u) p
    have hbup : bilinForm M u p = c + d * bilinForm M u v := by
      rw [hp_eq, bilinForm_add_right, bilinForm_smul_right, bilinForm_smul_right,
        Double159.norm cs hu, mul_one]
    have hq_eq : q = (-c - 2 * d * bilinForm M u v) • u + d • v := by
      dsimp only [q]
      rw [titsRep_rootRefl cs hu, hbup, hp_eq]
      ext s; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hα_nn : 0 ≤ -c - 2 * d * bilinForm M u v := by
      by_cases hqv : q = v
      · have h0 : (-c - 2 * d * bilinForm M u v) • u + (d - 1) • v = 0 := by
          ext s
          have h1 := congrFun hq_eq s
          have h2 := congrFun hqv s
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2 ⊢
          linarith
        linarith [(roots_linIndep cs hu hv huv h0).1]
      · have hq_gt : planeCoord x r u < planeCoord x r q :=
          lt_of_le_of_ne (hmin q hq.1 hq.2.1) (fun heq =>
            hq.2.2 (planeCoord_inj cs hx hr hne hu hq.1 huP hq.2.1 heq).symm)
        have hq_lt : planeCoord x r q < planeCoord x r v :=
          lt_of_le_of_ne (hmax q hq.1 hq.2.1) (fun heq =>
            hqv (planeCoord_inj cs hx hr hne hq.1 hv hq.2.1 hvP heq))
        have hqbr : StrictPosBracket u v q :=
          (strictPosBracket_iff_between cs hx hr hne hu hv hq.1 huP hvP hq.2.1).mpr
            (Or.inl ⟨hq_gt, hq_lt⟩)
        obtain ⟨c', d', hc', _, hq_eq'⟩ := hqbr.2
        have h0 : (-c - 2 * d * bilinForm M u v - c') • u + (d - d') • v = 0 := by
          ext s
          have h1 := congrFun hq_eq s
          have h2 := congrFun hq_eq' s
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2 ⊢
          linarith
        linarith [(roots_linIndep cs hu hv huv h0).1]
    have hnorm : bilinForm M p p = c * (c + 2 * d * bilinForm M u v) + d * d := by
      rw [hp_eq, bilinForm_add_left, bilinForm_add_right, bilinForm_add_right,
        bilinForm_smul_left, bilinForm_smul_left, bilinForm_smul_left, bilinForm_smul_left,
        bilinForm_smul_right, bilinForm_smul_right, bilinForm_smul_right, bilinForm_smul_right,
        Double159.norm cs hu, Double159.norm cs hv, bilinForm_symm (M := M) v u]
      ring
    rw [Double159.norm cs hp] at hnorm
    have hprod : c * (c + 2 * d * bilinForm M u v) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hc) (by linarith)
    nlinarith
  have hge_one_left : ∀ (p : S → ℝ), p ∈ roots cs → p ∈ P →
      ∀ c d : ℝ, 0 < c → 0 < d → p = c • u + d • v → 1 ≤ c := by
    intro p hp hpP c d hc hd hp_eq
    have hpv : p ≠ v := by
      intro h
      have h0 : c • u + (d - 1) • v = 0 := by
        rw [sub_smul, one_smul]
        calc c • u + (d • v - v) = (c • u + d • v) - v := by abel
          _ = p - v := by rw [← hp_eq]
          _ = 0 := sub_eq_zero.mpr h
      exact ne_of_gt hc (roots_linIndep cs hu hv huv h0).1
    have hspan : Submodule.span ℝ ({r, x} : Set (S → ℝ)) =
        Submodule.span ℝ ({x, r} : Set (S → ℝ)) := by rw [Set.pair_comm]
    have hvmin' : ∀ y ∈ roots cs, y ∈ Submodule.span ℝ ({r, x} : Set (S → ℝ)) →
        planeCoord r x v ≤ planeCoord r x y := by
      intro y hy hyP'
      have hyP : y ∈ P := by dsimp only [P]; rwa [← hspan]
      rw [planeCoord_swap cs hx hr hne hv hvP, planeCoord_swap cs hx hr hne hy hyP]
      linarith [hmax y hy hyP]
    have hq := refl_extreme_preserves_pos cs hr hx hne.symm hv hp
      (hspan.symm ▸ hvP) (hspan.symm ▸ hpP) hvmin' hpv
    set q := titsRep cs (rootRefl cs v) p
    have hqP : q ∈ P := by dsimp only [P]; rw [← hspan]; exact hq.2.1
    have hbvp : bilinForm M v p = d + c * bilinForm M u v := by
      rw [hp_eq, bilinForm_add_right, bilinForm_smul_right, bilinForm_smul_right,
        Double159.norm cs hv, bilinForm_symm (M := M) v u, mul_one]
      ring
    have hq_eq : q = c • u + (-d - 2 * c * bilinForm M u v) • v := by
      dsimp only [q]
      rw [titsRep_rootRefl cs hv, hbvp, hp_eq]
      ext s; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hβ_nn : 0 ≤ -d - 2 * c * bilinForm M u v := by
      by_cases hqu : q = u
      · have h0 : (c - 1) • u + (-d - 2 * c * bilinForm M u v) • v = 0 := by
          ext s
          have h1 := congrFun hq_eq s
          have h2 := congrFun hqu s
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2 ⊢
          linarith
        linarith [(roots_linIndep cs hu hv huv h0).2]
      · have hq_gt : planeCoord x r u < planeCoord x r q :=
          lt_of_le_of_ne (hmin q hq.1 hqP) (fun heq =>
            hqu (planeCoord_inj cs hx hr hne hu hq.1 huP hqP heq).symm)
        have hq_lt : planeCoord x r q < planeCoord x r v :=
          lt_of_le_of_ne (hmax q hq.1 hqP) (fun heq =>
            hq.2.2 (planeCoord_inj cs hx hr hne hq.1 hv hqP hvP heq))
        have hqbr : StrictPosBracket u v q :=
          (strictPosBracket_iff_between cs hx hr hne hu hv hq.1 huP hvP hqP).mpr
            (Or.inl ⟨hq_gt, hq_lt⟩)
        obtain ⟨c', d', _, hd', hq_eq'⟩ := hqbr.2
        have h0 : (c - c') • u + (-d - 2 * c * bilinForm M u v - d') • v = 0 := by
          ext s
          have h1 := congrFun hq_eq s
          have h2 := congrFun hq_eq' s
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2 ⊢
          linarith
        linarith [(roots_linIndep cs hu hv huv h0).2]
    have hnorm : bilinForm M p p = d * (d + 2 * c * bilinForm M u v) + c * c := by
      rw [hp_eq, bilinForm_add_left, bilinForm_add_right, bilinForm_add_right,
        bilinForm_smul_left, bilinForm_smul_left, bilinForm_smul_left, bilinForm_smul_left,
        bilinForm_smul_right, bilinForm_smul_right, bilinForm_smul_right, bilinForm_smul_right,
        Double159.norm cs hu, Double159.norm cs hv, bilinForm_symm (M := M) v u]
      ring
    rw [Double159.norm cs hp] at hnorm
    have hprod : d * (d + 2 * c * bilinForm M u v) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hd) (by linarith)
    nlinarith
  refine ⟨u, hu, v, hv, huP, hvP, huv, hbuv,
    fun p hp hpP => ⟨hmin p hp hpP, hmax p hp hpP⟩, ?_⟩
  intro p hp hpP
  by_cases hpu : p = u
  · exact Or.inl hpu
  · by_cases hpv : p = v
    · exact Or.inr (Or.inl hpv)
    · right; right
      have hp_gt : planeCoord x r u < planeCoord x r p :=
        lt_of_le_of_ne (hmin p hp hpP) (fun heq =>
          hpu (planeCoord_inj cs hx hr hne hu hp huP hpP heq).symm)
      have hp_lt : planeCoord x r p < planeCoord x r v :=
        lt_of_le_of_ne (hmax p hp hpP) (fun heq =>
          hpv (planeCoord_inj cs hx hr hne hp hv hpP hvP heq))
      have hbr : StrictPosBracket u v p :=
        (strictPosBracket_iff_between cs hx hr hne hu hv hp huP hvP hpP).mpr
          (Or.inl ⟨hp_gt, hp_lt⟩)
      obtain ⟨c, d, hc, hd, hp_eq⟩ := hbr.2
      exact ⟨c, d, hge_one_left p hp hpP c d hc hd hp_eq,
        hge_one_right p hp hpP c d hc hd hp_eq, hp_eq⟩
theorem endpoints {x r : S → ℝ} (hx : x ∈ roots cs) (hr : r ∈ roots cs) (hne : x ≠ r) :
    ∃ u ∈ roots cs, ∃ v ∈ roots cs,
      u ∈ Submodule.span ℝ ({x, r} : Set (S → ℝ)) ∧
      v ∈ Submodule.span ℝ ({x, r} : Set (S → ℝ)) ∧
      u ≠ v ∧ bilinForm M u v ≤ 0 ∧
      (∀ p ∈ roots cs, p ∈ Submodule.span ℝ ({x, r} : Set (S → ℝ)) →
        p = u ∨ p = v ∨ (∃ c d : ℝ, 1 ≤ c ∧ 1 ≤ d ∧ p = c • u + d • v)) := by
  obtain ⟨u, hu, v, hv, huP, hvP, huv, hbuv, _, hclass⟩ := endpoints_coord cs hx hr hne
  exact ⟨u, hu, v, hv, huP, hvP, huv, hbuv, hclass⟩
theorem regular (H : (S → ℝ) →ₗ[ℝ] ℝ) (hp : ∀ r ∈ roots cs, 0 < H r)
    {G : Set (S → ℝ)} {x : S → ℝ}
    (sub : G ⊆ roots cs) (hx : x ∈ roots cs) (fresh : x ∉ G)
    (prior : ∀ r ∈ roots cs, H r < H x → r ∈ G)
    (upper : ∀ r ∈ G, H r ≤ H x) :
    Regular StrictPosBracket G x := by
  refine ⟨fresh, fun _ _ _ h => h.symm, fun _ _ h => h.diag, ?_⟩
  intro a p haG hpG haxp
  have ha : a ∈ roots cs := sub haG
  have hp_root : p ∈ roots cs := sub hpG
  have hax : a ≠ x := fun h => fresh (h ▸ haG)
  set P : Set (S → ℝ) := (Submodule.span ℝ ({a, x} : Set (S → ℝ)) : Set (S → ℝ))
  have haP : a ∈ P := Submodule.subset_span (Set.mem_insert a {x})
  have hxP : x ∈ P := Submodule.subset_span (Set.mem_insert_of_mem a (Set.mem_singleton x))
  have hpP : p ∈ P := mem_span_pair_of_strictPosBracket haxp
  obtain ⟨u, hu, v, hv, huP, hvP, huv, _, hbounds, hclass⟩ := endpoints_coord cs ha hx hax
  have hbet := (strictPosBracket_iff_between cs ha hx hax ha hx hp_root haP hxP hpP).mp haxp
  have hpu : p ≠ u := by
    intro h; subst h
    have h1 := (hbounds a ha haP).1
    have h2 := (hbounds x hx hxP).1
    rcases hbet with ⟨ha_lt, _⟩ | ⟨hx_lt, _⟩ <;> linarith
  have hpv : p ≠ v := by
    intro h; subst h
    have h1 := (hbounds a ha haP).2
    have h2 := (hbounds x hx hxP).2
    rcases hbet with ⟨_, hx_gt⟩ | ⟨_, ha_gt⟩ <;> linarith
  have hp_int : ∃ c d : ℝ, 1 ≤ c ∧ 1 ≤ d ∧ p = c • u + d • v := by
    rcases hclass p hp_root hpP with rfl | rfl | hcd
    · exact absurd rfl hpu
    · exact absurd rfl hpv
    · exact hcd
  obtain ⟨c, d, hc1, hd1, hp_eq⟩ := hp_int
  have hHp_eq : H p = c * H u + d * H v := by
    have := congrArg H hp_eq
    simpa only [map_add, map_smul, smul_eq_mul] using this
  have hHu : 0 < H u := hp u hu
  have hHv : 0 < H v := hp v hv
  have hHp_le : H p ≤ H x := upper p hpG
  have huG : u ∈ G := prior u hu (by nlinarith)
  have hvG : v ∈ G := prior v hv (by nlinarith)
  have hxu : x ≠ u := fun h => fresh (h ▸ huG)
  have hxv : x ≠ v := fun h => fresh (h ▸ hvG)
  have hux_lt : planeCoord a x u < planeCoord a x x :=
    lt_of_le_of_ne (hbounds x hx hxP).1 (fun heq =>
      hxu (planeCoord_inj cs ha hx hax hu hx huP hxP heq).symm)
  have hxv_lt : planeCoord a x x < planeCoord a x v :=
    lt_of_le_of_ne (hbounds x hx hxP).2 (fun heq =>
      hxv (planeCoord_inj cs ha hx hax hx hv hxP hvP heq))
  rcases hbet with ⟨hap, hpx⟩ | ⟨hxp, hpa⟩
  ·
    refine ⟨v, hvG, ?_, ?_, ?_⟩
    · exact (strictPosBracket_iff_between cs ha hx hax ha hv hp_root haP hvP hpP).mpr
        (Or.inl ⟨hap, lt_trans hpx hxv_lt⟩)
    · exact (strictPosBracket_iff_between cs ha hx hax ha hv hx haP hvP hxP).mpr
        (Or.inl ⟨lt_trans hap hpx, hxv_lt⟩)
    · exact (strictPosBracket_iff_between cs ha hx hax hp_root hv hx hpP hvP hxP).mpr
        (Or.inl ⟨hpx, hxv_lt⟩)
  ·
    refine ⟨u, huG, ?_, ?_, ?_⟩
    · exact (strictPosBracket_iff_between cs ha hx hax ha hu hp_root haP huP hpP).mpr
        (Or.inr ⟨lt_trans hux_lt hxp, hpa⟩)
    · exact (strictPosBracket_iff_between cs ha hx hax ha hu hx haP huP hxP).mpr
        (Or.inr ⟨hux_lt, lt_trans hxp hpa⟩)
    · exact (strictPosBracket_iff_between cs ha hx hax hp_root hu hx hpP huP hxP).mpr
        (Or.inr ⟨hux_lt, hxp⟩)
end Ends162
end
end

-- Toggle162
section
namespace Move162
open Traces161
variable {α : Type*}
structure Turn (R : α → α → α → Prop) (Ω : Set α) (s : α) (g : α → α) : Prop where
  singleton : Bi R Ω {s}
  symm : ∀ ⦃a b r⦄, R a b r → R b a r
  diag : ∀ ⦃a r⦄, R a a r → False
  middle : ∀ ⦃a b r⦄, a ∈ Ω → b ∈ Ω → r ∈ Ω → R a b r → r ≠ s
  off : ∀ ⦃r⦄, r ∈ Ω → r ≠ s → g r ∈ Ω ∧ g r ≠ s
  twice : ∀ r, g (g r) = r
  row : ∀ ⦃a b r⦄, R a b r → R (g a) (g b) (g r)
  edge : ∀ ⦃b r⦄, b ∈ Ω → r ∈ Ω → R s b r → R s (g r) (g b)
def toggle (Ω : Set α) (s : α) (g : α → α) (A : Set α) : Set α :=
  {z | z ∈ Ω ∧ (z = s → s ∉ A) ∧ (z ≠ s → g z ∈ A)}
variable {R : α → α → α → Prop} {Ω A B : Set α} {s z : α} {g : α → α}
theorem Turn.here (t : Turn R Ω s g) : s ∈ Ω := t.singleton.1 (Set.mem_singleton _)
theorem Turn.at_s (t : Turn R Ω s g) : s ∈ toggle Ω s g A ↔ s ∉ A :=
  ⟨fun h => h.2.1 rfl,fun h => ⟨t.here,fun _ => h,fun no => (no rfl).elim⟩⟩
theorem Turn.off_s (t : Turn R Ω s g) (hz : z ∈ Ω) (ne : z ≠ s) :
    g z ∈ toggle Ω s g A ↔ z ∈ A := by
  obtain ⟨m,e⟩ := t.off hz ne
  exact ⟨fun h => t.twice z ▸ h.2.2 e,
    fun h => ⟨m,fun eq => (e eq).elim,fun _ => (t.twice z).symm ▸ h⟩⟩
theorem Turn.flip (t : Turn R Ω s g) :
    Ω \ toggle Ω s g A = toggle Ω s g (Ω \ A) := by
  ext r
  by_cases eq : r = s
  · subst r
    simp [t.at_s,t.here]
  by_cases hr : r ∈ Ω
  · simp [toggle,eq,hr,(t.off hr eq).1]
  simp [toggle,hr]
theorem Turn.edge_positive (t : Turn R Ω s g) (h : Bi R Ω A)
    (hs : s ∈ toggle Ω s g A) {b r : α} (hb : b ∈ toggle Ω s g A)
    (hr : r ∈ Ω) (rel : R s b r) : g r ∈ A := by
  have ne : b ≠ s := fun e => t.diag (e ▸ rel)
  by_contra miss
  have rn := t.middle t.here hb.1 hr rel
  exact (h.2.2 (show s ∈ Ω \ A from ⟨t.here,t.at_s.mp hs⟩)
    (show g r ∈ Ω \ A from ⟨(t.off hr rn).1,miss⟩)
    (t.off hb.1 ne).1 (t.edge hb.1 hr rel)).2 (hb.2.2 ne)
theorem Turn.closed (t : Turn R Ω s g) (h : Bi R Ω A) :
    Closed R Ω (toggle Ω s g A) := by
  intro a b r ha hb hr rel
  have ne := t.middle ha.1 hb.1 hr rel
  refine ⟨hr,fun eq => (ne eq).elim,fun _ => ?_⟩
  by_cases e : a = s
  · subst a
    exact t.edge_positive h ha hb hr rel
  by_cases f : b = s
  · subst b
    exact t.edge_positive h hb ha hr (t.symm rel)
  exact h.2.1 (ha.2.2 e) (hb.2.2 f) (t.off hr ne).1 (t.row rel)
theorem Turn.valid (t : Turn R Ω s g) (h : Bi R Ω A) :
    Bi R Ω (toggle Ω s g A) :=
  ⟨fun _ q => q.1,t.closed h,by rw [t.flip]; exact t.closed h.flip⟩
theorem Turn.back (t : Turn R Ω s g) (sub : A ⊆ Ω) :
    toggle Ω s g (toggle Ω s g A) = A := by
  ext z
  by_cases e : z = s
  · subst z
    simp only [t.at_s,not_not]
  by_cases hz : z ∈ Ω
  · exact ⟨fun h => (t.off_s hz e).mp (h.2.2 e),
      fun h => ⟨hz,fun f => (e f).elim,fun _ => (t.off_s hz e).mpr h⟩⟩
  exact iff_of_false (fun h => hz h.1) (fun h => hz (sub h))
theorem toggle_mono (same : s ∈ A ↔ s ∈ B) (sub : A ⊆ B) :
    toggle Ω s g A ⊆ toggle Ω s g B :=
  fun _ h => ⟨h.1,fun e b => h.2.1 e (same.mpr b),fun e => sub (h.2.2 e)⟩
def Turn.change (t : Turn R Ω s g) : Change R Ω s where
  pos := g
  act := toggle Ω s g
  valid := fun _ h => t.valid h
  off := fun _ _ _ hr ne => t.off_s hr ne
  flip := fun _ _ => t.at_s
  singleton := t.singleton
  back := fun _ h => t.back h.1
  mono := fun _ _ _ _ same sub => toggle_mono same sub
theorem Turn.delete (t : Turn R Ω s g) (h : Bi R Ω A) (m : s ∈ A) :
    t.change.act A = t.change.pos '' (A \ {s}) := by
  change toggle Ω s g A = g '' (A \ {s})
  apply Set.Subset.antisymm
  · intro r hr
    have ne : r ≠ s := fun e => hr.2.1 e m
    exact ⟨g r,⟨hr.2.2 ne,(t.off hr.1 ne).2⟩,t.twice r⟩
  rintro _ ⟨a,ha,rfl⟩
  exact (t.off_s (h.1 ha.1) ha.2).mpr ha.1
end Move162
end

-- Adjacent162
section
noncomputable section
namespace Move162
open Traces161 AdditiveEx161 Hidden159 TitsExchange159 SupportRestriction159
  DescentPersist159 DihedralBruhat161 Bridge160
open scoped Classical
variable {S W : Type*} [Fintype S] [Group W] {M : CoxeterMatrix S}
  (cs : CoxeterSystem M W)
theorem new_inv (w : W) (i : S) {r : S → ℝ}
    (m : r ∈ Hidden159.inv cs (w * cs.simple i)⁻¹)
    (miss : r ∉ Hidden159.inv cs w⁻¹) :
    r = titsRep cs w (Pi.single i 1) := by
  have hp := (Double159.signs cs m.1 w⁻¹).resolve_right (fun hn => miss ⟨m.1,hn⟩)
  have hn := m.2
  rw [mul_inv_rev,inv_eq_of_mul_eq_one_right (cs.simple_mul_simple_self _),
    map_mul,Module.End.mul_apply,titsRep_simple] at hn
  have eq : titsRep cs w⁻¹ r = Pi.single i 1 :=
    Double159.flips cs (act_root cs w⁻¹ m.1 hp) hn
  rw [← eq,← Module.End.mul_apply,← map_mul,mul_inv_cancel,map_one,Module.End.one_apply]
theorem adjacent (w : W) (i : S) (hx : IsPosVec (titsRep cs w (Pi.single i 1))) :
    Hidden159.inv cs (w * cs.simple i)⁻¹ =
      insert (titsRep cs w (Pi.single i 1)) (Hidden159.inv cs w⁻¹) ∧
    titsRep cs w (Pi.single i 1) ∉ Hidden159.inv cs w⁻¹ := by
  have eh : titsRep cs w⁻¹ (titsRep cs w (Pi.single i 1)) = Pi.single i 1 := by
    rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply]
  refine ⟨Set.Subset.antisymm ?_ ?_,fun h => incompatible (isPosVec_single i) (eh ▸ h.2)⟩
  · intro r hr
    by_cases h : r ∈ Hidden159.inv cs w⁻¹
    · exact Or.inr h
    exact Or.inl (new_inv cs w i hr h)
  rintro r (rfl|m)
  · refine ⟨⟨hx,w,i,rfl⟩,?_⟩
    rw [mul_inv_rev,inv_eq_of_mul_eq_one_right (cs.simple_mul_simple_self _),
      map_mul,Module.End.mul_apply,titsRep_simple,eh,sRefl_single_self]
    simpa [IsNegVec] using isPosVec_single i
  by_contra miss
  have mw : r ∈ Hidden159.inv cs (w * cs.simple i * cs.simple i)⁻¹ := by
    rwa [mul_assoc,cs.simple_mul_simple_self,mul_one]
  have e := new_inv cs (w * cs.simple i) i mw miss
  rw [map_mul,Module.End.mul_apply,titsRep_simple,sRefl_single_self,map_neg] at e
  exact incompatible m.1.1 (e.symm ▸ (show IsNegVec (-(titsRep cs w (Pi.single i 1))) from
    by simpa [IsNegVec] using hx))
theorem bi_single (i : S) : Bi StrictPosBracket (roots cs) {Pi.single i 1} := by
  have e := (adjacent cs 1 i (by rw [map_one]; exact isPosVec_single i)).1
  have h := bi_invSet cs (1 * cs.simple i)
  rw [e,_root_.inv_one,Hidden159.inv_one,map_one,Module.End.one_apply] at h
  simpa using h
theorem finiteWall {x : S → ℝ} (hx : x ∈ roots cs) :
    ∃ N : Set (S → ℝ), N.Finite ∧ Wall StrictPosBracket (roots cs) N x := by
  obtain ⟨w,i,rfl⟩ := hx.2
  obtain ⟨e,miss⟩ := adjacent cs w i hx.1
  exact ⟨_,Double159.finite_inv cs w⁻¹,bi_invSet cs w,e ▸ bi_invSet cs (w * cs.simple i),miss⟩
theorem hasWall {x : S → ℝ} (hx : x ∈ roots cs) :
    ∃ N, Wall StrictPosBracket (roots cs) N x := by
  obtain ⟨N,_,h⟩ := finiteWall cs hx
  exact ⟨N,h⟩
end Move162
end
end

-- Reflect162
section
noncomputable section
namespace Move162
open Traces161 AdditiveEx161 Hidden159 TitsExchange159 SupportRestriction159
  DescentPersist159 DihedralBruhat161 Bridge160
open scoped Classical
variable {S W : Type*} [Fintype S] [Group W] {M : CoxeterMatrix S}
  (cs : CoxeterSystem M W)
theorem twice (M : CoxeterMatrix S) (i : S) (r : S → ℝ) :
    sRefl M i (sRefl M i r) = r := by
  rw [← Module.End.mul_apply,sRefl_mul_self,Module.End.one_apply]
theorem off (i : S) {r : S → ℝ} (hr : r ∈ roots cs) (ne : r ≠ Pi.single i 1) :
    sRefl M i r ∈ roots cs ∧ sRefl M i r ≠ Pi.single i 1 := by
  have d := Double159.signs cs hr (cs.simple i)
  rw [titsRep_simple] at d
  have hp := d.resolve_right (fun hn => ne (Double159.flips cs hr hn))
  constructor
  · rw [← titsRep_simple cs i]
    exact act_root cs (cs.simple i) hr (by
      change IsPosVec (titsRep cs (cs.simple i) r)
      rwa [titsRep_simple])
  intro e
  have h := congrArg (sRefl M i) e
  rw [twice,sRefl_single_self] at h
  exact incompatible hr.1 (h.symm ▸ (show IsNegVec (-Pi.single i (1 : ℝ)) from
    by simpa [IsNegVec] using isPosVec_single i))
theorem middle (i : S) {a b r : S → ℝ} (ha : a ∈ roots cs)
    (hb : b ∈ roots cs) (hr : r ∈ roots cs) (br : StrictPosBracket a b r) :
    r ≠ Pi.single i 1 := by
  by_cases ea : a = r
  · subst a
    exact (StrictPosBracket.no_end (hLin_pos hr.1) (hLin_pos hb.1) br).elim
  by_cases eb : b = r
  · subst b
    exact (StrictPosBracket.no_end (hLin_pos hr.1) (hLin_pos ha.1) br.symm).elim
  intro eq
  subst r
  exact ((bi_single cs i).2.2 (show a ∈ roots cs \ {Pi.single i 1} from ⟨ha,ea⟩)
    (show b ∈ roots cs \ {Pi.single i 1} from ⟨hb,eb⟩) hr br).2 rfl
theorem row (M : CoxeterMatrix S) (i : S) {a b r : S → ℝ} (br : StrictPosBracket a b r) :
    StrictPosBracket (sRefl M i a) (sRefl M i b) (sRefl M i r) := by
  refine ⟨fun t ht eq => br.1 t ht ?_,?_⟩
  · have h := congrArg (sRefl M i) eq
    rwa [map_smul,twice,twice] at h
  obtain ⟨c,d,hc,hd,e⟩ := br.2
  exact ⟨c,d,hc,hd,by rw [e,map_add,map_smul,map_smul]⟩
theorem edge (i : S) {b r : S → ℝ} (hb : b ∈ roots cs) (hr : r ∈ roots cs)
    (br : StrictPosBracket (Pi.single i 1) b r) :
    StrictPosBracket (Pi.single i 1) (sRefl M i r) (sRefl M i b) := by
  have ne := middle cs i (single_pos cs i) hb hr br
  obtain ⟨m,e⟩ := off cs i hr ne
  refine ⟨fun t ht eq => e (root_eq_of_pos_smul cs (single_pos cs i) m ht eq),?_⟩
  obtain ⟨c,d,hc,hd,h⟩ := br.2
  have key : c • Pi.single i (1 : ℝ) + sRefl M i r = d • sRefl M i b := by
    rw [h,map_add,map_smul,map_smul,sRefl_single_self,smul_neg,add_neg_cancel_left]
  refine ⟨d⁻¹ * c,d⁻¹,mul_pos (inv_pos.mpr hd) hc,inv_pos.mpr hd,?_⟩
  rw [← smul_smul,← smul_add,key,inv_smul_smul₀ hd.ne']
theorem reflectionTurn (i : S) :
    Turn StrictPosBracket (roots cs) (Pi.single i 1) (sRefl M i) where
  singleton := bi_single cs i
  symm := fun _ _ _ h => h.symm
  diag := fun _ _ h => h.diag
  middle := fun _ _ _ => middle cs i
  off := fun _ => off cs i
  twice := twice M i
  row := fun _ _ _ => row M i
  edge := fun _ _ => edge cs i
def simpleChange (i : S) :
    Change StrictPosBracket (roots cs) (Pi.single i 1) :=
  (reflectionTurn cs i).change
end Move162
end
end

-- Move162
section
noncomputable section
namespace Move162
open Traces161 AdditiveEx161 Hidden159 TitsExchange159 SupportRestriction159
  DescentPersist159 DihedralBruhat161 Bridge160
open scoped Classical
variable {S W : Type*} [Fintype S] [Group W] {M : CoxeterMatrix S}
  (cs : CoxeterSystem M W)
theorem positive_pair {r : S → ℝ} (hr : r ∈ roots cs) :
    ∃ i : S, 0 < bilin M i r := by
  by_contra! h
  have hn := Double159.norm cs hr
  have hn' : bilinForm M r r ≤ 0 := by
    exact Finset.sum_nonpos (fun i _ => mul_nonpos_of_nonneg_of_nonpos (hr.1.1 i) (h i))
  exact one_pos.not_ge (hn ▸ hn')
theorem decrease (i : S) {r : S → ℝ} (hp : 0 < bilin M i r) :
    hLin (sRefl M i r) < hLin r := by
  rw [sRefl_apply,map_sub,map_smul,smul_eq_mul]
  exact sub_lt_self _ (mul_pos (mul_pos (by norm_num) hp) (hLin_pos (isPosVec_single i)))
theorem descent (i : S) {r : S → ℝ} (hr : r ∈ roots cs)
    (ne : r ≠ Pi.single i 1) (hp : 0 < bilin M i r) :
    StrictPosBracket (Pi.single i 1) (sRefl M i r) r := by
  obtain ⟨m,e⟩ := off cs i hr ne
  refine ⟨fun t ht eq => e (root_eq_of_pos_smul cs (single_pos cs i) m ht eq),
    2 * bilin M i r,1,mul_pos (by norm_num) hp,one_pos,?_⟩
  rw [one_smul,sRefl_apply,add_comm,sub_add_cancel]
theorem minimum_simple {N : Set (S → ℝ)} (h : Bi StrictPosBracket (roots cs) N)
    (f : N.Finite) (n : N.Nonempty) : ∃ i : S, Pi.single i (1 : ℝ) ∈ N := by
  have n' : f.toFinset.Nonempty := by
    obtain ⟨r,m⟩ := n
    exact ⟨r,f.mem_toFinset.mpr m⟩
  obtain ⟨r,m,minimal⟩ := Finset.exists_min_image f.toFinset hLin n'
  have mr := f.mem_toFinset.mp m
  have hr := h.1 mr
  obtain ⟨i,hp⟩ := positive_pair cs hr
  refine ⟨i,?_⟩
  by_contra miss
  have ne : r ≠ Pi.single i 1 := fun e => miss (e ▸ mr)
  have no : sRefl M i r ∉ N :=
    fun u => (decrease i hp).not_ge (minimal _ (f.mem_toFinset.mpr u))
  exact (h.2.2 (show Pi.single i 1 ∈ roots cs \ N from ⟨single_pos cs i,miss⟩)
    (show sRefl M i r ∈ roots cs \ N from ⟨(off cs i hr ne).1,no⟩)
    hr (descent cs i hr ne hp)).2 mr
theorem peels : Peels StrictPosBracket (roots cs) := by
  intro N h f n
  obtain ⟨i,m⟩ := minimum_simple cs h f n
  exact ⟨_,m,simpleChange cs i,fun _ hv hs => (reflectionTurn cs i).delete hv hs⟩
end Move162
end
end

-- Actual162
section
noncomputable section
namespace Tower162
open Traces161 Hidden159 TitsExchange159 SupportRestriction159 Double159
open AdditiveEx161 DihedralBruhat161
open scoped Classical
variable {S W : Type*} [Fintype S] [Group W] {M : CoxeterMatrix S}
  (cs : CoxeterSystem M W) (H : (S → ℝ) →ₗ[ℝ] ℝ)
theorem canonicalPlanes (pos : ∀ x ∈ roots cs, 0 < H x) :
    Planes StrictPosBracket (roots cs) H (bilinForm M) :=
  planes cs H (fun _ _ => Ends162.endpoints cs) pos
theorem steps (pos : ∀ x ∈ roots cs, 0 < H x) :
    HeightSteps StrictPosBracket (roots cs) H :=
  fun _ _ => Ends162.regular cs H pos
theorem route (pos : ∀ x ∈ roots cs, 0 < H x)
    {F : ℕ → Set (S → ℝ)}
    (t : Tower StrictPosBracket (roots cs) F) (o : ByHeight H (roots cs) F) :
    Guided StrictPosBracket (roots cs) F :=
  (canonicalPlanes cs H pos).guided t o (Move162.peels cs) (fun _ => Move162.hasWall cs)
theorem weighted (pos : ∀ x ∈ roots cs, 0 < H x) :
    ∃ F, Tower StrictPosBracket (roots cs) F ∧ ByHeight H (roots cs) F ∧
      Guided StrictPosBracket (roots cs) F := by
  obtain ⟨F,t,o⟩ := height_tower (steps cs H pos) (finite_sublevel cs H pos)
  exact ⟨F,t,o,route cs H pos t o⟩
theorem canonical :
    ∃ F, Tower StrictPosBracket (roots cs) F ∧ ByHeight hLin (roots cs) F ∧
      Guided StrictPosBracket (roots cs) F :=
  weighted cs hLin fun _ h => hLin_pos h.1
end Tower162
end
end

-- Rules161
section
namespace Traces161
variable {α : Type*} {R : α → α → α → Prop} {U W V G Ω : Set α}
    {F : ℕ → Set α} {i : ℕ} {x : α} {K : Set α → α → Prop}
def Stable (K : Set α → α → Prop) (G W : Set α) :=
  ∀ ⦃r⦄, r ∈ G → K W r → r ∈ W
def Legal (K : Set α → α → Prop) (G W : Set α) :=
  W ⊆ G ∧ Stable K G W ∧ Stable K G (G \ W)
structure Rules (R : α → α → α → Prop) (Ω : Set α) (F : ℕ → Set α)
    (K : Set α → α → Prop) : Prop where
  mono : ∀ ⦃U V⦄, U ⊆ V → ∀ ⦃x⦄, K U x → K V x
  earlier : ∀ i x, x ∈ F (i+1) \ F i → ∀ U, K U x → K (U ∩ F i) x
  direct : ∀ i x, x ∈ F (i+1) \ F i → ∀ W, W ⊆ F i → Demand R W x → K W x
  sound : ∀ ⦃W⦄, Bi R Ω W → Stable K Ω W
def Consistent (F : ℕ → Set α) (K : Set α → α → Prop) :=
  ∀ i x, x ∈ F (i+1) \ F i → ∀ W, Legal K (F i) W → K W x → K (F i \ W) x → False
def run (K : Set α → α → Prop) (G U : Set α) : Set α :=
  {x | ∀ V, U ⊆ V → Stable K G V → x ∈ V}
theorem run_basic (g : Rules R Ω F K) (U G : Set α) :
    U ⊆ run K G U ∧ Stable K G (run K G U) := by
  refine ⟨fun _ u _ s _ => s u,?_⟩
  intro r hr h V s v
  exact v hr (g.mono (show run K G U ⊆ V from fun _ m => m V s v) h)
theorem Tower.arrived (t : Tower R Ω F) (hr : x ∈ F i) :
    ∃ k < i, x ∈ F (k+1) \ F k := by
  induction i with
  | zero => rw [t.start] at hr; exact hr.elim
  | succ i ih =>
    by_cases old : x ∈ F i
    · obtain ⟨k,l,m⟩ := ih old
      exact ⟨k,Nat.lt_succ_of_lt l,m⟩
    · exact ⟨i,Nat.lt_succ_self _,hr,old⟩
theorem Rules.restrict_to_stage (g : Rules R Ω F K) (t : Tower R Ω F)
    (r : x ∈ F i) (k : K U x) : K (U ∩ F i) x := by
  obtain ⟨j,l,m⟩ := t.arrived r
  exact g.mono (show U ∩ F j ⊆ U ∩ F i from fun _ z => ⟨z.1,t.mono (Nat.le_of_lt l) z.2⟩) (g.earlier _ _ m _ k)
theorem Rules.project (g : Rules R Ω F K) (t : Tower R Ω F)
    (i : ℕ) (s : U ∩ F i ⊆ V) (v : Stable K (F i) V) :
    run K Ω U ∩ F i ⊆ V := by
  let Z := {a | a ∈ F i → a ∈ V}
  have sub : U ⊆ Z := fun _ h m => s ⟨h,m⟩
  have stable : Stable K Ω Z := by
    intro a _ k m
    exact v m (g.mono (fun _ q => q.1 q.2) (g.restrict_to_stage t m k))
  exact fun _ h => h.1 Z sub stable h.2
theorem Rules.reason (g : Rules R Ω F K) (U : Set α)
    (h : x ∈ run K Ω U) (n : x ∉ U) : K (run K Ω U) x := by
  by_contra miss
  let V := {z | z ∈ run K Ω U ∧ z ≠ x}
  have sub : U ⊆ V := fun _ m => ⟨(run_basic g U Ω).1 m, fun e => n (e ▸ m)⟩
  have stable : Stable K Ω V := by
    intro r hr k
    have d := g.mono (show V ⊆ run K Ω U from fun _ q => q.1) k
    exact ⟨(run_basic g U Ω).2 hr d,fun e => miss (e ▸ d)⟩
  exact (h V sub stable).2 rfl
end Traces161
end

-- Horn161
section
namespace Traces161
variable {α : Type*} {R : α → α → α → Prop} {U W V G Ω : Set α}
    {F : ℕ → Set α} {i : ℕ} {x : α} {K : Set α → α → Prop}
theorem Rules.prefix_ok (g : Rules R Ω F K) (t : Tower R Ω F) (ok : Consistent F K)
    (u : Stable K Ω (Ω \ U)) (i : ℕ) : Legal K (F i) (run K Ω U ∩ F i) := by
  let V := run K Ω U
  have pos (j : ℕ) : Stable K (F j) (V ∩ F j) :=
    fun _ e k => ⟨(run_basic g U Ω).2 (t.within _ e) (g.mono Set.inter_subset_left k),e⟩
  induction i with
  | zero =>
    rw [t.start]
    exact ⟨Set.inter_subset_right, fun _ e _ => e.elim,fun _ e _ => e.elim⟩
  | succ i ih =>
    refine ⟨Set.inter_subset_right,pos (i+1),?_⟩
    intro x e k
    by_cases old : x ∈ F i
    · have h : K (F i \ (V ∩ F i)) x := by
        apply g.mono _ (g.restrict_to_stage t old k)
        exact fun _ q => ⟨q.2,fun j => q.1.2 ⟨j.1,q.1.1⟩⟩
      exact ⟨e,fun j => (ih.2.2 old h).2 ⟨j.1,old⟩⟩
    have m : x ∈ F (i+1) \ F i := ⟨e,old⟩
    refine ⟨e,?_⟩
    intro present
    have neg : K (F i \ (V ∩ F i)) x := by
      apply g.mono _ (g.earlier i x m _ k)
      exact fun _ q => ⟨q.2,fun j => q.1.2 ⟨j.1,q.1.1⟩⟩
    by_cases seed : x ∈ U
    · have sub : F i \ (V ∩ F i) ⊆ Ω \ U :=
        fun _ q => ⟨t.within i q.1,fun v => q.2 ⟨(run_basic g U Ω).1 v,q.1⟩⟩
      exact (u (t.within _ e) (g.mono sub neg)).2 seed
    · exact ok i x m _ ih (g.earlier _ _ m _ (g.reason U present.1 seed)) neg
theorem Rules.locally_bi (g : Rules R Ω F K) (t : Tower R Ω F)
    (leg : ∀ i, Legal K (F i) (V ∩ F i)) (i : ℕ) : Bi R (F i) (V ∩ F i) := by
  induction i with
  | zero =>
    rw [t.start]
    exact ⟨Set.inter_subset_right,fun _ _ _ _ _ e _ => e.elim,
      fun _ _ _ _ _ e _ => e.elim⟩
  | succ i ih =>
    rcases t.growth i with e|⟨x,r,e⟩
    · rw [e]
      exact ih
    have m : x ∈ F (i+1) \ F i := ⟨e.symm ▸ Set.mem_insert _ _,r.fresh⟩
    by_cases k : x ∈ V
    · have no : ¬ Demand R (F i \ (V ∩ F i)) x := by
        intro bad
        have sub : F i \ (V ∩ F i) ⊆ F (i+1) \ (V ∩ F (i+1)) :=
          fun _ q => ⟨t.incl i q.1,fun h => q.2 ⟨h.1,q.1⟩⟩
        have y := g.direct _ _ m _ (fun _ z => z.1) bad
        exact ((leg _).2.2 m.1 (g.mono sub y)).2 ⟨k,m.1⟩
      rw [e,Set.inter_comm,inter_insert k,Set.inter_comm]
      exact r.can_add ih no
    · have no : ¬ Demand R (V ∩ F i) x := by
        intro bad
        have sub : V ∩ F i ⊆ V ∩ F (i+1) := fun _ q => ⟨q.1,t.incl i q.2⟩
        exact k ((leg _).2.1 m.1 (g.mono sub (g.direct _ _ m _ Set.inter_subset_right bad))).1
      have eq : V ∩ insert x (F i) = V ∩ F i := by
        exact Set.Subset.antisymm
          (fun _ z => ⟨z.1,(Set.mem_insert_iff.mp z.2).resolve_left (fun f => k (f ▸ z.1))⟩)
          (fun _ z => ⟨z.1,Set.mem_insert_of_mem _ z.2⟩)
      rw [e,eq]
      exact r.can_omit ih no
theorem Rules.seeds_stable (g : Rules R Ω F K) (u : Seeds R Ω U) :
    Stable K Ω (Ω \ U) := by
  intro r hr k
  refine ⟨hr,?_⟩
  intro m
  obtain ⟨Y,y,s,p⟩ := u m
  have le : Ω \ U ⊆ Ω \ Y := fun _ h => ⟨h.1,fun v => h.2 (s v)⟩
  exact (g.sound y.flip hr (g.mono le k)).2 p
theorem Rules.projective (g : Rules R Ω F K) (t : Tower R Ω F)
    (ok : Consistent F K) : Projective R Ω F := by
  intro U u
  have s : U ⊆ Ω := by
    intro x h
    obtain ⟨Y,y,_,m⟩ := u h
    exact y.1 m
  have sub : run K Ω U ⊆ Ω := fun _ h => h Ω s (fun _ r _ => r)
  refine ⟨_,t.detect_bi (i := 0) sub (fun k =>
    g.locally_bi t (g.prefix_ok t ok (g.seeds_stable u)) _),(run_basic g U Ω).1,?_,?_⟩
  · exact fun V v le _ h => h V le (g.sound v)
  · exact fun i V v le => g.project t i le (fun _ m k => g.sound v (t.within _ m) k)
theorem Rules.extend_from (g : Rules R Ω F K) (t : Tower R Ω F) (ok : Consistent F K)
    (w : Legal K (F i) W) :
    Bi R Ω (run K Ω W) ∧ run K Ω W ∩ F i = W := by
  have s : Stable K Ω (Ω \ W) := by
    intro r hr k
    refine ⟨hr,?_⟩
    intro m
    have le : (Ω \ W) ∩ F i ⊆ F i \ W := fun _ z => ⟨z.2,z.1.2⟩
    exact (w.2.2 (w.1 m) (g.mono le (g.restrict_to_stage t (w.1 m) k))).2 m
  have sub : run K Ω W ⊆ Ω := fun _ h => h Ω (w.1.trans (t.within i)) (fun _ r _ => r)
  exact ⟨t.detect_bi (i := 0) sub (fun k => g.locally_bi t (g.prefix_ok t ok s) _),
    Set.Subset.antisymm (g.project t i Set.inter_subset_left w.2.1)
      (fun _ q => ⟨(run_basic g W Ω).1 q,w.1 q⟩)⟩
theorem Rules.criterion (g : Rules R Ω F K) (t : Tower R Ω F) :
    Consistent F K ↔ ∀ i W, Legal K (F i) W → ∃ V, Bi R Ω V ∧ V ∩ F i = W := by
  constructor
  · exact fun h _ _ w => ⟨_,g.extend_from t h w⟩
  intro h i x m W w a b
  obtain ⟨V,v,e⟩ := h i W w
  have xΩ := t.within (i+1) m.1
  have pos : W ⊆ V := e ▸ Set.inter_subset_left
  have neg : F i \ W ⊆ Ω \ V := by
    intro r u
    exact ⟨t.within _ u.1,fun z => u.2 (show r ∈ W by rw [← e]; exact ⟨z,u.1⟩)⟩
  exact (g.sound v.flip xΩ (g.mono neg b)).2 (g.sound v xΩ (g.mono pos a))
end Traces161
end

-- Shared161
section
namespace Traces161
variable {α : Type*} {R : α → α → α → Prop} {U W V G Ω T : Set α}
    {F : ℕ → Set α} {i : ℕ} {x : α} {K : Set α → α → Prop}
theorem Legal.restrict (h : Legal K G W) (g : Rules R Ω F K) (T : Set α) :
    Legal K (G ∩ T) (W ∩ T) := by
  refine ⟨fun _ m => ⟨h.1 m.1,m.2⟩,?_,?_⟩
  · intro r hr k
    exact ⟨h.2.1 hr.1 (g.mono Set.inter_subset_left k),hr.2⟩
  · intro r hr k
    have le : (G ∩ T) \ (W ∩ T) ⊆ G \ W :=
      fun _ m => ⟨m.1.1,fun v => m.2 ⟨v,m.1.2⟩⟩
    exact ⟨hr,fun m => (h.2.2 hr.1 (g.mono le k)).2 m.1⟩
def Together (K : Set α → α → Prop) (C : Set (Set α)) :=
  ∀ x U V, K U x → K V x → ∃ T ∈ C, x ∈ T ∧ K (U ∩ T) x ∧ K (V ∩ T) x
theorem Rules.small_tests (g : Rules R Ω F K)
    {C : Set (Set α)} (fit : Together K C)
    (test : ∀ T ∈ C, Consistent (fun i => F i ∩ T) K) :
    Consistent F K := by
  intro i x m W h pos neg
  obtain ⟨T,k,p,a,b⟩ := fit x W (F i \ W) pos neg
  have new : x ∈ (F (i+1) ∩ T) \ (F i ∩ T) :=
    ⟨⟨m.1,p⟩,fun v => m.2 v.1⟩
  have le : (F i \ W) ∩ T ⊆ (F i ∩ T) \ (W ∩ T) :=
    fun _ v => ⟨⟨v.1.1,v.2⟩,fun y => v.1.2 y.1⟩
  exact test T k i x new _ (h.restrict g T) a (g.mono le b)
def Witnessed (K : Set α → α → Prop) (D : Set (Set α)) :=
  ∀ x U, K U x → ∃ E ∈ D, x ∈ E ∧ K (U ∩ E) x
theorem Rules.two_pieces (g : Rules R Ω F K) {C D : Set (Set α)}
    (small : Witnessed K D)
    (hull : ∀ x, ∀ E ∈ D, ∀ H ∈ D, x ∈ E → x ∈ H → ∃ T ∈ C, E ⊆ T ∧ H ⊆ T) :
    Together K C := by
  intro x U V a b
  obtain ⟨E,k,e,p⟩ := small _ _ a
  obtain ⟨H,j,h,q⟩ := small _ _ b
  obtain ⟨T,t,u,v⟩ := hull _ E k H j e h
  have left : U ∩ E ⊆ U ∩ T := fun _ m => ⟨m.1,u m.2⟩
  have right : V ∩ H ⊆ V ∩ T := fun _ m => ⟨m.1,v m.2⟩
  exact ⟨T,t,u e,g.mono left p,g.mono right q⟩
theorem Rules.projective_of_tests (g : Rules R Ω F K) (t : Tower R Ω F)
    {C D : Set (Set α)} (small : Witnessed K D)
    (hull : ∀ x, ∀ E ∈ D, ∀ H ∈ D, x ∈ E → x ∈ H → ∃ T ∈ C, E ⊆ T ∧ H ⊆ T)
    (test : ∀ T ∈ C, Consistent (fun i => F i ∩ T) K) :
    Projective R Ω F :=
  g.projective t (g.small_tests (g.two_pieces small hull) test)
end Traces161
end

-- BundleGoal162
section
noncomputable section
namespace Traces161
variable {A B : Type*} {u : A → A → Prop} {v : B → B → Prop}
theorem Objective.pull (p : Objective B v) (e : A ≃ B)
    (link : ∀ a b, v (e a) (e b) ↔ u a b) : Objective A u := by
  obtain ⟨L,le,h,s⟩ := p
  let _ := L
  let K := e.completeLattice
  let _ := K
  let i : A ≃o B := { e with map_rel_iff' := Iff.rfl }
  refine ⟨K,fun x y => (le (e x) (e y)).trans (link x y),⟨?_,?_⟩,?_⟩
  · intro x y z eq
    apply i.injective
    have d := congrArg i eq
    rw [map_sup,map_sup] at d
    rw [map_sup,map_inf,map_sup]
    exact h.1 _ _ _ d
  · intro x y z eq
    apply i.injective
    have d := congrArg i eq
    rw [map_inf,map_inf] at d
    rw [map_inf,map_sup,map_inf]
    exact h.2 _ _ _ d
  intro x y neq
  obtain ⟨k,Q,f,sur,d⟩ := s (i x) (i y) (i.injective.ne neq)
  let _ := Q
  let a := CompleteLatticeHom.OrderIso.toCompleteLatticeHom i
  exact ⟨k,Q,f.comp a,sur.comp i.surjective,d⟩
end Traces161
namespace Spec162
open Hidden159 Traces161 AdditiveEx161 DihedralBruhat161
variable {S : Type} [Fintype S] {M : CoxeterMatrix S}
def Claim (M : CoxeterMatrix S) : Prop :=
  ∃ L : CompleteLattice (Biclosed M),
    (∀ a b : Biclosed M, L.le a b ↔ a.val ⊆ b.val) ∧
      @IsSemidistributive _ L.toLattice ∧ @HasSeparatingFiniteQuotients _ L
theorem finite_rank {F : ℕ → Set (S → ℝ)}
    (H : (S → ℝ) →ₗ[ℝ] ℝ)
    (pos : ∀ r ∈ roots M.toCoxeterSystem, 0 < H r)
    (t : Tower StrictPosBracket (roots M.toCoxeterSystem) F)
    (o : ByHeight H (roots M.toCoxeterSystem) F)
    (p : Projective StrictPosBracket (roots M.toCoxeterSystem) F) : Claim M := by
  have g := Tower162.route M.toCoxeterSystem H pos t o
  have h := t.objective p g
  exact h.pull (u := fun a b : Biclosed M => a.val ⊆ b.val)
    (correspondence M.toCoxeterSystem) (fun a b => paint_le M.toCoxeterSystem a b)
theorem one_test (H : (S → ℝ) →ₗ[ℝ] ℝ)
    (pos : ∀ r ∈ roots M.toCoxeterSystem, 0 < H r)
    (test : ∀ F, Tower StrictPosBracket (roots M.toCoxeterSystem) F →
      ByHeight H (roots M.toCoxeterSystem) F →
      ∃ K, Rules StrictPosBracket (roots M.toCoxeterSystem) F K ∧ Consistent F K) :
    Claim M := by
  obtain ⟨F,t,o,_⟩ := Tower162.weighted M.toCoxeterSystem H pos
  obtain ⟨K,r,c⟩ := test _ t o
  exact finite_rank H pos t o (r.projective t c)
theorem two_root (test : ∀ F, Tower StrictPosBracket (roots M.toCoxeterSystem) F →
      ByHeight hLin (roots M.toCoxeterSystem) F →
      Pass StrictPosBracket (roots M.toCoxeterSystem) F) : Claim M := by
  obtain ⟨F,t,o,_⟩ := Tower162.canonical M.toCoxeterSystem
  exact finite_rank hLin (fun _ h => hLin_pos h.1) t o (t.pass_projective (test F t o))
end Spec162
end
end

-- ChamberBridge162
section
noncomputable section
namespace ChamberBridge162
open Traces161 AdditiveEx161 Hidden159 Double159 TitsExchange159 SupportRestriction159
  DihedralBruhat161 Spec162
open scoped Classical
variable {S : Type*} [Fintype S]
def PosCone (U : Set (S → ℝ)) (x : S → ℝ) : Prop :=
  ∃ (L : Finset (S → ℝ)) (c : (S → ℝ) → ℝ),
    (∀ r ∈ L, r ∈ U ∧ 0 ≤ c r) ∧ ∑ r ∈ L, c r • r = x
omit [Fintype S] in
lemma posCone_mono {U V : Set (S → ℝ)} (hsub : U ⊆ V) {x : S → ℝ} (hx : PosCone U x) :
    PosCone V x := by
  obtain ⟨L, c, hL, hsum⟩ := hx
  exact ⟨L, c, fun r hr => ⟨hsub (hL r hr).1, (hL r hr).2⟩, hsum⟩
omit [Fintype S] in
lemma posCone_eval_pos {U : Set (S → ℝ)} {x : S → ℝ} (hx : PosCone U x) (hne : x ≠ 0)
    (f : (S → ℝ) →ₗ[ℝ] ℝ) (hf : ∀ r ∈ U, 0 < f r) : 0 < f x := by
  obtain ⟨L, c, hL, hsum⟩ := hx
  have hex : ∃ r ∈ L, 0 < c r := by
    by_contra hall
    apply hne
    rw [← hsum]
    refine Finset.sum_eq_zero fun r hr => ?_
    have hc0 : c r = 0 := le_antisymm (le_of_not_gt fun hp => hall ⟨r, hr, hp⟩) (hL r hr).2
    simp [hc0]
  obtain ⟨r₀, hr₀L, hc₀⟩ := hex
  rw [← hsum, map_sum]
  refine Finset.sum_pos' (fun r hr => ?_) ⟨r₀, hr₀L, ?_⟩
  · rw [map_smul, smul_eq_mul]
    exact mul_nonneg (hL r hr).2 (le_of_lt (hf r (hL r hr).1))
  · rw [map_smul, smul_eq_mul]
    exact mul_pos hc₀ (hf r₀ (hL r₀ hr₀L).1)
def StrictCut (G W : Set (S → ℝ)) : Prop :=
  ∃ f : (S → ℝ) →ₗ[ℝ] ℝ, (∀ r ∈ G, f r ≠ 0) ∧ W = {r ∈ G | 0 < f r}
omit [Fintype S] in
lemma strictCut_subset {G W : Set (S → ℝ)} (h : StrictCut G W) : W ⊆ G := by
  obtain ⟨f, _, rfl⟩ := h
  exact fun _ hr => hr.1
omit [Fintype S] in
lemma strictCut_compl {G W : Set (S → ℝ)} (h : StrictCut G W) : StrictCut G (G \ W) := by
  obtain ⟨f, hnz, rfl⟩ := h
  refine ⟨-f, fun r hr => by simp [hnz r hr], ?_⟩
  ext r
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, LinearMap.neg_apply, neg_pos]
  constructor
  · rintro ⟨hrG, hnot⟩
    refine ⟨hrG, lt_of_le_of_ne (le_of_not_gt fun hp => hnot ⟨hrG, hp⟩) (hnz r hrG)⟩
  · rintro ⟨hrG, hlt⟩
    exact ⟨hrG, fun h => not_lt_of_gt hlt h.2⟩
def ForcedBlue (G : Set (S → ℝ)) (x : S → ℝ) (W : Set (S → ℝ)) : Prop :=
  StrictCut G W ∧
    ∀ f : (S → ℝ) →ₗ[ℝ] ℝ, (∀ r ∈ G, f r ≠ 0) → W = {r ∈ G | 0 < f r} → 0 < f x
def NoFourthCorner (G : Set (S → ℝ)) (x : S → ℝ) : Prop :=
  ∀ y ∈ G, ∀ f g : (S → ℝ) →ₗ[ℝ] ℝ,
    0 < f x → f y = 0 → g x = 0 → 0 < g y →
    (∀ r ∈ G, r ≠ y → 0 < f r * g r) →
    ∃ h : (S → ℝ) →ₗ[ℝ] ℝ, h x < 0 ∧ h y < 0 ∧ ∀ r ∈ G, r ≠ y → 0 < f r * h r
theorem farkas_strict_of_not_posCone (H : (S → ℝ) →ₗ[ℝ] ℝ)
    {U : Set (S → ℝ)} (hfin : U.Finite)
    (hH : ∀ r ∈ U, 0 < H r) {x : S → ℝ} (hHx : 0 < H x)
    (hnot : ¬ PosCone U x) :
    ∃ h : (S → ℝ) →ₗ[ℝ] ℝ, h x < 0 ∧ ∀ r ∈ U, 0 < h r := by
  let norm : (S → ℝ) → (S → ℝ) := fun r => (H r)⁻¹ • r
  let Uf : Finset (S → ℝ) := hfin.toFinset
  let K : Finset (S → ℝ) := Uf.image norm
  have hK_fin : (K : Set (S → ℝ)).Finite := K.finite_toSet
  have hconv : Convex ℝ (convexHull ℝ (K : Set (S → ℝ))) := convex_convexHull ℝ _
  have hclosed : IsClosed (convexHull ℝ (K : Set (S → ℝ))) :=
    (hK_fin.isCompact_convexHull ℝ).isClosed
  have hnot_mem : norm x ∉ convexHull ℝ (K : Set (S → ℝ)) := by
    intro hmem
    rw [Finset.mem_convexHull'] at hmem
    obtain ⟨w, hw_nn, _, hw_sum⟩ := hmem
    have hpre : ∀ y ∈ K, ∃ r ∈ U, norm r = y := by
      intro y hy
      obtain ⟨r, hrUf, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨r, hfin.mem_toFinset.mp hrUf, rfl⟩
    let pre : (S → ℝ) → (S → ℝ) := fun y =>
      if hy : y ∈ K then (hpre y hy).choose else 0
    have hpre_mem : ∀ y ∈ K, pre y ∈ U := fun y hy => by
      simp only [pre, dif_pos hy]
      exact (hpre y hy).choose_spec.1
    have hpre_norm : ∀ y ∈ K, norm (pre y) = y := fun y hy => by
      simp only [pre, dif_pos hy]
      exact (hpre y hy).choose_spec.2
    have hpre_inj : Set.InjOn pre (K : Set (S → ℝ)) := by
      intro y₁ hy₁ y₂ hy₂ heq
      rw [← hpre_norm y₁ hy₁, ← hpre_norm y₂ hy₂, heq]
    let L : Finset (S → ℝ) := K.image pre
    let c : (S → ℝ) → ℝ := fun r => H x * w (norm r) * (H r)⁻¹
    apply hnot
    refine ⟨L, c, ?_, ?_⟩
    · intro r hrL
      obtain ⟨y, hyK, rfl⟩ := Finset.mem_image.mp hrL
      have hrU : pre y ∈ U := hpre_mem y hyK
      have hnr : norm (pre y) = y := hpre_norm y hyK
      refine ⟨hrU, ?_⟩
      dsimp only [c]
      rw [hnr]
      exact mul_nonneg (mul_nonneg (le_of_lt hHx) (hw_nn y hyK))
        (inv_nonneg.mpr (le_of_lt (hH _ hrU)))
    · rw [Finset.sum_image (fun y₁ hy₁ y₂ hy₂ h => hpre_inj hy₁ hy₂ h)]
      have hterm : ∀ y ∈ K, c (pre y) • pre y = H x • (w y • y) := by
        intro y hyK
        dsimp only [c]
        have hnp : (H (pre y))⁻¹ • pre y = y := hpre_norm y hyK
        rw [hpre_norm y hyK, mul_assoc, mul_smul, mul_smul, hnp]
      rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, hw_sum]
      dsimp only [norm]
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hHx), one_smul]
  obtain ⟨g, u, hgx, hgb⟩ := geometric_hahn_banach_point_closed hconv hclosed hnot_mem
  refine ⟨g.toLinearMap - u • H, ?_, ?_⟩
  · have h1 : g ((H x)⁻¹ • x) = (H x)⁻¹ * g x := by rw [map_smul, smul_eq_mul]
    rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    change g x - u * H x < 0
    have hgx' : (H x)⁻¹ * g x < u := by simpa [norm, h1] using hgx
    have := mul_lt_mul_of_pos_left hgx' hHx
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hHx), one_mul] at this
    linarith
  · intro r hrU
    have hrK : norm r ∈ (K : Set (S → ℝ)) :=
      Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨r, hfin.mem_toFinset.mpr hrU, rfl⟩)
    have hgr := hgb (norm r) (subset_convexHull ℝ (K : Set (S → ℝ)) hrK)
    have h1 : g ((H r)⁻¹ • r) = (H r)⁻¹ * g r := by rw [map_smul, smul_eq_mul]
    have hgr' : u < (H r)⁻¹ * g r := by simpa [norm, h1] using hgr
    have hHr : 0 < H r := hH r hrU
    have := mul_lt_mul_of_pos_left hgr' hHr
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hHr), one_mul] at this
    rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    change 0 < g r - u * H r
    linarith
private lemma exists_pos_lt_finset (A : Finset ℝ) (hA : ∀ a ∈ A, 0 < a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ A, ε < a := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun _ h => (Finset.notMem_empty _ h).elim⟩
  · refine ⟨A.min' hne / 2, half_pos (hA _ (Finset.min'_mem A hne)), fun a ha => ?_⟩
    have hle : A.min' hne ≤ a := Finset.min'_le A a ha
    have hpos : 0 < A.min' hne := hA _ (Finset.min'_mem A hne)
    linarith
theorem exists_nonzero_on_finite (G : Finset (S → ℝ)) (hnz : ∀ r ∈ G, r ≠ 0) :
    ∃ v : (S → ℝ) →ₗ[ℝ] ℝ, ∀ r ∈ G, v r ≠ 0 := by
  induction G using Finset.induction_on with
  | empty => exact ⟨0, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert a G' haG' ih =>
    have ha_nz : a ≠ 0 := hnz a (Finset.mem_insert_self a G')
    obtain ⟨v₀, hv₀⟩ := ih (fun r hr => hnz r (Finset.mem_insert_of_mem hr))
    have hex_i : ∃ i : S, a i ≠ 0 := by
      by_contra hall
      apply ha_nz
      ext i
      exact not_not.mp fun hi => hall ⟨i, hi⟩
    obtain ⟨i, hai⟩ := hex_i
    let w : (S → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
    have hwa : w a ≠ 0 := hai
    let bad : Finset ℝ := (insert a G').image (fun r => -v₀ r / w r)
    obtain ⟨t, ht_not⟩ := Infinite.exists_notMem_finset bad
    refine ⟨v₀ + t • w, fun r hr => ?_⟩
    intro hzero
    rw [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hzero
    by_cases hwr : w r = 0
    · rw [hwr, mul_zero, add_zero] at hzero
      rcases Finset.mem_insert.mp hr with rfl | hrG'
      · exact hwa hwr
      · exact hv₀ r hrG' hzero
    · have ht_eq : t = -v₀ r / w r := by
        have : t * w r = -v₀ r := by linarith
        exact (eq_div_iff hwr).mpr this
      apply ht_not
      exact Finset.mem_image.mpr ⟨r, hr, ht_eq.symm⟩
theorem perturb_off_finite (G P N : Finset (S → ℝ))
    (hnz : ∀ r ∈ G, r ≠ 0) (h : (S → ℝ) →ₗ[ℝ] ℝ)
    (hP : ∀ r ∈ P, 0 < h r) (hN : ∀ r ∈ N, h r < 0) :
    ∃ f : (S → ℝ) →ₗ[ℝ] ℝ,
      (∀ r ∈ G, f r ≠ 0) ∧ (∀ r ∈ P, 0 < f r) ∧ (∀ r ∈ N, f r < 0) := by
  obtain ⟨v, hv⟩ := exists_nonzero_on_finite G hnz
  let A₁ : Finset ℝ := (G.filter (fun r => h r ≠ 0)).image (fun r => |h r| / (|v r| + 1))
  let A₂ : Finset ℝ := P.image (fun r => h r / (|v r| + 1))
  let A₃ : Finset ℝ := N.image (fun r => (-h r) / (|v r| + 1))
  let A : Finset ℝ := A₁ ∪ A₂ ∪ A₃
  have hA_pos : ∀ a ∈ A, 0 < a := by
    intro a ha
    have hden : ∀ r : S → ℝ, 0 < |v r| + 1 := fun r => by positivity
    rcases Finset.mem_union.mp ha with ha12 | ha3
    · rcases Finset.mem_union.mp ha12 with ha1 | ha2
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ha1
        exact div_pos (abs_pos.mpr (Finset.mem_filter.mp hr).2) (hden r)
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ha2
        exact div_pos (hP r hr) (hden r)
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ha3
      exact div_pos (neg_pos.mpr (hN r hr)) (hden r)
  obtain ⟨ε, hε_pos, hε_lt⟩ := exists_pos_lt_finset A hA_pos
  refine ⟨h + ε • v, ?_, ?_, ?_⟩
  · intro r hrG
    rw [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    by_cases hhr : h r = 0
    · rw [hhr, zero_add]
      exact mul_ne_zero (ne_of_gt hε_pos) (hv r hrG)
    · have hlt : ε < |h r| / (|v r| + 1) := by
        apply hε_lt
        refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
        exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨hrG, hhr⟩, rfl⟩
      have hden : 0 < |v r| + 1 := by positivity
      have hmul : ε * (|v r| + 1) < |h r| := (lt_div_iff₀ hden).mp hlt
      have habs : |ε * v r| < |h r| := by
        rw [abs_mul, abs_of_pos hε_pos]
        nlinarith [abs_nonneg (v r)]
      intro h0
      have : |ε * v r| = |h r| := by
        have h1 : ε * v r = -h r := by linarith
        rw [h1, abs_neg]
      linarith
  · intro r hrP
    rw [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    have hlt : ε < h r / (|v r| + 1) := by
      apply hε_lt
      refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      exact Finset.mem_image.mpr ⟨r, hrP, rfl⟩
    have hden : 0 < |v r| + 1 := by positivity
    have hmul : ε * (|v r| + 1) < h r := (lt_div_iff₀ hden).mp hlt
    have habs : |ε * v r| < h r := by
      rw [abs_mul, abs_of_pos hε_pos]
      nlinarith [abs_nonneg (v r)]
    linarith [(abs_lt.mp habs).1]
  · intro r hrN
    rw [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    have hlt : ε < (-h r) / (|v r| + 1) := by
      apply hε_lt
      refine Finset.mem_union_right _ ?_
      exact Finset.mem_image.mpr ⟨r, hrN, rfl⟩
    have hden : 0 < |v r| + 1 := by positivity
    have hmul : ε * (|v r| + 1) < -h r := (lt_div_iff₀ hden).mp hlt
    have habs : |ε * v r| < -h r := by
      rw [abs_mul, abs_of_pos hε_pos]
      nlinarith [abs_nonneg (v r)]
    linarith [(abs_lt.mp habs).2]
theorem perturb_fourth_corner {G : Set (S → ℝ)} (hfin : G.Finite) {x y : S → ℝ}
    {f g L : (S → ℝ) →ₗ[ℝ] ℝ}
    (hfx : 0 < f x) (hfy : f y = 0) (hgx : g x = 0) (hgy : 0 < g y)
    (hLx : L x = 0) (hLy : L y = 0)
    (hsign : ∀ r ∈ G, r ≠ y → 0 < f r * L r) :
    ∃ h : (S → ℝ) →ₗ[ℝ] ℝ, h x < 0 ∧ h y < 0 ∧ ∀ r ∈ G, r ≠ y → 0 < f r * h r := by
  let G' : Finset (S → ℝ) := hfin.toFinset.erase y
  let A : Finset ℝ := G'.image (fun r => |L r| / (|(f + g) r| + 1))
  have hA : ∀ a ∈ A, 0 < a := by
    intro a ha
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ha
    have hrG := hfin.mem_toFinset.mp (Finset.mem_of_mem_erase hr)
    have hry := (Finset.mem_erase.mp hr).1
    have hLnz : L r ≠ 0 := fun h0 => by
      have := hsign r hrG hry; rw [h0, mul_zero] at this; exact lt_irrefl 0 this
    exact div_pos (abs_pos.mpr hLnz) (by positivity)
  obtain ⟨ε, hε_pos, hε_lt⟩ := exists_pos_lt_finset A hA
  refine ⟨L - ε • (f + g), ?_, ?_, ?_⟩
  · simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul,
      hLx, hgx, add_zero, zero_sub]
    nlinarith
  · simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul,
      hLy, hfy, zero_add, zero_sub]
    nlinarith
  · intro r hrG hry
    have hrG' : r ∈ G' := Finset.mem_erase.mpr ⟨hry, hfin.mem_toFinset.mpr hrG⟩
    have hlt : ε < |L r| / (|(f + g) r| + 1) := hε_lt _ (Finset.mem_image.mpr ⟨r, hrG', rfl⟩)
    have hden : 0 < |(f + g) r| + 1 := by positivity
    have hmul : ε * (|(f + g) r| + 1) < |L r| := (lt_div_iff₀ hden).mp hlt
    have habs : |ε * (f + g) r| < |L r| := by
      rw [abs_mul, abs_of_pos hε_pos]
      nlinarith [abs_nonneg ((f + g) r)]
    have h1 := hsign r hrG hry
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    have hLnz : L r ≠ 0 := fun h0 => by rw [h0, mul_zero] at h1; exact lt_irrefl 0 h1
    rcases lt_or_gt_of_ne hLnz with hLn | hLp
    · have hfn : f r < 0 := neg_of_mul_pos_left h1 (le_of_lt hLn)
      have hhn : L r - ε * (f + g) r < 0 := by linarith [(abs_lt.mp habs).1, abs_of_neg hLn]
      exact mul_pos_of_neg_of_neg hfn hhn
    · have hfp : 0 < f r := pos_of_mul_pos_left h1 (le_of_lt hLp)
      have hhp : 0 < L r - ε * (f + g) r := by linarith [(abs_lt.mp habs).2, abs_of_pos hLp]
      exact mul_pos hfp hhp
theorem upset_implies_posCone (H : (S → ℝ) →ₗ[ℝ] ℝ)
    {G W : Set (S → ℝ)} {x : S → ℝ}
    (hfin : G.Finite) (hH : ∀ r ∈ G, 0 < H r) (hHx : 0 < H x)
    (hfb : ForcedBlue G x W)
    (hupset : ∀ W', StrictCut G W' → W ⊆ W' → ForcedBlue G x W') :
    PosCone W x := by
  by_contra hnot
  have hWsub : W ⊆ G := strictCut_subset hfb.1
  have hWfin : W.Finite := hfin.subset hWsub
  obtain ⟨h, hhx, hhW⟩ := farkas_strict_of_not_posCone H hWfin
    (fun r hr => hH r (hWsub hr)) hHx hnot
  have hGnz : ∀ r ∈ hfin.toFinset, r ≠ 0 := by
    intro r hr h0
    have := hH r (hfin.mem_toFinset.mp hr)
    rw [h0, map_zero] at this
    exact lt_irrefl 0 this
  obtain ⟨f, hfG, hfP, hfN⟩ := perturb_off_finite hfin.toFinset hWfin.toFinset {x} hGnz h
    (fun r hr => hhW r (hWfin.mem_toFinset.mp hr))
    (fun r hr => by rw [Finset.mem_singleton.mp hr]; exact hhx)
  let W' : Set (S → ℝ) := {r ∈ G | 0 < f r}
  have hfG' : ∀ r ∈ G, f r ≠ 0 := fun r hr => hfG r (hfin.mem_toFinset.mpr hr)
  have hW'cut : StrictCut G W' := ⟨f, hfG', rfl⟩
  have hsub : W ⊆ W' := fun r hr => ⟨hWsub hr, hfP r (hWfin.mem_toFinset.mpr hr)⟩
  have hfx_pos : 0 < f x := (hupset W' hW'cut hsub).2 f hfG' rfl
  have hfx_neg : f x < 0 := hfN x (Finset.mem_singleton_self x)
  linarith
theorem noFourthCorner_implies_step (H : (S → ℝ) →ₗ[ℝ] ℝ)
    {G W₁ : Set (S → ℝ)} {x y : S → ℝ}
    (hfin : G.Finite) (hH : ∀ r ∈ G, 0 < H r) (hHx : 0 < H x)
    (hnfc : NoFourthCorner G x)
    (hfb₁ : ForcedBlue G x W₁) (hyG : y ∈ G) (hy1 : y ∉ W₁)
    (hcut₂ : StrictCut G (insert y W₁)) :
    ForcedBlue G x (insert y W₁) := by
  refine ⟨hcut₂, ?_⟩
  intro f₂ hf₂_nz hf₂_eq
  have hshift : ∀ (q : (S → ℝ) →ₗ[ℝ] ℝ), (∀ r ∈ G, r ≠ y → q r ≠ 0) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ r ∈ G, r ≠ y → 0 < q r * (q - ε • H) r := by
    intro q hq_nz
    let G' : Finset (S → ℝ) := hfin.toFinset.erase y
    let A : Finset ℝ := G'.image (fun r => |q r| / H r)
    have hA : ∀ a ∈ A, 0 < a := by
      intro a ha
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ha
      have hrG := hfin.mem_toFinset.mp (Finset.mem_of_mem_erase hr)
      have hry := (Finset.mem_erase.mp hr).1
      exact div_pos (abs_pos.mpr (hq_nz r hrG hry)) (hH r hrG)
    obtain ⟨ε, hε_pos, hε_lt⟩ := exists_pos_lt_finset A hA
    refine ⟨ε, hε_pos, fun r hrG hry => ?_⟩
    have hrG' : r ∈ G' := Finset.mem_erase.mpr ⟨hry, hfin.mem_toFinset.mpr hrG⟩
    have hlt : ε < |q r| / H r := hε_lt _ (Finset.mem_image.mpr ⟨r, hrG', rfl⟩)
    have hmul : ε * H r < |q r| := (lt_div_iff₀ (hH r hrG)).mp hlt
    rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rcases lt_or_gt_of_ne (hq_nz r hrG hry) with hqn | hqp
    · have h1 : q r - ε * H r < 0 := by nlinarith [hH r hrG, hε_pos]
      exact mul_pos_of_neg_of_neg hqn h1
    · have h1 : 0 < q r - ε * H r := by linarith [abs_of_pos hqp]
      exact mul_pos hqp h1
  by_contra hle
  have hf₂x_le : f₂ x ≤ 0 := le_of_not_gt hle
  have hex_neg : ∃ f₂' : (S → ℝ) →ₗ[ℝ] ℝ, (∀ r ∈ G, f₂' r ≠ 0) ∧
      insert y W₁ = {r ∈ G | 0 < f₂' r} ∧ f₂' x < 0 := by
    rcases lt_or_eq_of_le hf₂x_le with hlt | heq
    · exact ⟨f₂, hf₂_nz, hf₂_eq, hlt⟩
    ·
      let A : Finset ℝ := hfin.toFinset.image (fun r => |f₂ r| / H r)
      have hA : ∀ a ∈ A, 0 < a := by
        intro a ha
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ha
        have hrG := hfin.mem_toFinset.mp hr
        exact div_pos (abs_pos.mpr (hf₂_nz r hrG)) (hH r hrG)
      obtain ⟨ε, hε_pos, hε_lt⟩ := exists_pos_lt_finset A hA
      let f₂' := f₂ - ε • H
      have hsame : ∀ r ∈ G, 0 < f₂ r * f₂' r := by
        intro r hrG
        have hlt : ε < |f₂ r| / H r :=
          hε_lt _ (Finset.mem_image.mpr ⟨r, hfin.mem_toFinset.mpr hrG, rfl⟩)
        have hmul : ε * H r < |f₂ r| := (lt_div_iff₀ (hH r hrG)).mp hlt
        dsimp only [f₂']
        rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
        rcases lt_or_gt_of_ne (hf₂_nz r hrG) with hn | hp
        · exact mul_pos_of_neg_of_neg hn (by nlinarith [hH r hrG, hε_pos])
        · exact mul_pos hp (by linarith [abs_of_pos hp])
      refine ⟨f₂', fun r hrG h0 => ?_, ?_, ?_⟩
      · have := hsame r hrG; rw [h0, mul_zero] at this; exact lt_irrefl 0 this
      · rw [hf₂_eq]; ext r; simp only [Set.mem_ofPred_eq]
        refine and_congr_right fun hrG => ?_
        have hs := hsame r hrG
        constructor
        · intro hp; exact pos_of_mul_pos_right hs (le_of_lt hp)
        · intro hp; exact pos_of_mul_pos_left hs (le_of_lt hp)
      · dsimp only [f₂']
        rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, heq]
        nlinarith
  obtain ⟨f₂', hf₂'_nz, hf₂'_eq, hf₂'x⟩ := hex_neg
  obtain ⟨f₁, hf₁_nz, hf₁_eq⟩ := hfb₁.1
  have hf₁x : 0 < f₁ x := hfb₁.2 f₁ hf₁_nz hf₁_eq
  have hf₁y : f₁ y < 0 := by
    have hnot : ¬ (0 < f₁ y) := fun hp => hy1 (by rw [hf₁_eq]; exact ⟨hyG, hp⟩)
    exact lt_of_le_of_ne (le_of_not_gt hnot) (hf₁_nz y hyG)
  have hf₂'y : 0 < f₂' y := by
    have hmem : y ∈ insert y W₁ := Set.mem_insert y W₁
    rw [hf₂'_eq] at hmem
    exact hmem.2
  have hsame12 : ∀ r ∈ G, r ≠ y → (0 < f₁ r ↔ 0 < f₂' r) := by
    intro r hrG hry
    have h1 : r ∈ W₁ ↔ 0 < f₁ r := by rw [hf₁_eq]; exact ⟨fun h => h.2, fun h => ⟨hrG, h⟩⟩
    have h2 : r ∈ insert y W₁ ↔ 0 < f₂' r := by
      rw [hf₂'_eq]; exact ⟨fun h => h.2, fun h => ⟨hrG, h⟩⟩
    rw [← h1, ← h2]
    exact ⟨fun h => Set.mem_insert_of_mem y h, fun h => (Set.mem_insert_iff.mp h).resolve_left hry⟩
  let f : (S → ℝ) →ₗ[ℝ] ℝ := (f₂' y) • f₁ + (-f₁ y) • f₂'
  let g : (S → ℝ) →ₗ[ℝ] ℝ := (-f₂' x) • f₁ + (f₁ x) • f₂'
  have hfy : f y = 0 := by
    dsimp only [f]; simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]; ring
  have hgx : g x = 0 := by
    dsimp only [g]; simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]; ring
  have hgy_eq_fx : g y = f x := by
    dsimp only [f, g]; simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]; ring
  have hsign_f : ∀ r ∈ G, r ≠ y → 0 < f₁ r * f r := by
    intro r hrG hry
    dsimp only [f]; simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rcases lt_or_gt_of_ne (hf₁_nz r hrG) with h1n | h1p
    · have h2n : f₂' r < 0 := lt_of_le_of_ne
        (le_of_not_gt fun hp => not_lt_of_gt h1n ((hsame12 r hrG hry).mpr hp)) (hf₂'_nz r hrG)
      have hfn : f₂' y * f₁ r + -f₁ y * f₂' r < 0 := by nlinarith
      exact mul_pos_of_neg_of_neg h1n hfn
    · have h2p : 0 < f₂' r := (hsame12 r hrG hry).mp h1p
      have hfp : 0 < f₂' y * f₁ r + -f₁ y * f₂' r := by nlinarith
      exact mul_pos h1p hfp
  have hsign_g : ∀ r ∈ G, r ≠ y → 0 < f₁ r * g r := by
    intro r hrG hry
    dsimp only [g]; simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rcases lt_or_gt_of_ne (hf₁_nz r hrG) with h1n | h1p
    · have h2n : f₂' r < 0 := lt_of_le_of_ne
        (le_of_not_gt fun hp => not_lt_of_gt h1n ((hsame12 r hrG hry).mpr hp)) (hf₂'_nz r hrG)
      have hgn : -f₂' x * f₁ r + f₁ x * f₂' r < 0 := by nlinarith
      exact mul_pos_of_neg_of_neg h1n hgn
    · have h2p : 0 < f₂' r := (hsame12 r hrG hry).mp h1p
      have hgp : 0 < -f₂' x * f₁ r + f₁ x * f₂' r := by nlinarith
      exact mul_pos h1p hgp
  have hfnz : ∀ r ∈ G, r ≠ y → f r ≠ 0 := fun r hrG hry h0 => by
    have := hsign_f r hrG hry; rw [h0, mul_zero] at this; exact lt_irrefl 0 this
  have hcontra_W1 : ∀ q : (S → ℝ) →ₗ[ℝ] ℝ, q x < 0 → q y < 0 →
      (∀ r ∈ G, r ≠ y → 0 < f r * q r) → False := by
    intro q hqx hqy hq_sign
    have hq_nz : ∀ r ∈ G, q r ≠ 0 := by
      intro r hrG h0
      by_cases hry : r = y
      · subst hry; linarith
      · have := hq_sign r hrG hry; rw [h0, mul_zero] at this; exact lt_irrefl 0 this
    have hq_eq : W₁ = {r ∈ G | 0 < q r} := by
      rw [hf₁_eq]; ext r; simp only [Set.mem_ofPred_eq]
      refine and_congr_right fun hrG => ?_
      by_cases hry : r = y
      · subst hry; exact iff_of_false (not_lt_of_gt hf₁y) (not_lt_of_gt hqy)
      · have h1 := hsign_f r hrG hry
        have h2 := hq_sign r hrG hry
        constructor
        · intro hp
          exact pos_of_mul_pos_right h2 (le_of_lt (pos_of_mul_pos_right h1 (le_of_lt hp)))
        · intro hp
          exact pos_of_mul_pos_left h1 (le_of_lt (pos_of_mul_pos_left h2 (le_of_lt hp)))
    have := hfb₁.2 q hq_nz hq_eq
    linarith
  have hfx_pos : 0 < f x := by
    by_contra hfle
    obtain ⟨ε, hε_pos, hε_sign⟩ := hshift f hfnz
    have hq : (f - ε • H) x < 0 := by
      rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      nlinarith [le_of_not_gt hfle]
    have hqy : (f - ε • H) y < 0 := by
      rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hfy]
      nlinarith [hH y hyG]
    exact hcontra_W1 (f - ε • H) hq hqy hε_sign
  have hgy_pos : 0 < g y := by rwa [hgy_eq_fx]
  have hfg_sign : ∀ r ∈ G, r ≠ y → 0 < f r * g r := by
    intro r hrG hry
    have h1 := hsign_f r hrG hry
    have h2 := hsign_g r hrG hry
    rcases lt_or_gt_of_ne (hf₁_nz r hrG) with h1n | h1p
    · exact mul_pos_of_neg_of_neg (neg_of_mul_pos_right h1 (le_of_lt h1n))
        (neg_of_mul_pos_right h2 (le_of_lt h1n))
    · exact mul_pos (pos_of_mul_pos_right h1 (le_of_lt h1p))
        (pos_of_mul_pos_right h2 (le_of_lt h1p))
  obtain ⟨h, hhx, hhy, hh_sign⟩ := hnfc y hyG f g hfx_pos hfy hgx hgy_pos hfg_sign
  exact hcontra_W1 h hhx hhy hh_sign
theorem exists_single_toggle_of_strictCut_ssubset
    {G W₁ W₂ : Set (S → ℝ)} (hfin : G.Finite)
    (hnz : ∀ r ∈ G, r ≠ 0)
    (hindep : ∀ r₁ ∈ G, ∀ r₂ ∈ G, r₁ ≠ r₂ → ∀ a b : ℝ, a • r₁ + b • r₂ = 0 → a = 0 ∧ b = 0)
    (hcut₁ : StrictCut G W₁) (hcut₂ : StrictCut G W₂) (hsub : W₁ ⊂ W₂) :
    ∃ y ∈ W₂ \ W₁, StrictCut G (insert y W₁) := by
  obtain ⟨f₁, hf₁_nz, hf₁_eq⟩ := hcut₁
  obtain ⟨f₂, hf₂_nz, hf₂_eq⟩ := hcut₂
  have hW₁_sub : W₁ ⊆ G := by rw [hf₁_eq]; exact fun _ h => h.1
  have hW₂_sub : W₂ ⊆ G := by rw [hf₂_eq]; exact fun _ h => h.1
  let Dset : Set (S → ℝ) := W₂ \ W₁
  have hDfin : Dset.Finite := hfin.subset (fun _ h => hW₂_sub h.1)
  let D : Finset (S → ℝ) := hDfin.toFinset
  have hD_ne : D.Nonempty := by
    obtain ⟨y, hy2, hy1⟩ := Set.exists_of_ssubset hsub
    exact ⟨y, hDfin.mem_toFinset.mpr ⟨hy2, hy1⟩⟩
  let crossVecs : Finset (S → ℝ) :=
    ((D ×ˢ D).filter (fun p => p.1 ≠ p.2)).image (fun p => f₂ p.2 • p.1 - f₂ p.1 • p.2)
  let Gext : Finset (S → ℝ) := hfin.toFinset ∪ crossVecs
  have hGext_nz : ∀ v ∈ Gext, v ≠ 0 := by
    intro v hv
    rcases Finset.mem_union.mp hv with hvG | hvC
    · exact hnz v (hfin.mem_toFinset.mp hvG)
    · obtain ⟨⟨r₁, r₂⟩, hp, rfl⟩ := Finset.mem_image.mp hvC
      have hp' := Finset.mem_filter.mp hp
      have hne12 : r₁ ≠ r₂ := hp'.2
      have hr₁D := hDfin.mem_toFinset.mp (Finset.mem_product.mp hp'.1).1
      have hr₂D := hDfin.mem_toFinset.mp (Finset.mem_product.mp hp'.1).2
      have hf₂_r₂ : 0 < f₂ r₂ := by have := hr₂D.1; rw [hf₂_eq] at this; exact this.2
      intro h0
      have hlin : f₂ r₂ • r₁ + (-f₂ r₁) • r₂ = 0 := by
        rw [neg_smul, ← sub_eq_add_neg]; exact h0
      have ⟨ha0, _⟩ := hindep r₁ (hW₂_sub hr₁D.1) r₂ (hW₂_sub hr₂D.1) hne12 _ _ hlin
      linarith
  let P₁ : Finset (S → ℝ) := (hfin.subset hW₁_sub).toFinset
  let N₁ : Finset (S → ℝ) := (hfin.subset (Set.sdiff_subset (s := G) (t := W₁))).toFinset
  obtain ⟨f₁', hf₁'_ext, hf₁'_P, hf₁'_N⟩ := perturb_off_finite Gext P₁ N₁ hGext_nz f₁
    (fun r hr => by
      have hr1 := (hfin.subset hW₁_sub).mem_toFinset.mp hr
      rw [hf₁_eq] at hr1; exact hr1.2)
    (fun r hr => by
      have hrd := (hfin.subset (Set.sdiff_subset (s := G) (t := W₁))).mem_toFinset.mp hr
      have hnot : ¬ (0 < f₁ r) := fun hp => hrd.2 (by rw [hf₁_eq]; exact ⟨hrd.1, hp⟩)
      exact lt_of_le_of_ne (le_of_not_gt hnot) (hf₁_nz r hrd.1))
  have hf₁'_pos : ∀ r ∈ W₁, 0 < f₁' r := fun r hr =>
    hf₁'_P r ((hfin.subset hW₁_sub).mem_toFinset.mpr hr)
  have hf₁'_neg : ∀ r ∈ G \ W₁, f₁' r < 0 := fun r hr =>
    hf₁'_N r ((hfin.subset (Set.sdiff_subset (s := G) (t := W₁))).mem_toFinset.mpr hr)
  let tau : (S → ℝ) → ℝ := fun r => (-f₁' r) / (f₂ r - f₁' r)
  have htau_bounds : ∀ r ∈ D, 0 < tau r ∧ tau r < 1 := by
    intro r hrD
    have hr := hDfin.mem_toFinset.mp hrD
    have h1n : f₁' r < 0 := hf₁'_neg r ⟨hW₂_sub hr.1, hr.2⟩
    have h2p : 0 < f₂ r := by have := hr.1; rw [hf₂_eq] at this; exact this.2
    have hden : 0 < f₂ r - f₁' r := by linarith
    refine ⟨div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith)⟩
  have htau_inj : ∀ r₁ ∈ D, ∀ r₂ ∈ D, r₁ ≠ r₂ → tau r₁ ≠ tau r₂ := by
    intro r₁ hr₁ r₂ hr₂ hne12 heq
    have h1 := hDfin.mem_toFinset.mp hr₁
    have h2 := hDfin.mem_toFinset.mp hr₂
    have h1n : f₁' r₁ < 0 := hf₁'_neg r₁ ⟨hW₂_sub h1.1, h1.2⟩
    have h1p : 0 < f₂ r₁ := by have := h1.1; rw [hf₂_eq] at this; exact this.2
    have h2n : f₁' r₂ < 0 := hf₁'_neg r₂ ⟨hW₂_sub h2.1, h2.2⟩
    have h2p : 0 < f₂ r₂ := by have := h2.1; rw [hf₂_eq] at this; exact this.2
    have hd1 : f₂ r₁ - f₁' r₁ ≠ 0 := by linarith
    have hd2 : f₂ r₂ - f₁' r₂ ≠ 0 := by linarith
    dsimp only [tau] at heq
    have hcross : (-f₁' r₁) * (f₂ r₂ - f₁' r₂) = (-f₁' r₂) * (f₂ r₁ - f₁' r₁) :=
      (div_eq_div_iff hd1 hd2).mp heq
    have hv_zero : f₁' (f₂ r₂ • r₁ - f₂ r₁ • r₂) = 0 := by
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      linarith
    have hv_mem : f₂ r₂ • r₁ - f₂ r₁ • r₂ ∈ Gext := by
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(r₁, r₂), ?_, rfl⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hr₁, hr₂⟩, hne12⟩
    exact hf₁'_ext _ hv_mem hv_zero
  obtain ⟨y, hyD, hy_min⟩ := Finset.exists_min_image D tau hD_ne
  let D' : Finset (S → ℝ) := D.erase y
  have hex_t : ∃ t : ℝ, tau y < t ∧ t < 1 ∧ ∀ r ∈ D', t < tau r := by
    rcases D'.eq_empty_or_nonempty with h_emp | h_ne
    · refine ⟨(tau y + 1) / 2, ?_, ?_, fun _ h => by rw [h_emp] at h; exact (Finset.notMem_empty _ h).elim⟩
      · linarith [(htau_bounds y hyD).2]
      · linarith [(htau_bounds y hyD).2]
    · obtain ⟨z, hzD', hz_min⟩ := Finset.exists_min_image D' tau h_ne
      have hzD : z ∈ D := Finset.mem_of_mem_erase hzD'
      have hzy : z ≠ y := (Finset.mem_erase.mp hzD').1
      have hlt_yz : tau y < tau z :=
        lt_of_le_of_ne (hy_min z hzD) (htau_inj y hyD z hzD hzy.symm)
      refine ⟨(tau y + tau z) / 2, by linarith, by linarith [(htau_bounds z hzD).2], fun r hrD' => ?_⟩
      have := hz_min r hrD'
      linarith
  obtain ⟨t, hty, ht1, ht_rest⟩ := hex_t
  have ht0 : 0 < t := lt_trans (htau_bounds y hyD).1 hty
  let f_mid : (S → ℝ) →ₗ[ℝ] ℝ := (1 - t) • f₁' + t • f₂
  have hy_Dset : y ∈ W₂ \ W₁ := hDfin.mem_toFinset.mp hyD
  have hmid_val : ∀ r : S → ℝ, f_mid r = (1 - t) * f₁' r + t * f₂ r := fun r => by
    dsimp only [f_mid]; simp [LinearMap.add_apply, LinearMap.smul_apply]
  have hmid_pos_y : 0 < f_mid y := by
    rw [hmid_val]
    have h1n : f₁' y < 0 := hf₁'_neg y ⟨hW₂_sub hy_Dset.1, hy_Dset.2⟩
    have h2p : 0 < f₂ y := by have := hy_Dset.1; rw [hf₂_eq] at this; exact this.2
    have hden : 0 < f₂ y - f₁' y := by linarith
    have hmul : -f₁' y < t * (f₂ y - f₁' y) := (div_lt_iff₀ hden).mp hty
    linarith
  have hmid_neg_rest : ∀ r ∈ D', f_mid r < 0 := by
    intro r hrD'
    rw [hmid_val]
    have hrD : r ∈ D := Finset.mem_of_mem_erase hrD'
    have hr := hDfin.mem_toFinset.mp hrD
    have h1n : f₁' r < 0 := hf₁'_neg r ⟨hW₂_sub hr.1, hr.2⟩
    have h2p : 0 < f₂ r := by have := hr.1; rw [hf₂_eq] at this; exact this.2
    have hden : 0 < f₂ r - f₁' r := by linarith
    have hmul : t * (f₂ r - f₁' r) < -f₁' r := (lt_div_iff₀ hden).mp (ht_rest r hrD')
    linarith
  refine ⟨y, hy_Dset, f_mid, ?_, ?_⟩
  · intro r hrG
    by_cases hr1 : r ∈ W₁
    · have h1p : 0 < f₁' r := hf₁'_pos r hr1
      have h2p : 0 < f₂ r := by have := hsub.1 hr1; rw [hf₂_eq] at this; exact this.2
      rw [hmid_val]; exact ne_of_gt (by nlinarith)
    · by_cases hr2 : r ∈ W₂
      · by_cases hry : r = y
        · subst hry; exact ne_of_gt hmid_pos_y
        · exact ne_of_lt (hmid_neg_rest r (Finset.mem_erase.mpr ⟨hry, hDfin.mem_toFinset.mpr ⟨hr2, hr1⟩⟩))
      · have h1n : f₁' r < 0 := hf₁'_neg r ⟨hrG, hr1⟩
        have h2n : f₂ r < 0 := lt_of_le_of_ne
          (le_of_not_gt fun hp => hr2 (by rw [hf₂_eq]; exact ⟨hrG, hp⟩)) (hf₂_nz r hrG)
        rw [hmid_val]; exact ne_of_lt (by nlinarith)
  · ext r
    simp only [Set.mem_insert_iff, Set.mem_ofPred_eq]
    constructor
    · rintro (rfl | hr1)
      · exact ⟨hW₂_sub hy_Dset.1, hmid_pos_y⟩
      · have h1p : 0 < f₁' r := hf₁'_pos r hr1
        have h2p : 0 < f₂ r := by have := hsub.1 hr1; rw [hf₂_eq] at this; exact this.2
        exact ⟨hW₁_sub hr1, by rw [hmid_val]; nlinarith⟩
    · rintro ⟨hrG, hpos⟩
      by_cases hry : r = y
      · exact Or.inl hry
      · refine Or.inr ?_
        by_contra hr1
        by_cases hr2 : r ∈ W₂
        · have hneg := hmid_neg_rest r (Finset.mem_erase.mpr ⟨hry, hDfin.mem_toFinset.mpr ⟨hr2, hr1⟩⟩)
          linarith
        · have h1n : f₁' r < 0 := hf₁'_neg r ⟨hrG, hr1⟩
          have h2n : f₂ r < 0 := lt_of_le_of_ne
            (le_of_not_gt fun hp => hr2 (by rw [hf₂_eq]; exact ⟨hrG, hp⟩)) (hf₂_nz r hrG)
          rw [hmid_val] at hpos; nlinarith
theorem noFourthCorner_implies_upset (H : (S → ℝ) →ₗ[ℝ] ℝ)
    {G : Set (S → ℝ)} {x : S → ℝ}
    (hfin : G.Finite) (hH : ∀ r ∈ G, 0 < H r) (hHx : 0 < H x)
    (hindep : ∀ r₁ ∈ G, ∀ r₂ ∈ G, r₁ ≠ r₂ → ∀ a b : ℝ, a • r₁ + b • r₂ = 0 → a = 0 ∧ b = 0)
    (hnfc : NoFourthCorner G x) :
    ∀ W₁ W₂, ForcedBlue G x W₁ → StrictCut G W₂ → W₁ ⊆ W₂ → ForcedBlue G x W₂ := by
  have hGnz : ∀ r ∈ G, r ≠ 0 := by
    intro r hr h0; have := hH r hr; rw [h0, map_zero] at this; exact lt_irrefl 0 this
  let diffFin (W₁ W₂ : Set (S → ℝ)) : Finset (S → ℝ) :=
    hfin.toFinset.filter (fun r => r ∈ W₂ \ W₁)
  suffices h : ∀ n : ℕ, ∀ W₁ W₂, ForcedBlue G x W₁ → StrictCut G W₂ → W₁ ⊆ W₂ →
      (diffFin W₁ W₂).card ≤ n → ForcedBlue G x W₂ by
    intro W₁ W₂ hfb₁ hcut₂ hsub
    exact h (diffFin W₁ W₂).card W₁ W₂ hfb₁ hcut₂ hsub le_rfl
  intro n
  induction n with
  | zero =>
    intro W₁ W₂ hfb₁ hcut₂ hsub hcard
    have hemp : W₂ \ W₁ = ∅ := by
      ext r; simp only [Set.mem_empty_iff_false, iff_false]
      intro hr
      have hmem : r ∈ diffFin W₁ W₂ :=
        Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr (strictCut_subset hcut₂ hr.1), hr⟩
      have hpos : 0 < (diffFin W₁ W₂).card := Finset.card_pos.mpr ⟨r, hmem⟩
      omega
    have heq : W₁ = W₂ := Set.Subset.antisymm hsub (Set.sdiff_eq_empty.mp hemp)
    rwa [← heq]
  | succ m ih =>
    intro W₁ W₂ hfb₁ hcut₂ hsub hcard
    by_cases heq : W₁ = W₂
    · rwa [← heq]
    · have hssub : W₁ ⊂ W₂ := lt_of_le_of_ne hsub heq
      obtain ⟨y, ⟨hy2, hy1⟩, hcut_mid⟩ :=
        exists_single_toggle_of_strictCut_ssubset hfin hGnz hindep hfb₁.1 hcut₂ hssub
      have hfb_mid : ForcedBlue G x (insert y W₁) :=
        noFourthCorner_implies_step H hfin hH hHx hnfc hfb₁ (strictCut_subset hcut₂ hy2) hy1 hcut_mid
      have hsub_mid : insert y W₁ ⊆ W₂ := Set.insert_subset hy2 hsub
      have hcard_lt : (diffFin (insert y W₁) W₂).card < (diffFin W₁ W₂).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨y, ?_, ?_⟩
          · simp [diffFin, hfin.mem_toFinset.mpr (strictCut_subset hcut₂ hy2), hy2, hy1]
          · intro hmem
            simp only [diffFin, Finset.mem_filter, Set.mem_sdiff] at hmem
            exact hmem.2.2 (Set.mem_insert y W₁)
        · intro r hr
          simp only [diffFin, Finset.mem_filter, Set.mem_sdiff] at hr ⊢
          exact ⟨hr.1, hr.2.1, fun h1 => hr.2.2 (Set.mem_insert_of_mem y h1)⟩
      exact ih (insert y W₁) W₂ hfb_mid hcut₂ hsub_mid (by omega)
def ConeRule (F : ℕ → Set (S → ℝ)) (U : Set (S → ℝ)) (x : S → ℝ) : Prop :=
  ∃ i, x ∈ F (i + 1) \ F i ∧ PosCone (U ∩ F i) x
omit [Fintype S] in
lemma arrival_unique {R : (S → ℝ) → (S → ℝ) → (S → ℝ) → Prop} {Ω : Set (S → ℝ)}
    {F : ℕ → Set (S → ℝ)} (t : Tower R Ω F) {i j : ℕ} {x : S → ℝ}
    (hi : x ∈ F (i + 1) \ F i) (hj : x ∈ F (j + 1) \ F j) : i = j := by
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact absurd (t.mono (Nat.succ_le_of_lt hlt) hi.1) hj.2
  · exact heq
  · exact absurd (t.mono (Nat.succ_le_of_lt hgt) hj.1) hi.2
theorem coneRule_rules {W : Type*} [Group W] {M : CoxeterMatrix S}
    (cs : CoxeterSystem M W) {F : ℕ → Set (S → ℝ)}
    (t : Tower StrictPosBracket (roots cs) F)
    (hsep : ∀ B, Bi StrictPosBracket (roots cs) B → ∀ i, StrictCut (F i) (B ∩ F i)) :
    Rules StrictPosBracket (roots cs) F (ConeRule F) where
  mono := fun _ _ hsub _ ⟨i, hi, hpc⟩ =>
    ⟨i, hi, posCone_mono (Set.inter_subset_inter_left _ hsub) hpc⟩
  earlier := fun i x hx U ⟨j, hj, hpc⟩ => by
    have hij : j = i := arrival_unique t hj hx
    cases hij
    refine ⟨i, hx, posCone_mono (V := (U ∩ F i) ∩ F i) (fun _ hr => ⟨⟨hr.1, hr.2⟩, hr.2⟩) hpc⟩
  direct := by
    intro i x hx U hU hdem
    obtain ⟨a, ha, b, hb, hbr⟩ := hdem
    obtain ⟨c, d, hc, hd, heq⟩ := hbr.2
    refine ⟨i, hx, ?_⟩
    by_cases hab : a = b
    · subst hab
      refine ⟨{a}, fun _ => c + d, ?_, ?_⟩
      · intro r hr; rw [Finset.mem_singleton.mp hr]
        exact ⟨⟨ha, hU ha⟩, by linarith⟩
      · rw [Finset.sum_singleton, add_smul]; exact heq.symm
    · refine ⟨{a, b}, fun r => if r = a then c else d, ?_, ?_⟩
      · intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hrb
        · exact ⟨⟨ha, hU ha⟩, by simp [le_of_lt hc]⟩
        · rw [Finset.mem_singleton.mp hrb]
          exact ⟨⟨hb, hU hb⟩, by simp [Ne.symm hab, le_of_lt hd]⟩
      · rw [Finset.sum_pair hab]
        simp [Ne.symm hab, heq.symm]
  sound := fun B hB r hr ⟨i, hi, hpc⟩ => by
    obtain ⟨f, hf_nz, hf_eq⟩ := hsep B hB (i + 1)
    have hBi_sub : B ∩ F i ⊆ B ∩ F (i + 1) :=
      Set.inter_subset_inter_right B (t.mono (Nat.le_succ i))
    have hfr_pos : 0 < f r := posCone_eval_pos hpc (t.within (i + 1) hi.1).1.2 f fun u hu => by
      have hu' : u ∈ B ∩ F (i + 1) := hBi_sub hu
      rw [hf_eq] at hu'
      exact hu'.2
    have hr_mem : r ∈ B ∩ F (i + 1) := by
      rw [hf_eq]; exact ⟨hi.1, hfr_pos⟩
    exact hr_mem.1
lemma strictCut_implies_legal {W : Type*} [Group W] {M : CoxeterMatrix S}
    (cs : CoxeterSystem M W) {F : ℕ → Set (S → ℝ)}
    (t : Tower StrictPosBracket (roots cs) F) (i : ℕ) {U : Set (S → ℝ)}
    (hcut : StrictCut (F i) U) : Legal (ConeRule F) (F i) U := by
  obtain ⟨f, hf_nz, rfl⟩ := hcut
  refine ⟨fun _ h => h.1, ?_, ?_⟩
  · intro r hrFi ⟨j, hj, hpc⟩
    have hj_le : j < i := by
      by_contra hge
      exact hj.2 (t.mono (Nat.le_of_not_gt hge) hrFi)
    have hfr : 0 < f r := posCone_eval_pos hpc (t.within i hrFi).1.2 f fun u hu => hu.1.2
    exact ⟨hrFi, hfr⟩
  · intro r hrFi ⟨j, hj, hpc⟩
    have hfr : 0 < (-f) r := posCone_eval_pos hpc (t.within i hrFi).1.2 (-f) fun u hu => by
      have huG : u ∈ F i := hu.1.1
      have hnot : ¬ (0 < f u) := fun hp => hu.1.2 ⟨huG, hp⟩
      rw [LinearMap.neg_apply, neg_pos]
      exact lt_of_le_of_ne (le_of_not_gt hnot) (hf_nz u huG)
    rw [LinearMap.neg_apply, neg_pos] at hfr
    exact ⟨hrFi, fun h => not_lt_of_gt hfr h.2⟩
theorem legal_implies_strictCut_of_noFourthCorner {W : Type*} [Group W] {M : CoxeterMatrix S}
    (cs : CoxeterSystem M W) (H : (S → ℝ) →ₗ[ℝ] ℝ) (hH : ∀ r ∈ roots cs, 0 < H r)
    {F : ℕ → Set (S → ℝ)} (t : Tower StrictPosBracket (roots cs) F)
    (hnfc : ∀ i x, x ∈ F (i + 1) \ F i → NoFourthCorner (F i) x) :
    ∀ i U, Legal (ConeRule F) (F i) U → StrictCut (F i) U := by
  intro i
  induction i with
  | zero =>
    intro U hleg
    rw [t.start] at hleg ⊢
    refine ⟨0, fun _ h => h.elim, ?_⟩
    exact Set.Subset.antisymm (fun _ h => (hleg.1 h).elim) (fun _ h => h.1.elim)
  | succ i ih =>
    intro U hleg
    rcases t.growth i with heq | ⟨x, hreg, hstep⟩
    · rw [heq] at hleg ⊢
      exact ih U hleg
    · have hx_new : x ∈ F (i + 1) \ F i := ⟨by rw [hstep]; exact Set.mem_insert x _, hreg.fresh⟩
      have hFi_sub : F i ⊆ F (i + 1) := t.mono (Nat.le_succ i)
      have hleg_prev : Legal (ConeRule F) (F i) (U ∩ F i) := by
        refine ⟨Set.inter_subset_right, ?_, ?_⟩
        · intro r hrFi ⟨j, hj, hpc⟩
          have hj_lt : j < i := by
            by_contra hge; exact hj.2 (t.mono (Nat.le_of_not_gt hge) hrFi)
          have hsub : (U ∩ F i) ∩ F j ⊆ U ∩ F j := fun _ h => ⟨h.1.1, h.2⟩
          exact ⟨hleg.2.1 (hFi_sub hrFi) ⟨j, hj, posCone_mono hsub hpc⟩, hrFi⟩
        · intro r hrFi ⟨j, hj, hpc⟩
          have hsub : (F i \ (U ∩ F i)) ∩ F j ⊆ (F (i + 1) \ U) ∩ F j :=
            fun _ h => ⟨⟨hFi_sub h.1.1, fun hu => h.1.2 ⟨hu, h.1.1⟩⟩, h.2⟩
          have hres := hleg.2.2 (hFi_sub hrFi) ⟨j, hj, posCone_mono hsub hpc⟩
          exact ⟨hrFi, fun hu => hres.2 hu.1⟩
      have hcut_prev : StrictCut (F i) (U ∩ F i) := ih (U ∩ F i) hleg_prev
      have hfin_i : (F i).Finite := t.finite i
      have hHi : ∀ r ∈ F i, 0 < H r := fun r hr => hH r (t.within i hr)
      have hHx : 0 < H x := hH x (t.within (i + 1) hx_new.1)
      have hindep : ∀ r₁ ∈ F i, ∀ r₂ ∈ F i, r₁ ≠ r₂ → ∀ a b : ℝ,
          a • r₁ + b • r₂ = 0 → a = 0 ∧ b = 0 := fun r₁ hr₁ r₂ hr₂ hne a b hab =>
        roots_linIndep cs (t.within i hr₁) (t.within i hr₂) hne hab
      have hforced_neg : ∀ V, StrictCut (F i) V →
          (∀ f : (S → ℝ) →ₗ[ℝ] ℝ, (∀ r ∈ F i, f r ≠ 0) → V = {r ∈ F i | 0 < f r} → f x ≤ 0) →
          PosCone (F i \ V) x := by
        intro V hV hno
        have hfb_compl : ForcedBlue (F i) x (F i \ V) := by
          refine ⟨strictCut_compl hV, fun g hgnz hgeq => ?_⟩
          have hV_eq : V = {r ∈ F i | 0 < (-g) r} := by
            ext r; simp only [Set.mem_ofPred_eq, LinearMap.neg_apply, neg_pos]
            constructor
            · intro hrV
              have hrFi : r ∈ F i := strictCut_subset hV hrV
              have hnot : ¬ (0 < g r) := fun hp => by
                have : r ∈ F i \ V := by rw [hgeq]; exact ⟨hrFi, hp⟩
                exact this.2 hrV
              exact ⟨hrFi, lt_of_le_of_ne (le_of_not_gt hnot) (hgnz r hrFi)⟩
            · rintro ⟨hrFi, hlt⟩
              by_contra hrV
              have : r ∈ F i \ V := ⟨hrFi, hrV⟩
              rw [hgeq] at this; linarith [this.2]
          have hgx_ge : 0 ≤ g x := by
            have := hno (-g) (fun r hr => by simp [hgnz r hr]) hV_eq
            rw [LinearMap.neg_apply] at this; linarith
          rcases lt_or_eq_of_le hgx_ge with hpos | hzero
          · exact hpos
          ·
            let A : Finset ℝ := hfin_i.toFinset.image (fun r => |g r| / H r)
            have hA : ∀ a ∈ A, 0 < a := by
              intro a ha
              obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp ha
              exact div_pos (abs_pos.mpr (hgnz r (hfin_i.mem_toFinset.mp hr)))
                (hHi r (hfin_i.mem_toFinset.mp hr))
            obtain ⟨ε, hε_pos, hε_lt⟩ := exists_pos_lt_finset A hA
            let f' := (-g) + ε • H
            have hsame : ∀ r ∈ F i, 0 < (-g) r * f' r := by
              intro r hrFi
              have hlt : ε < |g r| / H r :=
                hε_lt _ (Finset.mem_image.mpr ⟨r, hfin_i.mem_toFinset.mpr hrFi, rfl⟩)
              have hmul : ε * H r < |g r| := (lt_div_iff₀ (hHi r hrFi)).mp hlt
              dsimp only [f']
              rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply, smul_eq_mul]
              rcases lt_or_gt_of_ne (hgnz r hrFi) with hn | hp
              · exact mul_pos (by linarith) (by nlinarith [hHi r hrFi, hε_pos])
              · exact mul_pos_of_neg_of_neg (by linarith) (by linarith [abs_of_pos hp])
            have hf'_nz : ∀ r ∈ F i, f' r ≠ 0 := fun r hrFi h0 => by
              have := hsame r hrFi; rw [h0, mul_zero] at this; exact lt_irrefl 0 this
            have hf'_eq : V = {r ∈ F i | 0 < f' r} := by
              rw [hV_eq]; ext r; simp only [Set.mem_ofPred_eq]
              refine and_congr_right fun hrFi => ?_
              have hs := hsame r hrFi
              exact ⟨fun hp => pos_of_mul_pos_right hs (le_of_lt hp),
                     fun hp => pos_of_mul_pos_left hs (le_of_lt hp)⟩
            have hbad := hno f' hf'_nz hf'_eq
            dsimp only [f'] at hbad
            rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply, smul_eq_mul,
              ← hzero] at hbad
            nlinarith
        exact upset_implies_posCone H hfin_i hHi hHx hfb_compl
          (fun W' hW' hsub => noFourthCorner_implies_upset H hfin_i hHi hHx hindep
            (hnfc i x hx_new) (F i \ V) W' hfb_compl hW' hsub)
      by_cases hxU : x ∈ U
      · by_contra hnot_cut
        have hno : ∀ f : (S → ℝ) →ₗ[ℝ] ℝ, (∀ r ∈ F i, f r ≠ 0) →
            U ∩ F i = {r ∈ F i | 0 < f r} → f x ≤ 0 := by
          intro f hfnz hfeq
          by_contra hgt
          have hfx : 0 < f x := lt_of_not_ge hgt
          apply hnot_cut
          refine ⟨f, fun r hr => ?_, ?_⟩
          · rw [hstep] at hr
            rcases Set.mem_insert_iff.mp hr with rfl | hrFi
            · exact ne_of_gt hfx
            · exact hfnz r hrFi
          · ext r
            simp only [Set.mem_ofPred_eq]
            rw [hstep]
            constructor
            · intro hrU
              have hr1 : r ∈ insert x (F i) := hstep ▸ hleg.1 hrU
              rcases Set.mem_insert_iff.mp hr1 with rfl | hrFi
              · exact ⟨Set.mem_insert _ _, hfx⟩
              · have : r ∈ U ∩ F i := ⟨hrU, hrFi⟩
                rw [hfeq] at this
                exact ⟨Set.mem_insert_of_mem x hrFi, this.2⟩
            · rintro ⟨hr1, hfp⟩
              rcases Set.mem_insert_iff.mp hr1 with rfl | hrFi
              · exact hxU
              · have : r ∈ U ∩ F i := by rw [hfeq]; exact ⟨hrFi, hfp⟩
                exact this.1
        have hpc := hforced_neg (U ∩ F i) hcut_prev hno
        have hsub_c : F i \ (U ∩ F i) ⊆ (F (i + 1) \ U) ∩ F i :=
          fun r hr => ⟨⟨hFi_sub hr.1, fun hu => hr.2 ⟨hu, hr.1⟩⟩, hr.1⟩
        have hx_out := hleg.2.2 hx_new.1 ⟨i, hx_new, posCone_mono hsub_c hpc⟩
        exact hx_out.2 hxU
      ·
        by_contra hnot_cut
        have hno : ∀ f : (S → ℝ) →ₗ[ℝ] ℝ, (∀ r ∈ F i, f r ≠ 0) →
            F i \ (U ∩ F i) = {r ∈ F i | 0 < f r} → f x ≤ 0 := by
          intro f hfnz hfeq
          by_contra hgt
          have hfx : 0 < f x := lt_of_not_ge hgt
          apply hnot_cut
          refine ⟨-f, fun r hr => ?_, ?_⟩
          · rw [hstep] at hr
            rcases Set.mem_insert_iff.mp hr with rfl | hrFi
            · simp [ne_of_gt hfx]
            · simp [hfnz r hrFi]
          · ext r
            simp only [Set.mem_ofPred_eq, LinearMap.neg_apply, neg_pos]
            rw [hstep]
            constructor
            · intro hrU
              have hr1 : r ∈ insert x (F i) := hstep ▸ hleg.1 hrU
              rcases Set.mem_insert_iff.mp hr1 with rfl | hrFi
              · exact (hxU hrU).elim
              · refine ⟨Set.mem_insert_of_mem x hrFi, ?_⟩
                have hnot : ¬ (0 < f r) := fun hp => by
                  have : r ∈ F i \ (U ∩ F i) := by rw [hfeq]; exact ⟨hrFi, hp⟩
                  exact this.2 ⟨hrU, hrFi⟩
                exact lt_of_le_of_ne (le_of_not_gt hnot) (hfnz r hrFi)
            · rintro ⟨hr1, hfn⟩
              rcases Set.mem_insert_iff.mp hr1 with rfl | hrFi
              · linarith
              · by_contra hrU
                have : r ∈ F i \ (U ∩ F i) := ⟨hrFi, fun h => hrU h.1⟩
                rw [hfeq] at this; linarith [this.2]
        have hpc := hforced_neg (F i \ (U ∩ F i)) (strictCut_compl hcut_prev) hno
        have hsub_u : F i \ (F i \ (U ∩ F i)) ⊆ U ∩ F i := by
          intro r hr
          by_contra hnot
          exact hr.2 ⟨hr.1, hnot⟩
        have hx_in := hleg.2.1 hx_new.1 ⟨i, hx_new, posCone_mono hsub_u hpc⟩
        exact hxU hx_in
theorem consistent_of_noFourthCorner {W : Type*} [Group W] {M : CoxeterMatrix S}
    (cs : CoxeterSystem M W) (H : (S → ℝ) →ₗ[ℝ] ℝ) (hH : ∀ r ∈ roots cs, 0 < H r)
    {F : ℕ → Set (S → ℝ)} (t : Tower StrictPosBracket (roots cs) F)
    (hnfc : ∀ i x, x ∈ F (i + 1) \ F i → NoFourthCorner (F i) x) :
    Consistent F (ConeRule F) := by
  intro i x hx U hleg ⟨j₁, hj₁, hpc₁⟩ ⟨j₂, hj₂, hpc₂⟩
  have h1 : j₁ = i := arrival_unique t hj₁ hx
  have h2 : j₂ = i := arrival_unique t hj₂ hx
  cases h1; cases h2
  obtain ⟨f, hf_nz, hf_eq⟩ := legal_implies_strictCut_of_noFourthCorner cs H hH t hnfc i U hleg
  have hx_nz : x ≠ 0 := (t.within (i + 1) hx.1).1.2
  have hpos : 0 < f x := posCone_eval_pos hpc₁ hx_nz f fun r hr => by
    have : r ∈ U := hr.1
    rw [hf_eq] at this; exact this.2
  have hneg : 0 < (-f) x := posCone_eval_pos hpc₂ hx_nz (-f) fun r hr => by
    have hnot : ¬ (0 < f r) := fun hp => hr.1.2 (by rw [hf_eq]; exact ⟨hr.2, hp⟩)
    rw [LinearMap.neg_apply, neg_pos]
    exact lt_of_le_of_ne (le_of_not_gt hnot) (hf_nz r hr.2)
  rw [LinearMap.neg_apply, neg_pos] at hneg
  linarith
theorem claim_of_strictCut_and_noFourthCorner {S : Type} [Fintype S] {M : CoxeterMatrix S}
    (H : (S → ℝ) →ₗ[ℝ] ℝ)
    (hH : ∀ r ∈ roots M.toCoxeterSystem, 0 < H r)
    (hsep : ∀ B, Bi StrictPosBracket (roots M.toCoxeterSystem) B →
      ∀ (F : ℕ → Set (S → ℝ)), Tower StrictPosBracket (roots M.toCoxeterSystem) F →
        ByHeight H (roots M.toCoxeterSystem) F → ∀ i, StrictCut (F i) (B ∩ F i))
    (hnfc : ∀ (F : ℕ → Set (S → ℝ)), Tower StrictPosBracket (roots M.toCoxeterSystem) F →
      ByHeight H (roots M.toCoxeterSystem) F →
      ∀ i x, x ∈ F (i + 1) \ F i → NoFourthCorner (F i) x) :
    Spec162.Claim M := by
  refine Spec162.one_test H hH fun F t o => ⟨ConeRule F, ?_, ?_⟩
  · exact coneRule_rules M.toCoxeterSystem t (fun B hB i => hsep B hB F t o i)
  · exact consistent_of_noFourthCorner M.toCoxeterSystem H hH t (hnfc F t o)
end ChamberBridge162
end
end

-- Side162
section
noncomputable section
namespace Move162
open Traces161 AdditiveEx161 Hidden159 TitsExchange159 SupportRestriction159
  DescentPersist159 DihedralBruhat161 Bridge160
open scoped Classical
variable {S W : Type*} [Fintype S] [Group W] {M : CoxeterMatrix S}
  (cs : CoxeterSystem M W)
def SameSide {V : Type*} [AddCommGroup V] [Module ℝ V] (x y a b : V) : Prop :=
  ∀ f : V →ₗ[ℝ] ℝ, f a = 0 → f b = 0 → 0 ≤ f x * f y
theorem simple_sign {x : S → ℝ} (hx : IsPosVec x)
    (f : (S → ℝ) →ₗ[ℝ] ℝ) (p : 0 < f x) : ∃ i : S, 0 < f (Pi.single i 1) := by
  by_contra! h
  have z : (∑ i, x i * f (Tower162.line i)) ≤ 0 :=
    Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hx.1 i) (h i)
  rw [Tower162.weight_sum] at z
  exact p.not_ge z
theorem four_indices (dim : Fintype.card S ≤ 3) {f : S → ℝ}
    {i j : S} (ne : i ≠ j) (fi : f i = 0) (fj : f j = 0)
    {k l : S} (hk : 0 < f k) (hl : f l < 0) : False := by
  have ik : i ≠ k := fun e => hk.ne (fi.symm.trans (congrArg f e))
  have il : i ≠ l := fun e => hl.ne ((congrArg f e).symm.trans fi)
  have jk : j ≠ k := fun e => hk.ne (fj.symm.trans (congrArg f e))
  have jl : j ≠ l := fun e => hl.ne ((congrArg f e).symm.trans fj)
  have kl : k ≠ l := fun e => (hl.trans hk).ne (congrArg f e.symm)
  have h := (Finset.card_le_univ ({i,j,k,l} : Finset S)).trans dim
  simp [Finset.card_insert_of_notMem,ne,ik,il,jk,jl,kl] at h
theorem simple_side (dim : Fintype.card S ≤ 3) {x y : S → ℝ}
    (hx : IsPosVec x) (hy : IsPosVec y) {i j : S} (ne : i ≠ j) :
    SameSide x y (Pi.single i 1) (Pi.single j 1) := by
  intro f fi fj
  by_contra! h
  have bad {u v : S → ℝ} (hu : IsPosVec u) (hv : IsPosVec v)
      (p : 0 < f u) (q : f v < 0) : False := by
    obtain ⟨k,hk⟩ := simple_sign hu f p
    obtain ⟨l,hl⟩ := simple_sign hv (-f) (by simpa using q)
    exact four_indices dim (f := fun m => f (Pi.single m 1)) ne fi fj
      (k := k) (l := l) hk (by simpa using hl)
  rcases mul_neg_iff.mp h with ⟨a,b⟩|⟨a,b⟩
  · exact bad hx hy a b
  exact bad hy hx b a
omit [Fintype S] in
theorem no_tip {x y r a b z : S → ℝ} (rel : StrictPosBracket a b r)
    (good : SameSide x y a b) (bad : ¬ SameSide x y z r) :
    a ≠ z ∧ b ≠ z := by
  obtain ⟨u,v,hu,hv,e⟩ := rel.2
  constructor
  · intro eq
    apply bad
    intro f h k
    have d : f a = 0 := eq.symm ▸ h
    rw [e,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,d,
      mul_zero,zero_add] at k
    exact good f d ((mul_eq_zero.mp k).resolve_left hv.ne')
  intro eq
  apply bad
  intro f h k
  have d : f b = 0 := eq.symm ▸ h
  rw [e,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,d,
    mul_zero,add_zero] at k
  exact good f ((mul_eq_zero.mp k).resolve_left hu.ne') d
end Move162
end
end

-- Climb162
section
noncomputable section
namespace Move162
open Traces161 AdditiveEx161 Hidden159 TitsExchange159 SupportRestriction159
  DescentPersist159 DihedralBruhat161 Bridge160
open scoped Classical
variable {S W : Type*} [Fintype S] [Group W] {M : CoxeterMatrix S}
  (cs : CoxeterSystem M W)
def Sheltered (r : S → ℝ) : Prop :=
  ∀ x ∈ roots cs, ∀ y ∈ roots cs,
    ∃ a ∈ roots cs, ∃ b ∈ roots cs, StrictPosBracket a b r ∧ SameSide x y a b
theorem ascend {r : S → ℝ} (hr : r ∈ roots cs) (i : S)
    (ne : r ≠ Pi.single i 1) (hp : 0 < bilin M i r)
    (base : ∀ j : S, j ≠ i → ∀ x ∈ roots cs, ∀ y ∈ roots cs,
      SameSide x y (Pi.single i 1) (Pi.single j 1))
    (ih : (∀ j : S, sRefl M i r ≠ Pi.single j 1) → Sheltered cs (sRefl M i r)) :
    Sheltered cs r := by
  intro x hx y hy
  obtain ⟨mr,er⟩ := off cs i hr ne
  by_cases h : SameSide x y (Pi.single i 1) (sRefl M i r)
  · exact ⟨_,single_pos cs i,_,mr,descent cs i hr ne hp,h⟩
  have nx : x ≠ Pi.single i 1 := by
    intro e
    subst x
    exact h fun f v _ => by rw [v,zero_mul]
  have ny : y ≠ Pi.single i 1 := by
    intro e
    subst y
    exact h fun f v _ => by rw [v,mul_zero]
  have ns : ∀ j, sRefl M i r ≠ Pi.single j 1 := by
    intro j e
    have d : j ≠ i := fun z => er (z ▸ e)
    exact h (e.symm ▸ base j d x hx y hy)
  obtain ⟨a,ma,b,mb,rel,good⟩ :=
    ih ns _ (off cs i hx nx).1 _ (off cs i hy ny).1
  have fail : ¬ SameSide (sRefl M i x) (sRefl M i y) (Pi.single i 1) (sRefl M i r) := by
    intro alt
    apply h
    intro f v z
    have kill : f r = 0 := by
      rw [sRefl_apply,map_sub,map_smul,smul_eq_mul,v,mul_zero,sub_zero] at z
      exact z
    have q := alt (f.comp (sRefl M i))
      (by rw [LinearMap.comp_apply,sRefl_single_self,map_neg,v,neg_zero])
      (by rw [LinearMap.comp_apply,twice,kill])
    rwa [LinearMap.comp_apply,LinearMap.comp_apply,twice,twice] at q
  obtain ⟨na,nb⟩ := no_tip rel good fail
  refine ⟨_,(off cs i ma na).1,_,(off cs i mb nb).1,?_,?_⟩
  · have m := row M i rel
    rwa [twice] at m
  intro f ha hb
  have q := good (f.comp (sRefl M i)) ha hb
  rwa [LinearMap.comp_apply,LinearMap.comp_apply,twice,twice] at q
theorem shelter (dim : Fintype.card S ≤ 3) {r : S → ℝ} (hr : r ∈ roots cs)
    (ns : ∀ i : S, r ≠ Pi.single i 1) : Sheltered cs r := by
  by_contra fail
  let A := {z ∈ roots cs | hLin z ≤ hLin r ∧
    (∀ i : S, z ≠ Pi.single i 1) ∧ ¬ Sheltered cs z}
  have fin : A.Finite :=
    (Tower162.finite_sublevel cs hLin (fun _ m => hLin_pos m.1) (hLin r)).subset
      fun _ h => ⟨h.1,h.2.1⟩
  have m : r ∈ A := ⟨hr,le_rfl,ns,fail⟩
  obtain ⟨z,f,minimal⟩ := Finset.exists_min_image fin.toFinset hLin
    ⟨r,fin.mem_toFinset.mpr m⟩
  obtain ⟨hz,le,notSimple,h⟩ := fin.mem_toFinset.mp f
  obtain ⟨i,p⟩ := positive_pair cs hz
  apply h
  apply ascend cs hz i (notSimple i) p
  · exact fun _ e _ a _ b => simple_side dim a.1 b.1 e.symm
  intro nt
  by_contra bad
  have lt := decrease i p
  exact lt.not_ge (minimal _ (fin.mem_toFinset.mpr
    ⟨(off cs i hz (notSimple i)).1,lt.le.trans le,nt,bad⟩))
end Move162
end
end

-- Shorter162
section
noncomputable section
namespace Move162
open Traces161 AdditiveEx161 Hidden159 TitsExchange159 SupportRestriction159
  DescentPersist159 DihedralBruhat161 Bridge160
open scoped Classical
variable {S W : Type*} [Fintype S] [Group W] {M : CoxeterMatrix S}
  (cs : CoxeterSystem M W)
theorem short_pair (H : (S → ℝ) →ₗ[ℝ] ℝ) (pos : ∀ a ∈ roots cs, 0 < H a)
    {r x y a b : S → ℝ} (hr : r ∈ roots cs)
    (ha : a ∈ roots cs) (hb : b ∈ roots cs)
    (rel : StrictPosBracket a b r) (same : SameSide x y a b) :
    ∃ u ∈ roots cs, ∃ v ∈ roots cs, H u < H r ∧ H v < H r ∧
      StrictPosBracket u v r ∧ SameSide x y u v := by
  have ne : a ≠ b := fun e => (show StrictPosBracket b b r from e ▸ rel).diag
  obtain ⟨u,hu,v,hv,_,_,uv,_,bounds,cls⟩ := Ends162.endpoints_coord cs ha hb ne
  have ma : a ∈ Submodule.span ℝ ({a,b} : Set (S → ℝ)) :=
    Submodule.subset_span (Set.mem_insert _ _)
  have mb : b ∈ Submodule.span ℝ ({a,b} : Set (S → ℝ)) :=
    Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have mr : r ∈ Submodule.span ℝ ({a,b} : Set (S → ℝ)) := by
    obtain ⟨c,d,_,_,h⟩ := rel.2
    exact Submodule.mem_span_pair.mpr ⟨c,d,h.symm⟩
  have bet := (strictPosBracket_iff_between cs ha hb ne ha hb hr ma mb mr).mp rel
  obtain ⟨la,ua⟩ := bounds a ha ma
  obtain ⟨lb,ub⟩ := bounds b hb mb
  have nu : r ≠ u := by
    intro e
    rw [e] at bet
    rcases bet with ⟨h1,h2⟩|⟨h1,h2⟩ <;> linarith
  have nv : r ≠ v := by
    intro e
    rw [e] at bet
    rcases bet with ⟨h1,h2⟩|⟨h1,h2⟩ <;> linarith
  obtain ⟨c,d,hc,hd,e⟩ := ((cls r hr mr).resolve_left nu).resolve_left nv
  have h : H r = c * H u + d * H v := by
    rw [e,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have lt1 := pos u hu
  have lt2 := pos v hv
  have top1 := le_mul_of_one_le_left lt1.le hc
  have top2 := le_mul_of_one_le_left lt2.le hd
  refine ⟨_,hu,_,hv,by linarith,by linarith,⟨?_,c,d,by linarith,by linarith,e⟩,?_⟩
  · intro t ht f
    exact uv (root_eq_of_pos_smul cs hu hv ht f).symm
  intro f p q
  have gone : ∀ z ∈ roots cs, z ∈ Submodule.span ℝ ({a,b} : Set (S → ℝ)) → f z = 0 := by
    intro z hz mz
    rcases cls z hz mz with e'|e'|⟨j,k,_,_,e'⟩
    · exact e'.symm ▸ p
    · exact e'.symm ▸ q
    rw [e',map_add,map_smul,map_smul,p,q,smul_zero,smul_zero,add_zero]
  exact same f (gone a ha ma) (gone b hb mb)
omit [Fintype S] in
theorem turn_side {r x y u v : S → ℝ} (rel : StrictPosBracket u v r)
    (same : SameSide x y u v) : SameSide x y r u := by
  intro f p q
  obtain ⟨c,d,_,hd,e⟩ := rel.2
  rw [e,map_add,map_smul,map_smul,q,smul_zero,zero_add,smul_eq_mul] at p
  exact same f q ((mul_eq_zero.mp p).resolve_left hd.ne')
theorem earlier (dim : Fintype.card S ≤ 3) (H : (S → ℝ) →ₗ[ℝ] ℝ)
    (pos : ∀ a ∈ roots cs, 0 < H a) {x y r : S → ℝ}
    (hx : x ∈ roots cs) (hy : y ∈ roots cs) (hr : r ∈ roots cs)
    (ns : ∀ i : S, r ≠ Pi.single i 1)
    (U : Submodule ℝ (S → ℝ)) (away : r ∉ U) :
    ∃ z ∈ roots cs, H z < H r ∧ z ∉ U ∧ SameSide x y r z := by
  obtain ⟨a,ha,b,hb,rel,same⟩ := shelter cs dim hr ns x hx y hy
  obtain ⟨u,hu,v,hv,lu,lv,mid,side⟩ := short_pair cs H pos hr ha hb rel same
  by_cases left : u ∈ U
  · refine ⟨v,hv,lv,?_,turn_side mid.symm (fun f a' b' => side f b' a')⟩
    intro right
    obtain ⟨c,d,_,_,e⟩ := mid.2
    exact away (e.symm ▸ U.add_mem (U.smul_mem c left) (U.smul_mem d right))
  exact ⟨u,hu,lu,left,turn_side mid side⟩
end Move162
end
end

-- Joined162
section
noncomputable section
namespace Move162
open Traces161 AdditiveEx161 Hidden159 TitsExchange159 SupportRestriction159
  DescentPersist159 DihedralBruhat161 Bridge160
open scoped Classical
variable {S W : Type*} [Fintype S] [Group W] {M : CoxeterMatrix S}
  (cs : CoxeterSystem M W)
theorem connected (dim : Fintype.card S ≤ 3) (H : (S → ℝ) →ₗ[ℝ] ℝ)
    (pos : ∀ a ∈ roots cs, 0 < H a) {x y : S → ℝ}
    (hx : x ∈ roots cs) (hy : y ∈ roots cs)
    (U : Submodule ℝ (S → ℝ)) (G : Set (S → ℝ))
    (sub : G ⊆ roots cs)
    (down : ∀ r ∈ G, ∀ z ∈ roots cs, H z < H r → z ∈ G)
    (P : (S → ℝ) → Prop)
    (constant : ∀ r ∈ G, r ∉ U → ∀ s ∈ G, s ∉ U → SameSide x y r s → (P r ↔ P s)) :
    ∀ r ∈ G, r ∉ U → ∀ s ∈ G, s ∉ U → (P r ↔ P s) := by
  have reach : ∀ r ∈ G, r ∉ U →
      ∃ i : S, Pi.single i (1 : ℝ) ∈ G ∧ Pi.single i (1 : ℝ) ∉ U ∧
        (P r ↔ P (Pi.single i (1 : ℝ))) := by
    intro r m away
    let A := {z ∈ G | H z ≤ H r ∧ z ∉ U ∧ (P r ↔ P z)}
    have fin : A.Finite :=
      (Tower162.finite_sublevel cs H pos (H r)).subset fun _ h => ⟨sub h.1,h.2.1⟩
    have rr : r ∈ A := ⟨m,le_rfl,away,Iff.rfl⟩
    obtain ⟨z,f,minimal⟩ := Finset.exists_min_image fin.toFinset H
      ⟨r,fin.mem_toFinset.mpr rr⟩
    obtain ⟨hz,le,out,eq⟩ := fin.mem_toFinset.mp f
    by_cases simple : ∃ i, z = Pi.single i (1 : ℝ)
    · obtain ⟨i,rfl⟩ := simple
      exact ⟨i,hz,out,eq⟩
    obtain ⟨a,ha,lt,offU,side⟩ :=
      earlier cs dim H pos hx hy (sub hz) (not_exists.mp simple) U out
    have ag := down z hz a ha lt
    exact False.elim (lt.not_ge (minimal _ (fin.mem_toFinset.mpr
      ⟨ag,lt.le.trans le,offU,eq.trans (constant z hz out a ag offU side)⟩)))
  intro r mr nr s ms ns
  obtain ⟨i,mi,ni,ri⟩ := reach r mr nr
  obtain ⟨j,mj,nj,sj⟩ := reach s ms ns
  by_cases e : i = j
  · subst j
    exact ri.trans sj.symm
  exact ri.trans ((constant _ mi ni _ mj nj (simple_side dim hx.1 hy.1 e)).trans sj.symm)
end Move162
end
end

-- Shade162
section
noncomputable section
namespace Move162
open Traces161 AdditiveEx161 Hidden159 TitsExchange159 SupportRestriction159
  DescentPersist159 DihedralBruhat161 Bridge160
open scoped Classical
variable {S W : Type*} [Fintype S] [Group W] {M : CoxeterMatrix S}
  (cs : CoxeterSystem M W)
theorem det_pos {a b u v : ℝ} (p : 0 < a*u) (q : b*v < 0) :
    0 < (u*v)*(a*v-b*u) := by
  have vn : v ≠ 0 := by intro e; rw [e,mul_zero] at q; exact lt_irrefl _ q
  have d := sub_pos.mpr (lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg q.le (sq_nonneg u))
    (mul_pos p (sq_pos_of_ne_zero vn)))
  nlinarith only [d]
theorem same_product {a b c d u v : ℝ} (p : 0 < a*u) (q : b*v < 0)
    (ac : 0 < a*c) (bd : 0 < b*d) :
    0 < (a*v-b*u)*(c*v-d*u) := by
  have cu : 0 < c*u := by
    have e : 0 < a^2 * (c*u) := by
      nlinarith only [mul_pos ac p]
    exact pos_of_mul_pos_right e (sq_nonneg a)
  have dv : d*v < 0 := by
    by_contra! h
    have e := mul_neg_of_pos_of_neg bd q
    nlinarith only [e,mul_nonneg (sq_nonneg b) h]
  have e : 0 < (u*v)^2 * ((a*v-b*u)*(c*v-d*u)) := by
    nlinarith only [mul_pos (det_pos p q) (det_pos cu dv)]
  exact pos_of_mul_pos_right e (sq_nonneg _)
section Arbitrary
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
    {x y r s : V} {f g L : V →ₗ[ℝ] ℝ}
theorem side_color (fx : 0 < f x) (fy : f y = 0) (gx : g x = 0) (gy : 0 < g y)
    (lx : L x = 0) (ly : L y = 0)
    (p : 0 < f r * g r) (q : 0 < f s * g s)
    (lr : L r ≠ 0) (ls : L s ≠ 0)
    (side : SameSide x y r s) : (0 < f r * L r ↔ 0 < f s * L s) := by
  let a := f r * L s - f s * L r
  let b := g r * L s - g s * L r
  let k := b • f - a • g + (f r * g s - f s * g r) • L
  have kr : k r = 0 := by
    simp only [k,a,b,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
    ring
  have ks : k s = 0 := by
    simp only [k,a,b,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
    ring
  have kx : k x = b * f x := by simp [k,gx,lx]
  have ky : k y = -(a * g y) := by simp [k,fy,ly]
  have ab : ¬ 0 < a*b := by
    intro h
    have he := side k kr ks
    rw [kx,ky] at he
    nlinarith only [he,mul_pos h (mul_pos fx gy)]
  have fr : f r ≠ 0 := (mul_ne_zero_iff.mp p.ne').1
  have fs : f s ≠ 0 := (mul_ne_zero_iff.mp q.ne').1
  constructor
  · intro h
    exact lt_of_not_ge fun n => ab (same_product h (lt_of_le_of_ne n (mul_ne_zero fs ls)) p q)
  intro h
  apply lt_of_not_ge
  intro n
  apply ab
  have m := same_product h (lt_of_le_of_ne n (mul_ne_zero fr lr)) q p
  unfold a b
  rw [← neg_sub (f s * L r),← neg_sub (g s * L r),neg_mul_neg]
  exact m
end Arbitrary
end Move162
end
end

-- Corner162
section
noncomputable section
namespace Move162
open Traces161 AdditiveEx161 Hidden159 TitsExchange159 SupportRestriction159
  DescentPersist159 DihedralBruhat161 Bridge160
open scoped Classical
variable {S W : Type*} [Fintype S] [Group W] {M : CoxeterMatrix S}
  (cs : CoxeterSystem M W)
theorem on_segment (H : (S → ℝ) →ₗ[ℝ] ℝ) (pos : ∀ a ∈ roots cs, 0 < H a)
    {x y r : S → ℝ} (hx : x ∈ roots cs) (hy : y ∈ roots cs) (hr : r ∈ roots cs)
    {f g : (S → ℝ) →ₗ[ℝ] ℝ} (fx : 0 < f x) (fy : f y = 0)
    (gx : g x = 0) (gy : 0 < g y) (fg : 0 < f r * g r)
    (m : r ∈ Submodule.span ℝ ({x,y} : Set (S → ℝ))) :
    StrictPosBracket x y r := by
  obtain ⟨a,b,e⟩ := Submodule.mem_span_pair.mp m
  rw [← e,map_add,map_add,map_smul,map_smul,map_smul,map_smul,fy,gx,
    smul_zero,smul_zero,add_zero,zero_add,smul_eq_mul,smul_eq_mul] at fg
  have p := pos r hr
  rw [← e,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at p
  refine ⟨fun t ht eq => ?_,a,b,?_,?_,e.symm⟩
  · rw [eq,map_smul,gx,smul_zero] at gy
    exact lt_irrefl _ gy
  all_goals
    rcases mul_pos_iff.mp fg with ⟨u,v⟩|⟨u,v⟩
    · first | exact (mul_pos_iff_of_pos_right fx).mp u | exact (mul_pos_iff_of_pos_right gy).mp v
    have na : a < 0 := lt_of_not_ge fun t => u.not_ge (mul_nonneg t fx.le)
    have nb : b < 0 := lt_of_not_ge fun t => v.not_ge (mul_nonneg t gy.le)
    exact (p.not_ge (add_nonpos (mul_nonpos_of_nonpos_of_nonneg na.le (pos _ hx).le)
      (mul_nonpos_of_nonpos_of_nonneg nb.le (pos _ hy).le))).elim
theorem outside (H : (S → ℝ) →ₗ[ℝ] ℝ) (pos : ∀ a ∈ roots cs, 0 < H a)
    {x y : S → ℝ} (hx : x ∈ roots cs) (G : Set (S → ℝ)) (sub : G ⊆ roots cs)
    (down : ∀ r ∈ G, ∀ z ∈ roots cs, H z < H r → z ∈ G)
    (hy : y ∈ G) {f g : (S → ℝ) →ₗ[ℝ] ℝ} (fx : 0 < f x) (fy : f y = 0)
    (gx : g x = 0) (gy : 0 < g y) (agree : ∀ r ∈ G, r ≠ y → 0 < f r * g r)
    (r : S → ℝ) (hr : r ∈ G) (ne : r ≠ y) :
    r ∉ Submodule.span ℝ ({x,y} : Set (S → ℝ)) := by
  intro m
  have xy : x ≠ y := fun e => fx.ne (fy.symm.trans (congrArg f e.symm))
  obtain ⟨a,ha,b,hb,pa,pb,ab,_,bounds,cls⟩ := Ends162.endpoints_coord cs hx (sub hy) xy
  have mx : x ∈ Submodule.span ℝ ({x,y} : Set (S → ℝ)) := Submodule.subset_span (Set.mem_insert _ _)
  have my : y ∈ Submodule.span ℝ ({x,y} : Set (S → ℝ)) :=
    Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have miss : ∀ z ∈ G, z ≠ y → z ∈ Submodule.span ℝ ({x,y} : Set (S → ℝ)) → z ≠ a ∧ z ≠ b := by
    intro z hz nz mz
    have rel := on_segment cs H pos hx (sub hy) (sub hz) fx fy gx gy (agree z hz nz) mz
    have bet := (strictPosBracket_iff_between cs hx (sub hy) xy hx (sub hy) (sub hz) mx my mz).mp rel
    obtain ⟨u,v⟩ := bounds x hx mx
    obtain ⟨w,q⟩ := bounds y (sub hy) my
    constructor <;> intro e <;> rw [e] at bet <;>
      rcases bet with ⟨h,k⟩|⟨h,k⟩ <;> linarith
  obtain ⟨na,nb⟩ := miss r hr ne m
  obtain ⟨c,d,hc,hd,e⟩ := ((cls r (sub hr) m).resolve_left na).resolve_left nb
  have h : H r = c * H a + d * H b := by rw [e,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have lt1 := pos a ha
  have lt2 := pos b hb
  have top1 := le_mul_of_one_le_left lt1.le hc
  have top2 := le_mul_of_one_le_left lt2.le hd
  by_cases eq : a = y
  · exact (miss b (down r hr b hb (by linarith)) (fun e' => ab (eq.trans e'.symm)) pb).2 rfl
  exact (miss a (down r hr a ha (by linarith)) eq pa).1 rfl
end Move162
end
end

-- Orient162
section
noncomputable section
namespace Move162
open Traces161 AdditiveEx161 Hidden159 TitsExchange159 SupportRestriction159
  DescentPersist159 DihedralBruhat161 Bridge160
open scoped Classical
variable {S W : Type*} [Fintype S] [Group W] {M : CoxeterMatrix S}
  (cs : CoxeterSystem M W)
omit [Fintype S] in
theorem separate {x y r : S → ℝ} {f g : (S → ℝ) →ₗ[ℝ] ℝ}
    (fx : 0 < f x) (fy : f y = 0) (gx : g x = 0) (gy : 0 < g y)
    (fr : f r ≠ 0) (out : r ∉ Submodule.span ℝ ({x,y} : Set (S → ℝ))) :
    ∃ L : (S → ℝ) →ₗ[ℝ] ℝ, L x = 0 ∧ L y = 0 ∧ 0 < f r * L r := by
  let k := fun i : S => (LinearMap.proj i : (S → ℝ) →ₗ[ℝ] ℝ) -
    (x i / f x) • f - (y i / g y) • g
  have formula (i : S) (z : S → ℝ) :
      k i z = z i - x i / f x * f z - y i / g y * g z := rfl
  have ex : ∃ i, k i r ≠ 0 := by
    by_contra! h
    apply out
    apply Submodule.mem_span_pair.mpr
    refine ⟨f r / f x,g r / g y,?_⟩
    ext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    have t := h i
    rw [formula] at t
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div] at t
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,mul_comm (f r),mul_comm (g r)]
    linarith
  obtain ⟨i,hi⟩ := ex
  have kx : k i x = 0 := by rw [formula,gx,mul_zero,div_mul_cancel₀ _ fx.ne',sub_self,sub_zero]
  have ky : k i y = 0 := by rw [formula,fy,mul_zero,sub_zero,div_mul_cancel₀ _ gy.ne',sub_self]
  rcases lt_or_gt_of_ne (mul_ne_zero fr hi) with n|p
  · exact ⟨-k i,by simp [kx],by simp [ky],by simpa using n⟩
  exact ⟨k i,kx,ky,p⟩
theorem orient (dim : Fintype.card S ≤ 3) (H : (S → ℝ) →ₗ[ℝ] ℝ)
    (pos : ∀ a ∈ roots cs, 0 < H a) {x y : S → ℝ} (hx : x ∈ roots cs)
    (G : Set (S → ℝ)) (sub : G ⊆ roots cs)
    (down : ∀ r ∈ G, ∀ z ∈ roots cs, H z < H r → z ∈ G)
    (hy : y ∈ G) {f g : (S → ℝ) →ₗ[ℝ] ℝ} (fx : 0 < f x) (fy : f y = 0)
    (gx : g x = 0) (gy : 0 < g y) (agree : ∀ r ∈ G, r ≠ y → 0 < f r * g r)
    (r : S → ℝ) (hr : r ∈ G) (ne : r ≠ y) :
    ∃ L : (S → ℝ) →ₗ[ℝ] ℝ, L x = 0 ∧ L y = 0 ∧ 0 < f r * L r ∧
        ∀ s ∈ G, 0 ≤ f s * L s := by
  have out := outside cs H pos hx G sub down hy fx fy gx gy agree r hr ne
  obtain ⟨L,lx,ly,p⟩ := separate fx fy gx gy (mul_ne_zero_iff.mp (agree _ hr ne).ne').1 out
  refine ⟨L,lx,ly,p,?_⟩
  have h : ∀ a ∈ G, a ∉ LinearMap.ker L → 0 < f a * g a :=
    fun a ha u => agree a ha fun e => u (LinearMap.mem_ker.mpr (e.symm ▸ ly))
  have all := connected cs dim H pos hx (sub hy) (LinearMap.ker L) G sub down
    (fun z => 0 < f z * L z)
    (fun _ a b _ c d e => side_color fx fy gx gy lx ly (h _ a b) (h _ c d)
      (fun z => b (LinearMap.mem_ker.mpr z)) (fun z => d (LinearMap.mem_ker.mpr z)) e)
  intro s hs
  by_cases z : L s = 0
  · rw [z,mul_zero]
  exact ((all r hr (fun e => (mul_ne_zero_iff.mp p.ne').2 (LinearMap.mem_ker.mp e))
    s hs (fun e => z (LinearMap.mem_ker.mp e))).mp p).le
end Move162
end
end

-- Both162
section
noncomputable section
namespace Move162
open Traces161 AdditiveEx161 Hidden159 TitsExchange159 SupportRestriction159
  DescentPersist159 DihedralBruhat161 Bridge160
open scoped Classical
variable {S W : Type*} [Fintype S] [Group W] {M : CoxeterMatrix S}
  (cs : CoxeterSystem M W)
section Mix
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
theorem mix {G : Set V} {x y : V} {f : V →ₗ[ℝ] ℝ}
    (loc : ∀ r ∈ G, r ≠ y →
      ∃ L : V →ₗ[ℝ] ℝ, L x = 0 ∧ L y = 0 ∧ 0 < f r * L r ∧ ∀ s ∈ G, 0 ≤ f s * L s)
    (T : Set V) (fin : T.Finite) (sub : T ⊆ G) :
    ∃ L : V →ₗ[ℝ] ℝ, L x = 0 ∧ L y = 0 ∧ (∀ s ∈ G, 0 ≤ f s * L s) ∧
      ∀ s ∈ T, s ≠ y → 0 < f s * L s := by
  induction T, fin using Set.Finite.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a T _ _ ih =>
    have u := Set.insert_subset_iff.mp sub
    obtain ⟨L,lx,ly,non,strict⟩ := ih u.2
    by_cases e : a = y
    · refine ⟨L,lx,ly,non,?_⟩
      rintro s (rfl|m) n
      · exact (n e).elim
      exact strict s m n
    obtain ⟨K,kx,ky,p,q⟩ := loc a u.1 e
    refine ⟨K+L,by simp [kx,lx],by simp [ky,ly],?_,?_⟩
    · intro s h
      rw [LinearMap.add_apply,mul_add]
      exact add_nonneg (q _ h) (non _ h)
    intro s h n
    rw [LinearMap.add_apply,mul_add]
    rcases h with rfl|m
    · exact add_pos_of_pos_of_nonneg p (non _ u.1)
    exact add_pos_of_nonneg_of_pos (q _ (u.2 m)) (strict _ m n)
theorem shift {G : Set V} (fin : G.Finite) {x y : V} {H f L : V →ₗ[ℝ] ℝ}
    (hx : 0 < H x) (hy : 0 < H y) (lx : L x = 0) (ly : L y = 0)
    (strict : ∀ s ∈ G, s ≠ y → 0 < f s * L s) :
    ∃ h : V →ₗ[ℝ] ℝ, h x < 0 ∧ h y < 0 ∧ ∀ s ∈ G, s ≠ y → 0 < f s * h s := by
  let R := fun s => f s * H s / (f s * L s)
  obtain ⟨t,b⟩ := (fin.image R).bddAbove
  refine ⟨(t+1) • L - H,by simpa [lx] using hx,by simpa [ly] using hy,?_⟩
  intro s m n
  have l : R s ≤ t := b (Set.mem_image_of_mem R m)
  have k := (div_lt_iff₀ (strict s m n)).mp (l.trans_lt (lt_add_one t))
  rw [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  nlinarith only [k]
end Mix
theorem fourth (dim : Fintype.card S ≤ 3) (H : (S → ℝ) →ₗ[ℝ] ℝ)
    (pos : ∀ a ∈ roots cs, 0 < H a) {x : S → ℝ} (hx : x ∈ roots cs)
    (G : Set (S → ℝ)) (fin : G.Finite) (sub : G ⊆ roots cs)
    (down : ∀ r ∈ G, ∀ z ∈ roots cs, H z < H r → z ∈ G) :
    ∀ y ∈ G, ∀ f g : (S → ℝ) →ₗ[ℝ] ℝ,
      0 < f x → f y = 0 → g x = 0 → 0 < g y →
      (∀ r ∈ G, r ≠ y → 0 < f r * g r) →
      ∃ h : (S → ℝ) →ₗ[ℝ] ℝ, h x < 0 ∧ h y < 0 ∧ ∀ r ∈ G, r ≠ y → 0 < f r * h r := by
  intro y hy f g fx fy gx gy agree
  have loc := orient cs dim H pos hx G sub down hy fx fy gx gy agree
  obtain ⟨L,lx,ly,_,strict⟩ := mix loc G fin Set.Subset.rfl
  exact shift fin (pos _ hx) (pos _ (sub hy)) lx ly strict
end Move162
end
end

-- Rank3Claim162
section
noncomputable section
namespace Rank3Claim162
open Traces161 AdditiveEx161 Hidden159 Double159 TitsExchange159 SupportRestriction159
  DihedralBruhat161 Spec162 ChamberBridge162 Move162
open scoped Classical
variable {S W : Type*} [Fintype S] [Group W] {M : CoxeterMatrix S}
  (cs : CoxeterSystem M W)
lemma stage_downward {H : (S → ℝ) →ₗ[ℝ] ℝ} {F : ℕ → Set (S → ℝ)}
    (t : Tower StrictPosBracket (roots cs) F)
    (o : ByHeight H (roots cs) F) (i : ℕ) :
    ∀ r ∈ F i, ∀ z ∈ roots cs, H z < H r → z ∈ F i := by
  intro r hr z hz hlt
  obtain ⟨k, hki, hk⟩ := t.arrived hr
  exact t.mono (Nat.le_of_lt hki) (o k r hk z hz hlt)
theorem rank_three_noFourthCorner (dim : Fintype.card S ≤ 3)
    (H : (S → ℝ) →ₗ[ℝ] ℝ) (pos : ∀ r ∈ roots cs, 0 < H r)
    {F : ℕ → Set (S → ℝ)} (t : Tower StrictPosBracket (roots cs) F)
    (o : ByHeight H (roots cs) F)
    (i : ℕ) (x : S → ℝ) (hx : x ∈ F (i + 1) \ F i) :
    NoFourthCorner (F i) x :=
  Move162.fourth cs dim H pos (t.within (i + 1) hx.1) (F i) (t.finite i) (t.within i)
    (stage_downward cs t o i)
theorem rank_three_strictCut_iff_legal (dim : Fintype.card S ≤ 3)
    (H : (S → ℝ) →ₗ[ℝ] ℝ) (pos : ∀ r ∈ roots cs, 0 < H r)
    {F : ℕ → Set (S → ℝ)} (t : Tower StrictPosBracket (roots cs) F)
    (o : ByHeight H (roots cs) F) (i : ℕ) (U : Set (S → ℝ)) :
    Legal (ConeRule F) (F i) U ↔ StrictCut (F i) U :=
  ⟨legal_implies_strictCut_of_noFourthCorner cs H pos t
      (rank_three_noFourthCorner cs dim H pos t o) i U,
   strictCut_implies_legal cs t i⟩
theorem rank_three_consistent (dim : Fintype.card S ≤ 3)
    (H : (S → ℝ) →ₗ[ℝ] ℝ) (pos : ∀ r ∈ roots cs, 0 < H r)
    {F : ℕ → Set (S → ℝ)} (t : Tower StrictPosBracket (roots cs) F)
    (o : ByHeight H (roots cs) F) :
    Consistent F (ConeRule F) :=
  consistent_of_noFourthCorner cs H pos t (rank_three_noFourthCorner cs dim H pos t o)
theorem rank_three_of_strictCut {S : Type} [Fintype S] (M : CoxeterMatrix S)
    (dim : Fintype.card S ≤ 3)
    (hsep : ∀ B, Bi StrictPosBracket (roots M.toCoxeterSystem) B →
      ∀ G : Set (S → ℝ), G.Finite → G ⊆ roots M.toCoxeterSystem →
        StrictCut G (B ∩ G)) :
    Spec162.Claim M :=
  claim_of_strictCut_and_noFourthCorner hLin (fun _ h => hLin_pos h.1)
    (fun B hB F t _ i => hsep B hB (F i) (t.finite i) (t.within i))
    (fun _ t o i x hx => rank_three_noFourthCorner M.toCoxeterSystem dim hLin
      (fun _ h => hLin_pos h.1) t o i x hx)
end Rank3Claim162
end
end

noncomputable section
namespace Interpolate230

open OMA.S_arxiv_2502_05875 ChamberBridge162
open Hidden159 TitsExchange159 SupportRestriction159 Traces161 AdditiveEx161 DihedralBruhat161
open scoped Classical

variable {I : Type} {M : CoxeterMatrix I}

theorem finite_columns [Fintype I]
    (assumeS : ∀ X : Biclosed M, ∀ G : Set (RootSpace I), G.Finite → G ⊆ positiveRoots M →
      ∃ f : RootSpace I →ₗ[ℝ] ℝ,
        (∀ a ∈ G, a ∈ X.val → 0 < f a) ∧ ∀ a ∈ G, a ∉ X.val → f a < 0)
    (B : Set (I → ℝ)) (hb : Bi StrictPosBracket (roots M.toCoxeterSystem) B)
    (G : Set (I → ℝ)) (fin : G.Finite) (sub : G ⊆ roots M.toCoxeterSystem) :
    StrictCut G (B ∩ G) := by
  let c := Spec162.col I
  have bi := (Spec162.bi_iff M.toCoxeterSystem (c ⁻¹' B)).mpr
    (by rw [Set.image_preimage_eq B c.surjective]; exact hb)
  let x : Biclosed M := ⟨c ⁻¹' B,bi⟩
  have small : (c ⁻¹' G).Finite := fin.preimage c.injective.injOn
  have inside : c ⁻¹' G ⊆ positiveRoots M :=
    fun r hr => (Spec162.root_iff M.toCoxeterSystem r).mpr (sub hr)
  obtain ⟨f,p,n⟩ := assumeS x _ small inside
  let g := f.comp c.symm.toLinearMap
  have h (r : I → ℝ) (hr : r ∈ G) :
      (r ∈ B → 0 < g r) ∧ (r ∉ B → g r < 0) := by
    have hG : c.symm r ∈ c ⁻¹' G := by simpa only [Set.mem_preimage, LinearEquiv.apply_symm_apply] using hr
    have hX : c.symm r ∈ x.val ↔ r ∈ B := by
      change c (c.symm r) ∈ B ↔ _
      rw [c.apply_symm_apply]
    exact ⟨fun b => p _ hG (hX.mpr b),fun b => n _ hG (mt hX.mp b)⟩
  refine ⟨g,?_,?_⟩
  · intro r hr
    by_cases b : r ∈ B
    · exact (h r hr |>.1 b).ne'
    · exact (h r hr |>.2 b).ne
  ext r
  exact ⟨fun t => ⟨t.2,(h r t.2).1 t.1⟩,fun t =>
    ⟨Classical.byContradiction fun b => (h r t.1).2 b |>.not_ge t.2.le,t.1⟩⟩

theorem from_tests :
    ∀ (T : Type) [Finite T], Nat.card T = 3 → ∀ D : CoxeterMatrix T,
    (∀ X : Biclosed D, ∀ G : Set (RootSpace T), G.Finite → G ⊆ positiveRoots D →
      ∃ f : RootSpace T →ₗ[ℝ] ℝ,
        (∀ a ∈ G, a ∈ X.val → 0 < f a) ∧ ∀ a ∈ G, a ∉ X.val → f a < 0) →
    ∃ L : CompleteLattice (Biclosed D), ∀ X Y : Biclosed D, L.le X Y ↔ X.val ⊆ Y.val := by
  intro T _ dim D tests
  let := Fintype.ofFinite T
  have small : Fintype.card T ≤ 3 := by rw [← Nat.card_eq_fintype_card,dim]
  obtain ⟨L,ord,_⟩ :=
    Rank3Claim162.rank_three_of_strictCut D small (finite_columns tests)
  exact ⟨L,ord⟩

end Interpolate230
end

theorem OMA.solution : OMA.R_arxiv_2502_05875_R1_H2_R2_H1_R1_H4_R1.H1 :=
  Interpolate230.from_tests
