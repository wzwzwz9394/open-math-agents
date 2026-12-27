import OMAReductions.R_arxiv_2504_12095_R1_H2_R2

-- Credit: @ArneDeutsch
/-!
# Descent to the first cubic obstruction

We combine three-edge cuts, single-edge maximality, and the six-cycle
case. The induction is bounded by the order of the input graph. Equal
matching signs pass to both factors at a split. Switching two partners
excludes the complete bipartite graph in this signed case, leaving only
star products of Heawood graphs.

The matching and cut arguments use our adaptations of the parity proof by
@bigdegenenergy. For the cubic reduction see Gorsky, Johanni and
Wiederrecht, https://arxiv.org/abs/2408.08128, Section 1.
-/
open SimpleGraph OMA.S_arxiv_2504_12095

namespace CutStep
open SimpleGraph OMA.S_arxiv_2504_12095

/-- Cut into two smaller cubic 2-factor Hamiltonian graphs. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), n % 4 = 2 → G.IsBipartite →
    (∀ v, (G.neighborSet v).ncard = 3) → TwoFactorHamiltonian G →
    ∀ S : Finset (Fin n), 2 ≤ S.card → S.card + 2 ≤ n →
    (∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard) = 3 →
    (∀ (F : SimpleGraph (Fin n)) [DecidableRel F.Adj], F ≤ G →
      F.IsRegularOfDegree 2 → (∑ x ∈ S, (F.neighborSet x \ (S : Set (Fin n))).ncard) = 2) →
    ∃ (l r : ℕ) (A : SimpleGraph (Fin l)) (B : SimpleGraph (Fin r)),
      l < n ∧ r < n ∧ l % 4 = 2 ∧ r % 4 = 2 ∧
      A.IsBipartite ∧ B.IsBipartite ∧
      (∀ v, (A.neighborSet v).ncard = 3) ∧ (∀ v, (B.neighborSet v).ncard = 3) ∧
      TwoFactorHamiltonian A ∧ TwoFactorHamiltonian B ∧
      ∃ (x : Fin l) (y : Fin r) (e : A.neighborSet x ≃ B.neighborSet y),
        Nonempty (starProduct A B x y e ≃g G)

def Core (N : ℕ) : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), n ≤ N → n % 4 = 2 → G.IsBipartite →
    (∀ v, (G.neighborSet v).ncard = 3) → TwoFactorHamiltonian G →
    (∀ S : Finset (Fin n), 2 ≤ S.card → S.card + 2 ≤ n → 4 ≤ (∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard)) →
    Nonempty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3)) ∨ Nonempty (G ≃g heawood)
end CutStep

namespace SignStep
open SimpleGraph OMA.S_arxiv_2504_12095 HighDegree Classical

/-- The required case of the cubic det-extremal classification.
The final quantifier expresses membership in the smallest class
containing Heawood and closed under isomorphism and star product. -/
def Classify (N : ℕ) : Prop :=
  ∀ (n : ℕ) (D : SimpleGraph (Fin n)), n ≤ N → ∀ s t : Set (Fin n),
    26 ≤ n → n % 4 = 2 → D.IsBipartiteWith s t →
    (∀ v, (D.neighborSet v).ncard = 3) → TwoFactorHamiltonian D →
    (∀ r q : s ≃ t, (∀ x, D.Adj x.val (r x).val) →
      (∀ x, D.Adj x.val (q x).val) → Equiv.Perm.sign (r.trans q.symm) = 1) →
    ∀ C : (V : Type) → SimpleGraph V → Prop,
      C _ heawood →
      (∀ (V W : Type) (A : SimpleGraph V) (B : SimpleGraph W),
        C V A → (A ≃g B) → C W B) →
      (∀ (V W : Type) (A : SimpleGraph V) (B : SimpleGraph W)
        (x : V) (y : W) (e : A.neighborSet x ≃ B.neighborSet y),
        C V A → C W B → C _ (starProduct A B x y e)) →
      C _ D

/-- Single-edge maximality for the Heawood star products. -/
def H2 : Prop :=
  ∀ (n : ℕ) (D : SimpleGraph (Fin n)) (s t : Set (Fin n)),
    26 ≤ n → n % 4 = 2 → D.IsBipartiteWith s t →
    (∀ v, (D.neighborSet v).ncard = 3) → TwoFactorHamiltonian D →
    (∀ C : (V : Type) → SimpleGraph V → Prop,
      C _ heawood →
      (∀ (V W : Type) (A : SimpleGraph V) (B : SimpleGraph W),
        C V A → (A ≃g B) → C W B) →
      (∀ (V W : Type) (A : SimpleGraph V) (B : SimpleGraph W)
        (x : V) (y : W) (e : A.neighborSet x ≃ B.neighborSet y),
        C V A → C W B → C _ (starProduct A B x y e)) →
      C _ D) →
    ∀ (a : s) (c : t), ¬ D.Adj a.val c.val →
    ∃ F : SimpleGraph (Fin n),
      (∀ x y, F.Adj x y → D.Adj x y ∨
        (x = a.val ∧ y = c.val) ∨ (x = c.val ∧ y = a.val)) ∧
      (∀ v, (F.neighborSet v).ncard = 2) ∧ ¬ F.Connected
end SignStep

-- Credit: @ArneDeutsch
/-!
# Single-edge maximality of star products of Heawood graphs

The target is the case needed here of the maximality lemma of Funk,
Jackson, Labbate and Sheehan. See Labbate and Romaniello, Lemma 3.5,
https://www.the-ica.org/Volumes/105/Reprints/BICA2024-49-Reprint.pdf.
For the original problem see Conjecture 1.1 in https://arxiv.org/abs/2504.12095.

We use a strengthened induction on star products. A subgraph normally
has degree two. Two marked vertices can have degree one or three,
with the choice determined by their colors and a Boolean parameter.
We can prescribe an incident edge at the first vertex. When its degree
is one we can instead ask for a component away from both marks.
At a join the two deleted vertices get equal degrees. This covers
one, two and three edges across the join. A closed set pulls back
from the first factor to the product. Finally a missing edge across
the colors closes the two degree-one vertices, leaving a separate
component.

The base case uses finite certificates for the incidence graph of
the Fano plane. Vertex labels 0 to 6 represent points, 7 to 13 lines.
Bit 14*i+j records the directed entry (i,j) in a symmetric adjacency
matrix. A further 14-bit mask marks a closed set. Translation and
duality move the first vertex to zero. Lean verifies the isomorphism,
symmetries and certificates including every choice of second vertex.
-/

namespace MaxEdge
open SimpleGraph OMA.S_arxiv_2504_12095 Classical
variable {U V W : Type}

noncomputable def deg (G : SimpleGraph V) (a : V) := (G.neighborSet a).ncard

def loadAt (z color : Bool) : ℕ := if z = color then 1 else 3

def Gap (F : SimpleGraph V) (a b : V) (i j : ℕ) : Prop :=
  ∀ v, deg F v = if v = a then i else if v = b then j else 2

def Apart (F : SimpleGraph V) (a b : V) : Prop :=
  ∃ h : V → Prop, h a = h b ∧ (∃ v, h v ≠ h a) ∧ ∀ u v, F.Adj u v → h u = h v

def RegularAt (G : SimpleGraph V) (a : V) :=
  ∀ u v, G.Adj a u → G.Adj a v → u ≠ v →
    ∃ F : SimpleGraph V, F ≤ G ∧ (∀ w, deg F w = 2) ∧ F.Adj a u ∧ F.Adj a v

def Routes (G : SimpleGraph V) (a b : V) (i j : ℕ) : Prop :=
  (∀ z, G.Adj a z → ∃ F : SimpleGraph V, F ≤ G ∧ Gap F a b i j ∧ F.Adj a z) ∧
  (i = 1 → ∃ F : SimpleGraph V, F ≤ G ∧ Gap F a b i j ∧ Apart F a b)

structure Good (G : SimpleGraph V) (c : V → Bool) : Prop where
  edge : ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v
  cubic : ∀ u, deg G u = 3
  reg : ∀ u, RegularAt G u
  path : ∀ a b, a ≠ b → ∀ z, Routes G a b (loadAt z (c a)) (loadAt (!z) (c b))

def Family (V : Type) (G : SimpleGraph V) := ∃ c, Good G c

lemma eqdeg {G : SimpleGraph U} {H : SimpleGraph V} (f : U → V) (a : U)
    (send : ∀ b, G.Adj a b → H.Adj (f a) (f b))
    (inj : ∀ b b', G.Adj a b → G.Adj a b' → f b = f b' → b = b')
    (lift : ∀ w, H.Adj (f a) w → ∃ b, G.Adj a b ∧ f b = w) :
    deg G a = deg H (f a) :=
  Set.ncard_congr (fun b _ => f b) send inj (fun w h => by
    obtain ⟨b,e,rfl⟩ := lift w h
    exact ⟨b,e,rfl⟩)

lemma pull {G : SimpleGraph U} {H : SimpleGraph V} (f : U ≃ V)
    (eq : ∀ a b, G.Adj a b ↔ H.Adj (f a) (f b)) {F : SimpleGraph V} (sub : F ≤ H) :
    F.comap f ≤ G ∧ (∀ a, deg (F.comap f) a = deg F (f a)) := by
  refine ⟨fun a b e => (eq a b).mpr (sub e),fun a => eqdeg f a (fun _ h => h)
    (fun _ _ _ _ h => f.injective h) ?_⟩
  intro w h
  obtain ⟨b,rfl⟩ := f.surjective w
  exact ⟨b,h,rfl⟩

lemma through {G : SimpleGraph U} {H : SimpleGraph V} (f : U ≃ V)
    (eq : ∀ a b, G.Adj a b ↔ H.Adj (f a) (f b)) (a b : U)
    {i j : ℕ} (r : Routes H (f a) (f b) i j) : Routes G a b i j := by
  have work {F : SimpleGraph V} (h : F ≤ H) (g : Gap F (f a) (f b) i j) :
      F.comap f ≤ G ∧ Gap (F.comap f) a b i j := by
    obtain ⟨s,d⟩ := pull f eq h
    exact ⟨s,fun v => by rw [d,g]; simp⟩
  constructor
  · intro z az
    obtain ⟨F,h,g,e⟩ := r.1 _ ((eq _ _).mp az)
    exact ⟨_,(work h g).1,(work h g).2,e⟩
  · intro one
    obtain ⟨F,h,g,l,ab,⟨v,hv⟩,co⟩ := r.2 one
    obtain ⟨w,rfl⟩ := f.surjective v
    exact ⟨_,(work h g).1,(work h g).2,l ∘ f,ab,⟨w,hv⟩,fun _ _ e => co _ _ e⟩

lemma transfer {G : SimpleGraph U} {H : SimpleGraph V} (f : U ≃ V)
    (eq : ∀ a b, G.Adj a b ↔ H.Adj (f a) (f b)) (a : U)
    (r : RegularAt H (f a)) : RegularAt G a := by
  intro u v au av uv
  obtain ⟨F,h,d,k,l⟩ := r _ _ ((eq _ _).mp au) ((eq _ _).mp av) (f.injective.ne uv)
  obtain ⟨s,g⟩ := pull f eq h
  exact ⟨_,s,fun w => (g w).trans (d _),k,l⟩

lemma iso {G : SimpleGraph U} {H : SimpleGraph V} (e : G ≃g H)
    (g : Family U G) : Family V H := by
  obtain ⟨c,h⟩ := g
  let f := e.symm.toEquiv
  have eq (a b) : H.Adj a b ↔ G.Adj (f a) (f b) := e.symm.map_adj_iff.symm
  refine ⟨c ∘ f,fun a b k => h.edge ((eq _ _).mp k),?_,fun a => transfer f eq a (h.reg _),
    fun a b ne z => through f eq a b (h.path _ _ (f.injective.ne ne) z)⟩
  intro a
  refine Eq.trans (eqdeg (H:=G) f a (fun b t => (eq a b).mp t)
    (fun _ _ _ _ e => f.injective e) ?_) (h.cubic _)
  intro w t
  obtain ⟨b,rfl⟩ := f.surjective w
  exact ⟨b,(eq _ _).mpr t,rfl⟩

lemma Good.live {G : SimpleGraph V} {c : V → Bool} (g : Good G c) (u : V) :
    ∃ v, G.Adj u v := by
  have h : 0 < (G.neighborSet u).ncard := by change 0 < deg G u; rw [g.cubic]; decide
  rw [Set.ncard_pos (Set.finite_of_ncard_pos h)] at h
  exact h

lemma Good.flip {G : SimpleGraph V} {c : V → Bool} (g : Good G c) :
    Good G (fun a => !(c a)) := by
  refine ⟨fun a b e => by simpa using g.edge e,g.cubic,g.reg,?_⟩
  intro a b ab z
  have r := g.path a b ab (!z)
  cases z <;> cases ha : c a <;> cases hb : c b <;> simp only [ha,hb] at r <;> exact r

end MaxEdge

namespace MaxEdge
open SimpleGraph OMA.S_arxiv_2504_12095 Classical
variable {U V W : Type} {T : SimpleGraph U} {A : SimpleGraph V} {B : SimpleGraph W}
    {x : V} {y : W} {p : U → V} {q : U → W} {e : A.neighborSet x ≃ B.neighborSet y}

structure Side (T : SimpleGraph U) (A : SimpleGraph V) (x : V) (p : U → V) : Prop where
  onto : Function.Surjective p
  uniq : ∀ ⦃u v⦄, p u ≠ x → p u = p v → u = v
  send : ∀ ⦃a b⦄, p a ≠ x → T.Adj a b → A.Adj (p a) (p b)
  inj : ∀ ⦃a b d⦄, p a ≠ x → T.Adj a b → T.Adj a d → p b = p d → b = d
  lift : ∀ ⦃a⦄, p a ≠ x → ∀ w, A.Adj (p a) w → ∃ b, T.Adj a b ∧ p b = w

structure Seam (T : SimpleGraph U) (A : SimpleGraph V) (B : SimpleGraph W)
    (x : V) (y : W) (p : U → V) (q : U → W) (e : A.neighborSet x ≃ B.neighborSet y) : Prop where
  l : Side T A x p
  r : Side T B y q
  split : ∀ a, p a = x ↔ q a ≠ y
  cross : ∀ ⦃a b⦄, p a ≠ x → q b ≠ y → T.Adj a b →
    ∃ h : A.Adj x (p a), (e ⟨p a,h⟩).val = q b

lemma Seam.symm (s : Seam T A B x y p q e) : Seam T B A y x q p e.symm := by
  refine ⟨s.r,s.l,fun a => by have := s.split a; tauto,?_⟩
  intro b a hb ha ba
  obtain ⟨h,eq⟩ := s.cross ha hb ba.symm
  have g : B.Adj y (q b) := eq ▸ (e ⟨p a,h⟩).property
  have z : (⟨q b,g⟩ : B.neighborSet y) = e ⟨p a,h⟩ := Subtype.ext eq.symm
  exact ⟨g,by rw [z,e.symm_apply_apply]⟩

def Agree (e : A.neighborSet x ≃ B.neighborSet y) (F : SimpleGraph V) (H : SimpleGraph W) :=
  ∀ v, ∀ h : A.Adj x v, F.Adj x v ↔ H.Adj y (e ⟨v,h⟩).val

def join (T : SimpleGraph U) (p : U → V) (q : U → W)
    (F : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph U where
  Adj u v := T.Adj u v ∧ (p u = p v ∨ F.Adj (p u) (p v)) ∧ (q u = q v ∨ H.Adj (q u) (q v))
  symm := by
    constructor
    rintro u v ⟨a,b,c⟩
    exact ⟨a.symm,b.imp Eq.symm Adj.symm,c.imp Eq.symm Adj.symm⟩
  loopless := ⟨fun u h => h.1.ne rfl⟩

variable {F : SimpleGraph V} {H : SimpleGraph W} {J : SimpleGraph U}
structure View (T J : SimpleGraph U) (F : SimpleGraph V) (x : V) (p : U → V) : Prop where
  degree : ∀ a, p a ≠ x → deg J a = deg F (p a)
  edge : ∀ ⦃a b⦄, p a ≠ x → T.Adj a b → F.Adj (p a) (p b) → J.Adj a b
  hold : ∀ h : V → Prop, (∀ a b, F.Adj a b → h a = h b) →
    ∀ a b, J.Adj a b → h (p a) = h (p b)

lemma Seam.view (s : Seam T A B x y p q e) (hf : F ≤ A)
    (agree : Agree e F H) : View T (join T p q F H) F x p := by
  have send (a b) (ha : p a ≠ x) (t : T.Adj a b) (f : F.Adj (p a) (p b)) :
      (join T p q F H).Adj a b := by
    refine ⟨t,Or.inr f,?_⟩
    have qa := (s.symm.split a).mpr ha
    by_cases h : q b = y
    · exact Or.inl (qa.trans h.symm)
    obtain ⟨l,g⟩ := s.cross ha h t
    right
    rw [qa,← g]
    apply (agree _ l).mp
    rw [← (s.split b).mpr h]
    exact f.symm
  refine ⟨?_,fun a b => send a b,?_⟩
  · intro a ha
    refine eqdeg p a (fun b h => h.2.1.resolve_left (s.l.send ha h.1).ne)
      (fun _ _ h k eq => s.l.inj ha h.1 k.1 eq) ?_
    intro w aw
    obtain ⟨b,t,rfl⟩ := s.l.lift ha w (hf aw)
    exact ⟨b,send a b ha t aw,rfl⟩
  · intro h c a b l
    exact l.2.1.elim (congrArg h) (c _ _)

lemma Seam.glue (s : Seam T A B x y p q e) (hf : F ≤ A) (hh : H ≤ B)
    (agree : Agree e F H) :
    ∃ J : SimpleGraph U, J ≤ T ∧ View T J F x p ∧ View T J H y q := by
  have backward : Agree e.symm H F := by
    intro w h
    simpa using (agree _ (e.symm ⟨w,h⟩).property).symm
  have flip : join T q p H F = join T p q F H := by
    ext a b
    change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
    tauto
  exact ⟨join T p q F H,fun _ _ h => h.1,s.view hf agree,flip ▸ s.symm.view hh backward⟩

end MaxEdge

namespace MaxEdge
open SimpleGraph OMA.S_arxiv_2504_12095 Classical
variable {U V W : Type} {T : SimpleGraph U} {A : SimpleGraph V} {B : SimpleGraph W}
    {x : V} {y : W} {p : U → V} {q : U → W} {e : A.neighborSet x ≃ B.neighborSet y}
    {F : SimpleGraph V} {H : SimpleGraph W} {J : SimpleGraph U}
    {a b : U} {c : V → Bool} {d : W → Bool}

lemma fillTwo (e : A.neighborSet x ≃ B.neighborSet y) (reg : RegularAt B y)
    (sub : F ≤ A) (two : deg F x = 2) :
    ∃ H : SimpleGraph W, H ≤ B ∧ (∀ w, deg H w = 2) ∧ Agree e F H := by
  obtain ⟨u,v,ne,pair⟩ := Set.ncard_eq_two.mp two
  have au : F.Adj x u := show u ∈ F.neighborSet x by rw [pair]; simp
  have av : F.Adj x v := show v ∈ F.neighborSet x by rw [pair]; simp
  let r (z) (h : A.Adj x z) := (e ⟨z,h⟩).val
  have inj {i j} {h : A.Adj x i} {k : A.Adj x j} (eq : r i h = r j k) : i = j :=
    congrArg Subtype.val (e.injective (Subtype.ext eq))
  have distinct : r u (sub au) ≠ r v (sub av) := fun h => ne (inj h)
  obtain ⟨H,hs,hh,hu,hv⟩ := reg _ _ (e ⟨u,sub au⟩).property (e ⟨v,sub av⟩).property distinct
  have pair' : H.neighborSet y = {r u (sub au),r v (sub av)} := by
    symm
    refine Set.eq_of_subset_of_ncard_le (by rintro z (rfl|rfl); exact hu; exact hv) ?_ (Set.finite_of_ncard_pos (show 0 < deg H y by rw [hh]; decide))
    rw [Set.ncard_pair distinct]
    exact (hh y).le
  refine ⟨H,hs,hh,?_⟩
  intro z h
  change z ∈ F.neighborSet x ↔ r z h ∈ H.neighborSet y
  rw [pair,pair']
  constructor
  · rintro (rfl|rfl) <;> simp
  · rintro (g|g)
    · exact Or.inl (inj g)
    · exact Or.inr (inj g)

lemma fillOdd (e : A.neighborSet x ≃ B.neighborSet y) {w : W}
    {i j : ℕ} (route : Routes B y w i j) (sub : F ≤ A) (one : deg F x = i)
    (ca : deg A x = 3) (cb : deg B y = 3) (cases : i = 1 ∨ i = 3) :
    ∃ H : SimpleGraph W, H ≤ B ∧ Gap H y w i j ∧ Agree e F H := by
  have pos : 0 < (F.neighborSet x).ncard := by change 0 < deg F x; omega
  rw [Set.ncard_pos (Set.finite_of_ncard_pos pos)] at pos
  obtain ⟨u,au⟩ := pos
  obtain ⟨H,hs,g,k⟩ := route.1 _ (e ⟨u,sub au⟩).property
  have hy : deg H y = i := by rw [g,if_pos rfl]
  refine ⟨H,hs,g,?_⟩
  intro z h
  rcases cases with rfl|rfl
  · have l := (Set.ncard_le_one (Set.finite_of_ncard_pos (show 0 < deg H y by rw [hy]; decide))).mp hy.le
    have r := (Set.ncard_le_one (Set.finite_of_ncard_pos (show 0 < deg F x by rw [one]; decide))).mp one.le
    constructor
    · intro t
      obtain rfl := r z t u au
      exact k
    · intro j'
      have eq : z = u := congrArg Subtype.val (e.injective (Subtype.ext (l _ j' _ k)))
      rw [eq]; exact au
  · have a : F.neighborSet x = A.neighborSet x :=
      Set.eq_of_subset_of_ncard_le (neighborSet_mono sub x) (ca.trans one.symm).le
        (Set.finite_of_ncard_pos (show 0 < deg A x by rw [ca]; decide))
    have b : H.neighborSet y = B.neighborSet y :=
      Set.eq_of_subset_of_ncard_le (neighborSet_mono hs y) (cb.trans hy.symm).le
        (Set.finite_of_ncard_pos (show 0 < deg B y by rw [cb]; decide))
    change z ∈ F.neighborSet x ↔ _ ∈ H.neighborSet y
    rw [a,b]
    exact iff_of_true h (e ⟨z,h⟩).property

lemma Seam.regular (s : Seam T A B x y p q e) (ha : p a ≠ x)
    (g : Good A c) (h : Good B d) : RegularAt T a := by
  intro u v au av uv
  obtain ⟨L,sl,dl,lu,lv⟩ := g.reg _ _ _ (s.l.send ha au) (s.l.send ha av)
    (fun eq => uv (s.l.inj ha au av eq))
  obtain ⟨R,sr,dr,k⟩ := fillTwo e (h.reg _) sl (dl x)
  obtain ⟨J,sj,l,r⟩ := s.glue sl sr k
  refine ⟨J,sj,?_,l.edge ha au lu,l.edge ha av lv⟩
  intro w
  by_cases hw : p w = x
  · rw [r.degree w ((s.split w).mp hw),dr]
  · rw [l.degree w hw,dl]

lemma Seam.attach (s : Seam T A B x y p q e) (ha : p a ≠ x) (g : Good A c) (h : Good B d)
    {i j k : ℕ} (same : p b ≠ x → k = j) (other : p b = x →
      Routes B y (q b) k j ∧ (k = 1 ∨ k = 3)) (sub : F ≤ A) (gap : Gap F (p a) (p b) i k) :
    ∃ J : SimpleGraph U, J ≤ T ∧ Gap J a b i j ∧ View T J F x p := by
  have aux : ∃ H : SimpleGraph W, H ≤ B ∧ Agree e F H ∧
      ∀ w, p w = x → deg H (q w) = if w = a then i else if w = b then j else 2 := by
    by_cases hb : p b = x
    · obtain ⟨r,k'⟩ := other hb
      obtain ⟨H,sh,gh,t⟩ := fillOdd e r sub (by rw [gap]; simp [hb,Ne.symm ha])
        (g.cubic _) (h.cubic _) k'
      refine ⟨H,sh,t,?_⟩
      intro w hw
      have qw := (s.split w).mp hw
      have wa : w ≠ a := fun e => ha (e ▸ hw)
      have iff' : q w = q b ↔ w = b := ⟨fun l => s.r.uniq qw l,congrArg q⟩
      rw [gh]; simp [qw,wa,iff']
    · obtain ⟨H,sh,dh,t⟩ := fillTwo e (h.reg _) sub (by rw [gap]; simp [Ne.symm ha,Ne.symm hb])
      refine ⟨H,sh,t,?_⟩
      intro w hw
      have wa : w ≠ a := fun e => ha (e ▸ hw)
      have wb : w ≠ b := fun e => hb (e ▸ hw)
      simp [dh,wa,wb]
  obtain ⟨H,sh,t,dh⟩ := aux
  obtain ⟨J,sj,l,r⟩ := s.glue sub sh t
  refine ⟨J,sj,?_,l⟩
  intro w
  by_cases hw : p w = x
  · rw [r.degree w ((s.split w).mp hw),dh w hw]
  · have iff' (u) : p w = p u ↔ w = u := ⟨fun k => s.l.uniq hw k,congrArg p⟩
    rw [l.degree w hw,gap]; simp only [iff']
    by_cases wb : w = b
    · rw [same (wb ▸ hw)]
    · simp [wb]

lemma Seam.routes (s : Seam T A B x y p q e) (ha : p a ≠ x)
    (g : Good A c) (h : Good B d) (ab : a ≠ b) (z : Bool) (diff : c x ≠ d y)
    {f : U → Bool} (left : ∀ w, p w ≠ x → f w = c (p w))
    (right : ∀ w, q w ≠ y → f w = d (q w)) :
    Routes T a b (loadAt z (f a)) (loadAt (!z) (f b)) := by
  rw [left a ha]
  have same (hb : p b ≠ x) : loadAt (!z) (c (p b)) = loadAt (!z) (f b) := by rw [left b hb]
  have other (hb : p b = x) : Routes B y (q b) (loadAt (!z) (c (p b))) (loadAt (!z) (f b)) ∧
      (loadAt (!z) (c (p b)) = 1 ∨ loadAt (!z) (c (p b)) = 3) := by
    have qb := (s.split b).mp hb
    have flip : loadAt (!z) (c x) = loadAt z (d y) := by
      revert diff
      cases z <;> cases c x <;> cases d y <;> decide
    rw [hb,right b qb,flip]
    exact ⟨h.path y (q b) (Ne.symm qb) z,by unfold loadAt; split <;> simp⟩
  obtain ⟨live,apart⟩ := g.path (p a) (p b) (fun eq => ab (s.l.uniq ha eq)) z
  constructor
  · intro w aw
    obtain ⟨F,sub,dg,l⟩ := live _ (s.l.send ha aw)
    obtain ⟨J,sj,jg,v⟩ := s.attach ha g h same other sub dg
    exact ⟨J,sj,jg,v.edge ha aw l⟩
  · intro one
    obtain ⟨F,sub,dg,m,eq,⟨w,ne⟩,hold⟩ := apart one
    obtain ⟨J,sj,jg,v⟩ := s.attach ha g h same other sub dg
    obtain ⟨u,rfl⟩ := s.l.onto w
    exact ⟨J,sj,jg,m ∘ p,eq,⟨u,ne⟩,v.hold m hold⟩

end MaxEdge

namespace MaxEdge
open SimpleGraph OMA.S_arxiv_2504_12095 Classical
variable {U V W : Type} {T : SimpleGraph U} {A : SimpleGraph V} {B : SimpleGraph W}
    {x : V} {y : W} {p : U → V} {q : U → W} {e : A.neighborSet x ≃ B.neighborSet y}

lemma Seam.family (s : Seam T A B x y p q e) {c : V → Bool} {d : W → Bool}
    (g : Good A c) (h : Good B d) (diff : c x ≠ d y) : Family U T := by
  let k := fun a => if p a = x then d (q a) else c (p a)
  have left (a) (ha : p a ≠ x) : k a = c (p a) := if_neg ha
  have right (a) (ha : q a ≠ y) : k a = d (q a) := if_pos ((s.split _).mpr ha)
  have both (a b) (ha : p a ≠ x) (hb : q b ≠ y) (ab : T.Adj a b) : k a ≠ k b := by
    have u := g.edge (s.l.send ha ab)
    have v := h.edge (s.r.send hb ab.symm)
    rw [(s.split b).mpr hb] at u
    rw [(s.symm.split a).mpr ha] at v
    rw [left a ha,right b hb]
    revert u v diff
    cases c (p a) <;> cases c x <;> cases d y <;> cases d (q b) <;> decide
  refine ⟨k,?_,?_,?_,?_⟩
  · intro a b ab
    by_cases ha : p a = x
    · have qa := (s.split a).mp ha
      by_cases hb : p b = x
      · rw [right a qa,right b ((s.split b).mp hb)]
        exact h.edge (s.r.send qa ab)
      exact Ne.symm (both b a hb qa ab.symm)
    by_cases hb : p b = x
    · exact both a b ha ((s.split b).mp hb) ab
    rw [left a ha,left b hb]
    exact g.edge (s.l.send ha ab)
  · intro a
    by_cases ha : p a = x
    · have qa := (s.split a).mp ha
      exact (eqdeg q a (fun _ t => s.r.send qa t) (fun _ _ l r => s.r.inj qa l r)
        (s.r.lift qa)).trans (h.cubic _)
    · exact (eqdeg p a (fun _ t => s.l.send ha t) (fun _ _ l r => s.l.inj ha l r)
        (s.l.lift ha)).trans (g.cubic _)
  · intro a
    by_cases ha : p a = x
    · exact s.symm.regular ((s.split a).mp ha) h g
    · exact s.regular ha g h
  · intro a b ne z
    by_cases ha : p a = x
    · exact s.symm.routes ((s.split a).mp ha) h g ne z (Ne.symm diff) right left
    · exact s.routes ha g h ne z diff left right

end MaxEdge

namespace MaxEdge
open SimpleGraph OMA.S_arxiv_2504_12095 Classical
variable {U V W : Type} {A : SimpleGraph V} {B : SimpleGraph W}
    {x : V} {y : W} (e : A.neighborSet x ≃ B.neighborSet y)

abbrev Parts (x : V) (y : W) := {v : V // v ≠ x} ⊕ {w : W // w ≠ y}

def project (x : V) (y : W) : Parts x y → V := Sum.elim Subtype.val (fun _ => x)

lemma within (a b : {v : V // v ≠ x}) :
    (starProduct A B x y e).Adj (.inl a) (.inl b) ↔ A.Adj a.val b.val := by
  rw [starProduct,fromRel_adj]
  exact ⟨fun h => h.2.elim id Adj.symm,fun h =>
    ⟨fun eq => h.ne (congrArg Subtype.val (Sum.inl.inj eq)),Or.inl h⟩⟩

lemma between (a : {v : V // v ≠ x}) (b : {w : W // w ≠ y}) :
    (starProduct A B x y e).Adj (.inl a) (.inr b) ↔
      ∃ h : A.Adj x a.val, (e ⟨a.val,h⟩).val = b.val := by
  simp [starProduct,fromRel_adj]

lemma starLeft (live : ∃ w, B.Adj y w) :
    Side (starProduct A B x y e) A x (project x y) := by
  obtain ⟨w,hw⟩ := live
  constructor
  · intro v
    by_cases h : v = x
    · exact ⟨.inr ⟨w,hw.ne.symm⟩,h.symm⟩
    exact ⟨.inl ⟨v,h⟩,rfl⟩
  · rintro (a|a) (b|b) ha eq
    · exact congrArg Sum.inl (Subtype.ext eq)
    · exact (ha eq).elim
    · exact (ha rfl).elim
    · exact (ha rfl).elim
  · rintro (a|a) b ha h
    · cases b with
      | inl v => exact (within e _ _).mp h
      | inr v =>
        obtain ⟨k,_⟩ := (between e a v).mp h
        exact k.symm
    · exact (ha rfl).elim
  · rintro (a|a) b d ha l r eq
    · rcases b with b|b <;> rcases d with d|d
      · exact congrArg Sum.inl (Subtype.ext eq)
      · exact (b.property eq).elim
      · exact (d.property eq.symm).elim
      · obtain ⟨_,u⟩ := (between e _ _).mp l
        obtain ⟨_,v⟩ := (between e _ _).mp r
        exact congrArg Sum.inr (Subtype.ext (u.symm.trans v))
    · exact (ha rfl).elim
  · rintro (a|a) ha v h
    · by_cases eq : v = x
      · subst v
        let z := e ⟨a.val,h.symm⟩
        have yz : B.Adj y z.val := z.property
        exact ⟨.inr ⟨z.val,yz.ne.symm⟩,(between e _ _).mpr ⟨h.symm,rfl⟩,rfl⟩
      · exact ⟨.inl ⟨v,eq⟩,(within e _ _).mpr h,rfl⟩
    · exact (ha rfl).elim

lemma switch (a b : Parts x y) :
    (starProduct A B x y e).Adj a b ↔
    (starProduct B A y x e.symm).Adj a.swap b.swap := by
  have work {V W : Type} {A : SimpleGraph V} {B : SimpleGraph W}
      {x : V} {y : W} (f : A.neighborSet x ≃ B.neighborSet y)
      (a : {v : V // v ≠ x}) (b : {w : W // w ≠ y})
      (h : (starProduct A B x y f).Adj (.inl a) (.inr b)) :
      (starProduct B A y x f.symm).Adj (.inr a) (.inl b) := by
    obtain ⟨u,g⟩ := (between f _ _).mp h
    have v : B.Adj y b.val := g ▸ (f ⟨a.val,u⟩).property
    have eq : (⟨b.val,v⟩ : B.neighborSet y) = f ⟨a.val,u⟩ := Subtype.ext g.symm
    exact ((between _ _ _).mpr ⟨v,by rw [eq,f.symm_apply_apply]⟩).symm
  rcases a with a|a <;> rcases b with b|b
  · simp [starProduct,fromRel_adj]
  · exact ⟨work e a b,fun h => (work e.symm b a h.symm).symm⟩
  · exact ⟨fun h => (work e b a h.symm).symm,work e.symm a b⟩
  · simp [starProduct,fromRel_adj]

lemma sideSwap {U' : Type} {T : SimpleGraph U} {T' : SimpleGraph U'}
    (f : U ≃ U') (eq : ∀ a b, T.Adj a b ↔ T'.Adj (f a) (f b))
    {p : U' → V} (s : Side T' A x p) : Side T A x (p ∘ f) := by
  refine ⟨s.onto.comp f.surjective,fun _ _ ha h => f.injective (s.uniq ha h),
    fun _ _ ha t => s.send ha ((eq _ _).mp t),
    fun _ _ _ ha l r h => f.injective (s.inj ha ((eq _ _).mp l) ((eq _ _).mp r) h),?_⟩
  intro a ha w h
  obtain ⟨b,ab,eq'⟩ := s.lift ha w h
  obtain ⟨v,rfl⟩ := f.surjective b
  exact ⟨v,(eq _ _).mpr ab,eq'⟩

theorem product (hA : Family V A) (hB : Family W B) :
    Family _ (starProduct A B x y e) := by
  obtain ⟨c,g⟩ := hA
  obtain ⟨d,h⟩ := hB
  have s : Seam (starProduct A B x y e) A B x y (project x y)
      (project y x ∘ Sum.swap) e := by
    refine ⟨starLeft e (h.live y),
      sideSwap (Equiv.sumComm _ _) (switch e) (starLeft e.symm (g.live x)),?_,?_⟩
    · rintro (a|b)
      · exact iff_of_false a.property (not_not.mpr rfl)
      · exact iff_of_true rfl b.property
    · rintro (a|a) (b|b) ha hb t
      · exact (hb rfl).elim
      · exact (between e _ _).mp t
      · exact (ha rfl).elim
      · exact (ha rfl).elim
  by_cases eq : c x = d y
  · exact s.family g h.flip (by simp [eq])
  exact s.family g h eq

end MaxEdge

namespace MaxEdge.Base
open SimpleGraph OMA.S_arxiv_2504_12095
abbrev I := Fin 14
def col (a : I) := decide (7 ≤ a.val)
def bit (m : ℕ) (u v : I) := m.testBit (14*u.val + v.val)
def graph (m : ℕ) : SimpleGraph I where
  Adj u v := u ≠ v ∧ bit m u v = true ∧ bit m v u = true
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
instance (m : ℕ) : DecidableRel (graph m).Adj :=
  fun i j => inferInstanceAs (Decidable (i ≠ j ∧ bit m i j = true ∧ bit m j i = true))

def number (m : ℕ) (u : I) := (Finset.univ.filter fun v => (graph m).Adj u v).card
lemma deg_eq (m : ℕ) (u : I) : deg (graph m) u = number m u := by
  let f := Finset.univ.filter fun v => (graph m).Adj u v
  have eq : (graph m).neighborSet u = (f : Set I) := by ext v; simp [f]
  unfold deg
  rw [eq,Set.ncard_coe_finset]; rfl

def full : ℕ := 637537601103759079532995784745818220019406743924172129664
abbrev plane := graph full
def normalize (a u : I) : I :=
  ⟨(if a.val < 7 then (u.val + 7 - a.val) % 7 else (a.val + 14 - u.val) % 7) +
    (if col u = col a then 0 else 7), by split <;> split <;> omega⟩

set_option maxHeartbeats 1500000 in
lemma standard :
    (∀ a b, plane.Adj a b → col a ≠ col b) ∧
    (∀ a, number full a = 3) ∧
    (∀ a, normalize a a = 0) ∧
    (∀ a b, col (normalize a b) = (col b != col a)) ∧
    (∀ a u v, normalize a u = normalize a v → u = v) ∧
    (∀ a u v, plane.Adj u v ↔ plane.Adj (normalize a u) (normalize a v)) := by
  decide +kernel

end MaxEdge.Base

namespace MaxEdge.Base
open SimpleGraph OMA.S_arxiv_2504_12095

abbrev contained (m : ℕ) := ∀ u v, (graph m).Adj u v → plane.Adj u v
abbrev gapCheck (b : I) (z : Bool) (m : ℕ) :=
  contained m ∧ ∀ v, number m v =
    if v = 0 then loadAt z (col 0) else if v = b then loadAt (!z) (col b) else 2
abbrev splitCheck (b : I) (m l : ℕ) (u : I) :=
  gapCheck b false m ∧ l.testBit 0 = l.testBit b.val ∧ l.testBit u.val ≠ l.testBit 0 ∧
  ∀ i j, (graph m).Adj i j → l.testBit i.val = l.testBit j.val

abbrev check (b : I) (r s t w m l : ℕ) (u : I) :=
  gapCheck b false r ∧ (graph r).Adj 0 7 ∧
  gapCheck b false s ∧ (graph s).Adj 0 8 ∧
  gapCheck b false t ∧ (graph t).Adj 0 10 ∧
  gapCheck b true w ∧ (∀ j, plane.Adj 0 j → (graph w).Adj 0 j) ∧ splitCheck b m l u

lemma valid {b : I} {z : Bool} {m : ℕ} (h : gapCheck b z m) :
    graph m ≤ plane ∧ Gap (graph m) 0 b (loadAt z (col 0)) (loadAt (!z) (col b)) :=
  ⟨fun _ _ => h.1 _ _,fun v => by rw [deg_eq,h.2]; split_ifs <;> rfl⟩

lemma options (j : I) (h : plane.Adj 0 j) : j = 7 ∨ j = 8 ∨ j = 10 :=
  (by decide : ∀ j : I, plane.Adj 0 j → j = 7 ∨ j = 8 ∨ j = 10) j h

lemma certified {b : I} (r s t w m l : ℕ) (u : I) (h : check b r s t w m l u) :
    ∀ z, Routes plane 0 b (loadAt z (col 0)) (loadAt (!z) (col b)) := by
  obtain ⟨hr,ar,hs,as',ht,at',hw,aw,hm,eq,ne,sep⟩ := h
  rintro (_|_)
  · constructor
    · intro j hj
      rcases options _ hj with rfl|rfl|rfl
      · exact ⟨_,(valid hr).1,(valid hr).2,ar⟩
      · exact ⟨_,(valid hs).1,(valid hs).2,as'⟩
      · exact ⟨_,(valid ht).1,(valid ht).2,at'⟩
    · intro _
      refine ⟨_,(valid hm).1,(valid hm).2,fun i => l.testBit i.val = true,?_,⟨u,?_⟩,?_⟩
      · change (l.testBit 0 = true) = _
        rw [eq]
      · intro same
        have iff := Iff.of_eq same
        exact ne (Bool.eq_iff_iff.mpr iff)
      · intro i j e
        exact congrArg (fun x => x = true) (sep i j e)
  · exact ⟨fun j hj => ⟨_,(valid hw).1,(valid hw).2,aw _ hj⟩,fun e => False.elim
      ((by decide : loadAt true (col 0) ≠ 1) e)⟩

lemma regularWitness (i j : I) (m : ℕ)
    (h : contained m ∧ (∀ v, number m v = 2) ∧ (graph m).Adj 0 i ∧ (graph m).Adj 0 j) :
    ∃ F : SimpleGraph I, F ≤ plane ∧ (∀ w, deg F w = 2) ∧ F.Adj 0 i ∧ F.Adj 0 j :=
  ⟨graph m,fun _ _ => h.1 _ _,fun w => (deg_eq _ w).trans (h.2.1 w),h.2.2⟩

lemma regZero : RegularAt plane 0 := by
  intro i j hi hj ne
  rcases options _ hi with rfl|rfl|rfl <;> rcases options _ hj with rfl|rfl|rfl <;>
    try contradiction
  · exact regularWitness _ _ 588496247172700683813090785630933374298997430884985995648 (by decide +kernel)
  · exact regularWitness _ _ 441376675249565596834826075079484481276268148704694764672 (by decide +kernel)
  · exact regularWitness _ _ 588496247172700683813090785630933374298997430884985995648 (by decide +kernel)
  · exact regularWitness _ _ 588491757439666621889601344172977982500320649587204293888 (by decide +kernel)
  · exact regularWitness _ _ 441376675249565596834826075079484481276268148704694764672 (by decide +kernel)
  · exact regularWitness _ _ 588491757439666621889601344172977982500320649587204293888 (by decide +kernel)

lemma route1 : ∀ z, Routes plane 0 1 (loadAt z (col 0)) (loadAt (!z) (col 1)) :=
  certified 441376675112559574911078283645513450085856395670516138112 588496246852997200646955777027567067859820195395099689216 441376674929862113668691066476118174837090913214808458240 245217246018731828239173381527633074259747891259595818368 588496246852997200646955777027567067859820195395099689216 3855 4 (by decide +kernel)

lemma route2 : ∀ z, Routes plane 0 2 (loadAt z (col 0)) (loadAt (!z) (col 2)) :=
  certified 588485771128964295901134062820662510166973428786830246016 588491757439670803279326068664817020447496771429864571136 441372185516535716301061358113368127424767489249573340160 588496247172696502423366061139094336351821309042325718400 441372185516535716301061358113368127424767489249573340160 5927 3 (by decide +kernel)

lemma route3 : ∀ z, Routes plane 0 3 (loadAt z (col 0)) (loadAt (!z) (col 3)) :=
  certified 441376675249575353410850432227108903153016935962481000576 245212756285711704111291838248671910553308715208945959168 441372185516541291487360990769153511354340154664699298816 588496247172690927237066428483308952422248643627199759744 441372185516541291487360990769153511354340154664699298816 11481 1 (by decide +kernel)

lemma route4 : ∀ z, Routes plane 0 4 (loadAt z (col 0)) (loadAt (!z) (col 4)) :=
  certified 588485771128964301005369551430359899623775375851725521024 588496247172700683813090790384623125164081058534477791488 441376675249565596834826079833174232141351776354186560512 588491757439666621889601339419288231635237021937712498048 588485771128964301005369551430359899623775375851725521024 7325 1 (by decide +kernel)

lemma route5 : ∀ z, Routes plane 0 5 (loadAt z (col 0)) (loadAt (!z) (col 5)) :=
  certified 588496247172700683813251746833548256186936779928485494912 588496246852997200647111545933323414920131013942265774336 588491757439666621889762305375592864388259998630703793152 441376675249565596834665113876869599388328799661195265408 588496246852997200647111545933323414920131013942265774336 12785 1 (by decide +kernel)

lemma route6 : ∀ z, Routes plane 0 6 (loadAt z (col 0)) (loadAt (!z) (col 6)) :=
  certified 588485771128964301005369566644642982431875582325107458176 588491757439670808383561572488797492712398924968141783296 441372185516535721405296861937348599689669642787850552320 245217246018731822964796694243183370263158433868003935616 588485771128964301005369566644642982431875582325107458176 9187 2 (by decide +kernel)

lemma route7 : ∀ z, Routes plane 0 7 (loadAt z (col 0)) (loadAt (!z) (col 7)) :=
  certified 588485771128964301005369546359757498701634397828057923712 588496247172700683813090785314020724241940080510810194176 441376675249565596834826074762571831219210798330518963200 588491757439666621889601344489890632557377999961380095360 588485771128964301005369546359757498701634397828057923712 129 1 (by decide +kernel)

lemma route8 : ∀ z, Routes plane 0 8 (loadAt z (col 0)) (loadAt (!z) (col 8)) :=
  certified 588496247172700683813085593334074839471368900388656775296 588496246852997200646945392433849998204563134402437054720 588491757439666621889596151876119447672692119090875073536 441376675249565596834831267376343016103896679201023985024 588496246852997200646945392433849998204563134402437054720 257 1 (by decide +kernel)

lemma route9 : ∀ z, Routes plane 0 9 (loadAt z (col 0)) (loadAt (!z) (col 9)) :=
  certified 588485771128964295560851695899724046703598821217623081088 588491757439670802939043701743878556984122163860657406208 441372185516535715960778991192429663961392881680366175232 245217246018731828409314564988102305991435194975488312704 588485771128964295560851695899724046703598821217623081088 9187 2 (by decide +kernel)

lemma route10 : ∀ z, Routes plane 0 10 (loadAt z (col 0)) (loadAt (!z) (col 10)) :=
  certified 441376675249564203038251166915538135293876108182100639872 588491757439665228093026436009031636517928609064610169088 441372185516530141114761725457582743495199326884318938112 588496247172702077609665693794879720281389471407580120448 441372185516530141114761725457582743495199326884318938112 1025 1 (by decide +kernel)

lemma route11 : ∀ z, Routes plane 0 11 (loadAt z (col 0)) (loadAt (!z) (col 11)) :=
  certified 441376675066887648744487567451648299063472551306234691712 588496246807325274480365060833701916837436351030818242816 441376674884190187502100350282253023814707068850527011840 245217246064403754405764097721498225282131735623877264768 588485770763588891672643821879438691297130668348065972352 7325 1 (by decide +kernel)

lemma route12 : ∀ z, Routes plane 0 12 (loadAt z (col 0)) (loadAt (!z) (col 12)) :=
  certified 588484274551287669056545822247393808693161300012394610816 588490260861994176434737828091548318973684642655428935936 441370688938859089456473117540099425950955360475137704960 588497743750373129267954301712363037825633437816761353600 588479784818257793627016589137285093433378959972676665472 7325 1 (by decide +kernel)

lemma route13 : ∀ z, Routes plane 0 13 (loadAt z (col 0)) (loadAt (!z) (col 13)) :=
  certified 392336817941866909943383327358299009277181255255586766976 196172898978003260643824733379862016677473034502051725568 392332328208832848019893885900343617478504473957805065216 637536104480399370704533533352118846298084324334093993344 392336817941866909943383327358299009277181255255586766976 8385 1 (by decide +kernel)

lemma allZero (b : I) (ne : 0 ≠ b) :
    ∀ z, Routes plane 0 b (loadAt z (col 0)) (loadAt (!z) (col b)) := by
  fin_cases b
  · exact (ne rfl).elim
  · exact route1
  · exact route2
  · exact route3
  · exact route4
  · exact route5
  · exact route6
  · exact route7
  · exact route8
  · exact route9
  · exact route10
  · exact route11
  · exact route12
  · exact route13

end MaxEdge.Base

namespace MaxEdge.Base
open SimpleGraph OMA.S_arxiv_2504_12095

def point (i : Fin 7) : I := ⟨i.val,by omega⟩
def line (i : Fin 7) : I := ⟨7+i.val,by omega⟩

set_option maxHeartbeats 1800000 in
lemma coordinates :
    ∃ r s : Fin 7 ≃ FanoVector, ∀ i j,
      (∑ k, (r i).val k * (s j).val k) = 0 ↔ plane.Adj (point i) (line j) := by
  let f : Fin 7 → Fin 3 → ZMod 2 :=
    ![![0,0,1],![0,1,0],![1,0,0],![1,0,1],![1,1,1],![0,1,1],![1,1,0]]
  let g : Fin 7 → Fin 3 → ZMod 2 :=
    ![![1,1,0],![1,0,0],![0,0,1],![0,1,0],![1,0,1],![0,1,1],![1,1,1]]
  have make (a : Fin 7 → Fin 3 → ZMod 2) (nz : ∀ i, a i ≠ 0)
      (inj : ∀ i j, a i = a j → i = j) :
      ∃ e : Fin 7 ≃ FanoVector, ∀ i, (e i).val = a i := by
    let m : Fin 7 → FanoVector := fun i => ⟨a i,nz i⟩
    have bij : Function.Bijective m := by
      refine (Fintype.bijective_iff_injective_and_card m).mpr
        ⟨fun i j h => inj i j (congrArg Subtype.val h),?_⟩
      simp [FanoVector,ZMod.card]
    exact ⟨Equiv.ofBijective m bij,fun _ => rfl⟩
  obtain ⟨r,er⟩ := make f (by unfold f; decide) (by unfold f; decide)
  obtain ⟨s,es⟩ := make g (by unfold g; decide) (by unfold g; decide)
  refine ⟨r,s,?_⟩
  simp only [er,es,Fin.sum_univ_three]
  unfold f g
  decide +kernel

lemma modelIso : Nonempty (plane ≃g heawood) := by
  obtain ⟨r,s,inc⟩ := coordinates
  let f : FanoVector ⊕ FanoVector → I := Sum.elim (point ∘ r.symm) (line ∘ s.symm)
  have bij : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨?_,?_⟩
    · rintro (a|a) (b|b) h <;> apply_fun Fin.val at h <;>
        simp only [f,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,point,line] at h
      · exact congrArg Sum.inl (r.symm.injective (Fin.ext h))
      · omega
      · omega
      · exact congrArg Sum.inr (s.symm.injective (Fin.ext (by omega)))
    · simp [I,FanoVector,ZMod.card]
  have lr (a b : FanoVector) :
      plane.Adj (point (r.symm a)) (line (s.symm b)) ↔ heawood.Adj (.inl a) (.inr b) := by
    simp [heawood,fromRel_adj,← inc]
  have e : heawood ≃g plane := by
    refine ⟨Equiv.ofBijective f bij,?_⟩
    rintro (a|a) (b|b)
    · apply iff_of_false _ (by simp [heawood,fromRel_adj])
      exact (by decide : ∀ i j, ¬ plane.Adj (point i) (point j)) _ _
    · exact lr a b
    · exact (plane.adj_comm _ _).trans ((lr b a).trans (heawood.adj_comm _ _))
    · apply iff_of_false _ (by simp [heawood,fromRel_adj])
      exact (by decide : ∀ i j, ¬ plane.Adj (line i) (line j)) _ _
  exact ⟨e.symm⟩

end MaxEdge.Base

namespace MaxEdge.Base
open SimpleGraph OMA.S_arxiv_2504_12095

lemma planeGood : Good plane col := by
  obtain ⟨edge,cubic,zero,color,inj,eq⟩ := standard
  let f (a : I) := Equiv.ofBijective (normalize a)
    (Fintype.bijective_iff_injective_and_card _ |>.mpr ⟨fun _ _ => inj a _ _,rfl⟩)
  have fz (a) : f a a = 0 := zero a
  refine ⟨fun _ _ => edge _ _,fun i => (deg_eq _ _).trans (cubic i),?_,?_⟩
  · intro a
    apply transfer (f a) (eq a)
    rw [fz]; exact regZero
  · intro a b ne z
    apply through (f a) (eq a)
    have h := (f a).injective.ne ne
    rw [fz] at h ⊢
    have r := allZero _ h (z != col a)
    have t : col (f a b) = (col b != col a) := color a b
    rw [t] at r
    cases z <;> cases ha : col a <;> cases hb : col b <;>
      simp only [ha,hb] at r <;> exact r

lemma start : Family _ heawood := by
  obtain ⟨e⟩ := modelIso
  exact iso e ⟨col,planeGood⟩
end MaxEdge.Base

namespace MaxEdge
open SimpleGraph OMA.S_arxiv_2504_12095 Classical

lemma align {n : ℕ} {D : SimpleGraph (Fin n)} {s t : Set (Fin n)}
    (b : D.IsBipartiteWith s t) (tf : TwoFactorHamiltonian D) {c : Fin n → Bool}
    (g : Good D c) (a : s) (w : t) : c a.val ≠ c w.val := by
  obtain ⟨L,sub,r⟩ := tf.1
  have conn := (tf.2 L sub r).mono sub
  have split {v u : Fin n} (e : D.Adj v u) : v ∈ s ↔ u ∉ s := by
    have d := Set.disjoint_left.mp b.disjoint
    rcases b.mem_of_adj e with ⟨vs,ut⟩ | ⟨vt,us⟩
    · exact iff_of_true vs (fun us => d us ut)
    · exact iff_of_false (fun vs => d vs vt) (not_not.mpr us)
  have go {v u : Fin n} (p : D.Walk v u) (hv : v ∈ s ↔ c v = c a.val) :
      u ∈ s ↔ c u = c a.val := by
    induction p with
    | nil => exact hv
    | @cons v z u e _ ih =>
      apply ih
      have ne := g.edge e
      rw [split e] at hv
      revert hv ne
      cases c v <;> cases c z <;> cases c a.val <;> simp
  obtain ⟨p⟩ := conn a.val w.val
  exact fun eq => Set.disjoint_left.mp b.disjoint ((go p (iff_of_true a.property rfl)).mpr eq.symm) w.property

lemma close {V : Type} [Finite V] {D F : SimpleGraph V} {a b : V}
    (ne : a ≠ b) (missing : ¬ D.Adj a b) (sub : F ≤ D) (gap : Gap F a b 1 1)
    (apart : Apart F a b) :
    ∃ J : SimpleGraph V,
      (∀ u v, J.Adj u v → D.Adj u v ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a)) ∧
      (∀ v, (J.neighborSet v).ncard = 2) ∧ ¬ J.Connected := by
  let J := F ⊔ SimpleGraph.fromRel (fun u v => u = a ∧ v = b)
  have showEdge (u v) :
      J.Adj u v ↔ F.Adj u v ∨ (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
    simp only [J,sup_adj,fromRel_adj]
    grind
  have left : J.neighborSet a = insert b (F.neighborSet a) := by
    ext v; simp [showEdge,ne]; tauto
  have right : J.neighborSet b = insert a (F.neighborSet b) := by
    ext v; simp [showEdge,Ne.symm ne]; tauto
  refine ⟨J,fun u v e => ((showEdge _ _).mp e).imp (fun h => sub h) id,?_,?_⟩
  · intro v
    change deg J v = 2
    by_cases h : v = a
    · subst v
      unfold deg
      rw [left,Set.ncard_insert_of_notMem (s := F.neighborSet a) (fun e => missing (sub e))]
      change deg F a + 1 = _
      rw [gap]; simp
    by_cases l : v = b
    · subst v
      unfold deg
      rw [right,Set.ncard_insert_of_notMem (s := F.neighborSet b) (fun e => missing (sub (Adj.symm e)))]
      change deg F b + 1 = _
      rw [gap]; simp
    have eq : J.neighborSet v = F.neighborSet v := by ext w; simp [showEdge,h,l]
    exact (congrArg Set.ncard eq).trans (show deg F v = 2 by rw [gap]; simp [h,l])
  · rintro conn
    obtain ⟨h,hab,⟨w,hw⟩,hold⟩ := apart
    have go {v u} (p : J.Walk v u) : h v = h u := by
      induction p with
      | nil => rfl
      | cons e _ ih =>
        refine Eq.trans ?_ ih
        rcases (showEdge _ _).mp e with e|⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact hold _ _ e
        · exact hab
        · exact hab.symm
    obtain ⟨p⟩ := conn w a
    exact hw (go p)

end MaxEdge

open MaxEdge in
theorem ProofTree.maximal : SignStep.H2 := by
  intro n D s t _ _ b _ tf built a w missing
  obtain ⟨c,h⟩ := built Family Base.start
    (fun _ _ _ _ v e => iso e v) (fun _ _ _ _ _ _ e u v => product e u v)
  have diff := align b tf h a w
  have ne : a.val ≠ w.val := fun eq => diff (congrArg c eq)
  have r := h.path a.val w.val ne (c a.val)
  have i : loadAt (c a.val) (c a.val) = 1 := by simp [loadAt]
  have j : loadAt (!(c a.val)) (c w.val) = 1 := by
    revert diff
    cases c a.val <;> cases c w.val <;> decide
  rw [i,j] at r
  obtain ⟨F,sub,gap,apart⟩ := r.2 rfl
  exact MaxEdge.close ne missing sub gap apart

namespace SignCut
open SimpleGraph OMA.S_arxiv_2504_12095 HighDegree Classical Equiv.Perm
variable {n m : ℕ} {D : SimpleGraph (Fin n)} {s t : Set (Fin n)}

def Flat (D : SimpleGraph (Fin n)) (s t : Set (Fin n)) :=
  ∀ r q : s ≃ t, (∀ a, D.Adj a.val (r a).val) →
    (∀ a, D.Adj a.val (q a).val) → sign (r.trans q.symm) = 1

lemma Flat.symm (h : Flat D s t) : Flat D t s := by
  intro r q hr hq
  have g : sign (r.symm.trans q) = 1 := h r.symm q.symm
    (fun a => by simpa using (hr (r.symm a)).symm)
    (fun a => by simpa using (hq (q.symm a)).symm)
  rw [← sign_permCongr r]
  have eq : r.permCongr (r.trans q.symm) = (r.symm.trans q : Equiv.Perm s)⁻¹ := by
    ext x; simp
  rw [eq,sign_inv,g]

lemma trans_sign {α β : Type} [Fintype α] [DecidableEq α] (p r q : α ≃ β)
    (u : sign (p.trans r.symm) = 1) (v : sign (r.trans q.symm) = 1) :
    sign (p.trans q.symm) = 1 := by
  have eq : (p.trans q.symm : Equiv.Perm α) =
      (r.trans q.symm : Equiv.Perm α) * (p.trans r.symm : Equiv.Perm α) := by
    ext x; simp
  rw [eq,map_mul,u,v,one_mul]

lemma pinned (b : D.IsBipartiteWith s t) (reg : ∀ v, (D.neighborSet v).ncard = 3)
    (hn : n % 4 = 2) (tf : TwoFactorHamiltonian D) (x : t)
    (same : ∀ r q : s ≃ t, (∀ a, D.Adj a.val (r a).val) →
      (∀ a, D.Adj a.val (q a).val) → r.symm x = q.symm x → sign (r.trans q.symm) = 1) :
    Flat D s t := by
  intro r q hr hq
  by_cases eq : r.symm x = q.symm x
  · exact same r q hr hq eq
  obtain ⟨L,sub,bl,rl,edges⟩ := remove_pair b reg hr
  have e : L.Adj (q.symm x).val x.val := by
    apply (edges _ _).mpr
    exact ⟨by simpa using hq (q.symm x),fun h => eq (by apply r.injective; rw [r.apply_symm_apply,h])⟩
  obtain ⟨p,hp,atx⟩ := through_edge bl rl _ _ e
  have odd : Fintype.card s % 2 = 1 := by
    have := (b.card_eq_of_regular (by decide : 1 ≤ 3) reg).2
    rw [show Fintype.card s = s.toFinset.card by simp]; omega
  have subp (a) := sub (hp a)
  exact trans_sign r p q
    (positive b (b.univ_eq_union_of_pos_degree (by decide : 1 ≤ 3) reg) tf odd hr subp
      (fun a => ((edges _ _).mp (hp a)).2))
    (same p q subp hq (by apply p.injective; rw [p.apply_symm_apply,atx]))

lemma Flat.localize {α β : Type} [Fintype α] [DecidableEq α]
    (h : Flat D s t) (p : s ≃ t) (hp : ∀ u, D.Adj u.val (p u).val)
    (f : α ↪ s) (k : β → t) (inj : Function.Injective k)
    (pre : ∀ v, p.symm (k v) ∈ Set.range f)
    (r q : α ≃ β)
    (hr : ∀ u, D.Adj (f u).val (k (r u)).val)
    (hq : ∀ u, D.Adj (f u).val (k (q u)).val) :
    sign (r.trans q.symm) = 1 := by
  let back := Equiv.ofInjective f f.injective
  let g : β → α := fun v => back.symm ⟨p.symm (k v),pre v⟩
  have fg (v) : f (g v) = p.symm (k v) :=
    congrArg Subtype.val (back.apply_symm_apply ⟨p.symm (k v),pre v⟩)
  have ig : Function.Injective g := fun u v eq =>
    inj (p.symm.injective (by rw [← fg,← fg,eq]))
  have good (l : α ≃ β) (hl : ∀ u, D.Adj (f u).val (k (l u)).val) :
      ∃ j : s ≃ t, (∀ u, D.Adj u.val (j u).val) ∧ (∀ u, j (f u) = k (l u)) ∧
        ∀ u, u ∉ Set.range f → j u = p u := by
    let a : Equiv.Perm α := Equiv.ofBijective (g ∘ l)
      (Finite.injective_iff_bijective.mp (ig.comp l.injective))
    let j := (a.viaFintypeEmbedding f).trans p
    have inF (u) : j (f u) = k (l u) := by
      change p (a.viaFintypeEmbedding f (f u)) = _
      rw [viaFintypeEmbedding_apply_image]
      change p (f (g (l u))) = _
      rw [fg,p.apply_symm_apply]
    have out (u) (hu : u ∉ Set.range f) : j u = p u :=
      congrArg p (a.viaFintypeEmbedding_apply_notMem_range f hu)
    refine ⟨j,?_,inF,out⟩
    intro u
    by_cases hu : u ∈ Set.range f
    · obtain ⟨v,rfl⟩ := hu
      rw [inF]; exact hl v
    rw [out u hu]; exact hp u
  obtain ⟨l,hl,il,ol⟩ := good r hr
  obtain ⟨j,hj,ij,oj⟩ := good q hq
  have eq : viaFintypeEmbedding (r.trans q.symm) f = l.trans j.symm := by
    apply Equiv.ext
    intro u
    apply j.injective
    rw [Equiv.trans_apply,j.apply_symm_apply]
    by_cases hu : u ∈ Set.range f
    · obtain ⟨v,rfl⟩ := hu
      rw [viaFintypeEmbedding_apply_image,ij,il,Equiv.trans_apply,q.apply_symm_apply]
    rw [viaFintypeEmbedding_apply_notMem_range _ _ hu,oj u hu,ol u hu]
  rw [← viaFintypeEmbedding_sign _ f,eq,h l j hl hj]

end SignCut

namespace SignCut
open SimpleGraph OMA.S_arxiv_2504_12095 HighDegree Classical MaxEdge
variable {n m : ℕ} {D : SimpleGraph (Fin n)} {s t : Set (Fin n)}
    {A : SimpleGraph (Fin m)} {a b : Set (Fin m)} {x : Fin m} {p : Fin n → Fin m}

lemma inherit (part : Side D A x p) (bip : D.IsBipartiteWith s t)
    (reg : ∀ v, (D.neighborSet v).ncard = 3) (flat : Flat D s t)
    (ba : A.IsBipartiteWith a b) (ra : ∀ v, (A.neighborSet v).ncard = 3)
    (ta : TwoFactorHamiltonian A) (hn : m % 4 = 2)
    (xx : x ∈ b) (f : a ↪ s) (pf : ∀ u, p (f u).val = u.val) : Flat A a b := by
  let z : b := ⟨x,xx⟩
  apply pinned ba ra hn ta z
  intro r q hr hq agree
  have off (u : a) : p (f u).val ≠ x := by
    rw [pf]
    exact fun eq => Set.disjoint_left.mp ba.disjoint u.property (eq.symm ▸ xx)
  have pick (v : b) : ∃ w : t, D.Adj (f (r.symm v)).val w.val ∧ p w.val = v.val := by
    have e : A.Adj (p (f (r.symm v)).val) v.val := by
      rw [pf]; simpa using hr (r.symm v)
    obtain ⟨w,ew,hw⟩ := part.lift (off _) v.val e
    exact ⟨⟨w,isBipartiteWith_neighborSet_subset bip (f (r.symm v)).property ew⟩,ew,hw⟩
  choose k adj pk using pick
  have inj : Function.Injective k := fun u v eq =>
    Subtype.ext (by rw [← pk,← pk,eq])
  obtain ⟨l,hl,lz⟩ := through_edge bip reg _ _ (adj z)
  have pre (v) : l.symm (k v) ∈ Set.range f := by
    by_cases h : v = z
    · exact ⟨r.symm z,by rw [h,← lz,l.symm_apply_apply]⟩
    have ne : p (k v).val ≠ x := by rw [pk]; exact fun e => h (Subtype.ext e)
    have e : D.Adj (k v).val (l.symm (k v)).val := by simpa using (hl (l.symm (k v))).symm
    have av := part.send ne e
    rw [pk] at av
    let u : a := ⟨_,isBipartiteWith_neighborSet_subset ba.symm v.property av⟩
    exact ⟨u,Subtype.ext (part.uniq (off u) (pf u))⟩
  refine flat.localize l hl f k inj pre r q (fun u => by simpa using adj (r u)) ?_
  intro u
  by_cases h : q u = z
  · have eq : r.symm (q u) = u := by rw [h,agree,← h,q.symm_apply_apply]
    simpa only [eq] using adj (q u)
  have ne : p (k (q u)).val ≠ x := by rw [pk]; exact fun e => h (Subtype.ext e)
  obtain ⟨w,e,hw⟩ := part.lift (off u) _ (show A.Adj (p (f u).val) (q u).val by rw [pf]; exact hq u)
  rw [part.uniq ne ((pk (q u)).trans hw.symm)]
  exact e

end SignCut

namespace SignCut
open SimpleGraph OMA.S_arxiv_2504_12095 HighDegree Classical MaxEdge
variable {n m : ℕ} {D : SimpleGraph (Fin n)} {s t : Set (Fin n)}
    {A : SimpleGraph (Fin m)} {a b : Set (Fin m)} {x : Fin m} {p : Fin n → Fin m}

lemma locate (part : Side D A x p) (bip : D.IsBipartiteWith s t)
    (reg : ∀ v, (D.neighborSet v).ncard = 3) (flat : Flat D s t)
    (ba : A.IsBipartiteWith a b) (ra : ∀ v, (A.neighborSet v).ncard = 3)
    (ta : TwoFactorHamiltonian A) (hn : m % 4 = 2)
    (xx : x ∈ b) : Flat A a b := by
  let z : b := ⟨x,xx⟩
  let f (u : a) := (part.onto u.val).choose
  have pf (u : a) : p (f u) = u.val := (part.onto u.val).choose_spec
  have off (u : a) : p (f u) ≠ x := by
    rw [pf]
    exact fun eq => Set.disjoint_left.mp ba.disjoint u.property (eq.symm ▸ xx)
  have inj : Function.Injective f := fun u v eq => Subtype.ext (by rw [← pf,← pf,eq])
  obtain ⟨r,hr⟩ := choose_pair ba ra (by decide)
  obtain ⟨L,sl,bl,rl,ed⟩ := remove_pair ba ra hr
  obtain ⟨q,hq⟩ := choose_pair bl rl (by decide)
  have hq' (i) := sl (hq i)
  have diff (i) := ((ed _ _).mp (hq i)).2
  have group {S T : Set (Fin n)} (bd : D.IsBipartiteWith S T)
      (start : f (q.symm z) ∈ S) (i : a) : f i ∈ S := by
    apply transitive_pair ba (ba.univ_eq_union_of_pos_degree (by decide : 1 ≤ 3) ra)
      ta hr hq' diff {j | f j ∈ S} _ (q.symm z) start i
    intro u hu
    by_cases hz : r u = z
    · rw [hz]; exact start
    have ne : (r u).val ≠ x := fun e => hz (Subtype.ext e)
    have incident (v : a) (e : A.Adj v.val (r u).val) :
        ∃ w, D.Adj (f v) w ∧ p w = (r u).val := part.lift (off v) _ (by rw [pf]; exact e)
    obtain ⟨w,ew,hw⟩ := incident u (hr u)
    obtain ⟨v,ev,hv⟩ := incident (q.symm (r u)) (by simpa using hq' (q.symm (r u)))
    have eq : w = v := part.uniq (hw ▸ ne) (hw.trans hv.symm)
    subst v
    exact isBipartiteWith_neighborSet_subset bd.symm
      (isBipartiteWith_neighborSet_subset bd hu ew) ev.symm
  have all : f (q.symm z) ∈ s ∪ t :=
    bip.univ_eq_union_of_pos_degree (by decide : 1 ≤ 3) reg ▸ Set.mem_univ _
  rcases all with h|h
  · exact inherit part bip reg flat ba ra ta hn xx
      ⟨fun i => ⟨_,group bip h i⟩,fun _ _ h => inj (congrArg Subtype.val h)⟩ pf
  · exact inherit part bip.symm reg flat.symm ba ra ta hn xx
      ⟨fun i => ⟨_,group bip.symm h i⟩,fun _ _ h => inj (congrArg Subtype.val h)⟩ pf

def Uniform (D : SimpleGraph (Fin n)) := ∃ s t, D.IsBipartiteWith s t ∧ Flat D s t

lemma descend (part : Side D A x p)
    (reg : ∀ v, (D.neighborSet v).ncard = 3) (u : Uniform D)
    (ba : A.IsBipartite) (ra : ∀ v, (A.neighborSet v).ncard = 3)
    (ta : TwoFactorHamiltonian A) (hn : m % 4 = 2) : Uniform A := by
  obtain ⟨s,t,bip,flat⟩ := u
  obtain ⟨a,b,c⟩ := ba.exists_isBipartiteWith
  have cut : x ∈ a ∪ b := c.univ_eq_union_of_pos_degree (by decide : 1 ≤ 3) ra ▸ Set.mem_univ x
  rcases cut with h|h
  · exact ⟨b,a,c.symm,locate part bip reg flat c.symm ra ta hn h⟩
  · exact ⟨a,b,c,locate part bip reg flat c ra ta hn h⟩

end SignCut

namespace SignCut
open SimpleGraph OMA.S_arxiv_2504_12095 HighDegree Classical MaxEdge

lemma noSquare {n : ℕ} {D : SimpleGraph (Fin n)}
    (reg : ∀ v, (D.neighborSet v).ncard = 3)
    (tf : TwoFactorHamiltonian D) (u : Uniform D)
    (e : D ≃g completeBipartiteGraph (Fin 3) (Fin 3)) : False := by
  obtain ⟨s,t,b,flat⟩ := u
  let x := e.symm (.inl 0)
  let y := e.symm (.inl 1)
  let z := e.symm (.inr 0)
  let v := e.symm (.inr 1)
  have xy : x ≠ y := e.symm.injective.ne (by simp)
  have zv : z ≠ v := e.symm.injective.ne (by simp)
  have xz : D.Adj x z := e.symm.map_adj_iff.mpr (by simp [completeBipartiteGraph])
  have xv : D.Adj x v := e.symm.map_adj_iff.mpr (by simp [completeBipartiteGraph])
  have yz : D.Adj y z := e.symm.map_adj_iff.mpr (by simp [completeBipartiteGraph])
  have yv : D.Adj y v := e.symm.map_adj_iff.mpr (by simp [completeBipartiteGraph])
  have bad {l r : Set (Fin n)} (h : D.IsBipartiteWith l r) (g : Flat D l r)
      (hx : x ∈ l) : False := by
    have hz := isBipartiteWith_neighborSet_subset h hx xz
    have hv := isBipartiteWith_neighborSet_subset h hx xv
    have hy := isBipartiteWith_neighborSet_subset h.symm hz yz.symm
    let a : l := ⟨x,hx⟩
    let w : l := ⟨y,hy⟩
    let c : r := ⟨z,hz⟩
    let d : r := ⟨v,hv⟩
    have aw : a ≠ w := fun eq => xy (congrArg Subtype.val eq)
    have cd : c ≠ d := fun eq => zv (congrArg Subtype.val eq)
    obtain ⟨p,hp,pc,pd⟩ := two_edges h reg (by decide) tf a w c d aw cd xz xv yv
    let q := (Equiv.swap a w).trans p
    have hq (i : l) : D.Adj i.val (q i).val := by
      by_cases ha : i = a
      · rw [ha,show q a = d by simp [q,pd]]; exact xv
      by_cases hw : i = w
      · rw [hw,show q w = c by simp [q,pc]]; exact yz
      simpa [q,Equiv.swap_apply_of_ne_of_ne ha hw] using hp i
    have sign := g q p hq hp
    have eq : q.trans p.symm = Equiv.swap a w := by ext i; simp [q]
    rw [eq,Equiv.Perm.sign_swap aw] at sign
    exact (by decide : (-1 : ℤˣ) ≠ 1) sign
  rcases b.mem_of_adj xz with ⟨hx,_⟩|⟨hx,_⟩
  · exact bad b flat hx
  · exact bad b.symm flat.symm hx

lemma retract {U V W : Type} {T : SimpleGraph U} {D : SimpleGraph W} {A : SimpleGraph V}
    {x : V} {p : U → V} (f : T ≃g D) (s : Side T A x p) : Side D A x (p ∘ f.symm) :=
  sideSwap f.symm.toEquiv (fun _ _ => f.symm.map_adj_iff.symm) s

lemma live {m : ℕ} {G : SimpleGraph (Fin m)} (r : ∀ v, (G.neighborSet v).ncard = 3)
    (v : Fin m) : ∃ w, G.Adj v w := by
  have p : 0 < (G.neighborSet v).ncard := by rw [r]; decide
  rw [Set.ncard_pos] at p
  exact p

theorem restricted {N : ℕ} (splitCut : CutStep.H2) (core : CutStep.Core N) :
    SignStep.Classify N := by
  intro n D le s t _ hn b reg tf signs C base iso build
  suffices all : ∀ (m : ℕ) (G : SimpleGraph (Fin m)), m ≤ N → m % 4 = 2 → G.IsBipartite →
      (∀ v, (G.neighborSet v).ncard = 3) → TwoFactorHamiltonian G → Uniform G → C _ G from
    all n D le hn b.isBipartite reg tf ⟨s,t,b,signs⟩
  intro m
  induction m using Nat.strong_induction_on with
  | h n ih =>
    intro G le hn bip reg tf uniform
    by_cases big : ∀ S : Finset (Fin n), 2 ≤ S.card → S.card + 2 ≤ n → 4 ≤ (∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard)
    · rcases core n G le hn bip reg tf big with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
      · exact (noSquare reg tf uniform f).elim
      · exact iso _ _ _ _ base f.symm
    push Not at big
    obtain ⟨S,hs,ht,hsmall⟩ := big
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    have hex : ∃ b : Fin n, b ∉ S := by
      by_contra! h
      have hh := Finset.eq_univ_of_forall h
      rw [hh, Finset.card_univ, Fintype.card_fin] at ht
      omega
    obtain ⟨b,hb⟩ := hex
    have hc := TourCuts.small_cut G (by decide : 3 ≤ 3) bip reg tf S a b ha hb (by omega)
    obtain ⟨l,r,A,B,hl,hr,ml,mr,ba,bb,ra,rb,ta,tb,x,y,e,⟨f⟩⟩ :=
      splitCut n G hn bip reg tf S hs ht hc.1 hc.2
    have L := starLeft e (live rb y)
    have R := sideSwap (Equiv.sumComm _ _) (switch e) (starLeft e.symm (live ra x))
    have ua := descend (retract f L) reg uniform ba ra ta ml
    have ub := descend (retract f R) reg uniform bb rb tb mr
    exact iso _ _ _ _ (build _ _ A B x y e (ih l hl A (le_trans hl.le le) ml ba ra ta ua)
      (ih r hr B (le_trans hr.le le) mr bb rb tb ub)) f
end SignCut

section SplitProof

-- Credit: @ArneDeutsch
/-!
Decomposition at a nontrivial three-edge cut, following the matching
argument of Gorsky, Johanni and Wiederrecht, Lemma 2.5
(https://arxiv.org/abs/2408.08128).

Contract the opposite shore to a marker. A factor at the marker chooses
two ports. Match them by a factor in the original graph and replace just
the inside of the shore. Connectivity descends by projecting walks.
Finally undo the two contractions by pairing the markers' neighbors.

The matching and parity arguments use the Lean proof by @bigdegenenergy
https://github.com/lefttosolve2/open-math-agents/blob/5e36384ee107d24c3721165d207e6a753dc0fbdf/proofs/arxiv-2504.12095.R1.H1.lean
-/

namespace CapCut
open SimpleGraph OMA.S_arxiv_2504_12095 Classical
open OMA.R_arxiv_2504_12095_R1 (ncard_neighborSet_eq_degree)
variable {n l r : ℕ} {S T : Finset (Fin n)} {G F : SimpleGraph (Fin n)}

noncomputable def between (G : SimpleGraph (Fin n)) (S T : Finset (Fin n)) : ℕ :=
  ∑ x ∈ S, (G.neighborSet x ∩ (T : Set (Fin n))).ncard

noncomputable def cut (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : ℕ :=
  ∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard

lemma between_sum (G : SimpleGraph (Fin n)) (S T : Finset (Fin n)) :
    between G S T = ∑ x ∈ S, ∑ y ∈ T, if G.Adj x y then 1 else 0 := by
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.card_filter, ← Set.ncard_coe_finset]
  congr 1
  ext y
  simp [and_comm]

lemma between_swap (G : SimpleGraph (Fin n)) (S T : Finset (Fin n)) :
    between G S T = between G T S := by
  rw [between_sum, between_sum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    if_congr (G.adj_comm y x) rfl rfl

lemma cut_eq (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    cut G S = between G S Sᶜ := by
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.coe_compl]; rfl

lemma flip (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : cut G Sᶜ = cut G S := by
  rw [cut_eq, cut_eq, compl_compl, between_swap]

lemma parts (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x : Fin n) :
    (G.neighborSet x \ (S : Set (Fin n))).ncard +
    (G.neighborSet x ∩ (S : Set (Fin n))).ncard = (G.neighborSet x).ncard := by
  rw [← Set.ncard_union_eq Set.disjoint_sdiff_inter, Set.sdiff_union_inter]

lemma degree_sum (reg : ∀ x, (G.neighborSet x).ncard = 3) (S : Finset (Fin n)) :
    cut G S + between G S S = S.card * 3 := by
  unfold cut between
  rw [← Finset.sum_add_distrib]
  simp_rw [parts, reg]
  simp

/-- If two cut edges meet at x, moving x to the other shore gives a
nonempty proper cut of size at most two, contradicting the cut bound. -/
lemma unique_out (bip : G.IsBipartite) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (tf : TwoFactorHamiltonian G) (sz : 2 ≤ S.card) (hc : cut G S = 3) {x : Fin n}
    (hx : x ∈ S) : (G.neighborSet x \ (S : Set (Fin n))).ncard ≤ 1 := by
  let D := S.erase x
  have ds : D.card + 1 = S.card := Finset.card_erase_add_one hx
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < D.card by omega)
  have nx : x ∉ D := Finset.notMem_erase _ _
  have low : 3 ≤ cut G D := by
    by_contra! h
    exact (ne_of_lt h) (TourCuts.small_cut G (le_refl 3) bip reg tf D a x ha nx h.le).1
  have expand (T : Finset (Fin n)) :
      between G S T = between G D T + (G.neighborSet x ∩ (T : Set (Fin n))).ncard :=
    (Finset.sum_erase_add S _ hx).symm
  have ex : G.neighborSet x ∩ (D : Set (Fin n)) = G.neighborSet x ∩ (S : Set (Fin n)) := by
    ext y
    simp only [Set.mem_inter_iff, Finset.mem_coe, D, Finset.mem_erase, mem_neighborSet]
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,h.1.ne.symm,h.2⟩⟩
  have h := degree_sum reg S
  rw [expand S, between_swap G D S, expand D, ex] at h
  have := degree_sum reg D
  have p := parts G S x
  rw [reg] at p
  omega

def ports (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Set (Fin n) :=
  {x | x ∈ S ∧ ∃ y, y ∉ S ∧ G.Adj x y}

lemma ports_card (hu : ∀ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard ≤ 1) :
    (ports G S).ncard = cut G S := by
  have he : ports G S = ↑(S.filter fun x => ∃ y, y ∉ S ∧ G.Adj x y) := by
    ext; simp [ports]
  rw [he, Set.ncard_coe_finset, Finset.card_filter, cut]
  refine Finset.sum_congr rfl fun x hx => ?_
  have h := hu x hx
  have pos : 0 < (G.neighborSet x \ (S : Set (Fin n))).ncard ↔ ∃ y, y ∉ S ∧ G.Adj x y := by
    rw [Set.ncard_pos]
    exact ⟨fun ⟨y,e,b⟩ => ⟨y,b,e⟩, fun ⟨y,b,e⟩ => ⟨y,e,b⟩⟩
  split
  · next hp => have := pos.mpr hp; omega
  · next hp => have := mt pos.mp hp; omega

/-- The marker is the image of the whole complement of the shore. -/
structure Side (S : Finset (Fin n)) (l : ℕ) where
  q : Fin n → Fin l
  p : Fin l
  out : ∀ x, q x = p ↔ x ∉ S
  inj : ∀ {x y}, x ∈ S → q x = q y → x = y
  cover : ∀ z, z ≠ p → ∃ x ∈ S, q x = z

noncomputable def side (S : Finset (Fin n)) : Side S (S.card + 1) := by
  let e : Option S ≃ Fin (S.card + 1) := Fintype.equivFinOfCardEq (by simp)
  let f := fun x : Fin n => if h : x ∈ S then some (⟨x,h⟩ : S) else none
  refine ⟨fun x => e (f x), e none, ?_, ?_, ?_⟩
  · intro x
    by_cases h : x ∈ S <;> simp [f,h]
  · intro x y hx eq
    have := e.injective eq
    by_cases hy : y ∈ S <;> simp [f,hx,hy] at this
    exact this
  · intro z hz
    obtain ⟨_|⟨x,hx⟩,rfl⟩ := e.surjective z
    · exact (hz rfl).elim
    · exact ⟨x,hx,by simp [f,hx]⟩

namespace Side
variable (a : Side S l)

lemma ne {x} (hx : x ∈ S) : a.q x ≠ a.p := fun h => (a.out x).mp h hx

def graph (G : SimpleGraph (Fin n)) : SimpleGraph (Fin l) where
  Adj z w := z ≠ w ∧ ∃ x y, (x ∈ S ∨ y ∈ S) ∧ (G.Adj x y ∧ a.q x = z ∧ a.q y = w)
  symm := by
    constructor
    rintro z w ⟨h,x,y,hx,e,rfl,rfl⟩
    exact ⟨h.symm,y,x,hx.symm,e.symm,rfl,rfl⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma push {x y} (hx : x ∈ S) (e : G.Adj x y) : (a.graph G).Adj (a.q x) (a.q y) :=
  ⟨fun h => e.ne (a.inj hx h), x, y, Or.inl hx, e, rfl, rfl⟩

lemma lift_adj {x z} (hx : x ∈ S) (e : (a.graph G).Adj (a.q x) z) :
    ∃ y, G.Adj x y ∧ a.q y = z := by
  obtain ⟨_,u,y,_,g,h,k⟩ := e
  obtain rfl := a.inj hx h.symm
  exact ⟨y,g,k⟩

lemma inside {x y} (hx : x ∈ S) (hy : y ∈ S) :
    (a.graph G).Adj (a.q x) (a.q y) ↔ G.Adj x y := by
  refine ⟨fun h => ?_, a.push hx⟩
  obtain ⟨z,e,hz⟩ := a.lift_adj hx h
  obtain rfl := a.inj hy hz.symm
  exact e

lemma marker (G : SimpleGraph (Fin n)) :
    (a.graph G).neighborSet a.p = a.q '' ports G S := by
  ext z
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := a.cover z (show (a.graph G).Adj a.p z from h).ne.symm
    obtain ⟨y,e,hy⟩ := a.lift_adj hx (Adj.symm h)
    exact ⟨x,⟨hx,y,(a.out y).mp hy,e⟩,rfl⟩
  · rintro ⟨x,⟨hx,y,hy,e⟩,rfl⟩
    have h := a.push hx e
    rw [(a.out y).mpr hy] at h
    exact h.symm

lemma marker_card (hu : ∀ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard ≤ 1) :
    ((a.graph G).neighborSet a.p).ncard = cut G S := by
  rw [a.marker, Set.InjOn.ncard_image, ports_card hu]
  exact fun _ hx _ _ eq => a.inj hx.1 eq

lemma local_inj {x} (hu : (G.neighborSet x \ (S : Set (Fin n))).ncard ≤ 1) :
    Set.InjOn a.q (G.neighborSet x) := by
  intro y hy z hz eq
  by_cases h : y ∈ S
  · exact a.inj h eq
  · exact (Set.ncard_le_one (Set.toFinite _)).mp hu y ⟨hy,h⟩ z ⟨hz,(a.out z).mp (eq.symm.trans ((a.out y).mpr h))⟩

lemma degree {d : ℕ} (hu : ∀ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard ≤ 1)
    (reg : ∀ x, (G.neighborSet x).ncard = d) (hc : cut G S = d) :
    ∀ z, ((a.graph G).neighborSet z).ncard = d := by
  intro z
  by_cases h : z = a.p
  · subst z; exact (a.marker_card hu).trans hc
  obtain ⟨x,hx,rfl⟩ := a.cover z h
  have he : (a.graph G).neighborSet (a.q x) = a.q '' G.neighborSet x := by
    ext w
    exact ⟨fun e => a.lift_adj hx e, by rintro ⟨y,g,rfl⟩; exact a.push hx g⟩
  rw [he, Set.InjOn.ncard_image (a.local_inj (hu x hx)), reg]

lemma mono (sub : F ≤ G) : a.graph F ≤ a.graph G := by
  rintro z w ⟨h,x,y,hx,e,h1,h2⟩
  exact ⟨h,x,y,hx,sub e,h1,h2⟩
end Side

/-- Count the internal edges once from each color. The two numbers of
outgoing edges differ by a multiple of three and add up to three. -/
lemma same_color (c : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (hc : cut G S = 3) {x y} (hx : x ∈ ports G S) (hy : y ∈ ports G S) :
    c x = c y := by
  by_contra h
  let f (z : Fin n) := (G.neighborSet z \ (S : Set (Fin n))).ncard
  let P := fun z => c z = c x
  let A := S.filter P
  let B := S.filter fun z => ¬ P z
  have bal (U V : Finset (Fin n))
      (sub : ∀ z ∈ U, ∀ w, G.Adj z w → (w ∈ S ↔ w ∈ V)) :
      U.sum f + between G U V = U.card * 3 := by
    unfold between
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _z ∈ U, 3 := by
        refine Finset.sum_congr rfl fun z hz => ?_
        have eq : G.neighborSet z ∩ (V : Set (Fin n)) =
            G.neighborSet z ∩ (S : Set (Fin n)) := by
          ext w
          exact and_congr_right fun e => (sub z hz w e).symm
        rw [eq]
        exact (parts G S z).trans (reg z)
      _ = _ := by simp
  have ha := bal A B (by
    intro z hz w e
    have ez : c z = c x := (Finset.mem_filter.mp hz).2
    have ew : ¬ P w := fun hw => c.valid e (ez.trans (Eq.symm hw))
    simp [B,ew])
  have hb := bal B A (by
    intro z hz w e
    have ez : c z ≠ c x := (Finset.mem_filter.mp hz).2
    have ew : P w := by
      unfold P
      have := c.valid e
      omega
    simp [A,ew])
  rw [between_swap] at hb
  have tot : A.sum f + B.sum f = 3 :=
    (Finset.sum_filter_add_sum_filter_not S P f).trans hc
  have pos (U : Finset (Fin n)) (z) (hz : z ∈ ports G S) (hm : z ∈ U) :
      0 < U.sum f := by
    obtain ⟨_,w,hw,e⟩ := hz
    have hf : 0 < f z := by
      unfold f
      rw [Set.ncard_pos]
      exact ⟨w,e,hw⟩
    exact hf.trans_le (Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hm)
  have := pos A x hx (Finset.mem_filter.mpr ⟨hx.1,rfl⟩)
  have := pos B y hy (Finset.mem_filter.mpr ⟨hy.1,Ne.symm h⟩)
  omega

lemma Side.bipartite (a : Side S l) (bip : G.IsBipartite)
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (hc : cut G S = 3)
    (port : (ports G S).Nonempty) : (a.graph G).IsBipartite := by
  obtain ⟨c⟩ := bip
  obtain ⟨v,hv⟩ := port
  let col := fun z => if h : z = a.p then (1 - c v : Fin 2)
    else c (a.cover z h).choose
  have inside {x} (hx : x ∈ S) : col (a.q x) = c x := by
    simp only [col, dif_neg (a.ne hx)]
    exact congrArg c (a.inj hx (a.cover _ (a.ne hx)).choose_spec.2.symm).symm
  have good {x y} (hx : x ∈ S) (e : G.Adj x y) : col (a.q x) ≠ col (a.q y) := by
    rw [inside hx]
    by_cases hy : y ∈ S
    · rw [inside hy]; exact c.valid e
    rw [(a.out y).mpr hy, same_color c reg hc (x := x) ⟨hx,y,hy,e⟩ hv]
    simp only [col, dif_pos rfl]
    generalize c v = d
    fin_cases d <;> decide
  refine ⟨Coloring.mk col ?_⟩
  rintro z w ⟨_,x,y,h,e,rfl,rfl⟩
  exact h.elim (fun hx => good hx e) (fun hy => (good hy e.symm).symm)

end CapCut

namespace CapCut
-- Parity proof adapted from @bigdegenenergy as credited above.
open Classical in
noncomputable def matchingEquiv {n : ℕ} {G : SimpleGraph (Fin n)}
    {s t : Set (Fin n)} (hbip : G.IsBipartiteWith s t)
    {P : SimpleGraph (Fin n)} (hPG : P ≤ G) (hP : ∀ v, ∃! w, P.Adj v w) :
    {x : Fin n // x ∈ s} ≃ {y : Fin n // y ∈ t} where
  toFun x :=
    let w := Classical.choose (hP x.1)
    have hw : P.Adj x.1 w := (Classical.choose_spec (hP x.1)).1
    have hwt : w ∈ t := by
      rcases hbip.mem_of_adj (hPG hw) with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h (Set.disjoint_left.mp hbip.disjoint x.2)
    ⟨w, hwt⟩
  invFun y :=
    let v := Classical.choose (hP y.1)
    have hv : P.Adj y.1 v := (Classical.choose_spec (hP y.1)).1
    have hvs : v ∈ s := by
      rcases hbip.mem_of_adj (hPG hv) with ⟨h, _⟩ | ⟨_, h⟩
      · exact absurd h (Set.disjoint_right.mp hbip.disjoint y.2)
      · exact h
    ⟨v, hvs⟩
  left_inv x := by
    apply Subtype.ext
    set w := Classical.choose (hP x.1)
    have hw : P.Adj x.1 w := (Classical.choose_spec (hP x.1)).1
    exact ((Classical.choose_spec (hP w)).2 x.1 hw.symm).symm
  right_inv y := by
    apply Subtype.ext
    set v := Classical.choose (hP y.1)
    have hv : P.Adj y.1 v := (Classical.choose_spec (hP y.1)).1
    exact ((Classical.choose_spec (hP v)).2 y.1 hv.symm).symm

lemma matchingEquiv_adj {n : ℕ} {G : SimpleGraph (Fin n)}
    {s t : Set (Fin n)} (hbip : G.IsBipartiteWith s t)
    {P : SimpleGraph (Fin n)} (hPG : P ≤ G) (hP : ∀ v, ∃! w, P.Adj v w)
    (x : {x : Fin n // x ∈ s}) :
    P.Adj x.1 (matchingEquiv hbip hPG hP x).1 :=
  (Classical.choose_spec (hP x.1)).1

lemma matchingEquiv_eq_iff {n : ℕ} {G : SimpleGraph (Fin n)}
    {s t : Set (Fin n)} (hbip : G.IsBipartiteWith s t)
    {P : SimpleGraph (Fin n)} (hPG : P ≤ G) (hP : ∀ v, ∃! w, P.Adj v w)
    (x : {x : Fin n // x ∈ s}) (y : {y : Fin n // y ∈ t}) :
    matchingEquiv hbip hPG hP x = y ↔ P.Adj x.1 y.1 := by
  constructor
  · rintro rfl
    exact matchingEquiv_adj hbip hPG hP x
  · intro hxy
    apply Subtype.ext
    have hadj := matchingEquiv_adj hbip hPG hP x
    exact (hP x.1).unique hadj hxy

open Classical in
lemma perm_sign_neg_one_of_connected {n : ℕ}
    {G P₁ P₂ : SimpleGraph (Fin n)} {s t : Set (Fin n)}
    (hbip : G.IsBipartiteWith s t)
    (hP₁G : P₁ ≤ G) (hP₂G : P₂ ≤ G)
    (hP₁ : ∀ v, ∃! w, P₁.Adj v w) (hP₂ : ∀ v, ∃! w, P₂.Adj v w)
    (hdisj : ∀ u v, ¬ (P₁.Adj u v ∧ P₂.Adj u v))
    (hconn : (P₁ ⊔ P₂).Connected)
    (heven : Even (Fintype.card {x : Fin n // x ∈ s})) :
    let f₁ := matchingEquiv hbip hP₁G hP₁
    let f₂ := matchingEquiv hbip hP₂G hP₂
    let τ : Equiv.Perm {x : Fin n // x ∈ s} := f₁.trans f₂.symm
    Equiv.Perm.sign τ = -1 := by
  intro f₁ f₂ τ
  have hno_fix : ∀ x : {x : Fin n // x ∈ s}, τ x ≠ x := by
    intro x hfix
    have hfx : f₁ x = f₂ x := by
      have := congrArg f₂ hfix
      simpa [τ] using this
    have hadj₁ : P₁.Adj x.1 (f₁ x).1 := matchingEquiv_adj hbip hP₁G hP₁ x
    have hadj₂ : P₂.Adj x.1 (f₂ x).1 := matchingEquiv_adj hbip hP₂G hP₂ x
    exact hdisj x.1 (f₁ x).1 ⟨hadj₁, hfx ▸ hadj₂⟩
  obtain ⟨v₀⟩ := hconn.nonempty
  have hs_ne : Nonempty {x : Fin n // x ∈ s} := by
    obtain ⟨w, hw, _⟩ := hP₁ v₀
    rcases hbip.mem_of_adj (hP₁G hw) with ⟨hvs, _⟩ | ⟨_, hws⟩
    · exact ⟨⟨v₀, hvs⟩⟩
    · exact ⟨⟨w, hws⟩⟩
  obtain ⟨x₀⟩ := hs_ne
  set A : Set {x : Fin n // x ∈ s} := {x | τ.SameCycle x₀ x}
  set B : Set {y : Fin n // y ∈ t} := f₁ '' A
  set C : Set (Fin n) := (Subtype.val '' A) ∪ (Subtype.val '' B)
  have hx₀_C : x₀.1 ∈ C := Or.inl ⟨x₀, Equiv.Perm.SameCycle.refl _ _, rfl⟩
  have hclosed : ∀ u v : Fin n, u ∈ C → (P₁ ⊔ P₂).Adj u v → v ∈ C := by
    intro u v hu hadj
    rcases hu with ⟨x, hxA, rfl⟩ | ⟨y, ⟨x, hxA, rfl⟩, rfl⟩
    · rcases hadj with h1 | h2
      · have hvt : v ∈ t := by
          rcases hbip.mem_of_adj (hP₁G h1) with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · exact absurd h (Set.disjoint_left.mp hbip.disjoint x.2)
        have hfx : f₁ x = ⟨v, hvt⟩ := (matchingEquiv_eq_iff hbip hP₁G hP₁ x ⟨v, hvt⟩).mpr h1
        exact Or.inr ⟨⟨v, hvt⟩, ⟨x, hxA, hfx⟩, rfl⟩
      · have hvt : v ∈ t := by
          rcases hbip.mem_of_adj (hP₂G h2) with ⟨_, h⟩ | ⟨h, _⟩
          · exact h
          · exact absurd h (Set.disjoint_left.mp hbip.disjoint x.2)
        have hfx : f₂ x = ⟨v, hvt⟩ := (matchingEquiv_eq_iff hbip hP₂G hP₂ x ⟨v, hvt⟩).mpr h2
        have hinv_eq : f₁ (τ⁻¹ x) = ⟨v, hvt⟩ := by
          have : τ⁻¹ x = f₁.symm (f₂ x) := rfl
          rw [this, Equiv.apply_symm_apply, hfx]
        have hx'_A : τ⁻¹ x ∈ A := by
          have hsc : τ.SameCycle x (τ⁻¹ x) := ⟨-1, by simp⟩
          exact hxA.trans hsc
        exact Or.inr ⟨⟨v, hvt⟩, ⟨τ⁻¹ x, hx'_A, hinv_eq⟩, rfl⟩
    · rcases hadj with h1 | h2
      · have hvs : v ∈ s := by
          rcases hbip.mem_of_adj (hP₁G h1) with ⟨h, _⟩ | ⟨_, h⟩
          · exact absurd h (Set.disjoint_right.mp hbip.disjoint (f₁ x).2)
          · exact h
        have hfx : f₁ ⟨v, hvs⟩ = f₁ x :=
          (matchingEquiv_eq_iff hbip hP₁G hP₁ ⟨v, hvs⟩ (f₁ x)).mpr h1.symm
        have hvx : (⟨v, hvs⟩ : {x : Fin n // x ∈ s}) = x := f₁.injective hfx
        exact Or.inl ⟨⟨v, hvs⟩, hvx ▸ hxA, rfl⟩
      · have hvs : v ∈ s := by
          rcases hbip.mem_of_adj (hP₂G h2) with ⟨h, _⟩ | ⟨_, h⟩
          · exact absurd h (Set.disjoint_right.mp hbip.disjoint (f₁ x).2)
          · exact h
        have hfx : f₂ ⟨v, hvs⟩ = f₁ x :=
          (matchingEquiv_eq_iff hbip hP₂G hP₂ ⟨v, hvs⟩ (f₁ x)).mpr h2.symm
        have hv_eq : (⟨v, hvs⟩ : {x : Fin n // x ∈ s}) = τ x := by
          have := congrArg f₂.symm hfx
          simpa [τ] using this
        have hτx_A : τ x ∈ A := by
          have hsc : τ.SameCycle x (τ x) := ⟨1, by simp⟩
          exact hxA.trans hsc
        exact Or.inl ⟨⟨v, hvs⟩, hv_eq ▸ hτx_A, rfl⟩
  have hall_C : ∀ u : Fin n, u ∈ C := by
    intro u
    obtain ⟨w⟩ := hconn x₀.1 u
    have hwalk : ∀ {a b : Fin n} (p : (P₁ ⊔ P₂).Walk a b), a ∈ C → b ∈ C := by
      intro a b p ha
      induction p with
      | nil => exact ha
      | cons hadj _ ih => exact ih (hclosed _ _ ha hadj)
    exact hwalk w hx₀_C
  have hsame : ∀ y : {x : Fin n // x ∈ s}, τ.SameCycle x₀ y := by
    intro y
    rcases hall_C y.1 with ⟨x, hxA, hxy⟩ | ⟨z, _, hzy⟩
    · have : y = x := Subtype.ext hxy.symm
      exact this ▸ hxA
    · exact absurd (hzy ▸ z.2) (Set.disjoint_left.mp hbip.disjoint y.2)
  have hcyc : τ.IsCycle := by
    rw [Equiv.Perm.isCycle_iff_sameCycle (hno_fix x₀)]
    intro y
    exact ⟨fun _ => hno_fix y, fun _ => hsame y⟩
  have hsupp : τ.support = Finset.univ := by
    ext y
    simp [Equiv.Perm.mem_support, hno_fix y]
  rw [Equiv.Perm.IsCycle.sign hcyc, hsupp, Finset.card_univ]
  obtain ⟨r, hr⟩ := heven
  rw [hr, ← two_mul, pow_mul]
  simp

lemma three {n k : ℕ} {G : SimpleGraph (Fin n)} {s t : Set (Fin n)}
    (hbip : G.IsBipartiteWith s t) (hk3 : 3 ≤ k)
    (hreg : ∀ v, (G.neighborSet v).ncard = k) :
    ∃ P₁ P₂ P₃ : SimpleGraph (Fin n), P₁ ≤ G ∧ P₂ ≤ G ∧ P₃ ≤ G ∧
      (∀ v, ∃! w, P₁.Adj v w) ∧ (∀ v, ∃! w, P₂.Adj v w) ∧ (∀ v, ∃! w, P₃.Adj v w) ∧
      (∀ u v, ¬ (P₁.Adj u v ∧ P₂.Adj u v)) ∧ (∀ u v, ¬ (P₂.Adj u v ∧ P₃.Adj u v)) ∧
      (∀ u v, ¬ (P₁.Adj u v ∧ P₃.Adj u v)) := by
  classical
  have hk1 : 1 ≤ k := by omega
  obtain ⟨M₁, hM₁⟩ := exists_perfectMatching_of_regular_bipartite hbip hk1 hreg
  have hdel₁ := delete_matching_regular M₁ hM₁ hreg
  set G₁ : SimpleGraph (Fin n) :=
    { Adj := fun u v => G.Adj u v ∧ ¬ M₁.Adj u v
      symm := ⟨fun _ _ h => ⟨h.1.symm, fun hm => h.2 hm.symm⟩⟩
      loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩ }
  have hG₁G : G₁ ≤ G := hdel₁.1
  have hG₁reg : ∀ v, (G₁.neighborSet v).ncard = k - 1 := hdel₁.2.1
  have hdisj₁ : ∀ u v, ¬ (M₁.Adj u v ∧ G₁.Adj u v) := hdel₁.2.2
  have hG₁bip : G₁.IsBipartiteWith s t :=
    ⟨hbip.disjoint, fun _ _ hadj => hbip.mem_of_adj (hG₁G hadj)⟩
  obtain ⟨M₂, hM₂⟩ := exists_perfectMatching_of_regular_bipartite hG₁bip (by omega) hG₁reg
  have hdel₂ := delete_matching_regular M₂ hM₂ hG₁reg
  set G₂ : SimpleGraph (Fin n) :=
    { Adj := fun u v => G₁.Adj u v ∧ ¬ M₂.Adj u v
      symm := ⟨fun _ _ h => ⟨h.1.symm, fun hm => h.2 hm.symm⟩⟩
      loopless := ⟨fun _ h => G₁.loopless.irrefl _ h.1⟩ }
  have hG₂G₁ : G₂ ≤ G₁ := hdel₂.1
  have hG₂reg : ∀ v, (G₂.neighborSet v).ncard = k - 2 := hdel₂.2.1
  have hdisj₂ : ∀ u v, ¬ (M₂.Adj u v ∧ G₂.Adj u v) := hdel₂.2.2
  have hG₂bip : G₂.IsBipartiteWith s t :=
    ⟨hbip.disjoint, fun _ _ hadj => hG₁bip.mem_of_adj (hG₂G₁ hadj)⟩
  obtain ⟨M₃, hM₃⟩ := exists_perfectMatching_of_regular_bipartite hG₂bip (by omega) hG₂reg
  let P₁ := M₁.spanningCoe
  let P₂ := M₂.spanningCoe
  let P₃ := M₃.spanningCoe
  have hP₁G : P₁ ≤ G := fun _ _ h => M₁.adj_sub h
  have hP₂G : P₂ ≤ G := fun _ _ h => hG₁G (M₂.adj_sub h)
  have hP₃G : P₃ ≤ G := fun _ _ h => hG₁G (hG₂G₁ (M₃.adj_sub h))
  have hP₁ : ∀ v, ∃! w, P₁.Adj v w :=
    (SimpleGraph.Subgraph.isPerfectMatching_iff).mp hM₁
  have hP₂ : ∀ v, ∃! w, P₂.Adj v w :=
    (SimpleGraph.Subgraph.isPerfectMatching_iff).mp hM₂
  have hP₃ : ∀ v, ∃! w, P₃.Adj v w :=
    (SimpleGraph.Subgraph.isPerfectMatching_iff).mp hM₃
  have hd₁₂ : ∀ u v, ¬ (P₁.Adj u v ∧ P₂.Adj u v) :=
    fun u v ⟨h1, h2⟩ => hdisj₁ u v ⟨h1, M₂.adj_sub h2⟩
  have hd₂₃ : ∀ u v, ¬ (P₂.Adj u v ∧ P₃.Adj u v) :=
    fun u v ⟨h2, h3⟩ => hdisj₂ u v ⟨h2, M₃.adj_sub h3⟩
  have hd₁₃ : ∀ u v, ¬ (P₁.Adj u v ∧ P₃.Adj u v) :=
    fun u v ⟨h1, h3⟩ => hdisj₁ u v ⟨h1, hG₂G₁ (M₃.adj_sub h3)⟩
  exact ⟨P₁,P₂,P₃,hP₁G,hP₂G,hP₃G,hP₁,hP₂,hP₃,hd₁₂,hd₂₃,hd₁₃⟩

/-- At most one of three disjoint perfect matchings uses the specified
edge. The union of the other two is the desired factor. -/
lemma avoid {n : ℕ} {G : SimpleGraph (Fin n)} (bip : G.IsBipartite)
    (hreg : ∀ v, (G.neighborSet v).ncard = 3) (x y : Fin n) :
    ∃ F : SimpleGraph (Fin n), F ≤ G ∧ (∀ v, (F.neighborSet v).ncard = 2) ∧ ¬ F.Adj x y := by
  classical
  obtain ⟨s,t,hbip⟩ := bip.exists_isBipartiteWith
  obtain ⟨P,Q,R,hP,hQ,hR,p,q,r,pq,qr,pr⟩ := three hbip (le_refl 3) hreg
  have pair {A B : SimpleGraph (Fin n)} (m : ∀ v, ∃! w, A.Adj v w)
      (k : ∀ v, ∃! w, B.Adj v w) (d : ∀ u v, ¬ (A.Adj u v ∧ B.Adj u v)) :
      ∀ v, ((A ⊔ B).neighborSet v).ncard = 2 := by
    intro v
    rw [OMA.R_arxiv_2504_12095_R1.ncard_neighborSet_eq_degree]
    exact sup_matchings_isRegularOfDegree_two m k d v
  by_cases a : P.Adj x y
  · exact ⟨Q ⊔ R,sup_le hQ hR,pair q r qr,fun e =>
      Or.elim e (fun b => pq x y ⟨a,b⟩) (fun b => pr x y ⟨a,b⟩)⟩
  by_cases b : Q.Adj x y
  · exact ⟨P ⊔ R,sup_le hP hR,pair p r pr,fun e =>
      Or.elim e a (fun c => qr x y ⟨b,c⟩)⟩
  exact ⟨P ⊔ Q,sup_le hP hQ,pair p q pq,fun e => Or.elim e a b⟩

lemma parity : OMA.R_arxiv_2504_12095_R1.H1 := by
  classical
  intro n k G hmod hk3 hbip_ex hreg hTFH
  obtain ⟨s, t, hbip⟩ := hbip_ex.exists_isBipartiteWith
  have hk1 : 1 ≤ k := by omega
  have hcard_st := hbip.card_eq_of_regular hk1 hreg
  have heven_s : Even (Fintype.card {x : Fin n // x ∈ s}) := by
    have hcard_eq : Fintype.card {x : Fin n // x ∈ s} = s.toFinset.card := by
      simp
    rw [hcard_eq]
    have h2 : n = 2 * s.toFinset.card := hcard_st.2
    have hne_mod : s.toFinset.card % 2 = 0 := by omega
    exact Nat.even_iff.mpr hne_mod
  obtain ⟨P₁,P₂,P₃,hP₁G,hP₂G,hP₃G,hP₁,hP₂,hP₃,hd₁₂,hd₂₃,hd₁₃⟩ := three hbip hk3 hreg
  have hconn₁₂ : (P₁ ⊔ P₂).Connected :=
    hTFH.2 (P₁ ⊔ P₂) (sup_le hP₁G hP₂G) (by convert sup_matchings_isRegularOfDegree_two hP₁ hP₂ hd₁₂)
  have hconn₂₃ : (P₂ ⊔ P₃).Connected :=
    hTFH.2 (P₂ ⊔ P₃) (sup_le hP₂G hP₃G) (by convert sup_matchings_isRegularOfDegree_two hP₂ hP₃ hd₂₃)
  have hconn₁₃ : (P₁ ⊔ P₃).Connected :=
    hTFH.2 (P₁ ⊔ P₃) (sup_le hP₁G hP₃G) (by convert sup_matchings_isRegularOfDegree_two hP₁ hP₃ hd₁₃)
  have hs₁₂ := perm_sign_neg_one_of_connected hbip hP₁G hP₂G hP₁ hP₂ hd₁₂ hconn₁₂ heven_s
  have hs₂₃ := perm_sign_neg_one_of_connected hbip hP₂G hP₃G hP₂ hP₃ hd₂₃ hconn₂₃ heven_s
  have hs₁₃ := perm_sign_neg_one_of_connected hbip hP₁G hP₃G hP₁ hP₃ hd₁₃ hconn₁₃ heven_s
  dsimp only at hs₁₂ hs₂₃ hs₁₃
  set f₁ := matchingEquiv hbip hP₁G hP₁
  set f₂ := matchingEquiv hbip hP₂G hP₂
  set f₃ := matchingEquiv hbip hP₃G hP₃
  have hmul_perm : (f₂.trans f₃.symm : Equiv.Perm {x : Fin n // x ∈ s}) *
      (f₁.trans f₂.symm : Equiv.Perm {x : Fin n // x ∈ s}) =
      (f₁.trans f₃.symm : Equiv.Perm {x : Fin n // x ∈ s}) := by
    ext x
    simp [Equiv.Perm.mul_apply]
  have hcontr : (-1 : ℤˣ) = 1 := by
    calc
      (-1 : ℤˣ) = Equiv.Perm.sign (f₁.trans f₃.symm : Equiv.Perm {x : Fin n // x ∈ s}) :=
        hs₁₃.symm
      _ = Equiv.Perm.sign ((f₂.trans f₃.symm : Equiv.Perm {x : Fin n // x ∈ s}) *
            (f₁.trans f₂.symm : Equiv.Perm {x : Fin n // x ∈ s})) := by rw [hmul_perm]
      _ = Equiv.Perm.sign (f₂.trans f₃.symm : Equiv.Perm {x : Fin n // x ∈ s}) *
            Equiv.Perm.sign (f₁.trans f₂.symm : Equiv.Perm {x : Fin n // x ∈ s}) :=
        Equiv.Perm.sign_mul _ _
      _ = (-1) * (-1) := by rw [hs₂₃, hs₁₂]
      _ = 1 := by norm_num
  exact absurd hcontr (by decide)

end CapCut

namespace CapCut
open SimpleGraph OMA.S_arxiv_2504_12095 Classical
open OMA.R_arxiv_2504_12095_R1 (ncard_neighborSet_eq_degree)
variable {n l r : ℕ} {S T : Finset (Fin n)} {G F : SimpleGraph (Fin n)}

lemma reg_two {F : SimpleGraph (Fin n)} (d : ∀ x, (F.neighborSet x).ncard = 2) :
    F.IsRegularOfDegree 2 := by
  intro x
  rw [← ncard_neighborSet_eq_degree]
  exact d x

lemma two_reg {F : SimpleGraph (Fin n)} (d : F.IsRegularOfDegree 2) :
    ∀ x, (F.neighborSet x).ncard = 2 := by
  intro x
  rw [ncard_neighborSet_eq_degree]
  exact d x

def uniquePort (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard ≤ 1

lemma port_mono (hu : uniquePort G S) (sub : F ≤ G) : uniquePort F S :=
  fun x hx => (Set.ncard_le_ncard
    (show (F.neighborSet x \ (S : Set (Fin n))) ⊆ (G.neighborSet x \ (S : Set (Fin n)))
      from fun _ h => ⟨sub h.1,h.2⟩)).trans (hu x hx)

def crossTwo (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ F : SimpleGraph (Fin n), F ≤ G → (∀ x, (F.neighborSet x).ncard = 2) → cut F S = 2

namespace Side
variable (a : Side S l)

/-- The factor on the contracted graph omits one edge at the marker.
Avoid its original cut edge. The two-crossing hypothesis then forces
the original factor to use both of the remaining cut edges. -/
lemma prescribed (bip : G.IsBipartite) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (hu : uniquePort G S) (hc : cut G S = 3) (ht : crossTwo G S)
    {H : SimpleGraph (Fin l)} (sub : H ≤ a.graph G) (d : ∀ z, (H.neighborSet z).ncard = 2) :
    ∃ F : SimpleGraph (Fin n), F ≤ G ∧ (∀ x, (F.neighborSet x).ncard = 2) ∧
      (a.graph F).neighborSet a.p = H.neighborSet a.p := by
  have large := (a.marker_card hu).trans hc
  obtain ⟨w,hw,hn⟩ : ∃ w ∈ (a.graph G).neighborSet a.p, w ∉ H.neighborSet a.p := by
    by_contra! h
    have := Set.ncard_le_ncard (show (a.graph G).neighborSet a.p ⊆ H.neighborSet a.p from h)
    rw [large,d] at this
    omega
  rw [a.marker] at hw
  obtain ⟨x,⟨hx,y,hy,e⟩,rfl⟩ := hw
  obtain ⟨F,hF,dF,he⟩ := avoid bip reg x y
  have miss : a.q x ∉ (a.graph F).neighborSet a.p := by
    rw [a.marker]
    rintro ⟨z,⟨_,v,hv,f⟩,eq⟩
    obtain rfl := a.inj hx eq.symm
    have ev := (Set.ncard_le_one (Set.toFinite _)).mp (hu x hx) v ⟨hF f,hv⟩ y ⟨e,hy⟩
    exact he (ev ▸ f)
  have size : ((a.graph G).neighborSet a.p \ {a.q x}).ncard = 2 := by
    rw [Set.ncard_sdiff_singleton_of_mem,large]
    rw [a.marker]; exact ⟨x,⟨hx,y,hy,e⟩,rfl⟩
  have eq {B : SimpleGraph (Fin l)} (hB : B ≤ a.graph G)
      (no : a.q x ∉ B.neighborSet a.p) (two : (B.neighborSet a.p).ncard = 2) :
      B.neighborSet a.p = (a.graph G).neighborSet a.p \ {a.q x} := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_
    · intro z hz
      exact ⟨hB hz,fun (eq : z = a.q x) => no (eq ▸ hz)⟩
    · rw [two,size]
  exact ⟨F,hF,dF,(eq (a.mono hF) miss ((a.marker_card (port_mono hu hF)).trans
    (ht F hF dF))).trans (eq sub hn (d a.p)).symm⟩

/-- Project walks through the contraction, skipping collapsed edges. -/
lemma project {H : SimpleGraph (Fin l)} (conn : F.Connected)
    (proj : ∀ x y, F.Adj x y → a.q x = a.q y ∨ H.Adj (a.q x) (a.q y))
    (out : ∃ b, b ∉ S) : H.Connected := by
  obtain ⟨b,hb⟩ := out
  have go : ∀ {i j}, F.Walk i j → H.Reachable (a.q i) (a.q j) := by
    intro i j w
    induction w with
    | nil => exact Reachable.refl _
    | cons e _ ih =>
      rcases proj _ _ e with eq | he
      · rw [eq]; exact ih
      · exact he.reachable.trans ih
  refine (connected_iff_exists_forall_reachable H).mpr ⟨a.p,fun z => ?_⟩
  by_cases hz : z = a.p
  · rw [hz]
  obtain ⟨x,_,rfl⟩ := a.cover z hz
  rw [← (a.out b).mpr hb]
  exact go (conn b x).some
end Side

namespace Side
variable (a : Side S l)

/-- Keep the entire outside, including the cut edges, of F. -/
def splice (F : SimpleGraph (Fin n)) (H : SimpleGraph (Fin l)) : SimpleGraph (Fin n) where
  Adj x y := if x ∈ S ∧ y ∈ S then H.Adj (a.q x) (a.q y) else F.Adj x y
  symm := by
    constructor
    intro x y h
    split at h
    · next a1 => rw [if_pos a1.symm]; exact h.symm
    · next a1 => rw [if_neg (fun e => a1 e.symm)]; exact h.symm
  loopless := by
    constructor
    intro x
    split <;> exact fun e => e.ne rfl

lemma splice_inside (hu : uniquePort G S) (hF : F ≤ G)
    {H : SimpleGraph (Fin l)} (sub : H ≤ a.graph G)
    (matchPort : (a.graph F).neighborSet a.p = H.neighborSet a.p)
    {x y} (hx : x ∈ S) :
    (a.splice F H).Adj x y ↔ G.Adj x y ∧ H.Adj (a.q x) (a.q y) := by
  change (if x ∈ S ∧ y ∈ S then H.Adj (a.q x) (a.q y) else F.Adj x y) ↔ _
  by_cases hy : y ∈ S
  · rw [if_pos ⟨hx,hy⟩]
    exact ⟨fun h => ⟨(a.inside hx hy).mp (sub h),h⟩, And.right⟩
  rw [if_neg (fun h => hy h.2), (a.out y).mpr hy]
  have eq : H.Adj (a.q x) a.p ↔ (a.graph F).Adj (a.q x) a.p := by
    rw [adj_comm, adj_comm (a.graph F)]
    exact Set.ext_iff.mp matchPort.symm _
  rw [eq]
  constructor
  · intro e
    have g := a.push hx e
    rw [(a.out y).mpr hy] at g
    exact ⟨hF e,g⟩
  · rintro ⟨g,e⟩
    obtain ⟨z,f,hz⟩ := a.lift_adj hx e
    have zz := a.local_inj (hu x hx) (show z ∈ G.neighborSet x from hF f) g
      (hz.trans ((a.out y).mpr hy).symm)
    exact zz ▸ f

lemma splice_out {H : SimpleGraph (Fin l)} {x y} (hx : x ∉ S) :
    (a.splice F H).Adj x y ↔ F.Adj x y := by
  change (if x ∈ S ∧ y ∈ S then H.Adj (a.q x) (a.q y) else F.Adj x y) ↔ _
  rw [if_neg (fun h => hx h.1)]

lemma connected (tf : TwoFactorHamiltonian G) (outside : ∃ b, b ∉ S)
    (hu : uniquePort G S) (hF : F ≤ G) (dF : ∀ x, (F.neighborSet x).ncard = 2)
    {H : SimpleGraph (Fin l)} (sub : H ≤ a.graph G) (d : ∀ z, (H.neighborSet z).ncard = 2)
    (matchPort : (a.graph F).neighborSet a.p = H.neighborSet a.p) : H.Connected := by
  have le : a.splice F H ≤ G := by
    intro x y e
    by_cases hx : x ∈ S
    · exact ((a.splice_inside hu hF sub matchPort hx).mp e).1
    exact hF ((a.splice_out hx).mp e)
  have deg : ∀ x, ((a.splice F H).neighborSet x).ncard = 2 := by
    intro x
    by_cases hx : x ∈ S
    · have eq : a.q '' (a.splice F H).neighborSet x = H.neighborSet (a.q x) := by
        ext z
        constructor
        · rintro ⟨y,e,rfl⟩
          exact ((a.splice_inside hu hF sub matchPort hx).mp e).2
        · intro e
          obtain ⟨y,g,rfl⟩ := a.lift_adj hx (sub e)
          exact ⟨y,(a.splice_inside hu hF sub matchPort hx).mpr ⟨g,e⟩,rfl⟩
      have inj : Set.InjOn a.q ((a.splice F H).neighborSet x) :=
        (a.local_inj (hu x hx)).mono (fun _ e => le e)
      rw [← inj.ncard_image, eq, d]
    · have eq : (a.splice F H).neighborSet x = F.neighborSet x :=
        Set.ext fun _ => a.splice_out hx
      rw [eq,dF]
  refine a.project (tf.2 _ le (by convert reg_two deg)) ?_ outside
  intro x y e
  by_cases hx : x ∈ S
  · exact Or.inr ((a.splice_inside hu hF sub matchPort hx).mp e).2
  by_cases hy : y ∈ S
  · exact Or.inr ((a.splice_inside hu hF sub matchPort hy).mp e.symm).2.symm
  exact Or.inl (((a.out x).mpr hx).trans ((a.out y).mpr hy).symm)
end Side

/-- A factor exists by contracting an original factor. To check every
factor, splice it into the original graph and project connectivity back.
The parity argument then gives the order of the contracted graph modulo four. -/
lemma Side.smaller (a : Side S l) (outside : ∃ b, b ∉ S)
    (bip : G.IsBipartite) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (tf : TwoFactorHamiltonian G) (hu : uniquePort G S)
    (hc : cut G S = 3) (ht : crossTwo G S) :
    l % 4 = 2 ∧ (a.graph G).IsBipartite ∧
      (∀ z, ((a.graph G).neighborSet z).ncard = 3) ∧ TwoFactorHamiltonian (a.graph G) := by
  have port : (ports G S).Nonempty := by
    rw [← Set.ncard_pos, ports_card hu, hc]
    decide
  have b := a.bipartite bip reg hc port
  have d := a.degree hu reg hc
  have ham : TwoFactorHamiltonian (a.graph G) := by
    constructor
    · obtain ⟨F,hF,h2⟩ := tf.1
      have dF := two_reg (F := F) (by convert h2)
      have hd := a.degree (port_mono hu hF) dF (ht F hF dF)
      exact ⟨a.graph F,a.mono hF,by convert reg_two hd⟩
    · intro H sub hd
      have dH := two_reg (F := H) (by convert hd)
      obtain ⟨F,hF,dF,eq⟩ := a.prescribed bip reg hu hc ht sub dH
      exact a.connected tf outside hu hF dF sub dH eq
  exact ⟨Classical.byContradiction (fun bad => parity l 3 _ bad (le_refl 3) b d ham),b,d,ham⟩

namespace Side
variable (a : Side S l) (b : Side Sᶜ r)

noncomputable def back (z : {u // u ≠ a.p}) : Fin n :=
  (a.cover z.val z.property).choose

lemma mem (z : {u // u ≠ a.p}) : a.back z ∈ S :=
  (a.cover z.val z.property).choose_spec.1

lemma retr (z : {u // u ≠ a.p}) : a.q (a.back z) = z.val :=
  (a.cover z.val z.property).choose_spec.2

lemma back_inj : Function.Injective a.back := by
  intro u v eq
  exact Subtype.ext ((a.retr u).symm.trans ((congrArg a.q eq).trans (a.retr v)))

lemma back_adj {u v : {z // z ≠ a.p}} :
    (a.graph G).Adj u.val v.val ↔ G.Adj (a.back u) (a.back v) := by
  have h := a.inside (G := G) (a.mem u) (a.mem v)
  rw [a.retr, a.retr] at h
  exact h

lemma back_port {u : {z // z ≠ a.p}} :
    (a.graph G).Adj a.p u.val ↔ ∃ y, y ∉ S ∧ G.Adj (a.back u) y := by
  change u.val ∈ (a.graph G).neighborSet a.p ↔ _
  rw [a.marker]
  constructor
  · rintro ⟨x,⟨_,h⟩,eq⟩
    rwa [a.inj (a.mem u) ((a.retr u).trans eq.symm)]
  · intro h
    exact ⟨_,⟨a.mem u,h⟩,a.retr u⟩

lemma onto {x} (hx : x ∈ S) : ∃ u, a.back u = x := by
  let u := (⟨a.q x,a.ne hx⟩ : {z // z ≠ a.p})
  exact ⟨u,a.inj (a.mem u) (a.retr u)⟩

lemma vertices : Function.Bijective (Sum.elim a.back b.back) := by
  constructor
  · rintro (u|u) (v|v) eq
    · exact congrArg Sum.inl (a.back_inj eq)
    · change a.back u = b.back v at eq
      exact (Finset.mem_compl.mp (b.mem v) (eq ▸ a.mem u)).elim
    · change b.back u = a.back v at eq
      exact (Finset.mem_compl.mp (b.mem u) (eq.symm ▸ a.mem v)).elim
    · exact congrArg Sum.inr (b.back_inj eq)
  · intro x
    by_cases h : x ∈ S
    · obtain ⟨u,he⟩ := a.onto h
      exact ⟨Sum.inl u,he⟩
    · obtain ⟨v,he⟩ := b.onto (Finset.mem_compl.mpr h)
      exact ⟨Sum.inr v,he⟩

def tip (u : (a.graph G).neighborSet a.p) : {z // z ≠ a.p} :=
  ⟨u.val,(show (a.graph G).Adj a.p u.val from u.property).ne.symm⟩

lemma partner (u : (a.graph G).neighborSet a.p) :
    ∃ v : (b.graph G).neighborSet b.p, G.Adj (a.back (a.tip u)) (b.back (b.tip v)) := by
  obtain ⟨y,hy,e⟩ := (a.back_port (G := G) (u := a.tip u)).mp u.property
  obtain ⟨v,rfl⟩ := b.onto (Finset.mem_compl.mpr hy)
  have he : (b.graph G).Adj b.p v.val :=
    (b.back_port (u := v)).mpr ⟨_,Finset.notMem_compl.mpr (a.mem _),e.symm⟩
  exact ⟨⟨v.val,he⟩,e⟩

/-- Each cut edge has a unique endpoint at each of the two sets of
ports. The two sets have equal size by counting the cut from both shores. -/
lemma pairing (hu : uniquePort G S) (hv : uniquePort G Sᶜ) :
    ∃ e : (a.graph G).neighborSet a.p ≃ (b.graph G).neighborSet b.p,
    ∀ (u : {z // z ≠ a.p}) (v : {z // z ≠ b.p}),
    G.Adj (a.back u) (b.back v) ↔
      ∃ h : (a.graph G).Adj a.p u.val, (e ⟨u.val,h⟩).val = v.val := by
  choose f hf using a.partner b (G := G)
  have bij : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨?_,?_⟩
    · intro u v eq
      have h := hf u
      rw [eq] at h
      have cap := hv _ (b.mem (b.tip (f v)))
      have eq' := (Set.ncard_le_one (Set.toFinite _)).mp cap
        _ ⟨h.symm,Finset.notMem_compl.mpr (a.mem (a.tip u))⟩
        _ ⟨(hf v).symm,Finset.notMem_compl.mpr (a.mem (a.tip v))⟩
      have e := congrArg Subtype.val (a.back_inj eq')
      exact Subtype.ext e
    · rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      change ((a.graph G).neighborSet a.p).ncard = ((b.graph G).neighborSet b.p).ncard
      rw [a.marker_card hu, b.marker_card hv, flip]
  refine ⟨Equiv.ofBijective f bij, ?_⟩
  intro u v
  constructor
  · intro g
    have h := (a.back_port (G := G) (u := u)).mpr
      ⟨_,Finset.mem_compl.mp (b.mem v),g⟩
    let x : (a.graph G).neighborSet a.p := ⟨u.val,h⟩
    have eq := (Set.ncard_le_one (Set.toFinite _)).mp (hu _ (a.mem u))
      _ ⟨hf x,Finset.mem_compl.mp (b.mem (b.tip (f x)))⟩
      _ ⟨g,Finset.mem_compl.mp (b.mem v)⟩
    exact ⟨h,congrArg Subtype.val (b.back_inj eq)⟩
  · rintro ⟨h,eq⟩
    let x : (a.graph G).neighborSet a.p := ⟨u.val,h⟩
    have ev : b.tip (f x) = v := Subtype.ext eq
    rw [← ev]
    exact hf x

/-- Undo the two contractions. The cross edges are exactly the pairs
specified by the bijection of neighborhoods. -/
lemma glue (hu : uniquePort G S) (hv : uniquePort G Sᶜ) :
    ∃ e : (a.graph G).neighborSet a.p ≃ (b.graph G).neighborSet b.p,
      Nonempty (starProduct (a.graph G) (b.graph G) a.p b.p e ≃g G) := by
  obtain ⟨e,he⟩ := a.pairing b hu hv
  let D := starProduct (a.graph G) (b.graph G) a.p b.p e
  have ll (x y : {z // z ≠ a.p}) :
      D.Adj (.inl x) (.inl y) ↔ G.Adj (a.back x) (a.back y) := by
    rw [← a.back_adj]
    unfold D starProduct
    rw [fromRel_adj]
    change (_ ∧ ((a.graph G).Adj x.val y.val ∨ (a.graph G).Adj y.val x.val)) ↔ _
    exact ⟨fun h => h.2.elim id Adj.symm,fun h =>
      ⟨fun hh => h.ne (congrArg Subtype.val (Sum.inl.inj hh)),Or.inl h⟩⟩
  have rr (x y : {z // z ≠ b.p}) :
      D.Adj (.inr x) (.inr y) ↔ G.Adj (b.back x) (b.back y) := by
    rw [← b.back_adj]
    unfold D starProduct
    rw [fromRel_adj]
    change (_ ∧ ((b.graph G).Adj x.val y.val ∨ (b.graph G).Adj y.val x.val)) ↔ _
    exact ⟨fun h => h.2.elim id Adj.symm,fun h =>
      ⟨fun hh => h.ne (congrArg Subtype.val (Sum.inr.inj hh)),Or.inl h⟩⟩
  have lr (x : {z // z ≠ a.p}) (y : {z // z ≠ b.p}) :
      D.Adj (.inl x) (.inr y) ↔ G.Adj (a.back x) (b.back y) := by
    rw [he]
    simp [D,starProduct,fromRel_adj]
  refine ⟨e, ⟨⟨Equiv.ofBijective _ (a.vertices b), ?_⟩⟩⟩
  rintro (x|x) (y|y)
  · exact (ll x y).symm
  · exact (lr x y).symm
  · exact (G.adj_comm _ _).trans ((lr y x).symm.trans (D.adj_comm _ _))
  · exact (rr x y).symm
end Side
end CapCut

open CapCut

/-- Split at the supplied cut and identify the original graph with the
star product of the two smaller graphs. -/
theorem ProofTree.split : CutStep.H2 := by
  classical
  intro n G _ bip reg tf S hs ht hc h2
  have sc : Sᶜ.card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hsc : 2 ≤ Sᶜ.card := by omega
  have cs : cut G S = 3 := hc
  have ct : cut G Sᶜ = 3 := (flip G S).trans cs
  have hu : uniquePort G S := fun _ h => unique_out bip reg tf hs cs h
  have hv : uniquePort G Sᶜ := fun _ h => unique_out bip reg tf hsc ct h
  have ts : crossTwo G S := fun F sub h => h2 F sub (by convert reg_two h)
  have tt : crossTwo G Sᶜ := fun F sub h => (flip F S).trans (ts F sub h)
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < Sᶜ.card by omega)
  let a := side S
  let b := side Sᶜ
  obtain ⟨al,ab,ad,ah⟩ := a.smaller ⟨y,Finset.mem_compl.mp hy⟩ bip reg tf hu cs ts
  obtain ⟨bl,bb,bd,bh⟩ := b.smaller ⟨x,Finset.notMem_compl.mpr hx⟩ bip reg tf hv ct tt
  exact ⟨S.card + 1,Sᶜ.card + 1,a.graph G,b.graph G,by omega,by omega,
    al,bl,ab,bb,ad,bd,ah,bh,a.p,b.p,a.glue b hu hv⟩

end SplitProof

namespace FourCut
open SimpleGraph OMA.S_arxiv_2504_12095 Classical
variable {n : ℕ} {S U V : Finset (Fin n)} {G D : SimpleGraph (Fin n)}

lemma internal (G : SimpleGraph (Fin n)) (S T : Finset (Fin n)) :
    (∑ x ∈ S, (G.neighborSet x ∩ (T : Set (Fin n))).ncard) =
      ∑ x ∈ S, ∑ y ∈ T, if G.Adj x y then 1 else 0 := by
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.card_filter, ← Set.ncard_coe_finset]
  congr 1
  ext y
  simp [and_comm]

lemma swap (G : SimpleGraph (Fin n)) (S T : Finset (Fin n)) :
    (∑ x ∈ S, (G.neighborSet x ∩ (T : Set (Fin n))).ncard) =
      ∑ y ∈ T, (G.neighborSet y ∩ (S : Set (Fin n))).ncard := by
  rw [internal, internal, Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    if_congr (G.adj_comm y x) rfl rfl

lemma flip_cut (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    (∑ x ∈ Sᶜ, (G.neighborSet x \ (↑(Sᶜ) : Set (Fin n))).ncard) =
      ∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard := by
  have h := swap G Sᶜ S
  rw [Finset.coe_compl] at *
  simp only [Set.sdiff_eq, compl_compl]
  exact h

lemma parts (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x : Fin n) :
    (G.neighborSet x \ (S : Set (Fin n))).ncard +
    (G.neighborSet x ∩ (S : Set (Fin n))).ncard = (G.neighborSet x).ncard := by
  rw [← Set.ncard_union_eq Set.disjoint_sdiff_inter, Set.sdiff_union_inter]

lemma partition_count (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (S U V : Finset (Fin n))
    (sub : ∀ x ∈ U, ∀ y, G.Adj x y → (y ∈ S ↔ y ∈ V)) :
    (∑ x ∈ U, (G.neighborSet x \ (S : Set (Fin n))).ncard) +
    (∑ x ∈ U, (G.neighborSet x ∩ (V : Set (Fin n))).ncard) = U.card * 3 := by
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ _x ∈ U, 3 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have eq : G.neighborSet x ∩ (V : Set (Fin n)) =
          G.neighborSet x ∩ (S : Set (Fin n)) := by
        ext y
        exact and_congr_right fun e => (sub x hx y e).symm
      rw [eq]
      exact (parts G S x).trans (reg x)
    _ = _ := by simp

/-- A repeated endpoint would expose a smaller cut by removing it. -/
lemma unique_out (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (big : ∀ T : Finset (Fin n), 2 ≤ T.card → T.card + 2 ≤ n →
      4 ≤ ∑ x ∈ T, (G.neighborSet x \ (T : Set (Fin n))).ncard)
    (sz : 3 ≤ S.card) (st : S.card + 3 ≤ n)
    (hc : (∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard) = 4)
    {x : Fin n} (hx : x ∈ S) : (G.neighborSet x \ (S : Set (Fin n))).ncard ≤ 1 := by
  let T := S.erase x
  have ds : T.card + 1 = S.card := Finset.card_erase_add_one hx
  have low := big T (by omega) (by omega)
  have expand (A : Finset (Fin n)) :
      (∑ y ∈ S, (G.neighborSet y ∩ (A : Set (Fin n))).ncard) =
      (∑ y ∈ T, (G.neighborSet y ∩ (A : Set (Fin n))).ncard) +
        (G.neighborSet x ∩ (A : Set (Fin n))).ncard :=
    (Finset.sum_erase_add S _ hx).symm
  have ex : G.neighborSet x ∩ (T : Set (Fin n)) = G.neighborSet x ∩ (S : Set (Fin n)) := by
    ext y
    simp only [Set.mem_inter_iff, Finset.mem_coe, T, Finset.mem_erase, mem_neighborSet]
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,h.1.ne.symm,h.2⟩⟩
  have h := partition_count reg S S S (fun _ _ _ _ => Iff.rfl)
  rw [expand S, swap G T S, expand T, ex] at h
  have := partition_count reg T T T (fun _ _ _ _ => Iff.rfl)
  have p := parts G S x
  rw [reg] at p
  omega

/-- Each color accounts for two of the four crossing edges. -/
lemma balanced (c : G.Coloring (Fin 2)) (i : Fin 2)
    (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (hc : (∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard) = 4) :
    (∑ x ∈ S.filter (fun z => c z = i), (G.neighborSet x \ (S : Set (Fin n))).ncard) = 2 := by
  let A := S.filter fun z => c z = i
  let B := S.filter fun z => ¬ c z = i
  have ha := partition_count reg S A B (by
    intro x hx y e
    have eq : c x = i := (Finset.mem_filter.mp hx).2
    have ne : c y ≠ i := fun hy => c.valid e (eq.trans hy.symm)
    simp [B,ne])
  have hb := partition_count reg S B A (by
    intro x hx y e
    have ne : c x ≠ i := (Finset.mem_filter.mp hx).2
    have eq : c y = i := by
      have := c.valid e
      omega
    simp [A,eq])
  rw [swap] at hb
  have tot := (Finset.sum_filter_add_sum_filter_not S (fun z => c z = i)
    (fun x => (G.neighborSet x \ (S : Set (Fin n))).ncard)).trans hc
  unfold A B at ha hb
  omega

/-- The cut bound gives two spare neighbors. Count the edges of U ∪ V
when U is monochromatic and V contains all its neighbors in the other
color class. All 3|U| edges from U are internal. -/
lemma gain (c : G.Coloring (Fin 2)) (i : Fin 2)
    (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (big : ∀ T : Finset (Fin n), 2 ≤ T.card → T.card + 2 ≤ n →
      4 ≤ ∑ x ∈ T, (G.neighborSet x \ (T : Set (Fin n))).ncard)
    (one : ∀ x ∈ U, c x = i) (other : ∀ y ∈ V, c y ≠ i)
    (all : ∀ x ∈ U, ∀ y, G.Adj x y → y ∈ V)
    (non : U.Nonempty) (sm : (U ∪ V).card + 2 ≤ n) : U.card + 2 ≤ V.card := by
  have dj := Finset.disjoint_left.mpr
    (show ∀ ⦃x⦄, x ∈ U → x ∈ V → False from fun x h k => other x k (one x h))
  have a := partition_count reg (U ∪ V) U V (by
    intro x hx y e
    exact iff_of_true (Finset.mem_union_right _ (all x hx y e)) (all x hx y e))
  have b := partition_count reg (U ∪ V) V U (by
    intro x hx y e
    have ne : y ∉ V := by
      intro hy
      have := other x hx
      have := other y hy
      have := c.valid e
      omega
    simp [ne])
  rw [swap] at b
  have z : (∑ x ∈ U, (G.neighborSet x \ (↑(U ∪ V) : Set (Fin n))).ncard) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    have h : G.neighborSet x ⊆ (↑(U ∪ V) : Set (Fin n)) :=
      fun y e => Finset.mem_union_right _ (all x hx y e)
    rw [Set.sdiff_eq_empty.mpr h, Set.ncard_empty]
  have low : 2 ≤ (U ∪ V).card := by
    obtain ⟨x,hx⟩ := non
    have bound := Set.ncard_le_ncard
      (show G.neighborSet x ⊆ (↑(U ∪ V) : Set (Fin n)) from
        fun y e => Finset.mem_union_right _ (all x hx y e))
    rw [reg,Set.ncard_coe_finset] at bound
    omega
  have bound := big (U ∪ V) low sm
  rw [Finset.sum_union dj] at bound
  omega

/-- After reserving all cut edges, the vertices away from the boundary
still satisfy Hall's inequality on each shore and in each color. -/
lemma interior (c : G.Coloring (Fin 2)) (i : Fin 2)
    (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (big : ∀ T : Finset (Fin n), 2 ≤ T.card → T.card + 2 ≤ n →
      4 ≤ ∑ x ∈ T, (G.neighborSet x \ (T : Set (Fin n))).ncard)
    (st : S.card + 3 ≤ n)
    (hc : (∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard) = 4)
    (one : ∀ x ∈ U, c x = i) (sub : U ⊆ S)
    (free : ∀ x ∈ U, ∀ y, G.Adj x y → y ∈ S)
    (keep : ∀ x ∈ U, ∀ y, G.Adj x y → (∀ z, G.Adj y z → z ∈ S) → y ∈ V) :
    U.card ≤ V.card := by
  by_cases hn : U.Nonempty
  case neg => simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  let N := S.filter fun y => ∃ x ∈ U, G.Adj x y
  have ns : N ⊆ S := Finset.filter_subset _ _
  have other : ∀ y ∈ N, c y ≠ i := by
    intro y hy
    obtain ⟨x,hx,e⟩ := (Finset.mem_filter.mp hy).2
    exact fun eq => c.valid e ((one x hx).trans eq.symm)
  have size := Finset.card_le_card (Finset.union_subset sub ns)
  have grow := gain c i reg big one other
    (fun x hx y e => Finset.mem_filter.mpr ⟨free x hx y e,x,hx,e⟩) hn (by omega)
  obtain ⟨j,hj⟩ := exists_ne i
  have js : N \ V ⊆ S.filter (fun y => c y = j) := by
    intro y hy
    have h := (Finset.mem_sdiff.mp hy).1
    have := other y h
    exact Finset.mem_filter.mpr ⟨ns h,by omega⟩
  have lost : (N \ V).card ≤ 2 := by
    calc
      _ = ∑ _y ∈ N \ V, (1 : ℕ) := by simp
      _ ≤ ∑ y ∈ N \ V, (G.neighborSet y \ (S : Set (Fin n))).ncard := by
        refine Finset.sum_le_sum fun y hy => ?_
        obtain ⟨h,hv⟩ := Finset.mem_sdiff.mp hy
        obtain ⟨x,hx,e⟩ := (Finset.mem_filter.mp h).2
        have no : ¬ ∀ z, G.Adj y z → z ∈ S := fun hz => hv (keep x hx y e hz)
        push Not at no
        obtain ⟨z,g,hz⟩ := no
        exact Nat.one_le_iff_ne_zero.mpr (Set.ncard_ne_zero_of_mem ⟨g,hz⟩)
      _ ≤ ∑ y ∈ S.filter (fun y => c y = j), (G.neighborSet y \ (S : Set (Fin n))).ncard :=
        Finset.sum_le_sum_of_subset_of_nonneg js (fun _ _ _ => Nat.zero_le _)
      _ = 2 := balanced c j reg hc
  have le : N ⊆ V ∪ (N \ V) := by
    intro y hy
    by_cases h : y ∈ V
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hy,h⟩)
  have := (Finset.card_le_card le).trans (Finset.card_union_le _ _)
  omega

/-- Split Hall's inequality when a vertex class maps into a prescribed
class and its complement maps into the complementary class. -/
lemma split_count (D : SimpleGraph (Fin n)) (p q : Fin n → Prop)
    (adj : ∀ x ∈ U, ∀ y, D.Adj x y → y ∈ V)
    (sep : ∀ x ∈ U, ∀ y, D.Adj x y → (p x ↔ q y))
    (yes : ∀ X Y : Finset (Fin n), (∀ x ∈ X, x ∈ U ∧ p x) →
      (∀ x ∈ X, ∀ y, D.Adj x y → y ∈ Y) → X.card ≤ Y.card)
    (no : ∀ X Y : Finset (Fin n), (∀ x ∈ X, x ∈ U ∧ ¬ p x) →
      (∀ x ∈ X, ∀ y, D.Adj x y → y ∈ Y) → X.card ≤ Y.card) :
    U.card ≤ V.card := by
  rw [← Finset.card_filter_add_card_filter_not (s := U) p,
    ← Finset.card_filter_add_card_filter_not (s := V) q]
  apply Nat.add_le_add
  · apply yes _ _ (fun _ hx => Finset.mem_filter.mp hx)
    intro x hx y e
    obtain ⟨hu,hp⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨adj x hu y e,(sep x hu y e).mp hp⟩
  · apply no _ _ (fun _ hx => Finset.mem_filter.mp hx)
    intro x hx y e
    obtain ⟨hu,hp⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨adj x hu y e,mt (sep x hu y e).mpr hp⟩

lemma hall_shore (c : G.Coloring (Fin 2))
    (count : ∀ (i : Fin 2) (X Y : Finset (Fin n)),
      (∀ x ∈ X, c x = i) → X ⊆ S → (∀ x ∈ X, ∀ y, G.Adj x y → y ∈ S) →
      (∀ x ∈ X, ∀ y, G.Adj x y → (∀ z, G.Adj y z → z ∈ S) → y ∈ Y) →
      X.card ≤ Y.card)
    (sub : D ≤ G) (inside : U ⊆ S)
    (free : ∀ x ∈ U, ∀ y, G.Adj x y → y ∈ S)
    (keep : ∀ x ∈ U, ∀ y, G.Adj x y → (∀ z, G.Adj y z → z ∈ S) → D.Adj x y)
    (adj : ∀ x ∈ U, ∀ y, D.Adj x y → y ∈ V) :
    U.card ≤ V.card := by
  have work (i : Fin 2) (X Y : Finset (Fin n)) (xs : X ⊆ U)
      (one : ∀ x ∈ X, c x = i) (edges : ∀ x ∈ X, ∀ y, D.Adj x y → y ∈ Y) :
      X.card ≤ Y.card :=
    count i X Y one (xs.trans inside)
      (fun x hx => free x (xs hx))
      (fun x hx y e f => edges x hx y (keep x (xs hx) y e f))
  refine split_count D (fun x => c x = 0) (fun y => c y ≠ 0) adj ?_ ?_ ?_
  · intro x _ y e
    have := c.valid (sub e)
    omega
  · intro X Y hx
    exact work 0 X Y (fun _ h => (hx _ h).1) (fun _ h => (hx _ h).2)
  · intro X Y hx
    exact work 1 X Y (fun _ h => (hx _ h).1) (fun x h => by have := (hx x h).2; omega)

lemma independent (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (big : ∀ T : Finset (Fin n), 2 ≤ T.card → T.card + 2 ≤ n →
      4 ≤ ∑ x ∈ T, (G.neighborSet x \ (T : Set (Fin n))).ncard)
    (sz : 3 ≤ S.card) (st : S.card + 3 ≤ n)
    (hc : (∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard) = 4)
    {x y z} (e : G.Adj x y) (f : G.Adj x z)
    (ey : ¬ (x ∈ S ↔ y ∈ S)) (ez : ¬ (x ∈ S ↔ z ∈ S)) : y = z := by
  by_cases hx : x ∈ S
  · have u := unique_out reg big sz st hc hx
    exact (Set.ncard_le_one (Set.toFinite _)).mp u y ⟨e,fun hy => ey (iff_of_true hx hy)⟩
      z ⟨f,fun hz => ez (iff_of_true hx hz)⟩
  · have sc : Sᶜ.card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
    have u := unique_out reg big (S := Sᶜ) (by omega) (by omega)
      ((flip_cut G S).trans hc) (Finset.mem_compl.mpr hx)
    exact (Set.ncard_le_one (Set.toFinite _)).mp u y
      ⟨e,fun hy => ey (iff_of_false hx (Finset.mem_compl.mp hy))⟩ z
      ⟨f,fun hz => ez (iff_of_false hx (Finset.mem_compl.mp hz))⟩

/-- Keep all crossing edges and only those internal edges whose endpoints
have no crossing edge. Hall's theorem on this graph forces the cut. -/
lemma extend_cut (bip : G.IsBipartite)
    (c : G.Coloring (Fin 2))
    (indep : ∀ {x y z}, G.Adj x y → G.Adj x z →
      ¬ (x ∈ S ↔ y ∈ S) → ¬ (x ∈ S ↔ z ∈ S) → y = z)
    (count : ∀ (S' : Finset (Fin n)), S' = S ∨ S' = Sᶜ → ∀ (i : Fin 2) (X Y : Finset (Fin n)),
      (∀ x ∈ X, c x = i) → X ⊆ S' → (∀ x ∈ X, ∀ y, G.Adj x y → y ∈ S') →
      (∀ x ∈ X, ∀ y, G.Adj x y → (∀ z, G.Adj y z → z ∈ S') → y ∈ Y) →
      X.card ≤ Y.card) :
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧
      ∀ x y, G.Adj x y → ¬ (x ∈ S ↔ y ∈ S) → M.Adj x y := by
  obtain ⟨s,t,b⟩ := bip.exists_isBipartiteWith
  let free := fun x => ∀ y, G.Adj x y → (x ∈ S ↔ y ∈ S)
  let D : SimpleGraph (Fin n) :=
    { Adj := fun x y => G.Adj x y ∧ ((x ∈ S ↔ y ∈ S) → free x ∧ free y)
      symm := ⟨fun _ _ h => ⟨h.1.symm,fun eq => (h.2 eq.symm).symm⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have le : D ≤ G := fun _ _ h => h.1
  have db : D.IsBipartiteWith s t := ⟨b.disjoint,fun _ _ e => b.mem_of_adj (le e)⟩
  have sep (x y) (e : D.Adj x y) : free x ↔ free y :=
    ⟨fun h => (e.2 (h y e.1)).2,fun h => (e.2 (h x e.1.symm).symm).1⟩
  have diff {x y} (e : G.Adj x y) (h : ¬ (x ∈ S ↔ y ∈ S)) : D.Adj x y :=
    ⟨e,fun ee => (h ee).elim⟩
  have hall (U V : Finset (Fin n)) (adj : ∀ x ∈ U, ∀ y, D.Adj x y → y ∈ V) :
      U.card ≤ V.card := by
    refine split_count D free free adj (fun x _ => sep x) ?_ ?_
    · intro X Y hX edges
      refine split_count D (· ∈ S) (· ∈ S) edges (fun x hx y e => (hX x hx).2 y e.1) ?_ ?_
      · intro A B ha edge
        have fr (x) (hx : x ∈ A) := (hX x (ha x hx).1).2
        refine hall_shore c (count S (.inl rfl)) le (fun x hx => (ha x hx).2)
          (fun x hx y e => (fr x hx y e).mp (ha x hx).2) ?_ edge
        intro x hx y e f
        exact ⟨e,fun eq => ⟨fr x hx,fun z g => iff_of_true (eq.mp (ha x hx).2) (f z g)⟩⟩
      · intro A B ha edge
        have fr (x) (hx : x ∈ A) := (hX x (ha x hx).1).2
        refine hall_shore c (count Sᶜ (.inr rfl)) le
          (fun x hx => Finset.mem_compl.mpr (ha x hx).2)
          (fun x hx y e => Finset.mem_compl.mpr (mt (fr x hx y e).mpr (ha x hx).2)) ?_ edge
        intro x hx y e f
        exact ⟨e,fun eq => ⟨fr x hx,fun z g =>
          iff_of_false (mt eq.mpr (ha x hx).2) (Finset.mem_compl.mp (f z g))⟩⟩
    · intro X Y hX edges
      have ex (x : X) : ∃ y, G.Adj x.val y ∧ ¬ (x.val ∈ S ↔ y ∈ S) := by
        have no : ¬ free x.val := (hX x.val x.property).2
        unfold free at no
        exact not_forall.mp no |>.imp fun _ h => Classical.not_imp.mp h
      choose f hf using ex
      let g : X → Y := fun x => ⟨f x,edges _ x.property _ (diff (hf x).1 (hf x).2)⟩
      apply Finset.card_le_card_of_injective (f := g)
      intro x y he
      have eq : f x = f y := congrArg Subtype.val he
      have hy := hf y
      rw [← eq] at hy
      exact Subtype.ext (indep (hf x).1.symm hy.1.symm
        (fun h => (hf x).2 h.symm) (fun h => hy.2 h.symm))
  obtain ⟨M,hm⟩ := exists_isPerfectMatching_of_forall_ncard_le db (by
    intro W
    have card (Z : Set (Fin n)) : Z.ncard = Z.toFinset.card := by
      rw [← Set.ncard_coe_finset, Set.coe_toFinset]
    rw [card W, card (⋃ x ∈ W, D.neighborSet x)]
    refine hall _ _ ?_
    intro x hx y e
    have mem (Z : Set (Fin n)) (hy : y ∈ Z) : y ∈ Z.toFinset := Set.mem_toFinset.mpr hy
    apply mem
    exact Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨Set.mem_toFinset.mp hx,e⟩⟩)
  let P := G.toSubgraph M.spanningCoe (show M.spanningCoe ≤ G from fun _ _ e => le (M.adj_sub e))
  refine ⟨P, (Subgraph.IsPerfectMatching.toSubgraph_iff _).mpr hm, ?_⟩
  intro x y e h
  obtain ⟨z,f,_⟩ := Subgraph.isPerfectMatching_iff.mp hm x
  have g : D.Adj x z := M.adj_sub f
  have ne : ¬ (x ∈ S ↔ z ∈ S) := fun eq => h ((g.2 eq).1 y e)
  have := indep g.1 e ne h
  subst z
  exact f

/-- Reserving all crossing edges in a matching disconnects its complement. -/
lemma no_extension (reg : ∀ x, (G.neighborSet x).ncard = 3) (tf : TwoFactorHamiltonian G)
    (sz : 3 ≤ S.card) (st : S.card + 3 ≤ n)
    (extn : ∃ M : G.Subgraph, M.IsPerfectMatching ∧
      ∀ x y, G.Adj x y → ¬ (x ∈ S ↔ y ∈ S) → M.Adj x y) : False := by
  obtain ⟨M,hm,all⟩ := extn
  let F : SimpleGraph (Fin n) :=
    { Adj := fun x y => G.Adj x y ∧ ¬ M.Adj x y
      symm := ⟨fun _ _ g => ⟨g.1.symm,fun k => g.2 k.symm⟩⟩
      loopless := ⟨fun _ g => g.1.ne rfl⟩ }
  have d : ∀ x, (F.neighborSet x).ncard = 2 := (delete_matching_regular M hm reg).2.1
  have rd : F.IsRegularOfDegree 2 := by
    intro x
    rw [← OMA.R_arxiv_2504_12095_R1.ncard_neighborSet_eq_degree]
    exact d x
  have conn : F.Connected := tf.2 F (fun _ _ g => g.1) (by convert rd)
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < Sᶜ.card by
    rw [Finset.card_compl, Fintype.card_fin]; omega)
  have low := (TourCuts.two_crossings rd conn S a b ha (Finset.mem_compl.mp hb)).1
  have zero : (∑ x ∈ S, (F.neighborSet x \ (S : Set (Fin n))).ncard) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    have sub : F.neighborSet x ⊆ (S : Set (Fin n)) := by
      intro y e
      by_contra hy
      exact e.2 (all x y e.1 (fun eq => hy (eq.mp hx)))
    rw [Set.sdiff_eq_empty.mpr sub, Set.ncard_empty]
  omega

/-- The complement of a perfect matching containing the entire cut
would be a 2-factor unable to cross the cut. -/
lemma strong_cut (bip : G.IsBipartite)
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (tf : TwoFactorHamiltonian G)
    (big : ∀ T : Finset (Fin n), 2 ≤ T.card → T.card + 2 ≤ n →
      4 ≤ ∑ x ∈ T, (G.neighborSet x \ (T : Set (Fin n))).ncard)
    (S : Finset (Fin n)) (sz : 3 ≤ S.card) (st : S.card + 3 ≤ n) :
    5 ≤ ∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard := by
  by_contra! h
  have lower := big S (by omega) (by omega)
  have hc : (∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard) = 4 := by omega
  obtain ⟨c⟩ := bip
  apply no_extension reg tf sz st
  refine extend_cut ⟨c⟩ c (independent reg big sz st hc) ?_
  rintro T (rfl | rfl) i X Y
  · exact interior c i reg big st hc
  · have sc : Sᶜ.card = n - S.card := by rw [Finset.card_compl,Fintype.card_fin]
    exact interior c i reg big (by omega) ((flip_cut G S).trans hc)

/-- Two distinct common neighbors give a square. Each of its four
vertices sends at most one edge outside, violating the improved bound. -/
lemma square_free (reg : ∀ v, (G.neighborSet v).ncard = 3) (hn : 7 ≤ n)
    (strong : ∀ S : Finset (Fin n), 3 ≤ S.card → S.card + 3 ≤ n →
      5 ≤ ∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard)
    (a b : Fin n) (ab : a ≠ b) : (G.neighborSet a ∩ G.neighborSet b).ncard ≤ 1 := by
  refine (Set.ncard_le_one (Set.toFinite _)).mpr ?_
  rintro x ⟨ax,bx⟩ y ⟨ay,by'⟩
  by_contra xy
  change G.Adj a x at ax
  change G.Adj a y at ay
  change G.Adj b x at bx
  change G.Adj b y at by'
  let S : Finset (Fin n) := {a,b,x,y}
  have size : S.card = 4 := by
    simp [S,ab,xy,ax.ne,ay.ne,bx.ne,by'.ne]
  have low := strong S (by omega) (by omega)
  have bound (z u v : Fin n) (hu : u ∈ S) (hv : v ∈ S) (ne : u ≠ v)
      (e : G.Adj z u) (f : G.Adj z v) : (G.neighborSet z \ (S : Set (Fin n))).ncard ≤ 1 := by
    have sub : ({u,v} : Set (Fin n)) ⊆ G.neighborSet z ∩ (S : Set (Fin n)) := by
      rintro w (rfl | hw)
      · exact ⟨e,hu⟩
      · obtain rfl : w = v := hw
        exact ⟨f,hv⟩
    have h := Set.ncard_le_ncard sub
    rw [Set.ncard_pair ne] at h
    have p := parts G S z
    rw [reg] at p
    omega
  have high : (∑ z ∈ S, (G.neighborSet z \ (S : Set (Fin n))).ncard) ≤ ∑ _z ∈ S, (1 : ℕ) := by
    refine Finset.sum_le_sum fun z hz => ?_
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact bound _ _ _ (by simp [S]) (by simp [S]) xy ax ay
    · exact bound _ _ _ (by simp [S]) (by simp [S]) xy bx by'
    · exact bound _ _ _ (by simp [S]) (by simp [S]) ab ax.symm bx.symm
    · exact bound _ _ _ (by simp [S]) (by simp [S]) ab ay.symm by'.symm
  simp only [Finset.sum_const,smul_eq_mul,mul_one] at high
  omega

lemma degree_fin (reg : ∀ x, (G.neighborSet x).ncard = 3) (x : Fin n) :
    (G.neighborFinset x).card = 3 := by
  rw [← Set.ncard_coe_finset, G.coe_neighborFinset, reg]

lemma ring_size (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (sq : ∀ a b, a ≠ b → (G.neighborSet a ∩ G.neighborSet b).ncard ≤ 1) (v) :
    ((G.neighborFinset v).biUnion fun x => (G.neighborFinset x).erase v).card = 6 := by
  let f := fun x => (G.neighborFinset x).erase v
  have dj : (↑(G.neighborFinset v) : Set (Fin n)).PairwiseDisjoint f := by
    intro x hx y hy ne
    have vx := (G.mem_neighborFinset v x).mp hx
    have vy := (G.mem_neighborFinset v y).mp hy
    refine Finset.disjoint_left.mpr ?_
    intro z zx zy
    obtain ⟨nz,hx'⟩ := Finset.mem_erase.mp zx
    have hy' := (Finset.mem_erase.mp zy).2
    exact nz ((Set.ncard_le_one (Set.toFinite _)).mp (sq x y ne)
      z ⟨(G.mem_neighborFinset _ _).mp hx',(G.mem_neighborFinset _ _).mp hy'⟩
      v ⟨vx.symm,vy.symm⟩)
  rw [Finset.card_biUnion dj]
  have eq (x) (hx : x ∈ G.neighborFinset v) : (f x).card = 2 := by
    unfold f
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr
      ((G.mem_neighborFinset _ _).mp hx).symm),degree_fin reg]
  rw [Finset.sum_congr rfl eq,Finset.sum_const,degree_fin reg]
  rfl

/-- At distance two from v there are three disjoint pairs, all in the
same color class as v. -/
lemma second_ring {s t : Set (Fin n)} (b : G.IsBipartiteWith s t)
    (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (sq : ∀ a b, a ≠ b → (G.neighborSet a ∩ G.neighborSet b).ncard ≤ 1)
    (v) (hv : v ∈ s.toFinset) :
    7 ≤ s.toFinset.card ∧ (s.toFinset.card = 7 →
      ∀ w ∈ s, w ≠ v → ∃ x, G.Adj v x ∧ G.Adj x w) := by
  let f := fun x => (G.neighborFinset x).erase v
  have size : ((G.neighborFinset v).biUnion f).card = 6 := ring_size reg sq v
  have sub : (G.neighborFinset v).biUnion f ⊆ s.toFinset.erase v := by
    intro z hz
    obtain ⟨x,hx,hz⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨nz,e⟩ := Finset.mem_erase.mp hz
    have xt := isBipartiteWith_neighborSet_subset b (Set.mem_toFinset.mp hv)
      ((G.mem_neighborFinset _ _).mp hx)
    exact Finset.mem_erase.mpr ⟨nz,Set.mem_toFinset.mpr
      (isBipartiteWith_neighborSet_subset b.symm xt ((G.mem_neighborFinset _ _).mp e))⟩
  have h := Finset.card_le_card sub
  rw [size,Finset.card_erase_of_mem hv] at h
  refine ⟨by omega,?_⟩
  intro seven w hw ne
  have eq := Finset.eq_of_subset_of_card_le sub (by rw [size,Finset.card_erase_of_mem hv,seven])
  have mem := Finset.mem_erase.mpr ⟨ne,Set.mem_toFinset.mpr hw⟩
  rw [← eq] at mem
  obtain ⟨x,hx,hxw⟩ := Finset.mem_biUnion.mp mem
  exact ⟨x,(G.mem_neighborFinset _ _).mp hx,(G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hxw).2⟩

/-- At order at most six, both color classes must have size three
and every edge between them must be present. -/
lemma six (bip : G.IsBipartite) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (hn : n ≤ 6) (pos : 0 < n) :
    Nonempty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3)) := by
  obtain ⟨s,t,b⟩ := bip.exists_isBipartiteWith
  obtain ⟨eq,bal⟩ := b.card_eq_of_regular (by decide : 1 ≤ 3) reg
  have univ := b.univ_eq_union_of_pos_degree (by decide : 1 ≤ 3) reg
  have dis := Set.disjoint_left.mp b.disjoint
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < s.toFinset.card by omega)
  have ge := Set.ncard_le_ncard (isBipartiteWith_neighborSet_subset b (Set.mem_toFinset.mp hv))
  have card (Z : Set (Fin n)) : Z.ncard = Z.toFinset.card := by
    rw [← Set.ncard_coe_finset, Set.coe_toFinset]
  rw [reg,card t] at ge
  have ts : t.ncard = 3 := by rw [card]; omega
  have tc : t = sᶜ := by
    ext x
    have h : x ∈ s ∪ t := univ ▸ Set.mem_univ x
    exact ⟨fun ht hs => dis hs ht,fun hs => h.resolve_left hs⟩
  have full (x) (hx : x ∈ s) : G.neighborSet x = t :=
    Set.eq_of_subset_of_ncard_le (isBipartiteWith_neighborSet_subset b hx) (by rw [ts,reg])
  let a : s ≃ Fin 3 := Fintype.equivFinOfCardEq (by rw [← Set.toFinset_card]; omega)
  let d : ↥(sᶜ : Set (Fin n)) ≃ Fin 3 := Fintype.equivFinOfCardEq (by
    rw [← Nat.card_eq_fintype_card]
    change (sᶜ : Set (Fin n)).ncard = 3
    rw [← tc]; exact ts)
  let f := (Equiv.sumCongr a.symm d.symm).trans (Equiv.Set.sumCompl s)
  have adj (x : s) (y : ↥(sᶜ : Set (Fin n))) : G.Adj x.val y.val := by
    change y.val ∈ G.neighborSet x.val
    rw [full _ x.property,tc]
    exact y.property
  have left (x y : s) : ¬ G.Adj x.val y.val :=
    fun e => dis y.property (isBipartiteWith_neighborSet_subset b x.property e)
  have right (x y : ↥(sᶜ : Set (Fin n))) : ¬ G.Adj x.val y.val :=
    fun e => y.property (isBipartiteWith_neighborSet_subset b.symm
      (show x.val ∈ t by rw [tc]; exact x.property) e)
  have iso : completeBipartiteGraph (Fin 3) (Fin 3) ≃g G := by
    refine ⟨f,?_⟩
    rintro (x|x) (y|y)
    · exact iff_of_false (left (a.symm x) (a.symm y)) (by simp [completeBipartiteGraph])
    · exact iff_of_true (adj (a.symm x) (d.symm y)) (by simp [completeBipartiteGraph])
    · exact iff_of_true (adj (a.symm y) (d.symm x)).symm (by simp [completeBipartiteGraph])
    · exact iff_of_false (right (d.symm x) (d.symm y)) (by simp [completeBipartiteGraph])
  exact ⟨iso.symm⟩

/- The seven nonzero binary vectors. The rows below give, for each
linear form, the three nonzero vectors in its kernel. -/
set_option maxHeartbeats 1800000 in
lemma coordinates :
    ∃ e : Fin 7 ≃ FanoVector, ∀ i j : Fin 7,
    (∑ k, (e i).val k * (e j).val k) = 0 ↔
      i = (![1,0,0,0,2,1,3] : Fin 7 → Fin 7) j ∨
      i = (![2,2,1,3,4,5,4] : Fin 7 → Fin 7) j ∨
      i = (![3,5,4,6,6,6,5] : Fin 7 → Fin 7) j := by
  let f : Fin 7 → Fin 3 → ZMod 2 :=
    ![![0,0,1],![1,0,0],![0,1,0],![1,1,0],![1,0,1],![0,1,1],![1,1,1]]
  have nz : ∀ i, f i ≠ 0 := by
    unfold f
    decide
  let g : Fin 7 → FanoVector := fun i => ⟨f i,nz i⟩
  have inj : Function.Injective f := by
    change ∀ ⦃i j⦄, f i = f j → i = j
    unfold f
    decide
  have bij : Function.Bijective g := by
    refine (Fintype.bijective_iff_injective_and_card g).mpr ⟨fun _ _ h => inj (congrArg Subtype.val h),?_⟩
    simp [FanoVector,ZMod.card]
  refine ⟨Equiv.ofBijective g bij,?_⟩
  change ∀ i j, (∑ k, f i k * f j k) = 0 ↔ _
  simp only [Fin.sum_univ_three]
  unfold f
  decide

lemma triple {v a b c : Fin n} (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c) :
    G.neighborSet v = {a,b,c} := by
  refine (Set.eq_of_subset_of_ncard_le ?_ ?_).symm
  · intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · rw [reg,Set.ncard_eq_three.mpr ⟨a,b,c,ab,ac,bc,rfl⟩]

lemma third {v a b : Fin n} (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (ab : a ≠ b) (ha : G.Adj v a) (hb : G.Adj v b) :
    ∃ c, G.neighborSet v = {a,b,c} ∧ G.Adj v c := by
  have ex : ¬ G.neighborSet v ⊆ ({a,b} : Set (Fin n)) := by
    intro sub
    have := Set.ncard_le_ncard sub
    rw [reg,Set.ncard_pair ab] at this
    omega
  obtain ⟨c,hc,h⟩ := Set.not_subset.mp ex
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at h
  exact ⟨c,triple reg ab (Ne.symm h.1) (Ne.symm h.2) ha hb hc,hc⟩

/- Label a color class by a center and the three pairs in its second
ring. The first element of each pair is specified in advance. -/
set_option maxHeartbeats 600000 in
lemma labels {s t : Set (Fin n)} (b : G.IsBipartiteWith s t)
    (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (sq : ∀ a b, a ≠ b → (G.neighborSet a ∩ G.neighborSet b).ncard ≤ 1)
    (size : s.toFinset.card = 7)
    {p u v w a₁ a₂ a₃ : Fin n} (hp : p ∈ s)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (pu : G.Adj p u) (pv : G.Adj p v) (pw : G.Adj p w)
    (n₁ : a₁ ≠ p) (n₂ : a₂ ≠ p) (n₃ : a₃ ≠ p)
    (e₁ : G.Adj u a₁) (e₂ : G.Adj v a₂) (e₃ : G.Adj w a₃) :
    ∃ P : Fin 7 → Fin n, Function.Injective P ∧ (∀ i, P i ∈ s) ∧
      P 0 = p ∧ P 1 = a₁ ∧ P 2 = a₂ ∧ P 3 = a₃ ∧
      G.neighborSet u = {P 0,P 1,P 4} ∧ G.neighborSet v = {P 0,P 2,P 5} ∧
      G.neighborSet w = {P 0,P 3,P 6} := by
  obtain ⟨x,hx,ex⟩ := third reg n₁.symm pu.symm e₁
  obtain ⟨y,hy,ey⟩ := third reg n₂.symm pv.symm e₂
  obtain ⟨z,hz,ez⟩ := third reg n₃.symm pw.symm e₃
  let P : Fin 7 → Fin n := ![p,a₁,a₂,a₃,x,y,z]
  have side {r q} (pr : G.Adj p r) (rq : G.Adj r q) : q ∈ s :=
    isBipartiteWith_neighborSet_subset b.symm (isBipartiteWith_neighborSet_subset b hp pr) rq
  have inside (i) : P i ∈ s := by
    fin_cases i
    · exact hp
    · exact side pu e₁
    · exact side pv e₂
    · exact side pw e₃
    · exact side pu ex
    · exact side pv ey
    · exact side pw ez
  let f : Fin 7 → s := fun i => ⟨P i,inside i⟩
  have onto : Function.Surjective f := by
    rintro ⟨q,hq⟩
    suffices h : ∃ i, P i = q by
      obtain ⟨i,hi⟩ := h
      exact ⟨i,Subtype.ext hi⟩
    by_cases ne : q = p
    · exact ⟨0,ne.symm⟩
    obtain ⟨r,er,hr⟩ := (second_ring b reg sq p (Set.mem_toFinset.mpr hp)).2 size q hq ne
    have mem : r ∈ G.neighborSet p := er
    rw [triple reg uv uw vw pu pv pw] at mem
    have m : q ∈ G.neighborSet r := hr
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at mem
    rcases mem with rfl | rfl | rfl
    · rw [hx] at m
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff,ne,false_or] at m
      exact m.elim (fun h => ⟨1,h.symm⟩) (fun h => ⟨4,h.symm⟩)
    · rw [hy] at m
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff,ne,false_or] at m
      exact m.elim (fun h => ⟨2,h.symm⟩) (fun h => ⟨5,h.symm⟩)
    · rw [hz] at m
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff,ne,false_or] at m
      exact m.elim (fun h => ⟨3,h.symm⟩) (fun h => ⟨6,h.symm⟩)
  have bij := (Fintype.bijective_iff_surjective_and_card f).mpr
    ⟨onto,by rw [Fintype.card_fin,← Set.toFinset_card,size]⟩
  exact ⟨P,fun _ _ h => bij.1 (Subtype.ext h),inside,rfl,rfl,rfl,rfl,hx,hy,hz⟩

lemma table_iso {s t : Set (Fin n)} (b : G.IsBipartiteWith s t) (hn : n = 14)
    {P L : Fin 7 → Fin n} (ip : Function.Injective P) (il : Function.Injective L)
    (ps : ∀ i, P i ∈ s) (lt : ∀ j, L j ∈ t)
    (row : ∀ j : Fin 7, G.neighborSet (L j) =
      {P ((![1,0,0,0,2,1,3] : Fin 7 → Fin 7) j),
       P ((![2,2,1,3,4,5,4] : Fin 7 → Fin 7) j),
       P ((![3,5,4,6,6,6,5] : Fin 7 → Fin 7) j)}) :
    Nonempty (G ≃g heawood) := by
  obtain ⟨e,he⟩ := coordinates
  let f : FanoVector ⊕ FanoVector → Fin n := Sum.elim (P ∘ e.symm) (L ∘ e.symm)
  have dis := Set.disjoint_left.mp b.disjoint
  have inj : Function.Injective f := by
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (e.symm.injective (ip h))
    · change P (e.symm x) = L (e.symm y) at h
      exact (dis (ps _) (h.symm ▸ lt (e.symm y))).elim
    · change L (e.symm x) = P (e.symm y) at h
      exact (dis (ps _) (h ▸ lt (e.symm x))).elim
    · exact congrArg Sum.inr (e.symm.injective (il h))
  have bij : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,?_⟩
    rw [Fintype.card_sum,← Fintype.card_congr e,Fintype.card_fin,Fintype.card_fin,hn]
  have lr (x y : FanoVector) :
      G.Adj (P (e.symm x)) (L (e.symm y)) ↔ heawood.Adj (.inl x) (.inr y) := by
    obtain ⟨i,rfl⟩ := e.surjective x
    obtain ⟨j,rfl⟩ := e.surjective y
    rw [e.symm_apply_apply,e.symm_apply_apply,G.adj_comm,← mem_neighborSet,row]
    simp [heawood, fromRel_adj, he, ip.eq_iff]
  have iso : heawood ≃g G := by
    refine ⟨Equiv.ofBijective f bij,?_⟩
    rintro (x|x) (y|y)
    · apply iff_of_false _ (by simp [heawood,fromRel_adj])
      exact fun g => dis (ps (e.symm y)) (isBipartiteWith_neighborSet_subset b (ps (e.symm x)) g)
    · exact lr x y
    · exact (G.adj_comm _ _).trans ((lr y x).trans (heawood.adj_comm _ _))
    · apply iff_of_false _ (by simp [heawood,fromRel_adj])
      exact fun g => dis (isBipartiteWith_neighborSet_subset b.symm (lt (e.symm x)) g) (lt (e.symm y))
  exact ⟨iso.symm⟩

/- Four lines are known. Each remaining line is the third line on a
specified point. It also contains each of the two points missed by
the first two lines on that point. -/
set_option maxHeartbeats 650000 in
lemma finish_labels {s t : Set (Fin n)} (b : G.IsBipartiteWith s t)
    (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (sq : ∀ a b, a ≠ b → (G.neighborSet a ∩ G.neighborSet b).ncard ≤ 1)
    (hn : n = 14) (size : s.toFinset.card = 7)
    {P L : Fin 7 → Fin n} (ip : Function.Injective P) (il : Function.Injective L)
    (ps : ∀ i, P i ∈ s) (lt : ∀ j, L j ∈ t)
    (r₀ : G.neighborSet (L 0) = {P 1,P 2,P 3})
    (r₁ : G.neighborSet (L 1) = {P 0,P 2,P 5})
    (r₂ : G.neighborSet (L 2) = {P 0,P 1,P 4})
    (r₃ : G.neighborSet (L 3) = {P 0,P 3,P 6})
    (c₁ : G.neighborSet (P 1) = {L 0,L 2,L 5})
    (c₂ : G.neighborSet (P 2) = {L 0,L 1,L 4})
    (c₃ : G.neighborSet (P 3) = {L 0,L 3,L 6}) : Nonempty (G ≃g heawood) := by
  have force (i j k u v : Fin 7)
      (col : G.neighborSet (P i) = {L 0,L j,L k})
      (iu : i ≠ u) (iv : i ≠ v) (uv : u ≠ v)
      (u₀ : P u ∉ G.neighborSet (L 0)) (uj : P u ∉ G.neighborSet (L j))
      (v₀ : P v ∉ G.neighborSet (L 0)) (vj : P v ∉ G.neighborSet (L j)) :
      G.neighborSet (L k) = {P i,P u,P v} := by
    have find (w) (iw : i ≠ w)
        (w₀ : P w ∉ G.neighborSet (L 0)) (wj : P w ∉ G.neighborSet (L j)) :
        G.Adj (L k) (P w) := by
      obtain ⟨z,hz,g⟩ := (second_ring b reg sq (P i) (Set.mem_toFinset.mpr (ps i))).2
        size (P w) (ps w) (ip.ne iw.symm)
      rw [← mem_neighborSet,col,Set.mem_insert_iff,Set.mem_insert_iff,Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact (w₀ g).elim
      · exact (wj g).elim
      · exact g
    refine triple reg (ip.ne iu) (ip.ne iv) (ip.ne uv) ?_ (find u iu u₀ uj) (find v iv v₀ vj)
    rw [adj_comm,← mem_neighborSet,col]
    simp
  have r₄ := force 2 1 4 4 6 c₂ (by decide) (by decide) (by decide)
    (by simp [r₀,ip.eq_iff]) (by simp [r₁,ip.eq_iff]) (by simp [r₀,ip.eq_iff]) (by simp [r₁,ip.eq_iff])
  have r₅ := force 1 2 5 5 6 c₁ (by decide) (by decide) (by decide)
    (by simp [r₀,ip.eq_iff]) (by simp [r₂,ip.eq_iff]) (by simp [r₀,ip.eq_iff]) (by simp [r₂,ip.eq_iff])
  have r₆ := force 3 3 6 4 5 c₃ (by decide) (by decide) (by decide)
    (by simp [r₀,ip.eq_iff]) (by simp [r₃,ip.eq_iff]) (by simp [r₀,ip.eq_iff]) (by simp [r₃,ip.eq_iff])
  refine table_iso b hn ip il ps lt ?_
  intro j
  fin_cases j
  · exact r₀
  · exact r₁
  · exact r₂
  · exact r₃
  · exact r₄
  · exact r₅
  · exact r₆

/- Pick a line with points a,b,c and a point p off the line. The three
lines joining p to a,b,c are distinct. Label the points from p and
the lines from the chosen line, using the same second-ring argument. -/
set_option maxHeartbeats 600000 in
lemma fourteen {s t : Set (Fin n)} (bip : G.IsBipartiteWith s t)
    (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (sq : ∀ a b, a ≠ b → (G.neighborSet a ∩ G.neighborSet b).ncard ≤ 1)
    (hn : n = 14) : Nonempty (G ≃g heawood) := by
  obtain ⟨eq,bal⟩ := bip.card_eq_of_regular (by decide : 1 ≤ 3) reg
  have cs : s.toFinset.card = 7 := by omega
  have ct : t.toFinset.card = 7 := by omega
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0 < t.toFinset.card by omega)
  have wt := Set.mem_toFinset.mp hw
  obtain ⟨a,b,c,ab,ac,bc,line⟩ := Set.ncard_eq_three.mp (reg w)
  have wa : G.Adj w a := by rw [← mem_neighborSet,line]; simp
  have wb : G.Adj w b := by rw [← mem_neighborSet,line]; simp
  have wc : G.Adj w c := by rw [← mem_neighborSet,line]; simp
  have miss : ¬ s ⊆ G.neighborSet w := by
    intro sub
    have h := Set.ncard_le_ncard sub
    have card : s.ncard = 7 := by rw [← Set.coe_toFinset s, Set.ncard_coe_finset]; exact cs
    rw [reg,card] at h
    omega
  obtain ⟨p,hp,np⟩ := Set.not_subset.mp miss
  have ring := (second_ring bip reg sq p (Set.mem_toFinset.mpr hp)).2 cs
  have pt {u} (e : G.Adj w u) : u ≠ p := fun h => np (h ▸ e)
  have join {u} (e : G.Adj w u) := ring u
    (isBipartiteWith_neighborSet_subset bip.symm wt e) (pt e)
  obtain ⟨x,px,xa⟩ := join wa
  obtain ⟨y,py,yb⟩ := join wb
  obtain ⟨z,pz,zc⟩ := join wc
  have off {u} (e : G.Adj p u) : u ≠ w := fun h => np (h ▸ e.symm)
  have diff {u v i j} (pu : G.Adj p u) (ui : G.Adj u i) (vj : G.Adj v j)
      (wi : G.Adj w i) (wj : G.Adj w j) (ij : i ≠ j) : u ≠ v := by
    rintro rfl
    exact ij ((Set.ncard_le_one (Set.toFinite _)).mp (sq _ _ (off pu)) i ⟨ui,wi⟩ j ⟨vj,wj⟩)
  obtain ⟨P,ip,ps,p₀,p₁,p₂,p₃,xr,yr,zr⟩ :=
    labels bip reg sq cs hp (diff px xa yb wa wb ab) (diff px xa zc wa wc ac)
      (diff py yb zc wb wc bc) px py pz (pt wa) (pt wb) (pt wc) xa yb zc
  obtain ⟨L,il,lt,l₀,l₁,l₂,l₃,br,ar,cr⟩ :=
    labels bip.symm reg sq ct wt ab.symm bc ac wb wa wc
      (off py) (off px) (off pz) yb.symm xa.symm zc.symm
  refine finish_labels bip reg sq hn cs ip il ps lt ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [l₀,p₁,p₂,p₃,line]
  · rw [l₁,yr]
  · rw [l₂,xr]
  · rw [l₃,zr]
  · rw [p₁,ar]
  · rw [p₂,br]
  · rw [p₃,cr]

/-- On a six-cycle two distinct vertices with a common neighbor must
lie two steps apart. The square exclusion determines that neighbor. -/
lemma common_hex (c : G.Coloring (Fin 2))
    (sq : ∀ a b, a ≠ b → (G.neighborSet a ∩ G.neighborSet b).ncard ≤ 1)
    (f : Fin 6 ↪ Fin n) (cyc : ∀ i, G.Adj (f i) (f (i + 1)))
    {i j : Fin 6} (ne : i ≠ j) {x} (a : G.Adj (f i) x) (b : G.Adj (f j) x) :
    x = f (i+1) ∨ x = f (i-1) := by
  have back (k : Fin 6) : G.Adj (f k) (f (k-1)) := by
    simpa using (cyc (k-1)).symm
  have eq : c (f i) = c (f j) := by
    have := c.valid a
    have := c.valid b
    omega
  have unique := (Set.ncard_le_one (Set.toFinite _)).mp (sq _ _ (f.injective.ne ne)) x ⟨a,b⟩
  have cases : ∀ u v : Fin 6, u ≠ v → v = u+1 ∨ v = u-1 ∨ u+1 = v-1 ∨
      u-1 = v+1 ∨ u+1+1 = v-1 := by decide
  rcases cases i j ne with rfl | rfl | h | h | h
  · exact (c.valid (cyc i) eq).elim
  · exact (c.valid (back i) eq).elim
  · exact .inl (unique _ ⟨cyc i, by rw [h]; exact back j⟩)
  · exact .inr (unique _ ⟨back i, by rw [h]; exact cyc j⟩)
  · have e := c.valid (cyc i)
    have g := c.valid (cyc (i+1))
    rw [h] at g
    have := c.valid (back j)
    omega

/-- The cut of the cycle consists of six independent edges. -/
lemma hex_cut (c : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (sq : ∀ a b, a ≠ b → (G.neighborSet a ∩ G.neighborSet b).ncard ≤ 1)
    (f : Fin 6 ↪ Fin n) (cyc : ∀ i, G.Adj (f i) (f (i + 1)))
    (hs : S = Finset.univ.image f) :
    (∀ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard = 1) ∧
    (∀ {x y z}, G.Adj x y → G.Adj x z →
      ¬ (x ∈ S ↔ y ∈ S) → ¬ (x ∈ S ↔ z ∈ S) → y = z) := by
  have mem (i : Fin 6) : f i ∈ S := hs ▸ Finset.mem_image_of_mem f (Finset.mem_univ _)
  have out (x) (hx : x ∈ S) : (G.neighborSet x \ (S : Set (Fin n))).ncard = 1 := by
    rw [hs] at hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    have pair : G.neighborSet (f i) ∩ (S : Set (Fin n)) = {f (i+1),f (i-1)} := by
      ext y
      constructor
      · rintro ⟨e,hy⟩
        change y ∈ S at hy
        rw [hs] at hy
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
        by_cases h : i = j+1
        · exact Or.inr (by rw [h,add_sub_cancel_right]; rfl)
        exact common_hex c sq f cyc h e (cyc j).symm
      · rintro (rfl | h)
        · exact ⟨cyc i,mem _⟩
        obtain rfl : y = f (i-1) := h
        exact ⟨by simpa using (cyc (i-1)).symm,mem _⟩
    have ne : ∀ i : Fin 6, i+1 ≠ i-1 := by decide
    have p := parts G S (f i)
    rw [pair, Set.ncard_pair (f.injective.ne (ne i)), reg] at p
    omega
  refine ⟨out,?_⟩
  intro x y z e g ey ez
  by_cases hx : x ∈ S
  · exact (Set.ncard_le_one (Set.toFinite _)).mp (out x hx).le
      y ⟨e,fun hy => ey (iff_of_true hx hy)⟩ z ⟨g,fun hz => ez (iff_of_true hx hz)⟩
  have hy : y ∈ S := Classical.byContradiction fun h => ey (iff_of_false hx h)
  have hz : z ∈ S := Classical.byContradiction fun h => ez (iff_of_false hx h)
  rw [hs] at hy hz
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
  by_contra h
  rcases common_hex c sq f cyc (fun eq => h (congrArg f eq)) e.symm g.symm with rfl | rfl
  · exact hx (mem _)
  · exact hx (mem _)

/-- Outside a hexagon each color has three vertices on the cut.
Removing those leaves exactly n/2 - 6 vertices of each color. -/
lemma exterior (c : G.Coloring (Fin 2)) (i : Fin 2)
    (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (size : S.card = 6)
    (out : ∀ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard = 1)
    (indep : ∀ {x y z}, G.Adj x y → G.Adj x z →
      ¬ (x ∈ S ↔ y ∈ S) → ¬ (x ∈ S ↔ z ∈ S) → y = z)
    {u v} (hu : u ∈ S) (hv : v ∈ S) (uv : G.Adj u v) :
    2 * (Sᶜ.filter (fun z => c z = i)).card + 6 = n ∧
    2 * (Sᶜ.filter (fun z => c z = i ∧ ∀ w, G.Adj z w → w ∈ Sᶜ)).card + 12 = n := by
  let T := Sᶜ
  let A := T.filter fun z => c z = i
  let B := T.filter fun z => ¬ c z = i
  let d := fun x => (G.neighborSet x \ (T : Set (Fin n))).ncard
  have ha := partition_count reg T A B (by
    intro x hx y e
    have eq : c x = i := (Finset.mem_filter.mp hx).2
    have ne : c y ≠ i := fun hy => c.valid e (eq.trans hy.symm)
    simp [B,ne])
  have hb := partition_count reg T B A (by
    intro x hx y e
    have ne : c x ≠ i := (Finset.mem_filter.mp hx).2
    have eq : c y = i := by have := c.valid e; omega
    simp [A,eq])
  rw [swap] at hb
  have tot : (∑ x ∈ A, d x) + (∑ x ∈ B, d x) = 6 := by
    rw [Finset.sum_filter_add_sum_filter_not]
    unfold d T
    rw [flip_cut,Finset.sum_congr rfl out]
    simp [size]
  have pos (x) (hx : x ∈ S) : ∃ y ∈ T, c x ≠ c y ∧ 1 ≤ d y := by
    obtain ⟨y,e,hy⟩ := Set.nonempty_of_ncard_ne_zero (show
      (G.neighborSet x \ (S : Set (Fin n))).ncard ≠ 0 by rw [out x hx]; decide)
    exact ⟨y,Finset.mem_compl.mpr hy,c.valid e,
      Nat.one_le_iff_ne_zero.mpr (Set.ncard_ne_zero_of_mem
        ⟨G.adj_symm e,fun h => Finset.mem_compl.mp h hx⟩)⟩
  obtain ⟨y,hy,ny,dy⟩ := pos u hu
  obtain ⟨z,hz,nz,dz⟩ := pos v hv
  have ne := c.valid uv
  have both : 1 ≤ ∑ x ∈ A, d x ∧ 1 ≤ ∑ x ∈ B, d x := by
    have bound (X : Finset (Fin n)) (x) (hx : x ∈ X) (p : 1 ≤ d x) :
        1 ≤ ∑ a ∈ X, d a :=
      p.trans (Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) hx)
    by_cases h : c y = i
    · exact ⟨bound A y (Finset.mem_filter.mpr ⟨hy,h⟩) dy,
        bound B z (Finset.mem_filter.mpr ⟨hz,by omega⟩) dz⟩
    · exact ⟨bound A z (Finset.mem_filter.mpr ⟨hz,by omega⟩) dz,
        bound B y (Finset.mem_filter.mpr ⟨hy,h⟩) dy⟩
  have ct : A.card + B.card + 6 = n := by
    rw [Finset.card_filter_add_card_filter_not,Finset.card_compl,Fintype.card_fin,size]
    have := Finset.card_le_univ S
    rw [Fintype.card_fin] at this
    omega
  let free := fun x => ∀ y, G.Adj x y → y ∈ T
  have part := Finset.card_filter_add_card_filter_not (s := A) free
  have eq : (A.filter (fun x => ¬free x)).card = ∑ x ∈ A, d x := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun x hx => ?_
    have xt : x ∈ T := (Finset.mem_filter.mp hx).1
    split
    next h =>
      have atMost : d x ≤ 1 := by
        refine (Set.ncard_le_one (Set.toFinite _)).mpr ?_
        rintro a ⟨xa,na⟩ b ⟨xb,nb⟩
        exact indep xa xb (fun e => na (Finset.mem_compl.mpr (mt e.mpr (Finset.mem_compl.mp xt))))
          (fun e => nb (Finset.mem_compl.mpr (mt e.mpr (Finset.mem_compl.mp xt))))
      unfold free at h
      push Not at h
      obtain ⟨w,e,hw⟩ := h
      exact Nat.le_antisymm (Nat.one_le_iff_ne_zero.mpr (Set.ncard_ne_zero_of_mem ⟨e,hw⟩)) atMost
    next h =>
      have sub : G.neighborSet x ⊆ (T : Set (Fin n)) := not_not.mp h
      unfold d
      rw [Set.sdiff_eq_empty.mpr sub, Set.ncard_empty]
  change 2 * A.card + 6 = n ∧ 2 * (T.filter (fun z => c z = i ∧ free z)).card + 12 = n
  rw [← Finset.filter_filter]
  change 2 * A.card + 6 = n ∧ 2 * (A.filter free).card + 12 = n
  unfold d at *
  omega

/-- Two points have at least five neighbors and three have at least
six, by inclusion-exclusion. Neither can attain surplus two. -/
lemma sizes (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (sq : ∀ a b, a ≠ b → (G.neighborSet a ∩ G.neighborSet b).ncard ≤ 1)
    (all : ∀ x ∈ U, ∀ y, G.Adj x y → y ∈ V)
    (non : U.Nonempty) (tight : V.card ≤ U.card + 2) :
    U.card = 1 ∨ 4 ≤ U.card := by
  have two (x y) (ne : x ≠ y) : 5 ≤ (G.neighborSet x ∪ G.neighborSet y).ncard := by
    have := sq x y ne
    have h := Set.ncard_union_add_ncard_inter (G.neighborSet x) (G.neighborSet y)
    rw [reg,reg] at h
    omega
  by_contra! h
  have := Finset.card_pos.mpr non
  have cases : U.card = 2 ∨ U.card = 3 := by omega
  rcases cases with a | a
  · obtain ⟨x,y,ne,rfl⟩ := Finset.card_eq_two.mp a
    have sub : G.neighborSet x ∪ G.neighborSet y ⊆ (V : Set (Fin n)) :=
      Set.union_subset (fun _ e => all x (by simp) _ e) (fun _ e => all y (by simp) _ e)
    have bound := (two x y ne).trans (Set.ncard_le_ncard sub)
    rw [Set.ncard_coe_finset] at bound
    omega
  · obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := Finset.card_eq_three.mp a
    have sub : (G.neighborSet x ∪ G.neighborSet y) ∪ G.neighborSet z ⊆ (V : Set (Fin n)) :=
      Set.union_subset (Set.union_subset (fun _ e => all x (by simp) _ e)
        (fun _ e => all y (by simp) _ e)) (fun _ e => all z (by simp) _ e)
    have bound := Set.ncard_le_ncard sub
    rw [Set.ncard_coe_finset] at bound
    have le := Set.ncard_union_add_ncard_inter (G.neighborSet x ∪ G.neighborSet y) (G.neighborSet z)
    rw [Set.union_inter_distrib_right,reg] at le
    have := (Set.ncard_union_le _ _).trans (Nat.add_le_add (sq x z xz) (sq y z yz))
    have := two x y xy
    omega

/-- Two opposite-color sets with no edge between them must leave room
for at least two extra neighbors on each side. At equality the two
neighborhoods are determined by the sets. -/
lemma tight_side (c : G.Coloring (Fin 2)) (i j : Fin 2) (ij : i ≠ j)
    (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (sq : ∀ a b, a ≠ b → (G.neighborSet a ∩ G.neighborSet b).ncard ≤ 1)
    (big : ∀ T : Finset (Fin n), 2 ≤ T.card → T.card + 2 ≤ n →
      4 ≤ ∑ x ∈ T, (G.neighborSet x \ (T : Set (Fin n))).ncard)
    (st : S.card + 6 = n) (half : 2 * (S.filter (fun z => c z = j)).card + 6 = n)
    (one : ∀ x ∈ U, c x = i) (other : ∀ y ∈ V, c y = j)
    (sub : U ⊆ S) (vs : V ⊆ S) (non : U.Nonempty)
    (free : ∀ x ∈ U, ∀ y, G.Adj x y → y ∈ S)
    (anti : ∀ x ∈ U, ∀ y ∈ V, ¬ G.Adj x y)
    (ge : n ≤ 2 * (U.card + V.card) + 10) :
    n = 2 * (U.card + V.card) + 10 ∧ (U.card = 1 ∨ 4 ≤ U.card) ∧
      (⋃ x ∈ (U : Set (Fin n)), G.neighborSet x).ncard = U.card + 2 := by
  let N := (⋃ x ∈ (U : Set (Fin n)), G.neighborSet x).toFinset
  have adj (x) (hx : x ∈ U) (y) (e : G.Adj x y) : y ∈ N :=
    Set.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨hx,e⟩⟩)
  have link (y) (hy : y ∈ N) : ∃ x ∈ U, G.Adj x y := by
    obtain ⟨x,h⟩ := Set.mem_iUnion.mp (Set.mem_toFinset.mp hy)
    obtain ⟨hx,e⟩ := Set.mem_iUnion.mp h
    exact ⟨x,hx,e⟩
  have ns : N ⊆ S := by
    intro y hy
    obtain ⟨x,hx,e⟩ := link y hy
    exact free x hx y e
  have col (y) (hy : y ∈ N) : c y ≠ i := by
    obtain ⟨x,hx,e⟩ := link y hy
    exact fun eq => c.valid e ((one x hx).trans eq.symm)
  have m := Finset.card_le_card (Finset.union_subset sub ns)
  have low := gain c i reg big one col adj non (by omega)
  have dj : Disjoint N V := by
    refine Finset.disjoint_left.mpr ?_
    intro y hy hv
    obtain ⟨x,hx,e⟩ := link y hy
    exact anti x hx y hv e
  have inc : N ∪ V ⊆ S.filter (fun z => c z = j) := by
    refine Finset.union_subset ?_ (fun y h => Finset.mem_filter.mpr ⟨vs h,other y h⟩)
    exact fun y h => Finset.mem_filter.mpr ⟨ns h,by have := col y h; omega⟩
  have high := Finset.card_le_card inc
  rw [Finset.card_union_of_disjoint dj] at high
  refine ⟨by omega,sizes reg sq adj non (by omega),?_⟩
  have eq : N.card = U.card + 2 := by omega
  rw [← eq,← Set.ncard_coe_finset,Set.coe_toFinset]

/-- In a counterexample every six-cycle must exhibit this extremal
obstruction. A failure of Hall on one residual color gives X. Take
Z to be all vertices of the other residual color missed by X. -/
lemma obstruction (c : G.Coloring (Fin 2)) (large : 18 ≤ n)
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (tf : TwoFactorHamiltonian G)
    (sq : ∀ a b, a ≠ b → (G.neighborSet a ∩ G.neighborSet b).ncard ≤ 1)
    (big : ∀ T : Finset (Fin n), 2 ≤ T.card → T.card + 2 ≤ n →
      4 ≤ ∑ x ∈ T, (G.neighborSet x \ (T : Set (Fin n))).ncard)
    (f : Fin 6 ↪ Fin n) (cyc : ∀ i, G.Adj (f i) (f (i + 1))) :
    ∃ X Z : Finset (Fin n),
      n = 2 * (X.card + Z.card) + 10 ∧
      (X.card = 1 ∨ 4 ≤ X.card) ∧ (Z.card = 1 ∨ 4 ≤ Z.card) ∧
      (∀ x ∈ X ∪ Z, ∀ k, x ≠ f k ∧ ¬ G.Adj x (f k)) ∧
      (∀ x ∈ X, ∀ z ∈ Z, c x ≠ c z ∧ ¬ G.Adj x z) ∧
      (⋃ x ∈ (X : Set (Fin n)), G.neighborSet x).ncard = X.card + 2 ∧
      (⋃ z ∈ (Z : Set (Fin n)), G.neighborSet z).ncard = Z.card + 2 := by
  let S := Finset.univ.image f
  have mem (k) : f k ∈ S := Finset.mem_image_of_mem f (Finset.mem_univ _)
  have size : S.card = 6 := by
    unfold S
    rw [Finset.card_image_of_injective _ f.injective]
    simp
  obtain ⟨out,indep⟩ := hex_cut c reg sq f cyc (S := S) rfl
  have counts (i) := exterior c i reg size out indep (mem 0) (mem (0+1)) (cyc 0)
  have st : Sᶜ.card + 6 = n := by rw [Finset.card_compl,Fintype.card_fin,size]; omega
  by_contra no
  apply no_extension reg tf (S := S) (by omega) (by omega)
  refine extend_cut ⟨c⟩ c indep ?_
  rintro T (rfl | rfl) i X Y one sub free keep
  · by_cases h : X.Nonempty
    · obtain ⟨x,hx⟩ := h
      have inc : G.neighborSet x ⊆ (S : Set (Fin n)) := fun y e => free x hx y e
      have p := out x (sub hx)
      rw [Set.sdiff_eq_empty.mpr inc,Set.ncard_empty] at p
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  · by_contra! fail
    obtain ⟨j,hj⟩ := exists_ne i
    let R := fun k => Sᶜ.filter (fun z => c z = k ∧ ∀ w, G.Adj z w → w ∈ Sᶜ)
    have bal (k) : 2 * (R k).card + 12 = n := (counts k).2
    have xi : X ⊆ R i := fun x hx => Finset.mem_filter.mpr ⟨sub hx,one x hx,free x hx⟩
    let Z := R j \ Y
    have low : (R j).card ≤ Z.card + Y.card := by
      have inc : R j ⊆ Z ∪ Y := by
        intro z hz
        by_cases h : z ∈ Y
        · exact Finset.mem_union_right _ h
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz,h⟩)
      exact (Finset.card_le_card inc).trans (Finset.card_union_le _ _)
    have high := Finset.card_le_card xi
    have := bal i
    have := bal j
    have ge : n ≤ 2 * (X.card + Z.card) + 10 := by omega
    have prop (z) (hz : z ∈ Z) := Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1
    have zs : Z ⊆ Sᶜ := fun z hz => (prop z hz).1
    have other (z) (hz : z ∈ Z) : c z = j := (prop z hz).2.1
    have rest (z) (hz : z ∈ Z) : ∀ w, G.Adj z w → w ∈ Sᶜ := (prop z hz).2.2
    have anti (x) (hx : x ∈ X) (z) (hz : z ∈ Z) : ¬ G.Adj x z :=
      fun e => (Finset.mem_sdiff.mp hz).2 (keep x hx z e (rest z hz))
    obtain ⟨eq,a,p⟩ := tight_side c i j hj.symm reg sq big st (counts j).1 one other
      sub zs (Finset.card_pos.mp (by omega)) free anti ge
    obtain ⟨_,b,q⟩ := tight_side c j i hj reg sq big st (counts i).1 other one
      zs sub (Finset.card_pos.mp (by omega)) rest (fun z hz x hx e => anti x hx z hz e.symm)
      (by omega)
    apply no
    refine ⟨X,Z,eq,a,b,?_,?_,p,q⟩
    · intro x hx k
      have far : x ∈ Sᶜ ∧ ∀ w, G.Adj x w → w ∈ Sᶜ := by
        rcases Finset.mem_union.mp hx with h | h
        · exact ⟨sub h,free x h⟩
        · exact ⟨zs h,rest x h⟩
      exact ⟨fun h => Finset.mem_compl.mp far.1 (h.symm ▸ mem k),
        fun e => Finset.mem_compl.mp (far.2 _ e) (mem k)⟩
    · intro x hx z hz
      exact ⟨by rw [one x hx,other z hz]; exact hj.symm,anti x hx z hz⟩

lemma make_hex {s t : Set (Fin n)} (b : G.IsBipartiteWith s t)
    {v a x w y d} (va : G.Adj v a) (ax : G.Adj a x) (xw : G.Adj x w)
    (wy : G.Adj w y) (yd : G.Adj y d) (dv : G.Adj d v)
    (hv : v ∈ s) (vx : v ≠ x) (vy : v ≠ y) (xy : x ≠ y)
    (aw : a ≠ w) (ad : a ≠ d) (wd : w ≠ d) :
    ∃ f : Fin 6 ↪ Fin n, (∀ i, G.Adj (f i) (f (i + 1))) ∧
      f 0 = v ∧ f 1 = a ∧ f 2 = x ∧ f 3 = w ∧ f 4 = y ∧ f 5 = d := by
  have ha := isBipartiteWith_neighborSet_subset b hv va
  have hx := isBipartiteWith_neighborSet_subset b.symm ha ax
  have hw := isBipartiteWith_neighborSet_subset b hx xw
  have hy := isBipartiteWith_neighborSet_subset b.symm hw wy
  have hd := isBipartiteWith_neighborSet_subset b hy yd
  have ne {i j} (hi : i ∈ s) (hj : j ∈ t) : i ≠ j :=
    fun h => Set.disjoint_left.mp b.disjoint hi (h.symm ▸ hj)
  let f : Fin 6 → Fin n := ![v,a,x,w,y,d]
  have inj : Function.Injective f := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [f, vx, vy, xy, aw, ad, wd, Ne.symm vx, Ne.symm vy, Ne.symm xy,
        Ne.symm aw, Ne.symm ad, Ne.symm wd, ne hv ha, ne hv hw, ne hv hd,
        ne hx ha, ne hx hw, ne hx hd, ne hy ha, ne hy hw, ne hy hd,
        (ne hv ha).symm, (ne hv hw).symm, (ne hv hd).symm, (ne hx ha).symm,
        (ne hx hw).symm, (ne hx hd).symm, (ne hy ha).symm, (ne hy hw).symm,
        (ne hy hd).symm]
  refine ⟨⟨f,inj⟩,?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  intro i
  fin_cases i
  · exact va
  · exact ax
  · exact xw
  · exact wy
  · exact yd
  · exact dv

/-- Below order 30 the six second neighbors cannot all give disjoint
pairs of third neighbors outside the first ring. A collision produces
a hexagon. -/
lemma below_thirty {s t : Set (Fin n)} (b : G.IsBipartiteWith s t)
    (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (sq : ∀ a b, a ≠ b → (G.neighborSet a ∩ G.neighborSet b).ncard ≤ 1)
    (v) (hv : v ∈ s) (h : n < 30) :
    ∃ f : Fin 6 ↪ Fin n, ∀ i, G.Adj (f i) (f (i + 1)) := by
  by_contra no
  let R := (G.neighborFinset v).biUnion fun a => (G.neighborFinset a).erase v
  let P := fun x => G.neighborFinset x \ G.neighborFinset v
  have link (x) (hx : x ∈ R) : x ≠ v ∧ ∃ a, G.Adj v a ∧ G.Adj a x := by
    obtain ⟨a,ha,e⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨ne,g⟩ := Finset.mem_erase.mp e
    exact ⟨ne,a,(G.mem_neighborFinset _ _).mp ha,(G.mem_neighborFinset _ _).mp g⟩
  have edge {w x} (hw : w ∈ P x) : G.Adj x w ∧ ¬ G.Adj v w := by
    simpa [P] using hw
  have dj : (R : Set (Fin n)).PairwiseDisjoint P := by
    intro x hx y hy xy
    refine Finset.disjoint_left.mpr ?_
    intro w wx wy
    obtain ⟨nx,a,va,ax⟩ := link x hx
    obtain ⟨ny,d,vd,dy⟩ := link y hy
    obtain ⟨xw,vw⟩ := edge wx
    have yw := (edge wy).1
    have aw : a ≠ w := fun e => vw (e ▸ va)
    have wd : w ≠ d := fun e => vw (e.symm ▸ vd)
    have ad : a ≠ d := by
      rintro rfl
      exact aw ((Set.ncard_le_one (Set.toFinite _)).mp (sq x y xy)
        a ⟨ax.symm,dy.symm⟩ w ⟨xw,yw⟩)
    obtain ⟨f,hf,_⟩ := make_hex b va ax xw yw.symm dy.symm vd.symm hv nx.symm ny.symm xy aw ad wd
    exact no ⟨f,hf⟩
  have size : R.card = 6 := ring_size reg sq v
  have low : 12 ≤ (R.biUnion P).card := by
    rw [Finset.card_biUnion dj]
    calc
      12 = ∑ _x ∈ R, (2 : ℕ) := by simp [size]
      _ ≤ _ := by
        refine Finset.sum_le_sum fun x hx => ?_
        have le := sq x v (link x hx).1
        have ct := parts G (G.neighborFinset v) x
        rw [coe_neighborFinset,reg] at ct
        unfold P
        rw [← Set.ncard_coe_finset,Finset.coe_sdiff,coe_neighborFinset,coe_neighborFinset]
        omega
  have sub : R.biUnion P ⊆ t.toFinset \ G.neighborFinset v := by
    intro w hw
    obtain ⟨x,hx,p⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨_,a,va,ax⟩ := link x hx
    have ha := isBipartiteWith_neighborSet_subset b hv va
    have xs := isBipartiteWith_neighborSet_subset b.symm ha ax
    exact Finset.mem_sdiff.mpr ⟨Set.mem_toFinset.mpr
      (isBipartiteWith_neighborSet_subset b xs (edge p).1),(Finset.mem_sdiff.mp p).2⟩
  have inc : G.neighborFinset v ⊆ t.toFinset := fun w hw =>
    Set.mem_toFinset.mpr (isBipartiteWith_neighborSet_subset b hv ((G.mem_neighborFinset _ _).mp hw))
  have hi := Finset.card_le_card sub
  rw [Finset.card_sdiff_of_subset inc,degree_fin reg] at hi
  obtain ⟨eq,bal⟩ := b.card_eq_of_regular (by decide : 1 ≤ 3) reg
  omega

lemma unique_common
    (sq : ∀ a b, a ≠ b → (G.neighborSet a ∩ G.neighborSet b).ncard ≤ 1)
    {x y a b} (ne : x ≠ y) (xa : G.Adj x a) (ya : G.Adj y a)
    (xb : G.Adj x b) (yb : G.Adj y b) : a = b :=
  (Set.ncard_le_one (Set.toFinite _)).mp (sq x y ne) a ⟨xa,ya⟩ b ⟨xb,yb⟩

/-- At order 22, if five points meet only seven lines, any other
point meets at most one of those lines. Otherwise three of the four
remaining lines would have at most five neighbors. -/
lemma thin (c : G.Coloring (Fin 2)) (i : Fin 2) (order : n = 22)
    (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (sq : ∀ a b, a ≠ b → (G.neighborSet a ∩ G.neighborSet b).ncard ≤ 1)
    (cu : U.card = 5) (cv : V.card = 7)
    (one : ∀ x ∈ U, c x = i) (other : ∀ y ∈ V, c y ≠ i)
    (all : ∀ x ∈ U, ∀ y, G.Adj x y → y ∈ V)
    {x a b} (nx : x ∉ U) (ha : a ∈ V) (hb : b ∈ V) (xa : G.Adj x a) (xb : G.Adj x b) :
    a = b := by
  by_contra ab
  let A := Finset.univ.filter (fun z => c z = i)
  let B := Finset.univ.filter (fun z => ¬c z = i)
  have col {z w} (h : c z ≠ i) (e : G.Adj z w) : c w = i := by
    have := c.valid e
    omega
  have bal : G.IsBipartiteWith (A : Set (Fin n)) (B : Set (Fin n)) := by
    constructor
    · exact Set.disjoint_left.mpr fun _ h k => (Finset.mem_filter.mp k).2 (Finset.mem_filter.mp h).2
    · intro z w e
      by_cases h : c z = i
      · exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun hw => c.valid e (h.trans hw.symm)⟩⟩
      · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,col h e⟩⟩
  obtain ⟨eq,ct⟩ := bal.card_eq_of_regular (by decide : 1 ≤ 3) reg
  simp only [Finset.toFinset_coe] at eq ct
  have us : insert x U ⊆ A := by
    intro z hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact col (other a ha) xa.symm
    · exact one z hz
  have vs : V ⊆ B := fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _,other z hz⟩
  let T := A \ insert x U
  have ts : T.card = 5 := by
    unfold T
    rw [Finset.card_sdiff_of_subset us,Finset.card_insert_of_notMem nx]
    omega
  obtain ⟨z,hz,_⟩ := third reg ab xa xb
  let W := (B \ V).erase z
  have ws : 3 ≤ W.card ∧ W.card ≤ 4 := by
    have small : (B \ V).card = 4 := by rw [Finset.card_sdiff_of_subset vs]; omega
    unfold W
    by_cases h : z ∈ B \ V
    · rw [Finset.card_erase_of_mem h,small]; decide
    · rw [Finset.erase_eq_of_notMem h,small]; decide
  have inc (w) (hw : w ∈ W) (p) (e : G.Adj w p) : p ∈ T := by
    obtain ⟨nz,h⟩ := Finset.mem_erase.mp hw
    obtain ⟨bw,nv⟩ := Finset.mem_sdiff.mp h
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,col (Finset.mem_filter.mp bw).2 e⟩,?_⟩
    intro hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · have he : w ∈ G.neighborSet p := e.symm
      rw [hz] at he
      rcases he with rfl | rfl | he
      · exact nv ha
      · exact nv hb
      · exact nz he
    · exact nv (all p hp w e.symm)
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0 < W.card by omega)
  by_cases k : W.card = 3
  · have := sizes reg sq inc ⟨w,hw⟩ (by omega)
    omega
  · have m := Finset.card_erase_of_mem hw
    have := sizes reg sq (U := W.erase w) (V := T)
      (fun p hp => inc p (Finset.mem_erase.mp hp).2) (Finset.card_pos.mp (by omega)) (by omega)
    omega

/-- Five points on seven lines give a line L through three of them.
The other points are d and e. Each of the lines through d meets L,
and at least two of them miss e. -/
lemma frame (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (sq : ∀ a b, a ≠ b → (G.neighborSet a ∩ G.neighborSet b).ncard ≤ 1)
    (cu : U.card = 5) (cv : V.card = 7)
    (all : ∀ x ∈ U, ∀ y, G.Adj x y → y ∈ V) :
    ∃ L d e P Q R, d ∈ U ∧ d ≠ e ∧ ¬ G.Adj d L ∧
      (∀ x, G.Adj L x → x ∈ U) ∧ (∀ x ∈ U, G.Adj L x ∨ x = d ∨ x = e) ∧
      P ≠ Q ∧ P ≠ R ∧ Q ≠ R ∧ G.Adj d P ∧ G.Adj d Q ∧ G.Adj d R ∧
      ¬ G.Adj e Q ∧ ¬ G.Adj e R ∧
      ∀ w, G.Adj d w → ∃ x, G.Adj L x ∧ G.Adj w x := by
  have full : ∃ L ∈ V, G.neighborFinset L ⊆ U := by
    by_contra! h
    have low : (∑ x ∈ U, (G.neighborSet x ∩ (V : Set (Fin n))).ncard) = 15 := by
      have eq (x) (hx : x ∈ U) : (G.neighborSet x ∩ (V : Set (Fin n))).ncard = 3 := by
        have sub : G.neighborSet x ⊆ (V : Set (Fin n)) := fun y e => all x hx y e
        rw [Set.inter_eq_self_of_subset_left sub,reg]
      rw [Finset.sum_congr rfl eq,Finset.sum_const,cu]
      rfl
    rw [swap] at low
    have high : (∑ y ∈ V, (G.neighborSet y ∩ (U : Set (Fin n))).ncard) ≤ ∑ _y ∈ V, (2 : ℕ) := by
      refine Finset.sum_le_sum fun y hy => ?_
      have p := parts G U y
      rw [reg] at p
      obtain ⟨x,hx,nx⟩ := Finset.not_subset.mp (h y hy)
      have := Set.ncard_ne_zero_of_mem (s := G.neighborSet y \ (U : Set (Fin n)))
        (a := x) ⟨(G.mem_neighborFinset _ _).mp hx,nx⟩
      omega
    rw [low,Finset.sum_const,cv] at high
    exact (by decide : ¬ 15 ≤ 7 • (2 : ℕ)) high
  obtain ⟨L,hL,inc⟩ := full
  have diff : (U \ G.neighborFinset L).card = 2 := by
    rw [Finset.card_sdiff_of_subset inc,cu,degree_fin reg]
  obtain ⟨d,e,de,eq⟩ := Finset.card_eq_two.mp diff
  have hd : d ∈ U \ G.neighborFinset L := by simp [eq]
  obtain ⟨du,nd⟩ := Finset.mem_sdiff.mp hd
  rw [mem_neighborFinset] at nd
  let W := G.neighborFinset d \ G.neighborFinset e
  have low : 1 < W.card := by
    have h := Finset.card_sdiff_add_card_inter (G.neighborFinset d) (G.neighborFinset e)
    rw [degree_fin reg] at h
    have m := sq d e de
    rw [← Set.ncard_coe_finset (G.neighborFinset d ∩ G.neighborFinset e), Finset.coe_inter, coe_neighborFinset, coe_neighborFinset] at h
    unfold W
    omega
  obtain ⟨Q,hq,R,hr,qr⟩ := Finset.one_lt_card.mp low
  simp only [W,Finset.mem_sdiff,mem_neighborFinset] at hq hr
  obtain ⟨P,hp,dp⟩ := third reg qr hq.1 hr.1
  have dist : P ≠ Q ∧ P ≠ R ∧ Q ≠ R := by
    have sz := reg d
    rw [hp] at sz
    refine ⟨?_,?_,qr⟩
    · rintro rfl
      have eq : ({P,R,P} : Set (Fin n)) = {P,R} := by ext; simp; tauto
      rw [eq,Set.ncard_pair qr] at sz
      omega
    · rintro rfl
      simp [Set.ncard_pair qr] at sz
  refine ⟨L,d,e,P,Q,R,du,de,fun h => nd h.symm,
    fun x h => inc ((G.mem_neighborFinset _ _).mpr h),?_,dist.1,dist.2.1,qr,
    dp,hq.1,hr.1,hq.2,hr.2,?_⟩
  · intro x hx
    by_cases h : G.Adj L x
    · exact .inl h
    have m : x ∈ U \ G.neighborFinset L := Finset.mem_sdiff.mpr ⟨hx,by simpa using h⟩
    rw [eq] at m
    exact .inr (by simpa using m)
  · let T := (G.neighborFinset L).biUnion fun x => (G.neighborFinset x).erase L
    have sub : T ⊆ V.erase L := by
      intro y hy
      obtain ⟨x,hx,g⟩ := Finset.mem_biUnion.mp hy
      obtain ⟨ne,j⟩ := Finset.mem_erase.mp g
      exact Finset.mem_erase.mpr ⟨ne,all x (inc hx) y ((G.mem_neighborFinset _ _).mp j)⟩
    have eqT := Finset.eq_of_subset_of_card_le sub (by
      rw [Finset.card_erase_of_mem hL,cv]; exact (ring_size reg sq L).symm.le)
    intro w dw
    have hw : w ∈ T := by
      rw [eqT]
      exact Finset.mem_erase.mpr ⟨fun h => nd (h ▸ dw.symm),all d du w dw⟩
    obtain ⟨x,hx,h⟩ := Finset.mem_biUnion.mp hw
    exact ⟨x,(G.mem_neighborFinset _ _).mp hx,
      ((G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp h).2).symm⟩

/-- At order 22 a singleton opposite a set of five must meet every
boundary vertex of the opposite color, by equality in the count 3+5=8. -/
lemma singleton_boundary (c : G.Coloring (Fin 2)) (order : n = 22)
    (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (ct : ∀ i, 2 * (Sᶜ.filter (fun z => c z = i)).card + 6 = n)
    (five : U.card = 5) {x} (free : ∀ y, G.Adj x y → y ∈ Sᶜ)
    (sub : U ⊆ Sᶜ) (far : ∀ z ∈ U, ∀ w, G.Adj z w → w ∈ Sᶜ)
    (sep : ∀ z ∈ U, c x ≠ c z ∧ ¬ G.Adj x z) :
    ∀ v ∈ S, c v = c x → ∀ w, G.Adj v w → w ∉ S → G.Adj x w := by
  obtain ⟨i,hi⟩ := exists_ne (c x)
  let A := Sᶜ.filter (fun z => c z = i)
  have size : A.card = 8 := by have h := ct i; unfold A; omega
  have dj : Disjoint U (G.neighborFinset x) := Finset.disjoint_left.mpr
    fun z hz g => (sep z hz).2 ((G.mem_neighborFinset _ _).mp g)
  have inc : U ∪ G.neighborFinset x ⊆ A := by
    refine Finset.union_subset ?_ ?_
    · exact fun z hz => Finset.mem_filter.mpr ⟨sub hz,by have := (sep z hz).1; omega⟩
    · intro z hz
      have g := (G.mem_neighborFinset _ _).mp hz
      exact Finset.mem_filter.mpr ⟨free z g,by have := c.valid g; omega⟩
  have eq := Finset.eq_of_subset_of_card_le inc (by
    rw [size,Finset.card_union_of_disjoint dj,five,degree_fin reg])
  intro v hv col w vw hw
  have h : w ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hw,by have := c.valid vw; omega⟩
  rw [← eq] at h
  exact (G.mem_neighborFinset _ _).mp ((Finset.mem_union.mp h).resolve_left
    (fun hu => Finset.mem_compl.mp (far w hu v vw.symm) hv))

lemma point_boundary (c : G.Coloring (Fin 2)) (order : n = 22)
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (tf : TwoFactorHamiltonian G)
    (sq : ∀ a b, a ≠ b → (G.neighborSet a ∩ G.neighborSet b).ncard ≤ 1)
    (big : ∀ T : Finset (Fin n), 2 ≤ T.card → T.card + 2 ≤ n →
      4 ≤ ∑ x ∈ T, (G.neighborSet x \ (T : Set (Fin n))).ncard)
    (f : Fin 6 ↪ Fin n) (cyc : ∀ i, G.Adj (f i) (f (i + 1))) :
    ∃ x, x ∉ Finset.univ.image f ∧
      (∀ v ∈ Finset.univ.image f, ¬ G.Adj x v) ∧
      (∀ v ∈ Finset.univ.image f, c v = c x →
        ∀ w, G.Adj v w → w ∉ Finset.univ.image f → G.Adj x w) := by
  let S := Finset.univ.image f
  have mem (k) : f k ∈ S := Finset.mem_image_of_mem f (Finset.mem_univ _)
  have size : S.card = 6 := by
    unfold S
    rw [Finset.card_image_of_injective _ f.injective]
    simp
  obtain ⟨out,indep⟩ := hex_cut c reg sq f cyc (S := S) rfl
  have counts (i) := exterior c i reg size out indep (mem 0) (mem (0+1)) (cyc 0)
  obtain ⟨X,Z,eq,sx,sz,far,anti,_⟩ := obstruction c (by omega) reg tf sq big f cyc
  have ext (x) (hx : x ∈ X ∪ Z) : x ∉ S ∧ ∀ v ∈ S, ¬ G.Adj x v := by
    constructor
    · intro h
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp h
      exact (far _ hx k).1 rfl
    · intro v hv
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hv
      exact (far _ hx k).2
  have free (x) (hx : x ∈ X ∪ Z) (y) (e : G.Adj x y) : y ∈ Sᶜ :=
    Finset.mem_compl.mpr (fun k => (ext x hx).2 y k e)
  have left (x) (hx : x ∈ X) := Finset.mem_union_left Z hx
  have right (z) (hz : z ∈ Z) := Finset.mem_union_right X hz
  have ct (i) := (counts i).1
  by_cases h : Z.card = 5
  · obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < X.card by omega)
    have a := ext x (left x hx)
    exact ⟨x,a.1,a.2,singleton_boundary c order reg ct h (free x (left x hx))
      (fun z hz => Finset.mem_compl.mpr (ext z (right z hz)).1)
      (fun z hz => free z (right z hz)) (anti x hx)⟩
  · obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0 < Z.card by omega)
    have a := ext z (right z hz)
    exact ⟨z,a.1,a.2,singleton_boundary c order reg ct (U := X) (by omega) (free z (right z hz))
      (fun x hx => Finset.mem_compl.mpr (ext x (left x hx)).1)
      (fun x hx => free x (left x hx))
      (fun x hx => ⟨(anti x hx z hz).1.symm,fun e => (anti x hx z hz).2 e.symm⟩)⟩

lemma frame_cycle (bip : G.IsBipartite)
    (sq : ∀ a b, a ≠ b → (G.neighborSet a ∩ G.neighborSet b).ncard ≤ 1)
    {d L P Q a b} (nd : ¬ G.Adj d L) (pq : P ≠ Q)
    (dp : G.Adj d P) (dq : G.Adj d Q)
    (la : G.Adj L a) (pa : G.Adj P a) (lb : G.Adj L b) (qb : G.Adj Q b) :
    ∃ f : Fin 6 ↪ Fin n, (∀ i, G.Adj (f i) (f (i + 1))) ∧
      f 0 = d ∧ f 1 = P ∧ f 2 = a ∧ f 3 = L ∧ f 4 = b ∧ f 5 = Q := by
  obtain ⟨s,t,h⟩ := bip.exists_isBipartiteWith
  have side : ∃ A B, G.IsBipartiteWith A B ∧ d ∈ A := by
    rcases h.mem_of_adj dp with u | u
    · exact ⟨s,t,h,u.1⟩
    · exact ⟨t,s,h.symm,u.1⟩
  obtain ⟨A,B,g,hd⟩ := side
  have da : d ≠ a := fun e => nd (e.symm ▸ la.symm)
  have db : d ≠ b := fun e => nd (e.symm ▸ lb.symm)
  have ab : a ≠ b := by
    rintro rfl
    exact pq (unique_common sq da dp pa.symm dq qb.symm)
  exact make_hex g dp pa la.symm lb qb.symm dq.symm hd da db ab
    (fun e => nd (e ▸ dp)) pq (fun e => nd (e.symm ▸ dq))

/-- If two neighbors are on the cycle, the third must be outside. -/
lemma third_out (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (out : ∀ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard = 1)
    {x p q r} (hx : x ∈ S) (hp : p ∈ S) (hq : q ∈ S)
    (xp : G.Adj x p) (xq : G.Adj x q) (xr : G.Adj x r)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) : r ∉ S := by
  intro hr
  have sub : G.neighborSet x ⊆ (S : Set (Fin n)) := by
    rw [triple reg pq pr qr xp xq xr]
    intro w hw
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have h := out x hx
  rw [Set.sdiff_eq_empty.mpr sub,Set.ncard_empty] at h
  omega

/- Use a new hexagon on d, two of the three points on L and their
joining lines. A singleton on the point side would have to be e, but
e misses R. A singleton on the line side would meet both L and Q via
their outside neighbors, violating thinness at the latter neighbor. -/
set_option maxHeartbeats 600000 in
lemma no_five (c : G.Coloring (Fin 2)) (i : Fin 2) (order : n = 22)
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (tf : TwoFactorHamiltonian G)
    (sq : ∀ a b, a ≠ b → (G.neighborSet a ∩ G.neighborSet b).ncard ≤ 1)
    (big : ∀ T : Finset (Fin n), 2 ≤ T.card → T.card + 2 ≤ n →
      4 ≤ ∑ x ∈ T, (G.neighborSet x \ (T : Set (Fin n))).ncard)
    (cu : U.card = 5) (one : ∀ x ∈ U, c x = i)
    (tight : (⋃ x ∈ (U : Set (Fin n)), G.neighborSet x).ncard = U.card + 2) : False := by
  let V := (⋃ x ∈ (U : Set (Fin n)), G.neighborSet x).toFinset
  have cv : V.card = 7 := by
    unfold V
    rw [← Set.ncard_coe_finset,Set.coe_toFinset,tight,cu]
  have all (x) (hx : x ∈ U) (y) (e : G.Adj x y) : y ∈ V :=
    Set.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨hx,e⟩⟩)
  have other (y) (hy : y ∈ V) : c y ≠ i := by
    obtain ⟨x,h⟩ := Set.mem_iUnion.mp (Set.mem_toFinset.mp hy)
    obtain ⟨hx,e⟩ := Set.mem_iUnion.mp h
    exact fun eq => c.valid (show G.Adj x y from e) ((one x hx).trans eq.symm)
  obtain ⟨L,d,e,P,Q,R,du,_,nd,inc,cover,pq,pr,qr,dp,dq,dr,nq,nr,link⟩ := frame reg sq cu cv all
  obtain ⟨a,la,pa⟩ := link P dp
  obtain ⟨b,lb,qb⟩ := link Q dq
  obtain ⟨f,cyc,fd,fp,fa,fl,fb,fq⟩ := frame_cycle ⟨c⟩ sq nd pq dp dq la pa lb qb
  let S := Finset.univ.image f
  have mem (k) : f k ∈ S := Finset.mem_image_of_mem f (Finset.mem_univ _)
  have md : d ∈ S := fd ▸ mem 0
  have mp : P ∈ S := fp ▸ mem 1
  have ma : a ∈ S := fa ▸ mem 2
  have ml : L ∈ S := fl ▸ mem 3
  have mb : b ∈ S := fb ▸ mem 4
  have mq : Q ∈ S := fq ▸ mem 5
  obtain ⟨out,_⟩ := hex_cut c reg sq f cyc (S := S) rfl
  have spare (v) (hv : v ∈ S) : ∃ w, G.Adj v w ∧ w ∉ S :=
    Set.nonempty_of_ncard_ne_zero (show
      (G.neighborSet v \ (S : Set (Fin n))).ncard ≠ 0 by rw [out v hv]; decide)
  obtain ⟨x,_,far,hit⟩ := point_boundary c order reg tf sq big f cyc
  have unique {z y w} (nz : z ∉ U) (hy : y ∈ V) (hw : w ∈ V) (zy : G.Adj z y) (zw : G.Adj z w) :=
    thin c i order reg sq cu cv one other all nz hy hw zy zw
  by_cases col : c d = c x
  · have rx := hit d md col R dr (third_out reg out md mp mq dp dq dr pq pr qr)
    obtain ⟨w,aw,nw⟩ := spare a ma
    have ax : c a = c x := (one a (inc a la)).trans ((one d du).symm.trans col)
    have wx := hit a ma ax w aw nw
    have xu : x ∈ U := by
      by_contra nx
      have rw' := unique nx (all d du R dr) (all a (inc a la) w aw) rx wx
      have ra : G.Adj a R := rw'.symm ▸ aw
      have da : d ≠ a := fun h => nd (h.symm ▸ la.symm)
      exact pr (unique_common sq da dp pa.symm dr ra)
    rcases cover x xu with h | rfl | rfl
    · exact far L ml h.symm
    · exact far P mp dp
    · exact nr rx
  · have lx : c L = c x := by
      have := other L (all a (inc a la) L la.symm)
      have := one d du
      omega
    have qx : c Q = c x := by have := c.valid dq; omega
    obtain ⟨z,lz,nz⟩ := spare L ml
    obtain ⟨w,qw,nw⟩ := spare Q mq
    have xz := hit L ml lx z lz nz
    have xw := hit Q mq qx w qw nw
    have nu : w ∉ U := by
      intro wu
      rcases cover w wu with h | rfl | rfl
      · have lq : L ≠ Q := fun he => nd (he.symm ▸ dq)
        exact nw ((unique_common sq lq h qw lb qb).symm ▸ mb)
      · exact nw md
      · exact nq qw.symm
    have eq := unique nu (all z (inc z lz) x xz.symm) (all d du Q dq) xw.symm qw.symm
    exact far d md (eq.symm ▸ dq.symm)

end FourCut

namespace SixStep
open SimpleGraph OMA.S_arxiv_2504_12095

def Force (N : ℕ) : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), n ≤ N → 30 ≤ n → n % 4 = 2 →
    G.IsBipartite → (∀ v, (G.neighborSet v).ncard = 3) → TwoFactorHamiltonian G →
    (∀ a b, a ≠ b → (G.neighborSet a ∩ G.neighborSet b).ncard ≤ 1) →
    (∀ S : Finset (Fin n), 3 ≤ S.card → S.card + 3 ≤ n →
      5 ≤ ∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard) →
    ∃ f : Fin 6 ↪ Fin n, ∀ i, G.Adj (f i) (f (i + 1))

/-- Find a disconnected 2-factor in the remaining hexagon case.
Every hexagon has two nonadjacent sets of opposite colors outside its
closed neighborhood, both attaining the minimum neighborhood surplus. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 26 ≤ n → n % 4 = 2 →
    G.IsBipartite → (∀ v, (G.neighborSet v).ncard = 3) →
    (∀ a b, a ≠ b → (G.neighborSet a ∩ G.neighborSet b).ncard ≤ 1) →
    (∀ S : Finset (Fin n), 3 ≤ S.card → S.card + 3 ≤ n →
      5 ≤ ∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard) →
    (∃ f : Fin 6 ↪ Fin n, ∀ i, G.Adj (f i) (f (i + 1))) →
    ∀ c : G.Coloring (Fin 2),
    (∀ f : Fin 6 ↪ Fin n, (∀ i, G.Adj (f i) (f (i + 1))) →
      ∃ X Z : Finset (Fin n),
        n = 2 * (X.card + Z.card) + 10 ∧
        (X.card = 1 ∨ 4 ≤ X.card) ∧ (Z.card = 1 ∨ 4 ≤ Z.card) ∧
        (∀ x ∈ X ∪ Z, ∀ k, x ≠ f k ∧ ¬ G.Adj x (f k)) ∧
        (∀ x ∈ X, ∀ z ∈ Z, c x ≠ c z ∧ ¬ G.Adj x z) ∧
        (⋃ x ∈ (X : Set (Fin n)), G.neighborSet x).ncard = X.card + 2 ∧
        (⋃ z ∈ (Z : Set (Fin n)), G.neighborSet z).ncard = Z.card + 2) →
    ∃ F : SimpleGraph (Fin n), F ≤ G ∧
      (∀ v, (F.neighborSet v).ncard = 2) ∧ ¬ F.Connected

theorem classify {N : ℕ} : Force N → H2 → CutStep.Core N := by
  classical
  intro force splitHex n G le hn bip reg tf big
  by_cases small : n ≤ 6
  · exact Or.inl (FourCut.six bip reg small (by omega))
  have strong := FourCut.strong_cut bip reg tf big
  have sq := FourCut.square_free reg (by omega) strong
  obtain ⟨s,t,b⟩ := bip.exists_isBipartiteWith
  have bal := (b.card_eq_of_regular (by decide : 1 ≤ 3) reg).2
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < s.toFinset.card by omega)
  have bound := (FourCut.second_ring b reg sq v hv).1
  by_cases h : n = 14
  · exact Or.inr (FourCut.fourteen b reg sq h)
  have large : 18 ≤ n := by omega
  have hex : ∃ f : Fin 6 ↪ Fin n, ∀ i, G.Adj (f i) (f (i + 1)) := by
    by_cases h : n < 30
    · exact FourCut.below_thirty b reg sq v (Set.mem_toFinset.mp hv) h
    · exact force n G le (by omega) hn bip reg tf sq strong
  obtain ⟨c⟩ := bip
  have blocked := FourCut.obstruction c large reg tf sq big
  have larger : 26 ≤ n := by
    obtain ⟨f,hf⟩ := hex
    obtain ⟨X,Z,eq,hx,hz,_,anti,tx,tz⟩ := blocked f hf
    by_contra! h
    have order : n = 22 := by omega
    obtain ⟨x,xx⟩ := Finset.card_pos.mp (show 0 < X.card by omega)
    obtain ⟨z,zz⟩ := Finset.card_pos.mp (show 0 < Z.card by omega)
    by_cases k : X.card = 5
    · refine FourCut.no_five c (c x) order reg tf sq big k ?_ tx
      intro y hy
      have := (anti x xx z zz).1
      have := (anti y hy z zz).1
      omega
    · refine FourCut.no_five c (c z) order reg tf sq big (U := Z) (by omega) ?_ tz
      intro y hy
      have := (anti x xx z zz).1
      have := (anti x xx y hy).1
      omega
  obtain ⟨F,sub,d,dis⟩ := splitHex n G larger hn ⟨c⟩ reg sq strong hex c blocked
  have rd : F.IsRegularOfDegree 2 := by
    intro x
    rw [← OMA.R_arxiv_2504_12095_R1.ncard_neighborSet_eq_degree]
    exact d x
  exact (dis (tf.2 F sub (by convert rd))).elim
end SixStep

-- Credit: @ArneDeutsch
/-!
# The six-cycle case of the cubic 2-factor Hamiltonian conjecture

We use the obstruction from the parent reduction. A blocked hexagon splits
the graph into the hexagon and two outer parts. Each pair of parts shares
three edges. On either outer part the six outgoing ends consist of three
spokes to the hexagon and three links to the opposite part. All six ends
are in the same color class, with coincident ends allowed.

Suppose every 2-factor is connected. Reserve two ends of a part at distinct
vertices. Expansion and Hall give a local matching. In the complement the
four unused ends are paired. Alternating colors on the two paths allows
us to exchange which ends are matched. The proof encodes paths by closed
sets of vertices, using a directed chain to isolate a pair of ends.

Joining the matchings through the hexagon forces each link to share its
endpoint with a spoke on both sides. Expansion then leaves one vertex in
the smaller color class of each part. Hence the graph has order fourteen,
contradicting the lower bound in this step. One blocked hexagon suffices.

For context see Conjecture 1.1 in https://arxiv.org/abs/2504.12095 and
the cubic brace formulation in https://arxiv.org/abs/2408.08128.
The imported matching lemmas build on the parity proof by @bigdegenenergy.
-/

/-! Terminal argument for a blocked hexagon. The interface below describes
local completions on one side of the hexagon, along with necessary conditions
on compatible pairs of sides. First prove the abstract implication. -/
namespace Hexagon
abbrev I := Fin 3

/-- Each side has three spoke ends and three link ends.
'hit j a' means link j and spoke a meet the same vertex on this side.
'flat j a' means some completion using j,a in the matching joins the other
two links together and the other two spokes together in its complement.
'mix j a p' means some completion has paths connecting the other two
links k to spokes p k. Extend that bijection by p j = a.
'pure j a' means a completion matching the two links other than j
has a complementary path from j to a. -/
structure Side where
  hit : I → I → Prop
  flat : I → I → Prop
  mix : I → I → Equiv.Perm I → Prop
  pure : I → I → Prop
  single : ∀ {j a b}, hit j a → hit j b → a = b
  available : ∀ {j a}, ¬ hit j a → flat j a ∨ ∃ p, mix j a p
  free : ∀ {j a}, flat j a → ¬ hit j a
  fixed : ∀ {j a p}, mix j a p → p j = a
  forced : ∀ {j a k b p}, mix j a p → k ≠ j → b ≠ a → hit k b → p k = b
  separate : ∀ {j a k b}, flat j a → k ≠ j → b ≠ a → ¬ hit k b
  distinct : ∀ {j a k l}, (∃ p, mix j a p) → k ≠ l → k ≠ j → l ≠ j →
    ¬ (hit k a ∧ hit l a)
  /-- Alternating the complementary paths gives a matching using both other links. -/
  changeMix : ∀ {j a p}, mix j a p → ∃ b, pure j b ∧ b ≠ a
  /-- Alternate with k and b in the same new color. The two original red
  ends j and a cannot be connected by an alternating path in its complement. -/
  changeFlat : ∀ {j a k b}, flat j a → k ≠ j → b ≠ a →
    flat k b ∨ ∃ p, mix k b p ∧ p j ≠ a

/-- Constraints from the three ways to match through the hexagon. -/
structure Fits (L R : Side) : Prop where
  diagonal : ∀ {j a}, ¬ L.hit j a → ¬ R.hit j a → ¬ L.flat j a ∧ ¬ R.flat j a
  crossing : ∀ {j a b k c p q}, a ≠ b → k ≠ j → c ≠ a → c ≠ b →
    L.mix j a p → R.mix j b q → p k = c → q k ≠ c
  opposite : ∀ {j a b}, L.pure j a → R.pure j b → a = b

variable {L R : Side}

theorem Fits.symm (h : Fits L R) : Fits R L where
  diagonal := fun r l => (h.diagonal l r).symm
  crossing := fun ab kj ca cb hx hy ex ey => h.crossing (Ne.symm ab) kj cb ca hy hx ey ex
  opposite := fun r l => (h.opposite l r).symm

lemma third (a b : I) : ∃ c : I, c ≠ a ∧ c ≠ b := by
  revert a b
  decide

lemma freeSpoke (L : Side) (j : I) : ∃ a : I, ∀ b, b ≠ a → ¬ L.hit j b := by
  by_cases h : ∃ a, L.hit j a
  · obtain ⟨a,ha⟩ := h
    exact ⟨a,fun _ ne hb => ne (L.single hb ha)⟩
  · exact ⟨0,fun b _ hb => h ⟨b,hb⟩⟩

lemma common (h : Fits L R) (j : I) :
    ∃ a, (∃ p, L.mix j a p) ∧ (∃ q, R.mix j a q) := by
  obtain ⟨x,hx⟩ := freeSpoke L j
  obtain ⟨y,hy⟩ := freeSpoke R j
  obtain ⟨a,ax,ay⟩ := third x y
  have u := hx a ax
  have v := hy a ay
  have g := h.diagonal u v
  exact ⟨a,(L.available u).resolve_left g.1,(R.available v).resolve_left g.2⟩

lemma labels (h : Fits L R) (j : I) :
    ∃ a, L.pure j a ∧ R.pure j a := by
  obtain ⟨_,⟨_,l⟩,⟨_,r⟩⟩ := common h j
  obtain ⟨a,u,_⟩ := L.changeMix l
  obtain ⟨b,v,_⟩ := R.changeMix r
  obtain rfl := h.opposite u v
  exact ⟨a,u,v⟩

lemma flat_or_hit (h : Fits L R) {j a} (r : R.pure j a)
    (miss : ¬ L.hit j a) : L.flat j a := by
  rcases L.available miss with g|⟨p,hp⟩
  · exact g
  obtain ⟨b,m,ne⟩ := L.changeMix hp
  exact (ne (h.opposite m r)).elim

lemma covered (h : Fits L R) {j a} (r : R.pure j a) :
    L.hit j a ∨ R.hit j a := by
  by_cases g : L.hit j a
  · exact Or.inl g
  exact Or.inr (by
    by_contra v
    exact (h.diagonal g v).1 (flat_or_hit h r g))

lemma inj_spoke (h : Fits L R) {j k a}
    (l : L.hit j a) (r : L.hit k a) : j = k := by
  by_contra ne
  obtain ⟨i,ij,ik⟩ := third j k
  obtain ⟨x,p,_⟩ := common h i
  by_cases ax : a = x
  · subst x
    exact L.distinct p ne ij.symm ik.symm ⟨l,r⟩
  obtain ⟨q,hq⟩ := p
  exact ne (q.injective ((L.forced hq ij.symm ax l).trans (L.forced hq ik.symm ax r).symm))

lemma fill (h : Fits L R) {t : I → I} (r : ∀ j, R.pure j (t j))
    {i j : I} (ij : i ≠ j) (hi : L.hit i (t i)) (hj : L.hit j (t j)) :
    ∀ k, L.hit k (t k) := by
  intro k
  by_contra miss
  have f := flat_or_hit h (r k) miss
  have ik : i ≠ k := by rintro rfl; contradiction
  have jk : j ≠ k := by rintro rfl; contradiction
  have eq₁ : t i = t k := by by_contra ne; exact L.separate f ik ne hi
  have eq₂ : t j = t k := by by_contra ne; exact L.separate f jk ne hj
  rw [eq₁] at hi
  rw [eq₂] at hj
  exact ij (inj_spoke h hi hj)

lemma one_full (h : Fits L R) {t : I → I} (l : ∀ j, L.pure j (t j))
    (r : ∀ j, R.pure j (t j)) :
    (∀ i, L.hit i (t i)) ∨ (∀ i, R.hit i (t i)) := by
  have c (j) := covered h (r j)
  rcases c 0 with a|a <;> rcases c 1 with b|b <;> rcases c 2 with d|d
  all_goals first
    | exact Or.inl (fill h r (by decide : (0:I) ≠ 1) a b)
    | exact Or.inl (fill h r (by decide : (0:I) ≠ 2) a d)
    | exact Or.inl (fill h r (by decide : (1:I) ≠ 2) b d)
    | exact Or.inr (fill h.symm l (by decide : (0:I) ≠ 1) a b)
    | exact Or.inr (fill h.symm l (by decide : (0:I) ≠ 2) a d)
    | exact Or.inr (fill h.symm l (by decide : (1:I) ≠ 2) b d)

lemma other_full (h : Fits L R) {t : I → I} (l : ∀ j, L.pure j (t j))
    (u : ∀ i, L.hit i (t i)) : ∀ i, R.hit i (t i) := by
  have inj : Function.Injective t := by
    intro i j e
    have d := u i
    rw [e] at d
    exact inj_spoke h d (u j)
  intro j
  by_contra miss
  have f := flat_or_hit h.symm (l j) miss
  obtain ⟨k,kj⟩ := exists_ne j
  obtain ⟨m,mj,mk⟩ := third j k
  have free {i z} (ne : i ≠ z) : ¬ L.hit i (t z) :=
    fun d => ne (inj_spoke h d (u z))
  obtain ⟨p,hp⟩ := (L.available (free kj)).resolve_left
    (fun g => L.separate g mk (inj.ne mj) (u m))
  have pk : p k = t j := L.fixed hp
  have pm : p m = t m := L.forced hp mk (inj.ne mj) (u m)
  have last (x y z a : I) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
      (ax : a ≠ x) (ay : a ≠ y) : a = z := by revert x y z a; decide
  have pj := last (t j) (t m) (t k) (p j) (inj.ne mj.symm) (inj.ne kj.symm) (inj.ne mk)
    (pk ▸ p.injective.ne kj.symm) (pm ▸ p.injective.ne mj.symm)
  rcases R.changeFlat f kj (inj.ne mj) with g | ⟨q,hq,ne⟩
  · exact (h.diagonal (free mk.symm) (R.free g)).2 g
  have qj := last (t j) (t m) (t k) (q j) (inj.ne mj.symm) (inj.ne kj.symm) (inj.ne mk)
    ne (by rw [← R.fixed hq]; exact q.injective.ne kj.symm)
  exact h.crossing (inj.ne mj.symm) kj.symm (inj.ne kj) (inj.ne mk.symm) hp hq pj qj

theorem forced_coincidences (h : Fits L R) :
    ∃ t : I ≃ I, ∀ i, L.hit i (t i) ∧ R.hit i (t i) := by
  choose t l r using labels h
  have d : (∀ i, L.hit i (t i)) ∧ (∀ i, R.hit i (t i)) := by
    rcases one_full h l r with u|v
    · exact ⟨u,other_full h l u⟩
    · exact ⟨other_full h.symm r v,v⟩
  have inj : Function.Injective t := by
    intro i j e
    have hi := d.1 i
    rw [e] at hi
    exact inj_spoke h hi (d.1 j)
  exact ⟨Equiv.ofBijective t (Finite.injective_iff_bijective.mp inj), fun i => ⟨d.1 i,d.2 i⟩⟩
end Hexagon

namespace Hexagon
open SimpleGraph Classical FourCut
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {X Y Z W : Finset (Fin n)} {i : Fin 2}

structure Block (G : SimpleGraph (Fin n)) (c : G.Coloring (Fin 2)) (i : Fin 2)
    (X Y : Finset (Fin n)) : Prop where
  size : Y.card = X.card + 2
  small : (X ∪ Y).card + 2 ≤ n
  row : ∀ x ∈ X, c x = i
  col : ∀ y ∈ Y, c y ≠ i
  adj : ∀ x ∈ X, ∀ y, G.Adj x y → y ∈ Y
  covers : ∀ y ∈ Y, ∃ x ∈ X, G.Adj x y

def Enough (G : SimpleGraph (Fin n)) : Prop :=
  ∀ T : Finset (Fin n), 2 ≤ T.card → T.card + 2 ≤ n →
    4 ≤ ∑ x ∈ T, (G.neighborSet x \ (T : Set (Fin n))).ncard

lemma enough (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (big : ∀ T : Finset (Fin n), 3 ≤ T.card → T.card + 3 ≤ n →
      5 ≤ ∑ x ∈ T, (G.neighborSet x \ (T : Set (Fin n))).ncard) :
    Enough G := by
  have two (T : Finset (Fin n)) (size : T.card = 2) :
      4 ≤ ∑ x ∈ T, (G.neighborSet x \ (T : Set (Fin n))).ncard := by
    calc
      4 = ∑ _x ∈ T, (2 : ℕ) := by simp [size]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro x hx
        have sub : G.neighborSet x ∩ (T : Set (Fin n)) ⊆ (↑(T.erase x) : Set (Fin n)) :=
          fun _ h => Finset.mem_erase.mpr ⟨(show G.Adj _ _ from h.1).ne.symm,h.2⟩
        have d := Set.ncard_le_ncard sub
        rw [Set.ncard_coe_finset,Finset.card_erase_of_mem hx] at d
        have := parts G T x
        rw [reg] at this
        omega
  intro T a b
  by_cases h : T.card = 2
  · exact two T h
  by_cases k : T.card + 2 = n
  · rw [← flip_cut G T]
    exact two _ (by rw [Finset.card_compl,Fintype.card_fin]; omega)
  exact le_trans (by decide : 4 ≤ 5) (big T (by omega) (by omega))

noncomputable def exits (G : SimpleGraph (Fin n)) (X Y : Finset (Fin n)) :=
  (Y ×ˢ Xᶜ).filter fun e => G.Adj e.1 e.2

lemma mem_exits {x y : Fin n} :
    (x,y) ∈ exits G X Y ↔ x ∈ Y ∧ y ∉ X ∧ G.Adj x y := by
  simp [exits,and_assoc]

lemma Block.six (s : Block G c i X Y) (reg : ∀ v, (G.neighborSet v).ncard = 3) :
    (exits G X Y).card = 6 := by
  have h : (exits G X Y).card =
      ∑ x ∈ Y, (G.neighborSet x \ (X : Set (Fin n))).ncard := by
    unfold exits
    rw [Finset.card_filter,Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.card_filter,← Set.ncard_coe_finset]
    congr 1
    ext z
    simp [and_comm]
  have e := partition_count reg X Y X (fun _ _ _ _ => Iff.rfl)
  rw [swap G Y X] at e
  have g : (∑ x ∈ X, (G.neighborSet x ∩ (Y : Set (Fin n))).ncard) = X.card * 3 := by
    calc
      _ = ∑ _x ∈ X, (3 : ℕ) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Set.inter_eq_self_of_subset_left (show G.neighborSet x ⊆ (Y : Set (Fin n))
          from fun y hy => s.adj x hx y hy),reg]
      _ = _ := by simp
  rw [g,s.size] at e
  omega

/-- After reserving any two distinct boundary vertices there is a matching
of the smaller class onto exactly the remaining larger class. -/
lemma Block.matching (s : Block G c i X Y) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (big : Enough G) {a b : Fin n} (ha : a ∈ Y) (hb : b ∈ Y) (ab : a ≠ b) :
    ∃ f : X ≃ (↥(Y \ {a,b} : Finset (Fin n))), ∀ x, G.Adj x.val (f x).val := by
  let D := Y \ {a,b}
  have sub : ({a,b} : Finset (Fin n)) ⊆ Y := by
    intro x h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl <;> assumption
  have eq : D.card = X.card := by
    unfold D
    rw [Finset.card_sdiff_of_subset sub,Finset.card_pair ab,s.size]
    omega
  let R (x : X) (y : D) := G.Adj x.val y.val
  have hall (U : Finset X) : U.card ≤ (Finset.univ.filter fun y : D => ∃ x ∈ U, R x y).card := by
    by_cases non : U.Nonempty
    case neg => simp [Finset.not_nonempty_iff_eq_empty.mp non]
    let A := U.image (fun x => x.val)
    let T := Finset.univ.filter fun y : D => ∃ x ∈ U, R x y
    let B := T.image (fun y => y.val) ∪ {a,b}
    have ax : A ⊆ X := by
      intro x hx
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx
      exact z.property
    have bys : B ⊆ Y := by
      refine Finset.union_subset ?_ sub
      intro y hy
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_sdiff.mp z.property).1
    have all (x) (hx : x ∈ A) (y) (e : G.Adj x y) : y ∈ B := by
      by_cases hy : y ∈ ({a,b} : Finset (Fin n))
      · exact Finset.mem_union_right _ hy
      have yd : y ∈ D := Finset.mem_sdiff.mpr ⟨s.adj x (ax hx) y e,hy⟩
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨⟨y,yd⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,hz,e⟩,rfl⟩)
    have g := gain c i reg big (fun x hx => s.row x (ax hx)) (fun y hy => s.col y (bys hy))
      all (non.image _) (le_trans (Nat.add_le_add_right
        (Finset.card_le_card (Finset.union_subset_union ax bys)) _) s.small)
    have ba : B.card ≤ T.card + 2 := by
      refine (Finset.card_union_le _ _).trans ?_
      rw [Finset.card_pair ab]
      exact Nat.add_le_add_right Finset.card_image_le _
    have ca : A.card = U.card := Finset.card_image_of_injective _ Subtype.val_injective
    change U.card ≤ T.card
    omega
  obtain ⟨f,inj,hf⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective R).mp hall
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by rw [Fintype.card_coe,Fintype.card_coe,eq]⟩
  exact ⟨Equiv.ofBijective f bij,hf⟩

end Hexagon

namespace Hexagon
open SimpleGraph Classical FourCut
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {X Y Z W : Finset (Fin n)} {i : Fin 2}

structure Ends (G : SimpleGraph (Fin n)) (X Y : Finset (Fin n)) where
  spoke : I → Fin n
  link : I → Fin n
  face : I → Fin n
  far : I → Fin n
  sep : Function.Injective spoke
  unique : Function.Injective (fun j => (link j,far j))
  first : ∀ a, (spoke a,face a) ∈ exits G X Y
  second : ∀ j, (link j,far j) ∈ exits G X Y
  apart : ∀ a j, face a ≠ far j

lemma Ends.cover (s : Block G c i X Y) (e : Ends G X Y)
    (reg : ∀ v, (G.neighborSet v).ncard = 3) {x y}
    (edge : (x,y) ∈ exits G X Y) :
    (∃ a, x = e.spoke a ∧ y = e.face a) ∨ ∃ j, x = e.link j ∧ y = e.far j := by
  let f : I ⊕ I → Fin n × Fin n := Sum.elim (fun a => (e.spoke a,e.face a))
    (fun j => (e.link j,e.far j))
  have inj : Function.Injective f := by
    rintro (a|a) (b|b) h
    · exact congrArg Sum.inl (e.sep (congrArg Prod.fst h))
    · exact (e.apart a b (congrArg Prod.snd h)).elim
    · exact (e.apart b a (congrArg Prod.snd h.symm)).elim
    · exact congrArg Sum.inr (e.unique h)
  have eq : Finset.univ.image f = exits G X Y := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hz
      cases a with
      | inl a => exact e.first a
      | inr j => exact e.second j
    · rw [Finset.card_image_of_injective _ inj,s.six reg,Finset.card_univ]
      simp [I]
  rw [← eq] at edge
  obtain ⟨a,_,h⟩ := Finset.mem_image.mp edge
  cases a with
  | inl a => exact Or.inl ⟨a,congrArg Prod.fst h.symm,congrArg Prod.snd h.symm⟩
  | inr j => exact Or.inr ⟨j,congrArg Prod.fst h.symm,congrArg Prod.snd h.symm⟩

lemma Ends.singleton (s : Block G c i X Y) (e : Ends G X Y)
    (reg : ∀ v, (G.neighborSet v).ncard = 3) (big : Enough G)
    (full : ∀ j, ∃ a, e.link j = e.spoke a) : X.card = 1 := by
  let T := Finset.univ.image e.spoke
  have ct : T.card = 3 := by
    unfold T
    rw [Finset.card_image_of_injective _ e.sep,Finset.card_univ]
    simp [I]
  have sub : T ⊆ Y := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    exact (mem_exits.mp (e.first a)).1
  let D := Y \ T
  have count : D.card + 1 = X.card := by
    have := Finset.card_le_card sub
    unfold D
    rw [Finset.card_sdiff_of_subset sub]
    have := s.size
    omega
  by_contra no
  have ne : D.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨j,ji⟩ := exists_ne i
  have one (x) (hx : x ∈ D) : c x = j := by
    have := s.col x (Finset.mem_sdiff.mp hx).1
    omega
  have all (x) (hx : x ∈ D) (y) (adj : G.Adj x y) : y ∈ X := by
    by_contra h
    obtain ⟨hy,nt⟩ := Finset.mem_sdiff.mp hx
    have out := mem_exits.mpr (show x ∈ Y ∧ y ∉ X ∧ G.Adj x y from ⟨hy,h,adj⟩)
    apply nt
    rcases e.cover s reg out with ⟨a,hx',_⟩|⟨k,hx',_⟩
    · exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,hx'.symm⟩
    · obtain ⟨a,ha⟩ := full k
      exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,(hx'.trans ha).symm⟩
  have inc : D ∪ X ⊆ X ∪ Y :=
    Finset.union_subset (fun _ hx => Finset.mem_union_right _ (Finset.mem_sdiff.mp hx).1)
      Finset.subset_union_left
  have := gain c j reg big one (fun x hx => by rw [s.row x hx]; exact ji.symm)
    all ne (le_trans (Nat.add_le_add_right (Finset.card_le_card inc) _) s.small)
  omega

lemma order (reg : ∀ v, (G.neighborSet v).ncard = 3) (big : Enough G)
    {j} (s : Block G c i X Y) (v : Block G c j Z W)
    (size : n = 2 * (X.card + Z.card) + 10)
    (e : Ends G X Y) (d : Ends G Z W) (L R : Side) (h : Fits L R)
    (left : ∀ k a, L.hit k a → e.link k = e.spoke a)
    (right : ∀ k a, R.hit k a → d.link k = d.spoke a) : n = 14 := by
  obtain ⟨t,ht⟩ := forced_coincidences h
  have := e.singleton s reg big (fun k => ⟨_,left k (t k) (ht k).1⟩)
  have := d.singleton v reg big (fun k => ⟨_,right k (t k) (ht k).2⟩)
  omega

end Hexagon

namespace Hexagon
open SimpleGraph Classical FourCut
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S X Y Z W : Finset (Fin n)} {i j : Fin 2}

noncomputable def nbr (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) :=
  (⋃ x ∈ (X : Set (Fin n)), G.neighborSet x).toFinset

lemma inc {y} : y ∈ nbr G X ↔ ∃ x ∈ X, G.Adj x y := by
  simp [nbr]

lemma makeBlock (c : G.Coloring (Fin 2)) (i : Fin 2) (one : ∀ x ∈ X, c x = i)
    (bound : 2 * X.card + 4 ≤ n)
    (tight : (⋃ x ∈ (X : Set (Fin n)), G.neighborSet x).ncard = X.card + 2) :
    Block G c i X (nbr G X) := by
  have eq : (nbr G X).card = X.card + 2 := by
    unfold nbr
    rw [← Set.ncard_coe_finset,Set.coe_toFinset,tight]
  refine ⟨eq,?_,one,?_,fun x hx y h => inc.mpr ⟨x,hx,h⟩,fun _ h => inc.mp h⟩
  · have := Finset.card_union_le X (nbr G X)
    omega
  · intro y hy
    obtain ⟨x,hx,h⟩ := inc.mp hy
    exact fun e => c.valid h ((one x hx).trans e.symm)

structure Split (G : SimpleGraph (Fin n)) (c : G.Coloring (Fin 2)) (i j : Fin 2)
    (X Y Z W S : Finset (Fin n)) : Prop where
  left : Block G c i X Y
  right : Block G c j Z W
  ne : i ≠ j
  apart : Disjoint (X ∪ Y) (Z ∪ W)
  outside : Disjoint ((X ∪ Y) ∪ (Z ∪ W)) S
  cover : (X ∪ Y) ∪ (Z ∪ W) ∪ S = Finset.univ
  away : ∀ x ∈ X ∪ Z, ∀ u ∈ S, ¬ G.Adj x u

lemma Split.symm (p : Split G c i j X Y Z W S) : Split G c j i Z W X Y S where
  left := p.right
  right := p.left
  ne := p.ne.symm
  apart := p.apart.symm
  outside := by rw [Finset.union_comm (Z ∪ W)]; exact p.outside
  cover := by rw [Finset.union_comm (Z ∪ W)]; exact p.cover
  away := by rw [Finset.union_comm Z X]; exact p.away

lemma separate (c : G.Coloring (Fin 2)) (eq : n = 2 * (X.card + Z.card) + 10)
    (size : S.card = 6) (nx : X.Nonempty) (nz : Z.Nonempty)
    (far : ∀ x ∈ X ∪ Z, ∀ u ∈ S, x ≠ u ∧ ¬ G.Adj x u)
    (anti : ∀ x ∈ X, ∀ z ∈ Z, c x ≠ c z ∧ ¬ G.Adj x z)
    (tx : (⋃ x ∈ (X : Set (Fin n)), G.neighborSet x).ncard = X.card + 2)
    (tz : (⋃ z ∈ (Z : Set (Fin n)), G.neighborSet z).ncard = Z.card + 2) :
    ∃ i j, Split G c i j X (nbr G X) Z (nbr G Z) S := by
  obtain ⟨a,ha⟩ := nx
  obtain ⟨b,hb⟩ := nz
  have ne := (anti a ha b hb).1
  have L := makeBlock c (c a) (fun x hx => by have := (anti x hx b hb).1; omega) (by omega) tx
  have R := makeBlock c (c b) (fun z hz => by have := (anti a ha z hz).1; omega) (by omega) tz
  have dj : Disjoint (X ∪ nbr G X) (Z ∪ nbr G Z) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hz
    rcases Finset.mem_union.mp hx with h|h <;> rcases Finset.mem_union.mp hz with k|k
    · exact (anti x h x k).1 rfl
    · obtain ⟨z,hz,g⟩ := inc.mp k
      exact (anti x h z hz).2 g.symm
    · obtain ⟨y,hy,g⟩ := inc.mp h
      exact (anti y hy x k).2 g
    · have := L.col x h
      have := R.col x k
      omega
  have ext : Disjoint ((X ∪ nbr G X) ∪ (Z ∪ nbr G Z)) S := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx h
    simp only [Finset.mem_union] at hx
    rcases hx with (hx | hx) | (hx | hx)
    · exact (far x (Finset.mem_union_left _ hx) x h).1 rfl
    · obtain ⟨y,hy,g⟩ := inc.mp hx
      exact (far y (Finset.mem_union_left _ hy) x h).2 g
    · exact (far x (Finset.mem_union_right _ hx) x h).1 rfl
    · obtain ⟨y,hy,g⟩ := inc.mp hx
      exact (far y (Finset.mem_union_right _ hy) x h).2 g
  have card {U V i} (s : Block G c i U V) : (U ∪ V).card = 2 * U.card + 2 := by
    have d : Disjoint U V := Finset.disjoint_left.mpr fun x h k => s.col x k (s.row x h)
    rw [Finset.card_union_of_disjoint d,s.size]
    omega
  refine ⟨_,_,L,R,ne,dj,ext,?_,fun x hx y hy => (far x hx y hy).2⟩
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  rw [Finset.card_univ,Fintype.card_fin,Finset.card_union_of_disjoint ext,
    Finset.card_union_of_disjoint dj,card L,card R]
  omega

lemma Split.spoke (p : Split G c i j X Y Z W S) {a y}
    (ha : a ∈ S) (ca : c a = i) (e : G.Adj a y) (out : y ∉ S) : y ∈ Y := by
  have h : y ∈ (X ∪ Y) ∪ (Z ∪ W) ∪ S := p.cover ▸ Finset.mem_univ _
  simp only [Finset.mem_union] at h
  rcases h with ((hx|hy)|(hz|hw))|h
  · exact (p.away y (Finset.mem_union_left _ hx) a ha e.symm).elim
  · exact hy
  · exact (p.away y (Finset.mem_union_right _ hz) a ha e.symm).elim
  · have := p.right.col y hw
    have := p.ne
    have := c.valid e
    omega
  · contradiction

lemma Split.link (p : Split G c i j X Y Z W S) {x y}
    (h : (x,y) ∈ exits G X Y) (out : y ∉ S) : (y,x) ∈ exits G Z W := by
  obtain ⟨hx,ny,g⟩ := mem_exits.mp h
  refine mem_exits.mpr ⟨?_,fun u => Finset.disjoint_left.mp p.apart (Finset.mem_union_right _ hx) (Finset.mem_union_left _ u),g.symm⟩
  have all : y ∈ (X ∪ Y) ∪ (Z ∪ W) ∪ S := p.cover ▸ Finset.mem_univ _
  simp only [Finset.mem_union] at all
  have := p.ne
  have := c.valid g
  have := p.left.col x hx
  rcases all with ((h|h)|(h|h))|h
  · contradiction
  · have := p.left.col y h; omega
  · have := p.right.row y h; omega
  · exact h
  · contradiction

end Hexagon

namespace Hexagon
open SimpleGraph Classical FourCut
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S X Y Z W : Finset (Fin n)} {i j : Fin 2}

structure Ring (G : SimpleGraph (Fin n)) (c : G.Coloring (Fin 2)) (i j : Fin 2)
    (S : Finset (Fin n)) (A B : I → Fin n) : Prop where
  ma : ∀ a, A a ∈ S
  mb : ∀ b, B b ∈ S
  ca : ∀ a, c (A a) = i
  cb : ∀ b, c (B b) = j
  ia : Function.Injective A
  ib : Function.Injective B
  all : ∀ x ∈ S, (∃ a, x = A a) ∨ ∃ b, x = B b
  adj : ∀ a b, a ≠ b → G.Adj (A a) (B b)

lemma ring (c : G.Coloring (Fin 2)) (ij : i ≠ j) (f : Fin 6 ↪ Fin n)
    (cyc : ∀ u, G.Adj (f u) (f (u+1))) (hs : S = Finset.univ.image f) :
    ∃ A B, Ring G c i j S A B := by
  let l := fun (x : Fin 6) (a : I) => x + (⟨a.val,lt_trans a.isLt (by decide : 3 < 6)⟩ : Fin 6) * 2
  let r := fun (x : Fin 6) (a : I) => l x a + 3
  have indices : ∀ x, Function.Injective (l x) ∧ Function.Injective (r x) ∧
      (∀ y : Fin 6, (∃ a, y = l x a) ∨ ∃ b, y = r x b) ∧
      ∀ a b, a ≠ b → l x a + 1 = r x b ∨ r x b + 1 = l x a := by
    unfold Function.Injective r l
    decide +kernel
  obtain ⟨x,hx⟩ : ∃ x, c (f x) = i := by
    by_cases h : c (f 0) = i
    · exact ⟨0,h⟩
    · have := c.valid (cyc 0)
      exact ⟨0+1,by omega⟩
  have col (u : Fin 6) : c (f (u+1+1)) = c (f u) := by
    have := c.valid (cyc u)
    have := c.valid (cyc (u+1))
    omega
  have ca (a : I) : c (f (l x a)) = i := by
    have hl : ∀ (u : Fin 6) (z : I), l u z = u ∨ l u z = u+1+1 ∨ l u z = u+1+1+1+1 := by
      unfold l
      decide
    rcases hl x a with h|h|h
    · rw [h,hx]
    · rw [h,col,hx]
    · rw [h,col,col,hx]
  have cb (b : I) : c (f (r x b)) = j := by
    have he : ∀ u : Fin 6, u + 3 = u+1+1+1 := by decide
    change c (f (l x b + 3)) = j
    rw [he,col]
    have := c.valid (cyc (l x b))
    have := ca b
    omega
  have mem (k) : f k ∈ S := hs ▸ Finset.mem_image_of_mem f (Finset.mem_univ _)
  obtain ⟨ia,ib,cover,edges⟩ := indices x
  refine ⟨fun a => f (l x a),fun b => f (r x b),fun _ => mem _,fun _ => mem _,ca,cb,
    f.injective.comp ia,f.injective.comp ib,?_,?_⟩
  · intro y hy
    rw [hs] at hy
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hy
    rcases cover u with ⟨a,ha⟩ | ⟨b,hb⟩
    · exact Or.inl ⟨_,congrArg f ha⟩
    · exact Or.inr ⟨_,congrArg f hb⟩
  · intro a b ab
    rcases edges a b ab with e|e
    · rw [← e]; exact cyc _
    · rw [← e]; exact (cyc _).symm

lemma spokes (p : Split G c i j X Y Z W S) (A : I → Fin n)
    (mem : ∀ a, A a ∈ S) (col : ∀ a, c (A a) = i) (inj : Function.Injective A)
    (out : ∀ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard = 1)
    (indep : ∀ {x y z}, G.Adj x y → G.Adj x z →
      ¬ (x ∈ S ↔ y ∈ S) → ¬ (x ∈ S ↔ z ∈ S) → y = z) :
    ∃ u : I → Fin n, Function.Injective u ∧ ∀ a, (u a,A a) ∈ exits G X Y := by
  have ex (a) : ∃ y, G.Adj (A a) y ∧ y ∉ S := by
    have pos : (G.neighborSet (A a) \ (S : Set (Fin n))).Nonempty := by
      rw [← Set.ncard_pos,out _ (mem a)]
      decide
    exact pos
  choose u hu using ex
  refine ⟨u,?_,?_⟩
  · intro a b e
    have g := hu b
    rw [← e] at g
    apply inj
    exact indep (hu a).1.symm g.1.symm (fun h => (hu a).2 (h.mpr (mem a)))
      (fun h => g.2 (h.mpr (mem b)))
  · intro a
    refine mem_exits.mpr ⟨p.spoke (mem a) (col a) (hu a).1 (hu a).2,?_,(hu a).1.symm⟩
    exact fun h => Finset.disjoint_left.mp p.outside (Finset.mem_union_left _
      (Finset.mem_union_left _ h)) (mem a)

end Hexagon

namespace Hexagon
open SimpleGraph Classical FourCut
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S X Y Z W : Finset (Fin n)} {i j : Fin 2}

lemma extract (p : Split G c i j X Y Z W S) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    {A B} (r : Ring G c i j S A B)
    (out : ∀ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard = 1)
    (indep : ∀ {x y z}, G.Adj x y → G.Adj x z →
      ¬ (x ∈ S ↔ y ∈ S) → ¬ (x ∈ S ↔ z ∈ S) → y = z) :
    ∃ (e : Ends G X Y) (d : Ends G Z W), e.face = A ∧ d.face = B ∧
      e.far = d.link ∧ d.far = e.link := by
  obtain ⟨u,iu,hu⟩ := spokes p A r.ma r.ca r.ia out indep
  obtain ⟨v,iv,hv⟩ := spokes p.symm B r.mb r.cb r.ib out indep
  let E := Finset.univ.image fun a => (u a,A a)
  have sub : E ⊆ exits G X Y := by
    intro w hw
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hw
    exact hu _
  have ce : E.card = 3 := by
    unfold E
    rw [Finset.card_image_of_injective _ (fun x y h => iu (congrArg Prod.fst h)),
      Finset.card_univ]
    simp [I]
  let T := exits G X Y \ E
  have ct : T.card = 3 := by
    unfold T
    rw [Finset.card_sdiff_of_subset sub,p.left.six reg,ce]
  let f : I ≃ T := Fintype.equivOfCardEq (by rw [Fintype.card_coe,ct]; simp [I])
  let a := fun k => (f k).val.1
  let b := fun k => (f k).val.2
  have edge (k) : (a k,b k) ∈ exits G X Y := (Finset.mem_sdiff.mp (f k).property).1
  have bo (k) : b k ∉ S := by
    intro h
    obtain ⟨m,_,g⟩ := mem_exits.mp (edge k)
    have hca := p.left.col _ m
    have ne := c.valid g
    have ni := p.ne
    rcases r.all _ h with ⟨z,hz⟩ | ⟨z,hz⟩
    · have gu := (mem_exits.mp (hu z)).2.2
      have ua : u z ∉ S := fun hs => Finset.disjoint_left.mp p.outside
        (Finset.mem_union_left _ (Finset.mem_union_right _ (mem_exits.mp (hu z)).1)) hs
      have aa : a k ∉ S := fun hs => Finset.disjoint_left.mp p.outside
        (Finset.mem_union_left _ (Finset.mem_union_right _ m)) hs
      rw [hz] at g
      have eq := indep gu.symm g.symm (fun d => ua (d.mp (r.ma z))) (fun d => aa (d.mp (r.ma z)))
      exact (Finset.mem_sdiff.mp (f k).property).2 (Finset.mem_image.mpr
        ⟨z,Finset.mem_univ _,Prod.ext eq hz.symm⟩)
    · have : c (b k) = j := hz ▸ r.cb z
      omega
  have edge' (k) := p.link (edge k) (bo k)
  have ao (k) : a k ∉ S := fun h => Finset.disjoint_left.mp p.outside
    (Finset.mem_union_left _ (Finset.mem_union_right _ (mem_exits.mp (edge k)).1)) h
  have inj : Function.Injective (fun k => (a k,b k)) :=
    fun _ _ h => f.injective (Subtype.ext h)
  have rev : Function.Injective (fun k => (b k,a k)) :=
    fun _ _ h => inj (congrArg Prod.swap h)
  exact ⟨⟨u,a,A,b,iu,inj,hu,edge,fun z k h => bo k (h ▸ r.ma z)⟩,
    ⟨v,b,B,a,iv,rev,hv,edge',fun z k h => ao k (h ▸ r.mb z)⟩,rfl,rfl,rfl,rfl⟩

end Hexagon

namespace Hexagon
open SimpleGraph Classical FourCut

/-- The graph-to-boundary implication proved in realisation below. -/
def Realisation : Prop :=
  ∀ {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)} {i j : Fin 2}
    {X Y Z W S : Finset (Fin n)} (e : Ends G X Y) (d : Ends G Z W),
    (∀ v, (G.neighborSet v).ncard = 3) → Enough G →
    (∀ F : SimpleGraph (Fin n), F ≤ G → (∀ v, (F.neighborSet v).ncard = 2) → F.Connected) →
    Split G c i j X Y Z W S → Ring G c i j S e.face d.face →
    e.far = d.link → d.far = e.link →
    ∃ L R : Side, Fits L R ∧
      (∀ k a, L.hit k a ↔ e.link k = e.spoke a) ∧
      (∀ k a, R.hit k a ↔ d.link k = d.spoke a)

theorem conditional (realise : Realisation) :
    SixStep.H2 := by
  intro n G large _ _ reg sq cuts hex c obstruction
  by_contra no
  have conn (F : SimpleGraph (Fin n)) (sub : F ≤ G)
      (deg : ∀ v, (F.neighborSet v).ncard = 2) : F.Connected :=
    Classical.byContradiction fun dis => no ⟨F,sub,deg,dis⟩
  have big := enough reg cuts
  obtain ⟨f,cyc⟩ := hex
  obtain ⟨X,Z,eq,x,z,far,anti,tx,tz⟩ := obstruction f cyc
  let S := Finset.univ.image f
  have size : S.card = 6 := by
    unfold S
    rw [Finset.card_image_of_injective _ f.injective]
    simp
  obtain ⟨i,j,p⟩ := separate c eq size (Finset.card_pos.mp (by omega))
    (Finset.card_pos.mp (by omega)) (fun v hv w hw => by
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hw
      exact far v hv k) anti tx tz
  obtain ⟨A,B,r⟩ := ring c p.ne f cyc (S := S) rfl
  obtain ⟨out,ind⟩ := hex_cut c reg sq f cyc (S := S) rfl
  obtain ⟨e,d,rfl,rfl,ed,de⟩ := extract p reg r out ind
  obtain ⟨L,R,h,l,r'⟩ := realise e d reg big conn p r ed de
  have := order reg big p.left p.right eq e d L R h
    (fun k a => (l k a).mp) (fun k a => (r' k a).mp)
  omega

end Hexagon

namespace Hexagon
open SimpleGraph Classical FourCut
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S X Y Z W : Finset (Fin n)} {i j : Fin 2}
abbrev Port := I ⊕ I
abbrev K : I → Port := Sum.inl
abbrev A : I → Port := Sum.inr
abbrev MapV (n : ℕ) := Fin n → Fin n
def Ends.src (e : Ends G X Y) : Port → Fin n := Sum.elim e.link e.spoke
def Ends.dst (e : Ends G X Y) : Port → Fin n := Sum.elim e.far e.face
variable {e : Ends G X Y}
lemma Ends.port (e : Ends G X Y) (t) : (e.src t,e.dst t) ∈ exits G X Y := by
  cases t with
  | inl k => exact e.second k
  | inr a => exact e.first a

lemma Ends.inj {p q} (h : e.src p = e.src q) (g : e.dst p = e.dst q) : p = q := by
  cases p <;> cases q
  · exact congrArg K (e.unique (Prod.ext h g))
  · exact (e.apart _ _ g.symm).elim
  · exact (e.apart _ _ g).elim
  · exact congrArg A (e.sep h)

structure Tile (c : G.Coloring (Fin 2)) (i : Fin 2) (e : Ends G X Y) : Prop where
  s : Block G c i X Y
  reg : ∀ x, (G.neighborSet x).ncard = 3
  big : Enough G

lemma Tile.dis (u : Tile c i e) : Disjoint X Y :=
  Finset.disjoint_left.mpr fun x hx hy => u.s.col x hy (u.s.row x hx)

lemma Tile.edge (u : Tile c i e) (t) :
    e.src t ∈ Y ∧ e.dst t ∉ X ∪ Y ∧ G.Adj (e.src t) (e.dst t) := by
  obtain ⟨h,a,g⟩ := mem_exits.mp (e.port t)
  refine ⟨h,?_,g⟩
  intro r
  rcases Finset.mem_union.mp r with z|z
  · contradiction
  · have := u.s.col _ h
    have := u.s.col _ z
    have := c.valid g
    omega

lemma Tile.flip (u : Tile c i e) {x y} (hx : x ∈ Y) (hy : y ∈ X ∪ Y)
    (g : G.Adj x y) : y ∈ X := by
  rcases Finset.mem_union.mp hy with v|v
  · exact v
  · have := u.s.col _ hx
    have := u.s.col _ v
    have := c.valid g
    omega

structure Loc (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) (m : MapV n) : Prop where
  adj : ∀ x ∈ D, G.Adj x (m x)
  rev : ∀ x ∈ D, m x ∈ D → m (m x) = x

def onPort (e : Ends G X Y) (m : MapV n) (t : Port) := m (e.src t) = e.dst t
def Marks (e : Ends G X Y) (m : MapV n) (r : Port → Prop) :=
  ∀ t, onPort e m t ↔ r t
def two (j a : I) := fun t => t = K j ∨ t = A a
def rest (j : I) := fun t => ∃ k, k ≠ j ∧ t = K k
def Apart (D : Finset (Fin n)) (m b : MapV n) := ∀ x ∈ D, m x ≠ b x
def Shut (D : Finset (Fin n)) (f : MapV n) (T : Fin n → Prop) :=
  ∀ x ∈ D, f x ∈ D → (T x ↔ T (f x))
def ClosedAt (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) (m : MapV n) (T : Fin n → Prop) :=
  ∀ x ∈ D, ∀ y ∈ D, G.Adj x y → m x ≠ y → (T x ↔ T y)

variable {m b g : MapV n}
lemma Tile.leave (u : Tile c i e) (hm : Loc G (X ∪ Y) m)
    {x} (hx : x ∈ X ∪ Y) (h : m x ∉ X ∪ Y) :
    ∃ t, x = e.src t ∧ m x = e.dst t := by
  have a := hm.adj x hx
  have hy : x ∈ Y := (Finset.mem_union.mp hx).resolve_left fun he =>
    h (Finset.mem_union_right _ (u.s.adj x he _ a))
  have o := mem_exits.mpr (show x ∈ Y ∧ m x ∉ X ∧ G.Adj x (m x) from
    ⟨hy,fun z => h (Finset.mem_union_left _ z),a⟩)
  rcases e.cover u.s u.reg o with ⟨i,h₁,h₂⟩|⟨j,h₁,h₂⟩
  · exact ⟨A i,h₁,h₂⟩
  · exact ⟨K j,h₁,h₂⟩

lemma Tile.start (u : Tile c i e) (k a : I) (ne : e.link k ≠ e.spoke a) :
    ∃ m, Loc G (X ∪ Y) m ∧ Marks e m (two k a) := by
  have l := u.edge (K k)
  have s := u.edge (A a)
  let r := e.src (K k)
  let z := e.src (A a)
  let B := Y \ {r,z}
  obtain ⟨f,hf⟩ := u.s.matching u.reg u.big l.1 s.1 ne
  let m := fun x => if hx : x ∈ X then (f ⟨x,hx⟩).val else
    if hb : x ∈ B then (f.symm ⟨x,hb⟩).val else if x = r then e.dst (K k) else e.dst (A a)
  have row (x : X) : m x.val = (f x).val := by simp [m,x.property]
  have col (y : B) : m y.val = (f.symm y).val := by
    have no := Finset.disjoint_right.mp u.dis (Finset.mem_sdiff.mp y.property).1
    simp [m,no,y.property]
  have rr : m r = e.dst (K k) := by
    have no : r ∉ X := Finset.disjoint_right.mp u.dis l.1
    simp [m,no,B]
  have zz : m z = e.dst (A a) := by
    have no : z ∉ X := Finset.disjoint_right.mp u.dis s.1
    simp [m,no,B,show z ≠ r from Ne.symm ne]
  have info (x) (hx : x ∈ X ∪ Y) :
      G.Adj x (m x) ∧ (m x ∈ X ∪ Y → m (m x) = x) ∧
      (m x ∉ X ∪ Y → x = r ∨ x = z) := by
    by_cases h : x ∈ X
    · let v : X := ⟨x,h⟩
      rw [show m x = (f v).val from row v]
      refine ⟨hf v,fun _ => ?_,fun d => (d (Finset.mem_union_right _
        (Finset.mem_sdiff.mp (f v).property).1)).elim⟩
      exact (col (f v)).trans (congrArg Subtype.val (f.symm_apply_apply v))
    by_cases h' : x ∈ B
    · let w : B := ⟨x,h'⟩
      rw [show m x = (f.symm w).val from col w]
      refine ⟨?_,fun _ => (row (f.symm w)).trans (congrArg Subtype.val (f.apply_symm_apply w)),
        fun d => (d (Finset.mem_union_left _ (f.symm w).property)).elim⟩
      have := (hf (f.symm w)).symm
      rw [f.apply_symm_apply] at this
      exact this
    have hz : x ∈ ({r,z} : Finset (Fin n)) := by
      by_contra hn
      exact h' (Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hx).resolve_left h,hn⟩)
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with h₁|h₁
    · rw [h₁,rr]
      exact ⟨l.2.2,fun b => (l.2.1 b).elim,fun _ => Or.inl rfl⟩
    · rw [h₁,zz]
      exact ⟨s.2.2,fun b => (s.2.1 b).elim,fun _ => Or.inr rfl⟩
  refine ⟨m,⟨fun x hx => (info x hx).1,fun x hx => (info x hx).2.1⟩,?_⟩
  intro t
  constructor
  · intro h
    have ht := u.edge t
    unfold onPort at h
    rcases (info _ (Finset.mem_union_right _ ht.1)).2.2 (by rw [h]; exact ht.2.1) with v|v
    · exact Or.inl (Ends.inj v (h.symm.trans ((congrArg m v).trans rr)))
    · exact Or.inr (Ends.inj v (h.symm.trans ((congrArg m v).trans zz)))
  · rintro (rfl|rfl)
    · exact rr
    · exact zz

end Hexagon

namespace Hexagon
open SimpleGraph Classical FourCut
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S D X Y Z W : Finset (Fin n)} {i j : Fin 2}
variable {e : Ends G X Y} {m b g : MapV n}

lemma chain (D : Finset (Fin n)) (f r : MapV n)
    (fr : ∀ x ∈ D, f x ∈ D → r (f x) = x)
    (rf : ∀ x ∈ D, r x ∈ D → f (r x) = x)
    (a) (ha : a ∈ D) (start : r a ∉ D) :
    ∃ (T : Fin n → Prop) (z : Fin n), Shut D f T ∧ Shut D r T ∧
      (∀ y ∈ D, r y ∉ D → (T y ↔ y = a)) ∧
      z ∈ D ∧ f z ∉ D ∧ (∀ y ∈ D, f y ∉ D → (T y ↔ y = z)) := by
  let T (x : Fin n) := ∀ U : Fin n → Prop, U a → (∀ y ∈ D, U y → f y ∈ D → U (f y)) → U x
  have ta : T a := fun _ h _ => h
  have step (y) (hy : y ∈ D) (ty : T y) (h : f y ∈ D) : T (f y) :=
    fun U h₀ s => s y hy (ty U h₀ s) h
  have prev (x) (tx : T x) : x = a ∨ (r x ∈ D ∧ T (r x)) := by
    have d := tx (fun y => T y ∧ (y = a ∨ (r y ∈ D ∧ T (r y))))
      ⟨ta,Or.inl rfl⟩ (fun y hy ty h => ⟨step y hy ty.1 h,Or.inr (by rw [fr y hy h]; exact ⟨hy,ty.1⟩)⟩)
    exact d.2
  have fs : Shut D f T := by
    intro x hx h
    refine ⟨fun tx => step x hx tx h,fun tx => ?_⟩
    have v := prev _ tx
    rw [fr x hx h] at v
    exact (v.resolve_left fun eq => start (by rw [← eq, fr x hx h]; exact hx)).2
  have rs : Shut D r T := by
    intro x hx h
    have d := fs _ h (by rw [rf x hx h]; exact hx)
    rw [rf x hx h] at d
    exact d.symm
  let A := D.filter T
  let B := A.filter (fun y => f y ∈ D)
  have ah : a ∈ A := Finset.mem_filter.mpr ⟨ha,ta⟩
  have eq : B.image f = A.erase a := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hy,hf⟩ := Finset.mem_filter.mp hy
      obtain ⟨yd,ty⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_erase.mpr ⟨fun e => start (by rw [← e,fr y yd hf];exact yd),
        Finset.mem_filter.mpr ⟨hf,step y yd ty hf⟩⟩
    · intro h
      obtain ⟨ne,yn⟩ := Finset.mem_erase.mp h
      obtain ⟨xd,tx⟩ := Finset.mem_filter.mp yn
      obtain ⟨rd,tr⟩ := (prev x tx).resolve_left ne
      exact Finset.mem_image.mpr ⟨r x,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨rd,tr⟩,by rw [rf x xd rd];exact xd⟩,rf x xd rd⟩
  have left (x) (hx : x ∈ B) : r (f x) = x := by
    obtain ⟨d,h⟩ := Finset.mem_filter.mp hx
    exact fr x (Finset.mem_filter.mp d).1 h
  have card : (A \ B).card = 1 := by
    have g := congrArg Finset.card eq
    rw [Finset.card_image_of_injOn (fun x hx y hy e =>
      (left x hx).symm.trans ((congrArg r e).trans (left y hy))),Finset.card_erase_of_mem ah] at g
    rw [Finset.card_sdiff_of_subset (show B ⊆ A from Finset.filter_subset _ _)]
    have := Finset.card_pos.mpr (show A.Nonempty from ⟨_,ah⟩)
    omega
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp card
  have mem (x) : (x ∈ D ∧ T x) ∧ f x ∉ D ↔ x = z := by
    have h : x ∈ A \ B ↔ x = z := by rw [hz]; exact Finset.mem_singleton
    simp [B,A] at h
    tauto
  obtain ⟨⟨zd,tz⟩,fz⟩ := (mem z).mpr rfl
  refine ⟨T,z,fs,rs,?_,zd,fz,?_⟩
  · intro y _ h
    exact ⟨fun ty => (prev y ty).resolve_right (fun k => h k.1),fun e => e.symm ▸ ta⟩
  · intro y hy h
    exact ⟨fun ty => (mem y).mp ⟨⟨hy,ty⟩,h⟩,fun e => e.symm ▸ tz⟩

lemma Tile.flip' (u : Tile c i e) {x y} (hx : x ∈ X ∪ Y) (hy : y ∈ X ∪ Y)
    (a : G.Adj x y) : (x ∈ X ↔ y ∉ X) := by
  refine ⟨fun h => Finset.disjoint_right.mp u.dis (u.s.adj x h y a),fun h => ?_⟩
  exact u.flip ((Finset.mem_union.mp hy).resolve_left h) hx a.symm

lemma Tile.walk (u : Tile c i e) (l : Loc G (X ∪ Y) b) (r : Loc G (X ∪ Y) g) :
    ∀ x ∈ X ∪ Y, (if x ∈ X then b x else g x) ∈ X ∪ Y →
      (fun z => if z ∈ X then g z else b z) (if x ∈ X then b x else g x) = x := by
  intro x hx h
  by_cases k : x ∈ X
  · rw [if_pos k] at h ⊢
    exact (if_neg ((u.flip' hx h (l.adj x hx)).mp k)).trans (l.rev x hx h)
  · rw [if_neg k] at h ⊢
    exact (if_pos (not_not.mp (mt (u.flip' hx h (r.adj x hx)).mpr k))).trans (r.rev x hx h)

lemma Tile.segment (u : Tile c i e) (l : Loc G (X ∪ Y) b) (r : Loc G (X ∪ Y) g)
    {t} (ht : onPort e b t) :
    ∃ (T : Fin n → Prop) (s : Port), Shut (X ∪ Y) b T ∧ Shut (X ∪ Y) g T ∧
      (∀ p, onPort e b p → (T (e.src p) ↔ p = t)) ∧ onPort e g s ∧
      ∀ p, onPort e g p → (T (e.src p) ↔ p = s) := by
  let f (x) := if x ∈ X then b x else g x
  let h (x) := if x ∈ X then g x else b x
  have mem (p) := Finset.mem_union_right X (u.edge p).1
  have nx (p) := Finset.disjoint_right.mp u.dis (u.edge p).1
  have eh (p) : h (e.src p) = b (e.src p) := if_neg (nx p)
  have ef (p) : f (e.src p) = g (e.src p) := if_neg (nx p)
  obtain ⟨T,z,fs,hs,first,zd,out,last⟩ :=
    chain (X ∪ Y) f h (u.walk l r) (u.walk r l) _ (mem t)
      (by rw [eh,show b _ = _ from ht]; exact (u.edge t).2.1)
  have no : z ∉ X := by
    intro hy
    apply out
    rw [show f z = b z from if_pos hy]
    exact Finset.mem_union_right _ (u.s.adj z hy _ (l.adj z zd))
  rw [show f z = g z from if_neg no] at out
  obtain ⟨s,rfl,gs⟩ := u.leave r zd out
  have imp (p q) (hp : onPort e g p) (hq : onPort e g q) (v : e.src p = e.src q) : p = q :=
    Ends.inj v (Eq.trans (Eq.symm hp) ((congrArg g v).trans hq))
  refine ⟨T,s,?_,?_,?_,gs,?_⟩
  · intro x hx hb
    by_cases k : x ∈ X
    · have eq : f x = b x := if_pos k
      rw [← eq] at hb ⊢
      exact fs x hx hb
    · have eq : h x = b x := if_neg k
      rw [← eq] at hb ⊢
      exact hs x hx hb
  · intro x hx hg
    by_cases k : x ∈ X
    · have eq : h x = g x := if_pos k
      rw [← eq] at hg ⊢
      exact hs x hx hg
    · have eq : f x = g x := if_neg k
      rw [← eq] at hg ⊢
      exact fs x hx hg
  · intro p hp
    have d := first _ (mem p) (by rw [eh,show b _ = _ from hp]; exact (u.edge p).2.1)
    exact d.trans ⟨fun v => Ends.inj v (Eq.trans (Eq.symm hp) ((congrArg b v).trans ht)),congrArg e.src⟩
  · intro p hp
    have d := last _ (mem p) (by rw [ef,show g _ = _ from hp]; exact (u.edge p).2.1)
    exact d.trans ⟨imp p s hp gs,congrArg e.src⟩

end Hexagon

namespace Hexagon
open SimpleGraph Classical FourCut
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S D X Y Z W : Finset (Fin n)} {i j : Fin 2}
variable {e : Ends G X Y} {m b g : MapV n}

lemma Tile.only (u : Tile c i e) (l : Loc G (X ∪ Y) m)
    {t p} (ne : t ≠ p) (ht : onPort e m t) (hp : onPort e m p) :
    ∀ q, onPort e m q ↔ q = t ∨ q = p := by
  let B := X.image m
  have row (x) (hx : x ∈ X) := u.s.adj x hx _ (l.adj x (Finset.mem_union_left _ hx))
  have sub : B ⊆ Y := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact row x hx
  have bk (x) (hx : x ∈ X) := l.rev x (Finset.mem_union_left _ hx)
    (Finset.mem_union_right _ (row x hx))
  have eq : B.card = X.card := Finset.card_image_of_injOn fun x hx y hy d =>
    (bk x hx).symm.trans ((congrArg m d).trans (bk y hy))
  have out (z) (hz : onPort e m z) : e.src z ∈ Y \ B := by
    refine Finset.mem_sdiff.mpr ⟨(u.edge z).1,?_⟩
    intro a
    obtain ⟨x,hx,h⟩ := Finset.mem_image.mp a
    apply (u.edge z).2.1
    unfold onPort at hz
    rw [← hz,← h,bk x hx]
    exact Finset.mem_union_left _ hx
  have inj (q r) (hq : onPort e m q) (hr : onPort e m r) (d : e.src q = e.src r) :=
    Ends.inj d (Eq.trans (Eq.symm hq) ((congrArg m d).trans hr))
  have pair : ({e.src t,e.src p} : Finset (Fin n)) = Y \ B := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact out t ht
      · exact out p hp
    · rw [Finset.card_sdiff_of_subset sub,eq,u.s.size,
        Finset.card_pair (fun d => ne (inj t p ht hp d))]
      omega
  intro q
  constructor
  · intro h
    have := out q h
    rw [← pair,Finset.mem_insert,Finset.mem_singleton] at this
    exact this.imp (inj q t h ht) (inj q p h hp)
  · rintro (rfl|rfl) <;> assumption

structure Trio (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) (m b g : MapV n) : Prop where
  l : Loc G D m
  r : Loc G D b
  s : Loc G D g
  ab : Apart D m b
  ag : Apart D m g
  bg : Apart D b g
  all : ∀ x ∈ D, ∀ y, G.Adj x y → m x = y ∨ b x = y ∨ g x = y

lemma Trio.symm (h : Trio G D m b g) : Trio G D m g b :=
  ⟨h.l,h.s,h.r,h.ag,h.ab,fun x hx => (h.bg x hx).symm,
    fun x hx y a => (h.all x hx y a).imp_right Or.symm⟩

lemma Trio.next (h : Trio G D m b g) : Trio G D b m g :=
  ⟨h.r,h.l,h.s,fun x hx => (h.ab x hx).symm,h.bg,h.ag,
    fun x hx y a => by have := h.all x hx y a; tauto⟩

lemma Trio.closed (h : Trio G D m b g) {T} (s : Shut D b T) (t : Shut D g T) :
    ClosedAt G D m T := by
  intro x hx y hy a n
  rcases (h.all x hx y a).resolve_left n with rfl|rfl
  · exact s x hx hy
  · exact t x hx hy

lemma Trio.flip (h : Trio G D m b g) {T} (cl : ClosedAt G D m T) :
    Trio G D m (fun x => if T x then b x else g x) (fun x => if T x then g x else b x) := by
  have make {b g} (h : Trio G D m b g) :
      Loc G D (fun x => if T x then b x else g x) := by
    constructor
    · intro x hx
      split
      · exact h.r.adj x hx
      · exact h.s.adj x hx
    · intro x hx d
      by_cases a : T x
      · rw [if_pos a] at d ⊢
        rw [if_pos ((cl x hx _ d (h.r.adj x hx) (h.ab x hx)).mp a),h.r.rev x hx d]
      · rw [if_neg a] at d ⊢
        rw [if_neg (mt (cl x hx _ d (h.s.adj x hx) (h.ag x hx)).mpr a),h.s.rev x hx d]
  refine ⟨h.l,make h,make h.symm,?_,?_,?_,?_⟩
  · intro x hx; dsimp only; split <;> first | exact h.ab x hx | exact h.ag x hx
  · intro x hx; dsimp only; split <;> first | exact h.ab x hx | exact h.ag x hx
  · intro x hx; dsimp only; split <;> first | exact h.bg x hx | exact (h.bg x hx).symm
  · intro x hx y a
    have := h.all x hx y a
    split <;> tauto

lemma Tile.chooseMark (u : Tile c i e) (h : Trio G (X ∪ Y) m b g)
    {t} (n : ¬ onPort e m t) :
    ∃ b' g', Trio G (X ∪ Y) m b' g' ∧ onPort e b' t := by
  have a := u.edge t
  rcases (h.all _ (Finset.mem_union_right _ a.1) _ a.2.2).resolve_left n with r|r
  · exact ⟨_,_,h,r⟩
  · exact ⟨_,_,h.symm,r⟩

lemma Tile.switch (u : Tile c i e) (h : Trio G (X ∪ Y) m b g)
    {T} (cl : ClosedAt G (X ∪ Y) m T)
    {t p} (ht : ¬ onPort e m t) (hp : ¬ onPort e m p)
    (tt : T (e.src t)) (np : ¬ T (e.src p)) :
    ∃ b' g', Trio G (X ∪ Y) b' m g' ∧ Marks e b' (fun q => q = t ∨ q = p) := by
  have ne : t ≠ p := by rintro rfl; contradiction
  obtain ⟨b₀,g₀,h₀,r⟩ := u.chooseMark h ht
  have a := u.edge p
  rcases (h₀.all _ (Finset.mem_union_right _ a.1) _ a.2.2).resolve_left hp with f|f
  · exact ⟨_,_,h₀.next,u.only h₀.r ne r f⟩
  · have h' := h₀.flip cl
    refine ⟨_,_,h'.next,u.only h'.r ne ?_ ?_⟩
    · dsimp only [onPort]
      rw [if_pos tt]; exact r
    · dsimp only [onPort]
      rw [if_neg np]; exact f

def Route (G : SimpleGraph (Fin n)) {X Y} (e : Ends G X Y)
    (m : MapV n) (p q : Port) : Prop :=
  ∃ T : Fin n → Prop, ClosedAt G (X ∪ Y) m T ∧
    ∀ z, ¬ onPort e m z → (T (e.src z) ↔ z = p ∨ z = q)

lemma Tile.route (u : Tile c i e) (h : Trio G (X ∪ Y) m b g)
    {t} (ht : onPort e b t) :
    ∃ s, s ≠ t ∧ ¬ onPort e m s ∧ ¬ onPort e b s ∧ Route G e m t s := by
  obtain ⟨T,s,bs,gs,first,sg,last⟩ := u.segment h.r h.s ht
  have mem (p) := Finset.mem_union_right X (u.edge p).1
  have ns : ¬ onPort e b s := fun d => h.bg _ (mem s) (Eq.trans d (Eq.symm sg))
  refine ⟨s,fun v => ns (v.symm ▸ ht),fun d => h.ag _ (mem s) (Eq.trans d (Eq.symm sg)),
    ns,T,h.closed bs gs,?_⟩
  intro z nz
  constructor
  · intro a
    rcases (h.all _ (mem z) _ (u.edge z).2.2).resolve_left nz with f|f
    · exact Or.inl ((first z f).mp a)
    · exact Or.inr ((last z f).mp a)
  · rintro (rfl|rfl)
    · exact (first _ ht).mpr rfl
    · exact (last _ sg).mpr rfl
end Hexagon

namespace Hexagon
open SimpleGraph Classical FourCut
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S D X Y Z W : Finset (Fin n)} {i j : Fin 2}
variable {e : Ends G X Y} {m b g : MapV n}
lemma four {x y z a : I} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (ax : a ≠ x) (ay : a ≠ y) : a = z := by revert x y z a; decide

lemma ClosedAt.neg {T} (h : ClosedAt G D m T) :
    ClosedAt G D m (fun x => ¬ T x) :=
  fun x hx y hy a k => not_congr (h x hx y hy a k)

lemma Marks.lk {j a : I} (h : Marks e m (two j a)) (k : I) :
    onPort e m (K k) ↔ k = j := by rw [h]; simp [two,K,A]
lemma Marks.sp {j a : I} (h : Marks e m (two j a)) (k : I) :
    onPort e m (A k) ↔ k = a := by rw [h]; simp [two,K,A]

def Flat (e : Ends G X Y) (j a : I) :=
  ∃ (m b g : MapV n), Trio G (X ∪ Y) m b g ∧ Marks e m (two j a) ∧
  ∃ T : Fin n → Prop, ClosedAt G (X ∪ Y) m T ∧
    (∀ k, k ≠ j → T (e.link k)) ∧ ∀ z, z ≠ a → ¬ T (e.spoke z)

def Mixed (e : Ends G X Y) (j a : I) (p : Equiv.Perm I) :=
  p j = a ∧ ∃ (m b g : MapV n), Trio G (X ∪ Y) m b g ∧ Marks e m (two j a) ∧
    ∀ k, k ≠ j → Route G e m (K k) (A (p k))

def Pure (e : Ends G X Y) (j a : I) :=
  ∃ m, Loc G (X ∪ Y) m ∧ Marks e m (rest j) ∧ Route G e m (K j) (A a)

lemma flat_of_route {j a k l : I} (h : Trio G (X ∪ Y) m b g)
    (marks : Marks e m (two j a)) (kj : k ≠ j) (lk : l ≠ k) (lj : l ≠ j)
    (path : Route G e m (K k) (K l)) : Flat e j a := by
  obtain ⟨T,cl,d⟩ := path
  refine ⟨m,b,g,h,marks,T,cl,?_,?_⟩
  · intro z nz
    apply (d (K z) (mt (marks.lk z).mp nz)).mpr
    by_cases v : z = k
    · exact Or.inl (congrArg K v)
    exact Or.inr (congrArg K (four kj.symm lj.symm (Ne.symm lk) nz v))
  · intro z nz h
    have := (d (A z) (mt (marks.sp z).mp nz)).mp h
    simp [A,K] at this

lemma mixed_of_route {j a k z : I} (h : Trio G (X ∪ Y) m b g)
    (marks : Marks e m (two j a)) (kj : k ≠ j) (za : z ≠ a)
    (path : Route G e m (K k) (A z)) :
    ∃ p, Mixed e j a p ∧ p k = z := by
  let q := Equiv.swap j a
  let p := q.trans (Equiv.swap (q k) z)
  have ja : q j = a := Equiv.swap_apply_left _ _
  have ka : q k ≠ a := ja ▸ q.injective.ne kj
  have pj : p j = a := by
    change Equiv.swap (q k) z (q j) = a
    rw [ja,Equiv.swap_apply_of_ne_of_ne ka.symm za.symm]
  have pk : p k = z := Equiv.swap_apply_left _ _
  refine ⟨p,⟨pj,m,b,g,h,marks,?_⟩,pk⟩
  intro l lj
  by_cases lk : l = k
  · rw [lk,pk]; exact path
  obtain ⟨T,cl,mem⟩ := path
  refine ⟨_,cl.neg,?_⟩
  intro t nt
  rw [mem t nt]
  rcases t with x|x
  · have xj := mt (marks.lk x).mpr nt
    simp only [A,K,reduceCtorEq,Sum.inl.injEq,or_false]
    exact ⟨fun ne => four kj.symm lj.symm (Ne.symm lk) xj ne,fun v => v ▸ lk⟩
  · have xa := mt (marks.sp x).mpr nt
    have la : p l ≠ a := pj ▸ p.injective.ne lj
    have lz : p l ≠ z := pk ▸ p.injective.ne lk
    simp only [A,K,reduceCtorEq,Sum.inr.injEq,false_or]
    exact ⟨fun ne => four za.symm la.symm lz.symm xa ne,fun v => v ▸ lz⟩

lemma Tile.classify (u : Tile c i e) {j a k : I} (h : Trio G (X ∪ Y) m b g)
    (marks : Marks e m (two j a)) (kj : k ≠ j) (bk : onPort e b (K k)) :
    Flat e j a ∨ ∃ p, Mixed e j a p ∧ ¬ onPort e b (A (p k)) := by
  obtain ⟨s,ne,ns,nb,r⟩ := u.route h bk
  rcases s with l|z
  · exact Or.inl (flat_of_route h marks kj (fun v => ne (congrArg K v))
      (mt (marks.lk l).mpr ns) r)
  · obtain ⟨p,f,e⟩ := mixed_of_route h marks kj (mt (marks.sp z).mpr ns) r
    exact Or.inr ⟨p,f,by rw [e];exact nb⟩

end Hexagon

namespace Hexagon
open SimpleGraph Classical FourCut
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S D X Y Z W : Finset (Fin n)} {i j : Fin 2}
variable {e : Ends G X Y} {m b g : MapV n}
def Access (e : Ends G X Y) :=
  ∀ (j a : I), e.link j ≠ e.spoke a →
    ∃ (m b g : MapV n), Trio G (X ∪ Y) m b g ∧ Marks e m (two j a)

lemma Tile.turnMixed (u : Tile c i e) {j a p} (h : Mixed e j a p) :
    ∃ z, Pure e j z ∧ z ≠ a := by
  obtain ⟨_,m,b,g,tr,mk,r⟩ := h
  obtain ⟨k,kj⟩ := exists_ne j
  obtain ⟨l,lj,lk⟩ := third j k
  obtain ⟨T,cl,d⟩ := r k kj
  have nk := mt (mk.lk k).mp kj
  have nl := mt (mk.lk l).mp lj
  have nt : ¬ T (e.src (K l)) := by
    intro ht
    have := (d _ nl).mp ht
    simp [K,A,lk] at this
  obtain ⟨f,w,tr',mf⟩ := u.switch tr cl nk nl ((d _ nk).mpr (Or.inl rfl)) nt
  have ms : Marks e f (rest j) := by
    intro x
    rw [mf]
    constructor
    · rintro (rfl|rfl)
      · exact ⟨_,kj,rfl⟩
      · exact ⟨_,lj,rfl⟩
    · rintro ⟨z,zj,rfl⟩
      by_cases hz : z = k
      · exact Or.inl (congrArg K hz)
      exact Or.inr (congrArg K (four kj.symm lj.symm lk.symm zj hz))
  obtain ⟨s,ne,ns,nb,path⟩ := u.route tr' ((mk.lk _).mpr rfl)
  rcases s with v|v
  · exact (ns ((ms _).mpr ⟨v,fun h => ne (congrArg K h),rfl⟩)).elim
  · exact ⟨v,⟨f,tr'.l,ms,path⟩,mt (mk.sp v).mpr nb⟩

lemma Tile.turnFlat (u : Tile c i e) {j a k z} (h : Flat e j a) (kj : k ≠ j) (za : z ≠ a) :
    Flat e k z ∨ ∃ p, Mixed e k z p ∧ p j ≠ a := by
  obtain ⟨m,b,g,tr,mk,T,cl,t,n⟩ := h
  obtain ⟨f,w,tr',mf⟩ := u.switch tr cl (mt (mk.lk k).mp kj)
    (mt (mk.sp z).mp za) (t k kj) (n z za)
  rcases u.classify tr' (show Marks e f (two k z) from mf) kj.symm
    ((mk.lk j).mpr rfl) with h|⟨p,h,ne⟩
  · exact Or.inl h
  exact Or.inr ⟨p,h,mt (mk.sp _).mpr ne⟩

lemma Marks.ne {j a} (h : Marks e m (two j a)) : e.link j ≠ e.spoke a := by
  have x := (h.lk j).mpr rfl
  have y := (h.sp a).mpr rfl
  change m (e.link j) = e.far j at x
  change m (e.spoke a) = e.face a at y
  intro eq
  rw [eq,y] at x
  exact e.apart a j x

def Tile.model (u : Tile c i e) (ext : Access e) : Side where
  hit k a := e.link k = e.spoke a
  flat := Flat e
  mix := Mixed e
  pure := Pure e
  single := fun h k => e.sep (h.symm.trans k)
  available := by
    intro j a ne
    obtain ⟨m,b,g,tr,mk⟩ := ext j a ne
    obtain ⟨k,kj⟩ := exists_ne j
    obtain ⟨v,w,t,h⟩ := u.chooseMark tr (mt (mk.lk k).mp kj)
    exact (u.classify t mk kj h).imp_right fun ⟨p,z,_⟩ => ⟨p,z⟩
  free := by
    rintro j a ⟨_,_,_,_,mk,_⟩
    exact mk.ne
  fixed := fun h => h.1
  forced := by
    rintro j a k z p ⟨_,m,_,_,_,mk,r⟩ kj za eq
    obtain ⟨T,_,d⟩ := r k kj
    have g : T (e.link k) := (d _ (mt (mk.lk k).mp kj)).mpr (Or.inl rfl)
    rw [eq] at g
    have := (d _ (mt (mk.sp z).mp za)).mp g
    simpa [A,K,eq_comm] using this
  separate := by
    rintro j a k z ⟨_,_,_,_,_,_,_,t,n⟩ kj za eq
    exact n z za (eq ▸ t k kj)
  distinct := by
    rintro j a k l ⟨p,_,m,_,_,_,mk,r⟩ kl kj lj ⟨ka,la⟩
    obtain ⟨T,_,d⟩ := r k kj
    have g : T (e.link k) := (d _ (mt (mk.lk k).mp kj)).mpr (Or.inl rfl)
    rw [ka,← la] at g
    have := (d _ (mt (mk.lk l).mp lj)).mp g
    simp [A,K,kl.symm] at this
  changeMix := u.turnMixed
  changeFlat := u.turnFlat
end Hexagon

namespace Hexagon
open SimpleGraph Classical FourCut
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S D X Y Z W : Finset (Fin n)} {i j : Fin 2}
variable {e : Ends G X Y} {m b g : MapV n}

def Good (G : SimpleGraph (Fin n)) :=
  ∀ F : SimpleGraph (Fin n), F ≤ G → (∀ v, (F.neighborSet v).ncard = 2) → F.Connected

structure Whole (G : SimpleGraph (Fin n)) (f : MapV n) : Prop where
  adj : ∀ x, G.Adj x (f x)
  rev : ∀ x, f (f x) = x

lemma Whole.residual (h : Whole G m) (reg : ∀ x, (G.neighborSet x).ncard = 3) :
    ∃ F : SimpleGraph (Fin n),
      (∀ x y, F.Adj x y ↔ G.Adj x y ∧ m x ≠ y) ∧
      ∀ x, (F.neighborSet x).ncard = 2 := by
  let F : SimpleGraph (Fin n) :=
    { Adj := fun x y => G.Adj x y ∧ m x ≠ y
      symm := ⟨fun x y a => ⟨a.1.symm,fun eq => a.2 (by rw [← eq,h.rev])⟩⟩
      loopless := ⟨fun _ a => a.1.ne rfl⟩ }
  refine ⟨F,fun _ _ => Iff.rfl,?_⟩
  intro x
  have eq : F.neighborSet x = G.neighborSet x \ {m x} := by
    ext y
    exact and_congr_right fun _ => ne_comm
  rw [eq,Set.ncard_sdiff_singleton_of_mem (show m x ∈ G.neighborSet x from h.adj x),reg]

lemma Whole.constant (h : Whole G m) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (ok : Good G) {T : Fin n → Prop}
    (cl : ∀ x y, G.Adj x y → m x ≠ y → (T x ↔ T y)) (a b) : T a ↔ T b := by
  obtain ⟨F,eq,d⟩ := h.residual reg
  have co := ok F (fun _ _ z => ((eq _ _).mp z).1) d
  obtain ⟨p⟩ := co a b
  induction p with
  | nil => exact Iff.rfl
  | cons e _ ih =>
    obtain ⟨h,n⟩ := (eq _ _).mp e
    exact (cl _ _ h n).trans ih

lemma pick (c : G.Coloring (Fin 2)) {F : SimpleGraph (Fin n)}
    (sub : F ≤ G) (reg : ∀ x, (F.neighborSet x).ncard = 2) :
    ∃ b g : MapV n, Whole F b ∧ Whole F g ∧ ∀ x, ∀ y, F.Adj x y → b x = y ∨ g x = y := by
  obtain ⟨s,t,bs⟩ := (show G.IsBipartite from ⟨c⟩).exists_isBipartiteWith
  have bf : F.IsBipartiteWith s t := ⟨bs.disjoint,fun _ _ e => bs.mem_of_adj (sub e)⟩
  obtain ⟨M,hm⟩ := exists_perfectMatching_of_regular_bipartite bf (by decide : 1 ≤ 2) reg
  have del := delete_matching_regular M hm reg
  let R : SimpleGraph (Fin n) :=
    { Adj := fun x y => F.Adj x y ∧ ¬ M.Adj x y
      symm := ⟨fun _ _ h => ⟨h.1.symm,fun k => h.2 k.symm⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have rb : R.IsBipartiteWith s t := ⟨bf.disjoint,fun _ _ e => bf.mem_of_adj e.1⟩
  have rg : ∀ x, (R.neighborSet x).ncard = 1 := del.2.1
  obtain ⟨N,hn⟩ := exists_perfectMatching_of_regular_bipartite rb (by decide : 1 ≤ 1) rg
  rw [Subgraph.isPerfectMatching_iff] at hm hn
  let b := fun x => (hm x).choose
  let g := fun x => (hn x).choose
  have ba (x) : M.Adj x (b x) := (hm x).choose_spec.1
  have ga (x) : N.Adj x (g x) := (hn x).choose_spec.1
  refine ⟨b,g,⟨fun x => M.adj_sub (ba x),fun x => (hm _).unique (ba _) (ba x).symm⟩,
    ⟨fun x => (N.adj_sub (ga x)).1,fun x => (hn _).unique (ga _) (ga x).symm⟩,?_⟩
  intro x y e
  by_cases a : M.Adj x y
  · exact Or.inl ((hm x).unique (ba x) a)
  exact Or.inr ((Set.ncard_le_one (Set.toFinite _)).mp (rg x).le _ (N.adj_sub (ga x)) y ⟨e,a⟩)

lemma Whole.trio (h : Whole G m) (c : G.Coloring (Fin 2))
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (D : Finset (Fin n))
    {l : MapV n} (agree : ∀ x ∈ D, m x = l x) :
    ∃ b g, Trio G D l b g := by
  obtain ⟨F,eq,d⟩ := h.residual reg
  have sub : F ≤ G := fun _ _ z => ((eq _ _).mp z).1
  obtain ⟨b,g,hb,hg,all⟩ := pick c sub d
  have dis (x) : b x ≠ g x := by
    intro e
    have le : F.neighborSet x ⊆ {g x} := by
      intro y a
      rcases all x y a with z|z
      · exact z.symm.trans e
      · exact z.symm
    have := Set.ncard_le_ncard le
    rw [d,Set.ncard_singleton] at this
    omega
  refine ⟨b,g,⟨fun x hx => by rw [← agree x hx];exact h.adj x,?_⟩,
    ⟨fun x _ => sub (hb.adj x),fun x _ _ => hb.rev x⟩,
    ⟨fun x _ => sub (hg.adj x),fun x _ _ => hg.rev x⟩,?_,?_,fun x _ => dis x,?_⟩
  · intro x hx y
    rw [← agree _ y,← agree _ hx,h.rev]
  · intro x hx; rw [← agree _ hx];exact ((eq _ _).mp (hb.adj x)).2
  · intro x hx; rw [← agree _ hx];exact ((eq _ _).mp (hg.adj x)).2
  · intro x hx y e
    rw [← agree _ hx]
    by_cases v : m x = y
    · exact Or.inl v
    exact Or.inr (all x y ((eq _ _).mpr ⟨e,v⟩))

end Hexagon

namespace Hexagon
open SimpleGraph Classical FourCut
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S D X Y Z W : Finset (Fin n)} {i j : Fin 2}
variable {e : Ends G X Y} {m b g : MapV n}
variable {d : Ends G Z W}

structure Frame (c : G.Coloring (Fin 2)) (i j : Fin 2) (S : Finset (Fin n))
    (e : Ends G X Y) (d : Ends G Z W) : Prop where
  part : Split G c i j X Y Z W S
  ring : Ring G c i j S e.face d.face
  ed : e.far = d.link
  de : d.far = e.link
  reg : ∀ x, (G.neighborSet x).ncard = 3
  big : Enough G
  good : Good G

lemma Frame.symm (h : Frame c i j S e d) : Frame c j i S d e where
  part := h.part.symm
  ring := ⟨h.ring.mb,h.ring.ma,h.ring.cb,h.ring.ca,h.ring.ib,h.ring.ia,
    fun x hx => (h.ring.all x hx).symm,fun _ _ g => (h.ring.adj _ _ g.symm).symm⟩
  ed := h.de
  de := h.ed
  reg := h.reg
  big := h.big
  good := h.good

lemma Frame.tile (h : Frame c i j S e d) : Tile c i e := ⟨h.part.left,h.reg,h.big⟩

lemma Frame.cases (h : Frame c i j S e d) (x : Fin n) :
    x ∈ X ∪ Y ∨ x ∈ Z ∪ W ∨ (∃ a, x = e.face a) ∨ ∃ b, x = d.face b := by
  have hx : x ∈ (X ∪ Y) ∪ (Z ∪ W) ∪ S := h.part.cover ▸ Finset.mem_univ _
  rcases Finset.mem_union.mp hx with l|r
  · rcases Finset.mem_union.mp l with t|t
    · exact Or.inl t
    · exact Or.inr (Or.inl t)
  exact Or.inr (Or.inr (h.ring.all x r))

lemma Frame.ne (h : Frame c i j S e d) (a b) : e.face a ≠ d.face b := by
  intro k
  exact h.part.ne ((h.ring.ca a).symm.trans ((congrArg c k).trans (h.ring.cb b)))

lemma Frame.install (h : Frame c i j S e d) {α : Type}
    (l r : Fin n → α) (a b : I → α) :
    ∃ f : Fin n → α, (∀ x ∈ X ∪ Y, f x = l x) ∧ (∀ x ∈ Z ∪ W, f x = r x) ∧
      (∀ k, f (e.face k) = a k) ∧ (∀ k, f (d.face k) = b k) := by
  let f (x : Fin n) := if x ∈ X ∪ Y then l x else if x ∈ Z ∪ W then r x else
    if u : ∃ k, x = e.face k then a u.choose else
    if v : ∃ k, x = d.face k then b v.choose else l x
  have no (x) (hx : x ∈ S) : x ∉ X ∪ Y ∧ x ∉ Z ∪ W := by
    have := Finset.disjoint_right.mp h.part.outside hx
    simpa [not_or,and_assoc] using this
  refine ⟨f,fun x hx => if_pos hx,?_,?_,?_⟩
  · intro x hx
    unfold f
    rw [if_neg (Finset.disjoint_right.mp h.part.apart hx),if_pos hx]
  · intro k
    obtain ⟨l',r'⟩ := no _ (h.ring.ma k)
    have z : ∃ j, e.face k = e.face j := ⟨k,rfl⟩
    unfold f
    rw [if_neg l',if_neg r',dif_pos z,← h.ring.ia z.choose_spec]
  · intro k
    obtain ⟨l',r'⟩ := no _ (h.ring.mb k)
    have z : ∃ j, d.face k = d.face j := ⟨k,rfl⟩
    have v : ¬ ∃ j, d.face k = e.face j := fun ⟨j,w⟩ => h.ne j k w.symm
    unfold f
    rw [if_neg l',if_neg r',dif_neg v,dif_pos z,← h.ring.ib z.choose_spec]

lemma Frame.sp (h : Frame c i j S e d) (a) : e.spoke a ∈ X ∪ Y :=
  Finset.mem_union_right _ (h.tile.edge (A a)).1

lemma Frame.lk (h : Frame c i j S e d) (k) : e.link k ∈ X ∪ Y :=
  Finset.mem_union_right _ (h.tile.edge (K k)).1

lemma Frame.adj (h : Frame c i j S e d) (a) : G.Adj (e.face a) (e.spoke a) :=
  (h.tile.edge (A a)).2.2.symm

lemma Frame.notFace (h : Frame c i j S e d) (a b) : e.spoke a ≠ d.face b :=
  fun eq => Finset.disjoint_left.mp h.part.outside
    (Finset.mem_union_left _ (h.sp a)) (eq.symm ▸ h.ring.mb b)

lemma Frame.neighbors (h : Frame c i j S e d) (a) {x} (adj : G.Adj (e.face a) x) :
    x = e.spoke a ∨ ∃ b, b ≠ a ∧ x = d.face b := by
  obtain ⟨b,ba⟩ := exists_ne a
  obtain ⟨z,za,zb⟩ := third a b
  have s : ({e.spoke a,d.face b,d.face z} : Set (Fin n)) ⊆ G.neighborSet (e.face a) := by
    rintro y (rfl|rfl|rfl)
    · exact h.adj a
    · exact h.ring.adj _ _ ba.symm
    · exact h.ring.adj _ _ za.symm
  have eq := Set.eq_of_subset_of_ncard_le s (by
    rw [h.reg,Set.ncard_eq_three.mpr ⟨_,_,_,h.notFace a b,h.notFace a z,
      h.ring.ib.ne zb.symm,rfl⟩])
  have mem : x ∈ ({e.spoke a,d.face b,d.face z} : Set (Fin n)) := eq.symm ▸
    (show x ∈ G.neighborSet (e.face a) from adj)
  rcases mem with rfl|rfl|rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨_,ba,rfl⟩
  · exact Or.inr ⟨_,za,rfl⟩

end Hexagon

namespace Hexagon
open SimpleGraph Classical FourCut
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S D X Y Z W : Finset (Fin n)} {i j : Fin 2}
variable {e : Ends G X Y} {m b g : MapV n}
variable {d : Ends G Z W}
variable {l r : Port → Prop} {p q : I → I}

structure Wire (l r : Port → Prop) (p q : I → I) : Prop where
  agree : ∀ k, l (K k) ↔ r (K k)
  fwd : ∀ a, ¬ l (A a) → a ≠ p a ∧ ¬ r (A (p a)) ∧ q (p a) = a
  back : ∀ a, ¬ r (A a) → a ≠ q a ∧ ¬ l (A (q a)) ∧ p (q a) = a

lemma Wire.symm (w : Wire l r p q) : Wire r l q p :=
  ⟨fun k => (w.agree k).symm,w.back,w.fwd⟩

structure Laid (e : Ends G X Y) (d : Ends G Z W) (m : MapV n)
    (l : Port → Prop) (p : I → I) (f : MapV n) : Prop where
  loc : Loc G (X ∪ Y) m
  mark : Marks e m l
  same : ∀ x ∈ X ∪ Y, f x = m x
  spoke : ∀ a, l (A a) → f (e.face a) = e.spoke a
  face : ∀ a, ¬ l (A a) → f (e.face a) = d.face (p a)

variable {f : MapV n}

lemma Laid.interior (u : Laid e d m l p f) (v : Laid d e b r q f)
    (h : Frame c i j S e d) (w : Wire l r p q)
    (x) (hx : x ∈ X ∪ Y) : G.Adj x (f x) ∧ f (f x) = x := by
  rw [u.same x hx]
  refine ⟨u.loc.adj x hx,?_⟩
  by_cases internal : m x ∈ X ∪ Y
  · rw [u.same _ internal,u.loc.rev x hx internal]
  obtain ⟨t,rfl,ht⟩ := h.tile.leave u.loc hx internal
  have a := (u.mark t).mp ht
  rw [ht]
  rcases t with k|k
  · have g := (v.mark (K k)).mpr ((w.agree k).mp a)
    change b (d.link k) = d.far k at g
    change f (e.far k) = e.link k
    rw [h.ed,v.same _ (h.symm.lk k),g,h.de]
  · exact u.spoke k a

lemma Laid.outer (u : Laid e d m l p f) (v : Laid d e b r q f)
    (h : Frame c i j S e d) (w : Wire l r p q) (a) :
    G.Adj (e.face a) (f (e.face a)) ∧ f (f (e.face a)) = e.face a := by
  by_cases k : l (A a)
  · rw [u.spoke a k,u.same _ (h.sp a)]
    exact ⟨h.adj a,(u.mark (A a)).mpr k⟩
  · obtain ⟨ne,no,rev⟩ := w.fwd a k
    rw [u.face a k,v.face _ no,rev]
    exact ⟨h.ring.adj _ _ ne,rfl⟩

lemma Frame.join (h : Frame c i j S e d) (w : Wire l r p q)
    (u : Loc G (X ∪ Y) m) (mu : Marks e m l)
    (v : Loc G (Z ∪ W) b) (mv : Marks d b r) :
    ∃ f, Whole G f ∧ Laid e d m l p f ∧ Laid d e b r q f := by
  obtain ⟨f,hm,hb,hp,hq⟩ := h.install m b
    (fun a => if l (A a) then e.spoke a else d.face (p a))
    (fun a => if r (A a) then d.spoke a else e.face (q a))
  have L : Laid e d m l p f := ⟨u,mu,hm,fun a k => (hp a).trans (if_pos k),
    fun a k => (hp a).trans (if_neg k)⟩
  have R : Laid d e b r q f := ⟨v,mv,hb,fun a k => (hq a).trans (if_pos k),
    fun a k => (hq a).trans (if_neg k)⟩
  have g (x) : G.Adj x (f x) ∧ f (f x) = x := by
    rcases h.cases x with a|a|⟨k,rfl⟩|⟨k,rfl⟩
    · exact L.interior R h w x a
    · exact R.interior L h.symm w.symm x a
    · exact L.outer R h w k
    · exact R.outer L h.symm w.symm k
  exact ⟨_,⟨fun x => (g x).1,fun x => (g x).2⟩,L,R⟩

end Hexagon

namespace Hexagon
open SimpleGraph Classical FourCut
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S D X Y Z W : Finset (Fin n)} {i j : Fin 2}
variable {e : Ends G X Y} {m b g : MapV n}
variable {d : Ends G Z W}
variable {l r : Port → Prop} {p q : I → I}
variable {f : MapV n} {T U M : Fin n → Prop} {α β : I → Prop}

lemma Laid.clside (u : Laid e d m l p f) (h : Frame c i j S e d)
    (cl : ClosedAt G (X ∪ Y) m T)
    (gs : ∀ x ∈ X ∪ Y, M x = T x)
    (lk : ∀ k, ¬ l (K k) → (M (e.link k) ↔ M (e.far k)))
    (sp : ∀ a, ¬ l (A a) → (M (e.spoke a) ↔ M (e.face a)))
    (x) (hx : x ∈ X ∪ Y) (y) (a : G.Adj x y) (ne : f x ≠ y) : M x ↔ M y := by
  rw [u.same x hx] at ne
  by_cases hy : y ∈ X ∪ Y
  · rw [gs x hx,gs y hy]; exact cl x hx y hy a ne
  have v := (Finset.mem_union.mp hx).resolve_left fun b =>
    hy (Finset.mem_union_right _ (h.part.left.adj x b y a))
  have o := mem_exits.mpr (show x ∈ Y ∧ y ∉ X ∧ G.Adj x y from
    ⟨v,fun z => hy (Finset.mem_union_left _ z),a⟩)
  rcases e.cover h.part.left h.reg o with ⟨z,rfl,rfl⟩|⟨z,rfl,rfl⟩
  · exact sp z (mt (u.mark (A z)).mpr ne)
  · exact lk z (mt (u.mark (K z)).mpr ne)

lemma Laid.clface (u : Laid e d m l p f) (h : Frame c i j S e d)
    (sp : ∀ a, ¬ l (A a) → (M (e.spoke a) ↔ M (e.face a)))
    (ring : ∀ a b, a ≠ b → (¬ l (A a) → p a ≠ b) → (M (e.face a) ↔ M (d.face b)))
    (a) (y) (v : G.Adj (e.face a) y) (ne : f (e.face a) ≠ y) : M (e.face a) ↔ M y := by
  rcases h.neighbors a v with rfl|⟨z,za,rfl⟩
  · exact (sp a (mt (u.spoke a) ne)).symm
  · exact ring a z za.symm fun g k => ne ((u.face a g).trans (congrArg d.face k))

lemma Frame.constant (h : Frame c i j S e d) (w : Wire l r p q)
    (u : Loc G (X ∪ Y) m) (mu : Marks e m l) (v : Loc G (Z ∪ W) b) (mv : Marks d b r)
    (ct : ClosedAt G (X ∪ Y) m T) (cu : ClosedAt G (Z ∪ W) b U)
    (lk : ∀ k, ¬ l (K k) → (T (e.link k) ↔ U (d.link k)))
    (sa : ∀ a, ¬ l (A a) → (T (e.spoke a) ↔ α a))
    (sb : ∀ a, ¬ r (A a) → (U (d.spoke a) ↔ β a))
    (cycle : ∀ a b, a ≠ b → (¬ l (A a) → p a ≠ b) → (α a ↔ β b)) (z) :
    α z ↔ β z := by
  obtain ⟨f,hf,L,R⟩ := h.join w u mu v mv
  obtain ⟨M,ml,mr,ma,mb⟩ := h.install T U α β
  have ls (a) (no : ¬ l (A a)) : M (e.spoke a) ↔ M (e.face a) := by
    rw [ml _ (h.sp a),ma];exact sa a no
  have rs (a) (no : ¬ r (A a)) : M (d.spoke a) ↔ M (d.face a) := by
    rw [mr _ (h.symm.sp a),mb];exact sb a no
  have ll (k) (no : ¬ l (K k)) : M (e.link k) ↔ M (e.far k) := by
    rw [h.ed,ml _ (h.lk k),mr _ (h.symm.lk k)];exact lk k no
  have rr (k) (no : ¬ r (K k)) : M (d.link k) ↔ M (d.far k) := by
    rw [h.de,mr _ (h.symm.lk k),ml _ (h.lk k)]
    exact (lk k (mt (w.agree k).mp no)).symm
  have lr (a b) (ne : a ≠ b) (no : ¬ l (A a) → p a ≠ b) :
      M (e.face a) ↔ M (d.face b) := by rw [ma,mb]; exact cycle a b ne no
  have rl (a b) (ne : b ≠ a) (no : ¬ r (A b) → q b ≠ a) :
      M (d.face b) ↔ M (e.face a) := by
    refine (lr a b ne.symm ?_).symm
    intro g e
    obtain ⟨_,m,t⟩ := w.fwd a g
    subst b
    exact no m t
  rw [← ma,← mb]
  apply hf.constant h.reg h.good
  intro x y g ne
  rcases h.cases x with a|a|⟨k,rfl⟩|⟨k,rfl⟩
  · exact L.clside h ct ml ll ls x a y g ne
  · exact R.clside h.symm cu mr rr rs x a y g ne
  · exact L.clface h ls lr k y g ne
  · exact R.clface h.symm rs (fun a b => rl b a) k y g ne

end Hexagon

namespace Hexagon
open SimpleGraph Classical FourCut
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S D X Y Z W : Finset (Fin n)} {i j : Fin 2}
variable {e : Ends G X Y} {m b g : MapV n}
variable {d : Ends G Z W}

lemma link_two (k a x : I) : two k a (K x) ↔ x = k := by simp [K,A,two]
lemma spoke_two (k a x : I) : two k a (A x) ↔ x = a := by simp [K,A,two]
lemma link_rest (k x : I) : rest k (K x) ↔ x ≠ k := by simp [K,rest]
lemma spoke_rest (k x : I) : ¬ rest k (A x) := by simp [K,A,rest]

def step (a b x : I) : I := if x = a then b else if x = b then -x-a else -x-b
def turn (a b : I) : I := if a+1 = b then 2 else 1

lemma step_ok (a b x : I) (ne : x ≠ a) :
    x ≠ step a b x ∧ step a b x ≠ b ∧ step b a (step a b x) = x := by
  revert a b x
  decide +kernel

lemma wire_two (k a b : I) : Wire (two k a) (two k b) (step a b) (step b a) := by
  constructor
  · intro j; rw [link_two,link_two]
  · intro z; rw [spoke_two,spoke_two]; exact step_ok a b z
  · intro z; rw [spoke_two,spoke_two]; exact step_ok b a z

lemma wire_rest (k a b : I) : Wire (rest k) (rest k) (fun x => x + turn a b)
    (fun x => x - turn a b) := by
  have f : ∀ a b x : I, x ≠ x + turn a b ∧ x ≠ x - turn a b := by decide +kernel
  refine ⟨fun _ => Iff.rfl,fun x _ => ⟨(f a b x).1,spoke_rest _ _,?_⟩,
    fun x _ => ⟨(f a b x).2,spoke_rest _ _,?_⟩⟩
  · exact add_sub_cancel_right _ _
  · exact sub_add_cancel _ _

lemma eq_case (a x y : I) (ne : x ≠ y) (allow : x ≠ a → step a a x ≠ y) :
    x = a ↔ y ≠ a := by
  revert a x y
  decide +kernel
lemma different_case (a b x y : I) (ab : a ≠ b) (ne : x ≠ y)
    (allow : x ≠ a → step a b x ≠ y) : x ≠ b ↔ y ≠ a := by
  revert a b x y
  decide +kernel
lemma last_case (a b x y : I) (ab : a ≠ b) (ne : x ≠ y)
    (allow : x + turn a b ≠ y) : x = a ↔ y = b := by
  revert a b x y
  decide +kernel

lemma Frame.partner (h : Frame c i j S e d) (k : I) :
    ∃ (a : I) (m : MapV n), Loc G (Z ∪ W) m ∧ Marks d m (two k a) := by
  obtain ⟨a,ne⟩ : ∃ a : I, d.link k ≠ d.spoke a := by
    by_cases v : d.link k = d.spoke 0
    · exact ⟨1,fun e => (by decide : (0:I) ≠ 1) (d.sep (v.symm.trans e))⟩
    exact ⟨0,v⟩
  exact ⟨a,h.symm.tile.start k a ne⟩

lemma Frame.access (h : Frame c i j S e d) : Access e := by
  intro k a ne
  obtain ⟨m,hm,mm⟩ := h.tile.start k a ne
  obtain ⟨b,v,hv,mv⟩ := h.partner k
  obtain ⟨f,w,l,_⟩ := h.join (wire_two k a b) hm mm hv mv
  obtain ⟨y,z,tr⟩ := w.trio c h.reg _ l.same
  exact ⟨m,y,z,tr,mm⟩

lemma Frame.no_flat (h : Frame c i j S e d) {k a} (other : d.link k ≠ d.spoke a) :
    ¬ Flat e k a := by
  rintro ⟨m,b,g,tr,mk,T,cl,t,n⟩
  obtain ⟨v,hv,mv⟩ := h.symm.tile.start k a other
  have con := h.constant (wire_two k a a) tr.l mk hv mv (U := fun _ => True)
    (α := fun x => x = a) (β := fun y => y ≠ a) cl
    (fun _ _ _ _ _ _ => Iff.rfl)
    (fun z hz => iff_of_true (t z (mt (link_two _ _ _).mpr hz)) trivial)
    (fun z hz => iff_of_false (n z (mt (spoke_two _ _ _).mpr hz)) (mt (spoke_two _ _ _).mpr hz))
    (fun z hz => iff_of_true trivial (mt (spoke_two _ _ _).mpr hz))
    (fun x y ne ok => eq_case a x y ne (fun q => ok (mt (spoke_two _ _ _).mp q))) a
  exact con.mp rfl rfl

end Hexagon

namespace Hexagon
open SimpleGraph Classical FourCut
variable {n : ℕ} {G : SimpleGraph (Fin n)} {c : G.Coloring (Fin 2)}
variable {S D X Y Z W : Finset (Fin n)} {i j : Fin 2}
variable {e : Ends G X Y} {m b g : MapV n}
variable {d : Ends G Z W}

lemma signals {l : Port → Prop} (mr : Marks e m l) {k a}
    (path : Route G e m (K k) (A a)) :
    ∃ T, ClosedAt G (X ∪ Y) m T ∧
      (∀ j, ¬ l (K j) → (T (e.link j) ↔ j = k)) ∧
      ∀ z, ¬ l (A z) → (T (e.spoke z) ↔ z = a) := by
  obtain ⟨T,cl,t⟩ := path
  refine ⟨T,cl,?_,?_⟩
  · intro j h
    simpa [K,A,Ends.src] using t (K j) (mt (mr _).mp h)
  · intro z h
    simpa [K,A,Ends.src] using t (A z) (mt (mr _).mp h)

lemma Frame.no_cross (h : Frame c i j S e d) {u a b k z : I} {p q : Equiv.Perm I}
    (ab : a ≠ b) (ku : k ≠ u) (za : z ≠ a) (zb : z ≠ b)
    (l : Mixed e u a p) (r : Mixed d u b q) (pk : p k = z) (qk : q k = z) : False := by
  obtain ⟨_,m₁,_,_,tr₁,mr₁,P⟩ := l
  obtain ⟨_,m₂,_,_,tr₂,mr₂,Q⟩ := r
  obtain ⟨T,ct,tl,ts⟩ := signals mr₁ (P k ku)
  obtain ⟨U,cu,ul,us⟩ := signals mr₂ (Q k ku)
  rw [pk] at ts
  rw [qk] at us
  have con := h.constant (wire_two u a b) tr₁.l mr₁ tr₂.l mr₂
    (α := fun x => x ≠ b) (β := fun y => y ≠ a) ct cu
    (fun x hx => (tl x hx).trans (ul x (mt ((wire_two u a b).agree _).mpr hx)).symm)
    (fun x hx => (ts x hx).trans ⟨fun g => g.symm ▸ zb,
      fun g => four ab za.symm zb.symm (mt (spoke_two _ _ _).mpr hx) g⟩)
    (fun y hy => (us y hy).trans ⟨fun g => g.symm ▸ za,
      fun g => four ab za.symm zb.symm g (mt (spoke_two _ _ _).mpr hy)⟩)
    (fun x y ne ok => different_case a b x y ab ne (fun q => ok (mt (spoke_two _ _ _).mp q))) a
  exact con.mp ab rfl

lemma Frame.no_opposite (h : Frame c i j S e d) {k a b : I}
    (l : Pure e k a) (r : Pure d k b) : a = b := by
  by_contra ab
  obtain ⟨m₁,tr₁,mr₁,P⟩ := l
  obtain ⟨m₂,tr₂,mr₂,Q⟩ := r
  obtain ⟨T,ct,tl,ts⟩ := signals mr₁ P
  obtain ⟨U,cu,ul,us⟩ := signals mr₂ Q
  have con := h.constant (wire_rest k a b) tr₁ mr₁ tr₂ mr₂
    (α := fun x => x = a) (β := fun y => y = b) ct cu
    (fun x hx => (tl x hx).trans (ul x hx).symm) ts us
    (fun x y ne ok => last_case a b x y ab ne (ok (spoke_rest _ _))) a
  exact ab (con.mp rfl)

theorem realisation : Realisation := by
  intro n G c i j X Y Z W S e d reg big conn part ring ed de
  have h : Frame c i j S e d := ⟨part,ring,ed,de,reg,big,conn⟩
  refine ⟨h.tile.model h.access,h.symm.tile.model h.symm.access,?_,fun _ _ => Iff.rfl,
    fun _ _ => Iff.rfl⟩
  constructor
  · exact fun he hd => ⟨h.no_flat hd,h.symm.no_flat he⟩
  · exact fun ab ku za zb l r pk qk => h.no_cross ab ku za zb l r pk qk
  · exact fun l r => h.no_opposite l r

end Hexagon

theorem ProofTree.hexagon : SixStep.H2 := by
  exact Hexagon.conditional Hexagon.realisation

/-- Uniformly up to a given order, the small-cut-free case suffices. -/
theorem CutStep.built {N : ℕ} (splitCut : CutStep.H2) (core : CutStep.Core N) :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), n ≤ N → n % 4 = 2 → G.IsBipartite →
      (∀ v, (G.neighborSet v).ncard = 3) → TwoFactorHamiltonian G → Built G := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G le hn bip reg tf
    by_cases big : ∀ S : Finset (Fin n), 2 ≤ S.card → S.card + 2 ≤ n → 4 ≤ (∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard)
    · rcases core n G le hn bip reg tf big with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
      · exact Built.iso Built.complete f.symm
      · exact Built.iso Built.heawoodGraph f.symm
    push Not at big
    obtain ⟨S,hs,ht,hsmall⟩ := big
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    have hex : ∃ b : Fin n, b ∉ S := by
      by_contra! h
      have hh := Finset.eq_univ_of_forall h
      rw [hh, Finset.card_univ, Fintype.card_fin] at ht
      omega
    obtain ⟨b,hb⟩ := hex
    have hc := TourCuts.small_cut G (by decide : 3 ≤ 3) bip reg tf S a b ha hb (by omega)
    obtain ⟨l,r,A,B,hl,hr,ml,mr,ba,bb,ra,rb,ta,tb,x,y,e,⟨f⟩⟩ :=
      splitCut n G hn bip reg tf S hs ht hc.1 hc.2
    exact Built.iso (Built.product x y e (ih l hl A (le_trans hl.le le) ml ba ra ta) (ih r hr B (le_trans hr.le le) mr bb rb tb)) f

theorem OMA.solution : OMA.R_arxiv_2504_12095_R1_H2_R2.H1 := by
  classical
  intro n G hn bip reg tf
  apply or_iff_not_imp_left.mpr
  intro absent
  have force : SixStep.Force n := by
    intro m D le large cong b r t sq cut
    by_contra no
    exact absent ⟨m,D,le,large,cong,b,r,t,sq,cut,no⟩
  have core := SixStep.classify force ProofTree.hexagon
  refine ⟨CutStep.built ProofTree.split core n G le_rfl hn bip reg tf,?_⟩
  intro large s t b signs
  have built := SignCut.restricted ProofTree.split core n G le_rfl s t large hn b reg tf signs
  exact ProofTree.maximal n G s t large hn b reg tf built
