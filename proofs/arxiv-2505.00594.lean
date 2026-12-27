import OMAStatements.S_arxiv_2505_00594
import Mathlib

/-!
# Alternating cographs obstruct first-order modelization

We use finite first-order types inside full levels of a cotree. The argument
retains every child in these levels, even after the input is arbitrarily colored.
-/

open OMA.S_arxiv_2505_00594 FirstOrder
namespace Forest
noncomputable section
variable {s : Signature} {V K : Type}

/- A finite back-and-forth game on two parts of a single relational structure.
   P prescribes allowed matches, usually equality of auxiliary colors. -/
abbrev Rel (V : Type) := V → V → Prop
def add (R : Rel V) (a b : V) : Rel V := fun x y => R x y ∨ x = a ∧ y = b

structure Good (M : Relations s V) (P : Rel V) (U W : Set V) (R : Rel V) : Prop where
  mem : ∀ ⦃x y⦄, R x y → x ∈ U ∧ y ∈ W ∧ P x y
  eq : ∀ ⦃x y a b⦄, R x y → R a b → (x = a ↔ y = b)
  one : ∀ i, ∀ ⦃x y⦄, R x y → (x ∈ M.unary i ↔ y ∈ M.unary i)
  two : ∀ i, ∀ ⦃x y a b⦄, R x y → R a b → (M.binary i x a ↔ M.binary i y b)

def Game (M : Relations s V) (P : Rel V) (U W : Set V) : ℕ → Rel V → Prop
  | 0, R => Good M P U W R
  | q+1, R => Good M P U W R ∧
      (∀ x ∈ U, ∃ y ∈ W, Game M P U W q (add R x y)) ∧
      (∀ y ∈ W, ∃ x ∈ U, Game M P U W q (add R x y))

variable {M : Relations s V} {P R S : Rel V} {U W : Set V} {q k : ℕ}

lemma Game.good (h : Game M P U W q R) : Good M P U W R := by
  cases q with
  | zero => exact h
  | succ q => rw [Game] at h; exact h.1

lemma Game.weaken (h : Game M P U W q R) (hs : ∀ ⦃x y⦄, S x y → R x y) :
    Game M P U W q S := by
  induction q generalizing R S with
  | zero =>
    have g := h.good
    exact (show Good M P U W S from ⟨fun _ _ a => g.mem (hs a),
      fun _ _ _ _ a b => g.eq (hs a) (hs b), fun i _ _ a => g.one i (hs a),
      fun i _ _ _ _ a b => g.two i (hs a) (hs b)⟩)
  | succ q ih =>
    have g := h.good
    rw [Game] at h ⊢
    refine ⟨⟨fun _ _ a => g.mem (hs a), fun _ _ _ _ a b => g.eq (hs a) (hs b),
      fun i _ _ a => g.one i (hs a), fun i _ _ _ _ a b => g.two i (hs a) (hs b)⟩,?_,?_⟩
    · intro x hx
      obtain ⟨y,hy,e⟩ := h.2.1 x hx
      exact ⟨y,hy,ih e fun _ _ a => Or.imp_left (fun z => hs z) a⟩
    · intro y hy
      obtain ⟨x,hx,e⟩ := h.2.2 y hy
      exact ⟨x,hx,ih e fun _ _ a => Or.imp_left (fun z => hs z) a⟩

lemma Game.drop (h : Game M P U W (q+1) R) : Game M P U W q R := by
  induction q generalizing R with
  | zero => exact h.good
  | succ q ih =>
    rw [Game] at h ⊢
    exact ⟨h.1, fun x hx => let ⟨y,hy,e⟩ := h.2.1 x hx; ⟨y,hy,ih e⟩,
      fun y hy => let ⟨x,hx,e⟩ := h.2.2 y hy; ⟨x,hx,ih e⟩⟩

lemma Game.down (h : Game M P U W q R) (l : k ≤ q) : Game M P U W k R := by
  induction l with
  | refl => exact h
  | step _ ih => exact ih h.drop

lemma diagonal (M : Relations s V) (U : Set V) (q : ℕ)
    (hp : ∀ x ∈ U, P x x) (hr : ∀ ⦃x y⦄, R x y → x ∈ U ∧ x = y) :
    Game M P U U q R := by
  have g : Good M P U U R := by
    constructor
    · intro x y h
      obtain ⟨a,rfl⟩ := hr h
      exact ⟨a,a,hp _ a⟩
    · intro x y a b h k
      rw [(hr h).2,(hr k).2]
    · intro i x y h
      rw [(hr h).2]
    · intro i x y a b h k
      rw [(hr h).2,(hr k).2]
  induction q generalizing R with
  | zero => exact g
  | succ q ih =>
    rw [Game]
    have aux (x : V) (hx : x ∈ U) : Game M P U U q (add R x x) := by
      have e : ∀ ⦃u v⦄, add R x x u v → u ∈ U ∧ u = v := by
        rintro u v (h|⟨rfl,rfl⟩)
        · exact hr h
        · exact ⟨hx,rfl⟩
      apply ih e
      constructor
      · intro u v h
        obtain ⟨a,rfl⟩ := e h
        exact ⟨a,a,hp _ a⟩
      · intro u v a b h k; rw [(e h).2,(e k).2]
      · intro i u v h; rw [(e h).2]
      · intro i u v a b h k; rw [(e h).2,(e k).2]
    exact ⟨g,fun x h => ⟨x,h,aux x h⟩,fun x h => ⟨x,h,aux x h⟩⟩

/- Rank types for tuples. The type spaces are independent of the sizes of
the finite graphs and, in particular, of the branching of the cotrees. -/
abbrev Atom (s : Signature) (K : Type) (n : ℕ) :=
  (Fin n → K) × (Fin n → Fin n → Prop) × (Fin s.unary → Fin n → Prop) ×
    (Fin s.binary → Fin n → Fin n → Prop)

def Ty (s : Signature) (K : Type) : ℕ → ℕ → Type
  | 0, n => Atom s K n
  | q+1, n => Atom s K n × Set (Ty s K q (n+1))

instance tyFinite [Finite K] (q n : ℕ) : Finite (Ty s K q n) := by
  induction q generalizing n with
  | zero => rw [Ty]; infer_instance
  | succ q ih => rw [Ty]; let := ih (n+1); infer_instance

def atom (M : Relations s V) (c : V → K) {n : ℕ} (x : Fin n → V) : Atom s K n :=
  (c ∘ x, fun i j => x i = x j, fun a i => x i ∈ M.unary a, fun a i j => M.binary a (x i) (x j))

def ty (M : Relations s V) (c : V → K) (U : Set V) :
    (q : ℕ) → {n : ℕ} → (Fin n → V) → Ty s K q n
  | 0, _, x => atom M c x
  | q+1, _, x => (atom M c x, {t | ∃ z ∈ U, ty M c U q (Fin.cons z x) = t})

def like (c : V → K) : Rel V := fun x y => c x = c y
def pairs {n : ℕ} (x y : Fin n → V) : Rel V := fun a b => ∃ i, x i = a ∧ y i = b

variable {n : ℕ} {c : V → K} {x y : Fin n → V}

lemma pair_cons (a b : V) (x y : Fin n → V) :
    pairs (Fin.cons a x) (Fin.cons b y) = add (pairs x y) a b := by
  funext u v
  apply propext
  constructor
  · rintro ⟨i,hi,hj⟩
    cases i using Fin.cases with
    | zero => exact .inr ⟨hi.symm,hj.symm⟩
    | succ i => exact .inl ⟨i,hi,hj⟩
  · rintro (⟨i,hi,hj⟩|⟨rfl,rfl⟩)
    · exact ⟨i.succ,hi,hj⟩
    · exact ⟨0,rfl,rfl⟩

lemma atom_iff (hx : ∀ i, x i ∈ U) (hy : ∀ i, y i ∈ W) :
    atom M c x = atom M c y ↔ Good M (like c) U W (pairs x y) := by
  simp only [atom, Prod.mk.injEq, funext_iff, Function.comp_apply, eq_iff_iff]
  constructor
  · rintro ⟨h1,h2,h3,h4⟩
    constructor
    · rintro _ _ ⟨i,rfl,rfl⟩
      exact ⟨hx _,hy _,h1 i⟩
    · rintro _ _ _ _ ⟨i,rfl,rfl⟩ ⟨j,rfl,rfl⟩
      exact h2 i j
    · rintro a _ _ ⟨i,rfl,rfl⟩
      exact h3 a i
    · rintro a _ _ _ _ ⟨i,rfl,rfl⟩ ⟨j,rfl,rfl⟩
      exact h4 a i j
  · intro h
    have p (i : Fin n) : pairs x y (x i) (y i) := ⟨i,rfl,rfl⟩
    exact ⟨fun i => (h.mem (p i)).2.2,fun i j => h.eq (p i) (p j),
      fun a i => h.one a (p i),fun a i j => h.two a (p i) (p j)⟩

lemma ty_iff (hx : ∀ i, x i ∈ U) (hy : ∀ i, y i ∈ W) :
    ty M c U q x = ty M c W q y ↔ Game M (like c) U W q (pairs x y) := by
  induction q generalizing n with
  | zero => exact atom_iff hx hy
  | succ q ih =>
    have aux (a b : V) (ha : a ∈ U) (hb : b ∈ W) :
        (ty M c U q (Fin.cons a x) = ty M c W q (Fin.cons b y)) ↔
        Game M (like c) U W q (add (pairs x y) a b) := by
      rw [← pair_cons]
      apply ih
      · intro i; cases i using Fin.cases with
        | zero => exact ha
        | succ i => exact hx i
      · intro i; cases i using Fin.cases with
        | zero => exact hb
        | succ i => exact hy i
    rw [ty,ty]
    change @Eq (Atom s K n × Set (Ty s K q (n+1))) _ _ ↔ _
    rw [Prod.mk.injEq,Game,atom_iff hx hy]
    refine and_congr_right fun _ => ?_
    constructor
    · intro he
      constructor
      · intro a ha
        have e : ty M c U q (Fin.cons a x) ∈ {t | ∃ z ∈ U, ty M c U q (Fin.cons z x) = t} :=
          ⟨a,ha,rfl⟩
        rw [he] at e
        obtain ⟨b,hb,h⟩ := e
        exact ⟨b,hb,(aux a b ha hb).mp h.symm⟩
      · intro b hb
        have e : ty M c W q (Fin.cons b y) ∈ {t | ∃ z ∈ W, ty M c W q (Fin.cons z y) = t} :=
          ⟨b,hb,rfl⟩
        rw [← he] at e
        obtain ⟨a,ha,h⟩ := e
        exact ⟨a,ha,(aux a b ha hb).mp h⟩
    · rintro ⟨f,g⟩
      ext t
      constructor
      · rintro ⟨a,ha,rfl⟩
        obtain ⟨b,hb,h⟩ := f a ha
        exact ⟨b,hb,((aux a b ha hb).mpr h).symm⟩
      · rintro ⟨b,hb,rfl⟩
        obtain ⟨a,ha,h⟩ := g b hb
        exact ⟨a,ha,(aux a b ha hb).mpr h⟩

def single (a b : V) : Rel V := fun x y => x = a ∧ y = b
def blank : Rel V := fun _ _ => False

def color (M : Relations s V) (c : V → K) (q : ℕ) (U : Set V) (a : V) : Ty s K q 1 :=
  ty M c U q ![a]

def palette (M : Relations s V) (c : V → K) (q : ℕ) (U : Set V) : Set (Ty s K q 1) :=
  color M c q U '' U

lemma color_iff {a b : V} (ha : a ∈ U) (hb : b ∈ W) :
    color M c q U a = color M c q W b ↔ Game M (like c) U W q (single a b) := by
  have e : pairs ![a] ![b] = single a b := by
    funext u v
    apply propext
    constructor
    · rintro ⟨i,h,h'⟩
      fin_cases i
      exact ⟨h.symm,h'.symm⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨0,rfl,rfl⟩
  rw [color,color,← e]
  exact ty_iff (fun i => by fin_cases i; exact ha) (fun i => by fin_cases i; exact hb)

lemma of_palette (h : palette M c q U = palette M c q W) :
    Game M (like c) U W (q+1) blank := by
  rw [Game]
  refine ⟨⟨fun _ _ f => False.elim f,fun _ _ _ _ f => False.elim f,
    fun _ _ _ f => False.elim f,fun _ _ _ _ _ f => False.elim f⟩,?_,?_⟩
  · intro a ha
    obtain ⟨b,hb,e⟩ := (show color M c q U a ∈ palette M c q W by
      rw [← h]; exact ⟨a,ha,rfl⟩)
    exact ⟨b,hb,((color_iff ha hb).mp e.symm).weaken fun _ _ z => z.resolve_left id⟩
  · intro b hb
    obtain ⟨a,ha,e⟩ := (show color M c q W b ∈ palette M c q U by
      rw [h]; exact ⟨b,hb,rfl⟩)
    exact ⟨a,ha,((color_iff ha hb).mp e).weaken fun _ _ z => z.resolve_left id⟩

/- Connecting the game to the actual semantics of the statement. -/
open FirstOrder.Language

abbrev interp (M : Relations s V) : (language s).Structure V :=
  { funMap := fun f _ => f.elim
    RelMap := fun r a =>
      match r with
      | .nullary i => M.nullary i
      | .unary i => a 0 ∈ M.unary i
      | .binary i => M.binary i (a 0) (a 1) }

def depth {α : Type} : ∀ {j}, (language s).BoundedFormula α j → ℕ
  | _, .falsum => 0
  | _, .equal _ _ => 0
  | _, .rel _ _ => 0
  | _, .imp f g => max (depth f) (depth g)
  | _, .all f => depth f + 1

lemma match_term {α : Type} (M : Relations s V) {u v : α → V} (h : ∀ i, R (u i) (v i))
    (t : (language s).Term α) :
    letI := interp M
    R (t.realize u) (t.realize v) := by
  cases t with
  | var i => exact h i
  | func f _ => exact (show Empty from f).elim

lemma Game.form {α : Type} {j : ℕ} (f : (language s).BoundedFormula α j)
    (g : Game M P Set.univ Set.univ q R) (l : depth f ≤ q)
    {u v : α → V} {a b : Fin j → V} (hu : ∀ i, R (u i) (v i)) (ha : ∀ i, R (a i) (b i)) :
    letI := interp M
    f.Realize u a ↔ f.Realize v b := by
  let := interp M
  induction f generalizing q R with
  | falsum => exact Iff.rfl
  | @equal j t t' =>
    have ht (z : (language s).Term (α ⊕ Fin j)) :
        R (z.realize (Sum.elim u a)) (z.realize (Sum.elim v b)) :=
      match_term M (fun i => by cases i with | inl i => exact hu i | inr i => exact ha i) z
    exact g.good.eq (ht t) (ht t')
  | @rel j m r t =>
    have ht (i : Fin m) :
        R ((t i).realize (Sum.elim u a)) ((t i).realize (Sum.elim v b)) :=
      match_term M (fun z => by cases z with | inl z => exact hu z | inr z => exact ha z) (t i)
    change Symbol s m at r
    cases r with
    | nullary => exact Iff.rfl
    | unary i => exact g.good.one i (ht 0)
    | binary i => exact g.good.two i (ht 0) (ht 1)
  | imp f f' ih ih' =>
    rw [depth,max_le_iff] at l
    exact imp_congr (ih g l.1 hu ha) (ih' g l.2 hu ha)
  | @all j f ih =>
    rw [depth] at l
    have G := g.down l
    rw [Game] at G
    have go (x y : V) (h : Game M P Set.univ Set.univ (depth f) (add R x y)) :
        f.Realize u (Fin.snoc a x) ↔ f.Realize v (Fin.snoc b y) := by
      refine ih h le_rfl (fun i => .inl (hu i)) ?_
      intro i
      cases i using Fin.lastCases with
      | last => simp only [Fin.snoc_last]; exact .inr ⟨rfl,rfl⟩
      | cast i => simp only [Fin.snoc_castSucc]; exact .inl (ha i)
    constructor
    · intro h y
      obtain ⟨x,_,e⟩ := G.2.2 y (Set.mem_univ _)
      exact (go x y e).mp (h x)
    · intro h x
      obtain ⟨y,_,e⟩ := G.2.1 x (Set.mem_univ _)
      exact (go x y e).mpr (h y)

lemma Game.fo (g : Game M P Set.univ Set.univ q R)
    (f : (language s).Formula (Fin n)) (l : depth f ≤ q)
    (h : ∀ i, R (x i) (y i)) : realizes M f x ↔ realizes M f y :=
  g.form f l h (a := Fin.elim0) (b := Fin.elim0) (fun i => i.elim0)

/- Composition over a partition, allowing a different matching condition in
each block. This lets us fix all points outside a module. -/
structure Parts {I : Type} (U : Set V) (A : I → Set V) : Prop where
  sub : ∀ i, A i ⊆ U
  total : ∀ x ∈ U, ∃ i, x ∈ A i
  sep : ∀ ⦃i j⦄, i ≠ j → Disjoint (A i) (A j)

lemma glue {I : Type} {A B : I → Set V} (ha : Parts U A) (hb : Parts W B)
    {L : I → Rel V} (refineP : ∀ i, ∀ ⦃x y⦄, x ∈ A i → y ∈ B i → L i x y → P x y)
    (cross : ∀ ⦃i j⦄, i ≠ j → ∀ ⦃x y a b⦄, x ∈ A i → y ∈ B i → L i x y →
      a ∈ A j → b ∈ B j → L j a b → ∀ t, M.binary t x a ↔ M.binary t y b)
    (D : I → Rel V) (gs : ∀ i, Game M (L i) (A i) (B i) q (D i))
    (hs : ∀ ⦃x y⦄, R x y → ∃ i, D i x y) :
    Game M P U W q R := by
  classical
  induction q generalizing R D with
  | zero =>
    change Good M P U W R
    constructor
    · intro x y h
      obtain ⟨i,e⟩ := hs h
      obtain ⟨a,b,p⟩ := (gs i).good.mem e
      exact ⟨ha.sub _ a,hb.sub _ b,refineP i a b p⟩
    · intro x y a b h k
      obtain ⟨i,e⟩ := hs h
      obtain ⟨j,f⟩ := hs k
      by_cases l : i = j
      · subst j; exact (gs i).good.eq e f
      obtain ⟨u,v,_⟩ := (gs i).good.mem e
      obtain ⟨u',v',_⟩ := (gs j).good.mem f
      constructor
      · rintro rfl; exact (Set.disjoint_left.mp (ha.sep l) u u').elim
      · rintro rfl; exact (Set.disjoint_left.mp (hb.sep l) v v').elim
    · intro t x y h
      obtain ⟨i,e⟩ := hs h
      exact (gs i).good.one t e
    · intro t x y a b h k
      obtain ⟨i,e⟩ := hs h
      obtain ⟨j,f⟩ := hs k
      by_cases l : i = j
      · subst j; exact (gs i).good.two t e f
      obtain ⟨u,v,p⟩ := (gs i).good.mem e
      obtain ⟨u',v',p'⟩ := (gs j).good.mem f
      exact cross l u v p u' v' p' t
  | succ q ih =>
    have step (i : I) (x y : V)
        (g : Game M (L i) (A i) (B i) q (add (D i) x y)) :
        Game M P U W q (add R x y) := by
      apply ih (fun j => if i = j then add (D j) x y else D j)
      · intro j
        split
        · next h => subst j; exact g
        · exact (gs j).drop
      · rintro a b (e|⟨rfl,rfl⟩)
        · obtain ⟨j,h⟩ := hs e
          exact ⟨j,by split; exact .inl h; exact h⟩
        · exact ⟨i,by rw [if_pos rfl]; exact .inr ⟨rfl,rfl⟩⟩
    rw [Game]
    refine ⟨(ih D (fun i => (gs i).drop) hs).good,?_,?_⟩
    · intro x hx
      obtain ⟨i,hi⟩ := ha.total x hx
      have hh := gs i
      rw [Game] at hh
      obtain ⟨y,hy,g⟩ := hh.2.1 x hi
      exact ⟨y,hb.sub _ hy,step i x y g⟩
    · intro y hy
      obtain ⟨i,hi⟩ := hb.total y hy
      have hh := gs i
      rw [Game] at hh
      obtain ⟨x,hx,g⟩ := hh.2.2 y hi
      exact ⟨x,ha.sub _ hx,step i x y g⟩

lemma parts₂ {A B : Set V} (h : Disjoint A B) :
    Parts (A ∪ B) (fun i : Bool => if i then A else B) := by
  constructor
  · intro i; cases i
    · exact Set.subset_union_right
    · exact Set.subset_union_left
  · rintro x (hx|hx)
    · exact ⟨true,hx⟩
    · exact ⟨false,hx⟩
  · intro i j e; cases i <;> cases j <;> first | exact (e rfl).elim | exact h | exact h.symm

lemma Game.outside (g : Game M (like c) U U q R)
    (cross : ∀ ⦃x y⦄, x ∈ U → y ∈ U → c x = c y → ∀ z ∉ U, ∀ t,
      (M.binary t x z ↔ M.binary t y z) ∧ (M.binary t z x ↔ M.binary t z y)) :
    Game M (like c) Set.univ Set.univ q
      (fun x y => R x y ∨ x ∉ U ∧ x = y) := by
  have p := parts₂ (disjoint_compl_right (a := U))
  rw [Set.union_compl_self] at p
  refine glue p p (L := fun i => if i then like c else Eq) ?_ ?_
    (fun i => if i then R else fun x y => x ∉ U ∧ x = y) ?_ ?_
  · intro i x y _ _ h; cases i
    · exact congrArg c (show x = y from h)
    · exact h
  · intro i j h x y a b hx hy e ha hb f t
    cases i <;> cases j
    · exact (h rfl).elim
    · change x = y at e; subst y
      exact (cross ha hb f x hx t).2
    · change a = b at f; subst b
      exact (cross hx hy e a ha t).1
    · exact (h rfl).elim
  · intro i; cases i
    · exact diagonal M Uᶜ q (P:=Eq) (R:=fun x y => x ∉ U ∧ x = y)
        (fun _ _ => rfl) (fun _ _ h => h)
    · exact g
  · rintro x y (h|h)
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩

/- Work with infinite addresses, of which only a finite initial segment is
used. Having arbitrary continuations avoids bookkeeping at the bottom. -/
variable {b : ℕ}
abbrev Path (b : ℕ) := ℕ → Fin b
def Same (d : ℕ) (x y : Path b) := ∀ i, i < d → x i = y i
def Fork (d : ℕ) (x y : Path b) := Same d x y ∧ x d ≠ y d
variable {d h l : ℕ} {u v z : Path b}

lemma Same.rfl (x : Path b) (d : ℕ) : Same d x x := fun _ _ => Eq.refl _
lemma Same.symm (e : Same d u v) : Same d v u := fun _ i => (e _ i).symm
lemma Same.trans (e : Same d u v) (f : Same d v z) : Same d u z :=
  fun _ i => (e _ i).trans (f _ i)
lemma Same.le (e : Same d u v) (f : l ≤ d) : Same l u v :=
  fun _ i => e _ (i.trans_le f)
lemma Same.next (e : Same d u v) (f : u d = v d) : Same (d+1) u v := by
  intro i l
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp l) with hl|rfl
  · exact e _ hl
  · exact f

lemma Fork.symm (e : Fork d u v) : Fork d v u := ⟨e.1.symm,Ne.symm e.2⟩
lemma Fork.move {a f : Path b} (e : Fork d u v) (hu : Same (d+1) a u)
    (hv : Same (d+1) f v) : Fork d a f :=
  ⟨(hu.le d.le_succ).trans (e.1.trans (hv.le d.le_succ).symm),by
    rw [hu _ (Nat.lt_succ_self d), hv _ (Nat.lt_succ_self d)]
    exact e.2⟩

lemma fork_of_not (e : ¬Same d u v) : ∃ i < d, Fork i u v := by
  classical
  unfold Same at e
  push Not at e
  let j := Nat.find e
  have m : j < d ∧ u j ≠ v j := Nat.find_spec e
  exact ⟨j,m.1,fun i hi => by_contra fun h =>
    Nat.find_min e hi ⟨hi.trans m.1,h⟩, m.2⟩

def node (f : V → Path b) (d : ℕ) (u : Path b) : Set V := {a | Same d (f a) u}
def kid (d : ℕ) (u : Path b) (i : Fin b) : Path b := Function.update u d i
@[simp] lemma kid_here (d : ℕ) (u : Path b) (i : Fin b) : kid d u i d = i :=
  Function.update_self ..
lemma kid_same (d : ℕ) (u : Path b) (i : Fin b) : Same d (kid d u i) u :=
  fun _ h => Function.update_of_ne h.ne ..

variable {f : V → Path b}
lemma node_eq (f : V → Path b) (e : Same d u v) : node f d u = node f d v :=
  Set.ext fun _ => ⟨fun a => Same.trans a e,fun a => Same.trans a e.symm⟩
lemma node_sub (f : V → Path b) (e : Same d u v) (hd : d ≤ l) :
    node f l u ⊆ node f d v := fun _ h => (Same.le h hd).trans e
lemma mem_kid {a : V} {i : Fin b} :
    a ∈ node f (d+1) (kid d u i) ↔ a ∈ node f d u ∧ f a d = i := by
  constructor
  · intro h
    have e : Same (d+1) (f a) (kid d u i) := h
    exact ⟨(e.le d.le_succ).trans (kid_same d u i),by simpa using e d d.lt_succ_self⟩
  · rintro ⟨p,q⟩
    exact (Same.trans p (kid_same d u i).symm).next (q.trans (kid_here ..).symm)

lemma children (f : V → Path b) (u : Path b) (d : ℕ) (π : Equiv.Perm (Fin b)) :
    Parts (node f d u) (fun i => node f (d+1) (kid d u (π i))) := by
  constructor
  · exact fun _ _ h => (mem_kid.mp h).1
  · intro x h
    exact ⟨π.symm (f x d),mem_kid.mpr ⟨h,(π.apply_symm_apply _).symm⟩⟩
  · intro i j e
    exact Set.disjoint_left.mpr fun _ a b =>
      e (π.injective ((mem_kid.mp a).2.symm.trans (mem_kid.mp b).2))

lemma kid_fork {i j : Fin b} (ne : i ≠ j) {a a' : V}
    (x : a ∈ node f (d+1) (kid d u i)) (y : a' ∈ node f (d+1) (kid d u j)) :
    Fork d (f a) (f a') := by
  obtain ⟨hx,ix⟩ := mem_kid.mp x
  obtain ⟨hy,iy⟩ := mem_kid.mp y
  exact ⟨Same.trans hx (Same.symm hy),by rwa [ix,iy]⟩

def Uniform (M : Relations s V) (c : V → K) (f : V → Path b) (q : ℕ) (z : Path b)
    (d h : ℕ) :=
  ∀ l, d ≤ l → l ≤ d+h → ∀ u v, Same d u z → Same d v z →
    palette M c q (node f l u) = palette M c q (node f l v)

def Shape (M : Relations s V) (c : V → K) (f : V → Path b) :=
  ∀ ⦃i : ℕ⦄ ⦃x a y b : V⦄, Fork i (f x) (f a) → Fork i (f y) (f b) →
    c x = c y → c a = c b → ∀ t, M.binary t x a ↔ M.binary t y b

lemma Shape.fix (m : Shape M c f) (g : Game M (like c) (node f d u) (node f d u) q R) :
    Game M (like c) Set.univ Set.univ q (fun x y => R x y ∨ x ∉ node f d u ∧ x = y) := by
  apply g.outside
  intro x y hx hy e a ha t
  obtain ⟨i,hi,hf⟩ := fork_of_not (show ¬Same d (f a) u from ha)
  have h1 := hf.move (Same.rfl (f a) (i+1)) (Same.le hx hi)
  have h2 := hf.move (Same.rfl (f a) (i+1)) (Same.le hy hi)
  exact ⟨m h1.symm h2.symm e rfl t,m h1 h2 rfl e t⟩

def Bare (M : Relations s V) (c : V → K) (f : V → Path b) (q : ℕ) (z : Path b)
    (d h : ℕ) :=
  ∀ l, d ≤ l → l ≤ d+h → ∀ u v, Same d u z → Same d v z →
    Game M (like c) (node f l u) (node f l v) q blank

lemma Uniform.bare (a : Uniform M c f q z d h) : Bare M c f q z d h :=
  fun l x y u v e e' => (of_palette (a l x y u v e e')).drop

lemma Shape.assemble (m : Shape M c f) (π : Equiv.Perm (Fin b))
    (g : ∀ i, ∃ S, Game M (like c) (node f (l+1) (kid l u i))
      (node f (l+1) (kid l v (π i))) q S ∧
      ∀ ⦃x y⦄, R x y → f x l = i → S x y) :
    Game M (like c) (node f l u) (node f l v) q R := by
  choose D gd hd using g
  refine glue (children f u l (Equiv.refl _)) (children f v l π)
    (L:= fun _ => like c) (fun _ _ _ _ _ a => a) ?_ D gd
    (fun x y r => ⟨f x l,hd _ r rfl⟩)
  intro i j e x y a b hx hy ex ha hb ea
  exact m (kid_fork e hx ha) (kid_fork (π.injective.ne e) hy hb) ex ea

lemma Same.kid {i : Fin b} (p : Same d u z) (e : d ≤ l) :
    Same d (Forest.kid l u i) z := ((kid_same l u i).le e).trans p

lemma extend1 (m : Shape M c f) (a : Bare M c f q z d h)
    (hu : Same d u z) (hv : Same d v z) (lo : d ≤ l) (hi : l < d+h)
    (g : Game M (like c) (node f (l+1) u) (node f (l+1) v) q R) :
    Game M (like c) (node f l u) (node f l v) q R := by
  let π := Equiv.swap (u l) (v l)
  apply m.assemble π
  · intro i
    by_cases hi' : i = u l
    · subst i
      refine ⟨R,?_,fun _ _ r _ => r⟩
      simpa only [π,Equiv.swap_apply_left,kid,Function.update_eq_self] using g
    · refine ⟨blank,a (l+1) (by omega) hi _ _ (hu.kid lo) (hv.kid lo),?_⟩
      intro x y r e
      exact (hi' (e.symm.trans ((g.good.mem r).1 l l.lt_succ_self))).elim

lemma extendMany (m : Shape M c f) (a : Bare M c f q z d h)
    (hu : Same d u z) (hv : Same d v z) {i : ℕ} (lo : d ≤ l) (mid : l ≤ i)
    (hi : i ≤ d+h) (g : Game M (like c) (node f i u) (node f i v) q R) :
    Game M (like c) (node f l u) (node f l v) q R := by
  induction mid with
  | refl => exact g
  | @step j hj ih => exact ih (by omega) (extend1 m a hu hv (lo.trans hj) hi g)

lemma Shape.inBand (m : Shape M c f) (a : Bare M c f q z d h)
    (hu : Same d u z) (hv : Same d v z) (lo : d ≤ l) (hi : l ≤ d+h)
    (g : Game M (like c) (node f l u) (node f l v) q R) :
    Game M (like c) Set.univ Set.univ q (fun x y => R x y ∨ x ∉ node f d z ∧ x = y) := by
  apply m.fix
  rw [← node_eq f hu]
  have e := extendMany m a hu hv le_rfl lo hi g
  rwa [node_eq f hv,← node_eq f hu] at e

/- A block of full levels with identical pointed palettes at each level.
No child is pruned from a level we keep. -/
lemma constant_band {A : Type} [Finite A] (t : V → A) (f : V → Path b) (h k : ℕ)
    (u : Path b) (d : ℕ) (hk : (t '' node f d u).ncard ≤ k) :
    ∃ z l, Same d z u ∧ d ≤ l ∧ l ≤ d+k*h ∧
      ∀ i, l ≤ i → i ≤ l+h → ∀ v, Same l v z → t '' node f i v = t '' node f l z := by
  induction k generalizing u d with
  | zero =>
    refine ⟨u,d,Same.rfl u d,le_rfl,by simp,?_⟩
    intro i a _ v e
    have s := Set.image_mono (f:=t) (node_sub f e a)
    by_contra hn
    have ht := Set.ncard_lt_ncard (show t '' node f i v ⊂ t '' node f d u from ⟨s,fun z => hn (Set.Subset.antisymm s z)⟩)
    omega
  | succ k ih =>
    by_cases yes : ∀ i, d ≤ i → i ≤ d+h → ∀ v, Same d v u →
        t '' node f i v = t '' node f d u
    · exact ⟨u,d,Same.rfl u d,le_rfl,by omega,yes⟩
    push Not at yes
    obtain ⟨i,lo,hi,v,hv,e⟩ := yes
    have s := Set.image_mono (f:=t) (node_sub f hv lo)
    have ht := Set.ncard_lt_ncard (show t '' node f i v ⊂ t '' node f d u from ⟨s,fun z => e (Set.Subset.antisymm s z)⟩)
    obtain ⟨z,l,hz,a,b',c⟩ := ih v i (by omega)
    exact ⟨z,l,(hz.le lo).trans hv,lo.trans a,by rw [Nat.succ_mul]; omega,c⟩

def tag (M : Relations s V) (c : V → K) (f : V → Path b) (q L : ℕ) (x : V) :=
  color M c q (node f L (f x)) x

lemma self_mem (f : V → Path b) (d : ℕ) (x : V) : x ∈ node f d (f x) := Same.rfl _ _

lemma tag_game {x y : V} {L : ℕ}
    (e : tag M c f q L x = tag M c f q L y) :
    Game M (like c) (node f L (f x)) (node f L (f y)) q (single x y) :=
  (color_iff (self_mem f L x) (self_mem f L y)).mp e

lemma game_to_color {x y : V} (e : Game M (like c) U W q (single x y)) :
    color M c q U x = color M c q W y :=
  (color_iff (e.good.mem (x:=x) (y:=y) ⟨rfl,rfl⟩).1
    (e.good.mem (x:=x) (y:=y) ⟨rfl,rfl⟩).2.1).mpr e

def room (s : Signature) (K : Type) (q h : ℕ) := (Nat.card (Ty s K q 1)+1)*h

lemma sharpen [Finite K] (m : Shape M c f)
    (a : Bare M c f q z d (room s K q h)) :
    ∃ u l, Same d u z ∧ d ≤ l ∧ l+h ≤ d+room s K q h ∧ Uniform M c f q u l h := by
  let L := d+room s K q h
  let t := tag M c f q L
  obtain ⟨u,l,p,e,r,g⟩ := constant_band t f h (Nat.card (Ty s K q 1)) z d
    (Set.ncard_le_card _)
  have hl : l+h ≤ L := by unfold L room; rw [Nat.succ_mul]; omega
  refine ⟨u,l,p,e,hl,?_⟩
  intro i lo hi
  have sub (v w : Path b) (hv : Same l v u) (hw : Same l w u) :
      palette M c q (node f i v) ⊆ palette M c q (node f i w) := by
    rintro _ ⟨x,hx,rfl⟩
    have e' := (g i lo hi v hv).trans (g i lo hi w hw).symm
    obtain ⟨y,hy,eq⟩ := (show t x ∈ t '' node f i w by rw [← e']; exact ⟨x,hx,rfl⟩)
    refine ⟨y,hy,game_to_color ?_⟩
    have hz (x : V) (v : Path b) (xv : x ∈ node f i v) (vu : Same l v u) :
        Same d (f x) z := (((Same.le xv lo).trans vu).le e).trans p
    have eg := extendMany m a (hz y w hy hw) (hz x v hx hv) (e.trans lo)
      (hi.trans hl) (le_refl L) (tag_game (show tag M c f q L y = tag M c f q L x from eq))
    rwa [node_eq f (show Same i (f x) v from hx),node_eq f (show Same i (f y) w from hy)] at eg
  exact fun v w hv hw => Set.Subset.antisymm (sub v w hv hw) (sub w v hw hv)

def need (s : Signature) (K : Type) : ℕ → ℕ → ℕ
  | 0, h => room s K 0 h
  | q+1, h => need s K q (room s K (q+1) h)

theorem levels [Finite K] (m : Shape M c f) (z : Path b) (q h : ℕ) :
    ∃ u d, d+h ≤ need s K q h ∧ Uniform M c f q u d h := by
  induction q generalizing h with
  | zero =>
    have a : Bare M c f 0 z 0 (room s K 0 h) := by
      intro l _ _ u v _ _
      rw [Game]
      exact ⟨fun _ _ r => False.elim r,fun _ _ _ _ r => False.elim r,
        fun _ _ _ r => False.elim r,fun _ _ _ _ _ r => False.elim r⟩
    obtain ⟨u,d,_,_,r,g⟩ := sharpen m a
    exact ⟨u,d,by simpa only [need,Nat.zero_add] using r,g⟩
  | succ q ih =>
    obtain ⟨v,i,hi,a⟩ := ih (room s K (q+1) h)
    have a' : Bare M c f (q+1) v i (room s K (q+1) h) :=
      fun l lo h' u w hu hw => of_palette (a l lo h' u w hu hw)
    obtain ⟨u,d,_,_,r,g⟩ := sharpen m a'
    exact ⟨u,d,r.trans hi,g⟩

lemma two_perm {i j a a' : Fin b} (h : i ≠ j) (h' : a ≠ a') :
    ∃ π : Equiv.Perm (Fin b), π i = a ∧ π j = a' := by
  let τ := Equiv.swap i a
  have e : τ i = a := Equiv.swap_apply_left ..
  have d : a ≠ τ j := e ▸ τ.injective.ne h
  exact ⟨τ.trans (Equiv.swap (τ j) a'),by
    rw [Equiv.trans_apply,e,Equiv.swap_apply_of_ne_of_ne d h'],Equiv.swap_apply_left ..⟩

def double (x y a b : V) : Rel V := fun u v => single x y u v ∨ single a b u v

lemma Shape.together (m : Shape M c f) (t : Uniform M c f q z d h)
    {x y a a' : V} (hx : x ∈ node f d z) (hy : y ∈ node f d z)
    (e : Fork l (f x) (f a)) (e' : Fork l (f y) (f a'))
    (lo : d ≤ l) (hi : l < d+h)
    (tx : tag M c f q (d+h) x = tag M c f q (d+h) y)
    (ta : tag M c f q (d+h) a = tag M c f q (d+h) a') :
    Game M (like c) Set.univ Set.univ q (double x y a a') := by
  obtain ⟨π,p,r⟩ := two_perm e.2 e'.2
  have ha := (e.1.symm.le lo).trans hx
  have ha' := (e'.1.symm.le lo).trans hy
  have one := extendMany m t.bare hx hy (show d ≤ l+1 by omega) hi le_rfl (tag_game tx)
  have two := extendMany m t.bare ha ha' (show d ≤ l+1 by omega) hi le_rfl (tag_game ta)
  suffices G : Game M (like c) (node f l (f x)) (node f l (f y)) q (double x y a a') from
    (m.inBand t.bare hx hy lo hi.le G).weaken (fun _ _ s => .inl s)
  apply m.assemble π
  intro i
  by_cases ix : i = f x l
  · subst i
    refine ⟨single x y,?_,?_⟩
    · simpa only [p,kid,Function.update_eq_self] using one
    · rintro u v (g|⟨rfl,rfl⟩) hj
      · exact g
      · exact (e.2 hj.symm).elim
  by_cases ia : i = f a l
  · subst i
    refine ⟨single a a',?_,?_⟩
    · rw [r]
      have a1 : Same (l+1) (kid l (f x) (f a l)) (f a) :=
        ((kid_same _ _ _).trans e.1).next (kid_here ..)
      have a2 : Same (l+1) (kid l (f y) (f a' l)) (f a') :=
        ((kid_same _ _ _).trans e'.1).next (kid_here ..)
      rwa [node_eq f a1,node_eq f a2]
    · rintro u v (⟨rfl,rfl⟩|g) hj
      · exact (e.2 hj).elim
      · exact g
  refine ⟨blank,t.bare (l+1) (by omega) hi _ _ (Same.kid hx lo) (Same.kid hy lo),?_⟩
  rintro u v (⟨rfl,rfl⟩|⟨rfl,rfl⟩) hj
  · exact (ix hj.symm).elim
  · exact (ia hj.symm).elim

/- Passing game comparisons to an interpreted structure. One extra round
suffices to compare the covers of an interpreted relation. -/
variable {t : Signature} {Y : Type}
abbrev expanded (T : Transduction s t) : Signature :=
  ⟨s.nullary, s.unary + T.colors, s.binary + 1⟩

structure View (T : Transduction s t) (A : Relations (expanded T) V)
    (N : Relations t Y) (e : Y ↪ V) : Prop where
  dom : ∀ x, realizes A T.domain ![x] ↔ x ∈ Set.range e
  unary : ∀ i x, realizes A (T.unary i) ![e x] ↔ x ∈ N.unary i
  binary : ∀ i x y, realizes A (T.binary i) ![e x,e y] ↔ N.binary i x y

def bound (T : Transduction s t) :=
  max (depth T.domain) (max (Finset.univ.sup fun i => depth (T.unary i))
    (Finset.univ.sup fun i => depth (T.binary i)))

variable {T : Transduction s t} {A : Relations (expanded T) V}
    {N : Relations t Y} {e : Y ↪ V}
lemma Game.unary (g : Game M P Set.univ Set.univ q R)
    (φ : (language s).Formula (Fin 1)) (l : depth φ ≤ q) {x y : V} (h : R x y) :
    realizes M φ ![x] ↔ realizes M φ ![y] :=
  g.fo φ l (fun i => by fin_cases i; exact h)

lemma Game.binary (g : Game M P Set.univ Set.univ q R)
    (φ : (language s).Formula (Fin 2)) (l : depth φ ≤ q)
    {x y a b : V} (h : R x y) (h' : R a b) :
    realizes M φ ![x,a] ↔ realizes M φ ![y,b] :=
  g.fo φ l (fun i => by fin_cases i; exact h; exact h')

lemma View.range (o : View T A N e)
    (g : Game A P Set.univ Set.univ (bound T) R) {x y : V} (h : R x y) :
    x ∈ Set.range e ↔ y ∈ Set.range e :=
  (o.dom x).symm.trans ((g.unary T.domain (le_max_left ..) h).trans (o.dom y))

lemma View.one (o : View T A N e)
    (g : Game A P Set.univ Set.univ (bound T) R) {x y : Y} (h : R (e x) (e y))
    (i : Fin t.unary) : x ∈ N.unary i ↔ y ∈ N.unary i := by
  rw [← o.unary,← o.unary]
  exact g.unary _ ((Finset.le_sup (f:=fun i => depth (T.unary i)) (Finset.mem_univ i)).trans
    ((le_max_left ..).trans (le_max_right ..))) h

lemma View.two (o : View T A N e)
    (g : Game A P Set.univ Set.univ (bound T) R) {x y a b : Y}
    (h : R (e x) (e y)) (h' : R (e a) (e b))
    (i : Fin t.binary) : N.binary i x a ↔ N.binary i y b := by
  rw [← o.binary,← o.binary]
  exact g.binary _ ((Finset.le_sup (f:=fun i => depth (T.binary i)) (Finset.mem_univ i)).trans
    ((le_max_right ..).trans (le_max_right ..))) h h'

lemma View.cover (o : View T A N e)
    (g : Game A P Set.univ Set.univ (bound T + 1) R) {x y a b : Y}
    (h : R (e x) (e y)) (h' : R (e a) (e b))
    (i : Fin t.binary) : Cover (N.binary i) x a ↔ Cover (N.binary i) y b := by
  unfold Cover
  rw [o.two g.drop h h' i]
  refine and_congr_right fun _ => not_congr ?_
  rw [Game] at g
  constructor
  · rintro ⟨z,hx,hz⟩
    obtain ⟨w,_,gw⟩ := g.2.1 (e z) (Set.mem_univ _)
    have f : add R (e z) w (e z) w := .inr ⟨rfl,rfl⟩
    obtain ⟨j,rfl⟩ := (o.range gw f).mp ⟨z,rfl⟩
    exact ⟨j,(o.two gw (.inl h) f i).mp hx,(o.two gw f (.inl h') i).mp hz⟩
  · rintro ⟨z,hy,hz⟩
    obtain ⟨w,_,gw⟩ := g.2.2 (e z) (Set.mem_univ _)
    have f : add R w (e z) w (e z) := .inr ⟨rfl,rfl⟩
    obtain ⟨j,rfl⟩ := (o.range gw f).mpr ⟨z,rfl⟩
    exact ⟨j,(o.two gw (.inl h) f i).mpr hy,(o.two gw f (.inl h') i).mpr hz⟩

structure Patch (N : Relations t Y) {J : Type} (p : Y → Path b) (g : Y → J)
    (z : Path b) (d h : ℕ) : Prop where
  rich : ∀ ⦃x⦄, x ∈ node p d z → ∀ u, Same d u z →
    ∃ y ∈ node p (d+h) u, g x = g y
  outer : ∀ ⦃x y⦄, x ∈ node p d z → y ∈ node p d z → g x = g y →
    ∀ a ∉ node p d z, ∀ t,
      (N.binary t x a ↔ N.binary t y a) ∧ (N.binary t a x ↔ N.binary t a y)
  table : ∀ ⦃x y a a' i⦄, x ∈ node p d z → y ∈ node p d z →
    Fork i (p x) (p a) → Fork i (p y) (p a') → d ≤ i → i < d+h →
    g x = g y → g a = g a' → ∀ j,
      (N.binary j x a ↔ N.binary j y a') ∧
      (Cover (N.binary j) x a ↔ Cover (N.binary j) y a')

lemma View.patch (o : View T A N e) (m : Shape A c f)
    (a : Uniform A c f (bound T + 1) z d h) :
    Patch N (f ∘ e) (tag A c f (bound T + 1) (d+h) ∘ e) z d h := by
  let r := bound T + 1
  let L := d+h
  have mid : d ≤ L := Nat.le_add_right ..
  constructor
  · intro x hx u hu
    have h1 := a L mid le_rfl (f (e x)) u hx hu
    have h2 := Set.mem_image_of_mem (color A c r (node f L (f (e x)))) (self_mem f L (e x))
    change color A c r (node f L (f (e x))) (e x) ∈ palette A c r (node f L (f (e x))) at h2
    obtain ⟨w,hw,eq⟩ := (show color A c r (node f L (f (e x))) (e x) ∈ palette A c r (node f L u)
      from h1 ▸ h2)
    have s : Same d (f w) z := (Same.le hw mid).trans hu
    have e1 : tag A c f r L (e x) = tag A c f r L w := by
      unfold tag
      rw [node_eq f (show Same L (f w) u from hw)]
      exact eq.symm
    have game := m.inBand a.bare hx s mid le_rfl (tag_game e1)
    obtain ⟨y,rfl⟩ := (o.range game.drop (x:=e x) (y:=w) (.inl ⟨rfl,rfl⟩)).mp ⟨x,rfl⟩
    exact ⟨y,hw,e1⟩
  · intro x y hx hy eq i hi j
    have game := (m.inBand a.bare (u:=f (e x)) (v:=f (e y)) hx hy mid le_rfl
      (tag_game (x:=e x) (y:=e y) eq)).drop
    exact ⟨o.two game (x:=x) (y:=y) (a:=i) (b:=i) (.inl ⟨rfl,rfl⟩) (.inr ⟨hi,rfl⟩) j,
      o.two game (x:=i) (y:=i) (a:=x) (b:=y) (.inr ⟨hi,rfl⟩) (.inl ⟨rfl,rfl⟩) j⟩
  · intro x y u w i hx hy f1 f2 lo hi tx tu j
    have game := m.together a (x:=e x) (y:=e y) (a:=e u) (a':=e w)
      hx hy f1 f2 lo hi tx tu
    have l : double (e x) (e y) (e u) (e w) (e x) (e y) := .inl ⟨rfl,rfl⟩
    have r : double (e x) (e y) (e u) (e w) (e u) (e w) := .inr ⟨rfl,rfl⟩
    exact ⟨o.two game.drop l r j,o.cover game l r j⟩

/- In a tree decomposition the vertex with deepest first bag (seen from
a root) has all its earlier neighbors together in that bag. -/
section Width
open SimpleGraph

lemma first_bag {I : Type} [Finite I] {G : SimpleGraph I} (tr : G.IsTree)
    (r : I) (p : ∀ i, G.Walk r i) (hp : ∀ i, (p i).IsPath)
    (S : Set I) (hs : (G.induce S).Connected) :
    ∃ a ∈ S, ∀ i ∈ S, a ∈ (p i).support.drop (p a).length ∧
      ∀ x ∈ (p i).support.drop (p a).length, x ∈ S := by
  obtain ⟨s⟩ := hs.nonempty
  obtain ⟨a,ha,hmin⟩ := S.exists_min_image (fun i => (p i).length) (Set.toFinite _)
    ⟨s,s.property⟩
  let Q (i : I) := a ∈ (p i).support.drop (p a).length ∧
      ∀ x ∈ (p i).support.drop (p a).length, x ∈ S
  have step (i j : S) (adj : G.Adj i j) (hi : Q i) : Q j := by
    have hj := hmin j j.property
    unfold Q at *
    by_cases e : i.val ∈ (p j).support
    · rw [tr.isAcyclic.path_concat (hp i) (hp j) adj e, Walk.support_concat,
        List.drop_append_of_le_length (by rw [Walk.length_support]; exact (hmin i i.property).trans (Nat.le_succ _))]
      refine ⟨List.mem_append.mpr (.inl hi.1),?_⟩
      intro x hx
      rcases List.mem_append.mp hx with h|h
      · exact hi.2 x h
      · rw [List.mem_singleton.mp h]; exact j.property
    · have rev := tr.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath (hp i) (hp j) adj e
      have he := tr.isAcyclic.path_concat (hp j) (hp i) adj.symm rev
      have ne : a ≠ i.val := by
        intro eq
        rw [eq,he,Walk.length_concat] at hj
        omega
      rw [he,Walk.support_concat,List.drop_append_of_le_length (by
        rw [Walk.length_support]; exact hj.trans (Nat.le_succ _))] at hi
      exact ⟨(List.mem_append.mp hi.1).resolve_right (fun h => ne (List.mem_singleton.mp h)),
        fun x h => hi.2 x (List.mem_append.mpr (.inl h))⟩
  have walk {i j : S} (w : (G.induce S).Walk i j) : Q i → Q j := by
    induction w with
    | nil => exact id
    | cons e _ ih => exact fun h => ih (step _ _ e h)
  refine ⟨a,ha,fun i hi => walk (hs.preconnected ⟨a,ha⟩ ⟨i,hi⟩).some ?_⟩
  change Q a
  unfold Q
  have he := (p a).dropLast_support_concat
  have le : (p a).support.dropLast.length = (p a).length := by simp
  rw [← he,List.drop_append_of_le_length (by omega),List.drop_eq_nil_of_le le.le]
  simpa using ha

lemma small_degree {G : SimpleGraph V} {w : ℕ} (tw : HasTreewidthAtMost G w)
    (S : Set V) (hs : S.Finite) (hne : S.Nonempty) :
    ∃ x ∈ S, ∃ B : Finset V, B.card ≤ w+1 ∧ ∀ y ∈ S, G.Adj x y → y ∈ B := by
  obtain ⟨n,T,B,tr,con,edge,size⟩ := tw
  obtain ⟨r⟩ := tr.connected.nonempty
  choose p hp len using tr.connected.exists_path_of_dist r
  choose a ha h using fun x => first_bag tr r p hp _ (con x)
  obtain ⟨x,hx,hmax⟩ := S.exists_max_image (fun x => (p (a x)).length) hs hne
  refine ⟨x,hx,B (a x),size _,?_⟩
  intro y hy he
  obtain ⟨i,hi,hj⟩ := edge _ _ he
  exact (h y i hj).2 _ ((List.drop_sublist_drop_left _ (hmax y hy)).subset (h x i hi).1)

lemma no_grid {G : SimpleGraph V} {w : ℕ} (tw : HasTreewidthAtMost G w)
    (u v : Fin (w+2) → V) (hu : Function.Injective u) (hv : Function.Injective v)
    (he : ∀ i j, G.Adj (u i) (v j)) : False := by
  obtain ⟨x,hx,B,sz,h⟩ := small_degree tw (Set.range u ∪ Set.range v)
    ((Set.finite_range u).union (Set.finite_range v)) ⟨u 0,.inl ⟨0,rfl⟩⟩
  have aux (f : Fin (w+2) → V) (hf : Function.Injective f) (hh : ∀ i, f i ∈ B) : False := by
    have z := Finset.card_le_card_of_injOn (s:=Finset.univ) (t:=B) f
      (fun i _ => hh i) hf.injOn
    simp only [Finset.card_univ,Fintype.card_fin] at z
    omega
  rcases hx with ⟨i,rfl⟩|⟨j,rfl⟩
  · exact aux v hv fun j => h _ (.inr ⟨j,rfl⟩) (he i j)
  · exact aux u hu fun i => h _ (.inl ⟨i,rfl⟩) (he i j).symm
end Width

variable {J : Type} {p : Y → Path b} {g : Y → J} {w : ℕ}

lemma Patch.fan (a : Patch N p g z d h) {x : Y} (hx : x ∈ node p d z)
    (lo : d ≤ l) (hi : l < d+h) (u : Path b) (hu : Same d u z) :
    ∃ v : Fin b → Y, ∀ i, v i ∈ node p l u ∧ p (v i) l = i ∧ g x = g (v i) := by
  choose v hv he using fun i : Fin b => a.rich hx (kid l u i) (hu.kid lo)
  refine ⟨v,fun i => ?_⟩
  obtain ⟨m,e⟩ := mem_kid.mp (show v i ∈ node p (l+1) (kid l u i) from Same.le (hv i) hi)
  exact ⟨m,e,he i⟩

lemma Patch.nocover (a : Patch N p g z d h) {j : Fin t.binary}
    (tw : HasTreewidthAtMost (coverGraph (N.binary j)) w) (big : 2*(w+2) ≤ b)
    {x y : Y} (hx : x ∈ node p d z) (hy : y ∈ node p d z)
    (cov : Cover (N.binary j) x y) : Same (d+h) (p x) (p y) := by
  by_contra e
  obtain ⟨l,hi,fr⟩ := fork_of_not e
  have lo : d ≤ l := by
    by_contra! le
    exact fr.2 ((Same.trans hx (Same.symm hy)) _ le)
  obtain ⟨X,hX⟩ := a.fan hx lo hi z (Same.rfl z d)
  obtain ⟨Y',hY⟩ := a.fan hy lo hi z (Same.rfl z d)
  let i (n : Fin (w+2)) : Fin b := ⟨n,by omega⟩
  let k (n : Fin (w+2)) : Fin b := ⟨w+2+n.val,by omega⟩
  apply no_grid tw (X ∘ i) (Y' ∘ k)
  · intro m n he
    have eq := (hX (i m)).2.1.symm.trans ((congrArg (fun x => p x l) he).trans (hX (i n)).2.1)
    exact Fin.ext (congrArg (@Fin.val b) eq)
  · intro m n he
    have eq := (hY (k m)).2.1.symm.trans ((congrArg (fun x => p x l) he).trans (hY (k n)).2.1)
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))
  · intro m n
    obtain ⟨hm,im,gm⟩ := hX (i m)
    obtain ⟨hn,kn,gn⟩ := hY (k n)
    have ne : p (X (i m)) l ≠ p (Y' (k n)) l := by
      rw [im,kn]
      intro e'
      have := congrArg Fin.val e'
      simp only [i,k] at this
      omega
    have f' : Fork l (p (X (i m))) (p (Y' (k n))) := ⟨Same.trans hm (Same.symm hn),ne⟩
    exact ⟨fun he => ne (congrArg (fun x => p x l) he), .inl
      ((a.table hx (Same.le hm lo) fr f' lo hi gm gn j).2.mp cov)⟩

lemma Patch.via [Finite Y] (a : Patch N p g z d h) {j : Fin t.binary}
    [IsTrans Y (N.binary j)] [Std.Irrefl (N.binary j)]
    (tw : HasTreewidthAtMost (coverGraph (N.binary j)) w) (big : 2*(w+2) ≤ b)
    {x y : Y} (hx : x ∈ node p d z) (hy : y ∈ node p d z)
    (ne : ¬ Same (d+h) (p x) (p y)) (xy : N.binary j x y) :
    ∃ v ∉ node p d z, N.binary j x v ∧ N.binary j v y := by
  have : IsTrans Y (flip (N.binary j)) :=
    ⟨fun _ _ _ e f => IsTrans.trans (r:=N.binary j) _ _ _ f e⟩
  have : Std.Irrefl (flip (N.binary j)) := ⟨fun i => Std.Irrefl.irrefl (r:=N.binary j) i⟩
  induction y using (Finite.wellFounded_of_trans_of_irrefl (N.binary j)).induction with
  | h y ih =>
    have e : ∃ v, N.binary j x v ∧ N.binary j v y := by
      by_contra he
      exact ne (a.nocover tw big hx hy ⟨xy,he⟩)
    let S := {v | N.binary j x v ∧ N.binary j v y}
    obtain ⟨u,⟨xu,uy⟩,hu⟩ := (Finite.wellFounded_of_trans_of_irrefl (flip (N.binary j))).has_min S e
    by_cases hu' : u ∈ node p d z
    · have cy : Cover (N.binary j) u y := by
        refine ⟨uy,?_⟩
        rintro ⟨r,ur,ry⟩
        exact hu r ⟨IsTrans.trans _ _ _ xu ur,ry⟩ ur
      have sy := a.nocover tw big hu' hy cy
      obtain ⟨r,hr,xr,ru⟩ := ih u uy hu' (fun z => ne (z.trans sy)) xu
      exact ⟨r,hr,xr,IsTrans.trans _ _ _ ru uy⟩
    · exact ⟨u,hu',xu,uy⟩

lemma Patch.ordered [Finite Y] (a : Patch N p g z d h) {j : Fin t.binary}
    [IsTrans Y (N.binary j)] [Std.Irrefl (N.binary j)]
    (tw : HasTreewidthAtMost (coverGraph (N.binary j)) w) (big : 2*(w+2) ≤ b)
    {x y v u : Y} (hx : x ∈ node p d z) (hy : y ∈ node p d z)
    (hv : v ∈ node p d z) (hu : u ∈ node p d z)
    (e : ¬ Same (d+h) (p x) (p v)) (f : ¬ Same (d+h) (p y) (p u))
    (gx : g x = g y) (gv : g v = g u) :
    N.binary j x v ↔ N.binary j y u := by
  constructor
  · intro h
    obtain ⟨r,hr,l,k⟩ := a.via tw big hx hv e h
    exact IsTrans.trans _ _ _ ((a.outer hx hy gx r hr j).1.mp l) ((a.outer hv hu gv r hr j).2.mp k)
  · intro h
    obtain ⟨r,hr,l,k⟩ := a.via tw big hy hu f h
    exact IsTrans.trans _ _ _ ((a.outer hx hy gx r hr j).1.mpr l) ((a.outer hv hu gv r hr j).2.mpr k)

/- A half graph in a single relation suffices to interpret linear orders.
One unary mark selects rows, the other selects columns. -/
def extra (s : Signature) : Signature := ⟨s.nullary,s.unary+2,s.binary+1⟩
def mark {m n : ℕ} (s : Signature) (i : Fin 2)
    (x : Fin m ⊕ Fin n) : (language (extra s)).BoundedFormula (Fin m) n :=
  .rel (Symbol.unary (s:=extra s) (Fin.natAdd s.unary i)) (fun _ => .var x)

def colTest (s : Signature) (j : Fin s.binary) (i : Fin 2) :
    (language (extra s)).BoundedFormula (Fin 2) 1 :=
  .rel (Symbol.binary (s:=extra s) j.castSucc)
    ![.var (.inl i), .var (.inr 0)]

def orderT (s : Signature) (j : Fin s.binary) (r : Bool) :
    Transduction s graphSignature where
  copies := 1
  copies_pos := Nat.zero_lt_one
  colors := 2
  domain := mark s 0 (.inl 0)
  nullary := Fin.elim0
  unary := Fin.elim0
  binary _ := .imp (.all (.imp (mark s 1 (.inr 0))
    (.imp (colTest s j (if r then 0 else 1)) (colTest s j (if r then 1 else 0))))) .falsum

def Half {m : ℕ} (R : Rel V) (r : Bool) (x y : Fin m → V) :=
  ∀ i j, R (x i) (y j) ↔ if r then i ≤ j else j < i

lemma half_produces {m n : ℕ} (M : Relations s (Fin n)) (j : Fin s.binary) (r : Bool)
    {x y : Fin m → Fin n} (h : Half (M.binary j) r x y) :
    ∃ e, (orderT s j r).Produces M (orderStructure m).2 e := by
  have hx : Function.Injective x := by
    intro i k e
    have eq (a : Fin m) := (h i a).symm.trans ((by rw [e] : M.binary j (x i) (y a) ↔
      M.binary j (x k) (y a)).trans (h k a))
    have hi := eq i
    have hk := eq k
    cases r <;> simp at hi hk <;> omega
  let E (f : Fin m → Fin n) (i : Fin m) : Fin 1 × Fin n := (0,f i)
  let e : Fin m ↪ Fin 1 × Fin n := ⟨E x, fun _ _ e => hx (congrArg Prod.snd e)⟩
  refine ⟨e,![Set.range (E x), Set.range (E y)],?_,fun i => i.elim0,fun i => i.elim0,?_⟩
  · intro u
    change u ∈ (coloredCopies M ![Set.range (E x),Set.range (E y)]).unary (Fin.natAdd s.unary 0) ↔ u ∈ Set.range (E x)
    simp [coloredCopies]
  · intro _ i k
    change Fin m at i k
    let R (a : Fin m) (v : Fin 1 × Fin n) :=
      (coloredCopies M ![Set.range (E x),Set.range (E y)]).binary j.castSucc (E x a) v
    have eq (a l : Fin m) : R a (E y l) ↔ if r then a ≤ l else l < a := by
      simpa [R,E,coloredCopies,Fin.lastCases_castSucc] using h a l
    suffices res : ((∀ v : Fin 1 × Fin n, v ∈ (coloredCopies M ![Set.range (E x),Set.range (E y)]).unary
      (Fin.natAdd s.unary 1) → R (if r then i else k) v → R (if r then k else i) v) → False) ↔ i < k by
      cases r <;> exact res
    have ev : (coloredCopies M ![Set.range (E x),Set.range (E y)]).unary
        (Fin.natAdd s.unary 1) = Set.range (E y) := by
      simp [coloredCopies]
    rw [ev]
    constructor
    · intro neg
      by_contra! le
      apply neg
      rintro _ ⟨l,rfl⟩
      rw [eq,eq]
      cases r <;> simp <;> omega
    · intro lt all
      have w := all (E y i) ⟨i,rfl⟩
      rw [eq,eq] at w
      cases r <;> simp at w <;> omega

lemma stable_bound {C : Set (FiniteStructure s)} (hc : MonadicallyStable C) :
    ∃ n : ℕ, ∀ M ∈ C, ∀ j r (x y : Fin n → Fin M.1), ¬ Half (M.2.binary j) r x y := by
  classical
  have aux (p : Fin s.binary × Bool) : ∃ n : ℕ, ∀ M ∈ C, ∀ x y : Fin n → Fin M.1,
      ¬ Half (M.2.binary p.1) p.2 x y := by
    by_contra! e
    apply hc
    refine ⟨orderT s p.1 p.2,?_⟩
    rintro _ ⟨m,rfl⟩
    obtain ⟨M,hM,x,y,h⟩ := e m
    exact ⟨M,hM,half_produces M.2 _ _ h⟩
  choose f hf using aux
  let n := Finset.univ.sup f
  refine ⟨n,?_⟩
  intro M hM j r x y a
  have le : f (j,r) ≤ n := Finset.le_sup (f:=f) (Finset.mem_univ _)
  apply hf (j,r) M hM (x ∘ Fin.castLE le) (y ∘ Fin.castLE le)
  intro i k
  exact (a _ _).trans (by cases r <;> simp)

lemma repeat_many {A : Type} [Finite A] {n m : ℕ} (f : Fin m → A)
    (l : Nat.card A * n < m) :
    ∃ a, ∃ e : Fin n ↪o Fin m, ∀ i, f (e i) = a := by
  classical
  let := Fintype.ofFinite A
  obtain ⟨a,_,h⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s:=Finset.univ) (t:=Finset.univ) (f:=f) (n:=n) (fun _ _ => Finset.mem_univ _)
    (by simpa [Nat.card_eq_fintype_card] using l)
  exact ⟨a,_,fun i => (Finset.mem_filter.mp
    (Finset.orderEmbOfCardLe_mem _ h.le i)).2⟩

/- Read a half graph from alternating offshoots along a single branch. -/
def State (N : Relations t Y) (p : Y → Path b) (g : Y → J) (z : Path b)
    (d l : ℕ) (j : Fin t.binary) (a a' : J) (r : Bool) :=
  ∃ x y, x ∈ node p d z ∧ Fork l (p x) (p y) ∧ g x = a ∧ g y = a' ∧
    (N.binary j x y ↔ r = true)

lemma Patch.read (A : Patch N p g z d h) {j a a' r}
    (e : State N p g z d l j a a' r) (lo : d ≤ l) (hi : l < d+h)
    {x y} (hx : x ∈ node p d z) (f' : Fork l (p x) (p y)) (gx : g x = a) (gy : g y = a') :
    N.binary j x y ↔ r = true := by
  obtain ⟨v,u,hv,f,ev,eu,eq⟩ := e
  exact ((A.table hx hv f' f lo hi (gx.trans ev.symm) (gy.trans eu.symm) j).1).trans eq

lemma Patch.offshoot (A : Patch N p g z d h) {a : J} (big : 2 ≤ b)
    (ex : ∃ x ∈ node p d z, g x = a) (lo : d ≤ l) (hi : l < d+h) :
    ∃ y, g y = a ∧ Fork l (p y) z := by
  obtain ⟨x,hx,rfl⟩ := ex
  obtain ⟨v,hv⟩ := A.fan hx lo hi z (Same.rfl z d)
  obtain ⟨i,ne⟩ : ∃ i : Fin b, i ≠ z l := by
    let i : Fin b := ⟨0,by omega⟩
    by_cases eq : i = z l
    · exact ⟨⟨1,by omega⟩,by rw [← eq]; exact fun e => Nat.one_ne_zero (congrArg Fin.val e)⟩
    · exact ⟨i,eq⟩
  exact ⟨v i,(hv i).2.2.symm,(hv i).1,by rwa [(hv i).2.1]⟩

lemma Fork.before {i j : ℕ} (a : Fork i u z) (b : Fork j v z) (lt : i < j) : Fork i u v :=
  ⟨a.1.trans (b.1.le lt.le).symm,by rw [b.1 _ lt]; exact a.2⟩

lemma Patch.half (A : Patch N p g z d h) (big : 2 ≤ b) {j a a' r}
    (L : Fin n → ℕ) (lo : ∀ i, d ≤ L i) (hi : ∀ i, L i+1 < d+h)
    (gap : ∀ ⦃i k⦄, i < k → L i+1 < L k)
    (st : ∀ i, State N p g z d (L i) j a a' r ∧ State N p g z d (L i+1) j a a' (!r)) :
    ∃ x y : Fin n → Y, Half (N.binary j) r x y := by
  have supply (i : Fin n) :
      (∃ x, g x = a ∧ Fork (L i) (p x) z) ∧ (∃ y, g y = a' ∧ Fork (L i+1) (p y) z) := by
    obtain ⟨x,y,hx,f,gx,gy,_⟩ := (st i).1
    have hy := (f.1.symm.le (lo i)).trans hx
    exact ⟨A.offshoot big ⟨x,hx,gx⟩ (lo i) (Nat.lt_of_succ_lt (hi i)),
      A.offshoot big ⟨y,hy,gy⟩ (Nat.le_succ_of_le (lo i)) (hi i)⟩
  choose x gx fx using fun i => (supply i).1
  choose y gy fy using fun i => (supply i).2
  refine ⟨x,y,?_⟩
  intro i k
  have hx := (fx i).1.le (lo i)
  rcases le_or_gt i k with e|e
  · have lk : L i < L k+1 := by
      rcases e.eq_or_lt with rfl|lt
      · omega
      · have := gap lt; omega
    rw [A.read (st i).1 (lo i) (Nat.lt_of_succ_lt (hi i)) hx ((fx i).before (fy k) lk) (gx i) (gy k)]
    cases r <;> simp [e,not_lt_of_ge e]
  · rw [A.read (st k).2 (Nat.le_succ_of_le (lo k)) (hi k) hx
      ((fy k).before (fx i) (gap e)).symm (gx i) (gy k)]
    cases r <;> simp [e,not_le_of_gt e]

variable {B : ℕ}
def Still (N : Relations t Y) (p : Y → Path b) (g : Y → J) (z : Path b)
    (d l : ℕ) (idx : Fin B → Fin t.binary) :=
  ∀ ⦃x y a a'⦄, x ∈ node p d z → y ∈ node p d z →
    Fork l (p x) (p a) → Fork (l+1) (p y) (p a') → g x = g y → g a = g a' →
    ∀ j, N.binary (idx j) x a ↔ N.binary (idx j) y a'

abbrev Event (B : ℕ) (J : Type) := Fin B × J × J × Bool
def span (B : ℕ) (J : Type) (n : ℕ) := 2*(Nat.card (Event B J)*n+1)

lemma Patch.still [Finite J] (A : Patch N p g z d h) (big : 2 ≤ b)
    (idx : Fin B → Fin t.binary) (sz : span B J n ≤ h)
    (no : ∀ j r (x y : Fin n → Y), ¬ Half (N.binary (idx j)) r x y) :
    ∃ l, d ≤ l ∧ l+1 < d+h ∧ Still N p g z d l idx := by
  classical
  by_contra! bad
  let m := Nat.card (Event B J)*n+1
  let L (i : Fin m) := d+2*i.val
  have hi (i : Fin m) : L i+1 < d+h := by
    change 2*m ≤ h at sz
    unfold L
    omega
  have lo (i : Fin m) : d ≤ L i := Nat.le_add_right ..
  have pick (i : Fin m) : ∃ e : Event B J,
      State N p g z d (L i) (idx e.1) e.2.1 e.2.2.1 e.2.2.2 ∧
      State N p g z d (L i+1) (idx e.1) e.2.1 e.2.2.1 (!e.2.2.2) := by
    have f := bad _ (lo i) (hi i)
    unfold Still at f
    push Not at f
    obtain ⟨x,y,a,a',hx,hy,s,s',gx,ga,j,e⟩ := f
    refine ⟨(j,g x,g a,decide (N.binary (idx j) x a)),⟨x,a,hx,s,rfl,rfl,by simp⟩,
      y,a',hy,s',gx.symm,ga.symm,?_⟩
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    tauto
  choose E he using pick
  obtain ⟨⟨i,a,a',r⟩,π,hπ⟩ := repeat_many (n:=n) E (Nat.lt_succ_self _)
  obtain ⟨x,y,e⟩ := A.half (j:=idx i) (a:=a) (a':=a') (r:=r) big (L ∘ π)
    (fun i => lo _) (fun i => hi _) (by
      intro i k e
      have hh := π.strictMono e
      simp only [Function.comp_apply,L]
      omega) (fun k => by simpa only [Function.comp_apply,hπ] using he (π k))
  exact no i r x y e

/- A decoder game exchanging two disjoint, mutually homogeneous parts. -/
def Twin (M : Relations s V) (c : V → K) (U W : Set V) :=
  ∀ ⦃x y a b⦄, x ∈ U → y ∈ W → a ∈ W → b ∈ U → c x = c y → c a = c b →
    ∀ i, (M.binary i x a ↔ M.binary i y b) ∧ (M.binary i a x ↔ M.binary i b y)

lemma swap_game {x y : V} (dis : Disjoint U W) (hx : x ∈ U) (hy : y ∈ W)
    (h : color M c q U x = color M c q W y) (tw : Twin M c U W) :
    Game M (like c) (U ∪ W) (U ∪ W) q (single x y) := by
  have p := parts₂ dis.symm
  rw [Set.union_comm W U] at p
  refine glue (parts₂ dis) p (L:=fun _ => like c) (fun _ _ _ _ _ e => e) ?_
    (fun i => if i then single x y else single y x) ?_ (fun _ _ e => ⟨true,e⟩)
  · intro i j ne u v a b hu hv e ha hb f t
    cases i <;> cases j
    · exact (ne rfl).elim
    · exact (tw ha hb hu hv f e t).2
    · exact (tw hu hv ha hb e f t).1
    · exact (ne rfl).elim
  · intro i; cases i
    · exact (color_iff hy hx).mp h.symm
    · exact (color_iff hx hy).mp h

def Agree (N : Relations t Y) (x y a b : Y) :=
  ∀ i, (N.binary i x a ↔ N.binary i y b) ∧ (N.binary i a x ↔ N.binary i b y)

lemma Patch.equalDepth (a : Patch N p g z d h) {x y v u : Y}
    (hx : x ∈ node p d z) (hy : y ∈ node p d z)
    (e : Fork l (p x) (p v)) (f : Fork l (p y) (p u)) (lo : d ≤ l) (hi : l < d+h)
    (gx : g x = g y) (gv : g v = g u) : Agree N x y v u :=
  fun j => ⟨(a.table hx hy e f lo hi gx gv j).1,
    (a.table ((e.1.symm.le lo).trans hx) ((f.1.symm.le lo).trans hy)
      e.symm f.symm lo hi gv gx j).1⟩

lemma Fork.notSame (e : Fork d u v) (hd : d < l) : ¬ Same l u v :=
  fun h => e.2 (h d hd)

variable {A0 C0 : ℕ}
abbrev front (B : ℕ) : Fin B → Fin (B+1) := Fin.castSucc

lemma Patch.consecutive [Finite Y] {N : Relations (modelSignature A0 C0 B) Y}
    (a : Patch N p g z d h)
    [IsTrans Y (N.binary (Fin.last B))] [Std.Irrefl (N.binary (Fin.last B))]
    (tw : HasTreewidthAtMost (coverGraph (N.binary (Fin.last B))) w) (big : 2*(w+2) ≤ b)
    (st : Still N p g z d l (front B)) (lo : d ≤ l) (hi : l+1 < d+h)
    {x y v u : Y} (hx : x ∈ node p d z) (hy : y ∈ node p d z)
    (e : Fork l (p x) (p v)) (f : Fork (l+1) (p y) (p u))
    (gx : g x = g y) (gv : g v = g u) : Agree N x y v u := by
  have hv : v ∈ node p d z := (e.1.symm.le lo).trans hx
  have hu : u ∈ node p d z := (f.1.symm.le (Nat.le_succ_of_le lo)).trans hy
  intro j
  change Fin (B+1) at j
  cases j using Fin.lastCases with
  | last =>
    exact ⟨a.ordered tw big hx hy hv hu (e.notSame (by omega)) (f.notSame hi) gx gv,
      a.ordered tw big hv hu hx hy (e.symm.notSame (by omega)) (f.symm.notSame hi) gv gx⟩
  | cast j => exact ⟨st hx hy e f gx gv j,st hv hu e.symm f.symm gv gx j⟩

lemma Patch.around [Finite Y] {N : Relations (modelSignature A0 C0 B) Y}
    (a : Patch N p g z d h)
    [IsTrans Y (N.binary (Fin.last B))] [Std.Irrefl (N.binary (Fin.last B))]
    (tw : HasTreewidthAtMost (coverGraph (N.binary (Fin.last B))) w) (big : 2*(w+2) ≤ b)
    (st : Still N p g z d l (front B)) (lo : d ≤ l) (hi : l+1 < d+h)
    {x y v : Y} (hx : x ∈ node p l z) (hy : y ∈ node p l z)
    (e : ¬ Same (l+2) (p v) (p x)) (f : ¬ Same (l+2) (p v) (p y))
    (gx : g x = g y) : Agree N x y v v := by
  have h1 : x ∈ node p d z := Same.le hx lo
  have h2 : y ∈ node p d z := Same.le hy lo
  by_cases hv : v ∈ node p d z
  · obtain ⟨i,li,ei⟩ := fork_of_not e
    have di : d ≤ i := by
      by_contra! h
      exact ei.2 ((Same.trans hv (Same.symm h1)) _ h)
    by_cases il : i < l
    · exact a.equalDepth h1 h2 ei.symm
        (ei.symm.move ((Same.trans hy (Same.symm hx)).le il) (Same.rfl _ _)) di (by omega) gx rfl
    obtain ⟨j,lj,ej⟩ := fork_of_not f
    have jl : l ≤ j := by
      by_contra! h
      exact ej.2 (((ei.1.le (by omega : l ≤ i)).trans
        (Same.trans hx (Same.symm hy))) _ h)
    rcases (show i = j ∨ i = l ∧ j = l+1 ∨ i = l+1 ∧ j = l by omega) with eq|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · subst j; exact a.equalDepth h1 h2 ei.symm ej.symm di (by omega) gx rfl
    · exact a.consecutive tw big st lo hi h1 h2 ei.symm ej.symm gx rfl
    · intro t
      have u := a.consecutive tw big st lo hi h2 h1 ej.symm ei.symm gx.symm rfl t
      exact ⟨u.1.symm,u.2.symm⟩
  · exact a.outer h1 h2 gx v hv

def bit (i : ℕ) := i % 2 = 0

lemma collide {D : Type} [Finite D] (u : Fin b → D) (h : Nat.card D < b) :
    ∃ i j, i ≠ j ∧ u i = u j := by
  by_contra! e
  have he : Function.Injective u := fun i j eq => by_contra fun ne => e i j ne eq
  have m := Nat.card_le_card_of_injective u he
  rw [Nat.card_fin] at m
  omega

lemma two_children {i j : Fin b} (ne : i ≠ j)
    {x y : Y} (hx : x ∈ node p (l+2) (kid l z i)) (hy : y ∈ node p (l+2) (kid l z j)) :
    Fork l (p x) (p y) :=
  kid_fork (f:=p) (d:=l) (u:=z) ne (Same.le hx (by omega)) (Same.le hy (by omega))

lemma Patch.impossible [Finite Y] [Finite J] {N : Relations (modelSignature A0 C0 B) Y}
    (a : Patch N p g z d h)
    [IsTrans Y (N.binary (Fin.last B))] [Std.Irrefl (N.binary (Fin.last B))]
    (tw : HasTreewidthAtMost (coverGraph (N.binary (Fin.last B))) w) (big : 2*(w+2) ≤ b)
    (st : Still N p g z d l (front B)) (lo : d ≤ l) (hi : l+1 < d+h)
    (φ : (language (modelSignature A0 C0 B)).Formula (Fin 2))
    (size : Nat.card (Ty (modelSignature A0 C0 B) J (depth φ) 1) < b)
    (hit : ∀ u, ∃ x ∈ N.unary (Fin.last C0), Same (d+h) (p x) u)
    (read : ∀ x ∈ N.unary (Fin.last C0), ∀ y ∈ N.unary (Fin.last C0),
      ∀ i, Fork i (p x) (p y) → (realizes N φ ![x,y] ↔ bit i)) : False := by
  choose X ground addr using fun i => hit (kid l z i)
  let L (i : Fin b) := node p (l+2) (kid l z i)
  have mem (i : Fin b) : X i ∈ L i := (addr i).le hi
  have sub (i : Fin b) : L i ⊆ node p l z := node_sub _ (kid_same l z i) (by omega)
  have sub' (i : Fin b) : L i ⊆ node p d z := fun _ m => Same.le (sub i m) lo
  obtain ⟨i,j,ne,eq⟩ := collide (fun i => color N g (depth φ) (L i) (X i)) size
  have dis : Disjoint (L i) (L j) := Set.disjoint_left.mpr fun x h1 h2 =>
    (two_children (p:=p) (l:=l) (z:=z) (x:=x) (y:=x) ne h1 h2).2 rfl
  have twin : Twin N g (L i) (L j) := by
    intro x y v u hx hy hv hu gx gv
    exact a.equalDepth (sub' i hx) (sub' j hy)
      (two_children (p:=p) (l:=l) (z:=z) ne hx hv)
      (two_children (p:=p) (l:=l) (z:=z) ne.symm hy hu) lo (by omega) gx gv
  have game := swap_game dis (mem i) (mem j) eq twin
  have sb : L i ∪ L j ⊆ node p l z := Set.union_subset (sub i) (sub j)
  have diff {x v : Y} (hx : x ∈ L i ∪ L j) (hv : v ∉ L i ∪ L j) :
      ¬ Same (l+2) (p v) (p x) := by
    intro e
    apply hv
    exact hx.imp (fun f => e.trans f) (fun f => e.trans f)
  have whole := game.outside (fun _ _ hx hy gx v hv =>
    a.around tw big st lo hi (sb hx) (sb hy) (diff hx hv) (diff hy hv) gx)
  obtain ⟨k,hk⟩ : ∃ k : Fin b, k ≠ kid l z i (l+1) := by
    let u : Fin b := ⟨0,by omega⟩
    by_cases h : u = kid l z i (l+1)
    · exact ⟨⟨1,by omega⟩,by rw [← h]; exact fun e => Nat.one_ne_zero (congrArg Fin.val e)⟩
    · exact ⟨u,h⟩
  obtain ⟨v,hv,ev⟩ := hit (kid (l+1) (kid l z i) k)
  have fi : Fork (l+1) (p v) (p (X i)) := by
    have hv' := ev.le hi
    exact ⟨((hv'.le (Nat.le_succ _)).trans (kid_same _ _ _)).trans
      ((addr i).le (by omega)).symm,by
        rw [ev _ hi, kid_here, addr i _ hi]
        exact hk⟩
  have fj : Fork l (p v) (p (X j)) :=
    (two_children (p:=p) (l:=l) (z:=z) ne (mem i) (mem j)).move fi.1 (Same.rfl _ _)
  have out : v ∉ L i ∪ L j := by
    rintro (h1|h2)
    · exact fi.notSame (l:=l+2) (by omega) (Same.trans h1 (Same.symm (mem i)))
    · exact fj.notSame (l:=l+2) (by omega) (Same.trans h2 (Same.symm (mem j)))
  have r := whole.binary φ le_rfl (x:=X i) (y:=X j) (a:=v) (b:=v)
    (.inl ⟨rfl,rfl⟩) (.inr ⟨out,rfl⟩)
  rw [read _ (ground i) _ hv _ fi.symm,read _ (ground j) _ hv _ fj.symm] at r
  unfold bit at r
  omega

/- Alternating complete cotrees with leaves numbered by an arbitrary
enumeration. The frame records precisely what is used about the numbering. -/
structure Frame (G : Graph) (b H : ℕ) where
  code : Fin G.1 → Path b
  onto : ∀ u, ∃ x, Same H (code x) u
  inj : ∀ ⦃x y⦄, Same H (code x) (code y) → x = y
  edge : ∀ ⦃x y i⦄, Fork i (code x) (code y) → (G.2.Adj x y ↔ bit i)

def trees : Set Graph := {G | ∃ b H, Nonempty (Frame G b H)}

lemma Fork.unique {i j : ℕ} (f : Fork i u v) (g : Fork j u v) : i = j :=
  le_antisymm (le_of_not_gt fun e => g.2 (f.1 j e)) (le_of_not_gt fun e => f.2 (g.1 i e))

lemma realizeTree (b H : ℕ) (hb : 0 < b) : ∃ G, Nonempty (Frame G b H) := by
  classical
  let E := Fintype.equivFin (Fin H → Fin b)
  let n := Fintype.card (Fin H → Fin b)
  let a (x : Fin n) (i : ℕ) : Fin b := if h : i < H then E.symm x ⟨i,h⟩ else ⟨0,hb⟩
  let G : SimpleGraph (Fin n) := {
    Adj := fun x y => ∃ i, Fork i (a x) (a y) ∧ bit i
    symm := ⟨by rintro x y ⟨i,f,e⟩; exact ⟨i,f.symm,e⟩⟩
    loopless := ⟨by rintro x ⟨i,f,_⟩; exact f.2 rfl⟩ }
  refine ⟨⟨n,G⟩,⟨a,?_,?_,?_⟩⟩
  · intro u
    refine ⟨E (fun i => u i.val),fun i hi => ?_⟩
    simp [a,hi]
  · intro x y e
    apply E.symm.injective
    funext i
    simpa [a,i.isLt] using e i.val i.isLt
  · intro x y i f
    constructor
    · rintro ⟨j,g,h⟩
      exact g.unique f ▸ h
    · intro h
      exact ⟨i,f,h⟩

variable {H : ℕ} {G : Graph}
abbrev copies (T : Transduction graphSignature t) (G : Graph) :=
  Fin T.copies × Fin G.1

lemma Frame.shape (F : Frame G b H) {T : Transduction graphSignature t}
    (col : Fin T.colors → Set (copies T G)) :
    Shape (coloredCopies (graphStructure G).2 col) Prod.fst (F.code ∘ Prod.snd) := by
  intro i x a y v e e' m n t
  change Fin (graphSignature.binary+1) at t
  cases t using Fin.lastCases with
  | last =>
    have ne : x.2 ≠ a.2 := fun h => e.2 (congrArg (fun j => F.code j i) h)
    have ne' : y.2 ≠ v.2 := fun h => e'.2 (congrArg (fun j => F.code j i) h)
    simp [coloredCopies,ne,ne']
  | cast t =>
    simp only [coloredCopies,Fin.lastCases_castSucc]
    exact and_congr (by rw [m,n]) ((F.edge e).trans (F.edge e').symm)

/- Dependence. Each cut formed by an initial union of children has only
boundedly many rows after any fixed transduction. -/
def portion (f : V → Path b) (u : Path b) (d k : ℕ) : Set V :=
  {x | Same d (f x) u ∧ (f x d).val < k}

lemma port_fork {x y a : V}
    (hx : x ∈ portion f u d k) (hy : y ∈ portion f u d k)
    (ha : a ∉ portion f u d k) : ∃ i, Fork i (f x) (f a) ∧ Fork i (f y) (f a) := by
  by_cases e : Same d (f a) u
  · have big : ¬(f a d).val < k := fun h => ha ⟨e,h⟩
    exact ⟨d,⟨hx.1.trans e.symm,fun h => big (h ▸ hx.2)⟩,
      ⟨hy.1.trans e.symm,fun h => big (h ▸ hy.2)⟩⟩
  obtain ⟨i,hi,he⟩ := fork_of_not e
  exact ⟨i,he.symm.move (hx.1.le hi) (Same.rfl _ _),he.symm.move (hy.1.le hi) (Same.rfl _ _)⟩

lemma cut_rows (o : View T A N e) (m : Shape A c f) {x y a : Y}
    (hx : e x ∈ portion f u d k) (hy : e y ∈ portion f u d k)
    (ha : e a ∉ portion f u d k)
    (eq : color A c (bound T) (portion f u d k) (e x) =
          color A c (bound T) (portion f u d k) (e y)) (i : Fin t.binary) :
    N.binary i x a ↔ N.binary i y a := by
  have cr : ∀ ⦃x y⦄, x ∈ portion f u d k → y ∈ portion f u d k → c x = c y →
      ∀ z ∉ portion f u d k, ∀ j, (A.binary j x z ↔ A.binary j y z) ∧
      (A.binary j z x ↔ A.binary j z y) := by
    intro x y h h' co z hz j
    obtain ⟨l,h1,h2⟩ := port_fork h h' hz
    exact ⟨m h1 h2 co rfl j,m h1.symm h2.symm rfl co j⟩
  exact o.two (((color_iff hx hy).mp eq).outside cr)
    (x:=x) (y:=y) (a:=a) (b:=a) (.inl ⟨rfl,rfl⟩) (.inr ⟨ha,rfl⟩) i

lemma thin {I L : Type} [Finite L] {S : Set I} (f : I → L) (h : S.InjOn f) :
    S.ncard ≤ Nat.card L := by
  rw [← Set.ncard_univ]
  exact Set.ncard_le_ncard_of_injOn f (fun _ _ => Set.mem_univ _) h

lemma split_path {m r H : ℕ} (f : Fin m → Path b)
    (leaf : ∀ u, (node f H u).ncard ≤ r) (large : r < m) :
    ∃ u d k, r < (portion f u d k).ncard ∧ (portion f u d k).ncard ≤ 2*r := by
  classical
  let P (d : ℕ) := ∃ u, r < (node f d u).ncard
  have init : P 0 := by
    let u := f ⟨r,large⟩
    have h : node f 0 u = Set.univ :=
      Set.eq_univ_of_forall fun _ i h => False.elim (Nat.not_lt_zero i h)
    exact ⟨u,by rw [h,Set.ncard_univ,Nat.card_fin]; exact large⟩
  let d := Nat.findGreatest P H
  have hd : d ≤ H := Nat.findGreatest_le _
  obtain ⟨u,hu⟩ := (show P d from Nat.findGreatest_spec (Nat.zero_le H) init)
  have lt : d < H := lt_of_le_of_ne hd fun e => by rw [e] at hu; exact (leaf u).not_gt hu
  have small (v : Path b) : (node f (d+1) v).ncard ≤ r :=
    le_of_not_gt fun h => (Nat.findGreatest_is_greatest (P:=P) (n:=H) d.lt_succ_self lt) ⟨v,h⟩
  have all : portion f u d b = node f d u :=
    Set.ext fun i => ⟨fun h => h.1,fun h => ⟨h,(f i d).isLt⟩⟩
  have exist : ∃ k, r < (portion f u d k).ncard := ⟨b,by rwa [all]⟩
  have ok := Nat.find_spec exist
  have le := Nat.find_min' exist (m:=b) (by rwa [all])
  refine ⟨u,d,_,ok,?_⟩
  generalize h : Nat.find exist = k at le ok ⊢
  cases k with
  | zero =>
    have no : portion f u d 0 = ∅ := Set.eq_empty_of_forall_notMem fun _ e => (Nat.not_lt_zero _ e.2)
    simp [no] at ok
  | succ k =>
    have prev : (portion f u d k).ncard ≤ r :=
      le_of_not_gt (Nat.find_min exist (by omega))
    let i : Fin b := ⟨k,le⟩
    have sub : portion f u d (k+1) ⊆ portion f u d k ∪ node f (d+1) (kid d u i) := by
      rintro x ⟨hx,e⟩
      by_cases ha : (f x d).val < k
      · exact .inl ⟨hx,ha⟩
      · exact .inr (mem_kid.mpr ⟨hx,Fin.ext (show (f x d).val = k by omega)⟩)
    exact (Set.ncard_le_ncard sub).trans ((Set.ncard_union_le _ _).trans
      (by rw [two_mul]; exact Nat.add_le_add prev (small _)))

lemma incidence (m : ℕ) :
    ∃ (G : Graph) (x : Fin m ↪ Fin G.1) (y : Fin m → Fin m → Fin G.1),
      ∀ i j k, G.2.Adj (y i j) (x k) ↔ i = k ∨ j = k := by
  classical
  let I := Fin m ⊕ Fin m × Fin m
  let E := Fintype.equivFin I
  let R : Rel I
    | .inl _,.inl _ => False
    | .inr _,.inr _ => False
    | .inl k,.inr (i,j) => i = k ∨ j = k
    | .inr (i,j),.inl k => i = k ∨ j = k
  have sym : ∀ x y, R x y → R y x := by
    rintro (x|⟨i,j⟩) (y|⟨k,l⟩) <;> simp [R,or_comm]
  have ir : ∀ x, ¬ R x x := by rintro (x|⟨i,j⟩) <;> simp [R]
  let A : SimpleGraph (Fin (Fintype.card I)) :=
    { Adj := fun x y => R (E.symm x) (E.symm y)
      symm := ⟨fun _ _ => sym _ _⟩
      loopless := ⟨fun _ => ir _⟩ }
  refine ⟨⟨_,A⟩,⟨fun i => E (.inl i),E.injective.comp Sum.inl_injective⟩,
    fun i j => E (.inr (i,j)),?_⟩
  intro i j k
  change R (E.symm (E (.inr (i,j)))) (E.symm (E (.inl k))) ↔ _
  simp [R]

lemma impossible_cut [Finite J] {m r : ℕ} {A : SimpleGraph Y}
    {x : Fin m → Y} {y : Fin m → Fin m → Y}
    (adj : ∀ i j k, A.Adj (y i j) (x k) ↔ i = k ∨ j = k)
    (U : Set Y) (g : Y → J)
    (rows : ∀ i ∈ U, ∀ j ∈ U, g i = g j → ∀ a ∉ U, A.Adj i a ↔ A.Adj j a)
    (small : Nat.card J ≤ r) (big : 2*r+Nat.card (Set J) < m)
    (l : r < (x ⁻¹' U).ncard) (u : (x ⁻¹' U).ncard ≤ 2*r) : False := by
  let S := x ⁻¹' U
  have notinj : ¬ S.InjOn (g ∘ x) := fun h => l.not_ge ((thin _ h).trans small)
  obtain ⟨i,hi,k,hk,eq,ne⟩ : ∃ i ∈ S, ∃ k ∈ S, g (x i) = g (x k) ∧ i ≠ k := by
    by_contra! bad
    exact notinj fun i hi k hk e => bad i hi k hk e
  have inside (j : Fin m) (hj : j ∈ Sᶜ) : y i j ∈ U := by
    by_contra a
    have e := (rows _ hi _ hk eq _ a).mp ((adj i j i).mpr (.inl rfl)).symm
    have ej := ((adj i j k).mp e.symm).resolve_left ne
    exact hj (ej.symm ▸ hk)
  let sig (j : Fin m) : Set J := {c | ∃ v ∈ U, g v = c ∧ A.Adj v (x j)}
  have js : Sᶜ.InjOn sig := by
    intro j hj j' hj' e
    have m1 : g (y i j) ∈ sig j := ⟨_,inside j hj,rfl,(adj i j j).mpr (.inr rfl)⟩
    rw [e] at m1
    obtain ⟨v,hv,ev,ad⟩ := m1
    have aa := (rows _ hv _ (inside j hj) ev _ hj').mp ad
    exact ((adj i j j').mp aa).resolve_left fun en => hj' (en ▸ hi)
  have h1 := thin sig js
  have h2 := Set.ncard_add_ncard_compl S
  rw [Nat.card_fin] at h2
  change S.ncard ≤ _ at u
  omega

theorem dependent : MonadicallyDependent (graphStructure '' trees) := by
  rintro ⟨T,hT⟩
  let D := Ty (expanded T) (Fin T.copies) (bound T) 1
  have : Finite D := by unfold D; infer_instance
  let r := Nat.card D + T.copies
  let m := 2*r+Nat.card (Set D)+1
  obtain ⟨G,x,y,adj⟩ := incidence m
  obtain ⟨_,⟨H',⟨b,H,⟨F⟩⟩,rfl⟩,e,col,dom,_,un,bi⟩ :=
    hT (graphStructure G) ⟨G,rfl⟩
  let A := coloredCopies (graphStructure H').2 col
  have o : View T A (graphStructure G).2 e := ⟨dom,un,bi⟩
  let f : copies T H' → Path b := fun a => F.code a.2
  let addr : Fin m → Path b := fun i => f (e (x i))
  have leaf (u : Path b) : (node addr H u).ncard ≤ r := by
    refine (thin (fun i => (e (x i)).1) ?_).trans ?_
    · intro i hi j hj he
      exact x.injective (e.injective (Prod.ext he (F.inj (Same.trans hi (Same.symm hj)))))
    · rw [Nat.card_fin]; exact Nat.le_add_left ..
  obtain ⟨u,d,k,lo,hi⟩ := split_path addr leaf (by unfold m; omega)
  let P := portion f u d k
  let g : Fin G.1 → D := fun i => color A Prod.fst (bound T) P (e i)
  refine impossible_cut adj (e ⁻¹' P) g ?_ (Nat.le_add_right ..) (Nat.lt_succ_self _) lo hi
  intro i hi j hj eq a ha
  exact cut_rows (x:=i) (y:=j) (a:=a) (u:=u) (d:=d) (k:=k)
    o (F.shape (T:=T) col) hi hj ha eq (0 : Fin 1)

/- All bounds below are chosen before the input graph. The decoder has a
fixed rank and its auxiliary colors range over a fixed space of source types. -/
theorem obstruction {a c B w : ℕ}
    (D : Set (FiniteStructure (modelSignature a c B)))
    (stable : MonadicallyStable (stableReduct '' D))
    (ord : ∀ M ∈ D, let r := M.2.binary (Fin.last B)
      Std.Irrefl r ∧ IsTrans _ r ∧ HasTreewidthAtMost (coverGraph r) w)
    (model : Models trees D) : False := by
  classical
  obtain ⟨T,φ,real⟩ := model
  obtain ⟨n,stab⟩ := stable_bound stable
  let r := bound T + 1
  let J := Ty (expanded T) (Fin T.copies) r 1
  have : Finite J := by unfold J; infer_instance
  let h := span B J n
  let b := 2*(w+2) + Nat.card (Ty (modelSignature a c B) J (depth φ) 1) + 1
  have big : 2*(w+2) ≤ b := by unfold b; omega
  let H := need (expanded T) (Fin T.copies) r h
  obtain ⟨G,⟨F⟩⟩ := realizeTree b H (by omega)
  obtain ⟨M,inD,e,⟨col,dom,_,un,bi⟩,bij,dec⟩ := real G ⟨b,H,⟨F⟩⟩
  let A := coloredCopies (graphStructure G).2 col
  have o : View T A M.2 e := ⟨dom,un,bi⟩
  have m := F.shape (T:=T) col
  obtain ⟨z,d,hd,uniform⟩ := levels m (fun _ => ⟨0,by omega⟩) r h
  have patch := o.patch m uniform
  have no : ∀ j r' (x y : Fin n → Fin M.1), ¬ Half (M.2.binary (front B j)) r' x y :=
    fun j r' x y => stab (stableReduct M) ⟨M,inD,rfl⟩ j r' x y
  obtain ⟨l,lo,hi,equal⟩ := patch.still (by omega) (front B) (n:=n) le_rfl no
  obtain ⟨ir,trans,tw⟩ := ord M inD
  apply patch.impossible tw big equal lo hi φ
  · change Nat.card (Ty (modelSignature a c B) J (depth φ) 1) < b
    unfold b
    omega
  · intro u
    obtain ⟨x,hx⟩ := F.onto u
    obtain ⟨y,hy,ey⟩ := bij.surjOn (Set.mem_univ x)
    exact ⟨y,hy,by subst x; exact hx.le hd⟩
  · intro x hx y hy i fr
    exact (dec x hx y hy).trans (F.edge fr)

end
end Forest

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2505_00594.main) := by
  intro h
  obtain ⟨a,c,b,w,D,_,stable,ord,model⟩ := h Forest.trees Forest.dependent
  exact Forest.obstruction D stable ord model
