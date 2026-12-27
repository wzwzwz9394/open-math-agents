import OMAReductions.R_oeis_a271620_R3
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Bounds.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.ByContra
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

-- Credit: @PeteZahut068

/-!
# Covering small colors in three-pile Sharing Nim

The proof derives a finite search bound from the unrestricted game.
For every label n and every color c there is a position (0,r,a+2r)
of value c whose labels a, a+3r, 2a+3r contain n. Every such
position satisfies 3r ≤ 16c. In particular r < 70 when c < 14.

This proof uses the incidence model from @dzako, @seionwon and
@TheBeems, Ho's low colors and the pending-label argument. The
geometry and graph arguments adapt @dzako's six-row reduction to the
unrestricted game. The bounds count labels that are unavailable as
endpoints of internal blockers.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/293006
namespace Ray
open OMA.S_oeis_a271620

private theorem sortedPiles (p : Position) :
    ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ p i ≤ p j ∧ p j ≤ p k := by
  by_cases h : p 0 ≤ p 1
  · by_cases g : p 1 ≤ p 2
    · exact ⟨0, 1, 2, by decide, by decide, by decide, h, g⟩
    by_cases f : p 0 ≤ p 2
    · exact ⟨0, 2, 1, by decide, by decide, by decide, f, by omega⟩
    exact ⟨2, 0, 1, by decide, by decide, by decide, by omega, h⟩
  by_cases g : p 0 ≤ p 2
  · exact ⟨1, 0, 2, by decide, by decide, by decide, by omega, g⟩
  by_cases f : p 1 ≤ p 2
  · exact ⟨1, 2, 0, by decide, by decide, by decide, f, by omega⟩
  exact ⟨2, 1, 0, by decide, by decide, by decide, by omega, by omega⟩

private theorem third : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
  decide

private theorem orders : ∀ i j k u v w : Fin 3, i ≠ j → i ≠ k → j ≠ k →
    u ≠ v → u ≠ w → v ≠ w →
    (u = i ∧ v = j ∧ w = k) ∨ (u = i ∧ v = k ∧ w = j) ∨
    (u = j ∧ v = i ∧ w = k) ∨ (u = j ∧ v = k ∧ w = i) ∨
    (u = k ∧ v = i ∧ w = j) ∨ (u = k ∧ v = j ∧ w = i) := by
  decide

/-- t is the absolute deviation of the stationary pile scaled by three,
and d is the difference of the other two piles. -/
def Fix (x y z t d : ℕ) : Prop :=
  (2*x+t=y+z ∨ 2*x=y+z+t) ∧ (y+d=z ∨ y=z+d)

def Witness (a r t d : ℕ) : Prop :=
  (t = a ∧ d = a+2*r) ∨ (t = a+3*r ∧ d = a+r) ∨ (t = 2*a+3*r ∧ d = r)

def Codes (p : Position) (a r : ℕ) : Prop :=
  ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
    ∀ t d, Fix (p i) (p j) (p k) t d → Witness a r t d

private theorem geometry :
    ∃ T : Position → ℕ → ℕ → Prop,
      (∀ (p : Position) (i j k : Fin 3), i ≠ j → i ≠ k → j ≠ k →
      ∀ t d, Fix (p i) (p j) (p k) t d → T p t d) ∧
    (∀ p, ∃ a r : ℕ, ∀ t d, T p t d ↔
        (t = a ∧ d = a+2*r) ∨ (t = a+3*r ∧ d = a+r) ∨ (t = 2*a+3*r ∧ d = r)) ∧
      (∀ n r t d : ℕ, T ![0,r,n+2*r] t d ↔
        (t = n ∧ d = n+2*r) ∨ (t = n+3*r ∧ d = n+r) ∨ (t = 2*n+3*r ∧ d = r)) ∧
      (∀ p q, IsMove p q → ∃ t d e, T p t d ∧ T q t e ∧ e < d) ∧
      (∀ p t d e, T p t d → e < d → d % 2 = e % 2 → ∃ q, IsMove p q ∧ T q t e) := by
  let F := fun (x y z t d : ℕ) =>
    (2*x + t = y+z ∨ 2*x = y+z+t) ∧ (y+d=z ∨ y=z+d)
  let T := fun (p : Position) (t d : ℕ) =>
    ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ F (p i) (p j) (p k) t d
  have rot (p : Position) (i j k : Fin 3) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
      (t d : ℕ) : T p t d ↔ F (p i) (p j) (p k) t d ∨
        F (p j) (p i) (p k) t d ∨ F (p k) (p i) (p j) t d := by
    constructor
    · rintro ⟨u,v,w,uv,uw,vw,h⟩
      rcases orders i j k u v w ij ik jk uv uw vw with
        ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
        ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
      · exact .inl h
      · left; dsimp only [F] at *; omega
      · exact .inr (.inl h)
      · right; left; dsimp only [F] at *; omega
      · exact .inr (.inr h)
      · right; right; dsimp only [F] at *; omega
    · rintro (h|h|h)
      · exact ⟨i,j,k,ij,ik,jk,h⟩
      · exact ⟨j,i,k,ij.symm,jk,ik,h⟩
      · exact ⟨k,i,j,ik.symm,jk.symm,ij,h⟩
  refine ⟨T, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun _ i j k ij ik jk _ _ h => ⟨i,j,k,ij,ik,jk,h⟩
  · intro p
    obtain ⟨i,j,k,ij,ik,jk,h,g⟩ := sortedPiles p
    by_cases u : 2*p j ≤ p i + p k
    · refine ⟨p i + p k - 2*p j, p j - p i, fun t d => ?_⟩
      rw [rot p i j k ij ik jk]
      dsimp only [F]
      omega
    refine ⟨2*p j - (p i + p k), p k - p j, fun t d => ?_⟩
    rw [rot p i j k ij ik jk]
    dsimp only [F]
    omega
  · intro n r t d
    rw [rot _ 0 1 2 (by decide) (by decide) (by decide)]
    change F 0 r (n+2*r) t d ∨ F r 0 (n+2*r) t d ∨ F (n+2*r) 0 r t d ↔ _
    dsimp only [F]
    omega
  · rintro p q ⟨i,j,hij,k,hk,hb,hi,hj,fix⟩
    obtain ⟨l,li,lj⟩ := third i j hij
    have hl := fix l li lj
    refine ⟨(2*p l - (p i+p j)) + (p i+p j - 2*p l), p i-p j, q i-q j,
      ⟨l,i,j,li,lj,hij,?_⟩, ⟨l,i,j,li,lj,hij,?_⟩, ?_⟩
    · dsimp only [F]; omega
    · dsimp only [F]; omega
    · omega
  · rintro p t d e ⟨l,i,j,li,lj,hij,f⟩ lt par
    have go (a b : Fin 3) (la : l ≠ a) (lb : l ≠ b) (ab : a ≠ b)
        (hs : 2*p l+t = p a+p b ∨ 2*p l = p a+p b+t)
        (hd : p a = p b+d) : ∃ q, IsMove p q ∧ T q t e := by
      let k := (d-e)/2
      let q := fun x => if x = a then p a-k else if x = b then p b+k else p x
      have ha : q a = p a-k := by simp [q]
      have hb : q b = p b+k := by simp [q,ab.symm]
      have hl : q l = p l := by simp [q,la,lb]
      have hk : d = e + 2*k := by dsimp [k]; omega
      refine ⟨q, ⟨a,b,ab,k,by omega,by omega,ha,hb,?_⟩, l,a,b,la,lb,ab,?_⟩
      · intro x xa xb
        simp [q,xa,xb]
      · dsimp only [F]; omega
    rcases f with ⟨s,h|h⟩
    · exact go j i lj li hij.symm (by omega) (by omega)
    exact go i j li lj hij s h

/-- Moves are exactly the earlier triples with at least one label in common.
The parameters a,r describe the triple a, a+3r, 2a+3r. -/
private theorem graph :
    ∃ C : Position → ℕ → ℕ → Prop, (∀ p, ∃ a r, C p a r) ∧
      (∀ p a r, C p a r → Codes p a r) ∧ (∀ n r, C ![0,r,n+2*r] n r) ∧
      ∀ p a r, C p a r →
      (∀ q, IsMove p q → ∃ b s, C q b s ∧
        (2*b+3*s < 2*a+3*r ∨ (2*b+3*s = 2*a+3*r ∧ s < r)) ∧
        ∃ t, (t = a ∨ t = a+3*r ∨ t = 2*a+3*r) ∧
          (t = b ∨ t = b+3*s ∨ t = 2*b+3*s)) ∧
      (∀ b s, (2*b+3*s < 2*a+3*r ∨ (2*b+3*s = 2*a+3*r ∧ s < r)) →
        (∃ t, (t = a ∨ t = a+3*r ∨ t = 2*a+3*r) ∧
          (t = b ∨ t = b+3*s ∨ t = 2*b+3*s)) →
        ∃ q, IsMove p q ∧ C q b s) := by
  obtain ⟨T,stationary,allT,row,fwd,rev⟩ := geometry
  let W := fun (a r t d : ℕ) =>
    (t = a ∧ d = a+2*r) ∨ (t = a+3*r ∧ d = a+r) ∨ (t = 2*a+3*r ∧ d = r)
  let C := fun (p : Position) (a r : ℕ) => ∀ t d, T p t d ↔ W a r t d
  have inv (a r t : ℕ) (h : t = a ∨ t = a+3*r ∨ t = 2*a+3*r) :
      ∃ d, W a r t d := by
    rcases h with h|h|h
    · exact ⟨_, .inl ⟨h,rfl⟩⟩
    · exact ⟨_, .inr (.inl ⟨h,rfl⟩)⟩
    exact ⟨_, .inr (.inr ⟨h,rfl⟩)⟩
  refine ⟨C, allT, ?_, ?_, ?_⟩
  · intro p a r hp i j k ij ik jk t d h
    exact (hp t d).mp (stationary p i j k ij ik jk t d h)
  · intro n r t d
    exact row n r t d
  intro p a r hp
  constructor
  · intro q hq
    obtain ⟨b,s,hb⟩ := allT q
    obtain ⟨t,d,e,hd,he,lt⟩ := fwd p q hq
    have pd := (hp t d).mp hd
    have qe := (hb t e).mp he
    dsimp only [W] at pd
    exact ⟨b,s,hb,by omega,t,by omega,by omega⟩
  · rintro b s smaller ⟨t,ta,tb⟩
    obtain ⟨d,hd⟩ := inv a r t ta
    obtain ⟨e,he⟩ := inv b s t tb
    have pd := (hp t d).mpr hd
    dsimp only [W] at hd he
    have lt : e < d := by omega
    have par : d % 2 = e % 2 := by omega
    obtain ⟨q,hq,qe⟩ := rev p t d e pd lt par
    obtain ⟨y,z,hy⟩ := allT q
    have h := (hy t e).mp qe
    have uy : y = b := by omega
    have uz : z = s := by omega
    subst y z
    exact ⟨q,hq,hy⟩

def color (g : Position → ℕ) (a r : ℕ) := g ![0,r,a+2*r]

def label (a r t : ℕ) := t = a ∨ t = a+3*r ∨ t = 2*a+3*r

def prev (b s a r : ℕ) :=
  (2*b+3*s < 2*a+3*r ∨ (2*b+3*s = 2*a+3*r ∧ s < r)) ∧
  ∃ t, label a r t ∧ label b s t

def Greedy (f : ℕ → ℕ → ℕ) : Prop :=
  ∀ a r, (∀ b s, prev b s a r → f b s ≠ f a r) ∧
    ∀ c, c < f a r → ∃ b s, prev b s a r ∧ f b s = c

theorem codes {g : Position → ℕ} (hg : IsGrundy g) (p : Position) :
    ∃ a r, Codes p a r ∧ color g a r = g p := by
  obtain ⟨C,allC,tag,canonical,both⟩ := graph
  have eq (m : ℕ) : ∀ a r, 2*a+3*r = m → ∀ p q, C p a r → C q a r → g p = g q := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro a r
      induction r using Nat.strong_induction_on generalizing a with
      | h r jt =>
        intro ar p q hp hq
        have le (p q : Position) (hp : C p a r) (hq : C q a r) : g p ≤ g q := by
          apply (hg p).2
          intro y hy ey
          obtain ⟨b,s,cy,lt,touch⟩ := (both _ _ _ hp).1 y hy
          obtain ⟨z,hz,cz⟩ := (both _ _ _ hq).2 b s lt touch
          apply (hg q).1 z hz
          refine Eq.trans ?_ ey
          rcases lt with l | ⟨l,rs⟩
          · exact ih _ (by omega) b s rfl z y cz cy
          exact jt s rs b (by omega) z y cz cy
        exact le_antisymm (le p q hp hq) (le q p hq hp)
  obtain ⟨a,r,hp⟩ := allC p
  exact ⟨a,r,tag p a r hp,eq _ a r rfl _ _ (canonical a r) hp⟩

theorem model {g : Position → ℕ} (hg : IsGrundy g) :
    Greedy (color g) ∧ ∀ n c, (∃ q, IsMove ![0,0,n] q ∧ g q = c) ↔
      ∃ a r, prev a r n 0 ∧ color g a r = c := by
  obtain ⟨C,_,_,canonical,both⟩ := graph
  have eq (m : ℕ) : ∀ a r, 2*a+3*r = m → ∀ p q, C p a r → C q a r → g p = g q := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro a r
      induction r using Nat.strong_induction_on generalizing a with
      | h r jt =>
        intro ar p q hp hq
        have le (p q : Position) (hp : C p a r) (hq : C q a r) : g p ≤ g q := by
          apply (hg p).2
          intro y hy ey
          obtain ⟨b,s,cy,lt,touch⟩ := (both _ _ _ hp).1 y hy
          obtain ⟨z,hz,cz⟩ := (both _ _ _ hq).2 b s lt touch
          apply (hg q).1 z hz
          refine Eq.trans ?_ ey
          rcases lt with l | ⟨l,rs⟩
          · exact ih _ (by omega) b s rfl z y cz cy
          exact jt s rs b (by omega) z y cz cy
        exact le_antisymm (le p q hp hq) (le q p hq hp)
  refine ⟨?_,?_⟩
  · intro a r
    have go := both _ _ _ (canonical a r)
    constructor
    · rintro b s ⟨lt,touch⟩ e
      obtain ⟨q,mv,cq⟩ := go.2 b s lt touch
      exact (hg _).1 q mv ((eq _ b s rfl _ _ cq (canonical b s)).trans e)
    · intro c hc
      by_contra no
      apply hc.not_ge
      apply (hg _).2
      intro q mv ce
      obtain ⟨b,s,cq,lt,touch⟩ := go.1 q mv
      exact no ⟨b,s,⟨lt,touch⟩,(eq _ b s rfl _ _ (canonical b s) cq).trans ce⟩
  · intro n c
    have cn : C ![0,0,n] n 0 := by simpa using canonical n 0
    have go := both _ _ _ cn
    constructor
    · rintro ⟨q,mv,e⟩
      obtain ⟨a,r,cq,lt,touch⟩ := go.1 q mv
      exact ⟨a,r,⟨lt,touch⟩,(eq _ a r rfl _ _ (canonical a r) cq).trans e⟩
    · rintro ⟨a,r,⟨lt,touch⟩,e⟩
      obtain ⟨q,mv,cq⟩ := go.2 a r lt touch
      exact ⟨q,mv,(eq _ a r rfl _ _ cq (canonical a r)).trans e⟩

theorem greedy {g : Position → ℕ} (hg : IsGrundy g) : Greedy (color g) := (model hg).1
end Ray

open OMA.S_oeis_a271620
namespace Ray

variable {f : ℕ → ℕ → ℕ}

/-- At a given label a color can occur on at most one pair. -/
theorem unique (hf : Greedy f) {a r b s t : ℕ}
    (ha : label a r t) (hb : label b s t)
    (e : f a r = f b s) : a = b ∧ r = s := by
  have h1 : ¬(2*a+3*r < 2*b+3*s ∨ (2*a+3*r = 2*b+3*s ∧ r < s)) :=
    fun lt => (hf b s).1 a r ⟨lt,t,hb,ha⟩ e
  have h2 : ¬(2*b+3*s < 2*a+3*r ∨ (2*b+3*s = 2*a+3*r ∧ s < r)) :=
    fun lt => (hf a r).1 b s ⟨lt,t,ha,hb⟩ e.symm
  omega

theorem inject (hf : Greedy f) (a : ℕ) : Function.Injective (f a) :=
  fun _ _ e => (unique hf (a := a) (b := a) (t := a) (.inl rfl) (.inl rfl) e).2

theorem first (hf : Greedy f) (n r : ℕ) : f n 0 ≤ f n r := by
  by_contra! h
  obtain ⟨b,s,⟨lt,t,ht,ht'⟩,e⟩ := (hf n 0).2 _ h
  have htn : label b s n := by
    unfold label at *
    omega
  have := unique hf htn (show label n r n from .inl rfl) e
  omega

theorem strict (hf : Greedy f) (n r : ℕ) (hr : 0 < r) : f n 0 < f n r :=
  lt_of_le_of_ne (first hf n r) (fun h => hr.ne (inject hf _ h))

/-- Relational pigeonhole bound. -/
theorem charge {s t : Finset ℕ} (R : ℕ → ℕ → Prop)
    (ex : ∀ x ∈ s, ∃ y ∈ t, R x y)
    (inj : ∀ x z y : ℕ, R x y → R z y → x = z) :
    s.card ≤ t.card := by
  classical
  let w (x : s) : t :=
    ⟨(ex x.val x.property).choose, (ex x.val x.property).choose_spec.1⟩
  have hw (x : s) : R x.val (w x).val := (ex x.val x.property).choose_spec.2
  apply Finset.card_le_card_of_injective (f := w)
  intro a b h
  apply Subtype.ext
  exact inj a.val b.val (w b).val (by rw [← h]; exact hw a) (hw b)

/-- An index t encodes the label n+3t. It is a sum if it occurs as
the largest label of a triple of color c. -/
def SumAt (f : ℕ → ℕ → ℕ) (n c t : ℕ) :=
  ∃ a r : ℕ, 2*a+3*r = n+3*t ∧ f a r = c

open scoped Classical in
noncomputable def free (f : ℕ → ℕ → ℕ) (n c L : ℕ) :=
  ((Finset.range (L+1)).filter fun t => 0 < t ∧ ¬SumAt f n c t)

theorem mem_free {n c L t : ℕ} :
    t ∈ free f n c L ↔ t ≤ L ∧ 0 < t ∧ ¬SumAt f n c t := by
  simp [free, Nat.lt_succ_iff]

theorem size_free (f : ℕ → ℕ → ℕ) (n c L : ℕ) : (free f n c L).card ≤ L := by
  apply le_trans _ (Finset.card_range L).le
  apply charge (fun x y => x = y+1)
  · intro x hx
    rw [mem_free] at hx
    exact ⟨x-1,Finset.mem_range.mpr (by omega),by omega⟩
  · intros; omega

theorem many_free (hf : Greedy f) (n c L : ℕ) :
    L ≤ (free f n c L).card + ((n + 3*L)/6 + 1) := by
  classical
  let t := (Finset.range (L+1)).filter (fun i => 0 < i ∧ SumAt f n c i)
  have bound : t.card ≤ (n + 3*L)/6 + 1 := by
    apply le_trans _ (Finset.card_range _).le
    apply charge (fun i y => ∃ a r, 2*a+3*r = n+3*i ∧ f a r = c ∧ y = a/3)
    · intro i hi
      obtain ⟨hi,_,a,r,ar,e⟩ := Finset.mem_filter.mp hi
      rw [Finset.mem_range] at hi
      exact ⟨a/3,Finset.mem_range.mpr (by omega),a,r,ar,e,rfl⟩
    · rintro i j y ⟨a,r,ar,e,ay⟩ ⟨b,s,bs,e',by'⟩
      have h : a = b := by omega
      subst b
      have := inject hf a (e.trans e'.symm)
      omega
  have sub : Finset.range (L+1) ⊆ insert 0 (free f n c L ∪ t) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_insert,Finset.mem_union,mem_free]
    by_cases h : SumAt f n c i
    · by_cases z : i = 0
      · exact .inl z
      exact .inr (.inr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,by omega,h⟩))
    exact or_iff_not_imp_left.mpr fun z => .inl ⟨by omega,by omega,h⟩
  have h1 := Finset.card_le_card sub
  rw [Finset.card_range] at h1
  have h2 := Finset.card_insert_le 0 (free f n c L ∪ t)
  have h3 := Finset.card_union_le (free f n c L) t
  omega

end Ray

namespace Ray

variable {f : ℕ → ℕ → ℕ}

theorem zero_gap (hf : Greedy f) {a r} (e : f a r = 0) : r = 0 := by
  by_contra h
  have := strict hf a r (by omega)
  omega

theorem zero_half (hf : Greedy f) {a} (e : f a 0 ≠ 0) :
    a ≠ 0 ∧ a % 2 = 0 ∧ f (a/2) 0 = 0 := by
  obtain ⟨b,s,⟨lt,t,ht,hb⟩,z⟩ := (hf a 0).2 0 (by omega)
  obtain rfl := zero_gap hf z
  unfold label at *
  have : b = a/2 := by omega
  subst b
  exact ⟨by omega,by omega,z⟩

/-- The color-one triples consist of a diagonal family, a family of
gap two, and the single initial pair on labels 0 and 3. -/
def OnePair (a r : ℕ) :=
  (a % 4 = 2 ∧ r = 0) ∨ (a = 0 ∧ r = 1) ∨ (a % 4 = 1 ∧ r = 2)

theorem one_pos (hf : Greedy f) {a r} (h : OnePair a r) : 0 < f a r := by
  by_contra! hz
  obtain rfl := zero_gap hf (Nat.eq_zero_of_le_zero hz)
  have ha : a % 4 = 2 := by unfold OnePair at h; omega
  have hhalf : f (a/2) 0 = 0 := by
    by_contra no
    have := zero_half hf no
    omega
  have := unique hf (show label (a/2) 0 a from .inr (.inr (by omega)))
    (show label a 0 a from .inl rfl) (hhalf.trans (Nat.eq_zero_of_le_zero hz).symm)
  omega

theorem one_disjoint {a r b s : ℕ} (h₁ : OnePair a r) (h₂ : OnePair b s)
    (h : prev b s a r) : False := by
  obtain ⟨lt,t,ha,hb⟩ := h
  unfold OnePair at h₁ h₂
  unfold label at ha hb
  rcases h₁ with h₁|h₁|h₁ <;> rcases h₂ with h₂|h₂|h₂ <;> omega

private theorem sum_four (x : ℕ) (hx : 0 < x) (mult : x % 4 = 0) :
    ∃ b s, OnePair b s ∧ 2*b+3*s = x := by
  by_cases h : x % 8 = 0
  · exact ⟨(x-6)/2,2,.inr (.inr ⟨by omega,rfl⟩),by omega⟩
  exact ⟨x/2,0,.inl ⟨by omega,rfl⟩,by omega⟩

theorem one_block (hf : Greedy f) {a r} (pos : 0 < f a r) (h : ¬OnePair a r) :
    ∃ b s, OnePair b s ∧ prev b s a r := by
  have before (t) (ht : label a r t) (h₁ : 0 < t) (h₂ : t % 4 = 0)
      (h₃ : t < 2*a+3*r) : ∃ b s, OnePair b s ∧ prev b s a r := by
    obtain ⟨b,s,hb,e⟩ := sum_four t h₁ h₂
    exact ⟨b,s,hb,.inl (by omega),t,ht,.inr (.inr e.symm)⟩
  unfold OnePair at h
  by_cases hr : r = 0
  · subst r
    have := zero_half hf pos.ne'
    exact before a (.inl rfl) (by omega) (by omega) (by omega)
  by_cases ha : a = 0 ∨ a = 3
  · exact ⟨0,1,.inr (.inl ⟨rfl,rfl⟩),.inl (by omega),a,.inl rfl,by unfold label; omega⟩
  by_cases hm : a % 4 = 0
  · exact before a (.inl rfl) (by omega) hm (by omega)
  by_cases hm₂ : a % 4 = 2
  · exact ⟨a,0,.inl ⟨hm₂,rfl⟩,.inl (by omega),a,.inl rfl,.inl rfl⟩
  by_cases hm₃ : a % 4 = 3
  · exact ⟨a-6,2,.inr (.inr ⟨by omega,rfl⟩),.inl (by omega),a,.inl rfl,
      .inr (.inl (by omega))⟩
  by_cases small : r = 1
  · exact before (a+3*r) (.inr (.inl rfl)) (by omega) (by omega) (by omega)
  exact ⟨a,2,.inr (.inr ⟨by omega,rfl⟩),.inl (by omega),a,.inl rfl,.inl rfl⟩

theorem one_iff (hf : Greedy f) (a r : ℕ) : f a r = 1 ↔ OnePair a r := by
  suffices H : ∀ m a r, 2*a+3*r = m → (f a r = 1 ↔ OnePair a r) from H _ a r rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro a r
    induction r using Nat.strong_induction_on generalizing a with
    | h r jt =>
      intro ar
      have old (b s : ℕ) (p : prev b s a r) : f b s = 1 ↔ OnePair b s := by
        rcases p.1 with h | ⟨h,rs⟩
        · exact ih _ (by omega) b s rfl
        exact jt s rs b (by omega)
      constructor
      · intro e
        by_contra no
        obtain ⟨b,s,op,p⟩ := one_block hf (by omega : 0 < f a r) no
        exact (hf a r).1 b s p (((old _ _ p).mpr op).trans e.symm)
      · intro op
        have := one_pos hf op
        by_contra no
        obtain ⟨b,s,p,e⟩ := (hf a r).2 1 (by omega)
        exact one_disjoint op ((old _ _ p).mp e) p

theorem double_eight (hf : Greedy f) {a} (h : 2 ≤ f a 0) : a % 8 = 0 := by
  have ha := zero_half hf (by omega : f a 0 ≠ 0)
  have h₂ : a % 4 ≠ 2 := by
    intro hm
    have := (one_iff hf a 0).mpr (.inl ⟨hm,rfl⟩)
    omega
  by_contra no
  have h₃ : f (a/4) 0 = 0 := by
    by_contra h₄
    have := zero_half hf h₄
    omega
  have := unique hf (show label (a/4) 0 (a/2) from .inr (.inr (by omega)))
    (show label (a/2) 0 (a/2) from .inl rfl) (h₃.trans ha.2.2.symm)
  omega

end Ray

namespace Ray

variable {f : ℕ → ℕ → ℕ} {c a b u v x y p q : ℕ}

/-- An edge has two endpoints in the same residue class. -/
def Edge (f : ℕ → ℕ → ℕ) (c a b : ℕ) :=
  ∃ r : ℕ, b = a+3*r ∧ f a r = c

def touches (a b t : ℕ) := t = a ∨ t = b ∨ t = a+b

theorem Edge.info (e : Edge f c a b) : a ≤ b ∧ a % 3 = b % 3 := by
  obtain ⟨r,h,_⟩ := e
  omega

theorem same (hf : Greedy f) (e : Edge f c a b) (e' : Edge f c p q)
    {t : ℕ} (h : touches a b t) (h' : touches p q t) : a = p ∧ b = q := by
  obtain ⟨r,rfl,er⟩ := e
  obtain ⟨s,rfl,es⟩ := e'
  unfold touches at *
  have := unique hf (show label a r t by unfold label; omega)
    (show label p s t by unfold label; omega) (er.trans es.symm)
  omega

theorem double (hf : Greedy f) (hc : 2 ≤ c) (e : Edge f c a a) : a % 8 = 0 := by
  obtain ⟨r,hr,er⟩ := e
  have : r = 0 := by omega
  subst r
  exact double_eight hf (by omega : 2 ≤ f a 0)

def Later (f : ℕ → ℕ → ℕ) (c u v : ℕ) :=
  ∃ b, v < b ∧ Edge f c u b

def Trial (f : ℕ → ℕ → ℕ) (c u v y : ℕ) :=
  u < y ∧ y ≤ v ∧ u % 3 = y % 3 ∧
  ∃ p q, u < p ∧ Edge f c p q ∧ (y = p ∨ y = q)

def Hit (f : ℕ → ℕ → ℕ) (c u y p q : ℕ) :=
  Edge f c p q ∧ u < p ∧ q < y ∧ p+q = u+y

def slot (f : ℕ → ℕ → ℕ) (u y : ℕ) := f u ((y-u)/3)

theorem free_hit (hf : Greedy f) (hu : Later f c u v)
    (hy : Trial f c u v y) (high : c ≤ slot f u y) :
    ∃ p q, Hit f c u y p q := by
  obtain ⟨b,hb,eb⟩ := hu
  obtain ⟨uy,yv,md,a,d,ua,ed,hday⟩ := hy
  let r := (y-u)/3
  have ry : y = u+3*r := by unfold r; omega
  change c ≤ f u r at high
  have gt : c < f u r := by
    by_contra! h
    have e : Edge f c u y := ⟨r,ry,by omega⟩
    have := same hf eb e (t := u) (.inl rfl) (.inl rfl)
    omega
  obtain ⟨p,s,⟨lt,t,ht,hp⟩,es⟩ := (hf u r).2 c gt
  have ep : Edge f c p (p+3*s) := ⟨s,rfl,es⟩
  have no_u : ¬touches p (p+3*s) u := by
    intro tu
    have := same hf ep eb tu (.inl rfl)
    omega
  have no_y : ¬touches p (p+3*s) y := by
    intro ty
    have := same hf ep ed ty (by unfold touches; omega)
    have := ed.info
    omega
  unfold touches at no_u no_y
  unfold label at ht hp
  exact ⟨p, p+3*s, ep, by omega, by omega, by omega⟩

theorem children (hy : Trial f c u v y) (hit : Hit f c u y p q) :
    Trial f c u v p ∧ Trial f c u v q := by
  obtain ⟨ep,up,qy,eq⟩ := hit
  obtain ⟨uy,yv,md,_⟩ := hy
  have := ep.info
  exact ⟨⟨up,by omega,by omega,p,q,up,ep,.inl rfl⟩,
    ⟨by omega,by omega,by omega,p,q,up,ep,.inr rfl⟩⟩

open scoped Classical in
noncomputable def trials (f : ℕ → ℕ → ℕ) (c u v : ℕ) :=
  (Finset.range (v+1)).filter (Trial f c u v)

theorem mem_trials : y ∈ trials f c u v ↔ Trial f c u v y := by
  classical
  rw [trials, Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h.2.1),h⟩⟩

noncomputable def low (f : ℕ → ℕ → ℕ) (c u v : ℕ) :=
  (trials f c u v).filter (fun y => slot f u y < c)

noncomputable def high (f : ℕ → ℕ → ℕ) (c u v : ℕ) :=
  (trials f c u v).filter (fun y => ¬ slot f u y < c)

theorem split_count : (low f c u v).card + (high f c u v).card = (trials f c u v).card :=
  Finset.card_filter_add_card_filter_not _

theorem low_bound (hf : Greedy f) (c u v : ℕ) :
    (low f c u v).card ≤ c-1 := by
  have H (y) (hy : y ∈ low f c u v) : 0 < slot f u y ∧ slot f u y < c ∧
      y = u+3*((y-u)/3) := by
    obtain ⟨ty,h⟩ := Finset.mem_filter.mp hy
    obtain ⟨uy,yv,md,_⟩ := mem_trials.mp ty
    have := strict hf u ((y-u)/3) (by omega)
    unfold slot at *
    exact ⟨by omega,h,by omega⟩
  apply le_trans _ (Finset.card_range _).le
  refine charge (fun y z => slot f u y = z+1 ∧ y = u+3*((y-u)/3)) ?_ ?_
  · intro y hy
    have := H y hy
    exact ⟨slot f u y - 1,Finset.mem_range.mpr (by omega),by omega,this.2.2⟩
  · rintro i j z ⟨hi,ei⟩ ⟨hj,ej⟩
    have := inject hf u (hi.trans hj.symm)
    omega

theorem get_hit (hf : Greedy f) (hu : Later f c u v) (hy : y ∈ high f c u v) :
    ∃ p q, Hit f c u y p q ∧ p ∈ trials f c u v ∧ q ∈ trials f c u v := by
  obtain ⟨ty,ge⟩ := Finset.mem_filter.mp hy
  have t := mem_trials.mp ty
  obtain ⟨p,q,h⟩ := free_hit hf hu t (Nat.le_of_not_lt ge)
  have ch := children t h
  exact ⟨p,q,h,mem_trials.mpr ch.1,mem_trials.mpr ch.2⟩
end Ray

namespace Ray
variable {f : ℕ → ℕ → ℕ} {c a b u v x y p q : ℕ}

def Protected (f : ℕ → ℕ → ℕ) (c u v x : ℕ) : Prop :=
  Trial f c u v x ∧ ∀ z w, Edge f c z w → (x = z ∨ x = w) → v < w ∨ u+v < z+w

theorem protected_bound (hf : Greedy f) (hu : Later f c u v)
    {P : Finset ℕ} (hp : ∀ x ∈ P, Protected f c u v x) : P.card ≤ c - 1 := by
  have sub : P ⊆ trials f c u v := fun x hx => mem_trials.mpr (hp x hx).1
  have h : (high f c u v).card ≤ (trials f c u v \ P).card := by
    refine charge (fun y p => ∃ q, Hit f c u y p q) ?_ ?_
    · intro y hy
      obtain ⟨p,q,hit,pt,qt⟩ := get_hit hf hu hy
      obtain ⟨e,up,qy,sm⟩ := hit
      have no : p ∉ P := by
        intro h
        have := (hp p h).2 p q e (.inl rfl)
        have yv := (mem_trials.mp qt).2.1
        have yb := (mem_trials.mp (Finset.mem_filter.mp hy).1).2.1
        omega
      exact ⟨p,Finset.mem_sdiff.mpr ⟨pt,no⟩,q,e,up,qy,sm⟩
    · rintro i j p ⟨q,eq,_,_,is⟩ ⟨r,er,_,_,js⟩
      have := same hf eq er (t := p) (.inl rfl) (.inl rfl)
      omega
  have := Finset.card_sdiff_add_card_eq_card sub
  have := low_bound hf c u v
  have := split_count (f := f) (c := c) (u := u) (v := v)
  omega

open scoped Classical in
noncomputable def cross (f : ℕ → ℕ → ℕ) (c v m : ℕ) :=
  (Finset.range (v+1)).filter fun x => m%3 = x%3 ∧ Later f c x v

theorem mem_cross {m} : x ∈ cross f c v m ↔ x ≤ v ∧ m%3 = x%3 ∧ Later f c x v := by
  simp [cross, Nat.lt_succ_iff]

theorem later_protected (hf : Greedy f) (ux : u < x) (xv : x ≤ v)
    (md : u%3 = x%3) (h : Later f c x v) : Protected f c u v x := by
  obtain ⟨b,hb,eb⟩ := h
  refine ⟨⟨ux,xv,md,x,b,ux,eb,.inl rfl⟩,?_⟩
  intro z w e hit
  have := same hf eb e (t := x) (.inl rfl) (by unfold touches; omega)
  omega

theorem cross_bound (hf : Greedy f) {c} (hc : 0 < c) (v m : ℕ) :
    (cross f c v m).card ≤ c := by
  by_cases h : (cross f c v m).Nonempty
  · let u := (cross f c v m).min' h
    have hu : u ∈ cross f c v m := Finset.min'_mem _ _
    obtain ⟨uv,md,lu⟩ := mem_cross.mp hu
    have b : ((cross f c v m).erase u).card ≤ c-1 := by
      apply protected_bound hf lu
      intro x hx
      obtain ⟨ne,hx⟩ := Finset.mem_erase.mp hx
      have hmin : u ≤ x := Finset.min'_le _ x hx
      obtain ⟨xv,xm,lx⟩ := mem_cross.mp hx
      exact later_protected hf (by omega) xv (by omega) lx
    have := Finset.card_erase_add_one hu
    omega
  rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
  omega

end Ray

namespace Ray
variable {f : ℕ → ℕ → ℕ} {c a b u v x y p q : ℕ}

/-- Count both endpoints of each selected pair. The only overlap
in their two images occurs on doubles. -/
theorem endpoint_bound (hf : Greedy f) {A T : Finset ℕ}
    (R : ℕ → ℕ → ℕ → Prop) (e : ∀ i ∈ A, ∃ p q, R i p q)
    (edges : ∀ i p q, R i p q → Edge f c p q)
    (src : ∀ i j p q, R i p q → R j p q → i = j)
    (dest : ∀ i ∈ A, ∀ p q, R i p q → p ∈ T ∧ q ∈ T)
    (D : ℕ) (bound : ∀ S : Finset ℕ, (∀ p ∈ S, ∃ i ∈ A, R i p p) → S.card ≤ D) :
    2 * A.card ≤ T.card + D := by
  classical
  have chosen : ∀ i, ∃ p q, i ∈ A → R i p q := by
    intro i
    by_cases hi : i ∈ A
    · obtain ⟨p,q,h⟩ := e i hi
      exact ⟨p,q,fun _ => h⟩
    exact ⟨0,0,fun h => (hi h).elim⟩
  let l := fun i => (chosen i).choose
  let r := fun i => (chosen i).choose_spec.choose
  have h (i) (hi : i ∈ A) : R i (l i) (r i) := (chosen i).choose_spec.choose_spec hi
  have same' (i j) (hi : i ∈ A) (hj : j ∈ A) (t)
      (it : touches (l i) (r i) t) (jt : touches (l j) (r j) t) : i = j := by
    obtain ⟨hl,hr⟩ := same hf (edges _ _ _ (h i hi)) (edges _ _ _ (h j hj)) it jt
    exact src i j _ _ (h i hi) (by rw [hl,hr]; exact h j hj)
  have il : Set.InjOn l A := fun i hi j hj x =>
    same' i j hi hj (l i) (.inl rfl) (.inl x)
  have ir : Set.InjOn r A := fun i hi j hj x =>
    same' i j hi hj (r i) (.inr (.inl rfl)) (.inr (.inl x))
  have big : A.image l ∪ A.image r ⊆ T := by
    intro x hx
    rcases Finset.mem_union.mp hx with hl|hr
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hl
      exact (dest _ hi _ _ (h i hi)).1
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
    exact (dest _ hi _ _ (h i hi)).2
  have small : (A.image l ∩ A.image r).card ≤ D := by
    apply bound
    intro x hx
    obtain ⟨hl,hr⟩ := Finset.mem_inter.mp hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp hr
    have := same' i j hi hj (l i) (.inl rfl) (.inr (.inl eq.symm))
    subst j
    exact ⟨i,hi,by simpa only [eq] using h i hi⟩
  have comb := Finset.card_union_add_card_inter (A.image l) (A.image r)
  rw [Finset.card_image_of_injOn il,Finset.card_image_of_injOn ir] at comb
  have := Finset.card_le_card big
  omega

/-- Distinct integers in an interval whose separation is at least d. -/
theorem spaced {S : Finset ℕ} {l d h : ℕ} (pos : 0 < d)
    (inside : ∀ i ∈ S, l < i ∧ i ≤ l+h)
    (gap : ∀ i ∈ S, ∀ j ∈ S, i < j → i+d ≤ j) :
    S.card ≤ (h+d-1)/d := by
  have eq : h ≤ (h+d-1)/d*d := by
    have hx := Nat.div_add_mod (h+d-1) d
    have hl := Nat.mod_lt (h+d-1) pos
    rw [Nat.mul_comm] at hx
    omega
  apply le_trans _ (Finset.card_range _).le
  apply Finset.card_le_card_of_injOn (fun i => (i-l-1)/d)
  · intro i hi
    have := inside _ hi
    exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul pos).mpr (by omega))
  · have strict (i j) (hi : i ∈ S) (hj : j ∈ S) (lt : i < j) :
        (i-l-1)/d < (j-l-1)/d := by
      have g := gap i hi j hj lt
      have a := inside i hi
      have step := Nat.div_le_div_right (show i-l-1 + d ≤ j-l-1 by omega) (c := d)
      rw [Nat.add_div_right _ pos] at step
      omega
    intro i hi j hj h
    dsimp only at h
    rcases lt_trichotomy i j with lt|ee|gt
    · have := strict i j hi hj lt
      omega
    · exact ee
    have := strict j i hj hi gt
    omega

theorem high_bound (hf : Greedy f) (hc : 2 ≤ c) (hu : Later f c u v) :
    2*(high f c u v).card ≤ (trials f c u v).card + ((v-u)+47)/48 := by
  refine endpoint_bound (c := c) hf (Hit f c u) ?_ (fun _ _ _ h => h.1) ?_ ?_ _ ?_
  · intro y hy
    obtain ⟨p,q,h,_,_⟩ := get_hit hf hu hy
    exact ⟨p,q,h⟩
  · rintro i j p q ⟨_,_,_,hi⟩ ⟨_,_,_,hj⟩
    omega
  · intro y hy p q h
    have := children (mem_trials.mp (Finset.mem_filter.mp hy).1) h
    exact ⟨mem_trials.mpr this.1,mem_trials.mpr this.2⟩
  intro S hs
  have hx (p) (hp : p ∈ S) : u < p ∧ 2*p ≤ u+v ∧ p%8=0 ∧ p%3=u%3 := by
    obtain ⟨y,hy,e,up,lt,eq⟩ := hs p hp
    obtain ⟨uy,yv,md,_⟩ := mem_trials.mp (Finset.mem_filter.mp hy).1
    exact ⟨up,by omega,double hf hc e,by omega⟩
  have b : S.card ≤ ((v-u)/2 + 24 - 1)/24 := by
    apply spaced (l := u) (by decide)
    · intro i hi
      have := hx i hi
      omega
    · intro i hi j hj h
      have := hx i hi
      have := hx j hj
      omega
  omega
end Ray

namespace Ray

variable {f : ℕ → ℕ → ℕ} {c a b u v x y p q : ℕ}

open scoped Classical in
noncomputable def sums (f : ℕ → ℕ → ℕ) (c u v : ℕ) :=
  (Finset.range (v+1)).filter fun y => u < y ∧ u%3 = y%3 ∧ ∃ p q, Edge f c p q ∧ p+q = y

theorem mem_sums : y ∈ sums f c u v ↔
    u < y ∧ y ≤ v ∧ u%3 = y%3 ∧ ∃ p q, Edge f c p q ∧ p+q = y := by
  classical
  rw [sums,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]
  exact ⟨fun h => ⟨h.2.1,h.1,h.2.2⟩,fun h => ⟨h.2.1,h.1,h.2.2⟩⟩

theorem doubled_spacing {S : Finset ℕ} {l t d : ℕ} (pos : 0 < d)
    (inside : ∀ i ∈ S, l < 2*i ∧ 2*i ≤ t)
    (gap : ∀ i ∈ S, ∀ j ∈ S, i < j → 2*i+d ≤ 2*j) :
    S.card ≤ (t-l+d-1)/d := by
  have h : Set.InjOn (fun i : ℕ => 2*i) S := by
    intro i _ j _ e
    dsimp at e
    omega
  rw [← Finset.card_image_of_injOn h]
  apply spaced (l := l) pos
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    have := inside i hi
    omega
  · intro x hx y hy hxy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
    exact gap i hi j hj (by omega)

theorem sums_bound (hf : Greedy f) (hc : 2 ≤ c) (u v : ℕ) :
    2*(sums f c u v).card ≤ (v-u+5)/6+2*c+(v-u+47)/48 := by
  classical
  let M := (Finset.range (v+1)).filter fun x => u < 2*x ∧ 2*x ≤ v ∧ x%3=(2*u)%3
  let rightPt := fun y =>
    ∃ p, p ∈ cross f c (v/2) (2*u) ∧ Edge f c p y
  let R := (Finset.range (v+1)).filter rightPt
  let L := cross f c (u/2) (2*u)
  let T := L ∪ M ∪ R
  have ml : M.card ≤ (v-u+6-1)/6 := by
    apply doubled_spacing (by decide)
    · intro x hx
      have := (Finset.mem_filter.mp hx).2
      omega
    intro i hi j hj h
    have := (Finset.mem_filter.mp hi).2
    have := (Finset.mem_filter.mp hj).2
    omega
  have cl : L.card ≤ c := cross_bound hf (by omega) _ _
  have cr : R.card ≤ c := by
    apply le_trans _ (cross_bound hf (by omega : 0<c) (v/2) (2*u))
    apply charge (fun y p => Edge f c p y)
    · intro y hy
      exact (Finset.mem_filter.mp hy).2
    · intro i j p ei ej
      exact (same hf ei ej (t := p) (.inl rfl) (.inl rfl)).2
  have t : T.card ≤ (v-u+5)/6+2*c := by
    have h : T.card ≤ (L ∪ M).card+R.card := Finset.card_union_le _ _
    have := Finset.card_union_le L M
    omega
  apply le_trans _ (Nat.add_le_add t (Nat.le_refl ((v-u+47)/48)))
  refine endpoint_bound (c := c) hf (fun y p q => Edge f c p q ∧ p+q=y)
    (fun y hy => (mem_sums.mp hy).2.2.2) (fun _ _ _ h => h.1) ?_ ?_ _ ?_
  · rintro i j p q ⟨_,hi⟩ ⟨_,hj⟩; omega
  · rintro y hy p q ⟨e,eq⟩
    obtain ⟨uy,yv,md,_⟩ := mem_sums.mp hy
    have := e.info
    constructor
    · apply Finset.mem_union.mpr
      left
      apply Finset.mem_union.mpr
      by_cases ht : 2*p ≤ u
      · exact .inl (mem_cross.mpr ⟨by omega,by omega,q,by omega,e⟩)
      exact .inr (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega),by omega,by omega,by omega⟩)
    apply Finset.mem_union.mpr
    by_cases ht : 2*q ≤ v
    · exact .inl (Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega),by omega,ht,by omega⟩)))
    exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),p,
      mem_cross.mpr ⟨by omega,by omega,q,by omega,e⟩,e⟩)
  intro S hs
  have H (p) (hp : p ∈ S) : u < 2*p ∧ 2*p ≤ v ∧ p%3=(2*u)%3 ∧ p%8=0 := by
    obtain ⟨y,hy,e,eq⟩ := hs p hp
    obtain ⟨uy,yv,md,_⟩ := mem_sums.mp hy
    exact ⟨by omega,by omega,by omega,double hf hc e⟩
  have b : S.card ≤ (v-u+48-1)/48 := by
    apply doubled_spacing (by decide)
    · intro p hp; have := H p hp; omega
    intro i hi j hj h
    have := H i hi
    have := H j hj
    omega
  omega
end Ray

namespace Ray

variable {f : ℕ → ℕ → ℕ} {c a b u v x y p q : ℕ}

noncomputable def left (f : ℕ → ℕ → ℕ) (c a : ℕ) := (cross f c a a).erase a
noncomputable def spent (f : ℕ → ℕ → ℕ) (c a : ℕ) :=
  (left f c a).filter fun x => slot f x a < c

theorem mem_left : x ∈ left f c a ↔ x < a ∧ a%3 = x%3 ∧ Later f c x a := by
  rw [left,Finset.mem_erase,mem_cross]
  exact ⟨fun h => ⟨by omega,h.2.2⟩,fun h => ⟨h.1.ne,h.1.le,h.2⟩⟩

theorem edge_slot (f : ℕ → ℕ → ℕ) {x y : ℕ} (xy : x ≤ y) (md : x%3 = y%3) :
    Edge f (slot f x y) x y := ⟨(y-x)/3,by omega,rfl⟩

theorem spend (hf : Greedy f) (c a v : ℕ) :
    (low f c a v).card + (spent f c a).card ≤ c-1 := by
  have h (x) (hx : x ∈ low f c a v ∪ spent f c a) :
      min x a < max x a ∧ min x a%3 = max x a%3 ∧ slot f (min x a) (max x a) < c := by
    rcases Finset.mem_union.mp hx with h|h
    · obtain ⟨t,lt⟩ := Finset.mem_filter.mp h
      obtain ⟨ax,_,md,_⟩ := mem_trials.mp t
      rw [min_eq_right ax.le, max_eq_left ax.le]
      exact ⟨ax,md,lt⟩
    obtain ⟨t,lt⟩ := Finset.mem_filter.mp h
    obtain ⟨xa,md,_⟩ := mem_left.mp t
    rw [min_eq_left xa.le,max_eq_right xa.le]
    exact ⟨xa,md.symm,lt⟩
  have dis : Disjoint (low f c a v) (spent f c a) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have := (mem_trials.mp (Finset.mem_filter.mp hx).1).1
    have := (mem_left.mp (Finset.mem_filter.mp hy).1).1
    omega
  rw [← Finset.card_union_of_disjoint dis]
  apply le_trans _ (Finset.card_range _).le
  apply charge (fun x j => Edge f (j+1) (min x a) (max x a))
  · intro x hx
    obtain ⟨lt,md,bound⟩ := h x hx
    have p : 0 < slot f (min x a) (max x a) := by
      have := strict hf (min x a) ((max x a - min x a)/3) (by omega)
      unfold slot
      omega
    refine ⟨slot f (min x a) (max x a)-1,Finset.mem_range.mpr (by omega),?_⟩
    rw [Nat.sub_add_cancel p]
    exact edge_slot f lt.le md
  intro x y j ex ey
  have := same hf ex ey (t := a) (by unfold touches; omega) (by unfold touches; omega)
  omega

theorem left_hit (hf : Greedy f) (ha : Later f c a a) (hx : x ∈ left f c a)
    (hh : ¬slot f x a < c) : ∃ p q, Hit f c x a p q := by
  obtain ⟨b,hb,eb⟩ := ha
  obtain ⟨xa,md,lx⟩ := mem_left.mp hx
  exact free_hit hf lx ⟨xa,le_rfl,md.symm,a,b,xa,eb,.inl rfl⟩ (by omega)

theorem left_bound (hf : Greedy f) (hc : 0 < c) (ha : Later f c a a) :
    2*(left f c a).card ≤ c + (spent f c a).card := by
  classical
  let C := cross f c a a
  have ac : a ∈ C := mem_cross.mpr ⟨le_rfl,rfl,ha⟩
  let u := C.min' ⟨a,ac⟩
  have uc : u ∈ C := Finset.min'_mem _ _
  obtain ⟨ua,md,lu⟩ := mem_cross.mp uc
  have pr (x) (hx : x ∈ C.erase u) : Protected f c u a x := by
    obtain ⟨ne,hx⟩ := Finset.mem_erase.mp hx
    have ux : u ≤ x := Finset.min'_le _ x hx
    obtain ⟨xa,xm,lx⟩ := mem_cross.mp hx
    exact later_protected hf (by omega) xa (by omega) lx
  let A := (left f c a).filter fun x => ¬slot f x a < c
  let P := (trials f c u a).filter fun x => Protected f c u a x ∧ x ∉ C
  have dis : Disjoint (C.erase u) P := by
    apply Finset.disjoint_left.mpr
    intro x hx hp
    exact (Finset.mem_filter.mp hp).2.2 (Finset.mem_erase.mp hx).2
  have total : (C.erase u).card + P.card ≤ c-1 := by
    rw [← Finset.card_union_of_disjoint dis]
    apply protected_bound hf lu
    intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · exact pr x h
    exact (Finset.mem_filter.mp h).2.1
  have pay : (A.erase u).card ≤ P.card := by
    apply charge (fun x p => ∃ q, Hit f c x a p q)
    · intro x hx
      obtain ⟨ne,xA⟩ := Finset.mem_erase.mp hx
      obtain ⟨xl,hx⟩ := Finset.mem_filter.mp xA
      have xc : x ∈ C := (Finset.mem_erase.mp xl).2
      have ux : u < x := lt_of_le_of_ne (Finset.min'_le _ x xc) ne.symm
      obtain ⟨xa,mx,lx⟩ := mem_left.mp xl
      obtain ⟨p,q,e,xp,qa,sm⟩ := left_hit hf ha xl hx
      have pi := e.info
      have tp : Trial f c u a p :=
        ⟨by omega,by omega,by omega,p,q,by omega,e,.inl rfl⟩
      have pp : Protected f c u a p := by
        refine ⟨tp,?_⟩
        intro z w zw hit
        have := same hf e zw (t := p) (.inl rfl) (by unfold touches; omega)
        omega
      have npc : p ∉ C := by
        intro pc
        obtain ⟨_,_,b,ab,eb⟩ := mem_cross.mp pc
        have := same hf e eb (t := p) (.inl rfl) (.inl rfl)
        omega
      exact ⟨p,Finset.mem_filter.mpr ⟨mem_trials.mpr tp,pp,npc⟩,q,e,xp,qa,sm⟩
    rintro i j p ⟨q,eq,_,_,hi⟩ ⟨r,er,_,_,hj⟩
    have := same hf eq er (t := p) (.inl rfl) (.inl rfl)
    omega
  have er : (left f c a).card + 1 = C.card := Finset.card_erase_add_one ac
  have := Finset.card_erase_add_one uc
  have := Finset.pred_card_le_card_erase (s := A) (a := u)
  have s : (spent f c a).card + A.card = (left f c a).card :=
    Finset.card_filter_add_card_filter_not _
  omega
end Ray

open OMA.S_oeis_a271620
namespace Ray

variable {f : ℕ → ℕ → ℕ}

/-- The trials involving label n have not found color c by sum 2n+3L. -/
def Miss (f : ℕ → ℕ → ℕ) (n c L : ℕ) :=
  ∀ a r, label a r n → 2*a+3*r ≤ 2*n+3*L → f a r ≠ c

/-- Charge each non-sum trial to its lower color, a smaller label,
or the smaller endpoint of a blocking pair in the first half. -/
private def Pay (f : ℕ → ℕ → ℕ) (n c t w : ℕ) :=
    (w < c ∧ f n t = w) ∨
    (c ≤ w ∧ w < c+n ∧ ∃ a r, w = c+a ∧ a+3*r = n+3*t ∧ f a r = c) ∨
    (c+n ≤ w ∧ ∃ i r, w = c+n+i ∧ 2*(n+3*i)+3*r = 2*n+3*t ∧ f (n+3*i) r = c)

private theorem pay_unique (hf : Greedy f) (n c i j w : ℕ)
    (hi : Pay f n c i w) (hj : Pay f n c j w) : i = j := by
  rcases hi with ⟨hi,fi⟩ | ⟨hi,wi,a,r,ir,ar,fi⟩ | ⟨hi,a,r,ir,ar,fi⟩ <;>
    rcases hj with ⟨hj,fj⟩ | ⟨hj,wj,b,s,js,bs,fj⟩ | ⟨hj,b,s,js,bs,fj⟩ <;>
    try omega
  · exact inject hf _ (fi.trans fj.symm)
  · have : a = b := by omega
    subst b
    have := inject hf _ (fi.trans fj.symm)
    omega
  · have : a = b := by omega
    subst b
    have := inject hf _ (fi.trans fj.symm)
    omega

theorem few_free (hf : Greedy f) {n c L : ℕ} (hm : Miss f n c L) :
    (free f n c L).card ≤ c+n+(free f n c (L/2)).card := by
  let T := (free f n c (L/2)).image fun i => c+n+i
  let U := Finset.range (c+n) ∪ T
  have bound : U.card ≤ c+n+(free f n c (L/2)).card := by
    have h : T.card ≤ (free f n c (L/2)).card := Finset.card_image_le
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add (Finset.card_range _).le h)
  apply le_trans _ bound
  refine charge (Pay f n c) ?_ (pay_unique hf n c)
  intro t ht
  obtain ⟨le,pos,no⟩ := mem_free.mp ht
  rcases lt_trichotomy (f n t) c with lt | eq | gt
  · exact ⟨f n t,Finset.mem_union.mpr (.inl (Finset.mem_range.mpr (by omega))),
           .inl ⟨lt,rfl⟩⟩
  · exact (hm n t (.inl rfl) (by omega) eq).elim
  obtain ⟨a,r,⟨sm,x,hx,ax⟩,e⟩ := (hf n t).2 c gt
  have old : ¬label a r n := fun h => hm _ _ h (by omega) e
  rcases hx with h|h|h <;> subst x
  · exact (old ax).elim
  · have pair : a+3*r = n+3*t := by
      have neq : 2*a+3*r ≠ n+3*t := fun z => no ⟨a,r,z,e⟩
      unfold label at ax
      omega
    have small : a < n := by omega
    exact ⟨c+a,Finset.mem_union.mpr (.inl (Finset.mem_range.mpr (by omega))),
      .inr (.inl ⟨by omega,by omega,a,r,rfl,pair,e⟩)⟩
  · have total : 2*a+3*r = 2*n+3*t := by
      unfold label at ax
      omega
    obtain ⟨i,hi,half,rfl⟩ : ∃ i, 0 < i ∧ i ≤ L/2 ∧ a = n+3*i :=
      ⟨(a-n)/3,by omega,by omega,by omega⟩
    have child : i ∈ free f n c (L/2) := by
      refine mem_free.mpr ⟨half,hi,?_⟩
      rintro ⟨b,s,bs,es⟩
      have := unique hf (show label (n+3*i) r (n+3*i) from .inl rfl)
        (show label b s (n+3*i) from .inr (.inr bs.symm)) (e.trans es.symm)
      omega
    exact ⟨c+n+i,Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨i,child,rfl⟩)),
      .inr (.inr ⟨by omega,i,r,rfl,total,e⟩)⟩

theorem coverage (hf : Greedy f) (n c : ℕ) :
    ∃ a r, label a r n ∧ 2*a+3*r ≤ 2*n+3*(9*n+8*c+5) ∧ f a r = c := by
  let L := 9*n+8*c+5
  by_contra no
  have miss : Miss f n c L := fun a r h l e => no ⟨a,r,h,l,e⟩
  have half : Miss f n c (L/2) := fun a r h l => miss a r h (by omega)
  have h₀ := many_free hf n c L
  have h₁ := few_free hf miss
  have h₂ := few_free hf half
  have h₃ := size_free f n c (L/2/2)
  unfold L at *
  omega

end Ray

namespace Ray

variable {f : ℕ → ℕ → ℕ} {c a b u v x y p q : ℕ}

/-- Every intermediate label is a sum, is a free trial, or uses
a different endpoint from the left of the interval. -/
theorem cover_interval (hf : Greedy f) (hu : Later f c u v) {L : ℕ} (hs : v = u+3*L) :
    L ≤ (sums f c u v).card + (trials f c u v).card + (left f c u).card := by
  let w (i : ℕ) := u+3*(i+1)
  let I := (Finset.range L).image w
  have len : I.card = L := by
    have inj : Function.Injective w := by
      intro i j eq
      unfold w at eq
      omega
    exact (Finset.card_image_of_injOn inj.injOn).trans (Finset.card_range _)
  let T := sums f c u v ∪ trials f c u v
  have h : (I \ T).card ≤ (left f c u).card := by
    apply charge (fun y x => Edge f c x y)
    · intro y hy
      obtain ⟨yi,nt⟩ := Finset.mem_sdiff.mp hy
      obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp yi
      rw [Finset.mem_range] at hi
      unfold w at eq
      have uy : u < y := by omega
      have yv : y ≤ v := by omega
      have md : u%3 = y%3 := by omega
      obtain ⟨p,r,lab,_,e⟩ := coverage hf y c
      have ed : Edge f c p (p+3*r) := ⟨r,rfl,e⟩
      by_cases sum : p+(p+3*r) = y
      · exact (nt (Finset.mem_union.mpr (.inl (mem_sums.mpr
          ⟨uy,yv,md,p,p+3*r,ed,sum⟩)))).elim
      have ends : y=p ∨ y=p+3*r := by unfold label at lab; omega
      by_cases lt : u < p
      · exact (nt (Finset.mem_union.mpr (.inr (mem_trials.mpr
          ⟨uy,yv,md,p,p+3*r,lt,ed,ends⟩)))).elim
      have ye : y=p+3*r := by omega
      have pu : p ≠ u := by
        intro h
        obtain ⟨b,hb,eb⟩ := hu
        have := same hf ed eb (t := p) (.inl rfl) (.inl h)
        omega
      have cross : Edge f c p y := ⟨r,ye,e⟩
      exact ⟨p,mem_left.mpr ⟨by omega,by omega,y,uy,cross⟩,cross⟩
    · intro i j x ex ey
      exact (same hf ex ey (t := x) (.inl rfl) (.inl rfl)).2
  have t : T.card ≤ (sums f c u v).card + (trials f c u v).card := Finset.card_union_le _ _
  have := Finset.card_le_card_sdiff_add_card (s := I) (t := T)
  omega

theorem linear (hf : Greedy f) (a r : ℕ) :
    3*r ≤ 16*f a r := by
  let c := f a r
  by_cases hr : r = 0
  · omega
  by_cases hc : c < 2
  · by_cases hz : c = 0
    · exact (hr (zero_gap hf hz)).elim
    have one := (one_iff hf a r).mp (by change c = 1; omega)
    unfold OnePair at one
    omega
  let L := r-1
  let v := a+3*L
  have ha : Later f c a a := ⟨a+3*r, by omega, r, rfl, rfl⟩
  have hv : Later f c a v := ⟨a+3*r, by unfold v L; omega, r, rfl, rfl⟩
  have i := cover_interval hf hv (L := L) rfl
  have s := sums_bound hf (by omega : 2 ≤ c) a v
  have d := high_bound hf (by omega : 2 ≤ c) hv
  have t := split_count (f := f) (c := c) (u := a) (v := v)
  have l := left_bound hf (by omega : 0 < c) ha
  have m := spend hf c a v
  have vs : v-a = 3*L := by unfold v; omega
  rw [vs] at s d
  change 3*r ≤ 16*c
  unfold L at *
  have weak : 21*r ≤ 112*c+10 := by omega
  by_contra! no
  have forced : 3*r = 16*c+1 := by omega
  have round : r = 16*(c/3)+11 := by omega
  have rounded : (3*(r-1)+47)/48 ≤ c/3+1 := by omega
  omega

end Ray

open OMA.S_oeis_a271620

theorem Ray.cover14 :
    ∀ g : Position → ℕ, IsGrundy g → ∀ n c : ℕ, c < 14 →
      ∃ a r : ℕ, r < 70 ∧ (n = a ∨ n = a+3*r ∨ n = 2*a+3*r) ∧
        g ![0,r,a+2*r] = c := by
  intro g hg n c hc
  have hf := Ray.greedy hg
  obtain ⟨a, r, lab, _, e⟩ := Ray.coverage hf n c
  have bound := Ray.linear hf a r
  rw [e] at bound
  exact ⟨a, r, by omega, lab, e⟩

theorem OMA.solution : OMA.R_oeis_a271620_R3.H1 := Ray.cover14
