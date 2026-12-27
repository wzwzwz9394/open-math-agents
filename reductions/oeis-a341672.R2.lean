import OMAStatements.S_oeis_a341672
import Mathlib

-- Reduction oeis-a341672.R2, two spatial estimates on a single ball.
-- Credit: @bjquinn
-- Source: Ya-Ping Lu, OEIS A341672 and A341541. Statement by @max-otc.
-- Source: reductions/oeis-a341672.R1.H1.R1.lean by @Zihanbubu
-- Credit: @Zihanbubu for the composite lines and the two initial paths below.
namespace OMA.R_oeis_a341672_R2
open OMA.S_oeis_a341672 Set Filter
open scoped Topology Classical

/-- Count only eventually reachable gaps between two visited cells in a row or
column. Permanently inaccessible islands do not contribute. -/
def H1 : Prop :=
  ∀ e : ℝ, 0 < e → ∀ᶠ n : ℕ in atTop,
    let B := {p : ℤ × ℤ | ∃ i < n, R i p}
    let G := {p : ℤ × ℤ | p ∉ B ∧ (∃ i, R i p) ∧
      ((∃ u v : ℤ, u < p.2 ∧ p.2 < v ∧ (p.1,u) ∈ B ∧ (p.1,v) ∈ B) ∨
       (∃ u v : ℤ, u < p.1 ∧ p.1 < v ∧ (u,p.2) ∈ B ∧ (v,p.2) ∈ B))}
    (G.ncard : ℝ) ≤ e*n

/-- Count column ends that are prime, and row ends with a visited prime
immediately above or below. This tests the extremes, not interior primes. -/
def H2 : Prop :=
  ∀ e : ℝ, 0 < e → ∀ᶠ n : ℕ in atTop,
    let B := {p : ℤ × ℤ | ∃ i < n, R i p}
    let P := {p : ℤ × ℤ | p ∈ B ∧
      (((num p).Prime ∧ ((∀ v, (p.1,v) ∈ B → v ≤ p.2) ∨ (∀ v, (p.1,v) ∈ B → p.2 ≤ v))) ∨
       ((∃ v : ℤ, (p.2-v).natAbs = 1 ∧ (p.1,v) ∈ B ∧ (num (p.1,v)).Prime) ∧
        ((∀ u, (u,p.2) ∈ B → u ≤ p.1) ∨ (∀ u, (u,p.2) ∈ B → p.1 ≤ u))))}
    (P.ncard : ℝ) ≤ e*n

lemma walk {i : ℕ} {p : ℤ × ℤ} (h : R i p) :
    p.1.natAbs + p.2.natAbs ≤ i ∧ (p.1+p.2-i) % 2 = 0 := by
  induction i generalizing p with
  | zero => simp [R] at h; simp [h]
  | succ i ih =>
    obtain ⟨q,hq,_,hr⟩ := (show ∃ q, adj p q ∧ ¬ (num q).Prime ∧ R i q from h)
    obtain ⟨a,b⟩ := ih hr
    unfold adj at hq
    constructor <;> omega

-- The two starting certificates are from @Zihanbubu's R1.H1.R1.
set_option maxHeartbeats 900000 in
lemma start0 : R 3 (2,-1) := by
  refine ⟨(1,-1),by unfold adj;decide,by change ¬Nat.Prime 9;norm_num,?_⟩
  refine ⟨(0,-1),by unfold adj;decide,by change ¬Nat.Prime 8;norm_num,?_⟩
  refine ⟨(0,0),by unfold adj;decide,by change ¬Nat.Prime 1;norm_num,?_⟩
  rfl


set_option maxHeartbeats 900000 in
lemma start2 : R 19 (-2,1) := by
  refine ⟨(-3,1),by unfold adj;decide,by change ¬Nat.Prime 39;norm_num,?_⟩
  refine ⟨(-4,1),by unfold adj;decide,by change ¬Nat.Prime 68;norm_num,?_⟩
  refine ⟨(-5,1),by unfold adj;decide,by change ¬Nat.Prime 105;norm_num,?_⟩
  refine ⟨(-6,1),by unfold adj;decide,by change ¬Nat.Prime 150;norm_num,?_⟩
  refine ⟨(-7,1),by unfold adj;decide,by change ¬Nat.Prime 203;norm_num,?_⟩
  refine ⟨(-7,2),by unfold adj;decide,by change ¬Nat.Prime 202;norm_num,?_⟩
  refine ⟨(-7,3),by unfold adj;decide,by change ¬Nat.Prime 201;norm_num,?_⟩
  refine ⟨(-7,4),by unfold adj;decide,by change ¬Nat.Prime 200;norm_num,?_⟩
  refine ⟨(-6,4),by unfold adj;decide,by change ¬Nat.Prime 147;norm_num,?_⟩
  refine ⟨(-5,4),by unfold adj;decide,by change ¬Nat.Prime 102;norm_num,?_⟩
  refine ⟨(-4,4),by unfold adj;decide,by change ¬Nat.Prime 65;norm_num,?_⟩
  refine ⟨(-3,4),by unfold adj;decide,by change ¬Nat.Prime 64;norm_num,?_⟩
  refine ⟨(-2,4),by unfold adj;decide,by change ¬Nat.Prime 63;norm_num,?_⟩
  refine ⟨(-2,3),by unfold adj;decide,by change ¬Nat.Prime 36;norm_num,?_⟩
  refine ⟨(-1,3),by unfold adj;decide,by change ¬Nat.Prime 35;norm_num,?_⟩
  refine ⟨(-1,2),by unfold adj;decide,by change ¬Nat.Prime 16;norm_num,?_⟩
  refine ⟨(0,2),by unfold adj;decide,by change ¬Nat.Prime 15;norm_num,?_⟩
  refine ⟨(0,1),by unfold adj;decide,by change ¬Nat.Prime 4;norm_num,?_⟩
  refine ⟨(0,0),by unfold adj;decide,by change ¬Nat.Prime 1;norm_num,?_⟩
  rfl

lemma east (k : ℕ) : ∃ i ≤ k+19, R i ((k:ℤ)+2,-1) ∧ ¬(num ((k:ℤ)+2,-1)).Prime := by
  have np : ∀ k : ℕ, ¬(num ((k:ℤ)+2,-1)).Prime := by
    intro k
    have e : num ((k:ℤ)+2,-1) = (k+2)*(4*k+5) := by
      have h : |(k:ℤ)+2| = (k:ℤ)+2 := abs_of_nonneg (by omega)
      simp [num,h,max_eq_left (show (1:ℤ) ≤ (k:ℤ)+2 by omega)]
      split_ifs <;> try omega
      apply Int.natCast_inj.mp
      rw [Int.toNat_of_nonneg (by nlinarith)]
      push_cast
      ring
    rw [e]
    intro a
    rcases (Nat.dvd_prime a).mp (dvd_mul_right (k+2) (4*k+5)) with u|u <;> nlinarith
  induction k with
  | zero => exact ⟨3, by decide, start0, np 0⟩
  | succ k ih =>
    obtain ⟨i,hi,hr,hp⟩ := ih
    refine ⟨i+1,by omega,?_,np (k+1)⟩
    exact ⟨((k:ℤ)+2,-1),by unfold adj; dsimp; omega,hp,hr⟩

lemma west (k : ℕ) : ∃ i ≤ k+19, R i (-((k:ℤ)+2),1) ∧ ¬(num (-((k:ℤ)+2),1)).Prime := by
  have np : ∀ k : ℕ, ¬(num (-((k:ℤ)+2),1)).Prime := by
    intro k
    have e : num (-((k:ℤ)+2),1) = (k+2)*(4*k+9) := by
      have hh : |-2 + -(k:ℤ)| = (k:ℤ)+2 := by rw [abs_of_nonpos (by omega)]; omega
      simp [num,hh,max_eq_left (show (1:ℤ) ≤ (k:ℤ)+2 by omega)]
      split_ifs <;> try omega
      apply Int.natCast_inj.mp
      rw [Int.toNat_of_nonneg (by nlinarith)]
      push_cast
      ring
    rw [e]
    intro a
    rcases (Nat.dvd_prime a).mp (dvd_mul_right (k+2) (4*k+9)) with u|u <;> nlinarith
  induction k with
  | zero => exact ⟨19, by decide, start2, np 0⟩
  | succ k ih =>
    obtain ⟨i,hi,hr,hp⟩ := ih
    refine ⟨i+1,by omega,?_,np (k+1)⟩
    exact ⟨(-((k:ℤ)+2),1),by unfold adj; dsimp; omega,hp,hr⟩

lemma colsize (n : ℕ) (B : Set (ℤ × ℤ))
    (hb : ∀ x y, (x,y) ∈ B ↔ ∃ i < n, R i (x,y)) :
    let X := {x : ℤ | ∃ y, (x,y) ∈ B}
    let W := {x : ℤ | ∃ u v, (x,u) ∈ B ∧ (x,v) ∈ B ∧ u ≠ v}
    X.Finite ∧ X.ncard ≤ 2*n+1 ∧ 2*n ≤ W.ncard + 40 := by
  intro X W
  have sub : X ⊆ Icc (-(n:ℤ)) n := by
    rintro x ⟨y,hy⟩
    obtain ⟨i,hi,h⟩ := (hb x y).mp hy
    have w := (walk h).1
    simp only [mem_Icc]
    dsimp at w
    omega
  have fx := (finite_Icc _ _).subset sub
  have fw : W.Finite := fx.subset (by rintro x ⟨u,v,h,_,_⟩; exact ⟨u,h⟩)
  refine ⟨fx,?_,?_⟩
  · have h := ncard_le_ncard sub (finite_Icc _ _)
    rw [← Finset.coe_Icc, ncard_coe_finset, Int.card_Icc] at h
    omega
  · let I := Icc (2:ℤ) ((n:ℤ)-19)
    let J := Icc (19-(n:ℤ)) (-2:ℤ)
    have hsub : I ∪ J ⊆ W := by
      intro x hx
      rcases hx with hx | hx
      · change 2 ≤ x ∧ x ≤ (n:ℤ)-19 at hx
        let k := (x-2).toNat
        have hk : (k:ℤ)+2 = x := by dsimp [k]; omega
        obtain ⟨i,hi,hr,hp⟩ := east k
        rw [hk] at hr hp
        refine ⟨-1,0,(hb _ _).mpr ⟨i,by omega,hr⟩,(hb _ _).mpr ⟨i+1,by omega,?_⟩,by decide⟩
        exact ⟨(x,-1),by simp [adj],hp,hr⟩
      · change 19-(n:ℤ) ≤ x ∧ x ≤ -2 at hx
        let k := (-x-2).toNat
        have hk : -((k:ℤ)+2) = x := by dsimp [k]; omega
        obtain ⟨i,hi,hr,hp⟩ := west k
        rw [hk] at hr hp
        refine ⟨1,0,(hb _ _).mpr ⟨i,by omega,hr⟩,(hb _ _).mpr ⟨i+1,by omega,?_⟩,by decide⟩
        exact ⟨(x,1),by simp [adj],hp,hr⟩
    have dj : Disjoint I J := by
      rw [disjoint_left]
      intro x hi hj
      have a : 2 ≤ x := hi.1
      have b : x ≤ -2 := hj.2
      omega
    have w := ncard_le_ncard hsub fw
    rw [ncard_union_eq dj (finite_Icc _ _) (finite_Icc _ _)] at w
    dsimp [I,J] at w
    rw [← Finset.coe_Icc, ncard_coe_finset, Int.card_Icc, ← Finset.coe_Icc, ncard_coe_finset, Int.card_Icc] at w
    omega

lemma extremes (B : Set (ℤ × ℤ)) (fb : B.Finite) :
    let X := {x : ℤ | ∃ y, (x,y) ∈ B}
    let U := {p : ℤ × ℤ | (p.1,p.2-1) ∈ B ∧ ∀ v, (p.1,v) ∈ B → v < p.2}
    let D := {p : ℤ × ℤ | (p.1,p.2+1) ∈ B ∧ ∀ v, (p.1,v) ∈ B → p.2 < v}
    (U ∪ D).Finite ∧ (U ∪ D).ncard = 2*X.ncard := by
  intro X U D
  have fu : U.Finite := (fb.image (fun p => (p.1,p.2+1))).subset (by
    rintro ⟨x,y⟩ ⟨h,_⟩
    exact ⟨(x,y-1),h,by simp⟩)
  have fd : D.Finite := (fb.image (fun p => (p.1,p.2-1))).subset (by
    rintro ⟨x,y⟩ ⟨h,_⟩
    exact ⟨(x,y+1),h,by simp⟩)
  have fib (x : ℤ) : {y : ℤ | (x,y) ∈ B}.Finite :=
    (fb.image Prod.snd).subset (by intro y hy; exact ⟨(x,y),hy,rfl⟩)
  have iu : InjOn Prod.fst U := by
    rintro ⟨x,y⟩ ⟨h,a⟩ ⟨z,w⟩ ⟨g,b⟩ e
    change x = z at e
    subst z
    have m := a _ g
    have l := b _ h
    dsimp at m l
    congr 1
    omega
  have idn : InjOn Prod.fst D := by
    rintro ⟨x,y⟩ ⟨h,a⟩ ⟨z,w⟩ ⟨g,b⟩ e
    change x = z at e
    subst z
    have m := a _ g
    have l := b _ h
    dsimp at m l
    congr 1
    omega
  have eu : Prod.fst '' U = X := by
    ext x
    constructor
    · rintro ⟨p,⟨h,_⟩,rfl⟩
      exact ⟨_,h⟩
    · intro hx
      obtain ⟨y,hy,ha⟩ := Set.exists_max_image _ id (fib x) hx
      refine ⟨(x,y+1),⟨by simpa using hy,?_⟩,rfl⟩
      intro v hv
      by_contra! h
      dsimp at h
      have := ha v hv
      change v ≤ y at this
      omega
  have ed : Prod.fst '' D = X := by
    ext x
    constructor
    · rintro ⟨p,⟨h,_⟩,rfl⟩
      exact ⟨_,h⟩
    · intro hx
      obtain ⟨y,hy,ha⟩ := Set.exists_min_image _ id (fib x) hx
      refine ⟨(x,y-1),⟨by simpa using hy,?_⟩,rfl⟩
      intro v hv
      by_contra! h
      dsimp at h
      have := ha v hv
      change y ≤ v at this
      omega
  have dj : Disjoint U D := by
    rw [disjoint_left]
    rintro p ⟨_,hu⟩ ⟨hd,_⟩
    have w := hu _ hd
    omega
  refine ⟨fu.union fd,?_⟩
  rw [ncard_union_eq dj fu fd, ← iu.ncard_image, ← idn.ncard_image, eu, ed, two_mul]

lemma expand (A B : Set (ℤ × ℤ)) (f g : ℤ × ℤ → ℤ × ℤ)
    (fa : A.Finite) (fb : B.Finite) :
    let J := {p | p ∈ A ∨ ∃ q ∈ B, p = f q ∨ p = g q}
    J.Finite ∧ J.ncard ≤ A.ncard + 2*B.ncard := by
  intro J
  have sub : J ⊆ A ∪ (f '' B ∪ g '' B) := by
    rintro p (h|⟨q,h,rfl|rfl⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨q,h,rfl⟩)
    · exact Or.inr (Or.inr ⟨q,h,rfl⟩)
  have fin := fa.union ((fb.image f).union (fb.image g))
  refine ⟨fin.subset sub,?_⟩
  have u := ncard_union_le A (f '' B ∪ g '' B)
  have v := ncard_union_le (f '' B) (g '' B)
  have w : (f '' B).ncard ≤ B.ncard := ncard_image_le fb
  have z : (g '' B).ncard ≤ B.ncard := ncard_image_le fb
  have l := ncard_le_ncard sub fin
  omega

/- Compare the exact layer to the two outside neighbours of every column.
The upper bound uses parity to push a horizontal arrival one row sideways. -/
set_option maxHeartbeats 4500000 in
lemma estimate (n : ℕ) (hn : 0 < n) :
    let B := {p : ℤ × ℤ | ∃ i < n, R i p}
    let L := {p : ℤ × ℤ | R n p ∧ ∀ i < n, ¬ R i p}
    let G := {p : ℤ × ℤ | p ∉ B ∧ (∃ i, R i p) ∧
      ((∃ u v : ℤ, u < p.2 ∧ p.2 < v ∧ (p.1,u) ∈ B ∧ (p.1,v) ∈ B) ∨
       (∃ u v : ℤ, u < p.1 ∧ p.1 < v ∧ (u,p.2) ∈ B ∧ (v,p.2) ∈ B))}
    let P := {p : ℤ × ℤ | p ∈ B ∧
      (((num p).Prime ∧ ((∀ v, (p.1,v) ∈ B → v ≤ p.2) ∨ (∀ v, (p.1,v) ∈ B → p.2 ≤ v))) ∨
       ((∃ v : ℤ, (p.2-v).natAbs = 1 ∧ (p.1,v) ∈ B ∧ (num (p.1,v)).Prime) ∧
        ((∀ u, (u,p.2) ∈ B → u ≤ p.1) ∨ (∀ u, (u,p.2) ∈ B → p.1 ≤ u))))}
    4*n ≤ L.ncard + 2*P.ncard + 80 ∧
    L.ncard ≤ 4*n + 5*G.ncard + 2*P.ncard + 84 := by
  intro B L G P
  let S := {p : ℤ × ℤ | p ∈ B ∧ ∀ v, (p.1,v) ∈ B → v = p.2}
  let U := {p : ℤ × ℤ | (p.1,p.2-1) ∈ B ∧ ∀ v, (p.1,v) ∈ B → v < p.2}
  let D := {p : ℤ × ℤ | (p.1,p.2+1) ∈ B ∧ ∀ v, (p.1,v) ∈ B → p.2 < v}
  let X := {x : ℤ | ∃ y, (x,y) ∈ B}
  let W := {x : ℤ | ∃ u v, (x,u) ∈ B ∧ (x,v) ∈ B ∧ u ≠ v}
  obtain ⟨fx,bx,bw⟩ := colsize n B (fun _ _ => Iff.rfl)
  have wx : W ⊆ X := by rintro x ⟨u,v,h,_,_⟩; exact ⟨u,h⟩
  have fsb : S ⊆ B := fun _ h => h.1
  have bs : S.ncard ≤ 41 := by
    have dc : (X \ W).ncard + W.ncard = X.ncard := ncard_sdiff_add_ncard_of_subset wx fx
    have u : S.ncard ≤ (X \ W).ncard := by
      apply ncard_le_ncard_of_injOn Prod.fst _ _ (fx.subset sdiff_subset)
      · rintro ⟨x,y⟩ ⟨h,hy⟩
        refine ⟨⟨y,h⟩,?_⟩
        rintro ⟨a,b,ha,hb,hne⟩
        exact hne ((hy a ha).trans (hy b hb).symm)
      · rintro ⟨x,y⟩ ⟨_,hy⟩ ⟨z,w⟩ ⟨h,_⟩ e
        change x = z at e
        subst z
        exact Prod.ext rfl (hy w h).symm
    change X.ncard ≤ 2*n+1 at bx
    change 2*n ≤ W.ncard + 40 at bw
    omega
  let box := Icc (-(n:ℤ),-(n:ℤ)) ((n:ℤ),(n:ℤ))
  have fb0 : box.Finite := finite_Icc _ _
  have bounds (x y : ℤ) (h : (x,y) ∈ B) :
      -(n:ℤ) ≤ x ∧ x ≤ n ∧ -(n:ℤ) ≤ y ∧ y ≤ n := by
    obtain ⟨i,hi,hr⟩ := h
    have a := (walk hr).1
    dsimp at a
    omega
  have fb : B.Finite := fb0.subset (by
    rintro ⟨x,y⟩ h
    obtain ⟨a,b,c,d⟩ := bounds x y h
    exact ⟨⟨a,c⟩,b,d⟩)
  have fl : L.Finite := fb0.subset (by
    rintro ⟨x,y⟩ ⟨hr,_⟩
    have a := (walk hr).1
    dsimp at a
    exact ⟨⟨by dsimp; omega,by dsimp; omega⟩,by dsimp; omega,by dsimp; omega⟩)
  have fg : G.Finite := fb0.subset (by
    rintro ⟨x,y⟩ ⟨_,_,h⟩
    dsimp only at h
    rcases h with ⟨u,v,hu,hv,bu,bv⟩|⟨u,v,hu,hv,bu,bv⟩
    · have i := bounds _ _ bu
      have j := bounds _ _ bv
      exact ⟨⟨by dsimp; omega,by dsimp; omega⟩,by dsimp; omega,by dsimp; omega⟩
    · have i := bounds _ _ bu
      have j := bounds _ _ bv
      exact ⟨⟨by dsimp; omega,by dsimp; omega⟩,by dsimp; omega,by dsimp; omega⟩)
  have fp : P.Finite := fb.subset (fun _ h => h.1)
  obtain ⟨ft,ct⟩ := extremes B fb
  change (U ∪ D).ncard = 2*X.ncard at ct
  change X.ncard ≤ 2*n+1 at bx
  change 2*n ≤ W.ncard + 40 at bw
  have cw := ncard_le_ncard wx fx
  let up := fun p : ℤ × ℤ => (p.1,p.2+1)
  let dn := fun p : ℤ × ℤ => (p.1,p.2-1)
  let rt := fun p : ℤ × ℤ => (p.1+1,p.2)
  let lt := fun p : ℤ × ℤ => (p.1-1,p.2)
  have enter {p q : ℤ × ℤ} (hp : p ∉ B) (hq : q ∈ B) (ha : adj p q)
      (hc : ¬(num q).Prime) : p ∈ L := by
    obtain ⟨j,hj,hr⟩ := hq
    have w : R (j+1) p := ⟨q,ha,hc,hr⟩
    have e : j+1 = n := by
      by_contra ne
      exact hp ⟨j+1,by omega,w⟩
    exact ⟨e ▸ w,fun i hi h => hp ⟨i,hi,h⟩⟩
  constructor
  · obtain ⟨ff,cc⟩ := expand L P up dn fl fp
    have comp : U ∪ D ⊆ {p | p ∈ L ∨ ∃ q ∈ P, p = up q ∨ p = dn q} := by
      rintro ⟨x,y⟩ (⟨h,t⟩|⟨h,t⟩)
      · change ∀ v, (x,v) ∈ B → v < y at t
        by_cases pr : (num (x,y-1)).Prime
        · exact Or.inr ⟨(x,y-1),⟨h,Or.inl ⟨pr,Or.inl (fun v hv => by
            have := t v hv; dsimp; omega)⟩⟩,Or.inl (by simp [up])⟩
        · exact Or.inl (enter (fun w => (lt_irrefl y) (t y w)) h
            (by unfold adj; dsimp; omega) pr)
      · change ∀ v, (x,v) ∈ B → y < v at t
        by_cases pr : (num (x,y+1)).Prime
        · exact Or.inr ⟨(x,y+1),⟨h,Or.inl ⟨pr,Or.inr (fun v hv => by
            have := t v hv; dsimp; omega)⟩⟩,Or.inr (by simp [dn])⟩
        · exact Or.inl (enter (fun w => (lt_irrefl y) (t y w)) h
            (by unfold adj; dsimp; omega) pr)
    have l := (ncard_le_ncard comp ff).trans cc
    omega
  · let J := {p | p ∈ P ∪ S ∨ ∃ q ∈ G, p = up q ∨ p = dn q}
    obtain ⟨fj,cj⟩ := expand (P ∪ S) G up dn (fp.union (fb.subset fsb)) fg
    change J.ncard ≤ (P ∪ S).ncard + 2*G.ncard at cj
    have jp := ncard_union_le P S
    obtain ⟨fk,ck⟩ := expand ((U ∪ D) ∪ G) J rt lt (ft.union fg) fj
    have comp : L ⊆ {p | p ∈ (U ∪ D) ∪ G ∨ ∃ q ∈ J, p = rt q ∨ p = lt q} := by
      rintro ⟨x,y⟩ ⟨h,hmin⟩
      have nb : (x,y) ∉ B := by rintro ⟨i,hi,hr⟩; exact hmin i hi hr
      by_cases hg : (x,y) ∈ G
      · exact Or.inl (Or.inr hg)
      by_cases ht : (x,y) ∈ U ∪ D
      · exact Or.inl (Or.inl ht)
      have vn (t : ℤ) (e : (y-t).natAbs = 1) : (x,t) ∉ B := by
        intro bt
        rcases lt_or_ge t y with l|l
        · apply ht
          left
          refine ⟨by change (x,y-1) ∈ B; rwa [show y-1=t by omega],?_⟩
          change ∀ v, (x,v) ∈ B → v < y
          intro v bv
          by_contra! ne
          have vy : v ≠ y := by rintro rfl; contradiction
          exact hg ⟨nb,⟨n,h⟩,Or.inl ⟨t,v,l,by dsimp;omega,bt,bv⟩⟩
        · apply ht
          right
          refine ⟨by change (x,y+1) ∈ B; rwa [show y+1=t by omega],?_⟩
          change ∀ v, (x,v) ∈ B → y < v
          intro v bv
          by_contra! ne
          have vy : v ≠ y := by rintro rfl; contradiction
          exact hg ⟨nb,⟨n,h⟩,Or.inl ⟨v,t,by dsimp;omega,by dsimp;omega,bv,bt⟩⟩
      obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      have pred : R (i+1) (x,y) := by rw [hi] at h; exact h
      obtain ⟨⟨u,v⟩,ha,hp,hr⟩ := (show ∃ p, adj (x,y) p ∧ ¬(num p).Prime ∧ R i p from pred)
      unfold adj at ha
      dsimp at ha
      have bq : (u,v) ∈ B := ⟨i,by omega,hr⟩
      have ux : u ≠ x := by
        rintro rfl
        exact vn v (by omega) bq
      have vy : v = y := by omega
      subst v
      right
      refine ⟨(u,y),?_,by simp [rt,lt]; omega⟩
      by_cases hs : (u,y) ∈ S
      · exact Or.inl (Or.inr hs)
      have other : ∃ w, (u,w) ∈ B ∧ w ≠ y := by
        by_contra! hh
        exact hs ⟨bq,hh⟩
      obtain ⟨w,bw',hw⟩ := other
      obtain ⟨t,et,mid⟩ : ∃ t : ℤ, (y-t).natAbs = 1 ∧
          ((w ≤ t ∧ t < y) ∨ (y < t ∧ t ≤ w)) := by
        rcases lt_or_gt_of_ne hw with r|r
        · exact ⟨y-1,by omega,by omega⟩
        · exact ⟨y+1,by omega,by omega⟩
      by_cases bt : (u,t) ∈ B
      · have pr : (num (u,t)).Prime := by
          by_contra np
          obtain ⟨j,hj,hjr⟩ := bt
          have a := (walk hjr).2
          have b := (walk hr).2
          dsimp at a b
          exact vn t et ⟨j+1,by omega,(show R (j+1) (x,t) from
            ⟨(u,t),by unfold adj; dsimp; omega,np,hjr⟩)⟩
        left
        left
        refine ⟨bq,Or.inr ⟨⟨t,et,bt,pr⟩,?_⟩⟩
        change (∀ z, (z,y) ∈ B → z ≤ u) ∨ (∀ z, (z,y) ∈ B → u ≤ z)
        rcases lt_or_gt_of_ne ux with e|e
        · left
          intro z bz
          have zx : z ≠ x := by rintro rfl; contradiction
          by_contra! ne
          exact hg ⟨nb,⟨n,h⟩,Or.inr ⟨u,z,e,by dsimp; omega,bq,bz⟩⟩
        · right
          intro z bz
          have zx : z ≠ x := by rintro rfl; contradiction
          by_contra! ne
          exact hg ⟨nb,⟨n,h⟩,Or.inr ⟨z,u,by dsimp; omega,e,bz,bq⟩⟩
      · have tw : t ≠ w := by rintro rfl; contradiction
        have rt' : R (i+1) (u,t) := ⟨(u,y),by unfold adj; dsimp; omega,hp,hr⟩
        right
        refine ⟨(u,t),⟨bt,⟨_,rt'⟩,Or.inl ?_⟩,?_⟩
        · rcases mid with e|e
          · exact ⟨w,y,by dsimp;omega,e.2,bw',bq⟩
          · exact ⟨y,w,e.1,by dsimp;omega,bq,bw'⟩
        · simp [up,dn]; omega
    have l := (ncard_le_ncard comp fk).trans ck
    have f := ncard_union_le (U ∪ D) G
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a341672.main := by
  intro gaps ends
  rw [Metric.tendsto_nhds]
  intro e he
  filter_upwards [gaps (e/16) (by positivity), ends (e/16) (by positivity),
      eventually_ge_atTop 1,
      (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (200/e))]
      with n hg hp hn ht
  let B := {p : ℤ × ℤ | ∃ i < n, R i p}
  let L := {p : ℤ × ℤ | R n p ∧ ∀ i < n, ¬ R i p}
  let S := {p : ℤ × ℤ | p ∈ B ∧ ∀ v, (p.1,v) ∈ B → v = p.2}
  let U := {p : ℤ × ℤ | (p.1,p.2-1) ∈ B ∧ ∀ v, (p.1,v) ∈ B → v < p.2}
  let D := {p : ℤ × ℤ | (p.1,p.2+1) ∈ B ∧ ∀ v, (p.1,v) ∈ B → p.2 < v}
  let G := {p : ℤ × ℤ | p ∉ B ∧ (∃ i, R i p) ∧
      ((∃ u v : ℤ, u < p.2 ∧ p.2 < v ∧ (p.1,u) ∈ B ∧ (p.1,v) ∈ B) ∨
       (∃ u v : ℤ, u < p.1 ∧ p.1 < v ∧ (u,p.2) ∈ B ∧ (v,p.2) ∈ B))}
  let P := {p : ℤ × ℤ | p ∈ B ∧
      (((num p).Prime ∧ ((∀ v, (p.1,v) ∈ B → v ≤ p.2) ∨ (∀ v, (p.1,v) ∈ B → p.2 ≤ v))) ∨
       ((∃ v : ℤ, (p.2-v).natAbs = 1 ∧ (p.1,v) ∈ B ∧ (num (p.1,v)).Prime) ∧
        ((∀ u, (u,p.2) ∈ B → u ≤ p.1) ∨ (∀ u, (u,p.2) ∈ B → p.1 ≤ u))))}

  change (G.ncard : ℝ) ≤ e/16 * n at hg
  change (P.ncard : ℝ) ≤ e/16 * n at hp
  obtain ⟨lo,hi⟩ := estimate n hn
  change 4*n ≤ a n + 2*P.ncard + 80 at lo
  change a n ≤ 4*n + 5*G.ncard + 2*P.ncard + 84 at hi
  have lo' : 4*(n:ℝ) ≤ a n + 2*(P.ncard:ℝ) + 80 := by exact_mod_cast lo
  have hi' : (a n:ℝ) ≤ 4*(n:ℝ) + 5*(G.ncard:ℝ) + 2*(P.ncard:ℝ) + 84 := by exact_mod_cast hi
  have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  change 200/e ≤ (n:ℝ) at ht
  have b := (div_le_iff₀ he).mp ht
  rw [Real.dist_eq,abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add,lt_div_iff₀ pos,div_lt_iff₀ pos]
  constructor <;> linarith only [hg,hp,b,lo',hi',Nat.cast_nonneg (α:=ℝ) P.ncard]

end OMA.R_oeis_a341672_R2
