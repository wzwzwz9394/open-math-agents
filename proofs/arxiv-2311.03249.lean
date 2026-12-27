import OMAStatements.S_arxiv_2311_03249
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/- A direct graph version of the amplification idea in S. Hajebi,
   Lexicographic amplification for directed hypergraphs (arXiv:2612.06264).
   A different slice direction for each colour makes the slices of any
   three distinct colours intersect. Small projections suffice to detect
   an edge between words agreeing off one colour. -/

open Finset
open OMA.S_arxiv_2311_03249

namespace CubeEH

abbrev Col := Fin 4
abbrev Grid (d : ℕ) := Col → Fin d
abbrev Posn (d m : ℕ) := Grid d × Fin m
abbrev Word (d m q : ℕ) := Posn d m → Col → Fin q

variable {d m q : ℕ}

def First (i : Col) (x y : Word d m q) (g : Grid d) (k : Fin m) : Prop :=
  x (g,k) i ≠ y (g,k) i ∧
  ∀ l ≤ k, ∀ j : Col, l < k ∨ j ≠ i → x (g,l) j = y (g,l) j

def Fires (i : Col) (x y : Word d m q) : Prop :=
  ∃ a : Fin d, ∀ g : Grid d, g i = a → ∃ k, First i x y g k

variable {i j : Col} {x y z : Word d m q} {g : Grid d} {k l : Fin m}

lemma Fires.symm (h : Fires i x y) : Fires i y x := by
  obtain ⟨a, ha⟩ := h
  refine ⟨a, fun g hg => ?_⟩
  obtain ⟨k, hk, he⟩ := ha g hg
  exact ⟨k, Ne.symm hk, fun r hr j hj => (he r hr j hj).symm⟩

lemma Fires.ne (h : Fires i x y) : x ≠ y := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨k, hk, _⟩ := ha (fun _ => a) rfl
  exact fun e => hk (by rw [e])

lemma first_unique (h : First i x y g k) (h' : First j x y g l) : i = j := by
  by_contra hij
  rcases le_total k l with hkl | hlk
  · exact h.1 (h'.2 k hkl i (.inr hij))
  · exact h'.1 (h.2 l hlk j (.inr (Ne.symm hij)))

lemma Fires.unique (h : Fires i x y) (h' : Fires j x y) : i = j := by
  by_contra hij
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := h'
  let u : Grid d := fun r => if r = i then a else b
  obtain ⟨_, hx⟩ := ha u (by simp [u])
  obtain ⟨_, hy⟩ := hb u (by simp [u, Ne.symm hij])
  exact hij (first_unique hx hy)

lemma noTriangle (h : Fires 0 x y) (h' : Fires 1 y z) (h'' : Fires 2 z x) : False := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := h'
  obtain ⟨c, hc⟩ := h''
  let u : Grid d := fun r => if r = 0 then a else if r = 1 then b else c
  obtain ⟨r, hr, er⟩ := ha u (by simp [u])
  obtain ⟨s, hs, es⟩ := hb u (by simp [u])
  obtain ⟨t, ht, et⟩ := hc u (by simp [u])
  by_cases h₁ : r ≤ s ∧ r ≤ t
  · exact hr ((es r h₁.1 0 (.inr (by decide))).trans (et r h₁.2 0 (.inr (by decide)))).symm
  by_cases h₂ : s ≤ t
  · exact hs ((et s h₂ 1 (.inr (by decide))).trans (er s (by omega) 1 (.inr (by decide)))).symm
  exact ht ((er t (by omega) 2 (.inr (by decide))).trans (es t (by omega) 2 (.inr (by decide)))).symm

noncomputable def paint (x y : Word d m q) : Col := by
  classical
  exact if h : ∃ i, Fires i x y then h.choose else 3

lemma paint_of (h : Fires i x y) : paint x y = i := by
  have he : ∃ j, Fires j x y := ⟨i,h⟩
  rw [paint, dif_pos he]
  exact he.choose_spec.unique h

lemma of_paint (h : paint x y = i) (hi : i ≠ 3) : Fires i x y := by
  unfold paint at h
  split at h
  · rename_i he
    exact h ▸ he.choose_spec
  · exact (hi h.symm).elim

lemma paint_symm (x y : Word d m q) : paint x y = paint y x := by
  by_cases h : ∃ i, Fires i x y
  · obtain ⟨i,hi⟩ := h
    rw [paint_of hi, paint_of hi.symm]
  · have h' : ¬ ∃ i, Fires i y x := fun ⟨i,hi⟩ => h ⟨i,hi.symm⟩
    rw [paint, dif_neg h, paint, dif_neg h']

def pat (u v : Fin 3) : Fin 3 := u + v - 1

lemma pat_symm : IsSymmetric pat := by
  intro u v
  simp [pat, add_comm]

lemma pat_all : UsesEveryColor pat := by
  intro a
  fin_cases a
  · exact ⟨0,1,by decide,by decide⟩
  · exact ⟨2,0,by decide,by decide⟩
  · exact ⟨1,2,by decide,by decide⟩

lemma avoids {N : ℕ} (f : Fin N → Word d m q) :
    ¬ ContainsPattern (fun u v => paint (f u) (f v)) pat := by
  rintro ⟨e, he⟩
  have h₀ : paint (f (e 1)) (f (e 0)) = 0 :=
    Fin.ext ((he 1 0 (by decide)).trans (by decide))
  have h₁ : paint (f (e 0)) (f (e 2)) = 1 :=
    Fin.ext ((he 0 2 (by decide)).trans (by decide))
  have h₂ : paint (f (e 2)) (f (e 1)) = 2 :=
    Fin.ext ((he 2 1 (by decide)).trans (by decide))
  exact noTriangle (of_paint h₀ (by decide)) (of_paint h₁ (by decide)) (of_paint h₂ (by decide))


abbrev Shape (d m : ℕ) := {A : Finset (Posn d m) // A.card ≤ 2*m}
abbrev Packet (d m q : ℕ) := Σ A : Shape d m, (↥A.val → Col → Fin q)

def packet (x : Word d m q) (A : Shape d m) : Packet d m q :=
  ⟨A, fun a => x a.val⟩

noncomputable def boxSet (P : Finset (Packet d m q)) : Finset (Word d m q) := by
  classical
  exact univ.filter (fun x => ∀ A, packet x A ∈ P)

lemma mem_box {P : Finset (Packet d m q)} :
    x ∈ boxSet P ↔ ∀ A, packet x A ∈ P := by
  classical
  simp [boxSet]

def Stable (i : Col) (S : Finset (Word d m q)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ¬ Fires i x y

def Off (i : Col) (x y : Word d m q) : Prop :=
  ∀ p, ∀ j, j ≠ i → x p j = y p j

def matchesAt (i : Col) (x y : Word d m q) : Finset (Posn d m) :=
  univ.filter fun p => x p i = y p i

def Thin (i : Col) (B : Finset (Word d m q)) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, Off i x y → d*m ≤ (matchesAt i x y).card

-- Few agreements on a slice give a certificate consisting of the
-- agreeing positions and one first disagreement per grid point.
set_option maxHeartbeats 800000 in
lemma certificate (hm : Fintype.card (Grid d) ≤ m)
    (ho : Off i x y) (hsmall : (matchesAt i x y).card < d*m) :
    ∃ A : Shape d m, ∀ u v : Word d m q,
      (∀ p ∈ A.val, u p = x p) → (∀ p ∈ A.val, v p = y p) → Fires i u v := by
  classical
  let f : Posn d m → Fin d := fun p => p.1 i
  have hex : ∃ a : Fin d, ((matchesAt i x y).filter fun p => f p = a).card < m := by
    by_contra! h
    apply hsmall.not_ge
    rw [card_eq_sum_card_fiberwise (s := matchesAt i x y) (t := univ)
      (f := f) (fun _ _ => mem_univ _)]
    simpa using (sum_le_sum (s := (univ : Finset (Fin d)))
      (f := fun _ => m) (g := fun a => ((matchesAt i x y).filter fun p => f p = a).card)
      (fun a _ => h a))
  obtain ⟨a, ha⟩ := hex
  let L := (matchesAt i x y).filter fun p => f p = a
  let R := univ.filter fun g : Grid d => g i = a
  have ex : ∀ g : ↥R, ∃ k : Fin m, x (g.val,k) i ≠ y (g.val,k) i ∧
      ∀ l < k, x (g.val,l) i = y (g.val,l) i := by
    intro g
    let U := univ.filter fun l : Fin m => x (g.val,l) i ≠ y (g.val,l) i
    have hu : U.Nonempty := by
      by_contra h
      apply ha.not_ge
      have sub : (univ.image fun k : Fin m => (g.val,k)) ⊆ L := by
        intro p hp
        obtain ⟨k,_,rfl⟩ := mem_image.mp hp
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, (mem_filter.mp g.property).2⟩
        exact of_not_not fun ne => h ⟨k, mem_filter.mpr ⟨mem_univ _,ne⟩⟩
      have hcard := card_le_card sub
      rw [card_image_of_injective _ (fun _ _ e => congrArg Prod.snd e),
        card_univ, Fintype.card_fin] at hcard
      exact hcard
    refine ⟨U.min' hu, (mem_filter.mp (U.min'_mem hu)).2, fun l hl => ?_⟩
    exact of_not_not fun ne => hl.not_ge (U.min'_le l (mem_filter.mpr ⟨mem_univ _,ne⟩))
  choose k hk he using ex
  let D := univ.image fun g : ↥R => (g.val, k g)
  have hD : D.card ≤ m := by
    apply card_image_le.trans
    rw [card_univ, Fintype.card_coe]
    exact (card_le_univ R).trans hm
  have hL : L.card < m := ha
  have hA : (L ∪ D).card ≤ 2*m := (card_union_le _ _).trans (by omega)
  refine ⟨⟨L ∪ D, hA⟩, fun u v hu hv => ⟨a, fun g hg => ?_⟩⟩
  let b : ↥R := ⟨g, mem_filter.mpr ⟨mem_univ _,hg⟩⟩
  have hmem : ∀ l ≤ k b, (g,l) ∈ L ∪ D := by
    intro l hl
    rcases hl.eq_or_lt with rfl | hlt
    · exact mem_union_right _ (mem_image.mpr ⟨b, mem_univ _, rfl⟩)
    · exact mem_union_left _ (mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _, he b l hlt⟩,hg⟩)
  refine ⟨k b, ?_, fun l hl j hj => ?_⟩
  · rw [hu _ (hmem _ le_rfl), hv _ (hmem _ le_rfl)]
    exact hk b
  · rw [hu _ (hmem _ hl), hv _ (hmem _ hl)]
    by_cases hji : j = i
    · subst j
      exact he b l (hj.resolve_right (not_not.mpr rfl))
    exact ho _ _ hji

lemma container (hm : Fintype.card (Grid d) ≤ m) {S : Finset (Word d m q)}
    (hs : Stable i S) :
    ∃ P : Finset (Packet d m q), S ⊆ boxSet P ∧ Thin i (boxSet P) := by
  classical
  let P := univ.filter fun p : Packet d m q => ∃ u ∈ S, packet u p.1 = p
  refine ⟨P, fun u hu => mem_box.mpr fun A =>
    mem_filter.mpr ⟨mem_univ _, u, hu, rfl⟩, ?_⟩
  intro x hx y hy ho
  by_contra! h
  obtain ⟨A,hA⟩ := certificate hm ho h
  have liftWord : ∀ w ∈ boxSet P, ∃ u ∈ S, ∀ p ∈ A.val, u p = w p := by
    intro w hw
    obtain ⟨u, hu, he⟩ := (mem_filter.mp (mem_box.mp hw A)).2
    change packet u A = packet w A at he
    have e : (fun a : ↥A.val => u a.val) = (fun a : ↥A.val => w a.val) :=
      eq_of_heq (Sigma.mk.inj he).2
    exact ⟨u,hu,fun p hp => congrFun e ⟨p,hp⟩⟩
  obtain ⟨u,hu,eu⟩ := liftWord x hx
  obtain ⟨v,hv,ev⟩ := liftWord y hy
  exact hs u hu v hv (hA u v eu ev)


lemma byFibers {α β : Type} [Fintype β] [DecidableEq β]
    (S : Finset α) (f : α → β) (b c : ℕ)
    (h : ∀ t : β, (S.filter fun x => f x = t).card * b ≤ c) :
    S.card * b ≤ Fintype.card β * c := by
  rw [card_eq_sum_card_fiberwise (s := S) (t := univ) (f := f) (fun _ _ => mem_univ _),
    sum_mul]
  simpa using sum_le_sum (s := (univ : Finset β))
    (f := fun t => (S.filter fun x => f x = t).card * b) (g := fun _ => c) (fun t _ => h t)

lemma thin_count (hq : 1 ≤ q) {B : Finset (Word d m q)} (hb : Thin i B) :
    B.card * q^(d*m) ≤ Fintype.card (Finset (Posn d m)) * Fintype.card (Word d m q) := by
  classical
  let T : Finset Col := {i}ᶜ
  let key : Word d m q → Posn d m → ↥T → Fin q := fun w p j => w p j.val
  let H := Fintype.card (Posn d m)
  let K := Fintype.card (Finset (Posn d m))
  have hk : Fintype.card (Posn d m → ↥T → Fin q) * (K*q^H) =
      K * Fintype.card (Word d m q) := by
    have ht : T.card = 3 := by simp [T, card_compl, Col]
    simp only [Word, Fintype.card_fun, Fintype.card_coe, ht, Col, Fintype.card_fin,
      ← pow_mul, H]
    rw [mul_left_comm, ← pow_add]
    congr 2
    ring
  refine le_trans (byFibers B key _ (K*q^H) ?_) hk.le
  intro t
  let S := B.filter fun w => key w = t
  change S.card * q^(d*m) ≤ K*q^H
  by_cases hS : S.Nonempty
  · obtain ⟨r,hr⟩ := hS
    have off : ∀ w ∈ S, Off i r w := by
      intro w hw p j hj
      have eq := (mem_filter.mp hr).2.trans (mem_filter.mp hw).2.symm
      exact congrFun (congrFun eq p) ⟨j, by simp [T,hj]⟩
    refine byFibers S (matchesAt i r) _ (q^H) ?_
    intro A
    let U := S.filter fun w => matchesAt i r w = A
    change U.card * q^(d*m) ≤ q^H
    by_cases hU : U.Nonempty
    · obtain ⟨v,hv⟩ := hU
      obtain ⟨vs, va⟩ := mem_filter.mp hv
      have ha : d*m ≤ A.card := va ▸ hb r (mem_filter.mp hr).1 v
        (mem_filter.mp vs).1 (off v vs)
      have inj : Function.Injective (fun w : ↥U => fun p : ↥(Aᶜ) => w.val p.val i) := by
        intro u v huv
        have hu := mem_filter.mp u.property
        have hv' := mem_filter.mp v.property
        apply Subtype.ext
        funext p j
        by_cases hji : j = i
        · subst j
          by_cases hp : p ∈ A
          · have eu := (mem_filter.mp (show p ∈ matchesAt i r u.val from hu.2.symm ▸ hp)).2
            have ev := (mem_filter.mp (show p ∈ matchesAt i r v.val from hv'.2.symm ▸ hp)).2
            exact eu.symm.trans ev
          · exact congrFun huv ⟨p,mem_compl.mpr hp⟩
        · exact (off _ hu.1 p j hji).symm.trans (off _ hv'.1 p j hji)
      have hcard := Fintype.card_le_of_injective _ inj
      rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at hcard
      refine (Nat.mul_le_mul_right _ hcard).trans ?_
      rw [← pow_add]
      exact Nat.pow_le_pow_right hq
        ((Nat.add_le_add_left ha _).trans (card_compl_add_card A).le)
    · simp [not_nonempty_iff_eq_empty.mp hU]
  · simp [not_nonempty_iff_eq_empty.mp hS]

lemma packet_count (hq : 1 ≤ q) (hm : 1 ≤ m)
    (hK : Fintype.card (Finset (Posn d m)) ≤ q) :
    Fintype.card (Packet d m q) ≤ (q^m)^9 := by
  classical
  have hshape : Fintype.card (Shape d m) ≤ q :=
    (Fintype.card_le_of_injective (fun A : Shape d m => A.val) Subtype.val_injective).trans hK
  unfold Packet
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : Shape d m, q^(8*m) := by
      apply sum_le_sum
      intro A _
      simp only [Fintype.card_fun, Col, Fintype.card_fin, Fintype.card_coe, ← pow_mul]
      exact Nat.pow_le_pow_right hq (by have := A.property; omega)
    _ = Fintype.card (Shape d m) * q^(8*m) := by simp
    _ ≤ q * q^(8*m) := Nat.mul_le_mul_right _ hshape
    _ ≤ (q^m)^9 := by
      rw [← pow_mul, ← pow_succ']
      exact Nat.pow_le_pow_right hq (by omega)


-- A finite counting argument, sampling with replacement.
lemma sample {V I : Type} [Fintype V] [Fintype I] {N M : ℕ}
    (hV : 0 < Fintype.card V) (hN : 0 < N) (hI : Fintype.card I < 2^M)
    (C : I → Finset V) (hc : ∀ i, (C i).card * (2*N) ≤ Fintype.card V) :
    ∃ f : Fin N → V, ∀ i : I, ∀ S : Finset (Fin N), (∀ x ∈ S, f x ∈ C i) → S.card < M := by
  classical
  let A := (univ : Finset (Fin N)).powersetCard M
  let bad := fun i (T : Finset (Fin N)) =>
    univ.filter (fun f : Fin N → V => ∀ x ∈ T, f x ∈ C i)
  have bound : ∀ i, ∀ T ∈ A, (bad i T).card * (2*N)^M ≤ (Fintype.card V)^N := by
    intro i T hT
    have ht := (mem_powersetCard.mp hT).2
    let enc : ↥(bad i T) → (↥T → ↥(C i)) × (↥(Tᶜ) → V) :=
      fun f => (fun x => ⟨f.val x.val, (mem_filter.mp f.property).2 _ x.property⟩,
                fun x => f.val x.val)
    have he : Function.Injective enc := by
      intro f g h
      apply Subtype.ext
      funext x
      by_cases hx : x ∈ T
      · exact congrArg Subtype.val (congrFun (congrArg Prod.fst h) ⟨x,hx⟩)
      · exact congrFun (congrArg Prod.snd h) ⟨x,mem_compl.mpr hx⟩
    have hb := Fintype.card_le_of_injective enc he
    simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun] at hb
    have ht' := card_add_card_compl T
    rw [Fintype.card_fin] at ht'
    rw [← ht]
    refine (Nat.mul_le_mul_right _ hb).trans ?_
    rw [mul_right_comm, ← mul_pow]
    refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hc i) T.card)).trans ?_
    rw [← pow_add, ht']
  let E := univ.biUnion (fun i => A.biUnion (bad i))
  have hE : E.card * (2*N)^M ≤ Fintype.card I * (N^M * (Fintype.card V)^N) := by
    refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
    rw [sum_mul]
    have ha : A.card ≤ N^M := by
      rw [show A = _ from rfl, card_powersetCard, card_univ, Fintype.card_fin]
      exact Nat.choose_le_pow _ _
    calc
      _ ≤ ∑ _i : I, N^M * (Fintype.card V)^N := by
        apply sum_le_sum
        intro i _
        refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
        rw [sum_mul]
        calc
          _ ≤ ∑ _T ∈ A, (Fintype.card V)^N := sum_le_sum (bound i)
          _ = A.card * (Fintype.card V)^N := by simp
          _ ≤ _ := Nat.mul_le_mul_right _ ha
      _ = _ := by simp
  have hlt : E.card < Fintype.card (Fin N → V) := by
    rw [Fintype.card_fun,Fintype.card_fin]
    by_contra! h
    have h1 := (Nat.mul_le_mul_right ((2*N)^M) h).trans hE
    have h2 := Nat.mul_lt_mul_of_pos_right hI
      (show 0 < N^M * (Fintype.card V)^N by positivity)
    apply (not_lt_of_ge h1)
    exact h2.trans_eq (by rw [mul_pow]; ring)
  obtain ⟨f,hf⟩ := exists_mem_notMem_of_card_lt_card
    (show E.card < (univ : Finset (Fin N → V)).card by rwa [card_univ])
  refine ⟨f, fun i S hS => ?_⟩
  by_contra! hh
  obtain ⟨T,hT,ht⟩ := exists_subset_card_eq hh
  exact hf.2 (mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr ⟨T,
    mem_powersetCard.mpr ⟨subset_univ _,ht⟩,
    mem_filter.mpr ⟨mem_univ _,fun x hx => hS x (hT hx)⟩⟩⟩)


lemma family_size {B R : ℕ} (hB : 4 ≤ B) (hR : R ≤ B^9) :
    4 * 2^R < 2^(B^12) := by
  have h9 : 1 ≤ B^9 := Nat.one_le_pow _ _ (by omega)
  have h3 : 4 ≤ B^3 := hB.trans (Nat.le_self_pow (by decide) _)
  have h12 : R+2 < B^12 := by
    rw [show 12 = 9+3 from rfl, pow_add]
    have h := Nat.mul_le_mul_left (B^9) h3
    omega
  rw [mul_comm, show 4 = 2^2 from rfl, ← pow_add]
  exact Nat.pow_lt_pow_right (by decide) h12

lemma small_box {a B K V b : ℕ} (hB : 4 ≤ B) (hK : K ≤ B)
    (hb : b * B^(a+2) ≤ K * V) : b * (2 * B^a) ≤ V := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < B by omega)
  calc
    _ = b * (B^a * (2 * B)) := by ring
    _ ≤ b * (B^a * (B * B)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega)))
    _ = b * B^(a+2) := by ring
    _ ≤ K * V := hb
    _ ≤ V * B := by rw [mul_comm V]; exact Nat.mul_le_mul_right _ hK

set_option maxHeartbeats 1000000 in
lemma construction {a : ℕ} (hd : d = a + 2) (hm : 1 ≤ m)
    (hg : Fintype.card (Grid d) ≤ m)
    (hq : 4 ≤ q) (hK : Fintype.card (Finset (Posn d m)) ≤ q) :
    ∃ c : EdgeColoring ((q^m)^a) 4, IsSymmetric c ∧ ¬ ContainsPattern c pat ∧
      ∀ S, MissesAColor c S → S.card < (q^m)^12 := by
  classical
  let B := q^m
  have hqB : q ≤ B := Nat.le_self_pow (by omega) _
  have hB := hq.trans hqB
  let I := Col × Finset (Packet d m q)
  let C : I → Finset (Word d m q) :=
    fun t => if Thin t.1 (boxSet t.2) then boxSet t.2 else ∅
  have hc : ∀ t : I, (C t).card * (2*B^a) ≤ Fintype.card (Word d m q) := by
    intro t
    dsimp only [C]
    split
    · rename_i h
      apply small_box hB (hK.trans hqB)
      have he : B^(a+2) = q^(d*m) := by
        dsimp [B]
        rw [← pow_mul, hd, mul_comm m]
      rw [he]
      exact thin_count (by omega) h
    · simp
  have hi : Fintype.card I < 2^(B^12) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_finset]
    exact family_size hB (packet_count (by omega) hm hK)
  have hV : 0 < Fintype.card (Word d m q) := by
    simp only [Word,Fintype.card_fun,Fintype.card_fin,Col]
    have h : 0 < q := by omega
    positivity
  have hb : 0 < B := by omega
  obtain ⟨f,hf⟩ := sample hV (by positivity) hi C hc
  refine ⟨fun u v => paint (f u) (f v), fun _ _ => paint_symm _ _, avoids f, ?_⟩
  rintro S ⟨i,hs⟩
  have stable : Stable i (S.image f) := by
    intro x hx y hy h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact hs u hu v hv (fun eq => h.ne (congrArg f eq)) (paint_of h)
  obtain ⟨P,hP,hthin⟩ := container hg stable
  apply hf (i,P) S
  intro u hu
  have eq : C (i,P) = boxSet P := if_pos hthin
  rw [eq]
  exact hP (mem_image_of_mem f hu)

lemma growth {ε C : ℝ} {a B : ℕ} (ha : 13 ≤ (a : ℝ) * ε)
    (hB : 4 ≤ B) (hc : 0 < C) (hbig : 1/C ≤ (B : ℝ)) :
    ((B^12 : ℕ) : ℝ) ≤ C * Real.rpow ((B^a : ℕ) : ℝ) ε := by
  have h : (1 : ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have h1 : (1 : ℝ) ≤ C * B := by
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp hbig
  push_cast
  change (B : ℝ)^12 ≤ C * ((B : ℝ)^a) ^ ε
  rw [← Real.rpow_natCast_mul (by positivity)]
  calc
    _ ≤ C * (B : ℝ)^13 := by
      calc
        _ = 1 * (B : ℝ)^12 := by ring
        _ ≤ (C * B) * (B : ℝ)^12 := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = _ := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hc.le
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h (by norm_num; exact ha)

end CubeEH

open CubeEH

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2311_03249.main) := by
  intro h
  obtain ⟨ε,C,hε,hC,hmain⟩ := h 3 3 4 (by decide) (by decide) (by decide) pat pat_symm pat_all
  obtain ⟨n,hn⟩ := exists_nat_gt (13 / ε)
  let a := n+1
  let d := a+2
  let m := Fintype.card (Grid d) + 1
  obtain ⟨r,hr⟩ := exists_nat_gt (1 / C)
  let q := r + Fintype.card (Finset (Posn d m)) + 4
  have hq : 4 ≤ q := by unfold q; omega
  have hm : 1 ≤ m := Nat.succ_pos _
  have hK : Fintype.card (Finset (Posn d m)) ≤ q := by unfold q; omega
  obtain ⟨c,hs,hp,hsmall⟩ := construction (a := a) (d := d) rfl hm
    (Nat.le_succ _) hq hK
  have hB : 4 ≤ q^m := hq.trans (Nat.le_self_pow (by omega) _)
  have hN : 3 ≤ (q^m)^a :=
    (show 3 ≤ q^m by omega).trans (Nat.le_self_pow (Nat.succ_ne_zero n) _)
  obtain ⟨S,hS,hlarge⟩ := hmain _ hN c hs hp
  have ha : 13 ≤ (a : ℝ)*ε := by
    apply (div_le_iff₀ hε).mp
    exact hn.le.trans (by exact_mod_cast Nat.le_succ n)
  have hb : 1/C ≤ ((q^m : ℕ) : ℝ) := by
    apply hr.le.trans
    exact_mod_cast (show r ≤ q by unfold q; omega).trans (Nat.le_self_pow (by omega) _)
  have hlt : (S.card : ℝ) < (((q^m)^12 : ℕ) : ℝ) := by exact_mod_cast hsmall S hS
  exact hlt.not_ge ((growth ha hB hC hb).trans hlarge)

