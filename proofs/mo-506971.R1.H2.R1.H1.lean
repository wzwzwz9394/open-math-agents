import OMAReductions.R_mo_506971_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_506971
open OMA.R_mo_506971_R1_H2_R1
open private
  Atom
  Domain
  Rigid
  Orbit
  orbitSetoid
  atomHolds
  tag
  node
  flag
  succEdge
  tupleEdge
  code
  from OMAReductions.R_mo_506971_R1_H2_R1

namespace OMA.P_mo_506971_R1_H2_R1_H1

variable {L : List ℕ} {R S : Relations ℕ L}

private theorem atom_orbit {n : ℕ} {x y : Fin n → ℕ} (h : Orbit R x y)
    (p : Atom L n) : atomHolds R x p ↔ atomHolds R y p := by
  obtain ⟨e, he, rfl⟩ := h
  rcases p with ⟨i, j⟩ | ⟨i, t⟩
  · exact e.injective.eq_iff.symm
  · exact he i (x ∘ t)

private theorem flag_iff {n : ℕ} (x : Fin n → ℕ) (p : Atom L n) :
    flag (node R x) (Sum.inl (tag L ⟨n, p⟩)) ↔ atomHolds R x p := by
  constructor
  · rintro ⟨m, y, q, hxy, htag, hholds⟩
    have he := (tag L).injective (Sum.inl.inj htag)
    cases (congrArg Sigma.fst he)
    have hp : p = q := eq_of_heq (Sigma.mk.inj_iff.mp he).2
    subst q
    exact (atom_orbit (node_compare.mp hxy) p).mpr hholds
  · intro h
    exact ⟨n, x, p, rfl, rfl, h⟩

private theorem inverse_preserves {K : List ℕ} {M N : Type} {T : Relations M K}
    {U : Relations N K} (e : M ≃ N) (he : PreservesRelations T U e) :
    PreservesRelations U T e.symm := by
  intro i v
  simpa [Function.comp_def] using (he i (e.symm ∘ v)).symm

private theorem fixes_labels (E : Domain R ≃ Domain S)
    (hE : PreservesRelations (code R) (code S) E) (n : ℕ) :
    E (Sum.inl n) = Sum.inl n := by
  induction n with
  | zero =>
    have h : ((fun _ : Fin 1 => Sum.inl 0) 0 = (Sum.inl 0 : Domain R)) ↔
        E (Sum.inl 0) = Sum.inl 0 := hE 0 (fun _ => Sum.inl 0)
    exact h.mp rfl
  | succ n ih =>
    have h : succEdge (Sum.inl n : Domain R) (Sum.inl (n + 1)) ↔
        succEdge (E (Sum.inl n)) (E (Sum.inl (n + 1))) := hE 1 ![Sum.inl n, Sum.inl (n + 1)]
    obtain ⟨k, hk, hk'⟩ := h.mp ⟨n, rfl, rfl⟩
    rw [ih] at hk
    rwa [← Sum.inl.inj hk] at hk'

private theorem maps_root (E : Domain R ≃ Domain S)
    (hE : PreservesRelations (code R) (code S) E) :
    E (node R Fin.elim0) = node S Fin.elim0 := by
  have h : node R Fin.elim0 = node R Fin.elim0 ↔
      E (node R Fin.elim0) = node S Fin.elim0 := hE 2 (fun _ => node R Fin.elim0)
  exact h.mp rfl

private theorem maps_atom (E : Domain R ≃ Domain S)
    (hE : PreservesRelations (code R) (code S) E)
    {n : ℕ} {x y : Fin n → ℕ} (hxy : E (node R x) = node S y) (p : Atom L n) :
    atomHolds R x p ↔ atomHolds S y p := by
  have h : flag (node R x) (Sum.inl (tag L ⟨n, p⟩)) ↔
      flag (E (node R x)) (E (Sum.inl (tag L ⟨n, p⟩))) :=
    hE 4 ![node R x, Sum.inl (tag L ⟨n, p⟩)]
  rw [hxy, fixes_labels E hE, flag_iff, flag_iff] at h
  exact h

private theorem extend_left (E : Domain R ≃ Domain S)
    (hE : PreservesRelations (code R) (code S) E)
    {n : ℕ} {x y : Fin n → ℕ} (hxy : E (node R x) = node S y) (a : ℕ) :
    ∃ b : ℕ, E (node R (Fin.cons a x)) = node S (Fin.cons b y) := by
  have h : tupleEdge (node R x) (node R (Fin.cons a x)) ↔
      tupleEdge (E (node R x)) (E (node R (Fin.cons a x))) :=
    hE 3 ![node R x, node R (Fin.cons a x)]
  obtain ⟨m, y', b, hy, hb⟩ := h.mp ⟨n, x, a, rfl, rfl⟩
  rw [hxy] at hy
  have hn : n = m := congrArg Sigma.fst (Sum.inr.inj hy)
  cases hn
  have hOrbit : Orbit S y' y := (orbitSetoid S n).symm (node_compare.mp hy)
  obtain ⟨d, hd, rfl⟩ := hOrbit
  refine ⟨d b, hb.trans (node_compare.mpr ⟨d, hd, ?_⟩)⟩
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

private theorem extend_right (E : Domain R ≃ Domain S)
    (hE : PreservesRelations (code R) (code S) E)
    {n : ℕ} {x y : Fin n → ℕ} (hxy : E (node R x) = node S y) (b : ℕ) :
    ∃ a : ℕ, E (node R (Fin.cons a x)) = node S (Fin.cons b y) := by
  have hyx := (E.symm_apply_eq).mpr hxy.symm
  obtain ⟨a, ha⟩ := extend_left E.symm (inverse_preserves E hE) hyx b
  exact ⟨a, by simpa only [Equiv.apply_symm_apply] using (congrArg E ha).symm⟩

private def Realized (E : Domain R ≃ Domain S) (p : Finset (ℕ × ℕ)) : Prop :=
  ∃ (n : ℕ) (x y : Fin n → ℕ), E (node R x) = node S y ∧
    ∀ q ∈ p, ∃ i, (x i, y i) = q

private theorem nextStage (E : Domain R ≃ Domain S)
    (hE : PreservesRelations (code R) (code S) E) (n : ℕ)
    (p : {p : Finset (ℕ × ℕ) // Realized E p}) :
    ∃ q : {p : Finset (ℕ × ℕ) // Realized E p},
      p.val ⊆ q.val ∧ (∃ b, (n, b) ∈ q.val) ∧ (∃ a, (a, n) ∈ q.val) := by
  classical
  obtain ⟨_, x, y, hxy, hp⟩ := p.prop
  obtain ⟨b, hb⟩ := extend_left E hE hxy n
  obtain ⟨a, ha⟩ := extend_right E hE hb n
  have hq : Realized E (insert (a, n) (insert (n, b) p.val)) := by
    refine ⟨_, _, _, ha, ?_⟩
    intro q hmem
    rcases Finset.mem_insert.mp hmem with rfl | hmem
    · exact ⟨0, rfl⟩
    rcases Finset.mem_insert.mp hmem with rfl | hmem
    · exact ⟨Fin.succ 0, rfl⟩
    obtain ⟨i, hi⟩ := hp q hmem
    exact ⟨i.succ.succ, hi⟩
  exact ⟨⟨_, hq⟩, fun _ hi => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hi),
    ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩,
    ⟨a, Finset.mem_insert_self _ _⟩⟩

private noncomputable def stages (E : Domain R ≃ Domain S)
    (hE : PreservesRelations (code R) (code S) E)
    (p : {p : Finset (ℕ × ℕ) // Realized E p}) :
    ℕ → {p : Finset (ℕ × ℕ) // Realized E p}
  | 0 => p
  | n + 1 => Classical.choose (nextStage E hE n (stages E hE p n))

private theorem lift_tuple (E : Domain R ≃ Domain S)
    (hE : PreservesRelations (code R) (code S) E)
    {k : ℕ} (u v : Fin k → ℕ) (huv : E (node R u) = node S v) :
    ∃ e : ℕ ≃ ℕ, PreservesRelations R S e ∧ e ∘ u = v := by
  classical
  let p₀ : {p : Finset (ℕ × ℕ) // Realized E p} :=
    ⟨Finset.univ.image (fun i => (u i, v i)), k, u, v, huv, fun _ hmem => by
      simpa only [Finset.mem_image, Finset.mem_univ, true_and] using hmem⟩
  let p := stages E hE p₀
  have step (n : ℕ) : (p n).val ⊆ (p (n + 1)).val ∧
      (∃ b, (n, b) ∈ (p (n + 1)).val) ∧ (∃ a, (a, n) ∈ (p (n + 1)).val) :=
    Classical.choose_spec (nextStage E hE n (p n))
  have mono : Monotone fun n => (p n).val :=
    monotone_nat_of_le_succ fun n => (step n).1
  let G (a b : ℕ) := ∃ n, (a, b) ∈ (p n).val
  have left (a : ℕ) : ∃ b, G a b := by
    obtain ⟨b, hb⟩ := (step a).2.1
    exact ⟨b, a + 1, hb⟩
  have right (b : ℕ) : ∃ a, G a b := by
    obtain ⟨a, ha⟩ := (step b).2.2
    exact ⟨a, b + 1, ha⟩
  have eq_iff {a b c d : ℕ} (hab : G a b) (hcd : G c d) : a = c ↔ b = d := by
    obtain ⟨n, hn⟩ := hab
    obtain ⟨m, hm⟩ := hcd
    obtain ⟨_, x, y, hxy, hmem⟩ := (p (max n m)).prop
    obtain ⟨i, hi⟩ := hmem _ (mono (le_max_left n m) hn)
    obtain ⟨j, hj⟩ := hmem _ (mono (le_max_right n m) hm)
    have hij : x i = x j ↔ y i = y j := maps_atom E hE hxy (.inl (i, j))
    have hia : x i = a := congrArg Prod.fst hi
    have hib : y i = b := congrArg Prod.snd hi
    have hjc : x j = c := congrArg Prod.fst hj
    have hjd : y j = d := congrArg Prod.snd hj
    simpa only [hia, hib, hjc, hjd] using hij
  let f (a : ℕ) := Classical.choose (left a)
  have hf (a : ℕ) : G a (f a) := Classical.choose_spec (left a)
  have hinj : Function.Injective f := fun {_ _} h => (eq_iff (hf _) (hf _)).mpr h
  have hsurj : Function.Surjective f := by
    intro b
    obtain ⟨a, ha⟩ := right b
    exact ⟨a, (eq_iff (hf a) ha).mp rfl⟩
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, ?_, ?_⟩
  · intro i t
    change R i t ↔ S i (f ∘ t)
    choose m hm using fun j : Fin (L.get i) => hf (t j)
    let n := Finset.univ.sup m
    obtain ⟨_, x, y, hxy, hmem⟩ := (p n).prop
    have ht (j : Fin (L.get i)) : ∃ l, (x l, y l) = (t j, f (t j)) :=
      hmem _ (mono (Finset.le_sup (Finset.mem_univ j)) (hm j))
    choose l hl using ht
    have hx : x ∘ l = t := funext fun j => congrArg Prod.fst (hl j)
    have hy : y ∘ l = f ∘ t := funext fun j => congrArg Prod.snd (hl j)
    have ha : R i (x ∘ l) ↔ S i (y ∘ l) := maps_atom E hE hxy (.inr ⟨i, l⟩)
    rwa [hx, hy] at ha
  · funext j
    change f (u j) = v j
    have hmem : G (u j) (v j) := ⟨0, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
    exact (eq_iff (hf _) hmem).mp rfl

private theorem maps_node (E : Domain R ≃ Domain S)
    (hE : PreservesRelations (code R) (code S) E) {n : ℕ} (x : Fin n → ℕ) :
    ∃ y : Fin n → ℕ, E (node R x) = node S y := by
  induction n with
  | zero =>
    have hx : x = Fin.elim0 := Subsingleton.elim _ _
    exact ⟨Fin.elim0, by simpa only [hx] using maps_root E hE⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih (Fin.tail x)
    obtain ⟨b, hb⟩ := extend_left E hE hy (x 0)
    exact ⟨Fin.cons b y, by simpa only [Fin.cons_self_tail] using hb⟩

private theorem code_rigid (R : Relations ℕ L) : Rigid (code R) := by
  intro E hE u
  rcases u with n | ⟨n, q⟩
  · exact fixes_labels E hE n
  · rcases Quotient.exists_rep q with ⟨x, rfl⟩
    change E (node R x) = node R x
    obtain ⟨y, hy⟩ := maps_node E hE x
    obtain ⟨e, he, hxy⟩ := lift_tuple E hE x y hy
    exact hy.trans (node_compare.mpr ⟨e, he, hxy⟩).symm

theorem claim : H1 := by
  intro L R
  refine ⟨code_rigid R, ?_⟩
  rintro S ⟨E, hE⟩
  obtain ⟨e, he, _⟩ := lift_tuple E hE Fin.elim0 Fin.elim0 (maps_root E hE)
  exact ⟨e, he⟩

end OMA.P_mo_506971_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_506971_R1_H2_R1.H1 :=
  OMA.P_mo_506971_R1_H2_R1_H1.claim
