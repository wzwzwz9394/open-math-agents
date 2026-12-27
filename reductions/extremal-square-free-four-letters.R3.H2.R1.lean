import OMAReductions.R_extremal_square_free_four_letters_R3

/-!
# Reducing the boundary problem to three smaller word tests

Credit: @sturdy4days
Source: the positive obstructions and the interval convention of @djinyus
in R3, following the interval approach of @Cameron-Lyons. The elementary
pointwise square test in R3 is based on the work of @nlhoahiep.

Write m = b − a. The central factor consists of Y of length m followed by
the terminal letter z. A witness at relative gap i splits that factor as
u B A c v. The first A must be a suffix of the left context followed by u,
and the last B must be a prefix of v followed by the right context.
Both A and B occur inside Y itself. Consequently every charge can be
retained at once by taking the longest suffix on the left and prefix on
the right occurring in Y, keeping one left guard letter if necessary.
For each Y the number of exterior choices is polynomial in m.

H1 handles centres missing a letter. Two initial charges force that letter
immediately before the centre. The other gaps have capacity one, and the
final two gaps together have capacity one. This forces an unbroken run of
active gaps, suitable for a finite suffix certificate.

H2 handles z absent from Y. Earlier witnesses must end before z. Only the
terminal witnesses have to share a right continuation, and each distinct
gap adds exactly one new charge. H3 is the full alphabet case. In it both
exterior words can be taken from Y without any extra guard.
-/

namespace OMA.R_extremal_square_free_four_letters_R3_H2_R1
open OMA.S_extremal_square_free_four_letters (SquareFree)
open OMA.R_extremal_square_free_four_letters_R3
open Classical

/-- Ternary suffixes. Every gap strictly after the first and at least
three steps before b is active. There is no sum condition in this case. -/
def H1 : Prop :=
  ∀ (w : List (Fin 4)) (a b : ℕ) (z : Fin 4), SquareFree w →
    1 ≤ a → a+3 ≤ b → b+2 ≤ w.length → w[a-1]? = some z →
    (∀ i, a ≤ i → i ≤ b → w[i]? ≠ some z) →
    let C := fun i : ℕ => ((Finset.univ : Finset (Fin 4)).filter (fun c =>
      ∃ s A B t : List (Fin 4), B ≠ [] ∧ i = (s ++ A).length ∧
        (s ++ A ++ B ++ A).length ≤ b ∧ w = s ++ A ++ B ++ A ++ c :: B ++ t)).card
    (∀ i, a < i → i+3 ≤ b → 0 < C i) → C a = 2 → w[a]? = w[a+2]?

/-- A new letter at the right end. Old charges are determined before
that letter. At the end one counts gaps with compatible prefix demands. -/
def H2 : Prop :=
  ∀ (Y l r : List (Fin 4)) (z : Fin 4), 3 ≤ Y.length → z ∉ Y →
    (∀ c : Fin 4, c ∈ Y ++ [z]) → 1 ≤ l.length → (l.length = 1 ∨ l <:+: Y) →
    1 ≤ r.length → r <:+: Y → SquareFree (l ++ (Y ++ [z]) ++ r) → Y[0]? ≠ Y[2]? →
    let F := fun i : ℕ => ∃ u A B : List (Fin 4), B ≠ [] ∧ i = u.length ∧
      Y = u ++ B ++ A ∧ A <:+ l ++ u ∧ B <+: r
    let O := fun i : ℕ => (Finset.univ : Finset (Fin 4)).filter fun c =>
      ∃ u A B v : List (Fin 4), B ≠ [] ∧ i = u.length ∧
        Y = u ++ B ++ A ++ c :: v ∧ A <:+ l ++ u ∧ B <+: v
    (O 0).card + (if F 0 then 1 else 0) = 2 →
      (∑ i ∈ Finset.range Y.length, (O i).card) +
        ((Finset.range Y.length).filter F).card ≠ Y.length

/-- A repeated terminal letter. Every word parameter except the central
word Y is either a letter or a contiguous factor of Y. -/
def H3 : Prop :=
  ∀ (Y l r : List (Fin 4)) (z : Fin 4), 3 ≤ Y.length → (∀ c : Fin 4, c ∈ Y) →
    1 ≤ l.length → l <:+: Y → 1 ≤ r.length → r <:+: Y →
    SquareFree (l ++ (Y ++ [z]) ++ r) → Y[0]? ≠ Y[2]? →
    let D := fun i : ℕ => (Finset.univ : Finset (Fin 4)).filter fun c =>
      ∃ u A B v : List (Fin 4), B ≠ [] ∧ i = u.length ∧
        Y ++ [z] = u ++ B ++ A ++ c :: v ∧ A <:+ l ++ u ∧ B <+: v ++ r
    (D 0).card = 2 → (∑ i ∈ Finset.range Y.length, (D i).card) ≠ Y.length

variable {α : Type} {x y z : List α}

lemma subprefix (hx : x <+: z) (hy : y <+: z) (l : x.length ≤ y.length) : x <+: y := by
  obtain ⟨v,rfl⟩ := hy
  rw [List.prefix_iff_eq_take] at hx ⊢
  simpa [List.take_append_of_le_length l] using hx

lemma common_prefix (R Y : List α) (k : ℕ) (hk : k ≤ R.length) :
    ∃ r : List α, r <+: R ∧ k ≤ r.length ∧ (r.length = k ∨ r <:+: Y) ∧
      ∀ t B : List α, B <:+: Y → (B <+: t ++ R ↔ B <+: t ++ r) := by
  let P : ℕ → Prop := fun n => k ≤ n ∧ n ≤ R.length ∧ (n = k ∨ R.take n <:+: Y)
  let n := Nat.findGreatest P R.length
  have hn : P n := Nat.findGreatest_spec hk ⟨le_rfl,hk,Or.inl rfl⟩
  have el : (R.take n).length = n := by rw [List.length_take,Nat.min_eq_left hn.2.1]
  refine ⟨R.take n,List.take_prefix _ _,by rw [el]; exact hn.1,?_,?_⟩
  · rw [el]
    exact hn.2.2
  intro t B hB
  have sub : t ++ R.take n <+: t ++ R :=
    ⟨R.drop n, by rw [List.append_assoc,List.take_append_drop]⟩
  refine ⟨fun h => subprefix h sub ?_,fun h => h.trans sub⟩
  have hd := h.drop t.length
  rw [List.drop_append_length] at hd
  have hlen := hd.length_le
  have hin := (List.drop_suffix t.length B).isInfix.trans hB
  have le : (B.drop t.length).length ≤ n := by
    by_cases lt : (B.drop t.length).length ≤ k
    · exact lt.trans hn.1
    apply Nat.le_findGreatest (P:=P) hlen
    refine ⟨by omega,hlen,Or.inr ?_⟩
    rwa [← List.prefix_iff_eq_take.mp hd]
  rw [List.length_drop] at le
  rw [List.length_append,el]
  omega

lemma contexts (L R Y : List α) (hL : 1 ≤ L.length) :
    ∃ l r : List α, l <:+ L ∧ r <+: R ∧ 1 ≤ l.length ∧
      (l.length = 1 ∨ l <:+: Y) ∧ r <:+: Y ∧
      (∀ u A : List α, A <:+: Y → (A <:+ L ++ u ↔ A <:+ l ++ u)) ∧
      (∀ t B : List α, B <:+: Y → (B <+: t ++ R ↔ B <+: t ++ r)) := by
  obtain ⟨l,hl,h1,fl,al⟩ := common_prefix L.reverse Y.reverse 1 (by simpa)
  obtain ⟨r,hr,_,fr,ar⟩ := common_prefix R Y 0 (Nat.zero_le _)
  refine ⟨l.reverse,r,by simpa using hl.reverse,hr,by simpa,?_,?_,?_,ar⟩
  · rcases fl with e|e
    · exact Or.inl (by simpa)
    · exact Or.inr (by simpa using e.reverse)
  · rcases fr with e|e
    · simp [List.length_eq_zero_iff.mp e]
    · exact e
  · intro u A ha
    have h := al u.reverse A.reverse ha.reverse
    constructor
    · intro s
      have k := h.mp (by simpa using s.reverse)
      simpa using k.reverse
    · intro s
      have k := h.mpr (by simpa using s.reverse)
      simpa using k.reverse

lemma local_word {α : Type} (L X R : List α) (i : ℕ) (c : α) :
    (∃ s A B t : List α, B ≠ [] ∧ L.length+i = (s ++ A).length ∧
      (s ++ A ++ B ++ A).length < L.length + X.length ∧
      L ++ X ++ R = s ++ A ++ B ++ A ++ c :: B ++ t) ↔
    (∃ u A B v : List α, B ≠ [] ∧ i = u.length ∧
      X = u ++ B ++ A ++ c :: v ∧ A <:+ L ++ u ∧ B <+: v ++ R) := by
  constructor
  · rintro ⟨s,A,B,t,hB,eg,hp,e⟩
    let M := B ++ A ++ [c]
    have eq : L ++ X ++ R = (s ++ A) ++ M ++ (B ++ t) := by
      simpa [M,List.append_assoc] using e
    have lens := congrArg List.length eq
    have le : R.length ≤ (B++t).length := by
      simp only [M,List.length_append,List.length_cons,List.length_nil] at lens hp ⊢
      omega
    obtain ⟨u,v,hx,eu⟩ := trim_block eq (by omega) le
    have el : (L ++ u).length = (s ++ A).length := by rw [List.length_append]; omega
    have e' : (L ++ u) ++ (M ++ (v ++ R)) = (s ++ A) ++ (M ++ (B ++ t)) := by
      simpa [hx,List.append_assoc] using eq
    have left := List.append_inj_left e' el
    have right := List.append_cancel_left (List.append_inj_right e' el)
    exact ⟨u,A,B,v,hB,by omega,by simpa [M,List.append_assoc] using hx,⟨s,left.symm⟩,⟨t,right.symm⟩⟩
  · rintro ⟨u,A,B,v,hB,rfl,rfl,⟨s,hl⟩,⟨t,hr⟩⟩
    have el := congrArg List.length hl
    refine ⟨s,A,B,t,hB,?_,?_,?_⟩
    · simp only [List.length_append] at el ⊢
      omega
    · simp only [List.length_append,List.length_cons] at el ⊢
      omega
    · calc
        L ++ (u ++ B ++ A ++ c :: v) ++ R =
            (L ++ u) ++ B ++ A ++ [c] ++ (v ++ R) := by simp [List.append_assoc]
        _ = _ := by rw [← hl,← hr]; simp [List.append_assoc]

lemma split_last {Y u A B v : List α} {c e : α}
    (h : Y ++ [e] = u ++ B ++ A ++ c :: v) :
    (v = [] ∧ c = e ∧ Y = u ++ B ++ A) ∨
    ∃ t : List α, v = t ++ [e] ∧ Y = u ++ B ++ A ++ c :: t := by
  induction v using List.reverseRecOn with
  | nil =>
    have len : Y.length = (u ++ B ++ A).length := by
      have hl := congrArg List.length h
      simp only [List.length_append,List.length_cons,List.length_nil] at hl ⊢
      omega
    exact Or.inl ⟨rfl,by simpa using (List.append_inj_right h len).symm,
      List.append_inj_left h len⟩
  | append_singleton v x =>
    have h' : Y ++ [e] = (u ++ B ++ A ++ c :: v) ++ [x] := by
      simpa [List.append_assoc] using h
    have len : Y.length = (u ++ B ++ A ++ c :: v).length := by
      have hl := congrArg List.length h'
      simp only [List.length_append,List.length_cons,List.length_nil] at hl ⊢
      omega
    exact Or.inr ⟨v,by simpa using congrArg (v ++ ·) (List.append_inj_right h' len).symm,
      List.append_inj_left h' len⟩

lemma pieces {Y u A B v : List α} {c e : α}
    (h : Y ++ [e] = u ++ B ++ A ++ c :: v) : A <:+: Y ∧ B <:+: Y := by
  have ext : ∃ t, Y = u ++ B ++ A ++ t := by
    rcases split_last h with ⟨_,_,e⟩|⟨t,_,e⟩
    · exact ⟨[],by simpa using e⟩
    · exact ⟨c::t,e⟩
  obtain ⟨t,rfl⟩ := ext
  exact ⟨⟨u++B,t,rfl⟩,⟨u,A++t,by simp [List.append_assoc]⟩⟩

lemma before_marker {B t r : List α} {e : α}
    (ne : e ∉ B) (h : B <+: (t ++ [e]) ++ r) : B <+: t := by
  have init : t <+: (t ++ [e]) ++ r :=
    (List.prefix_append _ _).trans (List.prefix_append _ _)
  apply subprefix h init
  by_contra! gt
  have pref := subprefix (List.prefix_append (t ++ [e]) r) h
    (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)
  exact ne (pref.subset (by simp))

lemma fresh_count (Y l r : List (Fin 4)) (z : Fin 4) (hz : z ∉ Y) (i : ℕ) :
    let F := fun i : ℕ => ∃ u A B : List (Fin 4), B ≠ [] ∧ i = u.length ∧
      Y = u ++ B ++ A ∧ A <:+ l ++ u ∧ B <+: r
    let O := fun i : ℕ => (Finset.univ : Finset (Fin 4)).filter fun c =>
      ∃ u A B v : List (Fin 4), B ≠ [] ∧ i = u.length ∧
        Y = u ++ B ++ A ++ c :: v ∧ A <:+ l ++ u ∧ B <+: v
    let D := fun i : ℕ => (Finset.univ : Finset (Fin 4)).filter fun c =>
      ∃ u A B v : List (Fin 4), B ≠ [] ∧ i = u.length ∧
        Y ++ [z] = u ++ B ++ A ++ c :: v ∧ A <:+ l ++ u ∧ B <+: v ++ r
    (D i).card = (O i).card + if F i then 1 else 0 := by
  intro F O D
  have notin : z ∉ O i := by
    intro hm
    obtain ⟨u,A,B,v,_,_,e,_,_⟩ := (Finset.mem_filter.mp hm).2
    exact hz (by simp [e])
  have alt (c : Fin 4) : c ∈ D i ↔ c ∈ O i ∨ c = z ∧ F i := by
    constructor
    · intro hm
      obtain ⟨u,A,B,v,hB,hi,e,al,br⟩ := (Finset.mem_filter.mp hm).2
      rcases split_last e with ⟨rfl,rfl,ey⟩|⟨t,rfl,ey⟩
      · exact Or.inr ⟨rfl,u,A,B,hB,hi,ey,al,br⟩
      · have nm : z ∉ B := fun he => hz ((pieces e).2.subset he)
        exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,A,B,t,hB,hi,ey,al,
          before_marker nm br⟩)
    · intro hm
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      rcases hm with old|⟨rfl,u,A,B,hB,hi,ey,al,br⟩
      · obtain ⟨u,A,B,v,hB,hi,e,al,br⟩ := (Finset.mem_filter.mp old).2
        exact ⟨u,A,B,v++[z],hB,hi,by simp [e,List.append_assoc],al,
          (br.trans (List.prefix_append _ _)).trans (List.prefix_append _ _)⟩
      · exact ⟨u,A,B,[],hB,hi,by rw [ey],al,br⟩
  by_cases h : F i
  · have eq : D i = insert z (O i) := by
      ext c
      simpa only [alt,Finset.mem_insert,h,and_true] using or_comm (a:=c ∈ O i) (b:=c = z)
    rw [eq,Finset.card_insert_of_notMem notin,if_pos h]
  · have eq : D i = O i := by ext c; simp [alt,h]
    simp [eq,h]

lemma normalize (w L Y R : List (Fin 4)) (z : Fin 4) (hL : 1 ≤ L.length)
    (sf : SquareFree w) (eq : w = L ++ (Y ++ [z]) ++ R)
    (hright : ∃ e, [e] <+: R ∧ e ∈ Y) :
    ∃ l r : List (Fin 4), 1 ≤ l.length ∧ (l.length = 1 ∨ l <:+: Y) ∧ 1 ≤ r.length ∧ r <:+: Y ∧
      SquareFree (l ++ (Y ++ [z]) ++ r) ∧
      ∀ i : ℕ,
      ((Finset.univ : Finset (Fin 4)).filter (fun c =>
        ∃ s A B t : List (Fin 4), B ≠ [] ∧ L.length+i = (s ++ A).length ∧
          (s ++ A ++ B ++ A).length ≤ L.length + Y.length ∧
          w = s ++ A ++ B ++ A ++ c :: B ++ t)) =
      ((Finset.univ : Finset (Fin 4)).filter (fun c =>
        ∃ u A B v : List (Fin 4), B ≠ [] ∧ i = u.length ∧
          Y ++ [z] = u ++ B ++ A ++ c :: v ∧ A <:+ l ++ u ∧ B <+: v ++ r)) := by
  obtain ⟨l,r,hl,hr,len,fl,fr,left,right⟩ := contexts L R Y hL
  obtain ⟨e,he,hy⟩ := hright
  have pr : [e] <+: r := (right [] [e] ((List.singleton_infix_iff e Y).mpr hy)).mp he
  refine ⟨l,r,len,fl,pr.length_le,fr,?_,?_⟩
  · obtain ⟨p,ep⟩ := hl
    obtain ⟨q,eq'⟩ := hr
    apply factor_free (u:=p) (v:=q)
    simpa [eq,← ep,← eq',List.append_assoc] using sf
  · intro i
    ext c
    have h := local_word L (Y ++ [z]) R i c
    rw [show (Y++[z]).length = Y.length+1 by simp,
      show L.length+(Y.length+1) = L.length+Y.length+1 by omega] at h
    simp only [Nat.lt_succ_iff] at h
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,eq,h]
    constructor
    · rintro ⟨u,A,B,v,hB,hi,e,al,br⟩
      obtain ⟨ha,hb⟩ := pieces e
      exact ⟨u,A,B,v,hB,hi,e,(left u A ha).mp al,(right v B hb).mp br⟩
    · rintro ⟨u,A,B,v,hB,hi,e,al,br⟩
      obtain ⟨ha,hb⟩ := pieces e
      exact ⟨u,A,B,v,hB,hi,e,(left u A ha).mpr al,(right v B hb).mpr br⟩

variable {w : List (Fin 4)} {C : ℕ → Finset (Fin 4)} {a b g : ℕ} {c : Fin 4}

lemma props (desc : ∀ i d, d ∈ C i ↔
    ∃ s A B t : List (Fin 4), B ≠ [] ∧ i = (s ++ A).length ∧
      (s ++ A ++ B ++ A).length ≤ b ∧ w = s ++ A ++ B ++ A ++ d :: B ++ t)
    (hc : c ∈ C g) :
    ∃ p, g < p ∧ p ≤ b ∧ w[p]? = some c ∧ w[g]? = w[p+1]? := by
  obtain ⟨s,A,B,r,hB,eg,hp,e⟩ := (desc _ _).mp hc
  let p := (s ++ A ++ B ++ A).length
  have bp := List.length_pos_iff.mpr hB
  refine ⟨p,?_,hp,?_,?_⟩
  · simp only [p,eg,List.length_append]
    omega
  · rw [e,List.append_assoc _ (c::B) r,List.getElem?_append_right (le_refl p)]
    change ((c :: B) ++ r)[p-p]? = some c
    simp
  · apply common_block (s:=s++A) (u:=s++A++B++A++[c]) (X:=B)
      (t:=A ++ c::B ++ r) (v:=r)
    all_goals first | (simp [e,List.append_assoc]; done) | (simp [p,eg] <;> omega)

lemma atMostOne (desc : ∀ i d, d ∈ C i ↔
    ∃ s A B t : List (Fin 4), B ≠ [] ∧ i = (s ++ A).length ∧
      (s ++ A ++ B ++ A).length ≤ b ∧ w = s ++ A ++ B ++ A ++ d :: B ++ t)
    (sf : SquareFree w) (hb : b+2 ≤ w.length) (hg : b ≤ g+2) :
    (C g).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨p,pg,pb,px,ep⟩ := props desc hx
  obtain ⟨q,qg,qb,qy,eq⟩ := props desc hy
  rcases lt_trichotomy p q with l|rfl|l
  · apply False.elim
    apply adjacent_diff sf (p+1) (by omega)
    rw [show p+1+1 = q+1 by omega,← ep,← eq]
  · exact Option.some.inj (px.symm.trans qy)
  · apply False.elim
    apply adjacent_diff sf (q+1) (by omega)
    rw [show q+1+1 = p+1 by omega,← ep,← eq]

lemma twoLast (desc : ∀ i d, d ∈ C i ↔
    ∃ s A B t : List (Fin 4), B ≠ [] ∧ i = (s ++ A).length ∧
      (s ++ A ++ B ++ A).length ≤ b ∧ w = s ++ A ++ B ++ A ++ d :: B ++ t)
    (sf : SquareFree w) (hb : b+2 ≤ w.length) (lo : 2 ≤ b) :
    (C (b-2)).card + (C (b-1)).card ≤ 1 := by
  have le := atMostOne desc (g:=b-2) sf hb (by omega)
  have le' := atMostOne desc (g:=b-1) sf hb (by omega)
  by_contra! h
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (C (b-2)).card by omega)
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < (C (b-1)).card by omega)
  obtain ⟨p,pg,pb,_,ep⟩ := props desc hx
  obtain ⟨q,qg,qb,_,eq⟩ := props desc hy
  rcases eq_or_lt_of_le pb with rfl|lt
  · apply adjacent_diff sf (p-2) (by omega)
    rwa [show p-2+1 = p-1 by omega, eq, show q=p by omega]
  · apply no_equal_shift sf (b-2) 2 (by omega) (by omega)
    intro i hi
    interval_cases i
    · simpa [show b-2+2=p+1 by omega] using ep
    · simpa [show b-2+1=b-1 by omega,show b-2+2=q by omega] using eq

lemma avoids (desc : ∀ i d, d ∈ C i ↔
    ∃ s A B t : List (Fin 4), B ≠ [] ∧ i = (s ++ A).length ∧
      (s ++ A ++ B ++ A).length ≤ b ∧ w = s ++ A ++ B ++ A ++ d :: B ++ t)
    (sf : SquareFree w) (lo : 1 ≤ g)
    (hc : c ∈ C g) : w[g-1]? ≠ some c ∧ w[g]? ≠ some c :=
  neighbors sf g b lo c ((desc _ _).mp hc)

lemma internal_degree (desc : ∀ i d, d ∈ C i ↔
    ∃ s A B t : List (Fin 4), B ≠ [] ∧ i = (s ++ A).length ∧
      (s ++ A ++ B ++ A).length ≤ b ∧ w = s ++ A ++ B ++ A ++ d :: B ++ t)
    (sf : SquareFree w) (gt : a < g) (le : g ≤ b)
    (hb : b+2 ≤ w.length) (abs : ∀ i, a ≤ i → i ≤ b → w[i]? ≠ some c) : (C g).card ≤ 1 := by
  have ld := adjacent_diff sf (g-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ g)] at ld
  have pa := abs (g-1) (by omega) (by omega)
  have pb := abs g (by omega) le
  rw [List.getElem?_eq_getElem (by omega : g-1 < w.length)] at ld pa
  rw [List.getElem?_eq_getElem (by omega : g < w.length)] at ld pb
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨p,pg,pb',ex,_⟩ := props desc hx
  obtain ⟨q,qg,qb,ey,_⟩ := props desc hy
  have cx := abs p (by omega) pb'
  have cy := abs q (by omega) qb
  rw [ex] at cx
  rw [ey] at cy
  obtain ⟨ax,bx⟩ := avoids desc sf (by omega) hx
  obtain ⟨ay,by'⟩ := avoids desc sf (by omega) hy
  rw [List.getElem?_eq_getElem (by omega : g-1 < w.length)] at ax ay
  rw [List.getElem?_eq_getElem (by omega : g < w.length)] at bx by'
  simp only [ne_eq,Option.some.injEq] at pa pb ld cx cy ax bx ay by'
  omega

lemma left_color (desc : ∀ i d, d ∈ C i ↔
    ∃ s A B t : List (Fin 4), B ≠ [] ∧ i = (s ++ A).length ∧
      (s ++ A ++ B ++ A).length ≤ b ∧ w = s ++ A ++ B ++ A ++ d :: B ++ t)
    (sf : SquareFree w) (ha : 1 ≤ a) (lt : a < b)
    (hb : b+2 ≤ w.length) (abs : ∀ i, a ≤ i → i ≤ b → w[i]? ≠ some c) (two : (C a).card = 2) :
    w[a-1]? = some c := by
  by_contra nx
  have wider : ∀ i, a-1 ≤ i → i ≤ b → w[i]? ≠ some c := by
    intro i hi hj
    rcases eq_or_lt_of_le hi with rfl|l
    · exact nx
    · exact abs i (by omega) hj
  have := internal_degree desc (g:=a) sf (by omega) lt.le hb wider
  omega

lemma full_middle (desc : ∀ i d, d ∈ C i ↔
    ∃ s A B t : List (Fin 4), B ≠ [] ∧ i = (s ++ A).length ∧
      (s ++ A ++ B ++ A).length ≤ b ∧ w = s ++ A ++ B ++ A ++ d :: B ++ t)
    (sf : SquareFree w) (wide : a+3 ≤ b) (hb : b+2 ≤ w.length)
    (abs : ∀ i, a ≤ i → i ≤ b → w[i]? ≠ some c) (h : b ≤ (∑ i ∈ Finset.Ico (a+1) b, (C i).card) + a + 2)
    (ag : a < g) (gb : g+3 ≤ b) : (C g).Nonempty := by
  have cut : (∑ i ∈ Finset.Ico (a+1) b, (C i).card) =
      (∑ i ∈ Finset.Ico (a+1) (b-2), (C i).card) + ((C (b-2)).card + (C (b-1)).card) := by
    rw [← Finset.sum_Ico_consecutive _ (by omega : a+1 ≤ b-2) (by omega : b-2 ≤ b)]
    congr 1
    have hI : Finset.Ico (b-2) b = {b-2,b-1} := by
      ext i
      simp only [Finset.mem_Ico,Finset.mem_insert,Finset.mem_singleton]
      omega
    rw [hI, Finset.sum_pair (by omega : b-2 ≠ b-1)]
  have last := twoLast desc sf hb (by omega)
  apply Finset.card_pos.mp
  by_contra! h0
  have ineq : (∑ i ∈ Finset.Ico (a+1) (b-2), (C i).card) < ∑ _i ∈ Finset.Ico (a+1) (b-2), 1 := by
    apply Finset.sum_lt_sum
    · intro i hi
      obtain ⟨l,r⟩ := Finset.mem_Ico.mp hi
      exact internal_degree desc sf l (by omega) hb abs
    · exact ⟨g, Finset.mem_Ico.mpr ⟨ag,by omega⟩, by omega⟩
  simp only [Finset.sum_const,smul_eq_mul,mul_one,Nat.card_Ico] at ineq
  omega

lemma profiles (h₂ : H2) (h₃ : H3) (Y l r : List (Fin 4)) (z : Fin 4)
    (hy : 3 ≤ Y.length) (all : ∀ c : Fin 4, c ∈ Y ++ [z])
    (hl : 1 ≤ l.length) (fl : l.length = 1 ∨ l <:+: Y) (lr : 1 ≤ r.length) (fr : r <:+: Y)
    (sf : SquareFree (l ++ (Y ++ [z]) ++ r)) (bad : Y[0]? ≠ Y[2]?) :
    let D := fun i : ℕ => (Finset.univ : Finset (Fin 4)).filter fun c =>
      ∃ u A B v : List (Fin 4), B ≠ [] ∧ i = u.length ∧
        Y ++ [z] = u ++ B ++ A ++ c :: v ∧ A <:+ l ++ u ∧ B <+: v ++ r
    (D 0).card = 2 → (∑ i ∈ Finset.range Y.length, (D i).card) ≠ Y.length := by
  intro D two
  by_cases hz : z ∈ Y
  · have full : ∀ c : Fin 4, c ∈ Y := by
      intro c
      rcases List.mem_append.mp (all c) with hin|eq
      · exact hin
      · rwa [List.mem_singleton.mp eq]
    have il : l <:+: Y := by
      rcases fl with e|h
      · obtain ⟨c,ec⟩ := List.length_eq_one_iff.mp e
        rw [ec]
        exact (List.singleton_infix_iff c Y).mpr (full c)
      · exact h
    exact h₃ Y l r z hy full hl il lr fr sf bad two
  · let F := fun i : ℕ => ∃ u A B : List (Fin 4), B ≠ [] ∧ i = u.length ∧
      Y = u ++ B ++ A ∧ A <:+ l ++ u ∧ B <+: r
    let O := fun i : ℕ => (Finset.univ : Finset (Fin 4)).filter fun c =>
      ∃ u A B v : List (Fin 4), B ≠ [] ∧ i = u.length ∧
        Y = u ++ B ++ A ++ c :: v ∧ A <:+ l ++ u ∧ B <+: v
    have split (i : ℕ) : (D i).card = (O i).card + if F i then 1 else 0 :=
      fresh_count Y l r z hz i
    rw [split] at two
    simp only [split,Finset.sum_add_distrib,Finset.sum_boole, Nat.cast_id]
    exact h₂ Y l r z hy hz all hl fl lr fr sf bad two

theorem main : H1 → H2 → H3 → OMA.R_extremal_square_free_four_letters_R3.H2 := by
  intro h₁ h₂ h₃ w sf a b ha lt hb _ _ _ sum two
  let C := fun i : ℕ => (Finset.univ : Finset (Fin 4)).filter fun d =>
    ∃ s A B t : List (Fin 4), B ≠ [] ∧ i = (s ++ A).length ∧
      (s ++ A ++ B ++ A).length ≤ b ∧ w = s ++ A ++ B ++ A ++ d :: B ++ t
  change (∑ i ∈ Finset.Ico (a+1) b, (C i).card) + a + 2 = b at sum
  change (C a).card = 2 at two
  have desc (i : ℕ) (d : Fin 4) : d ∈ C i ↔
      ∃ s A B t : List (Fin 4), B ≠ [] ∧ i = (s ++ A).length ∧
        (s ++ A ++ B ++ A).length ≤ b ∧ w = s ++ A ++ B ++ A ++ d :: B ++ t := by
    simp only [C,Finset.mem_filter,Finset.mem_univ,true_and]
  have wide : a+3 ≤ b := by
    by_contra! hn
    have := atMostOne desc (g:=a) sf hb (by omega)
    omega
  by_cases miss : ∃ z : Fin 4, ∀ i, a ≤ i → i ≤ b → w[i]? ≠ some z
  · obtain ⟨z,hz⟩ := miss
    have left := left_color desc sf ha (by omega) hb hz two
    apply h₁ w a b z sf ha wide hb left hz _ two
    intro i ai ib
    exact Finset.card_pos.mpr (full_middle desc sf wide hb hz sum.ge ai ib)
  push Not at miss
  let L := w.take a
  let Y := (w.drop a).take (b-a)
  let z := w[b]'(by omega)
  let R := w.drop (b+1)
  have el : L.length = a := by simp [L,Nat.min_eq_left (by omega : a ≤ w.length)]
  have ey : Y.length = b-a := by simp [Y]; omega
  have wx : w = L ++ (Y ++ [z]) ++ R := by
    have e : [z] ++ R = w.drop b :=
      (List.drop_eq_getElem_cons (by omega : b < w.length)).symm
    have d : (w.drop a).drop (b-a) = w.drop b := by
      rw [List.drop_drop,show a+(b-a)=b by omega]
    rw [List.append_assoc,List.append_assoc,e,← d]
    simp [L,Y,List.take_append_drop]
  have all : ∀ c : Fin 4, c ∈ Y ++ [z] := by
    intro c
    obtain ⟨i,ai,ib,ec⟩ := miss c
    rcases eq_or_lt_of_le ib with rfl|l
    · rw [List.getElem?_eq_getElem (by omega : i < w.length)] at ec
      have ez : z = c := Option.some.inj ec
      simp [ez]
    · apply List.mem_append.mpr
      left
      apply List.mem_iff_getElem?.mpr
      exact ⟨i-a,by simp [Y,show i-a < b-a by omega,
        show a+(i-a)=i by omega,ec]⟩
  have hright : ∃ e, [e] <+: R ∧ e ∈ Y := by
    let e := w[b+1]'(by omega)
    refine ⟨e,⟨w.drop (b+1+1),(List.drop_eq_getElem_cons (by omega : b+1 < w.length)).symm⟩,?_⟩
    rcases List.mem_append.mp (all e) with hy|he
    · exact hy
    · have hn := adjacent_diff sf b hb
      rw [List.getElem?_eq_getElem (by omega : b < w.length),
        List.getElem?_eq_getElem (by omega : b+1 < w.length)] at hn
      exact False.elim (hn (congrArg some (List.mem_singleton.mp he).symm))
  obtain ⟨l,r,len,fl,lr,fr,hs,eq⟩ := normalize w L Y R z (by omega) sf wx hright
  by_contra bad
  have ne : Y[0]? ≠ Y[2]? := by
    simpa [Y,List.getElem?_take,show 0 < b-a by omega,show 2 < b-a by omega] using bad
  let D := fun i : ℕ => (Finset.univ : Finset (Fin 4)).filter fun c =>
    ∃ u A B v : List (Fin 4), B ≠ [] ∧ i = u.length ∧
      Y ++ [z] = u ++ B ++ A ++ c :: v ∧ A <:+ l ++ u ∧ B <+: v ++ r
  have ec (i : ℕ) : C (a+i) = D i := by
    have S := eq i
    rw [show L.length+Y.length=b by omega,el] at S
    exact S
  have e0 : (D 0).card = 2 := by rw [← ec,Nat.add_zero]; exact two
  apply profiles h₂ h₃ Y l r z (by omega) all len fl lr fr hs ne e0
  have hsum : (∑ i ∈ Finset.Ico a b, (C i).card) = b-a := by
    rw [← Finset.sum_Ico_consecutive _ (by omega : a ≤ a+1) (by omega : a+1 ≤ b),
      Nat.Ico_succ_singleton,Finset.sum_singleton,two]
    omega
  rw [Finset.sum_Ico_eq_sum_range] at hsum
  simpa only [ec,ey] using hsum

end OMA.R_extremal_square_free_four_letters_R3_H2_R1
