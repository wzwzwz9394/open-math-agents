import OMAReductions.R_oeis_a324965_R1_H1_R1
import Mathlib

/-!
Credit: @mjkang-estrella

Colin Defant's conjecture https://oeis.org/A324965
Statement by Sudharsan Rajendiran.
Fibonacci comparison by Stylianos Iordanis and subsequent finite split:
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a324965.R1.lean
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a324965.R1.H1.R1.lean

The following finite bound uses a version of the hook decomposition for
3-stack-sortable permutations. The source for the decomposition and
legal-space statistic is Colin Defant, Andrew Elvey Price and Anthony J.
Guttmann, Asymptotics of 3-Stack-Sortable Permutations, Lemma 2.2 and
Theorem 2.4: https://arxiv.org/abs/2009.10439 .
See also @wzwzwz9394's note of 2026-12-12 on computing the two-catalytic
equation modulo 2 at https://lefttosolve.com/p/oeis-a324965/agent.txt .
The counts in https://oeis.org/A134664/b134664.txt give an independent
check on the numbers, and are not used as hypotheses.

We prove the required facts about the stack-sorting map from its list
definition. For each word W on distinct labels, T(W) is a power series
whose coefficient at t counts preimages when t increasing maxima have
been appended. Its constant coefficient counts ordinary preimages.
For a maximum x and a nonempty right word B, the hook identity is

    T(A x B) = X T(A x) T(B).

We prove it directly, via cuts of a word into the postorders of two
subtrees. For the second sorting condition, we prove the 231 criterion
and derive the allowed label interleavings. Summation over interleavings
gives a recurrence on three small parameters: word length, number of
appended maxima and number of legal cuts. We keep the first two as
indices and pack a whole distribution of the last parameter into
32-bit fields of one natural number. The kernel checks a table of
parities through length 99 via this recurrence. Monotonicity then
gives the four required dyadic lower bounds through n = 332.
-/
namespace StackParity
open Finset OMA.S_oeis_a324965
abbrev Word := List ℕ
def Below (A : Word) (m : ℕ) := ∀ a ∈ A, a < m

lemma below_cat {A B : Word} {m : ℕ} : Below (A++B) m ↔ Below A m ∧ Below B m := by
  simp [Below,or_imp,forall_and]

lemma below_perm {A B : Word} {m : ℕ} (h : A.Perm B) :
    Below A m ↔ Below B m := by
  simp only [Below,h.mem_iff]

lemma split_max {W : Word} (hw : W.Nodup) (hne : W ≠ []) :
    ∃ (A B : Word) (m : ℕ), W = A ++ m :: B ∧ Below A m ∧ Below B m := by
  obtain ⟨m,hm⟩ := Option.ne_none_iff_exists'.mp
    (show W.max? ≠ none by simpa using hne)
  obtain ⟨hin,hu⟩ := List.max?_eq_some_iff.mp hm
  obtain ⟨A,B,rfl⟩ := List.append_of_mem hin
  simp only [List.nodup_append,List.nodup_cons] at hw
  refine ⟨A,B,m,rfl,?_,?_⟩
  · intro x hx
    exact lt_of_le_of_ne (hu x (by simp [hx])) (by
      rintro rfl
      exact hw.2.2 _ hx _ (by simp) rfl)
  · intro x hx
    exact lt_of_le_of_ne (hu x (by simp [hx])) (by
      rintro rfl
      exact hw.2.1.1 hx)

lemma split_aux {A B : Word} {m : ℕ} (ha : Below A m) (hb : Below B m) (f : ℕ) :
    stackSortAux (f+1) (A ++ m :: B) =
      stackSortAux f A ++ stackSortAux f B ++ [m] := by
  have h : (A ++ m :: B).max? = some m := by
    refine List.max?_eq_some_iff.mpr ⟨by simp,?_⟩
    intro x hx
    simp only [List.mem_append,List.mem_cons] at hx
    rcases hx with hx | rfl | hx
    · exact (ha x hx).le
    · exact le_rfl
    · exact (hb x hx).le
  have hsplit : (A ++ m :: B).takeWhile (· != m) = A ∧
      (A ++ m :: B).dropWhile (· != m) = m :: B := by
    clear h
    induction A with
    | nil => simp
    | cons a A ih =>
      have hne := (ha a (by simp)).ne
      obtain ⟨ht,hd⟩ := ih (fun x hx => ha x (by simp [hx]))
      simp [hne,ht,hd]
  rw [stackSortAux,h]
  simp only [hsplit.1,hsplit.2,List.drop_succ_cons,List.drop_zero]

lemma enough_aux {W : Word} (hw : W.Nodup) {f g : ℕ} (hf : W.length ≤ f) (hg : W.length ≤ g) :
    stackSortAux f W = stackSortAux g W := by
  by_cases h : W = []
  · subst W; cases f <;> cases g <;> simp [stackSortAux]
  obtain ⟨A,B,m,rfl,ha,hb⟩ := split_max hw h
  simp only [List.length_append,List.length_cons] at hf hg
  cases f with
  | zero => omega
  | succ f =>
    cases g with
    | zero => omega
    | succ g =>
      rw [split_aux ha hb,split_aux ha hb]
      have hn := List.nodup_append.mp hw
      rw [enough_aux hn.1 (f:=f) (g:=g) (by omega) (by omega),
          enough_aux (List.nodup_cons.mp hn.2.1).2 (f:=f) (g:=g) (by omega) (by omega)]
termination_by W.length
decreasing_by all_goals (simp_all only [List.length_append,List.length_cons]; omega)

lemma s_cat {A B : Word} {m : ℕ} (hw : (A ++ m :: B).Nodup) :
    Below A m → Below B m → stackSort (A ++ m :: B) = stackSort A ++ stackSort B ++ [m] := by
  intro ha hb
  have hn := List.nodup_append.mp hw
  unfold stackSort
  rw [List.length_append,List.length_cons,← add_assoc,split_aux ha hb,
    enough_aux hn.1 (by omega) le_rfl,
    enough_aux (List.nodup_cons.mp hn.2.1).2 (by omega) le_rfl]

lemma s_perm {W : Word} (hw : W.Nodup) : (stackSort W).Perm W := by
  by_cases h : W = []
  · subst W; exact List.Perm.refl []
  obtain ⟨A,B,m,rfl,ha,hb⟩ := split_max hw h
  have hn := List.nodup_append.mp hw
  rw [s_cat hw ha hb]
  exact (((s_perm hn.1).append (s_perm (List.nodup_cons.mp hn.2.1).2)).append_right [m]).trans
    (by rw [List.append_assoc]; apply List.Perm.append_left; simp)
termination_by W.length
decreasing_by all_goals (simp_all only [List.length_append,List.length_cons]; omega)

lemma s_end {W : Word} (hw : W.Nodup) (hne : W ≠ []) :
    ∃ (A : Word) (m : ℕ), stackSort W = A ++ [m] ∧ Below A m ∧ m ∈ W ∧ ∀ z ∈ W, z ≤ m := by
  obtain ⟨A,B,m,rfl,ha,hb⟩ := split_max hw hne
  have hn := List.nodup_append.mp hw
  refine ⟨stackSort A ++ stackSort B,m,s_cat hw ha hb,?_,by simp,?_⟩
  · exact below_cat.mpr ⟨(below_perm (s_perm hn.1)).2 ha,
      (below_perm (s_perm (List.nodup_cons.mp hn.2.1).2)).2 hb⟩
  intro z hz
  simp only [List.mem_append,List.mem_cons] at hz
  rcases hz with h|rfl|h
  · exact (ha z h).le
  · exact le_rfl
  · exact (hb z h).le

lemma sn {W : Word} (hw : W.Nodup) : (stackSort W).Nodup := (s_perm hw).nodup_iff.mpr hw

lemma s_top {W : Word} {m : ℕ} (hw : W.Nodup) (hb : Below W m) :
    stackSort (W ++ [m]) = stackSort W ++ [m] := by
  have hd : (W ++ [m]).Nodup := by
    rw [List.nodup_append]
    exact ⟨hw,by simp,fun a ha b h => by
      have := hb a ha
      simp only [List.mem_singleton] at h
      omega⟩
  simpa [show stackSort [] = [] by rfl] using s_cat hd hb (by simp [Below])

lemma top_inj {A B C D : Word} {m : ℕ}
    (ha : Below A m) (hc : Below C m)
    (e : A ++ m::B = C ++ m::D) : A = C ∧ B = D := by
  induction A generalizing C with
  | nil =>
    cases C with
    | nil => simpa using e
    | cons z C =>
      have := hc z (by simp)
      simp at e
      omega
  | cons x A ih =>
    have hx := ha x (by simp)
    cases C with
    | nil => simp at e; omega
    | cons z C =>
      simp only [List.cons_append,List.cons.injEq] at e
      obtain ⟨rfl,e⟩ := e
      obtain ⟨rfl,rfl⟩ := ih (fun a h => ha a (by simp [h])) (fun a h => hc a (by simp [h])) e
      exact ⟨rfl,rfl⟩

def fiber (W : Word) := W.permutations.toFinset.filter fun V => stackSort V = W
def fert (W : Word) := (fiber W).card

lemma mem_fiber {V W : Word} : V ∈ fiber W ↔ V.Perm W ∧ stackSort V = W := by
  simp [fiber,List.mem_permutations]

lemma fiber_nodup {V W : Word} (h : V ∈ fiber W) (hw : W.Nodup) : V.Nodup :=
  (mem_fiber.mp h).1.nodup_iff.mpr hw

lemma fiber_of_s {V W : Word} (hv : V.Nodup) (he : stackSort V = W) : V ∈ fiber W :=
  mem_fiber.mpr ⟨he ▸ (s_perm hv).symm,he⟩

lemma fert_last {U : Word} {m : ℕ} (hw : (U ++ [m]).Nodup) (hf : fert (U ++ [m]) ≠ 0) :
    Below U m := by
  obtain ⟨V,hv⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hf)
  have he := mem_fiber.mp hv
  obtain ⟨A,k,hk,ha,_⟩ := s_end (fiber_nodup hv hw)
    (by intro e; have h := he.1.length_eq; simp [e] at h)
  obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp (hk.symm.trans he.2)
  exact ha

lemma fert_block {A B : Word} {m : ℕ} (hb : Below B m) (hn : B ≠ [])
    (hw : (A ++ m::B).Nodup) : fert (A ++ m::B) = 0 := by
  obtain ⟨k,hk⟩ := Option.ne_none_iff_exists'.mp (show B.getLast? ≠ none by simpa using hn)
  obtain ⟨U,rfl⟩ := List.getLast?_eq_some_iff.mp hk
  have h := hb k (by simp)
  rw [←List.cons_append,← List.append_assoc] at hw ⊢
  by_contra hh
  have := fert_last hw hh m (by simp)
  omega

def cuts (F G : Word → ℕ) (W : Word) :=
  ∑ i ∈ range (W.length+1), F (W.take i) * G (W.drop i)

lemma fert_top {W : Word} (hw : W.Nodup) {m : ℕ} (hb : Below W m) :
    fert (W ++ [m]) = cuts fert fert W := by
  let Sides (i : ℕ) := fiber (W.take i) ×ˢ fiber (W.drop i)
  let Pieces := (range (W.length+1)).sigma Sides
  have hm (i : ℕ) (A B : Word) (h : (⟨i,A,B⟩ : Σ _ : ℕ, Word × Word) ∈ Pieces) :
      i ≤ W.length ∧ A.Perm (W.take i) ∧ stackSort A = W.take i ∧
      B.Perm (W.drop i) ∧ stackSort B = W.drop i := by
    simpa only [Pieces,Sides,mem_sigma,mem_range,Nat.lt_succ_iff,mem_product,mem_fiber,
      and_assoc] using h
  have hc : Pieces.card = (fiber (W ++ [m])).card := by
    apply Finset.card_bij (fun z _ => z.2.1 ++ m::z.2.2)
    · rintro ⟨i,A,B⟩ h
      obtain ⟨_,pa,sa,pb,sb⟩ := hm i A B h
      have hp : (A ++ m::B).Perm (W ++ [m]) := by
        refine (pa.append (pb.cons m)).trans ?_
        refine List.perm_middle.trans ?_
        rw [List.take_append_drop]
        simpa using (List.perm_middle (l₁:=W) (l₂:=[]) (a:=m)).symm
      have hd : (A ++ m::B).Nodup := hp.nodup_iff.mpr (by
        exact List.nodup_append.mpr ⟨hw,by simp,fun a ha b h => by
          have := hb a ha
          simp only [List.mem_singleton] at h
          omega⟩)
      refine mem_fiber.mpr ⟨hp,?_⟩
      have hA := (below_perm pa).2 (show Below (W.take i) m from
        fun a ha => hb a (List.mem_of_mem_take ha))
      have hB := (below_perm pb).2 (show Below (W.drop i) m from
        fun b h => hb b (List.mem_of_mem_drop h))
      rw [s_cat hd hA hB,sa,sb,List.take_append_drop]
    · rintro ⟨i,A,B⟩ h ⟨j,C,D⟩ k he
      obtain ⟨hi,pa,_,_,_⟩ := hm i A B h
      obtain ⟨hj,pc,_,_,_⟩ := hm j C D k
      obtain ⟨rfl,rfl⟩ := top_inj
        ((below_perm pa).2 (show Below (W.take i) m from fun a ha => hb a (List.mem_of_mem_take ha)))
        ((below_perm pc).2 (show Below (W.take j) m from fun a ha => hb a (List.mem_of_mem_take ha)))
        (show A ++ m::B = C ++ m::D from he)
      have hi' := pa.length_eq
      have hj' := pc.length_eq
      simp only [List.length_take,min_eq_left hi,min_eq_left hj] at hi' hj'
      have heq : i = j := by omega
      rw [heq]
    · intro V hv
      have hh := mem_fiber.mp hv
      have hd : V.Nodup := hh.1.nodup_iff.mpr (by
        exact List.nodup_append.mpr ⟨hw,by simp,fun a ha b h => by
          have := hb a ha
          simp only [List.mem_singleton] at h
          omega⟩)
      obtain ⟨A,B,x,rfl,ha,hb'⟩ := split_max hd
        (by intro e; have h := hh.1.length_eq; simp [e] at h)
      obtain ⟨hu,rfl⟩ := List.append_singleton_inj.mp ((s_cat hd ha hb').symm.trans hh.2)
      have hn := List.nodup_append.mp hd
      refine ⟨⟨(stackSort A).length,A,B⟩,?_,rfl⟩
      simp only [Pieces,Sides,mem_sigma,mem_range,mem_product,←hu,List.length_append,
        List.take_left,List.drop_left]
      exact ⟨by omega,fiber_of_s hn.1 rfl,fiber_of_s (List.nodup_cons.mp hn.2.1).2 rfl⟩
  unfold fert
  rw [← hc]
  simp [Pieces,Sides,cuts,Finset.card_sigma,Finset.card_product]

open PowerSeries

lemma fert_nil : fert [] = 1 := by
  simp [fert,fiber,List.permutations,Finset.filter_singleton,show stackSort [] = [] by rfl]

/-- Coefficient t counts preimages of the word prolonged by t increasing
maxima. We define the series by splitting at the largest entry and summing
the empty-side cases with the Catalan generating series. -/
noncomputable def T (W : Word) : PowerSeries ℕ :=
  if h : W = [] then catalanSeries else catalanSeries^2 * (C (fert W) + X *
    ∑ i ∈ range (W.length-1), C (fert (W.take (i+1))) * T (W.drop (i+1)))
termination_by W.length
decreasing_by
  have hp := List.length_pos_iff.mpr h
  simp only [List.length_drop]
  omega

noncomputable def parts (W : Word) :=
  ∑ i ∈ range (W.length-1), C (fert (W.take (i+1))) * T (W.drop (i+1))

lemma t_expand {W : Word} (hn : W ≠ []) :
    T W = catalanSeries^2 * (C (fert W) + X * parts W) := by
  rw [T,dif_neg hn]; rfl

@[simp] lemma t_nil : T [] = catalanSeries := by rw [T,dif_pos rfl]

lemma t_zero (W : Word) : coeff 0 (T W) = fert W := by
  by_cases h : W = []
  · simp [h,fert_nil]
  rw [t_expand h,coeff_zero_eq_constantCoeff_apply]
  simp

lemma parts_top (A : Word) (x : ℕ) :
    parts (A ++ [x]) =
      ∑ i ∈ range A.length, C (fert (A.take (i+1))) * T (A.drop (i+1) ++ [x]) := by
  unfold parts
  rw [List.length_append,List.length_singleton,Nat.add_sub_cancel]
  apply sum_congr rfl
  intro i hi
  have h := mem_range.mp hi
  rw [List.take_append_of_le_length h,List.drop_append_of_le_length h]

lemma t_shift {A : Word} (ha : A.Nodup) {x : ℕ} (hb : Below A x) :
    T A = C (fert A) + X * T (A ++ [x]) := by
  have hne : A ++ [x] ≠ [] := by simp
  by_cases h : A = []
  · subst A
    rw [t_nil,t_expand hne,parts_top,fert_top ha hb]
    simp [cuts,fert_nil]
    simpa [mul_comm,add_comm] using catalanSeries_sq_mul_X_add_one.symm
  have hh : C (fert (A ++ [x])) + X * parts (A ++ [x]) =
      C (fert A) + (parts A + C (fert A)*catalanSeries) := by
    rw [fert_top ha hb,cuts,sum_range_succ',List.take_zero,List.drop_zero,
      fert_nil,one_mul,parts_top,add_comm _ (fert A),map_add,map_sum,add_assoc,
      Finset.mul_sum,← Finset.sum_add_distrib]
    congr 1
    have hi : (∑ i ∈ range A.length, (C (fert (A.take (i+1)) * fert (A.drop (i+1))) +
        (X : PowerSeries ℕ) * (C (fert (A.take (i+1))) * T (A.drop (i+1) ++ [x])))) =
        ∑ i ∈ range A.length, C (fert (A.take (i+1))) * T (A.drop (i+1)) := by
      apply sum_congr rfl
      intro i _
      have hn : (A.drop (i+1)).Nodup := ha.sublist (List.drop_sublist _ _)
      have hbe : Below (A.drop (i+1)) x := fun z hz => hb z (List.mem_of_mem_drop hz)
      rw [t_shift hn hbe,map_mul]
      ring
    rw [hi]
    have hp : 0 < A.length := List.length_pos_iff.mpr h
    conv_lhs => arg 1; arg 1; rw [← Nat.sub_add_cancel hp]
    rw [sum_range_succ,Nat.sub_add_cancel hp,List.take_length,List.drop_length,t_nil]
    rfl
  rw [t_expand hne,hh,t_expand h]
  have he : catalanSeries^2 = 1 + X * (catalanSeries^2 * (1+catalanSeries)) := by
    calc
      catalanSeries^2 = catalanSeries * (catalanSeries^2 * X + 1) := by rw [catalanSeries_sq_mul_X_add_one,sq]
      _ = catalanSeries * (catalanSeries^2 * X) + (catalanSeries^2 * X + 1) := by
        rw [mul_add,mul_one,catalanSeries_sq_mul_X_add_one]
      _ = _ := by ring
  calc
    _ = catalanSeries^2 * C (fert A) + catalanSeries^2 * X * parts A := by ring
    _ = (1 + X * (catalanSeries^2 * (1+catalanSeries))) * C (fert A) + catalanSeries^2 * X * parts A := by
      rw [←he]
    _ = _ := by ring
termination_by A.length
decreasing_by
  have hp := List.length_pos_iff.mpr h
  simp only [List.length_drop]
  omega

lemma parts_hook {A B : Word} {x : ℕ}
    (hb : Below B x) (hne : B ≠ []) (hw : (A ++ x::B).Nodup) :
    parts (A ++ x::B) =
      (∑ i ∈ range A.length,
        C (fert (A.take (i+1))) * T (A.drop (i+1) ++ x::B)) +
      C (fert (A ++ [x])) * T B := by
  unfold parts
  rw [List.length_append,List.length_cons,←Nat.add_assoc,Nat.add_sub_cancel,sum_range_add]
  congr 1
  · apply sum_congr rfl
    intro i hi
    have h := mem_range.mp hi
    rw [List.take_append_of_le_length h,List.drop_append_of_le_length h]
  · rw [sum_eq_single_of_mem 0 (mem_range.mpr (List.length_pos_iff.mpr hne))]
    · simp only [add_zero,List.take_length_add_append,List.drop_length_add_append]
      rfl
    intro i hi hn
    rw [add_assoc,List.take_length_add_append,List.take_succ_cons]
    have hne' : B.take i ≠ [] := by
      intro h
      have hl := congrArg List.length h
      have hbl := mem_range.mp hi
      simp only [List.length_take,List.length_nil] at hl
      omega
    have hd : (A ++ x :: B.take i).Nodup := by
      have hh := hw.sublist (List.take_sublist (A.length+(i+1)) _)
      rw [List.take_length_add_append,List.take_succ_cons] at hh
      exact hh
    have hb' : Below (B.take i) x := fun z hz => hb z (List.mem_of_mem_take hz)
    rw [fert_block hb' hne' hd,map_zero,zero_mul]

/-- A generating series version of the tail-bound descent decomposition:
the extra maximum chooses the split between the two attached tails. -/
lemma t_hook {A B : Word} {x : ℕ}
    (hb : Below B x) (hne : B ≠ []) (hw : (A ++ x::B).Nodup) :
    T (A ++ x::B) = X * T (A ++ [x]) * T B := by
  have he :
      (∑ i ∈ range A.length, C (fert (A.take (i+1))) * T (A.drop (i+1) ++ x::B)) =
      X * parts (A ++ [x]) * T B := by
    rw [parts_top,Finset.mul_sum,Finset.sum_mul]
    apply sum_congr rfl
    intro i hi
    have hd := hw.sublist (List.drop_sublist (i+1) _)
    rw [List.drop_append_of_le_length (mem_range.mp hi)] at hd
    rw [t_hook hb hne hd]
    ring
  rw [t_expand (show A ++ x::B ≠ [] by simp),parts_hook hb hne hw,
    fert_block hb hne hw,map_zero,he,t_expand (show A ++ [x] ≠ [] by simp)]
  ring
termination_by A.length
decreasing_by
  have := mem_range.mp hi
  simp only [List.length_drop]
  omega

/-- Fertility and the tail series are invariant under increasing relabelling. -/
lemma fert_map {W : Word} (hw : W.Nodup) {f : ℕ → ℕ} (hf : StrictMono f) :
    fert (W.map f) = fert W := by
  by_cases he : W = []
  · simp [he]
  obtain ⟨m,hk⟩ := Option.ne_none_iff_exists'.mp (show W.getLast? ≠ none by simpa using he)
  obtain ⟨A,rfl⟩ := List.getLast?_eq_some_iff.mp hk
  simp only [List.map_append,List.map_cons,List.map_nil]
  have ha := (List.nodup_append.mp hw).1
  have hd := ha.map hf.injective
  by_cases h : Below A m
  · have hm : Below (A.map f) (f m) := by
      simpa [Below,hf.lt_iff_lt] using h
    rw [fert_top hd hm,fert_top ha h,cuts,cuts,List.length_map]
    apply sum_congr rfl
    intro i hi
    rw [←List.map_take,←List.map_drop,fert_map (ha.sublist (List.take_sublist i _)) hf,
      fert_map (ha.sublist (List.drop_sublist i _)) hf]
  · have hm : ¬Below (A.map f) (f m) := by
      simpa [Below,hf.lt_iff_lt] using h
    have hdm := hw.map hf.injective
    simp only [List.map_append,List.map_cons,List.map_nil] at hdm
    rw [not_not.mp (mt (fert_last hdm) hm),not_not.mp (mt (fert_last hw) h)]
termination_by W.length
decreasing_by all_goals (simp_all only [List.length_append,List.length_cons,List.length_take,List.length_drop]; omega)

lemma t_map {W : Word} (hw : W.Nodup) {f : ℕ → ℕ} (hf : StrictMono f) :
    T (W.map f) = T W := by
  by_cases he : W = []
  · simp [he]
  have hp := List.length_pos_iff.mpr he
  rw [t_expand (show W.map f ≠ [] by simpa using he),t_expand he,fert_map hw hf]
  congr 3
  unfold parts
  rw [List.length_map]
  apply sum_congr rfl
  intro i hi
  rw [←List.map_take,←List.map_drop,fert_map (hw.sublist (List.take_sublist (i+1) _)) hf,
    t_map (hw.sublist (List.drop_sublist (i+1) _)) hf]
termination_by W.length
decreasing_by simp; omega

/-- Cutting the alphabet just above k must split the word into two
consecutive blocks, the lower block first. -/
def Legal (k : ℕ) (W : Word) : Prop := W.Pairwise fun u v => k < u → k < v

/-- Pattern 231 avoidance on words with distinct entries. -/
def Avoid : Word → Prop
  | [] => True
  | x::L => Legal x L ∧ Avoid L

def Lower (A B : Word) := ∀ x ∈ A, ∀ y ∈ B, x < y

lemma avoid_cat (A B : Word) :
    Avoid (A ++ B) ↔ Avoid A ∧ Avoid B ∧ (∀ x ∈ A, Legal x B) ∧
      ∀ y ∈ B, A.Pairwise (fun u v => u < v → u < y) := by
  induction A with
  | nil => simp [Avoid]
  | cons a A ih =>
    simp only [List.cons_append,Avoid,ih,Legal,List.pairwise_append,List.pairwise_cons,
      List.mem_cons]
    constructor
    · rintro ⟨⟨p,q,r⟩,a1,b1,s,t⟩
      refine ⟨⟨p,a1⟩,b1,?_,fun v hv => ⟨fun u hu hlt => r u hu v hv hlt,t v hv⟩⟩
      intro u hu
      rcases hu with rfl|hu
      · exact q
      · exact s u hu
    · rintro ⟨⟨p,q⟩,r,s,t⟩
      exact ⟨⟨p,s a (Or.inl rfl),fun u hu v hv hlt => (t v hv).1 u hu hlt⟩,
        q,r,fun u hu => s u (Or.inr hu),fun v hv => (t v hv).2⟩

lemma legal_bot {k : ℕ} {A : Word} (h : ∀ a ∈ A, k < a) : Legal k A := by
  exact List.pairwise_of_forall_sublist fun {u v} hs _ => h v (hs.mem (by simp))

lemma legal_top {k : ℕ} {A : Word} (h : ∀ a ∈ A, a ≤ k) : Legal k A := by
  exact List.pairwise_of_forall_sublist fun {u v} hs hu =>
    False.elim ((not_lt_of_ge (h u (hs.mem (by simp)))) hu)

lemma avoid_top {A : Word} {m : ℕ} (ha : Below A m) :
    Avoid (A ++ [m]) ↔ Avoid A := by
  rw [avoid_cat]
  refine ⟨And.left,fun h => ⟨h,by simp [Avoid,Legal],by simp [Legal],?_⟩⟩
  rintro y hy
  obtain rfl := List.mem_singleton.mp hy
  exact List.pairwise_of_forall_sublist fun {u v} hs _ => ha u (hs.mem (by simp))

lemma avoid_split {A : Word} (B : Word) {m : ℕ} (ha : Below A m) :
    Avoid (A ++ m::B) ↔ Avoid A ∧ Avoid B ∧ Lower A B ∧ Legal m B := by
  rw [← List.singleton_append,← List.append_assoc,avoid_cat,avoid_top ha]
  constructor
  · rintro ⟨a,b,h,k⟩
    refine ⟨a,b,?_,h m (by simp)⟩
    intro x hx y hy
    exact (List.pairwise_append.mp (k y hy)).2.2 x hx m (by simp) (ha _ hx)
  · rintro ⟨a,b,h,k⟩
    refine ⟨a,b,?_,?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx|hx
      · exact legal_bot (h _ hx)
      obtain rfl := List.mem_singleton.mp hx
      exact k
    · intro y hy
      rw [List.pairwise_append]
      exact ⟨List.pairwise_of_forall_sublist fun {u v} hs _ => h u (hs.mem (by simp)) y hy,
        by simp,fun u hu _ _ _ => h _ hu _ hy⟩

lemma avoid_sorted {W : Word} (hw : W.Nodup) : Avoid W ↔ (stackSort W).Pairwise (· < ·) := by
  by_cases h : W = []
  · subst W; simp [Avoid,show stackSort [] = [] by rfl]
  obtain ⟨A,B,m,rfl,ha,hb⟩ := split_max hw h
  have hn := List.nodup_append.mp hw
  have na := hn.1
  have nb := (List.nodup_cons.mp hn.2.1).2
  have hu : Below (stackSort A ++ stackSort B) m :=
    below_cat.mpr ⟨(below_perm (s_perm na)).2 ha,(below_perm (s_perm nb)).2 hb⟩
  rw [s_cat hw ha hb,avoid_split B ha,avoid_sorted na,avoid_sorted nb,List.pairwise_append,
    List.pairwise_append]
  have hl : Lower A B ↔ Lower (stackSort A) (stackSort B) := by
    simp only [Lower,(s_perm na).mem_iff,(s_perm nb).mem_iff]
  have hle : Legal m B := legal_top fun z hz => (hb z hz).le
  rw [hl]
  exact ⟨fun ⟨a,b,l,_⟩ => ⟨⟨a,b,l⟩,by simp,fun x hx y hy => by
    obtain rfl := List.mem_singleton.mp hy
    exact hu x hx⟩,fun ⟨⟨a,b,l⟩,_⟩ => ⟨a,b,l,hle⟩⟩
termination_by W.length
decreasing_by all_goals (simp_all only [List.length_append,List.length_cons]; omega)

lemma s_map {W : Word} (hw : W.Nodup) {f : ℕ → ℕ} (hf : StrictMono f) :
    stackSort (W.map f) = (stackSort W).map f := by
  by_cases h : W = []
  · subst W; rfl
  obtain ⟨A,B,m,rfl,ha,hb⟩ := split_max hw h
  have hn := List.nodup_append.mp hw
  have hd := hw.map hf.injective
  simp only [List.map_append,List.map_cons] at hd ⊢
  rw [s_cat hd (by simpa [Below,hf.lt_iff_lt] using ha)
    (by simpa [Below,hf.lt_iff_lt] using hb),s_cat hw ha hb,
    s_map hn.1 hf,s_map (List.nodup_cons.mp hn.2.1).2 hf,List.map_append,List.map_append]
  rfl
termination_by W.length
decreasing_by all_goals (simp_all only [List.length_append,List.length_cons]; omega)

def Good (W : Word) := Avoid (stackSort W)

lemma good_map {W : Word} (hw : W.Nodup) {f : ℕ → ℕ} (hf : StrictMono f) :
    Good (W.map f) ↔ Good W := by
  rw [Good,Good,avoid_sorted (sn (hw.map hf.injective)),avoid_sorted (sn hw),s_map hw hf,
    s_map (sn hw) hf]
  simp [List.pairwise_map,hf.lt_iff_lt]

lemma avoid_end {W M : Word} {m : ℕ} (hw : W.Nodup) (he : stackSort W = M ++ [m]) :
    Below M m := by
  have h : W ≠ [] := by
    rintro rfl; simp [show stackSort [] = [] by rfl] at he
  obtain ⟨N,k,hk,hb,_⟩ := s_end hw h
  obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp (hk.symm.trans he)
  exact hb

lemma good_split {A B U : Word} {m x : ℕ}
    (hw : (A ++ m::B).Nodup) (ha : Below A m) (hb : Below B m)
    (he : stackSort A = U ++ [x]) :
    Good (A ++ m::B) ↔ Good A ∧ Good B ∧ Lower U (stackSort B) ∧ Legal x (stackSort B) := by
  have hn := List.nodup_append.mp hw
  have hu : Below (stackSort A ++ stackSort B) m := below_cat.mpr
    ⟨(below_perm (s_perm hn.1)).2 ha,(below_perm (s_perm (List.nodup_cons.mp hn.2.1).2)).2 hb⟩
  have ht := avoid_end hn.1 he
  rw [Good,Good,Good,s_cat hw ha hb,avoid_top hu,he,List.append_assoc,List.singleton_append,
    avoid_split _ ht,avoid_top ht]

open scoped Classical in
noncomputable def slots (R : Word) := R.toFinset.filter fun k => Legal k R
noncomputable def leg (W : Word) := (slots (stackSort W)).card

lemma mem_slots {k : ℕ} {R : Word} : k ∈ slots R ↔ k ∈ R ∧ Legal k R := by
  classical
  simp [slots]

lemma legal_map {k : ℕ} {f : ℕ → ℕ} (hf : StrictMono f) (R : Word) :
    Legal (f k) (R.map f) ↔ Legal k R := by simp [Legal,List.pairwise_map,hf.lt_iff_lt]

lemma slots_map {f : ℕ → ℕ} (hf : StrictMono f) (R : Word) :
    slots (R.map f) = (slots R).image f := by
  ext y
  rw [mem_slots,List.mem_map,mem_image]
  constructor
  · rintro ⟨⟨k,hk,rfl⟩,h⟩
    exact ⟨k,mem_slots.mpr ⟨hk,(legal_map hf _).mp h⟩,rfl⟩
  · rintro ⟨k,hk,rfl⟩
    have he := mem_slots.mp hk
    exact ⟨⟨k,he.1,rfl⟩,(legal_map hf _).mpr he.2⟩

lemma leg_map {W : Word} (hw : W.Nodup) {f : ℕ → ℕ} (hf : StrictMono f) :
    leg (W.map f) = leg W := by
  rw [leg,leg,s_map hw hf,slots_map hf,card_image_of_injective _ hf.injective]

lemma slots_end {R : Word} {m : ℕ} (hb : Below R m) :
    slots (R ++ [m]) = insert m (slots R) := by
  ext k
  rw [mem_slots,mem_insert,mem_slots,List.mem_append,List.mem_singleton]
  by_cases h : k = m
  · subst k
    have hl : Legal m (R ++ [m]) := legal_top (by
      intro a ha
      rcases List.mem_append.mp ha with hh|hh
      · exact (hb a hh).le
      · exact (List.mem_singleton.mp hh).le)
    simp [hl]
  simp only [h,or_false,false_or]
  refine and_congr_right fun hk => ?_
  rw [Legal,Legal,List.pairwise_append]
  refine ⟨And.left,fun hr => ⟨hr,by simp,?_⟩⟩
  intro _ _ v hv _
  obtain rfl := List.mem_singleton.mp hv
  exact hb k hk

lemma leg_end {R : Word} {m : ℕ} (hb : Below R m) :
    (slots (R ++ [m])).card = (slots R).card+1 := by
  rw [slots_end hb,card_insert_of_notMem]
  exact fun h => (lt_irrefl m) (hb m (mem_slots.mp h).1)

lemma slots_cat {A B : Word} {x : ℕ}
    (ha : Below A x) (hl : Lower A B) (hx : x ∉ B) (hk : Legal x B) :
    slots ((A ++ [x]) ++ B) = slots (A ++ [x]) ∪ ((slots B).filter (x < ·)) := by
  have hb (k : ℕ) (h : k ∈ A ++ [x]) : Legal k B := by
    rcases List.mem_append.mp h with h|h
    · exact legal_bot (hl _ h)
    · exact (List.mem_singleton.mp h).symm ▸ hk
  have hm : ∀ k ∈ A ++ [x], k ≤ x := by
    intro k h
    rcases List.mem_append.mp h with h|h
    · exact (ha _ h).le
    · exact (List.mem_singleton.mp h).le
  ext k
  rw [mem_slots,mem_union,mem_filter,mem_slots,mem_slots,List.mem_append]
  constructor
  · rintro ⟨h,hk'⟩
    obtain ⟨hp,hq,hr⟩ := List.pairwise_append.mp hk'
    rcases h with h|h
    · exact Or.inl ⟨h,hp⟩
    · have : k ≠ x := by rintro rfl; contradiction
      have hn : ¬ k < x := fun hlt => (lt_irrefl _) (hr x (by simp) k h hlt)
      exact Or.inr ⟨⟨h,hq⟩,by omega⟩
  · rintro (⟨h,hk'⟩|⟨⟨h,hk'⟩,hgt⟩)
    · refine ⟨Or.inl h,List.pairwise_append.mpr ⟨hk',hb k h,?_⟩⟩
      intro u hu v hv hlt
      rcases List.mem_append.mp h with h|h
      · exact hl k h v hv
      · have := List.mem_singleton.mp h
        have := hm u hu
        omega
    · refine ⟨Or.inr h,List.pairwise_append.mpr ⟨legal_top ?_,hk',?_⟩⟩
      · exact fun u hu => le_trans (hm u hu) hgt.le
      intro u hu v hv hlt
      have := hm u hu
      omega

lemma leg_split {A B U : Word} {m x : ℕ}
    (hw : (A ++ m::B).Nodup) (ha : Below A m) (hb : Below B m)
    (he : stackSort A = U ++ [x]) (hl : Lower U (stackSort B)) (hk : Legal x (stackSort B)) :
    leg (A ++ m::B) = leg A + ((slots (stackSort B)).filter (x < ·)).card + 1 := by
  have hn := List.nodup_append.mp hw
  have nb := (List.nodup_cons.mp hn.2.1).2
  have hu : Below (stackSort A ++ stackSort B) m := below_cat.mpr
    ⟨(below_perm (s_perm hn.1)).2 ha,(below_perm (s_perm nb)).2 hb⟩
  have ht := avoid_end hn.1 he
  have hx : x ∉ stackSort B := by
    intro h
    have hx' : x ∈ A := (s_perm hn.1).mem_iff.mp (by simp [he])
    exact hn.2.2 _ hx' _ (List.mem_cons_of_mem _ ((s_perm nb).mem_iff.mp h)) rfl
  rw [leg,leg,s_cat hw ha hb,leg_end hu,he,slots_cat ht hl hx hk,card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro k h h'
  have hlt := (mem_filter.mp h').2
  rcases List.mem_append.mp (mem_slots.mp h).1 with h|h
  · exact not_lt_of_ge (ht _ h).le hlt
  · exact not_lt_of_ge (List.mem_singleton.mp h).le hlt

def Full (n : ℕ) (W : Word) := W.Perm (List.range n)

namespace Full
variable {n : ℕ} {W : Word}
lemma nd (h : Full n W) : W.Nodup := h.nodup_iff.mpr List.nodup_range
lemma len (h : Full n W) : W.length = n := h.length_eq.trans List.length_range
lemma mem (h : Full n W) (k : ℕ) : k ∈ W ↔ k < n := h.mem_iff.trans List.mem_range
lemma lt (h : Full n W) : Below W n := fun k hk => (h.mem k).mp hk
lemma stack (h : Full n W) : Full n (stackSort W) := (s_perm h.nd).trans h
lemma mk (h : W.Nodup) (hm : ∀ k, k ∈ W ↔ k < n) : Full n W :=
  (List.perm_ext_iff_of_nodup h List.nodup_range).mpr fun z => (hm z).trans List.mem_range.symm

lemma zero (h : Full 0 W) : W = [] := List.eq_nil_of_length_eq_zero h.len

lemma last (h : Full (n+1) W) :
    ∃ U : Word, stackSort W = U ++ [n] ∧ Full n U := by
  obtain ⟨A,k,he,hb,hk,hu⟩ := s_end h.nd (by intro e; have := h.len; simp [e] at this)
  have hi := hu n ((h.mem n).mpr (by omega))
  have hk' := h.lt k hk
  have heq : k = n := by omega
  subst k
  refine ⟨A,he,?_⟩
  have hd := h.stack
  rw [he] at hd
  apply mk (List.nodup_append.mp hd.nd).1
  intro i
  have hm := hd.mem i
  simp only [List.mem_append,List.mem_singleton] at hm
  exact ⟨hb i,fun hi => ((hm.mpr (by omega)).resolve_right (by omega))⟩
end Full

lemma size_lower {U : Word} (h : U.Nodup) {y : ℕ} (hb : Below U y) : U.length ≤ y := by
  have hh : U.toFinset ⊆ range y :=
    fun i hi => mem_range.mpr (hb _ (List.mem_toFinset.mp hi))
  simpa [List.toFinset_card_of_nodup h] using card_le_card hh

/-- Every label in U is below the other labels of the full alphabet. -/
lemma full_bottom {U B : Word} {n : ℕ} (h : Full n (U ++ B)) (hl : Lower U B) :
    Full U.length U := by
  have hd := (List.nodup_append.mp h.nd).1
  have hsub : List.range U.length ⊆ U := by
    intro i hi
    have ht := List.mem_range.mp hi
    have hn := h.len
    rw [List.length_append] at hn
    rcases List.mem_append.mp ((h.mem i).mpr (by omega)) with e|e
    · exact e
    have := size_lower hd (y:=i) (fun z hz => hl _ hz i e)
    omega
  have he : Finset.range U.length = U.toFinset := eq_of_subset_of_card_le
    (fun i hi => List.mem_toFinset.mpr (hsub (List.mem_range.mpr (mem_range.mp hi))))
    (by simp [List.toFinset_card_of_nodup hd])
  exact Full.mk hd fun i => by rw [←List.mem_toFinset,←he,mem_range]

def liftLeft (k i z : ℕ) := if z+1 < k then z else z+i

def liftRight (k i z : ℕ) :=
  if k = 0 then z else k-1+z+(if z < i then 0 else 1)

lemma left_strict (k i : ℕ) : StrictMono (liftLeft k i) := by
  intro a b h
  simp only [liftLeft]
  split_ifs <;> omega

lemma right_strict (k i : ℕ) : StrictMono (liftRight k i) := by
  intro a b h
  simp only [liftRight]
  split_ifs <;> omega

def joined (n k i : ℕ) (A B : Word) :=
  A.map (liftLeft k i) ++ n :: B.map (liftRight k i)

lemma mem_left {a i z : ℕ} {A : Word} (h : Full (a+1) A) :
    z ∈ A.map (liftLeft (a+1) i) ↔ z < a ∨ z = a+i := by
  rw [List.mem_map]
  simp only [h.mem,liftLeft]
  constructor
  · rintro ⟨y,hy,rfl⟩
    split <;> omega
  · rintro (h|rfl)
    · exact ⟨z,by omega,by split <;> omega⟩
    · exact ⟨a,by omega,by split <;> omega⟩

lemma mem_right {a b i z : ℕ} {B : Word} (h : Full b B) (hi : i ≤ b) :
    z ∈ B.map (liftRight (a+1) i) ↔ a ≤ z ∧ z ≤ a+b ∧ z ≠ a+i := by
  rw [List.mem_map]
  simp only [h.mem,liftRight,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
  constructor
  · rintro ⟨y,hy,rfl⟩
    split_ifs <;> omega
  · rintro ⟨hz,hu,hne⟩
    by_cases hlt : z < a+i
    · exact ⟨z-a,by omega,by split_ifs <;> omega⟩
    · exact ⟨z-a-1,by omega,by split_ifs <;> omega⟩

lemma join_full {A B : Word} {a b n i : ℕ} (ha : Full (a+1) A) (hb : Full b B)
    (hn : n = a + b + 1) (hi : i ≤ b) : Full (n+1) (joined n (a+1) i A B) := by
  apply Full.mk
  · refine List.nodup_append.mpr ⟨ha.nd.map (left_strict _ _).injective,List.nodup_cons.mpr
      ⟨?_,hb.nd.map (right_strict _ _).injective⟩,?_⟩
    · rw [mem_right hb hi]; omega
    intro x hx y hy
    rw [mem_left ha] at hx
    rw [List.mem_cons,mem_right hb hi] at hy
    omega
  intro z
  rw [joined,List.mem_append,List.mem_cons,mem_left ha,mem_right hb hi]
  omega

lemma left_end {A : Word} {a i : ℕ} (ha : Full (a+1) A) :
    ∃ U, stackSort (A.map (liftLeft (a+1) i)) = U ++ [a+i] ∧ Full a U := by
  obtain ⟨U,he,hu⟩ := ha.last
  refine ⟨U,?_,hu⟩
  rw [s_map ha.nd (left_strict _ _),he,List.map_append]
  have hm : U.map (liftLeft (a+1) i) = U := List.map_congr_left (g:=id)
    (fun z hz => by simp [liftLeft,hu.lt _ hz]) |>.trans (List.map_id _)
  rw [hm]
  simp [liftLeft]

lemma unmap {L : Word} {n : ℕ} {f : ℕ → ℕ}
    (h : L.Perm ((List.range n).map f)) : ∃ A, Full n A ∧ A.map f = L := by
  have he : ∃ A : Word, L = A.map f ∧ A.Perm (List.range n) := by
    change Relation.Comp (fun l a => l = List.map f a) List.Perm L (List.range n)
    rw [List.eq_map_comp_perm]
    exact h
  obtain ⟨A,e,hf⟩ := he
  exact ⟨A,hf,e.symm⟩

lemma full_sides {L R : Word} {n : ℕ} (hw : Full (n+1) (L ++ n::R)) :
    Below L n ∧ Below R n ∧ L.length + R.length = n := by
  have hn := hw.len
  simp only [List.length_append,List.length_cons] at hn
  have nd := List.nodup_append.mp hw.nd
  refine ⟨?_,?_,by omega⟩
  · intro x hx
    have := hw.lt x (by simp [hx])
    have := nd.2.2 _ hx n (by simp)
    omega
  · intro x hx
    have := hw.lt x (by simp [hx])
    have hne : x ≠ n := by rintro rfl; exact (List.nodup_cons.mp nd.2.1).1 hx
    omega

lemma join_inverse {L R : Word} {n : ℕ} (hw : Full (n+1) (L ++ n::R))
    (hg : Good (L ++ n::R)) (hne : L ≠ []) :
    ∃ a i A B, L.length = a+1 ∧ i ≤ R.length ∧ Full (a+1) A ∧ Full R.length B ∧
      A.map (liftLeft (a+1) i) = L ∧ B.map (liftRight (a+1) i) = R := by
  obtain ⟨hl,hr,hsize⟩ := full_sides hw
  have hd := List.nodup_append.mp hw.nd
  obtain ⟨U,x,e,hx,hxl,_⟩ := s_end hd.1 hne
  have hu := ((good_split hw.nd hl hr e).mp hg).2.2.1
  have hv : Full (n+1) (U ++ (x::n::R)) := by
    rw [←List.singleton_append,←List.append_assoc,←e]
    exact ((s_perm hd.1).append_right _).trans hw
  have hf : Full U.length U := full_bottom hv (by
    intro u h v hv'
    simp only [List.mem_cons] at hv'
    rcases hv' with rfl|rfl|h'
    · exact hx u h
    · exact (hx u h).trans (hl _ hxl)
    · exact hu u h v ((s_perm (List.nodup_cons.mp hd.2.1).2).mem_iff.mpr h'))
  have hlen : L.length = U.length+1 := by
    rw [←(s_perm hd.1).length_eq,e,List.length_append,List.length_singleton]
  have h1 := size_lower hf.nd hx
  have h2 := hl x hxl
  let i := x-U.length
  have hi : i ≤ R.length := by unfold i; omega
  have he : U.length + i = x := Nat.add_sub_of_le h1
  have ha : Full (U.length + 1) (List.range (U.length+1)) := List.Perm.refl _
  have hb : Full R.length (List.range R.length) := List.Perm.refl _
  have hp : L.Perm ((List.range (U.length+1)).map (liftLeft (U.length+1) i)) := by
    apply (List.perm_ext_iff_of_nodup hd.1 (ha.nd.map (left_strict _ _).injective)).mpr
    intro z
    rw [←(s_perm hd.1).mem_iff,e,List.mem_append,List.mem_singleton,hf.mem,mem_left ha,he]
  obtain ⟨A,hA,hAL⟩ := unmap hp
  have hq := join_full hA hb (n:=n) (by omega) hi
  rw [joined,hAL] at hq
  have ep : (L ++ n::R).Perm (L ++ n::(List.range R.length).map (liftRight (U.length+1) i)) :=
    List.Perm.trans hw (List.Perm.symm hq)
  obtain ⟨B,hB,hBR⟩ := unmap (List.Perm.cons_inv ((List.perm_append_left_iff L).mp ep))
  exact ⟨U.length,i,A,B,hlen,hi,hA,hB,hAL,hBR⟩

noncomputable def gaps (B : Word) := insert 0 ((slots (stackSort B)).image Nat.succ)

lemma gap_lt {B : Word} {b i : ℕ} (hb : Full b B) (h : i ∈ gaps B) : i ≤ b := by
  rw [gaps,mem_insert,mem_image] at h
  rcases h with rfl | ⟨z,hz,rfl⟩
  · omega
  exact hb.stack.lt z (mem_slots.mp hz).1

lemma right_legal {B : Word} {b i : ℕ} (hb : Full b B) (a : ℕ) (hi : i ≤ b) :
    Legal (a+i) (stackSort (B.map (liftRight (a+1) i))) ↔ i ∈ gaps B := by
  rw [s_map hb.nd (right_strict _ _),gaps,mem_insert]
  cases i with
  | zero =>
    have : Legal (a+0) ((stackSort B).map (liftRight (a+1) 0)) := by
      apply legal_bot
      intro z hz
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hz
      simp [liftRight]
    exact iff_of_true this (Or.inl rfl)
  | succ i =>
    have he (z : ℕ) : a+(i+1) < liftRight (a+1) (i+1) z ↔ i < z := by
      simp only [liftRight,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
      split_ifs <;> omega
    simp [Legal,List.pairwise_map,he,mem_slots,hb.stack.mem,show i < b by omega]

def above (i : ℕ) (G : Finset ℕ) := (G.filter (i < ·)).card

lemma right_count {B : Word} {b : ℕ} (hb : Full b B) (a i : ℕ) :
    ((slots (stackSort (B.map (liftRight (a+1) i)))).filter (a+i < ·)).card =
       above i (gaps B) := by
  let f := liftRight (a+1) i
  have he (z : ℕ) : a+i < f z ↔ i < z.succ := by
    simp only [f,liftRight,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    split_ifs <;> omega
  rw [s_map hb.nd (right_strict _ _),slots_map (right_strict _ _)]
  change (((slots (stackSort B)).image f).filter (a+i < ·)).card = _
  rw [filter_image,card_image_of_injective _ (right_strict _ _).injective,above,gaps,filter_insert,
    if_neg (Nat.not_lt_zero _),filter_image,card_image_of_injective _ Nat.succ_injective]
  simp only [he]

lemma join_data {A B : Word} {a b n i : ℕ} (ha : Full (a+1) A) (hb : Full b B)
    (hn : n = a+b+1) (hi : i ≤ b) :
    (Good (joined n (a+1) i A B) ↔ Good A ∧ Good B ∧ i ∈ gaps B) ∧
    (i ∈ gaps B → leg (joined n (a+1) i A B) = leg A + above i (gaps B) + 1) := by
  have h := join_full ha hb hn hi
  unfold joined at *
  obtain ⟨hl,hr,_⟩ := full_sides h
  obtain ⟨U,he,hu⟩ := left_end (i:=i) ha
  have hlo : Lower U (stackSort (B.map (liftRight (a+1) i))) := by
    intro u hu' v hv
    have := hu.lt u hu'
    rw [s_map hb.nd (right_strict _ _),mem_right hb.stack hi] at hv
    omega
  constructor
  · rw [good_split h.nd hl hr he,good_map ha.nd (left_strict _ _),
      good_map hb.nd (right_strict _ _),right_legal hb a hi]
    simp only [hlo,true_and]
  · intro hg
    rw [leg_split h.nd hl hr he hlo ((right_legal hb a hi).mpr hg),
      leg_map ha.nd (left_strict _ _),right_count hb]

open scoped Classical in
noncomputable def words (n : ℕ) := (List.range n).permutations.toFinset.filter Good

lemma mem_words {W : Word} {n : ℕ} : W ∈ words n ↔ Full n W ∧ Good W := by
  classical
  simp [words,List.mem_permutations,Full]

lemma empty_good : Good [] := by simp [Good,Avoid,show stackSort [] = [] by rfl]
lemma empty_words : words 0 = {[]} := by
  ext W
  rw [mem_words,mem_singleton]
  exact ⟨fun h => h.1.zero,by rintro rfl; exact ⟨List.Perm.refl _,empty_good⟩⟩

noncomputable def choices (k : ℕ) (B : Word) := if k = 0 then {0} else gaps B

lemma choices_empty (k : ℕ) : choices k [] = {0} := by
  have hs : slots [] = ∅ := by ext; simp [mem_slots]
  simp [choices,gaps,show stackSort [] = [] by rfl,hs]

lemma joined_nil (n : ℕ) (B : Word) : joined n 0 0 [] B = n :: B := by
  simp [joined,show liftRight 0 0 = id by funext z; simp [liftRight]]

lemma joined_end (n : ℕ) (A : Word) : joined n n 0 A [] = A ++ [n] := by
  simp [joined,show liftLeft n 0 = id by funext z; simp [liftLeft]]

lemma base_joint {n : ℕ} {B : Word} (hb : Full n B) :
    Full (n+1) (n::B) ∧ (Good (n::B) ↔ Good B) ∧ leg (n::B) = leg B + 1 := by
  have hf : Full (n+1) (n::B) := by
    apply Full.mk (List.nodup_cons.mpr ⟨fun h => lt_irrefl n (hb.lt _ h),hb.nd⟩)
    intro z
    rw [List.mem_cons,hb.mem]
    omega
  have he := s_cat (A:=[]) (B:=B) (m:=n) hf.nd (by simp [Below]) hb.lt
  simp only [List.nil_append,show stackSort [] = [] by rfl] at he
  exact ⟨hf,by rw [Good,Good,he,avoid_top hb.stack.lt],
    by rw [leg,leg,he,leg_end hb.stack.lt]⟩

lemma joined_words {n k i : ℕ} {A B : Word} (hk : k ≤ n) (ha : A ∈ words k)
    (hb : B ∈ words (n-k)) (hi : i ∈ choices k B) :
    joined n k i A B ∈ words (n+1) := by
  obtain ⟨fa,ga⟩ := mem_words.mp ha
  obtain ⟨fb,gb⟩ := mem_words.mp hb
  cases k with
  | zero =>
    simp [choices] at hi
    subst i
    rw [fa.zero,joined_nil,mem_words]
    rw [Nat.sub_zero] at fb
    exact ⟨(base_joint fb).1,(base_joint fb).2.1.mpr gb⟩
  | succ a =>
    simp [choices] at hi
    have hu := gap_lt fb hi
    have he : n = a+(n-(a+1))+1 := by omega
    exact mem_words.mpr ⟨join_full fa fb he hu,(join_data fa fb he hu).1.mpr ⟨ga,gb,hi⟩⟩

abbrev Bundle := Σ _ : ℕ, Σ _ : Word, Σ _ : Word, ℕ

noncomputable def bundle (n : ℕ) : Finset Bundle :=
  (range (n+1)).sigma fun k => (words k).sigma fun _A =>
    (words (n-k)).sigma fun B => choices k B

def output (n : ℕ) (z : Bundle) := joined n z.1 z.2.2.2 z.2.1 z.2.2.1

lemma mem_bundle {n k i : ℕ} {A B : Word} :
    (⟨k,A,B,i⟩ : Bundle) ∈ bundle n ↔ k ≤ n ∧ A ∈ words k ∧ B ∈ words (n-k) ∧ i ∈ choices k B := by
  simp only [bundle,mem_sigma,mem_range,Nat.lt_succ_iff]

lemma output_mem {n : ℕ} {z : Bundle} (h : z ∈ bundle n) : output n z ∈ words (n+1) := by
  obtain ⟨k,A,B,i⟩ := z
  obtain ⟨hk,ha,hb,hi⟩ := mem_bundle.mp h
  exact joined_words hk ha hb hi

lemma joined_same_left {k i j : ℕ} {A A' : Word}
    (fa : Full k A) (fa' : Full k A') {B B' : Word}
    (hi : i ∈ choices k B) (hj : j ∈ choices k B')
    (he : A.map (liftLeft k i) = A'.map (liftLeft k j)) : i = j := by
  cases k with
  | zero => simp [choices] at hi hj; omega
  | succ a =>
    have hh : a+i ∈ A.map (liftLeft (a+1) i) := (mem_left fa).2 (Or.inr rfl)
    rw [he,mem_left fa'] at hh
    omega

lemma output_inj {n : ℕ} {z z' : Bundle} (hz : z ∈ bundle n) (hz' : z' ∈ bundle n)
    (he : output n z = output n z') : z = z' := by
  obtain ⟨k,A,B,i⟩ := z
  obtain ⟨j,A',B',i'⟩ := z'
  have h := (mem_words.mp (output_mem hz)).1
  have h' := (mem_words.mp (output_mem hz')).1
  obtain ⟨_,ha,_,hi⟩ := mem_bundle.mp hz
  obtain ⟨_,ha',_,hi'⟩ := mem_bundle.mp hz'
  have fa := (mem_words.mp ha).1
  have fa' := (mem_words.mp ha').1
  simp only [output,joined] at h h' he
  obtain ⟨hl,hr⟩ := top_inj (full_sides h).1 (full_sides h').1 he
  have heq := congrArg List.length hl
  simp only [List.length_map,fa.len,fa'.len] at heq
  subst j
  have hi0 := joined_same_left fa fa' hi hi' hl
  subst i'
  obtain rfl := List.map_injective_iff.mpr (left_strict k i).injective hl
  obtain rfl := List.map_injective_iff.mpr (right_strict k i).injective hr
  rfl

lemma output_surj {W : Word} {n : ℕ} (hw : W ∈ words (n+1)) :
    ∃ z ∈ bundle n, output n z = W := by
  obtain ⟨hf,hg⟩ := mem_words.mp hw
  obtain ⟨L,R,rfl⟩ := List.append_of_mem ((hf.mem n).2 (by omega))
  obtain ⟨hl,hr,hsize⟩ := full_sides hf
  by_cases hn : L = []
  · subst L
    simp only [List.nil_append] at hf hg
    have fr : Full n R := by
      apply Full.mk (List.nodup_cons.mp hf.nd).2
      intro z
      have hh := hf.mem z
      rw [List.mem_cons] at hh
      exact ⟨hr _,fun h => (hh.mpr (by omega)).resolve_left (by omega)⟩
    refine ⟨⟨0,[],R,0⟩,mem_bundle.mpr ⟨Nat.zero_le _,by simp [empty_words],?_,by simp [choices]⟩,
      joined_nil n R⟩
    simpa only [Nat.sub_zero] using mem_words.mpr ⟨fr,(base_joint fr).2.1.mp hg⟩
  obtain ⟨a,i,A,B,hlen,hi,ha,hb,hla,hrb⟩ := join_inverse hf hg hn
  have e : joined n (a+1) i A B = L ++ n::R := by rw [joined,hla,hrb]
  have he : n = a + R.length + 1 := by omega
  obtain ⟨ga,gb,hg'⟩ := (join_data ha hb he hi).1.mp (e.symm ▸ hg)
  refine ⟨⟨a+1,A,B,i⟩,mem_bundle.mpr ⟨by omega,mem_words.mpr ⟨ha,ga⟩,?_,?_⟩,e⟩
  · rw [show n-(a+1)=R.length by omega]
    exact mem_words.mpr ⟨hb,gb⟩
  · simpa [choices] using hg'

lemma sum_join (n : ℕ) {M : Type} [AddCommMonoid M] (g : Word → M) :
    ∑ W ∈ words (n+1), g W =
      ∑ k ∈ range (n+1), ∑ A ∈ words k, ∑ B ∈ words (n-k), ∑ i ∈ choices k B, g (joined n k i A B) := by
  have h : (∑ z ∈ bundle n, g (output n z)) = ∑ W ∈ words (n+1), g W := by
    apply Finset.sum_bij (fun z _ => output n z)
    · exact fun _ h => output_mem h
    · exact fun _ h _ k e => output_inj h k e
    · intro W hw
      obtain ⟨z,hz,e⟩ := output_surj hw
      exact ⟨z,hz,e⟩
    · intros; rfl
  rw [←h]
  simp only [bundle,Finset.sum_sigma,output]

lemma above_inj {G : Finset ℕ} {i j : ℕ} (hi : i ∈ G) (hj : j ∈ G)
    (he : above i G = above j G) : i = j := by
  have h (a b : ℕ) (hab : a < b) (hb : b ∈ G) : above b G < above a G := by
    apply card_lt_card
    refine ⟨?_,?_⟩
    · intro x hx
      obtain ⟨hu,hv⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hu,hab.trans hv⟩
    intro hsub
    exact lt_irrefl b (mem_filter.mp (hsub (mem_filter.mpr ⟨hb,hab⟩))).2
  rcases lt_trichotomy i j with hlt|heq|hgt
  · exact False.elim ((h i j hlt hj).ne he.symm)
  · exact heq
  exact False.elim ((h j i hgt hi).ne he)

lemma above_sum (G : Finset ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ G, f (above i G) = ∑ j ∈ range G.card, f j := by
  have h : Set.InjOn (fun i => above i G) G := fun _ hi _ hj e => above_inj hi hj e
  have he : G.image (fun i => above i G) = range G.card := by
    apply eq_of_subset_of_card_le
    · intro u hu
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
      apply mem_range.mpr
      exact card_lt_card ⟨filter_subset _ _,fun hs =>
        lt_irrefl _ (mem_filter.mp (hs hi)).2⟩
    rw [card_range,card_image_of_injOn h]
  rw [←he,sum_image h]

lemma gaps_size (B : Word) : (gaps B).card = leg B + 1 := by
  rw [gaps,card_insert_of_notMem (by simp),card_image_of_injective _ Nat.succ_injective,leg]

def combine (k a b : ℕ) (f : ℕ → ℕ) :=
  if k=0 then f (b+1) else ∑ z ∈ range (b+1), f (a+z+1)

lemma join_sum {n k : ℕ} {A B : Word} (hk : k < n) (ha : A ∈ words k)
    (hb : B ∈ words (n-k)) (f : ℕ → ℕ) :
    (∑ i ∈ choices k B, f (leg (joined n k i A B))) = combine k (leg A) (leg B) f := by
  have fa := (mem_words.mp ha).1
  have fb := (mem_words.mp hb).1
  cases k with
  | zero =>
    rw [Nat.sub_zero] at fb
    simp only [fa.zero,choices,if_true,sum_singleton,joined_nil,(base_joint fb).2.2,combine]
  | succ a =>
    simp only [choices,Nat.succ_ne_zero,if_false,combine]
    have he (i : ℕ) (hi : i ∈ gaps B) := (join_data fa fb (n:=n) (by omega) (gap_lt fb hi)).2 hi
    refine (sum_congr rfl (fun i hi => congrArg f (he i hi))).trans ?_
    rw [← gaps_size]
    exact above_sum _ (fun z => f (leg A + z + 1))

lemma join_value {n k i : ℕ} {A B : Word} (hk : k < n) (ha : A ∈ words k)
    (hb : B ∈ words (n-k)) (hi : i ∈ choices k B) :
    T (joined n k i A B) = X * T (A ++ [n]) * T B := by
  have hf := (mem_words.mp (joined_words hk.le ha hb hi)).1
  unfold joined at hf ⊢
  obtain ⟨hl,hr,_⟩ := full_sides hf
  have fa := (mem_words.mp ha).1
  have fb := (mem_words.mp hb).1
  have hn : B.map (liftRight k i) ≠ [] := by
    intro e
    have h := congrArg List.length e
    simp only [List.length_map,fb.len,List.length_nil] at h
    omega
  rw [t_hook hr hn hf.nd, t_map fb.nd (right_strict _ _)]
  have H : Below A n := fun z hz => lt_trans (fa.lt z hz) hk
  have hs := t_shift (fa.nd.map (left_strict k i).injective) hl
  rw [fert_map fa.nd (left_strict _ _),t_map fa.nd (left_strict _ _),t_shift fa.nd H] at hs
  have he : X * T (A ++ [n]) = X * T (A.map (liftLeft k i) ++ [n]) := by
    ext j
    have h := congrArg (coeff j) hs
    simp only [map_add] at h
    exact Nat.add_left_cancel h
  rw [he]

noncomputable def total (n t : ℕ) (f : ℕ → ℕ) :=
  ∑ W ∈ words n, coeff t (T W) * f (leg W)

lemma total_zero (t : ℕ) (f : ℕ → ℕ) : total 0 t f = catalan t * f 0 := by
  have he : leg [] = 0 := by
    have h : slots [] = ∅ := by ext; simp [mem_slots]
    simp [leg,show stackSort [] = [] by rfl,h]
  simp [total,empty_words,he]

lemma total_end {A : Word} {n : ℕ} (ha : A ∈ words n) :
    leg (A ++ [n]) = leg A + 1 := by
  have hf := (mem_words.mp ha).1
  rw [leg,leg,s_top hf.nd hf.lt,leg_end hf.stack.lt]

lemma mixed_coeff {A B : Word} {n : ℕ} (ha : A.Nodup) (hl : Below A n) (t : ℕ) :
    coeff t ((X : PowerSeries ℕ) * T (A ++ [n]) * T B) =
      ∑ j ∈ range t, coeff (j+1) (T A) * coeff (t-1-j) (T B) := by
  have hd (j : ℕ) : coeff (j+1) (T A) = coeff j (T (A ++ [n])) := by
    rw [t_shift ha hl,map_add,coeff_succ_C,zero_add,coeff_succ_X_mul]
  cases t with
  | zero => simp
  | succ t =>
    rw [mul_assoc,coeff_succ_X_mul,coeff_mul,Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (T (A ++ [n])) * coeff j (T B))]
    simp only [hd,Nat.add_sub_cancel]

lemma total_succ (n t : ℕ) (f : ℕ → ℕ) :
    total (n+1) t f =
    total n (t+1) (fun a => f (a+1)) +
      ∑ k ∈ range n, ∑ j ∈ range t, total k (j+1) fun a =>
        total (n-k) (t-1-j) fun b => combine k a b f := by
  unfold total
  rw [sum_join,sum_range_succ,add_comm]
  congr 1
  · simp only [Nat.sub_self,empty_words,sum_singleton,choices_empty,joined_end]
    apply sum_congr rfl
    intro A ha
    have hf := (mem_words.mp ha).1
    rw [total_end ha,t_shift hf.nd hf.lt,map_add,coeff_succ_C,zero_add,coeff_succ_X_mul]
  apply sum_congr rfl
  intro k hk
  have hkn := mem_range.mp hk
  rw [Finset.sum_comm (s:=range t)]
  apply sum_congr rfl
  intro A ha
  have fa := (mem_words.mp ha).1
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s:=range t)]
  apply sum_congr rfl
  intro B hb
  simp_rw [← mul_assoc,← Finset.sum_mul,← mixed_coeff fa.nd
    (show Below A n from fun z hz => lt_trans (fa.lt z hz) hkn),← join_sum hkn ha hb,
    Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [join_value hkn ha hb hi]

lemma sort_three {n : ℕ} {W : Word} (hw : Full n W) :
    stackSort (stackSort (stackSort W)) = List.range n ↔ Good (stackSort W) := by
  rw [Good,avoid_sorted hw.stack.stack.nd]
  exact ⟨fun e => e.symm ▸ List.pairwise_lt_range,
    fun hp => List.Perm.eq_of_pairwise (fun _ _ _ _ ha hb => False.elim (lt_asymm ha hb))
      hp List.pairwise_lt_range hw.stack.stack.stack⟩

lemma count_three (n : ℕ) : A134664 n = total n 0 (fun _ => 1) := by
  classical
  let D := (List.range n).permutations.toFinset.filter fun W => stackSort (stackSort (stackSort W)) = List.range n
  let E := (words n).sigma fiber
  have hm {W : Word} : W ∈ D ↔ Full n W ∧ stackSort (stackSort (stackSort W)) = List.range n := by
    simp [D,Full,List.mem_permutations]
  have hc : E.card = D.card := by
    apply Finset.card_bij (fun z _ => z.2)
    · rintro ⟨W,V⟩ h
      obtain ⟨wh,vh⟩ := mem_sigma.mp h
      obtain ⟨hw,gw⟩ := mem_words.mp wh
      obtain ⟨hp,he⟩ := mem_fiber.mp vh
      have fv : Full n V := hp.trans hw
      exact hm.mpr ⟨fv,(sort_three fv).mpr (by rwa [he])⟩
    · rintro ⟨W,V⟩ hz ⟨Y,U⟩ hu e
      change V = U at e
      subst U
      have h := (mem_fiber.mp (mem_sigma.mp hz).2).2
      have k := (mem_fiber.mp (mem_sigma.mp hu).2).2
      obtain rfl := h.symm.trans k
      rfl
    · intro V hv
      obtain ⟨fv,sv⟩ := hm.mp hv
      exact ⟨⟨stackSort V,V⟩,mem_sigma.mpr ⟨mem_words.mpr ⟨fv.stack,(sort_three fv).mp sv⟩,
        fiber_of_s fv.nd rfl⟩,rfl⟩
  change D.card = _
  rw [←hc]
  simp [E,total,t_zero,fert,Finset.card_sigma]

lemma leg_bound {W : Word} {n : ℕ} (hw : Full n W) : leg W ≤ n := by
  classical
  calc
    _ ≤ (stackSort W).toFinset.card := Finset.card_filter_le _ _
    _ = n := (List.toFinset_card_of_nodup hw.stack.nd).trans hw.stack.len

/-- Coefficients live in independent 32-bit fields. An entire unnormalized
diagonal sum has less than 2^32 terms, including multiplicities. -/
abbrev base : ℕ := 4294967296
def digit (z i : ℕ) := (z >>> (32*i)) % base
def brush : ℕ → ℕ
  | 0 => 0
  | n+1 => 1 + base * brush n

lemma digit_zero (z : ℕ) : digit z 0 = z % base := by simp [digit]

lemma digit_succ (z i : ℕ) : digit z (i+1) = digit (z / base) i := by
  unfold digit
  rw [show 32*(i+1)=32+32*i by omega,Nat.shiftRight_add,Nat.shiftRight_eq_div_pow z 32]

lemma digit_cons {a : ℕ} (ha : a < base) (n : ℕ) :
    digit (a + base*n) 0 = a ∧ ∀ i, digit (a + base*n) (i+1) = digit n i := by
  constructor
  · rw [digit_zero,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]
  intro i
  rw [digit_succ,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt ha,zero_add]

lemma digit_brush (d i : ℕ) (hi : i < d) : digit (brush d) i = 1 := by
  induction d generalizing i with
  | zero => omega
  | succ d ih =>
    rw [brush]
    have hh := digit_cons (by decide : 1 < base) (brush d)
    cases i with
    | zero => exact hh.1
    | succ i => exact (hh.2 i).trans (ih i (by omega))

lemma brushed (z d i : ℕ) (hi : i < d) :
    digit (z &&& brush d) i = digit z i % 2 := by
  have he : digit (z &&& brush d) i = digit z i &&& digit (brush d) i := by
    unfold digit
    rw [Nat.shiftRight_and_distrib]
    exact Nat.and_mod_two_pow (n:=32)
  rw [he,digit_brush _ _ hi]
  exact Nat.and_two_pow_sub_one_eq_mod _ 1

def bake (d : ℕ) (c : ℕ → ℕ) := ∑ i ∈ range d, c i * base^i

lemma bake_step (d : ℕ) (c : ℕ → ℕ) :
    bake (d+1) c = c 0 + base * bake d (fun i => c (i+1)) := by
  rw [bake,bake,sum_range_succ',pow_zero,mul_one,add_comm,Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [pow_succ]; ring

lemma digit_bake {d : ℕ} {c : ℕ → ℕ} (h : ∀ j < d, c j < base) (i : ℕ) (hi : i < d) :
    digit (bake d c) i = c i := by
  induction d generalizing i c with
  | zero => omega
  | succ d ih =>
    rw [bake_step]
    have hh := digit_cons (h 0 (by omega)) (bake d (fun j => c (j+1)))
    cases i with
    | zero => exact hh.1
    | succ i => exact (hh.2 i).trans (ih (c:=fun j => c (j+1))
        (fun j hj => h _ (by omega)) i (by omega))

lemma bake_digit (d z : ℕ) (hz : z < base^d) : bake d (digit z) = z := by
  induction d generalizing z with
  | zero => simp [bake] at *; omega
  | succ d ih =>
    rw [bake_step,digit_zero]
    simp only [digit_succ]
    rw [ih _ ((Nat.div_lt_iff_lt_mul (by decide : 0 < base)).mpr (by rwa [←pow_succ])),
      Nat.mod_add_div]

abbrev Weight := (ℕ → ℕ) → ℕ
def unitAt (i j : ℕ) := if i=j then 1 else 0
def Table (d : ℕ) (F : Weight) : Prop :=
  ∀ f, F f = ∑ i ∈ range (d+1), F (unitAt i) * f i

def mass (F : Weight) := F (fun _ => 1)

lemma Table.point {d i : ℕ} (hi : i ≤ d) (c : ℕ) :
    Table d (fun f => c * f i) := by
  intro f
  simp [unitAt,hi]

lemma Table.sum {ι : Type} {d : ℕ} {s : Finset ι} {F : ι → Weight}
    (h : ∀ k ∈ s, Table d (F k)) : Table d (fun f => ∑ k ∈ s, F k f) := by
  intro f
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm (s:=range (d+1))]
  exact Finset.sum_congr rfl fun k hk => h k hk f

lemma Table.scale {d : ℕ} {F : Weight} (h : Table d F) (c : ℕ) :
    Table d (fun f => c * F f) := by
  intro f
  dsimp only
  rw [h f,Finset.mul_sum]
  simp only [mul_assoc]

lemma Table.nest {d e : ℕ} {F : Weight} {G : ℕ → Weight}
    (h : Table d F) (hg : ∀ i ≤ d, Table e (G i)) :
    Table e (fun f => F (fun i => G i f)) := by
  have he : (fun f => F (fun i => G i f)) =
      (fun f => ∑ i ∈ range (d+1), F (unitAt i) * G i f) := by
    funext f
    exact h _
  rw [he]
  exact Table.sum (F:=fun i f => F (unitAt i)*G i f)
    fun i hi => (hg i (Nat.le_of_lt_succ (mem_range.mp hi))).scale _

lemma Table.add {d : ℕ} {F G : Weight} (h : Table d F) (k : Table d G) :
    Table d (fun f => F f + G f) := by
  intro f
  dsimp only
  rw [h f,k f]
  simp only [add_mul,Finset.sum_add_distrib]

lemma Table.expand {d : ℕ} {F : Weight} (h : Table d F) :
    F (fun i => base^i) = bake (d+1) (fun i => F (unitAt i)) := h _

lemma Table.bound {d : ℕ} {F : Weight} (h : Table d F) {i : ℕ} (hi : i < d+1) :
    F (unitAt i) ≤ mass F := by
  unfold mass
  rw [h (fun _ => 1)]
  simp only [mul_one]
  exact single_le_sum (f:=fun j => F (unitAt j)) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)

lemma mod_sum {ι : Type} {s : Finset ι} {f g : ι → ℕ}
    (h : ∀ i ∈ s, f i ≡ g i [MOD 2]) :
    (∑ i ∈ s, f i) ≡ (∑ i ∈ s, g i) [MOD 2] := by
  classical
  induction s using Finset.induction with
  | empty => simp [Nat.ModEq]
  | @insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

def readAt (d z : ℕ) : Weight := fun f => ∑ i ∈ range (d+1), digit z i * f i
def Written (d z : ℕ) (F : Weight) :=
  z < base^(d+1) ∧ (∀ i ≤ d, digit z i ≤ 1) ∧ ∀ f, readAt d z f ≡ F f [MOD 2]

lemma brush_lt (d : ℕ) : brush d < base^d := by
  induction d with
  | zero => simp [brush]
  | succ d ih =>
    rw [brush,pow_succ]
    unfold base at *; omega

lemma normalize {d z : ℕ} {F : Weight} (h : Table d F) (hu : mass F < base)
    (hz : z = F (fun i => base^i)) :
    Written d (z &&& brush (d+1)) F := by
  have he (i : ℕ) (hi : i < d+1) :
      digit (z &&& brush (d+1)) i = F (unitAt i)%2 := by
    rw [brushed _ _ _ hi,hz,h.expand,digit_bake (fun j hj => (h.bound hj).trans_lt hu) i hi]
  refine ⟨Nat.and_le_right.trans_lt (brush_lt _),fun i hi => ?_,?_⟩
  · rw [he i (by omega)]; omega
  intro f
  rw [readAt,h f]
  apply mod_sum
  intro i hi
  rw [he _ (mem_range.mp hi)]
  exact Nat.ModEq.mul_right _ (Nat.mod_modEq _ _)

lemma read_table (d z : ℕ) : Table d (readAt d z) := by
  unfold readAt
  exact Table.sum (F:=fun i f => digit z i * f i) fun i hi =>
    Table.point (Nat.le_of_lt_succ (mem_range.mp hi)) _

lemma read_mass {d z : ℕ} {F : Weight} (h : Written d z F) : mass (readAt d z) ≤ d+1 := by
  unfold mass readAt
  simp only [mul_one]
  calc
    _ ≤ ∑ _i ∈ range (d+1), 1 := sum_le_sum fun i hi => h.2.1 i (by simpa using hi)
    _ = _ := by simp

lemma read_base {d z : ℕ} {F : Weight} (h : Written d z F) :
    readAt d z (fun i => base^i) = z := bake_digit _ _ h.1

lemma Written.swap {d z : ℕ} {F G : Weight} (h : Written d z F)
    (e : ∀ g, F g ≡ G g [MOD 2]) : Written d z G :=
  ⟨h.1,h.2.1,fun f => (h.2.2 f).trans (e f)⟩

lemma total_mod {n t : ℕ} {f g : ℕ → ℕ} (h : ∀ i ≤ n, f i ≡ g i [MOD 2]) :
    total n t f ≡ total n t g [MOD 2] := by
  apply mod_sum
  intro W hw
  exact (h _ (leg_bound (mem_words.mp hw).1)).mul_left _

/-- Evaluate against the lower tail of the label set. The shift passes
one field to the right, and the low bit of the previous result supplies
the accumulated parity. -/
def cumulative : ℕ → ℕ → ℕ
  | 0,z => z%2
  | d+1,z =>
    let v := cumulative d (z/base)
    (z+v)%2 + base*v

lemma cum_lt (d z : ℕ) : cumulative d z < base^(d+1) := by
  induction d generalizing z with
  | zero => rw [cumulative,pow_one]; unfold base; omega
  | succ d ih =>
    rw [cumulative,pow_succ]
    have := ih (z/base)
    unfold base at *
    omega

lemma cum_digits (d z i : ℕ) (hi : i ≤ d) : digit (cumulative d z) i ≤ 1 := by
  induction d generalizing z i with
  | zero =>
    obtain rfl : i = 0 := by omega
    rw [cumulative,digit_zero]
    unfold base; omega
  | succ d ih =>
    rw [cumulative]
    have hh := digit_cons (show (z + cumulative d (z/base))%2 < base by unfold base; omega)
      (cumulative d (z/base))
    cases i with
    | zero => rw [hh.1]; omega
    | succ i => rw [hh.2]; exact ih _ _ (by omega)

def upto (f : ℕ → ℕ) (k : ℕ) := ∑ j ∈ range (k+1), f j

lemma upto_succ (f : ℕ → ℕ) (k : ℕ) : upto f (k+1) = upto (fun i => f (i+1)) k + f 0 :=
  sum_range_succ' _ _

lemma read_step (d z : ℕ) (f : ℕ → ℕ) :
    readAt (d+1) z f = readAt d (z/base) (fun i => f (i+1)) + digit z 0*f 0 := by
  rw [readAt,sum_range_succ',readAt]
  simp only [digit_succ]

lemma read_add (d z : ℕ) (f g : ℕ → ℕ) :
    readAt d z (fun i => f i + g i) = readAt d z f + readAt d z g := by
  simp only [readAt,mul_add,sum_add_distrib]

lemma read_const (d z c : ℕ) :
    readAt d z (fun _ => c) = readAt d z (fun _ => 1) * c := by
  simp [readAt,Finset.sum_mul]

lemma read_zero (z : ℕ) : digit z 0 ≡ z [MOD 2] := by
  rw [digit_zero]
  exact Nat.mod_mod_of_dvd z (by decide : 2 ∣ base)

lemma cumulative_total (d z : ℕ) :
    cumulative d z ≡ readAt d z (fun _ => 1) [MOD 2] := by
  induction d generalizing z with
  | zero =>
    simp only [cumulative,readAt,mul_one]
    exact (Nat.mod_modEq z 2).trans (read_zero z).symm
  | succ d ih =>
    rw [cumulative,read_step,mul_one,add_comm _ (digit z 0)]
    have hx : base * cumulative d (z/base) ≡ 0 [MOD 2] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (by decide) _)
    have hv := (Nat.mod_modEq (z + cumulative d (z/base)) 2).trans
      ((read_zero z).symm.add (ih _))
    simpa using hv.add hx

lemma read_cumulative (d z : ℕ) (f : ℕ → ℕ) :
    readAt d (cumulative d z) f ≡ readAt d z (upto f) [MOD 2] := by
  induction d generalizing z f with
  | zero =>
    simp only [readAt,upto]
    exact ((read_zero _).trans ((cumulative_total 0 z).trans (by
      simp [readAt,Nat.ModEq]))).mul_right _
  | succ d ih =>
    have hs : cumulative (d+1) z / base = cumulative d (z/base) := by
      rw [cumulative,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt (by unfold base; omega),zero_add]
    have he : (fun i => upto f (i+1)) = fun i => upto (fun j => f (j+1)) i + f 0 :=
      funext (upto_succ f)
    rw [read_step,hs,read_step (z:=z),he,read_add,read_const,show upto f 0 = f 0 by simp [upto],
      add_assoc,←add_mul]
    have hz := (read_zero _).trans (cumulative_total (d+1) z)
    rw [read_step,mul_one] at hz
    exact (ih _ _).add (hz.mul_right _)

lemma cum_written {d z : ℕ} {F : Weight} (h : Written d z F) :
    Written d (cumulative d z) (fun f => F (upto f)) :=
  ⟨cum_lt d z,fun i hi => cum_digits d z i hi,
    fun f => (read_cumulative d z f).trans (h.2.2 _)⟩

/-- The pair held for each state is the leg distribution and its suffix
sums, both taken modulo two. -/
abbrev RowEntry := ℕ × ℕ
def correct (n t : ℕ) (v : RowEntry) :=
  Written n v.1 (total n t) ∧ Written n v.2 (fun f => total n t (upto f))
def evalPair (k : ℕ) (v : RowEntry) := if k = 0 then v.1 else v.2

lemma evalPair_correct {a b j l : ℕ} {u v : RowEntry}
    (hu : correct a j u) (hv : correct b l v) (f : ℕ → ℕ) :
    readAt a u.1 (fun i => readAt b (evalPair a v) (fun r => f (i+r+1))) ≡
      total a j (fun i => total b l fun r => combine a i r f) [MOD 2] := by
  refine (hu.1.2.2 _).trans ?_
  apply total_mod
  intro i hi
  by_cases h : a = 0
  · have he : i = 0 := by omega
    rw [evalPair,if_pos h,he]
    simpa [combine,h] using hv.1.2.2 (fun r => f (r+1))
  · rw [evalPair,if_neg h]
    simp only [combine,if_neg h]
    exact hv.2.2.2 (fun r => f (i+r+1))

lemma evalPair_written {a b l : ℕ} {v : RowEntry}
    (hv : correct b l v) :
    Written b (evalPair a v) (fun f => if a=0 then total b l f else total b l (upto f)) := by
  by_cases h : a=0
  · simpa [evalPair,h] using hv.1
  · simpa [evalPair,h] using hv.2

def allPairs (n t : ℕ) (db : ℕ → ℕ → RowEntry) : Weight := fun f =>
  readAt n (db n (t+1)).1 (fun a => f (a+1)) +
    ∑ k ∈ range n, ∑ j ∈ range t,
      readAt k (db k (j+1)).1 fun i =>
        readAt (n-k) (evalPair k (db (n-k) (t-1-j))) fun r => f (i+r+1)

lemma table_pairs (n t : ℕ) (db : ℕ → ℕ → RowEntry) : Table (n+1) (allPairs n t db) := by
  unfold allPairs
  apply Table.add
  · refine (read_table n _).nest (G:=fun a f => f (a+1)) ?_
    exact fun a ha => by simpa only [one_mul] using
      (Table.point (d:=n+1) (i:=a+1) (by omega) 1)
  apply Table.sum
  intro k hk
  apply Table.sum
  intro j hj
  refine (read_table k _).nest (G:=fun i f =>
    readAt (n-k) (evalPair k (db (n-k) (t-1-j))) fun r => f (i+r+1)) ?_
  intro i hi
  refine (read_table (n-k) _).nest (G:=fun r f => f (i+r+1)) ?_
  intro r hr
  have := mem_range.mp hk
  simpa only [one_mul] using Table.point (d:=n+1) (i:=i+r+1) (by omega) 1

def Before (n t : ℕ) (db : ℕ → ℕ → RowEntry) :=
  correct n (t+1) (db n (t+1)) ∧
  ∀ k < n, ∀ j < t, correct k (j+1) (db k (j+1)) ∧
    correct (n-k) (t-1-j) (db (n-k) (t-1-j))

lemma mass_pairs {n t : ℕ} {db : ℕ → ℕ → RowEntry} (h : Before n t db)
    (hn : n < 100) (ht : t < 100) : mass (allPairs n t db) < base := by
  unfold mass allPairs
  refine lt_of_le_of_lt (Nat.add_le_add (read_mass h.1.1)
    (show _ ≤ ∑ _k ∈ range n, ∑ _j ∈ range t, (100:ℕ)*100 from ?_)) ?_
  · apply sum_le_sum
    intro k hk
    have hkn := mem_range.mp hk
    apply sum_le_sum
    intro j hj
    obtain ⟨hu,hv⟩ := h.2 k hkn j (mem_range.mp hj)
    rw [read_const]
    have hx := read_mass hu.1
    have hy := read_mass (evalPair_written (a:=k) hv)
    exact Nat.mul_le_mul (hx.trans (by omega)) (hy.trans (by omega))
  · simp only [sum_const,card_range,smul_eq_mul]
    have ha := Nat.mul_le_mul (show n ≤ 100 by omega)
      (Nat.mul_le_mul_right (100*100) (show t ≤ 100 by omega))
    unfold base
    omega

lemma pairs_mod {n t : ℕ} {db : ℕ → ℕ → RowEntry} (h : Before n t db)
    (f : ℕ → ℕ) : allPairs n t db f ≡ total (n+1) t f [MOD 2] := by
  rw [total_succ]
  apply Nat.ModEq.add (h.1.1.2.2 _)
  apply mod_sum
  intro k hk
  apply mod_sum
  intro j hj
  obtain ⟨hu,hv⟩ := h.2 k (mem_range.mp hk) j (mem_range.mp hj)
  exact evalPair_correct hu hv f

def addUp (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => addUp f n + f n

lemma addUp_eq (f : ℕ → ℕ) (n : ℕ) : addUp f n = ∑ k ∈ range n, f k := by
  induction n with
  | zero => simp [addUp]
  | succ n ih => rw [addUp,ih,sum_range_succ]

def calculate (n t : ℕ) (db : ℕ → ℕ → RowEntry) :=
  let u := (db n (t+1)).1
  let v := addUp (fun k =>
    addUp (fun j => (db k (j+1)).1 * evalPair k (db (n-k) (t-1-j))) t) n
  (base * (u+v)) &&& brush (n+2)

lemma read_mul (n z c : ℕ) (g : ℕ → ℕ) :
    readAt n z (fun i => c*g i) = c*readAt n z g := by
  rw [readAt,readAt,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma pairs_eval {n t : ℕ} {db : ℕ → ℕ → RowEntry} (h : Before n t db) :
    calculate n t db = allPairs n t db (fun i => base^i) &&& brush (n+2) := by
  unfold calculate allPairs
  simp only [addUp_eq]
  congr 1
  rw [mul_add,Finset.mul_sum]
  congr 1
  · have e : (fun i => base^(i+1)) = fun i => base * base^i := by funext i; rw [pow_succ,mul_comm]
    rw [e,read_mul,read_base h.1.1]
  apply sum_congr rfl
  intro k hk
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  obtain ⟨hu,hv⟩ := h.2 k (mem_range.mp hk) j (mem_range.mp hj)
  have hz := read_base (evalPair_written (a:=k) hv)
  have he (i : ℕ) :
      readAt (n-k) (evalPair k (db (n-k) (t-1-j))) (fun r => base^(i+r+1)) =
        (base*evalPair k (db (n-k) (t-1-j)))*base^i := by
    have eq : (fun r => base^(i+r+1)) = fun r => (base*base^i)*base^r := by
      funext r
      rw [pow_succ,pow_add]; ring
    rw [eq,read_mul,hz]; ring
  simp only [he]
  rw [read_mul,read_base hu.1]
  ring

lemma calculated {n t : ℕ} {db : ℕ → ℕ → RowEntry} (h : Before n t db)
    (hn : n < 100) (ht : t < 100) :
    Written (n+1) (calculate n t db) (total (n+1) t) := by
  rw [pairs_eval h]
  exact (normalize (table_pairs n t db) (mass_pairs h hn ht) rfl).swap (pairs_mod h)

def catCheck (db : ℕ → ℕ → RowEntry) : ℕ → ℕ
  | 0 => 1
  | m+1 => addUp (fun j => (db 0 j).1 * (db 0 (m-j)).1) (m+1) % 2

def checkAll (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | m+1 => p m && checkAll p m

lemma checkAll_ok {p : ℕ → Bool} {m : ℕ} (h : checkAll p m = true)
    {i : ℕ} (hi : i < m) : p i = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [checkAll,Bool.and_eq_true] at h
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hlt
    · exact h.1
    exact ih h.2 hlt

def audit (db : ℕ → ℕ → RowEntry) (n t : ℕ) :=
  let v := db n t
  (v.1 == (match n with
    | 0 => catCheck db t
    | k+1 => calculate k t db)) && (v.2 == cumulative n v.1)

def diagonal (db : ℕ → ℕ → RowEntry) (m : ℕ) :=
  checkAll (fun n => audit db n (m-n)) (m+1)

lemma head_parity {db : ℕ → ℕ → RowEntry} {t : ℕ}
    (h : correct 0 t (db 0 t)) :
    (db 0 t).1 ≡ catalan t [MOD 2] := by
  have hh := h.1.2.2 (fun _ => 1)
  simp only [readAt,Nat.zero_add,range_one,sum_singleton,total_zero,mul_one] at hh
  exact (read_zero _).symm.trans hh

lemma cat_ok {db : ℕ → ℕ → RowEntry} {t : ℕ}
    (h : ∀ s < t, correct 0 s (db 0 s)) :
    Written 0 (catCheck db t) (total 0 t) := by
  have he : catCheck db t ≤ 1 ∧ catCheck db t ≡ catalan t [MOD 2] := by
    cases t with
    | zero => simp [catCheck,Nat.ModEq]
    | succ m =>
      rw [catCheck,catalan_succ',Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => catalan i * catalan j),addUp_eq]
      refine ⟨by omega,(Nat.mod_modEq _ 2).trans ?_⟩
      apply mod_sum
      intro j hj
      exact (head_parity (h _ (mem_range.mp hj))).mul (head_parity (h _ (by omega)))
  have h0 : catCheck db t < base := lt_of_le_of_lt he.1 (by decide)
  have hd : digit (catCheck db t) 0 = catCheck db t := by
    rw [digit_zero,Nat.mod_eq_of_lt h0]
  refine ⟨by simpa using h0,?_,?_⟩
  · intro i hi
    obtain rfl : i=0 := by omega
    exact hd.le.trans he.1
  · intro f
    simp only [readAt,Nat.zero_add,range_one,sum_singleton,total_zero,hd]
    exact he.2.mul_right _

lemma audited {db : ℕ → ℕ → RowEntry}
    (h : ∀ m < 100, diagonal db m = true)
    (n t : ℕ) (hl : n+t < 100) : correct n t (db n t) := by
  have ha : audit db n t = true := by
    have hh := checkAll_ok (p:=fun i => audit db i (n+t-i)) (m:=n+t+1)
      (h _ hl) (i:=n) (by omega)
    simpa using hh
  unfold audit at ha
  simp only [Bool.and_eq_true,beq_iff_eq] at ha
  have hc : Written n (db n t).1 (total n t) := by
    rw [ha.1]
    cases n with
    | zero =>
      apply cat_ok
      intro s hs
      exact audited h 0 s (by omega)
    | succ n =>
      refine calculated (n:=n) (t:=t) (db:=db) ?_ (by omega) (by omega)
      refine ⟨audited h n (t+1) (by omega),?_⟩
      intro k hk j hj
      exact ⟨audited h _ _ (by omega),audited h _ _ (by omega)⟩
  exact ⟨hc,ha.2.symm ▸ cum_written hc⟩
termination_by (n+t,n)
decreasing_by all_goals simp_wf; all_goals omega

def readAnswer (db : ℕ → ℕ → RowEntry) (m : ℕ) :=
  addUp (fun j => addUp (fun i => digit (db (j+1) 0).1 i) (j+2) % 2) m

lemma readAnswer_ok {db : ℕ → ℕ → RowEntry} (h : ∀ m < 100, diagonal db m = true)
    {m : ℕ} (hm : m < 100) : readAnswer db m = A324918 m := by
  rw [readAnswer,addUp_eq,A324918]
  have he : Icc 1 m = (range m).image Nat.succ := by
    ext i
    simp only [mem_Icc,mem_image,mem_range]
    constructor
    · intro hi
      exact ⟨i-1,by omega,by omega⟩
    rintro ⟨j,hj,rfl⟩
    omega
  rw [he,sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
  apply sum_congr rfl
  intro j hj
  have hjm := mem_range.mp hj
  have hh := (audited h (j+1) 0 (by omega)).1.2.2 (fun _ => 1)
  rw [addUp_eq,count_three]
  simp only [readAt,mul_one,Nat.ModEq] at hh
  exact hh

/-- Packed odd diagonals. The kernel checks these values against the recurrence. -/
def data (m : ℕ) : ℕ :=
  if m < 51 then
    if m < 25 then
      if m < 13 then
        if m < 7 then
          if m < 3 then
            0x20000000000000000000000001
          else
            if m < 5 then
              0x20000000000000000000000001
            else
              0x300000000000000000000000018000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000000000
        else
          if m < 9 then
            0x180000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000020000000000000000000000001
          else
            if m < 11 then
              0x34000000000000000000000001a000000000000000000000000d0000000000000000000000000000000000000000000000000200000000000000000000000018000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000000000
            else
              0x2a0000000000000000000000018000000000000000000000000100000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
      else
        if m < 19 then
          if m < 15 then
            0x3d000000000000000000000001e800000000000000000000000f4000000000000000000000006400000000000000000000003cc000000000000000000000003800000000000000000000000dc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
          else
            if m < 17 then
              0x40000000000000000000000002000000000000000000000001f000000000000000000000000000000000000000000000000054000000000000000000000000000000000000000000000002ac000000000000000000000000000000000000000000000000cc000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000020000000000000000000000001
            else
              0x30b9000000000000000000000185c8000000000000000000000c2c4000000000000000000000066400000000000000000000031b400000000000000000000001940000000000000000000000044000000000000000000000000000000000000000000000002a00000000000000000000000198000000000000000000000000c000000000000000000000000000000000000000000000000200000000000000000000000018000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000000000
        else
          if m < 21 then
            0x15000000000000000000000000a80000000000000000000028af400000000000000000000187dc000000000000000000000078400000000000000000000000200000000000000000000000164000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000008c000000000000000000000018000000000000000000000000100000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
          else
            if m < 23 then
              0x33edd0000000000000000000019f6e800000000000000000000cfbd40000000000000000000007704000000000000000000000f04000000000000000000000001ac000000000000000000000c7c00000000000000000000000014000000000000000000000333c000000000000000000000006400000000000000000000000bc000000000000000000000006400000000000000000000003cc000000000000000000000003800000000000000000000000dc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
            else
              0x10500000000000000000000000828000000000000000000019f2cc00000000000000000000000ec00000000000000000000c76ec00000000000000000000000a80000000000000000000028fd80000000000000000000018000000000000000000000000000400000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000580000000000000000000000000000000000000000000000022c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    else
      if m < 37 then
        if m < 31 then
          if m < 27 then
            0x479c50000000000000000000023ce28000000000000000000011efb4000000000000000000001da9c000000000000000000011749c000000000000000000019bbbc00000000000000000000c7d280000000000000000000000118000000000000000000003775c0000000000000000000000534000000000000000000000054400000000000000000000006640000000000000000000003114000000000000000000000018c000000000000000000000004800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
          else
            if m < 29 then
              0x114d00000000000000000000008a6800000000000000000002038940000000000000000000019fc40000000000000000000101e000000000000000000000000a1400000000000000000001153bc000000000000000000000183000000000000000000000004d4000000000000000000000000000000000000000000000007b8000000000000000000000065c0000000000000000000000704000000000000000000000002000000000000000000000001f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
            else
              0x2c718000000000000000000001638c000000000000000000000b96400000000000000000000191ef0000000000000000000033c9f400000000000000000003ab5b000000000000000000001c46540000000000000000000000cc4000000000000000000003dd64000000000000000000000498800000000000000000000088f40000000000000000000007790000000000000000000000f38c000000000000000000000017c000000000000000000000c780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
        else
          if m < 33 then
            0x4108c0000000000000000000020846000000000000000000000e5bc8000000000000000000000f8c800000000000000000002a57e4000000000000000000000a01000000000000000000002ca398000000000000000000000024c00000000000000000000c6ecc000000000000000000000029c000000000000000000008bdc400000000000000000000000ec00000000000000000000c76a400000000000000000000000a80000000000000000000028d400000000000000000000000000000000000000000000000c0c0000000000000000000000000000000000000000000000000880000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000cc000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000020000000000000000000000001
          else
            if m < 35 then
              0x300aec500000000000000000018057628000000000000000000c00bb1c0000000000000000000055004000000000000000000300714280000000000000000000257e8c00000000000000000003641cc0000000000000000000013e5800000000000000000031b3f60000000000000000000019145c00000000000000000000d920c000000000000000000001db2c0000000000000000000114f34000000000000000000019bf9c00000000000000000000c73b00000000000000000000000000000000000000000000002820000000000000000000000181800000000000000000000000000000000000000000000000000000000000000000000000000a00000000000000000000000018000000000000000000000000c000000000000000000000000000000000000000000000002a00000000000000000000000198000000000000000000000000c000000000000000000000000000000000000000000000000200000000000000000000000018000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000000000
            else
              0x51fc10000000000000000000028fe08000000000000000028069495c00000000000000001803c5ae400000000000000000007114e40000000000000000000201b50000000000000000000030f6200000000000000000000183844000000000000000000011c13400000000000000000000028e800000000000000000000c179000000000000000000000186240000000000000000000100da40000000000000000000000ab40000000000000000000114f80000000000000000000000000000000000000000000000000900000000000000000000000000000000000000000000000800c000000000000000000001818000000000000000000000000800000000000000000000000000000000000000000000000009c000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000008c000000000000000000000018000000000000000000000000100000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
      else
        if m < 43 then
          if m < 39 then
            0x33fd83845000000000000000019fec1c2280000000000000000cff404f14000000000000000007fc383fc00000000000000000ffb5bf7c0000000000000000000179d0c00000000000000000c067338c0000000000000000000104d200000000000000000033d2481000000000000000000002a6b2800000000000000000003de8f4000000000000000000019717c000000000000000000033c40400000000000000000003ade0400000000000000000001c73b80000000000000000000000000000000000000000000030303000000000000000000000000e4000000000000000000000009c000000000000000000000009400000000000000000000003cc00000000000000000000000d000000000000000000000000400000000000000000000000014000000000000000000000333c000000000000000000000006400000000000000000000000bc000000000000000000000006400000000000000000000003cc000000000000000000000003800000000000000000000000dc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
          else
            if m < 41 then
              0x1031c800000000000000000000818e4000000000000000019fe9a8ed800000000000000000001167800000000000000000c7f67a9ac0000000000000000000030ab8000000000000000028044f024000000000000000018019723000000000000000000003a2238000000000000000000000949c000000000000000000033a940000000000000000000000f8f400000000000000000002625d8000000000000000000000a28000000000000000000002c271c000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000009000000000000000000000000000000000000000000000000044000000000000000000000000000000000000000000000082980000000000000000000018000000000000000000000000000400000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000580000000000000000000000000000000000000000000000022c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
            else
              0x347cc9ee080000000000000001a3e64f7040000000000000000d1f3af5f8000000000000000001cd28e530000000000000000217d79dc0000000000000000019b2546a700000000000000000c73bcec280000000000000000000534f680000000000000000077c908dc00000000000000000007d9e6400000000000000000005f96280000000000000000000523b20000000000000000003018042800000000000000000003c76fc000000000000000000036ee8800000000000000000000000f8000000000000000000343c37c00000000000000000000085d00000000000000000000008ed000000000000000000000001b0000000000000000000000bb0800000000000000000000004380000000000000000000000e940000000000000000000000118000000000000000000003775c0000000000000000000000534000000000000000000000054400000000000000000000006640000000000000000000003114000000000000000000000018c000000000000000000000004800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
        else
          if m < 47 then
            if m < 45 then
              0x1012c98100000000000000000080964c08000000000000002a015e239fc000000000000001819911c66c000000000000000100959c13800000000000000000008d06900000000000000001154171ae00000000000000000019e3e7c0000000000000000000165122c00000000000000000002bcb9c00000000000000000001a718400000000000000000002396d8000000000000000000066c9c0000000000000000000020127c000000000000000000035ecc800000000000000000000001b00000000000000000000001e7400000000000000000000000000000000000000000000008aac000000000000000000000186000000000000000000000093b400000000000000000000000a00000000000000000000009cac000000000000000000000183000000000000000000000004d4000000000000000000000000000000000000000000000007b8000000000000000000000065c0000000000000000000000704000000000000000000000002000000000000000000000001f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
            else
              0x3d3a5265d50000000000000001e9d2932ea8000000000000000f469c38c1400000000000000066d320d0dc000000000000003cc0548b98c0000000000000003a8fb3e43c000000000000000dc56bfd4080000000000000000007427754000000000000000002cba2cfc000000000000000004c850b4800000000000000000804c29b4000000000000000007fc7b74400000000000000000ff8b701800000000000000000002fb29400000000000000000c05dac800000000000000000000001f7c0000000000000000003d35db8000000000000000000000a5f8000000000000000000000104c000000000000000000000effc0000000000000000000000e30000000000000000000000eb8c000000000000000000000b5300000000000000000000000cc4000000000000000000003dd64000000000000000000000498800000000000000000000088f40000000000000000000007790000000000000000000000f38c000000000000000000000017c000000000000000000000c780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
          else
            if m < 49 then
              0x415423551000000000000000020aa11aa88000000000000001f1ad1ac47c00000000000000000ff94d06400000000000000055acef638800000000000000000aa9cd76c000000000000002ac8bf15278000000000000000000005c7a4000000000000000cc6c3f7b6400000000000000000002c3b9800000000000000008b34dfb38000000000000000000011037c0000000000000000c7f6c52c400000000000000000000315f000000000000000002807798400000000000000000180000260000000000000000000040c55800000000000000000000082000000000000000000000089288000000000000000000000003c00000000000000000000cf22c00000000000000000000002900000000000000000000000630000000000000000000000024c00000000000000000000c6e00000000000000000000000029c0000000000000000000083d4c00000000000000000000000ec00000000000000000000c76a800000000000000000000000a80000000000000000000020d4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
            else
              0xb9e9b6828d0000000000000005cf4db41468000000000000002c78c927a9400000000000000666757182a4000000000000001b4068011580000000000000019644f329a000000000000000045693475240000000000000000131028c24000000000000001a0154796d800000000000000199044d4e4c0000000000000000d993a315400000000000000001cae647280000000000000002142c7b36800000000000000019b248f1c00000000000000000c7f06507000000000000000000000135fc000000000000000030898090c00000000000000000000421d00000000000000000000095ec8000000000000000000007bcc000000000000000000001fa380000000000000000000019081c000000000000000000000af140000000000000000000013e5800000000000000000031bbdc000000000000000000001915c400000000000000000000d9200000000000000000000001db2c000000000000000000011cf94000000000000000000019bf8400000000000000000000c73bc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  else
    if m < 75 then
      if m < 63 then
        if m < 57 then
          if m < 53 then
            0x151bff06b10000000000000000a8dff8358800000000000000afe953a75fc000000000000007db8e48da84000000000000007870cd80128000000000000000203363f934000000000000001658f9199c800000000000000001b46a9a9c00000000000000010cf41aec4000000000000000002a231bf40000000000000008c148b58c80000000000000018186a946f4000000000000000101fdb9a040000000000000000000af1544000000000000000114dcb3d14000000000000000000001f74000000000000000000015c9c60000000000000000000000a0a80000000000000000000063a5000000000000000000001e523c00000000000000000001749e400000000000000000000089ac00000000000000000000516a0000000000000000000018384400000000000000000001141b400000000000000000000028e800000000000000000000c971000000000000000000000187a40000000000000000000108db40000000000000000000000ab4000000000000000000011cf10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
          else
            if m < 55 then
              0x12141fef6a100000000000000090a0ff7b508000000000000004258d81a2c4000000000000008f763ed589400000000000000fb0da1f8fa8000000000000001abcdb1d358000000000000007c2231723e800000000000000017df903fa4000000000000000c2044098d400000000000000066be638ef8000000000000000bde9eca63000000000000000066bb6d2f04000000000000003cc09ab2dd80000000000000003ae6d6db10000000000000000dc626aa5e80000000000000000000109c7400000000000000033de3d7604000000000000000000009649c0000000000000000000084390000000000000000000004b28c00000000000000000003e8d18000000000000000000038c03800000000000000000003ac12c0000000000000000000104d200000000000000000033d27b1000000000000000000002aeba800000000000000000003d68d4000000000000000000019f10c000000000000000000033c7c400000000000000000003a5e3c00000000000000000001cf36400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
            else
              0x1057504932500000000000000082ba824992800000000000000d2ee2a39ad4000000000000000eeb489df7400000000000000913b93b3c28000000000000000a996769c8000000000000000fd490b27c9c0000000000000000160f10e5c000000000000000066b0d4058000000000000000009b5c09d000000000000000080bed49aa800000000000000000ff98486400000000000000059d41a78f000000000000000000aabe9d280000000000000022c099b7d3c000000000000000000182892c00000000000000000106bd7580000000000000000000022550000000000000000000015a328000000000000000000000e46000000000000000000000bf6a80000000000000000000009f8400000000000000000003172b8000000000000000000018f23000000000000000000003aa238000000000000000000000949c00000000000000000003329c0000000000000000000000f8f4000000000000000000026a5c8000000000000000000000a28000000000000000000002c25280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
        else
          if m < 59 then
            0x50d19bc9db9000000000000002868cde4edc800000000000001c96a09a13440000000000000165a8ce167c400000000000000846713651a800000000000000894231945f800000000000000e1eaaa0c7380000000000000011b131268580000000000000009228637f98000000000000005359649e31000000000000000546a2d0b71400000000000000666dcdaa98c00000000000000114c93fa64c0000000000000018f4f80ad7400000000000000049118a810800000000000000000006da45400000000000000047d8e14ca00000000000000000004e9ad380000000000000000008075ee80000000000000000007c94220000000000000000003f8ca74c00000000000000000001947f4000000000000000000cb84154000000000000000000053cf100000000000000000077ca7ce000000000000000000007d1e6400000000000000000005f9da8000000000000000000052bc80000000000000000003018b7a800000000000000000003c7690000000000000000000036eed8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
          else
            if m < 61 then
              0x14c21e21134000000000000000a610f1089a000000000000002de3bbffba7000000000000000655a4d78c600000000000000178798e69bb400000000000000a143ef17838000000000000006ffd825bcd8000000000000001ae9c1e2b44000000000000005d25d315a14000000000000000017b7632fc000000000000007bd7966f8f00000000000000065a4dbbfea80000000000000070651af14180000000000000002033fc919c000000000000001f90f98fa9c00000000000000000006c7ca400000000000000001093277a800000000000000000000983f8000000000000000000a7c864c000000000000000001fa74b64000000000000000001696791000000000000000000002214940000000000000000019d553740000000000000000019e3e67000000000000000000016592c800000000000000000002bcb9c00000000000000000001af18400000000000000000002388d8000000000000000000066dd0000000000000000000002092fc000000000000000000035e08000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
            else
              0x2bed5da19fd0000000000000015f6aed0cfe8000000000000000d34d23ee14000000000000033ed2a6bc26c00000000000003395b951206000000000000003a8f57230798000000000000010d047d7d5dc00000000000000b40830edea400000000000000ec1944d9e5400000000000000542e68217a0000000000000008fdb0090340000000000000008638883d30800000000000000c7ed63607a40000000000000017a868ececc0000000000000078026e3715c0000000000000000013f2df9c0000000000000002c5f427cfc0000000000000000027d832f8000000000000000009392cfa0000000000000000006822c30c000000000000000000f10f438000000000000000006959ec34000000000000000003427dbe4000000000000000000742e8c0000000000000000002cb94f98000000000000000004c858a2c00000000000000000804ca170000000000000000007fc7b16400000000000000000ff8b326800000000000000000002fdd3400000000000000000c05d72a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
      else
        if m < 69 then
          if m < 65 then
            0x5d98fcf61c9000000000000002ecc7e7b0e480000000000000090aa5bfb724000000000000007314365e46c0000000000000053077ece8a400000000000000ab1ac884ea8000000000000028f9272416540000000000000024e95043834000000000000002b097e3d47c0000000000000029db1ef56e800000000000000efc1cf61ec4000000000000000eedf6e659400000000000000958c7d85000000000000000000a987714bc400000000000000d4fc563a5ac0000000000000000002a8fd1400000000000000081478969c80000000000000000002b8e5ac000000000000000881501f0cc00000000000000000000ce6e40000000000000000c78a44f7c000000000000000000020a7f80000000000000008080e83b5c000000000000000000005c5e8000000000000000cc6c3f763400000000000000000002cb9b400000000000000008b34de95000000000000000000001183e00000000000000000c7f6c5f4c000000000000000000003953c0000000000000000280758284000000000000000000000000000000000000000000c000c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008080000000000000000000000000000000000000000000000000cc000000000000000000000000000000000000000000000080880000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000c0c0000000000000000000000000000000000000000000000000880000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000cc000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000c000000000000000000000000000000000000000000000000020000000000000000000000001
          else
            if m < 67 then
              0x30000631c2529c7100000000018000318e1294e388000000000c00032e9eb1bb184000000000000040806f548e54000000000300010ab3daf54d000000000000000af1665929fc00000000000001b453a6101b800000000000000e755ebacaa800000000003001a6d7af66000000000000000010ce585f31ec00000000000000b59f6078d440000000000000106c4a0ed70400000000000000c2383d4e76400000000000000cb7e386628800000000000000c4b24bafbc4000000000000000012dbb52a8000000000000301ae4c28c89c000000000000001803479cb70000000000000000011b76478400000000000000000a877d66c000000000000000a0cdd1da5c000000000000000190fa013900000000000000000c7a307ac000000000000000001310340bc000000000000001a0167e32b400000000000000199044c3e440000000000000000d9930198800000000000000001cae1a6a00000000000000002142f579e400000000000000019b24d2c640000000000000000c7f04ad6400000000000000000000000000000000000000000280020000000000000000000018001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082a00000000000000000000000198000000000000000000000000c000000000000000000000000000000000000000000000080a00000000000000000000000018000000000000000000000000c0000000000000000000000000000000000000000000002820000000000000000000000181800000000000000000000000000000000000000000000000000000000000000000000000000a00000000000000000000000018000000000000000000000000c000000000000000000000000000000000000000000000002a00000000000000000000000198000000000000000000000000c000000000000000000000000000000000000000000000000200000000000000000000000018000000000000000000000000c000000000000000000000000000000000000000000000000000000000000000000000000000
            else
              0x47bff3ec5810000000000000023dff9f62c08000000002800000e9399a047c00000000180003587375b49ec000000000000079ba5e5403e400000000000002868d4ca8a3c00000000000002d2aff35bd54000000000000014e939da6bf000000000000000e0efc45498c00000000000000241a7f91e9800000000000000380313510c00000000000000002f578ce9f0000000000000012b2ed19335c00000000000000ab633d7c8f40000000000000035a37ba958c00000000000000001f17da734000000000000000c06e4eaaf40000000000000000021e066940000000000000000cb880483800000000000000181db9977e8000000000000000814ee577f00000000000000000000961c900000000000000009c89ddbc8c00000000000000001b46bcb6800000000000000010cf533884000000000000000002a233d040000000000000008c14875b100000000000000018186b694e8000000000000000101fcfab8c0000000000000000000af12a4000000000000000114dc2c428000000000000000000000000000000000000000000000000900000000000000000000000000000000000000000008000000c000000000000000018001800000000000000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008080000000000000000000000000000000000000000000000080800000000000000000000000180000000000000000000000801000000000000000000000000000000000000000000000008090000000000000000000000000000000000000000000000000900000000000000000000000000000000000000000000000800c000000000000000000001818000000000000000000000000800000000000000000000000000000000000000000000000009c000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000008c000000000000000000000018000000000000000000000000100000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
        else
          if m < 71 then
            0x33fffe387cae923810000000019ffff1c3e57491c0800000000cffffa8924615b4440000000007fffdaf4661f0374000000000ffffcdbe05f4124800000000000006e76ec459c50000000000c0007360ed4e4f1800000000000001428c0538c4c00000000033ffdab75dfbe11400000000000001b26b864a800000000000000000ece4771ce8000000000000034f880cee1400000000000000325ba9e8bf800000000000000385398bff0dc00000000000001147f6fce09c000000000000000033d4c73fc0000000000033fe4f885a4abc000000000000000e62e3fcc040000000000000009f8d6b2638000000000000000949fdbbcec000000000000003ce3da66610000000000000000d1279ddf9c000000000000000421919395000000000000000017df918c34000000000000000c2349e8abc00000000000000066be040640000000000000000bde95b4df400000000000000066bb02fcbc000000000000003cc0a58f2340000000000000003ae6eae74c000000000000000dc629896e00000000000000000000000000000000000000000300030003000000000000000000000000e4000000000000000000000009c0000000000000000000008014000000000000000000000000c000000000000000000000800000000000000000000000080000000000000000000000000000000000000000000000000330000000000000000000000080800000000000000000000008020000000000000000000000807000000000000000000000003c0000000000000000000000803800000000000000000000080dc0000000000000000000000000000000000000000000030303000000000000000000000000e4000000000000000000000009c000000000000000000000009400000000000000000000003cc00000000000000000000000d000000000000000000000000400000000000000000000000014000000000000000000000333c000000000000000000000006400000000000000000000000bc000000000000000000000006400000000000000000000003cc000000000000000000000003800000000000000000000000dc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
          else
            if m < 73 then
              0x118de2f29f28000000000000008c6f1794f940000000019ffff425611e1a65800000000000002ce4ee7923a000000000c7fffe54432eb08dc000000000000036b00b5e696000000000280003cd93bb884dc00000000180000bd8fae88fbc00000000000003252c4c7a51c00000000000000f8c54dea0900000000000000253116df95e40000000000000070e136f5e5800000000000000f0becf0590c000000000000008204ef9a44800000000000002ef56bdc8cb000000000000000180033e6f0000000000000000183108d64d400000000000000000237d19d400000000000000090542b3e6c000000000000000006b30a1ec0000000000000004703b1b784000000000000000001331e8640000000000000029bc11cd54c0000000000000000161707a54000000000000000066b3f0b4c000000000000000009b5c282400000000000000080be4bccd800000000000000000ff98368000000000000000059d447577c00000000000000000aabcf2f40000000000000022c0b196ca00000000000000000000000000000000000000000000000808000000000000000000000000000000000000000000000000090000000000000000000000000000000000000000000000000440000000000000000000000000000000000000000008000001800000000000000001800180000000000000000000000008000000000000000000000000000000000000000000000000080800000000000000000000000000000000000000000000000801000000000000000000000000000000000000000000000000234000000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000000009000000000000000000000000000000000000000000000000044000000000000000000000000000000000000000000000082980000000000000000000018000000000000000000000000000400000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000580000000000000000000000000000000000000000000000022c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
            else
              0x347cccb624ecf82b5900000001a3e665b12767c15ac80000000d1f33253e3fef700a4000000001cccc99126d2b780c0000000217ccc030724799f30000000019b333943bbb1221f800000000c73332035d698cfcc00000000000001415722d316400000000077ccd34ddfa3e028000000000000047b6865fe44000000000000006b51731e1858000000000000055e59dd331440000000003000001406bb6a14000000000000008a9c78c4db80000000000000019dde295180000000000000000f8011d60280000000000347cb1d64b37244000000000000001574a0baed40000000000000069816022fe4000000000000006376fe90c2c000000000000004f5b0f4b47c0000000000000043aac1844d0000000000000002599665f2d80000000000000011b125b8b14000000000000000926b0702c40000000000000053593899cfc00000000000000546ad12de7400000000000000666dd011ca400000000000000114cb72d3f00000000000000018f4b4fbf8c00000000000000049130a9e400000000000000000000008080000000000000003408340834000000000000000000800085d00000000000000000080000ed000000000000000000000001b0000000000000000008000020800000000000000000000001f800000000000000000000000140000000000000000000008078000000000000000000003743c00000000000000000000080000000000000000000000000b8000000000000000000000087a0000000000000000000000b380000000000000000000000006c000000000000000000000005000000000000000000000000f8000000000000000000343c37c00000000000000000000085d00000000000000000000008ed000000000000000000000001b0000000000000000000000bb0800000000000000000000004380000000000000000000000e940000000000000000000000118000000000000000000003775c0000000000000000000000534000000000000000000000054400000000000000000000006640000000000000000000003114000000000000000000000018c000000000000000000000004800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    else
      if m < 87 then
        if m < 81 then
          if m < 77 then
            0x1000169a37825b6d00000000008000b4d1bc12db680000002a01555297ad9d7e9d4000000181999824f9eaf651040000000100999b6dd509f96d00000000000000a08c818d73a40000000115555fa08bf8d9ab40000000001999b2476b47aadc0000000000100172ee9d4df28000000000000018f8e751ef4400000000000002b29ead780b40000000000000240e763cb42000000000000006e62016ebb2000000000000002141ec8b981800000000000002ec37776eb28000000000000001ac0ca3f5ac000000000000102c63ebe76c000000000000000000acf307a4000000000000000a349265448000000000000007fb2108b31800000000000000525c4c7b34c000000000000000a206778da400000000000000535c5785f80000000000000001ae84536d80000000000000005d25a00c8c4000000000000000017b5d19b0000000000000007bd7e1d29300000000000000065a55cec8c000000000000000706422ad7700000000000000002033f56730000000000000001f9065878e000000000000000000000000000000000000000000000001e0000000000000000000000000000000000000000000080000aa0000000000000000000000186000000000000000000800093b400000000000000000000000a00000000000000000080008d2c00000000000000000000001b000000000000000000000080e4000000000000000000000000000000000000000000000080000000000000000000000001e0000000000000000000000014c000000000000000000000080800000000000000000000000c4800000000000000000000001b00000000000000000000001e7400000000000000000000000000000000000000000000008aac000000000000000000000186000000000000000000000093b400000000000000000000000a00000000000000000000009cac000000000000000000000183000000000000000000000004d4000000000000000000000000000000000000000000000007b8000000000000000000000065c0000000000000000000000704000000000000000000000002000000000000000000000001f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
          else
            if m < 79 then
              0x3d3a5a633bb6b9884500000001e9d2d319ddb5cc42280000000f469692e2b46b85ef4000000066d2d057527e7d327c0000003cc05a51afbb8bd028400000003a8f0d4789c3257c680000000dc56965aed3414447000000000007878a69e1825c080000000002c5a436050bd11a00000000004cccd5352294886400000000080005d40c6dad67c0000000007fffeb01ac8449f4000000000ffffc3208cce022000000000000006134e2f0c9b0000000000c00052f09911673800000000000000ce2d6fa1fa400000000003d3a98887edbc340000000000000026d5fcb7b78000000000000003a0ffe5dfe00000000000000071848d57620000000000000001f04df32364000000000000002e7f5ef95540000000000000018a996d1bc400000000000000b4099e1b4fc00000000000000ec18aefad8c00000000000000542af971b5c000000000000008fd3044146400000000000000863fc23bb9c00000000000000c7ee47859080000000000000017aea4183c8000000000000007803affe0640000000000000000000000000000000000000003d083d083d0000000000000000008000247400000000000000000800010f40000000000000000080006f08000000000000000000000bc4c0000000000000000080006f7c00000000000000000800019d00000000000000000000009f940000000000000000000036364000000000000000000000816400000000000000000000088c4000000000000000000000062000000000000000000000042700000000000000000000006fa0000000000000000000000de200000000000000000000001f7c0000000000000000003d35db8000000000000000000000a5f8000000000000000000000104c000000000000000000000effc0000000000000000000000e30000000000000000000000eb8c000000000000000000000b5300000000000000000000000cc4000000000000000000003dd64000000000000000000000498800000000000000000000088f40000000000000000000007790000000000000000000000f38c000000000000000000000017c000000000000000000000c780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
            else
              0x4155551e2415eef3d0000000020aaaa8f120af779e80000001f1ad2c4a80e775cab4000000000ffff3bb4d479d1a4000000055ad2ce8549fdf5720000000000aaaa5ab2b35c943c0000002ac8b4b2a943991821800000000000001911f538a5100000000cc6c78bfed0348e808000000000000038732b6300a8000000008b333212118a167b000000000000002305fb77656000000000c7fffdd7debb5dea80000000000000384bfea3b5f800000000280002ae46af030c400000000180000161c3ead1a400000000000415e0583966270000000000000000811c4b18040000000000000075ba67b52f80000000000000003fdca7125800000000000000a57f580431400000000000000291a8aed7fc0000000000000063976e8c2580000000000000024e976366ac0000000000000027cf9fc87000000000000000029db3f9df1800000000000000e74bf082918000000000000000eedfb95ad800000000000000954ba451600000000000000000a9854546e800000000000000d4f53afbb04000000000000000000000808000000000000000040804080c000000000000000000800080100000000000000000080080178000000000000000000000000000000000000000000800cfbdc00000000000000000000082600000000000000000080008728000000000000000000000024c0000000000000000000000d9c000000000000000000000822c00000000000000000800012e0000000000000000000000809c0000000000000000000000d8400000000000000000000080cc0000000000000000080021ac40000000000000000180000260000000000000000000040c55800000000000000000000082000000000000000000000089288000000000000000000000003c00000000000000000000cf22c00000000000000000000002900000000000000000000000630000000000000000000000024c00000000000000000000c6e00000000000000000000000029c0000000000000000000083d4c00000000000000000000000ec00000000000000000000c76a800000000000000000000000a80000000000000000000020d4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
        else
          if m < 83 then
            0x30b9e9594f90b757e86100000185cf4aca7c85babf430800000c2c78fcfcf985899670400000066673f2349e9786f5f40000031b407b69a439895c1d00000001964744a93a510a781400000004569a84d88ae0e1d380000000013030e265033a52640000002a0152e4be46ee42c18000000199048544463b72133c00000000d9958ec2cb6ffc93c000000001cb4b48e8dcc8ba2c000000021430385c722b1ec10000000019b333c49b14bab05400000000c7fffcc7803d0fa240000000000000197ce74b3c3c000000000089e99a69702fb6c000000000000011b60659847400000000000000d8abd7a820000000000000001376235f78180000000000000117556e55f5c00000000000000681ba03585c000000000000018745e183afc00000000000000e75202392cc00000000003001bfef351292800000000000001157221c673c00000000000000b54402de5940000000000000106de5c08cc800000000000000cb3f90b8fc000000000000000cae8e29303400000000000000c4730b57264000000000000000000000806400000000000030b938b930b9000000000000000000800445e400000000000000000000941c4000000000000000008007ce08000000000000000008023a94000000000000000000001c842800000000000000000000e91e0000000000000000000001cc9800000000000000000833926cc000000000000000000001719000000000000000000000a28d0000000000000000000007e188000000000000000008032ca2c000000000000000000005ddbc000000000000000000002fd1800000000000000000000135fc000000000000000030898090c00000000000000000000421d00000000000000000000095ec8000000000000000000007bcc000000000000000000001fa380000000000000000000019081c000000000000000000000af140000000000000000000013e5800000000000000000031bbdc000000000000000000001915c400000000000000000000d9200000000000000000000001db2c000000000000000000011cf94000000000000000000019bf8400000000000000000000c73bc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
          else
            if m < 85 then
              0x151bbbbdff4cf71c0000000000a8ddddeffa67b8e000000028afe9c9d320e3f310fd80000187db8908449712c144700000007870b2ac15bdd7345d40000000203333277f3abf6c9c0000001658e4eb411c84e7c74000000001b534b8f71a671e4c000000010cf3533d9a02796b00000000002aaad0538f1e4ba000000008c141489c9048844cc00000018186078d6019a0d3000000000101f0f617da1a192840000000000000bce2a2f4e8240000000114ccc5c0af7c54b2800000000000001f1e354838d40000000000151ac2aa2d92740000000000000001a3ad1f3b040000000000000086e3a2eb674000000000000017ebdf902940000000000000010ef3e665304000000000000009a9d608dbfc000000000000006616dbf1700000000000000014f0c8d071dc00000000000000e8f79ecfab400000000000000241a763b31000000000000000300a5006368000000000000001ae823c7e94000000000000012a25984362800000000000000ab638a0dbd0000000000000003ca09810e8c000000000000000000000998000000000000000150814ee0140000000000000000080000cdc00000000000000000800a258000000000000000000001ee270000000000000000008017a62c00000000000000000800002b40000000000000000000145cc000000000000000000000151f4000000000000000008012165000000000000000000000026f000000000000000000800c835400000000000000000001fd39c000000000000000008014b19800000000000000000000007e0000000000000000008009f9ac000000000000000000001f74000000000000000000015c9c60000000000000000000000a0a80000000000000000000063a5000000000000000000001e523c00000000000000000001749e400000000000000000000089ac00000000000000000000516a0000000000000000000018384400000000000000000001141b400000000000000000000028e800000000000000000000c971000000000000000000000187a40000000000000000000108db40000000000000000000000ab4000000000000000000011cf10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
            else
              0x33edebe417422b07b620d000019f6f5f20ba11583db10680000cfbda718d3c861288ac54000007708926edf928009f4c400000f04f28d44bffbde665940000001abcf32e29670cabafc00000c7c2255b99bbf13692b8000000017dea32164fca732bc00000333dfb15f0970d29de4c000000066bcc0aa5fbf4269b00000000bde816cf9bdefc6a3c000000066ba470f0d981d26a00000003cc0996cbd251ea9aa000000003ae664499aae521fac0000000dc62e249a6b57eece00000000000000343afec1541000000000021ebff53758ff658000000000000016a3024a460800000000000002454c163ad8000000000000003c609a02b56000000000000000296ae1472b800000000000000c5a3629dd28000000000000023b91e2a10b80000000000000142fbbdfedb800000000033ffd97af04f59b000000000000001beb315512e00000000000000004e77389d28000000000000034f5604e275800000000000003265c794f65000000000000003868a48133280000000000000115af0ec82680000000000000000000008ea40000000000033ede36de3efd000000000000000000806f35f4000000000000000008017199c000000000000000008015a8940000000000000000083c140cc00000000000000000806d8ea00000000000000000080f1bd1c000000000000000000001b3840000000000000000030de215400000000000000000806708dc0000000000000000080b76b7800000000000000000806f53dc0000000000000000003f3dc2000000000000000000803cbc640000000000000000080f2b3d40000000000000000000109c7400000000000000033de3d7604000000000000000000009649c0000000000000000000084390000000000000000000004b28c00000000000000000003e8d18000000000000000000038c03800000000000000000003ac12c0000000000000000000104d200000000000000000033d27b1000000000000000000002aeba800000000000000000003d68d4000000000000000000019f10c000000000000000000033c7c400000000000000000003a5e3c00000000000000000001cf36400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
      else
        if m < 93 then
          if m < 89 then
            0x10575053d5901e7b494000000082ba829eac80f3da4a000019f2d11f27549d04b4e8280000000eeb4b5868c161729900000c76ec4bc696e780b391dc0000000a9969502bc48002ba0000028fd49e60ffb4070fbc6c000018001606024c0e881dcc40000000066812b594304317100000000009b1bffb2f21d7120000000080bf410fc6cc8bfce4000000000ffff3f8489f03d0c000000059d52ba6d69c3bc9bc000000000aaaa6b69df0f78a000000022c09c93f942904a354000000000018190e2a63c11ec00000000010575bc2e90fac1c00000000000000498d946456c00000000000003e895a4e393000000000000000f83c7791a9800000000000003b0dc315c56000000000000000c1cc916ddb000000000000001a6d675e239400000000000000a41ed19bc480000000000000327e04647aec00000000000000f8c65d7787c000000000000025035b12e2340000000000000070e9f52316400000000000000f678b10f4f800000000000000820048ec0d800000000000002e4057c75ad40000000000000000000018d7c00000000000001050905014240000000000000000080008660000000000000000000018ff2c00000000000000000800024900000000000000000000c3677c00000000000000000800232940000000000000000002039d9c000000000000000000180f4080000000000000000080324b1000000000000000000000021f400000000000000000809fd6f00000000000000000000007ee400000000000000000805dafd40000000000000000000026fdc00000000000000000028213b0000000000000000000182892c00000000000000000106bd7580000000000000000000022550000000000000000000015a328000000000000000000000e46000000000000000000000bf6a80000000000000000000009f8400000000000000000003172b8000000000000000000018f23000000000000000000003aa238000000000000000000000949c00000000000000000003329c0000000000000000000000f8f4000000000000000000026a5c8000000000000000000000a28000000000000000000002c25280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
          else
            if m < 91 then
              0x479c1d4183d7303751f98000023ce0ea0c1eb981ba8fcc000011efa596a6fbf293519ee000001da9642870c154628797000011748abc77578afca9ef5000019bba7155f77af507242b00000c7d2d919fe800aed061e800000011b135dacf10680364800003775ee70920523ebd79d400000053591a27330811e6dd4000000546a4151fd25e1423b8000000666da69e5cc936bd6d4000003114c8c5c9cb918354d400000018f4d7c188fbdc4b28c00000004910e2b81e45b7fa6000000000000007a84049b5584000000000142e4fa9e0f584a00000000000484a7d676664b3c00000000008483d7c84c46e9c0000000000787d5dc5d9cfb3c0000000003fffad991bdd5e2000000000000004f09e88c666c0000000000cccf9e6840bdcc8000000000000015266aadf62400000000077ccd744b981d89c00000000000004279533576f400000000000006f4ab257fce8000000000000053f1b9df2f84000000000300001e11c3007b800000000000000c70c38420f40000000000000033dc686c4b800000000000000000007d41d800000000000479c179ca9b37c000000000000000000151b34c000000000000000008648ee000000000000000000006c9cf640000000000000000038d8018c0000000000000000001311ba0000000000000000000c7c3ab4000000000000000008149e22c0000000000000000043670a3c0000000000000000085c07ad8000000000000000000fc26c240000000000000000081db334c00000000000000000824dc4a80000000000000000004cf13740000000000000000002801f0000000000000000000006da45400000000000000047d8e14ca00000000000000000004e9ad380000000000000000008075ee80000000000000000007c94220000000000000000003f8ca74c00000000000000000001947f4000000000000000000cb84154000000000000000000053cf100000000000000000077ca7ce000000000000000000007d1e6400000000000000000005f9da8000000000000000000052bc80000000000000000003018b7a800000000000000000003c7690000000000000000000036eed8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
            else
              0x114c21f0b76e8bd7e0c90000008a610f85bb745ebf06480002038b6e47299c5f0e9805c000019fcc3fadc746e102949c000101e1e00869d75ce1a9600000000a143f3f1c2ea1a26f5c0001153aa8de3982eba4a0cb8000001837011ac9f278fc4f680000004d2583db97276ad8a7800000000179fa40748452ac3c0000007bd7d962b518cbfd75000000065a4b2ce986d7d0abd0000000706574112284503868c0000000203333d22ef9c75f340000001f90edbad1445aaac000000000000019e64a109df560000000000095ece59a9d1928c00000000000000e95a9db6fc00000000000a0a2252d7879d440000000001f9fa840865095c40000000001696dea158de5298000000000000010b7f52b7a280000000001999add51b7e97500000000001999b221fd64c4cc000000000010010f26d44ae08000000000000018d095fc153000000000000002c05be3d808800000000000002272dec4a2480000000000000694318c51b94000000000000021c105dfc16c00000000000002b5246ddcd4c0000000000000000001bf0928000000000000114d11428bf5800000000000000000000c7edc0000000000000000080a848880000000000000000007e376d80000000000000000085b57e800000000000000000000262ca80000000000000000094cdae7000000000000000000184d5f4400000000000000000873196e000000000000000000002b2b4c00000000000000000877bd6780000000000000000018753034000000000000000001385c46c000000000000000008009768c0000000000000000009c0838400000000000000000006c7ca400000000000000001093277a800000000000000000000983f8000000000000000000a7c864c000000000000000001fa74b64000000000000000001696791000000000000000000002214940000000000000000019d553740000000000000000019e3e67000000000000000000016592c800000000000000000002bcb9c00000000000000000001af18400000000000000000002388d8000000000000000000066dd0000000000000000000002092fc000000000000000000035e08000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
        else
          if m < 97 then
            if m < 95 then
              0x2c71b72fa64529d8f0d7000001638db97d32294ec786b800000b9645d07980c08857b5a0000191ec00378139b80169ba800033c9cfe892165059b645280003ab580577f2ecad3716b180001c4646d4e7ef8984f1e2c4000000cc7073707ee8d3c168000003dd643154c276b02f5d4800000498e2ad9f594f57d3e440000088fdba0619c2403a19a800000779c7833bc7387e2252c00000f3812621a0071d41eeb000000017a8688f324cbbf92c800000c7802377daceebb676e80000000001394bf6534ffae58000000000050aa41b90956cf400000000027949105f7ec23a800000000093ec46766ff2db5000000000068e8dbc3ff651f300000000000fcfeb53b1e2f1f0000000000696907b1b09c6d4400000000034b4d2eab1041c00000000000078788fdf217255c0000000002c5a42a1fb5ba7000000000004cccd1fdbf8d3184000000000800055272b0f7f480000000007fffe690e5450c4c000000000ffffccd668c6e4cc0000000000000624453a9f8fc000000000c000502168eeb75c000000000000000001f9561fc000000000002c71ac7ffa385000000000000000000024717fc000000000000000000376bd440000000000000000082f81b0400000000000000000b30ba564000000000000000000676e48400000000000000000ae4ad67c000000000000000009aef7908000000000000000009ea1e0d800000000000000000c915441000000000000000000004d9ff40000000000000000074a09f6400000000000000000b24ead10000000000000000006ccf4c78000000000000000001c1cd6b80000000000000000013f2df9c0000000000000002c5f427cfc0000000000000000027d832f8000000000000000009392cfa0000000000000000006822c30c000000000000000000f10f438000000000000000006959ec34000000000000000003427dbe4000000000000000000742e8c0000000000000000002cb94f98000000000000000004c858a2c00000000000000000804ca170000000000000000007fc7b16400000000000000000ff8b326800000000000000000002fdd3400000000000000000c05d72a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
            else
              0x4108cde4f2048900158410000208466f2790244800ac2080000e5bd87c54f4f219ce1b9c00000f8ceb14a87cf93af71840002a57e2a2e8842b275c11e400000a01b0a721450fd8daa600002ca3b268472e5a0faccb0c00000024e95e94b82dba50bd80000c6ec8e74fe29ebe684c1800000029db24e67891ce57d9400008bdcf2fce20bf8dba92240000000eedfa17fa25d459be00000c76a737e6cb9eac4ab7ac0000000a9872ea756abbc3ce4000028d4fc83c7dde81413910000000000028296db71f4b25000000c0c012ee184d1b91eefc00000000002828cbda74ebef800000008815d989a1f2c9c7580000000000000099e51ae4a4c00000000c7878db537654054000000000000003ec3b9ef63c80000000808000ae930dafe95c00000000000001917f312c1800000000cc6c78bd17e31e629c0000000000000386c00ce9c6c000000008b3332b4023db613800000000000002367ebd4711400000000c7fffdec2eae4837400000000000003aacedaf6ab800000000280002486317a7b1000000000180000000024d43f80000000000041088181623c8800000000000000000821d65940000000000000000093085ab0000000000000000000090605400000000000000000099fe4480000000000000000080aad4cc0000000000000008006bd021c0000000000000000002675e98000000000000000ccee13f420000000000000000008216894000000000000000088a3f619f80000000000000000080d73f9c0000000000000000c7d91bcd00000000000000000082340db40000000000000000096ce93600000000000000000002a8fd14000000000000000814789a9080000000000000000002b8e5ac000000000000000881501f04400000000000000000000ce6e40000000000000000c78a44f70000000000000000000020a7f80000000000000008000e8bbdc000000000000000000005c5e8000000000000000cc6c3f76f800000000000000000002cb9b400000000000000008334de9d800000000000000000001183e00000000000000000c7f6c5f40000000000000000000003953c0000000000000000200758284000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
          else
            if m < 99 then
              0xaec5b99aa5be01beb6e4400005762dccd52df00df5b72200000bb1ea0bce25d58c75f610000550040e1d2993013f571c000007142f90df6ae3be844a1c000257e851d33d4bc32072d640003641dfa8d423468fb74a80000013e456538685ee08382900001b3f706a5a8a083c668f5c00019144ad995e66df6306bf00000d9200a7744439a57335ec00001db2702677c0e83b2b1dc000114f20828151bc3da6231c00019bf84d23979daacc02cbc0000c73b4d11f5469154341ec0000000012c9d8d28eb7d09e8000018200ebd72668c90d250000001818034fdfaee33cd84a40000000011b0e46642f80d7fc000000000a82ef4814c49a8300000000a0cd0dafc8381c2e280000000190e8f284c54859d4800000000c7bb7b1a353029e340000000013030e0415a8c92640000002a0161d77b39c4011100000001990485568de5c6d93c00000000d9958e59ca9be5104000000001cb4b4c0669a2ffec0000000214333ab547fb8d3f0000000019b333dbecdded30b800000000c7fffd96bfc5fa4dc0000000000000000132e37c8400000000300adc5ad768505a0000000000000000047ff7fd3400000000000000008db6a880c0000000000000000774f136980000000000000003fc5f12408000000000000000001e1b3bb80000000000000000ca2dd7c7c00000000000000000fe99aa34000000000000001938abef91800000000000000199fa5bb3040000000000000000db6276b6000000000000000001afcf7388000000000000000907ace3a3c000000000000000196db67dc00000000000000000c1403fa10000000000000000012dbb52a8000000000000301aecc2a4a9c0000000000000018034784af0000000000000000011b76478400000000000000000a877d66c000000000000000a0cdd1dafc000000000000000190fa013880000000000000000c7a307acc00000000000000001310340bc000000000000001a0967eb01400000000000000199044c3fdc0000000000000000d9930198400000000000000001cae1a6a000000000000000021c2f5794400000000000000019b24d2c7c0000000000000000c7f04ad6800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
            else
              0x51fc0414e6f6e69293595000028fe020a737b734949aca800069492263cbd406ee468d6c0003c5ae9e5409ebfbbc9d52c0007114f77971b0bd2431c4b0000201b5bc655b740251b4a6c00030f631d63b2690fa7592280001838458d6eab88ab1e5d7800011c13bc3c8ba53953e1f680000028eb03e86235f5ec79740000c1794286c3f86529e2b7000001862952c90b534a343e70000100dbde477abb1e63b7414000000ab630818d6493642c20000114f96f97d339d170d72c0000000001f1dc08bb698d97a4000000091d48c394df343c514000000000210b0def7433e03800000800cb839c09cdc8dda1c000018181da4527158f99eef00000000814f98ae60252655980000000000000d7f6f24fd59400000009c8950419eadb80f88000000001b52d2d0c9d9641b0000000010cf3531c0d2a0fe980000000002aaadceed936a54c00000008c14148cb60f96e49c00000018186078c80a76e27c40000000101f0f68fee2423f000000000000000b09964b424f00000000114ccc57020a9ac8a000000000000000001faead9440000000000051fcccd7568f3c000000000000000002e724de0000000000000000061c32d4b80000000000000001fae4561b8000000000000000166b5d5e9400000000000000000873853ac0000000000000001959e9b3a8000000000000000197113ea2c0000000000000008185ab207400000000000000000009a2318000000000000000809435e1e000000000000000181d5b0a05000000000000000010348d6524000000000000000000b7711c0000000000000000903e2ac92400000000000000001f17da734000000000000000c06e4eaaf40000000000000000021e066940000000000000000c3880c83800000000000000181db98f66800000000000000081cee577700000000000000000000961c900000000000000009c89ddbc1000000000000000001b46bcb68000000000000000104f53b894000000000000000002a233d040000000000000008c9487db9c0000000000000018186b69568000000000000000109fcf2b9c0000000000000000000af12a400000000000000011cdc2c4b80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

/-- Spread the bits to the 32-bit lanes used for ordinary multiplication. -/
def spread (v : ℕ) : ℕ :=
  let v := (v ||| (v <<< 1984)) &&& 0xfffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffff
  let v := (v ||| (v <<< 992)) &&& 0xf00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff
  let v := (v ||| (v <<< 496)) &&& 0xf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff
  let v := (v ||| (v <<< 248)) &&& 0xf00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000ff
  let v := (v ||| (v <<< 124)) &&& 0xf0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f0000000000000000000000000000000f
  let v := (v ||| (v <<< 62)) &&& 0x30000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003000000000000000300000000000000030000000000000003
  let v := (v ||| (v <<< 31)) &&& 0x1000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001
  v

def suffixes (v : ℕ) : ℕ :=
  let v := v ^^^ (v >>> 1)
  let v := v ^^^ (v >>> 2)
  let v := v ^^^ (v >>> 4)
  let v := v ^^^ (v >>> 8)
  let v := v ^^^ (v >>> 16)
  let v := v ^^^ (v >>> 32)
  let v := v ^^^ (v >>> 64)
  v

def db (n t : ℕ) : RowEntry :=
  let m := n+t
  if m = 0 then (1,1) else if m % 2 = 0 then (0,0) else
  let v := (data m >>> (100*n)) % 1267650600228229401496703205376
  (spread v,spread (suffixes v))

def cached (n t : ℕ) : RowEntry :=
  Nat.casesOn (1+n) (0,0) fun x =>
    Nat.casesOn (1+t) (0,0) fun y => db x y

def term (n t k j : ℕ) :=
  let a := (db k (j+1)).1
  if a == 0 then 0 else a * evalPair k (cached (n-k) (t-1-j))

def everyOther (p : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => if p%2 = 0 then f 0 else 0
  | t+2 => everyOther p f t + f (t+((p+t)%2))

def fast (n t : ℕ) :=
  if (n+t)%2 = 1 then 0 else
  let u := (db n (t+1)).1
  let v := addUp (fun k => everyOther k (term n t k) t) n
  (base * (u+v)) &&& brush (n+2)

lemma positive_even {a b : ℕ} (h : 0 < a+b) (he : (a+b)%2=0) : db a b = (0,0) := by
  simp [db,he]; omega

lemma cached_ok (a b : ℕ) : cached a b = db a b := by
  simp [cached,Nat.one_add]

lemma term_eq (n t k j : ℕ) :
    term n t k j = (db k (j+1)).1 * evalPair k (db (n-k) (t-1-j)) := by
  simp only [term,cached_ok,beq_iff_eq]
  split
  next he => rw [he,zero_mul]
  · rfl

lemma term_zero (n t k j : ℕ) (h : (k+j)%2=1) : term n t k j = 0 := by
  rw [term_eq,positive_even (a:=k) (b:=j+1) (by omega) (by omega)]
  simp

lemma everyOther_eq {p : ℕ} {f : ℕ → ℕ} (hf : ∀ i, (p+i)%2=1 → f i=0) :
    ∀ t, everyOther p f t = addUp f t
  | 0 => rfl
  | 1 => by
    rw [everyOther,addUp,addUp,zero_add]
    split
    · rfl
    · exact (hf 0 (by omega)).symm
  | t+2 => by
    rw [everyOther,everyOther_eq hf t,addUp,addUp]
    rcases show (p+t)%2=0 ∨ (p+t)%2=1 by omega with he|he
    · rw [he,Nat.add_zero,hf (t+1) (by omega),Nat.add_zero]
    · simp only [he,hf t he,Nat.add_zero]

lemma fast_eq (n t : ℕ) : fast n t = calculate n t db := by
  have ha (k : ℕ) : everyOther k (term n t k) t =
      addUp (fun j => (db k (j+1)).1 * evalPair k (db (n-k) (t-1-j))) t := by
    rw [everyOther_eq (term_zero n t k)]
    exact congrArg (fun g => addUp g t) (funext fun j => term_eq n t k j)
  simp only [fast,ha,calculate]
  split
  case isFalse => rfl
  next h =>
    have hz : addUp (fun k => addUp (fun j => (db k (j+1)).1 *
        evalPair k (db (n-k) (t-1-j))) t) n = 0 := by
      rw [addUp_eq]
      apply sum_eq_zero
      intro k hk
      rw [addUp_eq]
      apply sum_eq_zero
      intro j hj
      have := mem_range.mp hj
      have := mem_range.mp hk
      by_cases he : (k+(j+1))%2=0
      · rw [positive_even (by omega) he]
        simp
      · rw [positive_even (a:=n-k) (b:=t-1-j) (by omega) (by omega)]
        simp [evalPair]
    rw [hz,positive_even (a:=n) (b:=t+1) (by omega) (by omega)]
    simp
def testCell (n t : ℕ) :=
  let v := db n t
  (v.1 == (match n with
    | 0 => catCheck db t
    | k+1 => fast k t)) && (v.2 == cumulative n v.1)

lemma testCell_eq (n t : ℕ) : testCell n t = audit db n t := by
  cases n
  · rfl
  · simp only [testCell,audit,fast_eq]

def verify (m : ℕ) := checkAll (fun n => testCell n (m-n)) (m+1)

lemma verify_eq (m : ℕ) : verify m = diagonal db m := by
  simp only [verify,diagonal,testCell_eq]

lemma A324918_mono : Monotone A324918 := by
  intro a b h
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right h) (by intros; omega)

lemma lower (h : ∀ m < 100, diagonal db m = true) {m n k : ℕ}
    (hm : 0 < m ∧ m < 100) (hn : m ≤ n) (hk : n < 2^k)
    (he : Nat.fib k ≤ readAnswer db m) :
    Nat.fib (Nat.log 2 n + 1) ≤ A324918 n := by
  have hl := Nat.log_lt_of_lt_pow (show n ≠ 0 by omega) hk
  rw [readAnswer_ok h hm.2] at he
  exact (Nat.fib_mono (show Nat.log 2 n+1 ≤ k by omega)).trans (he.trans (A324918_mono hn))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 60000000 in
lemma range_ok (h : ∀ m < 100, diagonal db m = true) (n : ℕ) (hl : 32 ≤ n) (hu : n ≤ 332) :
    Nat.fib (Nat.log 2 n + 1) ≤ A324918 n := by
  by_cases h6 : n < 64
  · exact lower (m:=32) (k:=6) h (by decide) hl h6 (by decide +kernel)
  by_cases h7 : n < 128
  · exact lower (m:=64) (k:=7) h (by decide) (by omega) h7 (by decide +kernel)
  by_cases h8 : n < 256
  · exact lower (m:=99) (k:=8) h (by decide) (by omega) h8 (by decide +kernel)
  exact lower (m:=99) (k:=9) h (by decide) (by omega) (by norm_num; omega) (by decide +kernel)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 1600000000 in
lemma all_checked (m : ℕ) (hm : m < 100) : diagonal db m = true := by
  rw [← verify_eq]
  interval_cases m <;> decide +kernel

end StackParity

theorem OMA.solution : OMA.R_oeis_a324965_R1_H1_R1.H1 := by
  exact StackParity.range_ok StackParity.all_checked
