import OMAReductions.R_Erdos568_erdos_568_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @Brian-Otten

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/373685
-- Source: https://mathweb.ucsd.edu/~erdosproblems/erdos/newproblems/SizeRamseyLinear.html
-- The sparsity consequence of Erdős, Faudree, Rousseau and Schelp (1993).
-- We give a finite weighted argument. Avoid all copies of a fixed set of 2v-2 edges,
-- then show that some avoiding set hits every candidate blue clique. The final
-- Ramsey embedding lemma is from the imported reduction #373685.

noncomputable section
open Finset
open scoped Classical
namespace SparseRamsey

-- For t = k (D+1), the polynomial is strictly below k^(D+1).
-- The elementary inequality k ≤ 2^k then gives the exponential bound.
lemma large_exponent (A D L : ℕ) :
    ∃ t : ℕ, L < t ∧ A * t^D < 2^t := by
  let k := A * (D + 1)^D + L + 1
  have hA : A * (D + 1)^D < k := by unfold k; omega
  have hL : L < k := by unfold k; omega
  have hk : 0 < k := Nat.zero_lt_of_lt hL
  refine ⟨k * (D + 1), by nlinarith, ?_⟩
  calc
    A * (k * (D + 1))^D = A * (D + 1)^D * k^D := by rw [mul_pow]; ring
    _ < k * k^D := mul_lt_mul_of_pos_right hA (pow_pos hk _)
    _ = k^(D + 1) := by ring
    _ ≤ (2^k)^(D + 1) := Nat.pow_le_pow_left (Nat.lt_two_pow_self : k < 2 ^ k).le _
    _ = _ := by rw [← pow_mul]

-- A block of 2K pairs contributes a factor of at least two by Bernoulli.
-- There are enough pairs for tn such blocks when n = 8Kt.
lemma pairs_bound (K t n N : ℕ) (hk : 0 < K) (hn : n = 8 * (K * t))
    (hkt : 0 < K * t) (hN : N < 2^t) :
    ((N^n : ℕ) : ℝ) < (1 + 1 / (K : ℝ) / 2)^(n.choose 2) := by
  have hkR : 0 < (K : ℝ) := by exact_mod_cast hk
  have hp : 0 < 1 / (K : ℝ) / 2 := by positivity
  have hb : (2 : ℝ) ≤ (1 + 1 / (K : ℝ) / 2)^(2 * K) := by
    calc
      (2 : ℝ) = 1 + ((2 * K : ℕ) : ℝ) * (1 / (K : ℝ) / 2) := by
        push_cast
        field_simp
        ring
      _ ≤ _ := one_add_mul_le_pow (by linarith only [hp]) (2 * K)
  have he : 2 * K * (t * n) ≤ n.choose 2 := by
    rw [Nat.choose_two_right, Nat.le_div_iff_mul_le Nat.zero_lt_two]
    calc
      2 * K * (t * n) * 2 = n * (4 * (K * t)) := by ring
      _ ≤ n * (n - 1) := Nat.mul_le_mul_left n (by omega)
  rw [Nat.cast_pow]
  calc
    (N : ℝ)^n < ((2 : ℝ)^t)^n := pow_lt_pow_left₀ (by exact_mod_cast hN) (by positivity) (by omega)
    _ = (2 : ℝ)^(t * n) := by rw [← pow_mul]
    _ ≤ ((1 + 1 / (K : ℝ) / 2)^(2 * K))^(t * n) := by gcongr
    _ = (1 + 1 / (K : ℝ) / 2)^(2 * K * (t * n)) := by rw [← pow_mul]
    _ ≤ _ := pow_le_pow_right₀ (le_add_of_nonneg_right hp.le) he

-- The threshold exponent is d = 2v-3. With K = t^d and n = 8Kt,
-- N = Cn² is a constant times t^D for D = 2(d+1). The identity
-- D(v-2) + 1 = d² leaves one factor t to absorb all fixed constants.
theorem parameters (v : ℕ) (hv : 3 ≤ v) (a : ℝ) :
    ∃ n N : ℕ, ∃ p : ℝ, a * (n : ℝ)^2 < N ∧ 0 < p ∧
      2 * ((v^2 * N^(v-2) : ℕ) : ℝ) * p^(2*v-2-1) ≤ 1 ∧
      ((N^n : ℕ) : ℝ) < (1+p/2)^(n.choose 2) := by
  obtain ⟨C, hC⟩ := exists_nat_gt a
  let d := 2 * v - 2 - 1
  let D := (d + 1) * 2
  let A := C * 8^2
  obtain ⟨t, hlt, hpow⟩ := large_exponent A D (2 * v^2 * A^(v-2))
  have ht : 0 < t := Nat.zero_lt_of_lt hlt
  let K := t^d
  let n := 8 * (K * t)
  let N := C * n^2
  have hk : 0 < K := pow_pos ht d
  have hkR : 0 < (K : ℝ) := by exact_mod_cast hk
  have hnR : 0 < (n : ℝ) := by unfold n; positivity
  have hN : N = A * t^D := by
    simp only [N, n, K, A, D]
    ring
  have hnat : 2 * (v^2 * N^(v-2)) ≤ K^d := by
    have hd : d = 2 * (v - 2) + 1 := by unfold d; omega
    have he : D * (v - 2) + 1 = d * d := by
      unfold D
      rw [hd]
      ring
    calc
      2 * (v^2 * N^(v-2)) = (2 * v^2 * A^(v-2)) * t^(D * (v-2)) := by
        rw [hN, mul_pow, pow_mul t D]
        ring
      _ ≤ t * t^(D * (v-2)) := Nat.mul_le_mul_right _ hlt.le
      _ = t^(D * (v-2) + 1) := by ring
      _ = K^d := by rw [he, pow_mul t d]
  refine ⟨n, N, 1 / (K : ℝ), ?_, by positivity, ?_, ?_⟩
  · unfold N
    rw [Nat.cast_mul C (n ^ 2), Nat.cast_pow]
    exact mul_lt_mul_of_pos_right hC (pow_pos hnR _)
  · rw [one_div_pow, mul_one_div, div_le_one (pow_pos hkR _)]
    exact_mod_cast hnat
  · exact pairs_bound K t n N hk rfl (Nat.mul_pos hk ht) (hN.le.trans_lt hpow)

variable {V : Type} [Fintype V] {n N : ℕ}

def red (E : Finset (Sym2 V)) (N : ℕ) : Finset (Finset (Sym2 (Fin N))) :=
  univ.image (fun i : V ↪ Fin N => E.image (Sym2.map i))

-- Once the images of a and b are fixed, the remaining values determine
-- the embedding. Allow arbitrary functions on the remaining vertices.
lemma fixed_pair_bound (a b : V) (hab : a ≠ b) (u v : Fin N) :
    (univ.filter (fun i : V ↪ Fin N => i a = u ∧ i b = v)).card ≤
      N^(Fintype.card V - 2) := by
  let S : Finset V := {a, b}ᶜ
  calc
    _ ≤ (univ : Finset (↥S → Fin N)).card := by
      refine card_le_card_of_injOn (fun i z => i z.1) (fun _ _ => mem_univ _)
        fun i hi j hj heq => ?_
      obtain ⟨-, hia, hib⟩ := mem_filter.mp hi
      obtain ⟨-, hja, hjb⟩ := mem_filter.mp hj
      ext1 z
      by_cases hza : z = a
      · rw [hza, hia, hja]
      by_cases hzb : z = b
      · rw [hzb, hib, hjb]
      exact congrFun heq ⟨z, by simp [S, hza, hzb]⟩
    _ = _ := by
      rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
      unfold S
      rw [card_compl, card_pair hab]

-- Order the ends of the source edge to match the chosen order of u and v.
-- The source is loopless, so the two pinned vertices are always distinct.
theorem red_le (E : Finset (Sym2 V)) (he : ∀ a ∈ E, ¬ a.IsDiag) (x : Sym2 (Fin N)) :
    ((red E N).filter (fun f => x ∈ f)).card ≤
      (Fintype.card V)^2 * N^(Fintype.card V - 2) := by
  induction x using Sym2.inductionOn with | hf u v
  let P : Finset (V × V) := univ.filter fun z => z.1 ≠ z.2
  calc
    _ ≤ ((P.biUnion fun z => univ.filter fun i : V ↪ Fin N => i z.1 = u ∧ i z.2 = v).image
        fun i : V ↪ Fin N => E.image (Sym2.map i)).card := by
      refine card_le_card fun f hf => ?_
      obtain ⟨hr, hx⟩ := mem_filter.mp hf
      obtain ⟨i, -, rfl⟩ := mem_image.mp hr
      obtain ⟨e, heE, heq⟩ := mem_image.mp hx
      induction e using Sym2.inductionOn with | hf a b
      have hab : a ≠ b := fun h => he _ heE (Sym2.mk_isDiag_iff.mpr h)
      rw [Sym2.map_mk, Sym2.eq_iff] at heq
      refine mem_image.mpr ⟨i, mem_biUnion.mpr ?_, rfl⟩
      rcases heq with h | h
      · exact ⟨(a, b), mem_filter.mpr ⟨mem_univ _, hab⟩, mem_filter.mpr ⟨mem_univ _, h⟩⟩
      · exact ⟨(b, a), mem_filter.mpr ⟨mem_univ _, hab.symm⟩,
          mem_filter.mpr ⟨mem_univ _, h.2, h.1⟩⟩
    _ ≤ _ := card_image_le
    _ ≤ P.card * N^(Fintype.card V - 2) :=
      card_biUnion_le_card_mul P _ _ fun z hz => fixed_pair_bound z.1 z.2 (mem_filter.mp hz).2 u v
    _ ≤ _ := by gcongr; simpa [sq] using P.card_le_univ

lemma pattern_size (E : Finset (Sym2 V)) (b : Finset (Sym2 (Fin N))) (hb : b ∈ red E N) :
    b.card = E.card := by
  obtain ⟨i, _, rfl⟩ := mem_image.mp hb
  exact card_image_of_injective _ (Sym2.map.injective i.injective)

lemma pattern_number (E : Finset (Sym2 (Fin n))) : (red E N).card ≤ N^n :=
  card_image_le.trans (by simp [Nat.descFactorial_le_pow])

variable {α : Type} [DecidableEq α]

/-- Red subsets of S that contain no forbidden pattern. -/
def allowed (F : Finset (Finset α)) (S : Finset α) : Finset (Finset α) :=
  S.powerset.filter fun A => ∀ f ∈ F, ¬ f ⊆ A

lemma mem_allowed {F : Finset (Finset α)} {S A : Finset α} :
    A ∈ allowed F S ↔ A ⊆ S ∧ ∀ f ∈ F, ¬ f ⊆ A := by
  simp [allowed]

def mass (p : ℝ) (U : Finset (Finset α)) : ℝ := ∑ A ∈ U, p ^ A.card

lemma mass_nonneg {p : ℝ} (hp : 0 < p) (U : Finset (Finset α)) :
    0 ≤ mass p U :=
  sum_nonneg fun _ _ => pow_nonneg hp.le _

lemma mass_mono {p : ℝ} (hp : 0 < p) {U W : Finset (Finset α)}
    (h : U ⊆ W) : mass p U ≤ mass p W :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => pow_nonneg hp.le _

/-- A union bound with weights. Overlaps are allowed. -/
lemma mass_cover {p : ℝ} (hp : 0 < p) (U J : Finset (Finset α))
    (W : Finset α → Finset (Finset α)) (h : ∀ A ∈ U, ∃ j ∈ J, A ∈ W j) :
    mass p U ≤ ∑ j ∈ J, mass p (W j) := by
  calc
    _ ≤ ∑ A ∈ U, ∑ j ∈ J, if A ∈ W j then p ^ A.card else 0 := sum_le_sum fun A hA => by
      obtain ⟨j, hj, hjA⟩ := h A hA
      simpa only [if_pos hjA] using single_le_sum
        (f := fun i => if A ∈ W i then p ^ A.card else 0) (fun _ _ => by positivity) hj
    _ = _ := sum_comm
    _ ≤ _ := sum_le_sum fun j _ => by
      rw [← sum_filter]
      exact mass_mono hp fun _ ha => (mem_filter.mp ha).2

/-- Deleting all elements of t gives an injection on sets containing t.
The weight of each set is multiplied by the same factor on restoring t. -/
lemma mass_containing {p : ℝ} (hp : 0 < p) (F : Finset (Finset α))
    (S t : Finset α) :
    mass p ((allowed F S).filter fun A => t ⊆ A) ≤ p ^ t.card * mass p (allowed F S) := by
  let V := (allowed F S).filter fun A => t ⊆ A
  have ht : ∀ A ∈ V, t ⊆ A := fun _ hA => (mem_filter.mp hA).2
  have hi : Set.InjOn (fun A => A \ t) (V : Set (Finset α)) :=
    fun A hA B hB he => (sdiff_left_inj (ht A hA) (ht B hB)).mp he
  have hs : V.image (fun A => A \ t) ⊆ allowed F S := image_subset_iff.mpr fun B hB => by
    obtain ⟨hBS, hBF⟩ := mem_allowed.mp (mem_filter.mp hB).1
    exact mem_allowed.mpr ⟨sdiff_subset.trans hBS,
      fun f hf hsub => hBF f hf (hsub.trans sdiff_subset)⟩
  calc
    mass p V = p ^ t.card * mass p (V.image fun A => A \ t) := by
      unfold mass
      rw [sum_image hi, mul_sum]
      refine sum_congr rfl fun A hA => ?_
      rw [mul_comm, ← pow_add, card_sdiff_add_card_eq_card (ht A hA)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mass_mono hp hs) (by positivity)

/-- A weighted avoidance criterion. Red patterns in F must never be contained
in the chosen subset. Each blue pattern in B must be hit at least once. -/
theorem weighted [Fintype α] (F B : Finset (Finset α)) (e m L D : ℕ) (p : ℝ)
    (he : 1 ≤ e) (hp : 0 < p) (hF : ∀ f ∈ F, f.card = e)
    (hL : ∀ x : α, (F.filter (fun f => x ∈ f)).card ≤ L)
    (hB : ∀ b ∈ B, m ≤ b.card) (hD : B.card ≤ D)
    (hcost : 2 * (L : ℝ) * p ^ (e-1) ≤ 1) (hroom : (D : ℝ) < (1+p/2)^m) :
    ∃ A : Finset α, (∀ f ∈ F, ¬ f ⊆ A) ∧ ∀ b ∈ B, ∃ x ∈ b, x ∈ A := by
  -- Adding a new coordinate x multiplies the mass by at least 1 + p/2: at least half
  -- of the mass is extendible by x, since the blocked sets contain some f.erase x.
  have step (S : Finset α) (x : α) (hx : x ∉ S) :
      (1+p/2) * mass p (allowed F S) ≤ mass p (allowed F (insert x S)) := by
    let U := allowed F S
    let W := U.filter fun A => insert x A ∈ allowed F (insert x S)
    let V := W.image (insert x)
    have hxU : ∀ A ∈ U, x ∉ A := fun _ ha hxa => hx ((mem_allowed.mp ha).1 hxa)
    have hxW : ∀ A ∈ W, x ∉ A := fun A ha => hxU A (mem_filter.mp ha).1
    have hblock : mass p (U \ W) ≤ 1/2 * mass p U := by
      calc
        _ ≤ ∑ f ∈ F.filter (fun f => x ∈ f), mass p (U.filter fun A => f.erase x ⊆ A) :=
          mass_cover hp _ _ _ fun A hA => by
            obtain ⟨ha, hn⟩ := mem_sdiff.mp hA
            obtain ⟨hs, hg⟩ := mem_allowed.mp ha
            have : ¬ ∀ f ∈ F, ¬ f ⊆ insert x A := fun h =>
              hn (mem_filter.mpr ⟨ha, mem_allowed.mpr ⟨insert_subset_insert x hs, h⟩⟩)
            push_neg at this
            obtain ⟨f, hf, hsub⟩ := this
            exact ⟨f, mem_filter.mpr ⟨hf, of_not_not fun h =>
              hg f hf ((subset_insert_iff_of_notMem h).mp hsub)⟩,
              mem_filter.mpr ⟨ha, subset_insert_iff.mp hsub⟩⟩
        _ ≤ ∑ _f ∈ F.filter (fun f => x ∈ f), p ^ (e-1) * mass p U :=
          sum_le_sum fun f hf => by
            have := mass_containing hp F S (f.erase x)
            rwa [card_erase_of_mem (mem_filter.mp hf).2, hF f (mem_filter.mp hf).1] at this
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul, ← mul_assoc]
          have hj : ((F.filter (fun f => x ∈ f)).card : ℝ) ≤ L := by exact_mod_cast hL x
          apply mul_le_mul_of_nonneg_right _ (mass_nonneg hp U)
          exact (mul_le_mul_of_nonneg_right hj (pow_nonneg hp.le _)).trans (by linarith)
    have heq : mass p (U \ W) + mass p W = mass p U := by
      unfold mass
      rw [← sum_union sdiff_disjoint, sdiff_union_of_subset (filter_subset _ _)]
    have hh : mass p U / 2 ≤ mass p W := by linarith only [hblock, heq]
    have hi : Set.InjOn (insert x) (W : Set (Finset α)) := by
      intro A hA B hB he
      have := congrArg (fun D : Finset α => D.erase x) he
      simpa only [erase_insert (hxW A hA), erase_insert (hxW B hB)] using this
    have hV : mass p V = p * mass p W := by
      unfold V mass
      rw [sum_image hi, mul_sum]
      refine sum_congr rfl fun A hA => ?_
      rw [card_insert_of_notMem (hxW A hA), pow_succ']
    have hd : Disjoint U V := disjoint_left.mpr fun A ha hv => by
      obtain ⟨B, _, rfl⟩ := mem_image.mp hv
      exact hxU _ ha (mem_insert_self _ _)
    have hs : U ∪ V ⊆ allowed F (insert x S) :=
      union_subset (fun A ha => mem_allowed.mpr
          ⟨(mem_allowed.mp ha).1.trans (Finset.subset_insert _ _), (mem_allowed.mp ha).2⟩)
        (image_subset_iff.mpr fun B hB => (mem_filter.mp hB).2)
    calc
      (1+p/2) * mass p U ≤ mass p U + p * mass p W := by
        linarith only [mul_le_mul_of_nonneg_left hh hp.le]
      _ = mass p U + mass p V := by rw [hV]
      _ = mass p (U ∪ V) := (sum_union hd).symm
      _ ≤ _ := mass_mono hp hs
  -- Removing the coordinates of b costs at most a factor (1 + p/2)^|b|.
  have hcomp (b : Finset α) :
      (1+p/2)^b.card * mass p (allowed F (univ \ b)) ≤ mass p (allowed F univ) := by
    induction b using Finset.induction_on with
    | empty => simp
    | @insert x b hx ih =>
      have := step _ x (by simp : x ∉ univ \ insert x b)
      rw [sdiff_insert, insert_erase (mem_sdiff.2 ⟨mem_univ _, hx⟩)] at this
      rw [card_insert_of_notMem hx, pow_succ, mul_assoc, sdiff_insert]
      exact (mul_le_mul_of_nonneg_left this (by positivity)).trans ih
  have hz : 0 < mass p (allowed F univ) :=
    sum_pos (fun _ _ => pow_pos hp _) ⟨∅, mem_allowed.mpr ⟨empty_subset _, fun f hf hsub => by
      have hh := card_le_card hsub
      rw [hF f hf, card_empty] at hh
      omega⟩⟩
  by_contra! hn
  have hw := mass_cover hp (allowed F univ) B (fun b => allowed F (univ \ b)) fun A ha => by
    obtain ⟨b, hb, h⟩ := hn A (mem_allowed.mp ha).2
    exact ⟨b, hb, mem_allowed.mpr
      ⟨fun x hx => mem_sdiff.mpr ⟨mem_univ _, fun h' => h x h' hx⟩, (mem_allowed.mp ha).2⟩⟩
  have hext : (1+p/2)^m * mass p (allowed F univ) ≤ D * mass p (allowed F univ) := by
    calc
      _ ≤ (1+p/2)^m * ∑ b ∈ B, mass p (allowed F (univ \ b)) :=
        mul_le_mul_of_nonneg_left hw (by positivity)
      _ = ∑ b ∈ B, (1+p/2)^m * mass p (allowed F (univ \ b)) := mul_sum _ _ _
      _ ≤ ∑ _b ∈ B, mass p (allowed F univ) := sum_le_sum fun b hb => le_trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (hB b hb))
          (mass_nonneg hp _)) (hcomp b)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hD) hz.le
  exact (not_lt_of_ge hext) (mul_lt_mul_of_pos_right hroom hz)

end SparseRamsey

open SimpleGraph

theorem OMA.solution : OMA.R_Erdos568_erdos_568_R2_H2_R1_H2_R1.H1 := by
  intro V _ G _ a _ hR s hs
  have h2 : (∑ x ∈ s, #(s.filter (G.Adj x))) = 2 * #(G.induce ↑s).edgeFinset := by
    rw [← sum_degrees_eq_twice_card_edges, ← sum_finset_coe]
    exact sum_congr rfl fun x _ => (OMA.R_Erdos568_erdos_568_R2.restrict_degree G s x).symm
  by_contra! hbad
  obtain ⟨E, hE, hsize⟩ :=
    exists_subset_card_eq (show 2 * #s - 2 ≤ #(G.induce ↑s).edgeFinset by omega)
  obtain ⟨n, N, p, hN, hp, hcost, hroom⟩ := SparseRamsey.parameters #s hs a
  let U := (completeGraph (Fin n)).edgeFinset
  have hU : U.card = n.choose 2 := by
    simpa [U, completeGraph] using (card_edgeFinset_top_eq_card_choose_two (V := Fin n))
  obtain ⟨A, hred, hblue⟩ := SparseRamsey.weighted (SparseRamsey.red E N)
    (SparseRamsey.red U N) _ _ _ _ p (by omega) hp
    (fun f hf => (SparseRamsey.pattern_size E f hf).trans hsize)
    (fun x => by
      simpa using SparseRamsey.red_le E (fun x hx => not_isDiag_of_mem_edgeFinset (hE hx)) x)
    (fun b hb => ((SparseRamsey.pattern_size U b hb).trans hU).ge)
    (SparseRamsey.pattern_number U) hcost hroom
  rcases OMA.R_Erdos568_erdos_568_R2_H2_R1_H2_R1.ramsey_embed_of_le G (completeGraph (Fin n))
      (fromEdgeSet (A : Set (Sym2 (Fin N)))) (by
        rw [Fintype.card_fin, Fintype.card_fin]
        exact_mod_cast (hR n).trans hN.le) with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
  · apply hred _ (mem_image.mpr
      ⟨⟨fun x => f x.1, f.injective.comp Subtype.val_injective⟩, mem_univ _, rfl⟩)
    intro x hx
    obtain ⟨e, he, rfl⟩ := mem_image.mp hx
    induction e using Sym2.inductionOn with
    | _ u v =>
      have h : G.Adj u.1 v.1 := mem_edgeFinset.mp (hE he)
      exact (f.toHom.map_rel' h).1
  · obtain ⟨x, hx, hxA⟩ := hblue _ (mem_image.mpr ⟨f.toEmbedding, mem_univ _, rfl⟩)
    obtain ⟨e, he, rfl⟩ := mem_image.mp hx
    induction e using Sym2.inductionOn with
    | _ u v =>
      have h : (completeGraph (Fin n)).Adj u v := mem_edgeFinset.mp he
      obtain ⟨hne, hn⟩ := (compl_adj _ _ _).mp (f.toHom.map_rel' h)
      exact hn ⟨hxA, hne⟩
end
