import OMAReductions.R_Erdos82_erdos_82_R2_H2_R1
import Mathlib

-- Credit: @kumagi

/-!
# From Ramsey richness to four internal adjacency patterns

The first input is an integer consequence of Kwan and Sudakov,
https://arxiv.org/abs/1712.05656, Lemma 3.1. The scale is t⁴ ≤ n < 16t⁴.
Their exceptional set of size at most n^(1/5) costs at most t for large t.
Choose 1/D less than half the richness fraction, then use their lemma with
δ = 1/D. This leaves room to exclude a vertex from its own nonneighbors.

The thinning argument here is deterministic. A new vertex must avoid the
exceptional sets for previously chosen vertices. At the same time it halves
the weight of every large pattern class that it hits. The resulting sample
has witnesses INSIDE the sample for all four patterns of EVERY pair.

The remaining question only concerns Ramsey graphs of order C·2^k with
at least 2^k witnesses per pattern. Both the graph and its complement
then have diameter at most two.
-/

namespace OMA.R_Erdos82_erdos_82_R2_H2_R1_H1_R2

open SimpleGraph Finset Filter
open scoped Classical

def H1 : Prop :=
  ∀ M : ℕ, 1 ≤ M → ∃ D K N : ℕ, 1 ≤ D ∧ 1 ≤ K ∧
    ∀ t : ℕ, N ≤ t → ∀ n : ℕ, t^4 ≤ n → n < 16*t^4 →
    ∀ G : SimpleGraph (Fin n),
      G.indepNum < M * (Nat.log 2 n + 1) → G.cliqueNum < M * (Nat.log 2 n + 1) →
      ∃ U : Finset (Fin n), n ≤ K * U.card ∧
        ∀ W ⊆ U, U.card ≤ D * W.card → ∀ b : Bool,
          (U.filter fun v => D * (W.filter fun z => z ≠ v ∧ (G.Adj v z ↔ b = true)).card
            < W.card).card ≤ t

/-- Open input, restricted to a fixed multiple of a dyadic size. -/
def H2 : Prop :=
  ∀ C L : ℕ, 8 ≤ C → 1 ≤ L → ∃ R : ℕ, ∀ k : ℕ, R ≤ k →
    ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), ∀ Y : Finset (Fin n), Y.card = C * 2^k →
      (∀ T ⊆ Y, G.IsClique T ∨ G.IsIndepSet T → T.card < L*(k+1)) →
      (∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → ∀ a b : Bool,
        2^k ≤ (Y.filter fun z => z ≠ u ∧ z ≠ v ∧
          (G.Adj u z ↔ a = true) ∧ (G.Adj v z ↔ b = true)).card) →
      ∃ S ⊆ Y, L*(k+1) ≤ S.card ∧
        ∃ d : ℕ, ∀ u ∈ S, (S.filter fun v => G.Adj u v).card = d

variable {V : Type} [DecidableEq V]

lemma average_one (X S W : Finset V) (B : ℕ) (hB : 0 < B)
    (fresh : ∀ x ∈ X, x ∉ S) (hit : 2 * X.card ≤ B * (X ∩ W).card) :
    (∑ x ∈ X, (1 + 1 / (B : ℚ)) * (1/2 : ℚ) ^ ((insert x S ∩ W).card)) ≤
      ∑ _x ∈ X, (1/2 : ℚ) ^ ((S ∩ W).card) := by
  let w := (1/2 : ℚ) ^ ((S ∩ W).card)
  have h : (∑ x ∈ X, (1/2 : ℚ) ^ ((insert x S ∩ W).card)) =
      (X.card : ℚ) * w - ((X ∩ W).card : ℚ) * (w/2) := by
    calc
      _ = ∑ x ∈ X, (w - if x ∈ W then w/2 else 0) := by
        refine sum_congr rfl fun x hx => ?_
        by_cases h : x ∈ W
        · have hn : x ∉ S ∩ W := fun he => fresh x hx (mem_inter.mp he).1
          rw [insert_inter_of_mem h, card_insert_of_notMem hn, pow_succ, if_pos h]
          unfold w
          ring
        rw [insert_inter_of_notMem h, if_neg h, sub_zero]
      _ = _ := by rw [sum_sub_distrib, sum_ite_mem]; simp [nsmul_eq_mul]
  rw [← mul_sum, h, sum_const, nsmul_eq_mul]
  change _ ≤ (X.card : ℚ) * w
  have hh : 2 * (X.card : ℚ) ≤ (B : ℚ) * ((X ∩ W).card : ℚ) := by exact_mod_cast hit
  have hw : 0 ≤ w := by unfold w; positivity
  have hp : 0 < (B : ℚ) := by positivity
  field_simp
  linarith [mul_le_mul_of_nonneg_right hh hw,
    mul_nonneg (Nat.cast_nonneg (α := ℚ) (X ∩ W).card) hw]

lemma greedy (F : Finset (Finset V)) (P : Finset V → Prop) (B m : ℕ)
    (hB : 0 < B) (base : P ∅)
    (step : ∀ S, P S → S.card < m → ∃ X : Finset V, X.Nonempty ∧
      (∀ x ∈ X, x ∉ S ∧ P (insert x S)) ∧ ∀ W ∈ F, 2 * X.card ≤ B * (X ∩ W).card) :
    ∀ i ≤ m, ∃ S, P S ∧ S.card = i ∧
      (1 + 1 / (B : ℚ))^i * (∑ W ∈ F, (1/2 : ℚ)^((S ∩ W).card)) ≤ F.card := by
  intro i
  induction i with
  | zero =>
    intro _
    exact ⟨∅,base,rfl,by simp⟩
  | succ i ih =>
    intro hi
    obtain ⟨S,hs,hc,hw⟩ := ih (by omega)
    obtain ⟨X,hX,good,hit⟩ := step S hs (by omega)
    let r := 1 + 1 / (B : ℚ)
    let w (Y : Finset V) (W : Finset V) := (1/2 : ℚ)^((Y ∩ W).card)
    have hav : (∑ x ∈ X, ∑ W ∈ F, r * w (insert x S) W) ≤
        ∑ _x ∈ X, ∑ W ∈ F, w S W := by
      rw [sum_comm, sum_comm (s := X) (t := F)]
      exact sum_le_sum fun W hW =>
        average_one X S W B hB (fun x hx => (good x hx).1) (hit W hW)
    obtain ⟨x,hx,h⟩ := exists_le_of_sum_le hX hav
    rw [← mul_sum] at h
    refine ⟨insert x S,(good x hx).2,by rw [card_insert_of_notMem (good x hx).1,hc],?_⟩
    rw [pow_succ, mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left h (by positivity)) hw

/-- A simultaneous hitting lemma for any hereditary selection process
with sufficiently many choices in each target at every stage. -/
theorem select_hits (F : Finset (Finset V)) (P : Finset V → Prop) (B t : ℕ)
    (hB : 0 < B) (hF : F.card < 2^t) (base : P ∅)
    (step : ∀ S, P S → S.card < B*(2*t) → ∃ X : Finset V, X.Nonempty ∧
      (∀ x ∈ X, x ∉ S ∧ P (insert x S)) ∧ ∀ W ∈ F, 2 * X.card ≤ B * (X ∩ W).card) :
    ∃ S, P S ∧ S.card = B*(2*t) ∧ ∀ W ∈ F, t ≤ (S ∩ W).card := by
  obtain ⟨S,hs,hc,hw⟩ := greedy F P B _ hB base step _ le_rfl
  refine ⟨S,hs,hc,?_⟩
  intro W hW
  by_contra! h
  have hp : (0 : ℚ) < B := by positivity
  have htwo : (2 : ℚ) ≤ (1 + 1/(B : ℚ))^B := by
    have h1 := one_add_mul_le_pow (show (-2 : ℚ) ≤ 1/B by
      linarith [show (0 : ℚ) ≤ 1/B by positivity]) B
    rwa [mul_one_div,div_self hp.ne',show (1 : ℚ) + 1 = 2 by norm_num] at h1
  have hbig : (2 : ℚ)^(2*t) ≤ (1 + 1/(B : ℚ))^(B*(2*t)) := by
    rw [pow_mul _ B]
    exact pow_le_pow_left₀ (by norm_num) htwo _
  have hsmall : (1/2 : ℚ)^t ≤ ∑ Z ∈ F, (1/2 : ℚ)^((S ∩ Z).card) := by
    refine le_trans ?_ (single_le_sum (f := fun Z => (1/2 : ℚ)^((S ∩ Z).card))
      (fun _ _ => by positivity) hW)
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h.le
  have hbound := (mul_le_mul hbig hsmall (by positivity) (by positivity)).trans hw
  rw [two_mul, pow_add, mul_assoc, ← mul_pow, show (2 : ℚ) * (1/2) = 1 by norm_num,
    one_pow, mul_one] at hbound
  exact (not_le.mpr (show (F.card : ℚ) < 2^t by exact_mod_cast hF)) hbound

lemma admissible_choices (U R : Finset V) (D : ℕ) (hD : 0 < D)
    (hR : 2 * D^2 * R.card < U.card) :
    (U \ R).Nonempty ∧ ∀ W ⊆ U, U.card ≤ D^2 * W.card →
      2 * (U \ R).card ≤ 4 * D^2 * ((U \ R) ∩ W).card := by
  have hle : R.card ≤ 2 * D^2 * R.card := Nat.le_mul_of_pos_left _ (by positivity)
  constructor
  · by_contra hn
    have sub : U ⊆ R := by
      intro u hu
      by_contra h
      exact hn ⟨u,mem_sdiff.mpr ⟨hu,h⟩⟩
    exact (not_le.mpr (hle.trans_lt hR)) (card_le_card sub)
  intro W hW h
  have cut : W ⊆ R ∪ ((U \ R) ∩ W) := by
    intro w hw
    by_cases hwr : w ∈ R
    · exact mem_union_left _ hwr
    exact mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hW hw,hwr⟩,hw⟩)
  have bd := (card_le_card cut).trans (card_union_le _ _)
  have bd' : (U \ R).card ≤ U.card := card_le_card sdiff_subset
  linarith [Nat.mul_le_mul_left (D^2) bd]

set_option maxHeartbeats 600000 in
theorem thin_system (U : Finset V) (A : V → Bool → Finset V)
    (sub : ∀ v a, A v a ⊆ U) (D t : ℕ) (hD : 0 < D)
    (hsize : 2*D^2 * ((4*D^2*(2*t))*(1+4*t) + 2*t) < U.card)
    (hfew : 4 * U.card^2 < 2^t)
    (rich : ∀ W ⊆ U, U.card ≤ D * W.card → ∀ b : Bool,
      (U.filter fun v => D * (W ∩ A v b).card < W.card).card ≤ t) :
    ∃ Y ⊆ U, Y.card = 4*D^2*(2*t) ∧
      ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → ∀ a b : Bool, t ≤ (Y ∩ (A u a ∩ A v b)).card := by
  let I := (U ×ˢ U) ×ˢ (univ : Finset (Bool × Bool))
  let pat (i : (V × V) × (Bool × Bool)) := A i.1.1 i.2.1 ∩ A i.1.2 i.2.2
  let F := (I.image pat).filter (fun W => U.card ≤ D^2 * W.card)
  have hF : F.card < 2^t := by
    have hle : F.card ≤ I.card := (card_filter_le _ _).trans card_image_le
    have hi : I.card = 4 * U.card^2 := by simp [I]; ring
    omega
  let P (S : Finset V) := S ⊆ U ∧ (∀ u ∈ S, ∀ a, U.card ≤ D * (A u a).card) ∧
    ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ∀ a b, U.card ≤ D^2 * (A u a ∩ A v b).card
  let bad (W : Finset V) := (univ : Finset Bool).biUnion fun b =>
    U.filter fun v => D * (W ∩ A v b).card < W.card
  have bad_bound (W) (hW : W ⊆ U) (h : U.card ≤ D * W.card) : (bad W).card ≤ 2*t := by
    simpa [bad] using card_biUnion_le_card_mul (univ : Finset Bool)
      (fun b => U.filter fun v => D * (W ∩ A v b).card < W.card) t
      (fun b _ => rich W hW h b)
  have good {W : Finset V} {v : V} (hv : v ∈ U) (h : v ∉ bad W) (b : Bool) :
      W.card ≤ D * (W ∩ A v b).card := by
    by_contra! hh
    exact h (mem_biUnion.mpr ⟨b,mem_univ _,mem_filter.mpr ⟨hv,hh⟩⟩)

  have step : ∀ S, P S → S.card < 4*D^2*(2*t) → ∃ X : Finset V, X.Nonempty ∧
      (∀ x ∈ X, x ∉ S ∧ P (insert x S)) ∧ ∀ W ∈ F, 2 * X.card ≤ 4*D^2 * (X ∩ W).card := by
    intro S hS hcard
    obtain ⟨hs,hrow,hpair⟩ := hS
    let block (u : V) := (univ : Finset Bool).biUnion fun a => bad (A u a)
    let R := S ∪ S.biUnion block ∪ bad U
    have hb (u) (hu : u ∈ S) : (block u).card ≤ 4*t := by
      have h := card_biUnion_le_card_mul (univ : Finset Bool) (fun a => bad (A u a))
        (2*t) (fun a _ => bad_bound _ (sub u a) (hrow u hu a))
      simpa [block,← mul_assoc] using h
    have hR : 2*D^2 * R.card < U.card := by
      have h1 := card_biUnion_le_card_mul S block (4*t) hb
      have h2 := bad_bound U (Subset.refl _) (Nat.le_mul_of_pos_left _ hD)
      have h3 := card_union_le S (S.biUnion block)
      have h4 : R.card ≤ _ := card_union_le (S ∪ S.biUnion block) (bad U)
      apply lt_of_le_of_lt _ hsize
      apply Nat.mul_le_mul_left
      linarith [Nat.mul_le_mul_right (1 + 4*t) hcard.le]
    obtain ⟨hne,hcover⟩ := admissible_choices U R D hD hR
    refine ⟨U \ R,hne,?_,?_⟩
    · intro x hx
      obtain ⟨hxU,hxR⟩ := mem_sdiff.mp hx
      simp only [R,mem_union,not_or] at hxR
      have row (a) : U.card ≤ D * (A x a).card := by
        simpa only [inter_eq_right.mpr (sub x a)] using good hxU hxR.2 a
      have edge (u) (hu : u ∈ S) (a b : Bool) :
          U.card ≤ D^2 * (A u a ∩ A x b).card := by
        have hnot : x ∉ bad (A u a) := fun h =>
          hxR.1.2 (mem_biUnion.mpr ⟨u,hu,mem_biUnion.mpr ⟨a,mem_univ _,h⟩⟩)
        rw [pow_two, mul_assoc]
        exact (hrow u hu a).trans (Nat.mul_le_mul_left D (good hxU hnot b))
      refine ⟨hxR.1.1,insert_subset hxU hs,?_,?_⟩
      · intro u hu
        rcases mem_insert.mp hu with rfl | hu
        · exact row
        exact hrow u hu
      intro u hu v hv hne a b
      rcases mem_insert.mp hu with rfl | hu' <;> rcases mem_insert.mp hv with rfl | hv'
      · contradiction
      · rw [inter_comm]; exact edge v hv' b a
      · exact edge u hu' a b
      · exact hpair u hu' v hv' hne a b
    · intro W hW
      obtain ⟨hi,hsz⟩ := mem_filter.mp hW
      obtain ⟨i,_,rfl⟩ := mem_image.mp hi
      exact hcover _ (Subset.trans inter_subset_left (sub _ _)) hsz
  obtain ⟨Y,⟨hY,_,hp⟩,hc,hit⟩ :=
    select_hits F P _ t (by positivity : 0 < 4*D^2) hF (by simp [P]) step
  refine ⟨Y,hY,hc,?_⟩
  intro u hu v hv hne a b
  exact hit _ (mem_filter.mpr ⟨mem_image.mpr ⟨((u,v),(a,b)),
    mem_product.mpr ⟨mem_product.mpr ⟨hY hu,hY hv⟩,mem_univ _⟩,rfl⟩, hp u hu v hv hne a b⟩)

lemma eventual_room : ∃ T : ℕ, ∀ t : ℕ, T ≤ t → 1024*t^8 < 2^t := by
  have hh := tendsto_pow_const_div_const_pow_of_one_lt 8 (show (1 : ℝ) < 2 by norm_num)
  obtain ⟨T,hT⟩ := eventually_atTop.1 (hh.eventually
    (gt_mem_nhds (show (0 : ℝ) < 1/1024 by norm_num)))
  refine ⟨T, fun t ht => ?_⟩
  have h := (div_lt_iff₀ (by positivity : 0 < (2 : ℝ)^t)).mp (hT t ht)
  exact_mod_cast (show (1024 : ℝ)*t^8 < 2^t by linarith)

lemma space {D K t m : ℕ} (ht : K * (80*D^4 + 4*D^2) < t) (hm : t^4 ≤ K * m) :
    2*D^2 * ((4*D^2*(2*t))*(1+4*t) + 2*t) < m := by
  have hp : 0 < t := by omega
  have e : t ≤ t^2 := by nlinarith
  apply Nat.lt_of_mul_lt_mul_left (a := K)
  calc
    _ ≤ K * ((80*D^4 + 4*D^2) * t^2) := by
      apply Nat.mul_le_mul_left
      linarith [Nat.mul_le_mul_left (16*D^4 + 4*D^2) e]
    _ = K * (80*D^4 + 4*D^2) * t^2 := by ring
    _ < t^2 * t^2 := Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le ht e) (by positivity)
    _ = t^4 := by ring
    _ ≤ K*m := hm

lemma scale {n R : ℕ} (hn : 2^(4*R) ≤ n) :
    ∃ k : ℕ, R ≤ k ∧ (2^k)^4 ≤ n ∧ n < 16*(2^k)^4 ∧
      Nat.log 2 n + 1 ≤ 4*(k+1) := by
  let k := Nat.log 2 n / 4
  have hlog := Nat.log_mono_right (b := 2) hn
  rw [Nat.log_pow (by decide)] at hlog
  have hlo : k*4 ≤ Nat.log 2 n := by unfold k; omega
  have hhi : Nat.log 2 n + 1 ≤ 4*(k+1) := by unfold k; omega
  refine ⟨k, by unfold k; omega, ?_, ?_, hhi⟩
  · rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) hlo).trans
      (Nat.pow_log_le_self _ (ne_of_gt (lt_of_lt_of_le (by positivity) hn)))
  · calc
      n < 2^(Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) _
      _ ≤ 2^(4*(k+1)) := Nat.pow_le_pow_right (by decide) hhi
      _ = 16*(2^k)^4 := by rw [show 4*(k+1) = 4+k*4 by omega, pow_add, pow_mul]; norm_num

/-- The two Ramsey inequalities alone suffice for this reduction. -/
theorem ramsey_case (extract : H1) (reg : H2) (M : ℕ) (hM : 1 ≤ M) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ G : SimpleGraph (Fin n),
      G.indepNum < M * (Nat.log 2 n + 1) → G.cliqueNum < M * (Nat.log 2 n + 1) →
      ∃ S : Finset (Fin n), M * (Nat.log 2 n + 1) ≤ S.card ∧
        ∃ d : ℕ, ∀ u ∈ S, (S.filter fun v => G.Adj u v).card = d := by
  obtain ⟨D,K,N,hD,hK,rich⟩ := extract M hM
  obtain ⟨T,hT⟩ := eventual_room
  obtain ⟨R,hreg⟩ := reg (8*D^2) (4*M) (Nat.le_mul_of_pos_right _ (by positivity)) (by omega)
  let J := N + T + R + K * (80*D^4 + 4*D^2) + 1
  refine ⟨2^(4*J), ?_⟩
  intro n hn G hi hc
  obtain ⟨k,hk,lo,up,hl⟩ := scale hn
  let t := 2^k
  have ht : J ≤ t := hk.trans (Nat.lt_two_pow_self (n := k)).le
  unfold J at ht
  obtain ⟨U,hu,good⟩ := rich t (by omega) n lo up G hi hc
  let A (u : Fin n) (a : Bool) :=
    U.filter fun z => z ≠ u ∧ (G.Adj u z ↔ a = true)
  have hsub (u) (a) : A u a ⊆ U := filter_subset _ _
  have hs := space (D := D) (K := K) (t := t) (by omega) (lo.trans hu)
  have hcount : 4 * U.card^2 < 2^t := by
    have hu' : U.card ≤ n := by simpa using card_le_univ U
    calc
      _ ≤ 4*(16*t^4)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hu'.trans up.le) _)
      _ = 1024*t^8 := by ring
      _ < _ := hT t (by omega)
  have hgood : ∀ W ⊆ U, U.card ≤ D * W.card → ∀ b : Bool,
      (U.filter fun v => D * (W ∩ A v b).card < W.card).card ≤ t := by
    intro W hW h b
    have hfilter (v) : W ∩ A v b = W.filter fun z => z ≠ v ∧ (G.Adj v z ↔ b = true) := by
      ext z
      simp [A]
      exact fun hz => by simp [hW hz]
    simp_rw [hfilter]
    exact good W hW h b
  obtain ⟨Y,hy,hsize,hpat⟩ := thin_system U A hsub D t hD hs hcount hgood
  have hsize' : Y.card = 8*D^2*t := by rw [hsize]; ring
  have patterns : ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → ∀ a b : Bool,
      t ≤ (Y.filter fun z => z ≠ u ∧ z ≠ v ∧
        (G.Adj u z ↔ a = true) ∧ (G.Adj v z ↔ b = true)).card := by
    intro u hu v hv hne a b
    apply (hpat u hu v hv hne a b).trans
    apply card_le_card
    intro z hz
    obtain ⟨hzY,hz'⟩ := mem_inter.mp hz
    obtain ⟨hz1,hz2⟩ := mem_inter.mp hz'
    obtain ⟨_,zu,ua⟩ := mem_filter.mp hz1
    obtain ⟨_,zv,vb⟩ := mem_filter.mp hz2
    exact mem_filter.mpr ⟨hzY,zu,zv,ua,vb⟩
  have target : M * (Nat.log 2 n + 1) ≤ 4*M * (k+1) :=
    (Nat.mul_le_mul_left M hl).trans_eq (by ring)
  have tight : ∀ T ⊆ Y, G.IsClique T ∨ G.IsIndepSet T → T.card < 4*M*(k+1) := by
    intro T _ h
    rcases h with h | h
    · exact lt_of_le_of_lt h.card_le_cliqueNum (hc.trans_le target)
    exact lt_of_le_of_lt h.card_le_indepNum (hi.trans_le target)
  unfold J at hk
  obtain ⟨S,_,hcard,hdeg⟩ := hreg k (by omega) n G Y hsize' tight patterns
  exact ⟨S,target.trans hcard,hdeg⟩

theorem main : H1 → H2 → OMA.R_Erdos82_erdos_82_R2_H2_R1.H1 := by
  intro extract reg M hM
  obtain ⟨N,hN⟩ := ramsey_case extract reg M hM
  exact ⟨N,fun n hn G hi hc _ _ _ _ => hN n hn G hi hc⟩


end OMA.R_Erdos82_erdos_82_R2_H2_R1_H1_R2
