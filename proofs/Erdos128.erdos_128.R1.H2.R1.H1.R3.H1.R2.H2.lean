import OMAReductions.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2

/-!
# Sparse halves from an independent set of size at least three eighths

Keep every vertex of J and give each vertex of its complement A a common
weight q. The cost is q times the total edge count minus q(1-q) times the
edge count inside A. The two density obstructions of H2 ensure a sufficient
discount. When 13|A| ≥ 8n use q = 1/5 and the reservoir obstruction.
Otherwise q = 3/16 suffices by the two-shore obstruction.

We use the energy identities of the parent reduction R2 (#379392), its
induced-edge count from @ashnewmanjones, and the finite rounding lemma
of @bigdegenenergy (#260573) in the R3 ancestor by @damred.
-/
namespace ThreeEighths
open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2
open OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3.RadiusSparse (round_to)

theorem enough {n a e : ℕ} (h : 8*n ≤ 13*a)
    (hres : n*a+4*e ≤ 2*a^2 → 1663*a^2 < 20000*e) :
    n^2 ≤ 32*e := by
  have hsq := Nat.mul_le_mul h h
  by_cases hc : n*a+4*e ≤ 2*a^2
  · nlinarith only [hsq,hres hc]
  · nlinarith only [hsq,Nat.mul_le_mul_right a h,lt_of_not_ge hc]

variable {V : Type} [Fintype V] [DecidableEq V]
def mark (S : Finset V) (x : V) : ℚ := if x ∈ S then 1 else 0
def energy (G : SimpleGraph V) [DecidableRel G.Adj] (f g : V → ℚ) : ℚ :=
  ∑ x : V, ∑ y : V, if G.Adj x y then f x*g y else 0

theorem zero_edges (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V)
    (ind : ∀ u ∈ J, ∀ v ∈ J, ¬G.Adj u v) :
    (G.induce (J : Set V)).edgeSet.ncard = 0 := by
  have h : energy G (mark J) (mark J) = 0 := no_edges G J J ind
  have he : energy G (mark J) (mark J) =
      2*((G.induce (J : Set V)).edgeSet.ncard:ℚ) := partCount G J
  exact_mod_cast (show ((G.induce (J : Set V)).edgeSet.ncard:ℚ) = 0 by
    linarith only [h,he])

theorem sample (G : SimpleGraph V) [DecidableRel G.Adj] (J : Finset V)
    (ind : ∀ u ∈ J, ∀ v ∈ J, ¬G.Adj u v)
    (q : ℚ) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hmass : (Fintype.card V:ℚ)/2 ≤ J.card+q*((Jᶜ : Finset V).card:ℚ))
    (hpay : q*(G.edgeSet.ncard:ℚ) - q*(1-q)*
      ((G.induce (↑(Jᶜ : Finset V) : Set V)).edgeSet.ncard:ℚ) ≤
        (Fintype.card V:ℚ)^2/50) :
    ∃ T : Finset V, T.card = Fintype.card V/2 ∧
      50*(G.induce (T : Set V)).edgeSet.ncard ≤ (Fintype.card V)^2 := by
  let A := Jᶜ
  let w (x : V) := 1*mark J x + q*mark A x
  have h0 : energy G (mark J) (mark J) = 0 := no_edges G J J ind
  have ha : energy G (mark A) (mark A) =
      2*((G.induce (A:Set V)).edgeSet.ncard:ℚ) := partCount G A
  have hones : (fun _ : V => (1:ℚ)) = fun x => 1*mark J x + 1*mark A x := by
    funext x
    by_cases hx : x ∈ J <;> simp [mark,A,hx]
  have htotal : energy G (fun _ => 1) (fun _ => 1) = 2*(G.edgeSet.ncard:ℚ) :=
    totalEnergy G
  have hsplit (u : ℚ) :
      energy G (fun x => 1*mark J x + u*mark A x) (fun x => 1*mark J x + u*mark A x) =
      1^2*energy G (mark J) (mark J) + 2*1*u*energy G (mark J) (mark A) +
      u^2*energy G (mark A) (mark A) := mixCost G (mark J) (mark A) 1 u
  rw [hones,hsplit,h0,ha] at htotal
  have hbox (x : V) : 0 ≤ w x ∧ w x ≤ 1 := by
    by_cases hx : x ∈ J <;> simp [w,mark,A,hx,hq,hq']
  have hw : (Fintype.card V:ℚ)/2 ≤ ∑ x, w x := by
    have hmark (S : Finset V) : ∑ x, mark S x = (S.card:ℚ) := sum_mark S
    unfold w
    rw [sum_add_distrib,← mul_sum,← mul_sum,hmark,hmark,one_mul]
    exact hmass
  have hcost : energy G w w ≤ 2*((Fintype.card V:ℚ)^2 / 50) := by
    unfold w
    rw [hsplit,h0,ha]
    change q*(G.edgeSet.ncard:ℚ) - q*(1-q)*
      ((G.induce (A:Set V)).edgeSet.ncard:ℚ) ≤ _ at hpay
    linarith only [hpay,congrArg (fun z => q*z) htotal]
  obtain ⟨T,ht,hT⟩ := round_to G w ((Fintype.card V:ℚ)^2/50)
    (by positivity) hbox hw hcost
  refine ⟨T,ht,?_⟩
  exact_mod_cast (show 50*((G.induce (T:Set V)).edgeSet.ncard:ℚ) ≤
    (Fintype.card V:ℚ)^2 by linarith only [hT])

end ThreeEighths

open ThreeEighths Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R1_H1_R3_H1_R2.H2 := by
  intro V _ G _tri _low _high _rad _ann hden hcut hres hind
  classical
  obtain ⟨J,ind,hJ⟩ := hind
  let A := Jᶜ
  have hsize : J.card+A.card = Fintype.card V := card_add_card_compl J
  have hc := hcut J A hsize
  rw [zero_edges G J ind,zero_add] at hc
  have hm : (J.card:ℚ) + A.card = Fintype.card V := by exact_mod_cast hsize
  have hd : 8*(G.edgeSet.ncard:ℚ) ≤ (Fintype.card V:ℚ)^2 := by exact_mod_cast hden
  suffices ∃ T : Finset V, T.card = Fintype.card V/2 ∧
      50*(G.induce (T : Set V)).edgeSet.ncard ≤ (Fintype.card V)^2 by
    obtain ⟨T,hT,ht⟩ := this
    exact ⟨(T : Set V),by rw [Set.ncard_coe_finset,hT]; omega,ht⟩
  by_cases h : 8*Fintype.card V ≤ 13*A.card
  · have hJ' : 3*(Fintype.card V:ℚ) ≤ 8*(J.card:ℚ) := by exact_mod_cast hJ
    have ha : A.Nonempty := by
      apply card_pos.mp
      by_contra! e
      have : Fintype.card V = 0 := by omega
      rw [this] at _low hden
      omega
    have hb : (Fintype.card V:ℚ)^2 ≤ 32*((G.induce (A : Set V)).edgeSet.ncard:ℚ) := by
      exact_mod_cast enough h (hres A ha)
    apply sample G J ind (1/5) (by norm_num) (by norm_num)
    · change _ ≤ (J.card:ℚ)+(1/5)*(A.card:ℚ)
      linarith only [hm,hJ']
    · change (1/5)*(G.edgeSet.ncard:ℚ)-(1/5)*(1-1/5)*
        ((G.induce (A:Set V)).edgeSet.ncard:ℚ) ≤ _
      linarith only [hd,hb]
  · have hA : 13*(A.card:ℚ) < 8*(Fintype.card V:ℚ) := by exact_mod_cast lt_of_not_ge h
    have hb : 299*(Fintype.card V:ℚ)^2 <
        10000*((G.induce (A : Set V)).edgeSet.ncard:ℚ) := by exact_mod_cast hc
    apply sample G J ind (3/16) (by norm_num) (by norm_num)
    · change _ ≤ (J.card:ℚ)+(3/16)*(A.card:ℚ)
      linarith only [hm,hA]
    · change (3/16)*(G.edgeSet.ncard:ℚ)-(3/16)*(1-3/16)*
        ((G.induce (A:Set V)).edgeSet.ncard:ℚ) ≤ _
      linarith only [hd,hb,sq_nonneg (Fintype.card V:ℚ)]
