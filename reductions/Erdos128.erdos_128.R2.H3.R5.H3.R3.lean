import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5

/-! # A sharp spectral degree threshold, without a cap on inertia

The degree here counts distinct full neighborhoods represented at one vertex,
not its number of neighbors with duplicate rows. At negative adjacency index
q ≥ 3 the threshold is strictly more than 3 · 2^(q−3). Above it, the graph maps
to the paired-shore cube on q−1 coordinates. When equality holds, iterated
matched neighborhood extensions of the Wagner graph show this structural
conclusion is false in general. No sparse-half sharpness claim is made.

H1 isolates that graph-homomorphism theorem. H2 is the general weighted paired-
shore sparse-half bound in equivalent finite-preimage form; a conventional
proof of the arbitrary-pair bound is due to Javier Núñez Gallego-Albertos,
“Spectral Inertia, Linear Balance, and Structural Restrictions on Minimal
Counterexamples”, § Arbitrary shores and antineighborhoods. H3 concerns counterexamples that do not map to ANY
triangle-free host crossing this sharp distinct-neighborhood threshold. The
source graph itself need not have low inertia, bounded order or equal fibers.
-/
-- Reduction Erdos128.erdos_128.R2.H3.R5.H3.R3 of Erdős Problem 128
-- Credit: @damred
namespace OMA.R_Erdos128_erdos_128_R2_H3_R5_H3_R3
open SimpleGraph

def H1 : Prop :=
 ∀(V:Type)[Fintype V][DecidableEq V](J:SimpleGraph V)[DecidableRel J.Adj],
 J.CliqueFree 3 → (∃(d:ℕ)(v:V)(u:Fin d→V),0<d ∧ (∀i,J.Adj v (u i)) ∧
 (∀i j,(∀x,J.Adj (u i) x↔J.Adj (u j) x)→i=j) ∧
 3*2^({i|(J.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard)<8*d) → ∃(k:ℕ),k+1={i|(J.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard ∧
 ∃f:V→(Option (Fin k × Bool) ⊕ (Fin k → Bool)),∀x y,J.Adj x y→(match f x, f y with
          | .inl none, .inr _ => True
          | .inr _, .inl none => True
          | .inl (some (i,a)), .inl (some (j,b)) => i=j ∧ a≠b
          | .inr w, .inl (some (i,a)) => w i=a
          | .inl (some (i,a)), .inr w => a=w i
          | _, _ => False)

def H2 : Prop :=
 ∀(V:Type)[Fintype V](G:SimpleGraph V)(k:ℕ)(f:V→(Option (Fin k × Bool) ⊕ (Fin k → Bool))),
 (∀x y,G.Adj x y→(match f x, f y with
          | .inl none, .inr _ => True
          | .inr _, .inl none => True
          | .inl (some (i,a)), .inl (some (j,b)) => i=j ∧ a≠b
          | .inr w, .inl (some (i,a)) => w i=a
          | .inl (some (i,a)), .inr w => a=w i
          | _, _ => False)) → ∃T:Finset V,T.card=Fintype.card V/2 ∧
 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2

def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    12 ≤ Fintype.card V →
    73 * Fintype.card V ^ 2 < 800 * G.edgeSet.ncard →
    500000 * G.edgeSet.ncard < 99999 * Fintype.card V ^ 2 →
    (∀ I : Set V, G.IsIndepSet I → 5 * I.ncard < 2 * Fintype.card V) →
    (∃ a b c d : V, a ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) →
    (∃ a b c d e : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧
      c ≠ d ∧ c ≠ e ∧ d ≠ e ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) →
    (∃ a b c d : V, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ G.Adj a b ∧ G.Adj c d ∧
      ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b c ∧ ¬ G.Adj b d) →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →

    (∀ (W : Type) [Fintype W] [DecidableEq W] (J : SimpleGraph W) [DecidableRel J.Adj],
      J.CliqueFree 3 → {i | (J.isHermitian_adjMatrix ℝ).eigenvalues i < 0}.ncard ≤ 4 →
      IsEmpty (G →g J)) →
    (∀ (W : Type) [Fintype W] [DecidableEq W] (J : SimpleGraph W) [DecidableRel J.Adj],
      J.CliqueFree 3 → (∃(d:ℕ)(v:W)(u:Fin d→W),0<d ∧ (∀i,J.Adj v (u i)) ∧
 (∀i j,(∀x,J.Adj (u i) x↔J.Adj (u j) x)→i=j) ∧
 3*2^({i|(J.isHermitian_adjMatrix ℝ).eigenvalues i<0}.ncard)<8*d) → IsEmpty (G →g J)) →
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) →
    ¬ G.CliqueFree 3

theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R2_H3_R5.H3 := by
 intro classify paired rest V hV G hn denLo denHi ind sq pent disjoint low lowHosts bad
 apply rest V G hn denLo denHi ind sq pent disjoint low lowHosts _ bad
 intro W hW deq J decJ tri high
 obtain ⟨k,_,f,ef⟩:=classify W J tri high
 refine ⟨fun g=>?_⟩
 obtain ⟨T,sz,small⟩:=paired V G k (fun x=>f (g x)) (fun x y xy=>ef _ _ (g.map_rel' xy))
 apply (not_lt_of_ge small)
 exact bad (T:Set V) (by rw[Set.ncard_coe_finset,sz];omega)
end OMA.R_Erdos128_erdos_128_R2_H3_R5_H3_R3
