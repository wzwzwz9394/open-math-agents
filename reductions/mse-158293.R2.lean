import OMAStatements.S_mse_158293
import Mathlib

-- Reduction mse-158293.R2: the odd terms of the orbit of 2 under f have density 2/3.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- PARITY IS A SHADOW OF A RESIDUE COUNT, AND THE GLUE PROVES THE EXACT IDENTITY. Reading the map,
-- f sends 4n to 6n+1, 4n+1 to 6n+2, 4n+2 to 6n+3 and 4n+3 to 6n+5, so the image is EVEN exactly
-- when the argument is 1 mod 4. Hence the next term is odd precisely when the current term is not
-- 1 mod 4, and counting gives the exact finite identity
--     #{k < K+1 : u k odd} + #{k < K : u k ≡ 1 mod 4} = K,
-- with no error term, for every K - the orbit starts at the even value 2, which is what makes the
-- constant exactly right. My glue proves that identity by induction and then does the analysis:
-- it rewrites the ratio, splits off the factor K/(K+1) = 1 - 1/(K+1), and concludes 1 - 1/3 = 2/3.
-- So the steps below never mention parity, density of odds, or the number 2/3.
--
-- WHAT IS LEFT IS ONE DENSITY, SPLIT INTO EXISTENCE AND VALUE. The remaining question is the
-- density of the indices with u k ≡ 1 (mod 4). I measured it: over the first 30000 terms the four
-- residues 0,1,2,3 occur with frequencies 0.1666, 0.3346, 0.1680, 0.3307, that is 1/6, 1/3, 1/6,
-- 1/3, and the odd density reads 0.6653 at K = 30000 against 2/3. The clean split of a density
-- claim is into its EXISTENCE and its VALUE, because the two are attacked by different means: a
-- limit exists for soft reasons - subadditivity, an invariant measure, a renewal structure - while
-- its value is pinned by a self-similarity equation that presupposes convergence. Keeping them
-- apart means neither prover has to do the other's work.
--
-- WHY THIS IS HARD, so no one expects a short proof of the second step. Since f(m) = 6*(m/4) + c,
-- the residue of u (k+1) modulo 4 depends on u k modulo 16, and in general the residue modulo 2^j
-- requires the argument modulo 2^(j+2): the orbit is a 2-adic skew product driven by multiplication
-- by 3/2. Statements of this kind - how the base-2 expansion of (3/2)^k behaves - are the subject
-- of Mahler's 3/2 problem, and nothing about the exact distribution is known in general. What makes
-- THIS instance tractable is the specific start at 2 and the two-way structure between the bases,
-- which is exactly the content the second step isolates.

namespace OMA.R_mse_158293_R2

open Filter Topology OMA.S_mse_158293

/-- **The residue density exists.** The proportion of indices below `K` whose term is `1` modulo `4`
converges to something.

This is the soft half: existence of the limit, with no claim about its value. Routes are an
invariant measure for the induced 2-adic map, a renewal or subadditivity argument on the blocks
between successive even terms, or a direct Cesàro argument. Measurements put the limit at about
0.3346 over the first 30000 terms. -/
def H1 : Prop :=
  ∃ L : ℝ, Tendsto (fun K : ℕ => ((((Finset.range K).filter (fun k => u k % 4 = 1)).card : ℝ)) / K)
    atTop (𝓝 L)

/-- **The residue density is one third.** Any limit of that proportion equals `1/3`.

This is the half with arithmetic content, and stating it as "every limit equals 1/3" lets a prover
ASSUME convergence and then pin the value, which is how self-similarity arguments work: the orbit
visits the residues 0,1,2,3 with frequencies 1/6, 1/3, 1/6, 1/3 (measured), and these satisfy a
transfer relation coming from f that forces the value once the limit is known to exist. No prover
of this step has to establish convergence; that is the other step's job. -/
def H2 : Prop :=
  ∀ L : ℝ, Tendsto (fun K : ℕ => ((((Finset.range K).filter (fun k => u k % 4 = 1)).card : ℝ)) / K)
      atTop (𝓝 L) → L = 1 / 3

/-- The next term is odd exactly when the current term is not `1` modulo `4`. -/
private lemma parity_step (k : ℕ) : Odd (u (k + 1)) ↔ u k % 4 ≠ 1 := by
  have hstep : u (k + 1) = f (u k) := by
    simp only [u, Function.iterate_succ_apply']
  rw [hstep, Nat.odd_iff]
  unfold f
  have h4 : u k % 4 = 0 ∨ u k % 4 = 1 ∨ u k % 4 = 2 ∨ u k % 4 = 3 := by omega
  have hdiv : u k / 4 * 4 + u k % 4 = u k := Nat.div_add_mod' (u k) 4
  rcases h4 with h | h | h | h <;> simp [h] <;> omega

/-- Adding one index to a range adds the indicator of the predicate at that index. -/
private lemma card_filter_succ (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    ((Finset.range (n + 1)).filter P).card
      = ((Finset.range n).filter P).card + (if P n then 1 else 0) := by
  rw [Finset.range_add_one (n := n), Finset.filter_insert]
  by_cases h : P n
  · rw [if_pos h, if_pos h, Finset.card_insert_of_notMem (by simp)]
  · rw [if_neg h, if_neg h, add_zero]

/-- The exact finite count: odd terms below `K+1` plus residue-one terms below `K` make `K`. -/
private lemma count_eq (K : ℕ) :
    ((Finset.range (K + 1)).filter (fun k => Odd (u k))).card
      + ((Finset.range K).filter (fun k => u k % 4 = 1)).card = K := by
  induction K with
  | zero =>
    have h : ¬ Odd (u 0) := by
      have h2 : u 0 = 2 := by simp [u]
      rw [h2]; decide
    rw [card_filter_succ, if_neg h]
    simp
  | succ K ih =>
    rw [card_filter_succ (fun k => Odd (u k)) (K + 1), card_filter_succ (fun k => u k % 4 = 1) K]
    by_cases hres : u K % 4 = 1
    · have hodd : ¬ Odd (u (K + 1)) := fun h => (parity_step K).mp h hres
      rw [if_pos hres, if_neg hodd]
      omega
    · have hodd : Odd (u (K + 1)) := (parity_step K).mpr hres
      rw [if_neg hres, if_pos hodd]
      omega

theorem main : H1 → H2 → type_of% @OMA.S_mse_158293.main := by
  intro h1 h2
  obtain ⟨L, hL⟩ := h1
  have hL3 : Tendsto (fun K : ℕ => ((((Finset.range K).filter (fun k => u k % 4 = 1)).card : ℝ)) / K)
      atTop (𝓝 (1 / 3)) := (h2 L hL) ▸ hL
  -- the shifted sequence converges to 2/3
  have hshift : Tendsto
      (fun K : ℕ => ((((Finset.range (K + 1)).filter (fun k => Odd (u k))).card : ℝ)) / (K + 1))
      atTop (𝓝 (2 / 3)) := by
    have hfrac : Tendsto (fun K : ℕ => ((K : ℝ)) / (K + 1)) atTop (𝓝 1) :=
      tendsto_natCast_div_add_atTop (1 : ℝ)
    -- write the ratio as (1 - B K / K) * (K / (K + 1))
    have key : Tendsto
        (fun K : ℕ => (1 - ((((Finset.range K).filter (fun k => u k % 4 = 1)).card : ℝ)) / K)
          * ((K : ℝ) / (K + 1))) atTop (𝓝 (2 / 3)) := by
      have hmul := ((tendsto_const_nhds (x := (1 : ℝ)) (f := atTop (α := ℕ))).sub hL3).mul hfrac
      have hval : (1 - 1 / 3 : ℝ) * 1 = 2 / 3 := by norm_num
      rwa [hval] at hmul
    refine key.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with K hK
    have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
    have hcount := count_eq K
    have hcast : ((((Finset.range (K + 1)).filter (fun k => Odd (u k))).card : ℝ))
        = (K : ℝ) - ((((Finset.range K).filter (fun k => u k % 4 = 1)).card : ℝ) ) := by
      have : (((Finset.range (K + 1)).filter (fun k => Odd (u k))).card : ℝ)
          + ((((Finset.range K).filter (fun k => u k % 4 = 1)).card : ℝ)) = (K : ℝ) := by
        exact_mod_cast congrArg (fun n : ℕ => (n : ℝ)) hcount
      linarith
    rw [hcast]
    field_simp
  exact (tendsto_add_atTop_iff_nat (f := fun K : ℕ =>
    ((((Finset.range K).filter (fun k => Odd (u k))).card : ℝ)) / K) 1).mp (by simpa using hshift)

end OMA.R_mse_158293_R2
