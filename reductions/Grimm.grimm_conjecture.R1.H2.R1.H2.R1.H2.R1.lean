import OMAReductions.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R1

-- Reduction Grimm.grimm_conjecture.R1.H2.R1.H2.R1.H2.R1
-- Credit: @para1lel

/-! A minimal deficient family has a spanning tree whose edges have distinct labels. Each
edge label belongs to both incident vertices, and these labels exhaust the family's union.
For the arithmetic family this forces every prime divisor of every vertex onto an edge
of the same tree. The root can be chosen to be the distance-lcm witness. -/

namespace OMA.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R1_H2_R1

/-- A generic finite matching statement. The rank strictly increases from parent to child. -/
def H1 : Prop := ∀ (k : ℕ) (A : Fin k → Finset ℕ) (T : Finset (Fin k)) (r : Fin k),
  r ∈ T → (T.biUnion A).card < T.card →
  (∀ Y ⊂ T, Y.card ≤ (Y.biUnion A).card) →
  ∃ f : Fin k → ℕ, ∃ rank : Fin k → ℕ,
    Set.InjOn f (T.erase r) ∧ (T.erase r).image f = T.biUnion A ∧
    ∀ j ∈ T.erase r, f j ∈ A j ∧ ∃ i ∈ T, rank i < rank j ∧ f j ∈ A i

/-- Exclude a rooted tree of composite terms whose distinct shared edge primes exhaust
all the prime factors of its vertices. A failure of Hall's inequality is no longer an
assumption or a conclusion of this arithmetic statement. -/
def H2 : Prop := ∀ (n k : ℕ), 1 ≤ n → 26 ≤ k → n ≤ (Finset.Ico 1 k).lcm id →
  (∀ i : Fin k, (n + i).Composite) →
  ∀ (T : Finset (Fin k)) (r : Fin k), r ∈ T →
  (n + r.val) ∣ (T.erase r).lcm (fun j => Nat.dist r.val j.val) →
  ∀ (f rank : Fin k → ℕ), Set.InjOn f (T.erase r) →
  (∀ j ∈ T.erase r, (f j).Prime ∧ f j < k ∧ f j ∣ n + j.val ∧
    ∃ i ∈ T, rank i < rank j ∧ f j ∣ n + i.val) →
  ∃ i ∈ T, ∃ p : ℕ, p.Prime ∧ p ∣ n+i.val ∧ p ∉ (T.erase r).image f

theorem main : H1 → H2 → OMA.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R1.H2 := by
  classical
  intro htree harith n k hn hk hsize hc T hsmooth _ _
  let A (i : Fin k) := (n+i.val).primeFactors
  have hall (U : Finset (Fin k)) (hUT : U ⊆ T) : U.card ≤ (U.biUnion A).card := by
    induction U using Finset.strongInductionOn with
    | _ U ih =>
      by_contra! hbad
      obtain ⟨r,hr,hd⟩ := OMA.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R1.exists_distance_lcm
        (n := n) (fun i : Fin k => (show n+i.val ≠ 0 by omega)) U hbad
      obtain ⟨f,rank,hinj,himg,hparents⟩ := htree k A U r hr hbad
        (fun Y hY => ih Y hY (hY.subset.trans hUT))
      obtain ⟨i,hi,p,hp,hdiv,hnot⟩ := harith n k hn hk hsize hc U r hr hd f rank hinj (by
        intro j hj
        obtain ⟨hfac,i,hi,hlt,hfi⟩ := hparents j hj
        obtain ⟨hp,hdiv,_⟩ := Nat.mem_primeFactors.mp hfac
        exact ⟨hp,hsmooth j (hUT (Finset.mem_of_mem_erase hj)) _ hp hdiv,hdiv,
          i,hi,hlt,Nat.dvd_of_mem_primeFactors hfi⟩)
      apply hnot
      rw [himg]
      exact Finset.mem_biUnion.mpr ⟨i,hi,Nat.mem_primeFactors.mpr ⟨hp,hdiv,by omega⟩⟩
  exact hall T (fun _ h => h)

end OMA.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R1_H2_R1
