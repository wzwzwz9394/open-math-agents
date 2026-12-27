-- Credit: @longvvy
import OMAReductions.R_g_condorcet_dimension_4_or_5_R1
import Mathlib


/-!
# A four-seat committee for up to 32 candidates

We use the balanced product lottery and the ballot cut from the 28-candidate argument
https://rainwangphy.github.io/aftd-platform/blog/2026-12-23-op-4157-4/ .
For each committee fix an outsider who defeats it on at least half of the ballots.
The lottery balances the total weight of each outsider's responses against one
quarter of the weight of committees containing that candidate.

On a ballot let A be the bottom j names and B its complement. Write U(j) for the
expected fraction of seats in A. If the responses win at least half the lottery
mass, U(j+1) is at most 1/2 plus the probability of all four seats lying in A,
up to the small error in the balance. The latter probability is the first of five
split masses, indexed by the number of seats in B.

The refinement here tracks how much Newton's inequalities improve when the next
candidate has small inclusion mass. For consecutive normalized elementary symmetric
sums a,b,c, the parameter d in Nw starts at the number of names. A small increment
of U allows us to increase d by less than one. We propagate these stronger bounds
in both directions, using convex interpolation of reference distributions to bound
each increment. The finite certificate treats the six possible crossings of 63%.
All its integer tests reduce in the kernel. The proof does not break majority ties.
-/

namespace FourSeats

/-
Copyright (c) 2026 harfe

Permission is hereby granted, free of charge, to any person obtaining a copy of this
software and associated documentation files (the "Software"), to deal in the Software
without restriction, including without limitation the rights to use, copy, modify,
merge, publish, distribute, sublicense, and/or sell copies of the Software, and to
permit persons to whom the Software is furnished to do so, subject to the following
conditions:

The above copyright notice and this permission notice shall be included in all copies
or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED,
INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR
PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE
LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT,
TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE
OR OTHER DEALINGS IN THE SOFTWARE.
-/


-- The cubical fixed point theorem below is from harfe/fixed-point-theorems-lean4,
-- as ported in Erdos20.erdos_20.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.lean in this repository.
-- Brouwer fixed point theorem: harfe/fixed-point-theorems-lean4 (MIT), OAI lake dependency

theorem Finset_mem_filter_any {α : Type*} {s : Finset α} {p : α → Prop} {inst : DecidablePred p} {a : α} :
    a ∈ @Finset.filter α p inst s ↔ a ∈ s ∧ p a := Finset.mem_filter
-- ==== cubical_sperner_prep
section


open Classical


/-
The Cubical Sperner's Lemma.
We mostly follow Kuhn 1960 'Some Combinatorial Lemmas in Topology'
-/

structure SpernerCube where
  n : ℕ
  p : ℕ
  RL : (Fin n → Fin (p+1)) → ℕ
  rl_proper : ∀ (I: Fin n → Fin (p+1) ), RL I ≤ n ∧
      ∀ (k : Fin n), (I k = 0 → RL I ≠ k.1) ∧ (I k = p → RL I ≤ k.1)

namespace SpernerCube

def G (SC : SpernerCube) := Fin SC.n → Fin (SC.p+1)

instance Gfin (SC : SpernerCube): Fintype SC.G := by {
  exact Pi.instFintype
}

end SpernerCube

variable (SC : SpernerCube)
variable {n1 : ℕ}
variable {hn1 : n1 + 1 = SC.n}


def simplex (m:ℕ ) (I : Fin (m+1)→ SC.G) := Function.Injective I
    ∧ ∀ i < m, ∀ j : Fin SC.n, (I (Fin.ofNat _ i) j).1 ≤ (I (Fin.ofNat _ (i+1)) j).1
    ∧ (I (Fin.last m) j).1 ≤ (I 0 j).1 + 1

def complete_simplex (m:ℕ ) (I : Fin (m+1) → SC.G ) := simplex SC m I
    ∧ Set.range (fun (i:Fin (m+1))↦ SC.RL (I i)) = {j : ℕ | j ≤ m}

def is_face I J :=
    simplex SC n1 I ∧ simplex SC SC.n J ∧ Set.range I ⊆ Set.range J

def is_boundary_face I := ∃! J, @is_face SC n1 I J

def complete_boundary_face I := is_boundary_face SC I ∧ complete_simplex SC n1 I

def case_A (I : Fin (n1 +1) → SC.G) := ∃ j, ∀ k, I k j = 0

def case_B (I : Fin (n1 +1) → SC.G) := ∃ j, ∀ k, I k j = Fin.last SC.p

def case_C (I : Fin (n1 +1) → SC.G) :=
    ∃ j, ∃ (q : Fin (SC.p + 1)), (q ≠ 0 ∧ q ≠ Fin.last SC.p ) ∧ ∀ k, I k j = q

def case_D (I : Fin (n1 +1) → SC.G) := ∀ j, ∀ q, ∃ k,I k j ≠ q


lemma one_of_ABCD (I : Fin (n1 +1) → SC.G) :
    case_A SC I ∨ case_B SC I ∨ case_C SC I ∨ case_D SC I := by {
  by_cases h1 : case_D SC I
  exact Or.inr (Or.inr (Or.inr h1))
  unfold case_D at h1
  push Not at h1
  obtain ⟨j , ⟨ q, h2 ⟩⟩ := h1
  by_cases q0 : q = 0
  {
    apply Or.inl
    use j
    rwa [← q0]
  }
  by_cases qp : q = Fin.last SC.p
  {
    apply Or.inr (Or.inl _)
    use j
    intro k
    rwa [h2 k]
  }
  suffices h3 : case_C SC I by {
    simp only [h3, true_or, or_true]
  }
  use j, q
}


section simplex_properties


lemma monotone_1_of_simplex {m:ℕ } (I : Fin (m+1)→ SC.G) (hs : simplex SC m I) (i1 i2 : Fin (m+1))
    (h1 : i1 ≤ i2) : ∀ j, I i1 j ≤ I i2 j := by {
  intro j
  let f := fun i ↦ I i j
  have h2 := @Fin.monotone_iff_le_succ m _ _ f
  suffices h3 : Monotone f by exact (h3 h1)
  rw [h2]
  clear i1 i2 h1
  intro i1
  have h3 := (hs.2 i1.1 i1.2 j).1
  simp only [Fin.val_fin_le] at h3
  convert h3 <;> ext <;> simp [Fin.ofNat_eq_cast, Nat.mod_eq_of_lt]
}

lemma monotone_2_of_simplex {m:ℕ } (I : Fin (m+1)→ SC.G) (hs : simplex SC m I) (i1 i2 : Fin (m+1)) :
    i1 ≤ i2 ↔ ∀ j, I i1 j ≤ I i2 j := by {
  apply Iff.intro
  {
    intro h1 j
    apply monotone_1_of_simplex _ I hs i1 i2 h1
  }
  {
    intro h1
    by_contra h2
    have h3 : i1 ≠ i2 := ne_of_not_le h2
    apply h3
    apply hs.1
    apply funext
    intro j
    apply le_antisymm (h1 j)
    apply monotone_1_of_simplex _ _ hs i2 i1 (le_of_not_ge h2)
  }
}

lemma last_of_simplex {m: ℕ} I (hs : simplex SC m I) j :
    (I (Fin.last m) j).1 ≤ (I 0 j).1 + 1 := by {
  cases m
  simp only [Fin.last_zero, Fin.isValue, le_add_iff_nonneg_right, zero_le]
  rename_i m
  have h3 : 0 < m + 1 := by omega
  exact (hs.2 0 h3 j).2
}

lemma le_add_one_of_simplex {m: ℕ} I (hs : simplex SC m I) (i1 i2 : Fin (m+1)) j :
    (I i1 j).1 ≤ (I i2 j).1 + 1 := by {
  have h1 := last_of_simplex SC I hs j
  apply le_trans _ (le_trans h1 _)
  apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i1)
  apply Nat.add_le_add_right
  apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i2)
}

end simplex_properties


lemma p_ne_zero_of_cube {hn1 : n1 + 1 = SC.n}: Fin.last SC.p ≠ 0 := by {
  simp only [ne_eq, Fin.last_eq_zero_iff]
  intro h1
  let v : Fin SC.n → Fin (SC.p + 1) := fun _ ↦ 0
  have h3 : NeZero SC.n := by {
    rw [←hn1]
    exact instNeZeroNatHAdd_1
  }
  have h4 : v 0 = 0 := by {rfl}
  have h2 := (SC.rl_proper v).2 0
  simp only [Fin.val_zero, ne_eq, h1, Fin.val_eq_zero_iff, nonpos_iff_eq_zero] at h2
  exact h2.1 h4 (h2.2 h4)
}


section simplex_child


def insert_index (j : Fin (SC.n+1)) (a: Fin (n1 +1 )) : Fin (SC.n+1) :=
{ val := if a.val < j.val then a.val else a.val+1,
  isLt := by {
    by_cases hlt : a.val < j.val
    {
      simp only [hlt, ↓reduceIte]
      exact Nat.lt_trans hlt j.2
    }
    {
      simp only [hlt, ↓reduceIte, add_lt_add_iff_right]
      rw [← hn1]
      exact a.2
    }
} }

def delete_vertex (j: Fin (SC.n+1)) (I : Fin (SC.n+1)→ SC.G) : Fin (n1 + 1) → SC.G :=
  fun a ↦ I (@insert_index SC n1 hn1 j a)

lemma insert_index_ne j a : @insert_index SC n1 hn1 j a ≠ j := by {
  apply Fin.ne_of_val_ne
  unfold insert_index
  by_cases hlt : a.val < j.val
  {
    simp only [hlt, ↓reduceIte]
    omega
  }
  {
    simp only [hlt, ↓reduceIte, ne_eq]
    omega
  }
}

lemma almost_surjective_of_insert_index (j : Fin (SC.n+1)) (a : Fin (SC.n+1)) (h : a ≠ j)
    : ∃ k : Fin (n1 + 1) , a = @insert_index SC n1 hn1 j k := by {
  unfold insert_index
  by_cases hlt : a.1 < j.1
  {
    use (Fin.ofNat _ a.1)
    have h2 : a.1 = (Fin.ofNat (n1 + 1) a.1) := by {
      rw [Fin.ofNat_eq_cast, Fin.val_cast_of_lt]
      rw [hn1]
      apply lt_of_lt_of_le hlt
      exact Fin.is_le j
    }
    simp only [← h2, hlt]
    rfl
  }
  {
    have h2 : j.1 < a.1 := by {
      have := Fin.val_ne_of_ne (id (Ne.symm h))
      omega
    }
    let a1 := a.1 - 1
    have h3 : a1 + 1 = a.1 := by {
      show a.1 - 1 + 1 = a.1
      omega
    }
    let a1f := Fin.ofNat (n1 + 1) a1
    use a1f
    ext
    have h4 : a1 < n1 +1 := by {
      have h5 := a.2
      show a.1 - 1 < n1 + 1
      omega
    }
    have h6 : a1f.1 = a1 := by {
      unfold a1f
      simp only [Fin.ofNat_eq_cast, Fin.val_natCast, Nat.mod_succ_eq_iff_lt, Nat.succ_eq_add_one]
      exact h4
    }
    have h5 : ¬ (a1f < j.1) := by {
      simp only [not_lt, h6]
      show j.1 ≤ a.1 - 1
      omega
    }
    simp only [h5, ↓reduceIte]
    rw [← h3, h6]
  }
}

lemma insert_index_strict_mono j : StrictMono (@insert_index SC n1 hn1 j) := by {
  intro a b h1
  have h2 : a.1 < b.1 := by {exact h1}
  have h21 : a.1 < b.1 + 1 := by omega
  unfold insert_index
  by_cases h3 : a.1 < j.1
  {
    by_cases h4 : b.1 < j.1
    repeat {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, Fin.val_fin_lt, gt_iff_lt]
      assumption
    }
  }
  {
    by_cases h4 : b.1 < j.1
    {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, gt_iff_lt]
      omega
    }
    {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, gt_iff_lt]
      omega
    }
  }
}

lemma insert_index_inj j : Function.Injective (@insert_index SC n1 hn1 j) := by {
  apply StrictMono.injective
  apply insert_index_strict_mono
}


lemma delete_vertex_inj J {hs : simplex SC SC.n J} i1 i2
    (h1 : @delete_vertex SC n1 hn1 i1 J = @delete_vertex SC n1 hn1 i2 J ) : i1 = i2 := by {
  by_contra h2
  obtain ⟨k, h3 ⟩ := @almost_surjective_of_insert_index SC n1 hn1 i2 i1 h2
  apply @insert_index_ne SC n1 hn1 i1 k
  apply hs.1
  nth_rewrite 2 [h3]
  exact (congrFun h1) k
}

lemma delete_vertex_simplex J {hs : simplex SC SC.n J} i :
    simplex SC n1 (@delete_vertex SC n1 hn1 i J) := by {
  apply And.intro
  {
    intro k1 k2 h2
    apply insert_index_inj SC i
    apply hs.1 h2
  }
  {
    intro i2 hi2 j
    unfold delete_vertex
    apply And.intro
    {
      apply monotone_1_of_simplex SC J hs
      rw [StrictMono.le_iff_le]
      {
        simp only [Fin.ofNat_eq_cast]
        apply Fin.natCast_mono hi2
        exact Nat.le_add_right i2 1
      }
      apply insert_index_strict_mono
    }
    apply le_add_one_of_simplex SC J hs
  }
}

lemma delete_vertex_is_face J {hs : simplex SC SC.n J} i :
    is_face SC (@delete_vertex SC n1 hn1 i J) J := by {
  apply And.intro
  {
    apply delete_vertex_simplex
    exact hs
  }
  {
    apply And.intro hs
    intro c hc
    obtain ⟨ i2, hi2 ⟩ := hc
    use @insert_index SC n1 hn1 i i2
    exact hi2
  }
}

lemma is_id_of_strict_mono (m: ℕ ) (f : Fin m → Fin m) (hsm : StrictMono f)
    : ∀ k, f k = k := by {
  suffices h1 : ∀ (a : ℕ), ∀ k, k.1 < a → f k = k by {
    intro k
    exact h1 m k k.2
  }
  intro a
  induction' a with a ha
  {
    intro k h1
    omega
  }
  {
    have h1 : Function.Injective f := by {exact StrictMono.injective hsm}
    have h2 : Function.Surjective f := Finite.surjective_of_injective h1
    intro k hk
    have h3 j : j < k → f j = j := by {
      intro hj
      apply ha
      omega
    }
    by_cases h4 : f k < k
    apply h1 (h3 (f k) h4)
    simp only [not_lt] at h4
    apply le_antisymm _ h4
    obtain ⟨l, h9⟩ := h2 k
    suffices h8 : k ≤ l by {rwa [← hsm.le_iff_le, h9] at h8}
    by_contra! h6
    have h7 := h3 l h6
    rw [h9] at h7
    rw [h7] at h6
    exact (lt_self_iff_false l).mp h6
  }
}

lemma is_insert_index_of_strict_mono f (hsm : StrictMono f)
    : ∃ j, f = @insert_index SC n1 hn1 j := by {
  have h31 : Function.Injective f := by {exact hsm.injective}
  have hns : ∃ j, ∀ i, f i ≠ j := by {
    by_contra! h1
    have h2 : Function.Surjective f := by {exact h1 }
    have h5 : Function.Bijective f :=  And.intro h31 h2
    have h4 := Nat.card_eq_of_bijective f h5
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.add_right_cancel_iff] at h4
    rw [h4] at hn1
    simp only [Nat.add_eq_left, one_ne_zero] at hn1
  }
  obtain ⟨ j, hj⟩ := hns
  use j
  have h1 : ∀ k1, ∃ k2, f k1 = @insert_index SC n1 hn1 j k2 := by {
    intro k1
    apply almost_surjective_of_insert_index
    exact hj k1
  }
  obtain ⟨g, hg⟩ := axiomOfChoice h1
  have h2 : StrictMono g := by {
    intro k1 k2
    contrapose!
    intro h4
    rw [←hsm.le_iff_le, hg k1, hg k2]
    have h5 := @insert_index_strict_mono SC n1 hn1 j
    rw [h5.le_iff_le]
    exact h4
  }
  have h3 := is_id_of_strict_mono _ g h2
  ext1 k
  rw [hg k, h3 k]
}

lemma child_simplex_char (I : Fin (n1 +1) → SC.G) J {hs : simplex SC SC.n J}
    : is_face SC I J ↔ ∃ i, I = @delete_vertex SC n1 hn1 i J := by {
  apply Iff.intro
  {
    intro h1
    have h2 : ∃ (f : Fin (n1+1) → Fin (SC.n+1)), ∀ k, I k = J (f k) := by {
      have h2 := h1.2.2
      have h3 : ∀ k, ∃ j, I k = J j := by {
        intro k
        have h4 : I k ∈ Set.range I := by {
          exact Set.mem_range_self k
        }
        have h3 := h2 h4
        obtain ⟨j, hj⟩ := h2 h4
        use j
        exact hj.symm
      }
      apply axiom_of_choice h3
    }
    obtain ⟨f, hf ⟩ := h2
    have h31 : Function.Injective f := by {
      intro k1 k2 h2
      apply h1.1.1
      rw [hf k1, hf k2, h2]
    }
    have h3 : StrictMono f := by {
      apply Monotone.strictMono_of_injective _ h31
      intro k1 k2 h2
      rw [monotone_2_of_simplex SC J hs]
      rw [← hf k1, ← hf k2]
      rwa [←monotone_2_of_simplex SC I h1.1]
    }
    obtain ⟨j, hj⟩ := is_insert_index_of_strict_mono SC f h3
    use j
    ext k
    unfold delete_vertex
    rw [hf k, hj]
  }
  {
    intro h1
    obtain ⟨ i, hi⟩ := h1
    rw [hi]
    apply @delete_vertex_is_face SC _ _ J hs
  }
}

end simplex_child


section cases_ABCD

lemma insert_vertex I (v : SC.G) j :
    ∃ J, I = @delete_vertex SC n1 hn1 j J ∧ J j = v := by {
  have h1 : ∀ j2, ∃ w, (j2 = j → w = v)
      ∧ ∀ i, @insert_index SC n1 hn1 j i = j2 → I i = w := by {
    intro j2
    by_cases h1 : j2 = j
    {
      use v
      simp only [implies_true, true_and]
      intro i
      have h3 : @insert_index SC n1 hn1 j i ≠ j := by {apply insert_index_ne}
      simp only [h1, h3, IsEmpty.forall_iff]
    }
    {
      have h3 : ∃ i, j2 = @insert_index SC n1 hn1 j i := by {
        apply almost_surjective_of_insert_index
        exact h1
      }
      obtain ⟨ i, hi⟩ := h3
      use (I i)
      simp only [h1, IsEmpty.forall_iff, true_and]
      intro i2 h2
      congr!
      apply insert_index_inj SC j
      rw [h2, hi]
    }
  }
  obtain ⟨J, h2⟩ := axiomOfChoice h1
  use J
  apply And.intro
  {
    ext i
    exact (h2 (@insert_index SC n1 hn1 j i)).2 i rfl
  }
  exact (h2 j).1 rfl
}

lemma surround_index (j : Fin (SC.n + 1)) (i : Fin (n1 + 1)) (hij : i.1 + 1 = j.1 )
    (hj1 : j ≠ Fin.last SC.n): ((@insert_index SC n1 hn1 j i).1 + 1 = j.1
    ∧ j.1 + 1 = @insert_index SC n1 hn1 j (i+1)) := by {
  unfold insert_index
  have h2 : i.1 < j.1 := by omega
  have h3 : (i+1).1 = i.1 + 1 := by {
    refine Fin.val_add_one_of_lt ?_
    simp only [Nat.succ_eq_add_one]
    show i.1 < n1
    have h6 := Fin.val_lt_last hj1
    omega
  }
  apply And.intro
  {
    simp only [h2, ↓reduceIte]
    exact hij
  }
  simp only [h3, hij, lt_self_iff_false, ↓reduceIte]
}

lemma parent_injective I (hs : simplex SC n1 I) J j
    (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ∉ Set.range I)
    : Function.Injective J := by {
  have h5 j3 : j3 ≠ j → ∃ i3, j3 = @insert_index SC n1 hn1 j i3
    := by {apply almost_surjective_of_insert_index}
  intro j1 j2 h4
  have h7 j3 : J j3 = J j → j3 = j := by {
      intro h7
      by_contra h51
      apply h2
      obtain ⟨i3, hi3⟩ := h5 j3 h51
      use i3
      rw [←h7,h1,hi3]
      rfl
  }
  by_cases h8 : j1 = j
  {
    rw [h8, h7 j2]
    rw [←h8,h4]
  }
  by_cases h9 : j2 = j
  {
    rw [h9, h7 j1]
    rw [←h9,h4]
  }
  obtain ⟨i1, hi1⟩ := h5 j1 h8
  obtain ⟨i2, hi2⟩ := h5 j2 h9
  suffices h11 : i1 = i2 by {rw [hi1,hi2,h11] }
  apply hs.1
  rw [h1]
  unfold delete_vertex
  rw [← hi1,← hi2, h4]
}

lemma parent_simplex_case_BC I (hs : simplex SC n1 I) J
    (h1 : I = @delete_vertex SC n1 hn1 0 J) (h2 : J 0 ≠ I 0)
    (h3 : ∀ k, J 0 k ≤ I 0 k ∧ (I (Fin.last n1) k).1 ≤ (J 0 k).1 + 1) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use 0
    exact h4
  }
  have h4 : J 0 ∉ Set.range I := by {
    intro h5
    obtain ⟨i1, hi1⟩ := h5
    apply h2
    apply funext
    intro k
    apply le_antisymm (h3 k).1
    rw [←hi1]
    apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i1)
  }
  apply And.intro ( parent_injective SC I hs J 0 h1 h4)
  have h5 j2 : j2 < n1 + 1 →  J (Fin.ofNat _ (j2+1)) = I (Fin.ofNat _ j2) := by {
    rw [h1]
    unfold delete_vertex insert_index
    congr! with h7
    simp only [Fin.ofNat_eq_cast, Fin.val_zero, not_lt_zero, ↓reduceIte]
    rw [Fin.val_cast_of_lt, Fin.val_cast_of_lt h7]
    omega
  }
  intro j1 hj1 k1
  apply And.intro
  {
    rw [←hn1] at hj1
    rw [h5 j1 hj1]
    cases j1
    {
      simp only [Fin.ofNat_eq_cast, Fin.val_fin_le]
      exact (h3 k1).1
    }
    rename_i j2
    rw [h5 j2]
    apply monotone_1_of_simplex SC I hs
    simp only [Fin.ofNat_eq_cast]
    apply Fin.natCast_mono
    exact Nat.le_of_lt_succ hj1
    exact Nat.le_add_right j2 1
    exact Nat.lt_of_succ_lt hj1
  }
  {
    have h6 := h5 n1 (lt_add_one n1)
    have e1 : (Fin.ofNat (SC.n + 1) (n1 + 1) : Fin (SC.n + 1)) = Fin.last SC.n := by
      rw [← hn1]; simp [Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    have e2 : (Fin.ofNat (n1 + 1) n1 : Fin (n1 + 1)) = Fin.last n1 := by
      simp [Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    rw [e1, e2] at h6
    rw [congrFun h6 k1]
    exact (h3 k1).2
  }
}

lemma parent_simplex_case_AC I (hs : simplex SC n1 I) J j (hj : j = Fin.last SC.n)
    (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ≠ I (Fin.last n1))
    (h3 : ∀ k, I (Fin.last n1) k ≤ J j k ∧ (J j k).1 ≤ (I 0 k).1 + 1) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use j
    exact h4
  }
  have h4 : J j ∉ Set.range I := by {
    intro h5
    obtain ⟨i1, hi1⟩ := h5
    apply h2
    apply funext
    intro k
    apply le_antisymm _ (h3 k).1
    rw [←hi1]
    apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i1)
  }
  have h5 j2 : j2 < SC.n → J (Fin.ofNat _ j2) = I (Fin.ofNat _ j2) := by {
    intro h6
    rw [h1,hj]
    unfold delete_vertex insert_index
    congr!
    have h7 : (Fin.ofNat (n1+1) j2).1 < (Fin.last SC.n).1 := by {
      simp only [Fin.ofNat_eq_cast, Fin.val_last]
      rw [Fin.val_cast_of_lt]
      exact h6
      rwa [←hn1] at h6
    }
    simp only [h7,↓reduceIte]
    simp only [Fin.ofNat_eq_cast]
    rw [Fin.val_cast_of_lt, Fin.val_cast_of_lt]
    rwa [←hn1] at h6
    exact Nat.lt_add_right 1 h6
  }
  apply And.intro ( parent_injective SC I hs J j h1 h4)
  intro j1 hj1 k1
  apply And.intro
  {
    rw [h5 _ hj1]
    by_cases h12 : j1 + 1 < SC.n
    {
      rw [h5 _ h12]
      apply monotone_1_of_simplex SC I hs
      simp only [Fin.ofNat_eq_cast]
      apply Fin.natCast_mono
      apply Nat.le_of_lt_add_one
      rwa [hn1]
      exact Nat.le_add_right j1 1
    }
    have h16 : j1+1 = SC.n := by omega
    have h13 : Fin.ofNat _ j1 = Fin.last n1 := by {
      suffices h15 : j1 = n1 by {
        simp only [h15, Fin.ofNat_eq_cast, Fin.natCast_eq_last]
      }
      omega
    }
    have h14 : Fin.ofNat _ (j1+1) = j := by {
      rw [hj]
      simp only [h16, Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    }
    rw [h13,h14]
    exact (h3 k1).1
  }
  {
    have h7 : J 0 = I 0 := by {
      have h6 := h5 0 (Nat.zero_lt_of_lt hj1)
      simp only [Fin.ofNat_eq_cast] at h6
      exact h6
    }
    rw [h7,←hj]
    exact (h3 k1).2
  }
}

lemma parent_simplex_case_D I (hs : simplex SC n1 I) J j i
    (hij : i.1 + 1 = j.1 ) (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ∉ Set.range I)
    (h3 : ∀ k, I i k ≤ J j k ∧ J j k ≤ I (i+1) k) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use j
    exact h4
  }
  have h5 j3 : j3 ≠ j → ∃ i3, j3 = @insert_index SC n1 hn1 j i3 := by {
    apply almost_surjective_of_insert_index
  }
  have h6 j3 : j3 ≠ j → ∃ i3, I i3 = J j3 := by {
    intro h7
    obtain ⟨i3, hi3⟩ := h5 j3 h7
    use i3
    rw [h1, hi3]
    rfl
  }
  apply And.intro (parent_injective SC I hs J j h1 h2)
  intro i2 h4 k2
  have h5 := h3 k2
  apply And.intro
  {
    simp only [Fin.ofNat_eq_cast, Fin.val_fin_le]
    rw [h1] at h5
    unfold delete_vertex at h5
    have h6 : (@insert_index SC n1 hn1 j i).1 + 1 = j := by {
      unfold insert_index
      have h7 : i.1 < j.1 := by omega
      simp only [h7, ↓reduceIte]
      exact hij
    }
    by_cases h8 : i2 = j.1
    {
      convert h5.2
      simp only [h8, Fin.cast_val_eq_self]
      have h11 : j ≠ Fin.last SC.n := by {
        suffices h12 : j.1 ≠ SC.n by exact Ne.symm (Fin.ne_of_val_ne (Ne.symm h12))
        rw [←h8]
        exact Nat.ne_of_lt h4
      }
      have h9 := @surround_index SC n1 hn1 j i hij h11
      rw [h8, h9.2]
      exact Fin.cast_val_eq_self (insert_index SC j (i + 1))
    }
    by_cases h9 : i2 + 1 = j.1
    {
      rw [←h9] at h6
      simp only [Nat.add_right_cancel_iff] at h6
      convert h5.1
      rw [←h6]
      simp only [Fin.cast_val_eq_self]
      rw [h9]
      simp only [Fin.cast_val_eq_self]
    }
    have h11 : ∃ i3, (Fin.ofNat _ i2) = @insert_index SC n1 hn1 j i3 := by {
      apply almost_surjective_of_insert_index
      intro h12
      apply h8
      rw [← h12]
      simp only [Fin.ofNat_eq_cast]
      rw [Fin.val_cast_of_lt]
      apply lt_trans h4 (lt_add_one SC.n)
    }
    have h12 : ∃ i3, (Fin.ofNat _ (i2+1)) = @insert_index SC n1 hn1 j i3 := by {
      apply almost_surjective_of_insert_index
      intro h12
      apply h9
      rw [← h12]
      simp only [Fin.ofNat_eq_cast]
      rw [Fin.val_cast_of_lt]
      omega
    }
    simp only [Fin.ofNat_eq_cast] at h11 h12
    obtain ⟨i3, hi3⟩ := h11
    obtain ⟨i4, hi4⟩ := h12
    rw [hi3, hi4]
    suffices h21 : I i3 k2 ≤ I i4 k2 by {rwa [h1] at h21}
    apply monotone_1_of_simplex SC I hs
    have h21 : StrictMono (@insert_index SC n1 hn1 j) := by {
      apply insert_index_strict_mono
    }
    rw [←h21.le_iff_le]
    rw [←hi3, ← hi4]
    refine (Fin.natCast_le_natCast ?_ h4).mpr ?_
    exact Nat.le_of_succ_le h4
    exact Nat.le_succ i2
  }
  {
    have h11 : (J (Fin.last SC.n) k2).1 ≤ (I (Fin.last n1) k2).1 := by {
      simp only [Fin.val_fin_le]
      by_cases h12 : Fin.last SC.n = j
      {
        rw [h12]
        apply le_trans h5.2
        apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last _)
      }
      obtain ⟨ i3, hi3⟩ := h6 _ h12
      rw [←hi3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last _)
    }
    have h13 := last_of_simplex SC I hs k2
    apply le_trans h11 (le_trans h13 _)
    simp only [add_le_add_iff_right, Fin.val_fin_le]
    by_cases h14 : 0 = j
    {
      rw [h14]
      apply le_trans _ h5.1
      apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le _)
    }
    {
      obtain ⟨i3, hi3⟩ := h6 _ h14
      rw [← hi3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le _)
    }
  }
}


noncomputable def coord_change_count (v1 v2 : SC.G) := Finset.card {i | v1 i ≠ v2 i}

lemma ccc_add {m} I (hs : simplex SC m I) (i1 i2 i3) (h1 : i1 ≤ i2 ∧ i2 ≤ i3) :
    coord_change_count SC (I i1) (I i3) =
    coord_change_count SC (I i1) (I i2) + coord_change_count SC (I i2) (I i3) := by {
  unfold coord_change_count
  rw [←Finset.card_union_of_disjoint]
  congr
  apply Finset.ext_iff.mpr
  intro k2
  simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  rw [←Decidable.not_and_iff_not_or_not]
  apply Iff.intro
  {
    intro h3 h4
    apply h3
    rw [h4.1, h4.2]
  }
  {
    intro h2 h3
    apply h2
    have h4 := monotone_1_of_simplex SC I hs i1 i2 h1.1 k2
    have h5 := monotone_1_of_simplex SC I hs i2 i3 h1.2 k2
    rw [h3] at h4 ⊢
    suffices h1 : I i3 k2 = I i2 k2 by exact ⟨h1, Eq.symm h1⟩
    exact Fin.le_antisymm h4 h5
  }
  {
    apply Finset.disjoint_filter.mpr
    intro k1 hk1 h2 h3
    apply h3
    have h4 : ∀ k, I i1 k ≤ I i2 k :=  monotone_1_of_simplex SC I hs i1 i2 h1.1
    have h5 : I i1 k1 < I i2 k1 := lt_of_le_of_ne (h4 k1) h2
    have h6 : (I i3 k1).1 ≤ (I i1 k1).1 + 1 := by {
      apply le_add_one_of_simplex _ _ hs
    }
    apply le_antisymm ( monotone_1_of_simplex SC I hs i2 i3 h1.2 k1)
    apply le_trans h6 h5
  }
}

lemma ccc_pos {m} I (hs : simplex SC m I) i1 i2 (h1 : i1 ≠ i2)
    : 0 < coord_change_count SC (I i1) (I i2) := by {
  unfold coord_change_count
  by_contra! h2
  apply h1
  apply hs.1
  simp only [ne_eq, nonpos_iff_eq_zero, Finset.card_eq_zero] at h2
  apply funext
  intro k
  rw [Finset.filter_eq_empty_iff] at h2
  simp only [Finset.mem_univ, Decidable.not_not, forall_const] at h2
  apply h2
}

noncomputable def ccc_fun {m} (I : Fin (m+1)→ SC.G) (i : Fin (m+1)) : Fin (SC.n + 1 )
    := ⟨ coord_change_count SC (I 0) (I i), by {
      refine Nat.lt_succ_of_le ?_
      exact card_finset_fin_le {i_1 | I 0 i_1 ≠ I i i_1}
    } ⟩

lemma ccc_fun_strict_mono {m} I (hs : simplex SC m I) :
    StrictMono (ccc_fun SC I) := by {
  intro i1 i2 h1
  unfold ccc_fun
  simp only [Fin.mk_lt_mk]
  have h3 : 0 ≤ i1 ∧ i1 ≤ i2 := ⟨ (Fin.zero_le i1), (Fin.le_of_lt h1) ⟩
  rw [ccc_add SC I hs 0 i1 i2 h3]
  simp only [lt_add_iff_pos_right, gt_iff_lt]
  apply ccc_pos SC I hs _ _ $ Fin.ne_of_lt h1
}

lemma ccc_fun_is_insert_index I (hs : simplex SC n1 I) :
    ∃ j, ccc_fun SC I = @insert_index SC n1 hn1 j := by {
  apply is_insert_index_of_strict_mono
  apply ccc_fun_strict_mono SC I hs
}



lemma ccc_fun_case_D_iff {m} I (hs : simplex SC m I) :
    case_D SC I ↔ ccc_fun SC I (Fin.last m) = Fin.last SC.n := by {
  have h1 : (ccc_fun SC I (Fin.last m) = Fin.last SC.n) ↔ ∀ k, I 0 k ≠ I (Fin.last m) k  := by {
    unfold ccc_fun coord_change_count
    have key : ∀ s : Finset (Fin SC.n), s.card = SC.n ↔ s = Finset.univ := fun s => by
      rw [← Finset.card_eq_iff_eq_univ, Fintype.card_fin]
    rw [Fin.ext_iff, Fin.val_last]
    dsimp only
    rw [key, Finset.eq_univ_iff_forall]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  }
  apply Iff.trans _ h1.symm
  unfold case_D
  apply Iff.intro
  {
    intro h2 k1
    obtain ⟨i2, hi2⟩ := h2 k1 (I 0 k1)
    intro h3
    apply hi2
    apply le_antisymm
    {
      rw [h3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i2)
    }
    exact monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i2) k1
  }
  {
    contrapose!
    intro h2
    obtain ⟨k2, ⟨q, hq⟩ ⟩ := h2
    use k2
    rw [hq, hq]
  }
}

lemma last_eq_first_add_one J (hs : simplex SC SC.n J)
    : ∀ k, (J (Fin.last SC.n) k).1 = (J 0 k).1 + 1 := by {
  have h3 : ∀ j3, ccc_fun SC J j3 = j3 := by {
    apply is_id_of_strict_mono
    apply ccc_fun_strict_mono SC J hs
  }
  have h2 := (ccc_fun_case_D_iff SC J hs).mpr (h3 _)
  unfold case_D at h2
  intro k
  apply le_antisymm  (last_of_simplex SC J hs k)
  apply Nat.add_one_le_of_lt
  obtain ⟨j1, hj1⟩ := h2 k (J 0 k)
  have h4 := monotone_1_of_simplex SC J hs _ _ (Fin.le_last j1) k
  apply lt_of_lt_of_le _ h4
  apply lt_of_le_of_ne (monotone_1_of_simplex SC J hs _ _ (Fin.zero_le j1) k) hj1.symm
}

lemma delete_vertex_ccc_fun_match J (hs : simplex SC SC.n J) j1 j2
    ( h1 : ccc_fun SC (@delete_vertex SC n1 hn1 j1 J) = @insert_index SC n1 hn1 j2)
    : (j1 = 0 → j2 = Fin.last SC.n) ∧ (j1 ≠ 0 → j1 = j2) := by {
  let I := @delete_vertex SC n1 hn1 j1 J
  have hsI : simplex SC n1 I := by {
    suffices h2 : is_face SC I J by { exact h2.1}
    rw [@child_simplex_char SC n1 hn1 I J hs]
    use j1
  }
  have scnpos : 0 < SC.n := by omega
  by_cases h4 : j1 = 0
  {
    simp only [h4, forall_const, ne_eq, not_true_eq_false, IsEmpty.forall_iff, and_true]
    have h5 : I 0 = J 1 := by {
      unfold I delete_vertex insert_index
      congr!
      rw [h4]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add]
      simp only [Fin.val_one']
      refine Eq.symm (Nat.mod_eq_of_lt ?_)
      exact Nat.lt_add_of_pos_left scnpos
    }
    symm
    by_contra h6
    obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 _ _ h6
    have h8 : (ccc_fun SC I i1).1 = SC.n := by {
      unfold I
      rw [h1, ← hi1]
      simp only [Fin.val_last]
    }
    unfold ccc_fun at h8
    simp only [h5] at h8
    unfold I delete_vertex at h8
    let c2 := coord_change_count SC (J 0) (J 1)
    have c2pos : 0 < c2 := by {
      apply ccc_pos _ _ hs
      simp only [ne_eq, Fin.zero_eq_one_iff, Nat.add_eq_right]
      omega
    }
    let j3 := @insert_index SC n1 hn1 j1 i1
    have h9 : (ccc_fun SC J j3).1 = c2 + SC.n:= by {
      simp only [← h8]
      apply ccc_add SC J hs
      simp only [Fin.zero_le, true_and]
      suffices h9 : j3 ≠ j1 by {
        rw [h4] at h9
        exact Fin.one_le_of_ne_zero h9
      }
      apply insert_index_ne
    }
    have h10 : c2 + SC.n ≤ SC.n := by {
      rw [←h9]
      exact Fin.is_le (ccc_fun SC J j3)
    }
    simp only [add_le_iff_nonpos_left, nonpos_iff_eq_zero] at h10
    omega
  }
  simp only [h4, IsEmpty.forall_iff, ne_eq, not_false_eq_true, forall_const, true_and]
  have h2 : I 0 = J 0 := by {
    unfold I delete_vertex
    congr!
    unfold insert_index
    simpa only [Fin.val_zero, Fin.val_pos_iff, zero_add, Fin.mk_eq_zero,
        ite_eq_left_iff, not_lt,Fin.le_zero_iff, one_ne_zero, imp_false]
  }
  have h3 : ∀ j3, ccc_fun SC J j3 = j3 := by {
    apply is_id_of_strict_mono
    apply ccc_fun_strict_mono SC J hs
  }
  symm
  by_contra h5
  obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 _ _ h5
  have h6 : ccc_fun SC I i1 = ccc_fun SC J j2 := by {
    unfold ccc_fun
    simp [h2]
    congr
    rw [hi1]
    rfl
  }
  rw [h1, h3 j2] at h6
  contrapose h6
  apply insert_index_ne
}

lemma case_D_iff_not_end_1 I (hs : simplex SC n1 I) j
    (h1 : ccc_fun SC I = @insert_index SC n1 hn1 j) :
    case_D SC I ↔ j ≠ 0 ∧ j ≠ Fin.last SC.n := by {
  rw [ccc_fun_case_D_iff SC I hs, h1]
  have h2 : j ≠ 0 := by {
    intro h3
    apply @insert_index_ne SC n1 hn1 j 0
    rw [←h1, h3]
    unfold ccc_fun coord_change_count
    simp only [ne_eq, not_true_eq_false, Finset.filter_false, Finset.card_empty, Fin.zero_eta]
  }
  simp only [ne_eq, h2, not_false_eq_true, true_and]
  apply Iff.intro
  {
    intro h3 h4
    apply @insert_index_ne SC n1 hn1 j (Fin.last n1)
    rw [h3,h4]
  }
  {
    intro h3
    have h32 : Fin.last SC.n ≠ j := fun a ↦ h3 (Eq.symm a)
    obtain ⟨i2, hi2⟩  := @almost_surjective_of_insert_index SC n1 hn1 j (Fin.last SC.n) h32
    apply le_antisymm
    exact Fin.le_last (insert_index SC j (Fin.last n1))
    rw [hi2]
    have h4 := @insert_index_strict_mono SC n1 hn1 j
    rw [h4.le_iff_le]
    exact Fin.le_last i2
  }
}

lemma case_D_iff_not_end_2 J (hs : simplex SC SC.n J) j :
    case_D SC (@delete_vertex SC n1 hn1 j J) ↔ j ≠ 0 ∧ j ≠ Fin.last SC.n := by {
  let I := @delete_vertex SC n1 hn1 j J
  have hsI : simplex SC n1 I := by {
    suffices h2 : is_face SC I J by exact h2.1
    rw [@child_simplex_char SC n1 hn1 I J hs]
    use j
  }
  obtain ⟨j2, hj2⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hsI
  have h1 := @delete_vertex_ccc_fun_match SC n1 hn1 J hs j j2 hj2
  by_cases h2 : j = 0
  {
    rw [ccc_fun_case_D_iff SC I hsI]
    simp only [h2, ne_eq, not_true_eq_false, Fin.zero_eq_last_iff, false_and, iff_false]
    rw [←h1.1 h2, hj2]
    apply insert_index_ne
  }
  rw [@case_D_iff_not_end_1 SC n1 hn1 I hsI]
  rw [hj2, ← h1.2 h2]
}

lemma same_delete_index_eq_iff J1 J2 j
    (h1 : @delete_vertex SC n1 hn1 j J1 = @delete_vertex SC n1 hn1 j J2)
    : J1 = J2 ↔ J1 j = J2 j := by {
  apply Iff.intro (fun a ↦ congrFun a j)
  intro h2
  ext j2
  by_cases h3 : j2 = j
  rw [h3,h2]
  obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 j j2 h3
  rw [hi1]
  exact congrFun h1 i1
}


lemma case_D_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h1 : case_D SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 2 := by {
  obtain ⟨ j1, hj1 ⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hs
  have h2 : j1 ≠ 0 ∧ j1 ≠ Fin.last SC.n := by {
    rw [←case_D_iff_not_end_1 SC I hs j1 hj1]
    exact h1
  }
  have h3 : ∃ (i1: Fin (n1 + 1)), i1.1 + 1 = j1.1 := by {
    obtain ⟨a, ha⟩ := Fin.exists_succ_eq_of_ne_zero h2.1
    rw [← ha]
    simp only [Fin.val_succ, Nat.add_right_cancel_iff]
    use ⟨ a.1, by {rw [hn1]; exact a.2}⟩
  }
  obtain ⟨ i1, hi1⟩ := h3
  have h32 : i1 ≤ i1 + 1 := by {
    refine Fin.le_of_lt ?_
    refine Fin.lt_add_one_iff.mpr ?_
    show i1.1 < n1
    have h3 := Fin.val_lt_last h2.2
    omega
  }
  have h11 := @surround_index SC n1 hn1 j1 i1 hi1 h2.2
  have h12 : @insert_index SC n1 hn1 j1 i1 ≤ j1 ∧ j1 ≤ @insert_index SC n1 hn1 j1 (i1+1) := by {
    rw [Fin.le_def, Fin.le_def, ←h11.2]
    apply And.intro
    rw [←h11.1]
    apply Nat.le_add_right
    apply Nat.le_add_right
  }
  have h3 : coord_change_count SC (I i1) (I (i1+1)) = 2 := by {
    have h3 : (@insert_index SC n1 hn1 j1 i1).1 + 2
        = (@insert_index SC n1 hn1 j1 (i1 +1)).1 := by {
      rw [← h11.2, ←h11.1]
    }
    have h4 : (ccc_fun SC I (i1+1)).1 = (ccc_fun SC I i1).1
        + coord_change_count SC (I i1) (I (i1 + 1)) := by {
      apply ccc_add SC I hs
      simp only [Fin.zero_le, true_and, h32]
    }
    rw [← hj1, h4 ] at h3
    simp only [Nat.add_left_cancel_iff] at h3
    exact h3.symm
  }
  have h4 : ∃ k1, ∃ k2, k1 ≠ k2 ∧ {k | I i1 k ≠ I (i1 +1) k} = {k1, k2} := by {
    unfold coord_change_count at h3
    rw [Finset.card_eq_two] at h3
    convert h3
    simp only [ne_eq]
    rw [←Finset.coe_eq_pair]
    simp only [Finset.coe_filter, Finset.mem_univ, true_and]
  }
  obtain ⟨k1, ⟨k2, h4⟩ ⟩ := h4
  have hk1 : I i1 k1 ≠ I (i1+1) k1 := by {
    have h5 := Set.mem_insert k1 {k2}
    rwa [←h4.2] at h5
  }
  have hk2 : I i1 k2 ≠ I (i1+1) k2 := by {
    have h5 : k2 ∈ ({k1, k2} : Set _) := Set.mem_insert_of_mem k1 rfl
    rwa [←h4.2] at h5
  }
  have h5 k3 : I i1 k3 ≠ I (i1+1) k3 → ∃ J3,
      I = @delete_vertex SC n1 hn1 j1 J3 ∧ is_face SC I J3 ∧ J3 j1 k3 ≠ I i1 k3 := by {
    intro h21
    let ins : SC.G := fun k ↦ if k = k3 then I (i1 + 1) k else I i1 k
    obtain ⟨J3, hJ3⟩ := @insert_vertex SC n1 hn1 I ins j1
    have h6 : ∀ k, I i1 k ≤ ins k ∧ ins k ≤ I (i1+1) k := by {
      intro k
      unfold ins
      have h13 : I i1 k3 ≤ I (i1+1) k3 := monotone_1_of_simplex SC I hs _ _ h32 k3
      by_cases h12 : k = k3
      simp only [h12, ↓reduceIte, le_refl, and_true, ge_iff_le]
      exact monotone_1_of_simplex SC I hs _ _ h32 k3
      simp only [h12, ↓reduceIte, le_refl, true_and, ge_iff_le]
      exact monotone_1_of_simplex SC I hs _ _ h32 k
    }
    have h22 : J3 j1 k3 ≠ I i1 k3 := by {
      rw [hJ3.2]
      unfold ins
      simp only [↓reduceIte, ne_eq]
      exact h21.symm
    }
    have h23 : ∃ k4, k3 ≠ k4 ∧ I i1 k4 ≠ I (i1+1) k4 := by {
      by_cases h24 : k3 = k1
      use k2
      rw [h24]
      apply And.intro h4.1 hk2
      use k1
    }
    have h7 : ins ∉ Set.range I := by {
      intro h9
      obtain ⟨i2,hi2⟩ := h9
      rw [forall_and, ← hi2] at h6
      rw [← monotone_2_of_simplex _ _ hs,← monotone_2_of_simplex _ _ hs] at h6
      have h13 : i2 = i1 ∨ i2 = i1 + 1 := by {
        refine (WCovBy.le_and_le_iff ?_).mp h6
        apply And.intro h32
        intro i3 h33
        simp only [not_lt]
        exact Fin.add_one_le_of_lt h33
      }
      cases' h13 with h13 h13
      apply h22
      rw [hJ3.2, ←hi2, h13]
      obtain ⟨k4, hk4⟩ := h23
      apply hk4.2
      rw [←h13, hi2]
      unfold ins
      simp only [right_eq_ite_iff]
      intro h33
      exact False.elim $ hk4.1 h33.symm
    }
    use J3
    apply And.intro hJ3.1 (And.intro _ h22)
    apply @parent_simplex_case_D SC n1 hn1 I hs J3 _ _ hi1 hJ3.1
    rwa [hJ3.2]
    rwa [hJ3.2]
  }
  obtain ⟨J1, hJ1⟩ := h5 k1 hk1
  obtain ⟨J2, hJ2⟩ := h5 k2 hk2
  have h6 J3 : I = @delete_vertex SC n1 hn1 j1 J3 → is_face SC I J3
    → ∀ k, I i1 k ≤ J3 j1 k ∧ J3 j1 k ≤ I (i1+1) k := by {
    intro h14 h13 k3
    rw [h14]
    apply And.intro
    apply monotone_1_of_simplex SC J3 h13.2.1 _ _ h12.1
    apply monotone_1_of_simplex SC J3 h13.2.1 _ _ h12.2
  }
  have h7 J3 k3 : I = @delete_vertex SC n1 hn1 j1 J3 ∧ is_face SC I J3 ∧ J3 j1 k3 ≠ I i1 k3
      → J3 j1 k3 = I (i1+1) k3 ∧ ∀ k4, k3 ≠ k4 → J3 j1 k4 = I i1 k4 := by {
    intro h9
    have h6 := h6 J3 h9.1 h9.2.1
    have h31 := h3
    rw [h9.1] at h31
    have h21 := ccc_add SC J3 h9.2.1.2.1 _ _ _ h12
    unfold delete_vertex at h31
    rw [h31] at h21
    have h22 c1 c2 : 2 = c1 + c2 → 0 < c2 → c1 ≤ 1 := by omega
    have h23 : coord_change_count SC (I i1) (J3 j1) ≤ 1 := by {
      rw [h9.1]
      apply h22 _ _ h21
      apply ccc_pos SC
      exact h9.2.1.2.1
      symm
      apply insert_index_ne
    }
    apply And.intro
    {
      apply le_antisymm (h6 k3).2
      rw [Fin.le_def]
      have h24 := le_add_one_of_simplex SC I hs (i1+1) i1 k3
      apply le_trans h24
      apply Fin.val_add_one_le_of_lt (lt_of_le_of_ne (h6 k3).1 h9.2.2.symm)
    }
    intro k4 hk4
    contrapose! h23
    refine Finset.one_lt_card_iff.mpr ?_
    use k3, k4
    simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    exact And.intro h9.2.2.symm ( And.intro h23.symm hk4)
  }
  refine Finset.card_eq_two.mpr ?_
  use J1, J2
  apply And.intro
  {
    have h71 := (h7 J1 k1 hJ1).2 k2 h4.1
    intro h9
    apply hJ2.2.2
    rw [←h9, h71]
  }
  apply subset_antisymm
  {
    intro J3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    intro hJ3
    have h14 := (@child_simplex_char SC n1 hn1 I J3 hJ3.2.1).mp hJ3
    obtain ⟨j2, hj2⟩ := h14
    rw [hj2] at hj1
    have h13 := @delete_vertex_ccc_fun_match SC n1 hn1 J3 hJ3.2.1 j2 j1 hj1
    have h15 := @case_D_iff_not_end_2 SC n1 hn1 J3 hJ3.2.1 j2
    rw [←hj2] at h15
    have h16 : j2 = j1 := h13.2 (h15.mp h1).1
    rw [h16] at hj2
    rw [same_delete_index_eq_iff SC J3 J1 j1, same_delete_index_eq_iff SC J3 J2 j1]
    have h71 := h7 J1 k1 hJ1
    have h72 := h7 J2 k2 hJ2
    have h18 : ∃ k5, J3 j1 k5 ≠ I i1 k5 := by {
      suffices h19 : J3 j1 ≠ I i1 by exact Function.ne_iff.mp h19
      intro h19
      apply @insert_index_ne SC n1 hn1 j1 i1
      apply hJ3.2.1.1
      rw [h19, hj2]
      rfl
    }
    obtain ⟨k5, hk5⟩ := h18
    have h73 := h7 J3 k5 ⟨hj2, ⟨ hJ3, hk5⟩ ⟩
    clear h15 h13
    have h19 : k5 = k1 ∨ k5 = k2 := by {
      have h21 : I i1 k5 ≠ I (i1+1) k5 := by {
        rw [←h73.1]
        exact hk5.symm
      }
      exact h4.2.subset h21
    }
    have h20 (J4 : _ → SC.G) : (J4 j1 k5 = I (i1+1) k5 ∧ ∀ k4, k5 ≠ k4 → J4 j1 k4 = I i1 k4)
        → J3 j1 = J4 j1:= by {
      intro h21
      apply funext
      intro k6
      by_cases h22 : k5 = k6
      rw [←h22,h21.1,h73.1]
      rw [h21.2 k6 h22, h73.2 k6 h22]
    }
    cases h19
    left
    rename_i h21
    apply h20
    rwa [h21]
    right
    rename_i h21
    apply h20
    rwa [h21]
    rw [←hJ2.1, ←hj2]
    any_goals exact hn1
    rw [←hJ1.1, ←hj2]
  }
  {
    refine Finset.insert_subset ?_ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hJ1.2.1
    simp only [Finset.singleton_subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hJ2.2.1
  }
}


lemma unique_const_ABC {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) k1 q1
    (h1 : ∀ i, I i k1 = q1): ∀ k2, k1 ≠ k2 → I 0 k2 ≠ I (Fin.last n1) k2 := by {
  intro k2 h3 h2
  let s : Finset (Fin SC.n) := {i | I 0 i ≠ I (Fin.last n1) i}
  have h4 : n1 ≤ s.card := by {
    obtain ⟨j, hj⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hs
    show n1 ≤ (ccc_fun SC I (Fin.last n1)).1
    rw [hj]
    unfold insert_index
    simp only [Fin.val_last]
    by_cases h11 : n1 < j.1
    simp only [h11, ↓reduceIte, le_refl]
    simp only [h11, ↓reduceIte, le_add_iff_nonneg_right, zero_le]
  }
  have h6 : 2 ≤ sᶜ.card := by {
    show 1 < sᶜ.card
    rw [Finset.one_lt_card]
    use k2
    unfold s
    simp only [ne_eq, Finset.compl_filter, Decidable.not_not, Finset.mem_filter,
        Finset.mem_univ,h2, and_self, true_and]
    use k1
    apply And.intro _ h3.symm
    rw [h1,h1]
  }
  have h7 := add_le_add h4 h6
  simp only [Finset.card_add_card_compl, Fintype.card_fin] at h7
  rw [←hn1,add_le_add_iff_left] at h7
  simp only [Nat.not_ofNat_le_one] at h7
}


lemma case_AC_ex_unique I (hs : simplex SC n1 I) k1 q
    (hABC : ∀ i, I i k1 = q) (hAC : q ≠ Fin.last SC.p)
    : ∃! J, I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J := by {
  have h1 k2 : I 0 k2 ≠ Fin.last SC.p := by {
    intro h11
    have h12 : k1 ≠ k2 := by {
      intro h13
      apply hAC
      rw [←hABC 0,h13,h11]
    }
    apply @unique_const_ABC SC n1 hn1 I hs k1 q hABC k2 h12
    apply le_antisymm
    apply monotone_1_of_simplex SC I hs
    exact Fin.zero_le (Fin.last n1)
    rw [h11]
    exact Fin.le_last (I (Fin.last n1) k2)
  }
  let ins2 : SC.G := fun k ↦ (I 0 k) + 1
  have h2 k : (ins2 k).1 = (I 0 k).1 + 1 := by {
    apply Fin.val_add_one_of_lt
    rw [Fin.lt_last_iff_ne_last]
    exact h1 k
  }
  obtain ⟨J1, hJ1⟩ := @insert_vertex SC n1 hn1 I ins2 (Fin.last SC.n)
  have h3 : J1 (Fin.last SC.n) ≠ I (Fin.last n1) := by {
    intro h12
    have h11 : I 0 k1 = I 0 k1 + 1 := by {
      show I 0 k1 = ins2 k1
      rw [←hJ1.2, h12,hABC,hABC]
    }
    simp only [left_eq_add, Fin.one_eq_zero_iff, Nat.add_eq_right] at h11
    apply @p_ne_zero_of_cube SC n1 hn1
    simp only [Fin.last_eq_zero_iff, h11]
  }
  have h4 : is_face SC I J1 := by {
    apply parent_simplex_case_AC SC I hs J1 (Fin.last SC.n) rfl hJ1.1 h3
    intro k2
    rw [hJ1.2]
    apply And.intro
    {
      rw [Fin.le_def, h2 k2]
      apply le_add_one_of_simplex SC I hs
    }
    rw [h2 k2]
  }
  use J1
  simp only
  apply And.intro (And.intro hJ1.1 h4)
  intro J2 hJ2
  rw [@same_delete_index_eq_iff SC n1 hn1 _ _ _ (hJ2.1.symm.trans hJ1.1)]
  rw [hJ1.2]
  apply funext
  intro k1
  ext
  have h5 := last_eq_first_add_one SC J2 hJ2.2.2.1 k1
  rw [h5, h2 k1]
  suffices h6 : I 0 = J2 0 by {rw [h6]}
  rw [hJ2.1]
  unfold delete_vertex insert_index
  congr!
  simp only [Fin.val_zero, Fin.val_last, zero_add, ite_eq_left_iff,
    not_lt, nonpos_iff_eq_zero,one_ne_zero, imp_false]
  rw [←hn1]
  omega
}

lemma case_B_not_last I (h1 : case_B SC I) J
    (h2 : I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J) : False := by {
  have h3 := last_eq_first_add_one SC J h2.2.2.1
  obtain ⟨k1, hk1⟩ := h1
  have h4 : I 0 = J 0 := by {
    rw [h2.1]
    unfold delete_vertex insert_index
    congr!
    simp only [Fin.val_zero, Fin.val_last, zero_add, ite_eq_left_iff,
        not_lt, nonpos_iff_eq_zero,one_ne_zero, imp_false]
    rw [←hn1]
    omega
  }
  have h5 := (J (Fin.last SC.n) k1).is_le
  rw [h3 k1,←h4,hk1 0] at h5
  contrapose! h5
  exact lt_add_one SC.p
}


lemma case_BC_ex_unique I (hs : simplex SC n1 I) k1 q
    (hABC : ∀ i, I i k1 = q) (hBC : q ≠ 0)
    : ∃! J, I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J := by {
  have h1 k2 : I (Fin.last n1) k2 ≠ 0 := by {
    intro h11
    have h12 : k1 ≠ k2 := by {
      intro h13
      apply hBC
      rw [←hABC (Fin.last n1),h13,h11]
    }
    apply @unique_const_ABC SC n1 hn1 I hs k1 q hABC k2 h12
    apply le_antisymm
    apply monotone_1_of_simplex SC I hs
    exact Fin.zero_le (Fin.last n1)
    rw [h11]
    exact Fin.zero_le (I 0 k2)
  }
  let ins2 : SC.G := fun k ↦ (I (Fin.last n1) k) - 1
  have h22 k := Fin.val_sub_one_of_ne_zero (h1 k)
  have h21 k : (ins2 k).1 + 1 = (I (Fin.last n1) k).1  := by {
    rw [h22]
    apply Nat.sub_one_add_one ( Fin.val_ne_zero_iff.mpr (h1 k))
  }
  obtain ⟨J1, hJ1⟩ := @insert_vertex SC n1 hn1 I ins2 0
  have h3 : J1 0 ≠ I 0 := by {
    intro h12
    have h11 : (ins2 k1).1 + 1 = ins2 k1 := by {
      rw [h21 k1, hABC, ←hJ1.2,h12,hABC]
    }
    simp only [Nat.add_eq_left, one_ne_zero] at h11
  }
  have h4 : is_face SC I J1 := by {
    apply parent_simplex_case_BC SC I hs J1 hJ1.1 h3
    intro k2
    rw [hJ1.2]
    apply And.intro
    rw [Fin.le_def, ←add_le_add_iff_right 1, h21 k2]
    exact le_add_one_of_simplex SC I hs (Fin.last n1) 0 k2
    rw [h21 k2]
  }
  use J1
  simp only
  apply And.intro (And.intro hJ1.1 h4)
  intro J2 hJ2
  rw [@same_delete_index_eq_iff SC n1 hn1 _ _ _ (hJ2.1.symm.trans hJ1.1), hJ1.2]
  apply funext
  intro k1
  ext
  have h5 := last_eq_first_add_one SC J2 hJ2.2.2.1 k1
  have h6 : I (Fin.last n1) = J2 (Fin.last SC.n) := by {
    rw [hJ2.1]
    unfold delete_vertex insert_index
    simp only [Fin.val_last, Fin.val_zero, not_lt_zero, ↓reduceIte]
    congr!
  }
  rw [←h6, ←h21 k1] at h5
  omega
}

lemma zero_ne_last {hn1 : n1 + 1 = SC.n} : 0 ≠ Fin.last SC.n := by {
  simp only [ne_eq, Fin.zero_eq_last_iff]
  rw [←hn1]
  omega
}

lemma case_A_not_zero I (h1 : case_A SC I) J
    (h2 : I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J) : False := by {
  have h3 := last_eq_first_add_one SC J h2.2.2.1
  obtain ⟨k1, hk1⟩ := h1
  have h4 : I (Fin.last n1) = J (Fin.last SC.n) := by {
    rw [h2.1]
    unfold delete_vertex insert_index
    simp only [Fin.val_last, Fin.val_zero, not_lt_zero, ↓reduceIte]
    congr!
  }
  apply Nat.zero_ne_add_one (J 0 k1).1
  rw [←h3 k1,← h4,hk1]
  rfl
}



lemma case_ABC_count_disj {hn1 : n1 + 1 = SC.n} I k1 q
    (hABC : ∀ i, I i k1 = q) : Finset.card { J | is_face SC I J}
    = Finset.card {J | I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J}
    + Finset.card {J | I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J} := by {
  have hnd : ¬ case_D SC I := by {
    contrapose! hABC
    exact hABC k1 q
  }
  rw [←Finset.card_union_of_disjoint]
  congr
  ext J
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  apply Iff.intro
  {
    intro h1
    simp only [h1, and_true]
    rw [child_simplex_char] at h1
    obtain ⟨j1, hj1⟩ := h1
    have h2 := @case_D_iff_not_end_2 SC n1 hn1 J h1.2.1 j1
    rw [hj1,h2] at hnd
    have h3 := Decidable.or_iff_not_not_and_not.mpr hnd
    cases' h3 with h3 h3
    rw [hj1,h3]
    exact Or.inl rfl
    rw [hj1,h3]
    exact Or.inr rfl
    · exact hn1
    · exact h1.2.1
  }
  {
    intro h1
    rw [←or_and_right] at h1
    exact h1.2
  }
  apply Finset.disjoint_filter.mpr
  intro J h1 h2 h3
  apply @zero_ne_last SC n1 hn1
  apply @delete_vertex_inj SC n1 hn1 J h2.2.2.1
  rw [←h2.1,←h3.1]
}


lemma case_C_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h1 : case_C SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 2 := by {
  obtain ⟨k1,q, h1⟩  := h1
  have h2 := @case_AC_ex_unique SC n1 hn1 I hs k1 q h1.2 h1.1.2
  have h3 := @case_BC_ex_unique SC n1 hn1 I hs k1 q h1.2 h1.1.1
  rw [Fintype.existsUnique_iff_card_one] at h2 h3
  rw [case_ABC_count_disj SC I k1 q h1.2,h2,h3]
  exact hn1
}

lemma case_B_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h2 : case_B SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 1 := by {
  obtain ⟨k1, h1⟩  := id h2
  have h4 : Fin.last SC.p ≠ 0 := @p_ne_zero_of_cube SC n1 hn1
  have h3 := @case_BC_ex_unique SC n1 hn1 I hs k1 _ h1 h4
  rw [Fintype.existsUnique_iff_card_one] at h3
  rw [case_ABC_count_disj SC I k1 (Fin.last SC.p) h1, h3]
  simp only [Nat.add_eq_left]
  apply Finset.card_filter_eq_zero_iff.mpr
  intro J h5
  apply case_B_not_last SC I h2
  exact hn1
}

lemma case_A_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h2 : case_A SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 1 := by {
  obtain ⟨k1, h1⟩  := id h2
  have h4 : Fin.last SC.p ≠ 0 := @p_ne_zero_of_cube SC n1 hn1
  have h3 := @case_AC_ex_unique SC n1 hn1 I hs k1 _ h1 h4.symm
  rw [Fintype.existsUnique_iff_card_one] at h3
  rw [case_ABC_count_disj SC I k1 0 h1, h3]
  simp only [Nat.add_eq_right]
  apply Finset.card_filter_eq_zero_iff.mpr
  intro J h5
  apply case_A_not_zero SC I h2
  exact hn1
}

end cases_ABCD

-- used in other file
lemma boundary_is_A_or_B {hn1 : n1 + 1 = SC.n} I (hbf : @is_boundary_face SC n1 I)
    : case_A SC I ∨ case_B SC I := by {
  have hs : simplex SC n1 I := by {
    obtain ⟨J,hJ⟩ := hbf
    exact hJ.1.1
  }
  unfold is_boundary_face at hbf
  rw [Fintype.existsUnique_iff_card_one] at hbf
  have h1 := one_of_ABCD SC I
  rw [←or_assoc] at h1
  cases' h1 with h1 h1
  assumption
  cases' h1 with h1 h1
  rw [@case_C_parent_count SC n1 hn1 I hs h1] at hbf
  simp only [OfNat.ofNat_ne_one] at hbf
  rw [@case_D_parent_count SC n1 hn1 I hs h1] at hbf
  simp only [OfNat.ofNat_ne_one] at hbf
}

-- used in other file
lemma case_B_boundary {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I)
    (h1 : case_B SC I) : is_boundary_face SC I :=
  (Fintype.existsUnique_iff_card_one _).mpr (@case_B_parent_count SC n1 hn1 I hs h1)


-- used in other file
lemma parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) :
    Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} ∈ {c | c = 1 ∨ c = 2} := by {
  simp only [Set.mem_ofPred_eq]
  have h1 := one_of_ABCD SC I
  rw [←or_assoc] at h1
  cases' h1 with h1 h1
  left
  cases' h1 with h2 h2
  exact @case_A_parent_count SC n1 hn1 I hs h2
  exact @case_B_parent_count SC n1 hn1 I hs h2
  right
  cases' h1 with h2 h2
  exact @case_C_parent_count SC n1 hn1 I hs h2
  exact @case_D_parent_count SC n1 hn1 I hs h2
}
end

-- ==== cubical_sperner
section



open Classical



section completeness

lemma complete_simplex_iff {SC} m I(hs : simplex SC m I) :
    complete_simplex SC m I ↔ ∀ c, c ≤ m → ∃ i, SC.RL (I i) = c := by {
  apply Iff.intro
  {
    intro h1 c hc
    rwa [← Set.mem_range, h1.2, Set.mem_ofPred_eq]
  }
  {
    intro c1
    apply And.intro hs
    refine Set.toFinset_inj.mp ?_
    refine (Finset.eq_iff_card_ge_of_superset ?_).mp ?_
    {
      simp only [Set.toFinset_range, Set.toFinset_subset, Finset.coe_image, Finset.coe_univ,
        Set.image_univ]
      intro c hc
      simp only [Set.mem_range, c1 c hc]
    }
    let f1 := fun (j : ℕ ) ↦ SC.RL (I (Fin.ofNat _ j))
    apply Finset.card_le_card_of_surjOn f1
    intro j h1
    simp only [Set.toFinset_range, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_range] at h1
    obtain ⟨ i, hi⟩ := h1
    use i
    simp only [Set.coe_toFinset, Set.mem_ofPred_eq]
    apply And.intro (Fin.is_le i)
    unfold f1
    rw [← hi]
    simp only [Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
  }
}


lemma rl_inj_of_complete {SC} m I (hcs : complete_simplex SC m I):
    ∀ i1 i2, SC.RL (I i1) = SC.RL (I i2) → i1 = i2 := by {
  let f1 : Fin (m+1) → Fin (m+1) := fun j ↦ Fin.ofNat _ (SC.RL (I j))
  suffices h1 : Function.Injective f1 by {
    intro i1 i2 h2
    apply h1
    unfold f1
    rw [h2]
  }
  have h2 := hcs.2
  apply Function.Surjective.injective_of_finite
  rfl
  rw [complete_simplex_iff _ _ hcs.1] at hcs
  intro c
  obtain ⟨a, ha⟩ := hcs c (Fin.is_le c)
  use a
  unfold f1
  rw [ha]
  exact Fin.cast_val_eq_self c
}


lemma char_complete_face {SC n1 hn1} I J (hs : simplex SC SC.n J) :
    complete_simplex SC n1 I ∧ is_face SC I J
    ↔ ∃ i, I = @delete_vertex SC n1 hn1 i J
    ∧ ∀ (c:ℕ ), c ≤ n1 → ∃ i2, i2 ≠ i ∧ SC.RL (J i2) = c := by {
  apply Iff.intro
  {
    rw [child_simplex_char]
    intro h1
    obtain ⟨i, hi1 ⟩ := h1.2
    use i
    apply And.intro hi1
    intro c hc
    have h2 := (complete_simplex_iff n1 I h1.1.1).mp h1.1 c hc
    obtain ⟨j, hj⟩ := h2
    rw [← hj, hi1]
    unfold delete_vertex
    use @insert_index SC n1 hn1 i j
    apply And.intro _ rfl
    apply insert_index_ne
    exact hn1
    exact hs
  }
  {
    intro h1
    obtain ⟨i, hi1 ⟩ := h1
    have hface : is_face SC I J := by {
      rw [child_simplex_char]
      use i
      exact hi1.1
      exact hs
    }
    apply And.intro _ hface
    rw [complete_simplex_iff n1 I hface.1]
    intro c hc
    obtain ⟨i2, hi2⟩ := hi1.2 c hc
    have h3 := @almost_surjective_of_insert_index SC n1 hn1 i i2 hi2.1
    obtain ⟨j, hj⟩ := h3
    use j
    rw [hi1.1, ← hi2.2, hj]
    rfl
  }
}


lemma complete_child_uniq {SC n1} {hn1 : n1 + 1 = SC.n} J (hcs : complete_simplex SC SC.n J) :
    ∃! (I : Fin (n1+1) → SC.G), complete_simplex SC n1 I ∧ is_face SC I J := by {
  have h4 : ∃ i, SC.RL (J i) = SC.n := by {
    rw [← Set.mem_range, hcs.2]
    simp only [Set.mem_ofPred_eq, le_refl]
  }
  obtain ⟨ i, hi⟩ := h4
  let I := @delete_vertex SC n1 hn1 i J
  have hs2 : simplex SC n1 I := by {
    apply delete_vertex_simplex
    exact hcs.1
  }
  use I
  have h1 : complete_simplex SC n1 I ∧ is_face SC I J := by
  {
    rw [@char_complete_face SC n1 hn1 _ _ hcs.1]
    use i
    apply And.intro rfl
    rw [complete_simplex_iff] at hcs
    {
      intro c hc
      have h3 : c ≤ SC.n := by omega
      obtain ⟨i2, hi2 ⟩ := hcs c h3
      use i2
      apply And.intro _ hi2
      intro h4
      rw [h4, hi, ← hn1] at hi2
      rw [← hi2] at hc
      revert hc
      simp only [add_le_iff_nonpos_right, nonpos_iff_eq_zero, one_ne_zero, imp_self]
    }
    {
      exact hcs.1
    }
  }
  simp only
  apply And.intro h1
  intro I2 h2
  rw [@char_complete_face SC n1 hn1 _ _ hcs.1] at h2
  obtain ⟨ i2, hi2 ⟩ := h2
  have h2 : SC.RL (J i2) = SC.n := by {
    let c2 := SC.RL (J i2)
    suffices h3 : ¬ (c2 ≤ n1) by {
      apply le_antisymm (SC.rl_proper (J i2)).1
      omega
    }
    intro h2
    obtain ⟨i3, hi3⟩ := hi2.2 c2 h2
    apply hi3.1
    apply rl_inj_of_complete SC.n J hcs
    exact hi3.2
  }
  suffices h3 : i2 = i by {
    rw [hi2.1, h3]
  }
  apply rl_inj_of_complete SC.n J hcs
  rw [h2]
  exact (Eq.symm hi)
}


lemma incomplete_childs {SC n1} {hn1 : n1 + 1 = SC.n} J (hs : simplex SC SC.n J)
    (hnc : ¬ complete_simplex SC SC.n J):
    Even (Finset.card { I : Fin (n1 + 1) → SC.G | complete_simplex SC n1 I ∧ is_face SC I J}) := by {
  let S : Finset _:= { I : Fin (n1 + 1) → SC.G | complete_simplex SC n1 I ∧ is_face SC I J}
  let c := S.card
  suffices h1 : c > 0 → c = 2 by {
    suffices h2 : Even c by {exact h2}
    by_cases h3 : c > 0
    rw [h1 h3]
    exact even_two
    use 0
    omega
  }
  intro cpos
  have h1 : Finset.Nonempty S := by {
    apply Finset.card_ne_zero.mp
    omega
  }
  obtain ⟨I1, h1 ⟩ := h1
  have hI1S := h1
  unfold S at h1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
  obtain ⟨i1, hi1 ⟩ := (@char_complete_face SC n1 hn1 I1 J hs).mp h1
  apply Finset.card_eq_two.mpr
  have h2 : SC.RL (J i1) ≤ n1 := by {
    by_contra h3
    apply hnc
    rw [complete_simplex_iff _ _ hs]
    intro c hc
    by_cases h4 : c ≤ n1
    {
      obtain ⟨i2, hi2 ⟩ := hi1.2 c h4
      use i2
      exact hi2.2
    }
    {
      use i1
      have h6 : c = SC.n := le_antisymm hc (le_of_eq_of_le hn1.symm (not_le.mp h4))
      rw [h6]
      apply le_antisymm (SC.rl_proper (J i1)).1
      exact le_of_eq_of_le hn1.symm (not_le.mp h3)
    }
  }
  obtain ⟨i2, hi2⟩ := hi1.2 (SC.RL (J i1)) h2
  let I2 := @delete_vertex SC n1 hn1 i2 J
  have hI2S : I2 ∈ S := by {
    unfold S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [@char_complete_face SC n1 hn1 I2 J hs]
    use i2
    apply And.intro rfl
    intro c hc
    obtain ⟨i3, hi3⟩ := hi1.2 c hc
    by_cases h4 : i3 = i2
    {
      use i1
      rw [← hi3.2,h4, hi2.2]
      exact And.intro hi2.1.symm rfl
    }
    {
      use i3
      exact And.imp_left (fun a ↦ h4) hi3
    }
  }
  use I1, I2
  apply And.intro
  {
    intro h3
    apply hi2.1
    apply @delete_vertex_inj SC n1 hn1 J hs
    rw [← hi1.1, h3]
  }
  ext I3
  simp only [Finset.mem_insert, Finset.mem_singleton]
  apply Iff.intro
  {
    intro h3
    unfold S at h3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
    have h31 := h3
    rw [@char_complete_face SC n1 hn1 I3 J hs] at h3
    obtain ⟨ i3, hi3 ⟩ := h3
    by_contra h4
    simp only [not_or] at h4
    rw [hi1.1] at h4
    have h7 : ∀ i4, ¬ (I3 = @delete_vertex SC n1 hn1 i4 J) → i4 ≠ i3 := by {
      intro i4 h8 h9
      apply h8
      rw [hi3.1, h9]
    }
    have h5 := @almost_surjective_of_insert_index SC n1 hn1 i3
    obtain ⟨ k1, hk1 ⟩ := h5 i1 (h7 i1 h4.1)
    obtain ⟨ k2, hk2 ⟩ := h5 i2 (h7 i2 h4.2)
    apply hi2.1
    suffices h7 : k1 = k2 by {
      rw [hk1, hk2, h7]
    }
    apply rl_inj_of_complete n1 I3 h31.1
    rw [hi3.1]
    unfold delete_vertex
    rw [← hk1, ← hk2]
    exact hi2.2.symm
  }
  {
    intro h5
    cases h5
    rename_i h9
    rwa [h9]
    rename_i h9
    rwa [h9]
  }
}


lemma complete_boundary_face_last {SC n1} {hn1 : n1 + 1 = SC.n} (I : Fin (n1 + 1) → SC.G)
    (hcbf : complete_boundary_face SC I) :
    ∀ i, ∀ j, j.1 + 1 = SC.n →  (I i j).1 = SC.p := by {
  intro i j hj
  revert i
  have h3 := @boundary_is_A_or_B SC n1 hn1 I hcbf.1
  have h1 : j.1 = n1 := by omega
  have h4 : ∀ n2, n2 ≤ n1 → ∃ i, SC.RL (I i) = n2 := by {
    intro n2 hn2
    rw [← Set.mem_range, hcbf.2.2]
    simp only [Set.mem_ofPred_eq, hn2]
  }
  have h6 (j2 : Fin SC.n) : j2.1 ≤ n1 := by omega
  cases h3
  {
    rename_i h1
    obtain ⟨ j2, hj2⟩ := h1
    exfalso
    obtain ⟨i, hi⟩ := h4 j2.1 (h6 j2)
    have h5 := ((SC.rl_proper (I i)).2 j2).1 (hj2 i)
    exact h5 hi
  }
  {
    rename_i h1
    obtain ⟨ j2, hj2⟩ := h1
    have hj3 i : (I i j2).1 = SC.p := by {
      rw [hj2 i]
      exact Fin.val_last SC.p
    }
    suffices h3 : j = j2 by {
      intro i
      rw [h3, hj3 i]
    }
    have h3 := SC.rl_proper
    obtain ⟨i, hi⟩ := h4 n1 (Nat.le_refl n1)
    have h5 := ((SC.rl_proper (I i)).2 j2).2 (hj3 i)
    rw [hi] at h5
    ext
    rw [h1]
    exact Nat.le_antisymm h5 (h6 j2)
  }
}

end completeness



section handshake

variable {A B : Type*}
variable [Fintype A] [Fintype B]

lemma handshake_3 (r : A → B → Prop) (c : A → Prop)
    (h1 : ∀ a, c a ↔ Odd (Finset.card {b | r a b}))
    : Odd (Finset.card {a | c a}) ↔ Odd (∑ a, Finset.card {b | r a b}) := by {
  rw [Finset.odd_sum_iff_odd_card_odd]
  rw [iff_eq_eq]
  congr
  ext a
  exact h1 a
}

lemma handshake_2 (r : A → B → Prop)
    (c : A → Prop) (d : B → Prop)
    (h1 : ∀ a, c a ↔ Odd (Finset.card {b | r a b}))
    (h2 : ∀ b, d b ↔ Odd (Finset.card {a | r a b})) :
    Odd (Finset.card {a | c a}) → Odd (Finset.card {b | d b}) := by {
  intro h3
  have h5 : ∑ a, Finset.card {b | r a b} = ∑ b, Finset.card {a | r a b} := by {
    apply Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
  }
  let r2 b a := r a b
  rw [handshake_3 r2 d h2, ←h5]
  rwa [←handshake_3 r c h1]
}

lemma handshake_1 (r : A → B → Prop)
    (c1 c2 c3: A → Prop) (d1 d2: B → Prop)
    (h1 : ∀ b, d1 b → ∃! a, c2 a ∧ r a b)
    (h2 : ∀ b, d2 b → ¬ d1 b → Even (Finset.card { a | c2 a ∧ r a b}))
    (h3 : ∀ a, c3 a → Finset.card { b | r a b} ∈ {c | c = 1 ∨ c = 2})
    (h5 : ∀ a, c1 a ↔ (∃! b, r a b) ∧ c2 a)
    (h6 : ∀ a, c2 a → c3 a) (h7 : ∀ b, ∀ a, r a b → d2 b)
    : Odd (Finset.card {a : A | c1 a}) → Odd (Finset.card {b : B | d1 b}) := by {
  let r2 a b := c2 a ∧ r a b
  apply handshake_2 r2
  {
    intro a
    rw [h5]
    by_cases p1 : c2 a
    unfold r2
    simp only [p1, and_true, true_and]
    rw [Fintype.existsUnique_iff_card_one]
    apply Iff.intro
    {
      intro p2
      use 0
      rwa [mul_zero, zero_add]
    }
    {
      intro p2
      have p3 := h3 a (h6 a p1)
      simp only [Set.mem_ofPred_eq] at p3
      cases p3
      rename_i p4
      exact p4
      rename_i p4
      rw [p4] at p2
      exfalso
      revert p2
      simp only [imp_false, Nat.not_odd_iff_even, even_two]
    }
    {
      unfold r2
      simp only [p1, and_false, false_and, Finset.filter_false, Finset.card_empty, Nat.not_odd_zero]
    }
  }
  {
    intro b
    by_cases p1 : d1 b
    {
      simp only [p1, true_iff]
      use 0
      rw [mul_zero, zero_add]
      rw [← Fintype.existsUnique_iff_card_one]
      exact h1 b p1
    }
    {
      simp only [p1, false_iff]
      intro p2
      have p5 : Finset.Nonempty {a | r2 a b} := by {
        have p3 : Odd (Finset.card { a | r2 a b}) := by {
          convert p2
        }
        apply Finset.card_ne_zero.mp
        intro p4
        revert p3
        rw [p4]
        simp only [Nat.not_odd_zero, imp_self]
      }
      have p3 : d2 b := by {
        obtain ⟨a, p6⟩ := p5
        apply h7 b a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at p6
        exact p6.2
      }
      revert p2
      have p4 := h2 b p3 p1
      simp only [imp_false, Nat.not_odd_iff_even]
      convert p4
    }
  }
}

end handshake



lemma odd_of_boundary_faces SC {n1} {hn1 : n1 + 1 = SC.n}:
    Odd (Finset.card { I : Fin (n1 + 1) → SC.G | complete_boundary_face SC I})
    → Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  apply handshake_1 (is_face SC)
  apply @complete_child_uniq SC n1 hn1
  apply @incomplete_childs SC n1 hn1
  apply @parent_count SC n1 hn1
  {
    intro I
    rfl
  }
  exact fun _ h1 ↦ h1.1
  exact fun _ _ h1 ↦ h1.2.1
}


section induction_step

variable (SC : SpernerCube)
variable {n1 : ℕ}


def child_map (v : Fin n1 → Fin (SC.p+1) ) : SC.G := fun i ↦
  match n1 with
  | 0 => Fin.last SC.p
  | Nat.succ _ => if i.1 + 1 = SC.n then Fin.last SC.p else v (Fin.ofNat _ i.1)

lemma child_map_last (v : Fin n1 → Fin (SC.p +1 ))
    : ∀ j, j.1 + 1 = SC.n → child_map SC v j = SC.p := by {
  intro j hj
  unfold child_map
  cases n1
  rfl
  simp only [hj, ↓reduceIte, Fin.val_last]
}

lemma child_map_applied [NeZero SC.n] {hn1 : n1 + 1 = SC.n} (v : Fin n1 → Fin (SC.p + 1))
    : ∀ (i : Fin n1), child_map SC v (Fin.ofNat _ i.1) = v i := by {
  intro i
  dsimp only [child_map]
  cases n1
  exact Fin.elim0 i
  rename_i n2
  simp only [Nat.succ_eq_add_one]
  have h5 : i.1 + 1 < SC.n := by omega
  have h2 : i.1 < SC.n := by omega
  have h3 := Fin.val_cast_of_lt h2
  rw [Fin.ofNat_eq_cast, h3]
  have h6 : i.1 + 1 ≠ SC.n := by omega
  simp only [h6, ↓reduceIte, Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
}

lemma child_map_inj {hn1 : n1 + 1 = SC.n }: Function.Injective (@child_map SC n1) := by {
  intro v1 v2 h1
  ext i
  have h0 : NeZero SC.n := by {
    rw [← hn1]
    exact instNeZeroNatHAdd_1
  }
  rw [← child_map_applied SC v1]
  rw [← child_map_applied SC v2]
  rwa [h1]
  exact hn1
}

lemma child_map_surj_on {hn1 : n1 + 1 = SC.n} w
    (h1 : ∀ j, j.1 + 1 = SC.n → w j = SC.p)
    : ∃ v, @child_map SC n1 v = w := by {
  have h0 : NeZero SC.n := by {
    rw [← hn1]
    exact instNeZeroNatHAdd_1
  }
  let v2 : Fin n1 → Fin (SC.p +1) := fun i ↦ w (Fin.ofNat _ i.1)
  use v2
  apply funext
  intro i
  unfold child_map
  cases n1
  {
    simp only
    have h2 := h1 0
    simp only [Fin.val_zero, zero_add] at h2 hn1
    have h3 : i = 0 := by {
      have h4 := i.2
      simp only [← hn1] at h4
      ext
      simp only [Fin.val_zero]
      exact Nat.lt_one_iff.mp h4
    }
    rw [h3]
    exact Fin.eq_of_val_eq (id (Eq.symm (h2 hn1)))
  }
  {
    rename_i n2
    have h2 := h1 i
    by_cases h3 : i.1 +1 = SC.n
    {
      simp only [h3, ↓reduceIte]
      exact Eq.symm (Fin.eq_of_val_eq (h1 i h3))
    }
    simp only [h3, ↓reduceIte, Nat.succ_eq_add_one]
    unfold v2
    congr
    simp only [Fin.ofNat_eq_cast]
    rw [Fin.val_cast_of_lt]
    exact Fin.cast_val_eq_self i
    have h4 := i.2
    simp only [← hn1] at h3 h4
    omega
  }
}

def child_cube {hn1 : n1 + 1 = SC.n}: SpernerCube where
  n := n1
  p := SC.p
  RL := fun v ↦ SC.RL (child_map SC v)
  rl_proper := by {
    intro v
    have h0 : NeZero SC.n := by {
      rw [← hn1]
      exact instNeZeroNatHAdd_1
    }
    have h1 := child_map_last SC v
    have h2 := SC.rl_proper (child_map SC v)
    apply And.intro
    {
      have h3 := (h2.2 (Fin.ofNat _ n1)).2
      have h4 : n1 < SC.n := by omega
      simp only [Fin.ofNat_eq_cast] at h3
      rw [Fin.val_cast_of_lt h4] at h3
      apply h3
      apply child_map_last
      rw [Fin.val_cast_of_lt h4]
      exact hn1
    }
    intro i
    have h3 := h2.2 (Fin.ofNat _ i.1)
    rw [child_map_applied] at h3
    have h4 : (Fin.ofNat SC.n i.1).1 = i.1 := by {
      apply Fin.val_cast_of_lt
      omega
    }
    rwa [h4] at h3
    exact hn1
  }


end induction_step


lemma induction_start (SC : SpernerCube) (h0 : 0 = SC.n)
    : Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  use 0
  simp only [mul_zero, zero_add]
  rw [←Fintype.existsUnique_iff_card_one]
  let b : SC.G := fun _ ↦ 0
  let a : Fin (SC.n + 1) → SC.G := fun _ ↦ b
  use a
  simp only
  have h1 (x : Fin (SC.n+1)) : x = 0 := by {
    ext
    simp only [Fin.val_zero]
    rw [← Nat.lt_one_iff]
    apply Fin.val_lt_of_le x
    rw [←h0]
  }
  have hf (j : Fin SC.n) : False := by {
    apply Fin.elim0
    rwa [h0]
  }
  apply And.intro
  apply And.intro
  apply And.intro
  {
    intro x1 x2 _
    rw [h1 x1, h1 x2]
  }
  {
    intro i hi j
    exact False.elim ( hf j )
  }
  {
    ext i
    simp only [← h0]
    simp only [Set.mem_range, nonpos_iff_eq_zero, Set.ofPred_eq_eq_singleton, Set.mem_singleton_iff]
    have h3 : ∀ c, SC.RL (a c) = 0 := by {
      intro c
      have h2 := (SC.rl_proper (a c)).1
      simp only [← h0] at h2
      omega
    }
    apply Iff.intro
    {
      intro h2
      cases h2
      rename_i c hc
      rw [h3 c] at hc
      exact (Eq.symm hc)
    }
    {
      intro hi0
      use 0
      rw [hi0]
      exact h3 0
    }
  }
  {
    intro a2 h2
    ext i
    apply funext
    intro j
    exact False.elim ( hf j )
  }
}

theorem strong_cubical_sperner (k: ℕ ) : ∀ (SC : SpernerCube), k = SC.n →
    Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  induction' k with k hind
  {
    intro SC hk
    exact induction_start SC hk
  }
  {
    intro SC1 hk1
    apply @odd_of_boundary_faces SC1 k hk1
    let SC2 := @child_cube SC1 k hk1
    have hnz : NeZero SC1.n := by {
      rw [← hk1]
      exact instNeZeroNatHAdd_1
    }
    have h2 := hind SC2 rfl
    apply Eq.mpr _ h2
    apply congrArg
    let f1 : SC2.G → SC1.G := child_map SC1
    let f2 : (Fin (k+1)→ SC2.G) → (Fin (k+1)→ SC1.G) := fun a ↦ fun b ↦ f1 (a b)
    have hf1inj : Function.Injective f1 := by {
      apply child_map_inj SC1
      rw [← hk1]
      rfl
    }
    symm
    have hcomp I : complete_boundary_face SC1 (f2 I) ↔ complete_simplex SC2 SC2.n I := by {
      unfold complete_boundary_face complete_simplex
      have h_last j k: j.1 + 1 = SC1.n → f2 I k j = SC1.p := by {
        apply child_map_last
      }
      have h_bf : simplex SC1 k (f2 I) ↔ is_boundary_face SC1 (f2 I) ∧ simplex SC1 k (f2 I):= by {
        simp only [iff_and_self]
        intro hs
        apply @case_B_boundary SC1 k hk1
        exact hs
        use (Fin.ofNat _ k)
        intro i
        ext
        apply h_last
        simp [← hk1]
      }
      rw [← and_assoc, ←h_bf]
      have h3 : SC2.n = k := rfl
      apply and_congr
      apply and_congr
      {
        apply Iff.intro
        {
          intro h4 i1 i2 h5
          exact h4 (congrArg f1 h5)
        }
        {
          intro h4 i1 i2 h5
          apply h4
          apply hf1inj h5
        }
      }
      {
        simp only [h3]
        apply forall₂_congr
        intro i hi1
        apply Iff.intro
        {
          intro h4 j
          have h6 k : (f2 I k (Fin.ofNat _ j.1)) = (I k j) := by {
            unfold f2
            apply child_map_applied
            rw [← hk1]
            rfl
          }
          erw [← h6, ← h6, ← h6, ← h6]
          exact h4 (Fin.ofNat _ j.1)
        }
        {
          intro h4 j
          by_cases h5 : j.1 + 1 = SC1.n
          {
            rw [h_last, h_last, h_last, h_last]
            simp only [le_refl, le_add_iff_nonneg_right, zero_le,
              and_self]
            repeat' exact h5
          }
          {
            have h7 : j.1 < SC2.n := by {
              rw [h3]
              have h6 := j.2
              simp only [← hk1] at h5 h6
              omega
            }
            have hn02 : NeZero SC2.n := by {
              exact NeZero.of_gt hi1
            }
            let j2 : Fin SC2.n := (Fin.ofNat _ j.1)
            have h8 : j = (Fin.ofNat _ j2.1) := by {
              unfold j2
              simp only [Fin.ofNat_eq_cast,]
              rw [Fin.val_cast_of_lt]
              exact Eq.symm (Fin.cast_val_eq_self j)
              exact h7
            }
            have h6 k : (f2 I k j) = (I k j2) := by {
              unfold f2
              rw [h8]
              apply child_map_applied
              exact hk1
            }
            rw [h6, h6, h6, h6]
            exact h4 j2
          }
        }
      }
      exact Eq.congr_right rfl
    }
    apply Finset.card_nbij f2
    {
      classical
      intro I hI
      have hI' : complete_simplex SC2 SC2.n I := (Finset_mem_filter_any.mp (Finset.mem_coe.mp hI)).2
      exact Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcomp I).mpr hI'⟩)
    }
    {
      intro I1 h41 I2 h42 h5
      ext i
      apply hf1inj
      exact congrFun h5 i
    }
    {
      classical
      simp only [Finset.coe_filter, Finset.mem_univ, true_and]
      intro J
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      intro h3
      have h4 : ∃ I, f2 I = J := by {
        suffices h6 : ∀ i, ∃ ii, f1 ii = J i by {
          obtain ⟨I, h5⟩  := axiomOfChoice h6
          use I
          ext i
          exact h5 i
        }
        intro i
        have h5 := @child_map_surj_on SC1 k hk1
        apply h5
        exact @complete_boundary_face_last SC1 k hk1 J h3 i
      }
      obtain ⟨I, h4⟩ := h4
      use I
      simp only [h4, and_true]
      exact Finset.mem_coe.mpr (Finset_mem_filter_any.mpr
        ⟨Finset.mem_univ I, (hcomp I).mp (h4 ▸ h3)⟩)
    }
  }

}

theorem weaker_cubical_sperner SC : ∃ I, complete_simplex SC SC.n I := by {
  have h1 := strong_cubical_sperner SC.n SC rfl
  obtain ⟨k1, hk1⟩ := h1
  have h2 : 0 < 2 * k1 + 1 := by omega
  rw [←hk1, Finset.card_pos] at h2
  obtain ⟨I, hI1⟩ := h2
  use I
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI1
  exact hI1
}
end

-- ==== apply_cubical_sperner
section



open Classical

/-
shows the fixed-point theorem for the unit cube
by applying the cubical sperner's lemma
-/


variable {n : ℕ}

def unit_cube := { v : Fin n → ℝ | 0 ≤ v ∧ v ≤ 1 }

noncomputable def rl_point {f : @unit_cube n → @unit_cube n} (x : @unit_cube n) : ℕ :=
  match (Finset.min { i | (f x).1 i < x.1 i ∨ x.1 i = 1}) with
    | some k => k.1
    | none => n

lemma reduced_label_props_1 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n)
    : @rl_point n f x ≤ n ∧ ∀ k,
    (@rl_point n f x = k.1 → (f x).1 k < x.1 k ∨ x.1 k = 1)
    ∧ ((f x).1 k < x.1 k ∨ x.1 k = 1 → @rl_point n f x ≤ k.1) := by {
  let s : Finset (Fin n) := {i | (f x).1 i < x.1 i ∨ x.1 i = 1}
  let minval := Finset.min s
  let rlp := match minval with
    | some k => k.1
    | none => n
  by_cases he : s = ∅
  {
    have h1 : @rl_point n f x = n := by {
      show rlp = n
      unfold rlp minval
      rw [he]
      simp only [Finset.min_empty]
    }
    rw [h1]
    simp only [le_refl, true_and]
    intro k
    have h2 : n ≠ k.1 := by omega
    simp only [h2, IsEmpty.forall_iff, true_and]
    intro h3
    have h4 : k ∈ s := by {
      unfold s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact h3
    }
    rw [he] at h4
    simp only [Finset.notMem_empty] at h4
  }
  have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
  obtain ⟨m, hm⟩ := Finset.min_of_nonempty hne
  have h1 : @rl_point n f x = m.1 := by {
    show rlp = m.1
    unfold rlp minval
    rw [hm]
  }
  rw [h1]
  simp only [Fin.is_le', Fin.val_fin_le, true_and]
  intro k1
  apply And.intro
  {
    intro h2
    suffices h3 : k1 ∈ s by {
      unfold s at h3
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
      exact h3
    }
    apply Finset.mem_of_min
    rw [hm]
    simp only [WithTop.coe_eq_coe]
    ext
    exact h2
  }
  {
    intro h2
    have h3 : k1 ∈ s := by {
      unfold s
      simp only [Finset.mem_filter, Finset.mem_univ, h2, and_self]
    }
    exact Finset.min_le_of_eq h3 hm
  }
}

lemma reduced_label_props_2 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n)
    : @rl_point n f x ≤ n ∧
    ∀ k, (x.1 k = 0 → @rl_point n f x ≠ k.1) ∧ (x.1 k = 1 → @rl_point n f x ≤ k.1):= by {
  have h1 := reduced_label_props_1 f x
  apply And.intro h1.1
  intro k
  apply And.intro
  {
    intro h2 h3
    have h4 := (h1.2 k).1 h3
    rw [h2] at h4
    simp only [zero_ne_one, or_false] at h4
    contrapose! h4
    exact (f x).2.1 k
  }
  {
    intro h2
    apply (h1.2 k).2
    exact Or.inr h2
  }
}

lemma reduced_label_props_3 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n) (k : Fin n)
    : (@rl_point n f x = k → (f x).1 k ≤ x.1 k) ∧ (@rl_point n f x > k → (f x).1 k ≥ x.1 k) := by {
  have h1 := (reduced_label_props_1 f x).2 k
  apply And.intro
  {
    intro h2
    cases h1.1 h2
    (expose_names; exact le_of_lt h)
    rename_i h3
    rw [h3]
    exact (f x).2.2 k
  }
  {
    contrapose!
    intro h2
    apply h1.2
    exact Or.inl h2
  }
}

noncomputable def discrete_map (p : ℕ ) (v : Fin n → Fin (p+1)) : @unit_cube n :=
  ⟨ fun i ↦ ((v i).1 : ℝ ) / p , by {
    unfold unit_cube
    simp only [Set.mem_ofPred_eq]
    rw [Pi.le_def, Pi.le_def, ←forall_and]
    intro i
    simp only [Pi.zero_apply, Pi.one_apply]
    apply And.intro
    exact div_nonneg (Nat.cast_nonneg' ↑(v i)) (Nat.cast_nonneg' p)
    apply div_le_one_of_le₀ ?_ (Nat.cast_nonneg' p)
    simp only [Nat.cast_le]
    exact Fin.is_le (v i)
  }⟩

noncomputable def sperner_cube_of_function (f : @unit_cube n → @unit_cube n)
  (p : ℕ ) {ppos : 0 < p} : SpernerCube where
  n := n
  p := p
  RL := fun v ↦ @rl_point _ f (discrete_map p v)
  rl_proper := by {
    intro v
    let x := discrete_map p v
    have h1 := reduced_label_props_2 f x
    apply And.intro h1.1
    intro k
    apply And.intro
    {
      intro h2
      apply (h1.2 k).1
      unfold x discrete_map
      simp only [div_eq_zero_iff, Nat.cast_eq_zero, Fin.val_eq_zero_iff]
      exact Or.inl h2
    }
    {
      intro h2
      apply (h1.2 k).2
      unfold x discrete_map
      simp only [h2]
      refine (div_eq_one_iff_eq ?_).mpr rfl
      simp only [ne_eq, Nat.cast_eq_zero]
      omega
    }
  }

lemma dist_discrete_map p (ppos: 0 < p) (v1 v2 : Fin n → Fin (p+1))
    (h1 : ∀ k, (v1 k).1 ≤ (v2 k).1 + 1 ∧ (v2 k).1 ≤ (v1 k).1 + 1) :
    dist (discrete_map p v1) (discrete_map p v2) ≤ 1 / p := by {
  let x1 := (discrete_map p v1).1
  let x2 := (discrete_map p v2).1
  show dist x1 x2 ≤ 1 / p
  refine (dist_pi_le_iff ?_).mpr ?_
  simp only [one_div, inv_nonneg, Nat.cast_nonneg]
  intro k
  have hx1 : x1 k = (v1 k).1 / p := by {rfl}
  have hx2 : x2 k = (v2 k).1 / p := by {rfl}
  rw [hx1, hx2]
  rw [Real.dist_eq, abs_sub_le_iff]
  have h1k := (h1 k).1
  have h2k := (h1 k).2
  apply And.intro
  repeat {
    rw [sub_le_iff_le_add', ← add_div]
    have ppos2 : 0 < (p : ℝ) := Nat.cast_pos'.mpr ppos
    rwa [div_le_div_iff_of_pos_right ppos2, ←Nat.cast_add_one, Nat.cast_le]
  }
}

lemma nearby_points (f : @unit_cube n → @unit_cube n) (p0:ℕ):
    ∃ x0 : @unit_cube n, ∀ k, (f x0).1 k ≥ x0.1 k ∧
    ∃ xk : @unit_cube n, dist x0 xk ≤ 1 / ↑(p0 +1) ∧ (f xk).1 k ≤ xk.1 k := by {
  let p := p0 + 1
  have ppos : 0 < p := by omega
  let SC := @sperner_cube_of_function n f p ppos
  obtain ⟨I, h3⟩ := weaker_cubical_sperner SC
  have h4 j : j ≤ n → ∃ i, SC.RL (I i) = j := by {
    intro h4
    exact h3.2.symm.subset h4
  }
  obtain ⟨i0, hi0⟩ := h4 n (Nat.le_refl n)
  let x0 := discrete_map SC.p (I i0)
  use x0
  intro k
  apply And.intro
  {
    apply (reduced_label_props_3 f x0 k).2
    have h6 : @rl_point _ f x0 = n := by exact hi0
    rw [h6]
    simp only [gt_iff_lt, Fin.is_lt]
  }
  obtain ⟨ik, hik⟩ := h4 k.1 k.is_le'
  let xk := discrete_map SC.p (I ik)
  use xk
  apply And.intro _ $ (reduced_label_props_3 f xk k).1 hik
  unfold x0 xk
  apply dist_discrete_map p ppos
  have h5 := le_add_one_of_simplex SC I h3.1
  intro k
  exact ⟨h5 i0 ik k, h5 ik i0 k⟩
}


theorem fixed_point_unit_cube (f : C(@unit_cube n, @unit_cube n)) : ∃ x, f x = x := by {
  obtain ⟨x0s, hx0⟩ := axiomOfChoice (nearby_points f)
  have hc1 : ∃ xx : @unit_cube n, ∃ (φ:ℕ → ℕ ), StrictMono φ ∧
      Filter.Tendsto (x0s ∘ φ ) Filter.atTop (nhds xx) := by {
    have hc1 : IsCompact (@unit_cube n) := isCompact_Icc
    let x0 : ℕ → Fin n → ℝ := fun i ↦ (x0s i).1
    have h2 : ∀ i, x0 i ∈ unit_cube := fun i ↦ (x0s i).2
    obtain ⟨a, ⟨ha, ⟨φ,h3⟩ ⟩ ⟩ := hc1.isSeqCompact h2
    use ⟨a, ha⟩
    use φ
    exact And.intro h3.1 $ tendsto_subtype_rng.mpr h3.2
  }
  obtain ⟨xxx, ⟨φ, h2⟩ ⟩ := hc1
  let y0 := x0s ∘ φ
  let g : Fin n → @unit_cube n → ℝ := fun k x ↦ x.1 k
  have hc2 k : Continuous (g k) := by {
    exact (continuous_apply k).comp continuous_subtype_val
  }
  have h3 k : xxx.1 k ≤ (f xxx).1 k := by {
    show g k xxx ≤ g k (f xxx)
    have h6 :=  (hc2 k).seqContinuous h2.2
    have h7 := (hc2 k).seqContinuous $ f.2.seqContinuous h2.2
    apply le_of_tendsto_of_tendsto' h6 h7
    exact fun i ↦ (hx0 (φ i) k).1
  }
  have h4 k : (f xxx).1 k ≤ xxx.1 k := by {
    show g k (f xxx) ≤ g k xxx
    have h5 n:= (hx0 (φ n) k).2
    obtain ⟨yk, h6⟩ := axiomOfChoice h5
    have h4 : Filter.Tendsto yk Filter.atTop (nhds xxx) := by {
      apply tendsto_of_tendsto_of_dist h2.2
      have h7 := @tendsto_one_div_add_atTop_nhds_zero_nat ℝ _ _ _ _
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h7 _
      {
        intro i
        apply le_trans (h6 i).1
        simp only [Nat.cast_add, Nat.cast_one, one_div]
        apply inv_anti₀ (Nat.cast_add_one_pos i)
        simp only [add_le_add_iff_right, Nat.cast_le, h2.1.le_apply]
      }
      exact fun _ ↦ dist_nonneg
    }
    have h7 := (hc2 k).seqContinuous h4
    have h8 := (hc2 k).seqContinuous $ f.2.seqContinuous h4
    apply le_of_tendsto_of_tendsto' h8 h7
    exact fun i ↦ (h6 i).2
  }
  use xxx
  ext k
  apply le_antisymm (h4 k) (h3 k)
}

/-- The cubical fixed-point theorem stated with mathlib's `Function.IsFixedPt` vocabulary. -/
theorem fixed_point_unit_cube_isFixedPt (f : C(@unit_cube n, @unit_cube n)) :
    ∃ x, Function.IsFixedPt f x := by
  simpa [Function.IsFixedPt] using fixed_point_unit_cube f
end

end FourSeats

/-! ## How one insertion changes Newton’s inequalities -/

namespace FourSeats
noncomputable section
open Finset

def Nw (d k a b c : ℝ) := (d-k+1)*a*c ≤ (d-k)*b^2

lemma Nw.mono {d D k a b c : ℝ} (h : Nw d k a b c) (hd : k ≤ d) (hD : d ≤ D) :
    Nw D k a b c := by
  unfold Nw at *
  have h' : a*c ≤ b^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < d-k+1 by linarith)
    linarith [sq_nonneg b]
  nlinarith [mul_nonneg (sub_nonneg.mpr hD) (sub_nonneg.mpr h')]

def grow (d x : ℝ) := d+1-(1-(d+1)*x)^2

set_option maxHeartbeats 1200000 in
lemma growth {d k x y : ℝ} (hk : 1 ≤ k) (hdk : k ≤ d)
    (_hy : 0 ≤ y) (hx : 0 ≤ x) (hx1 : (d+1)*x ≤ 1)
    (hxy : y ≤ x ∨ (d+1)*x = 1) :
    (d-k+(2:ℝ)-(1-(d+1)*x)^2) *
      (d-k+(d+1)*y)*(d-k+2-(d+1)*y) ≤
    (d-k+1-(1-(d+1)*x)^2)*(d-k+1)*(d-k+2) := by
  let q := (1-(d+1)*x)^2
  have hq : q ≤ 1 := by
    have h := mul_nonneg (show 0 ≤ d+1 by linarith) hx
    dsimp [q]; nlinarith [mul_nonneg h (sub_nonneg.mpr hx1)]
  have hqq : q ≤ (1-(d+1)*y)^2 := by
    rcases hxy with h | h
    · exact pow_le_pow_left₀ (by linarith) (by nlinarith) _
    · simp [q,h, sq_nonneg]
  have h0 : 0 ≤ d-k+2-q := by linarith
  have h1 := mul_le_mul_of_nonneg_left hqq h0
  have h2 := mul_nonneg (show 0 ≤ q from sq_nonneg _) (sub_nonneg.mpr hq)
  change (d-k+2-q)*_ * _ ≤ (d-k+1-q)*_ * _
  linarith only [h1,h2]

set_option maxHeartbeats 1500000 in
lemma newton_step {d k x a b c l w : ℝ}
    (hk : 1 ≤ k) (hdk : k ≤ d) (hx : 0 ≤ x) (hx1 : (d+1)*x ≤ 1)
    (ha : 0 < a) (hb : 0 < b) (_hc : 0 ≤ c) (hl : 0 ≤ l) (hw : 0 ≤ w)
    (hn : Nw d k a b c)
    (hp : k = 1 ∨ Nw d (k-1) l a b)
    (hs : (d+1)*x = 1 ∨ (k=1 ∧ w*a ≤ x*(b+k*w*a)) ∨
      (8 ≤ d ∧ 2 ≤ k ∧ k ≤ 3 ∧ (d-k+2)*w*l ≤ (d-k+1)*x*(a+(k-1)*w*l))) :
    Nw (grow d x) k (a+(k-1)*w*l) (b+k*w*a) (c+(k+1)*w*b) := by
  let B := b+k*w*a
  let A := a+(k-1)*w*l
  let C := c+(k+1)*w*b
  let G := d-k+1
  have hG : 1 ≤ G := by dsimp [G]; linarith
  have hk0 : 0 ≤ k := by linarith
  have hB : 0 < B := by unfold B; positivity
  have hA : 0 < A := by unfold A; have : 0 ≤ k-1 := (by linarith); positivity
  let y := w*a/B
  have hy : 0 ≤ y := by unfold y; positivity
  have hyB : y*B = w*a := div_mul_cancel₀ _ hB.ne'
  have hbB : b = (1-k*y)*B := by rw [sub_mul, one_mul,mul_assoc,hyB]; unfold B; ring
  have hC : G*a*C ≤ (G-1+(d+1)*y)*B*b := by
    have hn : G*a*c ≤ (G-1)*b^2 := by unfold Nw at hn; unfold G; linarith
    unfold C
    have he : (G-1+(d+1)*y)*B = (G-1)*b+G*(k+1)*w*a := by
      rw [add_mul, mul_assoc (d+1), hyB]
      dsimp [B,G]; ring
    rw [he]; linarith only [hn]
  have hD : 0 < grow d x-k+1 := by
    have : 0 ≤ (d+1)*x := mul_nonneg (by linarith) hx
    unfold grow
    nlinarith [mul_nonneg this (sub_nonneg.mpr hx1)]
  suffices ht : (grow d x-k+1)*(G-1+(d+1)*y)*b*A ≤
      (grow d x-k)*G*B*a by
    change (grow d x-k+1)*A*C ≤ (grow d x-k)*B^2
    apply le_of_mul_le_mul_left _ (show 0 < G*a by have : 0 < G := (by linarith); positivity)
    linarith only [mul_le_mul_of_nonneg_left hC (mul_nonneg hD.le hA.le),
      mul_le_mul_of_nonneg_right ht hB.le]
  have hg (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ x ∨ (d+1)*x = 1) :
      (grow d x-k+1)*(G-1+(d+1)*z)*(G+1-(d+1)*z) ≤ (grow d x-k)*G*(G+1) := by
    convert growth hk hdk hz hx hx1 hz' using 1 <;> unfold G grow <;> ring
  have hh (z : ℝ) (hz : 0 ≤ z) : 0 ≤ G-1+(d+1)*z :=
    add_nonneg (by linarith) (mul_nonneg (by linarith) hz)
  by_cases h : y ≤ x ∨ (d+1)*x = 1
  · have hp' : (G+1)*b*A ≤ (G+1-(d+1)*y)*B*a := by
      have he : (G+1-(d+1)*y)*B = (G+1)*b+(k-1)*G*w*a := by
        rw [sub_mul, mul_assoc (d+1), hyB]; dsimp [B,G]; ring
      rw [he]; unfold A
      rcases hp with h1 | h1
      · rw [h1]; ring_nf; exact le_rfl
      · have h2 : (G+1)*l*b ≤ G*a^2 := by unfold Nw at h1; unfold G; linarith
        linarith only [mul_le_mul_of_nonneg_left h2 (mul_nonneg (show 0 ≤ k-1 by linarith) hw)]
    apply le_of_mul_le_mul_left _ (show 0 < G+1 by linarith)
    linarith only [mul_le_mul_of_nonneg_left hp' (mul_nonneg hD.le (hh y hy)),
      mul_le_mul_of_nonneg_right (hg y hy h) (mul_nonneg hB.le ha.le)]
  push Not at h
  rcases hs with e | ⟨_,e⟩ | ⟨hd,hk2,hk3,hs⟩
  · exact (h.2 e).elim
  · exact (not_le.mpr h.1 ((div_le_iff₀ hB).mpr e)).elim
  have h1 : (G+1-(k-1)*G*x)*A ≤ (G+1)*a := by
    have hh1 : (G+1)*w*l ≤ G*x*A := by unfold A G; linarith only [hs]
    have he : (G+1)*A = (G+1)*a+(k-1)*((G+1)*w*l) := by unfold A; ring
    linarith only [he, mul_le_mul_of_nonneg_left hh1 (show 0 ≤ k-1 by linarith)]
  have h2 : (G-1+(d+1)*y)*(1-k*y) ≤ (G-1+(d+1)*x)*(1-k*x) := by
    have he : d+1 ≤ k*(G-1) := by unfold G; nlinarith
    nlinarith only [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr h.1.le),
      mul_nonneg (show 0 ≤ k*(d+1) by positivity) (sub_nonneg.mpr (pow_le_pow_left₀ hx h.1.le 2))]
  let K := G+1-(k-1)*G*x
  have h3 : (G+1)^2*(1-k*x) ≤ (G+1-(d+1)*x)*K := by
    have he : (G+1-(d+1)*x)*K - (G+1)^2*(1-k*x) =
        (k-1)*G*x*((d+1)*x) := by unfold K G; ring
    have : 0 ≤ k-1 := by linarith
    have : 0 ≤ G := by linarith
    have : 0 ≤ d := by linarith
    apply sub_nonneg.mp
    rw [he]; positivity
  have hK : 0 < K := by
    have : (k-1)*x ≤ 1 := by nlinarith
    unfold K; nlinarith
  have h4 : (G+1)*(1-k*x)*A ≤ (G+1-(d+1)*x)*a := by
    apply le_of_mul_le_mul_left _ (show 0 < K*(G+1) by nlinarith)
    linarith only [mul_le_mul_of_nonneg_right h3 (mul_nonneg hK.le hA.le),
      mul_le_mul_of_nonneg_left h1 (show 0 ≤ K*(G+1-(d+1)*x) from mul_nonneg hK.le (by linarith))]
  apply le_of_mul_le_mul_left _ (show 0 < G+1 by linarith)
  rw [hbB]
  have h5 := mul_le_mul_of_nonneg_right h2
    (show 0 ≤ (G+1)*(grow d x-k+1)*B*A from by have : 0 < G := (by linarith); positivity)
  linarith only [h5, mul_le_mul_of_nonneg_left h4
    (mul_nonneg (mul_nonneg hD.le (hh x hx)) hB.le),
    mul_le_mul_of_nonneg_right (hg x hx (.inl le_rfl)) (mul_nonneg hB.le ha.le)]

end
end FourSeats

/-! ## Elementary symmetric sums multiplied by the factorial of their degree -/

namespace FourSeats
noncomputable section
open Finset
variable {m : ℕ}

structure V where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def addW (A : V) (w : ℝ) : V :=
  ⟨A.a+w,A.b+2*w*A.a,A.c+3*w*A.b,A.d+4*w*A.c⟩

def E (w : Fin m → ℝ) (s : Finset (Fin m)) (k : ℕ) :=
  ∑ t ∈ s.powersetCard k, ∏ i ∈ t, w i

def vec (w : Fin m → ℝ) (s : Finset (Fin m)) : V :=
  ⟨E w s 1, 2*E w s 2, 6*E w s 3, 24*E w s 4⟩

lemma E_insert (w : Fin m → ℝ) {s : Finset (Fin m)} {i} (hi : i ∉ s) (k : ℕ) :
    E w (insert i s) (k+1) = E w s (k+1) + w i * E w s k := by
  have H (t) (ht : t ∈ s.powersetCard k) : i ∉ t := fun h => hi ((mem_powersetCard.mp ht).1 h)
  have hd : Disjoint (s.powersetCard (k+1)) ((s.powersetCard k).image (insert i)) := by
    rw [disjoint_left]
    intro a ha h
    obtain ⟨t,_,rfl⟩ := mem_image.mp h
    exact hi ((mem_powersetCard.mp ha).1 (mem_insert_self _ _))
  have hj : Set.InjOn (insert i) (s.powersetCard k : Set (Finset (Fin m))) := by
    intro t ht u hu e
    simpa [H t ht, H u hu] using congrArg (fun r : Finset (Fin m) => r.erase i) e
  unfold E
  rw [powersetCard_succ_insert hi, sum_union hd, sum_image hj, mul_sum]
  congr 1
  exact sum_congr rfl fun t ht => prod_insert (H t ht)

lemma vec_insert (w : Fin m → ℝ) {s : Finset (Fin m)} {i} (hi : i ∉ s) :
    vec w (insert i s) = addW (vec w s) (w i) := by
  have h0 : E w s 0 = 1 := by simp [E]
  simp only [vec, show (4:ℕ)=3+1 from rfl, E_insert w hi 3, E_insert w hi 2,
    E_insert w hi 1, E_insert w hi 0, h0, addW]
  congr 1 <;> ring

lemma E_zero (w : Fin m → ℝ) {s : Finset (Fin m)} {k} (hk : s.card < k) :
    E w s k = 0 := by simp [E,powersetCard_eq_empty.mpr hk]

lemma E_pos {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) {s : Finset (Fin m)} {k} (hk : k ≤ s.card) :
    0 < E w s k :=
  sum_pos (fun _ _ => prod_pos fun i _ => hw i) (powersetCard_nonempty.mpr hk)

@[simp] lemma vec_empty (w : Fin m → ℝ) : vec w ∅ = ⟨0,0,0,0⟩ := by
  have h (k : ℕ) (hk : 0 < k) : E w ∅ k = 0 := E_zero w (by simpa using hk)
  simp [vec,h 1 (by decide),h 2 (by decide),h 3 (by decide),h 4 (by decide)]

structure Pos (A : V) : Prop where
  a : 0 ≤ A.a
  b : 0 ≤ A.b
  c : 0 ≤ A.c
  d : 0 ≤ A.d

lemma vec_pos {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) (s : Finset (Fin m)) : Pos (vec w s) := by
  have h (k) : 0 ≤ E w s k :=
    sum_nonneg fun t _ => prod_nonneg fun i _ => (hw i).le
  exact ⟨h _, mul_nonneg (by norm_num) (h _), mul_nonneg (by norm_num) (h _),
    mul_nonneg (by norm_num) (h _)⟩

structure Bound (A : V) (d e : ℝ) : Prop where
  one : Nw d 1 1 A.a A.b
  two : Nw d 2 A.a A.b A.c
  three : Nw e 3 A.b A.c A.d

lemma Bound.weaken {A : V} {d e D F : ℝ} (h : Bound A d e)
    (hd : 2 ≤ d) (he : 3 ≤ e) (hD : d ≤ D) (hF : e ≤ F) :
    Bound A D F :=
  ⟨h.one.mono (by linarith) hD, h.two.mono hd hD, h.three.mono he hF⟩

lemma newton {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) (s : Finset (Fin m)) :
    Bound (vec w s) s.card s.card := by
  induction s using Finset.induction_on with
  | empty =>
    rw [vec_empty]
    constructor <;> norm_num [Nw]
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    let d : ℝ := s.card
    let A := vec w s
    have hp := vec_pos hw s
    have hx : 0 ≤ 1/(d+1) := by unfold d; positivity
    have hx1 : (d+1)*(1/(d+1))=1 := by
      have : 0 < d+1 := by unfold d; positivity
      field_simp
    have gg : grow d (1/(d+1)) = d+1 := by rw [grow,hx1]; ring
    have h0 : 0 ≤ d := by unfold d; positivity
    have ha (h : 1 ≤ s.card) : 0 < A.a := E_pos hw h
    have hb (h : 2 ≤ s.card) : 0 < A.b := mul_pos (by norm_num) (E_pos hw h)
    have hc (h : 3 ≤ s.card) : 0 < A.c := mul_pos (by norm_num) (E_pos hw h)
    constructor
    · by_cases h : 1 ≤ s.card
      · have hd : 1 ≤ d := by unfold d; exact_mod_cast h
        rw [vec_insert w hi]
        simpa only [gg,addW,A,sub_self,zero_mul,mul_one,one_mul,add_zero,show (1:ℝ)+1=2 by norm_num,show (2:ℝ)-1=1 by norm_num,show (2:ℝ)+1=3 by norm_num,show (3:ℝ)-1=2 by norm_num,show (3:ℝ)+1=4 by norm_num] using newton_step (by norm_num : (1:ℝ) ≤ 1) hd hx hx1.le
          (by norm_num : (0:ℝ)<1) (ha h) hp.b (by norm_num : (0:ℝ) ≤ 0) (hw i).le
          ih.one (.inl rfl) (.inl hx1)
      · have hh : (insert i s).card < 2 := by rw [card_insert_of_notMem hi]; omega
        simp [Nw,vec,E_zero w hh,show s.card = 0 by omega]
    · by_cases h : 2 ≤ s.card
      · have hd : 2 ≤ d := by unfold d; exact_mod_cast h
        rw [vec_insert w hi]
        simpa only [gg,addW,A,sub_self,zero_mul,mul_one,one_mul,add_zero,show (1:ℝ)+1=2 by norm_num,show (2:ℝ)-1=1 by norm_num,show (2:ℝ)+1=3 by norm_num,show (3:ℝ)-1=2 by norm_num,show (3:ℝ)+1=4 by norm_num] using newton_step (by norm_num : (1:ℝ) ≤ 2) hd hx hx1.le
          (ha (by omega)) (hb h) hp.c (by norm_num : (0:ℝ) ≤ 1) (hw i).le
          ih.two (.inr (by convert ih.one using 1; norm_num)) (.inl hx1)
      · have hh : (insert i s).card < 3 := by rw [card_insert_of_notMem hi]; omega
        by_cases h' : s.card = 0
        · have h2 : (insert i s).card < 2 := by rw [card_insert_of_notMem hi,h']; decide
          simp [Nw,vec,E_zero w hh,E_zero w h2]
        · simp [Nw,vec,E_zero w hh,show s.card = 1 by omega]; norm_num
    · by_cases h : 3 ≤ s.card
      · have hd : 3 ≤ d := by unfold d; exact_mod_cast h
        rw [vec_insert w hi]
        simpa only [gg,addW,A,sub_self,zero_mul,mul_one,one_mul,add_zero,show (1:ℝ)+1=2 by norm_num,show (2:ℝ)-1=1 by norm_num,show (2:ℝ)+1=3 by norm_num,show (3:ℝ)-1=2 by norm_num,show (3:ℝ)+1=4 by norm_num] using newton_step
          (by norm_num : (1:ℝ) ≤ 3) hd hx hx1.le
          (hb (by omega)) (hc h) hp.d hp.a (hw i).le
          ih.three (.inr (by convert ih.two using 1; norm_num)) (.inl hx1)
      · have hh : (insert i s).card < 4 := by rw [card_insert_of_notMem hi]; omega
        by_cases h' : s.card < 2
        · have h2 : (insert i s).card < 3 := by rw [card_insert_of_notMem hi]; omega
          simp [Nw,vec,E_zero w hh,E_zero w h2]
        · simp [Nw,vec,E_zero w hh,show s.card = 2 by omega]; norm_num

end
end FourSeats

/-! ## Total mass and inclusion mass on either side of a cut -/

namespace FourSeats
noncomputable section
open Finset
variable {m : ℕ}

def tot (A B : V) := A.d+4*A.c*B.a+6*A.b*B.b+4*A.a*B.c+B.d
def mom (A B : V) := A.d+3*A.c*B.a+3*A.b*B.b+A.a*B.c
def diff (A B : V) (w : ℝ) := w*(A.c+3*A.b*B.a+3*A.a*B.b+B.c)

lemma tot_swap (A B : V) : tot A B = tot B A := by unfold tot; ring
lemma mom_swap (A B : V) : mom A B + mom B A = tot A B := by unfold tot mom; ring

def remW (w : Fin m → ℝ) (i : Fin m) := w i * (vec w (univ.erase i)).c
def weight (w : Fin m → ℝ) (s : Finset (Fin m)) := ∑ i ∈ s, remW w i
def Z (w : Fin m → ℝ) := (vec w univ).d

lemma triple (w : Fin m → ℝ) (s t : Finset (Fin m)) (h : Disjoint s t) :
    (vec w (s ∪ t)).c = (vec w s).c + 3*(vec w s).b*(vec w t).a +
       3*(vec w s).a*(vec w t).b + (vec w t).c := by
  induction s using Finset.induction_on generalizing t with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨hit,hst⟩ := disjoint_insert_left.mp h
    have hz := ih (insert i t) (disjoint_insert_right.mpr ⟨hi,hst⟩)
    rw [show insert i s ∪ t = s ∪ insert i t by ext; simp, hz,
      vec_insert w hi,vec_insert w hit]
    simp only [addW]; ring

lemma split (w : Fin m → ℝ) (s : Finset (Fin m)) :
    Z w = tot (vec w s) (vec w sᶜ) ∧ weight w s = mom (vec w s) (vec w sᶜ) := by
  induction s using Finset.induction_on with
  | empty => simp [Z,weight,tot,mom]
  | @insert i s hi ih =>
    let t := (insert i s)ᶜ
    have ht : i ∉ t := by simp [t]
    have e : sᶜ = insert i t := by
      ext a; by_cases h : a = i <;> simp [h,hi,t]
    have hst : Disjoint s t := disjoint_left.mpr fun a ha => by simp [t,ha]
    have hU : univ.erase i = s ∪ t := by
      ext a; by_cases h : a = i <;> simp [h,hi,t]; tauto
    rw [e,vec_insert w ht] at ih
    have ee : weight w (insert i s) = remW w i + weight w s := sum_insert hi
    rw [vec_insert w hi,ee,ih.1,ih.2,remW,hU,triple w s t hst]
    change tot (vec w s) (addW (vec w t) (w i)) = tot (addW (vec w s) (w i)) (vec w t) ∧
      _ = mom (addW (vec w s) (w i)) (vec w t)
    constructor <;> simp only [tot,mom,addW] <;> ring

lemma weight_full (w : Fin m → ℝ) : weight w univ = Z w := by
  rw [(split w univ).2]
  simp [mom,Z]

lemma rem_nonneg {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) (i : Fin m) : 0 ≤ remW w i :=
  mul_nonneg (hw i).le (vec_pos hw _).c

lemma rem_inc (w : Fin m → ℝ) (i : Fin m) :
    4*remW w i = Z w - (vec w (univ.erase i)).d := by
  have eq := vec_insert w (notMem_erase i univ)
  rw [insert_erase (mem_univ _)] at eq
  unfold remW Z
  rw [eq]; unfold addW; dsimp; ring

lemma continuity_E (s : Finset (Fin m)) (k : ℕ) : Continuous (fun w => E w s k) := by
  unfold E; fun_prop

lemma continuous_rem (i : Fin m) : Continuous (fun w => remW w i) := by
  simp only [remW,vec]; exact (continuous_apply i).mul (continuous_const.mul (continuity_E _ _))

end
end FourSeats

/-! ## Balancing response and inclusion masses on a truncated cube -/

namespace FourSeats
noncomputable section
open Finset
variable {m : ℕ}

def mass (w : Fin m → ℝ) (s : Finset (Fin m)) := 24 * ∏ i ∈ s, w i
def fam (m : ℕ) := (univ : Finset (Fin m)).powersetCard 4
def rsp (g : Finset (Fin m) → Fin m) (w : Fin m → ℝ) (i : Fin m) :=
  ∑ s ∈ fam m, if g s = i then mass w s else 0

lemma mass_sum (w : Fin m → ℝ) (t : Finset (Fin m)) :
    (∑ s ∈ t.powersetCard 4, mass w s) = (vec w t).d := by
  simp only [vec,mass,E,mul_sum]

lemma rsp_sum (g : Finset (Fin m) → Fin m) (w : Fin m → ℝ) :
    ∑ i, rsp g w i = Z w := by
  unfold rsp
  rw [sum_comm]
  simpa [fam,Z] using mass_sum w univ

lemma rsp_le {g : Finset (Fin m) → Fin m} (hg : ∀ s ∈ fam m, g s ∉ s)
    {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) (i) :
    rsp g w i ≤ (vec w (univ.erase i)).d := by
  rw [rsp, ← sum_filter, ← mass_sum]
  apply sum_le_sum_of_subset_of_nonneg
  · intro s hs0
    obtain ⟨hs,hi⟩ := mem_filter.mp hs0
    subst i
    exact mem_powersetCard.mpr ⟨fun j hj => mem_erase.mpr
      ⟨by rintro rfl; exact hg s hs hj,mem_univ _⟩,(mem_powersetCard.mp hs).2⟩
  · exact fun s _ _ => mul_nonneg (by norm_num) (prod_nonneg fun i _ => (hw i).le)

lemma large {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) {s : Finset (Fin m)}
    (hs : 4 ≤ s.card) (h : (vec w s).c ≤ (vec w s).d) : 1 ≤ (vec w s).d := by
  have h1 : 0 < (vec w s).a := E_pos hw (by omega)
  have h2 : 0 < (vec w s).b := mul_pos (by norm_num) (E_pos hw (by omega))
  have h3 : 0 < (vec w s).c := mul_pos (by norm_num) (E_pos hw (by omega))
  have hd : (4 : ℝ) ≤ s.card := by exact_mod_cast hs
  have hh {k a b c : ℝ} (h : Nw s.card k a b c) (hk : k ≤ 3) :
      a*c ≤ b^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < (s.card:ℝ)-k+1 by linarith)
    unfold Nw at h; linarith [sq_nonneg b]
  have hn := newton hw s
  have hbc : (vec w s).b ≤ (vec w s).c := by
    apply le_of_mul_le_mul_right _ h3
    nlinarith only [hh hn.three le_rfl,mul_le_mul_of_nonneg_left h h2.le]
  have hab : (vec w s).a ≤ (vec w s).b := by
    apply le_of_mul_le_mul_right _ h2
    nlinarith only [hh hn.two (by norm_num),mul_le_mul_of_nonneg_left hbc h1.le]
  have ha : 1 ≤ (vec w s).a := by
    apply le_of_mul_le_mul_right _ h1
    nlinarith only [hh hn.one (by norm_num),hab]
  exact ha.trans (hab.trans (hbc.trans h))

lemma lottery (hm : 4 < m) (hm' : m ≤ 32)
    {g : Finset (Fin m) → Fin m} (hg : ∀ s ∈ fam m, g s ∉ s) :
    ∃ w : Fin m → ℝ, (∀ i, 0 < w i) ∧
      ∀ i, remW w i ≤ rsp g w i + Z w / 1000000000 := by
  let ε : ℝ := 1/10000000000000000
  let W (x : @unit_cube m) (i : Fin m) := ε+(1-ε)*x.val i
  let H (x : @unit_cube m) (i : Fin m) :=
    x.val i + rsp g (W x) i - remW (W x) i
  let F : C(@unit_cube m,@unit_cube m) :=
    ⟨fun x => ⟨fun i => max 0 (min 1 (H x i)), fun i => le_max_left _ _,
      fun i => max_le zero_le_one (min_le_left _ _)⟩, by
      have cw : Continuous W := by
        apply continuous_pi
        intro i
        exact continuous_const.add (continuous_const.mul ((continuous_apply i).comp continuous_subtype_val))
      have cr (i : Fin m) : Continuous (fun x => rsp g (W x) i) := by
        unfold rsp
        apply continuous_finsetSum
        intro s _
        by_cases hi : g s = i <;> simp only [hi, if_true, if_false, mass] <;> fun_prop
      apply Continuous.subtype_mk
      apply continuous_pi
      intro i
      exact continuous_const.max (continuous_const.min
        ((((continuous_apply i).comp continuous_subtype_val).add (cr i)).sub
          ((continuous_rem i).comp cw)))⟩
  obtain ⟨x,hx⟩ := fixed_point_unit_cube F
  have eq (i) : max 0 (min 1 (H x i)) = x.val i :=
    congrArg (fun y : @unit_cube m => y.val i) hx
  have hp (i) : 0 < W x i := by
    have h : 0 ≤ x.val i := x.property.1 i
    unfold W ε; linarith
  have hu (i) : W x i ≤ 1 := by
    have h : x.val i ≤ 1 := x.property.2 i
    unfold W ε; linarith
  have hz : 0 ≤ Z (W x) := (vec_pos hp univ).d
  have hl (i) : 0 ≤ rsp g (W x) i := by
    apply sum_nonneg
    intro s _
    split
    · exact mul_nonneg (by norm_num) (prod_nonneg fun j _ => (hp j).le)
    · exact le_rfl
  refine ⟨W x,hp,fun i => ?_⟩
  by_cases h : remW (W x) i ≤ rsp g (W x) i
  · linarith
  have hi : x.val i = 0 := by
    have h' : min 1 (H x i) < x.val i := lt_of_le_of_lt (min_le_right _ _) (by unfold H; linarith)
    have he := eq i
    rcases max_choice 0 (min 1 (H x i)) with e|e <;> linarith
  have hex : ∃ j, remW (W x) j < rsp g (W x) j := by
    by_contra! hh
    have hsum := sum_lt_sum (s := univ) (fun j _ => hh j) ⟨i,mem_univ i,lt_of_not_ge h⟩
    rw [rsp_sum] at hsum
    exact (weight_full (W x)).not_gt hsum
  obtain ⟨j,hj⟩ := hex
  have hj1 : x.val j = 1 := by
    have h' : x.val j < H x j := by unfold H; linarith
    have he := eq j
    by_contra hn
    have hq : x.val j < 1 := lt_of_le_of_ne (x.property.2 j) hn
    exact (lt_irrefl _) ((lt_min hq h').trans_le ((le_max_right _ _).trans he.le))
  have hwj : W x j = 1 := by unfold W; rw [hj1]; ring
  have hjc := hj.le.trans (rsp_le hg hp j)
  rw [remW,hwj,one_mul] at hjc
  have hjs : 4 ≤ (univ.erase j).card := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]; omega
  have hn := large hp hjs hjc
  have hz1 : 1 ≤ Z (W x) := by linarith [rem_inc (W x) j,rem_nonneg hp j]
  have hc : (vec (W x) (univ.erase i)).c ≤ 6*32768 := by
    have hcard : ((univ.erase i).powersetCard 3).card ≤ 32768 := by
      rw [card_powersetCard]
      have hle : (univ.erase i).card ≤ 32 := by
        rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]; omega
      exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hle 3)
    have ht : E (W x) (univ.erase i) 3 ≤ 32768 := by
      apply le_trans (sum_le_sum (g := fun _ => (1:ℝ)) (fun t _ =>
        prod_le_one (fun a _ => (hp a).le) (fun a _ => hu a)))
      simpa using (show (((univ.erase i).powersetCard 3).card : ℝ) ≤ 32768 by exact_mod_cast hcard)
    exact mul_le_mul_of_nonneg_left ht (by norm_num)
  have hwi : W x i = ε := by simp [W,hi]
  rw [remW,hwi]
  unfold ε
  linarith [hl i]

end
end FourSeats

/-! ## Controlling the first three Newton inequalities from a single inclusion mass -/

namespace FourSeats
noncomputable section

lemma chain_y {k d a b c w z : ℝ} (h : Nw d k a b c)
    (hd : k < d) (_hk : 1 ≤ k) (ha : 0 < a) (hb : 0 < b)
    (hz : 0 ≤ z) (hzd : (d+1)*z ≤ 1)
    (h0 : z * (b+k*w*a) < w*a) :
    z*(c+(k+1)*w*b) < w*b := by
  let G := d-k+1
  have hG : 1 ≤ G := by unfold G; linarith
  have he : (G-1)*(1-k*z) ≤ (1-(k+1)*z)*G := by unfold G; linarith
  have e : G*a*c ≤ (G-1)*b^2 := by unfold Nw at h; unfold G; linarith
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ G*a*(1-k*z) from
    mul_nonneg (mul_nonneg (by linarith) ha.le) (by nlinarith))
  have hq : (k+1)*z < 1 := by nlinarith
  linarith only [mul_lt_mul_of_pos_right h0 (show 0 < G*(1-(k+1)*z)*b from
    mul_pos (mul_pos (by linarith) (by linarith)) hb),
    mul_le_mul_of_nonneg_right he (mul_nonneg hz (sq_nonneg b)),
    mul_le_mul_of_nonneg_left e (mul_nonneg hz (show 0 ≤ 1-k*z by linarith))]

structure Good (A : V) : Prop extends Pos A where
  a0 : 0 < A.a
  b0 : 0 < A.b
  c0 : 0 < A.c

lemma small_y {A B : V} {w d e z : ℝ} (ha : Good A) (hb : Pos B)
    (h : Bound A d e) (hd : 8 ≤ d) (he : d ≤ e)
    (hz : 0 ≤ z) (hz1 : (e+1)*z ≤ 1) :
    (diff A B w ≤ z * mom (addW A w) B → w ≤ z*(A.a+w)) ∧
    (3*diff A B w ≤ z * (4*mom (addW A w) B - tot (addW A w) B) →
      w*A.a ≤ z*(A.b+2*w*A.a)) := by
  have hz2 : (d+1)*z ≤ 1 := by nlinarith
  have h23 (h2 : z*(A.b+2*w*A.a) < w*A.a) :
      diff A B w > z*((addW A w).d+3*(addW A w).c*B.a+3*(addW A w).b*B.b)+w*B.c := by
    have h3 := chain_y h.two (by linarith) (by norm_num) ha.a0 ha.b0 hz hz2 h2
    have h4 := chain_y (w := w) h.three (by linarith) (by norm_num) ha.b0 ha.c0 hz hz1
      (by linarith only [h3])
    simp only [diff,addW]
    linarith only [h4,mul_le_mul_of_nonneg_right h3.le hb.a, mul_le_mul_of_nonneg_right h2.le hb.b]
  constructor
  · intro hx
    by_contra! h1
    have h2 := chain_y h.one (by linarith) le_rfl (by norm_num) ha.a0 hz hz2 (by simpa using h1)
    have h3 := h23 (by linarith only [h2])
    simp only [mom,addW] at hx h3
    linarith only [hx,h3,mul_le_mul_of_nonneg_right h1.le hb.c]
  · intro hx
    by_contra! h2
    have h3 := h23 h2
    have hw : 0 ≤ w := by
      by_contra! hw
      have hh : w*A.a*(1-2*z) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hw.le ha.a) (by nlinarith)
      linarith [mul_nonneg hz ha.b]
    have h0 : 0 ≤ (addW A w).c*B.a + 3*(addW A w).b*B.b+B.d := by
      obtain ⟨hA,_,_,_⟩ := ha
      obtain ⟨_,_,_,_⟩ := hA
      obtain ⟨_,_,_,_⟩ := hb
      simp only [addW]; positivity
    unfold mom tot at hx
    linarith only [hx,h3,mul_nonneg hw hb.c,mul_nonneg hz h0]

lemma grow12 {A B : V} {w d e x z : ℝ} (ha : Good A) (hb : Pos B)
    (h : Bound A d e) (hd : 8 ≤ d) (he : d ≤ e)
    (hw : 0 ≤ w) (hx : 0 ≤ x) (hx1 : (d+1)*x ≤ 1)
    (hz : 0 ≤ z) (hz1 : (e+1)*z ≤ 1) (hzx : d*z ≤ (d-1)*x)
    (hh : diff A B w ≤ z * mom (addW A w) B) :
    Nw (grow d x) 1 1 (addW A w).a (addW A w).b ∧
    Nw (grow d x) 2 (addW A w).a (addW A w).b (addW A w).c := by
  have h1 := (small_y ha hb h hd he hz hz1).1 hh
  have h2 : z ≤ x := by nlinarith
  constructor
  · have hc := newton_step (by norm_num : (1:ℝ) ≤ 1) (by linarith : 1 ≤ d)
      hx hx1 (by norm_num : (0:ℝ)<1) ha.a0 ha.b (by norm_num : (0:ℝ) ≤ 0)
      hw h.one (.inl rfl) (.inr (.inl ⟨rfl,by nlinarith [ha.a]⟩))
    norm_num [addW] at hc ⊢
    exact hc
  · have hc := newton_step (by norm_num : (1:ℝ) ≤ 2) (by linarith : 2 ≤ d)
      hx hx1 ha.a0 ha.b0 ha.c (by norm_num : (0:ℝ) ≤ 1)
      hw h.two (.inr (by norm_num; exact h.one)) (.inr (.inr ⟨hd,le_rfl,by norm_num,by
        linarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ d by linarith),
          mul_le_mul_of_nonneg_right hzx (add_nonneg ha.a hw)]⟩))
    norm_num [addW] at hc ⊢
    exact hc

lemma grow3 {A B : V} {w d x z : ℝ} (ha : Good A) (hb : Pos B)
    (h : Bound A d d) (hd : 8 ≤ d)
    (hw : 0 ≤ w) (hx : 0 ≤ x) (hx1 : (d+1)*x ≤ 1)
    (hz : 0 ≤ z) (hz1 : (d+1)*z ≤ 1) (hzx : (d-1)*z ≤ (d-2)*x)
    (hh : 3*diff A B w ≤ z * (4*mom (addW A w) B - tot (addW A w) B)) :
    Nw (grow d x) 3 (addW A w).b (addW A w).c (addW A w).d := by
  have h1 := (small_y ha hb h hd le_rfl hz hz1).2 hh
  have hc := newton_step (by norm_num : (1:ℝ) ≤ 3) (by linarith : 3 ≤ d)
    hx hx1 ha.b0 ha.c0 ha.d ha.a hw h.three (.inr (by norm_num; exact h.two))
    (.inr (.inr ⟨hd,by norm_num,le_rfl,by
      linarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ d-1 by linarith),
        mul_le_mul_of_nonneg_right hzx (add_nonneg ha.b
          (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hw) ha.a))]⟩))
  norm_num [addW] at hc ⊢
  exact hc

end
end FourSeats

/-! ## Comparing the five split masses with a reference distribution -/

namespace FourSeats
noncomputable section

structure Five (α : Type) where
  a : α
  b : α
  c : α
  d : α
  e : α

def Five.sum (p : Five ℝ) := p.a+p.b+p.c+p.d+p.e
def Five.mean (p : Five ℝ) := 4*p.a+3*p.b+2*p.c+p.d

def L1 (u v : ℝ) := 8*(u-2)*v
def R1 (u v : ℝ) := 3*(u-3)*(v-1)
def L2 (u v : ℝ) := 9*(u-1)*(v-1)
def R2 (u v : ℝ) := 4*(u-2)*(v-2)
def L3 (u t : ℝ) := 8*u*(t-2)
def R3 (u t : ℝ) := 3*(u-1)*(t-3)

structure Conc (p : Five ℝ) (u v t : ℝ) : Prop where
  ab : L1 u v*p.a*p.c ≤ R1 u v*p.b^2
  bc : L2 u v*p.b*p.d ≤ R2 u v*p.c^2
  cd : L3 u t*p.c*p.e ≤ R3 u t*p.d^2
  bd : p.b = 0 → p.d = 0
  ce : p.c = 0 → p.e = 0
  b : 0 ≤ p.b
  c : 0 ≤ p.c
  d : 0 ≤ p.d

structure Ref (p : Five ℝ) (u v t : ℝ) : Prop where
  ab : R1 u v*p.b^2 ≤ L1 u v*p.a*p.c
  bc : R2 u v*p.c^2 ≤ L2 u v*p.b*p.d
  cd : R3 u t*p.d^2 ≤ L3 u t*p.c*p.e
  a : 0 < p.a
  b : 0 < p.b
  c : 0 < p.c
  d : 0 < p.d
  e : 0 < p.e

lemma cross {L R a b c x y z : ℝ} (hl : 0 < L) (hr : 0 < R) (hb : 0 ≤ b)
    (hy : 0 < y) (hx : 0 < x) (_hz : 0 < z)
    (h : L*a*c ≤ R*b^2) (g : R*y^2 ≤ L*x*z)
    (ha : 0 < a) (hh : b*x ≤ a*y) : c*y ≤ b*z := by
  apply le_of_mul_le_mul_left _ (show 0 < L*a*y by positivity)
  have h1 : b^2*x ≤ a*b*y := by nlinarith only [mul_le_mul_of_nonneg_left hh hb]
  apply le_of_mul_le_mul_right _ hx
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ y^2*x by positivity),
    mul_le_mul_of_nonneg_left h1 (show 0 ≤ R*y^2 by positivity),
    mul_le_mul_of_nonneg_left g (show 0 ≤ a*b*y by positivity)]

set_option maxHeartbeats 1200000 in
lemma compare {p q : Five ℝ} {u v t : ℝ} (hu : 4 ≤ u) (hv : 4 ≤ v) (ht : 4 ≤ t)
    (hp : Conc p u v t) (hq : Ref q u v t) (hs : p.sum = q.sum)
    (hm : p.mean ≤ q.mean) : p.a ≤ q.a := by
  have hA := hq.a
  have hB := hq.b
  have hC := hq.c
  have hD := hq.d
  have hE := hq.e
  have hld : 0 < u-3 := by linarith
  have hlc : 0 < u-2 := by linarith
  have hlb : 0 < u-1 := by linarith
  have hlu : 0 < u := by linarith
  have hlv : 0 < v := by linarith
  have hla : 0 < v-1 := by linarith
  have hlf : 0 < v-2 := by linarith
  have hlg : 0 < t-2 := by linarith
  have hlh : 0 < t-3 := by linarith
  have c1 := cross (by unfold L1; positivity : 0 < L1 u v)
    (by unfold R1; positivity : 0 < R1 u v) hp.b hB hA hC hp.ab hq.ab
  have c2 : p.c*q.b ≤ p.b*q.c → p.d*q.c ≤ p.c*q.d := by
    intro h
    rcases hp.b.eq_or_lt with e|e
    · rw [hp.bd e.symm]; exact by simpa using mul_nonneg hp.c hD.le
    exact cross (by unfold L2; positivity) (by unfold R2; positivity)
      hp.c hC hB hD hp.bc hq.bc e h
  have c3 : p.d*q.c ≤ p.c*q.d → p.e*q.d ≤ p.d*q.e := by
    intro h
    rcases hp.c.eq_or_lt with e|e
    · rw [hp.ce e.symm]; exact by simpa using mul_nonneg hp.d hE.le
    exact cross (by unfold L3; positivity) (by unfold R3; positivity)
      hp.d hD hC hE hp.cd hq.cd e h
  by_contra! h
  unfold Five.sum at hs
  unfold Five.mean at hm
  by_cases h1 : p.b ≤ q.b
  · have r1 := c1 (hA.trans h) (by nlinarith)
    have r2 := c2 r1
    have r3 := c3 r2
    have hh : p.c ≤ q.c := by nlinarith
    have hi : p.d ≤ q.d := by nlinarith
    have hj : p.e ≤ q.e := by nlinarith
    linarith
  push Not at h1
  by_cases h2 : p.c ≤ q.c
  · have r2 := c2 (by nlinarith)
    have r3 := c3 r2
    have hi : p.d ≤ q.d := by nlinarith
    have hj : p.e ≤ q.e := by nlinarith
    linarith
  push Not at h2
  by_cases h3 : p.d ≤ q.d
  · have r3 := c3 (by nlinarith)
    have hj : p.e ≤ q.e := by nlinarith
    linarith
  linarith

def mix (r s : ℝ) (x y : Five ℝ) : Five ℝ :=
  ⟨r*x.a+s*y.a,r*x.b+s*y.b,r*x.c+s*y.c,r*x.d+s*y.d,r*x.e+s*y.e⟩

set_option maxHeartbeats 500000 in
lemma mix_aux {L R a b c x y z r s : ℝ} (hl : 0 < L) (hr : 0 < R)
    (ha : 0 < a) (hc : 0 < c) (hx : 0 < x) (hz : 0 < z)
    (h : R*b^2 ≤ L*a*c) (g : R*y^2 ≤ L*x*z)
    (hr' : 0 ≤ r) (hs : 0 ≤ s) :
    R*(r*b+s*y)^2 ≤ L*(r*a+s*x)*(r*c+s*z) := by
  have h1 := mul_le_mul h g (by positivity) (by positivity)
  have h2 : 2*R*b*y ≤ L*a*z+L*x*c := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [h1,sq_nonneg (L*a*z-L*x*c)]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg r),
    mul_le_mul_of_nonneg_left g (sq_nonneg s),
    mul_le_mul_of_nonneg_left h2 (mul_nonneg hr' hs)]

lemma mix_ref {q p : Five ℝ} {u v t r s : ℝ} (hu : 4 ≤ u) (hv : 4 ≤ v) (ht : 4 ≤ t)
    (h : Ref q u v t) (g : Ref p u v t) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hrs : 0 < r+s) : Ref (mix r s q p) u v t := by
  have h1 : 0 < u-3 := by linarith
  have h2 : 0 < u-2 := by linarith
  have h3 : 0 < u-1 := by linarith
  have h4 : 0 < u := by linarith
  have h5 : 0 < v := by linarith
  have h6 : 0 < v-1 := by linarith
  have h7 : 0 < v-2 := by linarith
  have h8 : 0 < t-2 := by linarith
  have h9 : 0 < t-3 := by linarith
  have pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < r*x+s*y := by
    rcases eq_or_lt_of_le hr with e|e
    · have : 0 < s := by linarith
      positivity
    · positivity
  exact ⟨mix_aux (by unfold L1; positivity) (by unfold R1; positivity) h.a h.c g.a g.c h.ab g.ab hr hs,
    mix_aux (by unfold L2; positivity) (by unfold R2; positivity) h.b h.d g.b g.d h.bc g.bc hr hs,
    mix_aux (by unfold L3; positivity) (by unfold R3; positivity) h.c h.e g.c g.e h.cd g.cd hr hs,
    pos h.a g.a, pos h.b g.b, pos h.c g.c, pos h.d g.d, pos h.e g.e⟩

end
end FourSeats

/-! ## Integer certificates for the reference distributions -/

namespace FourSeats
noncomputable section
open Finset

def law (f : ℝ) (A B : V) : Five ℝ :=
  ⟨f*A.d,f*(4*A.c*B.a),f*(6*A.b*B.b),f*(4*A.a*B.c),f*B.d⟩

lemma law_sum (f : ℝ) (A B : V) : (law f A B).sum = f*tot A B := by
  unfold law Five.sum tot; dsimp; ring

lemma law_mean (f : ℝ) (A B : V) : (law f A B).mean = 4*(f*mom A B) := by
  unfold law Five.mean mom; dsimp; ring

variable {m : ℕ}

lemma good {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) {s : Finset (Fin m)} (hs : 3 ≤ s.card) :
    Good (vec w s) :=
  ⟨vec_pos hw s, E_pos hw (by omega), mul_pos (by norm_num) (E_pos hw (by omega)),
    mul_pos (by norm_num) (E_pos hw hs)⟩

set_option maxHeartbeats 800000 in
lemma conc {w : Fin m → ℝ} (hw : ∀ i, 0 < w i) {s r : Finset (Fin m)} (hs : 3 ≤ s.card)
    {f u v t : ℝ} (hf : 0 < f) (hu : 4 ≤ u) (hv : 4 ≤ v) (ht : 4 ≤ t)
    (h : Bound (vec w s) u u) (g : Bound (vec w r) v t) :
    Conc (law f (vec w s) (vec w r)) u v t := by
  have ga := good hw hs
  have gb := vec_pos hw r
  have h1 : (vec w r).a = 0 → (vec w r).c = 0 := by
    intro e
    by_cases hr : 1 ≤ r.card
    · exact ((E_pos hw hr).ne' e).elim
    simp [vec, E_zero w (show r.card < 3 by omega)]
  have h2 : (vec w r).b = 0 → (vec w r).d = 0 := by
    intro e
    by_cases hr : 2 ≤ r.card
    · exact ((show 0 < (vec w r).b from mul_pos (by norm_num) (E_pos hw hr)).ne' e).elim
    simp [vec, E_zero w (show r.card < 4 by omega)]
  obtain ⟨⟨_,_,_,_⟩,ha,hb,hc⟩ := ga
  obtain ⟨_,_,_,_⟩ := gb
  obtain ⟨a,b,c⟩ := h
  obtain ⟨x,y,z⟩ := g
  unfold Nw at *
  have q1 : 0 ≤ u-3 := by linarith
  have q2 : 0 ≤ u-2 := by linarith
  have q3 : 0 ≤ u-1 := by linarith
  have q4 : 0 ≤ v-1 := by linarith
  have q5 : 0 ≤ v-2 := by linarith
  have q6 : 0 ≤ t-2 := by linarith
  have hx : 0 ≤ v-1+1 := by linarith
  have hy : 0 ≤ v-2+1 := by linarith
  have hz : 0 ≤ t-3+1 := by linarith
  constructor
  · simp only [law,L1,R1]
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul c x (by positivity)
      (by positivity)) (sq_nonneg f)]
  · simp only [law,L2,R2]
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul b y (by positivity)
      (by positivity)) (sq_nonneg f)]
  · simp only [law,L3,R3]
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul a z (by positivity)
      (by positivity)) (sq_nonneg f)]
  · simp [law, hf.ne', hc.ne',ha.ne']; exact h1
  · simp [law, hf.ne', hb.ne']; exact h2
  all_goals simp only [law]; positivity

def M : ℕ := 100000000
def D : ℕ := 10000
def val (n : ℕ) : ℝ := (n:ℝ)/D
def cv (q : Five ℕ) : Five ℝ := ⟨q.a,q.b,q.c,q.d,q.e⟩

def Test (u v t x y : ℕ) (p : Five ℕ) : Bool :=
  decide (p.a+p.b+p.c+p.d+p.e = M ∧ 4*p.a+3*p.b+2*p.c+p.d = 4*x ∧
    p.a+50000004 ≤ y ∧ 0 < p.a ∧ 0 < p.b ∧ 0 < p.c ∧ 0 < p.d ∧ 0 < p.e ∧
    3*(u-3*D)*(v-D)*p.b^2 ≤ 8*(u-2*D)*v*p.a*p.c ∧
    4*(u-2*D)*(v-2*D)*p.c^2 ≤ 9*(u-D)*(v-D)*p.b*p.d ∧
    3*(u-D)*(t-3*D)*p.d^2 ≤ 8*u*(t-2*D)*p.c*p.e)

set_option maxHeartbeats 500000 in
lemma test_ok {u v t x y} {q : Five ℕ} (hu : 40000 ≤ u) (hv : 40000 ≤ v) (ht : 40000 ≤ t)
    (htest : Test u v t x y q) :
    Ref (cv q) (val u) (val v) (val t) ∧ (cv q).sum = M ∧
      (cv q).mean = 4*(x:ℝ) ∧ (cv q).a+50000004 ≤ (y:ℝ) := by
  unfold Test at htest
  obtain ⟨s,r,a,b,c,d,e,f,g,h,i⟩ := of_decide_eq_true htest
  simp only [D] at g h i

  have a1 : 3*((u:ℝ)-3*10000)*(v-10000)*q.b^2 ≤ 8*(u-2*10000)*v*q.a*q.c := by
    have eq := (Nat.cast_le (α := ℝ)).mpr g
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub (by omega : 3*10000 ≤ u), Nat.cast_sub (by omega : 10000 ≤ v), Nat.cast_sub (by omega : 2*10000 ≤ u)] at eq
    exact eq
  have a2 : 4*((u:ℝ)-2*10000)*(v-2*10000)*q.c^2 ≤ 9*(u-10000)*(v-10000)*q.b*q.d := by
    have eq := (Nat.cast_le (α := ℝ)).mpr h
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub (by omega : 2*10000 ≤ u), Nat.cast_sub (by omega : 2*10000 ≤ v), Nat.cast_sub (by omega : 10000 ≤ u), Nat.cast_sub (by omega : 10000 ≤ v)] at eq
    exact eq
  have a3 : 3*((u:ℝ)-10000)*(t-3*10000)*q.d^2 ≤ 8*u*(t-2*10000)*q.c*q.e := by
    have eq := (Nat.cast_le (α := ℝ)).mpr i
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub (by omega : 10000 ≤ u), Nat.cast_sub (by omega : 3*10000 ≤ t), Nat.cast_sub (by omega : 2*10000 ≤ t)] at eq
    exact eq
  refine ⟨?_,?_,?_,?_⟩
  · constructor <;> simp only [L1,R1,L2,R2,L3,R3,cv,val,D,Nat.cast_ofNat]
    · linarith only [a1]
    · linarith only [a2]
    · linarith only [a3]
    all_goals positivity
  · simp only [Five.sum,cv]; exact_mod_cast s
  · simp only [Five.mean,cv]; exact_mod_cast r
  · simp only [cv]; exact_mod_cast a

end
end FourSeats

/-! ## Bounds for one ballot, scaled by 100,000,000 -/

namespace FourSeats
noncomputable section

def tail (j : ℕ) := max 4 (32-j) * D

structure Track where
  A : ℕ → V
  B : ℕ → V
  f : ℝ
  hf : 0 < f
  total : ∀ j, j ≤ 32 → f*tot (A j) (B j) = M
  base : f*mom (A 4) (B 4) ≤ 50000004
  full : f*mom (A 32) (B 32) = M
  cap : ∀ j, 4 ≤ j → j < 32 → f*mom (A (j+1)) (B (j+1)) ≤ f*(A j).d+50000004
  left : ∀ j, 4 ≤ j → j < 32 → Bound (A j) (val (j*D)) (val (j*D))
  right : ∀ j, 4 ≤ j → j < 32 → Bound (B j) (val (tail j)) (val (tail j))
  shape : ∀ j, 4 ≤ j → j < 32 → ∀ u v t : ℝ, 4 ≤ u → 4 ≤ v → 4 ≤ t →
    Bound (A j) u u → Bound (B j) v t → Conc (law f (A j) (B j)) u v t
  step : ∀ j, 8 ≤ j → j ≤ 23 → Good (A j) ∧ Good (B (j+1)) ∧
    ∃ w : ℝ, 0 ≤ w ∧ A (j+1) = addW (A j) w ∧ B j = addW (B (j+1)) w

namespace Track
def U (p : Track) (j : ℕ) := p.f*mom (p.A j) (p.B j)
def Lo (p : Track) (j x : ℕ) := (x:ℝ) ≤ p.U j
def Hi (p : Track) (j x : ℕ) := p.U j ≤ (x:ℝ)
def Jump (p : Track) (j x : ℕ) := p.U (j+1) - p.U j ≤ (x:ℝ)
def Left (p : Track) (j u : ℕ) := Bound (p.A j) (val u) (val u)
def Right (p : Track) (j v : ℕ) := Bound (p.B j) (val v) (val (tail j))

lemma vl {x : ℕ} (hx : 40000 ≤ x) : 4 ≤ val x := by
  have h : (40000:ℝ) ≤ x := by exact_mod_cast hx
  unfold val D; norm_num; linarith

def valid (j u v : ℕ) : Bool := decide (4 ≤ j ∧ j < 32 ∧ 40000 ≤ u ∧ 40000 ≤ v)

variable {p : Track} {j u v x y z : ℕ}

lemma info (ha : Left p j u) (hb : Right p j v)
    (h : valid j u v) : let l := law p.f (p.A j) (p.B j)
    Conc l (val u) (val v) (val (tail j)) ∧ l.sum = M ∧
    l.mean = 4*p.U j ∧ p.U (j+1) ≤ l.a+50000004 := by
  obtain ⟨hj,hj',hu,hv⟩ := of_decide_eq_true h
  have ht : 40000 ≤ tail j := by unfold tail D; omega
  exact ⟨p.shape j hj hj' _ _ _ (vl hu) (vl hv) (vl ht) ha hb,
    (law_sum ..).trans (p.total j hj'.le),law_mean ..,p.cap j hj hj'⟩

lemma rise (ha : Left p j u) (hb : Right p j v) (hh : Hi p j x)
    (y : ℕ) (q : Five ℕ) (h : (valid j u v && Test u v (tail j) x y q) = true) : Hi p (j+1) y := by
  obtain ⟨h,h'⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h1,h2,h3,h4⟩ := info ha hb h
  obtain ⟨_,_,hu,hv⟩ := of_decide_eq_true h
  have ht : 40000 ≤ tail j := by unfold tail D; omega
  obtain ⟨a,b,c,d⟩ := test_ok hu hv ht h'
  unfold Hi at *
  have e := compare (vl hu) (vl hv) (vl ht) h1 a (h2.trans b.symm) (by linarith)
  linarith

lemma fall (ha : Left p j u) (hb : Right p j v) (hh : Lo p (j+1) y)
    (x : ℕ) (q : Five ℕ) (h : (valid j u v && Test u v (tail j) x (y-1) q) = true) : Lo p j x := by
  obtain ⟨h,h'⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h1,h2,h3,h4⟩ := info ha hb h
  obtain ⟨_,_,hu,hv⟩ := of_decide_eq_true h
  have ht : 40000 ≤ tail j := by unfold tail D; omega
  obtain ⟨a,b,c,d⟩ := test_ok hu hv ht h'
  unfold Lo at *
  by_contra! hq
  have e := compare (vl hu) (vl hv) (vl ht) h1 a (h2.trans b.symm) (by linarith)
  have hy : 1 ≤ y := by
    by_contra! ht'
    rw [Nat.sub_eq_zero_of_le ht'.le,Nat.cast_zero] at d
    linarith [a.a]
  rw [Nat.cast_sub hy] at d
  norm_num at d
  linarith

lemma jump (ha : Left p j u) (hb : Right p j v) (hl : Lo p j x) (hh : Hi p j y)
    (z : ℕ) (q r : Five ℕ)
    (h : (valid j u v && decide (x < y) && Test u v (tail j) x (x+z) q &&
      Test u v (tail j) y (y+z) r) = true) : Jump p j z := by
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨h,hxy⟩,hq⟩,hr⟩ := h
  obtain ⟨h1,h2,h3,h4⟩ := info ha hb h
  obtain ⟨_,_,hu,hv⟩ := of_decide_eq_true h
  have ht : 40000 ≤ tail j := by unfold tail D; omega
  obtain ⟨a,b,c,d⟩ := test_ok hu hv ht hq
  obtain ⟨a',b',c',d'⟩ := test_ok hu hv ht hr
  unfold Hi at hh
  unfold Lo at hl
  have hpos : (x:ℝ) < y := by exact_mod_cast hxy
  let t := (p.U j-x)/(y-x:ℝ)
  have t0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have t1 : 0 ≤ 1-t := sub_nonneg.mpr ((div_le_iff₀ (by linarith : (0:ℝ)<y-x)).mpr (by linarith))
  have te : t*(y-x:ℝ) = p.U j-x := div_mul_cancel₀ _ (by linarith)
  have hq' := mix_ref (vl hu) (vl hv) (vl ht) a a' t1 t0 (by linarith)
  have es : (mix (1-t) t (cv q) (cv r)).sum = M := by
    unfold Five.sum at *
    simp only [mix]
    linarith only [congrArg (fun k => (1-t)*k) b,congrArg (fun k => t*k) b']
  have em : (mix (1-t) t (cv q) (cv r)).mean = 4*p.U j := by
    unfold Five.mean at *
    simp only [mix]
    linarith only [te,congrArg (fun k => (1-t)*k) c,congrArg (fun k => t*k) c']
  have e := compare (vl hu) (vl hv) (vl ht) h1 hq' (h2.trans es.symm) (h3.trans em.symm).le
  rw [Nat.cast_add] at d d'
  simp only [mix] at e
  unfold Jump
  linarith only [te,e,h4,mul_le_mul_of_nonneg_left d t1,mul_le_mul_of_nonneg_left d' t0]

end Track

end
end FourSeats

/-! ## Updating the Newton parameters, scaled by 10,000 -/

namespace FourSeats.Track
noncomputable section
variable {p : Track} {j u v x y z d e a b : ℕ}

def growTest (d e a b : ℕ) : Bool := decide
  (80000 ≤ d ∧ (d+D)*a ≤ D*M ∧ b ≤ a ∧
  (d+D)*D*M^2 ≤ e*D*M^2 + (D*M-(d+D)*a)^2)

def rate (x : ℕ) := (x:ℝ)/M

lemma grow_ok (h : growTest d e a b) :
    8 ≤ val d ∧ 0 ≤ rate a ∧ (val d+1)*rate a ≤ 1 ∧
    0 ≤ rate b ∧ (val d+1)*rate b ≤ 1 ∧
    grow (val d) (rate a) ≤ val e := by
  obtain ⟨hd,ha,hb,hg⟩ := of_decide_eq_true h
  have hd' : (80000:ℝ) ≤ d := by exact_mod_cast hd
  have ha' : ((d:ℝ)+D)*a ≤ (D:ℝ)*M := by exact_mod_cast ha
  have hb' : (b:ℝ) ≤ a := by exact_mod_cast hb
  have hg' := (Nat.cast_le (α := ℝ)).mpr hg
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub ha] at hg'
  unfold val rate grow
  norm_num [D,M] at ha' hg' ⊢
  refine ⟨by linarith,by positivity,by linarith,by positivity,by nlinarith,?_⟩
  linarith only [hg']

lemma advance (ha : Left p j d) (hl : Lo p (j+1) y) (hj : Jump p j z)
    (e a b : ℕ)
    (h : (growTest d e a b && decide (8 ≤ j ∧ j ≤ 23 ∧ (d-D)*b ≤ (d-2*D)*a ∧
      3*z*M+b*M ≤ b*(4*y))) = true) :
    Left p (j+1) e := by
  obtain ⟨hg,hh⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hd,hx,hx1,hz,hz1,hg'⟩ := grow_ok hg
  obtain ⟨h1,h2,h3,h4⟩ := of_decide_eq_true hh
  have hdn : 80000 ≤ d := by unfold growTest at hg; exact (of_decide_eq_true hg).1
  have he : (val d-1)*rate b ≤ (val d-2)*rate a := by
    have hc := (Nat.cast_le (α := ℝ)).mpr h3
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (show D ≤ d by unfold D; omega),
      Nat.cast_sub (show 2*D ≤ d by unfold D; omega)] at hc
    unfold val rate; norm_num [D,M] at hc ⊢; linarith
  have he' : val d*rate b ≤ (val d-1)*rate a := by nlinarith
  have h4' : 3*(z:ℝ)*M+b*(M:ℝ) ≤ b*(4*(y:ℝ)) := by exact_mod_cast h4
  have h5 : 3*(z:ℝ) ≤ rate b*(4*(y:ℝ)-M) := by
    unfold rate; norm_num [M] at h4' ⊢; linarith
  obtain ⟨hA,hB,w,hw,h6,h7⟩ := p.step j h1 h2
  have hm := p.total (j+1) (by omega)
  unfold Lo at hl
  unfold Jump at hj
  unfold U at hj hl
  rw [h6] at hm hl hj
  rw [h7] at hj
  have hf := p.hf
  have h8 : 3*diff (p.A j) (p.B (j+1)) w ≤ rate b *
      (4*mom (addW (p.A j) w) (p.B (j+1))-tot (addW (p.A j) w) (p.B (j+1))) := by
    apply le_of_mul_le_mul_left _ hf
    simp only [mom,tot,diff,addW] at hm hl hj ⊢
    linarith only [hj,h5,mul_le_mul_of_nonneg_left hl hz,congrArg (fun k => rate b*k) hm]
  have h9 : mom (addW (p.A j) w) (p.B (j+1)) ≤ tot (addW (p.A j) w) (p.B (j+1)) := by
    rw [← mom_swap]
    have ⟨⟨_,_,_,_⟩,_,_,_⟩ := hA
    have ⟨⟨_,_,_,_⟩,_,_,_⟩ := hB
    apply le_add_of_nonneg_right
    simp only [mom,addW]; positivity
  have h10 := grow12 hA hB.toPos ha hd le_rfl hw hx hx1 hz hz1 he'
    (by linarith only [h8,mul_le_mul_of_nonneg_left h9 hz])
  have h11 := grow3 hA hB.toPos ha hd hw hx hx1 hz hz1 he h8
  have h12 : 3 ≤ grow (val d) (rate a) := by
    unfold grow; linarith only [hd,mul_nonneg (show 0 ≤ val d+1 by linarith only [hd]) hx,
      mul_nonneg (mul_nonneg (show 0 ≤ val d+1 by linarith only [hd]) hx) (sub_nonneg.mpr hx1)]
  unfold Left; rw [h6]
  exact Bound.weaken ⟨h10.1,h10.2,h11⟩ (by linarith only [h12]) h12 hg' hg'

lemma retreat (hb : Right p (j+1) d) (hh : Hi p j y) (hj : Jump p j z)
    (e a b : ℕ)
    (h : (growTest d e a b && decide (8 ≤ j ∧ j ≤ 23 ∧ d*b ≤ (d-D)*a ∧
      z*M+b*y ≤ b*M ∧ d ≤ tail (j+1) ∧ (tail (j+1)+D)*b ≤ D*M)) = true) :
    Right p j e := by
  obtain ⟨hg,hh'⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hd,hx,hx1,hz,_,hg'⟩ := grow_ok hg
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := of_decide_eq_true hh'
  have hdn : 80000 ≤ d := by unfold growTest at hg; exact (of_decide_eq_true hg).1
  have he : val d*rate b ≤ (val d-1)*rate a := by
    have hc := (Nat.cast_le (α := ℝ)).mpr h3
    simp only [Nat.cast_mul, Nat.cast_sub (show D ≤ d by unfold D; omega)] at hc
    unfold val rate; norm_num [D,M] at hc ⊢; linarith
  have ht : val d ≤ val (tail (j+1)) := by
    unfold val; gcongr
  have hz1 : (val (tail (j+1))+1)*rate b ≤ 1 := by
    have hc : ((tail (j+1):ℝ)+D)*b ≤ (D:ℝ)*M := by exact_mod_cast h6
    unfold val rate; norm_num [D,M] at hc ⊢; linarith
  have h4' : (z:ℝ)*M+b*(y:ℝ) ≤ b*(M:ℝ) := by exact_mod_cast h4
  have h4a : (z:ℝ) ≤ rate b*(M-(y:ℝ)) := by
    unfold rate; norm_num [M] at h4' ⊢; linarith
  obtain ⟨hA,hB,w,hw,h7,h8⟩ := p.step j h1 h2
  have hm := p.total j (by omega)
  unfold Hi at hh
  unfold Jump at hj
  unfold U at hj hh
  rw [h7] at hj
  rw [h8] at hj hh hm
  have h9 : diff (p.B (j+1)) (p.A j) w ≤ rate b * mom (addW (p.B (j+1)) w) (p.A j) := by
    apply le_of_mul_le_mul_left _ p.hf
    simp only [mom,tot,diff,addW] at hm hh hj ⊢
    linarith only [hj,h4a,mul_le_mul_of_nonneg_left hh hz,congrArg (fun k => rate b*k) hm]
  have h10 := grow12 hB hA.toPos hb hd ht hw hx hx1 hz hz1 he h9
  have h12 : 3 ≤ grow (val d) (rate a) := by
    unfold grow; linarith only [hd,mul_nonneg (show 0 ≤ val d+1 by linarith only [hd]) hx,
      mul_nonneg (mul_nonneg (show 0 ≤ val d+1 by linarith only [hd]) hx) (sub_nonneg.mpr hx1)]
  have hr := (p.right j (by omega) (by omega)).three
  unfold Right; rw [h8] at hr ⊢
  exact ⟨h10.1.mono (by linarith only [h12]) hg',h10.2.mono (by linarith only [h12]) hg',hr⟩

end
end FourSeats.Track

/-! ## Kernel-checked bounds at each possible crossing -/

namespace FourSeats.Track
noncomputable section

lemma stop {p : Track} {j x y : ℕ} (hl : Lo p j x) (hh : Hi p j y) (h : y < x) : False :=
  (not_lt.mpr (hl.trans hh)) (by exact_mod_cast h)

lemma start (p : Track) : Hi p 13 63000000 ∧ Lo p 19 63000000 := by
  let l4 : Left p 4 40000 := p.left 4 (by decide) (by decide)
  let r4 : Right p 4 280000 := p.right 4 (by decide) (by decide)
  let l5 : Left p 5 50000 := p.left 5 (by decide) (by decide)
  let r5 : Right p 5 270000 := p.right 5 (by decide) (by decide)
  let l6 : Left p 6 60000 := p.left 6 (by decide) (by decide)
  let r6 : Right p 6 260000 := p.right 6 (by decide) (by decide)
  let l7 : Left p 7 70000 := p.left 7 (by decide) (by decide)
  let r7 : Right p 7 250000 := p.right 7 (by decide) (by decide)
  let l8 : Left p 8 80000 := p.left 8 (by decide) (by decide)
  let r8 : Right p 8 240000 := p.right 8 (by decide) (by decide)
  let l9 : Left p 9 90000 := p.left 9 (by decide) (by decide)
  let r9 : Right p 9 230000 := p.right 9 (by decide) (by decide)
  let l10 : Left p 10 100000 := p.left 10 (by decide) (by decide)
  let r10 : Right p 10 220000 := p.right 10 (by decide) (by decide)
  let l11 : Left p 11 110000 := p.left 11 (by decide) (by decide)
  let r11 : Right p 11 210000 := p.right 11 (by decide) (by decide)
  let l12 : Left p 12 120000 := p.left 12 (by decide) (by decide)
  let r12 : Right p 12 200000 := p.right 12 (by decide) (by decide)
  let l19 : Left p 19 190000 := p.left 19 (by decide) (by decide)
  let r19 : Right p 19 130000 := p.right 19 (by decide) (by decide)
  let l20 : Left p 20 200000 := p.left 20 (by decide) (by decide)
  let r20 : Right p 20 120000 := p.right 20 (by decide) (by decide)
  let l21 : Left p 21 210000 := p.left 21 (by decide) (by decide)
  let r21 : Right p 21 110000 := p.right 21 (by decide) (by decide)
  let l22 : Left p 22 220000 := p.left 22 (by decide) (by decide)
  let r22 : Right p 22 100000 := p.right 22 (by decide) (by decide)
  let l23 : Left p 23 230000 := p.left 23 (by decide) (by decide)
  let r23 : Right p 23 90000 := p.right 23 (by decide) (by decide)
  let l24 : Left p 24 240000 := p.left 24 (by decide) (by decide)
  let r24 : Right p 24 80000 := p.right 24 (by decide) (by decide)
  let l25 : Left p 25 250000 := p.left 25 (by decide) (by decide)
  let r25 : Right p 25 70000 := p.right 25 (by decide) (by decide)
  let l26 : Left p 26 260000 := p.left 26 (by decide) (by decide)
  let r26 : Right p 26 60000 := p.right 26 (by decide) (by decide)
  let l27 : Left p 27 270000 := p.left 27 (by decide) (by decide)
  let r27 : Right p 27 50000 := p.right 27 (by decide) (by decide)
  let l28 : Left p 28 280000 := p.left 28 (by decide) (by decide)
  let r28 : Right p 28 40000 := p.right 28 (by decide) (by decide)
  let l29 : Left p 29 290000 := p.left 29 (by decide) (by decide)
  let r29 : Right p 29 40000 := p.right 29 (by decide) (by decide)
  let l30 : Left p 30 300000 := p.left 30 (by decide) (by decide)
  let r30 : Right p 30 40000 := p.right 30 (by decide) (by decide)
  let l31 : Left p 31 310000 := p.left 31 (by decide) (by decide)
  let r31 : Right p 31 40000 := p.right 31 (by decide) (by decide)
  let base4 : Hi p 4 50000004 := p.base
  let end32 : Lo p 32 100000000 := p.full.ge
  let h1 := rise (l4) (r4) base4 52505975 ⟨2505971,25121407,45532445,23547021,3293156⟩ (by decide +kernel)
  let h2 := rise (l5) (r5) h1 54448675 ⟨4448671,28244955,43172107,21150137,2984130⟩ (by decide +kernel)
  let h3 := rise (l6) (r6) h2 56035228 ⟨6035224,30436427,41510245,19324033,2694071⟩ (by decide +kernel)
  let h4 := rise (l7) (r7) h3 57386995 ⟨7386991,32110450,40199424,17862750,2440385⟩ (by decide +kernel)
  let h5 := rise (l8) (r8) h4 58579844 ⟨8579840,33466520,39094048,16640964,2218628⟩ (by decide +kernel)
  let h6 := rise (l9) (r9) h5 59664740 ⟨9664736,34614999,38117128,15581179,2021958⟩ (by decide +kernel)
  let h7 := rise (l10) (r10) h6 60678618 ⟨10678614,35623210,37221106,14632662,1844408⟩ (by decide +kernel)
  let h8 := rise (l11) (r11) h7 61650643 ⟨11650639,36535590,36372582,13759982,1681207⟩ (by decide +kernel)
  let h9 := rise (l12) (r12) h8 62606273 ⟨12606269,37383700,35544920,12936556,1528555⟩ (by decide +kernel)
  let h20 := fall (l31) (r31) end32 84985334 ⟨49999994,40516127,8915527,561925,6427⟩ (by decide +kernel)
  let h21 := fall (l30) (r30) h20 78668401 ⟨34985328,46495605,16758707,1728063,32297⟩ (by decide +kernel)
  let h22 := fall (l29) (r29) h21 75466682 ⟨28668367,47365060,21194222,2709636,62715⟩ (by decide +kernel)
  let h23 := fall (l28) (r28) h22 73661469 ⟨25466676,47291989,23750036,3403133,88166⟩ (by decide +kernel)
  let h24 := fall (l27) (r27) h23 72059134 ⟨23661464,45902107,25645917,4592525,197987⟩ (by decide +kernel)
  let h25 := fall (l26) (r26) h24 70652151 ⟨22059128,44768851,27210233,5645073,316715⟩ (by decide +kernel)
  let h26 := fall (l25) (r25) h25 69400595 ⟨20652146,43777367,28530904,6599887,439696⟩ (by decide +kernel)
  let h27 := fall (l24) (r24) h26 68264785 ⟨19400590,42873508,29675720,7484816,565366⟩ (by decide +kernel)
  let h28 := fall (l23) (r23) h27 67210754 ⟨18264780,42023764,30694959,8322686,693811⟩ (by decide +kernel)
  let h29 := fall (l22) (r22) h28 66209474 ⟨17210749,41202691,31626486,9133855,826219⟩ (by decide +kernel)
  let h30 := fall (l21) (r21) h29 65234670 ⟨16209469,40387481,32500079,9938203,964768⟩ (by decide +kernel)
  let h31 := fall (l20) (r20) h30 64260161 ⟨15234665,39554329,33340831,10757335,1112840⟩ (by decide +kernel)
  let h32 := fall (l19) (r19) h31 63256471 ⟨14260156,38674577,34171911,11617707,1275649⟩ (by decide +kernel)
  exact ⟨le_trans h9 (by norm_num),le_trans (by norm_num) h32⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
lemma case13 {p : Track} (_hi : Hi p 13 63000000) (lo : Lo p 14 63000000) : False := by
  let l4 : Left p 4 40000 := p.left 4 (by decide) (by decide)
  let r4 : Right p 4 280000 := p.right 4 (by decide) (by decide)
  let l5 : Left p 5 50000 := p.left 5 (by decide) (by decide)
  let r5 : Right p 5 270000 := p.right 5 (by decide) (by decide)
  let l6 : Left p 6 60000 := p.left 6 (by decide) (by decide)
  let r6 : Right p 6 260000 := p.right 6 (by decide) (by decide)
  let l7 : Left p 7 70000 := p.left 7 (by decide) (by decide)
  let r7 : Right p 7 250000 := p.right 7 (by decide) (by decide)
  let l8 : Left p 8 80000 := p.left 8 (by decide) (by decide)
  let r8 : Right p 8 240000 := p.right 8 (by decide) (by decide)
  let l9 : Left p 9 90000 := p.left 9 (by decide) (by decide)
  let r9 : Right p 9 230000 := p.right 9 (by decide) (by decide)
  let l10 : Left p 10 100000 := p.left 10 (by decide) (by decide)
  let r10 : Right p 10 220000 := p.right 10 (by decide) (by decide)
  let l11 : Left p 11 110000 := p.left 11 (by decide) (by decide)
  let r11 : Right p 11 210000 := p.right 11 (by decide) (by decide)
  let l12 : Left p 12 120000 := p.left 12 (by decide) (by decide)
  let r12 : Right p 12 200000 := p.right 12 (by decide) (by decide)
  let l13 : Left p 13 130000 := p.left 13 (by decide) (by decide)
  let r13 : Right p 13 190000 := p.right 13 (by decide) (by decide)
  let l14 : Left p 14 140000 := p.left 14 (by decide) (by decide)
  let r14 : Right p 14 180000 := p.right 14 (by decide) (by decide)
  let l15 : Left p 15 150000 := p.left 15 (by decide) (by decide)
  let r15 : Right p 15 170000 := p.right 15 (by decide) (by decide)
  let l16 : Left p 16 160000 := p.left 16 (by decide) (by decide)
  let r16 : Right p 16 160000 := p.right 16 (by decide) (by decide)
  let l17 : Left p 17 170000 := p.left 17 (by decide) (by decide)
  let r17 : Right p 17 150000 := p.right 17 (by decide) (by decide)
  let l18 : Left p 18 180000 := p.left 18 (by decide) (by decide)
  let r18 : Right p 18 140000 := p.right 18 (by decide) (by decide)
  let l19 : Left p 19 190000 := p.left 19 (by decide) (by decide)
  let r19 : Right p 19 130000 := p.right 19 (by decide) (by decide)
  let l20 : Left p 20 200000 := p.left 20 (by decide) (by decide)
  let r20 : Right p 20 120000 := p.right 20 (by decide) (by decide)
  let l21 : Left p 21 210000 := p.left 21 (by decide) (by decide)
  let r21 : Right p 21 110000 := p.right 21 (by decide) (by decide)
  let l22 : Left p 22 220000 := p.left 22 (by decide) (by decide)
  let r22 : Right p 22 100000 := p.right 22 (by decide) (by decide)
  let l23 : Left p 23 230000 := p.left 23 (by decide) (by decide)
  let r23 : Right p 23 90000 := p.right 23 (by decide) (by decide)
  let l24 : Left p 24 240000 := p.left 24 (by decide) (by decide)
  let r24 : Right p 24 80000 := p.right 24 (by decide) (by decide)
  let l25 : Left p 25 250000 := p.left 25 (by decide) (by decide)
  let r25 : Right p 25 70000 := p.right 25 (by decide) (by decide)
  let l26 : Left p 26 260000 := p.left 26 (by decide) (by decide)
  let r26 : Right p 26 60000 := p.right 26 (by decide) (by decide)
  let l27 : Left p 27 270000 := p.left 27 (by decide) (by decide)
  let r27 : Right p 27 50000 := p.right 27 (by decide) (by decide)
  let l28 : Left p 28 280000 := p.left 28 (by decide) (by decide)
  let r28 : Right p 28 40000 := p.right 28 (by decide) (by decide)
  let l29 : Left p 29 290000 := p.left 29 (by decide) (by decide)
  let r29 : Right p 29 40000 := p.right 29 (by decide) (by decide)
  let l30 : Left p 30 300000 := p.left 30 (by decide) (by decide)
  let r30 : Right p 30 40000 := p.right 30 (by decide) (by decide)
  let l31 : Left p 31 310000 := p.left 31 (by decide) (by decide)
  let r31 : Right p 31 40000 := p.right 31 (by decide) (by decide)
  let base4 : Hi p 4 50000004 := p.base
  let end32 : Lo p 32 100000000 := p.full.ge
  let h39 := rise (l4) (r4) base4 52505975 ⟨2505971,25121407,45532445,23547021,3293156⟩ (by decide +kernel)
  let h40 := rise (l5) (r5) h39 54448675 ⟨4448671,28244955,43172107,21150137,2984130⟩ (by decide +kernel)
  let h41 := rise (l6) (r6) h40 56035228 ⟨6035224,30436427,41510245,19324033,2694071⟩ (by decide +kernel)
  let h42 := rise (l7) (r7) h41 57386995 ⟨7386991,32110450,40199424,17862750,2440385⟩ (by decide +kernel)
  let h43 := rise (l8) (r8) h42 58579844 ⟨8579840,33466520,39094048,16640964,2218628⟩ (by decide +kernel)
  let h44 := rise (l9) (r9) h43 59664740 ⟨9664736,34614999,38117128,15581179,2021958⟩ (by decide +kernel)
  let h45 := rise (l10) (r10) h44 60678618 ⟨10678614,35623210,37221106,14632662,1844408⟩ (by decide +kernel)
  let h46 := rise (l11) (r11) h45 61650643 ⟨11650639,36535590,36372582,13759982,1681207⟩ (by decide +kernel)
  let h47 := rise (l12) (r12) h46 62606273 ⟨12606269,37383700,35544920,12936556,1528555⟩ (by decide +kernel)
  let h48 := rise (l13) (r13) h47 63570433 ⟨13570429,38191646,34713854,12140730,1383341⟩ (by decide +kernel)
  let h49 := rise (l14) (r14) h48 64570675 ⟨14570671,38979309,33854009,11353103,1242908⟩ (by decide +kernel)
  let h50 := rise (l15) (r15) h49 65641223 ⟨15641219,39764368,32935177,10554366,1104870⟩ (by decide +kernel)
  let h51 := rise (l16) (r16) h50 66829271 ⟨16829267,40563442,31917171,9723156,966964⟩ (by decide +kernel)
  let h52 := rise (l17) (r17) h51 68206218 ⟨18206214,41392072,30741260,8833492,826962⟩ (by decide +kernel)
  let h58 := fall (l31) (r31) end32 84985334 ⟨49999994,40516127,8915527,561925,6427⟩ (by decide +kernel)
  let h59 := fall (l30) (r30) h58 78668401 ⟨34985328,46495605,16758707,1728063,32297⟩ (by decide +kernel)
  let h60 := fall (l29) (r29) h59 75466682 ⟨28668367,47365060,21194222,2709636,62715⟩ (by decide +kernel)
  let h61 := fall (l28) (r28) h60 73661469 ⟨25466676,47291989,23750036,3403133,88166⟩ (by decide +kernel)
  let h62 := fall (l27) (r27) h61 72059134 ⟨23661464,45902107,25645917,4592525,197987⟩ (by decide +kernel)
  let h63 := fall (l26) (r26) h62 70652151 ⟨22059128,44768851,27210233,5645073,316715⟩ (by decide +kernel)
  let h64 := fall (l25) (r25) h63 69400595 ⟨20652146,43777367,28530904,6599887,439696⟩ (by decide +kernel)
  let h65 := fall (l24) (r24) h64 68264785 ⟨19400590,42873508,29675720,7484816,565366⟩ (by decide +kernel)
  let h66 := fall (l23) (r23) h65 67210754 ⟨18264780,42023764,30694959,8322686,693811⟩ (by decide +kernel)
  let h67 := fall (l22) (r22) h66 66209474 ⟨17210749,41202691,31626486,9133855,826219⟩ (by decide +kernel)
  let h68 := fall (l21) (r21) h67 65234670 ⟨16209469,40387481,32500079,9938203,964768⟩ (by decide +kernel)
  let h69 := fall (l20) (r20) h68 64260161 ⟨15234665,39554329,33340831,10757335,1112840⟩ (by decide +kernel)
  let h70 := fall (l19) (r19) h69 63256471 ⟨14260156,38674577,34171911,11617707,1275649⟩ (by decide +kernel)
  let h71 := fall (l18) (r18) h70 62185699 ⟨13256466,37708933,35017145,12555843,1461613⟩ (by decide +kernel)
  let h72 := fall (l17) (r17) h71 60992237 ⟨12185694,36596704,35903819,13628422,1685361⟩ (by decide +kernel)
  let h73 := fall (l16) (r16) h72 59583067 ⟨10992232,35232516,36865615,14934562,1975075⟩ (by decide +kernel)
  let h74 := fall (l15) (r15) h73 57778437 ⟨9583062,33407607,37942748,16673183,2393400⟩ (by decide +kernel)
  let h75 := fall (l13) (r13) lo 62001308 ⟨12999995,37643237,35203869,12667803,1485096⟩ (by decide +kernel)
  let h76 := fall (l12) (r12) h75 60972219 ⟨12001303,36738853,36059713,13547679,1652452⟩ (by decide +kernel)
  let h77 := fall (l11) (r11) h76 59870179 ⟨10972214,35732054,36941396,14512906,1841430⟩ (by decide +kernel)
  let h78 := fall (l10) (r10) h77 58632397 ⟨9870174,34551483,37883202,15628039,2067102⟩ (by decide +kernel)
  let h79 := fall (l9) (r9) h78 57146694 ⟨8632392,33060781,38929298,17016269,2361260⟩ (by decide +kernel)
  let h80 := fall (l8) (r8) h79 55165274 ⟨7146689,30947252,40133597,18965390,2807072⟩ (by decide +kernel)
  let h83 := jump (l8) (r8) h80 h42 1981419 ⟨7146689,30947252,40133597,18965390,2807072⟩ ⟨8579840,33466520,39094048,16640964,2218628⟩ (by decide +kernel)
  let h84 := jump (l9) (r9) h79 h43 1485702 ⟨8632392,33060781,38929298,17016269,2361260⟩ ⟨9664736,34614999,38117128,15581179,2021958⟩ (by decide +kernel)
  let h85 := jump (l10) (r10) h78 h44 1237781 ⟨9870174,34551483,37883202,15628039,2067102⟩ ⟨10678614,35623210,37221106,14632662,1844408⟩ (by decide +kernel)
  let h86 := jump (l11) (r11) h77 h45 1102039 ⟨10972214,35732054,36941396,14512906,1841430⟩ ⟨11650639,36535590,36372582,13759982,1681207⟩ (by decide +kernel)
  let h87 := jump (l12) (r12) h76 h46 1029088 ⟨12001303,36738853,36059713,13547679,1652452⟩ ⟨12606269,37383700,35544920,12936556,1528555⟩ (by decide +kernel)
  let h88 := jump (l13) (r13) h75 h47 998691 ⟨12999995,37643237,35203869,12667803,1485096⟩ ⟨13570429,38191646,34713854,12140730,1383341⟩ (by decide +kernel)
  let h89 := jump (l14) (r14) lo h48 1003328 ⟨14003324,38488475,34344055,11833169,1330977⟩ ⟨14570671,38979309,33854009,11353103,1242908⟩ (by decide +kernel)
  let h90 := jump (l15) (r15) h74 h49 1804629 ⟨9583062,33407607,37942748,16673183,2393400⟩ ⟨15641219,39764368,32935177,10554366,1104870⟩ (by decide +kernel)
  let h91 := jump (l16) (r16) h73 h50 1409169 ⟨10992232,35232516,36865615,14934562,1975075⟩ ⟨16829267,40563442,31917171,9723156,966964⟩ (by decide +kernel)
  let h92 := jump (l17) (r17) h72 h51 1376947 ⟨12185694,36596704,35903819,13628422,1685361⟩ ⟨18206214,41392072,30741260,8833492,826962⟩ (by decide +kernel)
  let h93 := jump (l18) (r18) h71 h52 1683726 ⟨13256466,37708933,35017145,12555843,1461613⟩ ⟨19889940,42261696,29314354,7851316,682694⟩ (by decide +kernel)
  let h98 := advance (l8) h79 h83 87352 5393220 4622760 (by decide +kernel)
  let h99 := advance h98 h78 h84 93389 3805014 3313105 (by decide +kernel)
  let h100 := advance h99 h77 h85 98666 3025024 2662263 (by decide +kernel)
  let h101 := advance h100 h76 h86 103503 2589770 2297688 (by decide +kernel)
  let h102 := advance h101 h75 h87 108103 2335718 2085916 (by decide +kernel)
  let h110 := retreat (r19) h52 h93 139613 5737087 5295772 (by decide +kernel)
  let h111 := retreat h110 h51 h92 148518 4471360 4151091 (by decide +kernel)
  let h112 := retreat h111 h50 h91 157601 4397424 4101337 (by decide +kernel)
  let h113 := retreat h112 h49 h90 167523 5438696 5093603 (by decide +kernel)
  let h114 := retreat h113 h48 h89 175219 2929001 2754159 (by decide +kernel)
  let h115 := retreat h114 h47 h88 182960 2832394 2670745 (by decide +kernel)
  let h116 := retreat h115 h46 h87 190915 2838605 2683456 (by decide +kernel)
  let h117 := retreat h116 h45 h86 199269 2957562 2802646 (by decide +kernel)
  let h118 := retreat h117 h44 h85 208221 3230869 3068732 (by decide +kernel)
  let h119 := retreat h118 h43 h84 217905 3767861 3586906 (by decide +kernel)
  let h120 := rise h98 h119 h43 59581004 ⟨9581000,34671790,38227066,15525874,1994270⟩ (by decide +kernel)
  let h121 := rise h99 h118 h120 60461442 ⟨10461438,35648612,37457206,14618016,1814728⟩ (by decide +kernel)
  let h122 := rise h100 h117 h121 61258622 ⟨11258618,36485536,36760738,13833212,1661896⟩ (by decide +kernel)
  let h123 := rise h101 h116 h122 62002321 ⟨12002317,37223062,36110218,13135598,1528805⟩ (by decide +kernel)
  let h124 := rise h102 h115 h123 62716374 ⟨12716370,37892475,35484831,12496717,1409607⟩ (by decide +kernel)
  exact stop lo h124 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
lemma case14 {p : Track} (hi : Hi p 14 63000000) (lo : Lo p 15 63000000) : False := by
  let l4 : Left p 4 40000 := p.left 4 (by decide) (by decide)
  let r4 : Right p 4 280000 := p.right 4 (by decide) (by decide)
  let l5 : Left p 5 50000 := p.left 5 (by decide) (by decide)
  let r5 : Right p 5 270000 := p.right 5 (by decide) (by decide)
  let l6 : Left p 6 60000 := p.left 6 (by decide) (by decide)
  let r6 : Right p 6 260000 := p.right 6 (by decide) (by decide)
  let l7 : Left p 7 70000 := p.left 7 (by decide) (by decide)
  let r7 : Right p 7 250000 := p.right 7 (by decide) (by decide)
  let l8 : Left p 8 80000 := p.left 8 (by decide) (by decide)
  let r8 : Right p 8 240000 := p.right 8 (by decide) (by decide)
  let l9 : Left p 9 90000 := p.left 9 (by decide) (by decide)
  let r9 : Right p 9 230000 := p.right 9 (by decide) (by decide)
  let l10 : Left p 10 100000 := p.left 10 (by decide) (by decide)
  let r10 : Right p 10 220000 := p.right 10 (by decide) (by decide)
  let l11 : Left p 11 110000 := p.left 11 (by decide) (by decide)
  let r11 : Right p 11 210000 := p.right 11 (by decide) (by decide)
  let l12 : Left p 12 120000 := p.left 12 (by decide) (by decide)
  let r12 : Right p 12 200000 := p.right 12 (by decide) (by decide)
  let l13 : Left p 13 130000 := p.left 13 (by decide) (by decide)
  let r13 : Right p 13 190000 := p.right 13 (by decide) (by decide)
  let l14 : Left p 14 140000 := p.left 14 (by decide) (by decide)
  let r14 : Right p 14 180000 := p.right 14 (by decide) (by decide)
  let l15 : Left p 15 150000 := p.left 15 (by decide) (by decide)
  let r15 : Right p 15 170000 := p.right 15 (by decide) (by decide)
  let l16 : Left p 16 160000 := p.left 16 (by decide) (by decide)
  let r16 : Right p 16 160000 := p.right 16 (by decide) (by decide)
  let l17 : Left p 17 170000 := p.left 17 (by decide) (by decide)
  let r17 : Right p 17 150000 := p.right 17 (by decide) (by decide)
  let l18 : Left p 18 180000 := p.left 18 (by decide) (by decide)
  let r18 : Right p 18 140000 := p.right 18 (by decide) (by decide)
  let l19 : Left p 19 190000 := p.left 19 (by decide) (by decide)
  let r19 : Right p 19 130000 := p.right 19 (by decide) (by decide)
  let l20 : Left p 20 200000 := p.left 20 (by decide) (by decide)
  let r20 : Right p 20 120000 := p.right 20 (by decide) (by decide)
  let l21 : Left p 21 210000 := p.left 21 (by decide) (by decide)
  let r21 : Right p 21 110000 := p.right 21 (by decide) (by decide)
  let l22 : Left p 22 220000 := p.left 22 (by decide) (by decide)
  let r22 : Right p 22 100000 := p.right 22 (by decide) (by decide)
  let l23 : Left p 23 230000 := p.left 23 (by decide) (by decide)
  let r23 : Right p 23 90000 := p.right 23 (by decide) (by decide)
  let l24 : Left p 24 240000 := p.left 24 (by decide) (by decide)
  let r24 : Right p 24 80000 := p.right 24 (by decide) (by decide)
  let l25 : Left p 25 250000 := p.left 25 (by decide) (by decide)
  let r25 : Right p 25 70000 := p.right 25 (by decide) (by decide)
  let l26 : Left p 26 260000 := p.left 26 (by decide) (by decide)
  let r26 : Right p 26 60000 := p.right 26 (by decide) (by decide)
  let l27 : Left p 27 270000 := p.left 27 (by decide) (by decide)
  let r27 : Right p 27 50000 := p.right 27 (by decide) (by decide)
  let l28 : Left p 28 280000 := p.left 28 (by decide) (by decide)
  let r28 : Right p 28 40000 := p.right 28 (by decide) (by decide)
  let l29 : Left p 29 290000 := p.left 29 (by decide) (by decide)
  let r29 : Right p 29 40000 := p.right 29 (by decide) (by decide)
  let l30 : Left p 30 300000 := p.left 30 (by decide) (by decide)
  let r30 : Right p 30 40000 := p.right 30 (by decide) (by decide)
  let l31 : Left p 31 310000 := p.left 31 (by decide) (by decide)
  let r31 : Right p 31 40000 := p.right 31 (by decide) (by decide)
  let base4 : Hi p 4 50000004 := p.base
  let end32 : Lo p 32 100000000 := p.full.ge
  let h125 := rise (l4) (r4) base4 52505975 ⟨2505971,25121407,45532445,23547021,3293156⟩ (by decide +kernel)
  let h126 := rise (l5) (r5) h125 54448675 ⟨4448671,28244955,43172107,21150137,2984130⟩ (by decide +kernel)
  let h127 := rise (l6) (r6) h126 56035228 ⟨6035224,30436427,41510245,19324033,2694071⟩ (by decide +kernel)
  let h128 := rise (l7) (r7) h127 57386995 ⟨7386991,32110450,40199424,17862750,2440385⟩ (by decide +kernel)
  let h129 := rise (l8) (r8) h128 58579844 ⟨8579840,33466520,39094048,16640964,2218628⟩ (by decide +kernel)
  let h130 := rise (l9) (r9) h129 59664740 ⟨9664736,34614999,38117128,15581179,2021958⟩ (by decide +kernel)
  let h131 := rise (l10) (r10) h130 60678618 ⟨10678614,35623210,37221106,14632662,1844408⟩ (by decide +kernel)
  let h132 := rise (l11) (r11) h131 61650643 ⟨11650639,36535590,36372582,13759982,1681207⟩ (by decide +kernel)
  let h133 := rise (l12) (r12) h132 62606273 ⟨12606269,37383700,35544920,12936556,1528555⟩ (by decide +kernel)
  let h134 := rise (l14) (r14) hi 64003328 ⟨14003324,38488475,34344055,11833169,1330977⟩ (by decide +kernel)
  let h135 := rise (l15) (r15) h134 65046317 ⟨15046313,39304518,33450086,11014334,1184749⟩ (by decide +kernel)
  let h136 := rise (l16) (r16) h135 66170662 ⟨16170658,40114758,32486336,10185690,1042558⟩ (by decide +kernel)
  let h137 := rise (l17) (r17) h136 67433575 ⟨17433571,40939143,31404954,9321027,901305⟩ (by decide +kernel)
  let h138 := rise (l18) (r18) h137 68923045 ⟨18923041,41794424,30134626,8389612,758297⟩ (by decide +kernel)
  let h139 := rise (l19) (r19) h138 70788645 ⟨20788641,42689037,28559391,7351723,611208⟩ (by decide +kernel)
  let h144 := fall (l31) (r31) end32 84985334 ⟨49999994,40516127,8915527,561925,6427⟩ (by decide +kernel)
  let h145 := fall (l30) (r30) h144 78668401 ⟨34985328,46495605,16758707,1728063,32297⟩ (by decide +kernel)
  let h146 := fall (l29) (r29) h145 75466682 ⟨28668367,47365060,21194222,2709636,62715⟩ (by decide +kernel)
  let h147 := fall (l28) (r28) h146 73661469 ⟨25466676,47291989,23750036,3403133,88166⟩ (by decide +kernel)
  let h148 := fall (l27) (r27) h147 72059134 ⟨23661464,45902107,25645917,4592525,197987⟩ (by decide +kernel)
  let h149 := fall (l26) (r26) h148 70652151 ⟨22059128,44768851,27210233,5645073,316715⟩ (by decide +kernel)
  let h150 := fall (l25) (r25) h149 69400595 ⟨20652146,43777367,28530904,6599887,439696⟩ (by decide +kernel)
  let h151 := fall (l24) (r24) h150 68264785 ⟨19400590,42873508,29675720,7484816,565366⟩ (by decide +kernel)
  let h152 := fall (l23) (r23) h151 67210754 ⟨18264780,42023764,30694959,8322686,693811⟩ (by decide +kernel)
  let h153 := fall (l22) (r22) h152 66209474 ⟨17210749,41202691,31626486,9133855,826219⟩ (by decide +kernel)
  let h154 := fall (l21) (r21) h153 65234670 ⟨16209469,40387481,32500079,9938203,964768⟩ (by decide +kernel)
  let h155 := fall (l20) (r20) h154 64260161 ⟨15234665,39554329,33340831,10757335,1112840⟩ (by decide +kernel)
  let h156 := fall (l19) (r19) h155 63256471 ⟨14260156,38674577,34171911,11617707,1275649⟩ (by decide +kernel)
  let h157 := fall (l18) (r18) h156 62185699 ⟨13256466,37708933,35017145,12555843,1461613⟩ (by decide +kernel)
  let h158 := fall (l17) (r17) h157 60992237 ⟨12185694,36596704,35903819,13628422,1685361⟩ (by decide +kernel)
  let h159 := fall (l16) (r16) h158 59583067 ⟨10992232,35232516,36865615,14934562,1975075⟩ (by decide +kernel)
  let h160 := fall (l14) (r14) lo 61946814 ⟨12999995,37545103,35203411,12745145,1506346⟩ (by decide +kernel)
  let h161 := fall (l13) (r13) h160 60829172 ⟨11946809,36540077,36094970,13719281,1698863⟩ (by decide +kernel)
  let h162 := fall (l12) (r12) h161 59579760 ⟨10829167,35365742,37031390,14842366,1931335⟩ (by decide +kernel)
  let h163 := fall (l11) (r11) h162 58082744 ⟨9579755,33887381,38055128,16239557,2238179⟩ (by decide +kernel)
  let h164 := fall (l10) (r10) h163 56094927 ⟨8082739,31811176,39213799,18187626,2704660⟩ (by decide +kernel)
  let h165 := fall (l9) (r9) h164 52952449 ⟨6094922,28329088,40483538,21475768,3616684⟩ (by decide +kernel)
  let h168 := jump (l9) (r9) h165 h129 3142477 ⟨6094922,28329088,40483538,21475768,3616684⟩ ⟨9664736,34614999,38117128,15581179,2021958⟩ (by decide +kernel)
  let h169 := jump (l10) (r10) h164 h130 1987816 ⟨8082739,31811176,39213799,18187626,2704660⟩ ⟨10678614,35623210,37221106,14632662,1844408⟩ (by decide +kernel)
  let h170 := jump (l11) (r11) h163 h131 1497015 ⟨9579755,33887381,38055128,16239557,2238179⟩ ⟨11650639,36535590,36372582,13759982,1681207⟩ (by decide +kernel)
  let h171 := jump (l12) (r12) h162 h132 1249411 ⟨10829167,35365742,37031390,14842366,1931335⟩ ⟨12606269,37383700,35544920,12936556,1528555⟩ (by decide +kernel)
  let h172 := jump (l13) (r13) h161 h133 1117641 ⟨11946809,36540077,36094970,13719281,1698863⟩ ⟨13570429,38191646,34713854,12140730,1383341⟩ (by decide +kernel)
  let h173 := jump (l14) (r14) h160 hi 1053185 ⟨12999995,37545103,35203411,12745145,1506346⟩ ⟨14003324,38488475,34344055,11833169,1330977⟩ (by decide +kernel)
  let h174 := jump (l15) (r15) lo h134 1042989 ⟨14036289,38453495,34321148,11852063,1337005⟩ ⟨15046313,39304518,33450086,11014334,1184749⟩ (by decide +kernel)
  let h175 := jump (l16) (r16) h159 h135 1409169 ⟨10992232,35232516,36865615,14934562,1975075⟩ ⟨16170658,40114758,32486336,10185690,1042558⟩ (by decide +kernel)
  let h176 := jump (l17) (r17) h158 h136 1262913 ⟨12185694,36596704,35903819,13628422,1685361⟩ ⟨17433571,40939143,31404954,9321027,901305⟩ (by decide +kernel)
  let h177 := jump (l18) (r18) h157 h137 1489470 ⟨13256466,37708933,35017145,12555843,1461613⟩ ⟨18923041,41794424,30134626,8389612,758297⟩ (by decide +kernel)
  let h178 := jump (l19) (r19) h156 h138 1865600 ⟨14260156,38674577,34171911,11617707,1275649⟩ ⟨20788641,42689037,28559391,7351723,611208⟩ (by decide +kernel)
  let h179 := jump (l20) (r20) h155 h139 2523414 ⟨15234665,39554329,33340831,10757335,1112840⟩ ⟨23312055,43601038,26474904,6153438,458565⟩ (by decide +kernel)
  let h183 := advance (l9) h164 h168 99822 8662352 7579558 (by decide +kernel)
  let h184 := advance h183 h163 h169 107859 5071030 4506465 (by decide +kernel)
  let h185 := advance h184 h162 h170 114567 3616431 3246875 (by decide +kernel)
  let h186 := advance h185 h161 h171 120475 2891912 2615351 (by decide +kernel)
  let h187 := advance h186 h160 h172 125926 2494553 2268750 (by decide +kernel)
  let h188 := advance h187 lo h173 131155 2274892 2078655 (by decide +kernel)
  let h189 := advance h188 h159 h174 136905 2465415 2261922 (by decide +kernel)
  let h190 := advance h189 h158 h175 144078 3187581 2936402 (by decide +kernel)
  let h191 := advance h190 h157 h176 150762 2752464 2547175 (by decide +kernel)
  let h192 := advance h191 h156 h177 158316 3143346 2920036 (by decide +kernel)
  let h193 := advance h192 h155 h178 167044 3821584 3563919 (by decide +kernel)
  let h194 := advance h193 h154 h179 176922 5023698 4703806 (by decide +kernel)
  let h195 := retreat (r20) h138 h178 129780 6548906 6003163 (by decide +kernel)
  let h196 := retreat h195 h137 h177 138836 4955474 4573637 (by decide +kernel)
  let h197 := retreat h196 h136 h176 147227 4022952 3733189 (by decide +kernel)
  let h198 := retreat h197 h135 h175 156204 4325319 4031533 (by decide +kernel)
  let h199 := retreat h198 h134 h174 163847 3095640 2897460 (by decide +kernel)
  let h200 := retreat h199 hi h173 171610 3031464 2846446 (by decide +kernel)
  let h201 := retreat h200 h133 h172 179816 3173789 2988847 (by decide +kernel)
  let h202 := retreat h201 h132 h171 188625 3449826 3257972 (by decide +kernel)
  let h203 := retreat h202 h131 h170 198220 4020264 3807128 (by decide +kernel)
  let h204 := rise h183 (r10) h130 60675581 ⟨10675577,35625506,37224633,14630868,1843416⟩ (by decide +kernel)
  let h205 := rise h184 h203 h204 61585718 ⟨11585714,36581241,36447556,13720633,1664856⟩ (by decide +kernel)
  let h206 := rise h185 h202 h205 62446451 ⟨12446447,37407190,35702820,12929874,1513669⟩ (by decide +kernel)
  let h207 := rise h187 h200 hi 63839979 ⟨13839975,38637579,34496685,11733993,1291768⟩ (by decide +kernel)
  let h208 := rise h188 h199 h207 64695485 ⟨14695481,39343922,33753113,11040000,1167484⟩ (by decide +kernel)
  let h209 := rise h189 h198 h208 65602579 ⟨15602575,40029968,32963981,10353774,1049702⟩ (by decide +kernel)
  let h210 := rise h190 h197 h209 66602318 ⟨16602314,40720624,32096142,9646904,934016⟩ (by decide +kernel)
  let h211 := rise h191 h196 h210 67744691 ⟨17744687,41442539,31105821,8891265,815688⟩ (by decide +kernel)
  let h212 := rise h192 h195 h211 69110958 ⟨19110954,42205707,29928046,8061735,693558⟩ (by decide +kernel)
  let h213 := rise h193 (r20) h212 70837256 ⟨20837252,43020751,28455948,7120675,565374⟩ (by decide +kernel)
  let h218 := fall h194 (r21) h153 65354310 ⟨16209469,40615115,32482563,9768893,923960⟩ (by decide +kernel)
  let h219 := fall h193 (r20) h218 64513810 ⟨15354305,39905588,33227288,10466680,1046139⟩ (by decide +kernel)
  let h220 := fall h192 h195 h219 63668599 ⟨14513805,39176951,33954582,11179159,1175503⟩ (by decide +kernel)
  let h221 := fall h191 h196 h220 62795996 ⟨13668594,38406421,34681758,11926829,1316398⟩ (by decide +kernel)
  let h222 := fall h190 h197 h221 61863761 ⟨12795991,37558349,35426782,12742469,1476409⟩ (by decide +kernel)
  let h223 := fall h189 h198 h222 60827335 ⟨11863756,36585598,36212925,13671672,1666049⟩ (by decide +kernel)
  let h224 := fall h187 h200 lo 62119727 ⟨12999995,37842096,35228971,12494698,1434240⟩ (by decide +kernel)
  let h225 := fall h186 h201 h224 61177168 ⟨12119722,36980612,35984027,13319894,1595745⟩ (by decide +kernel)
  let h226 := fall h185 h202 h225 60122125 ⟨11177163,35981181,36783828,14268649,1789179⟩ (by decide +kernel)
  let h227 := fall h184 h203 h226 58878213 ⟨10122120,34758632,37664148,15420180,2034920⟩ (by decide +kernel)
  let h228 := fall h183 (r10) h227 57276755 ⟨8878208,33105262,38651693,16975016,2389821⟩ (by decide +kernel)
  let h229 := fall (l9) (r9) h228 55047474 ⟨7276750,30716362,39864243,19205324,2937321⟩ (by decide +kernel)
  let h233 := jump (l9) (r9) h229 h129 2229280 ⟨7276750,30716362,39864243,19205324,2937321⟩ ⟨9664736,34614999,38117128,15581179,2021958⟩ (by decide +kernel)
  let h234 := jump h183 (r10) h228 h130 1601457 ⟨8878208,33105262,38651693,16975016,2389821⟩ ⟨10675577,35625506,37224633,14630868,1843416⟩ (by decide +kernel)
  let h235 := jump h184 h203 h227 h204 1243911 ⟨10122120,34758632,37664148,15420180,2034920⟩ ⟨11585714,36581241,36447556,13720633,1664856⟩ (by decide +kernel)
  let h236 := jump h185 h202 h226 h205 1055042 ⟨11177163,35981181,36783828,14268649,1789179⟩ ⟨12446447,37407190,35702820,12929874,1513669⟩ (by decide +kernel)
  let h237 := jump h186 h201 h225 h206 942558 ⟨12119722,36980612,35984027,13319894,1595745⟩ ⟨13281825,38168581,34979096,12194569,1375929⟩ (by decide +kernel)
  let h238 := jump h187 h200 h224 hi 880272 ⟨12999995,37842096,35228971,12494698,1434240⟩ ⟨13839975,38637579,34496685,11733993,1291768⟩ (by decide +kernel)
  let h239 := jump h188 h199 lo h207 855796 ⟨13855792,38617922,34489646,11743774,1292866⟩ ⟨14695481,39343922,33753113,11040000,1167484⟩ (by decide +kernel)
  let h240 := jump h189 h198 h223 h208 1036425 ⟨11863756,36585598,36212925,13671672,1666049⟩ ⟨15602575,40029968,32963981,10353774,1049702⟩ (by decide +kernel)
  let h241 := jump h190 h197 h222 h209 999739 ⟨12795991,37558349,35426782,12742469,1476409⟩ ⟨16602314,40720624,32096142,9646904,934016⟩ (by decide +kernel)
  let h242 := jump h191 h196 h221 h210 1142373 ⟨13668594,38406421,34681758,11926829,1316398⟩ ⟨17744687,41442539,31105821,8891265,815688⟩ (by decide +kernel)
  let h243 := jump h192 h195 h220 h211 1366267 ⟨14513805,39176951,33954582,11179159,1175503⟩ ⟨19110954,42205707,29928046,8061735,693558⟩ (by decide +kernel)
  let h244 := jump h193 (r20) h219 h212 1726298 ⟨15354305,39905588,33227288,10466680,1046139⟩ ⟨20837252,43020751,28455948,7120675,565374⟩ (by decide +kernel)
  let h245 := jump h194 (r21) h218 h213 2342531 ⟨16209469,40615115,32482563,9768893,923960⟩ ⟨23179783,43869465,26500806,6019885,430061⟩ (by decide +kernel)
  let h248 := advance (l9) h228 h233 98336 5920086 5180075 (by decide +kernel)
  let h249 := advance h248 h227 h234 105123 3997905 3545325 (by decide +kernel)
  let h250 := advance h249 h226 h235 110790 2968306 2656256 (by decide +kernel)
  let h251 := advance h250 h225 h236 115796 2428154 2187241 (by decide +kernel)
  let h252 := advance h251 h224 h237 120388 2103230 1904429 (by decide +kernel)
  let h253 := advance h252 lo h238 124750 1910446 1737379 (by decide +kernel)
  let h254 := advance h253 h223 h239 129340 1962528 1791501 (by decide +kernel)
  let h255 := advance h254 h222 h240 134726 2301477 2108626 (by decide +kernel)
  let h256 := advance h255 h221 h241 139995 2156739 1983820 (by decide +kernel)
  let h257 := advance h256 h220 h242 145900 2400349 2215699 (by decide +kernel)
  let h258 := advance h257 h219 h243 152724 2799251 2593272 (by decide +kernel)
  let h259 := advance h258 h218 h244 160801 3450124 3208390 (by decide +kernel)
  let h260 := advance h259 h153 h245 170317 4566128 4263336 (by decide +kernel)
  let h261 := retreat (r22) h213 h245 109997 8925129 8032616 (by decide +kernel)
  let h262 := retreat h261 h212 h244 119309 6147595 5588707 (by decide +kernel)
  let h263 := retreat h262 h211 h243 127692 4623297 4235790 (by decide +kernel)
  let h264 := retreat h263 h210 h242 135301 3711149 3420516 (by decide +kernel)
  let h265 := retreat h264 h209 h241 142342 3138393 2906436 (by decide +kernel)
  let h266 := retreat h265 h208 h240 149649 3157498 2935673 (by decide +kernel)
  let h267 := retreat h266 h207 h239 156108 2536167 2366692 (by decide +kernel)
  let h268 := retreat h267 hi h238 162770 2541947 2379114 (by decide +kernel)
  let h269 := retreat h268 h206 h237 169876 2674197 2509904 (by decide +kernel)
  let h270 := retreat h269 h205 h236 177620 2918273 2746484 (by decide +kernel)
  let h271 := retreat h270 h204 h235 186243 3351916 3163203 (by decide +kernel)
  let h272 := retreat h271 h130 h234 195932 4195643 3970365 (by decide +kernel)
  let h273 := rise h248 h272 h130 60588983 ⟨10588979,35687080,37336907,14567990,1819044⟩ (by decide +kernel)
  let h274 := rise h249 h271 h273 61434298 ⟨11434294,36555910,36601358,13748310,1660128⟩ (by decide +kernel)
  let h275 := rise h250 h270 h274 62222105 ⟨12222101,37335989,35916703,13007415,1517792⟩ (by decide +kernel)
  let h276 := rise h251 h269 h275 62975664 ⟨12975660,38045633,35260182,12328517,1390008⟩ (by decide +kernel)
  let h277 := rise h252 h268 h276 63716887 ⟨13716883,38706261,34612511,11691319,1273026⟩ (by decide +kernel)
  let h278 := rise h253 h267 h277 64467670 ⟨14467666,39336575,33954874,11077411,1163474⟩ (by decide +kernel)
  let h279 := rise h254 h266 h278 65254647 ⟨15254643,39950490,33264781,10471076,1059010⟩ (by decide +kernel)
  let h280 := rise h255 h265 h279 66107289 ⟨16107285,40567490,32518065,9850848,956312⟩ (by decide +kernel)
  let h281 := rise h256 h264 h280 67061313 ⟨17061309,41207079,31683129,9196425,852058⟩ (by decide +kernel)
  let h282 := rise h257 h263 h281 68170113 ⟨18170109,41881747,30716128,8487319,744697⟩ (by decide +kernel)
  let h283 := rise h258 h262 h282 69516581 ⟨19516577,42606703,29549384,7695267,632069⟩ (by decide +kernel)
  let h284 := rise h259 h261 h283 71241144 ⟨21241140,43391509,28072206,6782825,512320⟩ (by decide +kernel)
  let h289 := fall h260 (r22) h152 66378922 ⟨17210749,41537172,31582912,8895352,773815⟩ (by decide +kernel)
  let h290 := fall h259 h261 h289 65584560 ⟨16378917,40882433,32317159,9540955,880536⟩ (by decide +kernel)
  let h291 := fall h258 h262 h290 64816796 ⟨15584555,40243754,33014051,10169600,988040⟩ (by decide +kernel)
  let h292 := fall h257 h263 h291 64062209 ⟨14816791,39605821,33685135,10793939,1098314⟩ (by decide +kernel)
  let h293 := fall h256 h264 h292 63303118 ⟨14062204,38948908,34342662,11431608,1214618⟩ (by decide +kernel)
  let h294 := fall h255 h265 h293 62517001 ⟨13303113,38249365,35001436,12104585,1341501⟩ (by decide +kernel)
  let h295 := fall h254 h266 h294 61675663 ⟨12516996,37478732,35678962,12840548,1484762⟩ (by decide +kernel)
  let h296 := fall h252 h268 lo 62224625 ⟨12999995,38023516,35244185,12339602,1392702⟩ (by decide +kernel)
  let h297 := fall h251 h269 h296 61399992 ⟨12224620,37270244,35916458,13057840,1530838⟩ (by decide +kernel)
  let h298 := fall h250 h270 h297 60489807 ⟨11399987,36412728,36625961,13869174,1692150⟩ (by decide +kernel)
  let h299 := fall h249 h271 h298 59441959 ⟨10489802,35393733,37400446,14826537,1889482⟩ (by decide +kernel)
  let h300 := fall h248 h272 h299 58175482 ⟨9441954,34121004,38278246,16014608,2144188⟩ (by decide +kernel)
  let h301 := fall (l9) (r9) h300 56469700 ⟨8175477,32312129,39264452,17711601,2536341⟩ (by decide +kernel)
  let h302 := fall (l8) (r8) h301 53992478 ⟨6469695,29593090,40538306,20235250,3163659⟩ (by decide +kernel)
  let h304 := jump (l8) (r8) h302 h128 2477221 ⟨6469695,29593090,40538306,20235250,3163659⟩ ⟨8579840,33466520,39094048,16640964,2218628⟩ (by decide +kernel)
  let h305 := jump (l9) (r9) h301 h129 1705781 ⟨8175477,32312129,39264452,17711601,2536341⟩ ⟨9664736,34614999,38117128,15581179,2021958⟩ (by decide +kernel)
  let h306 := jump h248 h272 h300 h130 1266476 ⟨9441954,34121004,38278246,16014608,2144188⟩ ⟨10588979,35687080,37336907,14567990,1819044⟩ (by decide +kernel)
  let h307 := jump h249 h271 h299 h273 1047847 ⟨10489802,35393733,37400446,14826537,1889482⟩ ⟨11434294,36555910,36601358,13748310,1660128⟩ (by decide +kernel)
  let h308 := jump h250 h270 h298 h274 910184 ⟨11399987,36412728,36625961,13869174,1692150⟩ ⟨12222101,37335989,35916703,13007415,1517792⟩ (by decide +kernel)
  let h309 := jump h251 h269 h297 h275 824632 ⟨12224620,37270244,35916458,13057840,1530838⟩ ⟨12975660,38045633,35260182,12328517,1390008⟩ (by decide +kernel)
  let h310 := jump h252 h268 h296 h276 775374 ⟨12999995,38023516,35244185,12339602,1392702⟩ ⟨13716883,38706261,34612511,11691319,1273026⟩ (by decide +kernel)
  let h311 := jump h253 h267 lo h277 754515 ⟨13754511,38709883,34586450,11679407,1269749⟩ ⟨14467666,39336575,33954874,11077411,1163474⟩ (by decide +kernel)
  let h312 := jump h254 h266 h295 h278 841337 ⟨12516996,37478732,35678962,12840548,1484762⟩ ⟨15254643,39950490,33264781,10471076,1059010⟩ (by decide +kernel)
  let h313 := jump h255 h265 h294 h279 852642 ⟨13303113,38249365,35001436,12104585,1341501⟩ ⟨16107285,40567490,32518065,9850848,956312⟩ (by decide +kernel)
  let h314 := jump h256 h264 h293 h280 954024 ⟨14062204,38948908,34342662,11431608,1214618⟩ ⟨17061309,41207079,31683129,9196425,852058⟩ (by decide +kernel)
  let h315 := jump h257 h263 h292 h281 1108800 ⟨14816791,39605821,33685135,10793939,1098314⟩ ⟨18170109,41881747,30716128,8487319,744697⟩ (by decide +kernel)
  let h316 := jump h258 h262 h291 h282 1346468 ⟨15584555,40243754,33014051,10169600,988040⟩ ⟨19516577,42606703,29549384,7695267,632069⟩ (by decide +kernel)
  let h317 := jump h259 h261 h290 h283 1724563 ⟨16378917,40882433,32317159,9540955,880536⟩ ⟨21241140,43391509,28072206,6782825,512320⟩ (by decide +kernel)
  let h318 := jump h260 (r22) h289 h284 2368879 ⟨17210749,41537172,31582912,8895352,773815⟩ ⟨23610019,44215807,26087771,5701537,384866⟩ (by decide +kernel)
  let h320 := advance (l8) h301 h304 88556 6887796 5903825 (by decide +kernel)
  let h321 := advance h320 h300 h305 95370 4418769 3856269 (by decide +kernel)
  let h322 := advance h321 h299 h306 100870 3123758 2757849 (by decide +kernel)
  let h323 := advance h322 h298 h307 105627 2488220 2214398 (by decide +kernel)
  let h324 := advance h323 h297 h308 109884 2094398 1875380 (by decide +kernel)
  let h325 := advance h324 h296 h309 113821 1846311 1661465 (by decide +kernel)
  let h326 := advance h325 lo h310 117576 1693458 1530344 (by decide +kernel)
  let h327 := advance h326 h295 h311 121446 1701076 1542948 (by decide +kernel)
  let h328 := advance h327 h294 h312 125714 1847706 1681912 (by decide +kernel)
  let h329 := advance h328 h293 h313 130060 1827458 1669529 (by decide +kernel)
  let h330 := advance h329 h292 h314 134875 1998172 1831740 (by decide +kernel)
  let h331 := advance h330 h291 h315 140372 2270379 2088566 (by decide +kernel)
  let h332 := advance h331 h290 h316 146835 2694980 2488265 (by decide +kernel)
  let h333 := advance h332 h289 h317 154616 3372247 3125800 (by decide +kernel)
  let h334 := advance h333 h152 h318 163963 4521690 4209021 (by decide +kernel)
  let h335 := retreat (r23) h284 h318 99947 9266673 8237042 (by decide +kernel)
  let h336 := retreat h335 h283 h317 108994 6286350 5657381 (by decide +kernel)
  let h337 := retreat h336 h282 h316 117007 4657520 4230201 (by decide +kernel)
  let h338 := retreat h337 h281 h315 124172 3680838 3366255 (by decide +kernel)
  let h339 := retreat h338 h280 h314 130700 3061380 2814836 (by decide +kernel)
  let h340 := retreat h339 h279 h313 136780 2657287 2453975 (by decide +kernel)
  let h341 := retreat h340 h278 h312 142874 2554574 2367808 (by decide +kernel)
  let h342 := retreat h341 h277 h311 148543 2236026 2079522 (by decide +kernel)
  let h343 := retreat h342 h276 h310 154396 2245389 2094228 (by decide +kernel)
  let h344 := retreat h343 h275 h309 160598 2334014 2182843 (by decide +kernel)
  let h345 := retreat h344 h274 h308 167342 2516802 2360087 (by decide +kernel)
  let h346 := retreat h345 h273 h307 174857 2827748 2658767 (by decide +kernel)
  let h347 := retreat h346 h130 h306 183380 3330335 3139874 (by decide +kernel)
  let h348 := retreat h347 h129 h305 193132 4355766 4118239 (by decide +kernel)
  let h349 := rise h320 h348 h129 59547063 ⟨9547059,34690295,38283862,15492531,1986253⟩ (by decide +kernel)
  let h350 := rise h321 h347 h349 60402512 ⟨10402508,35632043,37532184,14617723,1815542⟩ (by decide +kernel)
  let h351 := rise h322 h346 h350 61168958 ⟨11168954,36452983,36862641,13850001,1665421⟩ (by decide +kernel)
  let h352 := rise h323 h345 h351 61872064 ⟨11872060,37173443,36247559,13172145,1534793⟩ (by decide +kernel)
  let h353 := rise h324 h344 h352 62533139 ⟨12533135,37820073,35667691,12560115,1418986⟩ (by decide +kernel)
  let h354 := rise h325 h343 h353 63170230 ⟨13170226,38414292,35107328,11994120,1314034⟩ (by decide +kernel)
  let h355 := rise h326 h342 h354 63799476 ⟨13799472,38973331,34552576,11457887,1216734⟩ (by decide +kernel)
  let h356 := rise h327 h341 h355 64438545 ⟨14438541,39509475,33988287,10938741,1124956⟩ (by decide +kernel)
  let h357 := rise h328 h340 h356 65104432 ⟨15104428,40038265,33400327,10421019,1035961⟩ (by decide +kernel)
  let h358 := rise h329 h339 h357 65815212 ⟨15815208,40573563,32772344,9891519,947366⟩ (by decide +kernel)
  let h359 := rise h330 h338 h358 66594027 ⟨16594023,41125973,32084590,9337657,857757⟩ (by decide +kernel)
  let h360 := rise h331 h337 h359 67471259 ⟨17471255,41708534,31310717,8744052,765442⟩ (by decide +kernel)
  let h361 := rise h332 h336 h360 68489252 ⟨18489248,42336009,30414046,8091925,668772⟩ (by decide +kernel)
  let h362 := rise h333 h335 h361 69710877 ⟨19710873,43025117,29340378,7357409,566223⟩ (by decide +kernel)
  let h368 := fall h334 (r23) h151 67422618 ⟨18264780,42458411,30614550,8027019,635240⟩ (by decide +kernel)
  let h369 := fall h333 h335 h368 66638816 ⟨17422613,41825486,31368672,8651010,732219⟩ (by decide +kernel)
  let h370 := fall h332 h336 h369 65907224 ⟨16638811,41236969,32064518,9233709,825993⟩ (by decide +kernel)
  let h371 := fall h331 h337 h370 65217993 ⟨15907219,40678288,32711337,9785558,917598⟩ (by decide +kernel)
  let h372 := fall h330 h338 h371 64558564 ⟨15217988,40134723,33319550,10319035,1008704⟩ (by decide +kernel)
  let h373 := fall h329 h339 h372 63915202 ⟨14558559,39592786,33900792,10846630,1101233⟩ (by decide +kernel)
  let h374 := fall h328 h340 h373 63273153 ⟨13915197,39038676,34467147,11381502,1197478⟩ (by decide +kernel)
  let h375 := fall h327 h341 h374 62616659 ⟨13273148,38458104,35030944,11937844,1299960⟩ (by decide +kernel)
  let h376 := fall h325 h343 lo 62352830 ⟨12999995,38247562,35258977,12150700,1342766⟩ (by decide +kernel)
  let h377 := fall h324 h344 h376 61673731 ⟨12352825,37630916,35827224,12736428,1452607⟩ (by decide +kernel)
  let h378 := fall h323 h345 h377 60941596 ⟨11673726,36949874,36421327,13379204,1575869⟩ (by decide +kernel)
  let h379 := fall h322 h346 h378 60129422 ⟨10941591,36176033,37059041,14105143,1718192⟩ (by decide +kernel)
  let h380 := fall h321 h347 h379 59200653 ⟨10129417,35269301,37763278,14950485,1887519⟩ (by decide +kernel)
  let h381 := fall h320 h348 h380 58110353 ⟨9200648,34181434,38568386,15957746,2091786⟩ (by decide +kernel)
  let h382 := fall (l8) (r8) h381 56693325 ⟨8110348,32688375,39456259,17354265,2390753⟩ (by decide +kernel)
  let h386 := jump (l8) (r8) h382 h128 1417027 ⟨8110348,32688375,39456259,17354265,2390753⟩ ⟨8579840,33466520,39094048,16640964,2218628⟩ (by decide +kernel)
  let h387 := jump h320 h348 h381 h129 1090299 ⟨9200648,34181434,38568386,15957746,2091786⟩ ⟨9547059,34690295,38283862,15492531,1986253⟩ (by decide +kernel)
  let h388 := jump h321 h347 h380 h349 928768 ⟨10129417,35269301,37763278,14950485,1887519⟩ ⟨10402508,35632043,37532184,14617723,1815542⟩ (by decide +kernel)
  let h389 := jump h322 h346 h379 h350 812173 ⟨10941591,36176033,37059041,14105143,1718192⟩ ⟨11168954,36452983,36862641,13850001,1665421⟩ (by decide +kernel)
  let h390 := jump h323 h345 h378 h351 732134 ⟨11673726,36949874,36421327,13379204,1575869⟩ ⟨11872060,37173443,36247559,13172145,1534793⟩ (by decide +kernel)
  let h391 := jump h324 h344 h377 h352 679098 ⟨12352825,37630916,35827224,12736428,1452607⟩ ⟨12533135,37820073,35667691,12560115,1418986⟩ (by decide +kernel)
  let h392 := jump h325 h343 h376 h353 647169 ⟨12999995,38247562,35258977,12150700,1342766⟩ ⟨13170226,38414292,35107328,11994120,1314034⟩ (by decide +kernel)
  let h393 := jump h326 h342 lo h354 632950 ⟨13632946,38820902,34701600,11602310,1242242⟩ ⟨13799472,38973331,34552576,11457887,1216734⟩ (by decide +kernel)
  let h394 := jump h327 h341 h375 h355 656493 ⟨13273148,38458104,35030944,11937844,1299960⟩ ⟨14438541,39509475,33988287,10938741,1124956⟩ (by decide +kernel)
  let h395 := jump h328 h340 h374 h356 665887 ⟨13915197,39038676,34467147,11381502,1197478⟩ ⟨15104428,40038265,33400327,10421019,1035961⟩ (by decide +kernel)
  let h396 := jump h329 h339 h373 h357 710780 ⟨14558559,39592786,33900792,10846630,1101233⟩ ⟨15815208,40573563,32772344,9891519,947366⟩ (by decide +kernel)
  let h397 := jump h330 h338 h372 h358 778815 ⟨15217988,40134723,33319550,10319035,1008704⟩ ⟨16594023,41125973,32084590,9337657,857757⟩ (by decide +kernel)
  let h398 := jump h331 h337 h371 h359 877232 ⟨15907219,40678288,32711337,9785558,917598⟩ ⟨17471255,41708534,31310717,8744052,765442⟩ (by decide +kernel)
  let h399 := jump h332 h336 h370 h360 1017993 ⟨16638811,41236969,32064518,9233709,825993⟩ ⟨18489248,42336009,30414046,8091925,668772⟩ (by decide +kernel)
  let h400 := jump h333 h335 h369 h361 1221625 ⟨17422613,41825486,31368672,8651010,732219⟩ ⟨19710873,43025117,29340378,7357409,566223⟩ (by decide +kernel)
  let h401 := jump h334 (r23) h368 h362 1529093 ⟨18264780,42458411,30614550,8027019,635240⟩ ⟨21239966,43789149,28002327,6511543,457015⟩ (by decide +kernel)
  let h402 := advance (l8) h381 h386 85605 3744747 3209783 (by decide +kernel)
  let h403 := advance h402 h380 h387 90180 2755409 2390961 (by decide +kernel)
  let h418 := retreat (r24) h362 h401 87689 5769514 5048324 (by decide +kernel)
  let h419 := retreat h418 h361 h400 94412 4375874 3876852 (by decide +kernel)
  let h420 := retreat h419 h360 h399 100386 3500263 3129519 (by decide +kernel)
  let h421 := retreat h420 h359 h398 105789 2916503 2625974 (by decide +kernel)
  let h422 := retreat h421 h358 h397 110767 2516092 2278251 (by decide +kernel)
  let h423 := retreat h422 h357 h396 115444 2239016 2036878 (by decide +kernel)
  let h424 := retreat h423 h356 h395 119927 2050080 1872497 (by decide +kernel)
  let h425 := retreat h424 h355 h394 124408 1978464 1813491 (by decide +kernel)
  let h426 := retreat h425 h354 h393 128801 1868799 1718583 (by decide +kernel)
  let h427 := retreat h426 h353 h392 133325 1872707 1727311 (by decide +kernel)
  let h428 := retreat h427 h352 h391 138083 1925528 1781104 (by decide +kernel)
  let h429 := retreat h428 h351 h390 143197 2032640 1885435 (by decide +kernel)
  let h430 := retreat h429 h350 h389 148813 2205061 2051073 (by decide +kernel)
  let h431 := retreat h430 h349 h388 155103 2461320 2295923 (by decide +kernel)
  let h432 := retreat h431 h129 h387 162236 2813700 2632291 (by decide +kernel)
  let h433 := retreat h432 h128 h386 170718 3543774 3325340 (by decide +kernel)
  let h434 := rise (l8) h433 h128 58413623 ⟨8413619,33553383,39366534,16500287,2166177⟩ (by decide +kernel)
  let h435 := rise h402 h432 h434 59253172 ⟨9253168,34618320,38627985,15530890,1969637⟩ (by decide +kernel)
  let h436 := rise h403 h431 h435 59959093 ⟨9959089,35471078,38006475,14750148,1813210⟩ (by decide +kernel)
  exact stop h379 h436 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
lemma case15 {p : Track} (hi : Hi p 15 63000000) (lo : Lo p 16 63000000) : False := by
  let l4 : Left p 4 40000 := p.left 4 (by decide) (by decide)
  let r4 : Right p 4 280000 := p.right 4 (by decide) (by decide)
  let l5 : Left p 5 50000 := p.left 5 (by decide) (by decide)
  let r5 : Right p 5 270000 := p.right 5 (by decide) (by decide)
  let l6 : Left p 6 60000 := p.left 6 (by decide) (by decide)
  let r6 : Right p 6 260000 := p.right 6 (by decide) (by decide)
  let l7 : Left p 7 70000 := p.left 7 (by decide) (by decide)
  let r7 : Right p 7 250000 := p.right 7 (by decide) (by decide)
  let l8 : Left p 8 80000 := p.left 8 (by decide) (by decide)
  let r8 : Right p 8 240000 := p.right 8 (by decide) (by decide)
  let l9 : Left p 9 90000 := p.left 9 (by decide) (by decide)
  let r9 : Right p 9 230000 := p.right 9 (by decide) (by decide)
  let l10 : Left p 10 100000 := p.left 10 (by decide) (by decide)
  let r10 : Right p 10 220000 := p.right 10 (by decide) (by decide)
  let l11 : Left p 11 110000 := p.left 11 (by decide) (by decide)
  let r11 : Right p 11 210000 := p.right 11 (by decide) (by decide)
  let l12 : Left p 12 120000 := p.left 12 (by decide) (by decide)
  let r12 : Right p 12 200000 := p.right 12 (by decide) (by decide)
  let l13 : Left p 13 130000 := p.left 13 (by decide) (by decide)
  let r13 : Right p 13 190000 := p.right 13 (by decide) (by decide)
  let l14 : Left p 14 140000 := p.left 14 (by decide) (by decide)
  let r14 : Right p 14 180000 := p.right 14 (by decide) (by decide)
  let l15 : Left p 15 150000 := p.left 15 (by decide) (by decide)
  let r15 : Right p 15 170000 := p.right 15 (by decide) (by decide)
  let l16 : Left p 16 160000 := p.left 16 (by decide) (by decide)
  let r16 : Right p 16 160000 := p.right 16 (by decide) (by decide)
  let l17 : Left p 17 170000 := p.left 17 (by decide) (by decide)
  let r17 : Right p 17 150000 := p.right 17 (by decide) (by decide)
  let l18 : Left p 18 180000 := p.left 18 (by decide) (by decide)
  let r18 : Right p 18 140000 := p.right 18 (by decide) (by decide)
  let l19 : Left p 19 190000 := p.left 19 (by decide) (by decide)
  let r19 : Right p 19 130000 := p.right 19 (by decide) (by decide)
  let l20 : Left p 20 200000 := p.left 20 (by decide) (by decide)
  let r20 : Right p 20 120000 := p.right 20 (by decide) (by decide)
  let l21 : Left p 21 210000 := p.left 21 (by decide) (by decide)
  let r21 : Right p 21 110000 := p.right 21 (by decide) (by decide)
  let l22 : Left p 22 220000 := p.left 22 (by decide) (by decide)
  let r22 : Right p 22 100000 := p.right 22 (by decide) (by decide)
  let l23 : Left p 23 230000 := p.left 23 (by decide) (by decide)
  let r23 : Right p 23 90000 := p.right 23 (by decide) (by decide)
  let l24 : Left p 24 240000 := p.left 24 (by decide) (by decide)
  let r24 : Right p 24 80000 := p.right 24 (by decide) (by decide)
  let l25 : Left p 25 250000 := p.left 25 (by decide) (by decide)
  let r25 : Right p 25 70000 := p.right 25 (by decide) (by decide)
  let l26 : Left p 26 260000 := p.left 26 (by decide) (by decide)
  let r26 : Right p 26 60000 := p.right 26 (by decide) (by decide)
  let l27 : Left p 27 270000 := p.left 27 (by decide) (by decide)
  let r27 : Right p 27 50000 := p.right 27 (by decide) (by decide)
  let l28 : Left p 28 280000 := p.left 28 (by decide) (by decide)
  let r28 : Right p 28 40000 := p.right 28 (by decide) (by decide)
  let l29 : Left p 29 290000 := p.left 29 (by decide) (by decide)
  let r29 : Right p 29 40000 := p.right 29 (by decide) (by decide)
  let l30 : Left p 30 300000 := p.left 30 (by decide) (by decide)
  let r30 : Right p 30 40000 := p.right 30 (by decide) (by decide)
  let l31 : Left p 31 310000 := p.left 31 (by decide) (by decide)
  let r31 : Right p 31 40000 := p.right 31 (by decide) (by decide)
  let base4 : Hi p 4 50000004 := p.base
  let end32 : Lo p 32 100000000 := p.full.ge
  let h437 := rise (l4) (r4) base4 52505975 ⟨2505971,25121407,45532445,23547021,3293156⟩ (by decide +kernel)
  let h438 := rise (l5) (r5) h437 54448675 ⟨4448671,28244955,43172107,21150137,2984130⟩ (by decide +kernel)
  let h439 := rise (l6) (r6) h438 56035228 ⟨6035224,30436427,41510245,19324033,2694071⟩ (by decide +kernel)
  let h440 := rise (l7) (r7) h439 57386995 ⟨7386991,32110450,40199424,17862750,2440385⟩ (by decide +kernel)
  let h441 := rise (l8) (r8) h440 58579844 ⟨8579840,33466520,39094048,16640964,2218628⟩ (by decide +kernel)
  let h442 := rise (l9) (r9) h441 59664740 ⟨9664736,34614999,38117128,15581179,2021958⟩ (by decide +kernel)
  let h443 := rise (l10) (r10) h442 60678618 ⟨10678614,35623210,37221106,14632662,1844408⟩ (by decide +kernel)
  let h444 := rise (l11) (r11) h443 61650643 ⟨11650639,36535590,36372582,13759982,1681207⟩ (by decide +kernel)
  let h445 := rise (l12) (r12) h444 62606273 ⟨12606269,37383700,35544920,12936556,1528555⟩ (by decide +kernel)
  let h446 := rise (l13) (r13) h445 63570433 ⟨13570429,38191646,34713854,12140730,1383341⟩ (by decide +kernel)
  let h447 := rise (l15) (r15) hi 64036293 ⟨14036289,38453495,34321148,11852063,1337005⟩ (by decide +kernel)
  let h448 := rise (l16) (r16) h447 65097185 ⟨15097181,39310244,33414554,10996608,1181413⟩ (by decide +kernel)
  let h449 := rise (l17) (r17) h448 66227343 ⟨16227339,40146988,32446331,10145758,1033584⟩ (by decide +kernel)
  let h450 := rise (l18) (r18) h449 67484420 ⟨17484416,40988485,31368422,9269409,889268⟩ (by decide +kernel)
  let h451 := rise (l19) (r19) h450 68954244 ⟨18954240,41854636,30110861,8335090,745173⟩ (by decide +kernel)
  let h452 := rise (l20) (r20) h451 70780311 ⟨20780307,42756726,28561314,7302942,598711⟩ (by decide +kernel)
  let h457 := fall (l31) (r31) end32 84985334 ⟨49999994,40516127,8915527,561925,6427⟩ (by decide +kernel)
  let h458 := fall (l30) (r30) h457 78668401 ⟨34985328,46495605,16758707,1728063,32297⟩ (by decide +kernel)
  let h459 := fall (l29) (r29) h458 75466682 ⟨28668367,47365060,21194222,2709636,62715⟩ (by decide +kernel)
  let h460 := fall (l28) (r28) h459 73661469 ⟨25466676,47291989,23750036,3403133,88166⟩ (by decide +kernel)
  let h461 := fall (l27) (r27) h460 72059134 ⟨23661464,45902107,25645917,4592525,197987⟩ (by decide +kernel)
  let h462 := fall (l26) (r26) h461 70652151 ⟨22059128,44768851,27210233,5645073,316715⟩ (by decide +kernel)
  let h463 := fall (l25) (r25) h462 69400595 ⟨20652146,43777367,28530904,6599887,439696⟩ (by decide +kernel)
  let h464 := fall (l24) (r24) h463 68264785 ⟨19400590,42873508,29675720,7484816,565366⟩ (by decide +kernel)
  let h465 := fall (l23) (r23) h464 67210754 ⟨18264780,42023764,30694959,8322686,693811⟩ (by decide +kernel)
  let h466 := fall (l22) (r22) h465 66209474 ⟨17210749,41202691,31626486,9133855,826219⟩ (by decide +kernel)
  let h467 := fall (l21) (r21) h466 65234670 ⟨16209469,40387481,32500079,9938203,964768⟩ (by decide +kernel)
  let h468 := fall (l20) (r20) h467 64260161 ⟨15234665,39554329,33340831,10757335,1112840⟩ (by decide +kernel)
  let h469 := fall (l19) (r19) h468 63256471 ⟨14260156,38674577,34171911,11617707,1275649⟩ (by decide +kernel)
  let h470 := fall (l18) (r18) h469 62185699 ⟨13256466,37708933,35017145,12555843,1461613⟩ (by decide +kernel)
  let h471 := fall (l17) (r17) h470 60992237 ⟨12185694,36596704,35903819,13628422,1685361⟩ (by decide +kernel)
  let h472 := fall (l15) (r15) lo 61912035 ⟨12999995,37480672,35205772,12794600,1518961⟩ (by decide +kernel)
  let h473 := fall (l14) (r14) h472 60732535 ⟨11912030,36403408,36117656,13836484,1730422⟩ (by decide +kernel)
  let h474 := fall (l13) (r13) h473 59375602 ⟨10732530,35106613,37088168,15076113,1996576⟩ (by decide +kernel)
  let h475 := fall (l12) (r12) h474 57682675 ⟨9375597,33405387,38162222,16687707,2369087⟩ (by decide +kernel)
  let h476 := fall (l11) (r11) h475 55293240 ⟨7682670,30868868,39375019,19085638,2987805⟩ (by decide +kernel)
  let h481 := jump (l11) (r11) h476 h443 2389434 ⟨7682670,30868868,39375019,19085638,2987805⟩ ⟨11650639,36535590,36372582,13759982,1681207⟩ (by decide +kernel)
  let h482 := jump (l12) (r12) h475 h444 1692926 ⟨9375597,33405387,38162222,16687707,2369087⟩ ⟨12606269,37383700,35544920,12936556,1528555⟩ (by decide +kernel)
  let h483 := jump (l13) (r13) h474 h445 1356932 ⟨10732530,35106613,37088168,15076113,1996576⟩ ⟨13570429,38191646,34713854,12140730,1383341⟩ (by decide +kernel)
  let h484 := jump (l14) (r14) h473 h446 1179499 ⟨11912030,36403408,36117656,13836484,1730422⟩ ⟨14570671,38979309,33854009,11353103,1242908⟩ (by decide +kernel)
  let h485 := jump (l15) (r15) h472 hi 1087964 ⟨12999995,37480672,35205772,12794600,1518961⟩ ⟨14036289,38453495,34321148,11852063,1337005⟩ (by decide +kernel)
  let h486 := jump (l16) (r16) lo h447 1060892 ⟨14052628,38433169,34314279,11861423,1338501⟩ ⟨15097181,39310244,33414554,10996608,1181413⟩ (by decide +kernel)
  let h487 := jump (l17) (r17) h471 h448 1193461 ⟨12185694,36596704,35903819,13628422,1685361⟩ ⟨16227339,40146988,32446331,10145758,1033584⟩ (by decide +kernel)
  let h488 := jump (l18) (r18) h470 h449 1257077 ⟨13256466,37708933,35017145,12555843,1461613⟩ ⟨17484416,40988485,31368422,9269409,889268⟩ (by decide +kernel)
  let h489 := jump (l19) (r19) h469 h450 1469824 ⟨14260156,38674577,34171911,11617707,1275649⟩ ⟨18954240,41854636,30110861,8335090,745173⟩ (by decide +kernel)
  let h490 := jump (l20) (r20) h468 h451 1826067 ⟨15234665,39554329,33340831,10757335,1112840⟩ ⟨20780307,42756726,28561314,7302942,598711⟩ (by decide +kernel)
  let h491 := jump (l21) (r21) h467 h452 2449968 ⟨16209469,40387481,32500079,9938203,964768⟩ ⟨23230275,43677775,26523223,6120373,448354⟩ (by decide +kernel)
  let h494 := advance (l11) h475 h481 119277 6092510 5483259 (by decide +kernel)
  let h495 := advance h494 h474 h482 127027 4065643 3693593 (by decide +kernel)
  let h496 := advance h495 h473 h483 133741 3114213 2848102 (by decide +kernel)
  let h497 := advance h496 h472 h484 139832 2607280 2396575 (by decide +kernel)
  let h498 := advance h497 lo h485 145589 2326491 2147298 (by decide +kernel)
  let h499 := advance h498 h471 h486 151637 2386694 2210669 (by decide +kernel)
  let h500 := advance h499 h470 h487 158258 2589956 2407097 (by decide +kernel)
  let h501 := advance h500 h469 h488 165174 2642690 2464440 (by decide +kernel)
  let h502 := advance h501 h468 h489 172925 3001268 2807854 (by decide +kernel)
  let h503 := advance h502 h467 h490 181792 3626493 3403906 (by decide +kernel)
  let h504 := advance h503 h466 h491 191708 4734461 4458868 (by decide +kernel)
  let h505 := retreat (r21) h451 h490 119501 6470044 5881858 (by decide +kernel)
  let h506 := retreat h505 h450 h489 128197 4933185 4520369 (by decide +kernel)
  let h507 := retreat h506 h449 h488 136243 4037087 3722174 (by decide +kernel)
  let h508 := retreat h507 h448 h487 144124 3690242 3419384 (by decide +kernel)
  let h509 := retreat h508 h447 h486 151509 3169836 2949897 (by decide +kernel)
  let h510 := retreat h509 hi h485 159093 3148237 2940444 (by decide +kernel)
  let h511 := retreat h510 h446 h484 167365 3454916 3237752 (by decide +kernel)
  let h512 := retreat h511 h445 h483 176370 3859366 3628770 (by decide +kernel)
  let h513 := retreat h512 h444 h482 186207 4679826 4414484 (by decide +kernel)
  let h514 := rise h494 h513 h444 62554648 ⟨12554644,37425881,35603379,12899595,1516501⟩ (by decide +kernel)
  let h515 := rise h495 h512 h514 63442721 ⟨13442717,38213840,34836726,12132752,1373965⟩ (by decide +kernel)
  let h516 := rise h497 h510 hi 63909954 ⟨13909950,38567155,34443346,11772043,1307506⟩ (by decide +kernel)
  let h517 := rise h498 h509 h516 64825240 ⟨14825236,39340253,33652446,11013221,1168844⟩ (by decide +kernel)
  let h518 := rise h499 h508 h517 65785481 ⟨15785477,40082178,32819828,10272862,1039655⟩ (by decide +kernel)
  let h519 := rise h500 h507 h518 66834028 ⟨16834024,40822212,31909930,9519332,914502⟩ (by decide +kernel)
  let h520 := rise h501 h506 h519 68029480 ⟨18029476,41581809,30873795,8725191,789729⟩ (by decide +kernel)
  let h521 := rise h502 h505 h520 69460493 ⟨19460489,42379681,29639527,7857867,662436⟩ (by decide +kernel)
  let h522 := rise h503 (r21) h521 71275989 ⟨21275985,43227059,28090164,6876527,530265⟩ (by decide +kernel)
  let h527 := fall h504 (r22) h465 66294177 ⟨17210749,41369079,31605948,9014579,799645⟩ (by decide +kernel)
  let h528 := fall h503 (r21) h527 65410148 ⟨16294172,40634506,32410834,9738718,921770⟩ (by decide +kernel)
  let h529 := fall h502 h505 h528 64541495 ⟨15410143,39901647,33180635,10459197,1048378⟩ (by decide +kernel)
  let h530 := fall h501 h506 h529 63668204 ⟨14541490,39149517,33932061,11194183,1182749⟩ (by decide +kernel)
  let h531 := fall h500 h507 h530 62763318 ⟨13668199,38348509,34682179,11970591,1330522⟩ (by decide +kernel)
  let h532 := fall h499 h508 h531 61789724 ⟨12763313,37458825,35451626,12825917,1500319⟩ (by decide +kernel)
  let h533 := fall h497 h510 lo 62045898 ⟨12999995,37708204,35230939,12597122,1463740⟩ (by decide +kernel)
  let h534 := fall h496 h511 h533 61001827 ⟨12045893,36740835,36038713,13523805,1650754⟩ (by decide +kernel)
  let h535 := fall h495 h512 h534 59798512 ⟨11001822,35583062,36906687,14624200,1884229⟩ (by decide +kernel)
  let h536 := fall h494 h513 h535 58319835 ⟨9798507,34102970,37877039,16022324,2199160⟩ (by decide +kernel)
  let h537 := fall (l11) (r11) h536 56284107 ⟨8319830,31956293,38966370,18055489,2702018⟩ (by decide +kernel)
  let h538 := fall (l10) (r10) h537 53057196 ⟨6284102,28407420,40221519,21427078,3659881⟩ (by decide +kernel)
  let h541 := jump (l10) (r10) h538 h442 3226910 ⟨6284102,28407420,40221519,21427078,3659881⟩ ⟨10678614,35623210,37221106,14632662,1844408⟩ (by decide +kernel)
  let h542 := jump (l11) (r11) h537 h443 2035727 ⟨8319830,31956293,38966370,18055489,2702018⟩ ⟨11650639,36535590,36372582,13759982,1681207⟩ (by decide +kernel)
  let h543 := jump h494 h513 h536 h444 1478676 ⟨9798507,34102970,37877039,16022324,2199160⟩ ⟨12554644,37425881,35603379,12899595,1516501⟩ (by decide +kernel)
  let h544 := jump h495 h512 h535 h514 1203314 ⟨11001822,35583062,36906687,14624200,1884229⟩ ⟨13442717,38213840,34836726,12132752,1373965⟩ (by decide +kernel)
  let h545 := jump h496 h511 h534 h515 1044070 ⟨12045893,36740835,36038713,13523805,1650754⟩ ⟨14336330,38968441,34064212,11391817,1239200⟩ (by decide +kernel)
  let h546 := jump h497 h510 h533 hi 954101 ⟨12999995,37708204,35230939,12597122,1463740⟩ ⟨13909950,38567155,34443346,11772043,1307506⟩ (by decide +kernel)
  let h547 := jump h498 h509 lo h516 915286 ⟨13912932,38558817,34448694,11774433,1305124⟩ ⟨14825236,39340253,33652446,11013221,1168844⟩ (by decide +kernel)
  let h548 := jump h499 h508 h532 h517 973593 ⟨12763313,37458825,35451626,12825917,1500319⟩ ⟨15785477,40082178,32819828,10272862,1039655⟩ (by decide +kernel)
  let h549 := jump h500 h507 h531 h518 1048547 ⟨13668199,38348509,34682179,11970591,1330522⟩ ⟨16834024,40822212,31909930,9519332,914502⟩ (by decide +kernel)
  let h550 := jump h501 h506 h530 h519 1195452 ⟨14541490,39149517,33932061,11194183,1182749⟩ ⟨18029476,41581809,30873795,8725191,789729⟩ (by decide +kernel)
  let h551 := jump h502 h505 h529 h520 1431013 ⟨15410143,39901647,33180635,10459197,1048378⟩ ⟨19460489,42379681,29639527,7857867,662436⟩ (by decide +kernel)
  let h552 := jump h503 (r21) h528 h521 1815496 ⟨16294172,40634506,32410834,9738718,921770⟩ ⟨21275985,43227059,28090164,6876527,530265⟩ (by decide +kernel)
  let h553 := jump h504 (r22) h527 h522 2483441 ⟨17210749,41369079,31605948,9014579,799645⟩ ⟨23759426,44100357,26017477,5730227,392513⟩ (by decide +kernel)
  let h555 := advance (l10) h537 h541 109982 8703159 7736141 (by decide +kernel)
  let h556 := advance h555 h536 h542 118468 5091482 4582242 (by decide +kernel)
  let h557 := advance h556 h535 h543 125454 3510591 3186938 (by decide +kernel)
  let h558 := advance h557 h534 h544 131508 2744490 2506777 (by decide +kernel)
  let h559 := advance h558 h533 h545 136965 2303297 2113737 (by decide +kernel)
  let h560 := advance h559 lo h546 142071 2044092 1883095 (by decide +kernel)
  let h561 := advance h560 h532 h547 147269 2018769 1865914 (by decide +kernel)
  let h562 := advance h561 h531 h548 152754 2085540 1933609 (by decide +kernel)
  let h563 := advance h562 h530 h549 158606 2186936 2033739 (by decide +kernel)
  let h564 := advance h563 h529 h550 165124 2431055 2267464 (by decide +kernel)
  let h565 := advance h564 h528 h551 172596 2838928 2655917 (by decide +kernel)
  let h566 := advance h565 h527 h552 181312 3513457 3297371 (by decide +kernel)
  let h567 := advance h566 h465 h553 191205 4686117 4412574 (by decide +kernel)
  let h568 := retreat (r23) h522 h553 99993 9726606 8645872 (by decide +kernel)
  let h569 := retreat h568 h521 h552 109246 6605325 5944746 (by decide +kernel)
  let h570 := retreat h569 h520 h551 117545 4927045 4476040 (by decide +kernel)
  let h571 := retreat h570 h519 h550 125070 3939612 3604454 (by decide +kernel)
  let h572 := retreat h571 h518 h549 132045 3330954 3064626 (by decide +kernel)
  let h573 := retreat h572 h517 h548 138744 2994666 2767874 (by decide +kernel)
  let h574 := retreat h573 h516 h547 145222 2733108 2536118 (by decide +kernel)
  let h575 := retreat h574 hi h546 151972 2769350 2578652 (by decide +kernel)
  let h576 := retreat h575 h515 h545 159424 3057150 2855984 (by decide +kernel)
  let h577 := retreat h576 h514 h544 167668 3428582 3213521 (by decide +kernel)
  let h578 := retreat h577 h444 h543 176931 4100357 3855804 (by decide +kernel)
  let h579 := rise h555 (r11) h443 61650394 ⟨11650390,36535792,36372850,13759836,1681132⟩ (by decide +kernel)
  let h580 := rise h556 h578 h579 62511939 ⟨12511935,37460389,35651491,12869687,1506498⟩ (by decide +kernel)
  let h581 := rise h557 h577 h580 63350406 ⟨13350402,38220060,34925792,12134384,1369362⟩ (by decide +kernel)
  let h582 := rise h559 h575 hi 63849776 ⟨13849772,38620861,34503220,11731889,1294258⟩ (by decide +kernel)
  let h583 := rise h560 h574 h582 64700552 ⟨14700548,39348829,33764413,11021599,1164611⟩ (by decide +kernel)
  let h584 := rise h561 h573 h583 65586170 ⟨15586166,40047388,32992550,10330280,1043616⟩ (by decide +kernel)
  let h585 := rise h562 h572 h584 66543413 ⟨16543409,40741939,32157178,9630871,926603⟩ (by decide +kernel)
  let h586 := rise h563 h571 h585 67620421 ⟨17620417,41452373,31217935,8898995,810280⟩ (by decide +kernel)
  let h587 := rise h564 h570 h586 68887294 ⟨18887290,42197299,30117050,8106527,691834⟩ (by decide +kernel)
  let h588 := rise h565 h569 h587 70456565 ⟨20456561,42992130,28764074,7218394,568841⟩ (by decide +kernel)
  let h593 := fall h567 (r23) h464 67315776 ⟨18264780,42237877,30657211,8175931,664201⟩ (by decide +kernel)
  let h594 := fall h566 h568 h593 66422792 ⟨17315771,41509976,31502313,8893530,778410⟩ (by decide +kernel)
  let h595 := fall h565 h569 h594 65572801 ⟨16422787,40813187,32289351,9581793,892882⟩ (by decide +kernel)
  let h596 := fall h564 h570 h595 64749990 ⟨15572796,40128701,33033639,10255395,1009469⟩ (by decide +kernel)
  let h597 := fall h563 h571 h596 63934469 ⟨14749985,39434397,33750517,10933711,1131390⟩ (by decide +kernel)
  let h598 := fall h562 h572 h597 63102238 ⟨13934464,38705730,34457184,11639538,1263084⟩ (by decide +kernel)
  let h599 := fall h561 h573 h598 62223014 ⟨13102233,37911712,35172909,12402170,1410976⟩ (by decide +kernel)
  let h600 := fall h559 h575 lo 62109535 ⟨12999995,37816610,35243607,12501116,1438672⟩ (by decide +kernel)
  let h601 := fall h558 h576 h600 61136584 ⟨12109530,36913274,36002455,13363484,1611257⟩ (by decide +kernel)
  let h602 := fall h557 h577 h601 60021321 ⟨11136579,35840830,36818172,14380134,1824285⟩ (by decide +kernel)
  let h603 := fall h556 h578 h602 58665638 ⟨10021316,34488157,37728776,15655265,2106486⟩ (by decide +kernel)
  let h604 := fall h555 (r11) h603 56797896 ⟨8665633,32514326,38728434,17529206,2562401⟩ (by decide +kernel)
  let h605 := fall (l10) (r10) h604 53987307 ⟨6797891,29458047,39982663,20418197,3343202⟩ (by decide +kernel)
  let h608 := jump (l10) (r10) h605 h442 2810588 ⟨6797891,29458047,39982663,20418197,3343202⟩ ⟨10678614,35623210,37221106,14632662,1844408⟩ (by decide +kernel)
  let h609 := jump h555 (r11) h604 h443 1867741 ⟨8665633,32514326,38728434,17529206,2562401⟩ ⟨11650390,36535792,36372850,13759836,1681132⟩ (by decide +kernel)
  let h610 := jump h556 h578 h603 h579 1355682 ⟨10021316,34488157,37728776,15655265,2106486⟩ ⟨12511935,37460389,35651491,12869687,1506498⟩ (by decide +kernel)
  let h611 := jump h557 h577 h602 h580 1115262 ⟨11136579,35840830,36818172,14380134,1824285⟩ ⟨13350402,38220060,34925792,12134384,1369362⟩ (by decide +kernel)
  let h612 := jump h558 h576 h601 h581 972950 ⟨12109530,36913274,36002455,13363484,1611257⟩ ⟨14186804,38941119,34200044,11430963,1241070⟩ (by decide +kernel)
  let h613 := jump h559 h575 h600 hi 890464 ⟨12999995,37816610,35243607,12501116,1438672⟩ ⟨13849772,38620861,34503220,11731889,1294258⟩ (by decide +kernel)
  let h614 := jump h560 h574 lo h582 850776 ⟨13850734,38614269,34510560,11733137,1291300⟩ ⟨14700548,39348829,33764413,11021599,1164611⟩ (by decide +kernel)
  let h615 := jump h561 h573 h599 h583 885618 ⟨13102233,37911712,35172909,12402170,1410976⟩ ⟨15586166,40047388,32992550,10330280,1043616⟩ (by decide +kernel)
  let h616 := jump h562 h572 h598 h584 957243 ⟨13934464,38705730,34457184,11639538,1263084⟩ ⟨16543409,40741939,32157178,9630871,926603⟩ (by decide +kernel)
  let h617 := jump h563 h571 h597 h585 1077008 ⟨14749985,39434397,33750517,10933711,1131390⟩ ⟨17620417,41452373,31217935,8898995,810280⟩ (by decide +kernel)
  let h618 := jump h564 h570 h596 h586 1266873 ⟨15572796,40128701,33033639,10255395,1009469⟩ ⟨18887290,42197299,30117050,8106527,691834⟩ (by decide +kernel)
  let h619 := jump h565 h569 h595 h587 1569271 ⟨16422787,40813187,32289351,9581793,892882⟩ ⟨20456561,42992130,28764074,7218394,568841⟩ (by decide +kernel)
  let h620 := jump h566 h568 h594 h588 2071633 ⟨17315771,41509976,31502313,8893530,778410⟩ ⟨22528194,43837918,27005530,6188670,439688⟩ (by decide +kernel)
  let h622 := advance (l10) h604 h608 109678 7457832 6629184 (by decide +kernel)
  let h623 := advance h622 h603 h609 117685 4624924 4160937 (by decide +kernel)
  let h624 := advance h623 h602 h610 124189 3200472 2903265 (by decide +kernel)
  let h625 := advance h624 h601 h611 129839 2536843 2314681 (by decide +kernel)
  let h626 := advance h625 h600 h612 134940 2145399 1966375 (by decide +kernel)
  let h627 := advance h626 lo h613 139712 1910401 1757495 (by decide +kernel)
  let h628 := advance h627 h599 h614 144501 1857409 1714214 (by decide +kernel)
  let h629 := advance h628 h598 h615 149474 1883260 1743241 (by decide +kernel)
  let h630 := advance h629 h597 h616 154807 1986370 1843951 (by decide +kernel)
  let h631 := advance h630 h596 h617 160708 2182833 2032092 (by decide +kernel)
  let h632 := advance h631 h595 h618 167439 2508286 2341852 (by decide +kernel)
  let h633 := advance h632 h594 h619 175308 3034031 2841319 (by decide +kernel)
  let h634 := advance h633 h593 h620 184548 3908156 3671739 (by decide +kernel)
  let h635 := retreat (r23) h588 h620 99555 7888682 7012161 (by decide +kernel)
  let h636 := retreat h635 h587 h619 108068 5607037 5043827 (by decide +kernel)
  let h637 := retreat h636 h586 h618 115658 4311533 3912568 (by decide +kernel)
  let h638 := retreat h637 h585 h617 122554 3523795 3219121 (by decide +kernel)
  let h639 := retreat h638 h584 h616 128972 3028697 2781565 (by decide +kernel)
  let h640 := retreat h639 h583 h615 135103 2719753 2508873 (by decide +kernel)
  let h641 := retreat h640 h582 h614 141119 2541567 2353446 (by decide +kernel)
  let h642 := retreat h641 hi h613 147416 2590208 2406660 (by decide +kernel)
  let h643 := retreat h642 h581 h612 154373 2847927 2654737 (by decide +kernel)
  let h644 := retreat h643 h580 h611 162097 3181043 2974980 (by decide +kernel)
  let h645 := retreat h644 h579 h610 170861 3767484 3535062 (by decide +kernel)
  let h646 := retreat h645 h443 h609 180785 5045221 4749938 (by decide +kernel)
  let h647 := rise h622 h646 h443 61558917 ⟨11558913,36604873,36486660,13690881,1658673⟩ (by decide +kernel)
  let h648 := rise h623 h645 h647 62396383 ⟨12396379,37400534,35760153,12928244,1514690⟩ (by decide +kernel)
  let h649 := rise h624 h644 h648 63202838 ⟨13202834,38147703,35061224,12208639,1379600⟩ (by decide +kernel)
  let h650 := rise h626 h642 hi 63807115 ⟨13807111,38658953,34545642,11703413,1284881⟩ (by decide +kernel)
  let h651 := rise h627 h641 h650 64612780 ⟨14612776,39354093,33843647,11027783,1161701⟩ (by decide +kernel)
  let h652 := rise h628 h640 h651 65446940 ⟨15446936,40021348,33114155,10371022,1046539⟩ (by decide +kernel)
  let h653 := rise h629 h639 h652 66341889 ⟨16341885,40683545,32330249,9709087,935234⟩ (by decide +kernel)
  let h654 := rise h630 h638 h653 67338827 ⟨17338823,41359310,31457218,9019898,824751⟩ (by decide +kernel)
  let h655 := rise h631 h637 h654 68496137 ⟨18496133,42066498,30446356,8278570,712443⟩ (by decide +kernel)
  let h656 := rise h632 h636 h655 69904660 ⟨19904656,42821554,29223446,7454370,595974⟩ (by decide +kernel)
  let h657 := rise h633 h635 h656 71719460 ⟨21719456,43633728,27666336,6506960,473520⟩ (by decide +kernel)
  let h661 := fall h634 (r23) h464 67338678 ⟨18264780,42284917,30648433,8143975,657895⟩ (by decide +kernel)
  let h662 := fall h633 h635 h661 66471830 ⟨17338673,41582304,31474377,8836962,767684⟩ (by decide +kernel)
  let h663 := fall h632 h636 h662 65652679 ⟨16471825,40915715,32240361,9495549,876550⟩ (by decide +kernel)
  let h664 := fall h631 h637 h663 64864940 ⟨15652674,40264066,32960231,10136404,986625⟩ (by decide +kernel)
  let h665 := fall h630 h638 h664 64089512 ⟨14864935,39607229,33649556,10777509,1100771⟩ (by decide +kernel)
  let h666 := fall h629 h639 h665 63304643 ⟨14089507,38923895,34324988,11438883,1222727⟩ (by decide +kernel)
  let h667 := fall h628 h640 h666 62484146 ⟨13304638,38187984,35004432,12145216,1357730⟩ (by decide +kernel)
  let h668 := fall h626 h642 lo 62154603 ⟨12999995,37893654,35252162,12433146,1421043⟩ (by decide +kernel)
  let h669 := fall h625 h643 h668 61232388 ⟨12154598,37036571,35975986,13249475,1583370⟩ (by decide +kernel)
  let h670 := fall h624 h644 h669 60179993 ⟨11232383,36025429,36753941,14206271,1781976⟩ (by decide +kernel)
  let h671 := fall h623 h645 h670 58911498 ⟨10179988,34763201,37621055,15394327,2041429⟩ (by decide +kernel)
  let h672 := fall h622 h646 h671 57271750 ⟨8911493,33069197,38625138,16983161,2411011⟩ (by decide +kernel)
  let h673 := fall (l10) (r10) h672 54797921 ⟨7271745,30368741,39724007,19550467,3085040⟩ (by decide +kernel)
  let h676 := jump (l10) (r10) h673 h442 2473828 ⟨7271745,30368741,39724007,19550467,3085040⟩ ⟨10678614,35623210,37221106,14632662,1844408⟩ (by decide +kernel)
  let h677 := jump h622 h646 h672 h443 1639747 ⟨8911493,33069197,38625138,16983161,2411011⟩ ⟨11558913,36604873,36486660,13690881,1658673⟩ (by decide +kernel)
  let h678 := jump h623 h645 h671 h647 1268494 ⟨10179988,34763201,37621055,15394327,2041429⟩ ⟨12396379,37400534,35760153,12928244,1514690⟩ (by decide +kernel)
  let h679 := jump h624 h644 h670 h648 1052394 ⟨11232383,36025429,36753941,14206271,1781976⟩ ⟨13202834,38147703,35061224,12208639,1379600⟩ (by decide +kernel)
  let h680 := jump h625 h643 h669 h649 922214 ⟨12154598,37036571,35975986,13249475,1583370⟩ ⟨13999270,38849751,34368676,11527667,1254636⟩ (by decide +kernel)
  let h681 := jump h626 h642 h668 hi 845396 ⟨12999995,37893654,35252162,12433146,1421043⟩ ⟨13807111,38658953,34545642,11703413,1284881⟩ (by decide +kernel)
  let h682 := jump h627 h641 lo h650 807083 ⟨13807079,38653187,34554037,11704049,1281648⟩ ⟨14612776,39354093,33843647,11027783,1161701⟩ (by decide +kernel)
  let h683 := jump h628 h640 h667 h651 834160 ⟨13304638,38187984,35004432,12145216,1357730⟩ ⟨15446936,40021348,33114155,10371022,1046539⟩ (by decide +kernel)
  let h684 := jump h629 h639 h666 h652 894949 ⟨14089507,38923895,34324988,11438883,1222727⟩ ⟨16341885,40683545,32330249,9709087,935234⟩ (by decide +kernel)
  let h685 := jump h630 h638 h665 h653 996938 ⟨14864935,39607229,33649556,10777509,1100771⟩ ⟨17338823,41359310,31457218,9019898,824751⟩ (by decide +kernel)
  let h686 := jump h631 h637 h664 h654 1157310 ⟨15652674,40264066,32960231,10136404,986625⟩ ⟨18496133,42066498,30446356,8278570,712443⟩ (by decide +kernel)
  let h687 := jump h632 h636 h663 h655 1408523 ⟨16471825,40915715,32240361,9495549,876550⟩ ⟨19904656,42821554,29223446,7454370,595974⟩ (by decide +kernel)
  let h688 := jump h633 h635 h662 h656 1814800 ⟨17338673,41582304,31474377,8836962,767684⟩ ⟨21719456,43633728,27666336,6506960,473520⟩ (by decide +kernel)
  let h689 := jump h634 (r23) h661 h657 2516381 ⟨18264780,42284917,30648433,8143975,657895⟩ ⟨24235837,44479140,25556803,5383466,344754⟩ (by decide +kernel)
  let h690 := advance (l10) h672 h676 109168 6467863 5749211 (by decide +kernel)
  let h691 := advance h690 h671 h677 116471 4033237 3626529 (by decide +kernel)
  let h692 := advance h691 h670 h678 122596 2984618 2704295 (by decide +kernel)
  let h693 := advance h692 h669 h679 127932 2390757 2178426 (by decide +kernel)
  let h694 := advance h693 h668 h680 132757 2034052 1861575 (by decide +kernel)
  let h695 := advance h694 lo h681 137271 1816523 1668545 (by decide +kernel)
  let h696 := advance h695 h667 h682 141767 1752552 1614849 (by decide +kernel)
  let h697 := advance h696 h666 h683 146413 1767407 1633275 (by decide +kernel)
  let h698 := advance h697 h665 h684 151370 1852949 1717115 (by decide +kernel)
  let h699 := advance h698 h664 h685 156824 2018364 1875592 (by decide +kernel)
  let h700 := advance h699 h663 h686 163008 2291167 2135118 (by decide +kernel)
  let h701 := advance h700 h662 h687 170215 2725373 2547253 (by decide +kernel)
  let h702 := advance h701 h661 h688 178756 3428804 3214791 (by decide +kernel)
  let h703 := advance h702 h464 h689 188601 4636949 4362176 (by decide +kernel)
  let h704 := retreat (r24) h657 h689 89929 10169058 8897925 (by decide +kernel)
  let h705 := retreat h704 h656 h688 98893 6784611 6030170 (by decide +kernel)
  let h706 := retreat h705 h655 h687 106792 4973914 4470954 (by decide +kernel)
  let h707 := retreat h706 h654 h686 113840 3909465 3543382 (by decide +kernel)
  let h708 := retreat h707 h653 h685 120266 3247198 2961955 (by decide +kernel)
  let h709 := retreat h708 h652 h684 126272 2824966 2590072 (by decide +kernel)
  let h710 := retreat h709 h651 h683 132033 2559971 2357236 (by decide +kernel)
  let h711 := retreat h710 h650 h682 137713 2412684 2229950 (by decide +kernel)
  let h712 := retreat h711 hi h681 143668 2463761 2284855 (by decide +kernel)
  let h713 := retreat h712 h649 h680 150234 2693706 2506210 (by decide +kernel)
  let h714 := retreat h713 h648 h679 157535 2998222 2798651 (by decide +kernel)
  let h715 := retreat h714 h647 h678 165857 3523505 3299840 (by decide +kernel)
  let h716 := retreat h715 h443 h677 175375 4437677 4170116 (by decide +kernel)
  let h717 := rise h690 h716 h443 61532348 ⟨11532344,36625166,36518917,13671764,1651809⟩ (by decide +kernel)
  let h718 := rise h691 h715 h717 62337060 ⟨12337056,37404233,35820335,12927799,1510577⟩ (by decide +kernel)
  let h719 := rise h692 h714 h718 63108175 ⟨13108171,38126774,35150485,12234264,1380306⟩ (by decide +kernel)
  let h720 := rise h694 h712 hi 63765629 ⟨13765625,38696113,34586575,11676011,1275676⟩ (by decide +kernel)
  let h721 := rise h695 h711 h720 64528016 ⟨14528012,39358587,33920177,11034353,1158871⟩ (by decide +kernel)
  let h722 := rise h696 h710 h721 65313567 ⟨15313563,39994863,33231071,10411081,1049422⟩ (by decide +kernel)
  let h723 := rise h697 h709 h722 66150405 ⟨16150401,40625508,32495673,9784794,943624⟩ (by decide +kernel)
  let h724 := rise h698 h708 h723 67073578 ⟨17073574,41267686,31684230,9135806,838704⟩ (by decide +kernel)
  let h725 := rise h699 h707 h724 68131425 ⟨18131421,41938158,30755960,8442234,732227⟩ (by decide +kernel)
  let h726 := rise h700 h706 h725 69396794 ⟨19396790,42653463,29650390,7677371,621986⟩ (by decide +kernel)
  let h727 := rise h701 h705 h726 70989350 ⟨20989346,43427150,28270950,6806442,506112⟩ (by decide +kernel)
  let h732 := fall h703 (r24) h463 68391461 ⟨19400590,43142508,29613043,7309874,533985⟩ (by decide +kernel)
  let h733 := fall h702 h704 h732 67464292 ⟨18391456,42399235,30526874,8039891,642544⟩ (by decide +kernel)
  let h734 := fall h701 h705 h733 66608568 ⟨17464287,41717481,31354649,8715383,748200⟩ (by decide +kernel)
  let h735 := fall h700 h706 h734 65809152 ⟨16608563,41075124,32112736,9351512,852065⟩ (by decide +kernel)
  let h736 := fall h699 h707 h735 65048122 ⟨15809147,40451740,32817720,9965240,956153⟩ (by decide +kernel)
  let h737 := fall h698 h708 h736 64306601 ⟨15048117,39829251,33486479,10573225,1062928⟩ (by decide +kernel)
  let h738 := fall h697 h709 h737 63564602 ⟨14306596,39189218,34135652,11193066,1175468⟩ (by decide +kernel)
  let h739 := fall h696 h710 h738 62799550 ⟨13564597,38510127,34782055,11845321,1297900⟩ (by decide +kernel)
  let h740 := fall h694 h712 lo 62198393 ⟨12999995,37968835,35259824,12367439,1403907⟩ (by decide +kernel)
  let h741 := fall h693 h713 h740 61325993 ⟨12198388,37157810,35949324,13138342,1556136⟩ (by decide +kernel)
  let h742 := fall h692 h714 h741 60335832 ⟨11325988,36207994,36689864,14035666,1740488⟩ (by decide +kernel)
  let h743 := fall h691 h715 h742 59153902 ⟨10335827,35036124,37513408,15137112,1977529⟩ (by decide +kernel)
  let h744 := fall h690 h716 h743 57647921 ⟨9153897,33487757,38462928,16586969,2308449⟩ (by decide +kernel)
  let h745 := fall (l10) (r10) h744 55412751 ⟨7647916,31055143,39496812,18900287,2899842⟩ (by decide +kernel)
  let h750 := jump (l10) (r10) h745 h442 2235169 ⟨7647916,31055143,39496812,18900287,2899842⟩ ⟨10678614,35623210,37221106,14632662,1844408⟩ (by decide +kernel)
  let h751 := jump h690 h716 h744 h443 1505980 ⟨9153897,33487757,38462928,16586969,2308449⟩ ⟨11532344,36625166,36518917,13671764,1651809⟩ (by decide +kernel)
  let h752 := jump h691 h715 h743 h717 1181929 ⟨10335827,35036124,37513408,15137112,1977529⟩ ⟨12337056,37404233,35820335,12927799,1510577⟩ (by decide +kernel)
  let h753 := jump h692 h714 h742 h718 990160 ⟨11325988,36207994,36689864,14035666,1740488⟩ ⟨13108171,38126774,35150485,12234264,1380306⟩ (by decide +kernel)
  let h754 := jump h693 h713 h741 h719 872399 ⟨12198388,37157810,35949324,13138342,1556136⟩ ⟨13865326,38803235,34490442,11580807,1260190⟩ (by decide +kernel)
  let h755 := jump h694 h712 h740 hi 801606 ⟨12999995,37968835,35259824,12367439,1403907⟩ ⟨13765625,38696113,34586575,11676011,1275676⟩ (by decide +kernel)
  let h756 := jump h695 h711 lo h720 765076 ⟨13765072,38690738,34595604,11676290,1272296⟩ ⟨14528012,39358587,33920177,11034353,1158871⟩ (by decide +kernel)
  let h757 := jump h696 h710 h739 h721 785551 ⟨13564597,38510127,34782055,11845321,1297900⟩ ⟨15313563,39994863,33231071,10411081,1049422⟩ (by decide +kernel)
  let h758 := jump h697 h709 h738 h722 836838 ⟨14306596,39189218,34135652,11193066,1175468⟩ ⟨16150401,40625508,32495673,9784794,943624⟩ (by decide +kernel)
  let h759 := jump h698 h708 h737 h723 923173 ⟨15048117,39829251,33486479,10573225,1062928⟩ ⟨17073574,41267686,31684230,9135806,838704⟩ (by decide +kernel)
  let h760 := jump h699 h707 h736 h724 1057847 ⟨15809147,40451740,32817720,9965240,956153⟩ ⟨18131421,41938158,30755960,8442234,732227⟩ (by decide +kernel)
  let h761 := jump h700 h706 h735 h725 1265369 ⟨16608563,41075124,32112736,9351512,852065⟩ ⟨19396790,42653463,29650390,7677371,621986⟩ (by decide +kernel)
  let h762 := jump h701 h705 h734 h726 1592556 ⟨17464287,41717481,31354649,8715383,748200⟩ ⟨20989346,43427150,28270950,6806442,506112⟩ (by decide +kernel)
  let h763 := jump h702 h704 h733 h727 2136253 ⟨18391456,42399235,30526874,8039891,642544⟩ ⟨23125599,44256556,26451155,5783026,383664⟩ (by decide +kernel)
  let h764 := advance (l10) h744 h750 108671 5776553 5134713 (by decide +kernel)
  let h765 := advance h764 h743 h751 115499 3680003 3307046 (by decide +kernel)
  let h766 := advance h765 h742 h752 121246 2771323 2508635 (by decide +kernel)
  let h767 := advance h766 h741 h753 126274 2246239 2044322 (by decide +kernel)
  let h768 := advance h767 h740 h754 130832 1924456 1758945 (by decide +kernel)
  let h769 := advance h768 lo h755 135101 1724868 1582118 (by decide +kernel)
  let h770 := advance h769 h739 h756 139316 1649914 1518027 (by decide +kernel)
  let h771 := advance h770 h738 h757 143650 1655772 1527731 (by decide +kernel)
  let h772 := advance h771 h737 h758 148251 1725886 1596751 (by decide +kernel)
  let h773 := advance h772 h736 h759 153280 1863674 1728870 (by decide +kernel)
  let h774 := advance h773 h735 h760 158941 2090005 1944136 (by decide +kernel)
  let h775 := advance h774 h734 h761 165497 2445005 2280845 (by decide +kernel)
  let h776 := advance h775 h733 h762 173265 3006078 2812757 (by decide +kernel)
  let h777 := advance h776 h732 h763 182486 3933325 3692408 (by decide +kernel)
  let h778 := retreat (r24) h727 h763 89412 8415642 7363686 (by decide +kernel)
  let h779 := retreat h778 h726 h762 97669 5859190 5203887 (by decide +kernel)
  let h780 := retreat h779 h725 h761 104927 4423493 3970586 (by decide +kernel)
  let h781 := retreat h780 h724 h760 111424 3551207 3212761 (by decide +kernel)
  let h782 := retreat h781 h723 h759 117377 2996179 2727280 (by decide +kernel)
  let h783 := retreat h782 h722 h758 122968 2637265 2412581 (by decide +kernel)
  let h784 := retreat h783 h721 h757 128352 2410603 2214568 (by decide +kernel)
  let h785 := retreat h784 h720 h756 133685 2289871 2111465 (by decide +kernel)
  let h786 := retreat h785 hi h755 139283 2341666 2166503 (by decide +kernel)
  let h787 := retreat h786 h719 h754 145443 2547662 2364749 (by decide +kernel)
  let h788 := retreat h787 h718 h753 152294 2823109 2629004 (by decide +kernel)
  let h789 := retreat h788 h717 h752 160120 3288457 3072528 (by decide +kernel)
  let h790 := retreat h789 h443 h751 169190 4085052 3829927 (by decide +kernel)
  let h791 := rise h764 h790 h443 61501538 ⟨11501534,36648584,36556634,13649316,1643932⟩ (by decide +kernel)
  let h792 := rise h765 h789 h791 62272013 ⟨12272009,37405111,35886809,12929165,1506906⟩ (by decide +kernel)
  let h793 := rise h766 h788 h792 63005824 ⟨13005820,38102102,35247907,12262652,1381519⟩ (by decide +kernel)
  let h794 := rise h768 h786 hi 63720621 ⟨13720617,38736257,34631530,11645701,1265895⟩ (by decide +kernel)
  let h795 := rise h769 h785 h794 64435907 ⟨14435903,39363222,34004221,11040764,1155890⟩ (by decide +kernel)
  let h796 := rise h770 h784 h795 65168581 ⟨15168577,39965550,33359390,10453890,1052593⟩ (by decide +kernel)
  let h797 := rise h771 h783 h796 65942489 ⟨15942485,40561362,32676919,9866460,952774⟩ (by decide +kernel)
  let h798 := rise h772 h782 h797 66786477 ⟨16786473,41166186,31932105,9261296,853940⟩ (by decide +kernel)
  let h799 := rise h773 h781 h798 67739003 ⟨17738999,41795353,31092093,8619667,753888⟩ (by decide +kernel)
  let h800 := rise h774 h780 h799 68855824 ⟨18855820,42464696,30109751,7919142,650591⟩ (by decide +kernel)
  let h801 := rise h775 h779 h800 70224392 ⟨20224388,43189881,28912592,7130917,542222⟩ (by decide +kernel)
  let h806 := fall h777 (r24) h463 68411768 ⟨19400590,43186009,29602387,7281911,529103⟩ (by decide +kernel)
  let h807 := fall h776 h778 h806 67509629 ⟨18411763,42469262,30498252,7987174,633549⟩ (by decide +kernel)
  let h808 := fall h775 h779 h807 66683180 ⟨17509624,41816457,31305167,8634519,734233⟩ (by decide +kernel)
  let h809 := fall h774 h780 h808 65915858 ⟨16683175,41203494,32039512,9241226,832593⟩ (by decide +kernel)
  let h810 := fall h773 h781 h809 65189792 ⟨15915853,40611703,32718662,9823323,930459⟩ (by decide +kernel)
  let h811 := fall h772 h782 h810 64487213 ⟨15189787,40025042,33359355,10395868,1029948⟩ (by decide +kernel)
  let h812 := fall h771 h783 h811 63790193 ⟨14487208,39427682,33977381,10974132,1133597⟩ (by decide +kernel)
  let h813 := fall h770 h784 h812 63079434 ⟨13790188,38801871,34588093,11575185,1244663⟩ (by decide +kernel)
  let h814 := fall h768 h786 lo 62245860 ⟨12999995,38050388,35268333,12295630,1385654⟩ (by decide +kernel)
  let h815 := fall h767 h787 h814 61426758 ⟨12245855,37288386,35920070,13018314,1527375⟩ (by decide +kernel)
  let h816 := fall h766 h788 h815 60502005 ⟨11426753,36402611,36619751,13853673,1697212⟩ (by decide +kernel)
  let h817 := fall h765 h789 h816 59408845 ⟨10502000,35322736,37396008,14867156,1912100⟩ (by decide +kernel)
  let h818 := fall h764 h790 h817 58039042 ⟨9408840,33923072,38287926,16175740,2204422⟩ (by decide +kernel)
  let h819 := fall (l10) (r10) h818 56027667 ⟨8039037,31736925,39243140,18257465,2723433⟩ (by decide +kernel)
  let h820 := fall (l9) (r9) h819 52823977 ⟨6027662,28181927,40511088,21617303,3662020⟩ (by decide +kernel)
  let h823 := jump (l9) (r9) h820 h441 3203689 ⟨6027662,28181927,40511088,21617303,3662020⟩ ⟨9664736,34614999,38117128,15581179,2021958⟩ (by decide +kernel)
  let h824 := jump (l10) (r10) h819 h442 2011374 ⟨8039037,31736925,39243140,18257465,2723433⟩ ⟨10678614,35623210,37221106,14632662,1844408⟩ (by decide +kernel)
  let h825 := jump h764 h790 h818 h443 1369802 ⟨9408840,33923072,38287926,16175740,2204422⟩ ⟨11501534,36648584,36556634,13649316,1643932⟩ (by decide +kernel)
  let h826 := jump h765 h789 h817 h791 1093159 ⟨10502000,35322736,37396008,14867156,1912100⟩ ⟨12272009,37405111,35886809,12929165,1506906⟩ (by decide +kernel)
  let h827 := jump h766 h788 h816 h792 924752 ⟨11426753,36402611,36619751,13853673,1697212⟩ ⟨13005820,38102102,35247907,12262652,1381519⟩ (by decide +kernel)
  let h828 := jump h767 h787 h815 h793 819101 ⟨12245855,37288386,35920070,13018314,1527375⟩ ⟨13721379,38751521,34622545,11638127,1266428⟩ (by decide +kernel)
  let h829 := jump h768 h786 h814 hi 754139 ⟨12999995,38050388,35268333,12295630,1385654⟩ ⟨13720617,38736257,34631530,11645701,1265895⟩ (by decide +kernel)
  let h830 := jump h769 h785 lo h794 719198 ⟨13719194,38731580,34641553,11645378,1262295⟩ ⟨14435903,39363222,34004221,11040764,1155890⟩ (by decide +kernel)
  let h831 := jump h770 h784 h813 h795 732674 ⟨13790188,38801871,34588093,11575185,1244663⟩ ⟨15168577,39965550,33359390,10453890,1052593⟩ (by decide +kernel)
  let h832 := jump h771 h783 h812 h796 773908 ⟨14487208,39427682,33977381,10974132,1133597⟩ ⟨15942485,40561362,32676919,9866460,952774⟩ (by decide +kernel)
  let h833 := jump h772 h782 h811 h797 843988 ⟨15189787,40025042,33359355,10395868,1029948⟩ ⟨16786473,41166186,31932105,9261296,853940⟩ (by decide +kernel)
  let h834 := jump h773 h781 h810 h798 952526 ⟨15915853,40611703,32718662,9823323,930459⟩ ⟨17738999,41795353,31092093,8619667,753888⟩ (by decide +kernel)
  let h835 := jump h774 h780 h809 h799 1116821 ⟨16683175,41203494,32039512,9241226,832593⟩ ⟨18855820,42464696,30109751,7919142,650591⟩ (by decide +kernel)
  let h836 := jump h775 h779 h808 h800 1368568 ⟨17509624,41816457,31305167,8634519,734233⟩ ⟨20224388,43189881,28912592,7130917,542222⟩ (by decide +kernel)
  let h837 := jump h776 h778 h807 h801 1769614 ⟨18411763,42469262,30498252,7987174,633549⟩ ⟨21994002,43981062,27380920,6216534,427482⟩ (by decide +kernel)
  let h838 := advance (l9) h819 h823 99868 8850229 7743950 (by decide +kernel)
  let h839 := advance h838 h818 h824 107972 5137585 4565903 (by decide +kernel)
  let h840 := advance h839 h817 h825 114279 3325115 2985720 (by decide +kernel)
  let h841 := advance h840 h816 h826 119621 2554311 2309361 (by decide +kernel)
  let h842 := advance h841 h815 h827 124315 2095120 1903996 (by decide +kernel)
  let h843 := advance h842 h814 h828 128582 1807496 1649380 (by decide +kernel)
  let h844 := advance h843 lo h829 132580 1625513 1488433 (by decide +kernel)
  let h845 := advance h844 h813 h830 136495 1542332 1416509 (by decide +kernel)
  let h846 := advance h845 h812 h831 140495 1538213 1416610 (by decide +kernel)
  let h847 := advance h846 h811 h832 144713 1591913 1469922 (by decide +kernel)
  let h848 := advance h847 h810 h833 149285 1701296 1575005 (by decide +kernel)
  let h849 := advance h848 h809 h834 154380 1881061 1746009 (by decide +kernel)
  let h850 := advance h849 h808 h835 160219 2159020 2009482 (by decide +kernel)
  let h851 := advance h850 h807 h836 167087 2586774 2414573 (by decide +kernel)
  let h852 := advance h851 h806 h837 175308 3265114 3057260 (by decide +kernel)
  let h853 := retreat (r24) h801 h837 88490 6792191 5943167 (by decide +kernel)
  let h854 := retreat h853 h800 h836 95868 4954154 4394299 (by decide +kernel)
  let h855 := retreat h854 h799 h835 102378 3864989 3461831 (by decide +kernel)
  let h856 := retreat h855 h798 h834 108246 3178339 2867887 (by decide +kernel)
  let h857 := retreat h856 h797 h833 113661 2730363 2478126 (by decide +kernel)
  let h858 := retreat h857 h796 h832 118779 2436208 2221868 (by decide +kernel)
  let h859 := retreat h858 h795 h831 123734 2249540 2060151 (by decide +kernel)
  let h860 := retreat h859 h794 h830 128671 2156689 1982388 (by decide +kernel)
  let h861 := retreat h860 hi h829 133862 2209968 2038214 (by decide +kernel)
  let h862 := retreat h861 h793 h828 139562 2392895 2214136 (by decide +kernel)
  let h863 := retreat h862 h792 h827 145901 2640288 2451104 (by decide +kernel)
  let h864 := retreat h863 h791 h826 153148 3048426 2839488 (by decide +kernel)
  let h865 := retreat h864 h443 h825 161612 3726963 3483606 (by decide +kernel)
  let h866 := rise h838 (r10) h442 60676367 ⟨10676363,35624910,37223723,14631332,1843672⟩ (by decide +kernel)
  let h867 := rise h839 h865 h866 61457924 ⟨11457920,36677987,36609417,13620993,1633683⟩ (by decide +kernel)
  let h868 := rise h840 h864 h867 62184152 ⟨12184148,37402637,35976682,12933829,1502704⟩ (by decide +kernel)
  let h869 := rise h841 h863 h868 62870595 ⟨12870591,38065650,35377309,12302676,1383774⟩ (by decide +kernel)
  let h870 := rise h843 h861 hi 63662908 ⟨13662904,38787642,34689475,11606508,1253471⟩ (by decide +kernel)
  let h871 := rise h844 h860 h870 64318012 ⟨14318008,39368552,34112623,11048698,1152119⟩ (by decide +kernel)
  let h872 := rise h845 h859 h871 64983736 ⟨14983732,39926584,33524393,10508582,1056709⟩ (by decide +kernel)
  let h873 := rise h846 h858 h872 65678943 ⟨15678939,40476960,32908759,9970790,964552⟩ (by decide +kernel)
  let h874 := rise h847 h857 h873 66425487 ⟨16425483,41033008,32246815,9421186,873508⟩ (by decide +kernel)
  let h875 := rise h848 h856 h874 67251087 ⟨17251083,41607943,31514494,8844799,781681⟩ (by decide +kernel)
  let h876 := rise h849 h855 h875 68193699 ⟨18193695,42215807,30678952,8224243,687303⟩ (by decide +kernel)
  let h877 := rise h850 h854 h876 69309029 ⟨19309025,42871999,29692431,7537837,588708⟩ (by decide +kernel)
  let h883 := fall h852 (r24) h463 68437608 ⟨19400589,43241518,29588579,7246364,522950⟩ (by decide +kernel)
  let h884 := fall h851 h853 h883 67569754 ⟨18437603,42563438,30461026,7916238,621695⟩ (by decide +kernel)
  let h885 := fall h850 h854 h884 66781720 ⟨17569749,41947270,31239243,8527588,716150⟩ (by decide +kernel)
  let h886 := fall h849 h855 h885 66055313 ⟨16781715,41370861,31942140,9097529,807755⟩ (by decide +kernel)
  let h887 := fall h848 h856 h886 65372920 ⟨16055308,40817931,32587988,9640679,898094⟩ (by decide +kernel)
  let h888 := fall h847 h857 h887 64718157 ⟨15372915,40274802,33193180,10170202,988901⟩ (by decide +kernel)
  let h889 := fall h846 h858 h888 64075394 ⟨14718151,39728435,33772409,10698849,1082156⟩ (by decide +kernel)
  let h890 := fall h845 h859 h889 63428783 ⟨14075389,39164957,34339307,11240091,1180256⟩ (by decide +kernel)
  let h891 := fall h843 h861 lo 62306664 ⟨12999995,38155109,35278998,12203353,1362545⟩ (by decide +kernel)
  let h892 := fall h842 h862 h891 61555439 ⟨12306659,37455648,35881643,12864890,1491160⟩ (by decide +kernel)
  let h893 := fall h841 h863 h892 60713071 ⟨11555434,36650449,36528267,13622667,1643183⟩ (by decide +kernel)
  let h894 := fall h840 h864 h893 59729792 ⟨10713066,35684106,37243262,14528062,1831504⟩ (by decide +kernel)
  let h895 := fall h839 h865 h894 58523656 ⟨9729787,34462217,38060172,15668481,2079343⟩ (by decide +kernel)
  let h896 := fall h838 (r10) h895 56761299 ⟨8523651,32544063,38909300,17499803,2523183⟩ (by decide +kernel)
  let h897 := fall (l9) (r9) h896 54169008 ⟨6761294,29719101,40162713,20148127,3208765⟩ (by decide +kernel)
  let h900 := jump (l9) (r9) h897 h441 2592290 ⟨6761294,29719101,40162713,20148127,3208765⟩ ⟨9664736,34614999,38117128,15581179,2021958⟩ (by decide +kernel)
  let h901 := jump h838 (r10) h896 h442 1762356 ⟨8523651,32544063,38909300,17499803,2523183⟩ ⟨10676363,35624910,37223723,14631332,1843672⟩ (by decide +kernel)
  let h902 := jump h839 h865 h895 h866 1206135 ⟨9729787,34462217,38060172,15668481,2079343⟩ ⟨11457920,36677987,36609417,13620993,1633683⟩ (by decide +kernel)
  let h903 := jump h840 h864 h894 h867 983278 ⟨10713066,35684106,37243262,14528062,1831504⟩ ⟨12184148,37402637,35976682,12933829,1502704⟩ (by decide +kernel)
  let h904 := jump h841 h863 h893 h868 842367 ⟨11555434,36650449,36528267,13622667,1643183⟩ ⟨12870591,38065650,35377309,12302676,1383774⟩ (by decide +kernel)
  let h905 := jump h842 h862 h892 h869 751224 ⟨12306659,37455648,35881643,12864890,1491160⟩ ⟨13533895,38679980,34795858,11715144,1275123⟩ (by decide +kernel)
  let h906 := jump h843 h861 h891 hi 693335 ⟨12999995,38155109,35278998,12203353,1362545⟩ ⟨13662904,38787642,34689475,11606508,1253471⟩ (by decide +kernel)
  let h907 := jump h844 h860 lo h870 660340 ⟨13660336,38783878,34700828,11605366,1249592⟩ ⟨14318008,39368552,34112623,11048698,1152119⟩ (by decide +kernel)
  let h908 := jump h845 h859 h890 h871 665724 ⟨14075389,39164957,34339307,11240091,1180256⟩ ⟨14983732,39926584,33524393,10508582,1056709⟩ (by decide +kernel)
  let h909 := jump h846 h858 h889 h872 695207 ⟨14718151,39728435,33772409,10698849,1082156⟩ ⟨15678939,40476960,32908759,9970790,964552⟩ (by decide +kernel)
  let h910 := jump h847 h857 h888 h873 746544 ⟨15372915,40274802,33193180,10170202,988901⟩ ⟨16425483,41033008,32246815,9421186,873508⟩ (by decide +kernel)
  let h911 := jump h848 h856 h887 h874 825600 ⟨16055308,40817931,32587988,9640679,898094⟩ ⟨17251083,41607943,31514494,8844799,781681⟩ (by decide +kernel)
  let h912 := jump h849 h855 h886 h875 942612 ⟨16781715,41370861,31942140,9097529,807755⟩ ⟨18193695,42215807,30678952,8224243,687303⟩ (by decide +kernel)
  let h913 := jump h850 h854 h885 h876 1115330 ⟨17569749,41947270,31239243,8527588,716150⟩ ⟨19309025,42871999,29692431,7537837,588708⟩ (by decide +kernel)
  let h914 := jump h851 h853 h884 h877 1375676 ⟨18437603,42563438,30461026,7916238,621695⟩ ⟨20684701,43592748,28480972,6757124,484455⟩ (by decide +kernel)
  let h915 := advance (l9) h896 h900 99098 6995820 6121342 (by decide +kernel)
  let h916 := advance h915 h895 h901 106441 4441258 3942789 (by decide +kernel)
  let h917 := advance h916 h894 h902 112064 2906010 2604684 (by decide +kernel)
  let h918 := advance h917 h893 h903 116872 2289251 2064955 (by decide +kernel)
  let h919 := advance h918 h892 h904 121125 1906675 1728267 (by decide +kernel)
  let h920 := advance h919 h891 h905 125004 1659579 1510235 (by decide +kernel)
  let h921 := advance h920 lo h906 128642 1498747 1368425 (by decide +kernel)
  let h922 := advance h921 h890 h907 132164 1407386 1288761 (by decide +kernel)
  let h923 := advance h922 h889 h908 135730 1391689 1277769 (by decide +kernel)
  let h924 := advance h923 h888 h909 139455 1426197 1312763 (by decide +kernel)
  let h925 := advance h924 h887 h910 143443 1502939 1386841 (by decide +kernel)
  let h926 := advance h925 h886 h911 147821 1630389 1508210 (by decide +kernel)
  let h927 := advance h926 h885 h912 152751 1824405 1692030 (by decide +kernel)
  let h928 := advance h927 h884 h913 158447 2113027 1965005 (by decide +kernel)
  let h929 := advance h928 h883 h914 165187 2546828 2375263 (by decide +kernel)
  let h930 := retreat (r24) h877 h914 87096 5122684 4482348 (by decide +kernel)
  let h931 := retreat h930 h876 h913 93310 3961473 3506633 (by decide +kernel)
  let h932 := retreat h931 h875 h912 98862 3223794 2878301 (by decide +kernel)
  let h933 := retreat h932 h874 h911 103932 2735732 2459009 (by decide +kernel)
  let h934 := retreat h933 h873 h910 108665 2406748 2175178 (by decide +kernel)
  let h935 := retreat h934 h872 h909 113182 2186609 1985384 (by decide +kernel)
  let h936 := retreat h935 h871 h908 117589 2046533 1865715 (by decide +kernel)
  let h937 := retreat h936 h870 h907 122016 1986170 1817262 (by decide +kernel)
  let h938 := retreat h937 hi h906 126680 2041166 1873879 (by decide +kernel)
  let h939 := retreat h938 h869 h905 131784 2196662 2023259 (by decide +kernel)
  let h940 := retreat h939 h868 h904 137452 2410461 2227551 (by decide +kernel)
  let h941 := retreat h940 h867 h903 143920 2751349 2551181 (by decide +kernel)
  let h942 := retreat h941 h866 h902 151494 3296235 3067202 (by decide +kernel)
  let h943 := retreat h942 h442 h901 160897 4678065 4369269 (by decide +kernel)
  let h944 := rise h915 h943 h442 60480114 ⟨10480110,35760386,37489067,14479228,1791209⟩ (by decide +kernel)
  let h945 := rise h916 h942 h944 61221852 ⟨11221848,36533998,36839410,13752250,1652494⟩ (by decide +kernel)
  let h946 := rise h917 h941 h945 61896784 ⟨11896780,37235852,36250472,13091788,1525108⟩ (by decide +kernel)
  let h947 := rise h918 h940 h946 62522146 ⟨12522142,37864857,35702996,12498005,1412000⟩ (by decide +kernel)
  let h948 := rise h920 h938 hi 63573989 ⟨13573985,38866929,34778513,11546247,1234326⟩ (by decide +kernel)
  let h949 := rise h921 h937 h948 64137450 ⟨14137446,39375185,34279549,11061519,1146301⟩ (by decide +kernel)
  let h950 := rise h922 h936 h949 64702944 ⟨14702940,39863408,33777203,10593410,1063039⟩ (by decide +kernel)
  let h951 := rise h923 h935 h950 65282856 ⟨15282852,40342497,33260861,10131155,982635⟩ (by decide +kernel)
  let h952 := rise h924 h934 h951 65890423 ⟨15890419,40822358,32718923,9664828,903472⟩ (by decide +kernel)
  let h953 := rise h925 h933 h952 66540875 ⟨16540871,41312664,32137862,9184492,824111⟩ (by decide +kernel)
  let h954 := rise h926 h932 h953 67252799 ⟨17252795,41823642,31501034,8679326,743203⟩ (by decide +kernel)
  let h955 := rise h927 h931 h954 68049964 ⟨18049960,42366899,30786953,8136753,659435⟩ (by decide +kernel)
  let h963 := fall h929 (r24) h463 68478301 ⟨19400590,43329275,29566276,7190467,513392⟩ (by decide +kernel)
  let h964 := fall h928 h930 h963 67663053 ⟨18478296,42709657,30401692,7806673,603682⟩ (by decide +kernel)
  let h965 := fall h927 h931 h964 66932274 ⟨17663048,42146876,31135421,8365434,689221⟩ (by decide +kernel)
  let h966 := fall h926 h932 h965 66265798 ⟨16932269,41623434,31790784,8882246,771267⟩ (by decide +kernel)
  let h967 := fall h925 h933 h966 65646467 ⟨16265792,41126249,32387090,9369773,851096⟩ (by decide +kernel)
  let h968 := fall h924 h934 h967 65059643 ⟨15646461,40644513,32940173,9838843,930010⟩ (by decide +kernel)
  let h969 := fall h923 h935 h968 64492434 ⟨15059638,40168467,33463261,10299261,1009373⟩ (by decide +kernel)
  let h970 := fall h922 h936 h969 63932871 ⟨14492429,39688528,33967829,10760526,1090688⟩ (by decide +kernel)
  let h971 := fall h921 h937 h970 63369034 ⟨13932866,39194460,34464324,11232644,1175706⟩ (by decide +kernel)
  let h972 := fall h920 h938 h971 62788088 ⟨13369029,38674484,34962868,11727048,1266571⟩ (by decide +kernel)
  let h973 := fall h919 h939 h972 62175328 ⟨12788083,38114417,35474243,12257243,1366014⟩ (by decide +kernel)
  let h974 := fall h918 h940 h973 61513574 ⟨12175323,37497433,36010833,12839039,1477372⟩ (by decide +kernel)
  let h975 := fall h917 h941 h974 60780975 ⟨11513569,36800796,36586851,13493534,1605250⟩ (by decide +kernel)
  let h976 := fall h916 h942 h975 59948813 ⟨10780970,35993862,37220456,14248874,1755838⟩ (by decide +kernel)
  let h977 := fall h915 h943 h976 58988550 ⟨9948808,35050602,37939002,15129158,1932430⟩ (by decide +kernel)
  let h978 := fall (l9) (r9) h977 57655404 ⟨8988545,33617619,38656807,16500965,2236064⟩ (by decide +kernel)
  let h979 := fall (l8) (r8) h978 55990651 ⟨7655399,31891767,39788546,18088615,2575673⟩ (by decide +kernel)
  let h982 := jump (l8) (r8) h979 h440 1664752 ⟨7655399,31891767,39788546,18088615,2575673⟩ ⟨8579840,33466520,39094048,16640964,2218628⟩ (by decide +kernel)
  let h983 := jump (l9) (r9) h978 h441 1333145 ⟨8988545,33617619,38656807,16500965,2236064⟩ ⟨9664736,34614999,38117128,15581179,2021958⟩ (by decide +kernel)
  let h984 := jump h915 h943 h977 h442 960262 ⟨9948808,35050602,37939002,15129158,1932430⟩ ⟨10480110,35760386,37489067,14479228,1791209⟩ (by decide +kernel)
  let h985 := jump h916 h942 h976 h944 832161 ⟨10780970,35993862,37220456,14248874,1755838⟩ ⟨11221848,36533998,36839410,13752250,1652494⟩ (by decide +kernel)
  let h986 := jump h917 h941 h975 h945 732598 ⟨11513569,36800796,36586851,13493534,1605250⟩ ⟨11896780,37235852,36250472,13091788,1525108⟩ (by decide +kernel)
  let h987 := jump h918 h940 h974 h946 661753 ⟨12175323,37497433,36010833,12839039,1477372⟩ ⟨12522142,37864857,35702996,12498005,1412000⟩ (by decide +kernel)
  let h988 := jump h919 h939 h973 h947 612759 ⟨12788083,38114417,35474243,12257243,1366014⟩ ⟨13113536,38437630,35183048,11955454,1310332⟩ (by decide +kernel)
  let h989 := jump h920 h938 h972 hi 580945 ⟨13369029,38674484,34962868,11727048,1266571⟩ ⟨13573985,38866929,34778513,11546247,1234326⟩ (by decide +kernel)
  let h990 := jump h921 h937 h971 h948 563836 ⟨13932866,39194460,34464324,11232644,1175706⟩ ⟨14137446,39375185,34279549,11061519,1146301⟩ (by decide +kernel)
  let h991 := jump h922 h936 h970 h949 565494 ⟨14492429,39688528,33967829,10760526,1090688⟩ ⟨14702940,39863408,33777203,10593410,1063039⟩ (by decide +kernel)
  let h992 := jump h923 h935 h969 h950 579912 ⟨15059638,40168467,33463261,10299261,1009373⟩ ⟨15282852,40342497,33260861,10131155,982635⟩ (by decide +kernel)
  let h993 := jump h924 h934 h968 h951 607567 ⟨15646461,40644513,32940173,9838843,930010⟩ ⟨15890419,40822358,32718923,9664828,903472⟩ (by decide +kernel)
  let h994 := jump h925 h933 h967 h952 650452 ⟨16265792,41126249,32387090,9369773,851096⟩ ⟨16540871,41312664,32137862,9184492,824111⟩ (by decide +kernel)
  let h995 := jump h926 h932 h966 h953 711924 ⟨16932269,41623434,31790784,8882246,771267⟩ ⟨17252795,41823642,31501034,8679326,743203⟩ (by decide +kernel)
  let h996 := jump h927 h931 h965 h954 797165 ⟨17663048,42146876,31135421,8365434,689221⟩ ⟨18049960,42366899,30786953,8136753,659435⟩ (by decide +kernel)
  let h997 := jump h928 h930 h964 h955 913872 ⟨18478296,42709657,30401692,7806673,603682⟩ ⟨18963832,42956547,29966783,7541321,571517⟩ (by decide +kernel)
  let h998 := advance (l8) h978 h982 86418 4460696 3823453 (by decide +kernel)
  let h999 := advance h998 h977 h983 91880 3384667 2941752 (by decide +kernel)
  let h1014 := retreat (r24) h955 h997 85019 3268934 2860317 (by decide +kernel)
  let h1015 := retreat h1014 h954 h996 89575 2758792 2434300 (by decide +kernel)
  let h1016 := retreat h1015 h953 h995 93777 2395132 2127743 (by decide +kernel)
  let h1017 := retreat h1016 h952 h994 97717 2134572 1906949 (by decide +kernel)
  let h1018 := retreat h1017 h951 h993 101477 1949560 1750049 (by decide +kernel)
  let h1019 := retreat h1018 h950 h992 105128 1822551 1642948 (by decide +kernel)
  let h1020 := retreat h1019 h949 h991 108738 1742598 1576838 (by decide +kernel)
  let h1021 := retreat h1020 h948 h990 112377 1704662 1547894 (by decide +kernel)
  let h1022 := retreat h1021 hi h989 116151 1723489 1570122 (by decide +kernel)
  let h1023 := retreat h1022 h947 h988 120156 1789015 1634990 (by decide +kernel)
  let h1024 := retreat h1023 h946 h987 124480 1894400 1736738 (by decide +kernel)
  let h1025 := retreat h1024 h945 h986 129242 2054229 1889204 (by decide +kernel)
  let h1026 := retreat h1025 h944 h985 134588 2282266 2105677 (by decide +kernel)
  let h1027 := retreat h1026 h442 h984 140643 2571788 2380702 (by decide +kernel)
  let h1028 := retreat h1027 h441 h983 148358 3464957 3218591 (by decide +kernel)
  let h1029 := retreat h1028 h440 h982 157225 4189036 3906676 (by decide +kernel)
  let h1030 := rise (l8) h1029 h440 58363581 ⟨8363577,33578723,39450128,16457247,2150325⟩ (by decide +kernel)
  let h1031 := rise h998 h1028 h1030 59175085 ⟨9175081,34585199,38728382,15541639,1969699⟩ (by decide +kernel)
  let h1032 := rise h999 h1027 h1031 59861859 ⟨9861855,35407268,38121493,14788130,1821254⟩ (by decide +kernel)
  exact stop h976 h1032 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
lemma case16 {p : Track} (hi : Hi p 16 63000000) (lo : Lo p 17 63000000) : False := by
  let l4 : Left p 4 40000 := p.left 4 (by decide) (by decide)
  let r4 : Right p 4 280000 := p.right 4 (by decide) (by decide)
  let l5 : Left p 5 50000 := p.left 5 (by decide) (by decide)
  let r5 : Right p 5 270000 := p.right 5 (by decide) (by decide)
  let l6 : Left p 6 60000 := p.left 6 (by decide) (by decide)
  let r6 : Right p 6 260000 := p.right 6 (by decide) (by decide)
  let l7 : Left p 7 70000 := p.left 7 (by decide) (by decide)
  let r7 : Right p 7 250000 := p.right 7 (by decide) (by decide)
  let l8 : Left p 8 80000 := p.left 8 (by decide) (by decide)
  let r8 : Right p 8 240000 := p.right 8 (by decide) (by decide)
  let l9 : Left p 9 90000 := p.left 9 (by decide) (by decide)
  let r9 : Right p 9 230000 := p.right 9 (by decide) (by decide)
  let l10 : Left p 10 100000 := p.left 10 (by decide) (by decide)
  let r10 : Right p 10 220000 := p.right 10 (by decide) (by decide)
  let l11 : Left p 11 110000 := p.left 11 (by decide) (by decide)
  let r11 : Right p 11 210000 := p.right 11 (by decide) (by decide)
  let l12 : Left p 12 120000 := p.left 12 (by decide) (by decide)
  let r12 : Right p 12 200000 := p.right 12 (by decide) (by decide)
  let l13 : Left p 13 130000 := p.left 13 (by decide) (by decide)
  let r13 : Right p 13 190000 := p.right 13 (by decide) (by decide)
  let l14 : Left p 14 140000 := p.left 14 (by decide) (by decide)
  let r14 : Right p 14 180000 := p.right 14 (by decide) (by decide)
  let l15 : Left p 15 150000 := p.left 15 (by decide) (by decide)
  let r15 : Right p 15 170000 := p.right 15 (by decide) (by decide)
  let l16 : Left p 16 160000 := p.left 16 (by decide) (by decide)
  let r16 : Right p 16 160000 := p.right 16 (by decide) (by decide)
  let l17 : Left p 17 170000 := p.left 17 (by decide) (by decide)
  let r17 : Right p 17 150000 := p.right 17 (by decide) (by decide)
  let l18 : Left p 18 180000 := p.left 18 (by decide) (by decide)
  let r18 : Right p 18 140000 := p.right 18 (by decide) (by decide)
  let l19 : Left p 19 190000 := p.left 19 (by decide) (by decide)
  let r19 : Right p 19 130000 := p.right 19 (by decide) (by decide)
  let l20 : Left p 20 200000 := p.left 20 (by decide) (by decide)
  let r20 : Right p 20 120000 := p.right 20 (by decide) (by decide)
  let l21 : Left p 21 210000 := p.left 21 (by decide) (by decide)
  let r21 : Right p 21 110000 := p.right 21 (by decide) (by decide)
  let l22 : Left p 22 220000 := p.left 22 (by decide) (by decide)
  let r22 : Right p 22 100000 := p.right 22 (by decide) (by decide)
  let l23 : Left p 23 230000 := p.left 23 (by decide) (by decide)
  let r23 : Right p 23 90000 := p.right 23 (by decide) (by decide)
  let l24 : Left p 24 240000 := p.left 24 (by decide) (by decide)
  let r24 : Right p 24 80000 := p.right 24 (by decide) (by decide)
  let l25 : Left p 25 250000 := p.left 25 (by decide) (by decide)
  let r25 : Right p 25 70000 := p.right 25 (by decide) (by decide)
  let l26 : Left p 26 260000 := p.left 26 (by decide) (by decide)
  let r26 : Right p 26 60000 := p.right 26 (by decide) (by decide)
  let l27 : Left p 27 270000 := p.left 27 (by decide) (by decide)
  let r27 : Right p 27 50000 := p.right 27 (by decide) (by decide)
  let l28 : Left p 28 280000 := p.left 28 (by decide) (by decide)
  let r28 : Right p 28 40000 := p.right 28 (by decide) (by decide)
  let l29 : Left p 29 290000 := p.left 29 (by decide) (by decide)
  let r29 : Right p 29 40000 := p.right 29 (by decide) (by decide)
  let l30 : Left p 30 300000 := p.left 30 (by decide) (by decide)
  let r30 : Right p 30 40000 := p.right 30 (by decide) (by decide)
  let l31 : Left p 31 310000 := p.left 31 (by decide) (by decide)
  let r31 : Right p 31 40000 := p.right 31 (by decide) (by decide)
  let base4 : Hi p 4 50000004 := p.base
  let end32 : Lo p 32 100000000 := p.full.ge
  let h1033 := rise (l4) (r4) base4 52505975 ⟨2505971,25121407,45532445,23547021,3293156⟩ (by decide +kernel)
  let h1034 := rise (l5) (r5) h1033 54448675 ⟨4448671,28244955,43172107,21150137,2984130⟩ (by decide +kernel)
  let h1035 := rise (l6) (r6) h1034 56035228 ⟨6035224,30436427,41510245,19324033,2694071⟩ (by decide +kernel)
  let h1036 := rise (l7) (r7) h1035 57386995 ⟨7386991,32110450,40199424,17862750,2440385⟩ (by decide +kernel)
  let h1037 := rise (l8) (r8) h1036 58579844 ⟨8579840,33466520,39094048,16640964,2218628⟩ (by decide +kernel)
  let h1038 := rise (l9) (r9) h1037 59664740 ⟨9664736,34614999,38117128,15581179,2021958⟩ (by decide +kernel)
  let h1039 := rise (l10) (r10) h1038 60678618 ⟨10678614,35623210,37221106,14632662,1844408⟩ (by decide +kernel)
  let h1040 := rise (l11) (r11) h1039 61650643 ⟨11650639,36535590,36372582,13759982,1681207⟩ (by decide +kernel)
  let h1041 := rise (l12) (r12) h1040 62606273 ⟨12606269,37383700,35544920,12936556,1528555⟩ (by decide +kernel)
  let h1042 := rise (l13) (r13) h1041 63570433 ⟨13570429,38191646,34713854,12140730,1383341⟩ (by decide +kernel)
  let h1043 := rise (l14) (r14) h1042 64570675 ⟨14570671,38979309,33854009,11353103,1242908⟩ (by decide +kernel)
  let h1044 := rise (l16) (r16) hi 64052632 ⟨14052628,38433169,34314279,11861423,1338501⟩ (by decide +kernel)
  let h1045 := rise (l17) (r17) h1044 65115009 ⟨15115005,39316795,33408346,10983431,1176423⟩ (by decide +kernel)
  let h1046 := rise (l18) (r18) h1045 66232021 ⟨16232017,40169005,32451120,10122713,1025145⟩ (by decide +kernel)
  let h1047 := rise (l19) (r19) h1046 67458294 ⟨17458290,41017919,31396988,9247191,879612⟩ (by decide +kernel)
  let h1048 := rise (l20) (r20) h1047 68872020 ⟨18872016,41885940,30181410,8324472,736162⟩ (by decide +kernel)
  let h1049 := rise (l21) (r21) h1048 70600510 ⟨20600506,42787928,28702804,7316664,592098⟩ (by decide +kernel)
  let h1054 := fall (l31) (r31) end32 84985334 ⟨49999994,40516127,8915527,561925,6427⟩ (by decide +kernel)
  let h1055 := fall (l30) (r30) h1054 78668401 ⟨34985328,46495605,16758707,1728063,32297⟩ (by decide +kernel)
  let h1056 := fall (l29) (r29) h1055 75466682 ⟨28668367,47365060,21194222,2709636,62715⟩ (by decide +kernel)
  let h1057 := fall (l28) (r28) h1056 73661469 ⟨25466676,47291989,23750036,3403133,88166⟩ (by decide +kernel)
  let h1058 := fall (l27) (r27) h1057 72059134 ⟨23661464,45902107,25645917,4592525,197987⟩ (by decide +kernel)
  let h1059 := fall (l26) (r26) h1058 70652151 ⟨22059128,44768851,27210233,5645073,316715⟩ (by decide +kernel)
  let h1060 := fall (l25) (r25) h1059 69400595 ⟨20652146,43777367,28530904,6599887,439696⟩ (by decide +kernel)
  let h1061 := fall (l24) (r24) h1060 68264785 ⟨19400590,42873508,29675720,7484816,565366⟩ (by decide +kernel)
  let h1062 := fall (l23) (r23) h1061 67210754 ⟨18264780,42023764,30694959,8322686,693811⟩ (by decide +kernel)
  let h1063 := fall (l22) (r22) h1062 66209474 ⟨17210749,41202691,31626486,9133855,826219⟩ (by decide +kernel)
  let h1064 := fall (l21) (r21) h1063 65234670 ⟨16209469,40387481,32500079,9938203,964768⟩ (by decide +kernel)
  let h1065 := fall (l20) (r20) h1064 64260161 ⟨15234665,39554329,33340831,10757335,1112840⟩ (by decide +kernel)
  let h1066 := fall (l19) (r19) h1065 63256471 ⟨14260156,38674577,34171911,11617707,1275649⟩ (by decide +kernel)
  let h1067 := fall (l18) (r18) h1066 62185699 ⟨13256466,37708933,35017145,12555843,1461613⟩ (by decide +kernel)
  let h1068 := fall (l16) (r16) lo 61894915 ⟨12999995,37445859,35211491,12819121,1523534⟩ (by decide +kernel)
  let h1069 := fall (l15) (r15) h1068 60676708 ⟨11894910,36320031,36130469,13906161,1748429⟩ (by decide +kernel)
  let h1070 := fall (l14) (r14) h1069 59246693 ⟨10676703,34938528,37118752,15226872,2039145⟩ (by decide +kernel)
  let h1071 := fall (l13) (r13) h1070 57414774 ⟨9246688,33079747,38220622,16991859,2461084⟩ (by decide +kernel)
  let h1072 := fall (l12) (r12) h1071 54726744 ⟨7414769,30205687,39452944,19724951,3201649⟩ (by decide +kernel)
  let h1075 := jump (l12) (r12) h1072 h1040 2688029 ⟨7414769,30205687,39452944,19724951,3201649⟩ ⟨12606269,37383700,35544920,12936556,1528555⟩ (by decide +kernel)
  let h1076 := jump (l13) (r13) h1071 h1041 1831918 ⟨9246688,33079747,38220622,16991859,2461084⟩ ⟨13570429,38191646,34713854,12140730,1383341⟩ (by decide +kernel)
  let h1077 := jump (l14) (r14) h1070 h1042 1430014 ⟨10676703,34938528,37118752,15226872,2039145⟩ ⟨14570671,38979309,33854009,11353103,1242908⟩ (by decide +kernel)
  let h1078 := jump (l15) (r15) h1069 h1043 1218206 ⟨11894910,36320031,36130469,13906161,1748429⟩ ⟨15641219,39764368,32935177,10554366,1104870⟩ (by decide +kernel)
  let h1079 := jump (l16) (r16) h1068 hi 1105084 ⟨12999995,37445859,35211491,12819121,1523534⟩ ⟨14052628,38433169,34314279,11861423,1338501⟩ (by decide +kernel)
  let h1080 := jump (l17) (r17) lo h1044 1062377 ⟨14053285,38426299,34323086,11861791,1335539⟩ ⟨15115005,39316795,33408346,10983431,1176423⟩ (by decide +kernel)
  let h1081 := jump (l18) (r18) h1067 h1045 1117012 ⟨13256466,37708933,35017145,12555843,1461613⟩ ⟨16232017,40169005,32451120,10122713,1025145⟩ (by decide +kernel)
  let h1082 := jump (l19) (r19) h1066 h1046 1226273 ⟨14260156,38674577,34171911,11617707,1275649⟩ ⟨17458290,41017919,31396988,9247191,879612⟩ (by decide +kernel)
  let h1083 := jump (l20) (r20) h1065 h1047 1413726 ⟨15234665,39554329,33340831,10757335,1112840⟩ ⟨18872016,41885940,30181410,8324472,736162⟩ (by decide +kernel)
  let h1084 := jump (l21) (r21) h1064 h1048 1728490 ⟨16209469,40387481,32500079,9938203,964768⟩ ⟨20600506,42787928,28702804,7316664,592098⟩ (by decide +kernel)
  let h1085 := jump (l22) (r22) h1063 h1049 2275679 ⟨17210749,41202691,31626486,9133855,826219⟩ ⟨22876185,43716638,26786100,6175186,445891⟩ (by decide +kernel)
  let h1087 := advance (l12) h1071 h1075 129878 6841400 6219454 (by decide +kernel)
  let h1088 := advance h1087 h1070 h1076 138375 4377009 4011887 (by decide +kernel)
  let h1089 := advance h1088 h1069 h1077 145710 3260149 3006193 (by decide +kernel)
  let h1090 := advance h1089 h1068 h1078 152303 2673361 2476370 (by decide +kernel)
  let h1091 := advance h1090 lo h1079 158469 2345943 2181087 (by decide +kernel)
  let h1092 := advance h1091 h1067 h1080 164712 2297457 2142713 (by decide +kernel)
  let h1093 := advance h1092 h1066 h1081 171220 2341175 2189850 (by decide +kernel)
  let h1094 := advance h1093 h1065 h1082 178224 2497504 2342591 (by decide +kernel)
  let h1095 := advance h1094 h1064 h1083 185991 2801830 2635276 (by decide +kernel)
  let h1096 := advance h1095 h1063 h1084 194792 3335317 3145800 (by decide +kernel)
  let h1097 := advance h1096 h1062 h1085 204637 4274751 4043423 (by decide +kernel)
  let h1098 := retreat (r23) h1049 h1085 99834 8708108 7740540 (by decide +kernel)
  let h1099 := retreat h1098 h1048 h1084 108796 6170974 5552850 (by decide +kernel)
  let h1100 := retreat h1099 h1047 h1083 116933 4784082 4344352 (by decide +kernel)
  let h1101 := retreat h1100 h1046 h1082 124474 3971070 3631467 (by decide +kernel)
  let h1102 := retreat h1101 h1045 h1081 131646 3481698 3201985 (by decide +kernel)
  let h1103 := retreat h1102 h1044 h1080 138655 3198317 2955368 (by decide +kernel)
  let h1104 := retreat h1103 hi h1079 145936 3218864 2986714 (by decide +kernel)
  let h1105 := retreat h1104 h1043 h1078 154135 3691356 3438412 (by decide +kernel)
  let h1106 := retreat h1105 h1042 h1077 163168 4197766 3925422 (by decide +kernel)
  let h1107 := retreat h1106 h1041 h1076 173076 5218844 4898999 (by decide +kernel)
  let h1108 := rise h1087 h1107 h1041 63507392 ⟨13507388,38245945,34781254,12095197,1370216⟩ (by decide +kernel)
  let h1109 := rise h1088 h1106 h1108 64423058 ⟨14423054,39002524,33990986,11347808,1235628⟩ (by decide +kernel)
  let h1110 := rise h1090 h1104 hi 63929117 ⟨13929113,38542821,34437884,11779317,1310865⟩ (by decide +kernel)
  let h1111 := rise h1091 h1103 h1110 64852311 ⟨14852307,39341720,33642103,10997874,1165996⟩ (by decide +kernel)
  let h1112 := rise h1092 h1102 h1111 65808727 ⟨15808723,40101346,32813040,10244234,1032657⟩ (by decide +kernel)
  let h1113 := rise h1093 h1101 h1112 66840408 ⟨16840404,40851394,31916106,9486898,905198⟩ (by decide +kernel)
  let h1114 := rise h1094 h1100 h1113 68001765 ⟨18001761,41615099,30905886,8697519,779735⟩ (by decide +kernel)
  let h1115 := rise h1095 h1099 h1114 69372250 ⟨19372246,42413382,29716706,7844518,653148⟩ (by decide +kernel)
  let h1116 := rise h1096 h1098 h1115 71081056 ⟨21081052,43262176,28244552,6889160,523060⟩ (by decide +kernel)
  let h1121 := fall h1097 (r23) h1061 67274507 ⟨18264780,42153425,30672537,8233559,675699⟩ (by decide +kernel)
  let h1122 := fall h1096 h1098 h1121 66340433 ⟨17274502,41391436,31551917,8985582,796563⟩ (by decide +kernel)
  let h1123 := fall h1095 h1099 h1122 65447050 ⟨16340428,40656695,32372446,9711511,918920⟩ (by decide +kernel)
  let h1124 := fall h1094 h1100 h1123 64574320 ⟨15447045,39925142,33151395,10430884,1045534⟩ (by decide +kernel)
  let h1125 := fall h1093 h1101 h1124 63697968 ⟨14574315,39171111,33907224,11166831,1180519⟩ (by decide +kernel)
  let h1126 := fall h1092 h1102 h1125 62788393 ⟨13697963,38364613,34660195,11947491,1329738⟩ (by decide +kernel)
  let h1127 := fall h1090 h1104 lo 62025810 ⟨12999995,37666681,35240695,12621827,1470802⟩ (by decide +kernel)
  let h1128 := fall h1089 h1105 h1127 60943359 ⟨12025805,36653384,36059248,13591568,1669995⟩ (by decide +kernel)
  let h1129 := fall h1088 h1106 h1128 59673650 ⟨10943354,35420360,36948013,14764078,1924195⟩ (by decide +kernel)
  let h1130 := fall h1087 h1107 h1129 58077757 ⟨9673645,33808794,37950275,16289516,2277770⟩ (by decide +kernel)
  let h1131 := fall (l12) (r12) h1130 55787194 ⟨8077752,31368956,39057926,18615048,2880318⟩ (by decide +kernel)
  let h1136 := jump (l12) (r12) h1131 h1040 2290562 ⟨8077752,31368956,39057926,18615048,2880318⟩ ⟨12606269,37383700,35544920,12936556,1528555⟩ (by decide +kernel)
  let h1137 := jump h1087 h1107 h1130 h1041 1595892 ⟨9673645,33808794,37950275,16289516,2277770⟩ ⟨13507388,38245945,34781254,12095197,1370216⟩ (by decide +kernel)
  let h1138 := jump h1088 h1106 h1129 h1108 1269708 ⟨10943354,35420360,36948013,14764078,1924195⟩ ⟨14423054,39002524,33990986,11347808,1235628⟩ (by decide +kernel)
  let h1139 := jump h1089 h1105 h1128 h1109 1082450 ⟨12025805,36653384,36059248,13591568,1669995⟩ ⟨15377254,39749706,33165901,10602296,1104843⟩ (by decide +kernel)
  let h1140 := jump h1090 h1104 h1127 hi 974189 ⟨12999995,37666681,35240695,12621827,1470802⟩ ⟨13929113,38542821,34437884,11779317,1310865⟩ (by decide +kernel)
  let h1141 := jump h1091 h1103 lo h1110 923194 ⟨13920008,38544680,34455599,11774730,1304983⟩ ⟨14852307,39341720,33642103,10997874,1165996⟩ (by decide +kernel)
  let h1142 := jump h1092 h1102 h1126 h1111 956416 ⟨13697963,38364613,34660195,11947491,1329738⟩ ⟨15808723,40101346,32813040,10244234,1032657⟩ (by decide +kernel)
  let h1143 := jump h1093 h1101 h1125 h1112 1031681 ⟨14574315,39171111,33907224,11166831,1180519⟩ ⟨16840404,40851394,31916106,9486898,905198⟩ (by decide +kernel)
  let h1144 := jump h1094 h1100 h1124 h1113 1161357 ⟨15447045,39925142,33151395,10430884,1045534⟩ ⟨18001761,41615099,30905886,8697519,779735⟩ (by decide +kernel)
  let h1145 := jump h1095 h1099 h1123 h1114 1370485 ⟨16340428,40656695,32372446,9711511,918920⟩ ⟨19372246,42413382,29716706,7844518,653148⟩ (by decide +kernel)
  let h1146 := jump h1096 h1098 h1122 h1115 1708806 ⟨17274502,41391436,31551917,8985582,796563⟩ ⟨21081052,43262176,28244552,6889160,523060⟩ (by decide +kernel)
  let h1147 := jump h1097 (r23) h1121 h1116 2283558 ⟨18264780,42153425,30672537,8233559,675699⟩ ⟨23364610,44155089,26308825,5782867,388609⟩ (by decide +kernel)
  let h1148 := advance (l12) h1130 h1136 129338 5712945 5193586 (by decide +kernel)
  let h1149 := advance h1148 h1129 h1137 137082 3767671 3451956 (by decide +kernel)
  let h1150 := advance h1149 h1128 h1138 143753 2875680 2649394 (by decide +kernel)
  let h1151 := advance h1150 h1127 h1139 149713 2369804 2192626 (by decide +kernel)
  let h1152 := advance h1151 lo h1140 155235 2070973 1922742 (by decide +kernel)
  let h1153 := advance h1152 h1126 h1141 160681 1967787 1832297 (by decide +kernel)
  let h1154 := advance h1153 h1125 h1142 166311 1985378 1853617 (by decide +kernel)
  let h1155 := advance h1154 h1124 h1143 172321 2088844 1955210 (by decide +kernel)
  let h1156 := advance h1155 h1123 h1144 178939 2294855 2153477 (by decide +kernel)
  let h1157 := advance h1156 h1122 h1145 186433 2642775 2486341 (by decide +kernel)
  let h1158 := advance h1157 h1121 h1146 195074 3213778 3031625 (by decide +kernel)
  let h1159 := advance h1158 h1061 h1147 204873 4184683 3958574 (by decide +kernel)
  let h1160 := retreat (r24) h1116 h1147 89648 9024468 7896409 (by decide +kernel)
  let h1161 := retreat h1160 h1115 h1146 98248 6279766 5579274 (by decide +kernel)
  let h1162 := retreat h1161 h1114 h1145 105908 4768340 4283002 (by decide +kernel)
  let h1163 := retreat h1162 h1113 h1144 112864 3867502 3502326 (by decide +kernel)
  let h1164 := retreat h1163 h1112 h1143 119345 3310720 3017382 (by decide +kernel)
  let h1165 := retreat h1164 h1111 h1142 125553 2969993 2721135 (by decide +kernel)
  let h1166 := retreat h1165 h1110 h1141 131672 2780880 2559389 (by decide +kernel)
  let h1167 := retreat h1166 hi h1140 138116 2849341 2632944 (by decide +kernel)
  let h1168 := retreat h1167 h1109 h1139 145473 3280046 3042561 (by decide +kernel)
  let h1169 := retreat h1168 h1108 h1138 153717 3736188 3479357 (by decide +kernel)
  let h1170 := retreat h1169 h1041 h1137 163079 4564767 4267807 (by decide +kernel)
  let h1171 := rise h1148 h1170 h1041 63459344 ⟨13459340,38287369,34832332,12060961,1359998⟩ (by decide +kernel)
  let h1172 := rise h1149 h1169 h1171 64317231 ⟨14317227,39013696,34089554,11348272,1231251⟩ (by decide +kernel)
  let h1173 := rise h1151 h1167 hi 63863155 ⟨13863151,38600978,34505259,11733944,1296668⟩ (by decide +kernel)
  let h1174 := rise h1152 h1166 h1173 64715639 ⟨14715635,39350424,33766577,11005654,1161710⟩ (by decide +kernel)
  let h1175 := rise h1153 h1165 h1174 65590628 ⟨15590624,40062029,33004025,10305923,1037399⟩ (by decide +kernel)
  let h1176 := rise h1154 h1164 h1175 66522872 ⟨16522868,40761919,32188881,9607521,918811⟩ (by decide +kernel)
  let h1177 := rise h1155 h1163 h1176 67555503 ⟨17555499,41471311,31284773,8886013,802404⟩ (by decide +kernel)
  let h1178 := rise h1156 h1162 h1177 68748686 ⟨18748682,42210045,30241155,8114839,685279⟩ (by decide +kernel)
  let h1179 := rise h1157 h1161 h1178 70195213 ⟨20195209,42996391,28981386,7261963,565051⟩ (by decide +kernel)
  let h1184 := fall h1159 (r24) h1060 68343863 ⟨19400590,43040952,29637364,7375508,545586⟩ (by decide +kernel)
  let h1185 := fall h1158 h1160 h1184 67372799 ⟨18343858,42264716,30590740,8140136,660550⟩ (by decide +kernel)
  let h1186 := fall h1157 h1161 h1185 66472681 ⟨17372794,41545686,31454717,8853056,773747⟩ (by decide +kernel)
  let h1187 := fall h1156 h1162 h1186 65623805 ⟨16472676,40857534,32249101,9533712,886977⟩ (by decide +kernel)
  let h1188 := fall h1155 h1163 h1187 64804496 ⟨15623800,40177721,32993962,10201697,1002820⟩ (by decide +kernel)
  let h1189 := fall h1154 h1164 h1188 63991815 ⟨14804491,39484689,33709010,10877209,1124601⟩ (by decide +kernel)
  let h1190 := fall h1153 h1165 h1189 63160293 ⟨13991810,38754384,34413774,11583232,1256800⟩ (by decide +kernel)
  let h1191 := fall h1151 h1167 lo 62095580 ⟨12999995,37784711,35256544,12515119,1443631⟩ (by decide +kernel)
  let h1192 := fall h1150 h1168 h1191 61091361 ⟨12095575,36841796,36021844,13414068,1626717⟩ (by decide +kernel)
  let h1193 := fall h1149 h1169 h1192 59919487 ⟨11091356,35703652,36854173,14493222,1857597⟩ (by decide +kernel)
  let h1194 := fall h1148 h1170 h1193 58463490 ⟨9919482,34237487,37792882,15877807,2172342⟩ (by decide +kernel)
  let h1195 := fall (l12) (r12) h1194 56373636 ⟨8463485,32005679,38806495,18010577,2713764⟩ (by decide +kernel)
  let h1200 := jump (l12) (r12) h1195 h1040 2089853 ⟨8463485,32005679,38806495,18010577,2713764⟩ ⟨12606269,37383700,35544920,12936556,1528555⟩ (by decide +kernel)
  let h1201 := jump h1148 h1170 h1194 h1041 1455996 ⟨9919482,34237487,37792882,15877807,2172342⟩ ⟨13459340,38287369,34832332,12060961,1359998⟩ (by decide +kernel)
  let h1202 := jump h1149 h1169 h1193 h1171 1171873 ⟨11091356,35703652,36854173,14493222,1857597⟩ ⟨14317227,39013696,34089554,11348272,1231251⟩ (by decide +kernel)
  let h1203 := jump h1150 h1168 h1192 h1172 1004218 ⟨12095575,36841796,36021844,13414068,1626717⟩ ⟨15202255,39724362,33320905,10645008,1107470⟩ (by decide +kernel)
  let h1204 := jump h1151 h1167 h1191 hi 904419 ⟨12999995,37784711,35256544,12515119,1443631⟩ ⟨13863151,38600978,34505259,11733944,1296668⟩ (by decide +kernel)
  let h1205 := jump h1152 h1166 lo h1173 852484 ⟨13851914,38604635,34525213,11728013,1290225⟩ ⟨14715635,39350424,33766577,11005654,1161710⟩ (by decide +kernel)
  let h1206 := jump h1153 h1165 h1190 h1174 874989 ⟨13991810,38754384,34413774,11583232,1256800⟩ ⟨15590624,40062029,33004025,10305923,1037399⟩ (by decide +kernel)
  let h1207 := jump h1154 h1164 h1189 h1175 932244 ⟨14804491,39484689,33709010,10877209,1124601⟩ ⟨16522868,40761919,32188881,9607521,918811⟩ (by decide +kernel)
  let h1208 := jump h1155 h1163 h1188 h1176 1032631 ⟨15623800,40177721,32993962,10201697,1002820⟩ ⟨17555499,41471311,31284773,8886013,802404⟩ (by decide +kernel)
  let h1209 := jump h1156 h1162 h1187 h1177 1193183 ⟨16472676,40857534,32249101,9533712,886977⟩ ⟨18748682,42210045,30241155,8114839,685279⟩ (by decide +kernel)
  let h1210 := jump h1157 h1161 h1186 h1178 1446527 ⟨17372794,41545686,31454717,8853056,773747⟩ ⟨20195209,42996391,28981386,7261963,565051⟩ (by decide +kernel)
  let h1211 := jump h1158 h1160 h1185 h1179 1857844 ⟨18343858,42264716,30590740,8140136,660550⟩ ⟨22053053,43841271,27379293,6286241,440142⟩ (by decide +kernel)
  let h1212 := advance (l12) h1194 h1200 128910 5152270 4683881 (by decide +kernel)
  let h1213 := advance h1212 h1193 h1201 136147 3414321 3127186 (by decide +kernel)
  let h1214 := advance h1213 h1192 h1202 142384 2644890 2435222 (by decide +kernel)
  let h1215 := advance h1214 h1191 h1203 147958 2196232 2030333 (by decide +kernel)
  let h1216 := advance h1215 lo h1204 153114 1924540 1785038 (by decide +kernel)
  let h1217 := advance h1216 h1190 h1205 158128 1801335 1675467 (by decide +kernel)
  let h1218 := advance h1217 h1189 h1206 163277 1804871 1683025 (by decide +kernel)
  let h1219 := advance h1218 h1188 h1207 168730 1879141 1756543 (by decide +kernel)
  let h1220 := advance h1219 h1187 h1208 174681 2034635 1906452 (by decide +kernel)
  let h1221 := advance h1220 h1186 h1209 181367 2297275 2157776 (by decide +kernel)
  let h1222 := advance h1221 h1185 h1210 189067 2719025 2560358 (by decide +kernel)
  let h1223 := advance h1222 h1184 h1211 198029 3404864 3214719 (by decide +kernel)
  let h1224 := retreat (r24) h1179 h1211 88713 7123858 6233375 (by decide +kernel)
  let h1225 := retreat h1224 h1178 h1210 96361 5216739 4628692 (by decide +kernel)
  let h1226 := retreat h1225 h1177 h1209 103186 4103455 3677613 (by decide +kernel)
  let h1227 := retreat h1226 h1176 h1208 109424 3415601 3084587 (by decide +kernel)
  let h1228 := retreat h1227 h1175 h1207 115278 2981771 2709274 (by decide +kernel)
  let h1229 := retreat h1228 h1174 h1206 120925 2715372 2479822 (by decide +kernel)
  let h1230 := retreat h1229 h1173 h1205 126526 2571715 2359044 (by decide +kernel)
  let h1231 := retreat h1230 hi h1204 132461 2654147 2444376 (by decide +kernel)
  let h1232 := retreat h1231 h1172 h1203 139254 3044106 2814294 (by decide +kernel)
  let h1233 := retreat h1232 h1171 h1202 146909 3455159 3207039 (by decide +kernel)
  let h1234 := retreat h1233 h1041 h1201 155723 4178091 3893691 (by decide +kernel)
  let h1235 := rise h1212 h1234 h1041 63420021 ⟨13420017,38321179,34874335,12032817,1351652⟩ (by decide +kernel)
  let h1236 := rise h1213 h1233 h1235 64232402 ⟨14232398,39020904,34169090,11349600,1228008⟩ (by decide +kernel)
  let h1237 := rise h1215 h1231 hi 63812194 ⟨13812190,38645774,34557689,11698540,1285807⟩ (by decide +kernel)
  let h1238 := rise h1216 h1230 h1237 64610340 ⟨14610336,39356410,33863428,11011346,1158480⟩ (by decide +kernel)
  let h1239 := rise h1217 h1229 h1238 65423195 ⟨15423191,40030325,33152258,10353105,1041121⟩ (by decide +kernel)
  let h1240 := rise h1218 h1228 h1239 66280114 ⟨16280110,40690986,32399812,9699758,929334⟩ (by decide +kernel)
  let h1241 := rise h1219 h1227 h1240 67216217 ⟨17216213,41357747,31576208,9029947,819885⟩ (by decide +kernel)
  let h1242 := rise h1220 h1226 h1241 68278516 ⟨18278512,42049014,30641402,8320974,710098⟩ (by decide +kernel)
  let h1243 := rise h1221 h1225 h1242 69536304 ⟨19536300,42782959,29536952,7546083,597706⟩ (by decide +kernel)
  let h1249 := fall h1223 (r24) h1060 68362840 ⟨19400590,43081373,29627778,7349325,540934⟩ (by decide +kernel)
  let h1250 := fall h1222 h1224 h1249 67421083 ⟨18362835,42341392,30563592,8081632,650549⟩ (by decide +kernel)
  let h1251 := fall h1221 h1225 h1250 66555981 ⟨17421078,41657466,31403424,8760366,757666⟩ (by decide +kernel)
  let h1252 := fall h1220 h1226 h1251 65745723 ⟨16555976,41004632,32169842,9405408,864142⟩ (by decide +kernel)
  let h1253 := fall h1219 h1227 h1252 64968738 ⟨15745718,40362941,32884176,10034905,972260⟩ (by decide +kernel)
  let h1254 := fall h1218 h1228 h1253 64203696 ⟨14968733,39713714,33565978,10666754,1084821⟩ (by decide +kernel)
  let h1255 := fall h1217 h1229 h1254 63428142 ⟨14203691,39036658,34233644,11320542,1205465⟩ (by decide +kernel)
  let h1256 := fall h1215 h1231 lo 62149422 ⟨12999995,37876008,35268614,12432456,1422927⟩ (by decide +kernel)
  let h1257 := fall h1214 h1232 h1256 61205504 ⟨12149417,36987680,35992194,13276920,1593789⟩ (by decide +kernel)
  let h1258 := fall h1213 h1233 h1257 60108515 ⟨11205499,35922301,36780173,14284815,1807212⟩ (by decide +kernel)
  let h1259 := fall h1212 h1234 h1258 58757949 ⟨10108510,34565543,37668717,15563693,2093537⟩ (by decide +kernel)
  let h1260 := fall (l12) (r12) h1259 56807612 ⟨8757944,32473266,38605513,17567848,2595429⟩ (by decide +kernel)
  let h1261 := fall (l11) (r11) h1260 53823210 ⟨6807607,29234538,39855620,20647558,3454677⟩ (by decide +kernel)
  let h1264 := jump (l11) (r11) h1261 h1039 2984401 ⟨6807607,29234538,39855620,20647558,3454677⟩ ⟨11650639,36535590,36372582,13759982,1681207⟩ (by decide +kernel)
  let h1265 := jump (l12) (r12) h1260 h1040 1950336 ⟨8757944,32473266,38605513,17567848,2595429⟩ ⟨12606269,37383700,35544920,12936556,1528555⟩ (by decide +kernel)
  let h1266 := jump h1212 h1234 h1259 h1041 1350565 ⟨10108510,34565543,37668717,15563693,2093537⟩ ⟨13420017,38321179,34874335,12032817,1351652⟩ (by decide +kernel)
  let h1267 := jump h1213 h1233 h1258 h1235 1096988 ⟨11205499,35922301,36780173,14284815,1807212⟩ ⟨14232398,39020904,34169090,11349600,1228008⟩ (by decide +kernel)
  let h1268 := jump h1214 h1232 h1257 h1236 943917 ⟨12149417,36987680,35992194,13276920,1593789⟩ ⟨15064003,39701530,33444421,10680164,1109882⟩ (by decide +kernel)
  let h1269 := jump h1215 h1231 h1256 hi 850577 ⟨12999995,37876008,35268614,12432456,1422927⟩ ⟨13812190,38645774,34557689,11698540,1285807⟩ (by decide +kernel)
  let h1270 := jump h1216 h1230 lo h1237 799360 ⟨13799356,38650757,34579395,11691515,1278977⟩ ⟨14610336,39356410,33863428,11011346,1158480⟩ (by decide +kernel)
  let h1271 := jump h1217 h1229 h1255 h1238 812855 ⟨14203691,39036658,34233644,11320542,1205465⟩ ⟨15423191,40030325,33152258,10353105,1041121⟩ (by decide +kernel)
  let h1272 := jump h1218 h1228 h1254 h1239 856919 ⟨14968733,39713714,33565978,10666754,1084821⟩ ⟨16280110,40690986,32399812,9699758,929334⟩ (by decide +kernel)
  let h1273 := jump h1219 h1227 h1253 h1240 936103 ⟨15745718,40362941,32884176,10034905,972260⟩ ⟨17216213,41357747,31576208,9029947,819885⟩ (by decide +kernel)
  let h1274 := jump h1220 h1226 h1252 h1241 1062299 ⟨16555976,41004632,32169842,9405408,864142⟩ ⟨18278512,42049014,30641402,8320974,710098⟩ (by decide +kernel)
  let h1275 := jump h1221 h1225 h1251 h1242 1257788 ⟨17421078,41657466,31403424,8760366,757666⟩ ⟨19536300,42782959,29536952,7546083,597706⟩ (by decide +kernel)
  let h1276 := jump h1222 h1224 h1250 h1243 1564936 ⟨18362835,42341392,30563592,8081632,650549⟩ ⟨21101236,43575865,28170727,6671223,480949⟩ (by decide +kernel)
  let h1277 := advance (l11) h1260 h1264 119962 7818887 7036998 (by decide +kernel)
  let h1278 := advance h1277 h1259 h1265 128514 4766531 4333060 (by decide +kernel)
  let h1279 := advance h1278 h1258 h1266 135339 3150999 2885123 (by decide +kernel)
  let h1280 := advance h1279 h1257 h1267 141229 2469441 2272420 (by decide +kernel)
  let h1281 := advance h1280 h1256 h1268 146496 2062845 1905650 (by decide +kernel)
  let h1282 := advance h1281 lo h1269 151363 1811485 1678771 (by decide +kernel)
  let h1283 := advance h1282 h1255 h1270 156048 1678871 1560107 (by decide +kernel)
  let h1284 := advance h1283 h1254 h1271 160824 1669364 1555061 (by decide +kernel)
  let h1285 := advance h1284 h1253 h1272 165843 1722164 1607980 (by decide +kernel)
  let h1286 := advance h1285 h1252 h1273 171271 1841216 1723070 (by decide +kernel)
  let h1287 := advance h1286 h1251 h1274 177309 2043974 1917232 (by decide +kernel)
  let h1288 := advance h1287 h1250 h1275 184207 2365119 2223756 (by decide +kernel)
  let h1289 := advance h1288 h1249 h1276 192251 2871536 2706701 (by decide +kernel)
  let h1290 := retreat (r24) h1243 h1276 87776 5870918 5137053 (by decide +kernel)
  let h1291 := retreat h1290 h1242 h1275 94613 4474910 3965099 (by decide +kernel)
  let h1292 := retreat h1291 h1241 h1274 100758 3623277 3240319 (by decide +kernel)
  let h1293 := retreat h1292 h1240 h1273 106420 3081998 2776116 (by decide +kernel)
  let h1294 := retreat h1293 h1239 h1272 111775 2735339 2478306 (by decide +kernel)
  let h1295 := retreat h1294 h1238 h1271 116976 2522554 2296872 (by decide +kernel)
  let h1296 := retreat h1295 h1237 h1270 122170 2415409 2208921 (by decide +kernel)
  let h1297 := retreat h1296 hi h1269 127694 2503802 2298857 (by decide +kernel)
  let h1298 := retreat h1297 h1236 h1268 134025 2863257 2639029 (by decide +kernel)
  let h1299 := retreat h1298 h1235 h1267 141182 3240673 2998876 (by decide +kernel)
  let h1300 := retreat h1299 h1041 h1266 149482 3887067 3611743 (by decide +kernel)
  let h1301 := rise h1277 (r12) h1040 62605836 ⟨12605832,37384073,35545362,12936301,1528432⟩ (by decide +kernel)
  let h1302 := rise h1278 h1300 h1301 63383077 ⟨13383073,38352123,34913858,12006967,1343979⟩ (by decide +kernel)
  let h1303 := rise h1279 h1299 h1302 64154116 ⟨14154112,39026155,34242882,11351631,1225220⟩ (by decide +kernel)
  let h1304 := rise h1281 h1297 hi 63766352 ⟨13766348,38685980,34605091,11666486,1276095⟩ (by decide +kernel)
  let h1305 := rise h1282 h1296 h1304 64515904 ⟨14515900,39361200,33950921,11016366,1155613⟩ (by decide +kernel)
  let h1306 := rise h1283 h1295 h1305 65273687 ⟨15273683,40000681,33285707,10395427,1044502⟩ (by decide +kernel)
  let h1307 := rise h1284 h1294 h1306 66064641 ⟨16064637,40625486,32588684,9782374,938819⟩ (by decide +kernel)
  let h1308 := rise h1285 h1293 h1307 66917526 ⟨16917522,41253203,31835202,9158463,835610⟩ (by decide +kernel)
  let h1309 := rise h1286 h1292 h1308 67869311 ⟨17869307,41900607,30993388,8504279,732419⟩ (by decide +kernel)
  let h1310 := rise h1287 h1291 h1309 68972100 ⟨18972096,42584785,30018506,7797493,627120⟩ (by decide +kernel)
  let h1317 := fall h1289 (r24) h1060 68380015 ⟨19400590,43118033,29618978,7325645,536754⟩ (by decide +kernel)
  let h1318 := fall h1288 h1290 h1317 67465409 ⟨18380009,42412172,30538726,8027632,641461⟩ (by decide +kernel)
  let h1319 := fall h1287 h1291 h1318 66631854 ⟨17465404,41759214,31356056,8676046,743280⟩ (by decide +kernel)
  let h1320 := fall h1286 h1292 h1319 65855750 ⟨16631849,41137188,32097030,9289980,843953⟩ (by decide +kernel)
  let h1321 := fall h1285 h1293 h1320 65115682 ⟨15855745,40528469,32784060,9886221,945505⟩ (by decide +kernel)
  let h1322 := fall h1284 h1294 h1321 64391608 ⟨15115677,39916629,33436491,10480855,1050348⟩ (by decide +kernel)
  let h1323 := fall h1283 h1295 h1322 63663404 ⟨14391603,39284261,34071781,11090859,1161496⟩ (by decide +kernel)
  let h1324 := fall h1281 h1297 lo 62197810 ⟨12999995,37958221,35279303,12357991,1404490⟩ (by decide +kernel)
  let h1325 := fall h1280 h1298 h1324 61307932 ⟨12197805,37118988,35964907,13153730,1564570⟩ (by decide +kernel)
  let h1326 := fall h1279 h1299 h1325 60277525 ⟨11307927,36118324,36712460,14098500,1762789⟩ (by decide +kernel)
  let h1327 := fall h1278 h1300 h1326 59019261 ⟨10277520,34857118,37555146,15285318,2024898⟩ (by decide +kernel)
  let h1328 := fall h1277 (r12) h1327 57183990 ⟨9019256,32876263,38421592,17186963,2495926⟩ (by decide +kernel)
  let h1329 := fall (l11) (r11) h1328 54472421 ⟨7183985,29958813,39662067,19953171,3241964⟩ (by decide +kernel)
  let h1332 := jump (l11) (r11) h1329 h1039 2711568 ⟨7183985,29958813,39662067,19953171,3241964⟩ ⟨11650639,36535590,36372582,13759982,1681207⟩ (by decide +kernel)
  let h1333 := jump h1277 (r12) h1328 h1040 1835270 ⟨9019256,32876263,38421592,17186963,2495926⟩ ⟨12605832,37384073,35545362,12936301,1528432⟩ (by decide +kernel)
  let h1334 := jump h1278 h1300 h1327 h1301 1258263 ⟨10277520,34857118,37555146,15285318,2024898⟩ ⟨13383073,38352123,34913858,12006967,1343979⟩ (by decide +kernel)
  let h1335 := jump h1279 h1299 h1326 h1302 1030406 ⟨11307927,36118324,36712460,14098500,1762789⟩ ⟨14154112,39026155,34242882,11351631,1225220⟩ (by decide +kernel)
  let h1336 := jump h1280 h1298 h1325 h1303 889877 ⟨12197805,37118988,35964907,13153730,1564570⟩ ⟨14937819,39678676,33557957,10713246,1112302⟩ (by decide +kernel)
  let h1337 := jump h1281 h1297 h1324 hi 802189 ⟨12999995,37958221,35279303,12357991,1404490⟩ ⟨13766348,38685980,34605091,11666486,1276095⟩ (by decide +kernel)
  let h1338 := jump h1282 h1296 lo h1304 752185 ⟨13752181,38692061,34628283,11658527,1268948⟩ ⟨14515900,39361200,33950921,11016366,1155613⟩ (by decide +kernel)
  let h1339 := jump h1283 h1295 h1323 h1305 757783 ⟨14391603,39284261,34071781,11090859,1161496⟩ ⟨15273683,40000681,33285707,10395427,1044502⟩ (by decide +kernel)
  let h1340 := jump h1284 h1294 h1322 h1306 790954 ⟨15115677,39916629,33436491,10480855,1050348⟩ ⟨16064637,40625486,32588684,9782374,938819⟩ (by decide +kernel)
  let h1341 := jump h1285 h1293 h1321 h1307 852885 ⟨15855745,40528469,32784060,9886221,945505⟩ ⟨16917522,41253203,31835202,9158463,835610⟩ (by decide +kernel)
  let h1342 := jump h1286 h1292 h1320 h1308 951785 ⟨16631849,41137188,32097030,9289980,843953⟩ ⟨17869307,41900607,30993388,8504279,732419⟩ (by decide +kernel)
  let h1343 := jump h1287 h1291 h1319 h1309 1102789 ⟨17465404,41759214,31356056,8676046,743280⟩ ⟨18972096,42584785,30018506,7797493,627120⟩ (by decide +kernel)
  let h1344 := jump h1288 h1290 h1318 h1310 1333572 ⟨18380009,42412172,30538726,8027632,641461⟩ ⟨20305668,43323198,28842935,7010264,517935⟩ (by decide +kernel)
  let h1345 := advance (l11) h1328 h1332 119753 7021007 6318906 (by decide +kernel)
  let h1346 := advance h1345 h1327 h1333 127969 4451710 4046098 (by decide +kernel)
  let h1347 := advance h1346 h1326 h1334 134409 2922830 2675067 (by decide +kernel)
  let h1348 := advance h1347 h1325 h1335 139977 2314514 2128473 (by decide +kernel)
  let h1349 := advance h1348 h1324 h1336 144958 1943760 1794213 (by decide +kernel)
  let h1350 := advance h1349 lo h1337 149556 1709973 1583268 (by decide +kernel)
  let h1351 := advance h1350 h1323 h1338 153943 1571727 1459103 (by decide +kernel)
  let h1352 := advance h1351 h1322 h1339 158381 1550505 1442788 (by decide +kernel)
  let h1353 := advance h1352 h1321 h1340 163008 1585625 1478763 (by decide +kernel)
  let h1354 := advance h1353 h1320 h1341 167965 1675145 1565664 (by decide +kernel)
  let h1355 := advance h1354 h1319 h1342 173420 1830528 1714646 (by decide +kernel)
  let h1356 := advance h1355 h1318 h1343 179583 2074636 1947684 (by decide +kernel)
  let h1357 := advance h1356 h1317 h1344 186716 2450100 2305622 (by decide +kernel)
  let h1358 := retreat (r24) h1310 h1344 86888 4911974 4297977 (by decide +kernel)
  let h1359 := retreat h1358 h1309 h1343 92992 3878589 3432199 (by decide +kernel)
  let h1360 := retreat h1359 h1308 h1342 98530 3223668 2877007 (by decide +kernel)
  let h1361 := retreat h1360 h1307 h1341 103680 2797153 2513264 (by decide +kernel)
  let h1362 := retreat h1361 h1306 h1340 108591 2520815 2277680 (by decide +kernel)
  let h1363 := retreat h1362 h1305 h1339 113392 2352165 2135557 (by decide +kernel)
  let h1364 := retreat h1363 h1304 h1338 118222 2276713 2075930 (by decide +kernel)
  let h1365 := retreat h1364 hi h1337 123374 2368416 2168079 (by decide +kernel)
  let h1366 := retreat h1365 h1303 h1336 129282 2701476 2482509 (by decide +kernel)
  let h1367 := retreat h1366 h1302 h1335 135974 3049929 2814016 (by decide +kernel)
  let h1368 := retreat h1367 h1301 h1334 143767 3631973 3364865 (by decide +kernel)
  let h1369 := retreat h1368 h1040 h1333 153330 5143422 4785661 (by decide +kernel)
  let h1370 := rise h1345 h1369 h1040 62424351 ⟨12424347,37530268,35756591,12801198,1487596⟩ (by decide +kernel)
  let h1371 := rise h1346 h1368 h1370 63172864 ⟨13172860,38218787,35106420,12136763,1365170⟩ (by decide +kernel)
  let h1372 := rise h1347 h1367 h1371 63903902 ⟨13903898,38879254,34469541,11499020,1248287⟩ (by decide +kernel)
  let h1373 := rise h1349 h1365 hi 63720574 ⟨13720570,38726110,34652454,11634482,1266384⟩ (by decide +kernel)
  let h1374 := rise h1350 h1364 h1373 64421999 ⟨14421995,39365376,34038309,11021570,1152750⟩ (by decide +kernel)
  let h1375 := rise h1351 h1363 h1374 65125858 ⟨15125854,39969920,33418476,10437868,1047882⟩ (by decide +kernel)
  let h1376 := rise h1352 h1362 h1375 65853150 ⟨15853146,40558435,32775407,9864729,948283⟩ (by decide +kernel)
  let h1377 := rise h1353 h1361 h1376 66627099 ⟨16627095,41146747,32089084,9285811,851263⟩ (by decide +kernel)
  let h1378 := rise h1354 h1360 h1377 67476290 ⟨17476286,41749763,31334606,8684751,754594⟩ (by decide +kernel)
  let h1379 := rise h1355 h1359 h1378 68439093 ⟨18439089,42382872,30478471,8043246,656322⟩ (by decide +kernel)
  let h1386 := fall h1357 (r24) h1060 68397564 ⟨19400589,43155571,29609860,7301467,532513⟩ (by decide +kernel)
  let h1387 := fall h1356 h1358 h1386 67509636 ⟨18397559,42482555,30513280,7974083,632523⟩ (by decide +kernel)
  let h1388 := fall h1355 h1359 h1387 66706660 ⟨17509631,41859360,31308339,8593358,729312⟩ (by decide +kernel)
  let h1389 := fall h1354 h1360 h1388 65963460 ⟨16706655,41266978,32024412,9177462,824493⟩ (by decide +kernel)
  let h1390 := fall h1353 h1361 h1389 65258731 ⟨15963455,40689787,32684866,9742011,919881⟩ (by decide +kernel)
  let h1391 := fall h1352 h1362 h1390 64573531 ⟨15258726,40113314,33308876,10301526,1017558⟩ (by decide +kernel)
  let h1392 := fall h1351 h1363 h1391 63889717 ⟨14573526,39522630,33913057,10870760,1120027⟩ (by decide +kernel)
  let h1393 := fall h1350 h1364 h1392 63188095 ⟨13889712,38900462,34512851,11466444,1230531⟩ (by decide +kernel)
  let h1394 := fall h1349 h1365 h1393 62445890 ⟨13188090,38224553,35123784,12109973,1353600⟩ (by decide +kernel)
  let h1395 := fall h1348 h1366 h1394 61632235 ⟨12445885,37462255,35763185,12832265,1496410⟩ (by decide +kernel)
  let h1396 := fall h1347 h1367 h1395 60706173 ⟨11632230,36571179,36454502,13673231,1668858⟩ (by decide +kernel)
  let h1397 := fall h1346 h1368 h1396 59603804 ⟨10706168,35479845,37225640,14699729,1888618⟩ (by decide +kernel)
  let h1398 := fall h1345 h1369 h1397 58219143 ⟨9603799,34067824,38116419,16025066,2186892⟩ (by decide +kernel)
  let h1399 := fall (l11) (r11) h1398 56131506 ⟨8219138,31789751,39033687,18212845,2744579⟩ (by decide +kernel)
  let h1404 := jump (l11) (r11) h1399 h1039 2087636 ⟨8219138,31789751,39033687,18212845,2744579⟩ ⟨11650639,36535590,36372582,13759982,1681207⟩ (by decide +kernel)
  let h1405 := jump h1345 h1369 h1398 h1040 1384660 ⟨9603799,34067824,38116419,16025066,2186892⟩ ⟨12424347,37530268,35756591,12801198,1487596⟩ (by decide +kernel)
  let h1406 := jump h1346 h1368 h1397 h1370 1102368 ⟨10706168,35479845,37225640,14699729,1888618⟩ ⟨13172860,38218787,35106420,12136763,1365170⟩ (by decide +kernel)
  let h1407 := jump h1347 h1367 h1396 h1371 926061 ⟨11632230,36571179,36454502,13673231,1668858⟩ ⟨13903898,38879254,34469541,11499020,1248287⟩ (by decide +kernel)
  let h1408 := jump h1348 h1366 h1395 h1372 813654 ⟨12445885,37462255,35763185,12832265,1496410⟩ ⟨14634996,39509944,33829408,10886976,1138676⟩ (by decide +kernel)
  let h1409 := jump h1349 h1365 h1394 hi 742204 ⟨13188090,38224553,35123784,12109973,1353600⟩ ⟨13720570,38726110,34652454,11634482,1266384⟩ (by decide +kernel)
  let h1410 := jump h1350 h1364 h1393 h1373 701621 ⟨13889712,38900462,34512851,11466444,1230531⟩ ⟨14421995,39365376,34038309,11021570,1152750⟩ (by decide +kernel)
  let h1411 := jump h1351 h1363 h1392 h1374 703859 ⟨14573526,39522630,33913057,10870760,1120027⟩ ⟨15125854,39969920,33418476,10437868,1047882⟩ (by decide +kernel)
  let h1412 := jump h1352 h1362 h1391 h1375 727292 ⟨15258726,40113314,33308876,10301526,1017558⟩ ⟨15853146,40558435,32775407,9864729,948283⟩ (by decide +kernel)
  let h1413 := jump h1353 h1361 h1390 h1376 773949 ⟨15963455,40689787,32684866,9742011,919881⟩ ⟨16627095,41146747,32089084,9285811,851263⟩ (by decide +kernel)
  let h1414 := jump h1354 h1360 h1389 h1377 849191 ⟨16706655,41266978,32024412,9177462,824493⟩ ⟨17476286,41749763,31334606,8684751,754594⟩ (by decide +kernel)
  let h1415 := jump h1355 h1359 h1388 h1378 962803 ⟨17509631,41859360,31308339,8593358,729312⟩ ⟨18439089,42382872,30478471,8043246,656322⟩ (by decide +kernel)
  let h1416 := jump h1356 h1358 h1387 h1379 1132013 ⟨18397559,42482555,30513280,7974083,632523⟩ ⟨19571102,43062705,29472376,7339097,554720⟩ (by decide +kernel)
  let h1417 := advance (l11) h1398 h1404 118620 5237032 4713328 (by decide +kernel)
  let h1418 := advance h1417 h1397 h1405 125316 3305411 3001101 (by decide +kernel)
  let h1419 := advance h1418 h1396 h1406 131001 2535362 2315499 (by decide +kernel)
  let h1420 := advance h1419 h1395 h1407 135981 2066807 1895997 (by decide +kernel)
  let h1421 := advance h1420 h1394 h1408 140482 1770171 1629660 (by decide +kernel)
  let h1422 := advance h1421 h1393 h1409 144669 1578648 1457662 (by decide +kernel)
  let h1423 := advance h1422 h1392 h1410 148680 1461634 1353098 (by decide +kernel)
  let h1424 := advance h1423 h1391 h1411 152723 1437623 1333958 (by decide +kernel)
  let h1425 := advance h1424 h1390 h1412 156903 1456995 1354909 (by decide +kernel)
  let h1426 := advance h1425 h1389 h1413 161335 1520530 1417024 (by decide +kernel)
  let h1427 := advance h1426 h1388 h1414 166154 1635126 1527079 (by decide +kernel)
  let h1428 := advance h1427 h1387 h1415 171526 1814905 1698679 (by decide +kernel)
  let h1429 := advance h1428 h1386 h1416 177665 2085465 1956354 (by decide +kernel)
  let h1430 := retreat (r24) h1379 h1416 86018 4099151 3586757 (by decide +kernel)
  let h1431 := retreat h1430 h1378 h1415 91417 3349735 2960312 (by decide +kernel)
  let h1432 := retreat h1431 h1377 h1414 96373 2857087 2544553 (by decide +kernel)
  let h1433 := retreat h1432 h1376 h1413 101030 2528945 2266532 (by decide +kernel)
  let h1434 := retreat h1433 h1375 h1412 105510 2314575 2085477 (by decide +kernel)
  let h1435 := retreat h1434 h1374 h1411 109922 2185491 1978355 (by decide +kernel)
  let h1436 := retreat h1435 h1373 h1410 114374 2127482 1933937 (by decide +kernel)
  let h1437 := retreat h1436 hi h1409 119095 2198147 2005957 (by decide +kernel)
  let h1438 := retreat h1437 h1372 h1408 124440 2460755 2254133 (by decide +kernel)
  let h1439 := retreat h1438 h1371 h1407 130441 2734349 2514616 (by decide +kernel)
  let h1440 := retreat h1439 h1370 h1406 137375 3177313 2933730 (by decide +kernel)
  let h1441 := retreat h1440 h1040 h1405 145560 3894114 3610648 (by decide +kernel)
  let h1442 := rise h1417 h1441 h1040 62369835 ⟨12369831,37574463,35818840,12762179,1474687⟩ (by decide +kernel)
  let h1443 := rise h1418 h1440 h1442 63055102 ⟨13055098,38225582,35221632,12138938,1358750⟩ (by decide +kernel)
  let h1444 := rise h1419 h1439 h1443 63718303 ⟨13718299,38837522,34641385,11551876,1250918⟩ (by decide +kernel)
  let h1445 := rise h1421 h1437 hi 63649435 ⟨13649431,38789344,34723575,11587094,1250556⟩ (by decide +kernel)
  let h1446 := rise h1422 h1436 h1445 64278233 ⟨14278229,39370315,34170352,11033175,1147929⟩ (by decide +kernel)
  let h1447 := rise h1423 h1435 h1446 64903102 ⟨14903098,39919412,33617711,10506882,1052897⟩ (by decide +kernel)
  let h1448 := rise h1424 h1434 h1447 65539591 ⟨15539587,40451836,33052584,9993384,962609⟩ (by decide +kernel)
  let h1449 := rise h1425 h1433 h1448 66203843 ⟨16203839,40980389,32460916,9480009,874847⟩ (by decide +kernel)
  let h1450 := rise h1426 h1432 h1449 66914184 ⟨16914180,41517046,31826491,8954532,787751⟩ (by decide +kernel)
  let h1451 := rise h1427 h1431 h1450 67693007 ⟨17693003,42074067,31129255,8404013,699662⟩ (by decide +kernel)
  let h1460 := fall h1429 (r24) h1060 68428868 ⟨19400589,43222724,29593281,7258382,525024⟩ (by decide +kernel)
  let h1461 := fall h1428 h1430 h1460 67579837 ⟨18428862,42591395,30468758,7892199,618786⟩ (by decide +kernel)
  let h1462 := fall h1427 h1431 h1461 66819379 ⟨17579832,42007848,31231106,8472432,708782⟩ (by decide +kernel)
  let h1463 := fall h1426 h1432 h1462 66121502 ⟨16819374,41456143,31912056,9015971,796456⟩ (by decide +kernel)
  let h1464 := fall h1425 h1433 h1463 65465590 ⟨16121497,40922951,32535318,9536883,883351⟩ (by decide +kernel)
  let h1465 := fall h1424 h1434 h1464 64834357 ⟨15465585,40396187,33119430,10047667,971131⟩ (by decide +kernel)
  let h1466 := fall h1423 h1435 h1465 64212235 ⟨14834352,39863935,33679694,10560339,1061680⟩ (by decide +kernel)
  let h1467 := fall h1422 h1436 h1466 63583912 ⟨14212230,39313285,34229654,11087565,1157266⟩ (by decide +kernel)
  let h1468 := fall h1421 h1437 h1467 62932624 ⟨13583907,38728739,34782127,11644397,1260830⟩ (by decide +kernel)
  let h1469 := fall h1420 h1438 h1468 62237190 ⟨12932619,38088596,35350526,12251444,1376815⟩ (by decide +kernel)
  let h1470 := fall h1419 h1439 h1469 61472592 ⟨12237185,37368583,35952094,12931691,1510447⟩ (by decide +kernel)
  let h1471 := fall h1418 h1440 h1470 60604088 ⟨11472587,36531366,36605961,13719984,1670102⟩ (by decide +kernel)
  let h1472 := fall h1417 h1441 h1471 59579831 ⟨10604083,35519344,37337607,14669746,1869220⟩ (by decide +kernel)
  let h1473 := fall (l11) (r11) h1472 58082840 ⟨9579826,33887482,38055074,16239462,2238156⟩ (by decide +kernel)
  let h1474 := fall (l10) (r10) h1473 56095074 ⟨8082835,31811337,39213736,18187473,2704619⟩ (by decide +kernel)
  let h1475 := fall (l9) (r9) h1474 52952729 ⟨6095069,28329407,40483480,21475459,3616585⟩ (by decide +kernel)
  let h1478 := jump (l9) (r9) h1475 h1037 3142344 ⟨6095069,28329407,40483480,21475459,3616585⟩ ⟨9664736,34614999,38117128,15581179,2021958⟩ (by decide +kernel)
  let h1479 := jump (l10) (r10) h1474 h1038 1987765 ⟨8082835,31811337,39213736,18187473,2704619⟩ ⟨10678614,35623210,37221106,14632662,1844408⟩ (by decide +kernel)
  let h1480 := jump (l11) (r11) h1473 h1039 1496990 ⟨9579826,33887482,38055074,16239462,2238156⟩ ⟨11650639,36535590,36372582,13759982,1681207⟩ (by decide +kernel)
  let h1481 := jump h1417 h1441 h1472 h1040 1024256 ⟨10604083,35519344,37337607,14669746,1869220⟩ ⟨12369831,37574463,35818840,12762179,1474687⟩ (by decide +kernel)
  let h1482 := jump h1418 h1440 h1471 h1442 868503 ⟨11472587,36531366,36605961,13719984,1670102⟩ ⟨13055098,38225582,35221632,12138938,1358750⟩ (by decide +kernel)
  let h1483 := jump h1419 h1439 h1470 h1443 764597 ⟨12237185,37368583,35952094,12931691,1510447⟩ ⟨13718299,38837522,34641385,11551876,1250918⟩ (by decide +kernel)
  let h1484 := jump h1420 h1438 h1469 h1444 695433 ⟨12932619,38088596,35350526,12251444,1376815⟩ ⟨14374114,39418203,34064733,10992681,1150269⟩ (by decide +kernel)
  let h1485 := jump h1421 h1437 h1468 hi 651287 ⟨13583907,38728739,34782127,11644397,1260830⟩ ⟨13649431,38789344,34723575,11587094,1250556⟩ (by decide +kernel)
  let h1486 := jump h1422 h1436 h1467 h1445 628798 ⟨14212230,39313285,34229654,11087565,1157266⟩ ⟨14278229,39370315,34170352,11033175,1147929⟩ (by decide +kernel)
  let h1487 := jump h1423 h1435 h1466 h1446 624869 ⟨14834352,39863935,33679694,10560339,1061680⟩ ⟨14903098,39919412,33617711,10506882,1052897⟩ (by decide +kernel)
  let h1488 := jump h1424 h1434 h1465 h1447 636489 ⟨15465585,40396187,33119430,10047667,971131⟩ ⟨15539587,40451836,33052584,9993384,962609⟩ (by decide +kernel)
  let h1489 := jump h1425 h1433 h1464 h1448 664252 ⟨16121497,40922951,32535318,9536883,883351⟩ ⟨16203839,40980389,32460916,9480009,874847⟩ (by decide +kernel)
  let h1490 := jump h1426 h1432 h1463 h1449 710341 ⟨16819374,41456143,31912056,9015971,796456⟩ ⟨16914180,41517046,31826491,8954532,787751⟩ (by decide +kernel)
  let h1491 := jump h1427 h1431 h1462 h1450 778823 ⟨17579832,42007848,31231106,8472432,708782⟩ ⟨17693003,42074067,31129255,8404013,699662⟩ (by decide +kernel)
  let h1492 := jump h1428 h1430 h1461 h1451 876345 ⟨18428862,42591395,30468758,7892199,618786⟩ ⟨18569348,42665051,30342925,7813633,609043⟩ (by decide +kernel)
  let h1493 := advance (l9) h1474 h1478 99821 8661944 7579201 (by decide +kernel)
  let h1494 := advance h1493 h1473 h1479 107858 5070892 4506336 (by decide +kernel)
  let h1495 := advance h1494 h1472 h1480 114566 3616367 3246814 (by decide +kernel)
  let h1496 := advance h1495 h1471 h1481 119627 2385753 2157595 (by decide +kernel)
  let h1497 := advance h1496 h1470 h1482 124073 1965200 1785937 (by decide +kernel)
  let h1498 := advance h1497 h1469 h1483 128088 1687959 1539987 (by decide +kernel)
  let h1499 := advance h1498 h1468 h1484 131807 1502216 1375004 (by decide +kernel)
  let h1508 := retreat (r24) h1451 h1492 84802 3100064 2712556 (by decide +kernel)
  let h1509 := retreat h1508 h1450 h1491 89222 2668640 2353949 (by decide +kernel)
  let h1510 := retreat h1509 h1449 h1490 93368 2367151 2101840 (by decide +kernel)
  let h1511 := retreat h1510 h1448 h1489 97334 2158795 1927581 (by decide +kernel)
  let h1512 := retreat h1511 h1447 h1488 101203 2021174 1813520 (by decide +kernel)
  let h1513 := retreat h1512 h1446 h1487 105055 1941067 1749267 (by decide +kernel)
  let h1514 := retreat h1513 h1445 h1486 108971 1911798 1729817 (by decide +kernel)
  let h1515 := retreat h1514 hi h1485 113051 1938090 1760236 (by decide +kernel)
  let h1526 := rise h1499 h1515 hi 63518513 ⟨13518509,38906537,34852683,11500987,1221284⟩ (by decide +kernel)
  exact stop h1467 h1526 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
lemma case17 {p : Track} (hi : Hi p 17 63000000) (lo : Lo p 18 63000000) : False := by
  let l4 : Left p 4 40000 := p.left 4 (by decide) (by decide)
  let r4 : Right p 4 280000 := p.right 4 (by decide) (by decide)
  let l5 : Left p 5 50000 := p.left 5 (by decide) (by decide)
  let r5 : Right p 5 270000 := p.right 5 (by decide) (by decide)
  let l6 : Left p 6 60000 := p.left 6 (by decide) (by decide)
  let r6 : Right p 6 260000 := p.right 6 (by decide) (by decide)
  let l7 : Left p 7 70000 := p.left 7 (by decide) (by decide)
  let r7 : Right p 7 250000 := p.right 7 (by decide) (by decide)
  let l8 : Left p 8 80000 := p.left 8 (by decide) (by decide)
  let r8 : Right p 8 240000 := p.right 8 (by decide) (by decide)
  let l9 : Left p 9 90000 := p.left 9 (by decide) (by decide)
  let r9 : Right p 9 230000 := p.right 9 (by decide) (by decide)
  let l10 : Left p 10 100000 := p.left 10 (by decide) (by decide)
  let r10 : Right p 10 220000 := p.right 10 (by decide) (by decide)
  let l11 : Left p 11 110000 := p.left 11 (by decide) (by decide)
  let r11 : Right p 11 210000 := p.right 11 (by decide) (by decide)
  let l12 : Left p 12 120000 := p.left 12 (by decide) (by decide)
  let r12 : Right p 12 200000 := p.right 12 (by decide) (by decide)
  let l13 : Left p 13 130000 := p.left 13 (by decide) (by decide)
  let r13 : Right p 13 190000 := p.right 13 (by decide) (by decide)
  let l14 : Left p 14 140000 := p.left 14 (by decide) (by decide)
  let r14 : Right p 14 180000 := p.right 14 (by decide) (by decide)
  let l15 : Left p 15 150000 := p.left 15 (by decide) (by decide)
  let r15 : Right p 15 170000 := p.right 15 (by decide) (by decide)
  let l16 : Left p 16 160000 := p.left 16 (by decide) (by decide)
  let r16 : Right p 16 160000 := p.right 16 (by decide) (by decide)
  let l17 : Left p 17 170000 := p.left 17 (by decide) (by decide)
  let r17 : Right p 17 150000 := p.right 17 (by decide) (by decide)
  let l18 : Left p 18 180000 := p.left 18 (by decide) (by decide)
  let r18 : Right p 18 140000 := p.right 18 (by decide) (by decide)
  let l19 : Left p 19 190000 := p.left 19 (by decide) (by decide)
  let r19 : Right p 19 130000 := p.right 19 (by decide) (by decide)
  let l20 : Left p 20 200000 := p.left 20 (by decide) (by decide)
  let r20 : Right p 20 120000 := p.right 20 (by decide) (by decide)
  let l21 : Left p 21 210000 := p.left 21 (by decide) (by decide)
  let r21 : Right p 21 110000 := p.right 21 (by decide) (by decide)
  let l22 : Left p 22 220000 := p.left 22 (by decide) (by decide)
  let r22 : Right p 22 100000 := p.right 22 (by decide) (by decide)
  let l23 : Left p 23 230000 := p.left 23 (by decide) (by decide)
  let r23 : Right p 23 90000 := p.right 23 (by decide) (by decide)
  let l24 : Left p 24 240000 := p.left 24 (by decide) (by decide)
  let r24 : Right p 24 80000 := p.right 24 (by decide) (by decide)
  let l25 : Left p 25 250000 := p.left 25 (by decide) (by decide)
  let r25 : Right p 25 70000 := p.right 25 (by decide) (by decide)
  let l26 : Left p 26 260000 := p.left 26 (by decide) (by decide)
  let r26 : Right p 26 60000 := p.right 26 (by decide) (by decide)
  let l27 : Left p 27 270000 := p.left 27 (by decide) (by decide)
  let r27 : Right p 27 50000 := p.right 27 (by decide) (by decide)
  let l28 : Left p 28 280000 := p.left 28 (by decide) (by decide)
  let r28 : Right p 28 40000 := p.right 28 (by decide) (by decide)
  let l29 : Left p 29 290000 := p.left 29 (by decide) (by decide)
  let r29 : Right p 29 40000 := p.right 29 (by decide) (by decide)
  let l30 : Left p 30 300000 := p.left 30 (by decide) (by decide)
  let r30 : Right p 30 40000 := p.right 30 (by decide) (by decide)
  let l31 : Left p 31 310000 := p.left 31 (by decide) (by decide)
  let r31 : Right p 31 40000 := p.right 31 (by decide) (by decide)
  let base4 : Hi p 4 50000004 := p.base
  let end32 : Lo p 32 100000000 := p.full.ge
  let h1527 := rise (l4) (r4) base4 52505975 ⟨2505971,25121407,45532445,23547021,3293156⟩ (by decide +kernel)
  let h1528 := rise (l5) (r5) h1527 54448675 ⟨4448671,28244955,43172107,21150137,2984130⟩ (by decide +kernel)
  let h1529 := rise (l6) (r6) h1528 56035228 ⟨6035224,30436427,41510245,19324033,2694071⟩ (by decide +kernel)
  let h1530 := rise (l7) (r7) h1529 57386995 ⟨7386991,32110450,40199424,17862750,2440385⟩ (by decide +kernel)
  let h1531 := rise (l8) (r8) h1530 58579844 ⟨8579840,33466520,39094048,16640964,2218628⟩ (by decide +kernel)
  let h1532 := rise (l9) (r9) h1531 59664740 ⟨9664736,34614999,38117128,15581179,2021958⟩ (by decide +kernel)
  let h1533 := rise (l10) (r10) h1532 60678618 ⟨10678614,35623210,37221106,14632662,1844408⟩ (by decide +kernel)
  let h1534 := rise (l11) (r11) h1533 61650643 ⟨11650639,36535590,36372582,13759982,1681207⟩ (by decide +kernel)
  let h1535 := rise (l12) (r12) h1534 62606273 ⟨12606269,37383700,35544920,12936556,1528555⟩ (by decide +kernel)
  let h1536 := rise (l13) (r13) h1535 63570433 ⟨13570429,38191646,34713854,12140730,1383341⟩ (by decide +kernel)
  let h1537 := rise (l14) (r14) h1536 64570675 ⟨14570671,38979309,33854009,11353103,1242908⟩ (by decide +kernel)
  let h1538 := rise (l15) (r15) h1537 65641223 ⟨15641219,39764368,32935177,10554366,1104870⟩ (by decide +kernel)
  let h1539 := rise (l17) (r17) hi 64053289 ⟨14053285,38426299,34323086,11861791,1335539⟩ (by decide +kernel)
  let h1540 := rise (l18) (r18) h1539 65100767 ⟨15100763,39324637,33431095,10974003,1169502⟩ (by decide +kernel)
  let h1541 := rise (l19) (r19) h1540 66184825 ⟨16184821,40182076,32501188,10115180,1016735⟩ (by decide +kernel)
  let h1542 := rise (l20) (r20) h1541 67353440 ⟨17353436,41028831,31493006,9253051,871676⟩ (by decide +kernel)
  let h1543 := rise (l21) (r21) h1542 68671377 ⟨18671373,41889121,30351896,8357113,730497⟩ (by decide +kernel)
  let h1544 := rise (l22) (r22) h1543 70239280 ⟨20239276,42781691,28994824,7393683,590526⟩ (by decide +kernel)
  let h1549 := fall (l31) (r31) end32 84985334 ⟨49999994,40516127,8915527,561925,6427⟩ (by decide +kernel)
  let h1550 := fall (l30) (r30) h1549 78668401 ⟨34985328,46495605,16758707,1728063,32297⟩ (by decide +kernel)
  let h1551 := fall (l29) (r29) h1550 75466682 ⟨28668367,47365060,21194222,2709636,62715⟩ (by decide +kernel)
  let h1552 := fall (l28) (r28) h1551 73661469 ⟨25466676,47291989,23750036,3403133,88166⟩ (by decide +kernel)
  let h1553 := fall (l27) (r27) h1552 72059134 ⟨23661464,45902107,25645917,4592525,197987⟩ (by decide +kernel)
  let h1554 := fall (l26) (r26) h1553 70652151 ⟨22059128,44768851,27210233,5645073,316715⟩ (by decide +kernel)
  let h1555 := fall (l25) (r25) h1554 69400595 ⟨20652146,43777367,28530904,6599887,439696⟩ (by decide +kernel)
  let h1556 := fall (l24) (r24) h1555 68264785 ⟨19400590,42873508,29675720,7484816,565366⟩ (by decide +kernel)
  let h1557 := fall (l23) (r23) h1556 67210754 ⟨18264780,42023764,30694959,8322686,693811⟩ (by decide +kernel)
  let h1558 := fall (l22) (r22) h1557 66209474 ⟨17210749,41202691,31626486,9133855,826219⟩ (by decide +kernel)
  let h1559 := fall (l21) (r21) h1558 65234670 ⟨16209469,40387481,32500079,9938203,964768⟩ (by decide +kernel)
  let h1560 := fall (l20) (r20) h1559 64260161 ⟨15234665,39554329,33340831,10757335,1112840⟩ (by decide +kernel)
  let h1561 := fall (l19) (r19) h1560 63256471 ⟨14260156,38674577,34171911,11617707,1275649⟩ (by decide +kernel)
  let h1562 := fall (l17) (r17) lo 61894474 ⟨12999995,37438570,35221050,12820106,1520279⟩ (by decide +kernel)
  let h1563 := fall (l16) (r16) h1562 60658594 ⟨11894469,36284871,36134840,13932207,1753613⟩ (by decide +kernel)
  let h1564 := fall (l15) (r15) h1563 59186415 ⟨10658589,34851646,37126949,15302468,2060348⟩ (by decide +kernel)
  let h1565 := fall (l14) (r14) h1564 57267959 ⟨9186410,32894147,38239544,17164667,2515232⟩ (by decide +kernel)
  let h1570 := jump (l14) (r14) h1565 h1536 1918455 ⟨9186410,32894147,38239544,17164667,2515232⟩ ⟨14570671,38979309,33854009,11353103,1242908⟩ (by decide +kernel)
  let h1571 := jump (l15) (r15) h1564 h1537 1472178 ⟨10658589,34851646,37126949,15302468,2060348⟩ ⟨15641219,39764368,32935177,10554366,1104870⟩ (by decide +kernel)
  let h1572 := jump (l16) (r16) h1563 h1538 1235879 ⟨11894469,36284871,36134840,13932207,1753613⟩ ⟨16829267,40563442,31917171,9723156,966964⟩ (by decide +kernel)
  let h1573 := jump (l17) (r17) h1562 hi 1105525 ⟨12999995,37438570,35221050,12820106,1520279⟩ ⟨14053285,38426299,34323086,11861791,1335539⟩ (by decide +kernel)
  let h1574 := jump (l18) (r18) lo h1539 1047478 ⟨14038310,38432491,34348058,11853171,1327970⟩ ⟨15100763,39324637,33431095,10974003,1169502⟩ (by decide +kernel)
  let h1575 := jump (l19) (r19) h1561 h1540 1084058 ⟨14260156,38674577,34171911,11617707,1275649⟩ ⟨16184821,40182076,32501188,10115180,1016735⟩ (by decide +kernel)
  let h1576 := jump (l20) (r20) h1560 h1541 1168615 ⟨15234665,39554329,33340831,10757335,1112840⟩ ⟨17353436,41028831,31493006,9253051,871676⟩ (by decide +kernel)
  let h1577 := jump (l21) (r21) h1559 h1542 1317937 ⟨16209469,40387481,32500079,9938203,964768⟩ ⟨18671373,41889121,30351896,8357113,730497⟩ (by decide +kernel)
  let h1578 := jump (l22) (r22) h1558 h1543 1567903 ⟨17210749,41202691,31626486,9133855,826219⟩ ⟨20239276,42781691,28994824,7393683,590526⟩ (by decide +kernel)
  let h1579 := jump (l23) (r23) h1557 h1544 1994120 ⟨18264780,42023764,30694959,8322686,693811⟩ ⟨22233396,43712167,27282893,6321249,450295⟩ (by decide +kernel)
  let h1580 := advance (l14) h1564 h1570 149002 4559545 4208810 (by decide +kernel)
  let h1581 := advance h1580 h1563 h1571 156798 3336431 3096403 (by decide +kernel)
  let h1582 := advance h1581 h1562 h1572 163770 2695979 2512326 (by decide +kernel)
  let h1583 := advance h1582 lo h1573 170237 2333726 2181958 (by decide +kernel)
  let h1584 := advance h1583 h1561 h1574 176574 2190219 2053532 (by decide +kernel)
  let h1585 := advance h1584 h1560 h1575 183106 2203178 2070913 (by decide +kernel)
  let h1586 := advance h1585 h1559 h1576 190042 2311930 2178374 (by decide +kernel)
  let h1587 := advance h1586 h1558 h1577 197622 2539666 2398606 (by decide +kernel)
  let h1588 := advance h1587 h1557 h1578 206109 2942690 2785848 (by decide +kernel)
  let h1589 := advance h1588 h1556 h1579 215657 3642573 3456830 (by decide +kernel)
  let h1590 := retreat (r24) h1544 h1579 89035 7657726 6700510 (by decide +kernel)
  let h1591 := retreat h1590 h1543 h1578 97085 5637925 5004699 (by decide +kernel)
  let h1592 := retreat h1591 h1542 h1577 104402 4500555 4036986 (by decide +kernel)
  let h1593 := retreat h1592 h1541 h1576 111236 3821973 3455890 (by decide +kernel)
  let h1594 := retreat h1593 h1540 h1575 117800 3413085 3106252 (by decide +kernel)
  let h1595 := retreat h1594 h1539 h1574 124283 3184289 2913975 (by decide +kernel)
  let h1596 := retreat h1595 hi h1573 131106 3249354 2987906 (by decide +kernel)
  let h1597 := retreat h1596 h1538 h1572 139077 3893994 3596982 (by decide +kernel)
  let h1598 := retreat h1597 h1537 h1571 147972 4477174 4155253 (by decide +kernel)
  let h1599 := retreat h1598 h1536 h1570 157856 5647891 5266204 (by decide +kernel)
  let h1600 := rise (l14) h1599 h1536 64474567 ⟨14474563,39066680,33949261,11284918,1224578⟩ (by decide +kernel)
  let h1601 := rise h1580 h1598 h1600 65421866 ⟨15421862,39799727,33130351,10550937,1097123⟩ (by decide +kernel)
  let h1602 := rise h1582 h1596 hi 63899052 ⟨13899048,38561631,34482018,11754879,1302424⟩ (by decide +kernel)
  let h1603 := rise h1583 h1595 h1602 64777842 ⟨14777838,39348753,33724081,10990435,1158893⟩ (by decide +kernel)
  let h1604 := rise h1584 h1594 h1603 65670467 ⟨15670463,40089921,32948280,10263193,1028143⟩ (by decide +kernel)
  let h1605 := rise h1585 h1593 h1604 66610815 ⟨16610811,40813696,32126713,9544110,904670⟩ (by decide +kernel)
  let h1606 := rise h1586 h1592 h1605 67638926 ⟨17638922,41542942,31225260,8808226,784650⟩ (by decide +kernel)
  let h1607 := rise h1587 h1591 h1606 68808064 ⟨18808060,42299243,30198133,8029469,665095⟩ (by decide +kernel)
  let h1614 := fall h1589 (r24) h1555 68316613 ⟨19400590,42983071,29650870,7413139,552330⟩ (by decide +kernel)
  let h1615 := fall h1588 h1590 h1614 67326408 ⟨18316608,42199902,30625573,8188348,669569⟩ (by decide +kernel)
  let h1616 := fall h1587 h1591 h1615 66408671 ⟨17326403,41468140,31505006,8914640,785811⟩ (by decide +kernel)
  let h1617 := fall h1586 h1592 h1616 65539246 ⟨16408666,40760331,32313628,9614071,903304⟩ (by decide +kernel)
  let h1618 := fall h1585 h1593 h1617 64693588 ⟨15539241,40053460,33074676,10307656,1024967⟩ (by decide +kernel)
  let h1619 := fall h1584 h1594 h1618 63846298 ⟨14693583,39324559,33809922,11017339,1154597⟩ (by decide +kernel)
  let h1620 := fall h1582 h1596 lo 62057845 ⟨12999995,37712912,35261756,12569152,1456185⟩ (by decide +kernel)
  let h1621 := fall h1581 h1597 h1620 60996564 ⟨12057840,36708282,36051071,13527908,1654899⟩ (by decide +kernel)
  let h1622 := fall h1580 h1598 h1621 59737804 ⟨10996559,35476996,36918114,14697764,1910567⟩ (by decide +kernel)
  let h1623 := fall (l14) h1599 h1622 58141075 ⟨9737799,33857995,37903938,16231243,2269025⟩ (by decide +kernel)
  let h1624 := fall (l13) (r13) h1623 55792203 ⟨8141070,31341398,38968603,18643132,2905797⟩ (by decide +kernel)
  let h1629 := jump (l13) (r13) h1624 h1535 2348871 ⟨8141070,31341398,38968603,18643132,2905797⟩ ⟨13570429,38191646,34713854,12140730,1383341⟩ (by decide +kernel)
  let h1630 := jump (l14) h1599 h1623 h1536 1596728 ⟨9737799,33857995,37903938,16231243,2269025⟩ ⟨14474563,39066680,33949261,11284918,1224578⟩ (by decide +kernel)
  let h1631 := jump h1580 h1598 h1622 h1600 1258759 ⟨10996559,35476996,36918114,14697764,1910567⟩ ⟨15421862,39799727,33130351,10550937,1097123⟩ (by decide +kernel)
  let h1632 := jump h1581 h1597 h1621 h1601 1061280 ⟨12057840,36708282,36051071,13527908,1654899⟩ ⟨16443435,40541407,32245171,9799161,970826⟩ (by decide +kernel)
  let h1633 := jump h1582 h1596 h1620 hi 942154 ⟨12999995,37712912,35261756,12569152,1456185⟩ ⟨13899048,38561631,34482018,11754879,1302424⟩ (by decide +kernel)
  let h1634 := jump h1583 h1595 lo h1602 878790 ⟨13876757,38574199,34513966,11742443,1292635⟩ ⟨14777838,39348753,33724081,10990435,1158893⟩ (by decide +kernel)
  let h1635 := jump h1584 h1594 h1619 h1603 892625 ⟨14693583,39324559,33809922,11017339,1154597⟩ ⟨15670463,40089921,32948280,10263193,1028143⟩ (by decide +kernel)
  let h1636 := jump h1585 h1593 h1618 h1604 940348 ⟨15539241,40053460,33074676,10307656,1024967⟩ ⟨16610811,40813696,32126713,9544110,904670⟩ (by decide +kernel)
  let h1637 := jump h1586 h1592 h1617 h1605 1028111 ⟨16408666,40760331,32313628,9614071,903304⟩ ⟨17638922,41542942,31225260,8808226,784650⟩ (by decide +kernel)
  let h1638 := jump h1587 h1591 h1616 h1606 1169138 ⟨17326403,41468140,31505006,8914640,785811⟩ ⟨18808060,42299243,30198133,8029469,665095⟩ (by decide +kernel)
  let h1639 := jump h1588 h1590 h1615 h1607 1388312 ⟨18316608,42199902,30625573,8188348,669569⟩ ⟨20196372,43104251,28978320,7177375,543682⟩ (by decide +kernel)
  let h1640 := advance (l13) h1623 h1629 139646 5798858 5315619 (by decide +kernel)
  let h1641 := advance h1640 h1622 h1630 147702 3735519 3447386 (by decide +kernel)
  let h1642 := advance h1641 h1621 h1631 154633 2828039 2622665 (by decide +kernel)
  let h1643 := advance h1642 h1620 h1632 160788 2307423 2147886 (by decide +kernel)
  let h1644 := advance h1643 lo h1633 166434 1991595 1859515 (by decide +kernel)
  let h1645 := advance h1644 h1619 h1634 171808 1812534 1696668 (by decide +kernel)
  let h1646 := advance h1645 h1618 h1635 177277 1797693 1686592 (by decide +kernel)
  let h1647 := advance h1646 h1617 h1636 183007 1850314 1739700 (by decide +kernel)
  let h1648 := advance h1647 h1616 h1637 189181 1976367 1862130 (by decide +kernel)
  let h1649 := advance h1648 h1615 h1638 196012 2194099 2071647 (by decide +kernel)
  let h1650 := advance h1649 h1614 h1639 203740 2540345 2403776 (by decide +kernel)
  let h1651 := retreat (r24) h1607 h1639 87061 5086708 4450869 (by decide +kernel)
  let h1652 := retreat h1651 h1606 h1638 93415 4081615 3612792 (by decide +kernel)
  let h1653 := retreat h1652 h1605 h1637 99276 3448314 3079174 (by decide +kernel)
  let h1654 := retreat h1653 h1604 h1636 104826 3046003 2739181 (by decide +kernel)
  let h1655 := retreat h1654 h1603 h1635 110225 2801527 2534272 (by decide +kernel)
  let h1656 := retreat h1655 h1602 h1634 115627 2677138 2434258 (by decide +kernel)
  let h1657 := retreat h1656 hi h1633 121405 2787435 2546363 (by decide +kernel)
  let h1658 := retreat h1657 h1601 h1632 128264 3344725 3069223 (by decide +kernel)
  let h1659 := retreat h1658 h1600 h1631 136068 3842869 3543262 (by decide +kernel)
  let h1660 := retreat h1659 h1536 h1630 145114 4730730 4383056 (by decide +kernel)
  let h1661 := rise h1640 h1660 h1536 64402462 ⟨14402458,39132030,34021010,11233790,1210712⟩ (by decide +kernel)
  let h1662 := rise h1641 h1659 h1661 65261318 ⟨15261314,39821518,33274548,10550942,1091678⟩ (by decide +kernel)
  let h1663 := rise h1643 h1657 hi 63804853 ⟨13804849,38643755,34580464,11688411,1282521⟩ (by decide +kernel)
  let h1664 := rise h1644 h1656 h1663 64583504 ⟨14583500,39358905,33904242,11000213,1153140⟩ (by decide +kernel)
  let h1665 := rise h1645 h1655 h1664 65362617 ⟨15362613,40029524,33222415,10350162,1035286⟩ (by decide +kernel)
  let h1666 := rise h1646 h1654 h1665 66167213 ⟨16167209,40679401,32514392,9714645,924353⟩ (by decide +kernel)
  let h1667 := rise h1647 h1653 h1666 67024594 ⟨17024590,41327716,31756680,9073984,817030⟩ (by decide +kernel)
  let h1668 := rise h1648 h1652 h1667 67968053 ⟨17968049,41992400,30920115,8408750,710686⟩ (by decide +kernel)
  let h1676 := fall h1650 (r24) h1555 68346908 ⟨19400589,43047433,29635836,7371305,544837⟩ (by decide +kernel)
  let h1677 := fall h1649 h1651 h1676 67409705 ⟨18346903,42334209,30581712,8085157,652019⟩ (by decide +kernel)
  let h1678 := fall h1648 h1652 h1677 66555334 ⟨17409700,41665974,31417557,8749500,757269⟩ (by decide +kernel)
  let h1679 := fall h1647 h1653 h1678 65755846 ⟨16555328,41022123,32175658,9384387,862504⟩ (by decide +kernel)
  let h1680 := fall h1646 h1654 h1679 64987115 ⟨15755841,40384675,32881620,10007831,970033⟩ (by decide +kernel)
  let h1681 := fall h1645 h1655 h1680 64226740 ⟨14987110,39735761,33556804,10637629,1082696⟩ (by decide +kernel)
  let h1682 := fall h1644 h1656 h1681 63451739 ⟨14226735,39055301,34220352,11293409,1204203⟩ (by decide +kernel)
  let h1683 := fall h1643 h1657 h1682 62635040 ⟨13451734,38317068,34890735,12000550,1339913⟩ (by decide +kernel)
  let h1684 := fall h1642 h1658 h1683 61738825 ⟨12635035,37480661,35587772,12797633,1498899⟩ (by decide +kernel)
  let h1685 := fall h1641 h1659 h1684 60714934 ⟨11738820,36498078,36339919,13730384,1692799⟩ (by decide +kernel)
  let h1686 := fall h1640 h1660 h1685 59487101 ⟨10714929,35284278,37178533,14878788,1943472⟩ (by decide +kernel)
  let h1687 := fall (l13) (r13) h1686 57747666 ⟨9487096,33430248,38045692,16660152,2376812⟩ (by decide +kernel)
  let h1688 := fall (l12) (r12) h1687 55267960 ⟨7747661,30801100,39261001,19155894,3034344⟩ (by decide +kernel)
  let h1693 := jump (l12) (r12) h1688 h1534 2479705 ⟨7747661,30801100,39261001,19155894,3034344⟩ ⟨12606269,37383700,35544920,12936556,1528555⟩ (by decide +kernel)
  let h1694 := jump (l13) (r13) h1687 h1535 1739434 ⟨9487096,33430248,38045692,16660152,2376812⟩ ⟨13570429,38191646,34713854,12140730,1383341⟩ (by decide +kernel)
  let h1695 := jump h1640 h1660 h1686 h1536 1227832 ⟨10714929,35284278,37178533,14878788,1943472⟩ ⟨14402458,39132030,34021010,11233790,1210712⟩ (by decide +kernel)
  let h1696 := jump h1641 h1659 h1685 h1661 1023890 ⟨11738820,36498078,36339919,13730384,1692799⟩ ⟨15261314,39821518,33274548,10550942,1091678⟩ (by decide +kernel)
  let h1697 := jump h1642 h1658 h1684 h1662 912217 ⟨12635035,37480661,35587772,12797633,1498899⟩ ⟨16173531,40510692,32478592,9861888,975297⟩ (by decide +kernel)
  let h1698 := jump h1643 h1657 h1683 hi 816698 ⟨13451734,38317068,34890735,12000550,1339913⟩ ⟨13804849,38643755,34580464,11688411,1282521⟩ (by decide +kernel)
  let h1699 := jump h1644 h1656 h1682 h1663 778651 ⟨14226735,39055301,34220352,11293409,1204203⟩ ⟨14583500,39358905,33904242,11000213,1153140⟩ (by decide +kernel)
  let h1700 := jump h1645 h1655 h1681 h1664 779113 ⟨14987110,39735761,33556804,10637629,1082696⟩ ⟨15362613,40029524,33222415,10350162,1035286⟩ (by decide +kernel)
  let h1701 := jump h1646 h1654 h1680 h1665 804596 ⟨15755841,40384675,32881620,10007831,970033⟩ ⟨16167209,40679401,32514392,9714645,924353⟩ (by decide +kernel)
  let h1702 := jump h1647 h1653 h1679 h1666 857381 ⟨16555328,41022123,32175658,9384387,862504⟩ ⟨17024590,41327716,31756680,9073984,817030⟩ (by decide +kernel)
  let h1703 := jump h1648 h1652 h1678 h1667 943459 ⟨17409700,41665974,31417557,8749500,757269⟩ ⟨17968049,41992400,30920115,8408750,710686⟩ (by decide +kernel)
  let h1704 := jump h1649 h1651 h1677 h1668 1073994 ⟨18346903,42334209,30581712,8085157,652019⟩ ⟨19042043,42691930,29965373,7697504,603150⟩ (by decide +kernel)
  let h1705 := advance (l12) h1687 h1693 129647 6247031 5679119 (by decide +kernel)
  let h1706 := advance h1705 h1686 h1694 137853 4127791 3782793 (by decide +kernel)
  let h1707 := advance h1706 h1685 h1695 144415 2797183 2578401 (by decide +kernel)
  let h1708 := advance h1707 h1684 h1696 150174 2258211 2090208 (by decide +kernel)
  let h1709 := advance h1708 h1683 h1697 155462 1957539 1817888 (by decide +kernel)
  let h1710 := advance h1709 h1682 h1698 160322 1710563 1592967 (by decide +kernel)
  let h1711 := advance h1710 h1681 h1699 165017 1594847 1488751 (by decide +kernel)
  let h1712 := advance h1711 h1680 h1700 169738 1562077 1461308 (by decide +kernel)
  let h1713 := advance h1712 h1679 h1701 174611 1579523 1480640 (by decide +kernel)
  let h1717 := retreat (r24) h1668 h1704 85709 3831868 3352884 (by decide +kernel)
  let h1718 := retreat h1717 h1667 h1703 90949 3239007 2861099 (by decide +kernel)
  let h1719 := retreat h1718 h1666 h1702 95872 2847230 2534172 (by decide +kernel)
  let h1720 := retreat h1719 h1665 h1701 100610 2593422 2322913 (by decide +kernel)
  let h1721 := retreat h1720 h1664 h1700 105284 2442644 2199860 (by decide +kernel)
  let h1722 := retreat h1721 h1663 h1699 110014 2377033 2151259 (by decide +kernel)
  let h1723 := retreat h1722 hi h1698 114993 2427991 2207292 (by decide +kernel)
  let h1731 := rise h1709 h1723 hi 63714081 ⟨13714077,38723434,34673546,11626298,1262645⟩ (by decide +kernel)
  let h1732 := rise h1710 h1722 h1731 64399303 ⟨14399299,39365582,34074560,11013262,1147297⟩ (by decide +kernel)
  let h1733 := rise h1711 h1721 h1732 65075659 ⟨15075655,39966463,33479257,10436689,1041936⟩ (by decide +kernel)
  let h1734 := rise h1712 h1720 h1733 65761066 ⟨15761062,40544799,32872728,9878535,942876⟩ (by decide +kernel)
  let h1735 := rise h1713 h1719 h1734 66473506 ⟨16473502,41115860,32239407,9323862,847369⟩ (by decide +kernel)
  exact stop h1678 h1735 (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
lemma case18 {p : Track} (hi : Hi p 18 63000000) (_lo : Lo p 19 63000000) : False := by
  let l4 : Left p 4 40000 := p.left 4 (by decide) (by decide)
  let r4 : Right p 4 280000 := p.right 4 (by decide) (by decide)
  let l5 : Left p 5 50000 := p.left 5 (by decide) (by decide)
  let r5 : Right p 5 270000 := p.right 5 (by decide) (by decide)
  let l6 : Left p 6 60000 := p.left 6 (by decide) (by decide)
  let r6 : Right p 6 260000 := p.right 6 (by decide) (by decide)
  let l7 : Left p 7 70000 := p.left 7 (by decide) (by decide)
  let r7 : Right p 7 250000 := p.right 7 (by decide) (by decide)
  let l8 : Left p 8 80000 := p.left 8 (by decide) (by decide)
  let r8 : Right p 8 240000 := p.right 8 (by decide) (by decide)
  let l9 : Left p 9 90000 := p.left 9 (by decide) (by decide)
  let r9 : Right p 9 230000 := p.right 9 (by decide) (by decide)
  let l10 : Left p 10 100000 := p.left 10 (by decide) (by decide)
  let r10 : Right p 10 220000 := p.right 10 (by decide) (by decide)
  let l11 : Left p 11 110000 := p.left 11 (by decide) (by decide)
  let r11 : Right p 11 210000 := p.right 11 (by decide) (by decide)
  let l12 : Left p 12 120000 := p.left 12 (by decide) (by decide)
  let r12 : Right p 12 200000 := p.right 12 (by decide) (by decide)
  let l13 : Left p 13 130000 := p.left 13 (by decide) (by decide)
  let r13 : Right p 13 190000 := p.right 13 (by decide) (by decide)
  let l14 : Left p 14 140000 := p.left 14 (by decide) (by decide)
  let r14 : Right p 14 180000 := p.right 14 (by decide) (by decide)
  let l15 : Left p 15 150000 := p.left 15 (by decide) (by decide)
  let r15 : Right p 15 170000 := p.right 15 (by decide) (by decide)
  let l16 : Left p 16 160000 := p.left 16 (by decide) (by decide)
  let r16 : Right p 16 160000 := p.right 16 (by decide) (by decide)
  let l17 : Left p 17 170000 := p.left 17 (by decide) (by decide)
  let r17 : Right p 17 150000 := p.right 17 (by decide) (by decide)
  let l18 : Left p 18 180000 := p.left 18 (by decide) (by decide)
  let r18 : Right p 18 140000 := p.right 18 (by decide) (by decide)
  let l19 : Left p 19 190000 := p.left 19 (by decide) (by decide)
  let r19 : Right p 19 130000 := p.right 19 (by decide) (by decide)
  let l20 : Left p 20 200000 := p.left 20 (by decide) (by decide)
  let r20 : Right p 20 120000 := p.right 20 (by decide) (by decide)
  let l21 : Left p 21 210000 := p.left 21 (by decide) (by decide)
  let r21 : Right p 21 110000 := p.right 21 (by decide) (by decide)
  let l22 : Left p 22 220000 := p.left 22 (by decide) (by decide)
  let r22 : Right p 22 100000 := p.right 22 (by decide) (by decide)
  let l23 : Left p 23 230000 := p.left 23 (by decide) (by decide)
  let r23 : Right p 23 90000 := p.right 23 (by decide) (by decide)
  let l24 : Left p 24 240000 := p.left 24 (by decide) (by decide)
  let r24 : Right p 24 80000 := p.right 24 (by decide) (by decide)
  let l25 : Left p 25 250000 := p.left 25 (by decide) (by decide)
  let r25 : Right p 25 70000 := p.right 25 (by decide) (by decide)
  let l26 : Left p 26 260000 := p.left 26 (by decide) (by decide)
  let r26 : Right p 26 60000 := p.right 26 (by decide) (by decide)
  let l27 : Left p 27 270000 := p.left 27 (by decide) (by decide)
  let r27 : Right p 27 50000 := p.right 27 (by decide) (by decide)
  let l28 : Left p 28 280000 := p.left 28 (by decide) (by decide)
  let r28 : Right p 28 40000 := p.right 28 (by decide) (by decide)
  let l29 : Left p 29 290000 := p.left 29 (by decide) (by decide)
  let r29 : Right p 29 40000 := p.right 29 (by decide) (by decide)
  let l30 : Left p 30 300000 := p.left 30 (by decide) (by decide)
  let r30 : Right p 30 40000 := p.right 30 (by decide) (by decide)
  let l31 : Left p 31 310000 := p.left 31 (by decide) (by decide)
  let r31 : Right p 31 40000 := p.right 31 (by decide) (by decide)
  let base4 : Hi p 4 50000004 := p.base
  let end32 : Lo p 32 100000000 := p.full.ge
  let h1736 := rise (l4) (r4) base4 52505975 ⟨2505971,25121407,45532445,23547021,3293156⟩ (by decide +kernel)
  let h1737 := rise (l5) (r5) h1736 54448675 ⟨4448671,28244955,43172107,21150137,2984130⟩ (by decide +kernel)
  let h1738 := rise (l6) (r6) h1737 56035228 ⟨6035224,30436427,41510245,19324033,2694071⟩ (by decide +kernel)
  let h1739 := rise (l7) (r7) h1738 57386995 ⟨7386991,32110450,40199424,17862750,2440385⟩ (by decide +kernel)
  let h1740 := rise (l8) (r8) h1739 58579844 ⟨8579840,33466520,39094048,16640964,2218628⟩ (by decide +kernel)
  let h1741 := rise (l9) (r9) h1740 59664740 ⟨9664736,34614999,38117128,15581179,2021958⟩ (by decide +kernel)
  let h1742 := rise (l10) (r10) h1741 60678618 ⟨10678614,35623210,37221106,14632662,1844408⟩ (by decide +kernel)
  let h1743 := rise (l11) (r11) h1742 61650643 ⟨11650639,36535590,36372582,13759982,1681207⟩ (by decide +kernel)
  let h1744 := rise (l12) (r12) h1743 62606273 ⟨12606269,37383700,35544920,12936556,1528555⟩ (by decide +kernel)
  let h1745 := rise (l13) (r13) h1744 63570433 ⟨13570429,38191646,34713854,12140730,1383341⟩ (by decide +kernel)
  let h1746 := rise (l14) (r14) h1745 64570675 ⟨14570671,38979309,33854009,11353103,1242908⟩ (by decide +kernel)
  let h1747 := rise (l15) (r15) h1746 65641223 ⟨15641219,39764368,32935177,10554366,1104870⟩ (by decide +kernel)
  let h1748 := rise (l16) (r16) h1747 66829271 ⟨16829267,40563442,31917171,9723156,966964⟩ (by decide +kernel)
  let h1749 := rise (l18) (r18) hi 64038314 ⟨14038310,38432491,34348058,11853171,1327970⟩ (by decide +kernel)
  let h1750 := rise (l19) (r19) h1749 65053677 ⟨15053673,39334157,33484179,10967735,1160256⟩ (by decide +kernel)
  let h1751 := rise (l20) (r20) h1750 66083133 ⟨16083129,40186665,32599784,10122629,1007793⟩ (by decide +kernel)
  let h1752 := rise (l21) (r21) h1751 67164109 ⟨17164105,41021021,31662953,9287143,864778⟩ (by decide +kernel)
  let h1753 := rise (l22) (r22) h1752 68341758 ⟨18341754,41862263,30634027,8434577,727379⟩ (by decide +kernel)
  let h1760 := fall (l31) (r31) end32 84985334 ⟨49999994,40516127,8915527,561925,6427⟩ (by decide +kernel)
  let h1761 := fall (l30) (r30) h1760 78668401 ⟨34985328,46495605,16758707,1728063,32297⟩ (by decide +kernel)
  let h1762 := fall (l29) (r29) h1761 75466682 ⟨28668367,47365060,21194222,2709636,62715⟩ (by decide +kernel)
  let h1763 := fall (l28) (r28) h1762 73661469 ⟨25466676,47291989,23750036,3403133,88166⟩ (by decide +kernel)
  let h1764 := fall (l27) (r27) h1763 72059134 ⟨23661464,45902107,25645917,4592525,197987⟩ (by decide +kernel)
  let h1765 := fall (l26) (r26) h1764 70652151 ⟨22059128,44768851,27210233,5645073,316715⟩ (by decide +kernel)
  let h1766 := fall (l25) (r25) h1765 69400595 ⟨20652146,43777367,28530904,6599887,439696⟩ (by decide +kernel)
  let h1767 := fall (l24) (r24) h1766 68264785 ⟨19400590,42873508,29675720,7484816,565366⟩ (by decide +kernel)
  let h1768 := fall (l23) (r23) h1767 67210754 ⟨18264780,42023764,30694959,8322686,693811⟩ (by decide +kernel)
  let h1769 := fall (l22) (r22) h1768 66209474 ⟨17210749,41202691,31626486,9133855,826219⟩ (by decide +kernel)
  let h1770 := fall (l21) (r21) h1769 65234670 ⟨16209469,40387481,32500079,9938203,964768⟩ (by decide +kernel)
  let h1771 := fall (l20) (r20) h1770 64260161 ⟨15234665,39554329,33340831,10757335,1112840⟩ (by decide +kernel)
  let h1772 := fall (l19) (r19) h1771 63256471 ⟨14260156,38674577,34171911,11617707,1275649⟩ (by decide +kernel)
  let h1773 := fall (l18) (r18) h1772 62185699 ⟨13256466,37708933,35017145,12555843,1461613⟩ (by decide +kernel)
  let h1774 := fall (l17) (r17) h1773 60992237 ⟨12185694,36596704,35903819,13628422,1685361⟩ (by decide +kernel)
  let h1775 := fall (l16) (r16) h1774 59583067 ⟨10992232,35232516,36865615,14934562,1975075⟩ (by decide +kernel)
  let h1776 := fall (l15) (r15) h1775 57778437 ⟨9583062,33407607,37942748,16673183,2393400⟩ (by decide +kernel)
  let h1777 := fall (l14) (r14) h1776 55157613 ⟨7778432,30628042,39153238,19326122,3114166⟩ (by decide +kernel)
  let h1780 := jump (l14) (r14) h1777 h1745 2620823 ⟨7778432,30628042,39153238,19326122,3114166⟩ ⟨14570671,38979309,33854009,11353103,1242908⟩ (by decide +kernel)
  let h1781 := jump (l15) (r15) h1776 h1746 1804629 ⟨9583062,33407607,37942748,16673183,2393400⟩ ⟨15641219,39764368,32935177,10554366,1104870⟩ (by decide +kernel)
  let h1782 := jump (l16) (r16) h1775 h1747 1409169 ⟨10992232,35232516,36865615,14934562,1975075⟩ ⟨16829267,40563442,31917171,9723156,966964⟩ (by decide +kernel)
  let h1783 := jump (l17) (r17) h1774 h1748 1376947 ⟨12185694,36596704,35903819,13628422,1685361⟩ ⟨18206214,41392072,30741260,8833492,826962⟩ (by decide +kernel)
  let h1784 := jump (l18) (r18) h1773 hi 1070771 ⟨13256466,37708933,35017145,12555843,1461613⟩ ⟨14038310,38432491,34348058,11853171,1327970⟩ (by decide +kernel)
  let h1785 := jump (l19) (r19) h1772 h1749 1015363 ⟨14260156,38674577,34171911,11617707,1275649⟩ ⟨15053673,39334157,33484179,10967735,1160256⟩ (by decide +kernel)
  let h1786 := jump (l20) (r20) h1771 h1750 1029456 ⟨15234665,39554329,33340831,10757335,1112840⟩ ⟨16083129,40186665,32599784,10122629,1007793⟩ (by decide +kernel)
  let h1787 := jump (l21) (r21) h1770 h1751 1080976 ⟨16209469,40387481,32500079,9938203,964768⟩ ⟨17164105,41021021,31662953,9287143,864778⟩ (by decide +kernel)
  let h1788 := jump (l22) (r22) h1769 h1752 1177649 ⟨17210749,41202691,31626486,9133855,826219⟩ ⟨18341754,41862263,30634027,8434577,727379⟩ (by decide +kernel)
  let h1789 := jump (l23) (r23) h1768 h1753 1337638 ⟨18264780,42023764,30694959,8322686,693811⟩ ⟨19679392,42732313,29457286,7537953,593056⟩ (by decide +kernel)
  let h1790 := advance (l14) h1776 h1780 149994 6496402 5996678 (by decide +kernel)
  let h1791 := advance h1790 h1775 h1781 158934 4214751 3913684 (by decide +kernel)
  let h1792 := advance h1791 h1774 h1782 166742 3147755 2936402 (by decide +kernel)
  let h1793 := advance h1792 h1773 h1783 174480 2966427 2777171 (by decide +kernel)
  let h1794 := advance h1793 h1772 h1784 181027 2235084 2099196 (by decide +kernel)
  let h1795 := advance h1794 h1771 h1785 187350 2060139 1939682 (by decide +kernel)
  let h1796 := advance h1795 h1770 h1786 193767 2033641 1918972 (by decide +kernel)
  let h1797 := advance h1796 h1769 h1787 200449 2080562 1967344 (by decide +kernel)
  let h1800 := retreat (r24) h1753 h1789 86804 4828852 4225245 (by decide +kernel)
  let h1801 := retreat h1800 h1752 h1788 93113 4053433 3586469 (by decide +kernel)
  let h1802 := retreat h1801 h1751 h1787 99121 3570606 3187135 (by decide +kernel)
  let h1803 := retreat h1802 h1750 h1786 104994 3276363 2945821 (by decide +kernel)
  let h1804 := retreat h1803 h1749 h1785 110884 3120683 2823458 (by decide +kernel)
  let h1805 := retreat h1804 hi h1784 117096 3180838 2893976 (by decide +kernel)
  let h1811 := rise h1793 h1805 hi 63835169 ⟨13835165,38609095,34561696,11708663,1285381⟩ (by decide +kernel)
  let h1812 := rise h1794 h1804 h1811 64634208 ⟨14634204,39357570,33871167,10988816,1148243⟩ (by decide +kernel)
  let h1813 := rise h1795 h1803 h1812 65423603 ⟨15423599,40053941,33182644,10315325,1024491⟩ (by decide +kernel)
  let h1814 := rise h1796 h1802 h1813 66226301 ⟨16226297,40723617,32477318,9663737,909031⟩ (by decide +kernel)
  let h1815 := rise h1797 h1801 h1814 67064991 ⟨17064987,41386554,31735449,9014696,798314⟩ (by decide +kernel)
  exact stop h1768 h1815 (by decide)

lemma impossible (p : Track) : False := by
  obtain ⟨h13,h19⟩ := start p
  have h14 : Hi p 14 63000000 := le_of_not_ge (case13 h13)
  have h15 : Hi p 15 63000000 := le_of_not_ge (case14 h14)
  have h16 : Hi p 16 63000000 := le_of_not_ge (case15 h15)
  have h17 : Hi p 17 63000000 := le_of_not_ge (case16 h16)
  have h18 : Hi p 18 63000000 := le_of_not_ge (case17 h17)
  exact case18 h18 h19

end
end FourSeats.Track

/-! ## Translating a ballot with at least half the mass into a forbidden sequence -/

namespace FourSeats
noncomputable section
open Finset

abbrev Cand := Fin 32
abbrev Order32 := Cand ≃ Cand
def bottom (π : Order32) (j : ℕ) := univ.filter fun i => 32 ≤ (π i).val+j

lemma bottom_step (π : Order32) {j : ℕ} (hj : j < 32) :
    ∃ i ∉ bottom π j, bottom π (j+1) = insert i (bottom π j) ∧
      (bottom π j)ᶜ = insert i (bottom π (j+1))ᶜ := by
  let k : Cand := ⟨31-j,by omega⟩
  let i := π.symm k
  have h : i ∉ bottom π j := by simp [i,bottom,k]; omega
  have e : bottom π (j+1) = insert i (bottom π j) := by
    ext a
    simp only [bottom,mem_filter,mem_univ,true_and,mem_insert]
    have h1 : a = i ↔ (π a).val = 31-j := by
      rw [show i = π.symm k by rfl, Equiv.eq_symm_apply, Fin.ext_iff]
    rw [h1]; omega
  refine ⟨i,h,e,?_⟩
  rw [e]
  ext a; by_cases he : a = i <;> simp [he,h]

lemma bottom_card (π : Order32) (j : ℕ) (hj : j ≤ 32) : (bottom π j).card = j := by
  induction j with
  | zero =>
    have e : bottom π 0 = ∅ := by
      ext i; simp [bottom]
    rw [e,card_empty]
  | succ j ih =>
    obtain ⟨_,h,e,_⟩ := bottom_step π hj
    rw [e,card_insert_of_notMem h,ih (by omega)]

lemma top_card (π : Order32) (j : ℕ) (hj : j ≤ 32) : (bottom π j)ᶜ.card = 32-j := by
  rw [card_compl,bottom_card π j hj,Fintype.card_fin]

lemma pad {w : Cand → ℝ} (hw : ∀ i, 0 < w i) (s : Finset Cand) :
    Bound (vec w s) (max 4 s.card : ℕ) (max 4 s.card : ℕ) := by
  have h := newton hw s
  have he : (s.card:ℝ) ≤ (max 4 s.card : ℕ) := by exact_mod_cast le_max_right 4 s.card
  by_cases h3 : 3 ≤ s.card
  · have he' : (3:ℝ) ≤ s.card := by exact_mod_cast h3
    exact h.weaken (by linarith) he' he he
  rw [max_eq_left (by omega : s.card ≤ 4)]
  have h1 : Nw 4 1 1 (vec w s).a (vec w s).b := by
    by_cases h2 : 1 ≤ s.card
    · exact h.one.mono (by exact_mod_cast h2) (by exact_mod_cast (show s.card ≤ 4 by omega))
    · simp [Nw,vec,E_zero w (show s.card < 2 by omega),E_zero w (show s.card < 1 by omega)]
  norm_num
  refine ⟨h1,?_,?_⟩
  · simp only [Nw,vec,E_zero w (show s.card < 3 by omega)]
    norm_num; positivity
  · simp [Nw,vec,E_zero w (show s.card < 3 by omega),E_zero w (show s.card < 4 by omega)]

def opp (π : Order32) (g : Finset Cand → Cand) (s : Finset Cand) :=
  ∀ i ∈ s, π (g s) < π i

instance oppDec (π : Order32) (g : Finset Cand → Cand) (s : Finset Cand) : Decidable (opp π g s) := by
  unfold opp; infer_instance

def credit (π : Order32) (g : Finset Cand → Cand) (w : Cand → ℝ) :=
  ∑ s ∈ fam 32, if opp π g s then mass w s else 0

lemma cut (π : Order32) (g : Finset Cand → Cand) {w : Cand → ℝ}
    (hw : ∀ i, 0 < w i) (j : ℕ) :
    credit π g w + ∑ i ∈ bottom π (j+1), rsp g w i ≤ Z w + (vec w (bottom π j)).d := by
  have h (s) (hs : s ∈ fam 32) :
      (if opp π g s then mass w s else 0) +
      (∑ i ∈ bottom π (j+1), if g s = i then mass w s else 0) ≤
      mass w s + if s ∈ (bottom π j).powersetCard 4 then mass w s else 0 := by
    have h0 : 0 ≤ mass w s := mul_nonneg (by norm_num) (prod_nonneg fun i _ => (hw i).le)
    have h1 (h : opp π g s) (hg : g s ∈ bottom π (j+1)) : s ∈ (bottom π j).powersetCard 4 := by
      refine mem_powersetCard.mpr ⟨?_,(mem_powersetCard.mp hs).2⟩
      intro i hi
      have hh : (π (g s)).val < (π i).val := h i hi
      simp only [bottom,mem_filter,mem_univ,true_and] at hg ⊢
      omega
    rw [sum_ite_eq]
    split_ifs <;> first | linarith | grind
  have eq : ((fam 32).filter (fun s => s ∈ (bottom π j).powersetCard 4)) =
      (bottom π j).powersetCard 4 := by
    ext t; simp [fam,mem_powersetCard]
  have hs := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib,← sum_filter (p := fun s => s ∈ (bottom π j).powersetCard 4),eq,mass_sum] at hs
  unfold credit rsp
  rw [sum_comm (s := bottom π (j+1))]
  have hm : (∑ s ∈ fam 32, mass w s) = Z w := mass_sum w univ
  rwa [hm] at hs

lemma bad_track (π : Order32) (g : Finset Cand → Cand) {w : Cand → ℝ}
    (hw : ∀ i, 0 < w i) (hbal : ∀ i, remW w i ≤ rsp g w i + Z w / 1000000000)
    (hbad : Z w ≤ 2 * credit π g w) : Nonempty Track := by
  have hp : 0 < Z w := mul_pos (by norm_num) (E_pos hw (by simp))
  let f := (M:ℝ)/Z w
  have hf : 0 < f := div_pos (by norm_num [M]) hp
  have hfz : f*Z w = M := div_mul_cancel₀ _ hp.ne'
  have hc (j : ℕ) : f * mom (vec w (bottom π (j+1))) (vec w (bottom π (j+1))ᶜ) ≤
      f*(vec w (bottom π j)).d+50000004 := by
    rw [← (split w _).2]
    let s := bottom π (j+1)
    have h1 : weight w s ≤ ∑ i ∈ s, (rsp g w i + Z w / 1000000000) :=
      sum_le_sum fun i _ => hbal i
    rw [sum_add_distrib,sum_const,nsmul_eq_mul] at h1
    have h2 : (s.card:ℝ) ≤ 32 := by
      exact_mod_cast (show s.card ≤ 32 by simpa using card_le_univ s)
    have h3 : weight w s ≤ (vec w (bottom π j)).d + (1/2+32/1000000000)*Z w := by
      have h4 := cut π g hw j
      change credit π g w + ∑ i ∈ s, rsp g w i ≤ _ at h4
      linarith [mul_le_mul_of_nonneg_right h2 hp.le]
    norm_num [M] at hfz
    linarith only [mul_le_mul_of_nonneg_left h3 hf.le,hfz]
  have hv (k : ℕ) : val (k*D) = k := by simp [val,D]
  refine ⟨⟨fun j => vec w (bottom π j),fun j => vec w (bottom π j)ᶜ,f,hf,
    fun j _ => by rw [← (split w _).1]; exact hfz,?_,?_,fun j _ _ => hc j,?_,?_,?_,?_⟩⟩
  · have h := hc 3
    have eq : (vec w (bottom π 3)).d = 0 := by
      simp [vec, E_zero w (show (bottom π 3).card < 4 by rw [bottom_card π 3 (by decide)]; decide)]
    rw [eq,mul_zero,zero_add] at h
    exact h
  · have he : bottom π 32 = univ := by ext i; simp [bottom]
    rw [he, ← (split w _).2,weight_full,hfz]
  · intro j _ hj
    have h := newton hw (bottom π j)
    rw [bottom_card π j hj.le] at h
    rw [hv]; exact h
  · intro j _ hj
    have h := pad hw (bottom π j)ᶜ
    rw [top_card π j hj.le] at h
    unfold tail; rw [hv]; exact h
  · intro j hj hj' u v t hu hv ht ha hb
    exact conc hw (by rw [bottom_card π j hj'.le]; omega) hf hu hv ht ha hb
  · intro j hj hj'
    obtain ⟨i,hi,e,e'⟩ := bottom_step π (by omega : j < 32)
    have hi' : i ∉ (bottom π (j+1))ᶜ := by simp [e]
    refine ⟨good hw (by rw [bottom_card π j (by omega)]; omega),
      good hw (by rw [top_card π (j+1) (by omega)]; omega),w i,(hw i).le,?_,?_⟩
    · rw [e,vec_insert w hi]
    · rw [e',vec_insert w hi']

end
end FourSeats

/-! ## Averaging over voters and removing the padding candidates -/

namespace FourSeats
noncomputable section
open Finset OMA.S_g_condorcet_dimension_4_or_5

lemma no_blockers {n : ℕ} (hn : 0 < n) (P : Fin n → Order32)
    (g : Finset Cand → Cand) (hg : ∀ s ∈ fam 32, g s ∉ s)
    (h : ∀ s ∈ fam 32, n ≤ 2 * (univ.filter fun v => opp (P v) g s).card) : False := by
  obtain ⟨w,hw,hbal⟩ := lottery (by decide : 4 < 32) le_rfl hg
  have h1 (s) (hs : s ∈ fam 32) :
      (n:ℝ)*mass w s ≤ 2*∑ v, if opp (P v) g s then mass w s else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h s hs)
      (mul_nonneg (by norm_num) (prod_nonneg fun i _ => (hw i).le))
  have h2 (v) : 2*credit (P v) g w < Z w := by
    by_contra! hle
    obtain ⟨p⟩ := bad_track (P v) g hw hbal hle
    exact p.impossible
  have h3 := sum_le_sum h1
  rw [← mul_sum,← mul_sum,sum_comm] at h3
  have h4 := sum_lt_sum_of_nonempty (s := univ) (show (univ : Finset (Fin n)).Nonempty from
    ⟨⟨0,hn⟩,mem_univ _⟩) (fun i _ => h2 i)
  rw [← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h4
  have he : ∑ s ∈ fam 32, mass w s = Z w := mass_sum w univ
  rw [he] at h3
  exact h4.not_ge h3

variable {m : ℕ}
def liftRank (hm : m ≤ 32) (π : Fin m ≃ Fin m) (i : Cand) : Cand :=
  if h : i.val < m then Fin.castLE hm (π ⟨i.val,h⟩) else i

def extend (hm : m ≤ 32) (π : Fin m ≃ Fin m) : Order32 where
  toFun := liftRank hm π
  invFun := liftRank hm π.symm
  left_inv i := by
    by_cases h : i.val < m
    · simp [liftRank,h]
    · simp [liftRank,h]
  right_inv i := by
    by_cases h : i.val < m
    · simp [liftRank,h]
    · simp [liftRank,h]

def project (hm : m ≤ 32) (s : Finset Cand) :=
  univ.filter fun i : Fin m => Fin.castLE hm i ∈ s

lemma project_card (hm : m ≤ 32) (s : Finset Cand) : (project hm s).card ≤ s.card := by
  apply card_le_card_of_injOn (Fin.castLE hm)
  · intro i hi; exact (mem_filter.mp hi).2
  · intro i _ j _ he
    exact Fin.ext (congrArg (fun x : Cand => x.val) he)

lemma lift_lt (hm : m ≤ 32) (π : Fin m ≃ Fin m) {s : Finset Cand} {a : Fin m}
    (h : ∀ i ∈ project hm s, π a < π i) (j : Cand) (hj : j ∈ s) :
    extend hm π (Fin.castLE hm a) < extend hm π j := by
  change liftRank hm π _ < liftRank hm π _
  have e : liftRank hm π (Fin.castLE hm a) = Fin.castLE hm (π a) := by simp [liftRank]
  rw [e,liftRank]
  split
  next hjm =>
    exact h ⟨j.val,hjm⟩ (mem_filter.mpr ⟨mem_univ _,hj⟩)
  next hjm =>
    change (π a).val < j.val
    omega

lemma result (n m : ℕ) (P : Fin n → (Fin m ≃ Fin m)) (hn : 0 < n) (hm : m ≤ 32) :
    ∃ S : Finset (Fin m), S.card ≤ 4 ∧ winning P S := by
  by_cases hm4 : m ≤ 4
  · exact ⟨univ,by simpa using hm4,fun i hi => (hi (mem_univ _)).elim⟩
  by_contra h
  have bad (s : Finset Cand) (hs : s ∈ fam 32) :
      ∃ a : Cand, a ∉ s ∧ n ≤ 2 * (univ.filter fun v =>
        ∀ i ∈ s, extend hm (P v) a < extend hm (P v) i).card := by
    have hp := (project_card hm s).trans (mem_powersetCard.mp hs).2.le
    have h1 : ¬ winning P (project hm s) := fun hw => h ⟨_,hp,hw⟩
    unfold winning at h1
    push Not at h1
    obtain ⟨a,ha,hc⟩ := h1
    refine ⟨Fin.castLE hm a,fun hi => ha (mem_filter.mpr ⟨mem_univ _,hi⟩),
      hc.trans (Nat.mul_le_mul_left 2 (card_le_card ?_))⟩
    intro v hv
    exact mem_filter.mpr ⟨mem_univ _,lift_lt hm (P v) (mem_filter.mp hv).2⟩
  choose! g hg using bad
  exact no_blockers hn (fun v => extend hm (P v)) g (fun s hs => (hg s hs).1)
    (fun s hs => (hg s hs).2)

end
end FourSeats

theorem OMA.solution : OMA.R_g_condorcet_dimension_4_or_5_R1.H1 := by
  exact FourSeats.result
