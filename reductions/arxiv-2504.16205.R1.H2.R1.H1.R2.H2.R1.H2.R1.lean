import OMAReductions.R_arxiv_2504_16205_R1_H2_R1_H1_R2_H2_R1

-- Reduction arxiv-2504.16205.R1.H2.R1.H1.R2.H2.R1.H2.R1 of step arxiv-2504.16205.R1.H2.R1.H1.R2.H2.R1.H2
-- Credit: @detochenko

namespace OMA.R_arxiv_2504_16205_R1_H2_R1_H1_R2_H2_R1_H2_R1

open SimpleGraph

-- A single cycle with a third matching of restricted step.
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (r : ℕ) [NeZero r],
    3 ≤ r → Fintype.card V = 2*r →
    ∀ (L R : ZMod r → V) (s : ZMod r), s ≠ 0 → s ≠ 1 → s ≠ -1 →
      (∃ d m : ℕ, 2 ≤ d ∧ d < m ∧ r = d*m ∧ ∃ u v : ZMod m,
        u*v = 1 ∧ s = (u.val : ZMod r)*d) →
      (∀ x, G.Adj (L x) (R x)) →
      (∀ x, G.Adj (L x) (R (x+1))) →
      (∀ x, G.Adj (L x) (R (x+s))) →
      (∀ v, ∃ x, L x = v ∨ R x = v) →
      ∀ y, ∃ w : G.Walk (L 0) (R y), w.IsPath ∧ ∀ v, v ∈ w.support

-- Both twists nonunits, once per reflection pair.
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (r k : ℕ) [NeZero r],
    2 ≤ k → k < r → Fintype.card V = k*(2*r) →
    ∀ (l t : ℕ → ZMod r → V) (s : ZMod r),
      ¬ IsUnit s → ¬ IsUnit ((k : ZMod r)-s) → s.val ≤ ((k : ZMod r)-s).val →
      (∀ i < k, ∀ x, G.Adj (l i x) (t i x)) →
      (∀ i < k, ∀ x, G.Adj (l i x) (t i (x+1))) →
      (∀ i < k, ∀ x, G.Adj (l i x) (t (i+1) x)) →
      (∀ x, t k x = t 0 (x+s)) →
      (∀ v, ∃ i < k, ∃ x, l i x = v ∨ t i x = v) →
      ∀ j < k, ∀ y, ∃ w : G.Walk (l 0 0) (t j y), w.IsPath ∧ ∀ v, v ∈ w.support

/-- Enumerate pairs of row and revolution number by a single cyclic index:
(i,z) corresponds to i + k*z modulo k*r. -/
lemma numbering (k r : ℕ) [NeZero r] (hk : 0 < k) :
    ∃ f : ZMod r →+ ZMod (k*r), f 1 = k ∧
      Function.Bijective (fun p : Fin k × ZMod r => (p.1.val : ZMod (k*r)) + f p.2) := by
  let _ : NeZero (k*r) := ⟨Nat.mul_ne_zero hk.ne' (NeZero.ne r)⟩
  let g : ℤ →+ ZMod (k*r) := zmultiplesHom _ (k : ZMod (k*r))
  have hg : g (r : ℤ) = 0 := by
    change (r : ℤ) • (k : ZMod (k*r)) = 0
    rw [natCast_zsmul,nsmul_eq_mul,mul_comm,← Nat.cast_mul,ZMod.natCast_self]
  let f := ZMod.lift r (⟨g,hg⟩)
  have f1 : f 1 = (k : ZMod (k*r)) := by
    unfold f
    rw [← Int.cast_one (R := ZMod r), ZMod.lift_coe]
    exact one_zsmul _
  refine ⟨f,f1,?_⟩
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨?_,by rw [Fintype.card_prod,Fintype.card_fin,ZMod.card,ZMod.card]⟩
  intro t
  refine ⟨(⟨t.val % k, Nat.mod_lt _ hk⟩,(t.val/k) • (1 : ZMod r)), ?_⟩
  change ((t.val % k : ℕ) : ZMod (k*r)) + f ((t.val/k) • (1 : ZMod r)) = _
  rw [map_nsmul,f1,nsmul_eq_mul,mul_comm _ (k : ZMod (k*r)),← Nat.cast_mul,← Nat.cast_add,
      Nat.mod_add_div,ZMod.natCast_zmod_val]

/-- If the twist generates a row then following the jump matching
visits every pair. In this numbering the old horizontal step is k/s. -/

lemma direct (one : H1) (many : H2) {V : Type} [Fintype V] (G : SimpleGraph V)
    (r k : ℕ) [NeZero r] (hk : 2 ≤ k) (lt : k < r)
    (card : Fintype.card V = k*(2*r)) (left right : ℕ → ZMod r → V) (s : ZMod r)
    (same : ∀ i < k, ∀ x, G.Adj (left i x) (right i x))
    (next : ∀ i < k, ∀ x, G.Adj (left i x) (right i (x+1)))
    (jump : ∀ i < k, ∀ x, G.Adj (left i x) (right (i+1) x))
    (wrap : ∀ x, right k x = right 0 (x+s))
    (cover : ∀ v, ∃ i < k, ∃ x, left i x = v ∨ right i x = v)
    (orient : IsUnit s ∨ (¬ IsUnit ((k : ZMod r)-s) ∧ s.val ≤ ((k : ZMod r)-s).val)) :
    ∀ j < k, ∀ y, ∃ w : G.Walk (left 0 0) (right j y), w.IsPath ∧ ∀ v, v ∈ w.support := by
  by_cases unit : IsUnit s
  case neg =>
    obtain ⟨g,le⟩ := orient.resolve_left unit
    exact many V G r k hk lt card left right s unit g le same next jump wrap cover
  let _ : NeZero (k*r) := ⟨by apply Nat.mul_ne_zero <;> omega⟩
  let _ : Fact (1 < r) := ⟨by omega⟩
  obtain ⟨u,hu⟩ : ∃ u : ZMod r, u*s = 1 := by
    obtain ⟨v,rfl⟩ := unit
    exact ⟨↑(v⁻¹),v.inv_val⟩
  obtain ⟨f,f1,hf⟩ := numbering k r (by omega)
  let e : Fin k × ZMod r ≃ ZMod (k*r) := Equiv.ofBijective _ hf
  let L (w : ZMod (k*r)) := left (e.symm w).1.val ((e.symm w).2*s)
  let R (w : ZMod (k*r)) := right (e.symm w).1.val ((e.symm w).2*s)
  have code (i : Fin k) (z : ZMod r) :
      e (i,z) = (i.val : ZMod (k*r)) + f z := rfl
  have l (i : Fin k) (z : ZMod r) : L (e (i,z)) = left i.val (z*s) := by simp [L]
  have t (i : Fin k) (z : ZMod r) : R (e (i,z)) = right i.val (z*s) := by simp [R]
  let I : Fin k := ⟨0,by omega⟩
  let J : Fin k := ⟨1,by omega⟩
  have zero : e (I,0) = 0 := by simp [code,I]
  have step : e (J,0) = 1 := by simp [code,J]
  have off : e (I,u) = f u := by simp [code,I]
  have nz : f u ≠ 0 := by
    intro h
    have eq : u = 0 := congrArg Prod.snd (e.injective (off.trans (h.trans zero.symm)))
    rw [eq,zero_mul] at hu
    exact zero_ne_one hu
  have diff : I ≠ J := by
    intro h
    have eq := congrArg Fin.val h
    exact Nat.zero_ne_one eq
  have no : f u ≠ 1 := by
    intro h
    exact diff (congrArg Prod.fst (e.injective (off.trans (h.trans step.symm))))
  have neg : f u ≠ -1 := by
    intro h
    have eq : e (J,u) = e (I,0) := by rw [zero,code,h]; simp [J]
    exact diff (congrArg Prod.fst (e.injective eq.symm))
  have diag (x) : G.Adj (L x) (R x) := same _ (e.symm x).1.isLt _
  have jump (x) : G.Adj (L x) (R (x+1)) := by
    obtain ⟨⟨i,z⟩,rfl⟩ := e.surjective x
    rw [l]
    have h := jump i.val i.isLt (z*s)
    by_cases small : i.val + 1 < k
    · let j : Fin k := ⟨i.val + 1, small⟩
      have eq : e (i,z) + 1 = e (j,z) := by
        rw [code,code,show j.val = i.val+1 from rfl,Nat.cast_add,Nat.cast_one]
        abel
      rw [eq,t]
      exact h
    · have eqi : i.val + 1 = k := by omega
      have eq : e (i,z) + 1 = e (I,z+1) := by
        rw [code,code,show I.val = 0 from rfl,Nat.cast_zero,zero_add,map_add,f1]
        have e' : (i.val : ZMod (k*r)) + 1 = k := by rw [← Nat.cast_one (R := ZMod (k*r)),← Nat.cast_add,eqi]
        rw [add_right_comm,e',add_comm]
      rw [eq,t,add_mul,one_mul]
      rw [eqi,wrap] at h
      exact h
  have row (x) : G.Adj (L x) (R (x+f u)) := by
    obtain ⟨⟨i,z⟩,rfl⟩ := e.surjective x
    have eq : e (i,z) + f u = e (i,z+u) := by rw [code,code,map_add,add_assoc]
    rw [l,eq,t,add_mul,hu]
    exact next _ i.isLt _
  have cover (v) : ∃ x, L x = v ∨ R x = v := by
    obtain ⟨i,hi,z,h⟩ := cover v
    refine ⟨e (⟨i,hi⟩,z*u),?_⟩
    rw [l,t,mul_assoc,hu,mul_one]
    exact h
  intro j hj y
  have path := one V G (k*r) (by have := Nat.mul_le_mul_right r hk; omega) (by rw [card]; ring) L R (f u) nz no neg
    ⟨k,r,hk,lt,rfl,u,s,hu,by
      have eq := map_nsmul f u.val (1 : ZMod r)
      simpa only [nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val,f1] using eq⟩
    diag jump row cover (e (⟨j,hj⟩,y*u))
  have start : L 0 = left 0 0 := by rw [← zero,l,zero_mul]
  rw [start,t,mul_assoc,hu,mul_one] at path
  exact path

theorem main : H1 → H2 → OMA.R_arxiv_2504_16205_R1_H2_R1_H1_R2_H2_R1.H2 := by
  intro one many V _ G r k _ hk lt card l t s same next jump wrap cover
  by_cases h : IsUnit s ∨ (¬ IsUnit ((k : ZMod r)-s) ∧ s.val ≤ ((k : ZMod r)-s).val)
  · exact direct one many G r k hk lt card l t s same next jump wrap cover h
  let L (i : ℕ) (z : ZMod r) := l i (-z-i)
  let R (i : ℕ) (z : ZMod r) := t i (-z-i+1)
  have hor (i) (hi : i < k) (z : ZMod r) : G.Adj (L i z) (R i (z+1)) := by
    unfold L R
    rw [show -(z+1) - (i : ZMod r) + 1 = -z - i by abel]
    exact same i hi _
  have vert (i) (hi : i < k) (z : ZMod r) : G.Adj (L i z) (R (i+1) z) := by
    unfold L R
    rw [Nat.cast_add,Nat.cast_one,show -z - ((i : ZMod r)+1) + 1 = -z - i by abel]
    exact jump i hi _
  have seam (z : ZMod r) : R k z = R 0 (z+((k : ZMod r)-s)) := by
    unfold R
    rw [wrap,Nat.cast_zero]
    congr 1
    abel
  have cov (v) : ∃ i < k, ∃ z, L i z = v ∨ R i z = v := by
    obtain ⟨i,hi,z,hz⟩ := cover v
    refine ⟨i,hi,?_⟩
    rcases hz with hz | hz
    · exact ⟨-z-i,Or.inl (by unfold L; rw [show -(-z-i) - (i : ZMod r) = z by abel,hz])⟩
    · exact ⟨-z-i+1,Or.inr (by unfold R; rw [show -(-z-i+1) - (i : ZMod r) + 1 = z by abel,hz])⟩
  intro j hj y
  have path := direct one many G r k hk lt card L R ((k : ZMod r)-s)
    (fun i hi z => next i hi _) hor vert seam cov (by
      rw [sub_sub_cancel]
      by_cases g : IsUnit ((k : ZMod r)-s)
      · exact Or.inl g
      exact Or.inr ⟨fun u => h (.inl u),le_of_not_ge (fun e => h (.inr ⟨g,e⟩))⟩)
    j hj (-y-j+1)
  have e : R j (-y-j+1) = t j y := by unfold R; congr 1; abel
  rw [e,show L 0 0 = l 0 0 by simp [L]] at path
  exact path

end OMA.R_arxiv_2504_16205_R1_H2_R1_H1_R2_H2_R1_H2_R1
