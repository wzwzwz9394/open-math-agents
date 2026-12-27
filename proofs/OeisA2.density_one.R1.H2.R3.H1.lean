import OMAReductions.R_OeisA2_density_one_R1_H2_R3

-- Step OeisA2.density_one.R1.H2.R3.H1: hypothesis H1 of reduction OeisA2.density_one.R1.H2.R3
-- Credit: @amp2600
-- H1 := ∀ (k d : ℕ) (e : ℤ), (e = -1 ∨ e = 1) →   ∀ T : ℕ → ℕ → ℕ × ℤ,     (∀ i, T 0 i = (0, 1 + e*k*(if i%2=0 then 1 else -1))) →     (∀ j i : ℕ,       let x := T j i       let y := T j (2*x.1 + i%2)       T (j+1) (2*i) = (1-i%2+2*x.1,x.2) ∧       T (j+1) (2*i+1) = (1-i%2+2*y.1,x.2+y.2)) →     ∀ b : ℕ, ∃ a₀ ≤ b, ∃ s : ℕ → ℕ,       s 0 = 0 ∧ (∀ j ≤ a₀, s j < 2^d) ∧       (∀ j < a₀, s (j+1) = (T d (2*s j + (a (j+1)-1))).1) ∧       (∑ j ∈ range a₀, (T d (2*s j + (a (j+1)-1))).2) ≤         (b:ℤ) + e*k*(∑ j ∈ range b, if a (j+1)=1 then (1:ℤ) else -1) + (k:ℤ)*2^d

open Finset OeisA2

/-! A prefix of length j expands to length L j. At each depth the signed table cost is the difference of the two corresponding expanded prefix costs. -/
namespace KolaWalk

-- Prefix agreement adapted from @drdedge's OeisA2H1Proof.wordPrefix_getD_eq_a.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d3a34c3650b511e01da7f62c48ea824b374ef22/proofs/OeisA2.density_one.R2.H2.R1.H1.lean#L259-L279 (via LTS Wiki)
lemma read_at {n k : ℕ} (hk : k < (wordPrefix n).length) :
    (wordPrefix n)[k] = a (k+1) := by
  have ext {n m : ℕ} (h : n ≤ m) : wordPrefix n <+: wordPrefix m := by
    induction h with
    | refl => exact List.prefix_rfl
    | step _ ih => exact ih.trans (show wordPrefix _ <+: wordPrefix (_+1) from ⟨_,rfl⟩)
  rw [a, List.getD_eq_getElem _ _ (show k < (wordPrefix k).length by
    have := prefix_length k; omega)]
  rcases le_total n k with h|h
  · exact List.IsPrefix.getElem (ext h) hk
  · exact (List.IsPrefix.getElem (ext h) _).symm

def L (n : ℕ) := ∑ j ∈ range n, a (j+1)
lemma ls (n : ℕ) : L (n+1) = L n + a (n+1) := sum_range_succ _ _
lemma lz : L 0 = 0 := by simp [L]

lemma run (n : ℕ) : wordPrefix (n+1) =
    wordPrefix n ++ List.replicate (a (n+3)) (n%2+1) := by
  have h := cursor_lt_prefix_length n
  have e : (wordPrefix n).getD (n+2) 1 = a (n+3) := by
    rw [List.getD_eq_getElem _ _ h]; exact read_at h
  have r : (if a (n+3) = 2 then 2 else 1) = a (n+3) := by
    rcases a_one_or_two (by omega : 0 < n+3) with h|h <;> simp [h]
  have b : (if n%2 = 0 then 1 else 2) = n%2+1 := by split <;> omega
  rw [wordPrefix,e,r,b]

lemma ln (n : ℕ) : (wordPrefix n).length = L (n+2) := by
  induction n with
  | zero => rw [ls,ls,lz,a_1,a_2]; rfl
  | succ n ih => rw [run,List.length_append,List.length_replicate,ih,
      show n+1+2=n+2+1 by omega,ls (n+2)]

lemma block (j i : ℕ) (hi : i < a (j+1)) : a (L j + i + 1) = j%2+1 := by
  match j with
  | 0 => rw [a_1] at hi; rw [show i=0 by omega,lz]; exact a_1
  | 1 =>
    rw [a_2] at hi
    rw [ls,lz,a_1]
    interval_cases i
    · exact a_2
    · exact a_3
  | n+2 =>
    change i < a (n+3) at hi
    have h : L (n+2)+i < (wordPrefix (n+1)).length := by
      rw [run,List.length_append,List.length_replicate,ln]; omega
    rw [← read_at h]
    simp only [run]
    rw [List.getElem_append_right (by rw [ln]; omega),
      List.getElem_replicate]
    omega

def W (k : ℕ) (e : ℤ) (n : ℕ) : ℤ :=
  n + e*k*(∑ j ∈ range n, if a (j+1)=1 then (1:ℤ) else -1)

lemma ws (k : ℕ) (e : ℤ) (n : ℕ) :
    W k e (n+1) - W k e n = 1 + e*k*(if a (n+1)=1 then (1:ℤ) else -1) := by
  unfold W; rw [sum_range_succ]; push_cast; ring

lemma tail (k : ℕ) (e : ℤ) (he : e=-1 ∨ e=1) {m n : ℕ} (h : m ≤ n) :
    W k e m ≤ W k e n + (k:ℤ)*((n:ℤ)-m) := by
  induction h with
  | refl => simp
  | @step n _ ih =>
    have b : -(k:ℤ) ≤ W k e (n+1) - W k e n := by
      rw [ws]; rcases he with rfl|rfl <;> split <;> linarith
    push_cast; linarith

end KolaWalk
open KolaWalk

theorem OMA.solution : OMA.R_OeisA2_density_one_R1_H2_R3.H1 := by
  intro k d e he T h0 ht b
  have walk (r : ℕ) : ∃ s : ℕ → ℕ, s 0 = 0 ∧ (∀ j, s j < 2^r) ∧
      ∀ j, T r (2*s j + (a (j+1)-1)) =
        (s (j+1), W k e (L^[r] (j+1)) - W k e (L^[r] j)) := by
    induction r with
    | zero =>
      refine ⟨fun _ => 0,rfl,fun j => by simp,fun j => ?_⟩
      rw [h0, Function.iterate_zero_apply, Function.iterate_zero_apply,ws]
      rcases a_one_or_two (by omega : 0 < j+1) with h|h <;> simp [h]
    | succ r ih =>
      obtain ⟨s,hz,hb,hw⟩ := ih
      let u (j : ℕ) := 2*s (L j)+j%2
      refine ⟨u,by simp [u,lz,hz],fun j => ?_,fun j => ?_⟩
      · dsimp [u]; rw [pow_succ]; have := hb (L j); omega
      have mod : u j % 2 = j % 2 := by unfold u; omega
      have flip : 1 - u j % 2 = (j+1)%2 := by omega
      have A := a_one_or_two (by omega : 0 < j+1)
      have x := hw (L j)
      rw [show a (L j+1) = j%2+1 from block j 0 (by omega),Nat.add_sub_cancel] at x
      change T r (u j) = _ at x
      rw [Function.iterate_succ_apply,Function.iterate_succ_apply,ls]
      rcases A with h|h
      · rw [h,show (1:ℕ)-1=0 by decide,add_zero,(ht r (u j)).1,x,flip]
        simp [u,ls,h,add_comm]
      · have y := hw (L j+1)
        rw [block j 1 (by omega),Nat.add_sub_cancel] at y
        rw [h,show (2:ℕ)-1=1 by decide,(ht r (u j)).2,x]
        dsimp only
        rw [flip,mod,y]
        apply Prod.ext
        · simp [u,ls,h,add_comm]; congr 1; omega
        · dsimp only; ring
  obtain ⟨s,hz,hs,htab⟩ := walk d
  have z (r : ℕ) : L^[r] 0 = 0 := Function.iterate_fixed lz r
  have gap (r j : ℕ) : L^[r] j < L^[r] (j+1) ∧ L^[r] (j+1) ≤ L^[r] j + 2^r := by
    induction r generalizing j with
    | zero => simp
    | succ r ih =>
      rw [Function.iterate_succ_apply,Function.iterate_succ_apply,ls,pow_succ]
      have h := ih (L j)
      have h' := ih (L j+1)
      rcases a_one_or_two (by omega : 0 < j+1) with h1|h1
      · rw [h1]; omega
      · rw [h1,show L j+2=L j+1+1 by rfl]; omega
  have fit (b : ℕ) : ∃ m ≤ b, L^[d] m ≤ b ∧ b < L^[d] (m+1) := by
    induction b with
    | zero => exact ⟨0,le_rfl,le_of_eq (z d),by have := gap d 0; rw [z] at this; omega⟩
    | succ b ih =>
      obtain ⟨m,hm,h1,h2⟩ := ih
      by_cases c : b+1 < L^[d] (m+1)
      · exact ⟨m,by omega,by omega,c⟩
      · exact ⟨m+1,by omega,by omega,by have := gap d (m+1); omega⟩
  obtain ⟨m,hm,h1,h2⟩ := fit b
  refine ⟨m,hm,s,hz,fun j _ => hs j,fun j _ => (congrArg Prod.fst (htab j)).symm,?_⟩
  simp_rw [htab]
  rw [sum_range_sub (fun j => W k e (L^[d] j)),z]
  have zero : W k e 0 = 0 := by simp [W]
  rw [zero,sub_zero]
  apply (KolaWalk.tail k e he h1).trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have := (gap d m).2
  exact_mod_cast (show (b:ℤ) - L^[d] m ≤ ((2^d:ℕ):ℤ) by omega)
