import OMAStatements.S_arxiv_1807_00908

/-!
# Amplification by odd inverse branching

H1 asks for two predecessors at cost at most 147. Among j=2,...,10
three exponents give 2^j m congruent to 1 or -1 modulo seven,
with a fixed sign. They are spaced by three. Multiplication by
8 = 1 + 7 gives three different residues modulo 49. At most one
quotient by seven after sign correction is lost. Divisibility
by four gives the correct branch of f.

H2 asks for a sparse finite-time exceptional set at arbitrarily
large scales. The extra factor two in 294 absorbs the unknown
initial size. Disjointness is only needed within one generation.
No quantitative upper estimate is proved here.

Credit: @TheBeems
-/

namespace OMA.R_arxiv_1807_00908_R3
open OMA.S_arxiv_1807_00908 Classical

private lemma advance {n : ℕ} (h : ∃ k : ℕ, f^[k] n = 1) :
    ∃ k : ℕ, f^[k] (f n) = 1 := by
  obtain ⟨k,hk⟩ := h
  cases k with
  | zero =>
    change n = 1 at hk
    subst n
    exact ⟨3,rfl⟩
  | succ k => exact ⟨k,by rwa [Function.iterate_succ_apply] at hk⟩

private lemma twice (n : ℕ) : f (2*n) = n := by
  unfold f
  split_ifs <;> omega

private lemma descend (m j : ℕ) (h : ∃ k : ℕ, f^[k] (2^j*m) = 1) :
    ∃ k : ℕ, f^[k] m = 1 := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    apply ih
    have h' := advance h
    rwa [pow_succ', mul_assoc, twice] at h'

private lemma oddUnique {x y : ℕ} (hx : x%2=1) (hy : y%2=1)
    (i j : ℕ) (h : 2^i*x = 2^j*y) : x = y := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => simpa using h
    | succ j => rw [pow_zero,one_mul,pow_succ',mul_assoc] at h; omega
  | succ i ih =>
    cases j with
    | zero => rw [pow_zero,one_mul,pow_succ',mul_assoc] at h; omega
    | succ j =>
      rw [pow_succ',pow_succ' 2 j,mul_assoc,mul_assoc 2 (2^j)] at h
      exact ih j (by omega)

private lemma oddStart (n : ℕ) (hn : 0 < n) (bad : ¬ ∃ k : ℕ, f^[k] n = 1) :
    ∃ m : ℕ, m%2=1 ∧ (n%7 ≠ 0 → m%7 ≠ 0) ∧ ¬ ∃ k : ℕ, f^[k] m = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n%2 = 1
    · exact ⟨n,h,id,bad⟩
    have he : n = 2*(n/2) := by omega
    have hf : f n = n/2 := by unfold f; split_ifs <;> omega
    have b : ¬ ∃ k : ℕ, f^[k] (n/2) = 1 := by
      rintro ⟨k,hk⟩
      exact bad ⟨k+1,by rw [Function.iterate_succ_apply,hf,hk]⟩
    obtain ⟨m,hm,hu,hb⟩ := ih (n/2) (by omega) (by omega) b
    exact ⟨m,hm,fun h7 => hu (by omega),hb⟩

private lemma seed (n : ℕ) (hn : 0 < n) (bad : ¬ ∃ k : ℕ, f^[k] n = 1) :
    ∃ m : ℕ, m%2=1 ∧ m%7 ≠ 0 ∧ ¬ ∃ k : ℕ, f^[k] m = 1 := by
  obtain ⟨x,hx,_,bx⟩ := oddStart n hn bad
  have hf : 0 < f x ∧ f x % 7 ≠ 0 := by unfold f; split_ifs <;> omega
  have bf : ¬ ∃ k : ℕ, f^[k] (f x) = 1 := by
    rintro ⟨k,hk⟩
    exact bx ⟨k+1,by rw [Function.iterate_succ_apply,hk]⟩
  obtain ⟨m,hm,hu,bm⟩ := oddStart (f x) hf.1 bf
  exact ⟨m,hm,hu hf.2,bm⟩

private lemma countTwo (S T : Finset ℕ) (R : ℕ → ℕ → Prop)
    (htwo : ∀ x ∈ S, ∃ y z, y ∈ T ∧ z ∈ T ∧ y ≠ z ∧ R x y ∧ R x z)
    (uniq : ∀ x ∈ S, ∀ z ∈ S, ∀ y, R x y → R z y → x = z) :
    S.card * 2 ≤ T.card := by
  let F (x : ℕ) := T.filter (R x)
  have h2 (x : ℕ) (hx : x ∈ S) : 2 ≤ (F x).card := by
    obtain ⟨y,z,hy,hz,hyz,hRy,hRz⟩ := htwo x hx
    have sub : ({y,z} : Finset ℕ) ⊆ F x := by
      intro w hw
      simp only [Finset.mem_insert,Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hy,hRy⟩
      · exact Finset.mem_filter.mpr ⟨hz,hRz⟩
    have diff : y ∉ ({z} : Finset ℕ) := by simpa using hyz
    have h := Finset.card_le_card sub
    rwa [Finset.card_insert_of_notMem diff,Finset.card_singleton] at h
  have hd : (S : Set ℕ).PairwiseDisjoint F := by
    intro x hx z hz ne
    change Disjoint (F x) (F z)
    rw [Finset.disjoint_left]
    intro y hy hy'
    exact ne (uniq x hx z hz y (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hy').2)
  have sub : S.biUnion F ⊆ T := by
    intro y hy
    obtain ⟨x,_,hxy⟩ := Finset.mem_biUnion.mp hy
    exact (Finset.mem_filter.mp hxy).1
  calc
    S.card * 2 = ∑ _x ∈ S, (2 : ℕ) := by simp
    _ ≤ ∑ x ∈ S, (F x).card := Finset.sum_le_sum h2
    _ = (S.biUnion F).card := (Finset.card_biUnion hd).symm
    _ ≤ T.card := Finset.card_le_card sub

/-- Two admissible odd inverse branches prime to seven. -/
def H1 : Prop := ∀ m : ℕ, m%2=1 → m%7 ≠ 0 →
  let ok (x : ℕ) := x ≤ 147*m ∧ x%2=1 ∧ x%7 ≠ 0 ∧ ∃ j : ℕ, f x = 2^j*m
  ∃ x y, ok x ∧ ok y ∧ x ≠ y

/-- Sparse finite-time exceptions on a cofinal sequence of scales. -/
def H2 : Prop := ∀ N : ℕ, ∃ k t : ℕ, N ≤ k ∧
  ((Finset.range (294^k+1)).filter (fun x =>
    x%2=1 ∧ x%7 ≠ 0 ∧ ∀ j : ℕ, j ≤ t → f^[j] x ≠ 1)).card < 2^k

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1807_00908.main := by
  intro branch thin n hn
  by_contra bad
  obtain ⟨m,hm,hu,bm⟩ := seed n hn bad
  let S (B : ℕ) := (Finset.range (B+1)).filter (fun x =>
    x%2=1 ∧ x%7 ≠ 0 ∧ ¬ ∃ j : ℕ, f^[j] x = 1)
  have grow (B : ℕ) : (S B).card * 2 ≤ (S (147*B)).card := by
    apply countTwo (S B) (S (147*B)) (fun x y => ∃ i : ℕ, f y = 2^i*x)
    · intro x hx
      obtain ⟨hr,ho,h7,bx⟩ := Finset.mem_filter.mp hx
      have bound := Finset.mem_range.mp hr
      obtain ⟨y,z,⟨ly,oy,uy,ry⟩,⟨lz,oz,uz,rz⟩,ne⟩ := branch x ho h7
      have mem (v : ℕ) (lv : v ≤ 147*x) (ov : v%2=1) (uv : v%7 ≠ 0)
          (rv : ∃ i : ℕ, f v = 2^i*x) : v ∈ S (147*B) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),ov,uv,?_⟩
        intro hit
        obtain ⟨i,hi⟩ := rv
        have h := advance hit
        rw [hi] at h
        exact bx (descend x i h)
      exact ⟨y,z,mem y ly oy uy ry,mem z lz oz uz rz,ne,ry,rz⟩
    · rintro x hx z hz y ⟨i,hi⟩ ⟨j,hj⟩
      exact oddUnique (Finset.mem_filter.mp hx).2.1 (Finset.mem_filter.mp hz).2.1
        i j (hi.symm.trans hj)
  have many (k : ℕ) : 2^k ≤ (S (147^k*m)).card := by
    induction k with
    | zero =>
      simp only [pow_zero,one_mul]
      have mem : m ∈ S m := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega),hm,hu,bm⟩
      exact Finset.card_pos.mpr ⟨m,mem⟩
    | succ k ih =>
      rw [pow_succ,pow_succ' 147 k,mul_assoc 147]
      exact (Nat.mul_le_mul_right 2 ih).trans (grow _)
  obtain ⟨k,t,hk,few⟩ := thin m
  have exp : ∀ k : ℕ, k < 2^k := by
    intro k
    induction k with
    | zero => decide
    | succ j ih => rw [pow_succ]; omega
  have hk' := exp k
  have bound : 147^k*m ≤ 294^k := by
    calc
      _ ≤ 147^k*2^k := Nat.mul_le_mul_left _ (by omega)
      _ = (147*2)^k := (mul_pow 147 2 k).symm
      _ = _ := rfl
  refine (not_lt_of_ge ((many k).trans (Finset.card_le_card ?_))) few
  intro x hx
  obtain ⟨hr,ho,h7,bx⟩ := Finset.mem_filter.mp hx
  have small := Finset.mem_range.mp hr
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),ho,h7,
    fun j _ h => bx ⟨j,h⟩⟩

end OMA.R_arxiv_1807_00908_R3
