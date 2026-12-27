import OMAStatements.S_oeis_a399908

/-!
# A finite-prefix reduction for the first entries of the greedy quasi-barrycade

For a row with first entry f, it suffices to show that the next f-2 labels
are all below f-1. Their order is immaterial. This forces the entire infinite
tail by separation of triangular progressions. The remaining obstruction is
a finite coverage problem in the first f-1 columns of earlier rows.
The printed paper and the OEIS discussion use the one-based row four cutoff
in their numerical observations. The theorem here follows the OEIS statement.

References:
https://oeis.org/A399908
https://arxiv.org/abs/2609.18476
https://github.com/lefttosolve2/open-math-agents/pull/164370

The companion A399907 proof checks the first twelve infinite row profiles.
Desk note 1360652 reports computations for the first 250 rows.
-/

namespace OMA.R_oeis_a399908_R1

open Finset OMA.S_oeis_a399908

theorem triangle_step (j : ℕ) : (j+2).choose 2 = (j+1).choose 2+(j+1) := by
  rw [show j+2=(j+1)+1 by omega,Nat.choose_succ_succ' (j+1) 1,Nat.choose_one_right,Nat.add_comm]

theorem triangle_strict : StrictMono (fun j : ℕ => (j+1).choose 2) := by
  apply strictMono_nat_of_lt_succ
  intro j
  change (j+1).choose 2 < (j+2).choose 2
  rw [triangle_step]
  omega

theorem sum_step (a : ℕ → ℕ → ℕ) (r k : ℕ) :
    partialSum a r (k+1) = partialSum a r k + a r k := sum_range_succ ..

theorem sum_increasing {a : ℕ → ℕ → ℕ} (g : greedy a) (r : ℕ) : StrictMono (partialSum a r) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [sum_step]
  exact Nat.lt_add_of_pos_right (g r k).1.1

theorem injective_row {a : ℕ → ℕ → ℕ} (g : greedy a) (r : ℕ) : Function.Injective (a r) := by
  intro i j e
  rcases lt_trichotomy i j with h|h|h
  · exact ((g r j).1.2.1 i h e).elim
  · exact h
  · exact ((g r i).1.2.1 j h e.symm).elim

theorem first_increasing {a : ℕ → ℕ → ℕ} (g : greedy a) : StrictMono (fun r => a r 0) := by
  intro r s h
  have w := (g s 0).1
  have z : allowed a r 0 (a s 0) := by
    refine ⟨w.1,by simp,?_⟩
    intro t ht j hj
    simpa [partialSum] using w.2.2 t (ht.trans h) j hj
  have diff := w.2.2 r h 1 (by decide)
  simp [partialSum] at diff
  exact lt_of_le_of_ne ((g r 0).2 z) (Ne.symm diff)

theorem zero_row {a : ℕ → ℕ → ℕ} (g : greedy a) (k : ℕ) : a 0 k=k+1 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have ha : allowed a 0 k (k+1) :=
      ⟨by omega,fun j hj => by rw [ih j hj];omega,by simp⟩
    have min := (g 0 k).2 ha
    have good := (g 0 k).1
    by_contra ne
    have pos := good.1
    have old : a 0 k-1 < k := by omega
    have distinct := good.2.1 _ old
    rw [ih _ old] at distinct
    omega

theorem zero_sum {a : ℕ → ℕ → ℕ} (g : greedy a) (k : ℕ) :
    partialSum a 0 k = (k+1).choose 2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sum_step,ih,zero_row g,triangle_step]

theorem sum_interval (n : ℕ) : (∑ x ∈ Icc 1 n,x)=(n+1).choose 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have split : Icc 1 (n+1)=insert (n+1) (Icc 1 n) := by ext x;simp;omega
    rw [split,sum_insert (by simp),ih,triangle_step,Nat.add_comm]

/-- At the cutoff the row is a permutation of an interval with one label deleted. -/
theorem one_hole {a : ℕ → ℕ → ℕ} (g : greedy a) (r K m : ℕ) (mp : 0 < m) (mb : m ≤ K+1)
    (cap : ∀ i < K, a r i ≤ K+1 ∧ a r i ≠ m) :
    (∀ v, (∃ i < K, a r i=v) ↔ 0<v ∧ v ≤ K+1 ∧ v ≠ m) ∧
      partialSum a r K+m=(K+2).choose 2 := by
  classical
  let used := (range K).image (a r)
  have card : used.card=K := by rw [show used=(range K).image (a r) by rfl,
    card_image_of_injective _ (injective_row g r),card_range]
  have mem (v : ℕ) : v∈used ↔ ∃ i < K, a r i=v := by simp [used]
  have omitted : m ∉ used := by
    rintro hm
    obtain ⟨i,hi,e⟩ := (mem _).mp hm
    exact (cap i hi).2 e
  have full : insert m used=Icc 1 (K+1) := by
    apply eq_of_subset_of_card_le
    · intro v hv
      rcases mem_insert.mp hv with same|old
      · subst v;exact mem_Icc.mpr ⟨mp,mb⟩
      · obtain ⟨i,hi,rfl⟩ := (mem _).mp old
        exact mem_Icc.mpr ⟨(g r i).1.1,(cap i hi).1⟩
    · rw [card_insert_of_notMem omitted,card,Nat.card_Icc];omega
  constructor
  · intro v
    rw [←mem]
    constructor
    · intro h
      have both := mem_Icc.mp (full ▸ (mem_insert_of_mem h))
      exact ⟨both.1,both.2,fun e => omitted (e ▸ h)⟩
    · rintro ⟨pos,le,ne⟩
      have included : v∈insert m used := full ▸ mem_Icc.mpr ⟨pos,le⟩
      exact (mem_insert.mp included).resolve_left ne
  · have e := sum_interval (K+1)
    rw [←full,sum_insert omitted] at e
    have h : (∑ x ∈ used,x)=partialSum a r K := sum_image (injective_row g r).injOn
    change m + (∑ x ∈ used, x) = (K+2).choose 2 at e
    omega

/-- A blocked hole becomes permanent once the other partial sums have separated
into translated triangular sequences. -/
theorem tail_lock {a : ℕ → ℕ → ℕ} (g : greedy a) {r K m : ℕ} (rp : 0<r)
    (mp : 0 < m) (mb : m ≤ K+1) (cap : ∀ i < K,a r i ≤ K+1 ∧ a r i ≠ m)
    (previous : ∀ s < r,∀ j, partialSum a s j ≤ (K+2).choose 2 ∨
      ∃ d ≤ K+1, d ≠ m ∧ ∃ t, partialSum a s j+d=(t+1).choose 2) :
    (∀ k ≥ K,a r k=k+2) ∧ (∀ k ≥ K,partialSum a r k+m=(k+2).choose 2) ∧
      (∀ v, (0<v ∧ v ∉ Set.range (a r)) ↔ v=m) := by
  obtain ⟨seen,base⟩ := one_hole g r K m mp mb cap
  have step (k : ℕ) (hk : K ≤ k)
      (sum : partialSum a r k+m=(k+2).choose 2)
      (before : ∀ i < k,K ≤ i → a r i=i+2) : a r k=k+2 := by
    have free : allowed a r k (k+2) := by
      refine ⟨by omega,?_,?_⟩
      · intro i hi
        by_cases old : i < K
        · have := (cap i old).1;omega
        · rw [before i hi (by omega)];omega
      · intro s hs j _ collision
        have sum' : (k+3).choose 2=(k+2).choose 2+(k+2) := triangle_step (k+1)
        rcases previous s hs j with small|⟨d,bd,ne,t,hit⟩
        · have monot := triangle_strict.monotone (show K+1 ≤ k+1 by omega)
          change (K+2).choose 2 ≤ (k+2).choose 2 at monot
          omega
        · have lt : k+1<t := by
            by_contra! e
            have monot := triangle_strict.monotone e
            change (t+1).choose 2 ≤ (k+2).choose 2 at monot
            omega
          have up : t ≤ k+2 := by
            by_contra! e
            have monot := triangle_strict.monotone (show k+3 ≤ t by omega)
            change (k+4).choose 2 ≤ (t+1).choose 2 at monot
            have far : (k+4).choose 2=(k+3).choose 2+(k+3) := triangle_step (k+2)
            omega
          have et : t=k+2 := by omega
          subst t
          change partialSum a s j+d=(k+3).choose 2 at hit
          omega
    have best := (g r k).2 free
    have actual := (g r k).1
    have nohole : a r k ≠ m := by
      intro e
      have avoid := actual.2.2 0 rp (k+1) (by omega)
      rw [zero_sum g,e,sum] at avoid
      contradiction
    have pos := actual.1
    by_contra ne
    by_cases early : a r k ≤ K+1
    · obtain ⟨i,hi,e⟩ := (seen _).mpr ⟨pos,early,nohole⟩
      exact actual.2.1 i (by omega) e
    · have i : a r k-2<k := by omega
      have e := before (a r k-2) i (by omega)
      exact actual.2.1 _ i (by omega)
  have all (k : ℕ) (hk : K ≤ k) :
      partialSum a r k+m=(k+2).choose 2 ∧ ∀ i < k,K ≤ i → a r i=i+2 := by
    induction k,hk using Nat.le_induction with
    | base => exact ⟨base,fun i hi h => by omega⟩
    | succ k hk ih =>
      have e := step k hk ih.1 ih.2
      refine ⟨?_,?_⟩
      · rw [sum_step,e]
        change partialSum a r k+(k+2)+m=(k+3).choose 2
        have eq : (k+3).choose 2=(k+2).choose 2+(k+2) := triangle_step (k+1)
        have := ih.1
        omega
      · intro i hi above
        rcases lt_or_eq_of_le (show i ≤ k by omega) with less|rfl
        · exact ih.2 i less above
        · exact e
  have tail (k : ℕ) (hk : K ≤ k) : a r k=k+2 := step k hk (all k hk).1 (all k hk).2
  refine ⟨tail,fun k hk => (all k hk).1,?_⟩
  intro v
  constructor
  · rintro ⟨pos,miss⟩
    by_contra ne
    by_cases early : v ≤ K+1
    · obtain ⟨i,_,e⟩ := (seen v).mpr ⟨pos,early,ne⟩
      exact miss ⟨i,e⟩
    · exact miss ⟨v-2,by rw [tail _ (by omega)];omega⟩
  · rintro rfl
    refine ⟨mp,?_⟩
    rintro ⟨i,e⟩
    by_cases hi : i < K
    · exact (cap i hi).2 e
    · rw [tail i (by omega)] at e;omega

/-- A certificate for row r only has to inspect the entries after the first f
up to position f-1. The earlier rows supply separated triangular progressions. -/
theorem range_from_prefix {a : ℕ → ℕ → ℕ} (g : greedy a) (R : ℕ)
    (small : a 1 0=2 ∧ a 2 0=4 ∧ a 2 1=3 ∧ a 2 2=1)
    (short : ∀ r, 3 ≤ r → r ≤ R → ∀ i, 0 < i → i+1 < a r 0 → a r i+1 < a r 0) :
    ∀ r, 0 < r → r ≤ R →
      let m := if r=2 then 2 else a r 0-1
      (∀ k ≥ a r 0-1, a r k=k+2) ∧
      (∀ k ≥ a r 0-1, partialSum a r k+m=(k+2).choose 2) ∧
      (∀ v, (0 < v ∧ v ∉ Set.range (a r)) ↔ v=m) := by
  obtain ⟨f1,f2,e21,e22⟩ := small
  let m (r : ℕ) := if r=2 then 2 else a r 0-1
  have first := first_increasing g
  have lower (r : ℕ) : r+1 ≤ a r 0 := by
    induction r with
    | zero => exact (g 0 0).1.1
    | succ r ih => have h := first (show r < r+1 by omega);change a r 0 < a (r+1) 0 at h;omega
  have value (r : ℕ) (hr : 0 < r) : 0 < m r ∧ m r ≤ a r 0 := by
    have lo := lower r
    simp only [m]
    split <;> omega
  have increasing (s r : ℕ) (hs : 0 < s) (lt : s < r) : m s < m r := by
    have h : a s 0 < a r 0 := first lt
    have l := lower r
    by_cases rr : r=2
    · have ss : s=1 := by omega
      rw [ss,rr];norm_num [m,f1]
    by_cases ss : s=2
    · simp [m,ss,rr];omega
    · simp only [m,if_neg ss,if_neg rr];omega
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro rp rr
    have lib := value r rp
    have size := lower r
    have block : ∀ i < a r 0-1, a r i ≤ a r 0-1+1 ∧ a r i ≠ m r := by
      intro i hi
      by_cases one : r=1
      · subst r
        have : i=0 := by omega
        subst i;simp [m,f1]
      by_cases two : r=2
      · subst r
        have cases : i=0 ∨ i=1 ∨ i=2 := by omega
        rcases cases with rfl|rfl|rfl <;> simp [m,f2,e21,e22]
      by_cases zero : i=0
      · subst i;simp only [m,if_neg two];omega
      · have h := short r (by omega) rr i (by omega) (by omega)
        simp only [m,if_neg two];omega
    apply tail_lock g rp lib.1 (by omega) block
    intro s hs j
    by_cases zero : s=0
    · subst s
      exact Or.inr ⟨0,by omega,by omega,j,by simp [zero_sum g]⟩
    obtain ⟨_,total,_⟩ := ih s hs (by omega) (by omega)
    change ∀ k ≥ a s 0-1, partialSum a s k+m s=(k+2).choose 2 at total
    have lt := increasing s r (by omega) hs
    by_cases late : a s 0-1 ≤ j
    · exact Or.inr ⟨m s,by omega,by omega,j+1,total _ late⟩
    · left
      have h := (sum_increasing g s).monotone (show j ≤ a s 0-1 by omega)
      have t := total (a s 0-1) le_rfl
      have less : a s 0 < a r 0 := first hs
      have b := triangle_strict.monotone (show a s 0-1+1 ≤ a r 0-1+1 by omega)
      change (a s 0-1+2).choose 2 ≤ (a r 0-1+2).choose 2 at b
      omega

/-- Under the proposed finite prefix pattern every smaller available candidate
also has a sum below T_f, so only f-1 entries from each older row can block it. -/
theorem candidate_sum {a : ℕ → ℕ → ℕ} (g : greedy a)
    {r k v : ℕ} (kp : 0 < k) (kr : k+1 < a r 0)
    (old : ∀ i, 0 < i → i < k → a r i+1 < a r 0)
    (pos : 0 < v) (small : v+1 < a r 0) (fresh : ∀ i < k, a r i ≠ v)
    : partialSum a r k+v+(a r 0-1) ≤ (a r 0+1).choose 2 ∧
      (k+2=a r 0 → partialSum a r k+v+(a r 0-1)=(a r 0+1).choose 2) := by
  classical
  let f := a r 0
  let used := (range k).image (a r)
  let m := f-1
  have fp : 2 ≤ f := by dsimp [f];omega
  have room (i : ℕ) (hi : i < k) : a r i ≤ f ∧ a r i ≠ m := by
    by_cases z : i=0
    · subst i;dsimp [f,m];omega
    · have h := old i (by omega) hi;dsimp [f,m] at *;omega
  have vm : v ≠ m := by dsimp [m,f];omega
  have vn : v ∉ used := by
    intro h
    obtain ⟨i,hi,e⟩ := mem_image.mp h
    exact fresh i (mem_range.mp hi) e
  have mn : m ∉ insert v used := by
    intro h
    rcases mem_insert.mp h with e|h
    · exact vm e.symm
    · obtain ⟨i,hi,e⟩ := mem_image.mp h
      exact (room i (mem_range.mp hi)).2 e
  have sub : insert m (insert v used) ⊆ Icc 1 f := by
    intro x hx
    rcases mem_insert.mp hx with h|h
    · subst x;apply mem_Icc.mpr;dsimp [m];omega
    rcases mem_insert.mp h with h|h
    · subst x;exact mem_Icc.mpr ⟨pos,by dsimp [f];omega⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact mem_Icc.mpr ⟨(g r i).1.1,(room i (mem_range.mp hi)).1⟩
  have bound := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) sub
  rw [sum_insert mn,sum_insert vn,sum_interval] at bound
  have u : (∑ x ∈ used,x)=partialSum a r k := sum_image (injective_row g r).injOn
  rw [u] at bound
  change partialSum a r k+v+m ≤ (f+1).choose 2 ∧
    (k+2=f → partialSum a r k+v+m=(f+1).choose 2)
  constructor
  · omega
  · intro size
    have card : used.card=k := by
      simp only [used,card_image_of_injective _ (injective_row g r),card_range]
    have total := eq_of_subset_of_card_le sub (by
      rw [card_insert_of_notMem mn,card_insert_of_notMem vn,card,Nat.card_Icc];omega)
    have eq := sum_interval f
    rw [←total,sum_insert mn,sum_insert vn,u] at eq
    omega

theorem finite_eligible {a : ℕ → ℕ → ℕ} (g : greedy a)
    (floors : ∀ s j, (j+1).choose 2 ≤ partialSum a s j)
    {r k v : ℕ} (kp : 0 < k) (kr : k+1 < a r 0)
    (old : ∀ i, 0 < i → i < k → a r i+1 < a r 0)
    (pos : 0 < v) (small : v+1 < a r 0) (fresh : ∀ i < k, a r i ≠ v)
    (clear : ∀ s < r, ∀ j, 0 < j → j < a r 0 → partialSum a r k+v ≠ partialSum a s j) :
    allowed a r k v := by
  let f := a r 0
  have bound := (candidate_sum g kp kr old pos small fresh).1
  have under : partialSum a r k+v < (f+1).choose 2 := by dsimp [f];omega
  refine ⟨pos,fresh,?_⟩
  intro s hs j jp collision
  by_cases h : j < f
  · exact clear s hs j jp h collision
  · have high := triangle_strict.monotone (show f ≤ j by omega)
    change (f+1).choose 2 ≤ (j+1).choose 2 at high
    have := floors s j
    omega

/-- On the last step there is only one unused low label. Its new sum is one
above T_(f-1), strictly between two consecutive levels even after adding any
previous offset. This move can never be the first failure. -/
theorem last_move {a : ℕ → ℕ → ℕ} (g : greedy a) {r k : ℕ} (hr : 3 ≤ r)
    (profiles : ∀ s < r, 0 < s → ∀ j, a s 0-1 ≤ j → j < a r 0 →
      partialSum a s j+(if s=2 then 2 else a s 0-1)=(j+2).choose 2)
    (kp : 0 < k) (last : k+2=a r 0)
    (old : ∀ i, 0 < i → i < k → a r i+1 < a r 0) :
    ∃ v, 0 < v ∧ v+1 < a r 0 ∧ (∀ i < k, a r i ≠ v) ∧
      ∀ s < r, ∀ j, 0 < j → j < a r 0 → partialSum a r k+v ≠ partialSum a s j := by
  classical
  let f := a r 0
  let used := (range k).image (a r)
  have sz : used.card=k := by simp only [used,card_image_of_injective _ (injective_row g r),card_range]
  have first : f ∈ used := mem_image.mpr ⟨0,mem_range.mpr kp,rfl⟩
  have room : ¬ Icc 1 k ⊆ used := by
    intro h
    have incl : insert f (Icc 1 k) ⊆ used := insert_subset first h
    have no : f ∉ Icc 1 k := by simp [f];omega
    have le := card_le_card incl
    rw [card_insert_of_notMem no,sz,Nat.card_Icc] at le
    omega
  obtain ⟨v,inRange,newv⟩ := Finset.not_subset.mp room
  obtain ⟨vp,ub⟩ := mem_Icc.mp inRange
  have size : v+1 < a r 0 := by omega
  have fresh (i : ℕ) (hi : i < k) (e : a r i=v) : False := newv (mem_image.mpr ⟨i,mem_range.mpr hi,e⟩)
  refine ⟨v,vp,size,fresh,?_⟩
  have endsum := (candidate_sum g kp (by omega) old vp size fresh).2 last
  rw [←last] at endsum
  have tr : (k+3).choose 2=(k+2).choose 2+(k+2) := triangle_step (k+1)
  change partialSum a r k+v+(k+2-1)=(k+3).choose 2 at endsum
  have landing : partialSum a r k+v=(k+2).choose 2+1 := by omega
  intro s hs j jp jf e
  have lt : a s 0 < a r 0 := first_increasing g hs
  have interior (d : ℕ) (bd : d ≤ k) (t : ℕ) (eq : partialSum a s j+d=(t+1).choose 2) : False := by
    by_cases low : t ≤ k+1
    · have le := triangle_strict.monotone low
      change (t+1).choose 2 ≤ (k+2).choose 2 at le
      omega
    · have le := triangle_strict.monotone (show k+2 ≤ t by omega)
      change (k+3).choose 2 ≤ (t+1).choose 2 at le
      omega
  by_cases zero : s=0
  · subst s;exact interior 0 (by omega) j (by simp [zero_sum g])
  let d := if s=2 then 2 else a s 0-1
  have rk : 2 ≤ k := by
    by_contra! small
    have low : a 2 0 < a r 0 := first_increasing g (by omega)
    have mid : a 1 0 < a 2 0 := first_increasing g (by decide)
    have begin' : a 0 0 < a 1 0 := first_increasing g (by decide)
    have one := (g 0 0).1.1;omega
  have bd : d ≤ k := by dsimp [d];split <;> omega
  by_cases late : a s 0-1 ≤ j
  · exact interior d bd (j+1) (profiles s hs (by omega) j late jf)
  · have tot := profiles s hs (by omega) (a s 0-1) le_rfl (by omega)
    have before := (sum_increasing g s).monotone (show j ≤ a s 0-1 by omega)
    have le := triangle_strict.monotone (show a s 0-1+1 ≤ k+1 by omega)
    change (a s 0-1+2).choose 2 ≤ (k+2).choose 2 at le
    omega

/-- Existence with explicit size bounds for all columns and for the first entry. -/
def H1 : Prop := ∃ a : ℕ → ℕ → ℕ, greedy a ∧
  (∀ r k, a r k ≤ k+min (4^(r+1)) (r*((2*k).sqrt+2*r+2)+1)) ∧ (∀ r, 2 ≤ r → a r 0 ≤ r*(2*r-2)+1) ∧
  ∀ r k, (k+1).choose 2 ≤ partialSum a r k

/-- The exceptional initial rows and the finite prefixes of the next rows. -/
def H2 : Prop := ∀ a : ℕ → ℕ → ℕ, greedy a →
  (a 1 0=2 ∧ a 2 0=4 ∧ a 2 1=3 ∧ a 2 2=1) ∧
  ∀ r, 3 ≤ r → r < 32 → ∀ k, 0 < k → k+1 < a r 0 → a r k+1 < a r 0

/-- The unresolved finite obstruction. In a row starting at f, find an unused
label through f-2 outside the translated earlier prefix sums. In the conclusion
both column indices are below f, which is at most 2r(r-1)+1. -/
def H3 : Prop := ∀ a : ℕ → ℕ → ℕ, greedy a → (∀ s j, a s j ≤ j+min (4^(s+1)) (s*((2*j).sqrt+2*s+2)+1)) →
  ∀ r, 32 ≤ r → a r 0 ≤ r*(2*r-2)+1 →
  (∀ s < r, 0 < s → ∀ j, a s 0-1 ≤ j → j < a r 0 →
    partialSum a s j+(if s=2 then 2 else a s 0-1)=(j+2).choose 2) →
  ∀ k, 0 < k → k+2 < a r 0 → (∀ i, 0 < i → i < k → a r i+1 < a r 0) →
  ∃ v, 0 < v ∧ v+1 < a r 0 ∧ (∀ i < k, a r i ≠ v) ∧
    ∀ s < r, ∀ j, 0 < j → j < a r 0 → partialSum a r k+v ≠ partialSum a s j

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a399908.main := by
  rintro ⟨a,g,columns,first,floors⟩ low high
  obtain ⟨start,finite⟩ := low a g
  have short (r : ℕ) : 3 ≤ r → ∀ i, 0 < i → i+1 < a r 0 → a r i+1 < a r 0 := by
    induction r using Nat.strong_induction_on with
    | h r earlier =>
      intro hr
      by_cases small : r < 32
      · exact finite r hr small
      have prev (s : ℕ) (hs : s < r) (pos : 0 < s) (j : ℕ) (hj : a s 0-1 ≤ j) (_ : j < a r 0) :
          partialSum a s j+(if s=2 then 2 else a s 0-1)=(j+2).choose 2 :=
        (range_from_prefix g s start (fun t t3 ts => earlier t (by omega) t3) s pos le_rfl).2.1 j hj
      intro k
      induction k using Nat.strong_induction_on with
      | h k within =>
        intro pos limit
        have old (i : ℕ) (ip : 0 < i) (lt : i < k) : a r i+1 < a r 0 :=
          within i lt ip (by omega)
        have existsMove : ∃ v, 0 < v ∧ v+1 < a r 0 ∧ (∀ i < k, a r i ≠ v) ∧
            ∀ s < r, ∀ j, 0 < j → j < a r 0 → partialSum a r k+v ≠ partialSum a s j := by
          by_cases finalColumn : k+2=a r 0
          · exact last_move g hr prev pos finalColumn old
          · exact high a g columns r (by omega) (first r (by omega)) prev k pos (by omega) old
        obtain ⟨v,vp,less,fresh,clear⟩ := existsMove
        have le := (g r k).2 (finite_eligible g floors pos limit old vp less fresh clear)
        omega
  refine ⟨a,g,?_⟩
  intro r hr
  have all := range_from_prefix g r start (fun s hs _ => short s hs) r (by omega) le_rfl
  have holes := all.2.2
  simp only [if_neg (show r ≠ 2 by omega)] at holes
  have firstpos := (g r 0).1.1
  exact ⟨a r 0-1,⟨(holes _).mpr rfl,fun v h => le_of_eq ((holes v).mp h).symm⟩,by omega⟩

end OMA.R_oeis_a399908_R1
