import OMAStatements.S_mse_1022617

-- Credit: @vavo
-- A different route from R1. We prove the existence of arbitrarily late positive
-- entries in every difference row directly by counting, without prime tuples.
-- This leaves a bound one column farther right and a single forbidden transition.
namespace OMA.R_mse_1022617_R2
open OMA.S_mse_1022617
open Finset

-- After skipping columns 0 and 1, the first positive entry is at most four.
def H1 : Prop := ∀ r j : ℕ, 1 < j →
    (∀ k, 1 < k → k < j → (row (r+1) k).getD 0 = 0) → (row (r+1) j).getD 0 ≤ 4

-- Column 1 never jumps from zero to four.
def H2 : Prop := ∀ r : ℕ, row (r+1) 1 = some 0 → row (r+2) 1 ≠ some 4

lemma advance (r : ℕ) : row (r+1) = nextRow (row r) := by
  rw [row,Function.iterate_succ_apply',row]

section
variable {a : ℕ → Option ℕ} {i j v w : ℕ}

lemma pick (p : a i = some v) (q : a j = some w) (b : i < j) (u : v ≤ w)
    (gap : ∀ k, i < k → k < j → ∃ z, a k = some z ∧ z < v) :
    nextRow a i = some (w-v) := by
  classical
  have e : ∃ k, i < k ∧ ∃ z, a k = some z ∧ v ≤ z := ⟨j,b,w,q,u⟩
  have ub := Nat.find_min' e (m:=j) ⟨b,w,q,u⟩
  obtain ⟨h,z,hz,uz⟩ := Nat.find_spec e
  have t : Nat.find e = j := by
    by_contra n
    obtain ⟨z',e',lt⟩ := gap _ h (by omega)
    rw [hz] at e'
    have := Option.some.inj e'
    omega
  unfold nextRow
  rw [p]
  simp only [dif_pos e,t,q,Option.map_some]
end

-- Charge a large output at a small input to the next large entry (or the end)
-- and the input value. Equal charges contradict the first qualifying index.
section
open scoped Classical
variable {a : ℕ → Option ℕ} {i T U N : ℕ}

lemma witness (h : T < (nextRow a i).getD 0) :
    ∃ j, i < j ∧ T < (a j).getD 0 ∧ ∀ k, i < k → k < j →
      a k ≠ none → (a k).getD 0 < (a i).getD 0 := by
  unfold nextRow at h
  cases e : a i with
  | none => simp [e] at h
  | some v =>
    rw [e] at h
    dsimp only at h
    split at h
    next q =>
      obtain ⟨l,w,b,u⟩ := Nat.find_spec q
      refine ⟨Nat.find q,l,?_,?_⟩
      · simp [b] at h ⊢
        omega
      · intro k lk uk nk
        cases f : a k with
        | none => contradiction
        | some x =>
          have n := Nat.find_min q uk
          have : x < v := by
            by_contra! ge
            exact n ⟨lk,x,f,ge⟩
          simpa [f,e]
    next => simp at h

lemma present (h : T < (nextRow a i).getD 0) : a i ≠ none := by
  intro e
  simp [nextRow,e] at h

theorem budget (a : ℕ → Option ℕ) (N U T : ℕ) :
    (((range N).filter (fun idx => T < (nextRow a idx).getD 0))).card ≤
      (((range N).filter (fun idx => U < (a idx).getD 0))).card + ((((range N).filter (fun idx => T < (a idx).getD 0))).card+1)*(U+1) := by
  let D := (((range N).filter (fun idx => T < (nextRow a idx).getD 0))) \ ((range N).filter (fun idx => U < (a idx).getD 0))
  let S := insert N (((range N).filter (fun idx => T < (a idx).getD 0)))
  let f (i : ℕ) := (sInf {j | i < j ∧ j ∈ S}, (a i).getD 0)
  have prop (i) (hi : i ∈ D) : i < N ∧ T < (nextRow a i).getD 0 ∧ (a i).getD 0 ≤ U ∧
      i < (f i).1 ∧ (f i).1 ∈ S := by
    obtain ⟨v,u⟩ := mem_sdiff.mp hi
    obtain ⟨q,h⟩ := mem_filter.mp v
    have ni := mem_range.mp q
    have ex : {j | i < j ∧ j ∈ S}.Nonempty := ⟨N,ni,mem_insert_self ..⟩
    exact ⟨ni,h,le_of_not_gt (fun gt => u (mem_filter.mpr ⟨q,gt⟩)),Nat.sInf_mem ex⟩
  have sub : D.image f ⊆ S ×ˢ range (U+1) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨_,_,b,_,u⟩ := prop i hi
    exact mem_product.mpr ⟨u,mem_range.mpr (Nat.lt_succ_of_le b)⟩
  have clash (i k) (hi : i ∈ D) (hk : k ∈ D) (lt : i < k) (eq : f i = f k) : False := by
    obtain ⟨_,h,_,_,_⟩ := prop i hi
    obtain ⟨kn,hk',_,kl,_⟩ := prop k hk
    obtain ⟨j,l,g,u⟩ := witness h
    have upper : k < j := by
      by_cases b : j < N
      · have mem : j ∈ {z | i < z ∧ z∈S} :=
          ⟨l,mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr b,g⟩)⟩
        rw [← eq] at kl
        exact kl.trans_le (Nat.sInf_le mem)
      · omega
    exact (u k lt upper (present hk')).ne (congrArg Prod.snd eq.symm)
  have inj : Set.InjOn f D := by
    intro i hi k hk eq
    rcases lt_trichotomy i k with h|h|h
    · exact (clash i k hi hk h eq).elim
    · exact h
    · exact (clash k i hk hi h eq.symm).elim
  have c := card_le_card sub
  rw [card_image_of_injOn inj,card_product,card_range] at c
  have u : S.card ≤ (((range N).filter (fun idx => T < (a idx).getD 0))).card+1 := card_insert_le ..
  have w := c.trans (Nat.mul_le_mul_right _ u)
  have b := card_le_card (show ((range N).filter (fun idx => T < (nextRow a idx).getD 0)) ⊆ D ∪ ((range N).filter (fun idx => U < (a idx).getD 0)) from by
    intro i hi
    by_cases h : i ∈ ((range N).filter (fun idx => U < (a idx).getD 0))
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩))
  exact b.trans ((card_union_le ..).trans ((Nat.add_le_add_right w _).trans (Nat.add_comm ..).le))
end

-- Iterate the counting inequality at two different thresholds. The base case
-- uses the telescoping sum of the first N prime gaps.
lemma first_value (i : ℕ) :
    (row 1 i).getD 0 = Nat.nth Nat.Prime (i+1) - Nat.nth Nat.Prime i := by
  rw [advance 0]
  have h := (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (Nat.lt_succ_self i)
  have e (j : ℕ) : row 0 j = some (Nat.nth Nat.Prime j) := rfl
  rw [pick (e i) (e (i+1)) (by omega) h.le (by intros;omega)]
  rfl

lemma count_base (N T : ℕ) :
    (((range N).filter (fun idx => T < (row 1 idx).getD 0))).card*T ≤ Nat.nth Nat.Prime N := by
  have h : (∑ i ∈ range N, (row 1 i).getD 0) + Nat.nth Nat.Prime 0 = Nat.nth Nat.Prime N := by
    induction N with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,first_value]
      have : Nat.nth Nat.Prime n < Nat.nth Nat.Prime (n+1) := (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (Nat.lt_succ_self n)
      omega
  calc
    _ = ∑ _i ∈ ((range N).filter (fun idx => T < (row 1 idx).getD 0)), T := by simp
    _ ≤ ∑ i ∈ ((range N).filter (fun idx => T < (row 1 idx).getD 0)), (row 1 i).getD 0 :=
      sum_le_sum (fun i hi => (mem_filter.mp hi).2.le)
    _ ≤ ∑ i ∈ range N, (row 1 i).getD 0 := sum_le_sum_of_subset (filter_subset ..)
    _ ≤ _ := by omega

theorem sparse (r k : ℕ) : ∃ d : ℕ, ∀ M N : ℕ, 3 ≤ M → M^d ≤ N →
    Nat.nth Nat.Prime N ≤ M*N →
    ((((range N).filter (fun idx => (M^d) < (row (r+1) idx).getD 0))).card+1)*M^k ≤ N := by
  induction r generalizing k with
  | zero =>
    refine ⟨k+2,?_⟩
    intro M N m n p
    have u := (count_base N (M^(k+2))).trans p
    apply Nat.le_of_mul_le_mul_right _ (show 0 < M^2 by positivity)
    rw [Nat.mul_assoc, ← pow_add,Nat.add_mul,one_mul]
    have v : M*N+N ≤ N*M^2 := by nlinarith [Nat.mul_le_mul_left N (show M+1 ≤ M^2 by nlinarith)]
    exact (Nat.add_le_add u n).trans v
  | succ r ih =>
    obtain ⟨u,low⟩ := ih (k+1)
    obtain ⟨d,top⟩ := ih (k+u+1)
    refine ⟨max u d,?_⟩
    intro M N m n p
    have lo := low M N m ((Nat.pow_le_pow_right (by omega) (le_max_left u d)).trans n) p
    have hi := top M N m ((Nat.pow_le_pow_right (by omega) (le_max_right u d)).trans n) p
    have b := budget (row (r+1)) N (M^u) (M^(max u d))
    have sub : ((range N).filter (fun idx => (M^(max u d)) < (row (r+1) idx).getD 0)) ⊆ ((range N).filter (fun idx => (M^d) < (row (r+1) idx).getD 0)) :=
      fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1, lt_of_le_of_lt (Nat.pow_le_pow_right (show 0 < M by omega) (le_max_right u d)) (mem_filter.mp h).2⟩
    have pp : 0 < M^u := by positivity
    have v := Nat.mul_le_mul (Nat.add_le_add_right (card_le_card sub) 1)
      (show M^u+1 ≤ 2*M^u by omega)
    rw [advance (r+1)]
    apply Nat.le_of_mul_le_mul_right _ (show 0 < M by omega)
    rw [Nat.mul_assoc,←pow_succ]
    have upper := Nat.mul_le_mul_right (M^(k+1)) (Nat.add_le_add_right
      (b.trans (Nat.add_le_add_left v _)) 1)
    refine upper.trans ?_
    rw [pow_add M (k+u),pow_add M k u] at hi
    rw [pow_succ] at lo ⊢
    nlinarith only [lo,hi,Nat.mul_le_mul_left N m]

-- Chebyshev supplies scales on which the sparse bound beats linear growth.
lemma power_bound (e n : ℕ) (hn : 1 ≤ n) (big : (n+1)*(e+1) < 2^e) :
    Nat.nth Nat.Prime n ≤ 2^e := by
  by_contra! lt
  have pc : Nat.primeCounting (2^e) ≤ n :=
    (Nat.monotone_primeCounting' (show 2^e+1 ≤ Nat.nth Nat.Prime n from lt)).trans
      (Nat.primeCounting'_nth_eq n).le
  have h := (Chebyshev.psi_ge (2^e)).trans (Chebyshev.psi_le_primeCounting_mul_log (2^e))
  have t := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have logub : Real.log ((↑((2:ℕ)^e) : ℝ)+1) ≤ (↑(e+1:ℕ) : ℝ)*Real.log 2 := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast (show 2^e+1 ≤ (2:ℕ)^(e+1) by
      have v : 0 < (2:ℕ)^e := by positivity
      rw [pow_succ];omega)
  have up : (↑(Nat.primeCounting (2^e)) : ℝ)*Real.log (↑((2:ℕ)^e)) ≤
      n*((↑(e+1:ℕ) : ℝ)*Real.log 2) := by
    apply mul_le_mul (by exact_mod_cast pc) _ (Real.log_nonneg (by exact_mod_cast Nat.one_le_two_pow)) (by positivity)
    exact (Real.log_le_log (by positivity) (by linarith)).trans logub
  have v : ((↑n+1)*↑(e+1:ℕ) : ℝ) < (↑((2:ℕ)^e) : ℝ) := by exact_mod_cast big
  nlinarith only [h,up,logub,mul_lt_mul_of_pos_right v t]

lemma sq_pow (m : ℕ) (l : 4 ≤ m) : m*m ≤ 2^m := by
  induction m, l using Nat.le_induction with
  | base => decide
  | succ m lo ih => rw [pow_succ];nlinarith

lemma scale (d B : ℕ) : ∃ M N : ℕ, 3 ≤ M ∧ 2*M^d+B+B < N ∧
    Nat.nth Nat.Prime N ≤ M*N := by
  let m := 4*(d+B+4)
  let M := 2^m
  let N := M^(d+1)
  let e := m*(d+2)
  have big : 2*(e+1) < M ∧ 2*B+3 < M := by
    have h : m*m ≤ M := sq_pow m (by unfold m;omega)
    unfold e
    have eq : m = 4*(d+B+4) := rfl
    constructor <;> nlinarith
  have mp : 3 ≤ M := by omega
  have hp : 0 < M^d := by positivity
  have np : 0 < N := by unfold N;positivity
  have ident : M*N = 2^e := by
    unfold N M e
    rw [pow_mul 2 m (d+2),pow_succ (2^m) (d+1),Nat.mul_comm]
  refine ⟨M,N,mp,?_,?_⟩
  · unfold N
    rw [pow_succ]
    nlinarith [big.2]
  · rw [ident]
    apply power_bound e _ np
    rw [← ident]
    nlinarith [Nat.mul_lt_mul_of_pos_right big.1 np]

theorem slow (r B : ℕ) :
    ∃ i, B < i ∧ (row (r+1) i).getD 0 + B < i := by
  obtain ⟨d,h⟩ := sparse r 1
  obtain ⟨M,N,m,b,p⟩ := scale d B
  have count := h M N m (by omega) p
  rw [pow_one] at count
  by_contra! l
  have sub : Ico (M^d+B+1) N ⊆ ((range N).filter (fun idx => (M^d) < (row (r+1) idx).getD 0)) := by
    intro i hi
    obtain ⟨u,v⟩ := mem_Ico.mp hi
    have := l i (by omega)
    exact mem_filter.mpr ⟨mem_range.mpr v,by omega⟩
  have ub := card_le_card sub
  rw [Nat.card_Ico] at ub
  have := Nat.mul_le_mul_left ((((range N).filter (fun idx => (M^d) < (row (r+1) idx).getD 0))).card+1) m
  omega

-- Two missing outputs above a cutoff would force a strict descent of inputs
-- if the first input were minimal among all such failures.
section
variable {a : ℕ → Option ℕ} {i j c : ℕ}

lemma next_exists (hi : a i ≠ none) (hj : a j ≠ none) (lt : i < j)
    (le : (a i).getD 0 ≤ (a j).getD 0) : nextRow a i ≠ none := by
  classical
  cases e : a i with
  | none => contradiction
  | some x =>
    cases f : a j with
    | none => contradiction
    | some y =>
      have ex : ∃ k, i < k ∧ ∃ w, a k = some w ∧ x ≤ w :=
        ⟨j,lt,y,f,by simpa [e,f] using le⟩
      obtain ⟨_,v,hv,_⟩ := Nat.find_spec ex
      unfold nextRow
      rw [e]
      simp only [dif_pos ex,hv,Option.map_some,ne_eq,reduceCtorEq,not_false_eq_true]

theorem full (r : ℕ) : ∃ N, ∀ i ≥ N, row r i ≠ none := by
  induction r with
  | zero => exact ⟨0,fun i _ => by simp [row]⟩
  | succ r ih =>
    obtain ⟨N,s⟩ := ih
    rw [advance]
    by_contra! f
    let P := fun x => ∃ i ≥ N, nextRow (row r) i = none ∧ (row r i).getD 0 = x
    classical
    obtain ⟨i,hi,e⟩ := f N
    have ex : ∃ x, P x := ⟨_,i,hi,e,rfl⟩
    obtain ⟨k,hk,b,h⟩ := Nat.find_spec ex
    obtain ⟨j,hj,v⟩ := f (k+1)
    have nj : N ≤ j := by omega
    apply next_exists (s k hk) (s j nj) (by omega) _ b
    rw [h]
    exact Nat.find_min' ex ⟨j,nj,v,rfl⟩

lemma source (e : nextRow a i = some c) :
    ∃ j, i < j ∧ (a j).getD 0 = (a i).getD 0+c ∧ ∀ k, i < k → k < j → a k ≠ none → (a k).getD 0 < (a i).getD 0 := by
  classical
  unfold nextRow at e
  cases h : a i with
  | none => simp [h] at e
  | some x =>
    rw [h] at e
    dsimp only at e
    split at e
    next q =>
      obtain ⟨l,w,b,u⟩ := Nat.find_spec q
      refine ⟨Nat.find q,l,?_,?_⟩
      · simp [b] at e
        simp only [b,Option.getD_some]
        omega
      · intro k lk uk nk
        cases f : a k with
        | none => contradiction
        | some y =>
          have n := Nat.find_min q uk
          have : y < x := by
            by_contra! ge
            exact n ⟨lk,y,f,ge⟩
          simpa [f,h]
    next => contradiction
end

-- A constant positive output tail forces linear growth in the preceding row.
-- A zero tail forces the preceding row to be eventually constant.
section
variable {a : ℕ → Option ℕ} {N c : ℕ}

theorem slopes (all : ∀ i ≥ N, a i ≠ none)
    (out : ∀ i ≥ N, nextRow a i = some c) (i : ℕ) (hi : N ≤ i) :
    (a (i+1)).getD 0 ≤ (a i).getD 0+c ∧ (0 < c → (a (i+1)).getD 0 = (a i).getD 0+c) := by
  obtain ⟨j,hj,e,low⟩ := source (out i hi)
  rcases eq_or_lt_of_le (show i+1 ≤ j from hj) with h|h
  · rw [h];exact ⟨e.le,fun _ => e⟩
  have bd := low (i+1) (by omega) h (all _ (by omega))
  refine ⟨by omega,?_⟩
  intro pos
  have t := low (j-1) (by omega) (by omega) (all _ (by omega))
  obtain ⟨k,lk,eq,u⟩ := source (out (j-1) (by omega))
  rcases eq_or_lt_of_le (show j ≤ k by omega) with hk|hk
  · rw [← hk] at eq;omega
  · have := u j (by omega) hk (all _ (by omega))
    omega

theorem backwards (s : ∃ N, ∀ i ≥ N, a i ≠ none) (out : ∃ N, ∀ i ≥ N, nextRow a i = some 0) :
    ∃ c N, ∀ i ≥ N, a i = some c := by
  classical
  obtain ⟨A,h⟩ := s
  obtain ⟨B,b⟩ := out
  let N := max A B
  have l : A ≤ N := le_max_left ..
  have u : B ≤ N := le_max_right ..
  have mono : ∀ i ≥ N, (a (i+1)).getD 0 ≤ (a i).getD 0 :=
    fun i hi => (slopes (N:=N) (fun j hj => h j (l.trans hj)) (fun j hj => b j (u.trans hj)) i hi).1
  have e : ∃ c, ∃ i ≥ N, (a i).getD 0 = c := ⟨_,N,le_rfl,rfl⟩
  obtain ⟨i,hi,v⟩ := Nat.find_spec e
  refine ⟨Nat.find e,i,?_⟩
  intro j hj
  have le : (a j).getD 0 ≤ Nat.find e := by
    induction j, hj using Nat.le_induction with
    | base => exact v.le
    | succ j hj ih => exact (mono j (hi.trans hj)).trans ih
  have eq := le.antisymm (Nat.find_min' e ⟨j,hi.trans hj,rfl⟩)
  cases w : a j with
  | none => exact (h j (l.trans (hi.trans hj)) w).elim
  | some x => rw [w,Option.getD_some] at eq;exact congrArg some eq

theorem no_constant (r : ℕ) (out : ∀ i ≥ N, row (r+2) i = some c) : c = 0 := by
  by_contra! ne
  obtain ⟨B,h⟩ := full (r+1)
  let K := max B N
  have b : B ≤ K := le_max_left ..
  have n : N ≤ K := le_max_right ..
  rw [advance (r+1)] at out
  have grow : ∀ i ≥ K, i ≤ (row (r+1) i).getD 0 + K := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => omega
    | succ i hi ih =>
      have u := (slopes (N:=K) (fun j hj => h j (b.trans hj))
        (fun j hj => out j (n.trans hj)) i hi).2 (Nat.pos_of_ne_zero ne)
      omega
  obtain ⟨i,hi,l⟩ := slow r K
  exact (grow i hi.le).not_gt l
end

lemma gap_varies (c N : ℕ) (h : ∀ i ≥ N, row 1 i = some c) : False := by
  have affine (k : ℕ) : Nat.nth Nat.Prime (N+k) = Nat.nth Nat.Prime N + k*c := by
    induction k with
    | zero => simp
    | succ k ih =>
      have eq := first_value (N+k)
      rw [h _ (by omega),Option.getD_some] at eq
      have l : Nat.nth Nat.Prime (N+k) < Nat.nth Nat.Prime (N+k+1) :=
        Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
      rw [← Nat.add_assoc,Nat.succ_mul]
      omega
  let p := Nat.nth Nat.Prime N
  have pp : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime N
  have qq : (Nat.nth Nat.Prime (N+p)).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have dv : p ∣ Nat.nth Nat.Prime (N+p) := by
    rw [affine]
    exact dvd_add dvd_rfl (dvd_mul_right ..)
  have gt : p < Nat.nth Nat.Prime (N+p) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
    (Nat.lt_add_of_pos_right pp.pos)
  exact gt.ne ((Nat.prime_dvd_prime_iff_eq pp qq).mp dv)

theorem varies (r : ℕ) : ∀ c N, (∀ i ≥ N, row (r+1) i = some c) → False := by
  induction r with
  | zero => exact gap_varies
  | succ r ih =>
    intro c N h
    have e := no_constant r h
    rw [e,advance (r+1)] at h
    obtain ⟨c',N',h'⟩ := backwards (full (r+1)) ⟨N,h⟩
    exact ih c' N' h'

theorem later (r N : ℕ) :
    ∃ j ≥ N, ∃ v, row (r+1) j = some v ∧ 0 < v := by
  obtain ⟨k,h⟩ := full (r+1)
  by_contra! n
  apply varies r 0 (N+k)
  intro i le
  cases e : row (r+1) i with
  | none => exact (h i (by omega) e).elim
  | some v => rw [show v = 0 from Nat.eq_zero_of_le_zero (n i (by omega) v e)]

-- The first positive entry after the head determines its successor.
theorem positive_tail (r N : ℕ) :
    ∃ j ≥ N, ∃ v, row (r+1) j = some v ∧ 0 < v := later r N

lemma even_value (r i : ℕ) (hi : 0 < i) : Even ((row (r+1) i).getD 0) := by
  induction r generalizing i with
  | zero =>
    rw [first_value]
    have odd (j : ℕ) (hj : 0 < j) : Odd (Nat.nth Nat.Prime j) := by
      have h : 2 < Nat.nth Nat.Prime j := by have := Nat.add_two_le_nth_prime j;omega
      exact (Nat.prime_nth_prime j).odd_of_ne_two h.ne'
    exact (odd _ (by omega)).tsub_odd (odd i hi)
  | succ r ih =>
    rw [advance (r+1)]
    cases h : nextRow (row (r+1)) i
    · exact ⟨0,rfl⟩
    obtain ⟨j,hj,e,_⟩ := source h
    obtain ⟨u,hu⟩ := ih i hi
    obtain ⟨v,hv⟩ := ih j (by omega)
    simp only [Option.getD_some]
    exact ⟨v-u,by omega⟩

lemma head_iff : (∀ r : ℕ, 0 < r → ∃ i : ℕ, row r i = some 1 ∧ ∀ j < i, row r j = none) ↔ ∀ r, row (r+1) 0 = some 1 := by
  constructor
  · intro f r
    obtain ⟨i,e,_⟩ := f (r+1) (by omega)
    cases i with
    | zero => exact e
    | succ i =>
      obtain ⟨v,hv⟩ := even_value r (i+1) (by omega)
      simp [e] at hv
      omega
  · rintro f (_|r) h
    · omega
    · exact ⟨0,f r,by intros;omega⟩

lemma point (r : ℕ) (h : row (r+1) 0 = some 1) :
    ∃ j, 0 < j ∧ (∀ i, 0 < i → i < j → (row (r+1) i).getD 0 = 0) ∧
    0 < (row (r+1) j).getD 0 ∧ row (r+2) 0 = some ((row (r+1) j).getD 0 - 1) := by
  classical
  obtain ⟨k,hk,v,b,hv⟩ := positive_tail r 1
  have p : ∃ j, 0 < j ∧ ∃ z, row (r+1) j = some z ∧ 1 ≤ z := ⟨k,hk,v,b,hv⟩
  obtain ⟨hj,u,e,hu⟩ := Nat.find_spec p
  refine ⟨Nat.find p,hj,?_,by simp [e];omega,?_⟩
  · intro i hi lt
    cases a : row (r+1) i with
    | none => rfl
    | some w =>
      have n := Nat.find_min p lt
      have : w = 0 := by by_contra! ne;exact n ⟨hi,w,a,by omega⟩
      simp [this]
  · rw [advance (r+1)]
    unfold nextRow
    rw [h]
    simp only [dif_pos p,e,Option.map_some,Option.getD_some]

theorem exact_core : (∀ r : ℕ, 0 < r → ∃ i : ℕ, row r i = some 1 ∧ ∀ j < i, row r j = none) ↔ (∀ r j, 0 < j →
    (∀ i, 0 < i → i < j → (row (r+1) i).getD 0 = 0) → (row (r+1) j).getD 0 ≤ 2) := by
  rw [head_iff]
  constructor
  · intro g r j hj pre
    obtain ⟨k,hk,low,pos,eq⟩ := point r (g r)
    rw [g (r+1),Option.some.injEq] at eq
    rcases lt_trichotomy j k with h|h|h
    · rw [low j hj h];omega
    · rw [h];omega
    · have := pre k hk h;omega
  · intro g r
    induction r with
    | zero =>
      rw [advance 0]
      exact pick (v:=2) (w:=3) (by change some (Nat.nth Nat.Prime 0) = _;simp)
        (j:=1) (by change some (Nat.nth Nat.Prime 1) = _;simp) (by decide) (by decide) (by intros;omega)
    | succ r ih =>
      obtain ⟨j,hj,low,pos,eq⟩ := point r ih
      have u := g r j hj low
      obtain ⟨v,hv⟩ := even_value r j hj
      rw [eq,show (row (r+1) j).getD 0 - 1 = 1 by omega]

-- A first positive entry behind a string of zeros moves left to the last
-- present zero. Induct on its index, allowing holes between present entries.
section
variable {a : ℕ → Option ℕ} {i j v : ℕ}

lemma alive (e : nextRow a i = some v) : a i ≠ none := by
  intro h
  simp [nextRow,h] at e

lemma carry (e : a i = some 0) (hi : i < j) (w : a j = some v)
    (gap : ∀ k, i < k → k < j → a k = none) : nextRow a i = some v := by
  classical
  have ex : ∃ k, i < k ∧ ∃ z, a k = some z ∧ 0 ≤ z := ⟨j,hi,v,w,by omega⟩
  obtain ⟨h,t,u,_⟩ := Nat.find_spec ex
  have le := Nat.find_min' ex (m:=j) ⟨hi,v,w,by omega⟩
  have eq : Nat.find ex = j := by
    by_contra ne
    rw [gap _ h (by omega)] at u
    contradiction
  unfold nextRow
  rw [e]
  simp only [dif_pos ex,eq,w,Option.map_some,Nat.sub_zero]

lemma col_present (c : (∀ r, (row (r+1) 1).getD 0 ≤ 2)) (r : ℕ) : row (r+1) 1 ≠ none := by
  induction r with
  | zero =>
    have h := first_value 1
    norm_num [Nat.nth_prime_one_eq_three,Nat.nth_prime_two_eq_five] at h
    intro n
    simp [n] at h
  | succ r ih =>
    obtain ⟨j,hj,v,e,p⟩ := positive_tail r 2
    have b := even_value r j (by omega)
    rw [advance (r+1)]
    apply next_exists ih (j:=j) (by rw [e];simp) hj
    have w := c r
    have t : (row (r+1) j).getD 0 = v := by simp [e]
    obtain ⟨k,hk⟩ := b
    omega

theorem single : (∀ r : ℕ, 0 < r → ∃ i : ℕ, row r i = some 1 ∧ ∀ j < i, row r j = none) ↔ (∀ r, (row (r+1) 1).getD 0 ≤ 2) := by
  rw [exact_core]
  constructor
  · exact fun h r => h r 1 (by omega) (by intros;omega)
  · intro c r j
    induction j using Nat.strong_induction_on generalizing r with
    | h j ih =>
      intro hj pre
      by_cases one : j = 1
      · rw [one];exact c r
      cases e : row (r+1) j with
      | none => simp
      | some v =>
        let D := {k ∈ Finset.range j | 0 < k ∧ row (r+1) k ≠ none}
        have ne : D.Nonempty := ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          by decide,col_present c r⟩⟩
        let i := D.max' ne
        have mem : i ∈ D := Finset.max'_mem _ _
        obtain ⟨q,ip,ie⟩ := Finset.mem_filter.mp mem
        have ij := Finset.mem_range.mp q
        have z (k) (kp : 0 < k) (lt : k < j) (n : row (r+1) k ≠ none) :
            row (r+1) k = some 0 := by
          have f := pre k kp lt
          cases u : row (r+1) k with
          | none => contradiction
          | some w =>
            simp [u] at f
            rw [f]
        have h : row (r+2) i = some v := by
          rw [advance (r+1)]
          apply carry (z i ip ij ie) ij e
          intro k l u
          by_contra n
          have b : k ≤ i := Finset.le_max' D k (Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr u,by omega,n⟩)
          omega
        have a := ih i ij (r+1) ip (by
          intro k pk l
          rw [advance (r+1)]
          cases b : nextRow (row (r+1)) k with
          | none => rfl
          | some t =>
            have zero := z k pk (by omega) (alive b)
            obtain ⟨m,lm,d,sm⟩ := source b
            have ub : m ≤ i := by
              by_contra! ge
              have := sm i l ge ie
              simp [zero] at this
            rw [pre m (by omega) (by omega), pre k pk (by omega)] at d
            simp [show t = 0 by omega])
        simpa [h,e] using a
end

-- The input in column 1 is zero or two. Hence every intervening entry
-- skipped by its update is zero. An output above two could only be a jump
-- from zero to four.
lemma bound1 (h1 : H1) (h2 : H2) : (∀ r, (row (r+1) 1).getD 0 ≤ 2) := by
  intro r
  induction r with
  | zero =>
    rw [first_value]
    norm_num [Nat.nth_prime_one_eq_three,Nat.nth_prime_two_eq_five]
  | succ r ih =>
    have ev := even_value (r+1) 1 (by decide)
    cases e : row (r+2) 1 with
    | none => simp
    | some v =>
      have f := e
      rw [advance (r+1)] at f
      obtain ⟨j,hj,q,u⟩ := source f
      have b := h1 r j hj (by
        intro k l m
        cases a : row (r+1) k with
        | none => simp
        | some w =>
          have t := u k l m (by simp [a])
          obtain ⟨y,hy⟩ := even_value r k (by omega)
          rw [a] at hy t
          omega)
      obtain ⟨x,hx⟩ := ev
      simp [e] at hx ⊢
      by_contra! big
      have z : row (r+1) 1 = some 0 := by
        have n := alive f
        have t : (row (r+1) 1).getD 0 = 0 := by omega
        cases a : row (r+1) 1 with
        | none => contradiction
        | some w => simp [a] at t; rw [t]
      apply h2 r z
      rw [e,show v = 4 by omega]

theorem main : H1 → H2 → type_of% @OMA.S_mse_1022617.main := by
  intro h1 h2
  exact single.mpr (bound1 h1 h2)

end OMA.R_mse_1022617_R2
