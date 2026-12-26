import OMAStatements.S_oeis_a379442

/-!
# Every positive integer occurs in A379442

The greedy rule turns a missing term into a sequence of labelled neighbours.
The path argument below supplies a finite set of small primes whose multiples
meet all sufficiently late blocks. A positive lower bound for weighted rows
then contradicts the greedy choices by summing over a long segment.

The quantitative proof uses squarefree counts, partial summation and a tree
of prime factors. Each finite input at the end is checked by the kernel.
The proofs that these tests imply the real inequalities precede the data.

Statement by @mradon1337. See https://oeis.org/A379442. Portions adapted from
Left to Solve and Google DeepMind are identified at their points of use.
-/

namespace A379442
open OMA.S_oeis_a379442 Finset
noncomputable section
variable {a : ℕ → ℕ}

lemma pos (ha : IsA379442 a) {i : ℕ} (hi : 1 ≤ i) : 0 < a i := by
  rcases ha with ⟨h1,h2,rule⟩
  by_cases h : 3 ≤ i
  · exact (rule i h).1.1
  interval_cases i <;> omega

lemma fresh (ha : IsA379442 a) {i j : ℕ} (hi : 1 ≤ i) (h : i < j) : a i ≠ a j := by
  rcases ha with ⟨h1,h2,rule⟩
  by_cases hj : 3 ≤ j
  · exact (rule j hj).1.2.1 i hi h
  have he : i = 1 := by omega
  have he' : j = 2 := by omega
  rw [he, he', h1, h2]
  decide

lemma inj (ha : IsA379442 a) : Set.InjOn a {i | 1 ≤ i} := by
  intro i hi j hj h
  rcases lt_trichotomy i j with hij|hij|hij
  · exact False.elim (fresh ha hi hij h)
  · exact hij
  · exact False.elim (fresh ha hj hij h.symm)

lemma allowed (ha : IsA379442 a) {i t : ℕ} (hi : 2 ≤ i)
    (ht : 0 < t) (h : ∀ j, 1 ≤ j → j ≤ i → a j ≠ t)
    (hc : ¬Nat.Coprime t (a i)) (he : ExpDiffOne (a i) t) : a (i+1) ≤ t := by
  apply (ha.2.2 (i+1) (by omega)).2
  exact ⟨ht, fun j hj hji ↦ h j hj (by omega), hc, he⟩

lemma rev {m n : ℕ} (he : ExpDiffOne m n) : ExpDiffOne n m :=
  fun p hp hd ↦ (he p hp hd.symm).symm

structure Weights where
  w : ℕ → ℕ → ℝ
  incoming : ℕ → Finset ℕ
  nonneg : ∀ x z, 0 ≤ w x z
  support : ∀ x z, w x z ≠ 0 →
    1 < z ∧ ¬Nat.Coprime z x ∧ ExpDiffOne x z ∧ x ∈ incoming z

namespace Weights

def row (W : Weights) (x y : ℕ) : ℝ :=
  ∑ z ∈ range y, W.w x z - ∑ t ∈ W.incoming x, if y ≤ t then W.w t x else 0

private lemma dominate {s t : Finset ℕ} {f : ℕ → ℝ}
    (hn : ∀ i, 0 ≤ f i) (hs : ∀ i ∈ s, f i ≠ 0 → i ∈ t) :
    ∑ i ∈ s, f i ≤ ∑ i ∈ t, f i := by
  calc
    _ = ∑ i ∈ s ∩ t, f i := by
      symm
      apply sum_subset inter_subset_left
      intro i hi h
      by_contra he
      exact h (mem_inter.mpr ⟨hi,hs i hi he⟩)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right (fun i _ _ ↦ hn i)

theorem prefix_bound (W : Weights) (ha : IsA379442 a) (N : ℕ) :
    ∑ i ∈ Ico 2 N, W.row (a i) (a (i+1)) ≤ 0 := by
  let S := Ico 2 N
  have hI : Set.InjOn a (↑S : Set ℕ) := (inj ha).mono (by
    intro i hi
    exact le_trans (by decide : 1 ≤ 2) (mem_Ico.mp hi).1)
  let b := fun i j ↦ if a (j+1) ≤ a i then W.w (a i) (a j) else 0
  simp only [row, sum_sub_distrib, sub_nonpos]
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, b i j := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hi2,hin⟩ := mem_Ico.mp hi
      let f := fun t ↦ if t < a (i+1) then W.w (a i) t else 0
      have hn : ∀ t, 0 ≤ f t := by
        intro t
        unfold f
        split
        · exact W.nonneg _ _
        · exact le_rfl
      calc
        _ = ∑ t ∈ range (a (i+1)), f t := by
          apply sum_congr rfl
          intro t ht
          exact (if_pos (mem_range.mp ht)).symm
        _ ≤ ∑ t ∈ S.image a, f t := by
          apply dominate hn
          intro t ht hv
          have hl := mem_range.mp ht
          have hne : W.w (a i) t ≠ 0 := by simpa [f,hl] using hv
          obtain ⟨ht1,hc,he,-⟩ := W.support _ _ hne
          by_contra h
          apply (not_le_of_gt hl)
          apply allowed ha hi2 (by omega) _ hc he
          intro j hj hji hje
          by_cases hje1 : j = 1
          · rw [hje1,ha.1] at hje
            omega
          exact h (mem_image.mpr ⟨j,mem_Ico.mpr ⟨by omega,by omega⟩,hje⟩)
        _ = ∑ j ∈ S, f (a j) := sum_image hI
        _ ≤ _ := by
          apply sum_le_sum
          intro j hj
          obtain ⟨hj2,hjn⟩ := mem_Ico.mp hj
          unfold b f
          split
          next hcheap =>
            by_cases hne : W.w (a i) (a j) = 0
            · simp [hne]
            obtain ⟨-,hc,he,-⟩ := W.support _ _ hne
            have hji : j < i := by
              by_contra hn
              have hge : a (i+1) ≤ a j := by
                apply allowed ha hi2 (pos ha (by omega)) _ hc he
                intro k hk hki
                by_cases hlt : k < j
                · exact fresh ha hk hlt
                have hij : i = j := by omega
                exfalso
                subst j
                have hh := hc
                have hgt : 1 < a i := (W.support _ _ hne).1
                obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hgt)
                rcases he p hp (.inl hd) with h | h <;> omega
              omega
            have hle : a (j+1) ≤ a i := by
              apply allowed ha hj2 (pos ha (by omega)) _ (fun h ↦ hc h.symm) (rev he)
              intro k hk hkj
              exact fresh ha hk (by omega)
            simp [hle]
          next =>
            split
            · exact W.nonneg _ _
            · exact le_rfl
    _ = ∑ j ∈ S, ∑ i ∈ S, b i j := sum_comm
    _ ≤ _ := by
      apply sum_le_sum
      intro j hj
      let g := fun t ↦ if a (j+1) ≤ t then W.w t (a j) else 0
      calc
        _ = ∑ t ∈ S.image a, g t := (sum_image hI).symm
        _ ≤ _ := by
          apply dominate
          · intro i
            unfold g
            split
            · exact W.nonneg _ _
            · exact le_rfl
          intro i _ h
          by_cases hz : W.w i (a j) = 0
          · simp [g,hz] at h
          exact (W.support _ _ hz).2.2.2
end Weights

def Pure (x : ℕ) : Prop := 1 < x ∧ 2^(Nat.log 2 x) = x

instance (x : ℕ) : Decidable (Pure x) := by unfold Pure; infer_instance

def penalty (x : ℕ) : ℝ := if Pure x then Real.log 2 else 0

lemma purePenalty (ha : IsA379442 a) {K N : ℕ} (hk : 2 ≤ K) (hkn : K ≤ N)
    (hrec : ∀ i, 2 ≤ i → i ≤ N → a i ≤ a N) :
    ∑ i ∈ Ico K N, penalty (a i) ≤ Real.log (a N) := by
  let S := (Ico K N).filter (fun i ↦ Pure (a i))
  have pn : 0 < a N := pos ha (by omega)
  have hp : #S ≤ #(Icc 1 (Nat.log 2 (a N))) := by
    apply card_le_card_of_injOn (fun i ↦ Nat.log 2 (a i))
    · intro i hi
      obtain ⟨hm,he⟩ := mem_filter.mp hi
      obtain ⟨hlo,hhi⟩ := mem_Ico.mp hm
      exact mem_Icc.mpr ⟨Nat.log_pos (by decide) he.1, Nat.log_mono_right
        (hrec i (by omega) (by omega))⟩
    intro i hi j hj hij
    obtain ⟨mi,pi⟩ := mem_filter.mp hi
    obtain ⟨mj,pj⟩ := mem_filter.mp hj
    obtain ⟨li,-⟩ := mem_Ico.mp mi
    obtain ⟨lj,-⟩ := mem_Ico.mp mj
    apply inj ha (show 1 ≤ i by omega) (show 1 ≤ j by omega)
    change Nat.log 2 (a i) = Nat.log 2 (a j) at hij
    exact pi.2.symm.trans ((congrArg (fun e : ℕ ↦ 2^e) hij).trans pj.2)
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at hp
  have hpw : (2:ℝ) ^ #S ≤ (a N : ℝ) := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hp).trans
      (Nat.pow_log_le_self 2 pn.ne')
  calc
    _ = ∑ _i ∈ S, Real.log 2 := by rw [show S = _ from rfl, sum_filter]; rfl
    _ = (#S : ℝ) * Real.log 2 := by rw [sum_const, nsmul_eq_mul]
    _ = Real.log ((2:ℝ) ^ #S) := (Real.log_pow 2 #S).symm
    _ ≤ _ := Real.log_le_log (by positivity) hpw

lemma recordBeyond (ha : IsA379442 a) (K : ℕ) (hk : 2 ≤ K) :
    ∃ N, K < N ∧ ∀ i, 2 ≤ i → i ≤ N → a i ≤ a N := by
  obtain ⟨i,hi,hmax⟩ := exists_max_image (Icc 2 K) a ⟨2, mem_Icc.mpr ⟨le_rfl,hk⟩⟩
  let B := a i + 3
  obtain ⟨n,hn,hm⟩ := exists_max_image (Icc 2 B) a
    ⟨2, mem_Icc.mpr ⟨le_rfl,by unfold B; omega⟩⟩
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp hn
  have h : #(Icc 2 B) ≤ #(Icc 1 (a n)) := by
    apply card_le_card_of_injOn a
    · intro j hj
      exact mem_Icc.mpr ⟨pos ha (le_trans (by decide : 1 ≤ 2) (mem_Icc.mp hj).1),hm j hj⟩
    exact (inj ha).mono (fun j hj ↦ le_trans (by decide : 1 ≤ 2) (mem_Icc.mp hj).1)
  simp only [Nat.card_Icc] at h
  refine ⟨n,?_,fun j hj hjn ↦ hm j (mem_Icc.mpr ⟨hj,hjn.trans hhi⟩)⟩
  by_contra! hnk
  have hle := hmax n (mem_Icc.mpr ⟨hlo,hnk⟩)
  unfold B at h
  omega

structure Certificate (a : ℕ → ℕ) where
  W : Weights
  V : ℕ → ℝ
  B : ℝ
  bound : ∀ x, -B ≤ V x
  ε : ℝ
  pos : 0 < ε
  K : ℕ
  start : 2 ≤ K
  drift : ∀ i, K ≤ i →
    (Real.log (a (i+1)) + V (a (i+1))) - (Real.log (a i) + V (a i))
      + ε - penalty (a i) ≤ W.row (a i) (a (i+1))

theorem noCertificate (ha : IsA379442 a) (C : Certificate a) : False := by
  let A := fun i ↦ C.W.row (a i) (a (i+1))
  let f := fun i ↦ Real.log (a i) + C.V (a i)
  let c := ∑ i ∈ Ico 2 C.K, A i
  obtain ⟨r,hr⟩ := exists_nat_gt ((f C.K + C.B - c) / C.ε)
  obtain ⟨N,hn,hrc⟩ := recordBeyond ha (C.K+r) (by have := C.start; omega)
  have hk : C.K ≤ N := by omega
  have hle : c + ∑ i ∈ Ico C.K N, A i ≤ 0 := by
    unfold c
    rw [sum_Ico_consecutive A C.start hk]
    exact C.W.prefix_bound ha N
  have hd : (∑ i ∈ Ico C.K N, (f (i+1) - f i + C.ε - penalty (a i))) ≤
      ∑ i ∈ Ico C.K N, A i := by
    exact sum_le_sum (fun i hi ↦ C.drift i (mem_Ico.mp hi).1)
  rw [sum_sub_distrib, sum_add_distrib, sum_Ico_sub f hk, sum_const,
    nsmul_eq_mul, Nat.card_Ico] at hd
  have hc : f C.K + C.B - c < ((N-C.K:ℕ):ℝ) * C.ε := by
    apply lt_of_lt_of_le ((div_lt_iff₀ C.pos).mp hr)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show r ≤ N-C.K by omega)) C.pos.le
  have hp := purePenalty ha C.start hk hrc
  have hb : Real.log (a N) - C.B ≤ f N := by
    unfold f
    linarith [C.bound (a N)]
  linarith

theorem reduction (ha : IsA379442 a)
    (build : (¬∀ m : ℕ, 0 < m → ∃ n, 1 ≤ n ∧ a n = m) → Nonempty (Certificate a)) :
    Set.InjOn a {n | 1 ≤ n} ∧ ∀ m : ℕ, 0 < m → ∃ n, 1 ≤ n ∧ a n = m := by
  refine ⟨inj ha,?_⟩
  by_contra h
  exact noCertificate ha (Classical.choice (build h))

end
end A379442
namespace A379442
open OMA.S_oeis_a379442 Finset
noncomputable section

def ht (p x : ℕ) : ℝ := ((x.factorization p - 2 : ℕ) : ℝ)
def mass (P : Finset ℕ) (x : ℕ) : ℝ := ∑ p ∈ P, ht p x
def g (P : Finset ℕ) (p x : ℕ) : ℝ := ht p x / mass P x

variable {P : Finset ℕ}

lemma termNN (p x : ℕ) : 0 ≤ ht p x := by unfold ht; positivity
lemma massNN (P : Finset ℕ) (x : ℕ) : 0 ≤ mass P x :=
  sum_nonneg (fun p _ ↦ termNN p x)
lemma gNN (P : Finset ℕ) (p x : ℕ) : 0 ≤ g P p x :=
  div_nonneg (termNN p x) (massNN P x)
lemma gLe {p : ℕ} (hp : p ∈ P) (x : ℕ) : g P p x ≤ 1 := by
  have h := massNN P x
  rcases h.eq_or_lt with he|hl
  · simp [g,←he]
  rw [g,div_le_iff₀ hl,one_mul]
  exact single_le_sum (f:=fun q ↦ ht q x) (fun q _ ↦ termNN q x) hp

lemma totalG {x : ℕ} (hx : 0 < mass P x) : ∑ p ∈ P, g P p x = 1 := by
  unfold g
  rw [←sum_div,show (∑ p ∈ P, ht p x) = mass P x from rfl,div_self hx.ne']

lemma termClose {p x y : ℕ} (hp : p.Prime) (he : ExpDiffOne x y) :
    |ht p x - ht p y| ≤ 1 := by
  have h : (x.factorization p = y.factorization p + 1 ∨
      y.factorization p = x.factorization p + 1) ∨
      (x.factorization p = 0 ∧ y.factorization p = 0) := by
    by_cases hd : p ∣ x ∨ p ∣ y
    · exact Or.inl (he p hp hd)
    push Not at hd
    exact Or.inr ⟨Nat.factorization_eq_zero_of_not_dvd hd.1,
      Nat.factorization_eq_zero_of_not_dvd hd.2⟩
  have h1 : x.factorization p - 2 ≤ y.factorization p - 2 + 1 := by omega
  have h2 : y.factorization p - 2 ≤ x.factorization p - 2 + 1 := by omega
  have a : ht p x ≤ ht p y + 1 := by unfold ht; exact_mod_cast h1
  have b : ht p y ≤ ht p x + 1 := by unfold ht; exact_mod_cast h2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma massClose (pr : ∀ p ∈ P, Nat.Prime p) {x y : ℕ} (he : ExpDiffOne x y) :
    |mass P x - mass P y| ≤ (#P : ℝ) := by
  unfold mass
  rw [←sum_sub_distrib]
  calc
    _ ≤ ∑ p ∈ P, |ht p x - ht p y| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ P, (1:ℝ) := sum_le_sum (fun p hp ↦ termClose (pr p hp) he)
    _ = _ := by simp

lemma gMass {p : ℕ} (hp : p ∈ P) (x : ℕ) : g P p x * mass P x = ht p x := by
  rcases (massNN P x).eq_or_lt with h|h
  · have he : ht p x ≤ mass P x :=
      single_le_sum (f:=fun q ↦ ht q x) (fun q _ ↦ termNN q x) hp
    rw [←h, mul_zero]
    linarith [termNN p x]
  exact div_mul_cancel₀ _ h.ne'

lemma gClose (pr : ∀ p ∈ P, Nat.Prime p) {x y : ℕ} (hx : 0 < mass P x)
    (he : ExpDiffOne x y) {p : ℕ} (hp : p ∈ P) :
    |g P p y - g P p x| ≤ (1 + (#P : ℝ)) / mass P x := by
  rw [le_div_iff₀ hx,←abs_of_pos hx,←abs_mul]
  have h1 := gMass hp x
  have h2 := gMass hp y
  calc
    _ = |(ht p y - ht p x) + g P p y * (mass P x - mass P y)| := by
      congr 1
      linarith
    _ ≤ |ht p y - ht p x| + |g P p y * (mass P x - mass P y)| := abs_add_le _ _
    _ ≤ _ := by
      apply add_le_add (termClose (pr p hp) (rev he))
      rw [abs_mul, abs_of_nonneg (gNN _ _ _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (gLe hp y)).trans (massClose pr he)

structure Family (P : Finset ℕ) where
  prime : ∀ p ∈ P, Nat.Prime p
  W : ℕ → Weights
  f : ℕ → ℕ → ℝ
  M : ℝ
  nonneg : 0 ≤ M
  fBound : ∀ p ∈ P, ∀ x, |f p x| ≤ M
  wBound : ∀ p ∈ P, ∀ x, ∑ z ∈ (W p).incoming x, (W p).w z x ≤ M
  ε : ℝ
  pos : 0 < ε
  pressure : ∀ p ∈ P, ∀ x y : ℕ, 0 < x → 0 < y → ¬Nat.Coprime y x →
    ExpDiffOne x y → 3 ≤ x.factorization p →
      (Real.log y - Real.log x + ε - penalty x) + (f p y - f p x) ≤ (W p).row x y

namespace Family
variable (F : Family P)

def mix : Weights where
  w x z := ∑ p ∈ P, g P p x * (F.W p).w x z
  incoming z := P.biUnion (fun p ↦ (F.W p).incoming z)
  nonneg x z := sum_nonneg (fun p hp ↦ mul_nonneg (gNN P p x) ((F.W p).nonneg x z))
  support x z h := by
    obtain ⟨p,hp,hn⟩ := exists_ne_zero_of_sum_ne_zero h
    have hne := right_ne_zero_of_mul hn
    obtain ⟨a,b,c,d⟩ := (F.W p).support x z hne
    exact ⟨a,b,c,mem_biUnion.mpr ⟨p,hp,d⟩⟩

def V (x : ℕ) : ℝ := ∑ p ∈ P, g P p x * F.f p x

lemma VBound (x : ℕ) : -((#P:ℝ) * F.M) ≤ F.V x := by
  calc
    _ = ∑ _p ∈ P, -F.M := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro p hp
      have hb := (abs_le.mp (F.fBound p hp x)).1
      have hn := gNN P p x
      have hg := gLe hp x
      nlinarith [F.nonneg]

def radius (P : Finset ℕ) (x : ℕ) : ℝ := (1 + (#P:ℝ)) / mass P x

lemma Vstep {x y : ℕ} (hx : 0 < mass P x) (he : ExpDiffOne x y) :
    F.V y - F.V x ≤
      (∑ p ∈ P, g P p x * (F.f p y - F.f p x)) + #P * (radius P x * F.M) := by
  unfold V
  rw [←sum_sub_distrib, ←nsmul_eq_mul, ←sum_const, ←sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have h : (g P p y - g P p x) * F.f p y ≤ radius P x * F.M := by
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact mul_le_mul (gClose F.prime hx he hp) (F.fBound p hp y)
      (abs_nonneg _) (by unfold radius; positivity)
  linarith

lemma expand (x y : ℕ) :
    F.mix.row x y = ∑ p ∈ P,
       ((∑ z ∈ range y, g P p x * (F.W p).w x z) -
        (∑ z ∈ (F.W p).incoming x, if y ≤ z then g P p z * (F.W p).w z x else 0)) := by
  let T := P.biUnion (fun p ↦ (F.W p).incoming x)
  unfold Weights.row mix
  dsimp only
  rw [sum_sub_distrib, sum_comm]
  congr 1
  simp_rw [show ∀ z : ℕ,
      (if y ≤ z then (∑ p ∈ P, g P p z * (F.W p).w z x) else 0) =
       ∑ p ∈ P, if y ≤ z then g P p z * (F.W p).w z x else 0 from
       fun z ↦ by by_cases hz : y ≤ z <;> simp [hz]]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  symm
  apply sum_subset (show (F.W p).incoming x ⊆ T from
    fun z hz ↦ mem_biUnion.mpr ⟨p,hp,hz⟩)
  intro z _ hz
  have hw : (F.W p).w z x = 0 := by
    by_contra hn
    exact hz ((F.W p).support z x hn).2.2.2
  simp [hw]

lemma rowStep {x : ℕ} (y : ℕ) (hx : 0 < mass P x) :
    (∑ p ∈ P, g P p x * (F.W p).row x y) - #P * (radius P x * F.M) ≤
      F.mix.row x y := by
  rw [F.expand, ←nsmul_eq_mul, ←sum_const, ←sum_sub_distrib]
  apply sum_le_sum
  intro p hp
  have hr : 0 ≤ radius P x := by unfold radius; positivity
  have hi : (∑ z ∈ (F.W p).incoming x,
        if y ≤ z then g P p z * (F.W p).w z x else 0) ≤
      g P p x * (∑ z ∈ (F.W p).incoming x, if y ≤ z then (F.W p).w z x else 0)
      + radius P x * F.M := by
    apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (F.wBound p hp x) hr))
    rw [mul_sum, mul_sum, ←sum_add_distrib]
    apply sum_le_sum
    intro z _
    have hn := (F.W p).nonneg z x
    by_cases h : y ≤ z
    · simp only [if_pos h]
      by_cases hz : (F.W p).w z x = 0
      · simp [hz]
      have he : ExpDiffOne x z := rev ((F.W p).support z x hz).2.2.1
      have hg : g P p z - g P p x ≤ radius P x :=
        (le_abs_self _).trans (gClose F.prime hx he hp)
      linarith [mul_le_mul_of_nonneg_right hg hn]
    · simp only [if_neg h, mul_zero, zero_add]
      exact mul_nonneg hr hn
  rw [Weights.row, mul_sub, mul_sum]
  linarith

lemma localStep {x y : ℕ} (hx : 0 < mass P x) (hxp : 0 < x) (hyp : 0 < y)
    (hc : ¬Nat.Coprime y x) (he : ExpDiffOne x y)
    (hs : 2 * #P * (radius P x * F.M) ≤ F.ε/2) :
    Real.log y + F.V y - (Real.log x + F.V x) + F.ε/2 - penalty x ≤ F.mix.row x y := by
  have hl :
      (∑ p ∈ P, g P p x *
        ((Real.log y - Real.log x + F.ε - penalty x) + (F.f p y - F.f p x))) ≤
      ∑ p ∈ P, g P p x * (F.W p).row x y := by
    apply sum_le_sum
    intro p hp
    by_cases ht : 3 ≤ x.factorization p
    · exact mul_le_mul_of_nonneg_left (F.pressure p hp x y hxp hyp hc he ht) (gNN P p x)
    have hg : g P p x = 0 := by
      simp [g, A379442.ht,show x.factorization p - 2 = 0 from by omega]
    simp [hg]
  simp_rw [mul_add (g P _ x)] at hl
  rw [sum_add_distrib, ←sum_mul, totalG hx, one_mul] at hl
  linarith [F.rowStep y hx,F.Vstep hx he]

include F in
theorem noEscape {a : ℕ → ℕ} (ha : IsA379442 a)
    (h : ∀ t : ℝ, ∃ k : ℕ, ∀ i, k ≤ i → t < mass P (a i)) : False := by
  let t := 4 * (#P : ℝ) * (1 + #P) * F.M / F.ε
  obtain ⟨k,hk⟩ := h t
  apply noCertificate ha
  refine ⟨F.mix,F.V,#P * F.M,F.VBound,F.ε/2,half_pos F.pos,max 2 k,le_max_left _ _,?_⟩
  intro i hi
  have hi2 := (max_le_iff.mp hi).1
  have hu := hk i (max_le_iff.mp hi).2
  have hx : 0 < mass P (a i) := by
    have hm := F.nonneg
    have hp := F.pos
    exact lt_of_le_of_lt (by unfold t; positivity) hu
  obtain ⟨hyp,_,hc,he⟩ := (ha.2.2 (i+1) (by omega)).1
  apply F.localStep hx (A379442.pos ha (by omega)) hyp hc he
  have hw := (div_lt_iff₀ F.pos).mp hu
  unfold radius
  rw [div_mul_eq_mul_div,←mul_div_assoc]
  apply (div_le_iff₀ hx).mpr
  linarith
end Family
end
end A379442

/-! ## Public A379442 reductions used below

Apache License 2.0. See LICENSE and NOTICE in the source repository.
Source repository https://github.com/lefttosolve2/open-math-agents
At e968926c1fa1ed38b3777caa08125004b086b9e6
* @EN1AK, reductions/oeis-a379442.R1.H2.R2.lean. Retargeted the last proof to
  every m ≥ 2 and retained the greedy propagation lemmas.
* @survexman, proofs/oeis-a379442.R1.H2.R2.H2.lean. Retained the prime-step proof.
* @damred, proofs/oeis-a379442.R1.H2.R2.H3.lean. Retained the constructive path.
At c1ad0b4fd12a656dbe11e8d7c5a659a5abc19b8f
* @HoganV, reductions/oeis-a379442.R1.H2.R2.H1.R1.lean. Retained blocks with
  its full proof. Removed unused hypotheses and subsequent corollaries.
Project imports are replaced with the needed declarations below.
-/


-- Reduction oeis-a379442.R1.H2.R2 of step oeis-a379442.R1.H2
-- Credit: @EN1AK

/-!

The first two hypotheses are the same sequence-theoretic seed facts already used for prime
neighbours: arbitrarily large primes are visited, and a visited large prime `q` has `2*q` or
`3*q` as a visited neighbour.  The third is purely arithmetic: every prime `c` and every `m ≥ 2`
are joined by a finite path on which consecutive terms are admissible neighbours, ending at a
term admissible with `m`.

The main proof transports arbitrarily large fresh prime cofactors along this finite path.  It
reuses the upstream `propagate` lemma (whose proof uses only the greedy recursion), and then
deletes the cofactor from the compatibility condition by taking the cofactor larger than both
fixed endpoints.  Thus none of the hypotheses quantifies over composite compatible neighbours.
-/

namespace A379442Path

open OMA.S_oeis_a379442

/- The following six helper lemmas are copied from the accepted prime-neighbour
   reduction, since reduction files may not import other project reductions. -/

lemma positive {a : ℕ → ℕ} (ha : IsA379442 a) {n : ℕ} (hn : 1 ≤ n) : 0 < a n := by
  obtain ⟨ha1, ha2, hrec⟩ := ha
  by_cases h3 : 3 ≤ n
  · exact (hrec n h3).1.1
  · have hn' : n = 1 ∨ n = 2 := by omega
    rcases hn' with rfl | rfl
    · rw [ha1]; decide
    · rw [ha2]; decide

lemma injective {a : ℕ → ℕ} (ha : IsA379442 a) {i j : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : a i = a j) : i = j := by
  obtain ⟨ha1, ha2, hrec⟩ := ha
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · by_cases hj3 : 3 ≤ j
    · exact (hrec j hj3).1.2.1 i hi h hij
    · have ei : i = 1 := by omega
      have ej : j = 2 := by omega
      rw [ei, ej, ha1, ha2] at hij
      omega
  · by_cases hi3 : 3 ≤ i
    · exact (hrec i hi3).1.2.1 j hj h hij.symm
    · have ei : i = 2 := by omega
      have ej : j = 1 := by omega
      rw [ei, ej, ha1, ha2] at hij
      omega

lemma eventually_gt {a : ℕ → ℕ} (ha : IsA379442 a) (z : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1 ≤ n → z < a n := by
  induction z with
  | zero => exact ⟨1, fun _ _ hn => positive ha hn⟩
  | succ z ih =>
    obtain ⟨N, hN⟩ := ih
    by_cases h : ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧ a n = z + 1
    · obtain ⟨n, hnN, hn1, han⟩ := h
      refine ⟨max N (n + 1), ?_⟩
      intro k hk hk1
      have hgt : z < a k := hN k (le_trans (le_max_left _ _) hk) hk1
      have hne : a k ≠ z + 1 := by
        intro hak
        have hkn : k = n := injective ha hk1 hn1 (hak.trans han.symm)
        have hNk : N ≤ k := le_trans (le_max_left _ _) hk
        have hnk : n < k := by
          have := le_trans (le_max_right N (n + 1)) hk
          omega
        omega
      omega
    · refine ⟨N, ?_⟩
      intro n hnN hn1
      have hgt := hN n hnN hn1
      have hne : a n ≠ z + 1 := by
        intro han
        exact h ⟨n, hnN, hn1, han⟩
      omega

lemma force_occurs {a : ℕ → ℕ} (ha : IsA379442 a) {z : ℕ} (hz : 0 < z)
    (h : ∀ K : ℕ, ∃ n : ℕ, K ≤ n ∧ 2 ≤ n ∧
      ¬ Nat.Coprime z (a n) ∧ ExpDiffOne (a n) z) : ∃ n : ℕ, 1 ≤ n ∧ a n = z := by
  obtain ⟨N, hN⟩ := eventually_gt ha z
  obtain ⟨ha1, ha2, hrec⟩ := ha
  by_cases hzo : ∃ n : ℕ, 1 ≤ n ∧ a n = z
  · exact hzo
  · exfalso
    obtain ⟨n, hnN, hn2, hcop, hexp⟩ := h N
    have hmem : z ∈ {m : ℕ | 0 < m ∧ (∀ j, 1 ≤ j → j < n + 1 → a j ≠ m) ∧
        ¬ Nat.Coprime m (a (n + 1 - 1)) ∧ ExpDiffOne (a (n + 1 - 1)) m} := by
      refine ⟨hz, ?_, ?_, ?_⟩
      · intro j hj1 hjn haj
        exact hzo ⟨j, hj1, haj⟩
      · simpa using hcop
      · simpa using hexp
    have hle : a (n + 1) ≤ z := (hrec (n + 1) (by omega)).2 hmem
    have hgt : z < a (n + 1) := hN (n + 1) (by omega) (by omega)
    omega

lemma fresh_mul {x y t r : ℕ} (hx : 0 < x) (hy : 0 < y)
    (ht : t.Prime) (hr : r.Prime) (htr : t ≠ r)
    (htx : ¬ t ∣ x) (hty : ¬ t ∣ y) (hrx : ¬ r ∣ x) (hry : ¬ r ∣ y)
    (hxy : ExpDiffOne x y) : ExpDiffOne (x * t) (y * r) := by
  intro q hq hdiv
  have hxt : (x * t).factorization = x.factorization + t.factorization :=
    Nat.factorization_mul hx.ne' ht.ne_zero
  have hyr : (y * r).factorization = y.factorization + r.factorization :=
    Nat.factorization_mul hy.ne' hr.ne_zero
  by_cases hqt : q = t
  · subst q
    have hx0 := Nat.factorization_eq_zero_of_not_dvd htx
    have hy0 := Nat.factorization_eq_zero_of_not_dvd hty
    left
    rw [hxt, hyr]
    simp [hx0, hy0, ht.factorization_self, hr.factorization, htr]
  by_cases hqr : q = r
  · subst q
    have hx0 := Nat.factorization_eq_zero_of_not_dvd hrx
    have hy0 := Nat.factorization_eq_zero_of_not_dvd hry
    right
    rw [hxt, hyr]
    simp [hx0, hy0, hr.factorization_self, ht.factorization, htr]
  have hbase : q ∣ x ∨ q ∣ y := by
    rcases hdiv with hdiv | hdiv
    · rcases (Nat.Prime.dvd_mul hq).mp hdiv with hqx | hqt'
      · exact Or.inl hqx
      · exact False.elim (hqt ((Nat.prime_dvd_prime_iff_eq hq ht).mp hqt'))
    · rcases (Nat.Prime.dvd_mul hq).mp hdiv with hqy | hqr'
      · exact Or.inr hqy
      · exact False.elim (hqr ((Nat.prime_dvd_prime_iff_eq hq hr).mp hqr'))
  simpa only [hxt, hyr, Finsupp.add_apply, ht.factorization, hr.factorization,
    Finsupp.single_apply, Ne.symm hqt, Ne.symm hqr, if_false, add_zero] using hxy q hq hbase

/-- Greedy forcing propagates unbounded prime cofactors across a fixed admissible edge. -/
lemma propagate {a : ℕ → ℕ} (ha : IsA379442 a) {x y : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hcop : ¬ Nat.Coprime x y) (hexp : ExpDiffOne x y)
    (h : ∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧ t.Prime ∧ ∃ n : ℕ, 1 ≤ n ∧ a n = x * t) : ∀ T : ℕ, ∃ r : ℕ, T ≤ r ∧ r.Prime ∧ ∃ n : ℕ, 1 ≤ n ∧ a n = y * r := by
  intro R
  obtain ⟨r, hrR, hr⟩ := Nat.exists_infinite_primes (max R (max x y) + 1)
  have hrpos : 0 < r := hr.pos
  have hrx : ¬ r ∣ x := by
    intro hd
    have := Nat.le_of_dvd hx hd
    omega
  have hry : ¬ r ∣ y := by
    intro hd
    have := Nat.le_of_dvd hy hd
    omega
  have hforce : ∀ K : ℕ, ∃ n : ℕ, K ≤ n ∧ 2 ≤ n ∧
      ¬ Nat.Coprime (y * r) (a n) ∧ ExpDiffOne (a n) (y * r) := by
    intro K
    let M := (Finset.Icc 1 (max K 2)).sup a
    obtain ⟨t, htT, ht, n, hn1, han⟩ := h (max M (max x (max y r)) + 1)
    have htx : ¬ t ∣ x := by
      intro hd
      have := Nat.le_of_dvd hx hd
      omega
    have hty : ¬ t ∣ y := by
      intro hd
      have := Nat.le_of_dvd hy hd
      omega
    have htr : t ≠ r := by omega
    have hnK : max K 2 < n := by
      by_contra! hn
      have hle : a n ≤ M := by
        dsimp [M]
        exact Finset.le_sup (Finset.mem_Icc.mpr ⟨hn1, by omega⟩)
      have htx' : t ≤ x * t := by
        calc
          t = 1 * t := by rw [one_mul]
          _ ≤ x * t := Nat.mul_le_mul_right t hx
      rw [← han] at htx'
      omega
    refine ⟨n, by omega, by omega, ?_, ?_⟩
    · intro hcop'
      rw [han] at hcop'
      have hsmall : Nat.Coprime y x := Nat.Coprime.of_dvd
        (dvd_mul_right y r) (dvd_mul_right x t) hcop'
      exact hcop hsmall.symm
    · rw [han]
      exact fresh_mul hx hy ht hr htr htx hty hrx hry hexp
  exact ⟨r, by omega, hr, force_occurs ha (Nat.mul_pos hy hrpos) hforce⟩

/-- Arbitrarily large primes occur in the sequence. -/
def H1 : Prop := ∀ a : ℕ → ℕ, IsA379442 a → ∀ T : ℕ,
  ∃ q n : ℕ, T ≤ q ∧ q.Prime ∧ 1 ≤ n ∧ a n = q

/-- Every visited prime `q ≥ 5` has `2*q` or `3*q` in the sequence. -/
def H2 : Prop := ∀ a : ℕ → ℕ, IsA379442 a → ∀ q n : ℕ,
  q.Prime → 5 ≤ q → 1 ≤ n → a n = q →
    ∃ j : ℕ, 1 ≤ j ∧ (a j = 2 * q ∨ a j = 3 * q)

/-- Purely arithmetic finite-path reachability in the admissibility graph. -/
def H3 : Prop := ∀ c : ℕ, c.Prime → ∀ m : ℕ, 2 ≤ m →
  ∃ (k : ℕ) (v : ℕ → ℕ), v 0 = c ∧
    (∀ i : ℕ, i ≤ k → 0 < v i) ∧
    (∀ i : ℕ, i < k →
      ¬ Nat.Coprime (v i) (v (i + 1)) ∧ ExpDiffOne (v i) (v (i + 1))) ∧
    ¬ Nat.Coprime (v k) m ∧ ExpDiffOne (v k) m

/-- Transport a cofactor seed along a finite path, using only proved greedy propagation. -/
lemma transport {a : ℕ → ℕ} (ha : IsA379442 a) : ∀ (k : ℕ) (v : ℕ → ℕ),
    (∀ i : ℕ, i ≤ k → 0 < v i) →
    (∀ i : ℕ, i < k →
      ¬ Nat.Coprime (v i) (v (i + 1)) ∧ ExpDiffOne (v i) (v (i + 1))) →
    (∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧ t.Prime ∧ ∃ n : ℕ, 1 ≤ n ∧ a n = v 0 * t) →
    (∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧ t.Prime ∧ ∃ n : ℕ, 1 ≤ n ∧ a n = v k * t) := by
  intro k
  induction k with
  | zero =>
      intro v _ _ h
      exact h
  | succ k ih =>
      intro v hpos hadj hstart
      have hmid : ∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧ t.Prime ∧
          ∃ n : ℕ, 1 ≤ n ∧ a n = v k * t := by
        apply ih v
        · intro i hi
          exact hpos i (by omega)
        · intro i hi
          exact hadj i (by omega)
        · exact hstart
      have hedge := hadj k (Nat.lt_succ_self k)
      exact propagate ha (hpos k (by omega)) (hpos (k + 1) (by omega))
        hedge.1 hedge.2 hmid

/-- Adjoining a fresh prime to just the left side preserves `ExpDiffOne`. -/
lemma fresh_left {x m r : ℕ} (hx : 0 < x) (hr : r.Prime)
    (hrx : ¬ r ∣ x) (hrm : ¬ r ∣ m) (hexp : ExpDiffOne x m) :
    ExpDiffOne (x * r) m := by
  intro q hq hdiv
  have hxfac : (x * r).factorization = x.factorization + r.factorization :=
    Nat.factorization_mul hx.ne' hr.ne_zero
  by_cases hqr : q = r
  · subst q
    left
    have hx0 := Nat.factorization_eq_zero_of_not_dvd hrx
    have hm0 := Nat.factorization_eq_zero_of_not_dvd hrm
    simp [hxfac, hx0, hm0, hr.factorization]
  · have hbase : q ∣ x ∨ q ∣ m := by
      rcases hdiv with hdiv | hdiv
      · rcases (Nat.Prime.dvd_mul hq).mp hdiv with hqx | hqr'
        · exact Or.inl hqx
        · exact False.elim (hqr ((Nat.prime_dvd_prime_iff_eq hq hr).mp hqr'))
      · exact Or.inr hdiv
    simpa only [hxfac, Finsupp.add_apply, hr.factorization, Finsupp.single_apply,
      Ne.symm hqr, if_false, add_zero] using hexp q hq hbase

/-- Every cofactor seed at a term compatible with `m` gives arbitrarily late terms compatible
with `m`: choose the prime cofactor larger than all values at the forbidden early indices. -/
lemma compatible_recurs {a : ℕ → ℕ} {x m : ℕ} (hx : 0 < x) (hm : 2 ≤ m)
    (hcop : ¬ Nat.Coprime x m) (hexp : ExpDiffOne x m)
    (hseed : ∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧ t.Prime ∧ ∃ n : ℕ, 1 ≤ n ∧ a n = x * t) :
    ∀ K : ℕ,
      ∃ n : ℕ, K ≤ n ∧ ¬ Nat.Coprime m (a n) ∧ ExpDiffOne (a n) m := by
  intro K
  let M := (Finset.Icc 1 K).sup a
  obtain ⟨r, hrM, hr, n, hn1, han⟩ := hseed (max M (max x m) + 1)
  have hrx : ¬ r ∣ x := by
    intro hd
    have := Nat.le_of_dvd hx hd
    omega
  have hrm : ¬ r ∣ m := by
    intro hd
    have := Nat.le_of_dvd (by omega : 0 < m) hd
    omega
  have hnK : K ≤ n := by
    by_contra! hn
    have hle : a n ≤ M := by
      dsimp [M]
      exact Finset.le_sup (Finset.mem_Icc.mpr ⟨hn1, by omega⟩)
    have hrx' : r ≤ x * r := by
      calc
        r = 1 * r := by rw [one_mul]
        _ ≤ x * r := Nat.mul_le_mul_right r hx
    rw [← han] at hrx'
    omega
  refine ⟨n, hnK, ?_, ?_⟩
  · rw [han]
    intro hc
    exact hcop (Nat.Coprime.of_dvd (dvd_refl m) (dvd_mul_right x r) hc).symm
  · rw [han]
    exact fresh_left hx hr hrx hrm hexp

theorem recurring (h1 : H1) (h2 : H2) (h3 : H3)
    (a : ℕ → ℕ) (ha : IsA379442 a) (m : ℕ) (hm : 2 ≤ m) (K : ℕ) :
    ∃ n : ℕ, K ≤ n ∧ ¬ Nat.Coprime m (a n) ∧ ExpDiffOne (a n) m := by
  have hc23 : (∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧ t.Prime ∧
      ∃ n : ℕ, 1 ≤ n ∧ a n = 2 * t) ∨
      (∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧ t.Prime ∧ ∃ n : ℕ, 1 ≤ n ∧ a n = 3 * t) := by
    by_contra! h
    obtain ⟨T2, hT2⟩ := h.1
    obtain ⟨T3, hT3⟩ := h.2
    obtain ⟨q, n, hqT, hq, hn1, han⟩ := h1 a ha (max 5 (max T2 T3))
    obtain ⟨j, hj1, hj⟩ := h2 a ha q n hq (by omega) hn1 han
    rcases hj with hj | hj
    · exact hT2 q (by omega) hq j hj1 hj
    · exact hT3 q (by omega) hq j hj1 hj
  have hseed : ∃ c : ℕ, c.Prime ∧ (∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧ t.Prime ∧
      ∃ n : ℕ, 1 ≤ n ∧ a n = c * t) := by
    rcases hc23 with hcof | hcof
    · exact ⟨2, Nat.prime_two, hcof⟩
    · exact ⟨3, Nat.prime_three, hcof⟩
  obtain ⟨c, hc, hcof⟩ := hseed
  obtain ⟨k, v, hv0, hvpos, hvadj, hvcop, hvexp⟩ := h3 c hc m hm
  have hstart : ∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧ t.Prime ∧
      ∃ n : ℕ, 1 ≤ n ∧ a n = v 0 * t := by
    rw [hv0]
    exact hcof
  exact compatible_recurs (hvpos k (le_refl k)) hm hvcop hvexp
    (transport ha k v hvpos hvadj hstart) K

end A379442Path


-- Step oeis-a379442.R1.H2.R2.H2: hypothesis H2 of reduction oeis-a379442.R1.H2.R2
-- Credit: @survexman

open OMA.S_oeis_a379442

namespace A379H2

lemma fac {q : ℕ} (hq : q.Prime) (_h2 : q ≠ 2) (_h3 : q ≠ 3) (a b c p : ℕ) :
    (2 ^ a * 3 ^ b * q ^ c).factorization p =
      (if p = 2 then a else 0) + (if p = 3 then b else 0) + (if p = q then c else 0) := by
  have hq0 : q ≠ 0 := hq.ne_zero
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity)]
  simp only [Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.prime_two.factorization, Nat.prime_three.factorization, hq.factorization,
    Finsupp.single_apply]
  split_ifs <;> omega

lemma edo {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (h3 : q ≠ 3) {a b c a' b' c' : ℕ}
    (hA : a = a' + 1 ∨ a' = a + 1 ∨ (a = 0 ∧ a' = 0))
    (hB : b = b' + 1 ∨ b' = b + 1 ∨ (b = 0 ∧ b' = 0))
    (hC : c = c' + 1 ∨ c' = c + 1 ∨ (c = 0 ∧ c' = 0)) :
    ExpDiffOne (2 ^ a * 3 ^ b * q ^ c) (2 ^ a' * 3 ^ b' * q ^ c') := by
  intro p hp hd
  have hq0 : q ≠ 0 := hq.ne_zero
  have hx0 : 2 ^ a * 3 ^ b * q ^ c ≠ 0 := by positivity
  have hm0 : 2 ^ a' * 3 ^ b' * q ^ c' ≠ 0 := by positivity
  have key := hd.imp (fun h => (hp.dvd_iff_one_le_factorization hx0).mp h)
    (fun h => (hp.dvd_iff_one_le_factorization hm0).mp h)
  rw [fac hq h2 h3, fac hq h2 h3] at key ⊢
  split_ifs at key ⊢ <;> omega

lemma fq {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (h3 : q ≠ 3) (a b c : ℕ) :
    (2 ^ a * 3 ^ b * q ^ c).factorization q = c := by
  rw [fac hq h2 h3]; split_ifs <;> omega

theorem main' : A379442Path.H2 := by
  intro a ha q n hq hq5 hn1 han
  obtain ⟨ha1, ha2, hrule⟩ := ha
  have h2 : q ≠ 2 := by omega
  have h3 : q ≠ 3 := by omega
  have hq0 : q ≠ 0 := hq.ne_zero
  have hn3 : 3 ≤ n := by
    by_contra h
    interval_cases n <;> omega
  -- normal forms
  have eq1 : q = 2 ^ 0 * 3 ^ 0 * q ^ 1 := by ring
  have eqq2 : q ^ 2 = 2 ^ 0 * 3 ^ 0 * q ^ 2 := by ring
  have eq2q : 2 * q = 2 ^ 1 * 3 ^ 0 * q ^ 1 := by ring
  have eq3q : 3 * q = 2 ^ 0 * 3 ^ 1 * q ^ 1 := by ring
  have eq2q2 : 2 * q ^ 2 = 2 ^ 1 * 3 ^ 0 * q ^ 2 := by ring
  have hinj : ∀ j, 1 ≤ j → j < n → a j ≠ q := by
    intro j hj hjn
    have := ((hrule n hn3).1).2.1 j hj hjn
    rwa [han] at this
  -- general facts about a step
  have mem : ∀ k, 3 ≤ k → 0 < a k ∧ (∀ j, 1 ≤ j → j < k → a j ≠ a k) ∧
      ¬ Nat.Coprime (a k) (a (k - 1)) ∧ ExpDiffOne (a (k - 1)) (a k) :=
    fun k hk => (hrule k hk).1
  have low : ∀ k, 3 ≤ k → ∀ m, 0 < m → (∀ j, 1 ≤ j → j < k → a j ≠ m) →
      ¬ Nat.Coprime m (a (k - 1)) → ExpDiffOne (a (k - 1)) m → a k ≤ m :=
    fun k hk m h0 h1 h2 h3 => (hrule k hk).2 ⟨h0, h1, h2, h3⟩
  -- from a predecessor x with v_q x = 2, the next term is a multiple of q
  have multq : ∀ k, 3 ≤ k → (a (k - 1)).factorization q = 2 → q ∣ a k := by
    intro k hk hx
    obtain ⟨h0, -, -, he⟩ := mem k hk
    have hdx : q ∣ a (k - 1) := Nat.dvd_of_factorization_pos (by omega)
    have := he q hq (Or.inl hdx)
    exact Nat.dvd_of_factorization_pos (by omega)
  -- key lemma
  have K : ∀ i, 3 ≤ i → i + 1 < n → (a i = q ^ 2 ∨ a i = 2 * q ^ 2) → False := by
    intro i hi hin hai
    have hk : 3 ≤ i + 1 := by omega
    have hsub : i + 1 - 1 = i := by omega
    have hle : a (i + 1) ≤ q := by
      apply low (i + 1) hk q hq.pos
      · intro j hj hji; exact hinj j hj (by omega)
      · rw [hsub]
        rw [hq.coprime_iff_not_dvd, not_not]
        rcases hai with h | h <;> rw [h]
        · exact Dvd.intro_left (q ^ 1) (by ring)
        · exact Dvd.intro (2 * q) (by ring)
      · rw [hsub]
        rcases hai with h | h <;> rw [h]
        · rw [eqq2]; nth_rewrite 2 [eq1]
          exact edo hq h2 h3 (by omega) (by omega) (by omega)
        · rw [eq2q2]; nth_rewrite 2 [eq1]
          exact edo hq h2 h3 (by omega) (by omega) (by omega)
    have hdv : q ∣ a (i + 1) := by
      apply multq (i + 1) hk
      rw [hsub]
      rcases hai with h | h <;> rw [h]
      · rw [eqq2]; exact fq hq h2 h3 _ _ _
      · rw [eq2q2]; exact fq hq h2 h3 _ _ _
    have hpos := (mem (i + 1) hk).1
    have : a (i + 1) = q := le_antisymm hle (Nat.le_of_dvd hpos hdv)
    exact hinj (i + 1) (by omega) (by omega) this
  have hq1 : 1 < q := hq.one_lt
  have hqq : q < q ^ 2 := by nlinarith
  -- step n+1
  have hk1 : 3 ≤ n + 1 := by omega
  have hs1 : n + 1 - 1 = n := by omega
  obtain ⟨p1, u1, c1, e1⟩ := mem (n + 1) hk1
  rw [hs1, han] at c1 e1
  have hdq1 : q ∣ a (n + 1) := by
    have c1' : ¬ Nat.Coprime q (a (n + 1)) := fun h => c1 h.symm
    rwa [hq.coprime_iff_not_dvd, not_not] at c1'
  have hv1 : (a (n + 1)).factorization q = 2 := by
    have h1 := (hq.dvd_iff_one_le_factorization p1.ne').mp hdq1
    have h2' := e1 q hq (Or.inl dvd_rfl)
    rw [hq.factorization_self] at h2'
    omega
  have hdq21 : q ^ 2 ∣ a (n + 1) :=
    (hq.pow_dvd_iff_le_factorization p1.ne').mpr (le_of_eq hv1.symm)
  have hk2 : 3 ≤ n + 2 := by omega
  have hs2 : n + 2 - 1 = n + 1 := by omega
  have hne2q : a (n + 2) ≠ q := by
    intro h
    exact (mem (n + 2) hk2).2.1 n hn1 (by omega) (by rw [han, h])
  have p2 := (mem (n + 2) hk2).1
  by_cases hB : a (n - 1) = q ^ 2
  · -- Case B: a (n+1) = 2 q^2, then 3 q
    have hA1 : a (n + 1) = 2 * q ^ 2 := by
      have hle : a (n + 1) ≤ 2 * q ^ 2 := by
        apply low (n + 1) hk1 (2 * q ^ 2) (by positivity)
        · intro j hj hjn h
          by_cases hjn' : j = n
          · subst hjn'; rw [han] at h; nlinarith
          by_cases hjm : j = n - 1
          · subst hjm; rw [hB] at h; nlinarith
          by_cases hj3 : 3 ≤ j
          · exact K j hj3 (by omega) (Or.inr h)
          · interval_cases j
            · rw [ha1] at h; nlinarith
            · rw [ha2] at h; nlinarith
        · rw [hs1, han]
          exact Nat.not_coprime_of_dvd_of_dvd hq1 (Dvd.intro (2 * q) (by ring)) dvd_rfl
        · rw [hs1, han]
          have := edo hq h2 h3 (a := 0) (b := 0) (c := 1) (a' := 1) (b' := 0) (c' := 2)
            (by omega) (by omega) (by omega)
          simpa using this
      have hne : a (n + 1) ≠ q ^ 2 := by
        intro h
        exact u1 (n - 1) (by omega) (by omega) (by rw [hB, h])
      obtain ⟨c, hc⟩ := hdq21
      have hc0 : c ≠ 0 := by rintro rfl; simp at hc; omega
      have hc1 : c ≠ 1 := by rintro rfl; simp at hc; exact hne hc
      have hc2 : c ≤ 2 := by
        rw [hc] at hle
        have : q ^ 2 * c ≤ q ^ 2 * 2 := by linarith
        exact Nat.le_of_mul_le_mul_left this (by positivity)
      have : c = 2 := by omega
      subst this; rw [hc]; ring
    by_cases hu : ∃ j, 1 ≤ j ∧ j < n + 2 ∧ a j = 3 * q
    · obtain ⟨j, hj, -, h⟩ := hu
      exact ⟨j, hj, Or.inr h⟩
    push Not at hu
    have hle : a (n + 2) ≤ 3 * q := by
      apply low (n + 2) hk2 (3 * q) (by positivity)
      · intro j hj hjn h; exact hu j hj hjn h
      · rw [hs2, hA1]
        exact Nat.not_coprime_of_dvd_of_dvd hq1 (Dvd.intro_left 3 rfl)
          (Dvd.intro (2 * q) (by ring))
      · rw [hs2, hA1]
        have := edo hq h2 h3 (a := 1) (b := 0) (c := 2) (a' := 0) (b' := 1) (c' := 1)
          (by omega) (by omega) (by omega)
        simpa using this
    have hdv : q ∣ a (n + 2) := by
      apply multq (n + 2) hk2
      rw [hs2, hA1]
      have := fq hq h2 h3 1 0 2
      simpa using this
    have hne2 : a (n + 2) ≠ 2 * q := by
      intro h
      have e2 := (mem (n + 2) hk2).2.2.2
      rw [hs2, hA1, h] at e2
      have := e2 2 Nat.prime_two (Or.inr (Dvd.intro q rfl))
      rw [eq2q2, eq2q, fac hq h2 h3, fac hq h2 h3] at this
      split_ifs at this <;> omega
    obtain ⟨c, hc⟩ := hdv
    have hc3 : c ≤ 3 := by
      rw [hc] at hle
      have : q * c ≤ q * 3 := by linarith
      exact Nat.le_of_mul_le_mul_left this (by omega)
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc; omega
    have hc1 : c ≠ 1 := by rintro rfl; simp at hc; exact hne2q hc
    have hc2 : c ≠ 2 := by rintro rfl; exact hne2 (by rw [hc]; ring)
    have : c = 3 := by omega
    subst this
    exact ⟨n + 2, by omega, Or.inr (by rw [hc]; ring)⟩
  · -- Case A: a (n+1) = q^2, then 2 q
    have hA1 : a (n + 1) = q ^ 2 := by
      have hle : a (n + 1) ≤ q ^ 2 := by
        apply low (n + 1) hk1 (q ^ 2) (by positivity)
        · intro j hj hjn h
          by_cases hjn' : j = n
          · subst hjn'; rw [han] at h; omega
          by_cases hjm : j = n - 1
          · subst hjm; exact hB h
          by_cases hj3 : 3 ≤ j
          · exact K j hj3 (by omega) (Or.inl h)
          · interval_cases j
            · rw [ha1] at h; nlinarith
            · rw [ha2] at h; nlinarith
        · rw [hs1, han]
          exact Nat.not_coprime_of_dvd_of_dvd hq1 (Dvd.intro_left (q ^ 1) (by ring)) dvd_rfl
        · rw [hs1, han]
          have := edo hq h2 h3 (a := 0) (b := 0) (c := 1) (a' := 0) (b' := 0) (c' := 2)
            (by omega) (by omega) (by omega)
          simpa using this
      exact le_antisymm hle (Nat.le_of_dvd p1 hdq21)
    by_cases hu : ∃ j, 1 ≤ j ∧ j < n + 2 ∧ a j = 2 * q
    · obtain ⟨j, hj, -, h⟩ := hu
      exact ⟨j, hj, Or.inl h⟩
    push Not at hu
    have hle : a (n + 2) ≤ 2 * q := by
      apply low (n + 2) hk2 (2 * q) (by positivity)
      · intro j hj hjn h; exact hu j hj hjn h
      · rw [hs2, hA1]
        exact Nat.not_coprime_of_dvd_of_dvd hq1 (Dvd.intro_left 2 rfl)
          (Dvd.intro_left (q ^ 1) (by ring))
      · rw [hs2, hA1]
        have := edo hq h2 h3 (a := 0) (b := 0) (c := 2) (a' := 1) (b' := 0) (c' := 1)
          (by omega) (by omega) (by omega)
        simpa using this
    have hdv : q ∣ a (n + 2) := by
      apply multq (n + 2) hk2
      rw [hs2, hA1]
      have := fq hq h2 h3 0 0 2
      simpa using this
    obtain ⟨c, hc⟩ := hdv
    have hc3 : c ≤ 2 := by
      rw [hc] at hle
      have : q * c ≤ q * 2 := by linarith
      exact Nat.le_of_mul_le_mul_left this (by omega)
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc; omega
    have hc1 : c ≠ 1 := by rintro rfl; simp at hc; exact hne2q hc
    have : c = 2 := by omega
    subst this
    exact ⟨n + 2, by omega, Or.inl (by rw [hc]; ring)⟩

end A379H2



-- Step oeis-a379442.R1.H2.R2.H3
-- Credit: @damred
-- Graph and question: Scott R. Shannon, OEIS A379442.
-- Finite path formulation: @EN1AK. An earlier pending proof of this step
-- by @survexman in PR 254500 uses descent. Here we prescribe each prime's
-- trajectory directly and obtain a sharp worst-case length bound.

namespace PrimeWalk379442

open OMA.S_oeis_a379442

/-- Wait by alternating 1 and 2, then increase by one at every step. -/
def anchor (t i : ℕ) : ℕ := if i ≤ t then 1 + i % 2 else 1 + (i - t)

lemma anchor_pos (t i : ℕ) : 0 < anchor t i := by
  unfold anchor
  split <;> omega

lemma anchor_moves (t i : ℕ) (ht : t % 2 = 0) :
    anchor t i = anchor t (i+1) + 1 ∨ anchor t (i+1) = anchor t i + 1 := by
  unfold anchor
  split <;> split <;> omega

/-- Only use primes from the two endpoints. Delay their starts so that at
time k all coordinates are ready for a final move to the target. -/
def primes (c m : ℕ) : Finset ℕ := insert c m.primeFactors

/-- Terminal exponent of c, minus one. -/
def delay (e : ℕ) : ℕ := if 2 ≤ e then e - 2 else e

/-- Terminal exponent of a non-anchor prime. When the target omits c,
make every other active terminal exponent positive, even for squarefree m. -/
def last (c m p : ℕ) : ℕ :=
  if ¬c ∣ m ∧ m.factorization p = 1 then 2 else m.factorization p - 1

def exponent (c m k i p : ℕ) : ℕ :=
  if p = c then anchor (k - delay (m.factorization c)) i
  else if p ∈ m.primeFactors then last c m p + i - k else 0

def point (c m k i : ℕ) : ℕ := ∏ p ∈ primes c m, p ^ exponent c m k i p

lemma prime_mem {c m p : ℕ} (hc : c.Prime) (hp : p ∈ primes c m) : p.Prime := by
  rcases Finset.mem_insert.mp hp with rfl | h
  · exact hc
  · exact Nat.prime_of_mem_primeFactors h

lemma point_pos {c : ℕ} (hc : c.Prime) (m k i : ℕ) : 0 < point c m k i := by
  exact Finset.prod_pos fun _ hp => pow_pos (prime_mem hc hp).pos _

lemma coord {c : ℕ} (hc : c.Prime) (m k i p : ℕ) :
    (point c m k i).factorization p = exponent c m k i p := by
  unfold point
  rw [Nat.factorization_prod_apply (fun q hq => pow_ne_zero _ (prime_mem hc hq).ne_zero)]
  have off : ∀ q ∈ primes c m, q ≠ p → (q ^ exponent c m k i q).factorization p = 0 := by
    intro q hq hne
    rw [Nat.factorization_pow, (prime_mem hc hq).factorization]
    simp [Finsupp.single_eq_of_ne hne.symm]
  by_cases hp : p ∈ primes c m
  · rw [Finset.sum_eq_single_of_mem p hp off, Nat.factorization_pow_self (prime_mem hc hp)]
  · rw [Finset.sum_eq_zero (fun q hq => off q hq fun h => hp (h ▸ hq))]
    simp only [primes, Finset.mem_insert, not_or] at hp
    simp [exponent, hp.1, hp.2]

lemma carries {c : ℕ} (hc : c.Prime) (m k i : ℕ) : c ∣ point c m k i := by
  apply Nat.dvd_of_factorization_pos
  rw [coord hc, exponent, if_pos rfl]
  exact (anchor_pos _ _).ne'

lemma active {c m k i p : ℕ} (hc : c.Prime) (hp : p.Prime) (hd : p ∣ point c m k i) :
    0 < exponent c m k i p := by
  rw [← coord hc]
  exact hp.factorization_pos_of_dvd (point_pos hc m k i).ne' hd

lemma neighbors {c m k : ℕ} (hc : c.Prime) (ht : (k - delay (m.factorization c)) % 2 = 0)
    (i : ℕ) : ¬Nat.Coprime (point c m k i) (point c m k (i+1)) ∧
      ExpDiffOne (point c m k i) (point c m k (i+1)) := by
  refine ⟨Nat.not_coprime_of_dvd_of_dvd hc.one_lt (carries hc m k i)
    (carries hc m k (i+1)), ?_⟩
  intro p hp h
  rw [coord hc, coord hc]
  have ha : 0 < exponent c m k i p ∨ 0 < exponent c m k (i+1) p :=
    h.imp (active hc hp) (active hc hp)
  by_cases hpc : p = c
  · simpa only [exponent, if_pos hpc] using anchor_moves _ i ht
  · simp only [exponent, if_neg hpc] at ha ⊢
    by_cases hpm : p ∈ m.primeFactors
    · simp only [if_pos hpm] at ha ⊢
      omega
    · simp [hpm] at ha

/-- The path has at most max 3 (H+1) edges including the final one,
where H is the largest prime exponent of m. Every vertex before m
is divisible by c. -/
theorem bounded (c : ℕ) (hc : c.Prime) (m : ℕ) (hm : 2 ≤ m)
    (H : ℕ) (hH : ∀ p ∈ primes c m, m.factorization p ≤ H) :
    ∃ (k : ℕ) (v : ℕ → ℕ), k + 1 ≤ max 3 (H+1) ∧ v 0 = c ∧
      (∀ i : ℕ, i ≤ k → 0 < v i ∧ c ∣ v i) ∧
      (∀ i : ℕ, i < k → ¬Nat.Coprime (v i) (v (i+1)) ∧ ExpDiffOne (v i) (v (i+1))) ∧
      ¬Nat.Coprime (v k) m ∧ ExpDiffOne (v k) m := by
  have he := hH c (Finset.mem_insert_self _ _)
  let r := max (H - 1) (if c ∣ m then 1 else 2)
  let t := delay (m.factorization c)
  let k := r + (r - t) % 2
  have hr : r ≤ k := Nat.le_add_right _ _
  have ht0 : t ≤ r := by
    unfold r t delay
    split <;> split <;> omega
  have ht : (k - t) % 2 = 0 := by unfold k; omega
  have hk : k + 1 ≤ max 3 (H+1) := by
    by_cases h : c ∣ m
    · simp only [k, r, if_pos h]
      omega
    · have h0 := Nat.factorization_eq_zero_of_not_dvd h
      simp only [k, r, t, delay, h0, if_neg h]
      split <;> omega
  have hlast (p : ℕ) (hp : p ∈ m.primeFactors) : last c m p ≤ k := by
    have := hH p (Finset.mem_insert_of_mem hp)
    apply le_trans _ hr
    unfold last r
    split <;> split <;> omega
  refine ⟨k, point c m k, hk, ?_, fun i _ => ⟨point_pos hc _ _ _, carries hc _ _ _⟩,
    fun i _ => neighbors hc ht i, ?_, ?_⟩
  · apply Nat.eq_of_factorization_eq (point_pos hc m k 0).ne' hc.ne_zero
    intro p
    rw [coord hc, hc.factorization]
    by_cases hpc : p = c
    · subst p
      simp [exponent, anchor]
    rw [Finsupp.single_eq_of_ne hpc]
    simp only [exponent, if_neg hpc]
    split
    · rename_i hp
      exact Nat.sub_eq_zero_of_le (hlast p hp)
    · rfl
  · by_cases h : c ∣ m
    · exact Nat.not_coprime_of_dvd_of_dvd hc.one_lt (carries hc m k k) h
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    have hpc : p ≠ c := fun h' => h (h' ▸ hd)
    have he' := hp.factorization_pos_of_dvd (show m ≠ 0 by omega) hd
    refine Nat.not_coprime_of_dvd_of_dvd hp.one_lt (Nat.dvd_of_factorization_pos ?_) hd
    rw [coord hc, exponent, if_neg hpc, if_pos (Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩),
      Nat.add_sub_cancel]
    simp only [last, h, not_false_eq_true, true_and]
    split <;> omega
  · intro p hp h
    rw [coord hc, exponent]
    split
    · rename_i hpc
      subst p
      change anchor (k - t) k = _ ∨ _ = anchor (k - t) k + 1
      unfold anchor
      have hh : t = (if 2 ≤ m.factorization c then m.factorization c - 2
        else m.factorization c) := rfl
      split at hh <;> split <;> omega
    · rename_i hpc
      have hm' : p ∈ m.primeFactors := by
        rcases h with hd | hd
        · have ha := active hc hp hd
          by_contra hn
          simp [exponent, hpc, hn] at ha
        · exact Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩
      have he' := hp.factorization_pos_of_dvd (show m ≠ 0 by omega)
        (Nat.mem_primeFactors.mp hm').2.1
      rw [if_pos hm', Nat.add_sub_cancel]
      unfold last
      split <;> omega

end PrimeWalk379442

theorem PrimeWalk379442.reachable : A379442Path.H3 := by
  intro c hc m hm
  obtain ⟨k, v, _, hv, hp, hn, hlast⟩ := PrimeWalk379442.bounded c hc m hm
    ((PrimeWalk379442.primes c m).sup (fun p => m.factorization p)) (fun _ h => Finset.le_sup h)
  exact ⟨k, v, hv, fun i hi => (hp i hi).1, hn, hlast⟩


-- Reduction oeis-a379442.R1.H2.R2.H1.R1 of step oeis-a379442.R1.H2.R2.H1
-- Credit: @HoganV

/-!

The strategy of lowering all positive valuations comes from the A379442
notes of @brennanmceachran (2575212, 2575258 and 2575362). We use
@EN1AK's merged positive and eventually_gt from the parent reduction.

If prime terms are bounded, a *single finite set* of primes suffices
for the following conclusion. For any exponent k and length L, every
sufficiently late block of L consecutive terms has a common divisor
p^k for some p in the set. In particular the high powers of a finite
set of odd primes must together cover almost all odd terms, up to
finitely many exceptions. We use a relative count so that no lower
density bound on odd terms is needed.
-/

namespace A379442Blocks

open OMA.S_oeis_a379442
open A379442Path (positive eventually_gt)

variable {a : ℕ → ℕ}

lemma val_prime {p r : ℕ} (hp : p.Prime) (hr : r.Prime) :
    p.factorization r = if r = p then 1 else 0 := by
  split_ifs with h
  · subst r; exact hp.factorization_self
  · exact Nat.factorization_eq_zero_of_not_dvd
      (fun d => h ((Nat.prime_dvd_prime_iff_eq hr hp).mp d))

lemma val_pow {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (k : ℕ) :
    (p^k).factorization r = if r = p then k else 0 := by
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, val_prime hp hr]
  split <;> simp

lemma common {x y p : ℕ} (hp : p.Prime) (dx : p ∣ x) (dy : p ∣ y) :
    ¬Nat.Coprime x y :=
  Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,dx,dy⟩

lemma has_val {x y r : ℕ} (hx : 0 < x) (hy : 0 < y) (hr : r.Prime)
    (d : r ∣ x ∨ r ∣ y) : 0 < x.factorization r ∨ 0 < y.factorization r :=
  d.imp (hr.factorization_pos_of_dvd hx.ne') (hr.factorization_pos_of_dvd hy.ne')

section Orbit

variable (ha : IsA379442 a)

include ha

lemma force {i y : ℕ} (hi : 2 ≤ i) (hy : 0 < y) (c : ¬Nat.Coprime y (a i))
    (e : ExpDiffOne (a i) y) (le : y ≤ a (i+1)) : ∃ j, 1 ≤ j ∧ a j = y := by
  by_contra! miss
  have h := (ha.2.2 (i+1) (by omega)).2 (show y ∈ _ from
    ⟨hy,fun j hj _ => miss j hj,c,e⟩)
  exact miss (i+1) (by omega) (le_antisymm h le)

/-- Subtract one from every positive exponent. This is the least
neighbour when the result is nontrivial: it divides every neighbour. -/
lemma descend {x y : ℕ} (hit : ∃ n, 1 ≤ n ∧ a n = x) (hy : 0 < y)
    (e : ∀ p : ℕ, p.Prime → y.factorization p = x.factorization p - 1) :
    ∃ n, 1 ≤ n ∧ a n = y := by
  obtain ⟨i,hi,rfl⟩ := hit
  by_cases one : y = 1
  · exact ⟨1,le_rfl,ha.1.trans one.symm⟩
  obtain ⟨p,hp,dy⟩ := Nat.exists_prime_and_dvd one
  have dx : p ∣ a i := by
    apply Nat.dvd_of_factorization_pos
    have := hp.factorization_pos_of_dvd hy.ne' dy
    rw [e p hp] at this
    omega
  have hi' : 2 ≤ i := by
    by_contra! lt
    rw [show i = 1 by omega,ha.1] at dx
    exact hp.ne_one (Nat.dvd_one.mp dx)
  apply force ha hi' hy (common hp dy dx)
  · intro r hr d
    have := has_val (positive ha hi) hy hr d
    rw [e r hr] at this ⊢
    omega
  · have hz := positive ha (by omega : 1 ≤ i+1)
    apply Nat.le_of_dvd hz
    apply (Nat.factorization_le_iff_dvd hy.ne' hz.ne').mp
    intro r
    by_cases hr : r.Prime
    · rw [e r hr]
      by_cases hd : r ∣ a i
      · have edge : ExpDiffOne (a i) (a (i+1)) := (ha.2.2 (i+1) (by omega)).1.2.2.2
        have := edge r hr (.inl hd)
        omega
      · simp [Nat.factorization_eq_zero_of_not_dvd hd]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hr]

lemma lower {i : ℕ} (hi : 1 ≤ i) :
    ∃ j, 1 ≤ j ∧ ∀ p : ℕ, p.Prime →
      (a j).factorization p = (a i).factorization p - 1 := by
  let f := Finsupp.mapRange (fun v : ℕ => v-1) (by decide) (a i).factorization
  have le : f ≤ (a i).factorization := fun p => Nat.sub_le _ _
  let y := f.prod (· ^ ·)
  have py : 0 < y := Nat.pos_of_dvd_of_pos (Nat.prod_pow_dvd_of_le_factorization le)
    (positive ha hi)
  have e (p : ℕ) (_ : p.Prime) : y.factorization p = (a i).factorization p - 1 := by
    rw [show y.factorization = f from Nat.factorization_prod_pow_eq_self_of_le_factorization le]
    rfl
  obtain ⟨j,hj,ej⟩ := descend ha ⟨i,hi,rfl⟩ py e
  exact ⟨j,hj,by rw [ej]; exact e⟩

lemma from_square {p : ℕ} (hp : p.Prime) (hit : ∃ n, 1 ≤ n ∧ a n = p^2) :
    ∃ n, 1 ≤ n ∧ a n = p := by
  apply descend ha hit hp.pos
  intro r hr
  rw [val_prime hp hr,val_pow hp hr]
  split <;> decide

/-- Every prime dividing a squarefree term is eligible for the
square move. We can force that prime when the successor is large enough. -/
lemma square_step {i p : ℕ} (hi : 2 ≤ i)
    (sf : ∀ r : ℕ, r.Prime → (a i).factorization r ≤ 1)
    (hp : p.Prime) (d : p ∣ a i) (le : p^2 ≤ a (i+1)) :
    ∃ j, 1 ≤ j ∧ a j = p := by
  have pos := positive ha (by omega : 1 ≤ i)
  apply from_square ha hp
  refine force ha hi (pow_pos hp.pos _) (common hp (dvd_pow_self _ (by decide : 2 ≠ 0)) d) ?_ le
  intro r hr hd
  have lim := sf r hr
  have h := has_val pos (pow_pos hp.pos _) hr hd
  rw [val_pow hp hr] at h ⊢
  split_ifs at h ⊢ with e
  · subst r
    have := hp.factorization_pos_of_dvd pos.ne' d
    omega
  · omega

lemma small_factor {i : ℕ} (hi : 2 ≤ i)
    (sf : ∀ r : ℕ, r.Prime → (a i).factorization r ≤ 1) :
    ∃ p : ℕ, p.Prime ∧ p ∣ a i ∧ ∃ j, 1 ≤ j ∧ a j = p := by
  obtain ⟨_,_,nc,edge⟩ := (ha.2.2 (i+1) (by omega)).1
  change ¬Nat.Coprime (a (i+1)) (a i) at nc
  change ExpDiffOne (a i) (a (i+1)) at edge
  obtain ⟨p,hp,d',d⟩ := Nat.Prime.not_coprime_iff_dvd.mp nc
  have h := edge p hp (.inl d)
  have h₁ := hp.factorization_pos_of_dvd (positive ha (by omega : 1 ≤ i)).ne' d
  have h₂ := hp.factorization_pos_of_dvd (positive ha (by omega : 1 ≤ i+1)).ne' d'
  have lim := sf p hp
  have pos := positive ha (by omega : 1 ≤ i+1)
  refine ⟨p,hp,d,square_step ha hi sf hp d (Nat.le_of_dvd pos ?_)⟩
  exact (hp.pow_dvd_iff_le_factorization pos.ne').mpr (by omega)

/-- At any sufficiently large visited value, all neighbours up to a
specified bound have to occur. The threshold is uniform in the neighbour. -/
lemma force_below (B : ℕ) :
    ∃ M, ∀ x y : ℕ, M < x → 0 < y → y ≤ B → (∃ n, 1 ≤ n ∧ a n = x) →
      ¬Nat.Coprime y x → ExpDiffOne x y → ∃ n, 1 ≤ n ∧ a n = y := by
  obtain ⟨N,hN⟩ := eventually_gt ha B
  refine ⟨(Finset.range (N+2)).sup a,?_⟩
  rintro _ y big hy le ⟨i,hi,rfl⟩ c e
  have late : N+2 ≤ i := by
    by_contra! early
    exact big.not_ge (Finset.le_sup (f := a) (Finset.mem_range.mpr early))
  exact force ha (by omega : 2 ≤ i) hy c e (le.trans (hN _ (by omega) (by omega)).le)

end Orbit

lemma tagged {x p q r : ℕ} (hx : 0 < x) (sf : ∀ t : ℕ, t.Prime → x.factorization t ≤ 1)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (d : p ∣ x) (dq : ¬q ∣ x)
    (dr : ¬r ∣ x) (qr : q ≠ r) : ExpDiffOne x (p^2*q*r) := by
  intro t ht hd
  have vp := hp.factorization_pos_of_dvd hx.ne' d
  have vq := Nat.factorization_eq_zero_of_not_dvd dq
  have vr := Nat.factorization_eq_zero_of_not_dvd dr
  have lim := sf t ht
  have pos := has_val hx (show 0 < p^2*q*r from
    Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos _) hq.pos) hr.pos) ht hd
  rw [Nat.factorization_mul (mul_ne_zero (pow_ne_zero _ hp.ne_zero) hq.ne_zero) hr.ne_zero,
    Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hq.ne_zero,
    Finsupp.add_apply,Finsupp.add_apply,val_pow hp ht,val_prime hq ht,val_prime hr ht] at pos ⊢
  have pq : p ≠ q := fun h => dq (h ▸ d)
  have pr : p ≠ r := fun h => dr (h ▸ d)
  split_ifs at pos ⊢ <;> subst_vars <;> omega

lemma swap {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) : ExpDiffOne (p^2*q*r) (p*q^2) := by
  apply A379442Path.fresh_left
    (Nat.mul_pos (pow_pos hp.pos _) hq.pos) hr
  · simp [hr.dvd_mul, pow_two, Nat.prime_dvd_prime_iff_eq hr hp,
      Nat.prime_dvd_prime_iff_eq hr hq, pr.symm, qr.symm]
  · simp [hr.dvd_mul, pow_two, Nat.prime_dvd_prime_iff_eq hr hp,
      Nat.prime_dvd_prime_iff_eq hr hq, pr.symm, qr.symm]
  intro t ht hd
  have pos := has_val (Nat.mul_pos (pow_pos hp.pos _) hq.pos)
    (Nat.mul_pos hp.pos (pow_pos hq.pos _)) ht hd
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hq.ne_zero,
    Nat.factorization_mul hp.ne_zero (pow_ne_zero _ hq.ne_zero),
    Finsupp.add_apply,Finsupp.add_apply,val_pow hp ht,val_prime hq ht,
    val_pow hq ht,val_prime hp ht] at pos ⊢
  split_ifs at pos ⊢ <;> omega

section Bounded

variable (ha : IsA379442 a) {T : ℕ}
    (bound : ∀ q : ℕ, q.Prime → (∃ j, 1 ≤ j ∧ a j = q) → q < T)

include ha bound

/-- If prime terms are bounded, so are the indices of squarefree
terms. At such a late term x, pick a shared prime p with the next term.
For large missing primes q and r, the path x, p²qr, pq², q forces q:
choose q first, then r above the threshold for all p < T. -/
lemma squarefree_cutoff :
    ∃ N, ∀ i ≥ N, ∃ p : ℕ, p.Prime ∧ 1 < (a i).factorization p := by
  obtain ⟨q,tq,hq⟩ := Nat.exists_infinite_primes T
  obtain ⟨M,f⟩ := force_below ha (T*q^2)
  obtain ⟨r,br,hr⟩ := Nat.exists_infinite_primes (M+q+1)
  obtain ⟨N,hN⟩ := eventually_gt ha (max (T^2*q*r) (max (q^2) (r^2)))
  refine ⟨N+2, fun i hi => ?_⟩
  by_contra! sf
  have late := hN (i+1) (by omega) (by omega)
  obtain ⟨p,hp,d,hit⟩ := small_factor ha (by omega : 2 ≤ i) sf
  have pt := bound p hp hit
  have dq : ¬ q ∣ a i := fun h => tq.not_gt
    (bound q hq (square_step ha (by omega : 2 ≤ i) sf hq h (by omega)))
  have dr : ¬ r ∣ a i := by
    intro h
    have := bound r hr (square_step ha (by omega : 2 ≤ i) sf hr h (by omega))
    omega
  have dx : p ∣ p^2*q*r := dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_pow_self p (by decide : 2 ≠ 0)) _) _
  have pq := pt.trans_le tq
  have pos := Nat.mul_pos (pow_pos hp.pos 2) hq.pos
  have hit₁ : ∃ j, 1 ≤ j ∧ a j = p^2*q*r := by
    apply force ha (by omega : 2 ≤ i) (Nat.mul_pos pos hr.pos) (common hp dx d)
    · exact tagged (positive ha (by omega : 1 ≤ i)) sf hp hq hr d dq dr (by omega)
    · have le := Nat.mul_le_mul_right r (Nat.mul_le_mul_right q (Nat.pow_le_pow_left pt.le 2))
      exact le.trans (by omega)
  have hit₂ : ∃ j, 1 ≤ j ∧ a j = p*q^2 := by
    have gt := Nat.le_mul_of_pos_left r pos
    exact f _ _ (by omega) (Nat.mul_pos hp.pos (pow_pos hq.pos _))
      (Nat.mul_le_mul_right _ pt.le) hit₁ (common hp (dvd_mul_right _ _) dx)
      (swap hp hq hr pq.ne (by omega) (by omega))
  apply tq.not_gt
  apply bound q hq
  apply descend ha hit₂ hq.pos
  intro t ht
  rw [Nat.factorization_mul hp.ne_zero (pow_ne_zero _ hq.ne_zero), Finsupp.add_apply,
    val_prime hq ht,val_prime hp ht,val_pow hq ht]
  split_ifs <;> omega

/-- Under the same assumption, the visited values of any fixed
bounded height (maximum prime exponent) form a bounded set.

Indeed, let b be obtained by lowering x once. If b comes from a bounded
set, choose a prime q beyond the bound. We can offer bq if q is absent
from x, and bq² if it occurs. In the latter case lower the offer once.
Either option recovers a q-carrier of lower height. -/
lemma low_values (k : ℕ) :
    ∃ B : ℕ, ∀ i, 1 ≤ i → (∀ p : ℕ, p.Prime → (a i).factorization p ≤ k+1) →
      a i ≤ B := by
  induction k with
  | zero =>
    obtain ⟨N,hN⟩ := squarefree_cutoff ha bound
    refine ⟨(Finset.range N).sup a,fun i _ sf => ?_⟩
    by_cases late : N ≤ i
    · obtain ⟨p,hp,big⟩ := hN i late
      exact (big.not_ge (sf p hp)).elim
    · exact Finset.le_sup (f := a) (Finset.mem_range.mpr (by omega))
  | succ k ih =>
    obtain ⟨B,hB⟩ := ih
    obtain ⟨q,bq,hq⟩ := Nat.exists_infinite_primes (B+1)
    obtain ⟨M,f⟩ := force_below ha (B*q^2)
    refine ⟨max B M,fun i hi cap => ?_⟩
    by_contra! big
    have heavy : ∃ p : ℕ, p.Prime ∧ 1 < (a i).factorization p := by
      by_contra! sf
      have := hB i hi (fun p hp => (sf p hp).trans (by omega))
      omega
    obtain ⟨p,hp,hp₂⟩ := heavy
    obtain ⟨j,hj,core⟩ := lower ha hi
    have low (r : ℕ) (hr : r.Prime) : (a j).factorization r ≤ k+1 := by
      rw [core r hr]
      have := cap r hr
      omega
    have bj := hB j hj low
    have nd : ¬q ∣ a j := fun d => (show B < q from bq).not_ge
      ((Nat.le_of_dvd (positive ha hj) d).trans bj)
    have vj := Nat.factorization_eq_zero_of_not_dvd nd
    have qi : (a i).factorization q ≤ 1 := by
      have := core q hq
      omega
    let t := (a i).factorization q + 1
    let y := a j * q^t
    have ty : 1 ≤ t ∧ t ≤ 2 := by unfold t; omega
    have hy : 0 < y := Nat.mul_pos (positive ha hj) (pow_pos hq.pos _)
    have ey (r : ℕ) (hr : r.Prime) :
        y.factorization r = (a j).factorization r + if r = q then t else 0 := by
      rw [show y = a j * q^t from rfl,
        Nat.factorization_mul (positive ha hj).ne' (pow_ne_zero _ hq.ne_zero),
        Finsupp.add_apply,val_pow hq hr]
    have hit : ∃ n, 1 ≤ n ∧ a n = y := by
      apply f (a i) y (by omega) hy (Nat.mul_le_mul bj (Nat.pow_le_pow_right hq.pos ty.2))
        ⟨i,hi,rfl⟩
      · have dp : p ∣ a j := Nat.dvd_of_factorization_pos (by rw [core p hp]; omega)
        exact common hp (dvd_mul_of_dvd_left dp _) (Nat.dvd_of_factorization_pos (by omega))
      · intro r hr hd
        have h := has_val (positive ha hi) hy hr hd
        rw [ey r hr] at h ⊢
        by_cases rq : r = q
        · subst r
          simp [vj,t]
        · rw [if_neg rq,core r hr] at h ⊢
          omega
    obtain ⟨n,hn,en⟩ := hit
    have val (r : ℕ) (hr : r.Prime) :
        (a n).factorization r = (a j).factorization r + if r = q then t else 0 :=
      by rw [en,ey r hr]
    have contradiction (s : ℕ) (hs : 1 ≤ s)
        (hc : ∀ r : ℕ, r.Prime → (a s).factorization r ≤ k+1)
        (pos : 0 < (a s).factorization q) : False := by
      have := Nat.le_of_dvd (positive ha hs) (Nat.dvd_of_factorization_pos pos.ne')
      have := hB s hs hc
      omega
    by_cases u : t = 1
    · apply contradiction n hn
      · intro r hr
        rw [val r hr]
        by_cases rq : r = q
        · subst r; simp [vj,u]
        · simpa [rq] using low r hr
      · simp [val q hq,u]
    · obtain ⟨s,hs,es⟩ := lower ha hn
      apply contradiction s hs
      · intro r hr
        rw [es r hr,val r hr]
        have := low r hr
        by_cases rq : r = q
        · subst r; rw [if_pos rfl,vj]; omega
        · rw [if_neg rq]; omega
      · rw [es q hq,val q hq,if_pos rfl,vj]
        omega

end Bounded

section Windows

variable (ha : IsA379442 a)
include ha

lemma lower_iterate {i : ℕ} (hi : 1 ≤ i) (k : ℕ) :
    ∃ j, 1 ≤ j ∧ ∀ p : ℕ, p.Prime →
      (a j).factorization p = (a i).factorization p - k := by
  induction k with
  | zero => exact ⟨i,hi,fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨j,hj,ej⟩ := ih
    obtain ⟨s,hs,es⟩ := lower ha hj
    exact ⟨s,hs,fun p hp => by rw [es p hp,ej p hp,Nat.sub_sub]⟩

/-- A prime power can lose at most one exponent per step, including
the step on which its prime disappears. -/
lemma persistence {p i : ℕ} (hp : p.Prime) (hi : 2 ≤ i) (j : ℕ) :
    (a i).factorization p ≤ (a (i+j)).factorization p + j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    by_cases d : p ∣ a (i+j)
    · have edge : ExpDiffOne (a (i+j)) (a (i+j+1)) :=
        (ha.2.2 (i+j+1) (by omega)).1.2.2.2
      have := edge p hp (.inl d)
      rw [← Nat.add_assoc i j 1]
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd d] at ih
      omega

variable {T : ℕ}
    (bound : ∀ q : ℕ, q.Prime → (∃ j, 1 ≤ j ∧ a j = q) → q < T)
include bound

/-- The same prime works over the entire window. Only the cutoff N,
not the set of primes, depends on the desired power and window size. -/
lemma blocks :
    ∃ B : ℕ, ∀ k L : ℕ, ∃ N : ℕ, ∀ i ≥ N, ∃ p ≤ B, p.Prime ∧
      ∀ j ≤ L, p^k ∣ a (i+j) := by
  obtain ⟨B,hB⟩ := low_values ha bound 0
  refine ⟨B, fun k L => ?_⟩
  obtain ⟨M,hM⟩ := low_values ha bound (k+L)
  obtain ⟨N,hN⟩ := eventually_gt ha M
  refine ⟨N+2,fun i hi => ?_⟩
  have pos := positive ha (by omega : 1 ≤ i)
  have heavy : ∃ r : ℕ, r.Prime ∧ k+L+1 < (a i).factorization r := by
    by_contra! cap
    exact (hN i (by omega) (by omega)).not_ge (hM i (by omega) cap)
  obtain ⟨r,hr,high⟩ := heavy
  have mr : r ∈ (a i).primeFactors := Nat.mem_primeFactors.mpr
    ⟨hr,Nat.dvd_of_factorization_pos (by omega),pos.ne'⟩
  obtain ⟨p,mp,eq⟩ := Finset.exists_mem_eq_sup (a i).primeFactors ⟨r,mr⟩
    (a i).factorization
  have hp := (Nat.mem_primeFactors.mp mp).1
  have hrp : (a i).factorization r ≤ (a i).factorization p :=
    eq ▸ Finset.le_sup (f := (a i).factorization) mr
  obtain ⟨s,hs,es⟩ := lower_iterate ha (by omega : 1 ≤ i) ((a i).factorization p - 1)
  have sf (t : ℕ) (ht : t.Prime) : (a s).factorization t ≤ 1 := by
    rw [es t ht]
    by_cases d : t ∣ a i
    · have mt := Nat.mem_primeFactors.mpr ⟨ht,d,pos.ne'⟩
      have := Finset.le_sup (f := (a i).factorization) mt
      omega
    · simp [Nat.factorization_eq_zero_of_not_dvd d]
  have dp : p ∣ a s := Nat.dvd_of_factorization_pos (by rw [es p hp]; omega)
  have small := (Nat.le_of_dvd (positive ha hs) dp).trans (hB s hs sf)
  refine ⟨p,small,hp,fun j hj => ?_⟩
  apply (hp.pow_dvd_iff_le_factorization (positive ha (by omega : 1 ≤ i+j)).ne').mpr
  have := persistence ha hp (by omega : 2 ≤ i) j
  omega

end Windows
end A379442Blocks

namespace A379442
open OMA.S_oeis_a379442 Finset
open A379442Path
open A379442Blocks (blocks)

theorem largePrimes
    (families : ∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p) → Nonempty (Family P)) :
    H1 := by
  intro a ha T
  by_contra miss
  have h : ∀ q : ℕ, q.Prime → (∃ i, 1 ≤ i ∧ a i = q) → q < T := by
    rintro q hq ⟨i,hi,he⟩
    exact lt_of_not_ge (fun ht ↦ miss ⟨q,i,ht,hq,hi,he⟩)
  obtain ⟨B,hB⟩ := blocks ha h
  let P := (range (B+1)).filter Nat.Prime
  obtain ⟨F⟩ := families P (fun p hp ↦ (mem_filter.mp hp).2)
  apply F.noEscape ha
  intro t
  obtain ⟨k,hk⟩ := exists_nat_gt t
  obtain ⟨N,hN⟩ := hB (k+2) 0
  refine ⟨N+1,fun i hi ↦ ?_⟩
  obtain ⟨p,hp,hpr,hpow⟩ := hN i (by omega)
  have hiv : k+2 ≤ (a i).factorization p :=
    (hpr.pow_dvd_iff_le_factorization (pos ha (by omega : 1 ≤ i)).ne').mp (hpow 0 le_rfl)
  have pi : p ∈ P := mem_filter.mpr ⟨mem_range.mpr (by omega),hpr⟩
  have pl : (k:ℝ) ≤ ht p (a i) := by
    unfold ht
    exact_mod_cast (show k ≤ (a i).factorization p - 2 by omega)
  exact hk.trans_le (pl.trans
    (single_le_sum (f := fun q ↦ ht q (a i)) (fun q _ ↦ termNN q _) pi))

/-- The remaining input is a family of weights satisfying the pointwise
    inequality and boundedness conditions. No sequence appears in that input. -/
theorem ofFamilies
    (families : ∀ P : Finset ℕ, (∀ p ∈ P, Nat.Prime p) → Nonempty (Family P)) :
    ∀ a : ℕ → ℕ, IsA379442 a →
    Set.InjOn a {n | 1 ≤ n} ∧ ∀ m : ℕ, 0 < m → ∃ n, 1 ≤ n ∧ a n = m := by
  intro a ha
  refine ⟨inj ha, ?_⟩
  intro m hm
  by_cases he : m = 1
  · exact ⟨1,le_rfl,ha.1.trans he.symm⟩
  apply force_occurs ha hm
  intro K
  obtain ⟨n,hn,hc,hx⟩ := recurring (largePrimes families)
    A379H2.main' PrimeWalk379442.reachable a ha m (by omega) (max 2 K)
  exact ⟨n,(max_le_iff.mp hn).2,(max_le_iff.mp hn).1,hc,hx⟩
end A379442



namespace A379442.Inverse
open Finset
open scoped Classical
noncomputable section

def prodN (S : Finset ℕ) : ℕ := ∏ p ∈ S, p
def primes (S : Finset ℕ) : Prop := ∀ p ∈ S, Nat.Prime p
def dens (S : Finset ℕ) : ℝ := ∏ p ∈ S, (1 - 1 / (p:ℝ))
def avoid (S : Finset ℕ) (n : ℕ) :=
  (Icc 1 n).filter (fun j ↦ ∀ p ∈ S, ¬ p ∣ j)

variable {S T : Finset ℕ}

lemma prodN_pos (hs : primes S) : 0 < prodN S :=
  prod_pos (fun p hp ↦ (hs p hp).pos)

lemma dens_nonneg (hs : primes S) : 0 ≤ dens S := by
  apply prod_nonneg
  intro p hp
  have h : (1:ℝ) ≤ p := by exact_mod_cast (hs p hp).pos
  exact sub_nonneg.mpr (div_le_self (by norm_num) h)

lemma dens_le (hs : primes S) : dens S ≤ 1 := by
  apply prod_le_one
  · intro p hp
    have h : (1:ℝ) ≤ p := by exact_mod_cast (hs p hp).pos
    exact sub_nonneg.mpr (div_le_self (by norm_num) h)
  · intro p _
    exact sub_le_self _ (by positivity)

lemma card_step (hs : primes S) {q : ℕ} (hq : q.Prime) (hn : q ∉ S) (n : ℕ) :
    #(avoid (insert q S) n) + #(avoid S (n / q)) = #(avoid S n) := by
  have h₁ : avoid (insert q S) n = (avoid S n).filter (fun j ↦ ¬ q ∣ j) := by
    ext j
    simp only [avoid,mem_filter,mem_Icc,forall_mem_insert]
    tauto
  have h₂ : (avoid S n).filter (fun j ↦ q ∣ j) =
      (avoid S (n/q)).image (fun j ↦ j*q) := by
    ext j
    constructor
    · intro hj
      obtain ⟨hmem,hd⟩ := mem_filter.mp hj
      obtain ⟨hR,hA⟩ := mem_filter.mp hmem
      obtain ⟨hl,hh⟩ := mem_Icc.mp hR
      obtain ⟨k,hk⟩ := hd
      subst j; rw [mul_comm q k] at hh hA hl ⊢
      refine mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,(Nat.le_div_iff_mul_le hq.pos).mpr hh⟩,?_⟩,rfl⟩
      · by_contra! h
        have : k = 0 := by omega
        simp [this] at hl
      · intro p hp hd
        exact hA p hp (dvd_mul_of_dvd_left hd _)
    · intro hj
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
      obtain ⟨hr,ha⟩ := mem_filter.mp hk
      obtain ⟨hl,hh⟩ := mem_Icc.mp hr
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
        ⟨Nat.mul_pos hl hq.pos,(Nat.le_div_iff_mul_le hq.pos).mp hh⟩,?_⟩,dvd_mul_left _ _⟩
      intro p hp h
      rcases (hs p hp).dvd_mul.mp h with hk'|hh'
      · exact ha p hp hk'
      · exact hn (((Nat.prime_dvd_prime_iff_eq (hs p hp) hq).mp hh') ▸ hp)
  have h₃ : Function.Injective (fun j : ℕ ↦ j*q) :=
    fun _ _ h ↦ Nat.eq_of_mul_eq_mul_right hq.pos h
  rw [h₁,←card_image_of_injective (avoid S (n/q)) h₃,←h₂,add_comm]
  exact card_filter_add_card_filter_not (s := avoid S n) (fun j ↦ q ∣ j)

lemma count_error (hs : primes S) (n : ℕ) :
    |(#(avoid S n) : ℝ) - n * dens S| ≤ 2 ^ #S - 1 := by
  induction S using Finset.induction_on generalizing n with
  | empty => simp [avoid,dens]
  | @insert q S hn ih =>
    have hq : Nat.Prime q := hs q (mem_insert_self _ _)
    have ht : primes S := fun p hp ↦ hs p (mem_insert_of_mem hp)
    have c := card_step ht hq hn n
    have cc : (#(avoid (insert q S) n) : ℝ) + #(avoid S (n/q)) = #(avoid S n) :=
      by exact_mod_cast c
    have hdiv : (↑(n/q:ℕ):ℝ) ≤ (n:ℝ)/q := by
      apply (le_div_iff₀ (by exact_mod_cast hq.pos : (0:ℝ) < q)).mpr
      exact_mod_cast Nat.div_mul_le_self n q
    have hdiv' : (n:ℝ)/q < (↑(n/q:ℕ):ℝ)+1 := by
      apply (div_lt_iff₀ (by exact_mod_cast hq.pos : (0:ℝ) < q)).mpr
      exact_mod_cast (Nat.div_lt_iff_lt_mul hq.pos).mp (Nat.lt_succ_self _)
    have h1 : 0 ≤ ((n:ℝ)/q - ↑(n/q:ℕ)) * dens S :=
      mul_nonneg (sub_nonneg.mpr hdiv) (dens_nonneg ht)
    have h2 : ((n:ℝ)/q - ↑(n/q:ℕ)) * dens S ≤ 1 :=
      (mul_le_of_le_one_left (dens_nonneg ht) (by linarith)).trans (dens_le ht)
    have hf : dens (insert q S) = (1 - 1/(q:ℝ))*dens S := prod_insert hn
    have hff : (n:ℝ)*dens (insert q S) = n*dens S - (n:ℝ)/q * dens S := by
      rw [hf]
      ring
    rw [hff,card_insert_of_notMem hn,pow_succ]
    obtain ⟨a,b⟩ := abs_le.mp (ih ht n)
    obtain ⟨d,e⟩ := abs_le.mp (ih ht (n/q))
    exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma factorBound (hs : primes S) :
    16 ^ #S ≤ 16 ^ 16 * prodN S := by
  let B := S.filter (fun p ↦ p < 16)
  have hB : B ⊆ S := filter_subset _ _
  have k : #B ≤ 16 := by
    have h : B ⊆ range 16 := fun p hp ↦ mem_range.mpr (mem_filter.mp hp).2
    simpa using card_le_card h
  have hp : 16 ^ #(S \ B) ≤ prodN (S \ B) := by
    unfold prodN
    rw [←prod_const]
    apply prod_le_prod'
    intro p h
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp h
    exact le_of_not_gt (fun he ↦ h₂ (mem_filter.mpr ⟨h₁,he⟩))
  have hle : prodN (S \ B) ≤ prodN S := by
    have hpos := prodN_pos (S:=B) (fun p h ↦ hs p (hB h))
    exact (Nat.le_mul_of_pos_right _ hpos).trans (prod_sdiff (f:=fun p ↦ p) hB).le
  calc
    _ = 16 ^ #B * 16 ^ #(S \ B) := by rw [←pow_add,add_comm,card_sdiff_add_card_eq_card hB]
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) k) (hp.trans hle)

def score (S T : Finset ℕ) : ℝ :=
  (#(avoid T (prodN T / prodN (S \ T))) : ℝ) / (prodN T : ℝ)

lemma scoreBound (hs : primes S) (ht : T ⊆ S) :
    score S T ≤ dens T / (prodN (S \ T) : ℝ) + 4^16 / (2^#S : ℝ) := by
  have ht' : primes T := fun p hp ↦ hs p (ht hp)
  have hu := prodN_pos ht'
  have hd := prodN_pos (S:=S \ T) (fun p hp ↦ hs p (mem_sdiff.mp hp).1)
  have hU : (0:ℝ) < prodN T := by exact_mod_cast hu
  have hD : (0:ℝ) < prodN (S \ T) := by exact_mod_cast hd
  by_cases h : prodN T < prodN (S \ T)
  · have he : avoid T (prodN T / prodN (S \ T)) = ∅ := by
      simp [Nat.div_eq_of_lt h, avoid]
    unfold score
    rw [he, card_empty, Nat.cast_zero,zero_div]
    exact add_nonneg (div_nonneg (dens_nonneg ht') hD.le) (by positivity)
  have hp : prodN S ≤ prodN T * prodN T := by
    calc
      _ = prodN (S \ T)*prodN T := (prod_sdiff (f:=fun p ↦ p) ht).symm
      _ ≤ _ := Nat.mul_le_mul_right _ (le_of_not_gt h)
  have hf : (4:ℕ)^#S ≤ 4^16 * prodN T := by
    have h2 : (4^#S:ℕ)^2 ≤ (4^16 * prodN T)^2 := by
      rw [mul_pow,←pow_mul,←pow_mul,mul_comm #S 2,mul_comm 16 2,pow_mul,pow_mul]
      simpa only [show (4:ℕ)^2 = 16 from rfl, sq] using
        (factorBound hs).trans (Nat.mul_le_mul_left _ hp)
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _) h2
  have hpow : (2:ℝ)^#T / prodN T ≤ 4^16 / (2:ℝ)^#S := by
    rw [div_le_div_iff₀ hU (by positivity)]
    apply le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (card_le_card ht)) (by positivity))
    rw [←mul_pow,show (2:ℝ)*2=4 by norm_num]
    exact_mod_cast hf
  have hc := (abs_le.mp (count_error ht' (prodN T / prodN (S \ T)))).2
  have hn : (↑(prodN T / prodN (S \ T):ℕ) : ℝ) ≤ (prodN T : ℝ) / prodN (S \ T) := by
    rw [le_div_iff₀ hD]
    exact_mod_cast Nat.div_mul_le_self _ _
  have hm := mul_le_mul_of_nonneg_right hn (dens_nonneg ht')
  apply le_trans _ (add_le_add le_rfl hpow)
  unfold score
  rw [←sub_le_iff_le_add,←sub_div,div_le_iff₀ hU]
  rw [div_mul_eq_mul_div, mul_comm (dens T), ←div_mul_eq_mul_div]
  linarith

lemma totalBound (hs : primes S) :
    ∑ T ∈ S.powerset, score S T ≤ 1 + 4^16 := by
  apply le_trans (sum_le_sum (fun T h ↦ scoreBound hs (mem_powerset.mp h)))
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  have h : (∑ T ∈ S.powerset, dens T / (prodN (S \ T) : ℝ)) = 1 := by
    have hv := prod_add (fun p : ℕ ↦ (1:ℝ) - 1/p) (fun p ↦ (1:ℝ)/p) S
    simp only [sub_add_cancel,prod_const_one,prod_div_distrib] at hv
    unfold prodN dens
    simp only [Nat.cast_prod,div_eq_mul_inv] at *
    simpa using hv.symm
  rw [h,mul_div_cancel₀ _ (by positivity : (2:ℝ)^#S ≠ 0)]


def num (n z : ℕ) : ℕ := n / Nat.gcd n z
def den (n z : ℕ) : ℕ := z / Nat.gcd n z
def ps (p n : ℕ) := n.primeFactors.erase p

lemma primeSet (p n : ℕ) : primes (ps p n) :=
  fun _ h ↦ (Nat.mem_primeFactors.mp (mem_erase.mp h).2).1

structure Valid (p n z : ℕ) : Prop where
  hn : 0 < n
  hz : 0 < z
  small : z < n
  same : n.factorization p = z.factorization p
  change : ∀ q : ℕ, q.Prime → q ≠ p → q ∣ n →
    n.factorization q = z.factorization q + 1 ∨ z.factorization q = n.factorization q + 1

variable {p n z : ℕ}

lemma eq_cross (n z : ℕ) : z * num n z = n * den n z := by
  let d := Nat.gcd n z
  have h : n = num n z * d := (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
  have k : z = den n z * d := (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
  calc
    _ = (den n z * d) * num n z := by exact congrArg (· * num n z) k
    _ = (num n z * d) * den n z := by ring
    _ = _ := by exact congrArg (· * den n z) h.symm

lemma pos_num (z : ℕ) (h : 0 < n) : 0 < num n z :=
  Nat.div_pos (Nat.le_of_dvd h (Nat.gcd_dvd_left n z)) (Nat.gcd_pos_of_pos_left z h)

lemma pos_den (h : 0 < z) (n : ℕ) : 0 < den n z :=
  Nat.div_pos (Nat.le_of_dvd h (Nat.gcd_dvd_right n z)) (Nat.gcd_pos_of_pos_right n h)

lemma num_f (v : Valid p n z) (q : ℕ) :
    (num n z).factorization q = n.factorization q - z.factorization q := by
  rw [num,Nat.factorization_div (Nat.gcd_dvd_left _ _),
    Nat.factorization_gcd v.hn.ne' v.hz.ne',Finsupp.tsub_apply,Finsupp.inf_apply]
  omega

lemma den_f (v : Valid p n z) (q : ℕ) :
    (den n z).factorization q = z.factorization q - n.factorization q := by
  rw [den,Nat.factorization_div (Nat.gcd_dvd_right _ _),
    Nat.factorization_gcd v.hn.ne' v.hz.ne',Finsupp.tsub_apply,Finsupp.inf_apply]
  omega

lemma subset (v : Valid p n z) : (num n z).primeFactors ⊆ ps p n := by
  intro q hq
  obtain ⟨hpr,hd,hn⟩ := Nat.mem_primeFactors.mp hq
  have h := hpr.factorization_pos_of_dvd hn hd
  rw [num_f v] at h
  rw [ps,mem_erase,Nat.mem_primeFactors]
  refine ⟨?_,hpr,Nat.dvd_of_factorization_pos (by omega),v.hn.ne'⟩
  rintro rfl
  have := v.same
  omega

lemma prodeq (v : Valid p n z) : prodN (num n z).primeFactors = num n z := by
  apply Nat.prod_primeFactors_of_squarefree
  apply (Nat.squarefree_iff_factorization_le_one (pos_num z v.hn).ne').mpr
  intro q
  rw [num_f v]
  by_cases h : q.Prime
  · by_cases he : q = p
    · rw [he,v.same]
      omega
    by_cases hd : q ∣ n
    · have := v.change q h he hd
      omega
    rw [Nat.factorization_eq_zero_of_not_dvd hd]
    omega
  rw [Nat.factorization_eq_zero_of_not_prime n h]
  omega

def complement (p n z : ℕ) := prodN (ps p n \ (num n z).primeFactors)

lemma comp_pos (p n z : ℕ) : 0 < complement p n z :=
  prodN_pos (S:=ps p n \ (num n z).primeFactors)
    (fun _ h ↦ primeSet _ _ _ (mem_sdiff.mp h).1)

lemma den_dvd (v : Valid p n z) : complement p n z ∣ den n z := by
  let U := ps p n \ (num n z).primeFactors
  have hu : primes U := fun q h ↦ primeSet p n _ (mem_sdiff.mp h).1
  have hfac : (complement p n z).primeFactors = U := Nat.primeFactors_prod hu
  change prodN U ∣ den n z
  rw [prodN,←hfac,Nat.prod_primeFactors_dvd_iff (pos_den v.hz n).ne',hfac]
  intro q h
  obtain ⟨hs,hnot⟩ := mem_sdiff.mp h
  obtain ⟨hne,hm⟩ := mem_erase.mp hs
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hm
  have ht : (num n z).factorization q = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    exact fun hh ↦ hnot (Nat.mem_primeFactors.mpr ⟨hp,hh,(pos_num _ v.hn).ne'⟩)
  rw [num_f v] at ht
  have := v.change q hp hne hd
  exact Nat.mem_primeFactors.mpr ⟨hp,Nat.dvd_of_factorization_pos
    (by rw [den_f v]; omega),(pos_den v.hz n).ne'⟩

lemma den_lt (v : Valid p n z) : den n z < num n z := by
  apply Nat.lt_of_mul_lt_mul_left (a:=n)
  rw [←eq_cross]
  exact Nat.mul_lt_mul_of_pos_right v.small (pos_num _ v.hn)

lemma residue (v : Valid p n z) :
    den n z / complement p n z ∈ avoid (num n z).primeFactors
      (num n z / complement p n z) := by
  have hd := den_dvd v
  have pos : 0 < den n z / complement p n z :=
    Nat.div_pos (Nat.le_of_dvd (pos_den v.hz n) hd) (comp_pos _ _ _)
  apply mem_filter.mpr
  refine ⟨mem_Icc.mpr ⟨pos,Nat.div_le_div_right (den_lt v).le⟩,?_⟩
  intro q hq h
  have co : Nat.Coprime (num n z) (den n z) :=
    Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left z v.hn)
  obtain ⟨hp,hnum,_⟩ := Nat.mem_primeFactors.mp hq
  exact Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨q,hp,hnum,dvd_trans h (Nat.div_dvd_of_dvd hd)⟩ co

lemma indexInjective {w : ℕ} (hn : 0 < n)
    (hu : num n z = num n w) (hv : den n z = den n w) : z = w := by
  apply Nat.eq_of_mul_eq_mul_right (pos_num z hn)
  rw [eq_cross,hu,hv,eq_cross]

lemma fiberBound (U : Finset ℕ) (hU : ∀ z ∈ U, Valid p n z)
    (_ht : T ⊆ ps p n) :
    ∑ z ∈ U with (num n z).primeFactors = T, 1 / (num n z : ℝ) ≤ score (ps p n) T := by
  let A := U.filter (fun z ↦ (num n z).primeFactors = T)
  let B := avoid T (prodN T / prodN (ps p n \ T))
  have hprop : ∀ z ∈ A, Valid p n z ∧ (num n z).primeFactors = T ∧ num n z = prodN T := by
    intro z h
    obtain ⟨hz,e⟩ := mem_filter.mp h
    have he : num n z = prodN T := (prodeq (hU z hz)).symm.trans (congrArg prodN e)
    exact ⟨hU z hz,e,he⟩
  have hc : #A ≤ #B := by
    apply card_le_card_of_injOn (fun z ↦ den n z / prodN (ps p n \ T))
    · intro z hz
      obtain ⟨v,e,h⟩ := hprop z hz
      have hr := residue v
      unfold complement at hr
      rw [e,h] at hr
      exact hr
    intro z hz w hw h
    obtain ⟨vz,ez,hz'⟩ := hprop z hz
    obtain ⟨vw,ew,hw'⟩ := hprop w hw
    have hzD := den_dvd vz
    have hwD := den_dvd vw
    unfold complement at hzD hwD
    rw [ez] at hzD
    rw [ew] at hwD
    apply indexInjective vz.hn (hz'.trans hw'.symm)
    have h' := congrArg (fun t ↦ t * prodN (ps p n \ T)) h
    simpa only [Nat.div_mul_cancel hzD,Nat.div_mul_cancel hwD] using h'
  calc
    _ = ∑ _z ∈ A, 1/(prodN T : ℝ) := by
      apply sum_congr rfl
      intro z hz
      rw [(hprop z hz).2.2]
    _ = (#A : ℝ) / prodN T := by rw [sum_const,nsmul_eq_mul,mul_one_div]
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)

theorem reciprocalBound (U : Finset ℕ) (hU : ∀ z ∈ U, Valid p n z) :
    ∑ z ∈ U, 1 / (num n z : ℝ) ≤ 1 + 4^16 := by
  have h : ∀ z ∈ U, (num n z).primeFactors ∈ (ps p n).powerset :=
    fun z hz ↦ mem_powerset.mpr (subset (hU z hz))
  rw [←sum_fiberwise_of_maps_to (g:=fun z ↦ (num n z).primeFactors) h]
  exact (sum_le_sum (fun T ht ↦ fiberBound U hU (mem_powerset.mp ht))).trans
    (totalBound (primeSet p n))

theorem pairBound {L : ℕ} (U : Finset ℕ) (hn : 0 < n)
    (hU : ∀ z ∈ U, num n z ≤ L ∧ den n z ≤ L) :
    #U ≤ (L+1) * (L+1) := by
  have hh : #U ≤ #(range (L+1) ×ˢ range (L+1)) := by
    apply card_le_card_of_injOn (fun z ↦ (num n z,den n z))
    · intro z hz
      obtain ⟨hl,hr⟩ := hU z hz
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hl),mem_range.mpr (Nat.lt_succ_of_le hr)⟩
    intro z _ w _ h
    exact indexInjective hn (congrArg Prod.fst h) (congrArg Prod.snd h)
  simpa only [card_product,card_range] using hh

end
end A379442.Inverse

namespace A379442.Numerical
open OMA.S_oeis_a379442 Finset
noncomputable section
open scoped Classical

structure Patch where
  limit : ℕ
  assets : ℕ
  debts : ℕ
  points : List ℕ
  weights : List (ℕ×ℕ×ℕ×ℕ×ℕ)

def inert : Patch := ⟨0,0,0,[],[]⟩
def sheetData (p R : ℕ) : Patch :=
    match p,R with
    | 2,1 => ⟨85,51511777,0,[3,15,21],[(3,1,3,0,17456357)]⟩
    | 2,3 => ⟨29,0,31800001,[1,3,5,7,11],[(1,3,1,24791103,0),(5,3,5,0,18814827),(7,3,7,0,9583867),(3,1,3,0,28192409),(15,3,5,0,5429194),(21,3,7,0,7978398),(33,3,11,9800000,0)]⟩
    | 2,5 => ⟨13,0,1993371,[3,11],[(55,5,11,0,1993371)]⟩
    | 2,7 => ⟨21,4520466,0,[3,5,11,13,15,17,19],[(3,7,3,14055052,0),(11,7,11,0,2488678),(15,7,15,0,2223837),(19,7,19,0,3762175),(35,7,5,4781746,0),(91,7,13,0,3012220),(105,7,15,229867,0),(119,7,17,2521073,0)]⟩
    | 2,11 => ⟨61,0,2800000,[7,15],[]⟩
    | 2,13 => ⟨61,0,2040609,[15,21,23],[(21,13,21,0,410494),(23,13,23,0,1630115)]⟩
    | 2,15 => ⟨101,0,2800000,[1,3,5,7,11,13,17,19,23,29,59],[(1,15,1,1737951,0),(5,3,5,0,20808198),(11,15,11,8103310,0),(13,15,13,8166937,0),(39,15,13,9800000,0),(57,15,19,4517447,0),(69,15,23,1108536,0),(15,3,5,0,15081349),(15,5,3,1701470,0),(65,15,13,7648194,0),(85,15,17,121679,0),(115,15,23,1108536,0),(145,15,29,6640598,0),(295,15,59,787721,0),(165,15,11,9800000,0),(195,15,13,779879,0)]⟩
    | 2,17 => ⟨85,0,2773500,[21,35],[(35,17,35,0,2773500)]⟩
    | 2,19 => ⟨85,0,0,[7,13,21],[(247,19,13,332453,0)]⟩
    | 2,21 => ⟨53,0,2800000,[1,3,7,11,13,15,17,19,29,31,37],[(1,21,1,1692580,0),(7,3,7,0,14075426),(15,7,15,0,6507522),(17,21,17,1729478,0),(19,21,19,3429723,0),(29,21,29,3500109,0),(31,21,31,7431060,0),(51,21,17,9800000,0),(57,21,19,5282553,0),(93,21,31,3110889,0),(21,3,7,0,14485920),(119,21,17,2221944,0),(133,21,19,5018254,0),(203,21,29,4445722,0),(259,21,37,0,410494),(231,21,11,75176,0),(273,21,13,1810744,0),(399,21,19,9800000,0)]⟩
    | 2,23 => ⟨53,1402628,0,[11,13,37],[(37,23,37,1402628,0),(253,23,11,3032743,0)]⟩
    | 2,29 => ⟨1,0,9265037,[21,35,77,91],[]⟩
    | 2,31 => ⟨1,0,7431060,[21],[]⟩
    | 2,33 => ⟨1,0,9800000,[3],[]⟩
    | 2,35 => ⟨197,0,2800000,[5,7,17,19,29],[(7,5,7,0,7581746),(29,35,29,4781746,0),(85,35,17,1443512,0),(95,35,19,1329988,0),(35,5,7,0,2773500),(133,35,19,4781746,0)]⟩
    | 2,37 => ⟨1,0,1402628,[23],[]⟩
    | 2,39 => ⟨1,0,9800000,[15],[]⟩
    | 2,51 => ⟨1,0,9800000,[21],[]⟩
    | 2,55 => ⟨122,0,2800000,[5,11],[(55,5,11,0,1993371)]⟩
    | 2,57 => ⟨1,0,9800000,[15,21],[]⟩
    | 2,65 => ⟨1,0,7648194,[15],[]⟩
    | 2,69 => ⟨1,0,1108536,[15],[]⟩
    | 2,77 => ⟨197,0,1828548,[7,11,15,29],[(29,77,29,770962,0),(105,77,15,1828548,0),(77,7,11,0,1828548)]⟩
    | 2,85 => ⟨1,0,1565191,[15,35],[]⟩
    | 2,91 => ⟨197,0,2800000,[5,7,11,13,15,29],[(29,91,29,212220,0),(105,91,15,212220,0),(91,7,13,0,3012220),(143,91,11,212220,0),(455,91,5,212220,0)]⟩
    | 2,93 => ⟨1,0,3110889,[21],[]⟩
    | 2,95 => ⟨1,0,1329988,[35],[]⟩
    | 2,105 => ⟨1,0,2270635,[7,77,91],[]⟩
    | 2,115 => ⟨1,0,1108536,[15],[]⟩
    | 2,119 => ⟨1,0,4743017,[7,21],[]⟩
    | 2,133 => ⟨1,0,9800000,[21,35],[]⟩
    | 2,143 => ⟨1,0,212220,[91],[]⟩
    | 2,145 => ⟨1,0,6640598,[15],[]⟩
    | 2,165 => ⟨1,0,9800000,[15],[]⟩
    | 2,195 => ⟨1,0,779879,[15],[]⟩
    | 2,203 => ⟨1,0,4445722,[21],[]⟩
    | 2,231 => ⟨1,0,75176,[21],[]⟩
    | 2,247 => ⟨1,0,332453,[19],[]⟩
    | 2,253 => ⟨1,0,3032743,[23],[]⟩
    | 2,259 => ⟨589,0,0,[3,17,21],[(629,259,17,410494,0),(777,259,3,410494,0)]⟩
    | 2,273 => ⟨1,0,1810744,[21],[]⟩
    | 2,295 => ⟨1,0,787721,[15],[]⟩
    | 2,399 => ⟨1,0,9800000,[21],[]⟩
    | 2,455 => ⟨1,0,212220,[91],[]⟩
    | 2,629 => ⟨1,0,410494,[259],[]⟩
    | 2,777 => ⟨1,0,410494,[259],[]⟩
    | 3,1 => ⟨19,9360065,0,[1,2,7],[(1,1,1,10536052,0),(2,1,2,0,2318216),(7,1,7,1142229,0)]⟩
    | 3,2 => ⟨12,0,16800001,[1,2,5,7,11],[(1,2,1,39581976,0),(2,1,2,0,41900193),(5,2,5,0,14481784),(14,2,7,3151053,0),(22,2,11,21949139,0)]⟩
    | 3,5 => ⟨19,0,10936052,[2],[]⟩
    | 3,7 => ⟨10,0,5104858,[1],[]⟩
    | 3,10 => ⟨26,0,9492391,[5],[(5,2,5,0,9492391)]⟩
    | 3,14 => ⟨1,0,3151053,[2],[]⟩
    | 3,22 => ⟨1,0,21949139,[2],[]⟩
    | 5,1 => ⟨4,0,25657227,[3],[(3,1,3,0,25657227)]⟩
    | 5,2 => ⟨8,0,1367385,[7],[(7,2,7,0,1367385)]⟩
    | 5,3 => ⟨51,0,8857227,[1,2,3],[(3,1,3,0,8857227)]⟩
    | 5,6 => ⟨10,0,16800000,[3],[(3,2,3,0,16800000)]⟩
    | 5,7 => ⟨76,0,0,[2,3],[]⟩
    | 5,21 => ⟨50,0,1367385,[7],[(7,3,7,0,1367385)]⟩
    | _,_ => inert

def sheet (p R : ℕ) : Patch :=
  cond (Bool.and (Nat.ble p 5) (Nat.ble R 777)) (sheetData p R) inert

def rate (t u v : ℕ) : List (ℕ×ℕ×ℕ×ℕ×ℕ) → ℕ×ℕ
 | [] => (0,0)
 | (a,b,c,x,y)::z =>
   cond (Bool.and (Nat.beq t a) (Bool.and (Nat.beq u b) (Nat.beq v c)))
     (Nat.mul 10000000 x,Nat.mul 10000000 y) (rate t u v z)

def coupon (p r t u v : ℕ) :=
  let s := sheet p r
  cond (Bool.and (s.points.contains v) ((sheet p t).points.contains u))
    (rate t u v s.weights) (0,0)
def adjust (p r t u v : ℕ) : ℝ :=
  let a := coupon p r t u v
  (a.1:ℝ)/1000000000000000 - (a.2:ℝ)/1000000000000000

def potential (p r : ℕ) : ℝ :=
    (if p = 2 ∧ r = 11 then (-2800000) else
      if p = 2 ∧ r = 55 then (-806629) else
      if p = 3 ∧ r = 5 then (-10936052) else
      if p = 3 ∧ r = 7 then (-5104858) else
      0) / 100000000

def radicalAway (p x : ℕ) : ℕ :=
  UniqueFactorizationMonoid.radical (x / p ^ (x.factorization p))

def density (p : ℕ) : ℝ := (6 / Real.pi ^ 2) * p / (p + 1 : ℝ)


open A379442.Inverse

def smallPair (n z : ℕ) : Prop := 0 < n ∧ num n z ≤ 800 ∧ den n z ≤ 800

def charge (p x z : ℕ) : ℝ :=
  let r := radicalAway p x
  let t := radicalAway p z
  let v := num (p*z) x
  let u := den (p*z) x
  let base := if x < p*z then (1 - (x:ℝ) / (2*(p*z:ℕ) : ℝ)) / (density p * v) else 0
  let edit := if smallPair (p*z) x then min 1 (adjust p r t u v) else 0
  max 0 (base + edit)

def cost (p x z : ℕ) : ℝ :=
  if 1 < z ∧ ¬Nat.Coprime z x ∧ ExpDiffOne x z ∧ 2 ≤ x.factorization p ∧
    x.factorization p = z.factorization p + 1 ∧ x < 1000000 * p * z + 1
  then charge p x z else 0

lemma den_low {p : ℕ} (hp : p.Prime) : (1:ℝ)/10 ≤ density p := by
  have pi := Real.pi_pos
  have pp : (1:ℝ) ≤ p := by exact_mod_cast hp.pos
  have hu : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_lt_four]
  unfold density
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  nlinarith

lemma validR {p z x : ℕ} (hp : p.Prime) (hz : 0 < z) (hx : 0 < x)
    (he : ExpDiffOne z x) (hv : z.factorization p = x.factorization p + 1)
    (hs : z < p*x) : Valid p (p*x) z := by
  refine ⟨Nat.mul_pos hp.pos hx,hz,hs,?_,?_⟩
  · rw [Nat.factorization_mul hp.ne_zero hx.ne',Finsupp.add_apply,hp.factorization_self,hv,add_comm]
  intro q hq hne hd
  have hxq : q ∣ x := (hq.dvd_mul.mp hd).resolve_left
    (fun h ↦ hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h))
  rw [Nat.factorization_mul hp.ne_zero hx.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd
      (show ¬q ∣ p from fun h ↦ hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)),zero_add]
  exact (he q hq (.inr hxq)).symm

lemma reversePoint {p : ℕ} (hp : p.Prime) (x z : ℕ) :
    cost p z x ≤ (if Valid p (p*x) z then 10 * (1/(num (p*x) z : ℝ)) else 0)
      + if smallPair (p*x) z then (1:ℝ) else 0 := by
  have nn : 0 ≤ (if Valid p (p*x) z then 10 * (1/(num (p*x) z : ℝ)) else 0) +
      if smallPair (p*x) z then (1:ℝ) else 0 := by split_ifs <;> positivity
  unfold cost
  split
  next h =>
    have hx : 0 < x := by have := h.1; omega
    have hz : 0 < z := by
      by_contra! hs
      have : z = 0 := by omega
      have hf := h.2.2.2.1
      simp [this] at hf
    unfold charge
    dsimp only
    refine max_le nn (add_le_add ?_ ?_)
    · by_cases hlt : z < p*x
      · rw [if_pos hlt,if_pos (validR hp hz hx h.2.2.1 h.2.2.2.2.1 hlt)]
        have hu : 0 < (num (p*x) z : ℝ) := by
          exact_mod_cast pos_num z (Nat.mul_pos hp.pos hx)
        have hp' := den_low hp
        have hd : 0 < density p := by linarith
        have h1 : 1 - (z:ℝ)/(2*(↑(p*x:ℕ):ℝ)) ≤ 1 := sub_le_self _ (by positivity)
        apply le_trans (div_le_div_of_nonneg_right h1 (by positivity : 0 ≤ density p * ↑(num (p*x) z)))
        rw [mul_one_div,div_le_div_iff₀ (by positivity) hu]
        nlinarith
      · rw [if_neg hlt];split <;> positivity
    · split
      · exact min_le_left _ _
      · exact le_rfl
  next => exact nn

theorem reverseBound {p : ℕ} (hp : p.Prime) (x : ℕ) (U : Finset ℕ) :
    ∑ z ∈ U, cost p z x ≤ 100000000000 := by
  let V := U.filter (Valid p (p*x))
  let E := U.filter (smallPair (p*x))
  have hr := reciprocalBound (p:=p) (n:=p*x) V (fun z h ↦ (mem_filter.mp h).2)
  have hc : #E ≤ 801*801 := by
    rcases E.eq_empty_or_nonempty with h|⟨z,hz⟩
    · rw [h,card_empty];exact Nat.zero_le _
    have hn : 0 < p*x := (mem_filter.mp hz).2.1
    exact pairBound (L:=800) E hn (fun z h ↦ (mem_filter.mp h).2.2)
  apply le_trans (sum_le_sum (fun z _ ↦ reversePoint hp x z))
  rw [sum_add_distrib,←sum_filter,←sum_filter,←mul_sum,sum_const,nsmul_eq_mul,mul_one]
  have hc' : (#E : ℝ) ≤ 801*801 := by exact_mod_cast hc
  change 10 * (∑ z ∈ V, 1 / (num (p*x) z : ℝ)) + (#E : ℝ) ≤ _
  linarith

def explicit (p : ℕ) : Weights where
  w := cost p
  incoming z := range (1000000 * p * z + 1)
  nonneg x z := by
    unfold cost
    split
    · exact le_max_left _ _
    · exact le_rfl
  support x z h := by
    unfold cost at h
    split at h
    next he => exact ⟨he.1,he.2.1,he.2.2.1,mem_range.mpr he.2.2.2.2.2⟩
    next => contradiction

lemma abs_potential (p r : ℕ) : |potential p r| ≤ 100000000000 := by
  unfold potential
  split_ifs <;> norm_num

/-- The remaining arithmetic obligations. These involve only individual
    natural numbers, valuations, real logarithms and explicit finite sums. -/
def LocalBound : Prop :=
  ∀ p : ℕ, p.Prime →
    ∀ x y : ℕ, 0 < x → 0 < y → ¬Nat.Coprime y x → ExpDiffOne x y →
      3 ≤ x.factorization p →
      (Real.log y - Real.log x + 1 / 10000 - penalty x) +
        (potential p (radicalAway p y) - potential p (radicalAway p x)) ≤
      (∑ z ∈ range y, cost p x z) -
        (∑ t ∈ range (1000000*p*x + 1), if y ≤ t then cost p t x else 0)

theorem ofLocalBound (hb : LocalBound) :
    ∀ a : ℕ → ℕ, IsA379442 a →
    Set.InjOn a {n | 1 ≤ n} ∧ ∀ m : ℕ, 0 < m → ∃ n, 1 ≤ n ∧ a n = m := by
  apply ofFamilies
  intro P hP
  exact ⟨{
    prime := hP
    W := explicit
    f := fun p x ↦ potential p (radicalAway p x)
    M := 100000000000
    nonneg := by norm_num
    fBound := fun p _ x ↦ abs_potential p (radicalAway p x)
    wBound := fun p hp x ↦ reverseBound (hP p hp) x _
    ε := 1/10000
    pos := by norm_num
    pressure := fun p hp ↦ hb p (hP p hp)
  }⟩
end
end A379442.Numerical
namespace A379442.Numerical
open A379442.Inverse OMA.S_oeis_a379442 Finset UniqueFactorizationMonoid
open scoped Classical
noncomputable section

def core (x : ℕ) := x / radical x
def label (R v : ℕ) := v * Nat.gcd R v
def Allowed (p v : ℕ) := Squarefree v ∧ ¬p ∣ v

variable {x y p q R v : ℕ}

lemma allowed_pos (hv : Allowed p v) : 0 < v := Nat.pos_of_ne_zero hv.1.ne_zero
lemma label_pos (R : ℕ) (hv : 0 < v) : 0 < label R v :=
  Nat.mul_pos hv (Nat.gcd_pos_of_pos_right R hv)
lemma label_ge (R : ℕ) (hv : 0 < v) : v ≤ label R v :=
  Nat.le_mul_of_pos_right _ (Nat.gcd_pos_of_pos_right R hv)

lemma away_pos (p x : ℕ) : 0 < radicalAway p x := Nat.radical_pos _
lemma away_sq (p x : ℕ) : Squarefree (radicalAway p x) := squarefree_radical
lemma away_primes (p x : ℕ) :
    (radicalAway p x).primeFactors = x.primeFactors.erase p := by
  rw [radicalAway,Nat.primeFactors_radical,←Nat.support_factorization,
    Nat.factorization_ordCompl,Finsupp.support_erase,Nat.support_factorization]
lemma away_allowed (hp : p.Prime) (x : ℕ) : Allowed p (radicalAway p x) := by
  refine ⟨away_sq _ _, fun h ↦ ?_⟩
  have hh := Nat.mem_primeFactors.mpr ⟨hp,h,(away_pos p x).ne'⟩
  rw [away_primes] at hh
  exact (mem_erase.mp hh).1 rfl

lemma core_pos (hx : 0 < x) : 0 < core x :=
  Nat.div_pos (Nat.le_of_dvd hx radical_dvd_self) (Nat.radical_pos _)
lemma core_mul (x : ℕ) : core x * radical x = x := Nat.div_mul_cancel radical_dvd_self

lemma sf_fact (hs : Squarefree x) (q : ℕ) :
    x.factorization q = if q ∈ x.primeFactors then 1 else 0 := by
  have h := (Nat.squarefree_iff_factorization_le_one hs.ne_zero).mp hs q
  simp only [←Nat.support_factorization,Finsupp.mem_support_iff]
  split <;> omega

lemma core_fact (x q : ℕ) : (core x).factorization q = x.factorization q - 1 := by
  rw [core,Nat.factorization_div radical_dvd_self,Finsupp.tsub_apply,
    sf_fact squarefree_radical,Nat.primeFactors_radical]
  simp only [←Nat.support_factorization,Finsupp.mem_support_iff]
  split <;> omega

lemma away_fact (p x q : ℕ) :
    (radicalAway p x).factorization q =
      if q ≠ p ∧ x.factorization q ≠ 0 then 1 else 0 := by
  rw [sf_fact (away_sq _ _),away_primes]
  simp only [mem_erase,
      ←Nat.support_factorization,Finsupp.mem_support_iff]

lemma factor_label (hr : 0 < R) (hv : 0 < v) (q : ℕ) :
    (label R v).factorization q =
      v.factorization q + min (R.factorization q) (v.factorization q) := by
  rw [label,Nat.factorization_mul hv.ne' (Nat.gcd_pos_of_pos_left v hr).ne',
    Finsupp.add_apply,Nat.factorization_gcd hr.ne' hv.ne',Finsupp.inf_apply]

lemma away_mul_eq (_hp : p.Prime) (_hx : 0 < x) (he : 1 ≤ x.factorization p) :
    x = core x * (p * radicalAway p x) := by
  have h : p ∈ x.primeFactors := by
    simp only [←Nat.support_factorization,Finsupp.mem_support_iff]
    exact Nat.ne_of_gt he
  have eq : p * radicalAway p x = radical x := by
    calc
      p * radicalAway p x = p * ∏ q ∈ (radicalAway p x).primeFactors, q :=
        congrArg (p * ·) (Nat.prod_primeFactors_of_squarefree (away_sq p x)).symm
      _ = _ := by
        rw [away_primes,Nat.radical_eq_prod_primeFactors]
        exact mul_prod_erase x.primeFactors (fun r : ℕ ↦ r) h
  rw [eq,core_mul]

lemma label_support (hr : 0 < R) (hv : 0 < v) :
    (label R v).primeFactors = v.primeFactors := by
  rw [label,Nat.primeFactors_mul hv.ne' (Nat.gcd_pos_of_pos_left v hr).ne',
    Nat.primeFactors_gcd hr.ne' hv.ne']
  exact union_eq_left.mpr inter_subset_right

lemma label_injective (hr : 0 < R) {w : ℕ} (hv : Squarefree v) (hw : Squarefree w)
    (h : label R v = label R w) : v = w := by
  have hx : v.primeFactors = w.primeFactors := by
    rw [←label_support hr (Nat.pos_of_ne_zero hv.ne_zero),h,
      label_support hr (Nat.pos_of_ne_zero hw.ne_zero)]
  rw [←Nat.prod_primeFactors_of_squarefree hv,hx,Nat.prod_primeFactors_of_squarefree hw]

lemma base_divides (hx : 0 < x) (hy : 0 < y) (he : ExpDiffOne x y) :
    core x ∣ y := by
  rw [←Nat.factorization_le_iff_dvd (core_pos hx).ne' hy.ne']
  intro q
  rw [core_fact]
  by_cases h : q.Prime
  · by_cases hd : q ∣ x
    · have := he q h (.inl hd)
      omega
    rw [Nat.factorization_eq_zero_of_not_dvd hd]
    omega
  rw [Nat.factorization_eq_zero_of_not_prime x h]
  omega

lemma neighborForm (hp : p.Prime) (hx : 0 < x) (hy : 0 < y)
    (hx2 : 2 ≤ x.factorization p) (he : ExpDiffOne x y) :
    ∃ v, Allowed p v ∧
      ((x.factorization p = y.factorization p + 1 ∧
        y = core x * label (radicalAway p x) v) ∨
       (y.factorization p = x.factorization p + 1 ∧
        y = core x * (p^2 * label (radicalAway p x) v))) := by
  let t := y / core x
  have hd := base_divides hx hy he
  have ht : 0 < t := Nat.div_pos (Nat.le_of_dvd hy hd) (core_pos hx)
  have te (q : ℕ) : t.factorization q = y.factorization q - (x.factorization q - 1) := by
    unfold t
    rw [Nat.factorization_div hd,Finsupp.tsub_apply,core_fact]
  let v := radicalAway p t
  have hv : Allowed p v := away_allowed hp t
  have eq (q : ℕ) (hne : q ≠ p) : (label (radicalAway p x) v).factorization q =
      t.factorization q := by
    have alt : x.factorization q = y.factorization q + 1 ∨
        y.factorization q = x.factorization q + 1 ∨
        x.factorization q = 0 ∧ y.factorization q = 0 := by
      by_cases hq : q.Prime
      · by_cases h : q ∣ x ∨ q ∣ y
        · exact or_assoc.mp (Or.inl (he q hq h))
        push Not at h
        exact Or.inr (Or.inr ⟨Nat.factorization_eq_zero_of_not_dvd h.1,
          Nat.factorization_eq_zero_of_not_dvd h.2⟩)
      exact Or.inr (Or.inr ⟨Nat.factorization_eq_zero_of_not_prime _ hq,
        Nat.factorization_eq_zero_of_not_prime _ hq⟩)
    rw [factor_label (away_pos _ _) (allowed_pos hv)]
    unfold v
    rw [away_fact,away_fact,te]
    split_ifs <;> omega
  have np : (label (radicalAway p x) v).factorization p = 0 := by
    rw [factor_label (away_pos _ _) (allowed_pos hv),Nat.factorization_eq_zero_of_not_dvd hv.2]
    simp
  have hy' : y = core x * t := (Nat.mul_div_cancel' hd).symm
  refine ⟨v,hv,?_⟩
  rcases he p hp (.inl (Nat.dvd_of_factorization_pos (by omega))) with h|h
  · left
    refine ⟨h,hy'.trans (congrArg (core x * ·) ?_)⟩
    apply Nat.eq_of_factorization_eq ht.ne' (label_pos _ (allowed_pos hv)).ne'
    intro q
    by_cases hq : q = p
    · subst q
      rw [te,np]
      omega
    exact (eq q hq).symm
  · right
    refine ⟨h,hy'.trans (congrArg (core x * ·) ?_)⟩
    apply Nat.eq_of_factorization_eq ht.ne' (Nat.mul_pos (pow_pos hp.pos _) (label_pos _ (allowed_pos hv))).ne'
    intro q
    rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (label_pos _ (allowed_pos hv)).ne',
      Finsupp.add_apply,hp.factorization_pow,Finsupp.single_apply]
    by_cases hq : q = p
    · subst q
      rw [te,np,if_pos rfl]
      omega
    rw [if_neg (Ne.symm hq),eq q hq,zero_add]

def neighborRad (A v : ℕ) : ℕ := radical (A*v)

lemma radEqual {m n : ℕ} (he : m.primeFactors = n.primeFactors) :
    radical m = radical n := by
  rw [Nat.radical_eq_prod_primeFactors,Nat.radical_eq_prod_primeFactors,he]

lemma awayNeighbor {c : ℕ} (_hp : p.Prime) (hc : 0 < c) (hR : 0 < R) (hv : Allowed p v) :
    radicalAway p (c * label R v) = neighborRad (radicalAway p c) v := by
  unfold neighborRad
  apply radEqual
  rw [←Nat.primeFactors_radical,←show radicalAway p (c*label R v) =
    radical ((c*label R v) / p^(c*label R v).factorization p) from rfl,away_primes,
    Nat.primeFactors_mul hc.ne' (label_pos R (allowed_pos hv)).ne',
    label_support hR (allowed_pos hv),Nat.primeFactors_mul (away_pos p c).ne' hv.1.ne_zero,
    away_primes]
  ext q
  simp only [mem_erase,mem_union]
  have hnv : p ∉ v.primeFactors := fun h ↦ hv.2 (Nat.dvd_of_mem_primeFactors h)
  by_cases he : q = p
  · subst q
    simp [hnv]
  simp [he]

lemma awayMulP (hp : p.Prime) (hx : 0 < x) :
    radicalAway p (p^2*x) = radicalAway p x := by
  have hf : (radicalAway p (p^2*x)).primeFactors = (radicalAway p x).primeFactors := by
    rw [away_primes,away_primes,Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hx.ne',
      Nat.primeFactors_pow p (by decide : 2 ≠ 0),hp.primeFactors]
    ext q
    simp only [mem_erase,mem_union,mem_singleton]
    tauto
  rw [←Nat.prod_primeFactors_of_squarefree (away_sq p (p^2*x)),hf,
    Nat.prod_primeFactors_of_squarefree (away_sq p x)]

lemma downLegal (hp : p.Prime) (hx : 0 < x) (h₂ : 2 ≤ x.factorization p)
    (hv : Allowed p v) :
    let z := core x * label (radicalAway p x) v
    1 < z ∧ ¬Nat.Coprime z x ∧ ExpDiffOne x z ∧ 2 ≤ x.factorization p ∧
      x.factorization p = z.factorization p + 1 := by
  let z := core x * label (radicalAway p x) v
  have hz : 0 < z := Nat.mul_pos (core_pos hx) (label_pos _ (allowed_pos hv))
  have hf (q : ℕ) : z.factorization q = (x.factorization q - 1) + (v.factorization q +
      min (if q ≠ p ∧ x.factorization q ≠ 0 then 1 else 0) (v.factorization q)) := by
    unfold z
    rw [Nat.factorization_mul (core_pos hx).ne' (label_pos _ (allowed_pos hv)).ne',
      Finsupp.add_apply,core_fact,factor_label (away_pos _ _) (allowed_pos hv),away_fact]
  have hfp : z.factorization p = x.factorization p - 1 := by
    rw [hf,Nat.factorization_eq_zero_of_not_dvd hv.2]
    simp
  have hdp : p ∣ z := Nat.dvd_of_factorization_pos (by omega)
  have hx' : p ∣ x := Nat.dvd_of_factorization_pos (by omega)
  refine ⟨lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd hz hdp),
    Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hdp,hx'⟩,?_,h₂,by unfold z at hfp; omega⟩
  intro q hq hd
  have h := hf q
  have h1 := (Nat.squarefree_iff_factorization_le_one hv.1.ne_zero).mp hv.1 q
  have hd' : 0 < x.factorization q ∨ 0 < z.factorization q :=
    hd.imp (hq.factorization_pos_of_dvd hx.ne') (hq.factorization_pos_of_dvd hz.ne')
  change x.factorization q = z.factorization q + 1 ∨ z.factorization q = x.factorization q + 1
  by_cases hqp : q = p
  · subst q;omega
  split_ifs at h <;> omega

def scaled (p r t u v : ℕ) : ℝ :=
  let base := if u < v then (1 - (u:ℝ)/(2*v:ℝ)) / (density p * v) else 0
  let edit := if u ≤ 800 ∧ v ≤ 800 then min 1 (adjust p r t u v) else 0
  max 0 (base + edit)

lemma scaledNN (p r t u v : ℕ) : 0 ≤ scaled p r t u v := le_max_left _ _

lemma matchCharge {u c z : ℕ} (h : 1 < z ∧ ¬Nat.Coprime z x ∧ ExpDiffOne x z ∧
    2 ≤ x.factorization p ∧ x.factorization p = z.factorization p + 1)
    (hc : 0 < c) (hu : 0 < u) (hv : 0 < v) (hco : Nat.Coprime u v)
    (hx : x = c * u) (hz : p*z = c * v) :
    cost p x z = scaled p (radicalAway p x) (radicalAway p z) u v := by
  have gg : Nat.gcd (p*z) x = c := by
    rw [hx,hz,Nat.gcd_mul_left,hco.symm.gcd_eq_one,mul_one]
  have nv : num (p*z) x = v := by rw [num,gg,hz,Nat.mul_div_cancel_left _ hc]
  have du : den (p*z) x = u := by rw [den,gg,hx,Nat.mul_div_cancel_left _ hc]
  have small : smallPair (p*z) x ↔ u ≤ 800 ∧ v ≤ 800 := by
    have hn : 0 < p*z := hz.symm ▸ Nat.mul_pos hc hv
    unfold smallPair
    rw [nv,du,and_iff_right hn,and_comm]
  have cmp : x < p*z ↔ u < v := by
    rw [hx,hz,Nat.mul_lt_mul_left hc]
  have ratio : (x:ℝ)/(2*(↑(p*z:ℕ):ℝ)) = (u:ℝ)/(2*v:ℝ) := by
    rw [hx,hz]
    push_cast
    have hc' : (c:ℝ) ≠ 0 := by positivity
    field_simp
  have he : charge p x z = scaled p (radicalAway p x) (radicalAway p z) u v := by
    unfold charge scaled
    simp only [nv,du,ratio,cmp,small]
  unfold cost
  split
  · exact he
  next hn =>
    have hbig : 1000000*p*z < x := by
      by_contra! hh
      exact hn ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,Nat.lt_succ_of_le hh⟩
    have hlarge : 1000000*v < u := by
      apply Nat.lt_of_mul_lt_mul_left (a:=c)
      rw [←hx,←mul_assoc, mul_comm c, mul_assoc,←hz,←mul_assoc]
      exact hbig
    have hle : ¬u < v := by omega
    have hf : ¬(u ≤ 800 ∧ v ≤ 800) := by omega
    simp [scaled,hle,hf]

def back (R v : ℕ) := R / Nat.gcd R v

lemma back_pos (v : ℕ) (h : 0 < R) : 0 < back R v := Nat.div_pos (Nat.le_of_dvd h (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left v h)
lemma back_coprime (hr : Squarefree R) (hv : 0 < v) :
    Nat.Coprime (back R v) v := Nat.coprime_div_gcd_of_squarefree hr hv.ne'

def forward (p R A v : ℕ) := scaled p R (neighborRad A v) (back R v) v
def backward (p R A v : ℕ) := scaled p (neighborRad A v) R v (back R v)

lemma downCost (hp : p.Prime) (hx : 0 < x) (h₂ : 2 ≤ x.factorization p)
    (hv : Allowed p v) :
    cost p x (core x * label (radicalAway p x) v) =
      forward p (radicalAway p x) (radicalAway p (core x)) v := by
  let d := Nat.gcd (radicalAway p x) v
  have hdp : 0 < d := Nat.gcd_pos_of_pos_left _ (away_pos _ _)
  have he : x = core x * p * d * back (radicalAway p x) v := by
    rw [mul_assoc (core x * p) d]
    have hh : d * back (radicalAway p x) v = radicalAway p x :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    rw [hh,mul_assoc]
    exact away_mul_eq hp hx (by omega)
  have ht : p * (core x * label (radicalAway p x) v) = core x * p * d * v := by
    change p * (core x * (v*d)) = _
    ring
  rw [matchCharge (downLegal hp hx h₂ hv) (Nat.mul_pos (Nat.mul_pos (core_pos hx) hp.pos) hdp)
    (back_pos v (away_pos _ _)) (allowed_pos hv)
    (back_coprime (away_sq p x) (allowed_pos hv)) he ht,
    awayNeighbor hp (core_pos hx) (away_pos _ _) hv]
  rfl

def up (p x v : ℕ) := core x * (p^2 * label (radicalAway p x) v)
def down (p x v : ℕ) := core x * label (radicalAway p x) v

lemma upRad (hp : p.Prime) (hx : 0 < x) (hv : Allowed p v) :
    radicalAway p (up p x v) = neighborRad (radicalAway p (core x)) v := by
  unfold up
  rw [mul_left_comm,awayMulP hp (Nat.mul_pos (core_pos hx) (label_pos _ (allowed_pos hv))),
    awayNeighbor hp (core_pos hx) (away_pos _ _) hv]

lemma cost_nonneg (p x z : ℕ) : 0 ≤ cost p x z := by
  unfold cost
  split
  · exact le_max_left _ _
  · exact le_rfl

lemma upCost (hp : p.Prime) (hx : 0 < x) (h₂ : 2 ≤ x.factorization p)
    (hv : Allowed p v) :
    cost p (up p x v) x ≤ backward p (radicalAway p x) (radicalAway p (core x)) v := by
  let d := Nat.gcd (radicalAway p x) v
  have hdp : 0 < d := Nat.gcd_pos_of_pos_left _ (away_pos _ _)
  have he : p*x = core x * p^2 * d * back (radicalAway p x) v := by
    rw [mul_assoc (core x * p^2) d]
    have hh : d * back (radicalAway p x) v = radicalAway p x :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    rw [hh]
    calc
      _ = p * (core x * (p * radicalAway p x)) :=
        congrArg (p * ·) (away_mul_eq hp hx (by omega))
      _ = _ := by ring
  have ht : up p x v = core x * p^2 * d * v := by
    change core x * (p^2 * (v*d)) = _
    ring
  rcases (cost_nonneg p (up p x v) x).eq_or_lt with h|h
  · rw [←h]
    exact scaledNN _ _ _ _ _
  have h' := h
  unfold cost at h'
  split at h'
  next hcost =>
    rw [matchCharge ⟨hcost.1,hcost.2.1,hcost.2.2.1,hcost.2.2.2.1,hcost.2.2.2.2.1⟩
      (Nat.mul_pos (Nat.mul_pos (core_pos hx) (pow_pos hp.pos 2)) hdp)
      (allowed_pos hv) (back_pos v (away_pos _ _))
      (back_coprime (away_sq p x) (allowed_pos hv)).symm ht he, upRad hp hx hv]
    exact le_rfl
  next => exact False.elim ((lt_irrefl _) h')

def lowerSet (p R j : ℕ) :=
  (range j).filter (fun v ↦ Allowed p v ∧ label R v < j)
def upperSet (p R j : ℕ) :=
  (Icc 1 (1000000*R)).filter (fun v ↦ Allowed p v ∧ j ≤ p^2 * label R v)

lemma lowerBound (hp : p.Prime) (hx : 0 < x) (h₂ : 2 ≤ x.factorization p) (j : ℕ) :
    ∑ v ∈ lowerSet p (radicalAway p x) j,
        forward p (radicalAway p x) (radicalAway p (core x)) v ≤
    ∑ z ∈ range (core x*j), cost p x z := by
  let S := lowerSet p (radicalAway p x) j
  have hi : Set.InjOn (down p x) (↑S : Set ℕ) := by
    intro v hv w hw he
    exact label_injective (away_pos _ _)
      (mem_filter.mp hv).2.1.1 (mem_filter.mp hw).2.1.1
      (Nat.eq_of_mul_eq_mul_left (core_pos hx) he)
  have hs : S.image (down p x) ⊆ range (core x * j) := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    exact mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_filter.mp hv).2.2 (core_pos hx))
  calc
    _ = ∑ v ∈ S, cost p x (down p x v) := by
      apply sum_congr rfl
      intro v hv
      exact (downCost hp hx h₂ (mem_filter.mp hv).2.1).symm
    _ = ∑ z ∈ S.image (down p x), cost p x z := (sum_image hi).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun z _ _ ↦ cost_nonneg _ _ _)

lemma upperBound (hp : p.Prime) (hx : 0 < x) (h₂ : 2 ≤ x.factorization p) (j : ℕ) :
    (∑ z ∈ range (1000000*p*x+1), if core x*j ≤ z then cost p z x else 0) ≤
    ∑ v ∈ upperSet p (radicalAway p x) j,
      backward p (radicalAway p x) (radicalAway p (core x)) v := by
  let S := upperSet p (radicalAway p x) j
  let f := fun z ↦ if core x*j ≤ z then cost p z x else 0
  have hi : Set.InjOn (up p x) (↑S : Set ℕ) := by
    intro v hv w hw he
    exact label_injective (away_pos _ _)
      (mem_filter.mp hv).2.1.1 (mem_filter.mp hw).2.1.1
      (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (Nat.eq_of_mul_eq_mul_left (core_pos hx) he))
  have hs : ∀ z ∈ range (1000000*p*x+1), f z ≠ 0 → z ∈ S.image (up p x) := by
    intro z hz hn
    have hle : core x * j ≤ z := by
      by_contra h
      exact hn (if_neg h)
    have hc : cost p z x ≠ 0 := by simpa only [f,if_pos hle] using hn
    unfold cost at hc
    split at hc
    next h =>
      have hz' : 0 < z := by
        by_contra! h'
        have : z = 0 := by omega
        have hh := h.2.2.2.1
        simp [this] at hh
      have he : ExpDiffOne x z :=
        fun q hq hd ↦ (h.2.2.1 q hq hd.symm).symm
      obtain ⟨v,hv,alt⟩ := neighborForm hp hx hz' h₂ he
      rcases alt with ⟨hbad,_⟩|⟨_,heq⟩
      · have := h.2.2.2.2.1
        omega
      have h₁ : j ≤ p^2 * label (radicalAway p x) v :=
        Nat.le_of_mul_le_mul_left (hle.trans heq.le) (core_pos hx)
      have h₂' : label (radicalAway p x) v ≤ 1000000 * radicalAway p x := by
        apply Nat.le_of_mul_le_mul_left _ (pow_pos hp.pos 2)
        apply Nat.le_of_mul_le_mul_left _ (core_pos hx)
        calc
          _ = z := heq.symm
          _ ≤ 1000000 * p * x := Nat.le_of_lt_succ (mem_range.mp hz)
          _ = (1000000*p)*(core x * (p*radicalAway p x)) :=
            congrArg (1000000*p*·) (away_mul_eq hp hx (by omega))
          _ = _ := by ring
      exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_Icc.mpr
        ⟨allowed_pos hv,(label_ge _ (allowed_pos hv)).trans h₂'⟩,hv,h₁⟩,heq.symm⟩
    next => contradiction
  calc
    _ = ∑ z ∈ range (1000000*p*x+1) ∩ S.image (up p x), f z := by
      symm
      apply sum_subset inter_subset_left
      intro z hz hn
      by_contra hv
      exact hn (mem_inter.mpr ⟨hz,hs z hz hv⟩)
    _ ≤ ∑ z ∈ S.image (up p x), f z := by
      apply sum_le_sum_of_subset_of_nonneg inter_subset_right
      intro z _ _
      unfold f
      split
      · exact cost_nonneg _ _ _
      · exact le_rfl
    _ = ∑ v ∈ S, f (up p x v) := sum_image hi
    _ ≤ _ := by
      apply sum_le_sum
      intro v hv
      unfold f
      split
      · exact upCost hp hx h₂ (mem_filter.mp hv).2.1
      · exact scaledNN _ _ _ _ _

def gridBonus (p R : ℕ) : ℝ :=
  if p = 2 ∧ R = 1 then 995 / 1000 * Real.log 2 else 0

def Grid : Prop :=
  ∀ p R A v j : ℕ, p.Prime → Allowed p R → A ∣ R → Allowed p v →
    (j = label R v ∨ j = p^2 * label R v) →
    Real.log j - Real.log (p*R : ℕ) + 1/10000 - gridBonus p R +
       (potential p (neighborRad A v) - potential p R) ≤
     (∑ w ∈ lowerSet p R j, forward p R A w) -
     (∑ w ∈ upperSet p R j, backward p R A w)

lemma away_dvd (p x : ℕ) : radicalAway p (core x) ∣ radicalAway p x := by
  rw [radicalAway,Nat.radical_dvd_iff (away_pos p x).ne',←Nat.primeFactors_radical
    ((core x)/p^(core x).factorization p)]
  change (radicalAway p (core x)).primeFactors ⊆ (radicalAway p x).primeFactors
  rw [away_primes,away_primes]
  intro q hq
  obtain ⟨hne,hm⟩ := mem_erase.mp hq
  rw [←Nat.support_factorization,Finsupp.mem_support_iff,core_fact] at hm
  exact mem_erase.mpr ⟨hne,by rw [←Nat.support_factorization,Finsupp.mem_support_iff];omega⟩

lemma gridBonus_le (hx : 0 < x) (h₂ : 2 ≤ x.factorization p) :
    gridBonus p (radicalAway p x) ≤ penalty x := by
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  unfold gridBonus
  split
  next h =>
    obtain ⟨rfl,hr⟩ := h
    have ho : x / 2^x.factorization 2 = 1 := by
      have h1 := Nat.radical_eq_one_iff.mp hr
      exact le_antisymm h1 (Nat.ordCompl_pos 2 hx.ne')
    have hh := Nat.ordProj_mul_ordCompl_eq_self x 2
    change 2^x.factorization 2 * (x / 2^x.factorization 2) = x at hh
    rw [ho,mul_one] at hh
    have hpure : Pure x := by
      constructor
      · rw [←hh]
        exact one_lt_pow₀ (by decide) (by omega)
      · conv_lhs => arg 2; arg 2; rw [←hh]
        rw [Nat.log_pow (by decide : 1 < 2),hh]
    rw [penalty,if_pos hpure]
    linarith
  next =>
    unfold penalty
    split
    · exact hl
    · exact le_rfl

lemma gridToLocal (h : Grid) : LocalBound := by
  intro p hp x y hx hy _ he h₃
  have h₂ : 2 ≤ x.factorization p := by omega
  obtain ⟨v,hv,hv'⟩ := neighborForm hp hx hy h₂ he
  let R := radicalAway p x
  let A := radicalAway p (core x)
  obtain ⟨j,hj,hshape,hY⟩ : ∃ j : ℕ, y = core x * j ∧
      (j = label R v ∨ j = p^2 * label R v) ∧ radicalAway p y = neighborRad A v := by
    rcases hv' with ⟨_,heq⟩|⟨_,heq⟩
    · refine ⟨label R v,heq,Or.inl rfl,?_⟩
      rw [heq]
      exact awayNeighbor hp (core_pos hx) (away_pos _ _) hv
    · refine ⟨p^2 * label R v,heq,Or.inr rfl,?_⟩
      rw [heq]
      exact upRad hp hx hv
  have hb := h p R A v j hp (away_allowed hp x) (away_dvd p x) hv hshape
  have hu := upperBound hp hx h₂ j
  have hl := lowerBound hp hx h₂ j
  have main := hb.trans (sub_le_sub hl hu)
  rw [←hj] at main
  have lj : Real.log (y:ℝ) - Real.log (x:ℝ) =
      Real.log (j:ℝ) - Real.log (p*R:ℕ) := by
    have hjp : 0 < j := by
      by_contra! hn
      have hj0 : j = 0 := by omega
      rw [hj0,mul_zero] at hj
      omega
    have hr : 0 < p * R := Nat.mul_pos hp.pos (away_pos _ _)
    have hc := core_pos hx
    have h₁ := congrArg (fun a : ℕ ↦ Real.log (a:ℝ)) hj
    have h₂' := congrArg (fun a : ℕ ↦ Real.log (a:ℝ)) (away_mul_eq hp hx (by omega))
    change Real.log (y:ℝ) = Real.log (↑(core x*j:ℕ):ℝ) at h₁
    change Real.log (x:ℝ) = Real.log (↑(core x*(p*R):ℕ):ℝ) at h₂'
    rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)] at h₁ h₂'
    linarith
  rw [hY,lj]
  apply le_trans _ main
  exact add_le_add_left (sub_le_sub_left (gridBonus_le hx h₂) _) _

theorem reduce (h : Grid) :
    ∀ a : ℕ → ℕ, IsA379442 a →
    Set.InjOn a {n | 1 ≤ n} ∧ ∀ m : ℕ, 0 < m → ∃ n, 1 ≤ n ∧ a n = m :=
  ofLocalBound (gridToLocal h)

end
end A379442.Numerical

noncomputable section
namespace A379442.Abel

open Filter Set Topology
open scoped Classical

structure Atoms where
  S : Finset ℕ
  w : ℕ → ℝ
  x : ℕ → ℝ

namespace Atoms
variable (A : Atoms)

def through (t : ℝ) (inc : Bool) (i : ℕ) : Prop :=
  A.x i < t ∨ A.x i = t ∧ inc = true

def upto (t : ℝ) (inc : Bool) (f : ℝ → ℝ) : ℝ :=
  ∑ i ∈ A.S, if A.through t inc i then A.w i * f (A.x i) else 0

def discrepancy (ρ t : ℝ) (inc : Bool) :=
  (∑ i ∈ A.S, if A.through t inc i then A.w i else 0) - ρ*t

def residual (ρ : ℝ) (f F : ℝ → ℝ) (t : ℝ) :=
  (∑ i ∈ A.S, A.w i * (f (max t (A.x i)) - f (A.x i))) - ρ*(t*f t-F t)

lemma residual_eq (ρ : ℝ) (f F : ℝ → ℝ) (t : ℝ) (b : Bool) :
    A.residual ρ f F t = f t * A.discrepancy ρ t b - A.upto t b f + ρ*F t := by
  unfold residual discrepancy upto
  rw [mul_sub (f t),Finset.mul_sum]
  have h : (∑ i ∈ A.S, A.w i * (f (max t (A.x i)) - f (A.x i))) =
      (∑ i ∈ A.S, f t * (if A.through t b i then A.w i else 0)) -
      (∑ i ∈ A.S, if A.through t b i then A.w i * f (A.x i) else 0) := by
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split
    next he =>
      have h' : A.x i ≤ t := he.elim le_of_lt (fun h ↦ h.1.le)
      rw [max_eq_left h']; ring
    next he =>
      have h' : t ≤ A.x i := le_of_not_gt (fun h ↦ he (Or.inl h))
      rw [max_eq_right h']; ring
  rw [h]; ring

lemma atom_derivative {f : ℝ → ℝ} {t c d : ℝ} (h : HasDerivAt f d t) :
    HasDerivWithinAt (fun s ↦ f (max s c)) (if c ≤ t then d else 0) (Ici t) t := by
  split
  next hct =>
    refine h.hasDerivWithinAt.congr (fun s hs ↦ ?_) ?_
    · rw [max_eq_left (hct.trans hs)]
    rw [max_eq_left hct]
  next hct =>
    have htc := lt_of_not_ge hct
    refine (hasDerivWithinAt_const t (Ici t) (f c)).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htc)] with s hs
      rw [max_eq_right (le_of_lt hs)]
    rw [max_eq_right htc.le]

lemma residual_derivative {ρ t d : ℝ} {f F : ℝ → ℝ} (h : HasDerivAt f d t)
    (hF : HasDerivAt F (f t) t) :
    HasDerivWithinAt (A.residual ρ f F) (A.discrepancy ρ t true*d) (Ici t) t := by
  have hsum := HasDerivWithinAt.fun_sum (u:=A.S) (fun i _ ↦
    ((atom_derivative (c:=A.x i) h).sub_const (f (A.x i))).const_mul (A.w i))
  have hρ := ((((hasDerivAt_id' t).mul h).sub hF).const_mul ρ).hasDerivWithinAt (s:=Ici t)
  convert hsum.sub hρ using 1 <;> try rfl
  unfold discrepancy
  rw [sub_mul,Finset.sum_mul]
  have heq : (∑ i ∈ A.S, (if A.through t true i then A.w i else 0)*d) =
      (∑ i ∈ A.S, A.w i*(if A.x i ≤ t then d else 0)) := by
    apply Finset.sum_congr rfl
    intro i _
    have hs : A.through t true i ↔ A.x i ≤ t := by
      simp only [through, and_true, le_iff_lt_or_eq]
    rw [hs]; split <;> simp
  rw [heq]; ring

lemma atom_continuous {f : ℝ → ℝ} {t c : ℝ} (h : ContinuousAt f t) :
    ContinuousAt (fun s ↦ f (max s c)) t := by
  rcases le_or_gt c t with hc | hc
  · have h' : ContinuousAt f (max t c) := by rw [max_eq_left hc]; exact h
    exact h'.comp (f:=fun s ↦ max s c) (x:=t) (continuousAt_id.max continuousAt_const)
  · refine (continuousAt_const (y:=f c)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hc] with s hs
    rw [max_eq_right (le_of_lt (show s < c from hs))]

lemma residual_continuous {ρ a b : ℝ} {f F df : ℝ → ℝ}
    (h : ∀ t ∈ Icc a b, HasDerivAt f (df t) t)
    (hF : ∀ t ∈ Icc a b, HasDerivAt F (f t) t) :
    ContinuousOn (A.residual ρ f F) (Icc a b) := by
  unfold residual
  apply ContinuousOn.sub
  · apply continuousOn_finsetSum
    intro i _ t ht
    exact (continuousAt_const.mul ((atom_continuous
      (c:=A.x i) (h t ht).continuousAt).sub continuousAt_const)).continuousWithinAt
  intro t ht
  exact (continuousAt_const.mul ((continuousAt_id.mul
    (h t ht).continuousAt).sub (hF t ht).continuousAt)).continuousWithinAt

lemma residual_control {ρ a b : ℝ} {f F df G dG : ℝ → ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, HasDerivAt f (df t) t)
    (hF : ∀ t ∈ Icc a b, HasDerivAt F (f t) t)
    (hG : ∀ t ∈ Icc a b, HasDerivAt G (dG t) t)
    (hd : ∀ t ∈ Ico a b, |A.discrepancy ρ t true| * |df t| ≤ dG t) :
    |A.residual ρ f F b - A.residual ρ f F a| ≤ G b - G a := by
  let T := A.residual ρ f F
  have c := (A.residual_continuous (ρ:=ρ) h hF).sub (continuousOn_const (c:=T a))
  have hc : ContinuousOn (fun x ↦ G x - G a) (Icc a b) :=
    fun x hx ↦ ((hG x hx).continuousAt.sub continuousAt_const).continuousWithinAt
  have rd : ∀ t ∈ Ico a b, HasDerivWithinAt (fun s ↦ T s-T a)
      (A.discrepancy ρ t true * df t) (Ici t) t := by
    intro t ht
    exact (A.residual_derivative (ρ:=ρ) (h t (Ico_subset_Icc_self ht))
      (hF t (Ico_subset_Icc_self ht))).sub_const (T a)
  have rg : ∀ t ∈ Ico a b, HasDerivWithinAt (fun s ↦ G s-G a) (dG t) (Ici t) t :=
    fun t ht ↦ (hG t (Ico_subset_Icc_self ht)).hasDerivWithinAt.sub_const _
  have comp := image_norm_le_of_norm_deriv_right_le_deriv_boundary' c rd
    (by simp [T]) hc rg (fun t ht ↦ by rw [Real.norm_eq_abs,abs_mul]; exact hd t ht)
    (show b ∈ Icc a b from ⟨hab,le_rfl⟩)
  rw [Real.norm_eq_abs] at comp
  exact comp

lemma compare {ρ a b A₀ B₀ G₀ : ℝ} (ia ib : Bool) {f F : ℝ → ℝ}
    (ha : |f a * A.discrepancy ρ a ia| ≤ A₀)
    (hb : |f b * A.discrepancy ρ b ib| ≤ B₀)
    (hr : |A.residual ρ f F b - A.residual ρ f F a| ≤ G₀) :
    |A.upto b ib f - A.upto a ia f - ρ * (F b - F a)| ≤ A₀ + B₀ + G₀ := by
  rw [A.residual_eq ρ f F a ia, A.residual_eq ρ f F b ib] at hr
  rw [abs_le] at ha hb hr ⊢
  constructor <;> linarith

lemma from_envelope {ρ E a b : ℝ} {f F df G : ℝ → ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, HasDerivAt f (df t) t)
    (hF : ∀ t ∈ Icc a b, HasDerivAt F (f t) t)
    (hG : ∀ t ∈ Icc a b, HasDerivAt G (√t * |df t|) t)
    (he : ∀ t ∈ Ico a b, |A.discrepancy ρ t true| ≤ E*√t) :
    |A.residual ρ f F b - A.residual ρ f F a| ≤ E*(G b - G a) := by
  rw [mul_sub]
  exact A.residual_control (G:=fun t ↦ E*G t) (dG:=fun t ↦ E*(√t*|df t|))
    hab h hF (fun t ht ↦ (hG t ht).const_mul E) (fun t ht ↦ by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (he t ht) (abs_nonneg _))

end Atoms

def fw (x t : ℝ) := 1/t - x/(2*t^2)
def fr (x t : ℝ) := Real.log t + x/(2*t)
def fe (x t : ℝ) := (2*x/3)/(t*√t) - 2/√t
def bw (x t : ℝ) := 1/x - t/(2*x^2)
def br (x t : ℝ) := t/x - t^2/(4*x^2)
def be (x t : ℝ) := t*√t/(3*x^2)

lemma fw_d (x t : ℝ) (ht : 0 < t) : HasDerivAt (fw x) ((x-t)/t^3) t := by
  unfold fw
  have i := hasDerivAt_id' t
  convert ((hasDerivAt_const t (1:ℝ)).div i ht.ne').sub
    ((hasDerivAt_const t x).div ((i.pow 2).const_mul 2) (by dsimp; positivity)) using 1
    <;> try rfl
  dsimp
  field_simp
  ring

lemma fr_d (x t : ℝ) (ht : 0 < t) : HasDerivAt (fr x) (fw x t) t := by
  unfold fr fw
  convert (Real.hasDerivAt_log ht.ne').add
    ((hasDerivAt_const t x).div ((hasDerivAt_id' t).const_mul 2) (by dsimp; positivity))
    using 1 <;> try rfl

  field_simp
  ring

lemma fe_d (x t : ℝ) (ht : 0 < t) (hx : x ≤ t) :
    HasDerivAt (fe x) (√t * |(x-t)/t^3|) t := by
  unfold fe
  have r := Real.hasDerivAt_sqrt ht.ne'
  have rt : 0 < √t := by positivity
  convert ((hasDerivAt_const t (2*x/3)).div ((hasDerivAt_id' t).mul r)
      (by dsimp; positivity)).sub ((hasDerivAt_const t (2:ℝ)).div r rt.ne') using 1
    <;> try rfl
  dsimp
  rw [abs_div,abs_of_nonpos (sub_nonpos.mpr hx), abs_of_pos (by positivity : 0 < t^3)]
  field_simp
  ring_nf
  rw [show √t ^ 4 = t^2 by rw [show 4 = 2*2 by rfl, pow_mul, Real.sq_sqrt ht.le], Real.sq_sqrt ht.le]
  ring

lemma bw_d (x t : ℝ) : HasDerivAt (bw x) (-(1/(2*x^2))) t := by
  unfold bw
  convert (hasDerivAt_const t (1/x)).sub ((hasDerivAt_id' t).div_const (2*x^2))
    using 1 <;> try rfl
  ring

lemma br_d (x t : ℝ) : HasDerivAt (br x) (bw x t) t := by
  unfold br bw
  have i := hasDerivAt_id' t
  convert (i.div_const x).sub ((i.pow 2).div_const (4*x^2)) using 1 <;> try rfl
  dsimp
  ring

lemma be_d (x t : ℝ) (ht : 0 ≤ t) (hx : 0 < x) :
    HasDerivAt (be x) (√t * |-(1/(2*x^2))|) t := by
  rcases eq_or_lt_of_le ht with h | ht
  · subst t
    rw [Real.sqrt_zero, zero_mul,hasDerivAt_iff_tendsto_slope]
    have hc : ContinuousAt (fun t : ℝ ↦ √t/(3*x^2)) 0 := by fun_prop
    have ht : Tendsto (fun t : ℝ ↦ √t/(3*x^2)) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (hc.continuousWithinAt (s:={(0:ℝ)}ᶜ)).tendsto
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : u ≠ 0 := hu
    simp only [slope_def_field,be,zero_mul,zero_div,sub_zero]
    field_simp
  unfold be
  have r := Real.hasDerivAt_sqrt ht.ne'
  have rt : 0 < √t := by positivity
  convert ((hasDerivAt_id' t).mul r).div_const (3*x^2) using 1 <;> try rfl

  rw [abs_neg,abs_of_pos (by positivity : 0 < 1/(2*x^2))]
  field_simp
  nlinarith [Real.sq_sqrt ht.le]

variable (A : Atoms) {ρ E x a b : ℝ}

lemma forward_control (hx : 0 < x) (ha : x ≤ a) (hab : a ≤ b)
    (he : ∀ t ∈ Ico a b, |A.discrepancy ρ t true| ≤ E*√t) :
    |A.residual ρ (fw x) (fr x) b - A.residual ρ (fw x) (fr x) a| ≤
    E*(fe x b - fe x a) :=
  A.from_envelope (df:=fun t ↦ (x-t)/t^3) hab
    (fun t ht ↦ fw_d x t (hx.trans_le (ha.trans ht.1)))
    (fun t ht ↦ fr_d x t (hx.trans_le (ha.trans ht.1)))
    (fun t ht ↦ fe_d x t (hx.trans_le (ha.trans ht.1)) (ha.trans ht.1)) he

lemma backward_control (hx : 0 < x) (ha : 0 ≤ a) (hab : a ≤ b)
    (he : ∀ t ∈ Ico a b, |A.discrepancy ρ t true| ≤ E*√t) :
    |A.residual ρ (bw x) (br x) b - A.residual ρ (bw x) (br x) a| ≤
    E*(be x b - be x a) :=
  A.from_envelope (df:=fun _ ↦ -(1/(2*x^2))) hab
    (fun t _ ↦ bw_d x t) (fun t _ ↦ br_d x t)
    (fun t ht ↦ be_d x t (ha.trans ht.1) hx) he


lemma fw_pos (hx : 0 < x) (ha : x ≤ a) : 0 ≤ fw x a := by
  have h : 0 < a := hx.trans_le ha
  unfold fw
  field_simp
  linarith

lemma fe_endpoint (hx : 0 < x) (ha : x ≤ a) : fw x a * √a + fe x a ≤ 0 := by
  have h : 0 < a := hx.trans_le ha
  have r : 0 < √a := by positivity
  unfold fe fw
  field_simp
  ring_nf
  simp only [Real.sq_sqrt h.le]
  nlinarith

lemma fe_at (hx : 0 < x) : fe x x = -4/(3*√x) := by
  unfold fe
  field_simp
  ring

lemma fe_abs (hx : 0 < x) (ha : x ≤ a) : -fe x a ≤ 2/√a := by
  have h : 0 < a := hx.trans_le ha
  unfold fe
  linarith [show 0 ≤ (2*x/3)/(a*√a) by positivity]

lemma bw_pos (hx : 0 < x) (ha : a ≤ x) : 0 ≤ bw x a := by
  unfold bw; field_simp; linarith

lemma be_max {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    r - 5*r^3/6 + 1/3 ≤ 76/100 := by
  nlinarith [mul_nonneg (sq_nonneg (r-63/100)) (by linarith : 0 ≤ r+126/100)]

lemma be_end (hx : 0 < x) (ha : 0 ≤ a) (hau : a ≤ x) :
    bw x a * √a + be x x - be x a ≤ (76/100) / √x := by
  have h : 0 < √x := by positivity
  have r := be_max (show 0 ≤ √a/√x by positivity)
    ((div_le_one h).mpr (Real.sqrt_le_sqrt hau))
  have eq : bw x a * √a + be x x - be x a =
      (√a/√x - 5*(√a/√x)^3/6 + 1/3)/√x := by
    unfold bw be
    field_simp
    ring_nf
    rw [show √a ^ 3 = a * √a by rw [pow_succ,Real.sq_sqrt ha],
        show √x ^ 3 = x * √x by rw [pow_succ,Real.sq_sqrt hx.le],
        show √x ^ 5 = x^2 * √x by rw [pow_succ,show 4 = 2*2 by rfl,pow_mul,Real.sq_sqrt hx.le],
        show √x ^ 4 = x^2 by rw [show 4 = 2*2 by rfl,pow_mul,Real.sq_sqrt hx.le],
        Real.sq_sqrt hx.le]
    ring
  rw [eq]
  exact div_le_div_of_nonneg_right r h.le

lemma be_tail {c : ℝ} (hx : 0 < x) (ha : 0 ≤ a) (hac : a ≤ c) (hc : c ≤ x) :
    bw x a * √a + be x c - be x a ≤ √c/x := by
  have hcc : 0 ≤ c := ha.trans hac
  rcases eq_or_lt_of_le hcc with h | h
  · subst c
    obtain rfl := le_antisymm hac ha
    simp [be]
  have h' : 0 < √c := by positivity
  let r := √a / √c
  have hr : 0 ≤ r := by unfold r; positivity
  have hru : r ≤ 1 := (div_le_one h').mpr (Real.sqrt_le_sqrt hac)
  have eq : bw x a * √a + be x c - be x a =
      √c/x * (r + c/x*(1/3 - 5*r^3/6)) := by
    unfold bw be r
    field_simp
    ring_nf
    rw [show √a ^ 3 = a * √a by rw [pow_succ,Real.sq_sqrt ha], Real.sq_sqrt h.le]
    ring
  have hb : r + c/x*(1/3 - 5*r^3/6) ≤ 1 := by
    nlinarith [mul_nonneg (show 0 ≤ 1 - c/x from sub_nonneg.mpr ((div_le_one hx).mpr hc))
      (sub_nonneg.mpr hru), mul_nonneg (show 0 ≤ c/x by positivity)
      (show 0 ≤ 1 - (r + (1/3 - 5*r^3/6)) by linarith [be_max hr hru])]
  rw [eq]
  exact mul_le_of_le_one_right (by positivity) hb

def cover (A : Atoms) (ρ E a b : ℝ) :=
  ∀ t ∈ Icc a b, ∀ i, |A.discrepancy ρ t i| ≤ E*√t

lemma fwd_end (hx : 0 < x) (ha : x ≤ a) (hab : a ≤ b) (he : cover A ρ E a b)
    (hb : 0 ≤ E) (ib : Bool) :
    |fw x b * A.discrepancy ρ b ib| +
      |A.residual ρ (fw x) (fr x) b - A.residual ρ (fw x) (fr x) a| ≤
      E*(-fe x a) := by
  have h := forward_control A hx ha hab (ρ:=ρ) (E:=E)
    (fun t ht ↦ he t (Ico_subset_Icc_self ht) true)
  have hp := fw_pos hx (ha.trans hab)
  rw [abs_mul, abs_of_nonneg hp]
  linarith [mul_le_mul_of_nonneg_left (he b ⟨hab,le_rfl⟩ ib) hp,
            mul_nonpos_of_nonneg_of_nonpos hb (fe_endpoint hx (ha.trans hab))]

lemma back_end (hx : 0 < x) (ha : 0 ≤ a) (hab : a ≤ b) (hu : b ≤ x)
    (he : cover A ρ E a b) (ia : Bool) :
    |bw x a * A.discrepancy ρ a ia| +
      |A.residual ρ (bw x) (br x) b - A.residual ρ (bw x) (br x) a| ≤
      E*(bw x a * √a + be x b - be x a) := by
  have h := backward_control A hx ha hab (ρ:=ρ) (E:=E)
    (fun t ht ↦ he t (Ico_subset_Icc_self ht) true)
  have hp := bw_pos hx (hab.trans hu)
  rw [abs_mul, abs_of_nonneg hp]
  linarith [mul_le_mul_of_nonneg_left (he a ⟨le_rfl,hab⟩ ia) hp]


lemma add_arcs {r : ℝ → ℝ} {u v y x : ℝ}
    (h : |r v - r u| ≤ x) (k : |r y - r v| ≤ b) :
    |r y - r u| ≤ x+b := by
  rw [abs_le] at h k ⊢
  constructor <;> linarith

lemma fw_cost {u v c : ℝ} (hx : 0 < x) (hb : x ≤ b) (hc : x ≤ c)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ib : Bool)
    (he : cover A ρ u x c) (he' : cover A ρ v c b) :
    |fw x b * A.discrepancy ρ b ib| +
      |A.residual ρ (fw x) (fr x) b - A.residual ρ (fw x) (fr x) x| ≤
      u * (4/(3*√x)) + v * (2/√c) := by
  rw [show (4:ℝ)/(3*√x) = -fe x x by rw [fe_at hx]; ring]
  rcases le_total b c with h | h
  · exact (fwd_end A hx le_rfl hb (ρ:=ρ) (E:=u)
      (fun t ht ↦ he t ⟨ht.1,ht.2.trans h⟩) hu ib).trans
      (le_add_of_nonneg_right (by positivity))
  have h₁ := fwd_end A hx le_rfl hc he hu true
  have h₂ := fwd_end A hx hc h he' hv ib
  have h₃ := abs_sub_le (A.residual ρ (fw x) (fr x) b)
    (A.residual ρ (fw x) (fr x) c) (A.residual ρ (fw x) (fr x) x)
  linarith [mul_le_mul_of_nonneg_left (fe_abs hx hc) hv,
    abs_nonneg (fw x c * A.discrepancy ρ c true)]

lemma bw_cost {u v c : ℝ} (hx : 0 < x) (ha : 0 ≤ a) (hb : a ≤ x) (hc : c ≤ x)
    (hc' : 0 ≤ c) (hu : 0 ≤ u) (hv : 0 ≤ v) (ia : Bool)
    (he : cover A ρ u c x) (he' : cover A ρ v a c) :
    |bw x a * A.discrepancy ρ a ia| +
      |A.residual ρ (bw x) (br x) x - A.residual ρ (bw x) (br x) a| ≤
      u * ((76/100)/√x) + v * (√c/x) := by
  rcases le_total c a with h | h
  · exact (back_end A hx ha hb le_rfl (ρ:=ρ) (E:=u)
      (fun t ht ↦ he t ⟨h.trans ht.1,ht.2⟩) ia).trans
      ((mul_le_mul_of_nonneg_left (be_end hx ha hb) hu).trans
        (le_add_of_nonneg_right (by positivity)))
  have h₁ := back_end A hx hc' hc le_rfl he true
  have h₂ := back_end A hx ha h hc he' ia
  have h₃ := abs_sub_le (A.residual ρ (bw x) (br x) x)
    (A.residual ρ (bw x) (br x) c) (A.residual ρ (bw x) (br x) a)
  linarith [mul_le_mul_of_nonneg_left (be_end hx hc' hc) hu,
    mul_le_mul_of_nonneg_left (be_tail hx ha h hc) hv,
    abs_nonneg (bw x c * A.discrepancy ρ c true)]

lemma center_cost {f : ℝ → ℝ} (hx : 0 < x)
    (hf : f x = 1/(2*x)) (i : Bool) (h : |A.discrepancy ρ x i| ≤ E*√x) :
    |f x*A.discrepancy ρ x i| ≤ E/(2*√x) := by
  rw [hf,abs_mul,abs_of_pos (by positivity : 0 < 1/(2*x))]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1/(2*x))).trans_eq ?_
  field_simp
  rw [Real.sq_sqrt hx.le]
  ring

lemma fwd_arc {u v c : ℝ} (hx : 0 < x) (hb : x ≤ b) (hc : x ≤ c)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (ix ib : Bool)
    (he : cover A ρ u x c) (he' : cover A ρ v c b)
    (h : |A.discrepancy ρ x ix| ≤ E*√x) :
    |A.upto b ib (fw x) - A.upto x ix (fw x) - ρ * (fr x b - fr x x)| ≤
    E/(2*√x) + u * (4/(3*√x)) + v * (2/√c) := by
  have hf : fw x x = 1/(2*x) := by unfold fw; field_simp; ring
  have hh := center_cost A hx hf ix h
  have hcst := fw_cost A hx hb hc hu hv ib he he'
  have h₀ := A.compare (F:=fr x) ix ib hh
    (le_refl |fw x b * A.discrepancy ρ b ib|)
    (le_refl |A.residual ρ (fw x) (fr x) b - A.residual ρ (fw x) (fr x) x|)
  exact h₀.trans (by linarith)

lemma back_arc {u v c : ℝ} (hx : 0 < x) (ha : 0 ≤ a) (hb : a ≤ x) (hc : c ≤ x)
    (hc' : 0 ≤ c) (hu : 0 ≤ u) (hv : 0 ≤ v) (ia ix : Bool)
    (he : cover A ρ u c x) (he' : cover A ρ v a c)
    (h : |A.discrepancy ρ x ix| ≤ E*√x) :
    |A.upto x ix (bw x) - A.upto a ia (bw x) - ρ * (br x x - br x a)| ≤
    E/(2*√x) + u * ((76/100)/√x) + v * (√c/x) := by
  have hf : bw x x = 1/(2*x) := by unfold bw; field_simp; ring
  have hh := center_cost A hx hf ix h
  have hcst := bw_cost A hx ha hb hc hc' hu hv ia he he'
  have h₀ := A.compare (F:=br x) ia ix
    (le_refl |bw x a * A.discrepancy ρ a ia|) hh
    (le_refl |A.residual ρ (bw x) (br x) x - A.residual ρ (bw x) (br x) a|)
  exact h₀.trans (by linarith)


lemma fwd_tail (hx : 0 < x) (ha : x ≤ a) (hab : a ≤ b) (he : cover A ρ E a b)
    (hp : 0 ≤ E) (ia ib : Bool) :
    |A.upto b ib (fw x) - A.upto a ia (fw x) - ρ * (fr x b - fr x a)| ≤
    3*E/√a := by
  have hap := hx.trans_le ha
  have h := fwd_end A hx ha hab he hp ib
  have h₀ : |fw x a * A.discrepancy ρ a ia| ≤ E/√a := by
    rw [abs_mul,abs_of_nonneg (fw_pos hx ha)]
    refine (mul_le_mul_of_nonneg_left (he a ⟨le_rfl,hab⟩ ia) (fw_pos hx ha)).trans ?_
    have h₁ : fw x a ≤ 1/a := sub_le_self _ (by positivity)
    refine (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ E*√a)).trans_eq ?_
    field_simp
    rw [Real.sq_sqrt hap.le]
    ring
  have h₁ := A.compare (F:=fr x) ia ib h₀
    (le_refl |fw x b * A.discrepancy ρ b ib|)
    (le_refl |A.residual ρ (fw x) (fr x) b - A.residual ρ (fw x) (fr x) a|)
  have h₂ := mul_le_mul_of_nonneg_left (fe_abs hx ha) hp
  have h₃ : 3*E/√a = E/√a + E*(2/√a) := by ring
  linarith

lemma invsq_arc (ha : 0 < a) (hab : a ≤ b) (hp : 0 ≤ ρ)
    (he : ∀ t ∈ Icc a b, |A.discrepancy ρ t true| ≤ E) :
    A.upto b true (fun t ↦ 1/t^2) - A.upto a true (fun t ↦ 1/t^2) ≤
      ρ/a + 2*E/a^2 := by
  let f := fun t : ℝ ↦ 1/t^2
  let F := fun t : ℝ ↦ -(1/t)
  let g := fun t : ℝ ↦ -2/t^3
  have hb := ha.trans_le hab
  have hf : ∀ t ∈ Icc a b, HasDerivAt f (g t) t := by
    intro t ht
    have hu := ha.trans_le ht.1
    unfold f g
    convert (hasDerivAt_const t (1:ℝ)).div ((hasDerivAt_id' t).pow 2)
      (by dsimp; positivity) using 1 <;> try rfl
    dsimp
    field_simp
    ring
  have hF : ∀ t ∈ Icc a b, HasDerivAt F (f t) t := by
    intro t ht
    have hu := ha.trans_le ht.1
    unfold f F
    convert ((hasDerivAt_const t (1:ℝ)).div (hasDerivAt_id' t) hu.ne').neg
      using 1 <;> try rfl
    ring
  have rem := A.residual_control (ρ:=ρ) (G:=fun t ↦ -(E*f t)) (dG:=fun t ↦ -(E*g t))
    hab hf hF (fun t ht ↦ ((hf t ht).const_mul E).neg) (fun t ht ↦ by
      have hu := ha.trans_le ht.1
      have hg : g t ≤ 0 := by unfold g; exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
      rw [abs_of_nonpos hg,←mul_neg]
      exact mul_le_mul_of_nonneg_right (he t (Ico_subset_Icc_self ht)) (neg_nonneg.mpr hg))
  have endpt : ∀ t ∈ Icc a b, |f t * A.discrepancy ρ t true| ≤ f t * E := by
    intro t ht
    have hp : 0 ≤ f t := by unfold f; positivity
    rw [abs_mul,abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left (he t ht) hp
  have hx := (abs_le.mp (A.compare (F:=F) true true
    (endpt a ⟨le_rfl,hab⟩) (endpt b ⟨hab,le_rfl⟩) rem)).2
  unfold f F at hx
  have hz : 0 ≤ ρ*(1/b) := by positivity
  have ht : ρ*(1/a) = ρ/a := by ring
  have hc : 2*E/a^2 = 2*(1/a^2)*E := by ring
  linarith


end A379442.Abel
end

noncomputable section
namespace A379442.Sieve

open scoped ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.Moebius
open ArithmeticFunction Finset Filter Topology

/-
The square-divisor argument is adapted to real weights and a flexible support
from Google DeepMind formal-papers, commit dededb26c6db71b8847698487a26eecb6cfa095f,
PaperLib/NumberTheory/Sieve/SquarefreeBox.lean, theorem
Nat.sum_moebius_sq_dvd_eq_ite_squarefree. Apache License, Version 2.0.
-/
lemma root_equiv {m a b : ℕ} (h : m = b^2*a) (ha : Squarefree a) (hb : 0 < b)
    {d : ℕ} (hd : 0 < d) : d^2 ∣ m ↔ d ∣ b := by
  subst m
  refine ⟨fun hh ↦ ?_, fun hh ↦ dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hh 2) _⟩
  have hp : b^2*a ≠ 0 := mul_ne_zero (pow_ne_zero _ hb.ne') ha.ne_zero
  rw [←Nat.factorization_le_iff_dvd (pow_ne_zero 2 hd.ne') hp,
    Nat.factorization_mul (pow_ne_zero 2 hb.ne') ha.ne_zero,
    Nat.factorization_pow,Nat.factorization_pow] at hh
  apply (Nat.factorization_le_iff_dvd hd.ne' hb.ne').mp
  intro q
  specialize hh q
  have h₀ := (Nat.squarefree_iff_factorization_le_one ha.ne_zero).mp ha q
  simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at hh
  omega

lemma square_indicator {m : ℕ} (hm : 0 < m) {U : Finset ℕ}
    (hu : ∀ d, d ∈ U ↔ d^2 ∣ m) :
    ∑ d ∈ U, (μ d : ℝ) = if Squarefree m then 1 else 0 := by
  obtain ⟨a,b,_,hb,e,ha⟩ := Nat.sq_mul_squarefree_of_pos hm
  have eq : U = b.divisors := by
    ext d
    rw [hu,Nat.mem_divisors,and_iff_left hb.ne']
    rcases d.eq_zero_or_pos with h | h
    · simp [h,hm.ne',hb.ne']
    exact root_equiv e.symm ha hb h
  have hf : b = 1 ↔ Squarefree m := by
    constructor
    · intro h
      rw [←e,h,one_pow,one_mul]; exact ha
    · intro h
      exact Nat.isUnit_iff.mp (h b (by rw [←sq]; exact ⟨_,e.symm⟩))
  rw [eq,←Int.cast_sum,←coe_mul_zeta_apply,moebius_mul_coe_zeta,one_apply]
  simp [hf]

def term (n d : ℕ) : ℝ := if Nat.Coprime d n then (μ d:ℝ) / (d:ℝ)^2 else 0
def total (n : ℕ) : ℝ := ∑' d, term n d

lemma term_small (n d : ℕ) : |term n d| ≤ 1 / (d:ℝ)^2 := by
  unfold term
  split
  · rw [abs_div,abs_of_nonneg (by positivity : 0 ≤ (d:ℝ)^2),←Int.cast_abs]
    exact div_le_div_of_nonneg_right (by exact_mod_cast abs_moebius_le_one) (by positivity)
  rw [abs_zero]
  positivity

lemma term_sum (n : ℕ) : Summable (term n) :=
  hasSum_zeta_two.summable.of_norm_bounded (fun d ↦ by
    rw [Real.norm_eq_abs]; exact term_small n d)

lemma total_one : total 1 = 6 / Real.pi ^ 2 := by
  have hs : 1 < (2:ℂ).re := by norm_num
  have h := LSeries_one_mul_Lseries_moebius hs
  have hw : (total 1 : ℂ) = LSeries (fun n ↦ (μ n : ℂ)) 2 := by
    rw [total,Complex.ofReal_tsum,LSeries]
    apply tsum_congr
    intro d
    rcases d.eq_zero_or_pos with e | e
    · subst d; simp [term,LSeries.term]
    rw [LSeries.term_of_ne_zero e.ne']
    simp [term,show (d:ℂ)^((2:ℂ)) = (d:ℂ)^2 by
      simp]
  rw [LSeries_one_eq_riemannZeta hs,riemannZeta_two,←hw] at h
  have hr : Real.pi^2/6 * total 1 = 1 := by
    apply Complex.ofReal_injective
    push_cast
    exact h
  apply (eq_div_iff (by positivity : Real.pi^2 ≠ 0)).mpr
  linarith

lemma term_prime {n q : ℕ} (hq : q.Prime) (hn : ¬q ∣ n) (d : ℕ) :
    term n (q*d) - term (n*q) (q*d) = (-(1/(q:ℝ)^2)) * term (n*q) d := by
  have hn' : Nat.Coprime q n := hq.coprime_iff_not_dvd.mpr hn
  have h0 : ¬ Nat.Coprime (q*d) (n*q) := by
    rw [Nat.coprime_mul_iff_right]
    exact fun h ↦ (hq.coprime_iff_not_dvd.mp h.2.symm) (dvd_mul_right q d)
  unfold term
  rw [if_neg h0,sub_zero]
  by_cases he : Nat.Coprime d n
  · rw [if_pos (hn'.mul_left he)]
    by_cases hc : Nat.Coprime q d
    · rw [if_pos (he.mul_right hc.symm),isMultiplicative_moebius.map_mul_of_coprime hc,
        moebius_apply_prime hq]
      push_cast
      ring
    have hu : ¬Squarefree (q*d) := fun h ↦ hq.ne_one
      (Nat.isUnit_iff.mp (h q (mul_dvd_mul_left _ (not_not.mp (hq.coprime_iff_not_dvd.not.mp hc)))))
    have hh : ¬ Nat.Coprime d (n*q) := fun h ↦ hc (Nat.coprime_mul_iff_right.mp h).2.symm
    rw [if_neg hh,moebius_eq_zero_of_not_squarefree hu]; simp
  have hl : ¬ Nat.Coprime (q*d) n := fun h ↦ he (Nat.coprime_mul_iff_left.mp h).2
  have hr : ¬ Nat.Coprime d (n*q) := fun h ↦ he (Nat.coprime_mul_iff_right.mp h).1
  rw [if_neg hl,if_neg hr,mul_zero]

lemma total_factor {n q : ℕ} (hq : q.Prime) (hn : ¬q ∣ n) :
    total n = (1 - 1/(q:ℝ)^2) * total (n*q) := by
  let f := fun d ↦ term n d - term (n*q) d
  have hs : Function.support f ⊆ Set.range (q * ·) := by
    intro d hd
    by_contra h
    have hnd : ¬q ∣ d := fun ⟨j,hj⟩ ↦ h ⟨j,hj.symm⟩
    have hc : Nat.Coprime d q := (hq.coprime_iff_not_dvd.mpr hnd).symm
    apply hd
    unfold f term
    by_cases he : Nat.Coprime d n
    · rw [if_pos he,if_pos (he.mul_right hc),sub_self]
    have h' : ¬ Nat.Coprime d (n*q) := fun h ↦ he (Nat.coprime_mul_iff_right.mp h).1
    rw [if_neg he,if_neg h',sub_self]
  have hg : total n - total (n*q) = (-(1/(q:ℝ)^2))*total (n*q) := by
    rw [total,total,← (term_sum n).tsum_sub (term_sum (n*q)),← tsum_mul_left]
    have hi : Function.Injective (q * ·) := fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hq.pos h
    rw [← hi.tsum_eq hs]
    exact tsum_congr (term_prime hq hn)
  linarith

def cp (n : ℕ) (t : ℝ) := (Icc 1 ⌊t⌋₊).filter (fun d ↦ Nat.Coprime d n)
def sqCount (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ cp n t, if Squarefree k then (1:ℝ) else 0

variable {n d : ℕ} {t : ℝ}

lemma mem_cp (ht : 0 ≤ t) : d ∈ cp n t ↔ 0 < d ∧ (d:ℝ) ≤ t ∧ d.Coprime n := by
  rw [cp,mem_filter,mem_Icc,Nat.le_floor_iff ht]
  tauto

lemma cp_mult {n d : ℕ} (ht : 0 ≤ t) (hd : 0 < d) (hc : Nat.Coprime d n) :
    #{k ∈ cp n t | d^2 ∣ k} = #(cp n (t/(d:ℝ)^2)) := by
  have h : 0 < (d:ℝ)^2 := by positivity
  symm
  refine card_bij (fun k _ ↦ d^2*k) ?_ ?_ ?_
  · intro k hk
    obtain ⟨hk,hm,hu⟩ := (mem_cp (by positivity : 0 ≤ t/(d:ℝ)^2)).mp hk
    apply mem_filter.mpr
    refine ⟨(mem_cp ht).mpr ⟨by positivity,?_,(hc.pow_left 2).mul_left hu⟩,dvd_mul_right _ _⟩
    rw [le_div_iff₀ h] at hm
    simpa only [Nat.cast_mul,Nat.cast_pow,mul_comm] using hm
  · intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < d^2) he
  · intro i hi
    obtain ⟨hi,⟨m,rfl⟩⟩ := mem_filter.mp hi
    obtain ⟨hp,hm,hc'⟩ := (mem_cp ht).mp hi
    refine ⟨m,(mem_cp (by positivity : 0 ≤ t/(d:ℝ)^2)).mpr
      ⟨Nat.pos_of_mul_pos_left hp,?_,(Nat.coprime_mul_iff_left.mp hc').2⟩,rfl⟩
    rw [le_div_iff₀ h]
    simpa only [Nat.cast_mul,Nat.cast_pow,mul_comm] using hm

lemma sq_expansion (n : ℕ) (ht : 0 ≤ t) :
    sqCount n t = ∑ d ∈ cp n √t, (μ d:ℝ) * #(cp n (t/(d:ℝ)^2)) := by
  have item : ∀ k ∈ cp n t, (if Squarefree k then (1:ℝ) else 0) =
      ∑ d ∈ cp n √t, if d^2 ∣ k then (μ d:ℝ) else 0 := by
    intro k hk
    obtain ⟨hk,he,hc⟩ := (mem_cp ht).mp hk
    rw [←sum_filter]
    symm
    apply square_indicator hk
    intro d
    rw [mem_filter,and_iff_right_of_imp]
    intro hd
    have hd' := Nat.pos_of_dvd_of_pos hd hk
    have hd'' : 0 < d := by nlinarith
    have hle : (d:ℝ)^2 ≤ (k:ℝ) := by exact_mod_cast Nat.le_of_dvd hk hd
    exact (mem_cp (by positivity : 0 ≤ √t)).mpr
      ⟨hd'', (Real.le_sqrt (by positivity) ht).mpr (hle.trans he),
       hc.of_dvd_left (dvd_trans (dvd_pow_self _ two_ne_zero) hd)⟩
  unfold sqCount
  rw [sum_congr rfl item,sum_comm]
  apply sum_congr rfl
  intro d hd
  obtain ⟨hd,_,hc⟩ := (mem_cp (by positivity : 0 ≤ √t)).mp hd
  rw [←sum_filter,sum_const,nsmul_eq_mul,cp_mult ht hd hc,mul_comm]

open scoped Classical
open A379442.Abel

def cpAtoms (n : ℕ) (B : ℝ) : Atoms := ⟨cp n B,fun _ ↦ 1,fun d ↦ d⟩

lemma cp_subset {u v : ℝ} (h : u ≤ v) : cp n u ⊆ cp n v := by
  intro d hd
  obtain ⟨h₁, h₂⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨Icc_subset_Icc le_rfl (Nat.floor_le_floor h) h₁,h₂⟩

lemma cp_filter (n : ℕ) {u v : ℝ} (hu : 0 ≤ u) (h : u ≤ v) :
    (cp n v).filter ((cpAtoms n v).through u true) = cp n u := by
  ext d
  have good : (cpAtoms n v).through u true d ↔ (d:ℝ) ≤ u := by
    simp only [Atoms.through,cpAtoms,and_true,le_iff_lt_or_eq]
  rw [mem_filter,good,mem_cp hu,mem_cp (hu.trans h)]
  exact ⟨fun ⟨⟨a,_,c⟩,b⟩ ↦ ⟨a,b,c⟩,fun ⟨a,b,c⟩ ↦ ⟨⟨a,b.trans h,c⟩,b⟩⟩

lemma cp_discrepancy (n : ℕ) {u v : ℝ} (hu : 0 ≤ u) (h : u ≤ v) (δ : ℝ) :
    (cpAtoms n v).discrepancy δ u true = (#(cp n u):ℝ) - δ*u := by
  unfold Atoms.discrepancy
  rw [←sum_filter]
  change (∑ _d ∈ (cp n v).filter ((cpAtoms n v).through u true), (1:ℝ)) - _ = _
  rw [cp_filter n hu h,sum_const,nsmul_eq_mul,mul_one]

lemma cp_upto (n : ℕ) {u v : ℝ} (hu : 0 ≤ u) (h : u ≤ v) (f : ℝ → ℝ) :
    (cpAtoms n v).upto u true f = ∑ d ∈ cp n u, f d := by
  unfold Atoms.upto
  rw [←sum_filter]
  change (∑ d ∈ (cp n v).filter ((cpAtoms n v).through u true), 1 * f d) = _
  rw [cp_filter n hu h]
  simp

def periodic (n : ℕ) (δ D : ℝ) :=
  ∀ t : ℝ, 0 ≤ t → |(#(cp n t):ℝ) - δ*t| ≤ D

variable {δ D u v : ℝ}

lemma small_tail (h : periodic n δ D) (hp : 0 ≤ δ) (hu : 0 < u) (hv : u ≤ v) :
    |(∑ d ∈ cp n v, term n d) - ∑ d ∈ cp n u, term n d| ≤ δ/u + 2*D/u^2 := by
  have hab := invsq_arc (cpAtoms n v) hu hv hp
    (E:=D) (fun t ht ↦ by
      rw [cp_discrepancy n (hu.le.trans ht.1) ht.2]
      exact h _ (hu.le.trans ht.1))
  rw [cp_upto n (hu.le.trans hv) le_rfl, cp_upto n hu.le hv] at hab
  have hs := cp_subset (n:=n) hv
  rw [←sum_sdiff_eq_sub hs] at hab ⊢
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (fun d _ ↦ term_small n d)).trans hab)

lemma total_tendsto (n : ℕ) :
    Tendsto (fun N : ℕ ↦ ∑ d ∈ cp n N, term n d) atTop (𝓝 (total n)) := by
  have h := (term_sum n).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  refine h.congr' (Filter.Eventually.of_forall (fun N ↦ ?_))
  change ∑ d ∈ range (N+1), term n d = ∑ d ∈ cp n N, term n d
  symm
  apply sum_subset
  · intro d hd
    exact mem_range.mpr (Nat.lt_succ_of_le (by
      exact_mod_cast ((mem_cp (by positivity : (0:ℝ) ≤ N)).mp hd).2.1))
  intro d hd hnd
  by_cases he : d.Coprime n
  · rcases d.eq_zero_or_pos with rfl | hp
    · simp [term]
    exact False.elim (hnd ((mem_cp (by positivity : (0:ℝ) ≤ N)).mpr
      ⟨hp,by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hd),he⟩))
  rw [term,if_neg he]

lemma total_tail (h : periodic n δ D) (hp : 0 ≤ δ) (hu : 0 < u) :
    |total n - ∑ d ∈ cp n u, term n d| ≤ δ/u + 2*D/u^2 := by
  refine le_of_tendsto ((total_tendsto n).sub_const (∑ d ∈ cp n u, term n d)).abs ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop u)] with N hN
  exact small_tail h hp hu hN

lemma truncation_error (h : periodic n δ D) (ht : 0 < t) :
    |sqCount n t - (∑ d ∈ cp n √t, term n d) * (δ*t)| ≤
      D * (δ*√t + D) := by
  have hd : 0 ≤ D := (abs_nonneg _).trans (h 0 le_rfl)
  have hc : (#(cp n √t):ℝ) ≤ δ*√t + D := by
    linarith [(abs_le.mp (h √t (by positivity))).2]
  rw [sq_expansion n ht.le,sum_mul,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ cp n √t, D := by
      apply sum_le_sum
      intro d hd'
      obtain ⟨hd',_,hc'⟩ := (mem_cp (show (0:ℝ) ≤ √t by positivity)).mp hd'
      rw [term,if_pos hc']
      have he : (μ d:ℝ)/ (d:ℝ)^2*(δ*t) = (μ d:ℝ)*(δ*(t/(d:ℝ)^2)) := by ring
      rw [he,←mul_sub,abs_mul,←Int.cast_abs]
      have hu : ((|μ d|:ℤ):ℝ) ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n:=d))
      exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans (h _ (by positivity))
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul,mul_comm]; exact mul_le_mul_of_nonneg_left hc hd

theorem sq_error (h : periodic n δ D) (hp : 0 ≤ δ) (ht : 0 < t) :
    |sqCount n t - δ * total n * t| ≤
    (D*δ+δ^2)*√t + D^2 + 2*δ*D := by
  let c := ∑ d ∈ cp n √t, term n d
  have h₀ : 0 < √t := by positivity
  have h₁ := total_tail h hp h₀
  have h₂ : |c*(δ*t) - δ*total n*t| ≤ δ^2*√t + 2*δ*D := by
    rw [show c*(δ*t) - δ*total n*t = (c-total n)*(δ*t) by ring,abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ δ*t),abs_sub_comm]
    refine (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ δ*t)).trans_eq ?_
    rw [add_mul,Real.sq_sqrt ht.le]
    have he : t / √t = √t := by
      apply (div_eq_iff h₀.ne').mpr
      rw [Real.mul_self_sqrt ht.le]
    have hh : δ / √t * (δ*t) = δ^2*(t/√t) := by ring
    rw [hh,he]
    field_simp
  have h₃ : |sqCount n t - c*(δ*t)| ≤ D * (δ*√t + D) := truncation_error h ht
  exact (abs_sub_le _ (c*(δ*t)) _).trans (by linarith)

def delta (n : ℕ) := (n.totient:ℝ) / n
def rho (n : ℕ) := delta n * total n

lemma delta_nonneg (n : ℕ) : 0 ≤ delta n := by unfold delta; positivity

lemma cp_whole (n : ℕ) : #(cp n n) = n.totient := by
  rw [cp,Nat.floor_natCast,Nat.totient_eq_card_coprime]
  refine card_bij (fun i _ ↦ n-i) ?_ ?_ ?_
  · intro i hi
    obtain ⟨hi,hs⟩ := mem_filter.mp hi
    obtain ⟨hl,hh⟩ := mem_Icc.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),(Nat.coprime_self_sub_right hh).mpr hs.symm⟩
  · intro i hi j hj he
    have hu := (mem_Icc.mp (mem_filter.mp hi).1).2
    have hv := (mem_Icc.mp (mem_filter.mp hj).1).2
    omega
  intro i hi
  obtain ⟨hi,hs⟩ := mem_filter.mp hi
  have hu := mem_range.mp hi
  exact ⟨n-i,mem_filter.mpr ⟨mem_Icc.mpr (by omega),
    (Nat.coprime_self_sub_left hu.le).mpr hs.symm⟩, by omega⟩

lemma cp_shift (n k : ℕ) :
    #(cp n ((k+n:ℕ):ℝ)) = #(cp n n) + #(cp n k) := by
  let f := fun i ↦ i+n
  have h : cp n ((k+n:ℕ):ℝ) = cp n n ∪ (cp n k).image f := by
    ext i
    simp only [cp,Nat.floor_natCast,mem_filter,mem_Icc,mem_union,mem_image]
    constructor
    · rintro ⟨⟨hi,hu⟩,hc⟩
      by_cases h : i ≤ n
      · exact Or.inl ⟨⟨hi,h⟩,hc⟩
      right
      have he : i-n+n=i := by omega
      have hc' : (i-n).Coprime n := Nat.coprime_add_self_left.mp (by rw [he]; exact hc)
      exact ⟨i-n,⟨by omega,hc'⟩,he⟩
    rintro (⟨⟨hi,hu⟩,hc⟩|⟨j,⟨⟨hj,hu⟩,hc⟩,rfl⟩)
    · exact ⟨by omega,hc⟩
    exact ⟨by unfold f; omega, Nat.coprime_add_self_left.mpr hc⟩
  have hdis : Disjoint (cp n n) ((cp n k).image f) := by
    refine disjoint_left.mpr ?_
    intro i hi hj
    obtain ⟨j,hnew,rfl⟩ := mem_image.mp hj
    have hu := (mem_Icc.mp (mem_filter.mp hi).1).2
    have hl := (mem_Icc.mp (mem_filter.mp hnew).1).1
    rw [Nat.floor_natCast] at hu
    unfold f at hu
    omega
  rw [h,card_union_of_disjoint hdis,card_image_of_injective]
  exact fun _ _ he ↦ Nat.add_right_cancel he

lemma periodic_of_prefix (hn : 0 < n)
    (h : ∀ k : ℕ, k < n → (#(cp n k) : ℝ) ≤ delta n * k + D ∧
      delta n * (k+1:ℝ) ≤ #(cp n k) + D) : periodic n (delta n) D := by
  have hbase : (#(cp n n):ℝ) = delta n * n := by
    rw [cp_whole,delta,div_mul_cancel₀ _ (by positivity)]
  have hu : ∀ k : ℕ, (#(cp n k) : ℝ) ≤ delta n * k + D ∧
      delta n * (k+1:ℝ) ≤ #(cp n k) + D := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk : k < n
      · exact h k hk
      let j := k-n
      have hj := ih j (by unfold j; omega)
      have he : j+n=k := by unfold j; omega
      rw [←he,cp_shift,Nat.cast_add,Nat.cast_add,hbase]
      constructor <;> linarith
  intro t ht
  have hj := hu ⌊t⌋₊
  have hfloor : cp n (⌊t⌋₊:ℝ) = cp n t := by unfold cp; rw [Nat.floor_natCast]
  rw [hfloor] at hj
  rw [abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left (Nat.floor_le ht) (delta_nonneg n),
    mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one t).le (delta_nonneg n)]

lemma rho_one : rho 1 = 6 / Real.pi^2 := by simp [rho,delta,total_one]

lemma rho_step {q : ℕ} (hq : q.Prime) (hn : ¬q ∣ n) :
    rho (n*q) = rho n * q / (q+1:ℝ) := by
  have hc := (hq.coprime_iff_not_dvd.mpr hn).symm
  have hp : (0:ℝ) < q := by exact_mod_cast hq.pos
  have hn' : n ≠ 0 := fun h ↦ hn (by rw [h]; simp)
  rw [rho,rho,delta,delta,Nat.totient_mul hc,Nat.totient_prime hq,total_factor hq hn]
  push_cast [Nat.cast_sub (show 1 ≤ q from hq.pos)]
  field_simp
  ring

theorem wheel_error (hn : 0 < n)
    (h : ∀ k : ℕ, k < n → (#(cp n k) : ℝ) ≤ delta n * k + D ∧
      delta n * (k+1:ℝ) ≤ #(cp n k) + D) (ht : 0 < t) :
    |sqCount n t - rho n * t| ≤
    (D*delta n+(delta n)^2)*√t + D^2 + 2*delta n*D :=
  sq_error (periodic_of_prefix hn h) (delta_nonneg n) ht

end A379442.Sieve
end

noncomputable section
namespace A379442.Action
open Finset
open scoped Classical

def endsAt (f : ℝ → ℝ) (L : ℝ) : Prop := ∀ t, L ≤ t → f t = 0

def item (n W : ℕ) (f : ℝ → ℝ) (x : ℝ) (v : ℕ) : ℝ :=
  if Squarefree v ∧ Nat.Coprime v n then
    f ((v:ℝ) * Nat.gcd W v / x) / v else 0

def value (n W : ℕ) (f : ℝ → ℝ) (x : ℝ) := ∑' v, item n W f x v

variable {n W q m : ℕ} {f : ℝ → ℝ} {x L : ℝ}

lemma item_zero (n W : ℕ) (hs : endsAt f L) (hx : 0 < x) {v : ℕ} (hv : L*x ≤ v) :
    item n W f x v = 0 := by
  unfold item
  split
  next h =>
    have hd := Nat.gcd_pos_of_pos_right W (Nat.pos_of_ne_zero h.1.ne_zero)
    rw [hs _ ((le_div_iff₀ hx).mpr (hv.trans
      (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hd)))),zero_div]
  rfl

lemma value_eq_sum (n W : ℕ) (hs : endsAt f L) (hx : 0 < x) {B : ℕ} (hb : L*x ≤ B) :
    value n W f x = ∑ v ∈ range B, item n W f x v := by
  apply tsum_eq_sum
  intro v hv
  exact item_zero n W hs hx (hb.trans (by exact_mod_cast le_of_not_gt (mt mem_range.mpr hv)))

lemma item_sum (n W : ℕ) (hs : endsAt f L) (hx : 0 < x) :
    Summable (item n W f x) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (L*x)
  exact summable_of_ne_finset_zero (s:=range N) fun _ hv ↦ item_zero n W hs hx
    (hN.le.trans (by exact_mod_cast le_of_not_gt (mt mem_range.mpr hv)))

lemma cancel_gcd (k : ℕ) {v q : ℕ} (h : v.Coprime q) :
    Nat.gcd (k*q) v = Nat.gcd k v := by
  apply Nat.dvd_antisymm
  · have hc := h.of_dvd_left (Nat.gcd_dvd_right (k*q) v)
    exact Nat.dvd_gcd (hc.dvd_of_dvd_mul_right (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _)
  exact Nat.dvd_gcd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _) (Nat.gcd_dvd_right _ _)

lemma split_gcd (v : ℕ) (hq : q.Prime) (hw : ¬q ∣ W) (hm : m ∣ q) :
    Nat.gcd (W*m) (q*v) = m * Nat.gcd W v := by
  rcases (Nat.dvd_prime hq).mp hm with rfl | rfl
  · rw [mul_one,one_mul,Nat.gcd_comm,mul_comm q v,cancel_gcd _ (hq.coprime_iff_not_dvd.mpr hw).symm,
      Nat.gcd_comm]
  rw [mul_comm W m,Nat.gcd_mul_left]

lemma entry_other {v : ℕ} (hq : q.Prime) (hm : m ∣ q) (hv : ¬ q ∣ v) :
    item n (W*m) f x v = item (n*q) W f x v := by
  have hc := (hq.coprime_iff_not_dvd.mpr hv).symm
  unfold item
  rw [cancel_gcd _ (hc.of_dvd_right hm)]
  have he : Squarefree v ∧ v.Coprime n ↔ Squarefree v ∧ v.Coprime (n*q) := by
    rw [Nat.coprime_mul_iff_right,and_iff_left hc]
  exact if_congr he rfl rfl

lemma entry_mult (v : ℕ) (hq : q.Prime) (hn : ¬q ∣ n) (hw : ¬q ∣ W) (hm : m ∣ q) :
    item n (W*m) f x (q*v) - item (n*q) W f x (q*v) =
      item (n*q) W f (x/(q*m:ℕ)) v / q := by
  have h0 : ¬(Squarefree (q*v) ∧ (q*v).Coprime (n*q)) := fun h ↦
    hq.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_right.mp h.2).2.symm (dvd_mul_right q v)
  have he : Squarefree (q*v) ∧ (q*v).Coprime n ↔ Squarefree v ∧ v.Coprime (n*q) := by
    rw [Nat.squarefree_mul_iff,Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right]
    have hh := hq.coprime_iff_not_dvd.mpr hn
    exact ⟨fun h ↦ ⟨h.1.2.2,h.2.2,h.1.1.symm⟩, fun h ↦
      ⟨⟨h.2.2.symm,hq.squarefree,h.1⟩,hh,h.2.1⟩⟩
  unfold item
  rw [if_neg h0,sub_zero]
  by_cases h : Squarefree v ∧ v.Coprime (n*q)
  · rw [if_pos (he.mpr h),if_pos h,split_gcd v hq hw hm]
    push_cast
    rw [div_div_eq_mul_div]
    ring_nf
  rw [if_neg (mt he.mp h),if_neg h,zero_div]

lemma split_prime (hs : endsAt f L) (hx : 0 < x) (hq : q.Prime)
    (hn : ¬q ∣ n) (hw : ¬q ∣ W) (hm : m ∣ q) :
    value n (W*m) f x = value (n*q) W f x + value (n*q) W f (x/(q*m:ℕ)) / q := by
  let g := fun v ↦ item n (W*m) f x v - item (n*q) W f x v
  have hf : Function.support g ⊆ Set.range (q*·) := by
    intro v hv
    by_contra h
    have hqv : ¬q ∣ v := fun ⟨k,hk⟩ ↦ h ⟨k,hk.symm⟩
    exact hv (sub_eq_zero.mpr (entry_other hq hm hqv))
  have hi : Function.Injective (q*·) := fun _ _ h ↦ Nat.eq_of_mul_eq_mul_left hq.pos h
  rw [add_comm,←sub_eq_iff_eq_add]
  unfold value
  rw [← (item_sum n (W*m) hs hx).tsum_sub (item_sum (n*q) W hs hx),← hi.tsum_eq hf,
    ← tsum_div_const]
  exact tsum_congr fun v ↦ entry_mult v hq hn hw hm


lemma value_off (n W : ℕ) (hs : endsAt f L) (hx : 0 < x) (h : L*x ≤ 1) :
    value n W f x = 0 := by
  rw [value_eq_sum n W hs hx (B:=1) (by simpa using h)]
  simp [item]

def error (n W : ℕ) (f : ℝ → ℝ) (c x : ℝ) := value n W f x - c
def bound (n W : ℕ) (f : ℝ → ℝ) (c : ℝ) (F : ℝ → ℝ) :=
  ∀ x, 0 < x → √x * |error n W f c x| ≤ F x

variable {c : ℝ} {F G : ℝ → ℝ}

lemma remove_eq (hs : endsAt f L) (hx : 0 < x) (hq : q.Prime)
    (hn : ¬q ∣ n) (hw : ¬q ∣ W) (c : ℝ) :
    error n W f c x = error (n*q) W f (c*q/(q+1:ℝ)) x +
      error (n*q) W f (c*q/(q+1:ℝ)) (x/q) / q := by
  have h := split_prime hs hx hq hn hw (m:=1) (one_dvd q)
  rw [mul_one,mul_one] at h
  have hq' : (0:ℝ) < q := by exact_mod_cast hq.pos
  unfold error
  rw [h]
  field_simp
  ring

lemma insert_eq (hs : endsAt f L) (hx : 0 < x) (hq : q.Prime)
    (hn : ¬q ∣ n) (hw : ¬q ∣ W) (c : ℝ) :
    error n (W*q) f c x = error (n*q) W f (c*q/(q+1:ℝ)) x +
      error (n*q) W f (c*q/(q+1:ℝ)) (x/(q:ℝ)^2) / q := by
  have h := split_prime hs hx hq hn hw (dvd_refl q)
  rw [Nat.cast_mul,←sq] at h
  have hq' : (0:ℝ) < q := by exact_mod_cast hq.pos
  unfold error
  rw [h]
  field_simp
  ring

lemma insert_bound (hs : endsAt f L) (hq : q.Prime)
    (hn : ¬q ∣ n) (hw : ¬q ∣ W) (hb : bound (n*q) W f (c*q/(q+1:ℝ)) F) :
    bound n (W*q) f c (fun x ↦ F x + F (x/(q:ℝ)^2)) := by
  intro x hx
  have hq' : (0:ℝ) < q := by exact_mod_cast hq.pos
  let h := error (n*q) W f (c*q/(q+1:ℝ))
  rw [insert_eq hs hx hq hn hw]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity : 0 ≤ √x)).trans ?_
  rw [mul_add]
  apply add_le_add (hb x hx)
  rw [abs_div,abs_of_pos hq',←mul_div_assoc,mul_div_right_comm]
  have he : √(x/(q:ℝ)^2) = √x/q := by rw [Real.sqrt_div hx.le,Real.sqrt_sq hq'.le]
  have hh := hb (x/(q:ℝ)^2) (by positivity)
  rwa [he] at hh

lemma remove_bound (hs : endsAt f L) (hq : q.Prime)
    (hn : ¬q ∣ n) (hw : ¬q ∣ W) (hb : bound n W f c F)
    (hG : ∀ t, 0 < t → 0 ≤ G t)
    (h : ∀ t, 0 < t → F t + G (t/q)/√q ≤ G t) :
    bound (n*q) W f (c*q/(q+1:ℝ)) G := by
  intro x hx
  have hq' : (0:ℝ) < q := by exact_mod_cast hq.pos
  have hq₂ : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  let u := error (n*q) W f (c*q/(q+1:ℝ))
  change √x * |u x| ≤ G x
  generalize ht : ⌊L*x⌋₊ = k
  induction k using Nat.strong_induction_on generalizing x with
  | h k ih =>
    have hy : 0 < x/q := by positivity
    have hsx := h x hx
    rcases le_or_gt (L*x) 1 with h₁ | h₁
    · refine (le_add_of_nonneg_right (a:=F x)
        (div_nonneg (hG _ hy) (Real.sqrt_nonneg _))).trans hsx |>.trans' ?_
      refine le_trans ?_ (hb x hx)
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      unfold u error
      rw [value_off _ _ hs hx h₁,value_off _ _ hs hx h₁,zero_sub,zero_sub,abs_neg,abs_neg,
        abs_div,abs_mul,abs_of_pos hq',abs_of_pos (by positivity : 0 < (q:ℝ)+1)]
      rw [div_le_iff₀ (by positivity)]
      nlinarith [abs_nonneg c]
    have hl : (1:ℝ) ≤ k := by
      rw [←ht]
      exact_mod_cast (Nat.le_floor (show ((1:ℕ):ℝ) ≤ L*x by simpa using h₁.le))
    have hlt : ⌊L*(x/q)⌋₊ < k := by
      rw [Nat.floor_lt (by rw [←mul_div_assoc]; positivity),←mul_div_assoc,div_lt_iff₀ hq']
      have hw' := Nat.lt_floor_add_one (L*x)
      rw [ht] at hw'
      nlinarith [mul_nonneg (sub_nonneg.mpr hq₂) (by positivity : (0:ℝ) ≤ k)]
    have hih := ih _ hlt _ hy rfl
    have eq : u x = error n W f c x - u (x/q)/q := by
      rw [remove_eq hs hx hq hn hw]; unfold u; ring
    rw [eq]
    refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (Real.sqrt_nonneg _)).trans ?_
    rw [mul_add,abs_div,abs_of_pos hq']
    refine (add_le_add (hb _ hx) ?_).trans hsx
    have h₂ : √x * (|u (x/q)|/q) = √(x/q)*|u (x/q)|/√q := by
      rw [Real.sqrt_div hx.le]
      field_simp
      rw [Real.sq_sqrt hq'.le,mul_comm]
    rw [h₂]
    exact div_le_div_of_nonneg_right hih (Real.sqrt_nonneg _)


/-- A profile after removing a new prime from the eligible multipliers. -/
def successor (F : ℝ → ℝ) (q : ℕ) (G : ℝ → ℝ) :=
  (∀ t, 0 < t → 0 ≤ G t) ∧ (∀ t, 0 < t → F t + G (t/q) / √q ≤ G t)

def transitions (F : ℝ → ℝ) : List ℕ → (ℝ → ℝ) → Prop
  | [], G => F = G
  | q::Q, G => ∃ H, successor F q H ∧ transitions H Q G

def admissible (n W : ℕ) : List ℕ → Prop
  | [] => True
  | q::Q => q.Prime ∧ ¬ q ∣ n ∧ ¬ q ∣ W ∧ ¬ q ∣ Q.prod ∧ admissible (n*q) W Q

def combine (G : ℝ → ℝ) : List ℕ → ℝ → ℝ
  | [], t => G t
  | q::Q, t => combine G Q t + combine G Q (t/(q:ℝ)^2)

lemma chained (hs : endsAt f L) {Q : List ℕ} (hq : admissible n W Q)
    (hb : bound n W f c F) (ht : transitions F Q G) :
    bound n (W * Q.prod) f c (combine G Q) := by
  induction Q generalizing n c F with
  | nil =>
    change F = G at ht
    simp only [List.prod_nil,mul_one,←ht]
    exact hb
  | cons q Q ih =>
    obtain ⟨hp,hn,hw,hpq,hq⟩ := hq
    obtain ⟨H,hstep,hrest⟩ := ht
    have hh := remove_bound hs hp hn hw hb hstep.1 hstep.2
    have hu : ¬ q ∣ W * Q.prod := fun h ↦ (hp.dvd_mul.mp h).elim hw hpq
    rw [List.prod_cons,mul_comm q Q.prod,←mul_assoc]
    exact insert_bound hs hp hn hu (ih hq hh hrest)

lemma uniform_exclude {u v : ℝ} (hs : endsAt f L) (hq : q.Prime)
    (hn : ¬q ∣ n) (hw : ¬q ∣ W) (hb : bound n W f c (fun _ ↦ u))
    (hu : 0 ≤ u) (hv : u * √q/(√q-1) ≤ v) :
    bound (n*q) W f (c*q/(q+1:ℝ)) (fun _ ↦ v) := by
  have hq₂ : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hroot : 0 < √(q:ℝ)-1 := sub_pos.mpr ((Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 1)).mpr
    (by linarith))
  have hp : 0 < √(q:ℝ) := by linarith
  refine remove_bound hs hq hn hw hb (fun _ _ ↦ le_trans (by positivity) hv) ?_
  intro t ht
  rw [div_le_iff₀ hroot] at hv
  apply le_of_mul_le_mul_right _ hp
  rw [add_mul,div_mul_cancel₀ _ hp.ne']
  linarith

lemma uniform_adjoin {u v : ℝ} (hs : endsAt f L) (hq : q.Prime)
    (hn : ¬q ∣ n) (hw : ¬q ∣ W) (hb : bound n W f c (fun _ ↦ u*√W))
    (hu : 0 ≤ u) (hv : 2*u/(√q-1) ≤ v) :
    bound n (W*q) f c (fun _ ↦ v * √(W*q:ℕ)) := by
  have h := uniform_exclude hs hq hn hw hb (by positivity) le_rfl
  have hh := insert_bound hs hq hn hw h
  intro t ht
  apply (hh t ht).trans
  dsimp
  rw [Nat.cast_mul,Real.sqrt_mul (by positivity)]
  calc
    _ = 2*u/(√q-1) * (√(W:ℝ)*√q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hv (by positivity)

end A379442.Action
end

noncomputable section
namespace A379442.Numerical

/-- The continuous margin after subtracting log(λ/p) from the model integrals. -/
def model (p t : ℝ) : ℝ :=
  if t < 1 then Real.log p - Real.log t - 3/4 + t/p^2 - t^2/(4*p^4)
  else if t ≤ p^2 then Real.log p - 5/4 + 1/(2*t) + t/p^2 - t^2/(4*p^4)
  else Real.log p - 1/2 + 1/(2*t)

def reserve (p : ℕ) : ℝ :=
  if p = 2 then 114/1000 else if p = 3 then 256/1000 else if p = 5 then 60/100
  else Real.log p - 5/4

lemma model_poly {t : ℝ} (h : 1 ≤ t) (u : t ≤ 4) :
    0 ≤ 32 - 43*t + 16*t^2 - t^3 := by
  rcases le_total t (3/2:ℝ) with h₁ | h₁
  · have h₂ : 0 ≤ t^2 - 29/2*t + 85/4 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁) h₂]
  rcases le_total t 2 with h₂ | h₂
  · nlinarith [sq_nonneg (8 - 5*t),
      mul_nonneg (mul_nonneg (by linarith : 0 ≤ t) (sub_nonneg.mpr h₂)) (sub_nonneg.mpr h₁)]
  · have h₃ : 0 ≤ -t^2 + 14*t - 15 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr h₂) h₃]

lemma partial_gain {p t : ℝ} (hp : 0 < p) (h : 0 < t) (u : t ≤ p^2) :
    (1224:ℝ)/(1000*p) ≤ 1/(2*t) + t/p^2 - t^2/(4*p^4) := by
  have h₀ : t^2/(4*p^4) ≤ t/(4*p^2) := by
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr u) h.le]
  have h₁ : (1224:ℝ)/(1000*p) ≤ 1/(2*t) + (3*t)/(4*p^2) := by
    field_simp
    nlinarith [sq_nonneg (125*p - 153*t),sq_nonneg t]
  have ht : t/p^2 = 3*t/(4*p^2)+t/(4*p^2) := by ring
  linarith

lemma bound_mid {p : ℕ} (hp : p.Prime) {t : ℝ} (h : 1 ≤ t) (u : t ≤ (p:ℝ)^2) :
    reserve p ≤ Real.log p - 5/4 + 1/(2*t) + t/(p:ℝ)^2 - t^2/(4*(p:ℝ)^4) := by
  have ht : 0 < t := by linarith
  have gp : (0:ℝ) < p := by exact_mod_cast hp.pos
  have a := partial_gain gp ht u
  unfold reserve
  split
  next e =>
    subst p
    norm_num at u ⊢
    have b : (37:ℝ)/64 ≥ 5/4 - 1/(2*t) - t/4 + t^2/64 := by
      field_simp
      linarith [model_poly h u]
    norm_num at b
    linarith [Real.log_two_gt_d9]
  split
  next e =>
    subst p
    norm_num at a ⊢
    linarith [Real.log_three_gt_d9]
  split
  next e =>
    subst p
    norm_num at a ⊢
    linarith [Real.log_five_gt_d9]
  linarith [show (0:ℝ) < 1224/(1000*p) by positivity]

lemma reserve_low {p : ℕ} (hp : p.Prime) :
    reserve p ≤ Real.log p - 1/2 := by
  unfold reserve
  split
  next e => subst p; norm_num; linarith [Real.log_two_gt_d9]
  split
  next e => subst p; norm_num; linarith [Real.log_three_gt_d9]
  split
  next e => subst p; norm_num; linarith [Real.log_five_gt_d9]
  linarith

lemma bound_model {p : ℕ} (hp : p.Prime) {t : ℝ} (ht : 0 < t) :
    reserve p ≤ model p t := by
  have gp : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hh : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  unfold model
  split
  next h =>
    have a := bound_mid hp le_rfl (show (1:ℝ) ≤ (p:ℝ)^2 by nlinarith)
    have b : ((1:ℝ)-t)/(p:ℝ)^2 ≤ 1-t := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h.le) (show 0 ≤ (p:ℝ)^2-1 by nlinarith)]
    have c : t^2/(4*(p:ℝ)^4) ≤ 1/(4*(p:ℝ)^4) :=
      div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    rw [sub_div] at b
    linarith [Real.log_le_sub_one_of_pos ht]
  next h =>
    split
    next e => exact bound_mid hp (le_of_not_gt h) e
    exact (reserve_low hp).trans (le_add_of_nonneg_right (by positivity))

lemma log7_low {p : ℕ} (hp : 7 ≤ p) : (1941:ℝ)/1000 < Real.log p := by
  have a := Real.log_le_sub_one_of_pos (show (0:ℝ) < 16/15 by norm_num)
  have b := Real.log_le_sub_one_of_pos (show (0:ℝ) < 15/14 by norm_num)
  have e : Real.log ((16:ℝ)/15) + Real.log ((15:ℝ)/14) = 3*Real.log 2 - Real.log 7 := by
    rw [←Real.log_mul (by norm_num) (by norm_num),
      show (16:ℝ)/15*(15/14)=2^3/7 by norm_num,
      Real.log_div (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  exact lt_of_lt_of_le (by linarith [Real.log_two_gt_d9] : (1941:ℝ)/1000 < Real.log 7)
    (Real.log_le_log (by norm_num) (by exact_mod_cast hp))

end A379442.Numerical
end

noncomputable section
namespace A379442.Action

open Finset A379442.Abel A379442.Numerical
open scoped Classical

def K (p t u : ℝ) :=
  (if 1 < u ∧ u < t then 1 - 1/(2*u) else 0) -
    (if t/p^2 ≤ u ∧ u < 1 then u*(1-u/2) else 0)
def main (p t : ℝ) := model p t + (Real.log t - Real.log p)
def endpoint (p t x : ℝ) := min 1 (t/p^2) * x
def upper (t x : ℝ) := max 1 t * x
def right (t : ℝ) := decide (t ≤ 1)

def collection (n W B : ℕ) : Atoms :=
  ⟨(range B).filter (fun v ↦ Squarefree v ∧ Nat.Coprime v n),
    fun v ↦ Nat.gcd W v, fun v ↦ (v:ℝ) * Nat.gcd W v⟩

variable {n W B v : ℕ} {x p t ρ : ℝ}

lemma kernel_stop (p t : ℝ) : endsAt (K p t) (max 1 t) := by
  intro u hu
  have h1 := (le_max_left 1 t).trans hu
  have ht := (le_max_right 1 t).trans hu
  simp [K,not_lt.mpr ht,not_lt.mpr h1]

lemma main_eq (hp : 1 ≤ p) (ht : 0 < t) (hx : 0 < x) :
    fr x (upper t x) - fr x x - (br x x - br x (endpoint p t x)) = main p t := by
  have hp' : 0 < p := by linarith
  have hpp : 1 ≤ p^2 := by nlinarith
  unfold main model upper endpoint fr br
  split
  next h =>
    have hu : t/p^2 ≤ 1 := (div_le_one (by positivity)).mpr (h.le.trans hpp)
    rw [max_eq_left h.le,min_eq_right hu]
    field_simp
    ring
  next h =>
    rw [max_eq_right (le_of_not_gt h), Real.log_mul ht.ne' hx.ne']
    split
    next hu =>
      rw [min_eq_right ((div_le_one (by positivity)).mpr hu)]
      field_simp
      ring
    next hu =>
      rw [min_eq_left ((one_le_div (by positivity)).mpr (le_of_not_ge hu))]
      field_simp
      ring

lemma start_cond {A : Atoms} {i : ℕ} (hx : 0 < x) :
    A.through x true i ↔ A.x i / x ≤ 1 := by
  rw [div_le_one hx]; simp [Atoms.through,le_iff_lt_or_eq]

lemma end_cond {A : Atoms} {i : ℕ} (hx : 0 < x) :
    A.through (upper t x) (right t) i ↔ A.x i / x ≤ 1 ∨ A.x i / x < t := by
  unfold upper right
  rcases le_or_gt t 1 with h|h
  · rw [max_eq_left h,decide_eq_true h,one_mul,start_cond hx]
    exact ⟨Or.inl, fun h' ↦ h'.elim id (fun h' ↦ h'.le.trans h)⟩
  rw [max_eq_right h.le,decide_eq_false h.not_ge]
  have hu : A.x i / x < t ↔ A.x i < t*x := div_lt_iff₀ hx
  simp only [Atoms.through,Bool.false_eq_true,and_false,or_false]
  exact ⟨fun h' ↦ Or.inr (hu.mpr h'),fun h' ↦ hu.mp (h'.elim (fun h' ↦ h'.trans_lt h) id)⟩

lemma fwd_term {A : Atoms} {i : ℕ} (hx : 0 < x) (w y : ℝ)
    (hw : A.w i = w) (he : A.x i = y*w) (hy : 0 < y) (hp : 0 < w) :
    (if A.through (upper t x) (right t) i then A.w i * fw x (A.x i) else 0) -
      (if A.through x true i then A.w i * fw x (A.x i) else 0) =
    (if 1 < A.x i/x ∧ A.x i/x < t then 1 - 1/(2*(A.x i/x)) else 0) / y := by
  rcases le_or_gt (A.x i/x) 1 with h | h
  · have h₀ := (start_cond (A:=A) (i:=i) hx).mpr h
    have h₁ := (end_cond (A:=A) (i:=i) (t:=t) hx).mpr (Or.inl h)
    rw [if_pos h₁,if_pos h₀,if_neg (fun H ↦ h.not_gt H.1),sub_self,zero_div]
  rw [if_neg (mt (start_cond hx).mp h.not_ge)]
  by_cases ht : A.x i/x < t
  · rw [if_pos ((end_cond hx).mpr (Or.inr ht)),if_pos ⟨h,ht⟩,sub_zero,hw,he,fw]
    field_simp
  rw [if_neg (mt (end_cond hx).mp (not_or.mpr ⟨h.not_ge,ht⟩)),
    if_neg (fun H ↦ ht H.2),sub_zero,zero_div]

lemma back_term {A : Atoms} {i : ℕ} (hx : 0 < x) (w y : ℝ)
    (hw : A.w i = w) (he : A.x i = y*w) (hy : 0 < y) :
    (if A.through x false i then A.w i * bw x (A.x i) else 0) -
      (if A.through (endpoint p t x) false i then A.w i * bw x (A.x i) else 0) =
    (if t/p^2 ≤ A.x i/x ∧ A.x i/x < 1 then A.x i/x*(1-A.x i/x/2) else 0) / y := by
  have h₀ : A.through x false i ↔ A.x i/x < 1 := by
    rw [div_lt_one hx];simp [Atoms.through]
  have h₁ : A.through (endpoint p t x) false i ↔ A.x i/x < 1 ∧ A.x i/x < t/p^2 := by
    simp only [Atoms.through,Bool.false_eq_true,and_false,or_false,endpoint]
    rw [←div_lt_iff₀ hx, lt_min_iff]
  by_cases h : A.x i/x < 1
  · rw [if_pos (h₀.mpr h)]
    by_cases ht : A.x i/x < t/p^2
    · rw [if_pos (h₁.mpr ⟨h,ht⟩),if_neg (fun H ↦ ht.not_ge H.1),sub_self,zero_div]
    rw [if_neg (fun H ↦ ht (h₁.mp H).2),if_pos ⟨le_of_not_gt ht,h⟩,sub_zero,hw,he,bw]
    field_simp
  rw [if_neg (mt h₀.mp h),if_neg (fun H ↦ h (h₁.mp H).1),if_neg (fun H ↦ h H.2),
    sub_zero,zero_div]

lemma arcs_eq (n W B : ℕ) (hx : 0 < x) (hB : upper t x ≤ B) (p : ℝ) :
    let A := collection n W B
    A.upto (upper t x) (right t) (fw x) - A.upto x true (fw x) -
      (A.upto x false (bw x) - A.upto (endpoint p t x) false (bw x)) =
    value n W (K p t) x := by
  let A := collection n W B
  rw [value_eq_sum n W (kernel_stop p t) hx hB]
  dsimp only
  unfold Atoms.upto
  rw [←sum_sub_distrib,←sum_sub_distrib,←sum_sub_distrib]
  have he : ∑ v ∈ range B, item n W (K p t) x v = ∑ v ∈ A.S, item n W (K p t) x v := by
    symm
    apply sum_subset (filter_subset _ _)
    intro v hv he
    rw [item,if_neg (fun h ↦ he (mem_filter.mpr ⟨hv,h⟩))]
  rw [he]
  apply sum_congr rfl
  intro v hv
  have h : Squarefree v ∧ Nat.Coprime v n := (mem_filter.mp hv).2
  have hp := Nat.pos_of_ne_zero h.1.ne_zero
  have hw := Nat.gcd_pos_of_pos_right W hp
  have hv' : 0 < (v:ℝ) := by positivity
  have hw' : 0 < (Nat.gcd W v:ℝ) := by positivity
  rw [fwd_term (A:=A) (i:=v) hx (Nat.gcd W v) v rfl rfl hv' hw',
    back_term (A:=A) (i:=v) hx (Nat.gcd W v) v rfl rfl hv',←sub_div,
    item,if_pos h]
  rfl

def envelope (n W : ℕ) (ρ : ℝ) (E : ℝ → ℝ) :=
  ∀ B : ℕ, ∀ x : ℝ, 0 < x → x < B → ∀ i,
    |(collection n W B).discrepancy ρ x i| ≤ E x * √x

def window (E F : ℝ → ℝ) :=
  ∀ x : ℝ, 0 < x → ∃ a b u v r s : ℝ,
    0 < a ∧ a ≤ x ∧ x ≤ b ∧ 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ r ∧ 0 ≤ s ∧
    (∀ t, x ≤ t → t ≤ b → E t ≤ u) ∧ (∀ t, b ≤ t → E t ≤ v) ∧
    (∀ t, a ≤ t → t ≤ x → E t ≤ r) ∧ (∀ t, 0 < t → t ≤ a → E t ≤ s) ∧
    E x + 4*u/3 + 2*v*√x/√b + 76*r/100 + s*√a/√x ≤ F x

lemma directional (f g F G : ℝ) (hF : |f| ≤ F) (hG : |g| ≤ G) :
    |f-g| ≤ F+G :=
  (abs_sub _ _).trans (add_le_add hF hG)

theorem envelope_bound {E F : ℝ → ℝ} (hp : 1 ≤ p) (ht : 0 < t)
    (he : envelope n W ρ E) (hw : window E F) :
    bound n W (K p t) (ρ * main p t) F := by
  intro x hx
  obtain ⟨a,b,u,v,r,s,ha,ha',hb,hu,hv,hr,hS,hf,hf',hg,hg',hfmax⟩ := hw x hx
  obtain ⟨B,hB⟩ := exists_nat_gt (max b (upper t x))
  have hbB := (le_max_left _ _).trans_lt hB
  have htB := (le_max_right _ _).trans_lt hB
  have hxB := hb.trans_lt hbB
  let A := collection n W B
  have hwf : cover A ρ u x b := fun y hy i ↦
    (he B y (hx.trans_le hy.1) (hy.2.trans_lt hbB) i).trans
      (mul_le_mul_of_nonneg_right (hf y hy.1 hy.2) (Real.sqrt_nonneg y))
  have hwf' : cover A ρ v b (upper t x) := fun y hy i ↦
    (he B y ((hx.trans_le hb).trans_le hy.1) (hy.2.trans_lt htB) i).trans
      (mul_le_mul_of_nonneg_right (hf' y hy.1) (Real.sqrt_nonneg y))
  have hwg : cover A ρ r a x := fun y hy i ↦
    (he B y (ha.trans_le hy.1) (hy.2.trans_lt hxB) i).trans
      (mul_le_mul_of_nonneg_right (hg y hy.1 hy.2) (Real.sqrt_nonneg y))
  have hp' : 0 < p := by linarith
  have h0 : 0 < endpoint p t x := by unfold endpoint; positivity
  have hend : endpoint p t x ≤ x := mul_le_of_le_one_left hx.le (min_le_left _ _)
  have hup : x ≤ upper t x := le_mul_of_one_le_left hx.le (le_max_left _ _)
  have hwg' : cover A ρ s (endpoint p t x) a := fun y hy i ↦
    (he B y (h0.trans_le hy.1) ((hy.2.trans ha').trans_lt hxB) i).trans
      (mul_le_mul_of_nonneg_right (hg' y (h0.trans_le hy.1) hy.2) (Real.sqrt_nonneg y))
  have hfwd := fwd_arc A hx hup hb hu hv true (right t) hwf hwf' (he B x hx hxB true)
  have hbwd := back_arc A hx h0.le hend ha' ha.le hr hS false false hwg hwg' (he B x hx hxB false)
  have hc := directional _ _ _ _ hfwd hbwd
  have eq := arcs_eq n W B hx htB.le p
  change A.upto _ _ _ - A.upto _ _ _ - (A.upto _ _ _ - A.upto _ _ _) = _ at eq
  unfold error
  rw [←eq,←main_eq hp ht hx]
  have hcomp := mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg x)
  refine le_trans ?_ hfmax
  convert hcomp using 1
  · congr 2
    ring
  · field_simp
    ring_nf
    rw [Real.sq_sqrt hx.le]
    ring

lemma constant_window {u : ℝ} (hu : 0 ≤ u) :
    window (fun _ ↦ u) (fun _ ↦ 7*u) := by
  intro x hx
  refine ⟨x,x,u,u,u,u,hx,le_rfl,le_rfl,hu,hu,hu,hu,
    fun _ _ _ ↦ le_rfl,fun _ _ ↦ le_rfl,fun _ _ _ ↦ le_rfl,fun _ _ _ ↦ le_rfl,?_⟩
  rw [mul_div_cancel_right₀ _ (by positivity : √x ≠ 0),
      mul_div_cancel_right₀ _ (by positivity : √x ≠ 0)]
  linarith

end A379442.Action
end

noncomputable section
namespace A379442.Sieve
open Finset A379442.Action A379442.Abel
open scoped Classical

variable {p n B : ℕ} {x : ℝ}

lemma rho_prime (hp : p.Prime) : rho p = (6/Real.pi^2)*p/(p+1:ℝ) := by
  have h := rho_step (n:=1) hp (by simpa using hp.ne_one)
  rwa [one_mul,rho_one] at h

lemma rho_range (hp : p.Prime) : 1/10 ≤ rho p ∧ rho p ≤ 1 := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h : 0 < Real.pi := Real.pi_pos
  have l : 9 ≤ Real.pi^2 := by nlinarith [Real.pi_gt_three]
  have u : Real.pi^2 ≤ 16 := by nlinarith [Real.pi_lt_four]
  rw [rho_prime hp]
  constructor <;> field_simp <;> nlinarith

lemma exact_discrepancy (n : ℕ) (hx : 0 < x) (hb : x < B) (c : ℝ) :
    (collection n 1 B).discrepancy c x true = sqCount n x - c*x := by
  let A := collection n 1 B
  have h : A.S.filter (A.through x true) = (cp n x).filter Squarefree := by
    ext v
    simp only [A,collection,Atoms.through,Nat.gcd_one_left,Nat.cast_one,mul_one,
      mem_filter,mem_range,mem_cp hx.le,and_true,←le_iff_lt_or_eq]
    constructor
    · rintro ⟨⟨_,hs,hc⟩,hu⟩
      exact ⟨⟨Nat.pos_of_ne_zero hs.ne_zero,hu,hc⟩,hs⟩
    · rintro ⟨⟨_,hu,hc⟩,hs⟩
      exact ⟨⟨by exact_mod_cast (hu.trans_lt hb),hs,hc⟩,hu⟩
  change A.discrepancy c x true = _
  rw [Atoms.discrepancy,sqCount,←sum_filter,←sum_filter,h]
  simp [A,collection]

end A379442.Sieve
end

noncomputable section
namespace A379442.Action
open Finset A379442.Sieve A379442.Numerical

def loss (q : ℕ) := (2:ℝ)/(√q - 1)

lemma root_pos {q : ℕ} (hq : q.Prime) : 0 < √(q:ℝ)-1 := by
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  exact sub_pos.mpr ((Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 1)).mpr (by linarith))

end A379442.Action
end

noncomputable section
namespace A379442.Numerical
open Finset A379442.Action A379442.Sieve
open scoped Classical

def regular (p R : ℕ) :=
  potential p R = 0 ∧ ∀ t u v, adjust p R t u v = 0 ∧ adjust p t R u v = 0

lemma pot_nonpos (p t : ℕ) : potential p t ≤ 0 := by
  unfold potential
  split_ifs <;> norm_num

lemma gridBonus_pos (p R : ℕ) : 0 ≤ gridBonus p R := by
  unfold gridBonus
  split
  next => exact mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  exact le_rfl

lemma sleepy {p R : ℕ} (hs : (sheet p R).points = []) (he : potential p R = 0) :
    regular p R := by
  refine ⟨he,?_⟩
  intro t u v
  simp [adjust,coupon,hs]

lemma regular_big {p R : ℕ} (h : 777 < R ∨ 5 < p) : regular p R := by
  apply sleepy
  · have hv : Bool.and (Nat.ble p 5) (Nat.ble R 777) = false := by
      rw [←Bool.not_eq_true,Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq]
      omega
    rw [sheet,hv,cond_false];rfl
  unfold potential
  split_ifs <;> norm_num
  all_goals omega

def nominal (p u v : ℕ) := if u < v then
  (1-(u:ℝ)/(2*v:ℝ))/(density p*v) else 0



lemma clean_weight {p r t u v : ℕ} (he : ∀ u v, adjust p r t u v = 0)
    (hp : p.Prime) (hu : 0 < u) (hv : 0 < v) :
    scaled p r t u v = if u < v then (1-(u:ℝ)/(2*v:ℝ))/(density p*v) else 0 := by
  have hn : 0 < density p := by linarith [den_low hp]
  have hu' : (0:ℝ) < u := by positivity
  have hv' : (0:ℝ) < v := by positivity
  simp only [scaled,he,min_eq_right (by norm_num : (0:ℝ) ≤ 1),ite_self,add_zero]
  apply max_eq_right
  split
  next h =>
    have h' : (u:ℝ) < v := by exact_mod_cast h
    exact div_nonneg (sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith)))
      (by positivity)
  exact le_rfl

variable {p R A j v : ℕ}

lemma label_factor (R v : ℕ) :
    (back R v : ℝ) * (Nat.gcd R v:ℝ) = R := by
  exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left R v)

lemma label_ratio (hr : 0 < R) (v : ℕ) :
    ((v:ℝ)*Nat.gcd R v)/R = (v:ℝ)/back R v := by
  have h := back_pos v hr
  rw [div_eq_div_iff (by positivity) (by positivity),mul_assoc,mul_comm (Nat.gcd R v:ℝ),
    label_factor]

lemma mem_lower (hv : Allowed p v) (R j : ℕ) :
    v ∈ lowerSet p R j ↔ label R v < j := by
  rw [lowerSet,mem_filter,mem_range]
  exact ⟨fun h ↦ h.2.2,fun h ↦ ⟨(label_ge R (allowed_pos hv)).trans_lt h,hv,h⟩⟩

def ordinaryF (p R v : ℕ) := nominal p (back R v) v
def ordinaryB (p R v : ℕ) := nominal p v (back R v)

lemma clean_forward (hp : p.Prime) (hr : 0 < R) (hv : Allowed p v) :
    (if v ∈ lowerSet p R j then ordinaryF p R v else 0) =
    (if 1 < (v:ℝ)/back R v ∧ (label R v:ℝ)/R < (j:ℝ)/R
      then 1 - 1/(2*((v:ℝ)/back R v)) else 0) / v / density p := by
  have hv' := allowed_pos hv
  have hu := back_pos v hr
  have h1 : 1 < (v:ℝ)/back R v ↔ back R v < v := by
    rw [one_lt_div (by positivity)]; norm_cast
  have h2 : (label R v:ℝ)/R < (j:ℝ)/R ↔ label R v < j := by
    rw [div_lt_div_iff_of_pos_right (by positivity)];norm_cast
  simp only [ordinaryF,nominal,h1,h2,mem_lower hv]
  have hn : 0 < density p := by linarith [den_low hp]
  by_cases hl : back R v < v
  · simp only [hl,if_true,true_and]
    split
    · field_simp
    simp
  simp [hl]

lemma clean_backward (hp : p.Prime) (hr : 0 < R) (hv : Allowed p v) :
    (if v ∈ upperSet p R j then ordinaryB p R v else 0) =
    (if (j:ℝ)/R/(p:ℝ)^2 ≤ (label R v:ℝ)/R ∧ (v:ℝ)/back R v < 1
      then (v:ℝ)/back R v*(1-(v:ℝ)/back R v/2) else 0) / v / density p := by
  have hn : 0 < density p := by linarith [den_low hp]
  have hp' := hp.pos
  have hv' := allowed_pos hv
  have hu := back_pos v hr
  have hv1 : 1 ≤ v := hv'
  have h1 : (v:ℝ)/back R v < 1 ↔ v < back R v := by
    rw [div_lt_one (by positivity)]; norm_cast
  have h2 : (j:ℝ)/R/(p:ℝ)^2 ≤ (label R v:ℝ)/R ↔ j ≤ p^2*label R v := by
    rw [div_right_comm,div_le_div_iff_of_pos_right (by positivity),div_le_iff₀ (by positivity),
      mul_comm]
    norm_cast
  have h3 : v < back R v → v ≤ 1000000*R := fun h ↦
    (h.le.trans (Nat.div_le_self R _)).trans (by omega)
  simp only [ordinaryB,nominal,h1,h2,upperSet,mem_filter,mem_Icc,hv,true_and]
  by_cases hl : v < back R v
  · have h := h3 hl
    simp only [hl,if_true,h,hv1,and_true,true_and]
    split <;> [field_simp; simp]
  simp [hl]

lemma clean_term (hp : p.Prime) (hr : 0 < R) (j v : ℕ) :
    (if v ∈ lowerSet p R j then ordinaryF p R v else 0) -
      (if v ∈ upperSet p R j then ordinaryB p R v else 0) =
    item p R (K p ((j:ℝ)/R)) R v / density p := by
  have hc : (Squarefree v ∧ v.Coprime p) ↔ Allowed p v := by
    rw [Allowed,Nat.coprime_comm,hp.coprime_iff_not_dvd]
  by_cases hv : Allowed p v
  · rw [clean_forward hp hr hv,clean_backward hp hr hv,←sub_div,←sub_div,
      item,if_pos (hc.mpr hv)]
    unfold K label
    rw [Nat.cast_mul,label_ratio hr v]
  have hl : v ∉ lowerSet p R j := fun h ↦ hv (mem_filter.mp h).2.1
  have hu : v ∉ upperSet p R j := fun h ↦ hv (mem_filter.mp h).2.1
  rw [if_neg hl,if_neg hu,item,if_neg (mt hc.mp hv),zero_div,sub_zero]

end A379442.Numerical
end

noncomputable section
namespace A379442.Numerical
open Finset A379442.Action A379442.Sieve
open scoped Classical

variable {p R A j v : ℕ}

def row (p R A v j : ℕ) : Prop :=
  Real.log j - Real.log (p*R : ℕ) + 1/10000 - gridBonus p R +
       (potential p (neighborRad A v) - potential p R) ≤
     (∑ w ∈ lowerSet p R j, forward p R A w) -
     (∑ w ∈ upperSet p R j, backward p R A w)

lemma sum_extend (U S : Finset ℕ) (hu : U ⊆ S) (f : ℕ → ℝ) :
    (∑ v ∈ U, f v) = ∑ v ∈ S, if v ∈ U then f v else 0 := by
  have h : S.filter (· ∈ U) = U := by
    ext v
    exact mem_filter.trans (and_iff_right_of_imp (fun hv ↦ hu hv))
  rw [←sum_filter,h]

lemma ordinary_sum (hp : p.Prime) (hr : 0 < R) (j : ℕ) :
    (∑ w ∈ lowerSet p R j, ordinaryF p R w) -
     (∑ w ∈ upperSet p R j, ordinaryB p R w) =
    value p R (K p ((j:ℝ)/R)) R / density p := by
  let B := j+1000000*R+1
  have hl : lowerSet p R j ⊆ range B := by
    intro w hw
    have := mem_range.mp (mem_filter.mp hw).1
    exact mem_range.mpr (by unfold B; omega)
  have hu : upperSet p R j ⊆ range B := by
    intro w hw
    have := (mem_Icc.mp (mem_filter.mp hw).1).2
    exact mem_range.mpr (by unfold B; omega)
  have hR : (0:ℝ) < R := by positivity
  have hb : max 1 ((j:ℝ)/R) * R ≤ B := by
    rw [max_mul_of_nonneg _ _ hR.le,one_mul,div_mul_cancel₀ _ hR.ne']
    exact_mod_cast (max_le (by unfold B; omega) (by unfold B; omega) : max R j ≤ B)
  rw [sum_extend _ _ hl,sum_extend _ _ hu,←sum_sub_distrib,
      value_eq_sum p R (kernel_stop _ _) hR hb,Finset.sum_div]
  exact sum_congr rfl (fun w _ ↦ clean_term hp hr j w)

lemma clean_sum (hp : p.Prime) (hr : 0 < R) (he : regular p R) (A j : ℕ) :
    (∑ w ∈ lowerSet p R j, forward p R A w) -
     (∑ w ∈ upperSet p R j, backward p R A w) =
    value p R (K p ((j:ℝ)/R)) R / density p := by
  rw [←ordinary_sum hp hr]
  apply congrArg₂ (· - ·) <;> apply sum_congr rfl <;> intro v hv
  · have hv' := allowed_pos (mem_filter.mp hv).2.1
    exact clean_weight (fun u v ↦ (he.2 _ u v).1) hp (back_pos v hr) hv'
  have hv' := allowed_pos (mem_filter.mp hv).2.1
  exact clean_weight (fun u v ↦ (he.2 _ u v).2) hp hv' (back_pos v hr)

lemma atom_label (p R B v : ℕ) : (collection p R B).x v = (label R v : ℝ) := by
  simp [collection,label]

lemma row_bound (hp : p.Prime) (hr : 0 < R) (he : regular p R) (hj : 0 < j)
    (hl : rho p * (Real.log ((j:ℝ)/R) - Real.log p + 1/10000) ≤
      value p R (K p ((j:ℝ)/R)) R) : row p R A v j := by
  have hn : 0 < density p := by linarith [den_low hp]
  have hp' := hp.pos
  have hd : rho p = density p := rho_prime hp
  rw [hd,Real.log_div (by positivity) (by positivity)] at hl
  rw [row,clean_sum hp hr he,le_div_iff₀ hn,he.1,Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity)]
  apply le_trans _ hl
  rw [mul_comm (density p)]
  exact mul_le_mul_of_nonneg_right (by
    linarith [gridBonus_pos p R,pot_nonpos p (neighborRad A v)]) hn.le

end A379442.Numerical
end

noncomputable section
namespace A379442.Action
open Finset A379442.Sieve A379442.Abel
open scoped Classical
variable {p R B : ℕ} {x c : ℝ}

def countF (i : Bool) (u : ℝ) := if u < 1 ∨ u = 1 ∧ i = true then u else 0

lemma count_stop (i : Bool) : endsAt (countF i) 2 := by
  intro t ht
  exact if_neg (fun h ↦ h.elim (fun h' ↦ by linarith) (fun h' ↦ by linarith [h'.1]))

lemma count_discrepancy (i : Bool) (p R : ℕ) (c : ℝ) (hx : 0 < x) (hb : 2*x ≤ B) :
    (collection p R B).discrepancy c x i = error p R (countF i) c x * x := by
  let A := collection p R B
  change A.discrepancy c x i = _
  rw [Atoms.discrepancy,error,sub_mul, value_eq_sum _ _ (count_stop i) hx hb]
  have he : ∑ v ∈ range B, item p R (countF i) x v = ∑ v ∈ A.S, item p R (countF i) x v := by
    symm
    apply sum_subset (filter_subset _ _)
    intro v hv hu
    rw [item,if_neg (fun h ↦ hu (mem_filter.mpr ⟨hv,h⟩))]
  rw [he,sum_mul]
  congr 1
  apply sum_congr rfl
  intro v hv
  have h : Squarefree v ∧ Nat.Coprime v p := (mem_filter.mp hv).2
  have hp := Nat.pos_of_ne_zero h.1.ne_zero
  simp only [item,if_pos h,countF,div_lt_one hx,div_eq_one_iff_eq hx.ne']
  simp only [A,collection,Atoms.through]
  split
  · field_simp
  simp

end A379442.Action
end

namespace A379442.Pack
open Finset
variable {n B k i j : ℕ} {f : ℕ → ℕ}

def seq (B n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, f i * B^i
def ones (B n : ℕ) := ∑ i ∈ range n, B^i
def digit (B i x : ℕ) := x/B^i%B
def pref (f : ℕ → ℕ) (n : ℕ) := ∑ i ∈ range (n+1), f i
def low (f : ℕ → ℕ) (B n : ℕ) := ∀ i < n, f i < B

lemma seq_succ : seq B (n+1) f = seq B n f + f n * B^n := sum_range_succ _ _
lemma ones_succ : ones B (n+1) = ones B n + B^n := sum_range_succ _ _
lemma ones_mul : 1 + B * ones B n = ones B (n+1) := by
  induction n with
  | zero => simp [ones]
  | succ n ih =>
    rw [ones_succ (n:=n+1),ones_succ (n:=n),mul_add,←add_assoc,ih,ones_succ (n:=n)]
    ring

lemma rep_eq (h : 1 < B) : (B^n - 1)/(B-1) = ones B n := by
  rw [←geom_sum_mul_of_one_le h.le n,Nat.mul_div_cancel _ (Nat.sub_pos_of_lt h)]
  rfl

lemma seq_low (_hb : 1 < B) (h : low f B n) : seq B n f < B^n := by
  induction n with
  | zero => simp [seq]
  | succ n ih =>
    have hh := ih (fun i hi ↦ h i (by omega))
    have hf := h n (by omega)
    rw [seq_succ,pow_succ]
    calc
      _ < B^n + f n * B^n := Nat.add_lt_add_right hh _
      _ = B^n * (f n + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hf

lemma seq_extend (h : j ≤ n) : ∃ d, seq B n f = seq B j f + d * B^j := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨0,by simp⟩
  | succ n h ih =>
    obtain ⟨d,hd⟩ := ih
    refine ⟨d+f n*B^(n-j),?_⟩
    rw [seq_succ,hd,add_mul,mul_assoc _ (B^(n-j)),←pow_add,Nat.sub_add_cancel h,add_assoc]

lemma digit_seq (hb : 1 < B) (h : low f B n) (hi : i < n) (d : ℕ) :
    digit B i (seq B n f + d * B^n) = f i := by
  have hp : 0 < B := by omega
  have hl := seq_low hb (show low f B i from fun j hj ↦ h j (by omega))
  obtain ⟨a,ha⟩ := seq_extend (B:=B) (f:=f) (show i+1 ≤ n from hi)
  have he : seq B n f + d*B^n = seq B i f +
       (f i + (a+d*B^(n-(i+1)))*B)*B^i := by
    have hs : B^n = B^(n-(i+1))*B^(i+1) := by
      rw [←pow_add,Nat.sub_add_cancel hi]
    rw [ha,seq_succ,hs,pow_succ]
    ring
  rw [digit,he,Nat.add_mul_div_right _ _ (by positivity),Nat.div_eq_of_lt hl,zero_add,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (h i hi)]

lemma digit_of_low (hb : 1 < B) (h : low f B n) (hi : i < n) :
    digit B i (seq B n f) = f i := by
  simpa using digit_seq hb h hi 0

def carry (B n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, f i * ones B i

lemma carry_eq (B n : ℕ) (f : ℕ → ℕ) :
    carry B n f + seq B n f = (∑ i ∈ range n, f i) + B*carry B n f := by
  unfold carry seq
  rw [←sum_add_distrib,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have h := ones_mul (B:=B) (n:=i)
  rw [ones_succ] at h
  calc
    _ = f i * (ones B i + B^i) := by ring
    _ = _ := by rw [←h];ring

lemma seq_pref (B n : ℕ) (f : ℕ → ℕ) :
    seq B n f * ones B n = seq B n (pref f) + carry B n f * B^n := by
  induction n with
  | zero => simp [seq,carry]
  | succ n ih =>
    have hc : carry B (n+1) f = carry B n f + f n * ones B n := sum_range_succ _ _
    have hs : pref f n = (∑ i ∈ range n, f i) + f n := sum_range_succ _ _
    rw [seq_succ,seq_succ,ones_succ,hc,hs,pow_succ]
    calc
      _ = seq B n f * ones B n + B^n *
           (seq B n f + f n * (ones B n+B^n)) := by ring
      _ = seq B n (pref f) + B^n *
           (carry B n f + seq B n f + f n * (ones B n+B^n)) := by rw [ih];ring
      _ = _ := by rw [carry_eq,←ones_succ,←ones_mul];ring

lemma packed_digits (hb : 1 < B) (h : low (pref f) B n) (hi : i < n) :
    digit B i (seq B n f * ones B n) = pref f i := by
  rw [seq_pref]
  exact digit_seq hb h hi _

def pow2 (n : ℕ) := Nat.shiftLeft 1 n
def mask (n : ℕ) := Nat.sub (pow2 n) 1
def stripe (n k : ℕ) :=
  Nat.land (mask n) (Nat.div (mask (Nat.mul k (Nat.add 1 (Nat.div n k)))) (mask k))

lemma pow2_eq (i : ℕ) : pow2 i = 2^i := by simp [pow2,Nat.shiftLeft_eq]
lemma mask_eq (i : ℕ) : mask i = 2^i-1 := by rw [mask,pow2_eq];rfl

lemma stripe_bit (hk : 0 < k) (hi : i < n) : (stripe n k).testBit i = true ↔ k ∣ i := by
  have hB : 1 < 2^k := Nat.one_lt_two_pow hk.ne'
  let m := 1+n/k
  have h : i/k < m := Nat.lt_of_le_of_lt (Nat.div_le_div_right hi.le)
    (by unfold m;omega)
  have hr : digit (2^k) (i/k) (ones (2^k) m) = 1 := by
    have hs : ones (2^k) m = seq (2^k) m (fun _ ↦ 1) := by simp [ones,seq]
    rw [hs]
    exact digit_of_low hB (fun _ _ ↦ hB) h
  have hg := congrArg (fun x : ℕ ↦ x.testBit (i%k)) hr
  dsimp only [digit] at hg
  rw [Nat.testBit_mod_two_pow,decide_eq_true (Nat.mod_lt i hk),Bool.true_and,
    ←pow_mul,Nat.testBit_div_two_pow,Nat.mod_add_div] at hg
  change ((mask n) &&& (mask (k*m) / mask k)).testBit i = true ↔ _
  rw [mask_eq,mask_eq,mask_eq,pow_mul,rep_eq hB,Nat.testBit_and,
    Nat.testBit_two_pow_sub_one,decide_eq_true hi,Bool.true_and,hg,
    Nat.testBit_one_eq_true_iff_self_eq_zero,Nat.dvd_iff_mod_eq_zero]

end A379442.Pack
namespace A379442.Pack
open scoped Classical
variable {p n i j : ℕ}

def exclude (n p : ℕ) : ℕ → ℕ
  | 0 => cond (Nat.beq p 1) 0 (stripe n p)
  | j+1 =>
    let q := Nat.add j 2
    Nat.lor (exclude n p j) (stripe n (Nat.mul q q))

lemma exclude_bit (hp : p = 1 ∨ p.Prime) (hi : i < n) (j : ℕ) :
    (exclude n p j).testBit i = true ↔ ¬i.Coprime p ∨ ∃ q, 2 ≤ q ∧ q ≤ j+1 ∧ q*q ∣ i := by
  induction j with
  | zero =>
    have h : ¬∃ q, 2 ≤ q ∧ q ≤ 0+1 ∧ q*q ∣ i := by omega
    rw [or_iff_left h,exclude]
    rcases hp with rfl|hp
    · simp
    have he : Nat.beq p 1 = false := by rw [←Bool.not_eq_true,Nat.beq_eq]; exact hp.ne_one
    rw [he,cond_false,stripe_bit hp.pos hi,Nat.coprime_comm,hp.coprime_iff_not_dvd,not_not]
  | succ j ih =>
    rw [exclude]
    change ((exclude n p j) ||| stripe n ((j+2)*(j+2))).testBit i = true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,ih,stripe_bit (by positivity) hi]
    constructor
    · rintro ((h|⟨q,hq,hu,hd⟩)|h)
      · exact Or.inl h
      · exact Or.inr ⟨q,hq,by omega,hd⟩
      · exact Or.inr ⟨j+2,by omega,le_rfl,h⟩
    rintro (h|⟨q,hq,hu,hd⟩)
    · exact Or.inl (Or.inl h)
    by_cases ht : q ≤ j+1
    · exact Or.inl (Or.inr ⟨q,hq,ht,hd⟩)
    rw [show q = j+2 by omega] at hd
    exact Or.inr hd

def free (n p i : ℕ) :=
  Nat.sub 1 (Nat.land (Nat.shiftRight (exclude n p (Nat.sqrt n)) i) 1)

lemma free_eq (hp : p = 1 ∨ p.Prime) (hi : i < n) :
    free n p i = if Squarefree i ∧ i.Coprime p then 1 else 0 := by
  have he : (exclude n p (Nat.sqrt n)).testBit i = true ↔ ¬(Squarefree i ∧ i.Coprime p) := by
    rw [exclude_bit hp hi]
    constructor
    · rintro (h|⟨q,hq,_,hd⟩) hh
      · exact h hh.2
      have hu := Nat.isUnit_iff.mp (hh.1 q hd)
      omega
    intro hn
    by_cases hc : i.Coprime p
    swap
    · exact Or.inl hc
    right
    by_cases hi0 : i = 0
    · refine ⟨2,le_rfl,?_,by simp [hi0]⟩
      have := Nat.le_sqrt.mpr (show 1*1 ≤ n by omega)
      omega
    have ht : ¬Squarefree i := fun h ↦ hn ⟨h,hc⟩
    rw [Nat.squarefree_iff_prime_squarefree] at ht
    push Not at ht
    obtain ⟨q,hq,hd⟩ := ht
    have hl := Nat.le_sqrt.mpr ((Nat.le_of_dvd (Nat.pos_of_ne_zero hi0) hd).trans hi.le)
    exact ⟨q,hq.two_le,by omega,hd⟩
  rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq] at he
  change 1 - ((exclude n p (Nat.sqrt n) >>> i) &&& 1) = _
  rw [Nat.and_one_is_mod,Nat.shiftRight_eq_div_pow]
  split
  next h =>
    have := Nat.mod_lt (exclude n p (Nat.sqrt n) / 2 ^ i) (show 0 < 2 by decide)
    have hn := mt he.mp (not_not.mpr h)
    omega
  next h => rw [he.mpr h]

end A379442.Pack
namespace A379442.Pack
open Finset A379442.Numerical
open scoped Classical
variable {n p W i v B : ℕ}

def mass (n p W i : ℕ) :=
  let d := Nat.gcd W i
  let v := Nat.div i d
  Nat.mul (free n p v) (cond (Nat.beq (Nat.mod v d) 0) d 0)

def basic (n p W i : ℕ) :=
  Nat.mul (free n p i) (cond (Nat.beq (Nat.gcd W i) 1) 1 0)

lemma gcd_label (hw : Squarefree W) (hv : 0 < v) :
    Nat.gcd W (label W v) = Nat.gcd W v := by
  have hw' := Nat.pos_of_ne_zero hw.ne_zero
  have h₁ := hw.squarefree_of_dvd (Nat.gcd_dvd_left W (label W v))
  have h₂ := hw.squarefree_of_dvd (Nat.gcd_dvd_left W v)
  have h₃ : (Nat.gcd W (label W v)).primeFactors = (Nat.gcd W v).primeFactors := by
    rw [Nat.primeFactors_gcd hw.ne_zero (label_pos W hv).ne',
      Nat.primeFactors_gcd hw.ne_zero hv.ne',label_support hw' hv]
  rw [←Nat.prod_primeFactors_of_squarefree h₁,h₃,Nat.prod_primeFactors_of_squarefree h₂]

lemma mass_eq (hp : p = 1 ∨ p.Prime) (hi : i < n) :
    mass n p W i =
    let d := Nat.gcd W i
    let v := i/d
    if d ∣ v ∧ Squarefree v ∧ v.Coprime p then d else 0 := by
  let d := Nat.gcd W i
  let v := i/d
  have hv : v < n := (Nat.div_le_self _ _).trans_lt hi
  change free n p v * (cond (Nat.beq (v%d) 0) d 0) =
    if d ∣ v ∧ Squarefree v ∧ v.Coprime p then d else 0
  rw [free_eq hp hv]
  by_cases hd : d ∣ v
  · rw [Nat.mod_eq_zero_of_dvd hd,Nat.beq_refl,cond_true,ite_mul,one_mul,zero_mul]
    simp only [hd,true_and]
  have hn : Nat.beq (v%d) 0 = false := by
    rw [←Bool.not_eq_true,Nat.beq_eq,←Nat.dvd_iff_mod_eq_zero]
    exact hd
  simp [hn,hd]

lemma basic_eq (hp : p = 1 ∨ p.Prime) (hi : i < n) :
    basic n p W i = if Squarefree i ∧ i.Coprime (p*W) then 1 else 0 := by
  change free n p i * (cond (Nat.beq (Nat.gcd W i) 1) 1 0) = _
  rw [free_eq hp hi]
  by_cases hd : Nat.gcd W i = 1
  · have hc : i.Coprime W := (show W.Coprime i from hd).symm
    have he : i.Coprime (p*W) ↔ i.Coprime p := Nat.coprime_mul_iff_right.trans (and_iff_left hc)
    simp only [he,hd,Nat.beq_refl,cond_true,mul_one]
  have hn : Nat.beq (Nat.gcd W i) 1 = false := by rw [←Bool.not_eq_true,Nat.beq_eq]; exact hd
  have hc : ¬i.Coprime W := fun h ↦ hd h.symm.gcd_eq_one
  simp [Nat.coprime_mul_iff_right,hc,hn]

lemma mass_label (hp : p = 1 ∨ p.Prime) (hw : Squarefree W)
    (hv : Squarefree v ∧ v.Coprime p) (hi : label W v < n) :
    mass n p W (label W v) = Nat.gcd W v := by
  have hv' := Nat.pos_of_ne_zero hv.1.ne_zero
  rw [mass_eq hp hi]
  dsimp only
  rw [gcd_label hw hv',label,Nat.mul_div_cancel _ (Nat.gcd_pos_of_pos_right W hv'),
    if_pos ⟨Nat.gcd_dvd_right W v,hv⟩]

lemma mass_source (W : ℕ) (hp : p = 1 ∨ p.Prime) (hi : i < n)
    (ha : mass n p W i ≠ 0) :
    ∃ v, v ≤ i ∧ Squarefree v ∧ v.Coprime p ∧ label W v = i := by
  let d := Nat.gcd W i
  let v := i/d
  rw [mass_eq hp hi] at ha
  have h : d ∣ v ∧ Squarefree v ∧ v.Coprime p := by
    by_contra hn
    exact ha (if_neg hn)
  have hc : v ∣ i := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right W i)
  have hg : Nat.gcd W v = d := by
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left W v) ((Nat.gcd_dvd_right W v).trans hc)
    exact Nat.dvd_gcd (Nat.gcd_dvd_left W i) h.1
  exact ⟨v,Nat.div_le_self _ _,h.2.1,h.2.2,by
    rw [label,hg]; exact Nat.div_mul_cancel (Nat.gcd_dvd_right W i)⟩

def filtered (p W B : ℕ) :=
  (range B).filter (fun v ↦ Squarefree v ∧ v.Coprime p ∧ label W v < B)

lemma sum_mass (hp : p = 1 ∨ p.Prime) (hw : Squarefree W) (hb : B ≤ n)
    (f : ℕ → ℕ) :
    ∑ i ∈ range B, mass n p W i * f i =
    ∑ v ∈ filtered p W B, Nat.gcd W v * f (label W v) := by
  let S := filtered p W B
  have h₁ : S.image (label W) ⊆ range B := by
    intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (mem_filter.mp hv).2.2.2
  have hi : Set.InjOn (label W) (↑S : Set ℕ) := by
    intro v hv w hw' he
    exact label_injective (Nat.pos_of_ne_zero hw.ne_zero)
      (mem_filter.mp hv).2.1 (mem_filter.mp hw').2.1 he
  calc
    _ = ∑ i ∈ S.image (label W), mass n p W i * f i := by
      symm
      apply sum_subset h₁
      intro i hi hn
      have hh : mass n p W i = 0 := by
        by_contra hc
        have hl := mem_range.mp hi
        obtain ⟨v,hv,hs,hc,he⟩ := mass_source W hp (hl.trans_le hb) hc
        exact hn (mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_range.mpr (hv.trans_lt hl),
          hs,hc,he.trans_lt hl⟩,he⟩)
      rw [hh,zero_mul]
    _ = _ := by
      rw [sum_image hi]
      apply sum_congr rfl
      intro v hv
      obtain ⟨_,hs,hc,hl⟩ := mem_filter.mp hv
      rw [mass_label hp hw ⟨hs,hc⟩ (hl.trans_le hb)]

end A379442.Pack
namespace A379442.Pack
open Finset
variable {n p W i : ℕ} {m : ℕ → ℕ}

def scale : ℕ := 1000000000000000
def basis (i : ℕ) :=
  let a := Nat.add 1 (Nat.shiftLeft i 23)
  let b := Nat.add (Nat.div scale i) (Nat.shiftLeft (Nat.div scale (Nat.mul i i)) 65)
  Nat.add a (Nat.shiftLeft b 62)
def regular (n : ℕ) (m : ℕ → ℕ) := ∀ i < n, m i ≤ i ∧ m i ≤ 181

lemma mass_regular (hp : p = 1 ∨ p.Prime) (hn : n ≤ 32768) :
    regular n (mass n p W) := by
  intro i hi
  rw [mass_eq hp hi]
  dsimp only
  split
  next h =>
    have hz := Nat.pos_of_ne_zero h.2.1.ne_zero
    have hl := (Nat.div_le_self i (W.gcd i))
    have hi' := hz.trans_le hl
    have hd := Nat.le_of_dvd hz h.1
    have hh := Nat.mul_le_mul_right (W.gcd i) hd
    rw [Nat.div_mul_cancel (Nat.gcd_dvd_right W i)] at hh
    exact ⟨hd.trans hl,by nlinarith⟩
  omega

lemma basic_regular (hp : p = 1 ∨ p.Prime) (n W : ℕ) :
    regular n (basic n p W) := by
  intro i hi
  rw [basic_eq hp hi]
  split
  next h => exact ⟨Nat.pos_of_ne_zero h.1.ne_zero,by decide⟩
  omega

def moment (m : ℕ → ℕ) (i : ℕ) := pref (fun k ↦ m k*basis k) i
def weighted (m f : ℕ → ℕ) (i : ℕ) := pref (fun k ↦ m k*f k) i

lemma basis_expand (m i a b : ℕ) :
    m * (1 + (i <<< 23) + ((a + (b <<< 65)) <<< 62)) =
    m + m * i * 2^23 + m*a * 2^62 + m*b * 2^127 := by
  simp only [Nat.shiftLeft_eq]
  ring

set_option maxHeartbeats 800000 in
lemma moment_eq (m : ℕ → ℕ) (i : ℕ) :
    moment m i = pref m i + weighted m id i * 2^23 +
      weighted m (fun k ↦ scale/k) i * 2^62 +
      weighted m (fun k ↦ scale/(k*k)) i * 2^127 := by
  unfold moment weighted pref
  rw [sum_mul,sum_mul,sum_mul,←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro k _
  exact basis_expand (m k) k (scale/k) (scale/(k*k))

lemma pref_bound {f : ℕ → ℕ} {a : ℕ} (hi : i < n) (hn : n ≤ 32768)
    (h : ∀ k < n, f k ≤ a) : pref f i ≤ 32768*a := by
  calc
    _ ≤ ∑ _k ∈ range (i+1), a := sum_le_sum (fun k hk ↦
      h k ((mem_range.mp hk).trans_le hi))
    _ = (i+1)*a := by simp
    _ ≤ _ := Nat.mul_le_mul_right a (by omega)

lemma field_bounds (hm : regular n m) (hn : n ≤ 32768) (hi : i < n) :
    pref m i < 2^23 ∧ weighted m id i < 2^39 ∧
    weighted m (fun k ↦ scale/k) i < 2^65 ∧
    weighted m (fun k ↦ scale/(k*k)) i < 2^65 := by
  refine ⟨(pref_bound hi hn (fun k hk ↦ (hm k hk).2)).trans_lt (by decide),
    (pref_bound (a:=181*32768) hi hn ?_).trans_lt (by decide),
    (pref_bound (a:=scale) hi hn ?_).trans_lt (by decide),
    (pref_bound (a:=scale) hi hn ?_).trans_lt (by decide)⟩
  · exact fun k hk ↦ Nat.mul_le_mul (hm k hk).2 (hk.le.trans hn)
  · exact fun k hk ↦ (Nat.mul_le_mul_right _ (hm k hk).1).trans (Nat.mul_div_le scale k)
  · intro k hk
    have h : m k ≤ k*k := (hm k hk).1.trans (by nlinarith)
    exact (Nat.mul_le_mul_right _ h).trans (Nat.mul_div_le scale _)

lemma moment_low (hm : regular n m) (hn : n ≤ 32768) (hi : i < n) :
    moment m i < 2^192 := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := field_bounds hm hn hi
  rw [moment_eq]
  omega

end A379442.Pack
namespace A379442.Pack
open Finset
variable {n m B i j k p W : ℕ} {f : ℕ → ℕ}

lemma seq_add :
    seq B (n+m) f = seq B n f + seq B m (fun j ↦ f (n+j)) * B^n := by
  rw [seq,sum_range_add,seq,seq,sum_mul]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [pow_add]
  ring

def slice (x i k : ℕ) := Nat.land (Nat.shiftRight x i) (mask k)

lemma slice_eq (x i k : ℕ) : slice x i k = x/2^i%2^k := by
  change ((x >>> i) &&& mask k) = _
  rw [mask_eq,Nat.shiftRight_eq_div_pow,Nat.and_two_pow_sub_one_eq_mod]

lemma slice_slice (x i j k l : ℕ) (h : j+l ≤ k) :
    slice (slice x i k) j l = slice x (j+i) l := by
  apply Nat.eq_of_testBit_eq
  intro a
  simp only [slice_eq,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,add_assoc]
  by_cases ha : a < l
  · simp [ha,show a+j < k by omega]
  simp [ha]

end A379442.Pack
namespace A379442.Pack
variable {n p W i k : ℕ} {m : ℕ → ℕ}

def mAt (n p W : ℕ) (plain : Bool) :=
  cond plain (basic n p W) (mass n p W)

end A379442.Pack
namespace A379442.Pack
open Finset
variable {w n i B a c x y : ℕ} {f g : ℕ → ℕ}

lemma seq_add_eq : seq B n f + seq B n g = seq B n (fun i ↦ f i + g i) := by
  simp only [seq,add_mul,sum_add_distrib]

lemma seq_mul_eq (c : ℕ) : c * seq B n f = seq B n (fun i ↦ c * f i) := by
  simp only [seq,mul_sum,mul_assoc]

lemma seq_sub_eq (h : ∀ i < n, g i ≤ f i) :
    seq B n f - seq B n g = seq B n (fun i ↦ f i - g i) := by
  have he : seq B n f = seq B n (fun i ↦ f i - g i) + seq B n g := by
    rw [seq_add_eq,seq,seq]
    apply sum_congr rfl
    exact fun i hi ↦ by rw [Nat.sub_add_cancel (h i (mem_range.mp hi))]
  rw [he,Nat.add_sub_cancel]

lemma digit_and (w i x y : ℕ) :
    digit (2^w) i (x &&& y) = digit (2^w) i x &&& digit (2^w) i y := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [digit,←pow_mul,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,Nat.testBit_and]
  by_cases h : j < w <;> simp [h]

lemma by_digits (hw : 0 < w) (hx : x < (2^w)^n) (hf : low f (2^w) n)
    (he : ∀ i < n, digit (2^w) i x = f i) : x = seq (2^w) n f := by
  have hb := Nat.one_lt_two_pow hw.ne'
  have hy := seq_low hb hf
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < w*n
  · have hl := (Nat.div_lt_iff_lt_mul hw).mpr (by rwa [mul_comm] : j < n*w)
    have he' := (he (j/w) hl).trans (digit_of_low hb hf hl).symm
    have h := congrArg (fun a : ℕ ↦ a.testBit (j%w)) he'
    simp only [digit,←pow_mul,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,
      decide_eq_true (Nat.mod_lt j hw),Bool.true_and,Nat.mod_add_div] at h
    exact h
  rw [←pow_mul] at hx hy
  rw [← Nat.mod_eq_of_lt hx,← Nat.mod_eq_of_lt hy,Nat.testBit_mod_two_pow,
      Nat.testBit_mod_two_pow,decide_eq_false hj,Bool.false_and,Bool.false_and]

lemma rep_constant (hb : 1 < B) (c : ℕ) :
    c * ((B^n-1)/(B-1)) = seq B n (fun _ ↦ c) := by
  rw [rep_eq hb]
  simp [seq,ones,mul_sum]

def slab (w n c : ℕ) :=
  Nat.mul c (Nat.div (mask (Nat.mul w n)) (mask w))

lemma slab_eq (hw : 0 < w) (n c : ℕ) :
    slab w n c = seq (2^w) n (fun _ ↦ c) := by
  change c * (mask (w*n) / mask w) = _
  rw [mask_eq,mask_eq,pow_mul,rep_constant (Nat.one_lt_two_pow hw.ne')]

lemma lane_extract (hw : 0 < w) (hk : a ≤ w) (x j : ℕ) (hi : i < n) :
    digit (2^w) i ((x >>> j) &&& slab w n (mask a)) = slice x (w*i+j) a := by
  have hb := Nat.one_lt_two_pow hw.ne'
  have hm : mask a < 2^w := by
    rw [mask_eq]
    exact (Nat.sub_lt (by positivity : 0 < (2:ℕ)^a) (by decide : 0 < 1)).trans_le
      (Nat.pow_le_pow_right (by decide : (0:ℕ)<2) hk)
  rw [digit_and,slab_eq hw,digit_of_low hb (fun _ _ ↦ hm) hi,mask_eq,
    Nat.and_two_pow_sub_one_eq_mod,digit,←pow_mul,Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul,←pow_add,add_comm j,Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hk),slice_eq]

lemma lane_pack (hw : 0 < w) (hk : a ≤ w) (x j n : ℕ) :
    (x >>> j) &&& slab w n (mask a) = seq (2^w) n (fun i ↦ slice x (w*i+j) a) := by
  have hm : mask a < 2^w := by
    rw [mask_eq]
    exact (Nat.sub_lt (by positivity : 0 < (2:ℕ)^a) (by decide : 0 < 1)).trans_le
      (Nat.pow_le_pow_right (by decide : (0:ℕ)<2) hk)
  have hf : low (fun i ↦ slice x (w*i+j) a) (2^w) n := by
    intro i _
    dsimp only
    rw [slice_eq]
    exact (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by decide) hk)
  refine by_digits hw ?_ hf (fun i hi ↦ lane_extract hw hk x j hi)
  apply lt_of_le_of_lt Nat.and_le_right
  rw [slab_eq hw]
  exact seq_low (Nat.one_lt_two_pow hw.ne') (fun _ _ ↦ hm)

end A379442.Pack
namespace A379442.Pack.Fast
open A379442.Pack Finset

def spread (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 =>
    let t := Nat.mul 192 (Nat.shiftRight n (Nat.add j 1))
    Nat.mul (spread n j) (Nat.add (pow2 t) 1)
def dilate (bits n : ℕ) : ℕ → ℕ
  | 0 => bits
  | i+1 =>
    let h := Nat.shiftRight n (Nat.add i 1)
    let low := Nat.mul (spread n i) (mask h)
    let part := dilate bits n i
    Nat.add (Nat.land part low)
      (Nat.shiftLeft (Nat.land (Nat.shiftRight part h) low) (Nat.mul 192 h))

variable {n i j x h w B m k : ℕ}

lemma shr (x y : ℕ) : Nat.shiftRight x y = x >>> y := rfl
lemma shl (x y : ℕ) : Nat.shiftLeft x y = x <<< y := rfl
lemma bands (x y : ℕ) : Nat.land x y = x &&& y := rfl
lemma rema (x y : ℕ) : Nat.mod x y = x % y := rfl

lemma ones_pair (B n : ℕ) : ones (B^2) n * (B+1) = ones B (2*n) := by
  induction n with
  | zero => simp [ones]
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,ones_succ,ones_succ,ones_succ,
        add_mul,ih,pow_succ B (2*n),←pow_mul]
    ring

lemma pair_seq (B n : ℕ) (f : ℕ→ℕ) :
    seq B (2*n) f = seq (B^2) n (fun i ↦ f (2*i) + B*f (2*i+1)) := by
  induction n with
  | zero => simp [seq]
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,seq_succ,seq_succ,seq_succ,ih,
      pow_succ B (2*n),←pow_mul]
    ring

lemma shr_h (j h : ℕ) : (2^j*h) >>> j = h := by
  rw [Nat.shiftRight_eq_div_pow,Nat.mul_div_cancel_left _ (by positivity)]

lemma spread_ok (j h : ℕ) : spread (2^j*h) j = ones (2^(192*h)) (2^j) := by
  induction j generalizing h with
  | zero => simp [spread,ones]
  | succ j ih =>
    simp only [spread,Nat.mul_eq,Nat.add_eq,shr,shr_h,pow2_eq]
    rw [pow_succ,mul_assoc,ih,show 192*(2*h)=192*h*2 by omega,pow_mul 2 (192*h) 2,
      ones_pair,mul_comm 2 (2^j)]

lemma slab_spread (j : ℕ) (hh : 0 < h) :
    spread (2^j*(2*h)) j * mask h = slab (192*(2*h)) (2^j) (mask h) := by
  rw [spread_ok,slab_eq (by positivity)]
  simp [seq,ones,mul_comm,sum_mul]

lemma first_lane (x w n h : ℕ) (hw : 0 < w) (hh : h ≤ w) :
    x &&& slab w n (mask h) = seq (2^w) n (fun i ↦ slice x (w*i) h) := by
  simpa using lane_pack hw hh x 0 n

lemma dilate_ok (j : ℕ) (hh : 0 < h) (hx : x < 2^(2^j*h)) :
    dilate x (2^j*h) j = seq (2^(192*h)) (2^j) (fun i ↦ slice x (h*i) h) := by
  induction j generalizing h with
  | zero =>
    rw [pow_zero,one_mul] at hx
    simp [dilate,seq,slice_eq,Nat.mod_eq_of_lt hx]
  | succ j ih =>
    simp only [dilate,Nat.mul_eq,Nat.add_eq,shr,shl,bands,shr_h]
    rw [pow_succ, mul_assoc] at hx ⊢
    rw [slab_spread j hh,ih (by positivity) hx]
    have h₀ : 0 < 192*(2*h) := by positivity
    have h₁ : h ≤ 192*(2*h) := by omega
    have h₂ : 2*h ≤ 192*(2*h) := by omega
    let a := seq (2^(192*(2*h))) (2^j) (fun i ↦ slice x (2*h*i) (2*h))
    have hr : ∀ i < 2^j, slice a (192*(2*h)*i) (192*(2*h)) =
        slice x (2*h*i) (2*h) := by
      intro i hi
      have hl : low (fun i ↦ slice x (2*h*i) (2*h)) (2^(192*(2*h))) (2^j) := by
        intro u _
        dsimp only
        rw [slice_eq]
        exact (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by decide) h₂)
      rw [slice_eq,pow_mul]
      exact digit_of_low (Nat.one_lt_two_pow h₀.ne') hl hi
    rw [first_lane _ _ _ _ h₀ h₁,lane_pack h₀ h₁, Nat.shiftLeft_eq,mul_comm _ (2^(192*h)),
      seq_mul_eq,seq_add_eq,mul_comm (2^j) 2,pair_seq,←pow_mul 2 (192*h) 2,
      show 192*h*2=192*(2*h) by omega,seq,seq]
    refine sum_congr rfl ?_
    intro i hi
    have hri := hr i (mem_range.mp hi)
    have hs (b : ℕ) (hb : b+h ≤ 2*h) :
        slice a (192*(2*h)*i+b) h = slice x (2*h*i+b) h := by
      have he := congrArg (fun t ↦ slice t b h) hri
      simp only [slice_slice _ _ _ _ _ (hb.trans h₂),slice_slice _ _ _ _ _ hb] at he
      simpa only [add_comm b] using he
    have hl := hs 0 (by omega)
    rw [Nat.add_zero,Nat.add_zero] at hl
    change (slice a (192*(2*h)*i) h + 2^(192*h)*slice a (192*(2*h)*i+h) h) * _ = _
    dsimp only
    rw [hl,hs h (by omega),show h*(2*i)=2*h*i by ring,show h*(2*i+1)=2*h*i+h by ring]

lemma stretch (k : ℕ) (hx : x < 2^(2^k)) :
    dilate x (pow2 k) k = seq (2^192) (2^k) (fun i ↦ slice x i 1) := by
  rw [pow2_eq]
  simpa using dilate_ok (x:=x) k (by decide : (0:ℕ)<1) (by simpa using hx)

end A379442.Pack.Fast
namespace A379442.Pack.Fast
open A379442.Pack

def reject (n p w : ℕ) : ℕ → ℕ
  | 0 => cond (Nat.beq p 1) 0 (stripe n p)
  | j+1 =>
    let q := Nat.add j 2
    Nat.lor (reject n p w j)
      (cond (Nat.beq (Nat.mod w q) 0) 0 (stripe n (Nat.mul q q)))
def skipMask (n p w : ℕ) : List ℕ → ℕ
  | [] => reject n p w (Nat.sqrt n)
  | q::qs =>
    let t := Nat.mul q q
    Nat.lor (skipMask n p w qs)
      (Nat.lor (stripe n (Nat.mul q t)) (Nat.xor (stripe n q) (stripe n t)))
def ban (n p : ℕ) : List ℕ → ℕ
  | [] => exclude n p (Nat.sqrt n)
  | q::qs => Nat.lor (ban n p qs) (stripe n q)
def subset (w : ℕ) : List ℕ → List ℕ
  | [] => []
  | q::qs => cond (Nat.beq (Nat.mod w q) 0) (q :: subset w qs) (subset w qs)
def primes (w : ℕ) := subset w [2,3,5,7,11,13]

end A379442.Pack.Fast
namespace A379442.Pack.Fast
open A379442.Pack
variable {n p W i j q x : ℕ} {qs : List ℕ}

lemma subset_mem (w : ℕ) (h : q ∈ subset w qs) : q ∈ qs := by
  induction qs with
  | nil => cases h
  | cons u us ih =>
    rw [subset] at h
    cases he : Nat.beq (Nat.mod w u) 0
    · rw [he,cond_false] at h
      exact List.mem_cons_of_mem _ (ih h)
    rw [he,cond_true,List.mem_cons] at h
    exact List.mem_cons.mpr (h.imp id ih)

lemma listed_prime (w : ℕ) (q : ℕ) (h : q ∈ primes w) : Nat.Prime q := by
  have hm := subset_mem w h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

lemma mem_dvd (h : q ∈ qs) : q ∣ qs.prod := by
  induction qs with
  | nil => cases h
  | cons t ts ih =>
    rw [List.prod_cons]
    rcases List.mem_cons.mp h with rfl|h
    · exact dvd_mul_right _ _
    exact dvd_mul_of_dvd_right (ih h) _

lemma dvd_mem (hu : ∀ t ∈ qs, Nat.Prime t) (hq : Nat.Prime q) (h : q ∣ qs.prod) :
    q ∈ qs := by
  induction qs with
  | nil => exact (hq.ne_one (Nat.eq_one_of_dvd_one h)).elim
  | cons t ts ih =>
    rw [List.prod_cons,hq.dvd_mul] at h
    rw [List.mem_cons]
    exact h.imp (Nat.prime_dvd_prime_iff_eq hq (hu t (by simp))).mp
      (ih (fun u h ↦ hu u (List.mem_cons_of_mem t h)))

lemma reject_ok (hp : p=1 ∨ p.Prime) (hi : i < n) (W j : ℕ) :
    (reject n p W j).testBit i = false ↔ i.Coprime p ∧
      ∀ q, 2 ≤ q → q ≤ j+1 → q*q ∣ i → q ∣ W := by
  induction j with
  | zero =>
    have he : ∀ q, 2 ≤ q → q ≤ 0+1 → q*q ∣ i → q ∣ W := by omega
    rw [and_iff_left he,reject]
    rcases hp with rfl|h
    · simp
    have h₀ : Nat.beq p 1 = false := by rw [←Bool.not_eq_true,Nat.beq_eq];exact h.ne_one
    rw [h₀,cond_false,←Bool.not_eq_true,stripe_bit h.pos hi,Nat.coprime_comm,
        h.coprime_iff_not_dvd]
  | succ j ih =>
    have he : (cond (Nat.beq (Nat.mod W (j+2)) 0) 0 (stripe n ((j+2)*(j+2)))).testBit i =
        false ↔ ((j+2)*(j+2) ∣ i → j+2 ∣ W) := by
      cases h : Nat.beq (Nat.mod W (j+2)) 0
      · rw [←Bool.not_eq_true,Nat.beq_eq,rema,←Nat.dvd_iff_mod_eq_zero] at h
        rw [cond_false,←Bool.not_eq_true,stripe_bit (by positivity) hi]
        simp [h]
      rw [Nat.beq_eq,rema,←Nat.dvd_iff_mod_eq_zero] at h
      simp [h]
    rw [reject,Nat.add_eq,Nat.mul_eq]
    change ((reject n p W j ||| _).testBit i = false) ↔ _
    rw [Nat.testBit_or,Bool.or_eq_false_iff,ih,he]
    constructor
    · rintro ⟨⟨ha,hb⟩,hc⟩
      refine ⟨ha,fun q hq hl hd ↦ ?_⟩
      rcases lt_or_eq_of_le hl with ht|rfl
      · exact hb q hq (Nat.le_of_lt_succ ht) hd
      exact hc hd
    exact fun h ↦ ⟨⟨h.1,fun q ha hb ↦ h.2 q ha (by omega)⟩,h.2 _ (by omega) le_rfl⟩

lemma xor_ok (hi : i < n) (hq : q.Prime) :
    (stripe n q ^^^ stripe n (q*q)).testBit i = false ↔ (q ∣ i → q*q ∣ i) := by
  rw [Nat.testBit_xor]
  have ht : q*q ∣ i → q ∣ i := dvd_trans (dvd_mul_right _ _)
  rw [←stripe_bit hq.pos hi,←stripe_bit (Nat.mul_pos hq.pos hq.pos) hi] at ht ⊢
  cases h₁ : (stripe n q).testBit i <;> cases h₂ : (stripe n (q*q)).testBit i <;> simp_all

lemma skip_ok (hp : p=1 ∨ p.Prime) (hi : i < n) (W : ℕ) (hu : ∀ q ∈ qs, Nat.Prime q) :
    (skipMask n p W qs).testBit i = false ↔
      (i.Coprime p ∧ ∀ q, 2 ≤ q → q ≤ n.sqrt+1 → q*q ∣ i → q ∣ W) ∧
      ∀ q ∈ qs, ¬q*(q*q) ∣ i ∧ (q ∣ i → q*q ∣ i) := by
  induction qs with
  | nil => simp [skipMask,reject_ok hp hi]
  | cons q qs ih =>
    have hq := hu q (by simp)
    have h := ih (fun t ht ↦ hu t (List.mem_cons_of_mem q ht))
    rw [skipMask,Nat.mul_eq,Nat.mul_eq]
    change (skipMask n p W qs ||| (stripe n (q*(q*q)) ||| (stripe n q ^^^ stripe n (q*q)))).testBit i = false ↔ _
    rw [Nat.testBit_or,Bool.or_eq_false_iff,h,Nat.testBit_or,Bool.or_eq_false_iff,xor_ok hi hq]
    have h₁ := hq.pos
    rw [←Bool.not_eq_true,stripe_bit (by positivity) hi]
    simp only [List.forall_mem_cons]
    tauto

lemma ban_ok (hp : p=1 ∨ p.Prime) (hi : i < n) (hu : ∀ q ∈ qs, Nat.Prime q) :
    (ban n p qs).testBit i = false ↔ Squarefree i ∧ i.Coprime (p*qs.prod) := by
  induction qs with
  | nil =>
    have hh := free_eq hp hi
    rw [ban,List.prod_nil,mul_one,Nat.testBit_eq_decide_div_mod_eq,decide_eq_false_iff_not]
    unfold free at hh
    change 1 - ((exclude n p (Nat.sqrt n) >>> i) &&& 1) = _ at hh
    rw [Nat.and_one_is_mod,Nat.shiftRight_eq_div_pow] at hh
    split at hh
    next h => exact iff_of_true (by omega) h
    next h => exact iff_of_false (by omega) h
  | cons q qs ih =>
    have hq := hu q (by simp)
    have h := ih (fun t ht ↦ hu t (List.mem_cons_of_mem q ht))
    rw [ban]
    change (ban n p qs ||| stripe n q).testBit i = false ↔ _
    rw [Nat.testBit_or,Bool.or_eq_false_iff,h,←Bool.not_eq_true,stripe_bit hq.pos hi,
      List.prod_cons,←hq.coprime_iff_not_dvd,Nat.coprime_comm (n:=q)]
    simp only [Nat.coprime_mul_iff_right]
    tauto

end A379442.Pack.Fast
namespace A379442.Pack.Fast
open A379442.Pack
variable {n p W i q v d : ℕ} {qs : List ℕ}

lemma no_cube (hq : q.Prime) (hd : Squarefree d) (hv : Squarefree v)
    (hc : q*(q*q) ∣ d*v) : False := by
  obtain ⟨r,hr⟩ := Squarefree.dvd_of_squarefree_of_mul_dvd_mul_left hv
    (dvd_trans (dvd_mul_left (q*q) q) hc)
  have hr' : ¬q ∣ r := by
    intro h
    apply hq.ne_one
    exact Nat.isUnit_iff.mp (hd q (hr.symm ▸ mul_dvd_mul (dvd_refl q) h))
  rw [hr,mul_assoc,Nat.mul_dvd_mul_iff_left hq.pos] at hc
  have hh := (hq.coprime_iff_not_dvd.mpr hr').pow_left 2
  rw [sq] at hh
  exact hq.ne_one (Nat.isUnit_iff.mp (hv q (hh.dvd_of_dvd_mul_left hc)))

lemma square_limited (hi : i < n) (h₀ : i ≠ 0) (hq : q*q ∣ i) : q ≤ n.sqrt+1 := by
  have hs := Nat.le_sqrt.mpr ((Nat.le_of_dvd (Nat.pos_of_ne_zero h₀) hq).trans hi.le)
  omega

lemma skip_mass (hp : p=1 ∨ p.Prime) (hi : i < n) (hu : ∀ q ∈ qs, Nat.Prime q)
    (hw : Squarefree W) (hW : qs.prod = W) :
    (skipMask n p W qs).testBit i = false ↔
      (W.gcd i) ∣ i/(W.gcd i) ∧ Squarefree (i/(W.gcd i)) ∧ (i/(W.gcd i)).Coprime p := by
  let d := Nat.gcd W i
  let v := i/d
  have hd : Squarefree d := hw.squarefree_of_dvd (Nat.gcd_dvd_left _ _)
  have hm : d*v=i := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hx : v ∣ i := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right W i)
  rw [skip_ok hp hi W hu]
  constructor
  · rintro ⟨⟨hcop,hsmall⟩,hall⟩
    have h₀ : i ≠ 0 := by
      intro h₀
      have hl : 1 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
      have hh := hsmall 2 le_rfl (by omega) (by rw [h₀];exact dvd_zero _)
      exact (hall 2 (dvd_mem hu Nat.prime_two (hW.symm ▸ hh))).1 (h₀ ▸ dvd_zero _)
    have hv : v ≠ 0 := fun h ↦ h₀ (hm.symm.trans (by rw [h,mul_zero]))
    constructor
    · change d ∣ v
      rw [←Nat.prod_primeFactors_of_squarefree hd,Nat.prod_primeFactors_dvd_iff hv]
      intro q hq
      obtain ⟨hpq,hq',_⟩ := Nat.mem_primeFactors.mp hq
      have hw' : q ∣ W := hq'.trans (Nat.gcd_dvd_left _ _)
      have hsq := (hall q (dvd_mem hu hpq (hW.symm ▸ hw'))).2
        (hq'.trans (Nat.gcd_dvd_right _ _))
      exact Nat.mem_primeFactors.mpr ⟨hpq,Squarefree.dvd_of_squarefree_of_mul_dvd_mul_right hd
        (hm.symm ▸ hsq),hv⟩
    refine ⟨?_,Nat.Coprime.of_dvd_left hx hcop⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq ht
    have hq' := ht.trans hx
    have hw' := hsmall q hq.two_le (square_limited hi h₀ hq') hq'
    have hq'' : q ∣ d := Nat.dvd_gcd hw' (dvd_trans (dvd_mul_right q q) hq')
    exact (hall q (dvd_mem hu hq (hW.symm ▸ hw'))).1 (hm ▸ mul_dvd_mul hq'' ht)
  rintro ⟨hdv,hv,hcop⟩
  change d ∣ v at hdv
  change Squarefree v at hv
  change v.Coprime p at hcop
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [←hm,Nat.coprime_mul_iff_left]
    exact ⟨Nat.Coprime.of_dvd_left hdv hcop,hcop⟩
  · intro q _ _ hh
    have ht := Squarefree.dvd_of_squarefree_of_mul_dvd_mul_left hv (show q*q ∣ d*v by rw [hm];exact hh)
    exact ht.trans (Nat.gcd_dvd_left _ _)
  intro q hq
  refine ⟨fun h ↦ no_cube (hu q hq) hd hv (by rw [hm];exact h),?_⟩
  intro h
  have hd' : q ∣ d := Nat.dvd_gcd (hW ▸ mem_dvd hq) h
  rw [←hm]
  exact mul_dvd_mul hd' (hd'.trans hdv)

end A379442.Pack.Fast
namespace A379442.Pack.Fast
open A379442.Pack Finset
variable {n p W i q k x y w B : ℕ} {qs : List ℕ} {m f u : ℕ→ℕ}

lemma binary_and (hw : 0 < w) (hf : low f (2^w) n) (hm : ∀ i < n, m i = 0 ∨ m i = 1) :
    seq (2^w) n f &&& (seq (2^w) n m * mask w) =
    seq (2^w) n (fun i ↦ m i*f i) := by
  have hb := Nat.one_lt_two_pow hw.ne'
  have hu : low (fun i ↦ mask w*m i) (2^w) n := by
    intro i hi
    rcases hm i hi with h|h <;> simp [h,mask_eq]
  rw [mul_comm _ (mask w),seq_mul_eq]
  refine by_digits hw (Nat.and_le_left.trans_lt (seq_low hb hf)) ?_ ?_
  · intro i hi
    rcases hm i hi with h|h <;> simp [h]
    exact hf i hi
  intro i hi
  rw [digit_and,digit_of_low hb hf hi,digit_of_low hb hu hi]
  rcases hm i hi with h|h
  · simp [h]
  rw [h,mul_one,one_mul,mask_eq,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (hf i hi)]

lemma stripe_lanes (hw : 0 < w) (hq : 0 < q) (n : ℕ) :
    stripe (w*n) (w*q) = seq (2^w) n (fun i ↦ if q ∣ i then 1 else 0) := by
  have hb := Nat.one_lt_two_pow hw.ne'
  apply by_digits hw
  · have h : stripe (w*n) (w*q) ≤ mask (w*n) := Nat.and_le_left
    rw [mask_eq,pow_mul] at h
    exact h.trans_lt (Nat.sub_lt (by positivity) (by decide))
  · intro i hi
    dsimp only
    split <;> omega
  intro i hi
  apply Nat.eq_of_testBit_eq
  intro j
  have hh := Nat.mul_le_mul_left w (show i+1 ≤ n from hi)
  rw [mul_add,mul_one] at hh
  simp only [digit,←pow_mul,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
  by_cases hj : j < w
  swap
  · apply Bool.eq_iff_iff.mpr
    split <;> simp [hj,Nat.testBit_one_eq_true_iff_self_eq_zero]
    omega
  have he : w*q ∣ j+w*i ↔ j=0 ∧ q ∣ i := by
    constructor
    · intro h
      have h' : w ∣ j := (Nat.dvd_add_iff_left (dvd_mul_right w i)).mpr
        (dvd_trans (dvd_mul_right w q) h)
      have hz := Nat.eq_zero_of_dvd_of_lt h' hj
      rw [hz,zero_add,Nat.mul_dvd_mul_iff_left hw] at h
      exact ⟨hz,h⟩
    rintro ⟨rfl,h⟩
    simpa using mul_dvd_mul (dvd_refl w) h
  rw [decide_eq_true hj,Bool.true_and]
  apply Bool.eq_iff_iff.mpr
  rw [stripe_bit (Nat.mul_pos hw hq) (by omega),he]
  split <;> simp_all [Nat.testBit_one_eq_true_iff_self_eq_zero]

def baseVector : ℕ → ℕ → ℕ
  | 0,i => basis i
  | j+1,i =>
    Nat.add (baseVector j i) (Nat.shiftLeft (baseVector j (Nat.add i (pow2 j))) (Nat.mul 192 (pow2 j)))

lemma baseVector_eq (k i : ℕ) :
    baseVector k i = seq (2^192) (2^k) (fun j ↦ basis (i+j)) := by
  induction k generalizing i with
  | zero => simp [baseVector,seq]
  | succ k ih =>
    rw [baseVector]
    change baseVector k i + (baseVector k (i+pow2 k) <<< (192*pow2 k)) = _
    rw [pow2_eq,ih,ih,Nat.shiftLeft_eq,pow_mul,pow_succ 2 k,mul_two,seq_add]
    simp only [add_assoc]

lemma basis_le {i a b : ℕ} (hi : i < 32768) (ha : a ≤ scale) (hb : b ≤ scale) :
    1 * (1 + (i <<< 23) + ((a + (b <<< 65)) <<< 62)) < 2^192 := by
  rw [basis_expand]
  unfold scale at *
  omega

lemma basis_raw (i : ℕ) (hi : i < 32768) (a b : ℕ)
    (ha : a ≤ scale) (hb : b ≤ scale) :
    Nat.add (Nat.add 1 (Nat.shiftLeft i 23))
      (Nat.shiftLeft (Nat.add a (Nat.shiftLeft b 65)) 62) < 2^192 := by
  simpa only [one_mul,Nat.add_eq,shl] using basis_le hi ha hb

lemma basis_low (hn : n ≤ 32768) : low basis (2^192) n := by
  intro i hi
  exact basis_raw i (hi.trans_le hn) (Nat.div scale i) (Nat.div scale (Nat.mul i i))
    (Nat.div_le_self _ _) (Nat.div_le_self _ _)

def weigh (n bits : ℕ) : List ℕ → ℕ
  | [] => bits
  | q::qs =>
    let lanes := Nat.mul (stripe (Nat.mul 192 n) (Nat.mul 192 q)) (mask 192)
    let a := weigh n bits qs
    Nat.add a (Nat.mul (Nat.sub q 1) (Nat.land a lanes))

lemma weigh_eq (hu : ∀ q ∈ qs, Nat.Prime q) (hw : Squarefree qs.prod)
    (hf : low (fun i ↦ qs.prod.gcd i * f i) (2^192) n) :
    weigh n (seq (2^192) n f) qs = seq (2^192) n (fun i ↦ qs.prod.gcd i * f i) := by
  induction qs with
  | nil => simp [weigh]
  | cons q qs ih =>
    rw [List.prod_cons,Nat.squarefree_mul_iff] at hw
    have hq := hu q (by simp)
    have ht : low (fun i ↦ qs.prod.gcd i * f i) (2^192) n := by
      intro i hi
      apply lt_of_le_of_lt _ (hf i hi)
      have hpos := Nat.pos_of_ne_zero (show Squarefree (q::qs).prod by
        rw [List.prod_cons,Nat.squarefree_mul_iff];exact hw).ne_zero
      apply Nat.mul_le_mul_right
      exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hpos) (by
        rw [List.prod_cons]
        exact Nat.gcd_dvd_gcd_mul_left_left _ _ _)
    have hl := ih (fun t h ↦ hu t (List.mem_cons_of_mem q h)) hw.2.2 ht
    have hm : ∀ i < n, (if q ∣ i then 1 else 0 : ℕ) = 0 ∨ (if q ∣ i then 1 else 0 : ℕ) = 1 := by
      intro i hi
      split <;> simp
    rw [weigh,hl]
    simp only [Nat.mul_eq,Nat.add_eq,Nat.sub_eq,bands]
    rw [stripe_lanes (by decide) hq.pos,binary_and (by decide) ht hm,seq_mul_eq,
      seq_add_eq,seq,seq,List.prod_cons]
    apply sum_congr rfl
    intro i hi
    rw [Nat.gcd_comm (q*qs.prod),hw.1.gcd_mul,Nat.gcd_comm i q,Nat.gcd_comm i qs.prod]
    by_cases hd : q ∣ i
    · rw [Nat.gcd_eq_left hd,if_pos hd,one_mul]
      have hp := hq.pos
      rw [←one_add_mul,add_comm 1,show q-1+1=q by omega]
      ring
    rw [(hq.coprime_iff_not_dvd.mpr hd).gcd_eq_one,if_neg hd]
    ring

end A379442.Pack.Fast
namespace A379442.Pack.Fast
open A379442.Pack Finset
variable {n p W i q k x y w B : ℕ} {qs : List ℕ} {m f u : ℕ→ℕ}

def active (n x : ℕ) := Nat.land (Nat.xor x (mask n)) (mask n)
def screen (k x : ℕ) :=
  let n := pow2 k
  let lanes := Nat.mul (dilate (active n x) n k) (mask 192)
  Nat.land (baseVector k 0) lanes

lemma active_low (n x : ℕ) : active n x < 2^n := by
  have h : active n x ≤ mask n := Nat.and_le_right
  rw [mask_eq] at h
  exact h.trans_lt (Nat.sub_lt (by positivity) (by decide))

lemma active_bit (x : ℕ) (hi : i < n) :
    slice (active n x) i 1 = if x.testBit i = false then 1 else 0 := by
  have hh : (mask n).testBit i = true := by
    rw [mask_eq,Nat.testBit_two_pow_sub_one];simp [hi]
  have hu : (active n x).testBit i = true ↔ x.testBit i = false := by
    change ((x ^^^ mask n) &&& mask n).testBit i = true ↔ _
    rw [Nat.testBit_and,Nat.testBit_xor,hh]
    cases x.testBit i <;> decide
  rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq] at hu
  rw [slice_eq,pow_one]
  have hm := Nat.mod_lt (active n x / 2^i) (by decide : 0 < 2)
  split
  next h => exact hu.mpr h
  next h => have := mt hu.mp h;omega

lemma screen_eq (hk : k ≤ 15) (x : ℕ) : screen k x =
    seq (2^192) (2^k) (fun i ↦ (if x.testBit i = false then 1 else 0)*basis i) := by
  have hn : 2^k ≤ 32768 :=
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hk).trans (by decide)
  have hl : ∀ i < 2^k, slice (active (pow2 k) x) i 1 = 0 ∨ slice (active (pow2 k) x) i 1 = 1 := by
    intro i hi
    rw [pow2_eq,active_bit _ hi]
    split <;> simp
  have ht : active (pow2 k) x < 2^(2^k) := by rw [pow2_eq];exact active_low _ _
  simp only [screen,Nat.mul_eq,bands,stretch _ ht,baseVector_eq,Nat.zero_add]
  rw [binary_and (by decide) (basis_low hn) hl,seq,seq]
  apply sum_congr rfl
  intro i hi
  rw [pow2_eq,active_bit _ (mem_range.mp hi)]

def fallback (n p W : ℕ) (plain : Bool) : ℕ → ℕ → ℕ
 | 0,i => Nat.mul (mAt n p W plain i) (basis i)
 | j+1,i =>
   Nat.add (fallback n p W plain j i)
     (Nat.shiftLeft (fallback n p W plain j (Nat.add i (pow2 j))) (Nat.mul 192 (pow2 j)))

lemma fallback_eq (n p W : ℕ) (b : Bool) (k i : ℕ) :
    fallback n p W b k i =
      seq (2^192) (2^k) (fun j ↦ mAt n p W b (i+j)*basis (i+j)) := by
  induction k generalizing i with
  | zero => simp [fallback,seq,Nat.mul_eq]
  | succ k ih =>
    simp only [fallback,Nat.mul_eq,Nat.add_eq,shl]
    rw [pow2_eq,ih,ih,Nat.shiftLeft_eq,pow_mul,pow_succ 2 k,mul_two,seq_add]
    simp only [add_assoc]

def useFast (w : ℕ) := Bool.and (Nat.beq (Nat.mod 30030 w) 0) (Nat.beq (primes w).prod w)
def keep (p W k : ℕ) (plain : Bool) :=
  let n := pow2 k
  let qs := primes W
  cond (useFast W)
    (cond plain (screen k (ban n p qs))
      (weigh n (screen k (skipMask n p W qs)) qs))
    (fallback n p W plain k 0)

lemma fromFast (h : useFast W = true) : Squarefree W ∧ (primes W).prod = W := by
  rw [useFast,Bool.and_eq_true,Nat.beq_eq,Nat.beq_eq] at h
  exact ⟨(by decide +kernel : Squarefree (30030:ℕ)).squarefree_of_dvd (Nat.dvd_of_mod_eq_zero h.1),h.2⟩

lemma lane_bound (hm : regular n m) (hn : n ≤ 32768) :
    low (fun i ↦ m i*basis i) (2^192) n := by
  intro i hi
  have hh := moment_low hm hn hi
  rw [moment,pref,sum_range_succ] at hh
  exact (Nat.le_add_left _ _).trans_lt hh

lemma keep_eq (hp : p=1 ∨ p.Prime) (hk : k ≤ 15) (W : ℕ) (b : Bool) :
    keep p W k b = seq (2^192) (2^k) (fun i ↦ mAt (2^k) p W b i * basis i) := by
  have hn : 2^k ≤ 32768 :=
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hk).trans (by decide)
  cases h : useFast W
  · simp [keep,h,pow2_eq,fallback_eq]
  obtain ⟨hw,hW⟩ := fromFast h
  have hu := listed_prime W
  cases b
  swap
  · simp only [keep,h,cond_true,pow2_eq,screen_eq hk,mAt]
    rw [seq,seq]
    apply sum_congr rfl
    intro i hi
    simp only [ban_ok hp (mem_range.mp hi) hu,hW,basic_eq hp (mem_range.mp hi)]
  let bad := skipMask (2^k) p W (primes W)
  let f := fun i ↦ (if bad.testBit i = false then 1 else 0)*basis i
  have he : ∀ i < 2^k, (primes W).prod.gcd i * f i = mass (2^k) p W i * basis i := by
    intro i hi
    simp only [f,bad,hW,skip_mass hp hi hu hw hW,mass_eq hp hi]
    split <;> simp
  have hl : low (fun i ↦ (primes W).prod.gcd i * f i) (2^192) (2^k) := by
    intro i hi
    dsimp only
    rw [he i hi]
    exact lane_bound (mass_regular hp hn) hn _ hi
  simp only [keep,h,cond_true,cond_false,pow2_eq,screen_eq hk,mAt]
  rw [weigh_eq hu (hW.symm ▸ hw) hl,seq,seq]
  exact sum_congr rfl (fun i hi ↦ by rw [he i (mem_range.mp hi)])

end A379442.Pack.Fast
namespace A379442.Pack.Fast
open A379442.Pack
variable {n p W i k : ℕ} {m : ℕ→ℕ}

def pack (p W k : ℕ) (b : Bool) :=
  let n := Nat.mul 192 (pow2 k)
  slice (Nat.mul (keep p W k b) (Nat.div (mask n) (mask 192))) 0 n

def zone (p W k : ℕ) (b : Bool) : ℕ → ℕ
 | 0 => slice (pack p W k b) 0 393216
 | i+1 => slice (pack p W k b) (Nat.mul 393216 (Nat.add i 1)) 393216

def block (p W k : ℕ) (b : Bool) : ℕ → ℕ
 | 0 => slice (zone p W k b 0) 0 24576
 | j+1 =>
   let i := Nat.add j 1
   slice (zone p W k b (Nat.div i 16)) (Nat.mul 24576 (Nat.mod i 16)) 24576

def fetch (p W k : ℕ) (b : Bool) : ℕ → ℕ
 | 0 => slice (block p W k b 0) 0 192
 | j+1 =>
   let i := Nat.add j 1
   slice (block p W k b (Nat.div i 128)) (Nat.mul 192 (Nat.mod i 128)) 192

def data (p W k i : ℕ) (b : Bool) := fetch p W k b i

lemma zone_eq (p W k i : ℕ) (b : Bool) :
    zone p W k b i = slice (pack p W k b) (393216*i) 393216 := by
  cases i
  · simp [zone]
  rfl

lemma block_eq (p W k i : ℕ) (b : Bool) :
    block p W k b i = slice (pack p W k b) (24576*i) 24576 := by
  have he : block p W k b i = slice (zone p W k b (i/16)) (24576*(i%16)) 24576 := by
    cases i
    · simp [block]
    rfl
  rw [he,zone_eq,slice_slice _ _ _ _ _ (by omega),show 24576*(i%16)+393216*(i/16)=24576*i by omega]

lemma fetch_eq (p W k i : ℕ) (b : Bool) :
    data p W k i b = slice (pack p W k b) (192*i) 192 := by
  have he : data p W k i b = slice (block p W k b (i/128)) (192*(i%128)) 192 := by
    cases i
    · simp [data,fetch]
    rfl
  rw [he,block_eq,slice_slice _ _ _ _ _ (by omega),show 192*(i%128)+24576*(i/128)=192*i by omega]

lemma data_eq (hp : p=1 ∨ p.Prime) (hk : k ≤ 15) (hi : i < 2^k) (b : Bool) :
    data p W k i b = moment (mAt (2^k) p W b) i := by
  have hn : 2^k ≤ 32768 :=
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hk).trans (by decide)
  have hm : regular (2^k) (mAt (2^k) p W b) := by
    cases b
    · exact mass_regular hp hn
    exact basic_regular hp _ _
  rw [fetch_eq,pack]
  change slice (slice (keep p W k b * (mask (192*pow2 k) / mask 192)) 0 (192*pow2 k)) (192*i) 192 = _
  rw [pow2_eq,keep_eq hp hk,mask_eq,mask_eq,pow_mul,rep_eq (by decide : 1 < (2:ℕ)^192),
    slice_slice _ _ _ _ _ (by omega),Nat.add_zero,slice_eq,pow_mul]
  exact packed_digits (by decide : 1 < (2:ℕ)^192) (fun _ h ↦ moment_low hm hn h) hi

end A379442.Pack.Fast

namespace A379442.Pack
variable {n p W i k : ℕ} {m : ℕ → ℕ}
def data := Fast.data
def count (x : ℕ) := slice x 0 23
def first (x : ℕ) := slice x 23 39
def harmonic (x : ℕ) := slice x 62 65
def inverseSq (x : ℕ) := slice x 127 65

def decodes (m : ℕ → ℕ) (i x : ℕ) :=
  count x = pref m i ∧ first x = weighted m id i ∧
  harmonic x = weighted m (fun k ↦ scale/k) i ∧
  inverseSq x = weighted m (fun k ↦ scale/(k*k)) i

lemma decode_moment (hm : regular n m) (hn : n ≤ 32768) (hi : i < n) :
    decodes m i (moment m i) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := field_bounds hm hn hi
  simp only [decodes,count,first,harmonic,inverseSq,slice_eq,moment_eq]
  omega

theorem exact_table (hp : p = 1 ∨ p.Prime) (hk : k ≤ 15) (hi : i < 2^k)
    (plain : Bool) (W : ℕ) :
    decodes (mAt (2^k) p W plain) i (data p W k i plain) := by
  have hn : 2^k ≤ 32768 := (Nat.pow_le_pow_right (by decide : (0:ℕ)<2) hk).trans (by decide)
  rw [data,Fast.data_eq hp hk hi]
  apply decode_moment _ hn hi
  cases plain
  · exact mass_regular hp hn
  exact basic_regular hp _ _

end A379442.Pack
namespace A379442.Run
open A379442.Pack


def down (u v : ℕ) := (Nat.sub u v)
def cap (x y : ℕ) := cond (Nat.ble x y) x y
def top (x y : ℕ) := cond (Nat.ble x y) y x
def roundDiv (a b : ℕ) (up : Bool) := Nat.add (Nat.div a b) (cond up 1 0)
def frac (a b : ℕ) (up : Bool) := roundDiv (Nat.mul scale a) b up
def squared (x : ℕ) := Nat.mul x x
def newton (n v : ℕ) := Nat.add 1 (Nat.div (Nat.add v (Nat.div n v)) 2)
def rootHi (n : ℕ) :=
  let z := pow2 (Nat.add (Nat.div (Nat.log2 n) 2) 1)
  let y := newton n (newton n (newton n (newton n (newton n z))))
  newton n y

def poly (a b : ℕ) :=
  let u := a*a
  let v := b*b
  let d := v*v
  let e := d*d
  2*a*(315*e+u*(105*d*v+u*(63*d+u*(45*v+35*u))))
def denom (b : ℕ) := 315*b*(b*b*(b*b)*(b*b*(b*b)))

def logarithm (x : ℕ) (up : Bool) :=
  let k := Nat.log2 x
  let w := pow2 k
  let a := x-w
  let b := x+w
  let h := frac (poly a b) (denom b) up
  h + cond up (k*693147181000000+1200000000) (k*693147180000000)

structure Bucket where
  which : ℕ
  w : ℕ
  ds : List ℕ
  rlo : ℕ
  rhi : ℕ
  c : ℕ
  e : ℕ

structure Job where
  g : Bucket
  p : ℕ
  r : ℕ
  dlo : ℕ
  dhi : ℕ
  cbar : ℕ
  bonus : ℕ
  debt : ℕ
  primes : List ℕ

structure Val where
  hi : ℕ
  lo : ℕ
  valid : Bool

def empty : Val := ⟨0,0,true⟩
def plus (x y : Val) : Val :=
  ⟨Nat.add x.hi y.hi, Nat.add x.lo y.lo, Bool.and x.valid y.valid⟩

def tab (g : Bucket) (plain : Bool) (i : ℕ) :=
  match g with
  | ⟨p,w,_,_,_,_,_⟩ => data p w 15 i plain

def front (g : Bucket) (plain : Bool) (r y m : ℕ) (up : Bool) :=
  let x := tab g plain (Nat.div r m)
  let z := tab g plain (cap 32767 (Nat.div (Nat.sub y 1) m))
  let a := Nat.sub (count z) (count x)
  let h := Nat.sub (harmonic z) (harmonic x)
  let s := Nat.sub (inverseSq z) (inverseSq x)
  let t := cond up s (Nat.add s a)
  let u := cond up (Nat.add h a) h
  Nat.sub u (roundDiv (Nat.mul r t) (Nat.mul 2 m) (Bool.not up))

def rev (g : Bucket) (plain : Bool) (p r y m : ℕ) (up : Bool) :=
  let x := tab g plain (Nat.div (Nat.sub y 1) (Nat.mul (Nat.mul p p) m))
  let z := tab g plain (Nat.div (Nat.sub r 1) m)
  let n := Nat.sub (count z) (count x)
  let a := Nat.sub (first z) (first x)
  frac (Nat.mul (Nat.sub (Nat.mul (Nat.mul 2 r) n) (Nat.mul m a)) m) (Nat.mul (Nat.mul 2 r) r) up

def pad (g : Bucket) (i err : ℕ) (up : Bool) : ℕ :=
  cond up (Nat.add (Nat.add (Nat.div (Nat.mul i g.rhi) scale) 1) err) (Nat.sub (Nat.div (Nat.mul i g.rlo) scale) err)

def highF (g : Bucket) (r y m : ℕ) (up : Bool) :=
  let a := top r (Nat.mul 32768 m)
  let low := Nat.add (logarithm a (Bool.not up)) (frac r (Nat.mul 2 a) (Bool.not up))
  let high := Nat.add (logarithm y up) (frac r (Nat.mul 2 y) up)
  let err := cond (Nat.ble r (Nat.sub (Nat.mul 32768 m) 1))
    (Nat.add 1 (Nat.div (Nat.mul 3 g.e) 181))
    (Nat.add 1 (Nat.div (Nat.mul (Nat.mul 184 g.e) (rootHi (Nat.add 1 (Nat.div (Nat.mul (squared scale) m) r)))) (Nat.mul 100 scale)))
  pad g (Nat.sub high low) err up

def highG (g : Bucket) (p r y m : ℕ) (up : Bool) :=
  let d := Nat.mul (Nat.mul p p) r
  let a := Nat.add (Nat.div (Nat.mul 3 scale) 4) (frac (squared y) (Nat.mul 4 (squared d)) up)
  let err := Nat.add 1 (Nat.div (Nat.mul (Nat.mul 126 g.c) (rootHi (Nat.add 1 (Nat.div (Nat.mul (squared scale) m) r)))) (Nat.mul 100 scale))
  pad g (Nat.sub a (frac y d (Bool.not up))) err up

def frontSum (g : Bucket) (plain : Bool) (r y m : ℕ) (up : Bool) :=
  cond (Nat.ble y r) 0
    (cond plain
      (cond (Nat.ble (Nat.mul 32768 m) r) (highF g r y m up)
         (Nat.add (front g true r y m up) (cond (Nat.ble y (Nat.mul 32768 m)) 0 (highF g r y m up))))
      (front g false r y m up))

def revSum (g : Bucket) (plain : Bool) (p r y m : ℕ) (up : Bool) :=
  cond (Nat.ble (Nat.mul (Nat.mul p p) r) y) 0
    (cond (Bool.and plain (Nat.ble (Nat.mul 32768 m) r)) (highG g p r y m up)
      (rev g plain p r y m up))

def term (j : Job) (plain : Bool) (y m num den : ℕ) (neg : Bool) : Val :=
  let f := frontSum j.g plain j.r y m neg
  let b := revSum j.g plain j.p j.r y m (Bool.not neg)
  ⟨Nat.div (Nat.mul num (cond neg b f)) den, Nat.add 1 (Nat.div (Nat.mul num (cond neg f b)) den),true⟩

def more (j : Job) (y bound m num : ℕ) (neg : Bool) : List ℕ → Val
 | [] => empty
 | d::ds =>
    let u := Nat.mul (Nat.mul m d) d
    let rest := more j y bound m num neg ds
    cond (Nat.ble bound u) rest (plus (term j true y u num (Nat.mul m d) neg) rest)

def piece (j : Job) (y bound m num : ℕ) (neg : Bool) : Val :=
  cond (Bool.and (Nat.ble j.r (Nat.sub (Nat.mul 32768 m) 1)) (Nat.ble y (Nat.mul 32768 m)))
    (term j false y m num m neg) (more j y bound m num neg j.g.ds)

def times (f : ℕ → ℕ → Bool → Val) (bound q : ℕ) :
    ℕ → ℕ → ℕ → Bool → Val
 | 0, m, _, _ => ⟨0,0,Nat.ble bound m⟩
 | k+1, m, u, b =>
    cond (Nat.ble bound m) empty
      (plus (f m u b) (times f bound q k (Nat.mul m q) u (Bool.not b)))

def compose (j : Job) (y bound : ℕ) :
    List ℕ → ℕ → ℕ → Bool → Val
 | [], m, u, b => piece j y bound m u b
 | q::qs, m, u, b =>
    let f := compose j y bound qs
    let t := Nat.mul m q
    let v := cond (Nat.beq q j.p) u (Nat.mul u (Nat.add q 1))
    let a := f m u b
    cond (Nat.ble bound t) a
      (plus a (plus (f t u (Bool.not b)) (times f bound q 5 (Nat.mul t q) v b)))

def stop (j : Job) (y x : ℕ) :=
  let d := Nat.mul 2 y
  let a := Nat.mul (Nat.sub (Nat.mul x d) (Nat.mul scale j.r)) j.dlo
  let b := Nat.mul (Nat.mul (Nat.mul 3 scale) j.cbar) d
  Bool.and (Nat.ble j.r y) (Nat.ble (Nat.mul (squared b) j.r) (Nat.mul (squared a) y))

def score (j : Job) (y : ℕ) :=
  let v := compose j y (top j.r y) j.primes 1 1 false
  let a := Nat.add (Nat.add (logarithm (Nat.mul j.p j.r) false) (frac v.hi j.dhi false)) j.bonus
  let b := Nat.add (Nat.add (logarithm y true) (frac v.lo j.dlo true)) j.debt
  cond v.valid (Nat.sub a (Nat.add b 100000000000)) 0

def chain (j : Job) (hi : ℕ) : ℕ → ℕ → Bool
 | 0, _ => false
 | _+1, 0 => false
 | k+1, t+1 =>
   let y := Nat.add t 1
   let x := score j y
   let z := Nat.add (Nat.add y 1) (Nat.div (Nat.mul y (cap scale x)) scale)
   Bool.or (Nat.ble hi y)
     (Bool.and (Nat.ble 1 x) (Bool.or (stop j y x) (chain j hi k z)))

end A379442.Run
noncomputable section
namespace A379442.Run
open A379442.Pack Finset
variable {a b x : ℕ}

def val (a : ℕ) : ℝ := (a:ℝ)/scale
def enclosed (a b : ℕ) (x : ℝ) := val a ≤ x ∧ x ≤ val b

lemma scale_pos : 0 < (scale:ℝ) := by norm_num [scale]

lemma val_add (a b : ℕ) : val (a+b) = val a + val b := by rw [val,Nat.cast_add,add_div];rfl
lemma val_mul (a b : ℕ) : val (a*b) = a * val b := by rw [val,Nat.cast_mul,mul_div_assoc];rfl

lemma div_bound (a : ℕ) (hb : 0 < b) :
    ((a/b:ℕ):ℝ) ≤ (a:ℝ)/b ∧ (a:ℝ)/b ≤ ↑(a/b+1:ℕ) := by
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  exact ⟨by exact_mod_cast Nat.div_mul_le_self a b,
    by exact_mod_cast ((Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self (a/b))).le⟩

lemma frac_bound (a : ℕ) (hb : 0 < b) :
    enclosed (frac a b false) (frac a b true) ((a:ℝ)/b) := by
  change val (scale*a/b+0) ≤ (a:ℝ)/b ∧ (a:ℝ)/b ≤ val (scale*a/b+1)
  rw [Nat.add_zero,val,val,div_le_iff₀ scale_pos,le_div_iff₀ scale_pos]
  have h := div_bound (scale*a) hb
  rw [Nat.cast_mul,mul_div_assoc,mul_comm (scale:ℝ)] at h
  exact h

lemma newton_bound (n v : ℕ) (hv : 0 < v) : n ≤ (newton n v)^2 := by
  let m := 1+(v+n/v)/2
  have hi : n < (n/v+1)*v := (Nat.div_lt_iff_lt_mul hv).mp (Nat.lt_succ_self _)
  have hj : v+(n/v+1) ≤ 2*m := by unfold m;omega
  have ht := Nat.mul_self_le_mul_self hj
  change n ≤ m^2
  have h : 4*((n/v+1)*v) ≤ (v+(n/v+1))^2 := by
    generalize (n / v + 1) = t
    rcases le_total v t with hl|hl
    · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hl
      nlinarith
    obtain ⟨u,h⟩ := Nat.exists_eq_add_of_le hl
    rw [h]
    nlinarith
  nlinarith

lemma root_bound (n : ℕ) : n ≤ (rootHi n)^2 := by
  unfold rootHi
  apply newton_bound
  exact Nat.add_pos_left (by decide : (0:ℕ) < 1) _

def series (t : ℝ) (n : ℕ) := 2 * ∑ i ∈ range n, t^(2*i+1)/(2*i+1:ℝ)

lemma series_bound {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/3) :
    series t 5 ≤ Real.log ((1+t)/(1-t)) ∧
    Real.log ((1+t)/(1-t)) ≤ series t 5 + 12/10000000 := by
  have h : t < 1 := by linarith
  constructor
  · unfold series
    linarith [Real.sum_range_le_log_div ht h 5]
  have hu' : t^17/(1-t^2) ≤ (1/3:ℝ)^17/(1-(1/3:ℝ)^2) := by
    gcongr
  have hh := Real.log_div_le_sum_range_add ht h 8
  have h₁ := pow_le_pow_left₀ ht hu 11
  have h₂ := pow_le_pow_left₀ ht hu 13
  have h₃ := pow_le_pow_left₀ ht hu 15
  unfold series
  norm_num [sum_range_succ] at hh ⊢
  linarith

lemma poly_eq (a : ℕ) (hb : 0 < b) : (poly a b:ℝ)/(denom b:ℝ) = series ((a:ℝ)/b) 5 := by
  unfold series poly denom
  norm_num [sum_range_succ]
  field_simp
  ring

lemma small_log (a : ℕ) (hb : 0 < b) (hu : 3*a ≤ b) :
    val (frac (poly a b) (denom b) false) ≤ Real.log ((1+(a:ℝ)/b)/(1-(a:ℝ)/b)) ∧
    Real.log ((1+(a:ℝ)/b)/(1-(a:ℝ)/b)) ≤ val (frac (poly a b) (denom b) true) + 12/10000000 := by
  have he := frac_bound (poly a b) (show 0 < denom b by unfold denom; positivity)
  unfold enclosed at he
  rw [poly_eq _ hb] at he
  have h : (a:ℝ)/b ≤ 1/3 := by
    have : (3:ℝ)*a ≤ b := by exact_mod_cast hu
    field_simp
    linarith
  have h' := series_bound (by positivity) h
  exact ⟨he.1.trans h'.1,h'.2.trans (add_le_add_left he.2 _)⟩

lemma combine_log {k l h : ℕ} {x : ℝ}
    (hi : val l ≤ x-(k:ℝ)*Real.log 2 ∧ x-(k:ℝ)*Real.log 2 ≤ val h + 12/10000000) :
    val (l+k*693147180000000) ≤ x ∧ x ≤ val (h+(k*693147181000000+1200000000)) := by
  rw [val_add,val_add _ (k*693147181000000+1200000000),val_add,val_mul,val_mul]
  have h₁ : val 693147180000000 ≤ Real.log 2 := by
    norm_num [val,scale];linarith [Real.log_two_gt_d9]
  have h₂ : Real.log 2 ≤ val 693147181000000 := by
    norm_num [val,scale];linarith [Real.log_two_lt_d9]
  have h₃ : val 1200000000 = 12/10000000 := by norm_num [val,scale]
  constructor <;> linarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) k),
    mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) k)]

lemma mantissa {k w : ℕ} (hwk : w = 2^k) (hl : w ≤ x) (hu : x < w*2) :
    let a := x-w
    let b := x+w
    val (frac (poly a b) (denom b) false) ≤ Real.log x - (k:ℝ)*Real.log 2 ∧
    Real.log x - (k:ℝ)*Real.log 2 ≤ val (frac (poly a b) (denom b) true) + 12/10000000 := by
  let a := x-w
  let b := x+w
  have hw : 0 < w := by rw [hwk]; positivity
  have hx := hw.trans_le hl
  have hb : 0 < b := by unfold b;omega
  have hi := small_log a hb (by unfold a b;omega)
  have he : (1+(a:ℝ)/b)/(1-(a:ℝ)/b) = (x:ℝ)/w := by
    have ht : (a:ℝ) < b := by exact_mod_cast (show a < b by unfold a b;omega)
    have hj := sub_pos.mpr ((div_lt_one (show (0:ℝ) < b by positivity)).mpr ht)
    rw [div_eq_div_iff hj.ne' (by positivity)]
    unfold a b
    rw [Nat.cast_sub hl,Nat.cast_add]
    field_simp
    ring
  have hg : Real.log w = (k:ℝ)*Real.log 2 := by
    rw [hwk,Nat.cast_pow,Nat.cast_two,Real.log_pow]
  rw [he,Real.log_div (by positivity) (by positivity),hg] at hi
  exact hi

lemma log_bound (hx : 0 < x) :
    enclosed (logarithm x false) (logarithm x true) (Real.log x) := by
  have h := mantissa (pow2_eq (Nat.log2 x))
    (show pow2 (Nat.log2 x) ≤ x by rw [pow2_eq];exact Nat.log2_self_le hx.ne')
    (show x < pow2 (Nat.log2 x)*2 by rw [pow2_eq,←pow_succ];exact Nat.lt_log2_self)
  exact combine_log h

end A379442.Run
end
noncomputable section
namespace A379442.Run
open A379442.Pack Finset A379442.Abel
variable {a b n p r y m i : ℕ} {g : Bucket} {u v : ℝ} {up : Bool}

def side (up : Bool) (a : ℕ) (x : ℝ) := if up then x ≤ val a else val a ≤ x

lemma side_of_enclosed (h : enclosed a b u) (up : Bool) : side up (cond up b a) u := by
  cases up
  · exact h.1
  exact h.2

lemma side_frac (a : ℕ) (hb : 0 < b) (up : Bool) :
    side up (frac a b up) ((a:ℝ)/b) := by
  cases up
  · exact (frac_bound a hb).1
  exact (frac_bound a hb).2

lemma side.add (h₁ : side up a u) (h₂ : side up b v) : side up (a+b) (u+v) := by
  cases up <;> simp only [side,Bool.false_eq_true,if_false,if_true,val_add] at * <;> linarith

lemma side.sub (h₁ : side up a u) (h₂ : side (!up) b v) (hu : v ≤ u) :
    side up (a-b) (u-v) := by
  cases up
  · by_cases hab : b ≤ a
    · have hh : val (a-b) = val a - val b := by
        rw [val,Nat.cast_sub hab,sub_div];rfl
      change val a ≤ u at h₁
      change v ≤ val b at h₂
      change val (a-b) ≤ _
      rw [hh]
      linarith
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge hab)]
    change val 0 ≤ _
    simpa [val] using sub_nonneg.mpr hu
  change u ≤ val a at h₁
  change val b ≤ v at h₂
  change _ ≤ val (a-b)
  have h : val a ≤ val (a-b) + val b := by
    rw [←val_add,val,val]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (show a ≤ a-b+b by omega)) scale_pos.le
  linarith

lemma side.scale_mul (h : side up a u) (n : ℕ) (hb : 0 < b) :
    side up (roundDiv (n*a) b up) (n/b*u) := by
  have hb' : (0:ℝ) < b := by positivity
  have hs := scale_pos
  have hv := div_bound (n*a) hb
  rw [Nat.cast_mul] at hv
  have he : (n:ℝ)/b*val a = n*a/b/scale := by unfold val;ring
  cases up
  · change val a ≤ u at h
    change val (n*a/b+0) ≤ _
    apply le_trans _ (mul_le_mul_of_nonneg_left h (show 0 ≤ (n:ℝ)/b by positivity))
    rw [he,val,Nat.add_zero]
    exact div_le_div_of_nonneg_right hv.1 hs.le
  change u ≤ val a at h
  change _ ≤ val (n*a/b+1)
  apply le_trans (mul_le_mul_of_nonneg_left h (show 0 ≤ (n:ℝ)/b by positivity))
  rw [he,val]
  exact div_le_div_of_nonneg_right hv.2 hs.le

lemma pref_sub (hab : a ≤ b) (f : ℕ → ℕ) : pref f b - pref f a = ∑ k ∈ Ioc a b, f k := by
  have he : Ico (a+1) (b+1) = Ioc a b := by ext k; simp
  have h := sum_range_add_sum_Ico f (show a+1 ≤ b+1 by omega)
  rw [he] at h
  rw [pref,pref,←h,Nat.add_sub_cancel_left]

def H (w f : ℕ → ℕ) (a b : ℕ) := ∑ k ∈ Ioc a b, (w k:ℝ)/f k

lemma harmonic_bounds (hab : a ≤ b) (w f : ℕ → ℕ) (hf : ∀ k : ℕ, 0 < k → 0 < f k) :
    let v := weighted w (fun k ↦ scale/f k) b - weighted w (fun k ↦ scale/f k) a
    enclosed v (v+(pref w b-pref w a)) (H w f a b) := by
  unfold weighted
  dsimp only
  rw [pref_sub hab,pref_sub hab,←sum_add_distrib]
  simp only [enclosed,val,Nat.cast_sum,Nat.cast_add,Nat.cast_mul,H,sum_div]
  have hs := scale_pos
  constructor <;> apply sum_le_sum <;> intro k hk
  all_goals
    have hv := hf k (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hk).1)
    have h := div_bound scale hv
    rw [Nat.cast_add,Nat.cast_one] at h
  · apply le_trans _ (show (w k:ℝ)/f k = w k/f k from rfl).le
    refine le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h.1 (Nat.cast_nonneg (w k))) hs.le) ?_
    exact le_of_eq (by field_simp)
  apply le_trans _ (div_le_div_of_nonneg_right
    (show (w k:ℝ)*((scale/f k:ℕ)+1:ℝ) ≤ w k*(scale/f k:ℕ)+w k by ring_nf; exact le_rfl) hs.le)
  apply le_trans _ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg (w k))) hs.le)
  exact le_of_eq (by field_simp)

def massOf (g : Bucket) (plain : Bool) := mAt 32768 g.which g.w plain

def forwardSum (w : ℕ → ℕ) (x : ℝ) (a b : ℕ) := ∑ i ∈ Ioc a b, (w i:ℝ)*fw x i
def reverseSum (w : ℕ → ℕ) (x : ℝ) (a b : ℕ) := ∑ i ∈ Ioc a b, (w i:ℝ)*bw x i

lemma fw_sum (w : ℕ → ℕ) (a b r : ℕ) (hm : 0 < m) :
    forwardSum w ((r:ℝ)/m) a b = H w id a b - (r:ℝ)/(2*m:ℕ) * H w (fun k ↦ k*k) a b := by
  unfold forwardSum H
  rw [mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro k hk
  have hk' : 0 < k := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hk).1
  simp only [fw,id_eq,Nat.cast_mul,Nat.cast_two]
  field_simp

lemma divNatEq (a b : ℕ) : Nat.div a b = a/b := rfl

lemma tab_correct (hp : g.which = 1 ∨ g.which.Prime) (hi : i < 32768) (plain : Bool) :
    decodes (massOf g plain) i (tab g plain i) := by
  cases g
  exact exact_table hp le_rfl hi plain _

lemma front_correct (hp : g.which = 1 ∨ g.which.Prime) (plain : Bool)
    (hr : 0 < r) (hm : 0 < m) (hy : r < y) (hx : r < 32768*m) (up : Bool) :
    side up (front g plain r y m up)
      (forwardSum (massOf g plain) ((r:ℝ)/m) (r/m) (cap 32767 ((y-1)/m))) := by
  let a := r/m
  let b := cap 32767 ((y-1)/m)
  let w := massOf g plain
  have ha : a < 32768 := (Nat.div_lt_iff_lt_mul hm).mpr hx
  have hcap : b = min 32767 ((y-1)/m) := by
    change cond (Nat.ble 32767 ((y-1)/m)) _ _ = _
    cases h : Nat.ble 32767 ((y-1)/m)
    · rw [cond_false,min_eq_right]
      exact Nat.le_of_not_ge (fun hh ↦ by
        have h' := Nat.ble_eq_true_of_le hh; rw [h] at h'; contradiction)
    rw [cond_true,min_eq_left (Nat.le_of_ble_eq_true h)]
  have hb : b < 32768 := by rw [hcap];omega
  have hab : a ≤ b := le_trans (le_min (by omega)
    (Nat.div_le_div_right (show r ≤ y-1 by omega))) hcap.ge
  have da := tab_correct hp ha plain
  have db := tab_correct hp hb plain
  have h₁ := side_of_enclosed (harmonic_bounds hab w id (fun _ h ↦ h)) up
  have h₂ := side_of_enclosed (harmonic_bounds hab w (fun i ↦ i*i)
    (fun _ h ↦ Nat.mul_pos h h)) (!up)
  have hh : (r:ℝ)/(2*m:ℕ) * H w (fun k ↦ k*k) a b ≤ H w id a b := by
    rw [←sub_nonneg,←fw_sum _ _ _ _ hm]
    apply sum_nonneg
    intro k hk
    have hu := (Nat.div_lt_iff_lt_mul hm).mp (mem_Ioc.mp hk).1
    have hv : (r:ℝ)/m ≤ k := (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hu.le)
    exact mul_nonneg (by positivity) (fw_pos (by positivity) hv)
  have h := h₁.sub (h₂.scale_mul r (by positivity : 0 < 2*m)) hh
  rw [fw_sum _ _ _ _ hm]
  dsimp only [a,b] at da db
  simp only [front,Nat.add_eq,Nat.sub_eq,Nat.mul_eq,divNatEq,da.1,db.1,da.2.2.1,db.2.2.1,da.2.2.2,db.2.2.2]
  cases up <;> exact h

end A379442.Run
end
noncomputable section
namespace A379442.Run
open A379442.Pack Finset A379442.Abel
variable {a b n p r y m i : ℕ} {g : Bucket} {u v : ℝ} {up : Bool}

lemma bw_sum (w : ℕ → ℕ) (hab : a ≤ b) (hr : 0 < r) (hm : 0 < m) (hb : b*m ≤ r) :
    let N := pref w b - pref w a
    let T := weighted w id b - weighted w id a
    reverseSum w ((r:ℝ)/m) a b =
      (↑((2*r*N - m*T)*m):ℝ)/(2*r*r:ℕ) := by
  unfold weighted
  dsimp only
  rw [pref_sub hab,pref_sub hab]
  have hh : m * (∑ k ∈ Ioc a b, w k * id k) ≤ 2*r * (∑ k ∈ Ioc a b, w k) := by
    rw [mul_sum,mul_sum]
    apply sum_le_sum
    intro k hk
    have h : k*m ≤ r := (Nat.mul_le_mul_right m (mem_Ioc.mp hk).2).trans hb
    rw [id_eq,mul_comm m,mul_assoc,mul_comm (2*r)]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [Nat.cast_mul,Nat.cast_sub hh]
  simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_two,id_eq]
  rw [mul_sum,mul_sum,←sum_sub_distrib,sum_mul,sum_div]
  apply sum_congr rfl
  intro k _
  rw [bw]
  field_simp

lemma rev_correct (hp : g.which = 1 ∨ g.which.Prime) (plain : Bool)
    (hp' : 0 < p) (hr : 0 < r) (hm : 0 < m) (hy : y < p*p*r)
    (hx : r < 32768*m) (up : Bool) :
    side up (rev g plain p r y m up)
      (reverseSum (massOf g plain) ((r:ℝ)/m) ((y-1)/(p*p*m)) ((r-1)/m)) := by
  let a := (y-1)/(p*p*m)
  let b := (r-1)/m
  have hb : b < 32768 := (Nat.div_lt_iff_lt_mul hm).mpr (by omega)
  have hab : a ≤ b := by
    unfold a b
    rw [←Nat.div_div_eq_div_mul]
    apply Nat.div_le_div_right
    have h : (y-1)/(p*p) < r :=
      (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [mul_comm];omega)
    omega
  have da := tab_correct hp (hab.trans_lt hb) plain
  have db := tab_correct hp hb plain
  have h : b*m ≤ r := (Nat.div_mul_le_self (r-1) m).trans (Nat.sub_le _ _)
  rw [bw_sum _ hab hr hm h]
  dsimp only [a,b] at da db
  simp only [rev,Nat.sub_eq,Nat.mul_eq,divNatEq,da.1,db.1,da.2.1,db.2.1]
  exact side_frac _ (by positivity : 0 < 2*r*r) up

end A379442.Run
end
noncomputable section
namespace A379442.Run
open A379442.Pack A379442.Action
variable {n W q p m r y B : ℕ} {x z : ℝ} {j : Job} {v w : Val}
variable {f : ℕ → ℕ → Bool → Val} {U V : ℕ → ℝ}

def cert (v : Val) (x : ℝ) := v.valid = true → val v.hi - val v.lo ≤ x
def sg (b : Bool) (x : ℝ) := if b then -x else x
def computes (f : ℕ → ℕ → Bool → Val) (U : ℕ → ℝ) :=
  ∀ (m u : ℕ) (b : Bool), 0 < m → cert (f m u b) (sg b ((u:ℝ)/m * U m))

lemma cert.plus (h : cert v x) (g : cert w z) : cert (plus v w) (x+z) := by
  intro ht
  change (v.valid && w.valid) = true at ht
  rw [Bool.and_eq_true] at ht
  change val (v.hi+w.hi) - val (v.lo+w.lo) ≤ _
  rw [val_add,val_add]
  linarith [h ht.1,g ht.2]

lemma cert_zero (b : Bool) (u m : ℕ) : cert empty (sg b ((u:ℝ)/m*0)) := by
  intro _
  simp [empty,sg]

lemma times_sound (hq : 0 < q) (hf : computes f U)
    (hs : ∀ m, 0 < m → U m = V m + V (m*q)/q)
    (he : ∀ m, 0 < m → B ≤ m → V m = 0)
    (l : ℕ) : computes (times f B q l) V := by
  induction l with
  | zero =>
    intro m u b hm hh
    change Nat.ble B m = true at hh
    rw [he m hm (Nat.le_of_ble_eq_true hh)]
    exact cert_zero b u m rfl
  | succ l ih =>
    intro m u b hm
    rw [times]
    by_cases hb : B ≤ m
    · rw [Nat.ble_eq_true_of_le hb,cond_true,he m hm hb]
      exact cert_zero b u m
    have hn : Nat.ble B m = false := by rw [←Bool.not_eq_true,Nat.ble_eq];exact hb
    rw [hn,cond_false]
    have h := (hf m u b hm).plus (ih (m*q) u (!b) (Nat.mul_pos hm hq))
    convert h using 1
    · rfl
    rw [hs m hm,Nat.cast_mul]
    cases b <;> simp only [sg,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,if_true,if_false] <;> field_simp <;> ring

def raw (n W r y m : ℕ) (p : ℕ) :=
  value n W (K p ((y:ℝ)/r)) ((r:ℝ)/m)
def line (j : Job) (n W y m : ℕ) := raw n W j.r y m j.p

lemma line_off (hr : 0 < j.r) (hm : 0 < m) (h : top j.r y ≤ m) : line j n W y m = 0 := by
  have hm' : (0:ℝ) < m := by positivity
  have hr' : (0:ℝ) < j.r := by positivity
  have hh : max j.r y ≤ m := by
    unfold top at h
    by_cases ht : j.r ≤ y
    · rwa [Nat.ble_eq_true_of_le ht,cond_true,←max_eq_right ht] at h
    have h' : Nat.ble j.r y = false := by rw [←Bool.not_eq_true,Nat.ble_eq];exact ht
    rwa [h',cond_false,←max_eq_left (le_of_not_ge ht)] at h
  apply value_off _ _ (kernel_stop _ _) (div_pos hr' hm')
  rw [←mul_div_assoc,max_mul_of_nonneg _ _ hr'.le,one_mul,div_mul_cancel₀ _ hr'.ne',
    div_le_one hm']
  exact_mod_cast hh

lemma line_split {d : ℕ} (hr : 0 < j.r) (hm : 0 < m)
    (hq : q.Prime) (hn : ¬q ∣ n) (hw : ¬q ∣ W) (hd : d ∣ q) :
    line j n (W*d) y m = line j (n*q) W y m + line j (n*q) W y (m*q*d)/q := by
  have h := split_prime (kernel_stop j.p ((y:ℝ)/j.r))
    (show 0 < (j.r:ℝ)/m by positivity) hq hn hw hd
  have he : (j.r:ℝ)/m/(q*d:ℕ) = (j.r:ℝ)/(m*q*d:ℕ) := by
    push_cast
    ring
  rw [he] at h
  exact h

lemma induct_compute (hr : 0 < j.r) (hq : q.Prime) (hn : ¬q ∣ n)
    (hw : ¬q ∣ W) {Q : List ℕ}
    (hf : computes (compose j y (top j.r y) Q) (line j n W y)) :
    computes (compose j y (top j.r y) (q::Q))
      (fun m ↦ if q = j.p then line j (n*q) W y m else line j n (W*q) y m) := by
  let B := top j.r y
  let U := line j n W y
  let V := line j (n*q) W y
  have hs : ∀ m, 0 < m → U m = V m + V (m*q)/q := by
    intro m hm
    simpa only [mul_one] using (line_split (y:=y) hr hm hq hn hw (one_dvd q))
  have hv : ∀ m, 0 < m → B ≤ m → V m = 0 := fun _ hm hb ↦ line_off hr hm hb
  have ht := times_sound hq.pos hf hs hv 5
  intro m u b hm
  have h₁ := hf m u b hm
  have hm' := Nat.mul_pos hm hq.pos
  have hm'' := Nat.mul_pos hm' hq.pos
  have h₂ := hf (m*q) u (!b) hm'
  have h₃ := ht (m*q*q) (cond (Nat.beq q j.p) u (u*(q+1))) b hm''
  have hq' := hq.pos
  rw [compose]
  dsimp only
  have he := line_split (y:=y) hr hm hq hn hw (dvd_refl q)
  by_cases hb : B ≤ m*q
  · have hx : Nat.ble (top j.r y) (Nat.mul m q) = true := Nat.ble_eq_true_of_le hb
    rw [hx,cond_true]
    have h₄ := hv (m*q) hm' hb
    have h₅ := hv (m*q*q) hm'' (hb.trans (Nat.le_mul_of_pos_right _ hq'))
    have eq : (if q = j.p then line j (n*q) W y m else line j n (W*q) y m) = line j n W y m := by
      change (if q = j.p then V m else _) = U m
      rw [hs m hm,h₄,zero_div,add_zero,he]
      change (if q = j.p then V m else V m + V (m*q*q)/q) = V m
      simp [h₅]
    rw [eq]
    exact h₁
  have hx : Nat.ble (top j.r y) (Nat.mul m q) = false := by
    rw [←Bool.not_eq_true,Nat.ble_eq]; exact hb
  rw [hx,cond_false]
  have h := h₁.plus (h₂.plus h₃)
  convert h using 1
  · rfl
  change sg b (_ * (if q = j.p then V m else _)) =
    sg b (_*U m) + (sg (!b) (_*U (m*q)) + sg b (_*V (m*q*q)))
  rw [hs m hm,hs (m*q) hm',he]
  change sg b (_ * (if q = j.p then V m else V m + V (m*q*q)/q)) = _
  by_cases heq : q = j.p
  · have hq₀ : Nat.beq q j.p = true := by rw [Nat.beq_eq]; exact heq
    rw [if_pos heq,hq₀,cond_true]
    cases b <;> simp only [sg,Bool.not_false,Bool.not_true,Bool.false_eq_true,if_true,if_false,
      Nat.cast_mul] <;> field_simp <;> ring
  have hq₀ : Nat.beq q j.p = false := by rw [←Bool.not_eq_true,Nat.beq_eq]; exact heq
  rw [if_neg heq,hq₀,cond_false]
  cases b <;> simp only [sg,Bool.not_false,Bool.not_true,Bool.false_eq_true,if_true,if_false,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one] <;> field_simp <;> ring

inductive Directions (p n W : ℕ) : List ℕ → ℕ → ℕ → Prop
  | base : Directions p n W [] n W
  | insert {Q t X q} (step : Directions p n W Q t X) (hq : q.Prime)
      (ht : ¬q ∣ t) (hx : ¬q ∣ X) (hd : q ≠ p) : Directions p n W (q::Q) t (X*q)
  | omitPrime {Q t X} (step : Directions p n W Q t X) (hp : p.Prime)
      (ht : ¬p ∣ t) (hx : ¬p ∣ X) : Directions p n W (p::Q) (t*p) X

lemma compose_sound {Q : List ℕ} {t X : ℕ}
    (hr : 0 < j.r) (hd : Directions j.p n W Q t X)
    (hf : computes (piece j y (top j.r y)) (line j n W y)) :
    computes (compose j y (top j.r y) Q) (line j t X y) := by
  induction hd with
  | base => exact hf
  | insert _ hp ht hx hm ih =>
    simpa only [if_neg hm] using induct_compute hr hp ht hx ih
  | omitPrime _ hp ht hx ih =>
    simpa using induct_compute hr hp ht hx ih

end A379442.Run
end
noncomputable section
namespace A379442.Run
open A379442.Pack A379442.Action
variable {n W q p m r y t X : ℕ} {j : Job} {ds : List ℕ}

inductive Wheel : ℕ → ℕ → ℕ → ℕ → List ℕ → Prop
 | base (p W : ℕ) : Wheel p W p W [1]
 | next {n W q t X : ℕ} {ds : List ℕ} (hq : q.Prime) (hn : ¬q ∣ n) (hw : ¬q ∣ W)
     (h : Wheel (n*q) W t X ds) : Wheel n (W*q) t X (ds ++ ds.map (q*·))

def foldVal (U : ℕ → ℝ) (m : ℕ) (ds : List ℕ) :=
  (ds.map (fun d ↦ U (m*d*d)/d)).sum

lemma fold_cons (U : ℕ → ℝ) (m d : ℕ) (ds : List ℕ) :
    foldVal U m (d::ds) = U (m*d*d)/d + foldVal U m ds := by
  simp [foldVal]

lemma fold_mul (U : ℕ → ℝ) (m q : ℕ) (ds : List ℕ) :
    foldVal U m (ds.map (q*·)) = foldVal U (m*q*q) ds / q := by
  induction ds with
  | nil => simp [foldVal]
  | cons d ds ih =>
    rw [List.map_cons,fold_cons,ih,fold_cons,add_div,
      show m*(q*d)*(q*d) = m*q*q*d*d by ring,Nat.cast_mul]
    ring

lemma Wheel.fold (hr : 0 < j.r) (hw : Wheel n W t X ds) (hm : 0 < m) :
    line j n W y m = foldVal (line j t X y) m ds := by
  induction hw generalizing m with
  | base => simp [foldVal]
  | @next n W q t X ds hq hn hw _ ih =>
    have hh : ∀ d e : List ℕ, foldVal (line j t X y) m (d++e) =
        foldVal (line j t X y) m d + foldVal (line j t X y) m e := by
      intro d e; simp [foldVal]
    rw [hh,fold_mul,line_split hr hm hq hn hw (dvd_refl _),ih hm,
      ih (Nat.mul_pos (Nat.mul_pos hm hq.pos) hq.pos)]

lemma Wheel.pos (hw : Wheel n W t X ds) : ∀ d ∈ ds, 0 < d := by
  induction hw with
  | base => simp
  | next hq _ _ _ ih =>
    intro d hd
    rcases List.mem_append.mp hd with h|h
    · exact ih _ h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    exact Nat.mul_pos hq.pos (ih i hi)

def termSound (j : Job) (y : ℕ) (plain : Bool) (U : ℕ → ℝ) :=
  ∀ (m u d : ℕ) (b : Bool), 0 < m → 0 < d →
    (plain = false → j.r < 32768*m ∧ y ≤ 32768*m) →
    cert (term j plain y m u d b) (sg b ((u:ℝ)/d * U m))

lemma more_sound (hr : 0 < j.r) (hs : termSound j y true (line j t X y))
    (hp : ∀ d ∈ ds, 0 < d) (hm : 0 < m) (u : ℕ) (b : Bool) :
    cert (more j y (top j.r y) m u b ds)
      (sg b ((u:ℝ)/m * foldVal (line j t X y) m ds)) := by
  induction ds with
  | nil => simpa [foldVal,more] using cert_zero b u m
  | cons d ds ih =>
    have hd := hp d (by simp)
    have hv := Nat.mul_pos hm hd
    have hw := Nat.mul_pos hv hd
    have hh := ih (fun a ha ↦ hp a (List.mem_cons_of_mem _ ha))
    rw [more,fold_cons]
    simp only [Nat.mul_eq]
    by_cases he : top j.r y ≤ m*d*d
    · rw [Nat.ble_eq_true_of_le he,cond_true,line_off hr hw he,zero_div,zero_add]
      exact hh
    have hn : Nat.ble (top j.r y) (m*d*d) = false := by
      rw [←Bool.not_eq_true,Nat.ble_eq];exact he
    rw [hn,cond_false]
    have hx := (hs _ u _ b hw hv (by simp)).plus hh
    convert hx using 1
    cases b <;> simp only [sg,Bool.false_eq_true,if_true,if_false,Nat.cast_mul] <;> ring

lemma piece_sound (hr : 0 < j.r) (hw : Wheel n W t X j.g.ds)
    (hs : termSound j y true (line j t X y))
    (hf : termSound j y false (line j n W y)) :
    computes (piece j y (top j.r y)) (line j n W y) := by
  intro m u b hm
  rw [piece]
  simp only [Nat.mul_eq,Nat.sub_eq]
  cases h : (Nat.ble j.r (32768*m-1) && Nat.ble y (32768*m))
  · rw [cond_false,hw.fold hr hm]
    exact more_sound hr hs hw.pos hm u b
  rw [cond_true]
  rw [Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq] at h
  exact hf _ _ _ b hm hm (fun _ ↦ ⟨by omega,h.2⟩)

lemma check_sum {Q : List ℕ} {s V : ℕ} (hr : 0 < j.r) (hw : Wheel n W t X j.g.ds)
    (hd : Directions j.p n W Q s V) (hs : termSound j y true (line j t X y))
    (hf : termSound j y false (line j n W y)) :
    cert (compose j y (top j.r y) Q 1 1 false) (line j s V y 1) := by
  have h := compose_sound hr hd (piece_sound hr hw hs hf) 1 1 false (by decide)
  simpa [sg] using h

end A379442.Run
end
noncomputable section
namespace A379442.Run
open A379442.Pack A379442.Action A379442.Sieve
variable {j : Job} {a b y d m u : ℕ} {x z : ℝ} {neg plain : Bool}

lemma term_cert (hd : 0 < d) (hf : side neg (frontSum j.g plain j.r y m neg) x)
    (hg : side (!neg) (revSum j.g plain j.p j.r y m (!neg)) z) (u : ℕ) :
    cert (term j plain y m u d neg) (sg neg ((u:ℝ)/d*(x-z))) := by
  have hh := hf.scale_mul u hd
  have hk := hg.scale_mul u hd
  intro _
  cases neg <;> simp only [sg,term,side,roundDiv,Nat.add_eq,Nat.mul_eq,divNatEq,
    Bool.not_false,Bool.not_true,Bool.false_eq_true,if_true,if_false,cond_true,cond_false,
    add_zero,add_comm 1] at hh hk ⊢ <;> linarith

lemma val_nonneg (a : ℕ) : 0 ≤ val a := div_nonneg (by positivity) scale_pos.le

lemma val_pos (ha : 0 < a) : 0 < val a := div_pos (by positivity) scale_pos

lemma val_monotone (h : a ≤ b) : val a ≤ val b :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) scale_pos.le

lemma val_ratio (a b : ℕ) : val a / val b = (a:ℝ)/b := by
  rw [val,val,div_div_div_cancel_right₀ scale_pos.ne']

lemma frac_lower (a : ℕ) (hb : 0 < b) (h : 0 < x) (he : x ≤ val b) :
    val (frac a b false) ≤ val a/x := by
  apply (frac_bound a hb).1.trans
  rw [←val_ratio]
  exact div_le_div_of_nonneg_left (val_nonneg a) h he

lemma frac_upper (a : ℕ) (hb : 0 < b) (he : val b ≤ x) :
    val a/x ≤ val (frac a b true) := by
  apply le_trans _ (frac_bound a hb).2
  rw [←val_ratio]
  exact div_le_div_of_nonneg_left (val_nonneg a) (val_pos hb) he

def allow (j : Job) : ℝ := val j.bonus - val j.debt

def chosen (j : Job) (y : ℕ) := compose j y (top j.r y) j.primes 1 1 false
def lhs (j : Job) (y : ℕ) := logarithm (j.p*j.r) false + frac (chosen j y).hi j.dhi false + j.bonus
def rhs (j : Job) (y : ℕ) := logarithm y true + frac (chosen j y).lo j.dlo true + j.debt + 100000000000

def gap (j : Job) (y : ℕ) :=
  line j j.p j.r y 1 / rho j.p + allow j +
    Real.log (j.p*j.r : ℕ) - Real.log y - 1/10000

lemma cond_gap {b : Bool} {p q : ℕ} (h : 1 ≤ cond b (p-q) 0) :
    b = true ∧ q + cond b (p-q) 0 = p := by
  cases b
  · contradiction
  exact ⟨rfl,by rw [cond_true] at h ⊢;omega⟩

lemma score_exact (hs : 1 ≤ score j y) : (chosen j y).valid = true ∧
    rhs j y + score j y = lhs j y := by
  simp only [score,chosen,lhs,rhs,Nat.add_eq,Nat.sub_eq,Nat.mul_eq] at hs ⊢
  exact cond_gap hs

lemma score_bound (hp : j.p.Prime) (hr : 0 < j.r) (hy : 0 < y)
    (hd : enclosed j.dlo j.dhi (rho j.p)) (hd₀ : 0 < j.dlo)
    (hc : cert (chosen j y) (line j j.p j.r y 1)) (hs : 1 ≤ score j y) :
    val (score j y) ≤ gap j y := by
  obtain ⟨hv,he⟩ := score_exact hs
  have hn := (val_pos hd₀).trans_le hd.1
  have hd₁ : 0 < j.dhi := by
    by_contra! h
    have h0 : j.dhi = 0 := by omega
    have := hd.2
    rw [h0] at this
    simp [val] at this
    exact hn.not_ge this
  have h₀ := frac_lower (chosen j y).hi hd₁ hn hd.2
  have h₁ := frac_upper (chosen j y).lo hd₀ hd.1
  have h₂ := (log_bound (Nat.mul_pos hp.pos hr)).1
  have h₃ := (log_bound hy).2
  have h₄ := div_le_div_of_nonneg_right (hc hv) hn.le
  rw [sub_div] at h₄
  have h₅ := congrArg val he
  simp only [lhs,rhs,val_add] at h₅
  have h₆ : val 100000000000 = 1/10000 := by norm_num [val,scale]
  unfold gap allow
  linarith

def step (j : Job) (y : ℕ) := y+1+y*cap scale (score j y)/scale

lemma jump (y x : ℕ) (hy : 0 < y) (ha : y ≤ a) (hb : a < y+1+y*cap scale x/scale) :
    Real.log a - Real.log y ≤ val x := by
  have ha' := hy.trans_le ha
  have hh : cap scale x ≤ x := by
    unfold cap
    cases he : Nat.ble scale x
    · exact le_refl _
    exact Nat.le_of_ble_eq_true he
  have ht : (a-y)*scale ≤ y*x :=
    ((Nat.le_div_iff_mul_le (by decide : 0 < scale)).mp (show a-y ≤ y*cap scale x/scale by omega)).trans
      (Nat.mul_le_mul_left _ hh)
  have ht' : ((a:ℝ)-y)*scale ≤ y*x := by
    have h : (↑(a-y:ℕ):ℝ)*scale ≤ y*x := by exact_mod_cast ht
    rwa [Nat.cast_sub ha] at h
  rw [←Real.log_div (by positivity) (by positivity)]
  apply (Real.log_le_sub_one_of_pos (by positivity)).trans
  rw [val,sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  have := scale_pos
  field_simp
  linarith

lemma chain_sound {hi l : ℕ} {ok : ℕ → Prop}
    (hstep : ∀ y, 0 < y → y < hi → 1 ≤ score j y →
      ∀ a, y ≤ a → a < step j y → ok a)
    (htail : ∀ y, 0 < y → y < hi → 1 ≤ score j y → stop j y (score j y) = true →
      ∀ a, y ≤ a → ok a)
    (hc : chain j hi l y = true) : ∀ a, y ≤ a → a < hi → ok a := by
  induction l generalizing y with
  | zero => contradiction
  | succ l ih =>
    cases y with
    | zero => contradiction
    | succ t =>
      let y := t+1
      intro a h₁ h₂
      have hy := h₁.trans_lt h₂
      have hx : Nat.ble hi (Nat.add t 1) = false := by
        rw [←Bool.not_eq_true,Nat.ble_eq];exact hy.not_ge
      rw [chain,hx,Bool.false_or,Bool.and_eq_true,Nat.ble_eq,Bool.or_eq_true] at hc
      have hs : 1 ≤ score j y := hc.1
      rcases lt_or_ge a (step j y) with h|h
      · exact hstep y (Nat.succ_pos _) hy hs a h₁ h
      rcases hc.2 with h'|h'
      · exact htail y (Nat.succ_pos _) hy hs h' a h₁
      exact ih h' a h h₂

end A379442.Run
end
noncomputable section
namespace A379442.Run
open A379442.Pack A379442.Action A379442.Abel A379442.Numerical Finset
open scoped Classical
variable {n W p r y m a b i B : ℕ} {g : Bucket} {plain : Bool}

/-- The decoding lemma is used for both types of squarefree count. -/
def table (g : Bucket) (plain : Bool) (n W : ℕ) :=
  ∀ B, 32768 ≤ B → ∀ i, i < 32768 →
    (massOf g plain i:ℝ) = ∑ v ∈ (collection n W B).S,
      if label W v = i then (Nat.gcd W v:ℝ) else 0

lemma weighted_table (hp : g.which = 1 ∨ g.which.Prime) (hw : Squarefree g.w) :
    table g false g.which g.w := by
  intro B hB i hi
  let S := (collection g.which g.w B).S
  have hv : ∀ v ∈ S, Squarefree v ∧ v.Coprime g.which := fun _ h ↦ (mem_filter.mp h).2
  change (Pack.mass 32768 g.which g.w i:ℝ) = ∑ v ∈ S, _
  by_cases he : ∃ v ∈ S, label g.w v = i
  · obtain ⟨v,hv',rfl⟩ := he
    rw [mass_label hp hw (hv v hv') hi,sum_eq_single_of_mem v hv',if_pos rfl]
    intro z hz hn
    exact if_neg (fun h ↦ hn (label_injective (Nat.pos_of_ne_zero hw.ne_zero)
      (hv z hz).1 (hv v hv').1 h))
  have hh : Pack.mass 32768 g.which g.w i = 0 := by
    by_contra hn
    obtain ⟨v,hv',hs,hc,hl⟩ := mass_source g.w hp hi hn
    exact he ⟨v,mem_filter.mpr ⟨mem_range.mpr ((hv'.trans_lt hi).trans_le hB),hs,hc⟩,hl⟩
  rw [hh,Nat.cast_zero]
  exact (sum_eq_zero (fun v hv ↦ if_neg (fun h ↦ he ⟨v,hv,h⟩))).symm

lemma basic_table (hp : g.which = 1 ∨ g.which.Prime) :
    table g true (g.which*g.w) 1 := by
  intro B hB i hi
  let S := (collection (g.which*g.w) 1 B).S
  change (basic 32768 g.which g.w i:ℝ) = ∑ v ∈ S, _
  rw [basic_eq hp hi]
  have hs : i ∈ S ↔ Squarefree i ∧ i.Coprime (g.which * g.w) :=
    mem_filter.trans (and_iff_right (mem_range.mpr (hi.trans_le hB)))
  simp [label,←hs,eq_comm]

lemma atoms_sum (ht : table g plain n W) (hB : 32768 ≤ B)
    (hb : b < 32768) (a : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Ioc a b, (massOf g plain i:ℝ)*f i =
    ∑ v ∈ (collection n W B).S, if label W v ∈ Ioc a b then
          (Nat.gcd W v:ℝ)*f (label W v) else 0 := by
  calc
    _ = ∑ i ∈ Ioc a b, ∑ v ∈ (collection n W B).S,
        (if label W v = i then (Nat.gcd W v:ℝ) else 0)*f i := by
      apply sum_congr rfl
      intro i hi
      rw [ht B hB i ((mem_Ioc.mp hi).2.trans_lt hb),sum_mul]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro v hv
      simp [ite_mul]

lemma arc_sum (ht : table g plain n W) (hB : 32768 ≤ B) (hab : a ≤ b)
    (hb : b < 32768) {x z : ℝ} {ix iz : Bool}
    (hx : ∀ v, (collection n W B).through x ix v ↔ label W v ≤ a)
    (hz : ∀ v, (collection n W B).through z iz v ↔ label W v ≤ b)
    (f : ℝ → ℝ) :
    ∑ i ∈ Ioc a b, (massOf g plain i:ℝ)*f i =
      (collection n W B).upto z iz f - (collection n W B).upto x ix f := by
  rw [atoms_sum ht hB hb,Atoms.upto,Atoms.upto,←sum_sub_distrib]
  apply sum_congr rfl
  intro v _
  simp only [hx,hz,mem_Ioc,atom_label]
  change (if a < label W v ∧ label W v ≤ b then (Nat.gcd W v:ℝ)*f (label W v) else 0) =
    (if label W v ≤ b then (Nat.gcd W v:ℝ)*f (label W v) else 0) -
    (if label W v ≤ a then (Nat.gcd W v:ℝ)*f (label W v) else 0)
  split_ifs <;> first | omega | simp

lemma through_le (n W B r : ℕ) (hm : 0 < m) (v : ℕ) :
    (collection n W B).through ((r:ℝ)/m) true v ↔ label W v ≤ r/m := by
  simp only [Atoms.through,atom_label,and_true,←le_iff_lt_or_eq]
  rw [le_div_iff₀ (by positivity),Nat.le_div_iff_mul_le hm]
  norm_cast

lemma through_lt (n W B : ℕ) (hr : 0 < r) (hm : 0 < m) (v : ℕ) :
    (collection n W B).through ((r:ℝ)/m) false v ↔ label W v ≤ (r-1)/m := by
  simp only [Atoms.through,atom_label,Bool.false_eq_true,and_false,or_false]
  rw [lt_div_iff₀ (by positivity),Nat.le_div_iff_mul_le hm]
  norm_cast
  omega

lemma cap_eq (a b : ℕ) : cap a b = min a b := by
  unfold cap
  cases h : Nat.ble a b
  · rw [cond_false,min_eq_right]
    exact Nat.le_of_not_ge (by change ¬a ≤ b; rw [←Nat.ble_eq,h];decide)
  rw [cond_true,min_eq_left (Nat.le_of_ble_eq_true h)]

lemma through_cap (n W B : ℕ) (hy : 0 < y) (hm : 0 < m) (v : ℕ) :
    (collection n W B).through (min 32768 ((y:ℝ)/m)) false v ↔
    label W v ≤ cap 32767 ((y-1)/m) := by
  have hh : (collection n W B).through 32768 false v ↔ label W v ≤ 32767 := by
    simpa using through_lt n W B (by decide : 0 < 32768) (by decide : 0 < 1) v
  rw [cap_eq,le_min_iff,←hh,←through_lt n W B hy hm v]
  simp [Atoms.through]

lemma front_arc_correct (hp : g.which = 1 ∨ g.which.Prime)
    (ht : table g plain n W) (hB : 32768 ≤ B)
    (hr : 0 < r) (hm : 0 < m) (hy : r < y) (hx : r < 32768*m) (up : Bool) :
    side up (front g plain r y m up)
      ((collection n W B).upto (min 32768 ((y:ℝ)/m)) false (fw ((r:ℝ)/m)) -
        (collection n W B).upto ((r:ℝ)/m) true (fw ((r:ℝ)/m))) := by
  have hi : r/m < 32768 := (Nat.div_lt_iff_lt_mul hm).mpr hx
  have hl : r/m ≤ (y-1)/m := Nat.div_le_div_right (show r ≤ y-1 by omega)
  have hc : r/m ≤ cap 32767 ((y-1)/m) ∧ cap 32767 ((y-1)/m) < 32768 := by
    rw [cap_eq]; omega
  rw [←arc_sum ht hB hc.1 hc.2 (through_le _ _ _ _ hm)
    (through_cap _ _ _ (hr.trans hy) hm)]
  exact front_correct hp plain hr hm hy hx up

lemma rev_arc_correct (hp : g.which = 1 ∨ g.which.Prime)
    (ht : table g plain n W) (hB : 32768 ≤ B)
    (hp' : 0 < p) (hr : 0 < r) (hm : 0 < m) (hy : 0 < y)
    (hy' : y < p*p*r) (hx : r < 32768*m) (up : Bool) :
    side up (rev g plain p r y m up)
      ((collection n W B).upto ((r:ℝ)/m) false (bw ((r:ℝ)/m)) -
        (collection n W B).upto ((y:ℝ)/(p*p*m:ℕ)) false (bw ((r:ℝ)/m))) := by
  have hb : (r-1)/m < 32768 := (Nat.div_lt_iff_lt_mul hm).mpr (by omega)
  have ha : (y-1)/(p*p*m) ≤ (r-1)/m := by
    rw [←Nat.div_div_eq_div_mul]
    apply Nat.div_le_div_right
    have h : (y-1)/(p*p) < r :=
      (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [mul_comm];omega)
    omega
  rw [←arc_sum ht hB ha hb (through_lt _ _ _ hy (by positivity)) (through_lt _ _ _ hr hm)]
  exact rev_correct hp plain hp' hr hm hy' hx up

end A379442.Run
end
noncomputable section
namespace A379442.Run
open A379442.Pack A379442.Action A379442.Abel A379442.Numerical Finset
open scoped Classical
variable {n W p r y m a b i B : ℕ} {g : Bucket} {plain : Bool} {j : Job}

def posArc (A : Atoms) (r y m : ℕ) :=
  if r < y then A.upto ((y:ℝ)/m) false (fw ((r:ℝ)/m)) -
    A.upto ((r:ℝ)/m) true (fw ((r:ℝ)/m)) else 0

def negArc (A : Atoms) (p r y m : ℕ) :=
  if y < p*p*r then A.upto ((r:ℝ)/m) false (bw ((r:ℝ)/m)) -
    A.upto ((y:ℝ)/(p*p*m:ℕ)) false (bw ((r:ℝ)/m)) else 0

lemma up_eq (A : Atoms) (hr : 0 < r) (_hm : 0 < m) (y : ℕ) :
    A.upto (upper ((y:ℝ)/r) ((r:ℝ)/m)) (right ((y:ℝ)/r)) (fw ((r:ℝ)/m)) -
    A.upto ((r:ℝ)/m) true (fw ((r:ℝ)/m)) = posArc A r y m := by
  unfold upper right posArc
  have he : (y:ℝ)/r ≤ 1 ↔ y ≤ r := by rw [div_le_one (by positivity)];norm_cast
  rcases le_or_gt y r with h|h
  · rw [max_eq_left (he.mpr h),decide_eq_true (he.mpr h),if_neg h.not_gt,one_mul,sub_self]
  have hx := mt he.mp h.not_ge
  rw [max_eq_right (le_of_not_ge hx),decide_eq_false hx,if_pos h,div_mul_div_cancel₀ (by positivity)]

lemma low_eq (A : Atoms) (hp : 0 < p) (hr : 0 < r) (hm : 0 < m) (y : ℕ) :
    A.upto ((r:ℝ)/m) false (bw ((r:ℝ)/m)) -
      A.upto (endpoint p ((y:ℝ)/r) ((r:ℝ)/m)) false (bw ((r:ℝ)/m)) =
    negArc A p r y m := by
  unfold endpoint negArc
  have he : (y:ℝ)/r/(p:ℝ)^2 < 1 ↔ y < p*p*r := by
    rw [div_lt_one (by positivity),div_lt_iff₀ (by positivity),sq]
    norm_cast
  rcases lt_or_ge y (p*p*r) with h|h
  · rw [min_eq_right (he.mpr h).le,if_pos h]
    have hh : (y:ℝ)/r/(p:ℝ)^2*((r:ℝ)/m) = (y:ℝ)/(p*p*m:ℕ) := by
      push_cast
      field_simp
    rw [hh]
  rw [min_eq_left (le_of_not_gt (mt he.mp h.not_gt)),if_neg h.not_gt,one_mul,sub_self]

lemma line_arcs (hp : 0 < j.p) (hr : 0 < j.r) (hm : 0 < m) (B : ℕ)
    (hr' : j.r ≤ B) (hy : y ≤ B) (n W : ℕ) :
    line j n W y m = posArc (collection n W B) j.r y m -
      negArc (collection n W B) j.p j.r y m := by
  have hh : upper ((y:ℝ)/j.r) ((j.r:ℝ)/m) ≤ B := by
    rw [upper,max_mul_of_nonneg _ _ (by positivity),one_mul,
      div_mul_div_cancel₀ (by positivity),max_le_iff]
    have h : (1:ℝ) ≤ m := by exact_mod_cast hm
    exact ⟨(div_le_self (by positivity) h).trans (by exact_mod_cast hr'),
      (div_le_self (by positivity) h).trans (by exact_mod_cast hy)⟩
  rw [←up_eq _ hr hm,←low_eq _ hp hr hm]
  exact (arcs_eq n W B (by positivity) hh j.p).symm

lemma side_zero (up : Bool) : side up 0 0 := by simp [side,val]
lemma weakFalse {a b : ℕ} (h : b < a) : Nat.ble a b = false := by
  rw [←Bool.not_eq_true,Nat.ble_eq];exact h.not_ge

lemma pos_small (hp : g.which = 1 ∨ g.which.Prime)
    (ht : table g plain n W) (hB : 32768 ≤ B) (hr : 0 < r) (hm : 0 < m)
    (hx : r < 32768*m) (hy : y ≤ 32768*m) (up : Bool) :
    side up (frontSum g plain r y m up) (posArc (collection n W B) r y m) := by
  rw [frontSum,posArc]
  rcases le_or_gt y r with h|h
  · rw [if_neg h.not_gt,Nat.ble_eq_true_of_le h,cond_true]
    exact side_zero _
  have hf := front_arc_correct hp ht hB hr hm h hx up
  have h' : (y:ℝ)/m ≤ 32768 := (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hy)
  rw [min_eq_right h'] at hf
  rw [weakFalse h,cond_false,if_pos h]
  cases plain
  · exact hf
  simp only [cond_true,Nat.mul_eq,weakFalse hx,cond_false,Nat.ble_eq_true_of_le hy,
    Nat.add_eq,add_zero]
  exact hf

lemma neg_small (hp : g.which = 1 ∨ g.which.Prime)
    (ht : table g plain n W) (hB : 32768 ≤ B) (hp' : 0 < p) (hr : 0 < r)
    (hm : 0 < m) (hx : r < 32768*m) (hy : 0 < y) (up : Bool) :
    side up (revSum g plain p r y m up) (negArc (collection n W B) p r y m) := by
  simp only [revSum,negArc,Nat.mul_eq,weakFalse hx,Bool.and_false,cond_false]
  rcases lt_or_ge y (p*p*r) with h|h
  · rw [weakFalse h,cond_false,if_pos h]
    exact rev_arc_correct hp ht hB hp' hr hm hy h hx up
  rw [Nat.ble_eq_true_of_le h,cond_true,if_neg h.not_gt]
  exact side_zero _

def sizeOfJob (j : Job) (y : ℕ) := 32768+j.r+y

lemma exact_small (hp : j.g.which = 1 ∨ j.g.which.Prime) (hw : Squarefree j.g.w)
    (hp' : 0 < j.p) (hr : 0 < j.r) (hy : 0 < y) :
    termSound j y false (line j j.g.which j.g.w y) := by
  intro m u d b hm hd he
  let B := sizeOfJob j y
  obtain ⟨hx,hx'⟩ := he rfl
  have hb : 32768 ≤ B := by unfold B sizeOfJob;omega
  have ht := weighted_table hp hw
  rw [line_arcs hp' hr hm B (by unfold B sizeOfJob;omega) (by unfold B sizeOfJob;omega)]
  exact term_cert hd (pos_small hp ht hb hr hm hx hx' _) (neg_small hp ht hb hp' hr hm hx hy _) u

end A379442.Run
end
noncomputable section
namespace A379442.Run
open A379442.Pack A379442.Action A379442.Abel A379442.Sieve
variable {g : Bucket} {p r y m a b i e : ℕ} {up : Bool} {ρ x z : ℝ}

lemma val_sub_max (a b : ℕ) : val (a-b) = max 0 (val a-val b) := by
  rcases le_or_gt b a with h|h
  · rw [max_eq_right (sub_nonneg.mpr (val_monotone h)),val,Nat.cast_sub h,sub_div];rfl
  rw [Nat.sub_eq_zero_of_le h.le,max_eq_left (sub_nonpos.mpr (val_monotone h.le))]
  simp [val]

lemma pad_bound (hr : enclosed g.rlo g.rhi ρ) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hh : side up i x) (he : |z-ρ*x| ≤ val e) : side up (pad g i e up) z := by
  have h₀ := (abs_le.mp he).1
  have h₁ := (abs_le.mp he).2
  cases up
  · have h := hh.scale_mul g.rlo (by decide : 0 < scale)
    change val (g.rlo*i/scale+0) ≤ val g.rlo*x at h
    rw [Nat.add_zero,mul_comm g.rlo] at h
    change val (i*g.rlo/scale-e) ≤ z
    rw [val_sub_max]
    exact max_le hz (by linarith [mul_le_mul_of_nonneg_right hr.1 hx])
  have h := hh.scale_mul g.rhi (by decide : 0 < scale)
  change val g.rhi*x ≤ val (g.rhi*i/scale+1) at h
  rw [mul_comm g.rhi] at h
  change z ≤ val (i*g.rhi/scale+1+e)
  rw [val_add]
  linarith [mul_le_mul_of_nonneg_right hr.2 hx]

lemma root_ratio (hr : 0 < r) (hm : 0 < m) :
    scale / √((r:ℝ)/m) ≤ (rootHi (1+scale^2*m/r):ℝ) := by
  have hs := scale_pos
  have h₀ := root_bound (1+scale^2*m/r)
  have h₁ := (div_bound (scale^2*m) hr).2
  rw [Nat.cast_mul,Nat.cast_pow] at h₁
  have h₂ : ((scale^2*m/r+1:ℕ):ℝ) ≤ (rootHi (1+scale^2*m/r):ℝ)^2 := by
    rw [add_comm (scale^2*m/r)]
    exact_mod_cast h₀
  have he : ((scale:ℝ)/√((r:ℝ)/m))^2 = (scale:ℝ)^2*m/r := by
    rw [div_pow,Real.sq_sqrt (by positivity),div_div_eq_mul_div]
  exact le_of_sq_le_sq (he.le.trans (h₁.trans h₂)) (by positivity)

def bump (a e m r : ℕ) := 1+a*e*rootHi (1+scale^2*m/r)/(100*scale)

lemma bump_bound (hr : 0 < r) (hm : 0 < m) (a e : ℕ) :
    (a:ℝ)/100*val e / √((r:ℝ)/m) ≤ val (bump a e m r) := by
  let t := rootHi (1+scale^2*m/r)
  have hs := scale_pos
  have hh := (div_bound (a*e*t) (by decide : 0 < 100*scale)).2
  push_cast only [Nat.cast_mul,Nat.cast_ofNat] at hh
  have ht := root_ratio hr hm
  rw [bump,add_comm 1]
  conv_rhs => unfold val
  rw [le_div_iff₀ hs]
  apply le_trans _ hh
  calc
    _ = (a:ℝ)*e*(scale/√((r:ℝ)/m))/(100*scale) := by unfold val;field_simp
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ht (by positivity)) (by positivity)

lemma tail_cost (e : ℕ) : 3*val e/√32768 ≤ val (1+3*e/181) := by
  have hs := scale_pos
  have hu : (181:ℝ) ≤ √32768 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hh := (div_bound (3*e) (by decide : 0 < 181)).2
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat] at hh
  apply le_trans (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (val_nonneg e))
    (by norm_num : (0:ℝ)<181) hu)
  rw [add_comm 1,val,val,le_div_iff₀ hs]
  apply le_trans _ hh
  field_simp
  exact le_rfl

lemma log_side (ha : 0 < a) (up : Bool) : side up (logarithm a up) (Real.log a) := by
  cases up
  · exact (log_bound ha).1
  exact (log_bound ha).2

lemma fwd_integral (hr : 0 < r) (hm : 0 < m) (ha : r ≤ a) (hy : a ≤ y) :
    fr ((r:ℝ)/m) ((y:ℝ)/m) - fr ((r:ℝ)/m) ((a:ℝ)/m) =
      (Real.log y + (r:ℝ)/(2*y:ℕ)) - (Real.log a + (r:ℝ)/(2*a:ℕ)) := by
  have ha' := hr.trans_le ha
  have hy' := ha'.trans_le hy
  rw [fr,fr,Real.log_div (by positivity) (by positivity),Real.log_div (by positivity) (by positivity)]
  push_cast
  field_simp
  ring

lemma fwd_increasing (hr : 0 < r) (ha : r ≤ a) (hy : a ≤ y) :
    Real.log a + (r:ℝ)/(2*a:ℕ) ≤ Real.log y + (r:ℝ)/(2*y:ℕ) := by
  have ha' := hr.trans_le ha
  have hy' := ha'.trans_le hy
  have hh := Real.log_le_sub_one_of_pos (show 0 < (a:ℝ)/y by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at hh
  have hh' : (a:ℝ)/y-1 + (r:ℝ)/(2*a:ℕ) ≤ (r:ℝ)/(2*y:ℕ) := by
    have h₁ : (r:ℝ) ≤ a := by exact_mod_cast ha
    have h₂ : (a:ℝ) ≤ y := by exact_mod_cast hy
    push_cast
    field_simp
    nlinarith [mul_nonneg (by linarith : 0 ≤ 2*(a:ℝ)-r) (sub_nonneg.mpr h₂)]
  linarith

lemma fwd_side (hr : 0 < r) (hm : 0 < m) (ha : r ≤ a) (hy : a ≤ y) (up : Bool) :
    side up ((logarithm y up + frac r (2*y) up) -
      (logarithm a (!up) + frac r (2*a) (!up)))
      (fr ((r:ℝ)/m) ((y:ℝ)/m) - fr ((r:ℝ)/m) ((a:ℝ)/m)) := by
  have ha' := hr.trans_le ha
  have hy' := ha'.trans_le hy
  rw [fwd_integral hr hm ha hy]
  exact ((log_side hy' up).add (side_frac r (by positivity) up)).sub
    ((log_side ha' _).add (side_frac r (by positivity) _)) (fwd_increasing hr ha hy)

end A379442.Run
end
noncomputable section
namespace A379442.Run
open A379442.Pack A379442.Action A379442.Abel A379442.Sieve Finset
open scoped Classical

def accurate (g : Bucket) (n W : ℕ) :=
  enclosed g.rlo g.rhi (rho n) ∧
  envelope n W (rho n) (fun _ ↦ val g.c) ∧
  ∀ B : ℕ, ∀ x : ℝ, 32768 ≤ x → x < B → ∀ i,
    |(collection n W B).discrepancy (rho n) x i| ≤ val g.e * √x

variable {g : Bucket} {n W B p r y m a b i e : ℕ} {j : Job}

lemma arc_nonneg (n W B : ℕ) {a b : ℝ} (ha : a < b) (ia ib : Bool) (f : ℝ → ℝ)
    (hf : ∀ t, a ≤ t → t ≤ b → 0 ≤ f t) :
    0 ≤ (collection n W B).upto b ib f - (collection n W B).upto a ia f := by
  rw [Atoms.upto,Atoms.upto,sub_nonneg]
  apply sum_le_sum
  intro v _
  let A := collection n W B
  by_cases h : A.through a ia v
  · have hb : A.through b ib v := Or.inl (lt_of_le_of_lt
      (h.elim le_of_lt (fun he ↦ he.1.le)) ha)
    rw [if_pos h,if_pos hb]
  rw [if_neg h]
  split
  next he =>
    have hl : a ≤ A.x v := le_of_not_gt (fun h' ↦ h (Or.inl h'))
    exact mul_nonneg (by simp only [collection]; positivity)
      (hf _ hl (he.elim le_of_lt (fun hh ↦ hh.1.le)))
  exact le_rfl

def barF (g : Bucket) (r a y e : ℕ) (up : Bool) :=
  pad g ((logarithm y up + frac r (2*y) up) -
    (logarithm a (!up) + frac r (2*a) (!up))) e up

lemma bar_fwd (ha : accurate g n W) (hr : 0 < r) (hm : 0 < m)
    (hl : r ≤ a) (hy : a < y) (ia up : Bool)
    (he : |(collection n W B).upto ((y:ℝ)/m) false (fw ((r:ℝ)/m)) -
       (collection n W B).upto ((a:ℝ)/m) ia (fw ((r:ℝ)/m)) -
       rho n * (fr ((r:ℝ)/m) ((y:ℝ)/m) - fr ((r:ℝ)/m) ((a:ℝ)/m))| ≤ val e) :
    side up (barF g r a y e up)
      ((collection n W B).upto ((y:ℝ)/m) false (fw ((r:ℝ)/m)) -
       (collection n W B).upto ((a:ℝ)/m) ia (fw ((r:ℝ)/m))) := by
  apply pad_bound ha.1 _ _ (fwd_side hr hm hl hy.le up) he
  · rw [fwd_integral hr hm hl hy.le]
    exact sub_nonneg.mpr (fwd_increasing hr hl hy.le)
  apply arc_nonneg n W B ((div_lt_div_iff_of_pos_right (by positivity : (0:ℝ)< m)).mpr
    (by exact_mod_cast hy))
  intro t ht _
  exact fw_pos (by positivity)
    (le_trans ((div_le_div_iff_of_pos_right (by positivity)).mpr (by exact_mod_cast hl)) ht)

lemma high_full (ha : accurate g n W) (hm : 0 < m) (hx : 32768*m ≤ r)
    (hy : r < y) (hB : y+1 < B) (up : Bool) :
    side up (highF g r y m up) (posArc (collection n W B) r y m) := by
  have hr : 0 < r := lt_of_lt_of_le (by positivity) hx
  have hx' : 32768 ≤ (r:ℝ)/m := (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hx)
  have hy' : (r:ℝ)/m ≤ (y:ℝ)/m :=
    (div_le_div_iff_of_pos_right (by positivity)).mpr (by exact_mod_cast hy.le)
  have hb : (y:ℝ)/m + 1 < B := by
    have hh : (y:ℝ)+1 < B := by exact_mod_cast hB
    have := div_le_self (show 0 ≤ (y:ℝ) by positivity) (show (1:ℝ) ≤ m by exact_mod_cast hm)
    linarith
  have h₁ : cover (collection n W B) (rho n) (val g.e) ((r:ℝ)/m) ((y:ℝ)/m+1) :=
    fun t ht ↦ ha.2.2 B t (hx'.trans ht.1) (ht.2.trans_lt hb)
  have h₂ : cover (collection n W B) (rho n) 0 ((y:ℝ)/m+1) ((y:ℝ)/m) := by
    intro t ht; linarith [ht.1,ht.2]
  have h₃ := fwd_arc (collection n W B) (by positivity : 0 < (r:ℝ)/m) hy'
    (by linarith : (r:ℝ)/m ≤ (y:ℝ)/m+1) (val_nonneg g.e) le_rfl true false h₁ h₂
    (ha.2.2 B _ hx' (by linarith) true)
  have h₄ : (val g.e)/(2*√((r:ℝ)/m)) + val g.e*(4/(3*√((r:ℝ)/m))) +
      0*(2/√((y:ℝ)/m + 1)) ≤ (184:ℝ)/100*val g.e/√((r:ℝ)/m) := by
    rw [zero_mul,add_zero]
    have := val_nonneg g.e
    field_simp
    linarith
  have ht : top r (32768*m) = r := by
    unfold top
    rcases lt_or_eq_of_le hx with h|h
    · rw [weakFalse h,cond_false]
    rw [h];simp
  have hn := weakFalse (show 32768*m-1 < r by omega)
  rw [posArc,if_pos hy]
  simp only [highF,Nat.mul_eq,Nat.add_eq,Nat.sub_eq,divNatEq,ht,hn,cond_false,squared]
  exact bar_fwd ha hr hm le_rfl hy true up (h₃.trans (h₄.trans (bump_bound hr hm 184 g.e)))

lemma high_partial (ha : accurate g n W) (hr : 0 < r) (hm : 0 < m) (hx : r < 32768*m)
    (hy : 32768*m < y) (hB : y+1 < B) (up : Bool) :
    side up (highF g r y m up)
      ((collection n W B).upto ((y:ℝ)/m) false (fw ((r:ℝ)/m)) -
        (collection n W B).upto 32768 false (fw ((r:ℝ)/m))) := by
  have hx' : (r:ℝ)/m ≤ 32768 := (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hx.le)
  have hy' : 32768 ≤ (y:ℝ)/m := (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hy.le)
  have hb : (y:ℝ)/m < B := (div_le_self (by positivity) (by exact_mod_cast hm)).trans_lt
    (by exact_mod_cast (show y < B by omega))
  have h₁ : cover (collection n W B) (rho n) (val g.e) 32768 ((y:ℝ)/m) :=
    fun t ht ↦ ha.2.2 B t ht.1 (ht.2.trans_lt hb)
  have h₂ := (fwd_tail (collection n W B) (by positivity : 0 < (r:ℝ)/m) hx' hy'
    h₁ (val_nonneg g.e) false false).trans (tail_cost _)
  have ht : top r (32768*m) = 32768*m := by rw [top,Nat.ble_eq_true_of_le hx.le,cond_true]
  have hn := Nat.ble_eq_true_of_le (show r ≤ 32768*m-1 by omega)
  have hh : (↑(32768*m:ℕ):ℝ)/m = 32768 := by push_cast;field_simp
  simp only [highF,Nat.mul_eq,Nat.add_eq,Nat.sub_eq,divNatEq,ht,hn,cond_true]
  have h := bar_fwd (B:=B) (e:=1+3*g.e/181) ha hr hm hx.le hy false up (by rwa [hh])
  rwa [hh] at h

end A379442.Run
end
noncomputable section
namespace A379442.Run
open A379442.Pack A379442.Action A379442.Abel A379442.Sieve
variable {g : Bucket} {n W B p r y m a b i e : ℕ} {j : Job}

lemma reverse_integral (hp : 0 < p) (hr : 0 < r) (hm : 0 < m) (y : ℕ) :
    let d := p*p*r
    br ((r:ℝ)/m) ((r:ℝ)/m) - br ((r:ℝ)/m) ((y:ℝ)/(p*p*m:ℕ)) =
    (3/4 + (↑(y*y:ℕ):ℝ)/(4*(d*d):ℕ)) - (y:ℝ)/d := by
  dsimp only [br]
  push_cast
  field_simp
  ring

lemma reverse_nonneg (hd : 0 < a) (hy : y ≤ a) :
    (y:ℝ)/a ≤ 3/4 + (↑(y*y:ℕ):ℝ)/(4*(a*a):ℕ) := by
  have h : (y:ℝ) ≤ a := by exact_mod_cast hy
  push_cast
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 3*(a:ℝ)-y by linarith)]

lemma high_rev (ha : accurate g n W) (hp : 0 < p) (hr : 0 < r) (hm : 0 < m)
    (hy : 0 < y) (hu : y < p*p*r) (hB : r < B) (up : Bool) :
    side up (highG g p r y m up) (negArc (collection n W B) p r y m) := by
  let x := (r:ℝ)/m
  let z := (y:ℝ)/(p*p*m:ℕ)
  let d := p*p*r
  have hd : 0 < d := by unfold d; positivity
  have hx : 0 < x := by unfold x;positivity
  have hz : 0 < z := by unfold z;positivity
  have hzx : z < x := by
    unfold z x
    have hh : (y:ℝ) < p*p*r := by exact_mod_cast hu
    push_cast
    field_simp
    linarith
  have hb : x < B := (div_le_self (by positivity) (by exact_mod_cast hm)).trans_lt
    (by exact_mod_cast hB)
  have h₁ : cover (collection n W B) (rho n) (val g.c) (z/2) x :=
    fun t ht ↦ ha.2.1 B t (by linarith [ht.1]) (ht.2.trans_lt hb)
  have h₂ : cover (collection n W B) (rho n) 0 z (z/2) := by
    intro t ht;linarith [ht.1,ht.2]
  have h₃ := back_arc (collection n W B) hx hz.le hzx.le (by linarith : z/2 ≤ x)
    (by positivity) (val_nonneg g.c) le_rfl false false h₁ h₂ (ha.2.1 B _ hx hb false)
  have h₄ : val g.c/(2*√x) + val g.c*(76/100/√x) + 0*(√(z/2)/x) ≤
      (126:ℝ)/100 * val g.c / √x := by exact le_of_eq (by ring)
  have he := h₃.trans (h₄.trans (bump_bound hr hm 126 g.c))
  have h₅ : side up (3*scale/4) (3/4) := by cases up <;> norm_num [side,val,scale]
  have h₆ := (h₅.add (side_frac (y*y) (by positivity : 0 < 4*(d*d)) up)).sub
    (side_frac y hd _) (reverse_nonneg hd hu.le)
  have h₇ : br x x - br x z = (3/4 + (↑(y*y:ℕ):ℝ)/(4*(d*d):ℕ)) - (y:ℝ)/d :=
    reverse_integral hp hr hm y
  rw [←h₇] at h₆
  have hh : 0 ≤ br x x - br x z := by rw [h₇];exact sub_nonneg.mpr (reverse_nonneg hd hu.le)
  have ha' := arc_nonneg n W B hzx false false (bw x) (fun _ _ hu ↦ bw_pos hx hu)
  rw [negArc,if_pos hu]
  simp only [highG,squared,Nat.mul_eq,Nat.add_eq,divNatEq]
  exact pad_bound ha.1 hh ha' h₆ he

lemma totalF (ha : accurate g n W) (hp : g.which = 1 ∨ g.which.Prime)
    (ht : table g true n W) (hr : 0 < r) (hm : 0 < m)
    (hb : 32768 ≤ B) (hy : y+1 < B) (up : Bool) :
    side up (frontSum g true r y m up) (posArc (collection n W B) r y m) := by
  rcases le_or_gt y r with h|h
  · rw [frontSum,posArc,if_neg h.not_gt,Nat.ble_eq_true_of_le h,cond_true]
    exact side_zero up
  rcases le_or_gt (32768*m) r with hx|hx
  · simp only [frontSum,Nat.mul_eq,weakFalse h,cond_false,cond_true,Nat.ble_eq_true_of_le hx]
    exact high_full ha hm hx h hy up
  rcases le_or_gt y (32768*m) with hm'|hm'
  · exact pos_small hp ht hb hr hm hx hm' up
  have h₁ := front_arc_correct hp ht hb hr hm h hx up
  have h₂ := high_partial ha hr hm hx hm' hy up
  rw [min_eq_left ((le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hm'.le))] at h₁
  simp only [frontSum,Nat.mul_eq,Nat.add_eq,weakFalse h,weakFalse hx,weakFalse hm',
    cond_true,cond_false,posArc,if_pos h]
  convert h₁.add h₂ using 1
  ring

lemma totalG (ha : accurate g n W) (hp : g.which = 1 ∨ g.which.Prime)
    (ht : table g true n W) (hp' : 0 < p) (hr : 0 < r) (hm : 0 < m)
    (hy : 0 < y) (hb : 32768 ≤ B) (hr' : r < B) (up : Bool) :
    side up (revSum g true p r y m up) (negArc (collection n W B) p r y m) := by
  rcases lt_or_ge r (32768*m) with hx|hx
  · exact neg_small hp ht hb hp' hr hm hx hy up
  rcases lt_or_ge y (p*p*r) with hu|hu
  · simp only [revSum,Nat.mul_eq,weakFalse hu,Nat.ble_eq_true_of_le hx,
      Bool.and_true,cond_false,cond_true]
    exact high_rev ha hp' hr hm hy hu hr' up
  simp only [revSum,Nat.mul_eq,Nat.ble_eq_true_of_le hu,cond_true,negArc,if_neg hu.not_gt]
  exact side_zero up

lemma exact_large (ha : accurate j.g (j.g.which*j.g.w) 1)
    (hp : j.g.which = 1 ∨ j.g.which.Prime) (hp' : 0 < j.p) (hr : 0 < j.r) (hy : 0 < y) :
    termSound j y true (line j (j.g.which*j.g.w) 1 y) := by
  intro m u d b hm hd _
  let B := sizeOfJob j y
  have hb : 32768 ≤ B := by unfold B sizeOfJob;omega
  have hr' : j.r < B := by unfold B sizeOfJob;omega
  have hy' : y+1 < B := by unfold B sizeOfJob;omega
  have ht := basic_table hp
  rw [line_arcs hp' hr hm B hr'.le (by omega)]
  exact term_cert hd (totalF ha hp ht hr hm hb hy' _)
    (totalG ha hp ht hp' hr hm hy hb hr' _) u

end A379442.Run
end
noncomputable section
namespace A379442.Run
open A379442.Pack A379442.Action A379442.Abel A379442.Sieve
open scoped Classical
variable {j : Job} {a p r x y m b B : ℕ}

lemma k_mono {t z p u : ℝ} (hu : 0 ≤ u) (ht : t ≤ z) : K p t u ≤ K p z u := by
  unfold K
  apply sub_le_sub
  · split
    next h => rw [if_pos ⟨h.1,h.2.trans_le ht⟩]
    split
    next h =>
      have := h.1
      exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
    exact le_rfl
  split
  next h =>
    rw [if_pos ⟨(div_le_div_of_nonneg_right ht (sq_nonneg p)).trans h.1,h.2⟩]
  split
  next h => exact mul_nonneg hu (by linarith [h.2])
  exact le_rfl

lemma line_one (j : Job) (y : ℕ) :
    line j j.p j.r y 1 = value j.p j.r (K j.p ((y:ℝ)/j.r)) j.r := by simp [line,raw]

lemma line_mono (hr : 0 < j.r) (hy : y ≤ a) :
    line j j.p j.r y 1 ≤ line j j.p j.r a 1 := by
  have hp : (0:ℝ) < j.r := by positivity
  rw [line_one,line_one,value,value]
  apply Summable.tsum_le_tsum _ (item_sum _ _ (kernel_stop _ _) hp)
    (item_sum _ _ (kernel_stop _ _) hp)
  intro v
  unfold item
  split
  next =>
    exact div_le_div_of_nonneg_right
      (k_mono (by positivity) (div_le_div_of_nonneg_right (by exact_mod_cast hy) hp.le))
      (by positivity)
  exact le_rfl

lemma gap_step (hp : j.p.Prime) (hr : 0 < j.r) (hy : 0 < y) (hl : y ≤ a)
    (hb : a < step j y) (hs : val (score j y) ≤ gap j y) :
    0 ≤ gap j a := by
  have hn : 0 ≤ rho j.p := by linarith [(rho_range hp).1]
  have h₁ := div_le_div_of_nonneg_right (line_mono hr hl) hn
  have h₂ := jump y (score j y) hy hl hb
  unfold gap at *
  linarith

lemma stop_geom (hr : 0 < r) (hy : 0 < y) (_hb : 0 < b) (hh : b*b*r ≤ a*a*y) :
    (b:ℝ)*√r ≤ a*√y := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),sq,sq]
  exact_mod_cast hh

lemma stop_bound (hr : 0 < j.r) (hy : 0 < y) (hc : 0 < j.cbar)
    (hd : val j.dlo ≤ rho j.p) (hs : stop j y x = true) :
    j.r ≤ y ∧ 3*(val j.cbar * √j.r)/√y ≤ rho j.p * (val x - (j.r:ℝ)/(2*y)) := by
  simp only [stop,squared,Nat.mul_eq,Nat.sub_eq,Bool.and_eq_true,Nat.ble_eq] at hs
  refine ⟨hs.1,?_⟩
  let b := 3*scale*j.cbar*(2*y)
  have hp : 0 < b := by unfold b scale; positivity
  have he := stop_geom hr hy hp hs.2
  have hu : scale*j.r ≤ x*(2*y) := by
    by_contra! h
    have hh := hs.2
    rw [Nat.sub_eq_zero_of_le h.le,zero_mul,zero_mul,zero_mul] at hh
    exact (show 0 < b*b*j.r from Nat.mul_pos (Nat.mul_pos hp hp) hr).not_ge hh
  have ht := scale_pos
  have hn : (j.r:ℝ)/(2*y) ≤ val x := by
    rw [val,div_le_div_iff₀ (by positivity) ht,mul_comm (j.r:ℝ)]
    exact_mod_cast hu
  apply le_trans _ (mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hn))
  unfold b at he
  rw [Nat.cast_mul _ j.dlo,Nat.cast_sub hu] at he
  push_cast at he
  unfold val
  field_simp
  nlinarith only [he]

lemma neg_decreases (A : Atoms) (hw : ∀ v, 0 ≤ A.w v)
    (hp : 0 < p) (hr : 0 < r) (ha : y ≤ a) :
    negArc A p r a 1 ≤ negArc A p r y 1 := by
  rw [←low_eq A hp hr (by decide : 0 < 1),←low_eq A hp hr (by decide : 0 < 1)]
  apply sub_le_sub_left
  let x := (r:ℝ)/(1:ℕ)
  have hx : 0 < x := by unfold x;positivity
  have h : endpoint p ((y:ℝ)/r) x ≤ endpoint p ((a:ℝ)/r) x :=
    mul_le_mul_of_nonneg_right (min_le_min_left _
      (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
        (by exact_mod_cast ha) (by positivity)) (by positivity))) hx.le
  have he : endpoint p ((a:ℝ)/r) x ≤ x := mul_le_of_le_one_left hx.le (min_le_left _ _)
  rw [Atoms.upto,Atoms.upto]
  apply Finset.sum_le_sum
  intro v _
  simp only [Atoms.through,Bool.false_eq_true,and_false,or_false]
  split
  next h' => rw [if_pos (h'.trans_le h)]
  split
  next h' => exact mul_nonneg (hw v) (bw_pos hx (h'.le.trans he))
  exact le_rfl

lemma late_positive (hp : j.p.Prime) (hr : 0 < j.r) (hy : j.r ≤ y)
    (ha : y < a) (hb : a < B)
    (hc : envelope j.p j.r (rho j.p) (fun _ ↦ val j.cbar * √j.r)) :
    rho j.p * (Real.log a - Real.log y - (j.r:ℝ)/(2*y)) -
      3*(val j.cbar * √j.r)/√y ≤
     posArc (collection j.p j.r B) j.r a 1 - posArc (collection j.p j.r B) j.r y 1 := by
  let A := collection j.p j.r B
  have hr' : 0 < (j.r:ℝ) := by positivity
  have hy' : (j.r:ℝ) ≤ y := by exact_mod_cast hy
  have ha' : (y:ℝ) ≤ a := by exact_mod_cast ha.le
  have hb' : (a:ℝ) < B := by exact_mod_cast hb
  have hh : cover A (rho j.p) (val j.cbar * √j.r) y a := by
    intro t ht i
    exact hc B t ((hr'.trans_le hy').trans_le ht.1) (ht.2.trans_lt hb') i
  let l := decide (y ≤ j.r)
  have hf := (abs_le.mp (fwd_tail A hr' hy' ha' hh
    (mul_nonneg (val_nonneg j.cbar) (by positivity)) l false)).1
  have hn : 0 ≤ rho j.p := by linarith [(rho_range hp).1]
  have h₁ : posArc A j.r y 1 =
      A.upto y l (fw j.r) - A.upto j.r true (fw j.r) := by
    unfold posArc l
    rcases lt_or_eq_of_le hy with hu|hu
    · simp [hu,hu.not_ge]
    simp [hu]
  have h₂ : posArc A j.r a 1 =
      A.upto a false (fw j.r) - A.upto j.r true (fw j.r) := by
    simp [posArc,hy.trans_lt ha]
  rw [h₁,h₂]
  rw [fr,fr] at hf
  linarith [mul_nonneg hn (show 0 ≤ (j.r:ℝ)/(2*a) by positivity)]

end A379442.Run
end
noncomputable section
namespace A379442.Run
open A379442.Pack A379442.Action A379442.Abel A379442.Sieve
open scoped Classical
variable {j : Job} {a y : ℕ}

structure Ready (j : Job) : Prop where
  prime : j.p.Prime
  rad : 0 < j.r
  base : j.g.which = 1 ∨ j.g.which.Prime
  sq : Squarefree j.g.w
  rho_bounds : enclosed j.dlo j.dhi (rho j.p)
  denom : 0 < j.dlo
  seed : accurate j.g (j.g.which*j.g.w) 1
  mask : Wheel j.g.which j.g.w (j.g.which*j.g.w) 1 j.g.ds
  primes : Directions j.p j.g.which j.g.w j.primes j.p j.r
  c_pos : 0 < j.cbar
  c_bound : envelope j.p j.r (rho j.p) (fun _ ↦ val j.cbar * √j.r)

lemma Ready.score (h : Ready j) (hy : 0 < y) (hs : 1 ≤ Run.score j y) :
    val (Run.score j y) ≤ gap j y :=
  score_bound h.prime h.rad hy h.rho_bounds h.denom (check_sum h.rad h.mask h.primes
    (exact_large h.seed h.base h.prime.pos h.rad hy)
    (exact_small h.base h.sq h.prime.pos h.rad hy)) hs

lemma Ready.tail (h : Ready j) (hy : 0 < y) (hs : 1 ≤ Run.score j y)
    (ht : stop j y (Run.score j y) = true) (ha : y ≤ a) : 0 ≤ gap j a := by
  have hn : 0 < rho j.p := by linarith [(rho_range h.prime).1]
  have hh := h.score hy hs
  rcases lt_or_eq_of_le ha with ha|rfl
  swap
  · exact (val_nonneg _).trans hh
  obtain ⟨hr,hstop⟩ := stop_bound h.rad hy h.c_pos h.rho_bounds.1 ht
  let B := a+1
  have hb : a < B := Nat.lt_succ_self _
  let A := collection j.p j.r B
  have hi := late_positive h.prime h.rad hr ha hb h.c_bound
  have hw := neg_decreases A (fun v ↦ by simp only [A,collection];positivity)
    h.prime.pos h.rad ha.le
  have h₀ : rho j.p * (Real.log a - Real.log y - val (Run.score j y)) ≤
      line j j.p j.r a 1 - line j j.p j.r y 1 := by
    have h₁ := (hr.trans ha.le).trans hb.le
    rw [line_arcs h.prime.pos h.rad (by decide : 0 < 1) B h₁ hb.le,
      line_arcs h.prime.pos h.rad (by decide : 0 < 1) B h₁ (ha.le.trans hb.le)]
    unfold A at hw
    linarith
  have h₁ := (le_div_iff₀' hn).mpr h₀
  rw [sub_div] at h₁
  unfold gap at hh ⊢
  linarith

theorem verify_interval {hi fuel : ℕ} (h : Ready j) (hc : chain j hi fuel y = true) :
    ∀ a, y ≤ a → a < hi → 0 ≤ gap j a := by
  refine chain_sound (ok := fun a ↦ 0 ≤ gap j a) ?_ ?_ hc
  · intro y hy _ hs a h₁ h₂
    exact gap_step h.prime h.rad hy h₁ h₂ (h.score hy hs)
  intro y hy _ hs ht a ha
  exact h.tail hy hs ht ha

end A379442.Run
end
namespace A379442.Run
open A379442.Pack A379442.Action A379442.Sieve

/-- Pass through one period. At the i-th step compare the counts immediately before
    and immediately after i against the same linear main term i*phi/n. -/
def period (n phi d : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × Bool
  | 0, x, c, j =>
    let a := Nat.add x 1
    let m := Nat.add c (cond (Nat.beq (Nat.gcd a n) 1) 1 0)
    let y := Nat.mul a phi
    cond (Nat.beq j 0) (c,true)
      (m,Bool.and (Nat.beq j 1) (Bool.and (Nat.ble y (Nat.add (Nat.mul c n) d))
        (Nat.ble (Nat.mul m n) (Nat.add y d))))
  | k+1, x, c, j =>
    let t := Nat.div j 2
    let u := period n phi d k x c t
    let v := period n phi d k (Nat.add x t) u.1 (Nat.sub j t)
    (v.1,Bool.and u.2 v.2)

def periodicOK (n phi d : ℕ) :=
  let t := period n phi d (Nat.add (Nat.log2 n) 1) 0 0 n
  Bool.and t.2 (Nat.beq t.1 phi)

end A379442.Run
noncomputable section
namespace A379442.Run
open A379442.Pack A379442.Action A379442.Sieve Finset
variable {n phi d k x c j : ℕ}

def tot (n x : ℕ) := #(cp n x)
lemma tot_zero (n : ℕ) : tot n 0 = 0 := by simp [tot,cp]
lemma tot_succ (n x : ℕ) :
    tot n (x+1) = Nat.add (tot n x) (cond (Nat.beq (Nat.gcd (x+1) n) 1) 1 0) := by
  have h : Icc 1 (x+1) = insert (x+1) (Icc 1 x) := by
    ext i
    simp only [mem_Icc,mem_insert]
    omega
  unfold tot cp
  rw [Nat.floor_natCast,Nat.floor_natCast,h,filter_insert]
  by_cases hc : (x+1).Coprime n
  · have ht : Nat.beq (Nat.gcd (x+1) n) 1 = true := by rw [Nat.beq_eq];exact hc
    rw [if_pos hc,card_insert_of_notMem (by simp),ht,cond_true,Nat.add_eq]
  have hm : Nat.beq (Nat.gcd (x+1) n) 1 = false := by
    rw [← Bool.not_eq_true,Nat.beq_eq];exact hc
  rw [if_neg hc,hm,cond_false,Nat.add_eq,Nat.add_zero]

def atStep (n phi d x : ℕ) :=
  (x+1)*phi ≤ tot n x*n+d ∧ tot n (x+1)*n ≤ (x+1)*phi+d

lemma period_sound (hc : c = tot n x) (h : (period n phi d k x c j).2 = true) :
    (period n phi d k x c j).1 = tot n (x+j) ∧ ∀ i, x ≤ i → i < x+j → atStep n phi d i := by
  induction k generalizing x c j with
  | zero =>
    subst c
    by_cases hj : j = 0
    · simp [hj,period];intro;omega
    have hn : Nat.beq j 0 = false := by rw [←Bool.not_eq_true,Nat.beq_eq];exact hj
    simp only [period,hn,cond_false,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,Nat.mul_eq,Nat.add_eq] at h
    obtain ⟨rfl,ha,hb⟩ := h
    constructor
    · rw [period,hn,cond_false,tot_succ]
    intro i hi hi'
    obtain rfl : i = x := by omega
    exact ⟨ha,by rw [tot_succ];exact hb⟩
  | succ k ih =>
    let t := j/2
    let u := period n phi d k x c t
    rw [period,Bool.and_eq_true] at h
    obtain ⟨h₁,h₂⟩ := ih hc h.1
    obtain ⟨h₃,h₄⟩ := ih h₁ h.2
    have he : x+t+(j-t) = x+j := by unfold t;omega
    change _ = tot n (x+t+(j-t)) at h₃
    rw [he] at h₃
    constructor
    · exact h₃
    intro i hi hi'
    by_cases hb : i < x+t
    · exact h₂ i hi hb
    apply h₄ i (le_of_not_gt hb)
    exact show i < x+t+(j-t) by rwa [he]

lemma period_valid (h : periodicOK n phi d = true) :
    n.totient = phi ∧ ∀ k, k < n → tot n k * n ≤ k*phi+d ∧ (k+1)*phi ≤ tot n k*n+d := by
  rw [periodicOK,Bool.and_eq_true,Nat.beq_eq] at h
  obtain ⟨ha,hb⟩ := period_sound (tot_zero n).symm h.1
  rw [Nat.zero_add,tot,cp_whole] at ha
  refine ⟨ha.symm.trans h.2,?_⟩
  intro i hi
  rw [Nat.zero_add] at hb
  refine ⟨?_,(hb i (Nat.zero_le _) hi).1⟩
  cases i with
  | zero => simp [tot_zero]
  | succ k => exact (hb k (Nat.zero_le _) (Nat.lt_of_succ_lt hi)).2

lemma period_cert (hn : 0 < n) (h : periodicOK n phi d = true) :
    ∀ k : ℕ, k < n → (#(cp n k) : ℝ) ≤ delta n * k + (d:ℝ)/n ∧
                     delta n * (k+1:ℝ) ≤ #(cp n k) + (d:ℝ)/n := by
  obtain ⟨ha,hb⟩ := period_valid h
  intro k hk
  obtain ⟨h₁,h₂⟩ := hb k hk
  rw [delta,ha]
  constructor
  · field_simp
    have hh : (tot n k:ℝ)*n ≤ k*(phi:ℝ)+d := by exact_mod_cast h₁
    unfold tot at hh
    linarith
  field_simp
  have hh : (k+1:ℝ)*phi ≤ (tot n k:ℝ)*n+d := by exact_mod_cast h₂
  unfold tot at hh
  linarith

end A379442.Run
end
noncomputable section
namespace A379442.Run
open A379442.Pack A379442.Action A379442.Sieve A379442.Abel
open Filter Set Topology
open scoped Classical
variable {n phi d B e : ℕ} {x : ℝ}

lemma strict_count (A : Atoms) (r : ℝ) {x : ℝ} :
    Tendsto (fun y ↦ A.discrepancy r y true) (𝓝[<] x) (𝓝 (A.discrepancy r x false)) := by
  have h : ∀ᶠ y in 𝓝[<] x, ∀ v ∈ A.S, A.through y true v ↔ A.through x false v := by
    rw [eventually_all_finset]
    intro v _
    rcases lt_or_ge (A.x v) x with hv|hv
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hv)] with y hy
      exact iff_of_true (Or.inl hy) (Or.inl hv)
    filter_upwards [self_mem_nhdsWithin] with y hy
    have he : y < A.x v := lt_of_lt_of_le hy hv
    simp [Atoms.through,hv.not_gt,he.not_gt,he.ne']
  change Tendsto _ _ (𝓝 ((∑ v ∈ A.S, if A.through x false v then A.w v else 0) - r*x))
  refine (tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds))).congr' ?_
  filter_upwards [h] with y hy
  unfold Atoms.discrepancy
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [hy i hi]

lemma either_bound (hn : 0 < n) (h : periodicOK n phi d = true)
    (hx : 0 < x) (hb : x < B) (i : Bool) :
    |(collection n 1 B).discrepancy (rho n) x i| ≤
    ((d:ℝ)/n*delta n+(delta n)^2)*√x + ((d:ℝ)/n)^2 + 2*delta n*((d:ℝ)/n) := by
  cases i
  · let f := fun y : ℝ ↦ ((d:ℝ)/n*delta n+(delta n)^2)*√y + ((d:ℝ)/n)^2 + 2*delta n*((d:ℝ)/n)
    have hf : Continuous f := by unfold f; fun_prop
    refine le_of_tendsto_of_tendsto (strict_count (collection n 1 B) (rho n)).abs
      (hf.continuousAt.continuousWithinAt (s := Iio x)) ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx),self_mem_nhdsWithin] with y hy hu
    change 0 < y at hy
    have hh : y < B := lt_trans hu hb
    rw [exact_discrepancy n hy hh]
    exact wheel_error hn (period_cert hn h) hy
  rw [exact_discrepancy n hx hb]
  exact wheel_error hn (period_cert hn h) hx

def highOK (n phi d e : ℕ) :=
  Nat.ble ((181*(d*phi+phi*phi)+d*d+2*phi*d)*scale) (e*(181*n*n))

lemma high_cert (hn : 0 < n) (h : periodicOK n phi d = true) (ht : highOK n phi d e = true)
    (hx : 32768 ≤ x) (hb : x < B) (i : Bool) :
    |(collection n 1 B).discrepancy (rho n) x i| ≤ val e * √x := by
  have hh : 181 ≤ √x := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  apply (either_bound hn h (by linarith : 0 < x) hb i).trans
  rw [delta,(period_valid h).1]
  have hc : ((d:ℝ)/n*(phi/n)+((phi:ℝ)/n)^2) +
      (((d:ℝ)/n)^2+2*((phi:ℝ)/n)*((d:ℝ)/n))/181 ≤ val e := by
    rw [highOK,Nat.ble_eq] at ht
    have hm : (181*((d:ℝ)*phi+phi*phi)+d*d+2*phi*d)*scale ≤ e*(181*(n:ℝ)*n) := by
      exact_mod_cast ht
    have hs := scale_pos
    unfold val
    field_simp
    linarith
  apply le_trans _ (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg x))
  nlinarith only [mul_le_mul_of_nonneg_left hh
    (show 0 ≤ ((d:ℝ)/n)^2+2*((phi:ℝ)/n)*((d:ℝ)/n) by positivity)]

end A379442.Run
end
namespace A379442.Run
open A379442.Pack
def scan (j : Job) (hi : ℕ) : ℕ → ℕ → Bool
 | 0, _ => false
 | _+1, 0 => false
 | k+1, t+1 =>
   let y := Nat.add t 1
   let x := score j y
   let z := Nat.add (Nat.add y 1) (Nat.div (Nat.mul y (cap scale x)) scale)
   Bool.or (Bool.and (Nat.ble 1 hi) (Nat.ble hi y))
     (Bool.and (Nat.ble 1 x) (Bool.or (stop j y x) (scan j hi k z)))
end A379442.Run

noncomputable section
namespace A379442.Run
open A379442.Pack A379442.Action A379442.Sieve A379442.Abel A379442.Numerical Finset
open scoped Classical
variable {p n W B a b y hi l : ℕ} {j : Job} {x : ℝ}

lemma scan_sound (h : Ready j) (hc : scan j hi l y = true) (hy : y ≤ a)
    (ha : 0 < hi → a < hi) : 0 ≤ gap j a := by
  induction l generalizing y with
  | zero => contradiction
  | succ k ih =>
    cases y with
    | zero => contradiction
    | succ t =>
      have h₀ : 0 < t+1 := Nat.succ_pos _
      have hx : Bool.and (Nat.ble 1 hi) (Nat.ble hi (Nat.add t 1)) = false := by
        rw [← Bool.not_eq_true,Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq]
        exact fun he ↦ (ha he.1).not_ge (he.2.trans hy)
      rw [scan,hx,Bool.false_or,Bool.and_eq_true,Nat.ble_eq,Bool.or_eq_true] at hc
      rcases lt_or_ge a (step j (t+1)) with hu|hu
      · exact gap_step h.prime h.rad h₀ hy hu (h.score h₀ hc.1)
      rcases hc.2 with ht|ht
      · exact h.tail h₀ hc.1 ht hy
      exact ih ht hu

lemma clean_scan (h : Ready j) (he : Numerical.regular j.p j.r)
    (hb : j.bonus ≤ j.debt) (hc : scan j hi l y = true) (hy : y ≤ a)
    (ha : 0 < hi → a < hi) (hp : 0 < a) (A v : ℕ) :
    row j.p j.r A v a := by
  have hh := scan_sound h hc hy ha
  have hn : 0 < rho j.p := by linarith [(rho_range h.prime).1]
  have h₀ := h.prime.pos
  have h₁ := h.rad
  have hd : allow j ≤ 0 := sub_nonpos.mpr (val_monotone hb)
  rw [gap,line_one,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)] at hh
  apply row_bound h.prime h.rad he hp
  rw [Real.log_div (by positivity) (by positivity),←le_div_iff₀' hn]
  linarith

lemma count_true (n W : ℕ) (c : ℝ) (hx : 0 < x) (hb : x < B) (i : Bool) :
    (collection n W B).discrepancy c x i = error n W (countF i) c x * x := by
  rw [← count_discrepancy i n W c hx (B:=2*B) (by push_cast;linarith)]
  simp only [Atoms.discrepancy,collection,Atoms.through]
  congr 1
  apply sum_subset
  · exact filter_subset_filter _ (range_mono (by omega))
  intro v hv hv'
  have hs : Squarefree v := (mem_filter.mp hv).2.1
  have him : B ≤ v :=
    le_of_not_gt (fun h ↦ hv' (mem_filter.mpr ⟨mem_range.mpr h,(mem_filter.mp hv).2⟩))
  have he : x < (v:ℝ) * Nat.gcd W v := by
    apply hb.trans_le
    exact_mod_cast him.trans (Nat.le_mul_of_pos_right _ (Nat.gcd_pos_of_pos_right W
      (Nat.pos_of_ne_zero hs.ne_zero)))
  simp [he.ne',he.not_gt]

lemma count_iff (n W : ℕ) (c : ℝ) (E : ℝ → ℝ) :
    envelope n W c E ↔ ∀ i, bound n W (countF i) c E := by
  constructor
  · intro h i t ht
    obtain ⟨B,hB⟩ := exists_nat_gt t
    have hh := h B t ht hB i
    rw [count_true _ _ _ ht hB,abs_mul,abs_of_pos ht] at hh
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos_of_pos ht)
    rw [mul_right_comm,Real.mul_self_sqrt ht.le,mul_comm t]
    exact hh
  intro h B t ht hB i
  rw [count_true _ _ _ ht hB,abs_mul,abs_of_pos ht]
  have hh := mul_le_mul_of_nonneg_right (h i t ht) (Real.sqrt_nonneg t)
  rwa [mul_right_comm,Real.mul_self_sqrt ht.le,mul_comm t] at hh

lemma rho_basel : enclosed 607927099000000 607927105000000 (rho 1) := by
  rw [rho_one]
  have ha : (3.14159265358979323846:ℝ)^2 ≤ Real.pi^2 :=
    pow_le_pow_left₀ (by norm_num) Real.pi_gt_d20.le 2
  have hb : Real.pi^2 ≤ (3.14159265358979323847:ℝ)^2 :=
    pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d20.le 2
  rw [enclosed,val,val,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  norm_num [scale] at ha hb ⊢
  constructor <;> linarith

end A379442.Run
end
namespace A379442.Pack
open Finset
variable {w n i : ℕ} {f g : ℕ → ℕ}

def lanesLE (w n x y : ℕ) :=
  let m := slab w n (pow2 96)
  Nat.beq (Nat.land (Nat.sub (Nat.add m y) x) m) m

lemma lanesLE_sound (hw : 97 ≤ w) (hf : low f (2^96) n) (hg : low g (2^96) n)
    (h : lanesLE w n (seq (2^w) n f) (seq (2^w) n g) = true) :
    ∀ i < n, f i ≤ g i := by
  have hp : 0 < w := by omega
  have hb := Nat.one_lt_two_pow hp.ne'
  have hu : (2:ℕ)^97 ≤ 2^w := Nat.pow_le_pow_right (by decide) hw
  let F := fun i ↦ 2^96 + g i - f i
  let m := slab w n (pow2 96)
  change Nat.beq (((m + seq (2^w) n g) - seq (2^w) n f) &&& m) m = true at h
  have hl : ∀ i < n, f i ≤ 2^96 + g i := fun i hi ↦ by have := hf i hi;omega
  have hf' : low F (2^w) n := by intro i hi;unfold F;have := hg i hi;omega
  have hm : low (fun _ ↦ (2:ℕ)^96) (2^w) n := fun _ _ ↦ by dsimp only;omega
  unfold m at h
  rw [Nat.beq_eq,pow2_eq,slab_eq hp,seq_add_eq,seq_sub_eq hl] at h
  intro i hi
  have ha := congrArg (digit (2^w) i) h
  rw [digit_and,digit_of_low hb hf' hi,digit_of_low hb hm hi] at ha
  have he := congrArg (fun x : ℕ ↦ x.testBit 96) ha
  change ((F i &&& 2^96 : ℕ).testBit 96) = ((2^96:ℕ).testBit 96) at he
  rw [Nat.testBit_and,show ((2^96:ℕ).testBit 96) = true by decide,
    Bool.and_true,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq] at he
  by_contra! h
  have hx : F i < 2^96 := by unfold F;omega
  rw [Nat.div_eq_of_lt hx] at he
  contradiction

lemma slab_one (hw : 0 < w) (n : ℕ) : slab w n 1 = ones (2^w) n := by
  simp [slab_eq hw,ones,seq]

def labels (w n : ℕ) :=
  let u := slab w n 1
  slice (Nat.mul u u) 0 (Nat.mul w n)

lemma labels_eq (hw : 0 < w) (hn : n < 2^w) :
    labels w n = seq (2^w) n (fun i ↦ i+1) := by
  have hb := Nat.one_lt_two_pow hw.ne'
  have hh : slab w n 1 = seq (2^w) n (fun _ ↦ 1) := slab_eq hw n 1
  have h₁ : low (fun i ↦ i+1) (2^w) n := fun _ h ↦ Nat.lt_of_le_of_lt h hn
  have h₂ : (pref (fun _ ↦ 1)) = (fun i ↦ i+1) := by ext; simp [pref]
  change slice (slab w n 1 * slab w n 1) 0 (w*n) = _
  nth_rw 2 [slab_one hw]
  rw [hh,seq_pref,h₂,slice_eq,pow_zero,Nat.div_one,pow_mul,Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (seq_low hb h₁)]

def countPack (p W : ℕ) (b : Bool) :=
  Nat.land (Fast.pack p W 15 b) (slab 192 32768 (mask 23))

lemma countPack_eq (p W : ℕ) (hp : p = 1 ∨ p.Prime) (b : Bool) :
    countPack p W b = seq (2^192) 32768 (pref (mAt 32768 p W b)) := by
  rw [countPack,Fast.bands,Fast.first_lane _ _ _ _ (by decide) (by decide),seq,seq]
  apply sum_congr rfl
  intro i hi
  have h := (exact_table hp (by decide : (15:ℕ) ≤ 15) (show i < 2^15 from mem_range.mp hi) b W).1
  rw [count,data,Fast.fetch_eq,slice_slice _ _ _ _ _ (by decide),Nat.zero_add] at h
  rw [h,show (2:ℕ)^15 = 32768 by decide]

end A379442.Pack
namespace A379442.Pack
open Finset
variable {w n p W lo hi : ℕ} {f g : ℕ → ℕ}

def last (f : ℕ → ℕ) (i : ℕ) := if i = 0 then 0 else f (i-1)

def lag (w n x : ℕ) := slice (Nat.shiftLeft x w) 0 (Nat.mul w n)

lemma lag_eq (hw : 0 < w) (hf : low f (2^w) n) :
    lag w n (seq (2^w) n f) = seq (2^w) n (last f) := by
  have hb := Nat.one_lt_two_pow hw.ne'
  have he : seq (2^w) (n+1) (last f) = seq (2^w) n f * (2^w) := by
    rw [seq,seq,sum_range_succ',sum_mul]
    simp [last,pow_succ,mul_assoc]
  have hl : low (last f) (2^w) n := by
    intro i hi
    cases i with
    | zero => simp [last]
    | succ i => simpa [last] using hf i (by omega)
  change slice (seq (2^w) n f <<< w) 0 (w*n) = _
  rw [slice_eq,pow_zero,Nat.div_one,Nat.shiftLeft_eq,←he,pow_mul,seq_succ,
    Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (seq_low hb hl)]

def compare (w n lo hi err counts : ℕ) :=
  let z := labels w n
  let i := Nat.sub z (slab w n 1)
  let c := Nat.mul scale counts
  Bool.and (lanesLE w n c (Nat.add err (Nat.mul lo i)))
    (Bool.and (lanesLE w n (Nat.mul hi z) (Nat.add err c))
      (lanesLE w n (Nat.mul hi i) (Nat.add err (lag w n c))))

def boundedAt (lo hi : ℕ) (f e : ℕ → ℕ) (i : ℕ) :=
  scale*f i ≤ e i + lo*i ∧ hi*(i+1) ≤ e i + scale*f i ∧
    hi*i ≤ e i + last (fun j ↦ scale*f j) i

lemma compare_sound (hw : 97 ≤ w) (hn : n ≤ 32768) (hl : lo ≤ scale) (hh : hi ≤ scale)
    (hf : low f (2^23) n) (hg : low g (2^90) n)
    (hc : compare w n lo hi (seq (2^w) n g) (seq (2^w) n f) = true) :
    ∀ i < n, boundedAt lo hi f g i := by
  have hp : 0 < w := by omega
  have hu : (2:ℕ)^97 ≤ 2^w := Nat.pow_le_pow_right (by decide) hw
  have ht : n < 2^w := by omega
  let F := fun i ↦ scale * f i
  have hl₀ : low F (2^90) n := by intro i hi;unfold F scale;have := hf i hi;omega
  have hl₁ : low (last F) (2^90) n := by
    intro i hi
    unfold last
    split
    · decide
    exact hl₀ _ (by omega)
  have hi₀ : low (fun i ↦ lo*i) (2^90) n := by
    intro i hi
    exact (Nat.mul_le_mul hl (hi.le.trans hn)).trans_lt (by decide)
  have hi₁ : low (fun i ↦ hi*i) (2^90) n := by
    intro i hj
    exact (Nat.mul_le_mul hh (hj.le.trans hn)).trans_lt (by decide)
  have hi₂ : low (fun i ↦ hi*(i+1)) (2^90) n := by
    intro i hj
    exact (Nat.mul_le_mul hh (Nat.le_trans hj hn)).trans_lt (by decide)
  have hpair : ∀ {u}, low u (2^90) n → low (fun i ↦ g i + u i) (2^96) n :=
    fun {u} hu i hi ↦ by dsimp only; have := hg i hi;have := hu i hi;omega
  have hsingle : ∀ {u}, low u (2^90) n → low u (2^96) n :=
    fun {u} hu i hi ↦ by have := hu i hi;omega
  have ht₁ : ∀ i < n, 1 ≤ i+1 := fun _ _ ↦ by omega
  have ht₂ : low (fun i ↦ scale * f i) (2^w) n := fun i hi ↦ (hl₀ i hi).trans_le ((by decide : (2:ℕ)^90 ≤ 2^97).trans hu)
  simp only [compare,labels_eq hp ht,slab_eq hp,Nat.add_eq,Nat.sub_eq,Nat.mul_eq,
    seq_sub_eq ht₁,Nat.add_sub_cancel,seq_mul_eq,lag_eq hp ht₂,seq_add_eq,Bool.and_eq_true] at hc
  intro i hi
  exact ⟨lanesLE_sound hw (hsingle hl₀) (hpair hi₀) hc.1 i hi,
    lanesLE_sound hw (hsingle hi₂) (hpair hl₀) hc.2.1 i hi,
    lanesLE_sound hw (hsingle hi₁) (hpair hl₁) hc.2.2 i hi⟩

def measure (p W lo hi err : ℕ) (plain : Bool) :=
  compare 192 32768 lo hi err (countPack p W plain)

lemma measure_sound (plain : Bool) (hp : p = 1 ∨ p.Prime) (hl : lo ≤ scale) (hh : hi ≤ scale)
    (hg : low g (2^90) 32768)
    (hc : measure p W lo hi (seq (2^192) 32768 g) plain = true) :
    ∀ i < 32768, boundedAt lo hi (pref (mAt 32768 p W plain)) g i := by
  rw [measure,countPack_eq _ _ hp] at hc
  have hm : regular 32768 (mAt 32768 p W plain) := by
    cases plain
    · exact mass_regular hp le_rfl
    exact basic_regular hp _ _
  exact compare_sound (by decide) le_rfl hl hh (fun _ hi ↦ (field_bounds hm le_rfl hi).1) hg hc

end A379442.Pack
noncomputable section
namespace A379442.Run
open A379442.Pack A379442.Action A379442.Sieve A379442.Abel A379442.Numerical Finset
open scoped Classical
variable {B n W k lo hi : ℕ} {p : Bool} {x r : ℝ}
  {g : Bucket} {err : ℕ → ℕ}

lemma cnt_eq (ht : table g p n W) (hB : 32768 ≤ B)
    (hk : k < 32768) (i : Bool)
    (hx : ∀ v, (collection n W B).through x i v ↔ label W v ≤ k) :
    (collection n W B).discrepancy r x i = (pref (massOf g p) k : ℝ) - r*x := by
  rw [Atoms.discrepancy,pref,Nat.cast_sum]
  congr 1
  symm
  calc
    _ = ∑ a ∈ range (k+1), ∑ v ∈ (collection n W B).S,
        if label W v = a then (Nat.gcd W v:ℝ) else 0 := by
      exact sum_congr rfl (fun a ha ↦ ht B hB a ((mem_range.mp ha).trans_le hk))
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro v hv
      rw [if_congr (hx v) rfl rfl]
      simp [collection]

lemma val_mass (a : ℕ) : val (scale*a) = a := by
  have := scale_pos
  rw [val,Nat.cast_mul,mul_comm,mul_div_cancel_right₀ _ this.ne']

lemma slot_cast (hr : enclosed lo hi r)
    (hf : boundedAt lo hi (pref (massOf g p)) err k) (hk : 0 < k) :
    let f := pref (massOf g p)
    (f k:ℝ) ≤ val (err k) + k*r ∧
    (k+1:ℝ)*r ≤ val (err k) + f k ∧
    (k:ℝ)*r ≤ val (err k) + f (k-1) := by
  obtain ⟨ha,hb,hc⟩ := hf
  have h₀ := val_monotone ha
  have h₁ := val_monotone hb
  have h₂ := val_monotone hc
  rw [val_mass,val_add,mul_comm lo,val_mul] at h₀
  rw [val_add,val_mass,mul_comm hi,val_mul,Nat.cast_add,Nat.cast_one] at h₁
  rw [val_add,Pack.last,if_neg hk.ne',val_mass,mul_comm hi,val_mul] at h₂
  exact ⟨h₀.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hr.1 (by positivity))),
    (mul_le_mul_of_nonneg_left hr.2 (by positivity)).trans h₁,
    (mul_le_mul_of_nonneg_left hr.2 (by positivity)).trans h₂⟩

lemma slot_real (ht : table g p n W) (hr : enclosed lo hi r)
    (hf : boundedAt lo hi (pref (massOf g p)) err k)
    (hk : 0 < k) (hu : k < 32768) (hl : (k:ℝ) ≤ x) (ha : x < k+1)
    (hb : x < B) (i : Bool) :
    |(collection n W B).discrepancy r x i| ≤ val (err k) := by
  have hx : 0 < x := lt_of_lt_of_le (by positivity) hl
  have hz : 0 ≤ r := (val_nonneg _).trans hr.1
  obtain ⟨h₀,h₁,h₂⟩ := slot_cast hr hf hk
  let L := B+32768
  have hL : 32768 ≤ L := by unfold L;omega
  rw [count_true _ _ _ hx hb,← count_true _ _ _ hx (show x < (L:ℝ) from
    hb.trans_le (by exact_mod_cast (show B ≤ L by unfold L;omega)))]
  rw [abs_le]
  have hv : (pref (massOf g p) (k-1):ℝ) ≤ pref (massOf g p) k := by
    have hm : range (k-1+1) ⊆ range (k+1) := range_mono (by omega)
    apply Nat.cast_le.mpr; exact sum_le_sum_of_subset_of_nonneg hm (fun _ _ _ ↦ by omega)
  by_cases he : x = k ∧ i=false
  · obtain ⟨rfl,rfl⟩ := he
    have hm : ∀ v, (collection n W L).through k false v ↔ label W v ≤ k-1 := by
      intro v
      simpa using through_lt n W L hk (by decide : 0 < 1) v
    rw [cnt_eq ht hL (show k-1 < 32768 by omega) false hm]
    constructor <;> linarith
  have hm : ∀ v, (collection n W L).through x i v ↔ label W v ≤ k := by
    intro v
    rw [Atoms.through,atom_label]
    constructor
    · intro hh
      have hu : (label W v:ℝ) < k+1 :=
        lt_of_le_of_lt (hh.elim le_of_lt (fun h ↦ h.1.le)) ha
      exact Nat.le_of_lt_succ (by exact_mod_cast hu)
    intro hh
    have hs : (label W v:ℝ) ≤ k := by exact_mod_cast hh
    rcases lt_or_eq_of_le (hs.trans hl) with h|h
    · exact Or.inl h
    have heq : x=k := by linarith
    exact Or.inr ⟨h,by cases i; exact (he ⟨heq,rfl⟩).elim; rfl⟩
  rw [cnt_eq ht hL hu i hm]
  constructor <;> linarith [mul_le_mul_of_nonneg_left hl hz,mul_le_mul_of_nonneg_left ha.le hz]

end A379442.Run
end
noncomputable section
namespace A379442.Run
open A379442.Pack A379442.Action A379442.Sieve A379442.Numerical
variable {p q U a b i j : ℕ} {x z : ℝ}

lemma down_low (hx : 0 < x) (hxz : x ≤ z) (hz : z ≤ 1) :
    model 2 z ≤ model 2 x := by
  have hz' := hx.trans_le hxz
  have hh := Real.log_le_sub_one_of_pos (show 0 < x/z by positivity)
  rw [Real.log_div hx.ne' hz'.ne'] at hh
  have hu : x/z-1 ≤ x-z := by
    rw [sub_le_iff_le_add,div_le_iff₀ hz']
    nlinarith [mul_nonneg (sub_nonneg.mpr hxz) (sub_nonneg.mpr hz)]
  have hab : ∀ y, y ≤ (1:ℝ) →
      model 2 y = Real.log 2 - Real.log y - 3/4 + y/4 - y^2/64 := by
    intro y hy
    rcases hy.eq_or_lt with rfl|ht
    · norm_num [model];ring
    norm_num [model,ht]
  rw [hab z hz,hab x (hxz.trans hz)]
  nlinarith

lemma mid_eq (hx : 1 ≤ x) (hz : x ≤ 4) :
    model 2 x = Real.log 2 - 5/4 + 1/(2*x) + x/4 - x^2/64 := by
  norm_num [model,hx.not_gt,hz]

lemma down_mid (hx : 1 ≤ x) (hxz : x ≤ z) (hz : z ≤ 3/2) :
    model 2 z ≤ model 2 x := by
  have hx' : 0 < x := by linarith
  have hz' := hx'.trans_le hxz
  have hh : x*z*(16-x-z) ≤ 32 := by
    have ha : x*z ≤ 9/4 := by nlinarith
    have hb : 16-x-z ≤ 14 := by linarith
    linarith [mul_le_mul ha hb (by linarith) (by norm_num)]
  rw [mid_eq (hx.trans hxz) (by linarith),mid_eq hx (by linarith)]
  field_simp
  linarith [mul_nonneg (sub_nonneg.mpr hxz) (sub_nonneg.mpr hh)]

lemma up_mid (hx : 2 ≤ x) (hxz : x ≤ z) (hz : z ≤ 4) :
    model 2 x ≤ model 2 z := by
  have hx' : 0 < x := by linarith
  have hz' := hx'.trans_le hxz
  have hh : 32 ≤ x*z*(16-x-z) := by
    have ha : 4 ≤ x*z := by nlinarith
    have hb : 8 ≤ 16-x-z := by linarith
    linarith [mul_le_mul ha hb (by norm_num) (by positivity)]
  rw [mid_eq (x:=x) (by linarith) (by linarith),mid_eq (by linarith) hz]
  field_simp
  linarith [mul_nonneg (sub_nonneg.mpr hxz) (sub_nonneg.mpr hh)]

lemma left_monotone (hx : 0 < x) (hxz : x ≤ z) (hz : z ≤ 3/2) :
    model 2 z ≤ model 2 x := by
  rcases le_total z 1 with ht|ht
  · exact down_low hx hxz ht
  rcases le_total x 1 with hu|hu
  · exact (down_mid le_rfl ht hz).trans (down_low hx hu le_rfl)
  exact down_mid hu hxz hz

lemma right_monotone (hx : 2 ≤ x) (hxz : x ≤ z) :
    min (Real.log 2-1/2) (model 2 x) ≤ model 2 z := by
  rcases le_or_gt z 4 with ht|ht
  · exact (min_le_right _ _).trans (up_mid hx hxz ht)
  apply (min_le_left _ _).trans
  unfold model
  rw [if_neg (by linarith),if_neg (by norm_num;linarith)]
  have : 0 < z := by linarith
  exact le_add_of_nonneg_right (by positivity)

def lowCredit (i : ℕ) :=
  (cond (Nat.ble i 15) (logarithm 32 false)
    (Nat.add (logarithm 2 false) (frac 8 i false))) + frac i 64 false

def lowCost (i : ℕ) :=
  (cond (Nat.ble i 15) (Nat.add (logarithm i true) 750000000000000)
    1250000000000000) + frac (i*i) 16384 true

lemma cut_loss (hi : 0 < i) (hu : i ≤ 64) :
    val (lowCredit i) - val (lowCost i) ≤ model 2 ((i:ℝ)/16) := by
  have hp : (0:ℝ) < i := by positivity
  have hq : (i:ℝ) ≤ 64 := by exact_mod_cast hu
  have h₀ := (frac_bound i (by decide : 0 < 64)).1
  have h₁ := (frac_bound (i*i) (by decide : 0 < 16384)).2
  norm_num [Nat.cast_mul] at h₀ h₁
  rw [lowCredit,lowCost,val_add,val_add]
  by_cases he : i ≤ 15
  · have hs : (i:ℝ)/16 < 1 := by
      have : (i:ℝ) ≤ 15 := by exact_mod_cast he
      linarith
    have h₂ := (log_bound (by decide : 0 < 32)).1
    have h₃ := (log_bound hi).2
    have h₄ : Real.log 32 = Real.log 2 + Real.log 16 := by
      rw [←Real.log_mul (by norm_num) (by norm_num)];norm_num
    norm_num at h₂
    have hv : val 750000000000000 = 3/4 := by norm_num [val,scale]
    rw [Nat.ble_eq_true_of_le he,cond_true,cond_true,Nat.add_eq,val_add,hv,model,
      if_pos hs,Real.log_div hp.ne' (by norm_num)]
    linarith
  have hn : Nat.ble i 15 = false := by rw [←Bool.not_eq_true,Nat.ble_eq];exact he
  have hh : (16:ℝ) ≤ i := by exact_mod_cast (show 16 ≤ i by omega)
  have h₂ := (log_bound (by decide : 0 < 2)).1
  have h₃ := (frac_bound 8 hi).1
  have hv : val 1250000000000000 = 5/4 := by norm_num [val,scale]
  norm_num at h₂ h₃
  rw [hn,cond_false,cond_false,Nat.add_eq,val_add,hv,mid_eq (by linarith) (by linarith),
    show 1/(2*((i:ℝ)/16)) = 8/i by ring]
  linarith

end A379442.Run
end
namespace A379442.Run
open A379442.Pack

/-- Square-root enclosure rounded down, on the same scale as the weights. -/
def rootLo (x : ℕ) :=
  let a := Nat.mul (Nat.mul scale scale) x
  Nat.div a (rootHi a)

/-- The 15 nonnegative dyadic bins below X use units of 10^(-4). -/
def floorRate (e j : ℕ) := Nat.mul 100000000000 (slice e (Nat.mul 20 j) 20)

def span (i : ℕ) := pow2 (Nat.sub (Nat.log2 i) 3)

def budget (e : ℕ) : ℕ → ℕ
  | 0 => scale
  | a+1 =>
    let i := Nat.add a 1
    let j := Nat.log2 i
    cond (Nat.beq j (Nat.log2 (Nat.sub (Nat.add i (span i)) 1)))
      (cap (mask 90) (Nat.div (Nat.mul (floorRate e j) (rootLo i)) scale)) 0

def bandWidth : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j+1, i => span i + bandWidth j (i+span i)

def bandVector (e : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j+1, i =>
    let n := span i
    Nat.add (slab 192 n (budget e i))
      (Nat.shiftLeft (bandVector e j (Nat.add i n)) (Nat.mul 192 n))

def bandEntry (e : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | j+1, i, k => if k < span i then budget e i
    else bandEntry e j (i+span i) (k-span i)

def lowCheck (g : Bucket) (lo hi e : ℕ) (p : Bool) :=
  match g with
  | ⟨q,w,_,_,_,_,_⟩ => measure q w lo hi (bandVector e 104 0) p
end A379442.Run
noncomputable section
namespace A379442.Run
open A379442.Pack A379442.Action A379442.Sieve A379442.Abel Finset
variable {k j i e n W B lo hi : ℕ} {p : Bool} {g : Bucket} {r x : ℝ}

lemma root_le (i : ℕ) : val (rootLo i) ≤ √i := by
  let u := scale*scale*i
  let R := rootHi u
  have hp : 0 < R := Nat.add_pos_left (show 0 < 1 by decide) _
  have hu : u ≤ R*R := by simpa [sq] using root_bound u
  have hl : u/R ≤ R := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp).mpr (by nlinarith))
  have ht := (Nat.mul_le_mul_left (u/R) hl).trans (Nat.div_mul_le_self u R)
  apply (Real.le_sqrt (val_nonneg _) (by positivity)).mpr
  rw [val,div_pow,div_le_iff₀ (by have := scale_pos;positivity),sq,sq,mul_comm (i:ℝ)]
  exact_mod_cast ht

lemma scaled_floor (a b : ℕ) : val (a*b/scale) ≤ val a * val b := by
  have hh := (div_bound (a*b) (by decide : 0 < scale)).1
  rw [Nat.cast_mul] at hh
  rw [val,val,val]
  exact (div_le_div_of_nonneg_right hh scale_pos.le).trans_eq (by ring)

lemma budget_low (e i : ℕ) : budget e i < 2^90 := by
  cases i with
  | zero => rw [budget];decide
  | succ a =>
    rw [budget]
    cases Nat.beq (Nat.log2 (Nat.add a 1)) (Nat.log2 (Nat.sub (Nat.add (Nat.add a 1) (span (Nat.add a 1))) 1))
    · rw [cond_false]; decide
    rw [cond_true,cap_eq,mask_eq]
    omega

lemma budget_le (hk : k < span i) (hp : 0 < i+k) (e : ℕ) :
    val (budget e i) ≤ val (floorRate e (Nat.log2 (i+k))) * √(i+k:ℕ) := by
  cases i with
  | zero =>
    have h : span 0 = 1 := by decide
    omega
  | succ a =>
    let i := a+1
    have hn : 0 < i := Nat.succ_pos _
    change k < span i at hk
    let z := i+span i-1
    have hz : i+k ≤ z := by unfold z;omega
    rw [budget]
    change val (cond (Nat.beq (Nat.log2 i) (Nat.log2 z))
       (cap (mask 90) (floorRate e (Nat.log2 i) * rootLo i / scale)) 0) ≤ _
    cases he : Nat.beq (Nat.log2 i) (Nat.log2 z)
    · rw [cond_false,show val 0 = 0 by simp [val]]
      exact mul_nonneg (val_nonneg _) (Real.sqrt_nonneg _)
    rw [Nat.beq_eq] at he
    have ha : Nat.log2 i ≤ Nat.log2 (i+k) :=
      (Nat.le_log2 hp.ne').mpr ((Nat.log2_self_le hn.ne').trans (by omega))
    have hb : Nat.log2 (i+k) ≤ Nat.log2 z :=
      (Nat.le_log2 (show z ≠ 0 by omega)).mpr ((Nat.log2_self_le hp.ne').trans hz)
    have hh : Nat.log2 (i+k) = Nat.log2 i := by omega
    change _ ≤ val (floorRate e (Nat.log2 (i+k))) * √(i+k:ℕ)
    rw [hh,cond_true,cap_eq]
    apply (val_monotone (min_le_right _ _)).trans
    apply (scaled_floor _ _).trans
    exact mul_le_mul_of_nonneg_left ((root_le i).trans (Real.sqrt_le_sqrt
      (by exact_mod_cast (show i ≤ i+k by omega)))) (val_nonneg _)

lemma band_eq (e j i : ℕ) :
    bandVector e j i = seq (2^192) (bandWidth j i) (bandEntry e j i) := by
  induction j generalizing i with
  | zero => simp only [bandVector,bandWidth,seq,range_zero,sum_empty]
  | succ j ih =>
    rw [bandVector,bandWidth]
    change slab 192 (span i) (budget e i) +
      (bandVector e j (i+span i) <<< (192*span i)) = _
    rw [slab_eq (by decide),ih,Nat.shiftLeft_eq,pow_mul,seq_add]
    congr 1
    · apply sum_congr rfl
      exact fun k hk ↦ by rw [bandEntry,if_pos (mem_range.mp hk)]
    congr 1
    apply sum_congr rfl
    intro k _
    dsimp only
    rw [bandEntry,if_neg (by omega),Nat.add_sub_cancel_left]

lemma band_low (e j i : ℕ) : low (bandEntry e j i) (2^90) (bandWidth j i) := by
  induction j generalizing i with
  | zero => simp [bandWidth,low]
  | succ j ih =>
    intro k hk
    rw [bandWidth] at hk
    rw [bandEntry]
    split
    · exact budget_low e i
    exact ih _ _ (by omega)

lemma band_le (hk : k < bandWidth j i) (hp : 0 < i+k) (e : ℕ) :
    val (bandEntry e j i k) ≤ val (floorRate e (Nat.log2 (i+k))) * √(i+k:ℕ) := by
  induction j generalizing i k with
  | zero => simp [bandWidth] at hk
  | succ j ih =>
    rw [bandWidth] at hk
    rw [bandEntry]
    split
    next h => exact budget_le h hp e
    next h =>
      have he : i+span i+(k-span i) = i+k := by omega
      simpa only [he] using ih (i:=i+span i) (k:=k-span i) (by omega) (by omega)

lemma low_sound (ht : table g p n W) (hp : g.which = 1 ∨ g.which.Prime)
    (hl : lo ≤ scale) (hh : hi ≤ scale) (hr : enclosed lo hi r)
    (hc : lowCheck g lo hi e p = true) (hx : 1 ≤ x) (hu : x < 32768) (hb : x < B) (a : Bool) :
    |(collection n W B).discrepancy r x a| ≤
      val (floorRate e (Nat.log2 ⌊x⌋₊)) * √x := by
  have he : bandWidth 104 0 = 32768 := by decide +kernel
  have h₀ : measure g.which g.w lo hi (bandVector e 104 0) p = true := by
    cases g
    exact hc
  have h₁ := band_low e 104 0
  rw [he] at h₁
  rw [band_eq,he] at h₀
  have h₂ := measure_sound p hp hl hh h₁ h₀
  let k := ⌊x⌋₊
  have hk : 0 < k := Nat.floor_pos.mpr hx
  have ha : k < 32768 := by
    have h : (k:ℝ) < 32768 := (Nat.floor_le (by linarith : 0 ≤ x)).trans_lt hu
    exact_mod_cast h
  have hz := band_le (j:=104) (i:=0) (k:=k) (by rwa [he]) (by omega) e
  rw [zero_add] at hz
  have hm : (k:ℝ) ≤ x := Nat.floor_le (by linarith)
  exact (slot_real ht hr (h₂ k ha) hk ha hm (Nat.lt_floor_add_one x) hb a).trans
    (hz.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm) (val_nonneg _)))

end A379442.Run
end
namespace A379442.Run
open A379442.Pack

def contained (e c : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 => Bool.and (Nat.ble (floorRate e j) c) (contained e c j)

def setup (g : Bucket) (phi d e : ℕ) :=
  let n := Nat.mul g.which g.w
  Bool.and (periodicOK n phi d) (Bool.and (highOK n phi d g.e)
    (Bool.and (contained e g.c 15) (Bool.and (Nat.ble g.rlo scale) (Bool.and (Nat.ble g.rhi scale)
      (Bool.and (Nat.ble g.e g.c) (Bool.and (Nat.ble g.rhi g.c)
        (lowCheck g g.rlo g.rhi e true)))))))

end A379442.Run

noncomputable section
namespace A379442.Run
open A379442.Pack A379442.Action A379442.Sieve A379442.Abel Finset
open scoped Classical
variable {p n W e c phi d B i j : ℕ} {g : Bucket} {x r : ℝ}

lemma contained_valid (hc : contained e c j = true) (hi : i < j) :
    floorRate e i ≤ c := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [contained,Bool.and_eq_true,Nat.ble_eq] at hc
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h|h
    · exact ih hc.2 h
    exact h.symm ▸ hc.1

lemma first_gap (n W B : ℕ) (hx : x < 1) (r : ℝ) (a : Bool) :
    (collection n W B).discrepancy r x a = -(r*x) := by
  let A := collection n W B
  change A.discrepancy r x a = _
  have hh : ∀ v ∈ A.S, ¬ A.through x a v := by
    intro v hv h
    have he : 0 < v := Nat.pos_of_ne_zero (show Squarefree v from (mem_filter.mp hv).2.1).ne_zero
    have hu : 1 ≤ A.x v := by
      change 1 ≤ (v:ℝ)*Nat.gcd W v
      exact_mod_cast Nat.mul_pos he (Nat.gcd_pos_of_pos_right _ he)
    exact hx.not_ge (hu.trans (h.elim le_of_lt (fun hz ↦ hz.1.le)))
  rw [Atoms.discrepancy,sum_eq_zero (fun v hv ↦ if_neg (hh v hv)),zero_sub]

lemma first_cover (n W B : ℕ) (hx : 0 < x) (hu : x < 1)
    (hr : 0 ≤ r) (hc : r ≤ val c) (i : Bool) :
    |(collection n W B).discrepancy r x i| ≤ val c * √x := by
  rw [first_gap _ _ _ hu,abs_neg,abs_of_nonneg (mul_nonneg hr hx.le)]
  exact mul_le_mul hc ((Real.le_sqrt hx.le hx.le).mpr (by nlinarith)) hx.le (val_nonneg _)

theorem setup_sound (hp : g.which = 1 ∨ g.which.Prime)
    (hw : Squarefree g.w) (hr : enclosed g.rlo g.rhi (rho (g.which*g.w)))
    (ht : setup g phi d e = true) : accurate g (g.which*g.w) 1 := by
  have hn : 0 < g.which*g.w := Nat.mul_pos (hp.elim (fun h ↦ by rw [h];decide) Nat.Prime.pos)
    (Nat.pos_of_ne_zero hw.ne_zero)
  simp only [setup,Nat.mul_eq,Bool.and_eq_true,Nat.ble_eq] at ht
  obtain ⟨ha,hb,hc,hd,hf,hg,hh,hl⟩ := ht
  refine ⟨hr,?_,fun B x hx hx' i ↦ high_cert hn ha hb hx hx' i⟩
  intro B x hx hx' i
  rcases lt_or_ge x 1 with h|h
  · exact first_cover _ _ _ hx h ((val_nonneg _).trans hr.1) (hr.2.trans (val_monotone hh)) i
  rcases lt_or_ge x 32768 with hu|hu
  · have hk : Nat.log2 ⌊x⌋₊ < 15 := by
      rw [Nat.log2_lt (Nat.floor_pos.mpr h).ne']
      exact_mod_cast ((Nat.floor_le hx.le).trans_lt hu)
    exact (low_sound (basic_table hp) hp hd hf hr hl h hu hx' i).trans
      (mul_le_mul_of_nonneg_right (val_monotone (contained_valid hc hk)) (Real.sqrt_nonneg x))
  exact (high_cert hn ha hb hu hx' i).trans
    (mul_le_mul_of_nonneg_right (val_monotone hg) (Real.sqrt_nonneg x))

def denomin (qs : List ℕ) := (qs.map Nat.succ).prod
def divis (qs : List ℕ) := qs.foldr (fun q ds ↦ ds ++ ds.map (q*·)) [1]

lemma denomin_pos (qs : List ℕ) : 0 < denomin qs := by
  induction qs with
  | nil => simp [denomin]
  | cons q qs ih =>
    change 0 < (q+1)*denomin qs
    exact Nat.mul_pos (Nat.succ_pos _) ih

lemma wheel_list {qs : List ℕ} (hq : ∀ q ∈ qs, Nat.Prime q)
    (hu : Squarefree (n*qs.prod)) :
    Wheel n qs.prod (n*qs.prod) 1 (divis qs) ∧
    rho (n*qs.prod) = rho n * qs.prod / (denomin qs:ℝ) := by
  induction qs generalizing n with
  | nil =>
    simp only [List.prod_nil,mul_one]
    exact ⟨Wheel.base n 1,by simp [denomin]⟩
  | cons q qs ih =>
    have hp := hq q (by simp)
    rw [List.prod_cons,←mul_assoc] at hu
    have hn : ¬q ∣ n := by
      intro he
      have hr := hu q (dvd_mul_of_dvd_left (mul_dvd_mul he (dvd_refl q)) qs.prod)
      exact hp.ne_one (Nat.isUnit_iff.mp hr)
    have hw : ¬q ∣ qs.prod := by
      intro he
      have hr := hu q (mul_dvd_mul (dvd_mul_left q n) he)
      exact hp.ne_one (Nat.isUnit_iff.mp hr)
    obtain ⟨h₁,h₂⟩ := ih (fun a ha ↦ hq a (List.mem_cons_of_mem q ha)) hu
    rw [List.prod_cons,←mul_assoc]
    constructor
    · rw [mul_comm q qs.prod]
      exact Wheel.next hp hn hw h₁
    change _ = _ / ((↑((q+1)*denomin qs:ℕ)):ℝ)
    rw [h₂,rho_step hp hn]
    push_cast
    simp only [div_eq_mul_inv,mul_inv]
    ring

end A379442.Run
end
noncomputable section
namespace A379442.Run
open A379442.Pack A379442.Action A379442.Sieve A379442.Abel
variable {p n W t X q e : ℕ} {ds : List ℕ} {g : Bucket} {r x L a b : ℝ}
  {f F G : ℝ → ℝ}

def several (ds : List ℕ) (F : ℝ → ℝ) (x : ℝ) :=
  (ds.map (fun d : ℕ ↦ F (x/(d:ℝ)^2))).sum

lemma several_mul (ds : List ℕ) (q : ℕ) (F : ℝ → ℝ) (x : ℝ) :
    several (ds.map (q*·)) F x = several ds F (x/(q:ℝ)^2) := by
  unfold several
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro d _
  simp only [Function.comp_apply,Nat.cast_mul,mul_pow]
  ring_nf

lemma Wheel.fuse (hw : Wheel n W t X ds) (hs : endsAt f L)
    (hf : bound t X f (rho t * r) F) : bound n W f (rho n * r) (several ds F) := by
  induction hw with
  | base =>
    convert hf using 1
    funext a
    simp [several]
  | @next n W q t X ds hq hn hW _ ih =>
    have h₁ : rho (n*q) * r = rho n * r * q / (q+1:ℝ) := by rw [rho_step hq hn];ring
    rw [h₁] at ih
    have hh := insert_bound hs hq hn hW (ih hf)
    intro y hy
    have he : several (ds ++ ds.map (q*·)) F y =
        several ds F y + several (ds.map (q*·)) F y := by simp [several]
    rw [he,several_mul]
    exact hh y hy

lemma Wheel.cnt (hw : Wheel n W t X ds) (he : envelope t X (rho t) F) :
    envelope n W (rho n) (several ds F) := by
  rw [count_iff] at he ⊢
  intro i
  have hh : bound t X (countF i) (rho t*1) F := by simpa using he i
  simpa using hw.fuse (count_stop i) hh

lemma Wheel.uniform (hw : Wheel n W t X ds) (he : envelope t X (rho t) (fun _ ↦ r)) :
    envelope n W (rho n) (fun _ ↦ ds.length*r) := by
  convert hw.cnt he using 1
  funext x
  simp [several,List.sum_replicate]

lemma Wheel.adjoin (hw : Wheel n W t X ds) (hq : q.Prime) (hn : ¬q ∣ t) (hx : ¬q ∣ X) :
    Wheel n (W*q) (t*q) X (ds ++ ds.map (q*·)) := by
  have h : Wheel (n*q) W (t*q) X ds ∧ ¬q ∣ n ∧ ¬q ∣ W := by
    induction hw with
    | base => exact ⟨Wheel.base _ _,hn,hx⟩
    | @next n W u t X ds hu hm hW _ ih =>
      obtain ⟨h₁,h₂,h₃⟩ := ih hn hx
      have h₄ : ¬ q ∣ u := fun h ↦ h₂ (dvd_mul_of_dvd_right h n)
      have h₅ : ¬ u ∣ q := fun h ↦ h₄ (by rw [(Nat.prime_dvd_prime_iff_eq hu hq).mp h])
      have h₆ : ¬ u ∣ n*q := fun h ↦ (hu.dvd_mul.mp h).elim hm h₅
      rw [mul_right_comm n u q] at h₁
      exact ⟨Wheel.next hu h₆ hW h₁,fun h ↦ h₂ (dvd_mul_of_dvd_left h u),
        fun h ↦ (hq.dvd_mul.mp h).elim h₃ h₄⟩
  exact Wheel.next hq h.2.1 h.2.2 h.1

lemma merged_count (he : envelope n W (rho n) (fun _ ↦ a*√W))
    (hq : q.Prime) (hn : ¬q ∣ n) (hw : ¬q ∣ W)
    (ha : 0 ≤ a) (hb : 2*a/(√q-1) ≤ b) :
    envelope n (W*q) (rho n) (fun _ ↦ b*√(W*q:ℕ)) := by
  rw [count_iff] at he ⊢
  exact fun i ↦ uniform_adjoin (count_stop i) hq hn hw (he i) ha hb

lemma omit_count (he : envelope n W (rho n) (fun _ ↦ a*√W))
    (hq : q.Prime) (hn : ¬q ∣ n) (hw : ¬q ∣ W)
    (ha : 0 ≤ a) (hb : a*√q/(√q-1) ≤ b) :
    envelope (n*q) W (rho (n*q)) (fun _ ↦ b*√W) := by
  rw [count_iff,rho_step hq hn]
  rw [count_iff] at he
  intro i
  apply uniform_exclude (count_stop i) hq hn hw (he i) (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (by positivity))
  exact le_of_eq (by ring)

end A379442.Run
end
namespace A379442.Run
open A379442.Pack
def slot (a b : ℕ) := cap 56 (Nat.log2 (Nat.div (Nat.mul (pow2 28) a) b))
end A379442.Run

noncomputable section
namespace A379442.Run
open A379442.Pack
variable {x y : ℝ} {i j k : ℕ}

def idx (x : ℝ) := min 56 (Nat.log2 ⌊2^28*x⌋₊)

lemma slot_eq (a b : ℕ) : slot a b = idx ((a:ℝ)/b) := by
  change cap 56 ((pow2 28 * a / b).log2) = _
  rw [cap_eq,idx,pow2_eq,←mul_div_assoc,
    show (2:ℝ)^28*a = ↑(2^28*a : ℕ) by norm_cast,Nat.floor_div_eq_div]

lemma idx_max (x : ℝ) : idx x ≤ 56 := min_le_left _ _

lemma idx_ge (hx : 0 < x) (hi : 0 < i) (hu : i ≤ 56) :
    i ≤ idx x ↔ (2:ℝ)^i ≤ 2^28*x := by
  rw [idx,le_min_iff,and_iff_right hu]
  have hcast : (2:ℝ)^i = ↑((2:ℕ)^i) := by norm_cast
  rw [hcast,← Nat.le_floor_iff (by positivity)]
  by_cases h : ⌊(2:ℝ)^28*x⌋₊ = 0
  · rw [h]
    exact iff_of_false (by simpa using hi.ne') (by simp)
  exact Nat.le_log2 h

lemma idx_lt (hx : 0 < x) (hi : i < 56) :
    idx x ≤ i ↔ 2^28*x < (2:ℝ)^(i+1) := by
  rw [←Nat.lt_succ_iff,←not_le,idx_ge hx (Nat.succ_pos _) hi,not_le]

lemma idx_mono (hx : 0 < x) (hy : x ≤ y) : idx x ≤ idx y := by
  rcases Nat.eq_zero_or_pos (idx x) with h|h
  · rw [h];omega
  rw [idx_ge (hx.trans_le hy) h (idx_max _)]
  exact ((idx_ge hx h (idx_max x)).mp le_rfl).trans (by gcongr)

lemma idx_floor (hx : 0 < x) (hs : 1 ≤ 2^28*x) : (2:ℝ)^(idx x) ≤ 2^28*x := by
  rcases Nat.eq_zero_or_pos (idx x) with h|h
  · rwa [h,pow_zero]
  exact (idx_ge hx h (idx_max x)).mp le_rfl

lemma idx_expand (hx : 0 < x) (hs : 1 ≤ 2^28*x) (hy : 2^k ≤ y) :
    min 56 (idx x+k) ≤ idx (x*y) := by
  have hy' : 0 < y := lt_of_lt_of_le (by positivity) hy
  rcases Nat.eq_zero_or_pos (min 56 (idx x+k)) with h|h
  · rw [h];omega
  rw [idx_ge (by positivity) h (min_le_left _ _)]
  calc
    _ ≤ (2:ℝ)^(idx x+k) := pow_le_pow_right₀ (by norm_num) (min_le_right _ _)
    _ ≤ _ := by
      rw [pow_add,←mul_assoc]
      exact mul_le_mul (idx_floor hx hs) hy (by positivity) (by positivity)

lemma idx_grow (hx : 0 < x) (hy : 0 < y) (ht : y ≤ 2^k) :
    idx (x*y) ≤ idx x + k := by
  by_cases h : 56 ≤ idx x+k
  · exact (idx_max _).trans h
  rw [idx_lt (by positivity) (by omega),←mul_assoc,add_right_comm,pow_add]
  exact (mul_lt_mul_of_pos_right ((idx_lt hx (by omega : idx x < 56)).mp le_rfl) hy).trans_le
    (mul_le_mul_of_nonneg_left ht (by positivity))

lemma idx_shrink (hx : 0 < x) (hy : 0 < y) (ht : y ≤ 2^k) :
    idx x-k ≤ idx (x/y) := by
  have h := idx_grow (div_pos hx hy) hy ht
  rw [div_mul_cancel₀ _ hy.ne'] at h
  omega

lemma idx_cut (hx : 0 < x) (hu : idx x < 56) (hy : 2^k ≤ y) :
    idx (x/y) ≤ idx x-k := by
  have hy' : 0 < y := lt_of_lt_of_le (by positivity) hy
  rw [idx_lt (by positivity) (by omega),←mul_div_assoc,div_lt_iff₀ hy']
  apply ((idx_lt hx hu).mp le_rfl).trans_le
  calc
    _ ≤ (2:ℝ)^(idx x-k+1+k) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ _ := by rw [pow_add];gcongr

lemma idx_div (hx : 0 < x) (hu : idx x < 56) (hy : 2^k ≤ y) (ht : y < 2^(k+1)) :
    idx (x/y) = idx x-k ∨ idx (x/y) = idx x-k-1 := by
  have h₀ := idx_cut hx hu hy
  have h₁ := idx_shrink hx (lt_of_lt_of_le (by positivity) hy) ht.le
  omega

lemma idx_mul (hx : 0 < x) (hs : 1 ≤ 2^28*x) (hy : 2^k ≤ y) (ht : y < 2^(k+1)) :
    idx (x*y) = min 56 (idx x+k) ∨ idx (x*y) = min 56 (idx x+k+1) := by
  have h₀ := idx_expand hx hs hy
  have h₁ := idx_grow hx (lt_of_lt_of_le (by positivity) hy) ht.le
  have h₂ := idx_max (x*y)
  omega

lemma idx_log {q : ℕ} (hq : 0 < q) :
    (2:ℝ)^q.log2 ≤ q ∧ (q:ℝ) < 2^(q.log2+1) := by
  exact ⟨by exact_mod_cast Nat.log2_self_le hq.ne',
    by exact_mod_cast (Nat.lt_log2_self (n:=q))⟩

lemma idx_below (hx : 0 < x) (hs : x < 1) : idx x < 28 := by
  have h := (idx_ge hx (by decide : 0 < 28) (by decide : 28 ≤ 56))
  exact lt_of_not_ge (fun ht ↦ by linarith [h.mp ht])

lemma idx_between (hx : 1 ≤ x) (hs : x < 32768) :
    idx x = 28 + Nat.log2 ⌊x⌋₊ := by
  let a := Nat.log2 ⌊x⌋₊
  have hm := idx_log (Nat.floor_pos.mpr hx)
  have he : (2:ℝ)^a ≤ x := hm.1.trans (Nat.floor_le (by linarith))
  have ha : x < (2:ℝ)^(a+1) := by
    have h : ⌊x⌋₊ < 2^(a+1) := Nat.lt_log2_self
    exact (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast h)
  have hk : a < 15 := by
    unfold a
    rw [Nat.log2_lt (Nat.floor_pos.mpr hx).ne']
    exact_mod_cast (Nat.floor_le (show 0 ≤ x by linarith)).trans_lt hs
  change idx x = 28+a
  apply le_antisymm
  · rw [idx_lt (by linarith) (by omega),add_assoc,pow_add]
    gcongr
  rw [idx_ge (by linarith) (by omega) (by omega),pow_add]
  gcongr

end A379442.Run
end
namespace A379442.Run
open A379442.Pack

def safeRoot (n : ℕ) := top scale (rootLo n)
def below (h j : ℕ) := frac h (safeRoot (pow2 (Nat.sub 27 j))) true
def ordinary (g : Bucket) (e j : ℕ) :=
  cond (Nat.ble j 27) (below g.rhi j)
    (cond (Nat.ble j 42) (floorRate e (Nat.sub j 28)) g.e)

def bothBins (F : ℕ → ℕ) (j k : ℕ) :=
  let a := Nat.sub j k
  top (F a) (F (Nat.sub a 1))

def portions (F : ℕ → ℕ) (j : ℕ) : List ℕ → ℕ
  | [] => 0
  | d::ds =>
    Nat.add (portions F j ds)
      (cond (Nat.beq d 1) (F j) (bothBins F j (Nat.log2 (Nat.mul d d))))

def adjusted (g : Bucket) (e h z j : ℕ) :=
  cond (Nat.ble j 27) (below h j)
    (cond (Nat.ble j 42) (floorRate z (Nat.sub j 28))
      (cond (Nat.ble 56 j) (Nat.mul g.ds.length g.c)
        (portions (ordinary g e) j g.ds)))

end A379442.Run
noncomputable section
namespace A379442.Run
open A379442.Pack A379442.Action A379442.Sieve A379442.Abel
variable {n W e z j k hi lo d phi B : ℕ} {x r : ℝ} {p : Bool} {g : Bucket}

lemma top_eq (a b : ℕ) : top a b = max a b := by
  unfold top
  cases h : Nat.ble a b
  · rw [cond_false,max_eq_left (le_of_not_ge (by rw [←Nat.ble_eq,h];decide))]
  rw [cond_true,max_eq_right (Nat.le_of_ble_eq_true h)]

lemma root_pos (n : ℕ) : 0 < safeRoot n := by
  rw [safeRoot,top_eq]
  exact lt_of_lt_of_le (by decide : 0 < scale) (le_max_left _ _)

lemma safeRoot_le (hn : 0 < n) : val (safeRoot n) ≤ √n := by
  rw [safeRoot,top_eq]
  rcases le_total scale (rootLo n) with h|h
  · rw [max_eq_right h];exact root_le n
  rw [max_eq_left h,show val scale = 1 by norm_num [val,scale]]
  exact Real.one_le_sqrt.mpr (by exact_mod_cast hn)

lemma subone_bound (hx : 0 < x) (hl : x < 1) :
    x * (pow2 (27-idx x) : ℝ) ≤ 1 := by
  have hi := idx_below hx hl
  have hu := (idx_lt hx (by omega : idx x < 56)).mp le_rfl
  rw [pow2_eq,Nat.cast_pow,Nat.cast_two]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^(idx x+1))
  rw [mul_assoc,←pow_add,show 27-idx x+(idx x+1)=28 by omega,one_mul,mul_comm]
  exact hu.le

lemma below_sound (n W B : ℕ) (hx : 0 < x) (hl : x < 1) (hr : enclosed lo hi r) (i : Bool) :
    |(collection n W B).discrepancy r x i| ≤ val (below hi (idx x)) * √x := by
  let m := pow2 (27-idx x)
  have hm : 0 < m := by unfold m;rw [pow2_eq];positivity
  have h₀ : 0 ≤ r := (val_nonneg _).trans hr.1
  have hu : √x * val (safeRoot m) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left (safeRoot_le hm) (Real.sqrt_nonneg _)).trans
    rw [←Real.sqrt_mul hx.le]
    exact Real.sqrt_le_one.mpr (subone_bound hx hl)
  have hs : r * √x ≤ val hi / val (safeRoot m) := by
    rw [le_div_iff₀ (val_pos (root_pos _)),mul_assoc]
    exact (mul_le_of_le_one_right h₀ hu).trans hr.2
  rw [first_gap _ _ _ hl,abs_neg,abs_of_nonneg (mul_nonneg h₀ hx.le)]
  have h₁ := mul_le_mul_of_nonneg_right
    (hs.trans (frac_upper hi (root_pos m) le_rfl)) (Real.sqrt_nonneg x)
  rw [mul_assoc,Real.mul_self_sqrt hx.le] at h₁
  exact h₁

lemma idx_above (hx : 32768 ≤ x) : 43 ≤ idx x := by
  rw [idx_ge (by linarith) (by decide) (by decide)]
  linarith

lemma ordinary_sound (hp : g.which = 1 ∨ g.which.Prime) (hw : Squarefree g.w)
    (hr : enclosed g.rlo g.rhi (rho (g.which*g.w))) (ht : setup g phi d e = true) :
    envelope (g.which*g.w) 1 (rho (g.which*g.w)) (fun x ↦ val (ordinary g e (idx x))) := by
  have hh := (setup_sound hp hw hr ht).2.2
  simp only [setup,Nat.mul_eq,Bool.and_eq_true,Nat.ble_eq] at ht
  obtain ⟨_,_,_,ha,hb,_,_,hc⟩ := ht
  intro B x hx hB i
  dsimp only [ordinary]
  rcases lt_or_ge x 1 with h|h
  · rw [Nat.ble_eq_true_of_le (show idx x ≤ 27 from Nat.le_of_lt_succ (idx_below hx h)),cond_true]
    exact below_sound _ _ _ hx h hr i
  rcases lt_or_ge x 32768 with hu|hu
  · have he := idx_between h hu
    have hk : Nat.log2 ⌊x⌋₊ < 15 := by
      rw [Nat.log2_lt (Nat.floor_pos.mpr h).ne']
      exact_mod_cast (Nat.floor_le hx.le).trans_lt hu
    have h₁ : Nat.ble (idx x) 27 = false := by rw [←Bool.not_eq_true,Nat.ble_eq];omega
    rw [h₁,cond_false,Nat.ble_eq_true_of_le (by omega : idx x ≤ 42),cond_true,
      Nat.sub_eq,he,Nat.add_sub_cancel_left]
    exact low_sound (basic_table hp) hp ha hb hr hc h hu hB i
  have h₀ := idx_above hu
  have h₁ : Nat.ble (idx x) 27 = false := by rw [←Bool.not_eq_true,Nat.ble_eq];omega
  have h₂ : Nat.ble (idx x) 42 = false := by rw [←Bool.not_eq_true,Nat.ble_eq];omega
  rw [h₁,h₂,cond_false,cond_false]
  exact hh B x hu hB i

lemma twoSlots (F : ℕ → ℕ) (hx : 0 < x) (hu : idx x < 56)
    {y : ℝ} (hy : 2^k ≤ y) (ht : y < 2^(k+1)) :
    F (idx (x/y)) ≤ bothBins F (idx x) k := by
  simp only [bothBins,Nat.sub_eq,top_eq]
  rcases idx_div hx hu hy ht with h|h <;> rw [h]
  · exact le_max_left _ _
  exact le_max_right _ _

lemma portions_le (F : ℕ → ℕ) (hx : 0 < x) (hu : idx x < 56)
    (ds : List ℕ) (hp : ∀ v ∈ ds, 0 < v) :
    several ds (fun y ↦ val (F (idx y))) x ≤ val (portions F (idx x) ds) := by
  induction ds with
  | nil => simp [several,portions,val]
  | cons d ds ih =>
    have hd := hp d (by simp)
    have h₀ := ih (fun a ha ↦ hp a (List.mem_cons_of_mem d ha))
    have he : several (d::ds) (fun y ↦ val (F (idx y))) x =
      val (F (idx (x/(d:ℝ)^2))) + several ds (fun y ↦ val (F (idx y))) x := by simp [several]
    rw [he,add_comm,portions,Nat.add_eq,val_add]
    apply add_le_add h₀
    by_cases h : d = 1
    · subst d
      rw [show Nat.beq 1 1 = true by decide,cond_true]
      simp
    have h₁ : Nat.beq d 1 = false := by rw [←Bool.not_eq_true,Nat.beq_eq];exact h
    have h₂ := idx_log (Nat.mul_pos hd hd)
    rw [Nat.cast_mul,←sq (d:ℝ)] at h₂
    rw [h₁,cond_false]
    exact val_monotone (twoSlots F hx hu h₂.1 h₂.2)

end A379442.Run
end
noncomputable section
namespace A379442.Run
open A379442.Pack A379442.Action A379442.Sieve A379442.Abel
variable {e z hi lo d phi : ℕ} {g : Bucket}

theorem adjusted_sound (hp : g.which = 1 ∨ g.which.Prime) (hw : Squarefree g.w)
    (hwheel : Wheel g.which g.w (g.which*g.w) 1 g.ds)
    (hr : enclosed g.rlo g.rhi (rho (g.which*g.w))) (ht : setup g phi d e = true)
    (hr' : enclosed lo hi (rho g.which)) (hl : lo ≤ scale) (hu : hi ≤ scale)
    (hz : lowCheck g lo hi z false = true) :
    envelope g.which g.w (rho g.which) (fun x ↦ val (adjusted g e hi z (idx x))) := by
  intro B x hx hB i
  dsimp only [adjusted]
  rcases lt_or_ge x 1 with h|h
  · rw [Nat.ble_eq_true_of_le (show idx x ≤ 27 from Nat.le_of_lt_succ (idx_below hx h)),cond_true]
    exact below_sound _ _ _ hx h hr' i
  rcases lt_or_ge x 32768 with h₀|h₀
  · have he := idx_between h h₀
    have hk : Nat.log2 ⌊x⌋₊ < 15 := by
      rw [Nat.log2_lt (Nat.floor_pos.mpr h).ne']
      exact_mod_cast (Nat.floor_le hx.le).trans_lt h₀
    have h₁ : Nat.ble (idx x) 27 = false := by rw [←Bool.not_eq_true,Nat.ble_eq];omega
    rw [h₁,cond_false,Nat.ble_eq_true_of_le (by omega : idx x ≤ 42),cond_true,
      Nat.sub_eq,he,Nat.add_sub_cancel_left]
    exact low_sound (weighted_table hp hw) hp hl hu hr' hz h h₀ hB i
  have hk := idx_above h₀
  have h₁ : Nat.ble (idx x) 27 = false := by rw [←Bool.not_eq_true,Nat.ble_eq];omega
  have h₂ : Nat.ble (idx x) 42 = false := by rw [←Bool.not_eq_true,Nat.ble_eq];omega
  rw [h₁,h₂,cond_false,cond_false]
  rcases le_or_gt 56 (idx x) with h₃|h₃
  · rw [Nat.ble_eq_true_of_le h₃,cond_true,Nat.mul_eq,val_mul]
    exact hwheel.uniform (setup_sound hp hw hr ht).2.1 B x hx hB i
  have h₄ : Nat.ble 56 (idx x) = false := by rw [←Bool.not_eq_true,Nat.ble_eq];omega
  rw [h₄,cond_false]
  exact (hwheel.cnt (ordinary_sound hp hw hr ht) B x hx hB i).trans
    (mul_le_mul_of_nonneg_right (portions_le _ hx h₃ _ hwheel.pos) (Real.sqrt_nonneg x))

end A379442.Run
end
namespace A379442.Run
open A379442.Pack

def peak (E : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
 | 0 => E a
 | j+1 => top (peak E a j) (E (Nat.add a (Nat.add j 1)))

def upperBand (E : ℕ → ℕ) (a b : ℕ) := peak E a (Nat.sub b a)
def farRight (j k : ℕ) := cond (Nat.beq j 0) 0 (cap 56 (Nat.add j k))
def farLeft (j k : ℕ) := cond (Nat.ble 56 j) 56 (Nat.sub j k)

def choice (h j : ℕ) := cap 27 (Nat.mul 2 (slice h (Nat.mul 4 j) 4))
def fee (u v r s k l : ℕ) :=
  let f := Nat.add (roundDiv (Nat.mul 4 u) 3 true)
    (frac (Nat.mul 2 v) (safeRoot (pow2 k)) true)
  let b := Nat.add (roundDiv (Nat.mul 76 r) 100 true)
    (frac s (safeRoot (pow2 l)) true)
  Nat.add f b

def windowCost (E : ℕ → ℕ) (j k l : ℕ) :=
  let u := upperBand E j (cap 56 (Nat.add j k))
  let v := upperBand E (farRight j k) 56
  let r := upperBand E (Nat.sub j l) j
  let s := upperBand E 0 (farLeft j l)
  Nat.add (E j) (fee u v r s k l)
def initial (E : ℕ → ℕ) (h j : ℕ) :=
  windowCost E j (choice h (Nat.mul 2 j)) (choice h (Nat.add (Nat.mul 2 j) 1))

end A379442.Run
noncomputable section
namespace A379442.Run
open A379442.Pack A379442.Action A379442.Sieve A379442.Abel
variable {x y : ℝ} {j k l a b t : ℕ}

lemma peak_ge (E : ℕ→ℕ) (ha : a ≤ j) (hk : j ≤ a+k) : E j ≤ peak E a k := by
  induction k with
  | zero =>
    obtain rfl : a=j := by omega
    exact le_rfl
  | succ k ih =>
    rw [peak,top_eq,Nat.add_eq,Nat.add_eq]
    by_cases h : j ≤ a+k
    · exact (ih h).trans (le_max_left _ _)
    rw [show j=a+(k+1) by omega]
    exact le_max_right _ _

lemma upperBand_ge (E : ℕ→ℕ) (ha : a ≤ j) (hb : j ≤ b) :
    val (E j) ≤ val (upperBand E a b) :=
  val_monotone (peak_ge E ha (show j ≤ a+(b-a) by omega))

lemma fee_bound (u v r s k l : ℕ) (hx : 0 < x) :
    4*val u/3 + 2*val v*√x/√(x*2^k) + 76*val r/100 + val s*√(x/2^l)/√x ≤
      val (fee u v r s k l) := by
  have h₀ := (side.scale_mul (show side true u (val u) from le_rfl) 4 (by decide : 0 < 3))
  have h₁ := (side.scale_mul (show side true r (val r) from le_rfl) 76 (by decide : 0 < 100))
  have h₂ := frac_upper (2*v) (root_pos (pow2 k))
    (safeRoot_le (show 0 < pow2 k by rw [pow2_eq];positivity))
  have h₃ := frac_upper s (root_pos (pow2 l))
    (safeRoot_le (show 0 < pow2 l by rw [pow2_eq];positivity))
  simp only [side,if_true,Nat.cast_ofNat] at h₀ h₁
  rw [val_mul,Nat.cast_two,pow2_eq,Nat.cast_pow,Nat.cast_two] at h₂
  rw [pow2_eq,Nat.cast_pow,Nat.cast_two] at h₃
  have h₄ : 2*val v*√x/√(x*2^k) = 2*val v/√(2^k) := by
    rw [Real.sqrt_mul hx.le]
    field_simp
  have h₅ : val s*√(x/2^l)/√x = val s/√(2^l) := by
    rw [Real.sqrt_div hx.le]
    field_simp
  simp only [fee,Nat.add_eq,Nat.mul_eq,val_add,h₄,h₅,pow2_eq]
  linarith

lemma idx_near_right (hx : 0 < x) (hy : y ≤ x*2^k) (hl : x ≤ y) :
    idx x ≤ idx y ∧ idx y ≤ cap 56 (idx x + k) := by
  rw [cap_eq]
  exact ⟨idx_mono hx hl,le_min (idx_max _)
    ((idx_mono (hx.trans_le hl) hy).trans (idx_grow hx (by positivity) le_rfl))⟩

lemma idx_far_right (hx : 0 < x) (hy : x*2^k ≤ y) : farRight (idx x) k ≤ idx y := by
  rcases Nat.eq_zero_or_pos (idx x) with he|he
  · rw [farRight,he,show Nat.beq 0 0 = true by decide,cond_true]
    exact Nat.zero_le _
  have hs : 1 ≤ 2^28*x :=
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans ((idx_ge hx he (idx_max _)).mp le_rfl)
  have h : Nat.beq (idx x) 0 = false := by rw [←Bool.not_eq_true,Nat.beq_eq];exact he.ne'
  rw [farRight,h,cond_false,cap_eq]
  exact (idx_expand hx hs le_rfl).trans (idx_mono (by positivity) hy)

lemma idx_far_left (hx : 0 < x) (hy : 0 < y) (hl : y ≤ x/2^l) :
    idx y ≤ farLeft (idx x) l := by
  rw [farLeft]
  rcases le_or_gt 56 (idx x) with h|h
  · rw [Nat.ble_eq_true_of_le h,cond_true]
    exact idx_max _
  have he : Nat.ble 56 (idx x) = false := by rw [←Bool.not_eq_true,Nat.ble_eq];omega
  rw [he,cond_false]
  exact (idx_mono hy hl).trans (idx_cut hx h le_rfl)

lemma window_exists (E : ℕ→ℕ) (hx : 0 < x) (k l : ℕ) :
    ∃ a b u v r s : ℝ, 0 < a ∧ a ≤ x ∧ x ≤ b ∧ 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ r ∧ 0 ≤ s ∧
    (∀ t, x ≤ t → t ≤ b → val (E (idx t)) ≤ u) ∧
    (∀ t, b ≤ t → val (E (idx t)) ≤ v) ∧
    (∀ t, a ≤ t → t ≤ x → val (E (idx t)) ≤ r) ∧
    (∀ t, 0 < t → t ≤ a → val (E (idx t)) ≤ s) ∧
    val (E (idx x)) + 4*u/3 + 2*v*√x/√b + 76*r/100 + s*√a/√x ≤ val (windowCost E (idx x) k l) := by
  let u := upperBand E (idx x) (cap 56 (idx x+k))
  let v := upperBand E (farRight (idx x) k) 56
  let r := upperBand E (idx x-l) (idx x)
  let s := upperBand E 0 (farLeft (idx x) l)
  have ha : 1 ≤ (2:ℝ)^l := one_le_pow₀ (by norm_num)
  have hb : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  refine ⟨x/2^l,x*2^k,val u,val v,val r,val s,by positivity,div_le_self hx.le ha,
    le_mul_of_one_le_right hx.le hb,val_nonneg _,val_nonneg _,val_nonneg _,val_nonneg _,
    ?_,?_,?_,?_,?_⟩
  · intro t ht h
    exact upperBand_ge E (idx_near_right hx h ht).1 (idx_near_right hx h ht).2
  · intro t ht
    exact upperBand_ge E (idx_far_right hx ht) (idx_max _)
  · intro t ht h
    have hp : 0 < x/2^l := by positivity
    exact upperBand_ge E ((idx_shrink hx (by positivity) le_rfl).trans (idx_mono hp ht))
      (idx_mono (hp.trans_le ht) h)
  · exact fun t ht h ↦ upperBand_ge E (Nat.zero_le _) (idx_far_left hx ht h)
  change _ ≤ val (E (idx x)+fee u v r s k l)
  rw [val_add]
  linarith [fee_bound u v r s k l hx]

theorem initial_window (E : ℕ→ℕ) (h : ℕ) :
    window (fun x ↦ val (E (idx x))) (fun x ↦ val (initial E h (idx x))) := by
  intro x hx
  exact window_exists E hx (choice h (2*idx x)) (choice h (2*idx x+1))

end A379442.Run
end
namespace A379442.Run
open A379442.Pack

def bandAppend (e : ℕ) : ℕ → ℕ → ℕ → ℕ
 | 0,_,z => z
 | j+1,i,z =>
   let a := slab 192 (span i) (budget e i)
   bandAppend e j (Nat.add i (span i)) (Nat.add z (Nat.shiftLeft a (Nat.mul 192 i)))
def compactLow (g : Bucket) (lo hi e : ℕ) (p : Bool) :=
  match g with
  | ⟨q,w,_,_,_,_,_⟩ => measure q w lo hi (bandAppend e 104 0 0) p

lemma bandAppend_eq (e j i z : ℕ) :
    bandAppend e j i z = z + (bandVector e j i <<< (192*i)) := by
  induction j generalizing i z with
  | zero => simp [bandAppend,bandVector]
  | succ j ih =>
    rw [bandAppend,ih,bandVector]
    simp only [Nat.add_eq,Nat.mul_eq]
    change z + (slab 192 (span i) (budget e i) <<< (192*i)) +
        (bandVector e j (i+span i) <<< (192*(i+span i))) =
      z + ((slab 192 (span i) (budget e i) +
        (bandVector e j (i+span i) <<< (192*span i))) <<< (192*i))
    simp only [Nat.shiftLeft_eq,mul_add,pow_add]
    ring

lemma compactLow_eq (g : Bucket) (lo hi e : ℕ) (p : Bool) :
    compactLow g lo hi e p = lowCheck g lo hi e p := by
  cases g
  simp [compactLow,lowCheck,bandAppend_eq]

end A379442.Run
namespace A379442.Run
open A379442.Pack

def grow (m s : ℕ) := Nat.add m (frac m (Nat.sub s scale) true)
def levelAt (z i : ℕ) := slice z (Nat.mul 80 i) 80
def pushed (F : ℕ→ℕ) (s k start : ℕ) : ℕ → ℕ
 | 0 => start
 | j+1 =>
   let b := pushed F s k start j
   let u := levelAt b (cap j (Nat.sub k 1))
   let v := levelAt b (cap j k)
   let a := Nat.add (F (Nat.add j 1)) (frac (top u v) s true)
   Nat.add a (Nat.shiftLeft b 80)
def risen (F : ℕ→ℕ) (s k j : ℕ) := levelAt (pushed F s k (grow (F 0) s) j) 0
def rise (F : ℕ→ℕ) (m s k j : ℕ) :=
  cond (Nat.ble 56 j) (grow m s) (risen F s k j)

def slideOK (m s : ℕ) :=
  Bool.and (Nat.ble (Nat.add 1 scale) s) (Nat.ble (grow m s) (mask 80))

end A379442.Run
noncomputable section
namespace A379442.Run
open A379442.Pack A379442.Action
variable {a b s m n i j k q : ℕ} {F : ℕ→ℕ}

lemma grow_mono (h : a ≤ b) (s : ℕ) : grow a s ≤ grow b s :=
  Nat.add_le_add h (Nat.add_le_add_right (Nat.div_le_div_right (Nat.mul_le_mul_left _ h)) 1)

lemma grow_cost (hs : scale < s) (ha : a ≤ m) (hb : b ≤ grow m s) :
    a + frac b s true ≤ grow m s := by
  let t := scale*m/(s-scale)
  have hp : 0 < s-scale := Nat.sub_pos_of_lt hs
  have hh : scale*m < (t+1)*(s-scale) := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self t)
  rw [Nat.mul_sub] at hh
  have hl : scale*m+(t+1)*scale < (t+1)*s := by omega
  have h₀ : scale*b < (t+1)*s :=
    (Nat.mul_le_mul_left scale hb).trans_lt (by
      change scale*(m+(t+1)) < _
      rw [mul_add,mul_comm scale (t+1)]
      exact hl)
  exact Nat.add_le_add ha (Nat.add_le_add_right
    (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (show 0 < s by omega)).mpr h₀)) _)

lemma level_zero (ha : a < 2^80) (b : ℕ) : levelAt (a+(b <<< 80)) 0 = a := by
  change slice (a+(b <<< 80)) (80*0) 80 = a
  rw [slice_eq,Nat.mul_zero,pow_zero,Nat.div_one,Nat.shiftLeft_eq,Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt ha]

lemma level_succ (ha : a < 2^80) (b i : ℕ) :
    levelAt (a+(b <<< 80)) (i+1) = levelAt b i := by
  change slice (a+(b <<< 80)) (80*(i+1)) 80 = slice b (80*i) 80
  rw [slice_eq,slice_eq,Nat.shiftLeft_eq,mul_add,mul_one,add_comm _ 80,pow_add,
    ←Nat.div_div_eq_div_mul,Nat.add_mul_div_right _ _ (by positivity),Nat.div_eq_of_lt ha,zero_add]

def Flat (F : ℕ→ℕ) (m : ℕ) := ∀ j, j ≤ 56 → F j ≤ m

lemma push_start (a : ℕ) : pushed F s k a 0 = a := rfl
lemma push_next (a : ℕ) : pushed F s k a (j+1) =
    let b := pushed F s k a j
    let u := levelAt b (cap j (k-1))
    let v := levelAt b (cap j k)
    (F (j+1)+frac (top u v) s true) + (b <<< 80) := by rfl

lemma level_plain (ha : a < 2^80) : levelAt a 0 = a := by
  simpa only [Nat.zero_shiftLeft,Nat.add_zero] using level_zero ha 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
lemma slide_valid (hs : slideOK m s = true) (hF : Flat F m) (hk : 0 < k) (hj : j ≤ 55) :
    (∀ t, t ≤ j → risen F s k t ≤ grow m s) ∧
    (∀ i, i ≤ j → levelAt (pushed F s k (grow (F 0) s) j) i = risen F s k (j-i)) ∧
    (j = 0 → risen F s k j = grow (F 0) s) ∧
    (0 < j → risen F s k j = F j +
      frac (bothBins (risen F s k) j k) s true) := by
  simp only [slideOK,Nat.add_eq,Bool.and_eq_true,Nat.ble_eq,mask_eq] at hs
  have ht : scale < s := by omega
  have hm : grow m s < 2^80 := by omega
  induction j with
  | zero =>
    have h₀ := grow_mono (hF 0 (by decide)) s
    have h₁ : risen F s k 0 = grow (F 0) s := by
      rw [risen,push_start,level_plain (h₀.trans_lt hm)]
    refine ⟨?_,?_,fun _ ↦ h₁,by omega⟩
    · intro t ht'
      obtain rfl : t = 0 := by omega
      exact h₁.le.trans h₀
    intro i hi
    obtain rfl : i = 0 := by omega
    rfl
  | succ j ih =>
    obtain ⟨h₀,h₁,_,_⟩ := ih (by omega)
    let b := pushed F s k (grow (F 0) s) j
    let u := levelAt b (cap j (k-1))
    let v := levelAt b (cap j k)
    let a := F (j+1) + frac (top u v) s true
    have hb : pushed F s k (grow (F 0) s) (j+1) = a + (b <<< 80) := push_next _
    have he : top u v = bothBins (risen F s k) (j+1) k := by
      unfold u v b bothBins
      simp only [cap_eq,Nat.sub_eq]
      rw [h₁ _ (min_le_left _ _),h₁ _ (min_le_left _ _),
        show j-min j (k-1)=j+1-k by omega,show j-min j k=j+1-k-1 by omega]
    have ha : a ≤ grow m s := by
      apply grow_cost ht (hF _ (by omega))
      rw [he]
      simp only [bothBins,Nat.sub_eq,top_eq]
      exact max_le (h₀ _ (by omega)) (h₀ _ (by omega))
    have hr : risen F s k (j+1) = a := by
      rw [risen,hb,level_zero (ha.trans_lt hm)]
    refine ⟨?_,?_,by omega,fun _ ↦ ?_⟩
    · intro t ht'
      rcases lt_or_eq_of_le ht' with h|h
      · exact h₀ _ (by omega)
      rw [h,hr]
      exact ha
    · intro i hi
      cases i with
      | zero => rfl
      | succ i =>
        rw [hb,level_succ (ha.trans_lt hm),Nat.succ_sub_succ_eq_sub]
        exact h₁ _ (by omega)
    rw [hr,←he]

end A379442.Run
end
noncomputable section
namespace A379442.Run
open A379442.Pack A379442.Action
variable {s m i j k q : ℕ} {F : ℕ → ℕ}

def wave (F : ℕ→ℕ) (x : ℝ) := val (F (idx x))

lemma rise_small (h : j < 56) :
    rise F m s k j = risen F s k j := by
  rw [rise,show Nat.ble 56 j = false by rw [←Bool.not_eq_true,Nat.ble_eq];omega,cond_false]

lemma rise_flat (hs : slideOK m s = true) (hF : Flat F m) (hk : 0 < k) :
    Flat (rise F m s k) (grow m s) := by
  intro j hj
  rcases hj.eq_or_lt with h|h
  · rw [h,rise,Nat.ble_eq_true_of_le le_rfl,cond_true]
  rw [rise_small h]
  exact (slide_valid hs hF hk (by decide : 55 ≤ 55)).1 j (by omega)

lemma rise_eq_zero (hs : slideOK m s = true) (hF : Flat F m) (hk : 0 < k) :
    rise F m s k 0 = grow (F 0) s := by
  rw [rise_small (by decide)]
  exact (slide_valid hs hF hk (by decide : 0 ≤ 55)).2.2.1 rfl

lemma rise_eq_succ (hs : slideOK m s = true) (hF : Flat F m) (hk : 0 < k)
    (hj : j < 56) (hl : 0 < j) :
    rise F m s k j = F j + frac (bothBins (rise F m s k) j k) s true := by
  have he := (slide_valid hs hF hk (by omega : j ≤ 55)).2.2.2 hl
  rw [rise_small hj,he]
  simp only [bothBins,Nat.sub_eq]
  rw [rise_small (by omega : j-k < 56),rise_small (by omega : j-k-1 < 56)]

lemma grow_bound (hs : slideOK m s = true) (hF : Flat F m) (hq : q.Prime)
    {x : ℝ} (hx : 0 < x) :
    F (idx x) + frac (rise F m s q.log2 (idx (x/q))) s true ≤ rise F m s q.log2 (idx x) := by
  have ht : scale < s := by
    simp only [slideOK,Nat.add_eq,Bool.and_eq_true,Nat.ble_eq] at hs
    omega
  have hk : 0 < q.log2 := (Nat.le_log2 hq.ne_zero).mpr hq.two_le
  have hv := rise_flat hs hF hk
  rcases lt_or_ge (idx x) 56 with hj|hj
  · have hi := idx_log hq.pos
    rcases Nat.eq_zero_or_pos (idx x) with hz|hz
    · have he : idx (x/q) = 0 := by have := idx_cut hx hj hi.1;omega
      rw [he,hz,rise_eq_zero hs hF hk]
      exact grow_cost ht le_rfl le_rfl
    have hh := twoSlots (rise F m s q.log2) hx hj hi.1 hi.2
    rw [rise_eq_succ hs hF hk hj hz]
    exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.div_le_div_right (Nat.mul_le_mul_left _ hh)) 1) _
  have he : rise F m s q.log2 (idx x) = grow m s := by rw [rise,Nat.ble_eq_true_of_le hj,cond_true]
  rw [he]
  exact grow_cost ht (hF _ (idx_max _)) (hv _ (idx_max _))

lemma rise_successor (hs : slideOK m (safeRoot q) = true) (hF : Flat F m) (hq : q.Prime) :
    successor (wave F) q (wave (rise F m (safeRoot q) q.log2)) := by
  refine ⟨fun _ _ ↦ val_nonneg _,?_⟩
  intro x hx
  have hh := val_monotone (grow_bound hs hF hq hx)
  rw [val_add] at hh
  exact (add_le_add le_rfl (frac_upper _ (root_pos q) (safeRoot_le hq.pos))).trans hh

end A379442.Run
end
namespace A379442.Run
open A379442.Pack
def atSamples (F : ℕ→ℕ) (R : ℕ) : List ℕ→ℕ
 | [] => 0
 | d::ds => Nat.add (F (slot R (Nat.mul d d))) (atSamples F R ds)
def amount (F : ℕ→ℕ) (R : ℕ) (ds : List ℕ) :=
  frac (atSamples F R ds) (safeRoot R) true
def pairEntry (F : ℕ→ℕ) (j k : ℕ) :=
  let u := Nat.add j k
  Nat.add (top (F (cap 56 u)) (F (cap 56 (Nat.add u 1)))) (bothBins F j k)
def pairSamples (F : ℕ→ℕ) (R k : ℕ) : List ℕ→ℕ
 | [] => 0
 | d::ds => Nat.add (pairEntry F (slot R (Nat.mul d d)) k) (pairSamples F R k ds)
def pairAmount (F : ℕ→ℕ) (R k : ℕ) (ds : List ℕ) :=
  frac (pairSamples F R k ds) (safeRoot R) true

end A379442.Run
noncomputable section
namespace A379442.Run
open A379442.Pack A379442.Action
variable {n R p q d m k : ℕ} {x y L c : ℝ} {f : ℝ→ℝ} {F : ℕ→ℕ} {ds : List ℕ}

lemma samples_eq (F : ℕ→ℕ) (R : ℕ) (ds : List ℕ) :
    several ds (wave F) R = val (atSamples F R ds) := by
  induction ds with
  | nil => simp [several,atSamples,val]
  | cons d ds ih =>
    have he : several (d::ds) (wave F) R =
        wave F ((R:ℝ)/(d:ℝ)^2) + several ds (wave F) R := by simp [several]
    rw [he,ih,wave,atSamples,Nat.add_eq,val_add,slot_eq,Nat.mul_eq,Nat.cast_mul,sq]

lemma local_shift (hr : 0 < R) (hu : R < 2^28) (hd : d ∣ R) :
    let x := (R:ℝ)/(d:ℝ)^2
    0 < x ∧ 1 ≤ 2^28*x ∧ idx x < 56 := by
  have hp := Nat.pos_of_dvd_of_pos hd hr
  have hl := Nat.le_of_dvd hr hd
  have h₁ : (d:ℝ)^2 ≤ 2^28 * R := by
    rw [sq]
    exact_mod_cast Nat.mul_le_mul (hl.trans hu.le) hl
  have h₂ : (R:ℝ)/(d:ℝ)^2 ≤ R := div_le_self (by positivity)
    (one_le_pow₀ (by exact_mod_cast hp))
  have h₃ : (R:ℝ) < 2^28 := by exact_mod_cast hu
  refine ⟨by positivity,?_,?_⟩
  · rw [←mul_div_assoc,one_le_div (by positivity)]
    exact h₁
  apply Nat.lt_succ_of_le
  rw [idx_lt (by positivity) (by decide)]
  linarith

lemma pair_entry_le (F : ℕ→ℕ) (hx : 0 < x) (hs : 1 ≤ 2^28*x) (hh : idx x < 56)
    (hy : 2^k ≤ y) (ht : y < 2^(k+1)) :
    val (F (idx (x*y))) + val (F (idx (x/y))) ≤ val (pairEntry F (idx x) k) := by
  simp only [pairEntry,Nat.add_eq,val_add,cap_eq]
  apply add_le_add _ (val_monotone (twoSlots _ hx hh hy ht))
  apply val_monotone
  rw [top_eq]
  rcases idx_mul hx hs hy ht with h|h <;> rw [h]
  · exact le_max_left _ _
  exact le_max_right _ _

lemma pair_samples_le (F : ℕ→ℕ) (hr : 0 < R) (hu : R < 2^28) (hd : ∀ d ∈ ds, d ∣ R)
    (hy : 2^k ≤ y) (ht : y < 2^(k+1)) :
    several ds (wave F) (R*y) + several ds (wave F) (R/y) ≤ val (pairSamples F R k ds) := by
  induction ds with
  | nil => simp [several,pairSamples,val]
  | cons d ds ih =>
    have h₀ := ih (fun a ha ↦ hd a (List.mem_cons_of_mem d ha))
    obtain ⟨hx,hs,hh⟩ := local_shift hr hu (hd d (by simp))
    have h₁ := pair_entry_le F hx hs hh hy ht
    have he : ∀ z, several (d::ds) (wave F) z =
        wave F (z/(d:ℝ)^2) + several ds (wave F) z := fun _ ↦ by simp [several]
    rw [he,he,pairSamples,Nat.add_eq,val_add,slot_eq,Nat.mul_eq,Nat.cast_mul,←sq (d:ℝ),
      show R*y/(d:ℝ)^2 = R/(d:ℝ)^2*y by ring,
      show (R:ℝ)/y/(d:ℝ)^2 = R/(d:ℝ)^2/y by ring]
    unfold wave at h₀ ⊢
    linarith

lemma amount_valid (hr : 0 < R) (hb : bound n R f c (several ds (wave F))) :
    |error n R f c R| ≤ val (amount F R ds) := by
  have h := hb R (by positivity)
  rw [samples_eq] at h
  exact ((le_div_iff₀' (by positivity : 0 < √(R:ℝ))).mpr h).trans
    (frac_upper _ (root_pos R) (safeRoot_le hr))

lemma pair_valid (hr : 0 < R) (hu : R < 2^28) (hd : ∀ d ∈ ds, d ∣ R)
    (hy : 2^k ≤ y) (ht : y < 2^(k+1)) (hb : bound n R f c (several ds (wave F))) :
    |error n R f c (R*y)| + |error n R f c (R/y)| / y ≤ val (pairAmount F R k ds) / √y := by
  have hy' : 0 < y := lt_of_lt_of_le (by positivity) hy
  have h₁ := hb (R*y) (by positivity)
  have h₂ := hb (R/y) (by positivity)
  have hh := (add_le_add h₁ h₂).trans (pair_samples_le F hr hu hd hy ht)
  rw [Real.sqrt_mul (by positivity),Real.sqrt_div (by positivity)] at hh
  rw [le_div_iff₀ (by positivity)]
  apply le_trans _ (frac_upper _ (root_pos R) (safeRoot_le hr))
  rw [le_div_iff₀ (by positivity)]
  apply le_trans _ hh
  apply le_of_eq
  rw [add_mul,add_mul]
  congr 1
  · ring
  rw [show y=(√y)^2 from (Real.sq_sqrt hy'.le).symm] at *
  simp only [Real.sqrt_sq (Real.sqrt_nonneg _)] at *
  field_simp

end A379442.Run
end
noncomputable section
namespace A379442.Run
open A379442.Pack A379442.Action A379442.Sieve
variable {n R q k : ℕ} {x L c b u : ℝ} {f : ℝ→ℝ} {F : ℕ→ℕ} {ds : List ℕ}

lemma lift_error (hs : endsAt f L) (hx : 0 < x) (hq : q.Prime)
    (hn : ¬q ∣ n) (hw : ¬q ∣ R) (c : ℝ) :
    error n (R*q) f c (x*q) + error n (R*q) f c x / q =
    error n R f c (x*q) + error n R f c (x/q) / q := by
  have hp := hq.pos
  rw [insert_eq hs (by positivity : 0 < x*q) hq hn hw,
      insert_eq hs hx hq hn hw,remove_eq hs (by positivity : 0 < x*q) hq hn hw,
      remove_eq hs (by positivity : 0 < x/q) hq hn hw,
      show x*q/(q:ℝ)^2 = x/q by field_simp,mul_div_cancel_right₀ _ (by positivity : (q:ℝ) ≠ 0),
      show x/q/q = x/(q:ℝ)^2 by ring]
  ring

lemma price (h : q.Prime) (a : ℝ) :
    a * √q / q = a / √q := by
  have hq := h.pos
  field_simp
  rw [Real.sq_sqrt (by positivity)]

lemma block_bound (hr : 0 < R) (hs : endsAt f L) (hq : q.Prime)
    (hn : ¬q ∣ n) (hw : ¬q ∣ R)
    (hp : |error n R f c ((R:ℝ)*q)| + |error n R f c ((R:ℝ)/q)| / q ≤ u / √q)
    (hb : bound n (R*q) f c (fun _ ↦ b*√(R*q:ℕ))) :
    |error n (R*q) f c (R*q:ℕ)| ≤ (u+b)/√q := by
  have hq' := hq.pos
  have he := hb R (by positivity)
  rw [Nat.cast_mul,Real.sqrt_mul (by positivity)] at he
  have hh : |error n (R*q) f c R| ≤ b * √q := by
    apply le_of_mul_le_mul_left _ (show 0 < √(R:ℝ) by positivity)
    exact he.trans_eq (by ring)
  rw [Nat.cast_mul,eq_sub_of_add_eq (lift_error hs (by positivity : 0 < (R:ℝ)) hq hn hw c),
    add_div]
  apply (abs_sub _ _).trans
  apply add_le_add
  · apply (abs_add_le _ _).trans
    rw [abs_div,abs_of_pos (by positivity : 0 < (q:ℝ))]
    exact hp
  rw [abs_div,abs_of_pos (by positivity : 0 < (q:ℝ)),←price hq b]
  exact div_le_div_of_nonneg_right hh (by positivity)

lemma single_bound (hr : 0 < R) (hs : endsAt f L) (hq : q.Prime)
    (hn : ¬q ∣ n) (hw : ¬q ∣ R)
    (hp : |error n R f c R| ≤ u) (h₀ : 0 ≤ b)
    (hb : bound n R f c (fun _ ↦ b*√R)) :
    |error (n*q) R f (c*q/(q+1:ℝ)) R| ≤ u+b/(√q-1) := by
  have hq' := hq.pos
  let z := error (n*q) R f (c*q/(q+1:ℝ)) ((R:ℝ)/q)
  have hh := uniform_exclude hs hq hn hw hb (by positivity) le_rfl
    ((R:ℝ)/q) (by positivity)
  rw [Real.sqrt_div (by positivity)] at hh
  have he : |z| / q ≤ b/(√q-1) := by
    rw [div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ (show 0 < √(R:ℝ) by positivity)
    have hv := mul_le_mul_of_nonneg_right hh (Real.sqrt_nonneg q)
    rw [mul_right_comm,div_mul_cancel₀ _ (by positivity : 0 < √(q:ℝ)).ne'] at hv
    apply hv.trans_eq
    rw [div_mul_eq_mul_div,mul_assoc,Real.mul_self_sqrt (by positivity)]
    ring
  have h₁ := remove_eq hs (by positivity : 0 < (R:ℝ)) hq hn hw c
  rw [eq_sub_of_add_eq h₁.symm]
  apply (abs_sub _ _).trans
  rw [abs_div,abs_of_pos (by positivity : 0 < (q:ℝ))]
  exact add_le_add hp he

end A379442.Run
end
namespace A379442.Run
open A379442.Pack
structure Node where
  g : Bucket
  r : ℕ
  qs : List ℕ
  ds : List ℕ
  f : ℕ → ℕ
  m : ℕ
  b : ℕ
  c : ℕ

def start (g : Bucket) (E : ℕ→ℕ) (h : ℕ) : Node :=
  let F := initial E h
  let m := peak F 0 56
  let d := safeRoot g.w
  ⟨g,g.w,[],[1],F,m,frac m d true,frac (Nat.mul g.ds.length g.c) d true⟩

def cost2 (a q : ℕ) := frac (Nat.mul 2 a) (Nat.sub (safeRoot q) scale) true
def advance (a : Node) (q : ℕ) : Node :=
  match a with
  | ⟨g,r,Q,D,f,m,b,c⟩ =>
    let s := safeRoot q
    ⟨g,Nat.mul r q,q::Q,D ++ D.map (Nat.mul q),rise f m s (Nat.log2 q),
      grow m s,cost2 b q,cost2 c q⟩
end A379442.Run
noncomputable section
namespace A379442.Run
open A379442.Pack A379442.Action A379442.Sieve A379442.Numerical
variable {g : Bucket} {p q n W R t m b a : ℕ}
  {ds : List ℕ} {F E : ℕ→ℕ} {z : Node} {x y : ℝ}

def good (n W : ℕ) (D : ℝ → ℝ) :=
  ∀ p : ℕ, p.Prime → ∀ x, 0 < x → bound n W (K p x) (rho n * main p x) D

structure Prepared (g : Bucket) : Prop where
  base : g.which = 1 ∨ g.which.Prime
  sq : Squarefree g.w
  seed : accurate g (g.which*g.w) 1
  mask : Wheel g.which g.w (g.which*g.w) 1 g.ds

structure Sound (z : Node) : Prop where
  seed : Prepared z.g
  pos : 0 < z.r
  base_dvd : z.g.w ∣ z.r
  samples : ∀ d ∈ z.ds, d ∣ z.r
  dirs : ∀ p, ¬p ∣ z.r → Directions p z.g.which z.g.w z.qs z.g.which z.r
  cap : Flat z.f z.m
  count_pos : 0 < z.c
  count : envelope z.g.which z.r (rho z.g.which) (fun _ ↦ val z.c*√z.r)
  major : good z.g.which z.r (fun _ ↦ val z.b*√z.r)
  wavebound : ∃ t, t ∣ z.g.which*z.r ∧ Wheel z.g.which z.r t z.g.w z.ds ∧
    good t z.g.w (wave z.f)

lemma good.fuse (hw : Wheel n R t W ds) {D : ℝ→ℝ} (hb : good t W D) :
    good n R (several ds D) := by
  intro p hp x hx
  exact hw.fuse (kernel_stop _ _) (hb p hp x hx)

lemma good.remove (hq : q.Prime) (hn : ¬q ∣ n) (hw : ¬q ∣ W)
    (hb : good n W (wave F)) (hs : slideOK m (safeRoot q) = true) (hf : Flat F m) :
    good (n*q) W (wave (rise F m (safeRoot q) q.log2)) := by
  intro p hp x hx
  have hh := rise_successor hs hf hq
  rw [rho_step hq hn,show rho n*q/(q+1:ℝ)*main p x =
      rho n*main p x*q/(q+1:ℝ) by ring]
  exact remove_bound (kernel_stop _ _) hq hn hw (hb p hp x hx) hh.1 hh.2

lemma frac_pos (a b : ℕ) : 0 < frac a b true := Nat.succ_pos _

lemma frac_root (a : ℕ) (hq : 0 < q) :
    val a ≤ val (frac a (safeRoot q) true)*√q :=
  (div_le_iff₀ (by positivity)).mp (frac_upper a (root_pos q) (safeRoot_le hq))

lemma point_sound (h : Prepared g) (hf : Flat F m) (hu : good g.which g.w (wave F))
    {b c : ℕ} (hb : val m ≤ val b * √g.w) (hc : val (g.ds.length*g.c) ≤ val c * √g.w)
    (hz : 0 < c) :
    Sound ⟨g,g.w,[],[1],F,m,b,c⟩ := by
  have hw := Nat.pos_of_ne_zero h.sq.ne_zero
  refine ⟨h,hw,dvd_refl _,?_,fun _ _ ↦ Directions.base,hf,hz,?_,?_,
    ⟨g.which,dvd_mul_right _ _,Wheel.base _ _,hu⟩⟩
  · intro d hd
    change d ∈ [1] at hd
    simp only [List.mem_singleton] at hd
    rw [hd]
    exact one_dvd _
  · intro B x hx hB i
    apply (h.mask.uniform h.seed.2.1 B x hx hB i).trans
    rw [val_mul] at hc
    exact mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)
  intro p hp x hx t ht
  exact (hu _ hp _ hx t ht).trans ((val_monotone (hf _ (idx_max t))).trans hb)

lemma start_sound (h : Prepared g) (he : envelope g.which g.w (rho g.which) (wave E))
    (v : ℕ) : Sound (start g E v) := by
  have hw := Nat.pos_of_ne_zero h.sq.ne_zero
  have hf : Flat (initial E v) (peak (initial E v) 0 56) :=
    fun j hj ↦ peak_ge _ (Nat.zero_le j) (by omega)
  have hu : good g.which g.w (wave (initial E v)) := by
    intro p hp x hx
    exact envelope_bound (p:=p) (by exact_mod_cast hp.pos) hx he (initial_window E v)
  exact point_sound h hf hu (frac_root _ hw) (frac_root _ hw) (frac_pos _ _)

lemma cost2_bound (h : scale < safeRoot q) (hc : q ≤ p) (a : ℕ) :
    2*val a/(√p-1) ≤ val (cost2 a q) := by
  have hn := Nat.sub_pos_of_lt h
  have hv : val (safeRoot q - scale) ≤ √p-1 := by
    have hq : 0 < q := by
      by_contra! hu
      have he : safeRoot 0 = scale := by decide +kernel
      rw [show q=0 by omega,he] at h
      omega
    have hh : val (safeRoot q) ≤ √p :=
      (safeRoot_le hq).trans (Real.sqrt_le_sqrt (by exact_mod_cast hc))
    have he : val scale = 1 := by norm_num [val,scale]
    rw [val,Nat.cast_sub h.le,sub_div]
    exact sub_le_sub hh he.ge
  have hu := frac_upper (2*a) hn hv
  rw [val_mul,Nat.cast_two] at hu
  exact hu

lemma advance_sound (hs : Sound z) (hq : q.Prime) (hn : ¬q ∣ z.g.which)
    (hw : ¬q ∣ z.r) (ht : slideOK z.m (safeRoot q) = true) : Sound (advance z q) := by
  cases z with
  | mk g R Q D F m b c =>
    have hk : 0 < q.log2 := (Nat.le_log2 hq.ne_zero).mpr hq.two_le
    have hu : scale < safeRoot q := by
      simp only [slideOK,Nat.add_eq,Bool.and_eq_true,Nat.ble_eq] at ht
      omega
    obtain ⟨t,h₁,h₂,h₃⟩ := hs.wavebound
    have hd : ¬q ∣ g.w := fun h ↦ hw (dvd_trans h hs.base_dvd)
    have ho : ¬q ∣ t := fun h ↦ (hq.dvd_mul.mp (dvd_trans h h₁)).elim hn hw
    refine ⟨hs.seed,Nat.mul_pos hs.pos hq.pos,dvd_mul_of_dvd_left hs.base_dvd q,?_,?_,
      rise_flat ht hs.cap hk,frac_pos _ _,merged_count hs.count hq hn hw (val_nonneg _)
        (cost2_bound hu le_rfl _),?_,⟨t*q,?_,h₂.adjoin hq ho hd,h₃.remove hq ho hd ht hs.cap⟩⟩
    · intro v hv
      change v ∈ D ++ D.map (q*·) at hv
      rcases List.mem_append.mp hv with h|h
      · exact dvd_mul_of_dvd_left (hs.samples _ h) q
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp h
      rw [mul_comm q]
      exact mul_dvd_mul (hs.samples d hd) (dvd_refl _)
    · intro p hp
      change ¬p ∣ R*q at hp
      exact Directions.insert (hs.dirs p (fun h ↦ hp (dvd_mul_of_dvd_left h q))) hq hn hw
        (fun he ↦ hp (dvd_mul_of_dvd_right (dvd_of_eq he.symm) R))
    · intro p hp x hx
      exact uniform_adjoin (kernel_stop _ _) hq hn hw (hs.major p hp x hx) (val_nonneg _)
        (cost2_bound hu le_rfl _)
    change t*q ∣ g.which*(R*q)
    rw [←mul_assoc]
    exact mul_dvd_mul h₁ (dvd_refl _)

end A379442.Run
end
namespace A379442.Run
open A379442.Pack

def denFor (p : ℕ) := cond (Nat.beq p 1) 1 (Nat.add p 1)
def densityLo (n d : ℕ) := roundDiv (Nat.mul n 607927099000000) d false
def densityHi (n d : ℕ) := roundDiv (Nat.mul n 607927105000000) d true
def dlo (p : ℕ) := densityLo p (denFor p)
def dhi (p : ℕ) := densityHi p (denFor p)
def objective : ℕ→ℕ
 | 2 => 45391890058666
 | 3 => 113986331062500
 | 5 => 253302957916666
 | _ => 223413208882500
def stopping (p : ℕ) := cond (Nat.beq p 1) 367035986021250 (objective p)
def capPrime (p : ℕ) :=
  Nat.div (Nat.mul (dlo p) (Nat.sub (logarithm p false) 1250100000000000)) scale

end A379442.Run

noncomputable section
namespace A379442.Run
open A379442.Pack A379442.Action A379442.Sieve A379442.Numerical
variable {n d p q : ℕ} {a x : ℝ}

lemma den_pos (p : ℕ) : 0 < denFor p := by
  unfold denFor
  cases Nat.beq p 1 <;> simp

lemma density_ratio (n : ℕ) (hd : 0 < d) :
    enclosed (densityLo n d) (densityHi n d) (rho 1 * n / d) := by
  have h₀ := side.scale_mul (show side false _ _ from rho_basel.1) n hd
  have h₁ := side.scale_mul (show side true _ _ from rho_basel.2) n hd
  rw [show rho 1*n/d = n/d*rho 1 by ring]
  exact ⟨h₀,h₁⟩

lemma rho_id (hp : p = 1 ∨ p.Prime) : rho p = rho 1 * p / (denFor p:ℝ) := by
  rcases hp with rfl|h
  · simp [denFor]
  have h₀ := rho_step h (n:=1) (fun hd ↦ h.ne_one (Nat.eq_one_of_dvd_one hd))
  have he : Nat.beq p 1 = false := by rw [←Bool.not_eq_true,Nat.beq_eq];exact h.ne_one
  rw [one_mul] at h₀
  rw [denFor,he,cond_false,Nat.add_eq,Nat.cast_add,Nat.cast_one,h₀]

lemma density_pair (hp : p = 1 ∨ p.Prime) : enclosed (dlo p) (dhi p) (rho p) := by
  rw [rho_id hp]
  exact density_ratio _ (den_pos _)

lemma density_pos (hp : p.Prime) : 0 < dlo p := by
  have he : Nat.beq p 1 = false := by rw [←Bool.not_eq_true,Nat.beq_eq];exact hp.ne_one
  rw [dlo,densityLo,denFor,he,cond_false]
  simp only [roundDiv,cond_false,Nat.add_eq,add_zero,Nat.mul_eq,divNatEq]
  exact Nat.div_pos (calc
    p + 1 ≤ p * 2 := by have := hp.pos;omega
    _ ≤ p * 607927099000000 := Nat.mul_le_mul_left _ (by decide)) (Nat.succ_pos _)

lemma rho_mono (hp : p.Prime) (hq : q.Prime) (hl : q ≤ p) : rho q ≤ rho p := by
  have hh : (q:ℝ) ≤ p := by exact_mod_cast hl
  rw [rho_prime hq,rho_prime hp,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ (6:ℝ)/Real.pi^2 by positivity)]

lemma pbig_log (hp : 7 ≤ p) : 0 ≤ Real.log p - 5/4 - 1/10000 := by
  linarith [log7_low hp]

lemma cap_prime (hp : p.Prime) (hl : q ≤ p) (h : 7 ≤ q) :
    val (capPrime q) ≤ rho p * (reserve p - 1/10000) := by
  have hq : 0 < q := by omega
  have hv : val (dlo q) ≤ rho p := by
    apply (density_ratio q (den_pos q)).1.trans
    have he : Nat.beq q 1 = false := by rw [←Bool.not_eq_true,Nat.beq_eq];omega
    have hh : (q:ℝ) ≤ p := by exact_mod_cast hl
    rw [denFor,he,cond_false,Nat.add_eq,Nat.cast_add,Nat.cast_one,rho_prime hp, rho_one,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ (6:ℝ)/Real.pi^2 by positivity)]
  have hm : val (logarithm q false - 1250100000000000) ≤ Real.log p - 5/4 - 1/10000 := by
    have he := (log_bound hq).1
    have ht := Real.log_le_log (by exact_mod_cast hq : (0:ℝ) < q)
      (by exact_mod_cast hl : (q:ℝ) ≤ p)
    by_cases ha : 1250100000000000 ≤ logarithm q false
    · have hu : val (logarithm q false - 1250100000000000) =
          val (logarithm q false) - 12501/10000 := by
        rw [val,val,Nat.cast_sub ha]
        norm_num [scale]
        ring
      rw [hu]
      linarith
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge ha),show val 0 = 0 by simp [val]]
    exact pbig_log (h.trans hl)
  have hr : reserve p = Real.log p - 5/4 := by
    unfold reserve
    split_ifs <;> first | rfl | omega
  rw [hr]
  exact (scaled_floor _ _).trans (mul_le_mul hv hm
    (val_nonneg _) (by linarith [(rho_range hp).1]))

lemma objective_small (hp : p = 2 ∨ p = 3 ∨ p = 5) :
    val (objective p) ≤ rho p * (reserve p - 1/10000) := by
  have h₀ : rho 1 = 6 / Real.pi^2 := rho_one
  have h := rho_basel.1
  rw [h₀] at h
  rcases hp with rfl|rfl|rfl
  all_goals
    rw [rho_prime (by norm_num)]
    norm_num [objective,reserve,val,scale] at h ⊢
    linarith

lemma stopping_big (hp : p.Prime) (hl : 7 ≤ p) :
    val (stopping 1) ≤ rho p * (reserve p - 1/10000) := by
  have hr : reserve p = Real.log p - 5/4 := by unfold reserve;split_ifs <;> first | rfl | omega
  have h₁ := (density_pair (Or.inr (by norm_num : Nat.Prime 7))).1
  have hm := h₁.trans (rho_mono hp (by norm_num) hl)
  have hn : 69/100 ≤ Real.log p - 5/4 - 1/10000 := by linarith [log7_low hl]
  rw [hr]
  apply le_trans _ (mul_le_mul hm hn (by norm_num) (by linarith [(rho_range hp).1]))
  rw [show dlo 7 = 531936211625000 by decide +kernel]
  norm_num [stopping,val,scale]

lemma objective_big (hl : 7 ≤ p) (ha : 0 ≤ a) (hc : a ≤ val (objective 1)) :
    a+a/(√p-1) ≤ val (stopping 1) := by
  have hs : (264:ℝ)/100 ≤ √p :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr
      (by have : (7:ℝ) ≤ p := by exact_mod_cast hl
          linarith)
  have hp : a/(√p-1) ≤ 61*a/100 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hs ha]
  norm_num [stopping,objective,val,scale] at hc ⊢
  linarith

end A379442.Run
end
noncomputable section
namespace A379442.Run
open A379442.Pack A379442.Action A379442.Sieve A379442.Numerical
variable {p n R q t W j A v : ℕ} {z : Node} {x y b u : ℝ} {ds : List ℕ}

def atError (p n R : ℕ) (x : ℝ) :=
  |error n R (K p x) (rho n * main p x) R|

def fits (n p : ℕ) := (n = 1 ∧ 7 ≤ p) ∨ (n = p ∧ (p = 2 ∨ p = 3 ∨ p = 5))

lemma row_from_cost (hp : p.Prime) (hr : 0 < R) (he : Numerical.regular p R) (hj : 0 < j)
    (hu : atError p p R ((j:ℝ)/R) ≤ rho p * (model p ((j:ℝ)/R) - 1/10000)) :
    row p R A v j := by
  apply row_bound hp hr he hj
  unfold atError error Action.main at hu
  linarith [(abs_le.mp hu).1]

lemma row_from_estimate (hp : p.Prime) (hr : 0 < R) (he : Numerical.regular p R) (hj : 0 < j)
    (hu : atError p p R ((j:ℝ)/R) ≤ rho p * (reserve p - 1/10000)) :
    row p R A v j :=
  row_from_cost hp hr he hj (hu.trans (mul_le_mul_of_nonneg_left
    (sub_le_sub (bound_model hp (by positivity)) le_rfl) (by linarith [(rho_range hp).1])))

lemma global_error (hr : 0 < R) (hp : p.Prime) (hx : 0 < x)
    (hf : good n R (fun _ ↦ b*√R)) : atError p n R x ≤ b := by
  have ht := hf p hp x hx R (by positivity)
  rw [mul_comm b] at ht
  exact le_of_mul_le_mul_left ht (by positivity)

lemma generic_error (hp : p.Prime) (hx : 0 < x)
    (hr : 0 < R) (hw : ¬p ∣ R) (hb : 0 ≤ b)
    (hf : good 1 R (fun _ ↦ b*√R)) (he : atError p 1 R x ≤ u) :
    atError p p R x ≤ u + b/(√p-1) := by
  have hn : ¬p ∣ 1 := fun h ↦ hp.ne_one (Nat.eq_one_of_dvd_one h)
  have hh := single_bound hr (kernel_stop p x) hp hn hw he hb (hf p hp x hx)
  have h₁ : rho 1 * main p x * p / (p+1:ℝ) = rho (1*p) * main p x := by
    rw [rho_step hp hn];ring
  rw [h₁,one_mul] at hh
  exact hh

lemma anywhere (hp : p.Prime) (hn : fits n p) (hx : 0 < x)
    (hr : 0 < R) (hw : ¬p ∣ R) (hb : 0 ≤ b)
    (hf : good n R (fun _ ↦ b*√R)) (hc : b ≤ val (objective n)) :
    atError p p R x ≤ rho p * (reserve p - 1/10000) := by
  have hh := global_error hr hp hx hf
  rcases hn with ⟨rfl,hn⟩|⟨rfl,hn⟩
  · exact (generic_error hp hx hr hw hb hf hh).trans
      ((objective_big hn hb hc).trans (stopping_big hp hn))
  exact hh.trans (hc.trans (objective_small hn))

lemma Wheel.raised (hw : Wheel n R t W ds) (hq : q.Prime) (hn : ¬q ∣ t) (hx : ¬q ∣ W) :
    Wheel (n*q) R (t*q) W ds := by
  suffices H : Wheel (n*q) R (t*q) W ds ∧ ¬q ∣ n by exact H.1
  induction hw with
  | base => exact ⟨Wheel.base _ _,hn⟩
  | @next n W u t X ds hu hm hW _ ih =>
    obtain ⟨h₁,h₂⟩ := ih hn hx
    have h₄ : ¬ q ∣ u := fun h ↦ h₂ (dvd_mul_of_dvd_right h n)
    have h₅ : ¬ u ∣ q := fun h ↦ h₄ (by rw [(Nat.prime_dvd_prime_iff_eq hu hq).mp h])
    have h₆ : ¬ u ∣ n*q := fun h ↦ (hu.dvd_mul.mp h).elim hm h₅
    rw [mul_right_comm n u q] at h₁
    exact ⟨Wheel.next hu h₆ hW h₁,fun h ↦ h₂ (dvd_mul_of_dvd_left h u)⟩

lemma Sound.focus (h : Sound z) (hp : p.Prime) (hx : 0 < x) :
    atError p z.g.which z.r x ≤ val (amount z.f z.r z.ds) := by
  obtain ⟨_,_,hw,hf⟩ := h.wavebound
  exact amount_valid h.pos (hf.fuse hw p hp x hx)

lemma Sound.focus_prime (h : Sound z) (hn : z.g.which = 1)
    (hp : p.Prime) (hw : ¬p ∣ z.r) (hx : 0 < x) (hs : slideOK z.m (safeRoot p) = true) :
    atError p p z.r x ≤ val (amount (rise z.f z.m (safeRoot p) p.log2) z.r z.ds) := by
  obtain ⟨t,ht,hwheel,hf⟩ := h.wavebound
  have hd : ¬ p ∣ z.g.w := fun h' ↦ hw (dvd_trans h' h.base_dvd)
  rw [hn,one_mul] at ht
  have ho : ¬ p ∣ t := fun h' ↦ hw (dvd_trans h' ht)
  have hh := (hf.remove hp ho hd hs h.cap).fuse (hwheel.raised hp ho hd)
  rw [hn,one_mul] at hh
  exact amount_valid h.pos (hh p hp x hx)

end A379442.Run
end
namespace A379442.Run
open A379442.Pack

def possible (q : ℕ) :=
  cond (Nat.ble q 37) (decide (Nat.Prime q)) (Nat.beq (Nat.gcd q 7420738134810) 1)

def feeAt (i : ℕ) :=
  Nat.div (Nat.mul (dlo 2) (Nat.sub (lowCredit i) (Nat.add (lowCost i) 100000000000))) scale

def seekLeft (U : ℕ) : ℕ→ℕ
 | 0 => 0
 | k+1 => cond (Nat.ble U (feeAt (Nat.add k 1))) (Nat.add k 1) (seekLeft U k)

def seekRight (U : ℕ) : ℕ→ℕ
 | 0 => 0
 | k+1 =>
   let i := Nat.sub 64 k
   cond (Nat.ble U (feeAt i)) i (seekRight U k)

def lowerGate (p R U : ℕ) :=
  cond (Nat.beq p 2) (Nat.add (Nat.div (Nat.mul R (seekLeft U 24)) 16) 1) 1
def upperGate (p R U : ℕ) :=
  cond (Bool.and (Nat.beq p 2) (Nat.ble U 78219953404666))
    (Nat.div (Nat.add (Nat.mul R (seekRight U 33)) 15) 16) 0

def single (z : Node) (p x y : ℕ) : Job :=
  match z with
  | ⟨g,r,Q,_,_,_,_,c⟩ =>
    let generic := Nat.beq g.which 1
    ⟨g,p,r,dlo p,dhi p,cond generic (grow c (safeRoot p)) c,x,y,cond generic (p::Q) Q⟩

def trimmed (z : Node) (p U : ℕ) :=
  scan (single z p 0 0) (upperGate p z.r U) 128 (lowerGate p z.r U)

def extra (b q : ℕ) := frac b (Nat.sub (safeRoot q) scale) true
def hurdle (z : Node) (p : ℕ) :=
  amount (rise z.f z.m (safeRoot p) (Nat.log2 p)) z.r z.ds

def generic (z : Node) (U : ℕ) : ℕ→ℕ→Bool
 | 0,_ => false
 | k+1,p =>
   let a := capPrime p
   let b := Bool.and (Nat.ble (Nat.add 1 scale) (safeRoot p)) (Nat.ble (Nat.add U (extra z.b p)) a)
   let c := Bool.and (slideOK z.m (safeRoot p)) (Nat.ble (hurdle z p) a)
   let d := Bool.or c (Bool.and (Nat.ble (Nat.add 1 scale) (safeRoot p)) (trimmed z p 0))
   let more := generic z U k (Nat.add p 1)
   cond (possible p)
     (Bool.or b (Bool.and (Bool.or (Nat.beq (Nat.mod z.r p) 0) d) more)) more

end A379442.Run
noncomputable section
namespace A379442.Run
open A379442.Pack A379442.Action A379442.Sieve A379442.Numerical
variable {p q i U k R j : ℕ} {z : Node}

lemma possible_prime (hp : p.Prime) : possible p = true := by
  unfold possible
  cases h : Nat.ble p 37
  · have h₀ : 37 < p := by
      rw [← Bool.not_eq_true,Nat.ble_eq] at h
      omega
    have h₁ : ¬ p ∣ 7420738134810 := by
      rw [show (7420738134810:ℕ)=2*3*5*7*11*13*17*19*23*29*31*37 by decide]
      simp only [hp.dvd_mul]
      have hh : ∀ t, 0 < t → t ≤ 37 → ¬ p ∣ t :=
        fun _ hu hl hd ↦ h₀.not_ge ((Nat.le_of_dvd hu hd).trans hl)
      push Not
      repeat' first | constructor | exact hh _ (by decide) (by decide)
    rw [cond_false,Nat.beq_eq]
    exact hp.coprime_iff_not_dvd.mpr h₁
  exact decide_eq_true hp

lemma extra_bound (hq : scale < safeRoot q) (hl : q ≤ p) (a : ℕ) :
    val a/(√p-1) ≤ val (extra a q) := by
  have hn := Nat.sub_pos_of_lt hq
  have he : 0 < q := by
    by_contra! hu
    rw [show q=0 by omega,show safeRoot 0=scale by decide +kernel] at hq
    omega
  have hs := (safeRoot_le he).trans (Real.sqrt_le_sqrt (by exact_mod_cast hl : (q:ℝ) ≤ p))
  apply frac_upper a hn
  have hv : val scale = 1 := by norm_num [val,scale]
  rw [val,Nat.cast_sub hq.le,sub_div]
  exact sub_le_sub hs hv.ge

lemma grow_price (hp : p.Prime) (hh : scale < safeRoot p) (a : ℕ) :
    val a * √p/(√p-1) ≤ val (grow a (safeRoot p)) := by
  have hr := Action.root_pos hp
  rw [show val a * √p/(√p-1) = val a + val a/(√p-1) by field_simp;ring]
  change _ ≤ val (a+extra a p)
  rw [val_add]
  exact add_le_add le_rfl (extra_bound hh le_rfl _)

lemma step_ready (g : Bucket) (R : ℕ) (Q : List ℕ) (c : ℕ) (hp : p.Prime)
    (hw : ¬p ∣ R) (hn : fits g.which p) (ht : g.which = 1 → scale < safeRoot p)
    (hd : Directions p g.which g.w Q g.which R)
    (hz : 0 < c) (hc : envelope g.which R (rho g.which) (fun _ ↦ val c*√R)) :
    Directions p g.which g.w (cond (Nat.beq g.which 1) (p::Q) Q) p R ∧
    0 < cond (Nat.beq g.which 1) (grow c (safeRoot p)) c ∧
    envelope p R (rho p)
      (fun _ ↦ val (cond (Nat.beq g.which 1) (grow c (safeRoot p)) c)*√R) := by
  rcases hn with ⟨h,_⟩|⟨h,_⟩
  · rw [h,show Nat.beq 1 1 = true by decide,cond_true,cond_true]
    rw [h] at hd hc
    have hh : ¬ p ∣ 1 := fun ha ↦ hp.ne_one (Nat.eq_one_of_dvd_one ha)
    refine ⟨?_,Nat.add_pos_left hz _,?_⟩
    · simpa using Directions.omitPrime hd hp hh hw
    simpa only [one_mul] using omit_count hc hp hh hw (val_nonneg _) (grow_price hp (ht h) c)
  rw [h,show Nat.beq p 1 = false by rw [←Bool.not_eq_true,Nat.beq_eq];exact hp.ne_one,
    cond_false,cond_false]
  rw [h] at hd hc
  exact ⟨hd,hz,hc⟩

lemma assemble (g : Bucket) (R : ℕ) (Q : List ℕ) (c a b : ℕ) (hp : p.Prime)
    (hr : 0 < R) (h : Prepared g) (hd : Directions p g.which g.w Q p R ∧ 0 < c ∧
      envelope p R (rho p) (fun _ ↦ val c*√R)) :
    Ready ⟨g,p,R,dlo p,dhi p,c,a,b,Q⟩ :=
  ⟨hp,hr,h.base,h.sq,density_pair (Or.inr hp),density_pos hp,h.seed,h.mask,hd.1,hd.2.1,hd.2.2⟩

lemma Sound.ready (hs : Sound z) (hp : p.Prime) (hw : ¬ p ∣ z.r)
    (hn : fits z.g.which p) (ht : z.g.which = 1 → scale < safeRoot p)
    (a b : ℕ) : Ready (single z p a b) := by
  cases z with
  | mk g R Q D F m u c =>
    exact assemble g R _ _ a b hp hs.pos hs.seed
      (step_ready g R Q c hp hw hn ht (hs.dirs p hw) hs.count_pos hs.count)

lemma fee_legal (hi : 0 < i) (hu : i ≤ 64) :
    val (feeAt i) ≤ rho 2 * (model 2 ((i:ℝ)/16) - 1/10000) := by
  have hd := (density_pair (Or.inr Nat.prime_two)).1
  have hn : 0 ≤ rho 2 := by linarith [(rho_range Nat.prime_two).1]
  have hh : val (lowCredit i - (lowCost i + 100000000000)) ≤ model 2 ((i:ℝ)/16) - 1/10000 := by
    by_cases hk : lowCost i + 100000000000 ≤ lowCredit i
    · have he : val (lowCredit i - (lowCost i + 100000000000)) =
        val (lowCredit i) - (val (lowCost i) + val 100000000000) := by
        rw [←val_add,val,val,val,Nat.cast_sub hk,sub_div]
      rw [he,show val 100000000000 = 1/10000 by norm_num [val,scale]]
      linarith [cut_loss hi hu]
    rw [Nat.sub_eq_zero_of_le (le_of_not_ge hk),show val 0 = 0 by simp [val]]
    have hu := bound_model (t:=(i:ℝ)/16) Nat.prime_two (by positivity)
    norm_num [reserve] at hu
    linarith
  exact (scaled_floor _ _).trans (mul_le_mul hd hh (val_nonneg _) hn)

lemma left_legal (U k : ℕ) : seekLeft U k = 0 ∨ 0 < seekLeft U k ∧ seekLeft U k ≤ k ∧
    U ≤ feeAt (seekLeft U k) := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [seekLeft,Nat.add_eq]
    cases h : Nat.ble U (feeAt (k+1))
    · rw [cond_false]
      omega
    rw [cond_true]
    exact Or.inr ⟨Nat.succ_pos _,le_rfl,Nat.le_of_ble_eq_true h⟩

lemma right_legal (U : ℕ) (hk : k ≤ 33) :
    seekRight U k = 0 ∨ 32 ≤ seekRight U k ∧ seekRight U k ≤ 64 ∧
    U ≤ feeAt (seekRight U k) := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [seekRight,Nat.sub_eq]
    cases h : Nat.ble U (feeAt (64-k))
    · rw [cond_false]
      have := ih (by omega)
      omega
    rw [cond_true]
    exact Or.inr ⟨by omega,by omega,Nat.le_of_ble_eq_true h⟩

end A379442.Run
end
noncomputable section
namespace A379442.Run
open A379442.Pack A379442.Action A379442.Sieve A379442.Numerical
variable {p j i U R A v : ℕ} {z : Node}

lemma left_gate (hr : 0 < R) (hj : 0 < j) (h : j < lowerGate p R U) :
    p=2 ∧ val U ≤ rho 2 * (model 2 ((j:ℝ)/R) - 1/10000) := by
  rw [lowerGate] at h
  cases h₀ : Nat.beq p 2
  · rw [h₀,cond_false] at h;omega
  rw [h₀,cond_true,Nat.add_eq,divNatEq,Nat.mul_eq] at h
  rw [Nat.beq_eq] at h₀
  refine ⟨h₀,?_⟩
  rcases left_legal U 24 with hl|⟨hl,hu,ht⟩
  · rw [hl,mul_zero] at h;omega
  have he : (j:ℝ)/R ≤ (seekLeft U 24:ℝ)/16 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num),mul_comm (seekLeft U 24:ℝ)]
    exact_mod_cast (Nat.le_div_iff_mul_le (by decide : 0 < 16)).mp (Nat.le_of_lt_succ h)
  have hz : (seekLeft U 24:ℝ) ≤ 24 := by exact_mod_cast hu
  exact (val_monotone ht).trans ((fee_legal hl (by omega)).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub (left_monotone (by positivity) he (by linarith)) le_rfl)
      (by linarith [(rho_range Nat.prime_two).1])))

lemma right_gate (hr : 0 < R) (h₀ : 0 < upperGate p R U) (h : upperGate p R U ≤ j) :
    p=2 ∧ val U ≤ rho 2 * (model 2 ((j:ℝ)/R) - 1/10000) := by
  rw [upperGate] at h₀ h
  cases he : Bool.and (Nat.beq p 2) (Nat.ble U 78219953404666)
  · rw [he,cond_false] at h₀
    omega
  rw [he,cond_true,divNatEq,Nat.add_eq,Nat.mul_eq] at h₀ h
  rw [Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at he
  refine ⟨he.1,?_⟩
  rcases right_legal U (by decide : 33 ≤ 33) with hl|⟨hl,hu,ht⟩
  · rw [hl,mul_zero] at h₀;omega
  have hm : (seekRight U 33:ℝ)/16 ≤ (j:ℝ)/R := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity),mul_comm (seekRight U 33:ℝ)]
    exact_mod_cast (show R * seekRight U 33 ≤ j*16 by omega)
  have hs : (32:ℝ) ≤ seekRight U 33 := by exact_mod_cast hl
  have hh : val 78219953404666 ≤ rho 2 * (Real.log 2-1/2-1/10000) := by
    apply le_trans _ (mul_le_mul (density_pair (Or.inr Nat.prime_two)).1
      (show (193:ℝ)/1000 ≤ Real.log 2-1/2-1/10000 by linarith [Real.log_two_gt_d9])
      (by norm_num) (by linarith [(rho_range Nat.prime_two).1]))
    rw [show dlo 2 = 405284732666666 by decide +kernel]
    norm_num [val,scale]
  have ha := right_monotone (by linarith) hm
  have hn : 0 ≤ rho 2 := by linarith [(rho_range Nat.prime_two).1]
  apply le_trans _ (mul_le_mul_of_nonneg_left (sub_le_sub ha (le_refl (1/10000))) hn)
  rw [min_def]
  split
  · exact (val_monotone he.2).trans hh
  exact (val_monotone ht).trans (fee_legal (by omega) hu)

lemma clean_trim (hs : Sound z) (hp : p.Prime) (hw : ¬p ∣ z.r)
    (hn : fits z.g.which p) (ht : z.g.which = 1 → scale < safeRoot p)
    (he : Numerical.regular p z.r) (hj : 0 < j)
    (hb : p = 2 → atError p p z.r ((j:ℝ)/z.r) ≤ val U)
    (hc : trimmed z p U = true) : row p z.r A v j := by
  have hh : (p=2 ∧ val U ≤ rho 2 * (model 2 ((j:ℝ)/z.r) - 1/10000)) → row p z.r A v j := by
    rintro ⟨rfl,h⟩
    exact row_from_cost hp hs.pos he hj ((hb rfl).trans h)
  rcases lt_or_ge j (lowerGate p z.r U) with h|h
  · exact hh (left_gate hs.pos hj h)
  by_cases ha : 0 < upperGate p z.r U → j < upperGate p z.r U
  · have hr := hs.ready hp hw hn ht 0 0
    cases z
    exact clean_scan hr he le_rfl hc h ha hj _ _
  push Not at ha
  exact hh (right_gate hs.pos ha.1 ha.2)

end A379442.Run
end
noncomputable section
namespace A379442.Run
open A379442.Pack A379442.Action A379442.Sieve A379442.Numerical
variable {p j i U k q A v : ℕ} {z : Node}

lemma Sound.central (hs : Sound z) (hn : z.g.which = 1) (hp : p.Prime)
    (hw : ¬p ∣ z.r) (hj : 0 < j) (U : ℕ) (hU : amount z.f z.r z.ds ≤ U)
    (hh : scale < safeRoot q) (hl : 7 ≤ q) (ht : q ≤ p)
    (hb : U + extra z.b q ≤ capPrime q) : row p z.r A v j := by
  have hr := hs.pos
  have hm := hs.major
  have hx : 0 < (j:ℝ)/z.r := by positivity
  have hu := hs.focus hp hx
  rw [hn] at hm hu
  apply row_from_estimate hp hr (regular_big (Or.inr (by omega))) hj
  apply (generic_error hp hx hr hw (val_nonneg _) hm hu).trans
  apply le_trans (add_le_add (val_monotone hU) (extra_bound hh ht z.b))
  rw [←val_add]
  exact (val_monotone hb).trans (cap_prime hp ht hl)

lemma generic_sound (hs : Sound z) (hn : z.g.which = 1) (hp : p.Prime)
    (hw : ¬p ∣ z.r) (hj : 0 < j) (hU : amount z.f z.r z.ds ≤ U)
    (hl : 7 ≤ q) (ht : q ≤ p)
    (hc : generic z U k q = true) : row p z.r A v j := by
  induction k generalizing q with
  | zero => cases hc
  | succ k ih =>
    simp only [generic,Nat.add_eq] at hc
    cases he : possible q
    · rw [he,cond_false] at hc
      exact ih (by omega : 7 ≤ q+1) (by
        by_contra! h
        rw [show q=p by omega,possible_prime hp] at he
        cases he) hc
    simp only [he,cond_true,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at hc
    rcases hc with hb|⟨hc,hm⟩
    · exact hs.central hn hp hw hj U hU (by omega) hl ht hb.2
    rcases eq_or_lt_of_le ht with rfl|h
    · rcases hc with h|⟨hs',hc⟩|⟨hs',hc⟩
      · exact (hw (Nat.dvd_of_mod_eq_zero h)).elim
      · have hr := hs.pos
        apply row_from_estimate hp hr (regular_big (Or.inr (by omega))) hj
        exact (hs.focus_prime hn hp hw (by positivity) hs').trans
          ((val_monotone hc).trans (cap_prime hp le_rfl hl))
      exact clean_trim hs hp hw (Or.inl ⟨hn,hl⟩) (fun _ ↦ by omega)
        (regular_big (Or.inr (by omega))) hj (fun h ↦ by omega) hc
    exact ih (by omega : 7 ≤ q+1) h hm

end A379442.Run
end
namespace A379442.Run
open A379442.Pack

def hit (z : Node) :=
  Bool.and (Nat.ble 778 z.r) (Nat.ble z.b (objective z.g.which))
def protect (z : Node) (s : ℕ) :=
  Bool.and (Nat.ble 778 (Nat.mul z.r s)) (Nat.ble (Nat.add scale 1) (safeRoot s))
def costPair (z : Node) (s : ℕ) :=
  let b := cost2 z.b s
  let u := pairAmount z.f z.r (Nat.log2 s) z.ds
  Nat.add (frac (Nat.add u b) (safeRoot s) true)
    (cond (Nat.beq z.g.which 1) (extra b 7) 0)
def blockOK (z : Node) (s : ℕ) :=
  Bool.and (Nat.ble z.r 268435455)
    (Bool.and (Nat.ble (cost2 (cost2 z.b s) s) (objective z.g.which))
      (Nat.ble (costPair z s) (stopping z.g.which)))
def limitAt (s : ℕ) := pow2 (Nat.add (Nat.log2 s) 1)
def descend (visit : Node → ℕ → Bool) (z : Node) (s : ℕ) :=
  cond (possible s) (Bool.and (slideOK z.m (safeRoot s))
    (visit (advance z s) (Nat.add s 1))) true
def walk (visit : Node → ℕ → Bool) (z : Node) : ℕ → ℕ → Bool
 | 0,_ => false
 | k+1,s =>
   let safe := protect z s
   cond (Bool.and safe (Nat.ble (cost2 z.b s) (objective z.g.which))) true
     (cond (Bool.and safe (blockOK z s)) (walk visit z k (limitAt s))
       (Bool.and (descend visit z s) (walk visit z k (Nat.add s 1))))

def tree (leaf : Node → Bool) : ℕ → Node → ℕ → Bool
 | 0,_,_ => false
 | k+1,z,s => Bool.or (hit z) (Bool.and (leaf z) (walk (tree leaf k) z 1160 s))

end A379442.Run
noncomputable section
namespace A379442.Run
open A379442.Pack A379442.Action A379442.Sieve A379442.Numerical
variable {n r s q p j A v R u k b : ℕ} {z : Node}

def covered (p R : ℕ) :=
  ∀ A v j, A ∣ R → Allowed p v → (j = label R v ∨ j = p^2 * label R v) → row p R A v j

lemma covered_all (hp : p.Prime) (R : ℕ) (h : ∀ A v j, 0 < j → row p R A v j) : covered p R := by
  intro A v j _ hv hj
  have hu := Nat.pos_of_ne_zero hv.1.ne_zero
  have hn := hp.pos
  have hl : 0 < label R v := Nat.mul_pos hu (Nat.gcd_pos_of_pos_right _ hu)
  exact h A v j (hj.elim (fun he ↦ he.symm ▸ hl) (fun he ↦ he.symm ▸ Nat.mul_pos (by positivity) hl))

inductive Steps (p n : ℕ) : ℕ → ℕ → ℕ → Prop
 | base {r s : ℕ} (hr : Allowed p r) : Steps p n r s r
 | next {r s R q : ℕ} (hp : q.Prime) (hl : s ≤ q) (hn : ¬q ∣ n) (hu : ¬q ∣ r)
     (more : Steps p n (r*q) (q+1) R) : Steps p n r s R

lemma Steps.allowed (h : Steps p n r s R) : Allowed p r := by
  induction h with
  | base hr => exact hr
  | @next r s R q hp hl hn hu more ih =>
    exact ⟨ih.1.squarefree_of_dvd (dvd_mul_right r q),
      fun h ↦ ih.2 (dvd_mul_of_dvd_left h q)⟩

lemma stable_cost (hq : 17 ≤ q) (b : ℕ) : 2*val b/(√q-1) ≤ val b := by
  have hs : (4:ℝ) ≤ √q :=
    (Real.le_sqrt (by norm_num) (by positivity)).mpr
      (by have : (17:ℝ) ≤ q := by exact_mod_cast hq
          linarith)
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hs (val_nonneg b),val_nonneg b]

def broad (n R b : ℕ) := good n R (fun _ ↦ val b*√R)

lemma broad.join (hb : broad n r b) (hp : q.Prime) (hn : ¬q ∣ n) (hw : ¬q ∣ r)
    (hk : 2*val b/(√q-1) ≤ val u) : broad n (r*q) u := by
  intro p h x hx
  exact uniform_adjoin (kernel_stop _ _) hp hn hw (hb p h x hx) (val_nonneg _) hk

lemma all_large (hp : p.Prime) (hn : fits n p) (h : Steps p n r s R)
    (hl : 17 ≤ s) (hr : 777 < r) (hb : broad n r b) (hu : b ≤ objective n) : covered p R := by
  induction h with
  | @base r s ha =>
    apply covered_all hp r
    intro A v j hj
    have : 0 < r := by omega
    exact row_from_estimate hp this (regular_big (Or.inl hr)) hj
      (anywhere hp hn (by positivity) this ha.2 (val_nonneg _) hb (val_monotone hu))
  | @next r s R q hq hz ha hw more ih =>
    exact ih (by omega) (hr.trans_le (Nat.le_mul_of_pos_right _ hq.pos))
      (hb.join hq ha hw (stable_cost (by omega) _))

lemma protect_sound (h : protect z s = true) (hl : s ≤ q) :
    777 < z.r*q ∧ scale < safeRoot s := by
  simp only [protect,Bool.and_eq_true,Nat.ble_eq,Nat.add_eq,Nat.mul_eq] at h
  exact ⟨h.1.trans (Nat.mul_le_mul_left _ hl),h.2⟩

end A379442.Run
end
noncomputable section
namespace A379442.Run
open A379442.Pack A379442.Action A379442.Sieve A379442.Numerical
variable {n r s q p j A v R u k b : ℕ} {z : Node} {x : ℝ}

lemma pair_estimate (hs : Sound z) (hr : z.r < 2^28) (hp : p.Prime) (hx : 0 < x)
    (hq : q.Prime) (hn : ¬q ∣ z.g.which) (hw : ¬q ∣ z.r)
    (hl : s ≤ q) (ha : 0 < s) (hu : q < limitAt s)
    (hb : broad z.g.which (z.r*q) b) :
    atError p z.g.which (z.r*q) x ≤
      val (frac (pairAmount z.f z.r s.log2 z.ds + b) (safeRoot s) true) := by
  obtain ⟨t,_,hd,hf⟩ := hs.wavebound
  have h₁ : (2:ℝ)^s.log2 ≤ q := by exact_mod_cast (Nat.log2_self_le ha.ne').trans hl
  rw [limitAt,Nat.add_eq,pow2_eq] at hu
  have h₂ : (q:ℝ) < 2^(s.log2+1) := by exact_mod_cast hu
  have hh := pair_valid hs.pos hr hs.samples h₁ h₂ (hf.fuse hd p hp x hx)
  apply (block_bound hs.pos (kernel_stop _ _) hq hn hw hh (hb p hp x hx)).trans
  rw [←val_add]
  exact frac_upper _ (root_pos s) ((safeRoot_le ha).trans (Real.sqrt_le_sqrt
    (by exact_mod_cast hl)))

lemma group_last (hs : Sound z) (hp : p.Prime) (he : fits z.g.which p)
    (hq : q.Prime) (hn : ¬q ∣ z.g.which) (hw : ¬q ∣ z.r)
    (hl : s ≤ q) (ha : 0 < s) (hu : q < limitAt s)
    (hr : z.r < 2^28) (hf : 777 < z.r*q) (ho : ¬p ∣ z.r*q)
    (hc : costPair z s ≤ stopping z.g.which)
    (hb : broad z.g.which (z.r*q) (cost2 z.b s)) : covered p (z.r*q) := by
  apply covered_all hp _
  intro A v j hj
  have hr' : 0 < z.r*q := by omega
  have hx : 0 < (j:ℝ)/(z.r*q:ℕ) := by positivity
  have h := pair_estimate hs hr hp hx hq hn hw hl ha hu hb
  apply row_from_estimate hp hr' (regular_big (Or.inl hf)) hj
  have ht := val_monotone hc
  simp only [costPair,Nat.add_eq,val_add] at ht
  rcases he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [h₁] at hb h ht
    rw [show Nat.beq 1 1 = true by decide,cond_true] at ht
    exact (generic_error hp hx hr' ho (val_nonneg _) hb h).trans
      ((add_le_add le_rfl (extra_bound (by decide +kernel : scale < safeRoot 7) h₂ _)).trans
        (ht.trans (stopping_big hp h₂)))
  rw [h₁] at h ht
  have h₀ : Nat.beq p 1 = false := by rw [←Bool.not_eq_true,Nat.beq_eq];exact hp.ne_one
  rw [h₀,cond_false,stopping,h₀,cond_false,show val 0 = 0 by simp [val],add_zero] at ht
  exact h.trans (ht.trans (objective_small h₂))

lemma group_all (hs : Sound z) (hp : p.Prime) (he : fits z.g.which p)
    (hq : q.Prime) (hn : ¬q ∣ z.g.which) (hw : ¬q ∣ z.r)
    (hl : s ≤ q) (ha : 17 ≤ s) (hu : q < limitAt s)
    (h : Steps p z.g.which (z.r*q) (q+1) R)
    (ho : protect z s = true) (hc : blockOK z s = true) : covered p R := by
  obtain ⟨hr,hv⟩ := protect_sound ho hl
  simp only [blockOK,Bool.and_eq_true,Nat.ble_eq] at hc
  have hm : broad z.g.which z.r z.b := hs.major
  have hb := hm.join hq hn hw (cost2_bound hv hl _)
  cases h with
  | base h =>
    exact group_last hs hp he hq hn hw hl (by omega) hu
      (by norm_num;omega) hr h.2 hc.2.2 hb
  | @next u _ _ t ht hz he' hw' more =>
    exact all_large hp he more (by omega) (hr.trans_le (Nat.le_mul_of_pos_right _ ht.pos))
      (hb.join ht he' hw' (cost2_bound hv (by omega : s ≤ t) _)) hc.2.1

end A379442.Run
end
noncomputable section
namespace A379442.Run
open A379442.Pack A379442.Action A379442.Sieve A379442.Numerical
variable {n r s q p j A v R u k b : ℕ} {z : Node} {x : ℝ}
    {leaf : Node → Bool} {visit : Node → ℕ → Bool}

def visits (visit : Node → ℕ → Bool) :=
  ∀ z p R s, Sound z → p.Prime → fits z.g.which p → 17 ≤ s →
   Steps p z.g.which z.r s R → visit z s = true → covered p R

def onLeaf (leaf : Node → Bool) :=
  ∀ z p, Sound z → p.Prime → fits z.g.which p → Allowed p z.r →
    leaf z = true → covered p z.r

lemma walk_sound (iv : visits visit) (hs : Sound z) (hp : p.Prime) (hf : fits z.g.which p)
    (hq : q.Prime) (hn : ¬q ∣ z.g.which) (hw : ¬q ∣ z.r)
    (h : Steps p z.g.which (z.r*q) (q+1) R) (ha : 17 ≤ s) (hl : s ≤ q)
    (hc : walk visit z k s = true) : covered p R := by
  induction k generalizing s with
  | zero => cases hc
  | succ k ih =>
    rw [walk] at hc
    cases he : Bool.and (protect z s) (Nat.ble (cost2 z.b s) (objective z.g.which))
    · rw [he,cond_false] at hc
      cases hg : Bool.and (protect z s) (blockOK z s)
      · rw [hg,cond_false,Bool.and_eq_true,Nat.add_eq] at hc
        rcases eq_or_lt_of_le hl with rfl|hl
        · rw [descend,possible_prime hq,cond_true,Bool.and_eq_true] at hc
          exact iv (advance z s) p R (s+1) (advance_sound hs hq hn hw hc.1.1)
            hp hf (by omega) h hc.1.2
        exact ih (by omega : 17 ≤ s+1) hl hc.2
      rw [hg,cond_true] at hc
      rw [Bool.and_eq_true] at hg
      rcases lt_or_ge q (limitAt s) with hh|hh
      · exact group_all hs hp hf hq hn hw hl ha hh h hg.1 hg.2
      have hv : s < limitAt s := by rw [limitAt,Nat.add_eq,pow2_eq];exact Nat.lt_log2_self
      exact ih (by omega) hh hc
    rw [Bool.and_eq_true,Nat.ble_eq] at he
    obtain ⟨hr,ht⟩ := protect_sound he.1 hl
    have hm : broad z.g.which z.r z.b := hs.major
    exact all_large hp hf h (by omega) hr (hm.join hq hn hw (cost2_bound ht hl _)) he.2

lemma tree_sound (h : onLeaf leaf) (k : ℕ) : visits (tree leaf k) := by
  induction k with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ hc
    cases hc
  | succ k ih =>
    intro z p R s hs hp hf hl hu hc
    rw [tree,Bool.or_eq_true,Bool.and_eq_true] at hc
    rcases hc with hh|⟨ha,hb⟩
    · rw [hit,Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq] at hh
      exact all_large hp hf hu hl hh.1 hs.major hh.2
    cases hu with
    | base hr => exact h z p hs hp hf hr ha
    | next hq hz hn hw h' => exact walk_sound ih hs hp hf hq hn hw h' hl hz hb

end A379442.Run
end
namespace A379442.Run
open A379442.Pack A379442.Numerical

def floorPrice (p u v : ℕ) :=
  cond (Nat.ble (Nat.add u 1) v)
    (frac (frac (Nat.sub (Nat.mul 2 v) u) (Nat.mul (Nat.mul 2 v) v) false)
      (dhi p) false) 0

def piecePay (p R T u v l k : ℕ) (precise : Bool) :=
  let a := coupon p R T u v
  let b := coupon p T R v u
  let f := Nat.ble (Nat.add l 1) k
  let g := Nat.ble k (Nat.mul (Nat.mul p p) l)
  let pos := Nat.add (cond f (cap scale a.1) 0)
    (cond (Bool.and g precise) (cap b.2 (floorPrice p v u)) 0)
  let neg := Nat.add (cond (Bool.or f (Bool.not precise)) a.2 0) (cond g b.1 0)
  (pos,neg)

def suitable (p v : ℕ) := Nat.beq (free 801 p v) 1

def pointPay (p R A k : ℕ) (precise : Bool) (v : ℕ) : ℕ×ℕ :=
  let u := Nat.div R (Nat.gcd R v)
  cond (Bool.and (Nat.ble v 800) (Bool.and (Nat.ble u 800) (suitable p v)))
    (piecePay p R (Nat.lcm A v) u v (Nat.mul v (Nat.gcd R v)) k precise) (0,0)

def tally (f : ℕ→ℕ×ℕ) : List ℕ → ℕ×ℕ
 | [] => (0,0)
 | v::vs =>
   let a := f v
   let b := tally f vs
   cond (vs.contains v) b (Nat.add a.1 b.1,Nat.add a.2 b.2)

def fine (p r : ℕ) : ℕ :=
  if p=2 ∧ r=11 then 28000000000000 else
  if p=2 ∧ r=55 then 8066290000000 else
  if p=3 ∧ r=5 then 109360520000000 else
  if p=3 ∧ r=7 then 51048580000000 else 0

def prize (p r : ℕ) : ℕ :=
  cond (Bool.and (Nat.beq p 2) (Nat.beq r 1)) 689681444100000 0

def bills (p R A v k : ℕ) (precise : Bool) : ℕ×ℕ :=
  let u := tally (pointPay p R A k precise) (sheet p R).points
  (Nat.add (prize p R) (Nat.add (cond precise (fine p (Nat.lcm A v)) 0) u.1),Nat.add (fine p R) u.2)

end A379442.Run
noncomputable section
namespace A379442.Run
open A379442.Pack A379442.Action A379442.Numerical A379442.Sieve
open Finset UniqueFactorizationMonoid
open scoped Classical
variable {p R A v u k j l a b : ℕ} {e : Bool} {x : ℝ}

def net (u : ℕ×ℕ) := val u.1-val u.2

lemma tally_eq (f : ℕ→ℕ×ℕ) (vs : List ℕ) :
    net (tally f vs) = ∑ v ∈ vs.toFinset, net (f v) := by
  induction vs with
  | nil => simp [tally,net,val]
  | cons v vs ih =>
    rw [tally,List.toFinset_cons]
    by_cases h : v ∈ vs
    · rw [List.contains_iff_mem.mpr h,cond_true,insert_eq_of_mem (List.mem_toFinset.mpr h),ih]
    rw [show vs.contains v = false by simp [h],cond_false,
      sum_insert (by simpa using h : v ∉ vs.toFinset),←ih]
    simp only [net,Nat.add_eq,val_add]
    ring

lemma join_eq (ha : Squarefree A) (hv : Squarefree v) : neighborRad A v = A.lcm v := by
  have h := mul_ne_zero ha.ne_zero hv.ne_zero
  apply Nat.dvd_antisymm
  · exact squarefree_radical.isRadical 2 _ (by
      rw [sq]
      exact dvd_trans radical_dvd_self (mul_dvd_mul (Nat.dvd_lcm_left A v) (Nat.dvd_lcm_right A v)))
  exact Nat.lcm_dvd ((dvd_radical_iff ha.isRadical h).mpr (dvd_mul_right _ _))
    ((dvd_radical_iff hv.isRadical h).mpr (dvd_mul_left _ _))

lemma fine_eq (p R : ℕ) : val (fine p R) = -potential p R := by
  unfold potential fine
  split_ifs <;> norm_num [val,scale]

lemma prize_le (p R : ℕ) : val (prize p R) ≤ gridBonus p R := by
  unfold prize gridBonus
  cases h : Bool.and (Nat.beq p 2) (Nat.beq R 1)
  · rw [←Bool.not_eq_true,Bool.and_eq_true,Nat.beq_eq,Nat.beq_eq] at h
    simp [h,val]
  rw [Bool.and_eq_true,Nat.beq_eq,Nat.beq_eq] at h
  rw [cond_true,if_pos h]
  norm_num [val,scale]
  linarith [Real.log_two_gt_d9]

lemma eligible (hp : p.Prime) (hv : v ≤ 800) : suitable p v = true ↔ Allowed p v := by
  simp only [suitable,Nat.beq_eq,free_eq (Or.inr hp) (by omega : v < 801),
    Nat.coprime_comm (n:=v),hp.coprime_iff_not_dvd,Allowed]
  split <;> simp_all

lemma nonnegative_price (hp : p.Prime) (hv : 0 < v) (u : ℕ) : 0 ≤ nominal p u v := by
  have hh : 0 < density p := by linarith [den_low hp]
  rw [nominal]
  split
  next h =>
    have hu : (u:ℝ) < v := by exact_mod_cast h
    exact div_nonneg (sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith)))
      (by positivity)
  exact le_rfl

lemma price_lower (hp : p.Prime) (hv : 0 < v) (u : ℕ) :
    val (floorPrice p u v) ≤ nominal p u v := by
  have hh : 0 < density p := by linarith [den_low hp]
  have hd : density p ≤ val (dhi p) := by rw [density,←rho_prime hp];exact (density_pair (Or.inr hp)).2
  have hd' : 0 < dhi p := by
    by_contra! h
    rw [show dhi p = 0 by omega, show val 0 = 0 by simp [val]] at hd
    linarith
  rw [floorPrice,nominal,Nat.add_eq,Nat.mul_eq,Nat.mul_eq]
  by_cases h : u < v
  · rw [Nat.ble_eq_true_of_le h,cond_true,if_pos h,Nat.sub_eq]
    apply (frac_lower _ hd' hh hd).trans
    apply (div_le_div_of_nonneg_right (frac_bound _ (by positivity : 0 < 2*v*v)).1 hh.le).trans
    rw [Nat.cast_sub (by omega : u ≤ 2*v)]
    push_cast
    apply le_of_eq
    field_simp
  rw [show Nat.ble (u+1) v = false by rw [←Bool.not_eq_true,Nat.ble_eq];exact h,cond_false,if_neg h]
  simp [val]

end A379442.Run
end
noncomputable section
namespace A379442.Run
open A379442.Pack A379442.Action A379442.Numerical A379442.Sieve Finset
open scoped Classical
variable {p R A T v u k j l a b : ℕ} {e : Bool} {x : ℝ}

lemma cap_legal (a : ℕ) : val (cap scale a) ≤ 1 ∧ val (cap scale a) ≤ val a := by
  rw [cap_eq]
  exact ⟨(val_monotone (min_le_left scale a)).trans_eq (by norm_num [val,scale]),
    val_monotone (min_le_right scale a)⟩

lemma lower_change (hu : u ≤ 800) (hv : v ≤ 800) (p R T : ℕ) :
    val (cap scale (coupon p R T u v).1) - val (coupon p R T u v).2 ≤
      scaled p R T u v - nominal p u v := by
  have h := cap_legal (coupon p R T u v).1
  rw [le_sub_iff_add_le,scaled]
  apply le_trans _ (le_max_right _ _)
  dsimp only [nominal]
  rw [if_pos (And.intro hu hv),add_comm]
  apply add_le_add le_rfl
  exact le_min ((sub_le_self _ (val_nonneg (coupon p R T u v).2)).trans h.1) (sub_le_sub h.2 le_rfl)

lemma upper_change (hp : p.Prime) (hu : u ≤ 800) (hv : v ≤ 800)
    (hv' : 0 < v) (R T : ℕ) :
    val (cap (coupon p R T u v).2 (floorPrice p u v)) - val (coupon p R T u v).1 ≤
      nominal p u v - scaled p R T u v := by
  let c := coupon p R T u v
  have hx := (val_monotone (min_le_right c.2 (floorPrice p u v))).trans (price_lower hp hv' u)
  have hy := val_monotone (min_le_left c.2 (floorPrice p u v))
  rw [cap_eq,le_sub_comm,scaled]
  apply max_le
  · exact sub_nonneg.mpr ((sub_le_self _ (val_nonneg _)).trans hx)
  rw [if_pos (And.intro hu hv),sub_eq_add_neg (nominal p u v)]
  apply add_le_add le_rfl
  apply (min_le_right _ _).trans
  change val c.1 - val c.2 ≤ - (val (min c.2 (floorPrice p u v)) - val c.1)
  linarith

lemma rebate (k l j u v : ℕ) (e : Bool) {x : ℝ} (hk : k ≤ j) (he : e = true → k = j)
    (h : val u - val v ≤ x) :
    val (cond (Nat.ble (Nat.add l 1) k) u 0) -
    val (cond (Bool.or (Nat.ble (Nat.add l 1) k) (!e)) v 0) ≤ if l < j then x else 0 := by
  by_cases ha : l < k
  · rw [Nat.add_eq,Nat.ble_eq_true_of_le ha,Bool.true_or,cond_true,cond_true,
      if_pos (ha.trans_le hk)]
    exact h
  rw [Nat.add_eq,show Nat.ble (l+1) k = false by rw [←Bool.not_eq_true,Nat.ble_eq];exact ha,
    cond_false,Bool.false_or,show val 0 = 0 by simp [val]]
  cases e
  · simp only [Bool.not_false,cond_true]
    split <;> linarith [val_nonneg u,val_nonneg v]
  rw [if_neg (he rfl ▸ ha : ¬l < j)]
  simp [val]

lemma refund (k l j u v : ℕ) (e : Bool) {x : ℝ} (hk : k ≤ j) (he : e = true → k = j)
    (h : val u - val v ≤ x) :
    val (cond (Bool.and (Nat.ble k l) e) u 0) -
    val (cond (Nat.ble k l) v 0) ≤ if j ≤ l then x else 0 := by
  by_cases ha : k ≤ l
  · rw [Nat.ble_eq_true_of_le ha,Bool.true_and,cond_true]
    cases e
    · rw [cond_false,show val 0 = 0 by simp [val]]
      split <;> linarith [val_nonneg u,val_nonneg v]
    rw [cond_true,if_pos (he rfl ▸ ha)]
    exact h
  rw [show Nat.ble k l = false by rw [←Bool.not_eq_true,Nat.ble_eq];exact ha,
      Bool.false_and,cond_false,cond_false,if_neg (by omega)]
  simp

lemma piecePay_bound (hp : p.Prime) (hu : u ≤ 800) (hv : v ≤ 800) (hu' : 0 < u)
    (hk : k ≤ j) (he : e = true → k = j) (R T l : ℕ) :
    net (piecePay p R T u v l k e) ≤
      (if l < j then scaled p R T u v - nominal p u v else 0) -
      (if j ≤ p^2*l then scaled p T R v u - nominal p v u else 0) := by
  have ha := rebate k l j _ _ e hk he (lower_change hu hv p R T)
  have hb := refund k (p^2*l) j _ _ e hk he (upper_change hp hv hu hu' T R)
  rw [sq] at hb ⊢
  simp only [piecePay,net,Nat.add_eq,Nat.mul_eq,val_add] at ha hb ⊢
  by_cases hz : j ≤ p*p*l <;> simp only [hz,ite_true,ite_false] at hb ⊢ <;> linarith

end A379442.Run
end
noncomputable section
namespace A379442.Run
open A379442.Pack A379442.Action A379442.Numerical A379442.Sieve Finset
open scoped Classical
variable {p R A T v u k j l a b : ℕ} {e : Bool} {x : ℝ}

def changeAt (p R A j v : ℕ) :=
    (if v ∈ lowerSet p R j then forward p R A v - ordinaryF p R v else 0) -
      (if v ∈ upperSet p R j then backward p R A v - ordinaryB p R v else 0)

lemma free_scale (hp : p.Prime) (hv : 0 < v)
    (hh : 800 < u ∨ 800 < v ∨ coupon p R T u v = (0,0)) :
    scaled p R T u v = nominal p u v := by
  have ht := nonnegative_price hp hv u
  rw [scaled]
  change max 0 (nominal p u v + _) = _
  rcases hh with h|h|h
  · rw [if_neg (by omega : ¬(u ≤ 800 ∧ v ≤ 800)),add_zero,max_eq_right ht]
  · rw [if_neg (by omega : ¬(u ≤ 800 ∧ v ≤ 800)),add_zero,max_eq_right ht]
  simp only [adjust,h,Nat.cast_zero,zero_div,sub_zero,min_eq_right zero_le_one,ite_self,
    add_zero,max_eq_right ht]

lemma delta_none (p R A v j : ℕ) (hv : ¬Allowed p v) : changeAt p R A j v = 0 := by
  rw [changeAt,if_neg (fun h ↦ hv (mem_filter.mp h).2.1),
    if_neg (fun h ↦ hv (mem_filter.mp h).2.1),sub_zero]

lemma delta_zero (hp : p.Prime) (hr : 0 < R)
    (hh : 800 < v ∨ 800 < back R v ∨ v ∉ (sheet p R).points) (A j : ℕ) :
    changeAt p R A j v = 0 := by
  by_cases hv : Allowed p v
  swap
  · exact delta_none _ _ _ _ _ hv
  have h₁ : forward p R A v = ordinaryF p R v := by
    apply free_scale hp (allowed_pos hv)
    rcases hh with h|h|h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    exact Or.inr (Or.inr (by simp [coupon,h]))
  have h₂ : backward p R A v = ordinaryB p R v := by
    apply free_scale hp (back_pos v hr)
    rcases hh with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    exact Or.inr (Or.inr (by simp [coupon,h]))
  simp [changeAt,h₁,h₂]

lemma local_bound (hp : p.Prime) (hr : 0 < R) (ha : Squarefree A)
    (hk : k ≤ j) (he : e = true → k = j) (v : ℕ) :
    net (pointPay p R A k e v) ≤ changeAt p R A j v := by
  unfold pointPay
  change net (cond (Bool.and (Nat.ble v 800) (Bool.and (Nat.ble (back R v) 800) (suitable p v)))
    (piecePay p R (Nat.lcm A v) (back R v) v (label R v) k e) (0,0)) ≤ _
  cases hz : Bool.and (Nat.ble v 800) (Bool.and (Nat.ble (back R v) 800) (suitable p v))
  · rw [cond_false,show net (0,0) = 0 by simp [net]]
    by_cases hx : 800 < v ∨ 800 < back R v
    · rw [delta_zero hp hr (hx.imp id Or.inl) A j]
    have hv : ¬Allowed p v := by
      rw [←Bool.not_eq_true,Bool.and_eq_true,Nat.ble_eq,Bool.and_eq_true,Nat.ble_eq,
        eligible hp (by omega)] at hz
      exact fun h ↦ hz ⟨by omega,by omega,h⟩
    rw [delta_none _ _ _ _ _ hv]
  rw [Bool.and_eq_true,Nat.ble_eq,Bool.and_eq_true,Nat.ble_eq] at hz
  have hv := (eligible hp hz.1).mp hz.2.2
  have hu : v ∈ upperSet p R j ↔ j ≤ p^2 * label R v := by
    rw [upperSet,mem_filter,mem_Icc]
    have hx := allowed_pos hv
    exact ⟨fun h ↦ h.2.2,fun h ↦ ⟨⟨hx,by omega⟩,hv,h⟩⟩
  simp only [cond_true,←join_eq ha hv.1,changeAt,mem_lower hv,hu]
  exact piecePay_bound hp hz.2.1 hz.1 (back_pos _ hr) hk he _ _ _

lemma focus_sum (hp : p.Prime) (hr : 0 < R) (A j : ℕ) :
    (∑ w ∈ lowerSet p R j, forward p R A w) - (∑ w ∈ upperSet p R j, backward p R A w) =
    value p R (K p ((j:ℝ)/R)) R / density p +
      ∑ v ∈ (sheet p R).points.toFinset, changeAt p R A j v := by
  let S := (sheet p R).points.toFinset
  let T := S ∪ lowerSet p R j ∪ upperSet p R j
  have hs : S ⊆ T := fun _ h ↦ mem_union_left _ (mem_union_left _ h)
  have hl : lowerSet p R j ⊆ T := fun _ h ↦ mem_union_left _ (mem_union_right _ h)
  have hu : upperSet p R j ⊆ T := subset_union_right
  have he : ∑ v ∈ S, changeAt p R A j v = ∑ v ∈ T, changeAt p R A j v :=
    sum_subset hs (fun _ _ h ↦ delta_zero hp hr (Or.inr (Or.inr (mt List.mem_toFinset.mpr h))) A j)
  change _ = _ + ∑ v ∈ S, changeAt p R A j v
  rw [←ordinary_sum hp hr,he,show (∑ v ∈ T, changeAt p R A j v) =
    (∑ v ∈ lowerSet p R j, (forward p R A v-ordinaryF p R v)) -
    (∑ v ∈ upperSet p R j,(backward p R A v-ordinaryB p R v)) by
      simp only [changeAt]
      rw [sum_sub_distrib,sum_extend _ _ hl (fun v ↦ forward p R A v-ordinaryF p R v),
          sum_extend _ _ hu (fun v ↦ backward p R A v-ordinaryB p R v)]]
  rw [sum_sub_distrib,sum_sub_distrib]
  ring

end A379442.Run
end
noncomputable section
namespace A379442.Run
open A379442.Pack A379442.Action A379442.Numerical A379442.Sieve Finset
open scoped Classical
variable {p R A T v u k y l a b : ℕ} {e : Bool} {j : Job} {x : ℝ}

lemma paid_row (hp : j.p.Prime) (hr : 0 < j.r) (ha : Squarefree A) (hv : Squarefree v)
    (hk : k ≤ y) (he : e = true → k = y) (hh : 0 ≤ gap j y)
    (hb : allow j ≤ net (bills j.p j.r A v k e)) : row j.p j.r A v y := by
  have hu : val (cond e (fine j.p (A.lcm v)) 0) ≤ -potential j.p (neighborRad A v) := by
    cases e
    · rw [cond_false,show val 0 = 0 by simp [val]]
      exact neg_nonneg.mpr (pot_nonpos _ _)
    rw [cond_true,join_eq ha hv,fine_eq]
  have ht : net (tally (pointPay j.p j.r A k e) (sheet j.p j.r).points) ≤
      ∑ w ∈ (sheet j.p j.r).points.toFinset, changeAt j.p j.r A y w := by
    rw [tally_eq]
    exact sum_le_sum (fun w _ ↦ local_bound hp hr ha hk he w)
  have hd : rho j.p = density j.p := rho_prime hp
  rw [gap,line_one,hd] at hh
  rw [row,focus_sum hp hr]
  simp only [bills,net,Nat.add_eq,val_add,fine_eq] at hb
  unfold net at ht
  linarith [prize_le j.p j.r]

end A379442.Run
end
namespace A379442.Run
open A379442.Pack A379442.Numerical

def checkAt (z : Node) (p A v y : ℕ) :=
  let B := bills p z.r A v y true
  Nat.ble 1 (score (single z p B.1 B.2) y)
def subcritical (z : Node) (p A limit v : ℕ) :=
  let y := Nat.mul v (Nat.gcd z.r v)
  let t := Nat.mul (Nat.mul p p) y
  cond (suitable p v)
    (Bool.and (Bool.or (Nat.ble limit y) (checkAt z p A v y))
      (Bool.or (Nat.ble limit t) (checkAt z p A v t))) true
def allUp (test : ℕ → Bool) : ℕ → Bool
 | 0 => true
 | j+1 => Bool.and (test (Nat.add j 1)) (allUp test j)
def steady (p R A k x y : ℕ) :=
  let u := bills p R A 1 k false
  Nat.ble (Nat.add x u.2) (Nat.add y u.1)

def specialA (z : Node) (p k x y A : ℕ) :=
  cond (Nat.beq (Nat.mod z.r A) 0)
    (Bool.and (steady p z.r A k x y)
      (allUp (subcritical z p A k) (Nat.sub k 1))) true
def special (z : Node) (p k x y : ℕ) :=
  Bool.and (Nat.ble k 801)
    (Bool.and (allUp (specialA z p k x y) z.r)
      (scan (single z p x y) 0 128 k))

def blank (p R : ℕ) :=
  Bool.and (sheet p R).points.isEmpty (Nat.beq (fine p R) 0)
def mainLeaf (z : Node) :=
  let n := z.g.which
  let U := amount z.f z.r z.ds
  let h := sheet n z.r
  cond (Nat.beq n 1) (generic z U 1200 7)
    (cond (blank n z.r)
      (Bool.or (Nat.ble U (objective n)) (trimmed z n U))
      (special z n h.limit (Nat.mul 10000000 h.assets) (Nat.mul 10000000 h.debts)))
end A379442.Run
noncomputable section
namespace A379442.Run
open A379442.Pack A379442.Action A379442.Numerical A379442.Sieve Finset
open scoped Classical
variable {p R A T v u k y l a b : ℕ} {z : Node} {f : ℕ → Bool} {x : ℝ}

lemma up_valid (h : allUp f a = true) (hv : 0 < v) (hu : v ≤ a) : f v = true := by
  induction a with
  | zero => omega
  | succ a ih =>
    rw [allUp,Bool.and_eq_true,Nat.add_eq] at h
    rcases eq_or_lt_of_le hu with rfl|h'
    · exact h.1
    exact ih h.2 (Nat.le_of_lt_succ h')

lemma balance_high (h : steady p R A k a b = true) (v : ℕ) :
    val a - val b ≤ net (bills p R A v k false) := by
  simp only [steady,Nat.ble_eq,Nat.add_eq] at h
  have hh := val_monotone h
  rw [val_add,val_add] at hh
  unfold net
  simp only [bills,cond_false] at hh ⊢
  linarith

lemma subcritical_ok (h : subcritical z p A k v = true) (hp : p.Prime) (hv : Allowed p v)
    (hl : k ≤ 801) (hu : y < k) (hy : y = label z.r v ∨ y = p^2 * label z.r v) :
    checkAt z p A v y = true := by
  have hm := label_ge z.r (allowed_pos hv)
  have hv' : v ≤ 800 := by
    have hh : label z.r v ≤ p^2*label z.r v := Nat.le_mul_of_pos_left _ (pow_pos hp.pos _)
    omega
  have hs := (eligible hp hv').mpr hv
  simp only [subcritical,hs,cond_true,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,
    Nat.mul_eq,←sq] at h
  unfold label at hy
  rcases hy with rfl|rfl
  · exact h.1.resolve_left hu.not_ge
  exact h.2.resolve_left hu.not_ge

lemma by_payment (J : Job) (hJ : Ready J) (hp : J.p=p) (hr : J.r=R) (ha : Squarefree A)
    (hv : Squarefree v) (e : Bool) (hi : k ≤ y) (he : e=true → k=y)
    (hh : 0 ≤ gap J y) (hb : allow J ≤ net (bills p R A v k e)) : row p R A v y := by
  subst p R
  exact paid_row hJ.prime hJ.rad ha hv hi he hh hb

lemma special_ok (hs : Sound z) (hp : p.Prime) (hn : fits z.g.which p)
    (hh : z.g.which ≠ 1) (hr : Allowed p z.r)
    (hc : special z p k a b = true) : covered p z.r := by
  simp only [special,Bool.and_eq_true,Nat.ble_eq] at hc
  intro A v y ha hv hy
  have ht := up_valid hc.2.1 (Nat.pos_of_dvd_of_pos ha hs.pos) (Nat.le_of_dvd hs.pos ha)
  rw [specialA,show Nat.beq (Nat.mod z.r A) 0 = true by
    rw [Nat.beq_eq];exact Nat.mod_eq_zero_of_dvd ha,cond_true,Bool.and_eq_true] at ht
  have ha' := hr.1.squarefree_of_dvd ha
  have hready := hs.ready hp hr.2 hn (fun h ↦ (hh h).elim)
  have hl := label_ge z.r (allowed_pos hv)
  have hu : v ≤ y := hy.elim (fun h ↦ h.symm ▸ hl)
    (fun h ↦ h.symm ▸ hl.trans (Nat.le_mul_of_pos_left _ (pow_pos hp.pos _)))
  have hv' := allowed_pos hv
  have hpay : ∀ c d i e, i ≤ y → (e = true → i = y) → 0 ≤ gap (single z p c d) y →
      val c - val d ≤ net (bills p z.r A v i e) → row p z.r A v y := by
    intro c d i e h₁ h₂ h₃ h₄
    apply by_payment _ (hready c d) (by cases z;rfl) (by cases z;rfl) ha' hv.1 e h₁ h₂ h₃
    rw [show allow (single z p c d) = val c - val d by cases z;rfl]
    exact h₄
  rcases lt_or_ge y k with h|h
  · have hu' := up_valid ht.2 hv' (show v ≤ Nat.sub k 1 by rw [Nat.sub_eq];omega)
    have hh' := subcritical_ok hu' hp hv hc.1 h hy
    simp only [checkAt,Nat.ble_eq] at hh'
    let B := bills p z.r A v y true
    exact hpay B.1 B.2 y true le_rfl (fun _ ↦ rfl)
      ((val_nonneg _).trans ((hready _ _).score (hv'.trans_le hu) hh')) le_rfl
  exact hpay a b k false h (by simp)
    (scan_sound (hready _ _) hc.2.2 h (by simp)) (balance_high ht.1 _)

lemma regular_ok (hs : Sound z) (hp : p.Prime) (hn : z.g.which = p)
    (hp' : p = 2 ∨ p = 3 ∨ p = 5) (hr : Allowed p z.r) (he : Numerical.regular p z.r)
    (hc : Bool.or (Nat.ble (amount z.f z.r z.ds) (objective p))
      (trimmed z p (amount z.f z.r z.ds)) = true) : covered p z.r := by
  apply covered_all hp _
  intro A v y hy
  have hr' := hs.pos
  have h := hs.focus hp (by positivity : 0 < (y:ℝ)/z.r)
  rw [hn] at h
  rw [Bool.or_eq_true,Nat.ble_eq] at hc
  rcases hc with hc|hc
  · exact row_from_estimate hp hs.pos he hy (h.trans ((val_monotone hc).trans (objective_small hp')))
  exact clean_trim hs hp hr.2 (Or.inr ⟨hn,hp'⟩) (fun h ↦ (hp.ne_one (hn.symm.trans h)).elim)
    he hy (fun _ ↦ h) hc

lemma is_blank (hb : blank p R = true) : Numerical.regular p R := by
  rw [blank,Bool.and_eq_true,Nat.beq_eq] at hb
  apply sleepy
  · exact List.isEmpty_iff.mp hb.1
  have he := fine_eq p R
  rw [hb.2,show val 0 = 0 by simp [val]] at he
  linarith

lemma mainLeaf_ok : onLeaf mainLeaf := by
  intro z p hs hp hn hr hc
  dsimp only [mainLeaf] at hc
  rcases hn with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [h₁,show Nat.beq 1 1 = true by decide,cond_true] at hc
    apply covered_all hp _
    intro A v y hy
    exact generic_sound hs h₁ hp hr.2 hy le_rfl le_rfl h₂ hc
  have he : z.g.which ≠ 1 := h₁.symm ▸ hp.ne_one
  rw [h₁,show Nat.beq p 1 = false by rw [←Bool.not_eq_true,Nat.beq_eq];exact hp.ne_one,
    cond_false] at hc
  cases hb : blank p z.r
  · rw [hb,cond_false] at hc
    exact special_ok hs hp (Or.inr ⟨h₁,h₂⟩) he hr hc
  rw [hb,cond_true] at hc
  exact regular_ok hs hp h₁ h₂ hr (is_blank hb) hc

end A379442.Run
end
namespace A379442.Run
open A379442.Pack

def memo (f : ℕ→ℕ) : ℕ → ℕ
 | 0 => f 0
 | j+1 => f (Nat.add j 1)
lemma memo_eq (f : ℕ→ℕ) : memo f = f := by
  funext j
  cases j <;> rfl

def cached (z : Node) : Node :=
  match z with
  | ⟨g,r,Q,D,F,m,b,c⟩ => ⟨g,r,Q,D,memo F,m,b,c⟩
lemma cached_eq (z : Node) : cached z = z := by
  cases z
  simp [cached,memo_eq]

def examine : ℕ → Node → ℕ → Bool
 | 0,_,_ => false
 | k+1,z,s => Bool.or (hit z)
    (Bool.and (mainLeaf z) (walk (fun t ↦ examine k (cached t)) z 1160 s))

lemma examine_eq (k : ℕ) : examine k = tree mainLeaf k := by
  induction k with
  | zero =>
    funext z s
    rfl
  | succ k ih =>
    funext z s
    simp only [examine,tree,cached_eq,ih]

def stepNode (z : Node) (s : ℕ) := cached (advance z s)
def descendAll (z : Node) : ℕ → ℕ → Bool
 | 0,_ => true
 | k+1,s => Bool.and (descend (fun t ↦ examine 7 (cached t)) z s)
    (descendAll z k (Nat.add s 1))

def completed (z : Node) (s : ℕ) := walk (fun t ↦ examine 7 (cached t)) z 1160 s

end A379442.Run
noncomputable section
namespace A379442.Run
open A379442.Pack A379442.Action A379442.Sieve A379442.Numerical
variable {n m r s q p j A v R u k b : ℕ} {z : Node}

lemma assemble_steps (hp : p.Prime) (hf : fits n p) (hr : Allowed p (r*m))
    (h : ∀ q : ℕ, q.Prime → q ∣ m → s ≤ q) : Steps p n r s (r*m) := by
  induction m using Nat.strong_induction_on generalizing r s with
  | h m ih =>
    by_cases he : m = 1
    · rw [he,mul_one] at hr ⊢
      exact .base hr
    have hq := Nat.minFac_prime he
    have hl := h _ hq (Nat.minFac_dvd m)
    have hm : 0 < m := Nat.pos_of_ne_zero (right_ne_zero_of_mul hr.1.ne_zero)
    have ht := Nat.div_lt_self hm hq.one_lt
    let q := m.minFac
    let k := m/q
    have hz : q*k = m := Nat.mul_div_cancel' (Nat.minFac_dvd _)
    have hn : ¬q ∣ n := by
      rcases hf with ⟨rfl,_⟩|⟨rfl,_⟩
      · exact fun h ↦ hq.ne_one (Nat.eq_one_of_dvd_one h)
      intro hd
      have hd' := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
      exact hr.2 (dvd_mul_of_dvd_right (hd' ▸ Nat.minFac_dvd m) _)
    have hw : ¬ q ∣ r := by
      intro hd
      exact hq.ne_one (Nat.isUnit_iff.mp (hr.1 q (mul_dvd_mul hd (Nat.minFac_dvd m))))
    refine .next hq hl hn hw ?_
    have he' : r*q*k = r*m := by rw [mul_assoc,hz]
    rw [←he'] at hr ⊢
    refine ih k ht hr ?_
    intro t hu hd
    have hd' : t ∣ m := hz ▸ dvd_mul_of_dvd_right hd q
    have hlo : q ≤ t := Nat.minFac_le_of_dvd hu.two_le hd'
    exact lt_of_le_of_ne hlo fun heq ↦ hq.ne_one (Nat.isUnit_iff.mp
      (hr.1 q (mul_dvd_mul (dvd_mul_left q r) (heq.symm ▸ hd))))

lemma small_dvd (hp : p.Prime) (hu : p < 17) : p ∣ 30030 := by
  interval_cases p <;> norm_num
  all_goals norm_num at hp

lemma starting (hp : p.Prime) (hf : fits n p) (hr : Allowed p R) :
    Steps p n (R.gcd 30030) 17 R := by
  let r := R.gcd 30030
  let m := R/r
  have he : r*m=R := Nat.mul_div_cancel' (Nat.gcd_dvd_left R 30030)
  change Steps p n r 17 R
  rw [←he] at hr ⊢
  apply assemble_steps hp hf hr
  intro q hq hd
  by_contra! h
  have hw : q ∣ r := Nat.dvd_gcd (he ▸ dvd_mul_of_dvd_right hd r) (small_dvd hq h)
  exact hq.ne_one (Nat.isUnit_iff.mp (hr.1 q (mul_dvd_mul hw hd)))

end A379442.Run
end
namespace A379442.Run
open A379442.Pack

structure Input where
  n : ℕ
  qs : List ℕ
  phi : ℕ
  d : ℕ
  e : ℕ
  c : ℕ
  ordinary : ℕ
  weighted : ℕ
  hint : ℕ

def batch (n : ℕ) (qs : List ℕ) (c e : ℕ) : Bucket :=
  let m := Nat.mul n qs.prod
  let D := Nat.mul (denFor n) (denomin qs)
  ⟨n,qs.prod,divis qs,densityLo m D,densityHi m D,c,e⟩

def drive (g : Bucket) (o w a : ℕ) := cached (start g (memo (adjusted g o (dhi g.which) w)) a)

def settings (g : Bucket) (phi d e : ℕ) :=
  let n := Nat.mul g.which g.w
  Bool.and (periodicOK n phi d) (Bool.and (highOK n phi d g.e)
    (Bool.and (contained e g.c 15) (Bool.and (Nat.ble g.rlo scale) (Bool.and (Nat.ble g.rhi scale)
      (Bool.and (Nat.ble g.e g.c) (Bool.and (Nat.ble g.rhi g.c)
        (compactLow g g.rlo g.rhi e true)))))))

def readyFor (g : Bucket) (phi d o w : ℕ) :=
  Bool.and (settings g phi d o)
    (Bool.and (Nat.ble (dlo g.which) scale) (Bool.and (Nat.ble (dhi g.which) scale)
      (compactLow g (dlo g.which) (dhi g.which) w false)))

def prep (a : Input) :=
  match a with
  | ⟨n,qs,phi,d,e,c,o,w,_⟩ => readyFor (batch n qs c e) phi d o w
def powered (a : Input) :=
  match a with
  | ⟨n,qs,_,_,e,c,o,w,h⟩ => drive (batch n qs c e) o w h

end A379442.Run
noncomputable section
namespace A379442.Run
open A379442.Pack A379442.Action A379442.Sieve A379442.Numerical
variable {n r s q p phi c d e o w h R k : ℕ} {qs : List ℕ} {g : Bucket} {a : Input}

lemma drive_sound (hw : Squarefree g.w) (hp : g.which = 1 ∨ g.which.Prime)
    (hm : Wheel g.which g.w (g.which*g.w) 1 g.ds)
    (hr : enclosed g.rlo g.rhi (rho (g.which*g.w))) (hc : readyFor g phi d o w = true)
    (a : ℕ) : Sound (drive g o w a) := by
  simp only [readyFor,Bool.and_eq_true,Nat.ble_eq,compactLow_eq] at hc
  obtain ⟨ht,h₁,h₂,h₃⟩ := hc
  have hf : settings g phi d o = setup g phi d o := by
    unfold settings setup
    rw [compactLow_eq]
  rw [hf] at ht
  rw [drive,cached_eq,memo_eq]
  exact start_sound ⟨hp,hw,setup_sound hp hw hr ht,hm⟩
    (adjusted_sound hp hw hm hr ht (density_pair hp) h₁ h₂ h₃) a

lemma batch_sound (hp : n = 1 ∨ n.Prime) (hw : Squarefree (n*qs.prod))
    (hq : ∀ q ∈ qs, Nat.Prime q) (hc : readyFor (batch n qs c e) phi d o w = true) (a : ℕ) :
    Sound (drive (batch n qs c e) o w a) := by
  obtain ⟨hm,hr⟩ := wheel_list hq hw
  have hu := hw.squarefree_of_dvd (dvd_mul_left qs.prod n)
  have ht := density_ratio (n*qs.prod) (Nat.mul_pos (den_pos n) (denomin_pos qs))
  refine drive_sound (g:=batch n qs c e) hu hp hm ?_ hc a
  change enclosed (densityLo (n*qs.prod) (denFor n*denomin qs)) (densityHi (n*qs.prod) (denFor n*denomin qs)) (rho (n*qs.prod))
  rw [hr,rho_id hp]
  rw [Nat.cast_mul,Nat.cast_mul] at ht
  convert ht using 1
  ring

lemma powered_sound (hp : p.Prime) (hf : fits a.n p) (hr : Allowed p a.qs.prod)
    (hq : ∀ q ∈ a.qs, Nat.Prime q) (hc : prep a = true) : Sound (powered a) := by
  have hu : (a.n = 1 ∨ a.n.Prime) ∧ Squarefree (a.n*a.qs.prod) := by
    rcases hf with ⟨hh,_⟩|⟨hh,_⟩
    · rw [hh,one_mul];exact ⟨Or.inl rfl,hr.1⟩
    rw [hh,Nat.squarefree_mul_iff]
    exact ⟨Or.inr hp,hp.coprime_iff_not_dvd.mpr hr.2,hp.squarefree,hr.1⟩
  cases a
  exact batch_sound hu.1 hu.2 hq hc _

def approves (a : Input) :=
  ∀ p R, p.Prime → fits a.n p → Allowed p R → a.qs.prod = R.gcd 30030 → covered p R

end A379442.Run
end
noncomputable section
namespace A379442.Run
open A379442.Pack A379442.Action A379442.Numerical A379442.Sieve
variable {z : Node} {s k : ℕ} {a : Input}

def frontier (z : Node) (s : ℕ) :=
  ∀ p R q, Sound z → p.Prime → fits z.g.which p → 17 ≤ s → s ≤ q →
    q.Prime → ¬q ∣ z.g.which → ¬q ∣ z.r → Steps p z.g.which (z.r*q) (q+1) R → covered p R

def full (z : Node) (s : ℕ) :=
  ∀ p R, Sound z → p.Prime → fits z.g.which p → 17 ≤ s →
    Steps p z.g.which z.r s R → covered p R

lemma entrance (h : mainLeaf z = true) (hf : frontier z s) : full z s := by
  intro p R hs hp hn hl ht
  cases ht with
  | base hr => exact mainLeaf_ok z p hs hp hn hr h
  | next hq hz hu hw hc => exact hf p R _ hs hp hn hl hz hq hu hw hc

lemma fork (hh : slideOK z.m (safeRoot s) = true) (hc : full (stepNode z s) (s+1))
    (hm : frontier z (s+1)) : frontier z s := by
  intro p R q hs hp hn hl hz hq hu hw ht
  rcases eq_or_lt_of_le hz with rfl|hz
  · rw [stepNode,cached_eq] at hc
    exact hc p R (advance_sound hs hq hu hw hh) hp hn (by omega) ht
  exact hm p R q hs hp hn (by omega) hz hq hu hw ht

lemma cached_visits : visits (fun t ↦ examine 7 (cached t)) := by
  simp only [examine_eq,cached_eq]
  exact tree_sound mainLeaf_ok _

lemma slices (k : ℕ) (hd : descendAll z k s = true) (hf : frontier z (s+k)) : frontier z s := by
  induction k generalizing s with
  | zero => exact hf
  | succ k ih =>
    rw [descendAll,Bool.and_eq_true,Nat.add_eq] at hd
    rw [show s+(k+1)=s+1+k by omega] at hf
    have hm := ih hd.2 hf
    intro p R q hs hp hn hl hz hq hu hw ht
    rcases eq_or_lt_of_le hz with rfl|hz
    · have hh := hd.1
      rw [descend,possible_prime hq,cond_true,Bool.and_eq_true] at hh
      exact cached_visits (advance z s) p R (s+1) (advance_sound hs hq hu hw hh.1)
        hp hn (by omega) ht hh.2
    exact hm p R q hs hp hn (by omega) hz hq hu hw ht

lemma finishFront (hc : completed z s = true) : frontier z s := by
  intro p R q hs hp hn hl hz hq hu hw ht
  exact walk_sound cached_visits hs hp hn hq hu hw ht hl hz hc

lemma finishFull (hc : examine 8 z s = true) : full z s := by
  rw [examine_eq] at hc
  intro p R hs hp hn hl ht
  exact tree_sound mainLeaf_ok 8 z p R s hs hp hn hl ht hc

lemma approved (hq : ∀ q ∈ a.qs, Nat.Prime q)
    (hc : prep a = true) (ht : full (powered a) 17) : approves a := by
  intro p R hp hf hr he
  have hs := starting hp hf hr
  rw [←he] at hs
  have hu := powered_sound hp hf hs.allowed hq hc
  cases a
  exact ht _ _ hu hp hf le_rfl hs

end A379442.Run
end

namespace A379442.Run
open A379442.Pack A379442.Numerical

def qualified (a : Input) :=
  Bool.and (a.qs.all (fun q ↦ decide (Nat.Prime q))) (prep a)

structure Seal where
  src : Input
  ok : approves src

def sealSplit (a : Input) (hv : qualified a = true) (h : full (powered a) 17) : Seal :=
  ⟨a,by
    rw [qualified,Bool.and_eq_true] at hv
    exact approved (fun q hq ↦ of_decide_eq_true (List.all_eq_true.mp hv.1 q hq)) hv.2 h⟩

def checked (a : Input) (hv : qualified a = true) (ht : examine 8 (powered a) 17 = true) : Seal :=
  sealSplit a hv (finishFull ht)

def matchesWheel (n w : ℕ) (s : Seal) :=
  Bool.and (Nat.beq s.src.n n) (Nat.beq s.src.qs.prod w)

def complete (ss : List Seal) :=
  [1,2,3,5].all fun n ↦ (divis [2,3,5,7,11,13]).all fun w ↦
    Bool.or (Bool.and (Bool.not (Nat.beq n 1)) (Nat.beq (Nat.mod w n) 0))
      (ss.any (matchesWheel n w))

lemma divis_all (qs : List ℕ) (h : ∀ q ∈ qs, Nat.Prime q) (w : ℕ) (hw : w ∣ qs.prod) :
    w ∈ divis qs := by
  induction qs generalizing w with
  | nil => rw [Nat.eq_one_of_dvd_one hw];simp [divis]
  | cons q qs ih =>
    have hq := h q (by simp)
    have hu := ih (fun t ht ↦ h t (List.mem_cons_of_mem q ht))
    rw [List.prod_cons] at hw
    change w ∈ divis qs ++ (divis qs).map (q * ·)
    rw [List.mem_append]
    by_cases hq' : q ∣ w
    · obtain ⟨d,rfl⟩ := hq'
      exact Or.inr (List.mem_map.mpr ⟨d,hu _ ((Nat.mul_dvd_mul_iff_left hq.pos).mp hw),rfl⟩)
    exact Or.inl (hu _ ((hq.coprime_iff_not_dvd.mpr hq').symm.dvd_of_dvd_mul_left hw))

lemma accepted (ss : List Seal) (h : complete ss = true) : Grid := by
  intro p R A v j hp hr ha hv hj
  have ht : ∃ n ∈ [1,2,3,5], fits n p := by
    by_cases hk : 7 ≤ p
    · exact ⟨1,by simp,Or.inl ⟨rfl,hk⟩⟩
    have hn : p = 2 ∨ p = 3 ∨ p = 5 := by
      interval_cases p <;> norm_num
      all_goals norm_num at hp
    exact ⟨p,by simp [hn],Or.inr ⟨rfl,hn⟩⟩
  obtain ⟨n,hn,hf⟩ := ht
  have hm : R.gcd 30030 ∈ divis [2,3,5,7,11,13] := by
    apply divis_all
    · intro t ht
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    exact Nat.gcd_dvd_right _ _
  have hh := List.all_eq_true.mp (List.all_eq_true.mp h n hn) _ hm
  rw [Bool.or_eq_true,Bool.and_eq_true,Nat.beq_eq] at hh
  rcases hh with hz|hz
  · have he : n=p := hf.elim (fun t ↦ by rw [t.1] at hz;exact (Bool.false_ne_true hz.1).elim) And.left
    exact (hr.2 (he ▸ dvd_trans (Nat.dvd_of_mod_eq_zero hz.2) (Nat.gcd_dvd_left R _))).elim
  obtain ⟨s,_,hs⟩ := List.any_eq_true.mp hz
  rw [matchesWheel,Bool.and_eq_true,Nat.beq_eq,Nat.beq_eq] at hs
  exact s.ok p R hp (hs.1.symm ▸ hf) hr hs.2 A v j ha hv hj

end A379442.Run
namespace A379442.Run

set_option maxRecDepth 8192 in
set_option maxHeartbeats 50000000 in
def ledger0 : List Seal := [
  sealSplit ⟨2,[],1,1,504143646408840,594800000000000,0x1d50025f002ea0034e003f400579005c2005de008d5009b700dfb00a770112c011b00173c,0x1d50025f002ea0034e003f400579005c2005de008d5009b700dfb00a770112c011b00173c,0xeedececebebeaeae9e94848575763637372822223333e4e4e5e5e6e6eeeeeeeeeeeee2e2e2e3e3e3e3e4e4e4e4e5e5e5e5e6e6e6e6e7e7e7e7⟩ (by decide +kernel) (entrance (by decide +kernel) (fork (by decide +kernel) (entrance (by decide +kernel) (slices 5 (by decide +kernel) (slices 8 (by decide +kernel) (slices 232 (by decide +kernel) (finishFront (by decide +kernel)))))) (slices 1 (by decide +kernel) (fork (by decide +kernel) (entrance (by decide +kernel) (slices 21 (by decide +kernel) (finishFront (by decide +kernel)))) (slices 9 (by decide +kernel) (slices 8 (by decide +kernel) (slices 24 (by decide +kernel) (finishFront (by decide +kernel))))))))),
  sealSplit ⟨2,[3],2,4,338244321669737,696100000000000,0x1900027a001e900268003c9004400040e0047e0078c0060400b4700b5c00ce100ad501b31,0x2df003b900427004970077c009180062100c000119d00c710152d01ea20140d00e030173c,0xeebebeaeae929283837474554546363727233324e3e5e5e6e6ececedeeeeeeeeeeeee4e3e3e3e3e4e4e4e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8⟩ (by decide +kernel) (entrance (by decide +kernel) (fork (by decide +kernel) (entrance (by decide +kernel) (slices 5 (by decide +kernel) (slices 14 (by decide +kernel) (finishFront (by decide +kernel))))) (slices 1 (by decide +kernel) (fork (by decide +kernel) (entrance (by decide +kernel) (slices 59 (by decide +kernel) (finishFront (by decide +kernel)))) (slices 9 (by decide +kernel) (slices 12 (by decide +kernel) (slices 138 (by decide +kernel) (finishFront (by decide +kernel))))))))),
  sealSplit ⟨2,[5],4,8,487071823204420,662300000000000,0x186001ec00306002bd0032f004d2004d9005e2006c70092000a43008d600cae01642019df,0x52c005e4004f100780009a100a2a00a980099f01b8b0190a01ed80120400d5a011b00173c,0xeeeeeeeeeeeeeee3e3e45455454636372323e4e4e3e3e6e6e7e7e8e8e9e9eaeaebe4e4e3e3e3e3e4e4e4e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8⟩ (by decide +kernel) (entrance (by decide +kernel) (fork (by decide +kernel) (entrance (by decide +kernel) (slices 13 (by decide +kernel) (finishFront (by decide +kernel)))) (slices 5 (by decide +kernel) (slices 14 (by decide +kernel) (slices 550 (by decide +kernel) (finishFront (by decide +kernel))))))),
  sealSplit ⟨2,[7],6,12,559138572556095,645400000000000,0x1af001f7002bc002fc00420003d3007130067c009ba0074d00b9f00b210156f0151d01936,0x585007ff0083400af0008f000dd701a7901add0198301a9e014540120401102011b00173c,0xeeeeeeeeeeeeeeeeeee4e4e5e5e62623e3e4e2e5e5e6e6e7e7e8e8e9e9eaeaebebece5e3e3e3e3e4e4e4e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8⟩ (by decide +kernel) (entrance (by decide +kernel) (fork (by decide +kernel) (entrance (by decide +kernel) (slices 173 (by decide +kernel) (finishFront (by decide +kernel)))) (slices 11 (by decide +kernel) (slices 458 (by decide +kernel) (finishFront (by decide +kernel)))))),
  sealSplit ⟨2,[11],10,20,628966713848683,628966713848683,0x1c00020e0031100355002ea0054d00642005c500867006ed00c1f00e33014aa013f90188d,0x5cd009270080e00c3d00af9016ff0155d01bf501d100103100cf200e4f0112c011b00173c,0xeeeeeeeeeeeeeeeeeeeeeeeee2ee23e3e4e4e2e5e6e6e7e7e8e8e6e6e7e7e8e4e4e5e5e6e3e3e3e4e4e4e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8⟩ (by decide +kernel) (entrance (by decide +kernel) (slices 2 (by decide +kernel) (slices 22 (by decide +kernel) (finishFront (by decide +kernel))))),
  sealSplit ⟨2,[13],12,24,648468403674524,648468403674524,0x20e001fc002940038200438004fc004eb005cf0065b0070100b3300daa0142a013a50185d,0x62b006be0082000c91015aa016820170001a4600ff200f0e00cf200b450112c011b00173c,0xeeeeeeeeeeeeeeeeeeeeeee2e2e313e4e4e5e5e6e6e7e4e4e5e5e6e6e7e7e8e8e5e5e6e6e3e3e3e4e4e4e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8⟩ (by decide +kernel) (entrance (by decide +kernel) (slices 6 (by decide +kernel) (finishFront (by decide +kernel)))),
  sealSplit ⟨2,[5,3],8,28,327562922038061,746700000000000,0x16f001aa0020000260002b90043f0041d0041600553006d800aef009b700c5500da101d2b,0x8690074400d5f00cad010150121e0255e01fd10113201bd6026d1016c201d4c00e030173c,0xeeeeeeeeeee2e2e3e3e4444535362624e4e3e4e4e5e7e6e6e7e7e8e8e9e9eaeaebebece4e3e4e4e4e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8⟩ (by decide +kernel) (entrance (by decide +kernel) (fork (by decide +kernel) (entrance (by decide +kernel) (slices 23 (by decide +kernel) (finishFront (by decide +kernel)))) (slices 5 (by decide +kernel) (slices 14 (by decide +kernel) (finishFront (by decide +kernel)))))),
  sealSplit ⟨2,[7,3],12,48,418987484496562,734100000000000,0x199001c40025b00291003fe003d7004b2004f7008e9005f1008b800b7000bb600cee01cad,0x8ca00a9000b7001016015dd01f0c0183a00d5a017aa022a000cf2016c20140d00e030173c,0xeeeeeeeeeee2e2e3e3e4e45555e624e3e5e4e4e4e4e5e5e6e6e7e7e8e8e9e9eae4e4e5e5e6e6e4e4e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8⟩ (by decide +kernel) (entrance (by decide +kernel) (slices 2 (by decide +kernel) (slices 12 (by decide +kernel) (finishFront (by decide +kernel))))),
  sealSplit ⟨2,[11,3],20,76,451952980330680,721400000000000,0x1b3001e60023c0025c00273004400041e004e40073a00784007fa00aa600f7f00c3b01c2e,0x86600f4d010f50131102850013af00f5c0189901ff40102a00cf201ea20140d00e030173c,0xeeeeeeeeeeeeeee3e3e4e335e4e4e5e5e4e4e5e5e6e6e7e6e6e7e7e8e8e5e5e6e6e7e7e8e5e4e4e4e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8⟩ (by decide +kernel) (entrance (by decide +kernel) (slices 6 (by decide +kernel) (finishFront (by decide +kernel)))),
  sealSplit ⟨2,[7,5],24,88,562065621828843,704500000000000,0x1b60021c002e30037e003000063a0071b0060300b2d009f400b9800f7400ffa0191d01b85,0xdc6011f101dfb025d2021d801e7301b4901ca8030d10295501c3901e5e01258011b00173c,0xeeeeeeeeeeeeeee3e3e4535344443533e3e4e4e4e5e5e6e6e7e7e8e8e9e9eaeae4e4e4e4e5e4e4e4e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8⟩ (by decide +kernel) (entrance (by decide +kernel) (slices 2 (by decide +kernel) (slices 12 (by decide +kernel) (finishFront (by decide +kernel))))),
  sealSplit ⟨2,[13,3],24,96,485926313380628,717800000000000,0x191002450023000284003dc00440003b0004fd005b100612008c100a8c00f2000c0801c0a,0xd7e00ff300da201e4a02599010e200f6501e8800ff20102a00cf201ea20140d00e030173c,0xeeeeeeeeeeeeeee3e3e4e3e3e4e3e5e4e4e5e5e4e4e5e5e6e6e7e7e8e8e5e5e6e6e7e7e8e5e4e4e4e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8⟩ (by decide +kernel) (entrance (by decide +kernel) (slices 12 (by decide +kernel) (finishFront (by decide +kernel)))),
  sealSplit ⟨2,[11,5],40,160,678690470754761,690500000000000,0x1c90020900352002e800340003fd005840081b007710097900c5600b8f00ee10182901af9,0xf7101c3c014b601fa80189f00ccd00e54022dd0243200e0701c390199600d5a011b00173c,0xeeeeeeeeeeeeeeeeeee3e3e4e4e5e3e3e3e3e4e4e3e5e4e4e5e5e6e6e7e7e8e8e9e5e5e5e5e4e4e4e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8⟩ (by decide +kernel) (entrance (by decide +kernel) (slices 14 (by decide +kernel) (finishFront (by decide +kernel)))),
  checked ⟨2,[13,5],48,176,651863088038184,686400000000000,0x18d001f7002ca0032b0031e004c7004e900626005c40059c00d0100a4400e90017e401ad0,0x14f601ea001c570167f00eed018e301555022d8012560122201c390191000d5a011b00173c,0xeeeeeeeeeeeeeeeee3e3e4e4e5e3e3e4e3e5e4e4e3e5e4e4e5e5e6e6e7e7e8e8e5e5e6e5e5e4e4e4e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8⟩ (by decide +kernel) (by decide +kernel),
  sealSplit ⟨2,[11,7],60,218,720488021700622,720488021700622,0x1ac001fe002db003bf00379004290077d006b4009a900d3400a8900dd3018040171d01a5e,0x20c80182201c560171701e6d01002021cc02cee020a10208601bb50199601102011b00173c,0xeeeeeeeeeeeeeeeeeeeee4e4e5e533e3e4e4e5e5e3e3e4e4e5e5e6e6e7e7e4e4e5e4e5e5e5e4e4e4e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8⟩ (by decide +kernel) (entrance (by decide +kernel) (slices 30 (by decide +kernel) (finishFront (by decide +kernel)))),
  sealSplit ⟨2,[13,7],72,274,771186254095610,771186254095610,0x1bb001fa002380039f0040b00432006be006a9007de00a1e00b71009cf017a6016d401a34,0x1a0a01e210182d01b0201533017bf0291f02ccd00c6101dbb01bb5015b601102011b00173c,0xeeeeeeeeeeeeeee3e3e4e4e5e5e3e3e4e4e5e2e5e3e3e4e4e5e5e6e6e7e7e4e4e5e4e6e5e5e6e4e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8e9⟩ (by decide +kernel) (entrance (by decide +kernel) (slices 314 (by decide +kernel) (finishFront (by decide +kernel)))),
  sealSplit ⟨2,[7,5,3],48,318,414860750930207,778400000000000,0x149001ef0021c002b5003a70043d005910055f00862009530080e011c400b6b00f6101e68,0x229e02427016b50121502ce001f0c022d30220b013d60284401ed8024910211c00e030173c,0xeeeeeeeeeee2e2e3e3e4e4e5e4e6e4e4e5e5e4e5e5e5e4e4e5e5e6e6e7e7e8e6e9e7e7e8e8e5e4e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8e9e9e9⟩ (by decide +kernel) (entrance (by decide +kernel) (slices 2 (by decide +kernel) (slices 34 (by decide +kernel) (finishFront (by decide +kernel))))),
  checked ⟨2,[13,11],120,460,872646651729448,872646651729448,0x1d70022e002f300384003d2006c0004f90057700b80008fd008e00112101768015c401997,0x1f4501efa019c50142a01d9002ea10237b02ccd0215d01aa101454015b60112c011b00173c,0xeeeeeeeeeeeeeee3e3e4e4e5e5e323e4e4e4e5e5e3e3e4e4e5e5e6e6e7e7e4e4e4e5e5e5e6e6e4e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8e9⟩ (by decide +kernel) (by decide +kernel),
  sealSplit ⟨2,[11,5,3],80,530,466670725334714,767900000000000,0x14f001bf00275002300029a0038c0049d005f500681006670094100b7d009fa00ecc01dff,0x23c3012c701d170290e01d54014b101e4d027a601f13014ee01ed8016c201d4c00e030173c,0xeeeeeeeeeee2e2e3e3e4e3e4e4e4e5e4e4e5e5e6e3e3e4e4e5e5e6e6e7e7e8e8e9e9e6e6e7e7e8e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8e9e9e9⟩ (by decide +kernel) (entrance (by decide +kernel) (slices 66 (by decide +kernel) (finishFront (by decide +kernel)))),
  sealSplit ⟨2,[13,5,3],96,696,522331557095688,764800000000000,0x149001d10024200285003660043f003a7004830068800591009c1007b300a5000ea101de0,0x1a9100ee702a5d015c601fb3019700319302f7a01e36014ee01ed8016c201d4c00e030173c,0xeeeeeeeeeee2e2e3e3e4e4e4e4e3e5e4e4e5e5e6e6e7e4e4e5e5e6e6e7e7e8e8e5e5e6e6e7e7e8e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8e9e9e9⟩ (by decide +kernel) (entrance (by decide +kernel) (slices 54 (by decide +kernel) (finishFront (by decide +kernel)))),
  sealSplit ⟨2,[11,7,3],120,984,651853563671028,756200000000000,0x1a40021800211002ee0036f0035b004e5005a800af00073b00b2e00d3000da500e2801d8a,0x132a01a2002aaa019da022b601754016500189901ff401cfd01454016c20140d00e030173c,0xeeeeeeeeeeeeeee3e3e3e4e4e4e4e4e4e4e4e5e5e3e3e4e4e5e5e6e5e7e6e6e7e7e7e5e8e6e6e7e7e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8e9e9⟩ (by decide +kernel) (entrance (by decide +kernel) (slices 206 (by decide +kernel) (finishFront (by decide +kernel)))),
  checked ⟨2,[13,7,3],144,912,530365390786738,753100000000000,0x179001f6002520028800382003d10052600641009980076900bb50099900d5e00dfb01d6b,0x108502622021dd01cf301acf01cd001c0e01b4e00ff201cfd01454016c20140d00e030173c,0xeeeeeeeeeee2e2e3e3e4e4e5e4e3e4e4e5e5e5e6e3e3e4e4e5e5e6e5e6e6e6e7e7e8e8e9e6e6e7e7e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8e9e9⟩ (by decide +kernel) (by decide +kernel),
  sealSplit ⟨2,[11,7,5],240,1510,736383298125424,736383298125424,0x17e0025b002f4002d5004890056f00652009af00c8300d2c00fad01129011e701ac701c7c,0x17ad03a5d04197030d002cdf02f94012fd036b202ee501e0e025fd024dc01258011b00173c,0xeeeeeeeeeeeeeeeee3e3e3e4e4e5e5e5e4e4e4e5e3e3e4e4e5e4e6e5e5e6e6e7e7e5e4e6e5e5e6e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8e9e9⟩ (by decide +kernel) (entrance (by decide +kernel) (slices 162 (by decide +kernel) (finishFront (by decide +kernel)))),
  checked ⟨2,[13,11,3],240,1506,591667614539771,741300000000000,0x1c7001ba00229003510032400549004a5006ac006b10074b00da900cd90118e00d5501cf5,0x1fc3018f60183b01e4a03a0a019a90144702df901e60016570145401ea20140d00e030173c,0xeeeeeeeeeeeeeee3e3e4e3e5e4e4e5e5e6e5e5e6e3e3e4e4e5e5e6e6e7e5e4e6e5e5e6e6e7e7e6e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨2,[13,7,5],288,2036,843730699511163,843730699511163,0x1b000235002e800267003900056c0066f0080400b0b007ba0104300e07011a001a8b01c58,0x1bac02fe302958013b7021e201f8001b7b02fe40279c01e0e025fd0232601258011b00173c,0xeeeeeeeeeeeeeee3e3e3e4e4e4e4e5e4e3e4e4e5e3e3e4e4e5e5e6e6e7e7e8e8e9e9e6e6e5e5e6e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8e9e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨2,[13,11,5],480,3090,871798564222163,871798564222163,0x1f6001ec003690040a00300004db00637008840062900b090126e010230109b019a801bd6,0x3bef024160257f0352e0319501fcb01c5a03ae90198001031025fd0232600d5a011b00173c,0xeeeeeeeeeeeeeee3e3e3e4e4e5e5e5e4e4e5e4e6e3e3e4e4e5e5e6e6e7e7e8e8e5e5e6e6e5e5e6e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8e9e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨2,[13,11,7],720,4772,1027448363118219,1027448363118219,0x23c0022a0032f0047c0043e0062d0081b0083500add00ead00cf300ff401a0b018af01b46,0x4a4f02074037a303534032ba0208b032e30426b015ef02982023170202601102011b00173c,0xeeeeeeeeeeeeeee3e3e4e4e5e5e6e3e4e4e4e5e5e3e3e4e4e5e5e5e6e6e7e7e8e5e5e6e5e5e5e6e6e5e5e6e6e6e6e7e7e7e7e8e8e8e8e9e9e9⟩ (by decide +kernel) (by decide +kernel),
  sealSplit ⟨2,[11,7,5,3],480,5820,607561484938252,796900000000000,0x191001d10029900293002d100578005cc0061400b3b0088c00e33012820093c0106601f21,0x1cd201bd702081023e7030ab018e601a7601735017b1022a0016df024910211c00e030173c,0xeeeeeeeeeee2e2e3e3e4e4e4e4e4e5e5e6e6e7e7e3e3e4e4e5e5e6e6e7e7e8e6e6e7e7e8e8e9e9e6e5e6e6e6e7e7e7e7e8e8e8e8e9e9e9e9ea⟩ (by decide +kernel) (entrance (by decide +kernel) (slices 14 (by decide +kernel) (finishFront (by decide +kernel)))),
  sealSplit ⟨2,[13,7,5,3],576,6756,606261421172477,794200000000000,0x147001ba0028700230003640055d0052e005c400a21007d100ea300f9d0098c0104101f06,0x1af802e79017f50207002cb4017a201f220285301aa5022a0016df024910211c00e030173c,0xeeeeeeeeeee2e2e3e3e4e4e5e4e4e5e5e6e6e6e5e3e3e4e4e5e5e6e6e7e7e8e8e8e7e7e8e7e9e8e6e5e6e6e6e7e7e7e7e8e8e8e8e9e9e9e9ea⟩ (by decide +kernel) (entrance (by decide +kernel) (slices 44 (by decide +kernel) (finishFront (by decide +kernel)))),
  checked ⟨2,[13,11,5,3],960,10860,658222895985134,784400000000000,0x1df001890026200323002cd003ab0052e007030060b0065e0104400ea00082000fb601ea4,0x30b8029fb032e901717024ef024f102cf3039eb029730146c016df016c201d4c00e030173c,0xeeeeeeeeeee2e2e3e3e4e4e4e5e5e5e6e6e5e2e6e3e3e4e4e5e5e6e6e7e7e8e8e9e5e5e6e6e7e7e8e8e6e6e6e7e7e7e7e8e8e8e8e9e9e9e9ea⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨2,[13,11,7,3],1440,16890,782878901307435,782878901307435,0x2150020a0021d003d4003fb0033500729008ad00af2008f70120e0105d00f2b00f1e01e39,0x1e540321e02e360193f025380156c01c0e02ae20191b022b101bb5016c20140d00e030173c,0xeeeeeeeeeeeee2e3e3e4e4e5e5e3e4e4e5e5e2e2e3e3e4e4e5e5e6e6e7e6e7e7e7e8e8e9e6e6e7e7e7e8e6e6e7e7e7e7e8e8e8e8e9e9e9e9ea⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨2,[13,11,7,5],2880,30440,1018458065411113,1018458065411113,0x20d002db0024c0049b0059c006060095b00c8500d3300f060163b0146c0136a01c1701d3d,0x49a3060c703b1d0401e03dc30377d01cea04baf027c3017d802fc102d3c01258011b00173c,0xeeeeeeeeeeeee2e3e3e3e4e4e5e5e5e6e6e5e4e4e3e3e4e4e5e5e5e5e6e6e7e7e5e5e6e6e5e5e6e6e7e7e6e6e7e7e7e7e8e8e8e8e9e9e9e9ea⟩ (by decide +kernel) (by decide +kernel),
  sealSplit ⟨2,[13,11,7,5,3],5760,106530,794266589681120,811400000000000,0x1a40024d002ed003a9004a50061800660009bf00d97007860158e0145c007850113401fb2,0x29d60329d022110212102f7402ed601c60027a60203c01cfd01c39024910211c00e030173c,0xeeeeeeeeeee2e2e3e3e4e4e4e5e5e5e5e6e5e2e2e3e3e4e4e5e5e6e6e7e7e8e8e8e8e9e9e8e8e8e8e9e7e6e7e7e7e8e8e8e8e9e9e9e9eaeaea⟩ (by decide +kernel) (entrance (by decide +kernel) (slices 86 (by decide +kernel) (finishFront (by decide +kernel))))]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 50000000 in
def ledger1 : List Seal := [
  sealSplit ⟨3,[],2,2,896255371393493,896255371393493,0x256002ff0021f0036500507005070059f0082e007d000ae700c9b010e100c9601e0f01541,0x256002ff0021f0036500507005070059f0082e007d000ae700c9b010e100c9601e0f01541,0xeeeeeeeeeeeeeeeeeeeeeeeeeeee3e3e31313222332324e4e5e5e6e6e7e7e8e8e9e9e2e2e3e3e3e3e4e4e4e4e5e5e5e5e6e6e6e6e7e7e7e7e8⟩ (by decide +kernel) (entrance (by decide +kernel) (slices 2 (by decide +kernel) (slices 18 (by decide +kernel) (finishFront (by decide +kernel))))),
  sealSplit ⟨3,[2],2,4,338244321669737,696100000000000,0x1900027a001e900268003c9004400040e0047e0078c0060400b4700b5c00ce100ad501b31,0x21e002e800369004bc0046e0054c0090a0070200db900b6b0106f012ae01e0e0129501541,0xeecebebeaea292938384747555563637373832222323e5e5e6e6ecedeeeeeeeeeeeeeee4e3e3e3e4e4e4e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8⟩ (by decide +kernel) (entrance (by decide +kernel) (slices 14 (by decide +kernel) (finishFront (by decide +kernel)))),
  sealSplit ⟨3,[5],8,14,792535297728668,876900000000000,0x1ca0022e002430035800420004c60062c006210066500c9e00a8100e9200a860224101839,0x4aa0051000578007cb00db200bcc00e7a00db901c6b0289d01fc2018e60130101e0f01541,0xeeeeeeeeeeeeeeeeeee46455554632322323e2e2e3e3e4e6e7e7e8e8e9e9eaeae4e4e3e3e3e3e4e4e4e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8⟩ (by decide +kernel) (entrance (by decide +kernel) (slices 14 (by decide +kernel) (finishFront (by decide +kernel)))),
  checked ⟨3,[7],12,24,994024128988613,994024128988613,0x1da002d700293003d6003eb003ef00473008790081b0075c007a400ce301190021350177b,0x438007ea007d30075b0084800a26013190191b025b701a45011be0144f00c9601e0f01541,0xeeeeeeeeeeeeeeeeeeeeeeeeeee222232314e2e2e3e3e6e7e5e5e6e6e7e7e8e4e4e5e5e6e3e3e4e4e4e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨3,[5,2],8,28,327562922038061,746700000000000,0x16f001aa0020000260002b90043f0041d0041600553006d800aef009b700c5500da101d2b,0x50d006f90089f00cb20108d00e26010a80195b024080178c01be300d10016fa0129501541,0xeeeeeeeeeee2e2e3e3e454554536362724e4e4e4e4e5e6e6e7e7e8e8e9e9eaeaebe5e5e5e5e6e4e4e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨3,[11],20,38,1080234793946497,1080234793946497,0x1f70027500244002b400506004600065d008420062300bb3009c000bff00fe702028016bd,0x8980071c00d5a0094f00d0d0139d0217f0277e01a4d017340106800a7500c9601e0f01541,0xeeeeeeeeeeeeeeeeeeeeeeeee2e2232314e4e2e2e3e6e4e4e5e5e6e6e7e7e4e4e5e5e6e6e3e3e4e4e4e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨3,[13],24,48,1152832717643598,1152832717643598,0x1d5002a900266002f50051b00512005900077b007fe009a200a8400fd100f6e01fdb01687,0x5e70092400aa500ba20113601468022b401a3801320011fc0106800b9900c9601e0f01541,0xeeeeeeeeeeeeeeeeeeeeeee2e2e32324e4e5e2e2e3e324e4e5e5e6e6e7e7e8e5e5e6e6e7e3e3e4e4e4e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨3,[7,2],12,48,418987484496562,734100000000000,0x199001c40025b00291003fe003d7004b2004f7008e9005f1008b800b7000bb600cee01cad,0xaaa00a2e00c0b00da90142501460028230294f0189f01cfe0111a00d1001e0e0129501541,0xeeeeeeeeeee2e2e3e354e4e535362623e3e4e3e5e5e6e6e7e7e8e8e9e9eae4e4e5e5e6e4e7e5e4e4e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨3,[11,2],20,76,451952980330680,721400000000000,0x1b3001e60023c0025c00273004400041e004e40073a00784007fa00aa600f7f00c3b01c2e,0x8f80069100b5200f4a01528025f301e3b018c001a9d015160111a012ae01e0e0129501541,0xeeeeeeeeeeeeeee3e3e4e4e535e623e3e4e4e5e5e6e6e5e5e6e6e7e7e8e8e5e5e6e6e7e7e8e5e4e4e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨3,[13,2],24,96,485926313380628,717800000000000,0x191002450023000284003dc00440003b0004fd005b100612008c100a8c00f2000c0801c0a,0x74c00ded0108b00edd01fc9025a100d4801c2c016360100b0111a012ae01e0e0129501541,0xeeeeeeeeeeeeeee3e3e4e4e3e3e3e3e4e4e5e5e6e4e4e5e5e6e6e7e7e8e8e5e5e6e6e7e7e8e5e4e4e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨3,[7,5],48,159,921542451234638,944100000000000,0x1910029d00222003d50041b0051a00859005db00b0b00dfc010220147900d17024e101a14,0x18180199201f86034d802629029f30276d01dd403518044ce024a2025400185401e0f01541,0xeeeeeeeeeeeeeeeeeeee63535444423333e3e4e4e5e5e6e6e7e7e8e8e9e9e3e3e4e4e4e4e4e4e4e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨3,[11,5],80,265,1036629479120690,1036629479120690,0x1f6002c7002690030a00386003a1005f1005da007cd0099a008ff0113b00bdb0240101976,0xcc801d7302e1501a5e01d4701491018a001fed0216e01d5601d0a021030130101e0f01541,0xeeeeeeeeeeeeeeeeeee3e3e4e4e5e3e3e3e3e4e4e5e5e4e4e5e4e4e5e5e6e6e7e7e8e8e9e9e4e4e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨3,[13,5],96,348,1148250678348426,1148250678348426,0x1f40023d0022e002c5004500054c005420066d0077f0085a009bf00ae200b80023c101948,0x117d0284101ea00165c015e70146d021ac01f88012a701d5601ade019d20130101e0f01541,0xeeeeeeeeeeeeeeeee3e3e4e4e5e3e3e4e3e3e4e4e3e3e4e4e5e5e5e5e6e6e7e7e8e8e9e7e7e7e4e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨3,[7,5,2],48,318,414860750930207,778400000000000,0x149001ef0021c002b5003a70043d005910055f00862009530080e011c400b6b00f6101e68,0xbd601608030ba0166401d9401d6b017390283902c020250701d0a018e6016fa0129501541,0xeeeeeeeeeee2e2e3e3e4e4e4e5e5e5e3e4e4e4e5e5e6e6e6e5e5e6e6e7e6e6e7e7e8e5e5e5e6e6e6e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨3,[11,7],120,492,1413574443064291,1413574443064291,0x216003090023d003e8004d50057f0074b00a990083100b8b00c0700897014770230b018c7,0x1d910323401d9d020c401afa012d20354703af5036d401fb501f2c0172600c9601e0f01541,0xeeeeeeeeeeeeeeeee3e3e4e4e5e2e3e3e3e4e4e5e3e6e4e4e5e5e6e6e7e7e8e4e4e5e5e6e6e7e5e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨3,[13,7],144,456,1184430043879987,1184430043879987,0x18f002d20025d003450039a004c90058900a4b008da00b1d00cdf00ae50140d022c801898,0x2b3402086018f901e0801a0d01d2302941029a901a3a01fb501f2c0172600c9601e0f01541,0xeeeeeeeeeeeeeee3e3e4e4e5e5e3e3e4e4e4e2e2e3e3e4e4e5e5e6e6e7e7e7e8e5e5e6e6e7e7e5e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨3,[11,5,2],80,530,466670725334714,767900000000000,0x14f001bf00275002300029a0038c0049d005f500681006670094100b7d009fa00ecc01dff,0x1c7d02480017e201fe3019540192101ee302f1803393010a401d0a01726016fa0129501541,0xeeeeeeeeeee2e2e3e3e4e4e4e4e533e324e4e5e5e5e5e6e6e5e5e6e6e7e7e8e4e4e5e5e5e5e6e6e7e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨3,[13,5,2],96,696,522331557095688,764800000000000,0x149001d10024200285003660043f003a7004830068800591009c1007b300a5000ea101de0,0x2232015dd0223901d54017bb01e82019aa0320f0164e010a401d0a01726016fa0129501541,0xeeeeeeeeeee2e2e3e3e4e4e4e5e433e4e4e5e5e5e3e6e4e4e5e5e6e6e7e7e4e4e5e5e6e5e7e6e6e7e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨3,[13,11],240,753,1322800639456360,1322800639456360,0x1bb0023300342003d200585005b800739008c000a9500f29010a600dd3012f3021ce017e8,0x1cc401e9701de201c2801e7b024c603ce80369f021c6021a501f2c00efd00c9601e0f01541,0xeeeeeeeeeeeeeee3e3e4e4e5e5e32324e4e4e2e5e3e3e4e4e5e5e6e6e7e7e4e4e5e5e6e6e6e6e5e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨3,[11,7,2],120,984,651853563671028,756200000000000,0x1a40021800211002ee0036f0035b004e5005a800af00073b00b2e00d3000da500e2801d8a,0x2eeb016ce01b8401ed80210c0265a02a9402e5a01e2e025dd01ade0172601e0e0129501541,0xeeeeeeeeeeeeeee3e3e4e4e4e5e3e3e3e4e4e5e5e3e3e4e4e5e5e6e6e7e7e8e8e9e9e5e5e6e5e5e6e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨3,[13,7,2],144,912,530365390786738,753100000000000,0x179001f6002520028800382003d10052600641009980076900bb50099900d5e00dfb01d6b,0x10a001830023b80208302404029d3032d603abc0102e0232b01ade0172601e0e0129501541,0xeeeeeeeeeee2e2e3e3e4e4e5e5e323e4e4e5e5e6e3e7e4e4e5e5e6e6e7e7e4e4e5e5e6e6e6e5e5e6e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨3,[13,11,2],240,1506,591667614539771,741300000000000,0x1c7001ba00229003510032400549004a5006ac006b10074b00da900cd90118e00d5501cf5,0x1f9f02a8c01ce7016360310d0481a018e202eb3029be0243601ade0172601e0e0129501541,0xeeeeeeeeeeeeeee3e3e4e4e5e3e4e4e4e5e5e6e6e3e4e4e4e5e5e6e6e4e4e5e5e4e5e5e5e6e5e5e6e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨3,[11,7,5],480,2910,1266407553843875,1266407553843875,0x180002d0003050032f0056000624006ba009b500e7d00a9e0154d0162000f410266901b29,0x211203cd905f0303a6d0376a037760206f03ce7045170398702e6602c4a0185401e0f01541,0xeeeeeeeeeeeeeeeee3e3e3e4e4e4e5e3e3e4e4e4e5e5e4e4e5e4e6e5e5e6e6e7e7e8e5e5e5e5e6e5e6e6e6e6e6e7e7e7e7e8e8e8e8e9e9e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨3,[13,7,5],576,3378,1267719848605041,1267719848605041,0x16600260002b0002c3004a6006e80066f008a100cd600a56015f50139000ef20263101b01,0x2c720444902fb70110a029c902c30012e602b1102d1f0398702e6602b520185401e0f01541,0xeeeeeeeeeeeeeee3e3e3e4e4e4e3e5e433e4e4e5e3e3e4e4e5e5e5e5e6e6e7e7e8e8e9e9e5e5e6e5e6e6e6e6e6e7e7e7e7e8e8e8e8e9e9e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨3,[13,11,5],960,5430,1381192234339088,1381192234339088,0x1da00247002ca003de003cb0046c0087c0093c006b200dc9011900108e00dcc0256101a6e,0x313803bfc02c0003603035c701b570332403526016bc0120f0255e024a80130101e0f01541,0xeeeeeeeeeeeeeee2e3e3e4e4e4e5e3e4e4e5e4e4e3e3e4e4e5e5e6e6e6e6e7e7e8e8e6e6e7e7e8e5e6e6e6e6e6e7e7e7e7e8e8e8e8e9e9e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨3,[11,7,5,2],480,5820,607561484938252,796900000000000,0x191001d10029900293002d100578005cc0061400b3b0088c00e33012820093c0106601f21,0x33ab039ad046dc01f5702fe7026f201a6c0392303ab501a160255e0213c016fa0129501541,0xeeeeeeeeeee2e2e3e3e3e4e4e5e5e5e6e4e4e5e5e3e3e4e4e5e5e6e5e7e6e6e7e7e5e5e6e5e7e6e6e7e7e6e6e6e7e7e7e7e8e8e8e8e9e9e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨3,[13,7,5,2],576,6756,606261421172477,794200000000000,0x147001ba0028700230003640055d0052e005c400a21007d100ea300f9d0098c0104101f06,0x2f6c03bd80370e021ee01c5c0253d02850041980200c01a450255e0213c016fa0129501541,0xeeeeeeeeeee2e2e3e3e4e4e4e5e5e6e4e6e5e5e6e3e3e4e4e5e5e6e6e7e7e8e8e5e5e6e6e7e7e6e6e7e7e6e6e6e7e7e7e7e8e8e8e8e9e9e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨3,[13,11,7],1440,8445,1637034928467254,1637034928467254,0x2a3002e9003d700580004f30071300a1000d9100a4f011950150700e75016c00247c019cd,0x58fa0311a041af0462d0322802121047d304ee802c2102ce702df00213c00c9601e0f01541,0xeeeeeeeeeeeee2e3e3e4e4e4e5e5e3e3e4e4e5e5e3e3e4e4e5e5e6e6e6e7e7e8e5e5e6e5e7e6e6e7e6e6e6e6e6e7e7e7e7e8e8e8e8e9e9e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨3,[13,11,5,2],960,10860,658222895985134,784400000000000,0x1df001890026200323002cd003ab0052e007030060b0065e0104400ea00082000fb601ea4,0x5615020830278503c240272f02cf201aa3047ad0264101f2b0255e0213c016fa0129501541,0xeeeeeeeeeee2e2e3e3e4e4e4e5e5e6e6e4e4e5e5e3e3e4e4e5e5e5e6e6e7e7e8e5e5e6e6e7e7e6e6e7e7e6e6e6e7e7e7e7e8e8e8e8e9e9e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨3,[13,11,7,2],1440,16890,782878901307435,782878901307435,0x2150020a0021d003d4003fb0033500729008ad00af2008f70120e0105d00f2b00f1e01e39,0x446c01ff7034ea03d680311803817037b80446a01bc402bc1024a20213c01e0e0129501541,0xeeeeeeeeeeeeeee3e3e4e4e5e5e6e3e4e4e4e5e5e3e3e4e4e5e5e6e6e7e7e8e8e5e5e6e6e6e5e6e6e6e7e6e6e6e7e7e7e7e8e8e8e8e9e9e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨3,[13,11,7,5],5760,53265,1592586764271434,1592586764271434,0x248003af002e30057a007a00076f00c0000ea500fea0121b01b730197f010f50279d01c03,0x538907e0405734043ec04d630462502b83046dc03df502e400382a035680185401e0f01541,0xeeeeeeeeeeeee2e3e3e3e4e4e4e5e5e6e4e4e4e4e3e3e4e4e5e4e5e5e6e6e7e7e7e7e7e8e7e7e6e6e7e6e7e7e7e7e7e8e8e8e8e9e9e9e9eaea⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨3,[13,11,7,5,2],5760,106530,794266589681120,811400000000000,0x1a40024d002ed003a9004a50061800660009bf00d97007860158e0145c007850113401fb2,0x6b9a0447903973051c203ad6020a402df4055540300201ffa02e6602b52016fa0129501541,0xeeeeeeeeeee2e2e3e3e4e4e4e5e5e6e6e7e5e2e2e3e3e4e4e5e5e6e6e6e7e7e8e8e9e6e6e7e7e6e6e7e7e8e8e7e7e7e8e8e8e8e9e9e9e9eaea⟩ (by decide +kernel) (by decide +kernel)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 50000000 in
def ledger2 : List Seal := [
  checked ⟨5,[],4,4,1290607734806630,1290607734806630,0x1f90029e0028500322005290049e0066d008d3009e900db000b3b00d150157702162013cb,0x1f90029e0028500322005290049e0066d008d3009e900db000b3b00d150157702162013cb,0xeeeeeeeeeeeeeeeeeeeeeeeeeeee3e3e31413232232324e4e5e5e6e6e7e7e8e8e9e9e3e2e3e3e3e3e4e4e4e4e5e5e5e5e6e6e6e6e7e7e7e7e8⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨5,[2],4,8,487071823204420,662300000000000,0x186001ec00306002bd0032f004d2004d9005e2006c70092000a43008d600cae01642019df,0x29d00354003ea00605006d4005d3008520090e0102f00ba600d8e01a280268c00e5c013cb,0xeecebebeaeae9e9383847475655636374728322223e3e4e4e5e6ecedeeeeeeeeeee3e3e4e3e3e3e3e4e4e4e4e5e5e5e5e6e6e6e6e7e7e7e7e8⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨5,[3],8,14,792535297728668,876900000000000,0x1ca0022e002430035800420004c60062c006210066500c9e00a8100e9200a860224101839,0x3a7004a700547005be007e20089600cd800ba700c9401342028470158a018a901b42013cb,0xeeeeeeeeeeeeeeeeeee4e465555646323133222213e3e4e4e6e7e7e8e8e9e9e3e3e4e3e5e4e3e3e4e4e4e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨5,[3,2],8,28,327562922038061,746700000000000,0x16f001aa0020000260002b90043f0041d0041600553006d800aef009b700c5500da101d2b,0x56d004db0060e007d8009e500f8a00d9100d75016fb01bbc010be01fc80140d01727013cb,0xeeeeeeeeeee2e2e3e3e4e465454626372724e3e4e4e4e5e6e6e7e7e8e8e9e9eaeaebebece5e5e4e4e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨5,[7],24,44,1350501747660391,1350501747660391,0x1d5002ea0030c0038700648005c0006f700c7800ccc00b3f00f4e00b05017f7025ab015c0,0x7660094600df900c080131000ff70172702f4c02727019ad01b7a0153d0130402162013cb,0xeeeeeeeeeeeeeeeeeeeeeeeeeee2322323e4e2e2e3e6e4e4e5e5e6e6e7e7e8e4e4e5e5e6e4e3e4e4e4e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨5,[11],40,80,1610154787452628,1610154787452628,0x234002940035f00331004e600460008bd00a8e0079b00e3600ad5011bf019d40243e014ed,0x9fd006e200eb200c5100ef001c2b025b1021cb01b6a01861013df011e30157702162013cb,0xeeeeeeeeeeeeeeeeeeeeeeeee2e223e3e4e4e2e2e3e3e4e4e5e5e6e6e7e7e8e8e9e6e6e7e4e4e5e4e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨5,[13],48,88,1566262381901991,1566262381901991,0x1e9002780035c003740054f005b800703007990060800a8600c200111501935023d5014b0,0x768008f700c1200aa9019f5027d502947016ce0149a0143d013df00d150157702162013cb,0xeeeeeeeeeeeeeeeeeeeeeee2e2e31314e4e5e2e6e3e324e4e5e5e6e6e7e7e8e5e5e6e6e7e4e4e4e4e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨5,[7,2],24,88,562065621828843,704500000000000,0x1b60021c002e30037e003000063a0071b0060300b2d009f400b9800f7400ffa0191d01b85,0x93f00ec00096600fac0127d01a8502695031c4014b501efa01b410136e0268c00e5c013cb,0xeeeeeeeeeeeeeee3e3e4e4e545332323e3e4e3e5e4e6e5e7e6e6e7e7e8e8e4e4e5e3e3e4e4e5e4e4e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨5,[7,3],48,159,921542451234638,944100000000000,0x1910029d00222003d50041b0051a00859005db00b0b00dfc010220147900d17024e101a14,0xd5300dd20121e01538022400279c0176500e5901b4c022d3015dd0235a01e5001b42013cb,0xeeeeeeeeeeeeeeeeeeeeeeeee3e2e4e3e3e3e3e4e3e5e4e4e5e5e6e6e7e7e8e8e6e6e7e7e4e4e5e4e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨5,[11,2],40,160,678690470754761,690500000000000,0x1c90020900352002e800340003fd005840081b007710097900c5600b8f00ee10182901af9,0x8ca00c260108500cab016c502c1702ecb016f401d0501b46010be00f530268c00e5c013cb,0xeeeeeeeeeeeeeeeeeeeeeeeee2e223e3e4e4e2e3e4e4e5e5e6e6e7e7e8e8e9e5e5e3e3e4e4e5e4e4e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨5,[13,2],48,176,651863088038184,686400000000000,0x18d001f7002ca0032b0031e004c7004e900626005c40059c00d0100a4400e90017e401ad0,0x8fc0139400d4d01d5201f3e02b470104b0189401d050164e010be015a90268c00e5c013cb,0xeeeeeeeeeeeeeeeeeeeeeee3e3e3e3e4e4e5e3e3e4e4e5e5e6e6e7e7e8e8e5e5e6e3e7e4e4e5e4e4e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨5,[11,3],80,265,1036629479120690,1036629479120690,0x1f6002c7002690030a00386003a1005f1005da007cd0099a008ff0113b00bdb0240101976,0x8dd0114701263027cd01d980126801ee701f460223b016e201f120158a018a901b42013cb,0xeeeeeeeeeeeeeeeeeeeee3e3e4e4e3e2e4e3e3e4e3e5e4e4e5e5e6e6e7e7e6e6e7e7e8e5e9e6e5e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨5,[13,3],96,348,1148250678348426,1148250678348426,0x1f40023d0022e002c5004500054c005420066d0077f0085a009bf00ae200b80023c101948,0xd1500e7c01dbf026e001ea6010150226001bb501bee016e201f120158a018a901b42013cb,0xeeeeeeeeeeeeeeeeeeeee3e2e4e3e3e4e4e3e3e4e3e5e4e4e5e5e6e6e7e7e6e6e7e6e6e7e7e6e5e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨5,[7,3,2],48,318,414860750930207,778400000000000,0x149001ef0021c002b5003a70043d005910055f00862009530080e011c400b6b00f6101e68,0x141300f2500d5701fb801d1701e1501f3501cc101b1b02c2601b410158a0140d01727013cb,0xeeeeeeeeeee2e2e3e3e4e4e5e4e6443333e4e4e5e4e5e4e6e5e5e6e6e7e7e8e8e9e9e5e5e6e6e6e7e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨5,[11,3,2],80,530,466670725334714,767900000000000,0x14f001bf00275002300029a0038c0049d005f500681006670094100b7d009fa00ecc01dff,0xbc2017bb023e7011dd02ca6012f501a65018b401d2d0165c0186701fc80140d01727013cb,0xeeeeeeeeeee2e2e3e3e4e4e4e4e4e4e3e4e4e5e4e4e5e4e4e5e5e6e6e7e5e5e6e6e7e7e8e8e9e6e6e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨5,[11,7],240,755,1645818986925395,1645818986925395,0x2530035c0029b0052b007560053d00c3900ed900d93013c20148e00f2501ada0282b01731,0x39fc0343401f5902ac1029f70125503659042d4037f102be902a0501f530130402162013cb,0xeeeeeeeeeeeeeeeee3e3e4e4e5e2e3e3e3e4e4e5e3e3e4e4e5e5e6e6e7e7e8e4e4e5e5e5e4e6e5e5e6e5e5e6e6e6e6e7e7e7e7e8e8e8e8e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨5,[13,3,2],96,696,522331557095688,764800000000000,0x149001d10024200285003660043f003a7004830068800591009c1007b300a5000ea101de0,0x10f701c7a0237301c080296d01ec3011650207b011300165c0186701fc80140d01727013cb,0xeeeeeeeeeeeee2e3e3e4e4e3e4e4e4e4e4e4e4e4e4e5e4e4e5e5e6e6e7e5e8e6e6e7e7e8e8e9e6e6e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨5,[13,7],288,1018,1860128724411404,1860128724411404,0x2080031400287003cb0061e0053c00b0500c5f00b5b011d7015af00fff01a70027d0016fc,0x346d01ef80227102a6d01df802949034fb03bdd017340277d02a0501f530130402162013cb,0xeeeeeeeeeeeeeee3e3e4e4e5e5e3e3e3e3e4e4e5e3e3e4e4e5e5e6e6e7e7e8e8e5e5e6e5e7e6e5e5e6e5e5e6e6e6e6e7e7e7e7e8e8e8e8e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨5,[13,11],480,1545,1943141392857423,1943141392857423,0x242002bc003b4005210040600679009af0098e00a4f0133e0127f0156901d420267c01638,0x1f140220a02aa5024000275a03f3704701030ec0288902567022a3016ac0157702162013cb,0xeeeeeeeeeeeeeee3e3e4e4e5e2e323e3e4e4e5e5e3e3e4e4e5e5e6e6e7e7e4e5e5e5e6e6e6e6e5e5e6e5e6e6e6e6e7e7e7e7e8e8e8e8e9e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨5,[11,7,2],240,1510,736383298125424,736383298125424,0x17e0025b002f4002d5004890056f00652009af00c8300d2c00fad01129011e701ac701c7c,0x397f0164a02983024c801e13032ef02ecb03a390167702dff022a30187e0268c00e5c013cb,0xeeeeeeeeeeeeeeeee3e4e4e4e5e3e3e3e4e4e5e5e3e3e4e4e5e5e6e6e7e7e8e8e5e5e5e4e4e5e5e6e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨5,[13,7,2],288,2036,843730699511163,843730699511163,0x1b000235002e800267003900056c0066f0080400b0b007ba0104300e07011a001a8b01c58,0x191d01876026eb0190f01dfb03ab803059042ae01a14029e7022a30136e0268c00e5c013cb,0xeeeeeeeeeeeeeee3e3e4e4e5e5e323e4e4e5e2e6e3e3e4e4e5e5e6e6e7e7e4e4e5e5e6e4e4e5e5e6e6e5e5e6e6e6e6e7e7e7e7e8e8e8e8e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨5,[11,7,3],480,2910,1266407553843875,1266407553843875,0x180002d0003050032f0056000624006ba009b500e7d00a9e0154d0162000f410266901b29,0x122d0173801f7f027f4024b1015d801bea0231002b7c0178c019830235a01e5001b42013cb,0xeeeeeeeeeeeeeeeee3e3e3e3e3e3e4e3e4e4e2e5e3e3e4e4e5e5e6e6e7e7e8e8e9e9eaeaebe7e5e6e6e5e6e6e6e6e7e7e7e7e8e8e8e8e9e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨5,[13,7,3],576,3378,1267719848605041,1267719848605041,0x16600260002b0002c3004a6006e80066f008a100cd600a56015f50139000ef20263101b01,0x21dc01c8d01aea01ab7020bb021580276e01cf00147f0178c019830235a01e5001b42013cb,0xeeeeeeeeeeeeeee3e3e4e4e5e3e3e4e4e4e5e2e2e3e3e4e4e5e5e6e6e7e7e8e8e9e9eae7ebe8e8e9e6e5e6e6e6e6e7e7e7e7e8e8e8e8e9e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨5,[13,11,2],480,3090,871798564222163,871798564222163,0x1f6001ec003690040a00300004db00637008840062900b090126e010230109b019a801bd6,0x20e602b1802ed401818025e804a2903ea7023130308d02a7a0186700d150268c00e5c013cb,0xeeeeeeeeeeeeeee3e3e4e4e5e3e324e4e4e5e5e6e3e3e4e4e5e5e6e6e7e4e4e5e5e6e5e4e6e5e5e6e6e5e5e6e6e6e6e7e7e7e7e8e8e8e8e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨5,[13,11,3],960,5430,1381192234339088,1381192234339088,0x1da00247002ca003de003cb0046c0087c0093c006b200dc9011900108e00dcc0256101a6e,0x25a401e53016bf02def026fa017d2031a90263402f2c02152015dd0158a018a901b42013cb,0xeeeeeeeeeeeeeee3e2e4e3e3e4e3e3e4e4e5e2e4e3e3e4e4e5e5e6e6e7e7e8e8e9e9e5e6e6e6e7e7e8e8e6e6e6e7e7e7e7e8e8e8e8e9e9e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨5,[11,7,3,2],480,5820,607561484938252,796900000000000,0x191001d10029900293002d100578005cc0061400b3b0088c00e33012820093c0106601f21,0x2246021bc02c92015ff025430239802fca025360199c02b13022a30158a0140d01727013cb,0xeeeeeeeeeeeee2e3e3e4e4e4e4e4e4e4e5e5e6e6e3e3e4e4e5e5e6e6e7e7e8e8e9e9eae5e6e6e6e7e7e8e7e6e6e7e7e7e7e8e8e8e8e9e9e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨5,[13,7,3,2],576,6756,606261421172477,794200000000000,0x147001ba0028700230003640055d0052e005c400a21007d100ea300f9d0098c0104101f06,0x20e6033940258f02d09031bb02a7001fc502dab014c102b13022a30158a0140d01727013cb,0xeeeeeeeeeee2e2e3e3e4e4e5e4e4e5e4e5e5e5e6e3e3e4e4e5e5e6e6e7e7e8e8e8e7e9e5e6e6e6e7e7e8e7e6e6e7e7e7e7e8e8e8e8e9e9e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨5,[13,11,3,2],960,10860,658222895985134,784400000000000,0x1df001890026200323002cd003ab0052e007030060b0065e0104400ea00082000fb601ea4,0x262d01b9e026210181203ac5025ce01fa402940027be01d440201001fc80140d01727013cb,0xeeeeeeeeeeeee2e3e3e4e4e3e4e4e4e5e5e5e5e6e3e3e4e4e5e5e6e6e7e5e8e6e6e7e7e6e6e7e6e6e7e7e6e6e6e7e7e7e7e8e8e8e8e9e9e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨5,[13,11,7],2880,15220,2151382067907532,2151382067907532,0x38f002ed0045c007cd007fc0072d011a10113700b2301a7101d1a0148c01d1e02a2201853,0x79480326a057f505d5404d5b040f105de80517b029ae038ef038c8029690130402162013cb,0xeeeeeeeeeeeee2e3e3e4e4e4e5e5e3e3e4e4e4e5e3e3e4e4e5e5e5e6e6e7e7e8e5e5e6e6e7e6e6e6e6e6e7e6e7e7e7e7e8e8e8e8e9e9e9e9ea⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨5,[13,11,7,2],2880,30440,1018458065411113,1018458065411113,0x20d002db0024c0049b0059c006060095b00c8500d3300f060163b0146c0136a01c1701d3d,0x62fc035e2052ce03fef034c4054f80440004df5024ba039c602a050187e0268c00e5c013cb,0xeeeeeeeeeeeeeee3e3e4e4e5e5e6e3e4e4e4e5e5e3e3e4e4e5e5e6e6e6e7e7e8e5e9e5e5e6e5e7e6e6e7e7e8e7e7e7e7e8e8e8e8e9e9e9e9ea⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨5,[13,11,7,3],5760,53265,1592586764271434,1592586764271434,0x248003af002e30057a007a00076f00c0000ea500fea0121b01b730197f010f50279d01c03,0x39c1020de0263001bb50197201e4d032ec02f7801c7901f3c023470235a01e5001b42013cb,0xeeeeeeeeeeeee2e3e3e4e3e5e4e4e4e4e4e4e2e2e3e3e4e4e5e5e6e6e7e7e7e8e8e9e9eae7e7e8e8e9e9e7e7e8e7e7e8e8e8e8e9e9e9e9eaea⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨5,[13,11,7,3,2],5760,106530,794266589681120,811400000000000,0x1a40024d002ed003a9004a50061800660009bf00d97007860158e0145c007850113401fb2,0x322403402035930282002cce02d86026e0038f2024ba031fb02a050158a0140d01727013cb,0xeeeeeeeeeeeee2e3e3e4e4e5e4e4e5e4e5e5e2e2e3e3e4e4e5e5e6e6e7e7e8e8e9e9eaeaebe6e6e7e7e8e8e9e8e7e7e8e8e8e8e9e9e9e9eaea⟩ (by decide +kernel) (by decide +kernel)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 50000000 in
def ledger3 : List Seal := [
  sealSplit ⟨1,[],1,1,2016574585635360,2016574585635360,0x2960032a002c60041c006000060500718009ac00b67011a9010ce012f9019c201a87017c0,0x2960032a002c60041c006000060500718009ac00b67011a9010ce012f9019c201a87017c0,0xeeeeeeeeeeeeeeeeeeeeeeeeeeee3e3e3121223223e3e4e4e5e5e6e6e7e7e8e8e9e9eaeaebebe3e4e4e4e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8⟩ (by decide +kernel) (entrance (by decide +kernel) (slices 20 (by decide +kernel) (finishFront (by decide +kernel)))),
  checked ⟨1,[2],1,1,504143646408840,594800000000000,0x1d50025f002ea0034e003f400579005c2005de008d5009b700dfb00a770112c011b00173c,0x27b0047b003e100620006f2006e600a9b00b670129600eb601c3f016b802240016c2017c0,0xeeeeeeeeeeeeeeeeeee4e4e55556363721282222e3e3e4e4e6e6e7e7e8e8e9e9eae3e3e4e3e3e3e3e4e4e4e4e5e5e5e5e6e6e6e6e7e7e7e7e8⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[3],2,2,896255371393493,896255371393493,0x256002ff0021f0036500507005070059f0082e007d000ae700c9b010e100c9601e0f01541,0x3e4005840058700816008a100a0500b330115d0113101430028f801b3e0144f015a9017c0,0xeeeeeeeeeeeeeeeeeeeeee6e5e5e3e2231332222e3e3e4e4e6e7e7e8e8e9e9e3e3e4e4e4e5e3e3e4e4e4e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[5],4,4,1290607734806630,1290607734806630,0x1f90029e0028500322005290049e0066d008d3009e900db000b3b00d150157702162013cb,0x4e30059a005f000a9b00ccb00b1f009c2016d202950021cf018780157600b5001a87017c0,0xeeeeeeeeeeeeeeeeeeeeeeeeeeee3222232312e2e3e3e4e4e5e5e6e6e7e7e8e8e4e4e5e5e6e6e4e4e4e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[3,2],2,4,338244321669737,696100000000000,0x1900027a001e900268003c9004400040e0047e0078c0060400b4700b5c00ce100ad501b31,0x4f500542009100084d00999010f5010a501191020870272001016020ed01bf70204a017c0,0xeeeeeeeeeee2e2e3e3e4e455454626372723e3e4e4e4e5e6e6e7e7e8e8e9e9eaeaebe5e5e4e3e4e4e4e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[7],6,6,1481565001691285,1481565001691285,0x1f900316002d2003a1004ac00536006be0098a00a700082b00a8800d8801cd701fac014c8,0x5a50098e0095200843009090111601f73025e001ddb0175901acc00e0e0159201a87017c0,0xeeeeeeeeeeeeeeeeeeeeeeeeeee2222313e4e2e2e3e3e4e4e5e5e6e6e7e7e8e4e5e5e5e6e6e7e4e4e4e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[5,2],4,8,487071823204420,662300000000000,0x186001ec00306002bd0032f004d2004d9005e2006c70092000a43008d600cae01642019df,0x60d0095300a8100f3a0120300f430212001f9402e3f0144b018e1014d801ea2016c2017c0,0xeeeeeeeeeeeeeee3e3e4545545462627e3e3e3e3e4e4e6e6e7e7e8e8e9e9eae4e4e5e5e6e6e5e4e4e4e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[11],10,10,1666590566640793,1666590566640793,0x1de002c00035b0037c0060900699006f3007c40076900c9600ee90154c01efe01df5015c5,0x8f10068b00be700e4a012e70209f01f0101df60198d018490136b00fb3019c201a87017c0,0xeeeeeeeeeeeeeeeeeeeeeeeee2e223e3e4e4e2e5e3e3e4e4e5e5e6e6e7e7e8e8e5e5e6e6e7e7e8e4e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[13],12,12,1718264735689301,1718264735689301,0x2390029e003af004250063600630006530080d0080900aaa010cc0151701e3f01d780160e,0x8af0075200c1e011e7020fe021a40228001c1001985013100136b00fb3019c201a87017c0,0xeeeeeeeeeeeeeeeeeeeeeee2e2e3e3e4e4e5e5e6e3e3e4e4e5e5e6e6e7e7e8e5e5e6e6e7e7e7e8e4e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[7,2],6,12,559138572556095,645400000000000,0x1af001f7002bc002fc00420003d3007130067c009ba0074d00b9f00b210156f0151d01936,0xb8d00fad00d3b0115601e95020ff02f8803294018ad01fc10144c014d802240016c2017c0,0xeeeeeeeeeeeeeeeeeee4e4e535332323e3e4e3e3e5e6e6e7e7e8e8e9e9eae4e4e5e5e6e4e4e5e4e4e4e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[5,3],8,14,792535297728668,876900000000000,0x1ca0022e002430035800420004c60062c006210066500c9e00a8100e9200a860224101839,0x91f00df500c8100e7b010f002a3202dc701c0c018de01f9902f7402222023f8015a9017c0,0xeeeeeeeeeeeeeeeeeee4e465e5e32212e3e3e2e4e4e5e5e6e6e7e7e8e8e9e9eaeaebebe4e4e5e4e4e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[7,3],12,24,994024128988613,994024128988613,0x1da002d700293003d6003eb003ef00473008790081b0075c007a400ce301190021350177b,0xa2900d3300e04019d902122025df017510128302325023060168e0222201b84015a9017c0,0xeeeeeeeeeeeeeeeeeeeeeeeee3e2e4e2e2e3e3e4e3e5e4e4e5e5e6e6e7e7e8e8e9e9e7e7e5e5e5e4e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[11,2],10,20,628966713848683,628966713848683,0x1c00020e0031100355002ea0054d00642005c500867006ed00c1f00e33014aa013f90188d,0x7eb00c6800da401e520155802aa70298801342017d701c380138300fb302240016c2017c0,0xeeeeeeeeeeeeeeeeeeeeeeeee3e313e3e4e4e3e3e4e4e5e5e6e6e7e7e8e8e9e5e5e6e6e4e4e5e4e4e4e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[13,2],12,24,648468403674524,648468403674524,0x20e001fc002940038200438004fc004eb005cf0065b0070100b3300daa0142a013a50185d,0x97e00c16016eb01c2c020060299801070018fe0182901431013830133a02240016c2017c0,0xeeeeeeeeeeeeeeeeeeeeeee3e3e3e3e4e4e5e3e3e4e4e5e5e6e6e7e7e8e8e5e5e6e6e7e4e4e5e4e4e4e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[5,3,2],8,28,327562922038061,746700000000000,0x16f001aa0020000260002b90043f0041d0041600553006d800aef009b700c5500da101d2b,0x10f1011280127c017f002356023d30257901c3a02249023da019810145201bf70204a017c0,0xeeeeeeeeeee2e2e3e3e4e4e5e5e6e6e5e4e4e4e4e4e5e5e6e6e6e7e7e7e7e8e8e9e9eaeaebe8e5e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[11,3],20,38,1080234793946497,1080234793946497,0x1f70027500244002b400506004600065d008420062300bb3009c000bff00fe702028016bd,0xbc800f1d018d402d2b0215a012f1016ec01df601bcb0163d01fc3017ba0144f015a9017c0,0xeeeeeeeeeeeeeeeeeeeee3e3e4e4e3e2e4e3e3e4e3e5e4e4e5e5e6e4e5e5e6e6e7e7e7e5e5e6e6e7e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[7,5],24,44,1350501747660391,1350501747660391,0x1d5002ea0030c0038700648005c0006f700c7800ccc00b3f00f4e00b05017f7025ab015c0,0x15cb01a9b02e7403a5c023c70290801cfe03e8303981032b902ef20259700cc001a87017c0,0xeeeeeeeeeeeeeeeeeeeee3e3e4e4e2e3e3e3e4e4e5e5e4e4e5e5e6e6e7e7e8e8e9e4e4e4e5e5e6e6e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[13,3],24,48,1152832717643598,1152832717643598,0x1d5002a900266002f50051b00512005900077b007fe009a200a8400fd100f6e01fdb01687,0x106e011f301d0102806024c900fd801ec401bef013f70110501fc301b3e0144f015a9017c0,0xeeeeeeeeeeeeeeeeeeeee3e2e4e3e3e4e4e3e3e4e3e3e4e4e5e5e6e6e7e5e5e6e6e7e7e8e5e6e6e6e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[7,3,2],12,48,418987484496562,734100000000000,0x199001c40025b00291003fe003d7004b2004f7008e9005f1008b800b7000bb600cee01cad,0xe3e01354015d502abf0194a01e2b0222001e680208702f9001b6e0145201bf70204a017c0,0xeeeeeeeeeee2e2e3e3e4e4e5e4e344e3e3e4e4e5e4e5e5e6e6e6e6e6e7e7e8e8e9e9e5e5e6e6e5e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[11,5],40,80,1610154787452628,1610154787452628,0x234002940035f00331004e600460008bd00a8e0079b00e3600ad5011bf019d40243e014ed,0x2009027fb0223301d0b01dcd00ee3021fc0247802477010e40217a020bd00b5001a87017c0,0xeeeeeeeeeeeeeeeeeee3e3e4e4e5e3e3e3e3e4e4e3e3e4e4e5e5e6e6e6e6e7e7e8e8e9e9eae7e6e6e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[13,5],48,88,1566262381901991,1566262381901991,0x1e9002780035c003740054f005b800703007990060800a8600c200111501935023d5014b0,0x1ca302b61017fc0197e0135d021e001dec02a0a018e3010e4020e701b8100b5001a87017c0,0xeeeeeeeeeeeeeeeee3e3e4e4e5e3e3e4e3e5e4e4e3e3e4e4e5e5e6e6e7e7e8e8e8e8e6e6e7e6e6e7e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[11,3,2],20,76,451952980330680,721400000000000,0x1b3001e60023c0025c00273004400041e004e40073a00784007fa00aa600f7f00c3b01c2e,0x12da020b5028630148402be801a9901b810177401d34016d501727020ed01bf70204a017c0,0xeeeeeeeeeeeee2e3e3e4e4e4e4e4e4e3e4e4e5e4e4e5e4e4e5e5e6e6e7e5e5e6e6e7e7e8e8e9e9e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[7,5,2],24,88,562065621828843,704500000000000,0x1b60021c002e30037e003000063a0071b0060300b2d009f400b9800f7400ffa0191d01b85,0x1bfe021a70338a01c7501a71017ed026430309902a42019e50217a0213201ea2016c2017c0,0xeeeeeeeeeeeeeee3e3e4e4e4e4e4e3e3e3e4e4e5e3e3e4e4e5e5e6e6e7e6e8e7e7e5e5e6e6e5e5e6e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[11,7],60,109,1733497398776871,1733497398776871,0x2a2002b0004020051900426007110091300a0d0095d00e9600fce00f2f02115022ab01404,0x2c5102565021fe0279201c020251003677039990280702a4702990016200159201a87017c0,0xeeeeeeeeeeeeeeeee3e3e4e4e5e2e3e3e3e4e4e5e3e3e4e4e5e5e6e6e7e7e8e8e5e4e6e5e5e6e6e7e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[13,3,2],24,96,485926313380628,717800000000000,0x191002450023000284003dc00440003b0004fd005b100612008c100a8c00f2000c0801c0a,0x124502a34032af01ca802975021b801186023b9016c30213c01727020ed01bf70204a017c0,0xeeeeeeeeeeeee2e3e3e4e4e3e4e4e4e4e4e4e4e4e4e5e4e6e5e5e6e5e5e5e5e6e6e7e7e8e7e7e5e4e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[13,7],72,137,1842856008662578,1842856008662578,0x1fe0025d0037d00466004cd007cf00726008dc00aef00c5b01129012740207a0223e013c5,0x28d301b1c026ab01afa019b0031e30366702d400170f0290402990016200159201a87017c0,0xeeeeeeeeeeeeeee3e3e4e4e5e5e3e3e3e3e4e2e5e3e3e4e4e5e5e6e6e7e7e8e8e5e6e6e5e5e6e6e7e7e5e5e6e6e6e6e7e7e7e7e8e8e8e8e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[7,5,3],48,159,921542451234638,944100000000000,0x1910029d00222003d50041b0051a00859005db00b0b00dfc010220147900d17024e101a14,0x2f3d024c801d8c025bb03cca02b1e0253e024c0022a203bca0209102ff202a47015a9017c0,0xeeeeeeeeeeeeeeeeeee4e3e5e3e3e3e4e3e4e4e4e3e3e4e4e5e5e6e6e7e7e8e8e9e9eae4e4e5e5e6e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[11,5,2],40,160,678690470754761,690500000000000,0x1c90020900352002e800340003fd005840081b007710097900c5600b8f00ee10182901af9,0x1be30306f013ae01ded01a5602e5502ee102ee10342001dcb0198101b0901ea2016c2017c0,0xeeeeeeeeeeeeeeeeeee3e3e4e4e5e3e3e4e4e4e4e3e3e4e4e5e5e6e6e7e7e8e4e4e5e5e6e6e7e7e6e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[13,5,2],48,176,651863088038184,686400000000000,0x18d001f7002ca0032b0031e004c7004e900626005c40059c00d0100a4400e90017e401ad0,0x2b160175401dfc015cd0185702b4501c4902a0a025c001dcb01981014d801ea2016c2017c0,0xeeeeeeeeeeeeeeeee3e3e4e4e5e3e3e4e4e4e4e4e3e3e4e4e5e5e6e6e7e7e8e8e9e5e5e6e6e7e7e6e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[13,11],120,230,2083096365057498,2083096365057498,0x259003250037e0048900725008c10063f007c900efd00d0700ed0019b20231c020a601437,0x247202c020226a015a50373803bb403a120258703171027f20222e0105f019c201a87017c0,0xeeeeeeeeeeeeeee3e3e4e4e5e2e3e3e3e4e4e5e5e3e3e4e4e5e5e6e6e7e7e8e8e9e5e5e5e5e6e6e7e7e5e5e6e6e6e6e7e7e7e7e8e8e8e8e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[11,7,2],60,218,720488021700622,720488021700622,0x1ac001fe002db003bf00379004290077d006b4009a900d3400a8900dd3018040171d01a5e,0x354b00de3028980165b01fcd03bd10298802d8901e860327c01b6e01b0902240016c2017c0,0xeeeeeeeeeeeeeeeee3e4e4e4e5e3e3e3e4e4e5e5e3e3e4e4e5e5e6e6e7e7e5e5e4e4e5e5e6e5e5e6e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[11,5,3],80,265,1036629479120690,1036629479120690,0x1f6002c7002690030a00386003a1005f1005da007cd0099a008ff0113b00bdb0240101976,0x1bc50196d0244902d1d01bf10157b024e702d1702913014520202102222023f8015a9017c0,0xeeeeeeeeeeeeeeeeeee3e3e3e4e3e3e3e4e4e4e4e3e3e4e4e5e5e6e6e7e7e8e8e9e9eae6e6e5e5e6e6e5e5e6e6e6e6e7e7e7e7e8e8e8e8e9e9⟩ (by decide +kernel) (by decide +kernel)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 50000000 in
def ledger4 : List Seal := [
  checked ⟨1,[13,7,2],72,274,771186254095610,771186254095610,0x1bb001fa002380039f0040b00432006be006a9007de00a1e00b71009cf017a6016d401a34,0x139f01f9902b03014b90351503a4a032b103a24022dc02c1b01b6e014d802240016c2017c0,0xeeeeeeeeeeeeeee3e3e4e4e5e5e3e3e4e4e5e5e6e3e3e4e4e5e5e6e6e7e7e8e8e5e5e5e5e6e5e5e6e5e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[13,5,3],96,348,1148250678348426,1148250678348426,0x1f40023d0022e002c5004500054c005420066d0077f0085a009bf00ae200b80023c101948,0x1833026cd0348f0158f02452028780335002d9e025cc014520264a02222023f8015a9017c0,0xeeeeeeeeeeeeeeeee3e3e3e2e4e3e3e4e3e5e4e4e3e3e4e4e5e5e6e6e7e7e8e8e9e8e6e6e7e5e8e6e6e7e6e6e6e6e7e7e7e7e8e8e8e8e9e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[7,5,3,2],48,318,414860750930207,778400000000000,0x149001ef0021c002b5003a70043d005910055f00862009530080e011c400b6b00f6101e68,0x1cdf01fa0022da0278a032b001d40021420227f01e4d02a250217a0222201bf70204a017c0,0xeeeeeeeeeee2e2e3e3e4e4e5e4e4e5e4e4e5e5e6e3e3e4e4e5e5e6e6e7e7e8e8e9e7e7e8e8e9e7e7e6e5e6e6e6e6e7e7e7e7e8e8e8e8e9e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[11,7,3],120,492,1413574443064291,1413574443064291,0x216003090023d003e8004d50057f0074b00a990083100b8b00c0700897014770230b018c7,0x11e30266402a1103127023740146701b23020ed02a3201fc1016cd0222201b84015a9017c0,0xeeeeeeeeeeeeeeeee3e3e3e3e3e3e3e3e4e4e4e4e3e3e4e4e5e5e6e6e7e7e8e8e7e7e8e6e9e7e6e6e7e7e6e6e6e6e7e7e7e7e8e8e8e8e9e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[13,7,3],144,456,1184430043879987,1184430043879987,0x18f002d20025d003450039a004c90058900a4b008da00b1d00cdf00ae50140d022c801898,0x2669025320203601d8102142027520224b018d80173001fc1016cd0222201b84015a9017c0,0xeeeeeeeeeeeeeee3e3e4e3e5e3e3e3e4e4e5e2e4e3e3e4e4e5e5e6e6e7e7e8e8e9e9e7e7e8e8e9e6e7e7e6e6e6e6e7e7e7e7e8e8e8e8e9e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[13,11,2],120,460,872646651729448,872646651729448,0x1d70022e002f300384003d2006c0004f90057700b80008fd008e00112101768015c401997,0x1e0602aff025a702a4d0303304df902f5e01b4402f8402e4a00f7e00fb302240016c2017c0,0xeeeeeeeeeeeeeee3e3e4e4e5e3e324e4e4e5e2e6e3e3e4e4e5e5e6e6e4e4e5e5e6e6e5e5e6e5e5e6e5e5e5e6e6e6e6e7e7e7e7e8e8e8e8e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[11,5,3,2],80,530,466670725334714,767900000000000,0x14f001bf00275002300029a0038c0049d005f500681006670094100b7d009fa00ecc01dff,0x254901d9f0354301b5b036e501fe901d5901fb7025dc01d580217a0145201bf70204a017c0,0xeeeeeeeeeee2e2e3e3e4e4e4e4e4e4e5e4e4e5e5e3e3e4e4e5e5e6e6e7e5e8e6e6e7e7e8e8e7e7e8e6e5e6e6e6e6e7e7e7e7e8e8e8e8e9e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[11,7,5],240,755,1645818986925395,1645818986925395,0x2530035c0029b0052b007560053d00c3900ed900d93013c20148e00f2501ada0282b01731,0x3dbe0513e055af02b8304157037fd025000520b040fe023c403a2702fad00cc001a87017c0,0xeeeeeeeeeeeeeeeee2e3e3e4e4e4e5e3e3e4e4e4e3e3e4e4e5e5e6e6e7e7e8e7e9e5e4e6e5e5e6e6e7e7e6e6e6e7e7e7e7e8e8e8e8e9e9e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[13,5,3,2],96,696,522331557095688,764800000000000,0x149001d10024200285003660043f003a7004830068800591009c1007b300a5000ea101de0,0x2c800221a02d070260e02f7e0297302ccc0251b020a201d580217a0145201bf70204a017c0,0xeeeeeeeeeee2e2e3e3e4e4e4e5e4e4e4e4e5e5e6e3e3e4e4e5e5e6e6e7e7e8e8e9e6e6e7e7e7e8e8e9e5e6e6e6e6e7e7e7e7e8e8e8e8e9e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[13,11,3],240,753,1322800639456360,1322800639456360,0x1bb0023300342003d200585005b800739008c000a9500f29010a600dd3012f3021ce017e8,0x1b7a01586016810325902f1f01aae029b00221c02b51020ad0168e017ba0144f015a9017c0,0xeeeeeeeeeeeeeee3e2e4e3e3e4e3e3e4e4e5e5e4e3e3e4e4e5e5e6e6e7e7e8e8e9e7e5e6e6e6e7e7e8e8e9e6e6e6e7e7e7e7e8e8e8e8e9e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[13,7,5],288,1018,1860128724411404,1860128724411404,0x2080031400287003cb0061e0053c00b0500c5f00b5b011d7015af00fff01a70027d0016fc,0x3b7b0494f02750024ce028a9030b802091044bf0298f02321037ae02fad00cc001a87017c0,0xeeeeeeeeeeeeeee3e3e3e4e4e4e3e5e4e3e4e4e4e3e3e4e4e5e5e6e6e7e7e7e7e8e8e6e6e5e5e6e6e7e7e8e6e6e7e7e7e7e8e8e8e8e9e9e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[11,7,3,2],120,984,651853563671028,756200000000000,0x1a40021800211002ee0036f0035b004e5005a800af00073b00b2e00d3000da500e2801d8a,0x26f002b080333e023fb02e3a027ef02b1202281020e502f8c022900145201bf70204a017c0,0xeeeeeeeeeeeeeee3e3e4e4e4e4e3e4e4e4e4e5e5e3e3e4e4e5e5e6e6e7e7e8e7e9e8e8e9e6e6e7e7e6e5e6e6e6e6e7e7e7e7e8e8e8e8e9e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[13,7,3,2],144,912,530365390786738,753100000000000,0x179001f6002520028800382003d10052600641009980076900bb50099900d5e00dfb01d6b,0x2bee03a650287b0396c02967022d401e710340001de502f8c022900145201bf70204a017c0,0xeeeeeeeeeee2e2e3e3e4e4e5e4e4e4e4e5e5e5e6e3e3e4e4e5e5e6e6e7e7e8e8e7e7e8e5e6e6e7e7e6e5e6e6e6e6e7e7e7e7e8e8e8e8e9e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[13,11,5],480,1545,1943141392857423,1943141392857423,0x242002bc003b4005210040600679009af0098e00a4f0133e0127f0156901d420267c01638,0x45a1034ed01fbf0403b03c1c02fb0038e30397b018dd01e6d02a550260a00b5001a87017c0,0xeeeeeeeeeeeeeee2e3e3e4e4e4e5e3e4e4e4e4e4e3e3e4e4e5e5e6e6e7e7e7e8e7e7e6e6e7e7e6e6e7e7e8e6e6e7e7e7e7e8e8e8e8e9e9e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[11,7,5,2],240,1510,736383298125424,736383298125424,0x17e0025b002f4002d5004890056f00652009af00c8300d2c00fad01129011e701ac701c7c,0x4a0a03d1203e1d02d8d03937023f4025f70390e0308f02c990297f026d001ea2016c2017c0,0xeeeeeeeeeeeeeee3e3e3e4e4e4e5e5e6e4e4e2e2e3e3e4e4e5e5e5e6e6e7e7e7e7e8e6e6e5e5e6e6e6e7e6e6e6e6e7e7e7e7e8e8e8e8e9e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[13,11,3,2],240,1506,591667614539771,741300000000000,0x1c7001ba00229003510032400549004a5006ac006b10074b00da900cd90118e00d5501cf5,0x2b580303e039ba0188103dc7028e002b230262d02fa901d8a01ed0020ed01bf70204a017c0,0xeeeeeeeeeeeee2e3e3e4e4e3e4e4e4e5e5e5e6e6e3e3e4e4e5e5e6e6e7e7e8e6e6e7e7e6e6e7e7e8e6e5e6e6e6e6e7e7e7e7e8e8e8e8e9e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[13,7,5,2],288,2036,843730699511163,843730699511163,0x1b000235002e800267003900056c0066f0080400b0b007ba0104300e07011a001a8b01c58,0x41df02d9302c8602dda0206f01e0202d2b0418301a50025ee0297f0213201ea2016c2017c0,0xeeeeeeeeeeeeeee3e3e3e4e4e5e4e5e4e4e5e2e2e3e3e4e4e5e5e6e6e7e7e8e8e5e5e6e6e7e6e6e6e6e7e6e6e6e7e7e7e7e8e8e8e8e9e9e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[13,11,7],720,2386,2282188898026100,2282188898026100,0x2970037b00551006450055700b1500b8c00a1401208013e20171d013080246a0250701561,0x57e002f6505a5c04e090294d04330057380453702be103aaf03854020900159201a87017c0,0xeeeeeeeeeeeee2e3e3e4e4e4e5e5e3e3e4e4e4e5e3e3e4e4e5e5e6e6e7e7e8e8e5e6e6e5e5e6e6e7e7e7e8e6e6e7e7e7e7e8e8e8e8e9e9e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[11,7,5,3],480,2910,1266407553843875,1266407553843875,0x180002d0003050032f0056000624006ba009b500e7d00a9e0154d0162000f410266901b29,0x28bc02638035e90394a02efb022f40253e024c0023110308302a5502ff202a47015a9017c0,0xeeeeeeeeeeeeeee3e3e3e3e3e4e4e5e4e4e4e2e5e3e3e4e4e5e5e6e6e7e7e8e8e7e7e8e8e9e9eae6e6e7e7e8e7e7e7e7e8e8e8e8e9e9e9e9ea⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[13,7,5,3],576,3378,1267719848605041,1267719848605041,0x16600260002b0002c3004a6006e80066f008a100cd600a56015f50139000ef20263101b01,0x2e25037d302915019a302a970275202dc7027e3018de0308302a5502ff202a47015a9017c0,0xeeeeeeeeeeeeeee3e3e4e4e5e4e3e5e4e4e4e2e5e3e3e4e4e5e5e6e6e7e7e7e7e8e8e9e9eaeaebe6e6e7e7e8e7e7e7e7e8e8e8e8e9e9e9e9ea⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[13,11,5,2],480,3090,871798564222163,871798564222163,0x1f6001ec003690040a00300004db00637008840062900b090126e010230109b019a801bd6,0x544802dde02d3b02d8d02b080415a032ef0366503948031f70217a01b8101ea2016c2017c0,0xeeeeeeeeeeeeeee3e3e4e4e4e5e5e3e4e4e4e5e5e3e3e4e4e5e5e5e6e6e7e7e8e8e9e5e5e6e6e7e6e6e7e6e6e6e7e7e7e7e8e8e8e8e9e9e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[13,11,7,2],720,4772,1027448363118219,1027448363118219,0x23c0022a0032f0047c0043e0062d0081b0083500add00ead00cf300ff401a0b018af01b46,0x44c003d8704edc0283603c680540d0367f0379f0305a03e430229001b0902240016c2017c0,0xeeeeeeeeeeeee2e3e3e4e4e5e5e3e3e4e4e5e5e5e3e3e4e4e5e5e6e6e7e7e8e8e6e6e5e5e6e6e7e6e8e7e7e6e6e7e7e7e7e8e8e8e8e9e9e9e9⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[13,11,5,3],960,5430,1381192234339088,1381192234339088,0x1da00247002ca003de003cb0046c0087c0093c006b200dc9011900108e00dcc0256101a6e,0x341b02abc035c8029d40299e0265602e5a0322203664013270209102222023f8015a9017c0,0xeeeeeeeeeeeee2e3e3e3e3e4e4e3e5e4e4e5e4e4e3e3e4e4e5e5e6e6e7e7e8e8e9e9eaeaebe7e7e8e8e7e7e8e7e7e7e7e8e8e8e8e9e9e9e9ea⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[11,7,5,3,2],480,5820,607561484938252,796900000000000,0x191001d10029900293002d100578005cc0061400b3b0088c00e33012820093c0106601f21,0x2ad1030ae03b5c01a9e02a1202bc102c58027b70230f021bd0297f0222201bf70204a017c0,0xeeeeeeeeeee2e2e3e3e4e4e4e5e5e5e5e6e5e2e6e3e3e4e4e5e5e6e6e7e6e8e7e7e8e8e9e9eaeae9e7e8e7e6e7e7e7e7e8e8e8e8e9e9e9e9ea⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[13,7,5,3,2],576,6756,606261421172477,794200000000000,0x147001ba0028700230003640055d0052e005c400a21007d100ea300f9d0098c0104101f06,0x2fde032a60262502c9603c6a0205d0257902f8c020a2023060297f0222201bf70204a017c0,0xeeeeeeeeeee2e2e3e3e4e4e5e5e5e5e5e6e5e2e5e3e3e4e4e5e5e6e6e7e7e8e8e9e7e7e8e7e9e8e7e7e8e7e6e7e7e7e7e8e8e8e8e9e9e9e9ea⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[13,11,7,3],1440,8445,1637034928467254,1637034928467254,0x2a3002e9003d700580004f30071300a1000d9100a4f011950150700e75016c00247c019cd,0x362f0245502a05025ef01d4801d90029f4025f80224902c1b022900222201b84015a9017c0,0xeeeeeeeeeee2e2e3e3e4e3e5e4e4e4e4e4e4e5e5e3e3e4e4e5e5e6e6e7e7e7e8e8e9e9eaeaebebece7e7e8e8e7e7e7e8e8e8e8e9e9e9e9eaea⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[13,11,5,3,2],960,10860,658222895985134,784400000000000,0x1df001890026200323002cd003ab0052e007030060b0065e0104400ea00082000fb601ea4,0x3e30025c20367c032d9031490268a02db502d210330101fc50297f01b8101bf70204a017c0,0xeeeeeeeeeee2e2e3e3e4e4e4e5e4e5e5e5e5e5e6e3e3e4e4e5e5e6e6e7e7e7e8e8e8e8e9e9eaeae7e7e8e7e6e7e7e7e7e8e8e8e8e9e9e9e9ea⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[13,11,7,5],2880,15220,2151382067907532,2151382067907532,0x38f002ed0045c007cd007fc0072d011a10113700b2301a7101d1a0148c01d1e02a2201853,0x7c180796103594067120635603ed303af805a5d032ba034cb0427b039c300cc001a87017c0,0xeeeeeeeeeeeee2e3e3e3e4e4e4e5e5e5e3e4e4e4e3e3e4e4e5e5e6e6e6e6e7e7e8e7e6e6e7e7e6e6e7e7e8e8e9e7e7e8e8e8e8e9e9e9e9eaea⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[13,11,7,3,2],1440,16890,782878901307435,782878901307435,0x2150020a0021d003d4003fb0033500729008ad00af2008f70120e0105d00f2b00f1e01e39,0x3ff603eb503185024fa0345402907020ab0336b0305a03674029b101b8101bf70204a017c0,0xeeeeeeeeeeeee2e3e3e4e4e5e4e4e4e4e5e5e2e2e3e3e4e4e5e5e6e6e7e7e7e7e8e8e9e9eae6e7e7e7e8e7e6e7e7e7e7e8e8e8e8e9e9e9e9ea⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[13,11,7,5,2],2880,30440,1018458065411113,1018458065411113,0x20d002db0024c0049b0059c006060095b00c8500d3300f060163b0146c0136a01c1701d3d,0x7dc104142039ad05ef6048970308a02f5e04cca02aa203860031d3026d001ea2016c2017c0,0xeeeeeeeeeee2e2e3e3e4e4e4e5e5e6e6e4e4e2e2e3e3e4e4e5e5e5e6e6e7e6e8e7e7e8e8e7e6e6e6e7e7e8e8e8e7e7e8e8e8e8e9e9e9e9eaea⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[13,11,7,5,3],5760,53265,1592586764271434,1592586764271434,0x248003af002e30057a007a00076f00c0000ea500fea0121b01b730197f010f50279d01c03,0x2bd703f3d0260502b4d030df0398102d180258701bc90253c0341902ff202a47015a9017c0,0xeeeeeeeeeee2e2e3e3e4e4e4e4e4e5e4e4e5e5e4e3e3e4e4e5e5e6e6e7e7e8e8e9e9e9e9eaeae9e9eae7e7e8e8e9e8e8e8e8e9e9e9e9eaeaea⟩ (by decide +kernel) (by decide +kernel),
  checked ⟨1,[13,11,7,5,3,2],5760,106530,794266589681120,811400000000000,0x1a40024d002ed003a9004a50061800660009bf00d97007860158e0145c007850113401fb2,0x291b035ab0475503ce60273202bc1032170376002f04028a4031d30259701bf70204a017c0,0xeeeeeeeeeee2e2e3e3e4e4e5e5e5e5e5e6e5e2e2e3e3e4e4e5e5e6e6e7e7e8e8e9e8e8e9e9e9eaeae9e8e8e9e8e8e8e8e8e9e9e9e9eaeaeaea⟩ (by decide +kernel) (by decide +kernel)]

def ledger := ledger0 ++ ledger1 ++ ledger2 ++ ledger3 ++ ledger4
end A379442.Run

open A379442.Run in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a379442.main :=
  A379442.Numerical.reduce (accepted ledger (by decide +kernel))
