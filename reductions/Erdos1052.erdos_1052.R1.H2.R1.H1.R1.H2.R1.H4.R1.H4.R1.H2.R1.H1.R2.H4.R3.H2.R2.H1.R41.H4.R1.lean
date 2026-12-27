import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H2_R2_H1_R41

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H4.R3.H2.R2.H1.R41.H4.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H4.R3.H2.R2.H1.R41.H4
-- Credit: @MonMothma1ABY

/-!
Separate the two prime powers.  The complement C of the supplied binary forest D
is associated with the power of 17.  Set d = a - K.  After cancellation each
equation uses only its own prime power, its own prime set and the two integers
x,d.  The ratio 17^x / 2^d lies in (16/11,13/8) or (256/143,2) because
7 and 13 must be on the same side.  In particular x ≥ 7 and x ≠ 9.

The first remaining question bounds the binary denominator exponent on the
17 side alone.  The second asks for a cardinality bound on the binary side
for a FIXED denominator exponent (so 4x ≤ d bounds x as well).  Neither
question uses a unitary perfect number or a reachability relation.

To reconstruct the conclusion, the two-adic budget gives |C| ≤ d for free.
Taking finitely many cardinality bounds gives a bound on the total number of
distinct primes.  The fixed-cardinality finiteness theorem in the original
reduction then gives a uniform bound on a, without bounding any individual
prime in either question.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H2_R2_H1_R41_H4_R1

def H1 : Prop :=
  ∃ B : ℕ, ∀ (e x d : ℕ) (C : Finset ℕ),
    e % 256 = 0 → 7 ≤ x → x ≠ 9 → x ≤ e → 4*x ≤ d → C.card ≤ d →
    (∀ p ∈ C, Nat.Prime p ∧ p ≠ 2 ∧ p ≠ 5 ∧ p ≠ 17 ∧ p % 5 ≠ 4 ∧ p % 3 = 1) →
    (7 ∈ C ↔ 13 ∈ C) →
    16*2^d < 11*17^x → 17^x < 2^(d+1) →
    (7 ∈ C → 8*17^x < 13*2^d) → (7 ∉ C → 256*2^d < 143*17^x) →
    17^x*(1+17^e)*(∏ p ∈ C, (p+1)) = 2^(d+1)*17^e*∏ p ∈ C, p →
    d ≤ B

def H2 : Prop :=
  ∀ d : ℕ, ∃ L : ℕ, ∀ (a x : ℕ) (D : Finset ℕ),
    a % 8 = 4 → a.Coprime 4849845 → d ≤ a → 7 ≤ x → x ≠ 9 → 4*x ≤ d →
    (∀ p ∈ D, Nat.Prime p ∧ p ≠ 2 ∧ p ≠ 5 ∧ p ≠ 17 ∧ p % 5 ≠ 4 ∧
      (p = 3 ∨ p = 11 ∨ p % 3 = 1)) →
    3 ∈ D → 11 ∈ D → (7 ∈ D ↔ 13 ∈ D) →
    16*2^d < 11*17^x → 17^x < 2^(d+1) →
    (7 ∈ D → 256*2^d < 143*17^x) → (7 ∉ D → 8*17^x < 13*2^d) →
    2^d*((2^a+1)*(∏ p ∈ D, (p+1))) = 17^x*2^a*∏ p ∈ D, p →
    D.card ≤ L

open OMA.R_Erdos1052_erdos_1052_R1 (finite_card_primeFactors)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H2_R2
  (aforest_identity eforest_identity mem_iff_of_dvd two_budget)

private theorem subratio {T S : Finset ℕ} (h : T ⊆ S) {u v : ℕ}
    (he : u * (∏ p ∈ T, p) = v * ∏ p ∈ T, (p+1)) :
    u * (∏ p ∈ S, p) ≤ v * ∏ p ∈ S, (p+1) := by
  have hl : (∏ p ∈ S \ T, p) ≤ ∏ p ∈ S \ T, (p+1) :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.le_succ _)
  rw [← Finset.prod_sdiff h (f := fun p => p), ← Finset.prod_sdiff h (f := fun p => p+1)]
  simpa only [mul_left_comm, mul_comm, mul_assoc] using
    (Nat.mul_le_mul he.le hl)

private theorem side_gap {A E X Y U V W Z : ℕ}
    (hX : 0 < X) (hY : 0 < Y) (hU : 0 < U) (hW : 0 < W)
    (ha : Y * ((A+1)*V) = X*A*U) (hb : X*(1+E)*Z = Y*2*E*W) :
    (256*U ≤ 143*V → 256*Y < 143*X) ∧ (16*W ≤ 13*Z → 8*X < 13*Y) := by
  constructor
  · intro hu
    have hv : 0 < V := by omega
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (A*U))
    calc
      256*Y*(A*U) = Y*A*(256*U) := by ring
      _ ≤ Y*A*(143*V) := Nat.mul_le_mul_left _ hu
      _ < Y*(A+1)*(143*V) := by gcongr; omega
      _ = 143*(Y*((A+1)*V)) := by ring
      _ = 143*X*(A*U) := by rw [ha]; ring
  · intro hw
    have hz : 0 < Z := by omega
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (2*E*W))
    calc
      8*X*(2*E*W) = X*E*(16*W) := by ring
      _ ≤ X*E*(13*Z) := Nat.mul_le_mul_left _ hw
      _ < X*(1+E)*(13*Z) := by gcongr; omega
      _ = 13*(X*(1+E)*Z) := by ring
      _ = 13*Y*(2*E*W) := by rw [hb]; ring

private theorem normalize_forest {a K x e V U W Z : ℕ} (hk : K ≤ a)
    (ha : (2^a+1)*V = 17^x*2^K*U)
    (hb : 17^x*2^K*(1+17^e)*Z = 2^(a+1)*17^e*W) :
    2^(a-K)*((2^a+1)*V) = 17^x*2^a*U ∧
    17^x*(1+17^e)*Z = 2^(a-K+1)*17^e*W := by
  have hh : 2^(a-K)*2^K = (2:ℕ)^a := by rw [← pow_add, Nat.sub_add_cancel hk]
  constructor
  · rw [ha]
    calc
      _ = 17^x*(2^(a-K)*2^K)*U := by ring
      _ = _ := by rw [hh]
  · apply Nat.eq_of_mul_eq_mul_left (show 0 < (2:ℕ)^K by positivity)
    calc
      _ = 17^x*2^K*(1+17^e)*Z := by ring
      _ = _ := by rw [hb, pow_succ, pow_succ (2:ℕ) (a-K), ← hh]; ring

private theorem gap_min {d x : ℕ} (lo : 16*2^d < 11*17^x) (hi : 17^x < 2^(d+1)) :
    7 ≤ x ∧ 4*x ≤ d := by
  have hu : (2:ℕ)^(4*x) ≤ 17^x := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have hd : 4*x ≤ d := by
    by_contra! ht
    exact (not_le.mpr (hu.trans_lt hi)) (Nat.pow_le_pow_right (by decide) ht)
  have hl := lt_of_le_of_lt (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_right (by decide : 0 < 2) hd)) lo
  refine ⟨?_,hd⟩
  by_contra! hs
  interval_cases x <;> norm_num at hl

private theorem side_card {P D : Finset ℕ} {a K v : ℕ} (sub : D ⊆ P)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≠ 2)
    (hv : 0 < v) (hK : K = ∑ p ∈ D, padicValNat 2 (p+1))
    (hu : v + ∑ p ∈ P, padicValNat 2 (p+1) = a+1) :
    (P \ D).card ≤ a-K := by
  have hc : (P \ D).card ≤ ∑ p ∈ P \ D, padicValNat 2 (p+1) := by
    have ho : (P \ D).card = ∑ _p ∈ P \ D, (1:ℕ) := by simp
    rw [ho]
    apply Finset.sum_le_sum
    intro p h
    obtain ⟨hpr,hne⟩ := hp p (Finset.mem_sdiff.mp h).1
    have hd := even_iff_two_dvd.mp (hpr.odd_of_ne_two hne).add_one
    exact (padicValNat_dvd_iff_le (by omega : p+1 ≠ 0)).mp (by simpa using hd)
  rw [← Finset.sum_sdiff sub (f := fun p => padicValNat 2 (p+1))] at hu
  omega

private theorem lock_pairs {P D : Finset ℕ} {a e x d : ℕ}
    (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≠ 2) (hs : D ⊆ P)
    (h3 : 3 ∈ D) (h11 : 11 ∈ D) (h7 : 7 ∈ P) (h13 : 13 ∈ P) (hh : 7 ∈ D ↔ 13 ∈ D)
    (ha : 2^d*((2^a+1)*(∏ p ∈ D, (p+1))) = 17^x*2^a*∏ p ∈ D, p)
    (he : 17^x*(1+17^e)*(∏ p ∈ P \ D, (p+1)) = 2^(d+1)*17^e*∏ p ∈ P \ D, p) :
    (7 ∈ D → 256*2^d < 143*17^x) ∧ (7 ∉ D → 8*17^x < 13*2^d) := by
  rw [pow_succ (2:ℕ) d] at he
  have hpos : 0 < ∏ p ∈ D, p := Finset.prod_pos (fun p h => (hp p (hs h)).1.pos)
  have hpos' : 0 < ∏ p ∈ P \ D, p :=
    Finset.prod_pos (fun p h => (hp p (Finset.mem_sdiff.mp h).1).1.pos)
  obtain ⟨l,r⟩ := side_gap (by positivity) (by positivity) hpos hpos' ha he
  constructor
  · intro h
    apply l
    have s : ({3,7,11,13} : Finset ℕ) ⊆ D := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨h3,h,h11,hh.mp h⟩
    exact subratio s (by decide)
  · intro h
    apply r
    have s : ({7,13} : Finset ℕ) ⊆ P \ D := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_sdiff]
      exact ⟨⟨h7,h⟩,h13,mt hh.mpr h⟩
    exact subratio s (by decide)

private theorem exponent_budget {C : Finset ℕ} {d e x : ℕ}
    (hp : ∀ p ∈ C, Nat.Prime p ∧ p ≠ 17)
    (he : 17^x*(1+17^e)*(∏ p ∈ C, (p+1)) = 2^(d+1)*17^e*∏ p ∈ C, p) :
    x ≤ e := by
  by_contra! h
  have hd : 17^e * 17 ∣ (2:ℕ)^(d+1)*17^e*∏ p ∈ C, p := by
    rw [← he, ← pow_succ]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow 17 h) _) _
  rw [mul_comm ((2:ℕ)^(d+1)), mul_assoc] at hd
  have h17 : Nat.Prime 17 := by decide
  have hdiv := (Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < (17:ℕ)^e)) hd
  rcases h17.dvd_mul.mp hdiv with h2|hc
  · exact (by decide : ¬ 17 ∣ 2) (h17.dvd_of_dvd_pow h2)
  · obtain ⟨p,hp',hdp⟩ := (Prime.dvd_finsetProd_iff h17.prime _).mp hc
    exact (hp p hp').2 ((Nat.prime_dvd_prime_iff_eq h17 (hp p hp').1).mp hdp).symm

private theorem nine_gap {d x : ℕ} (h : 4*x ≤ d)
    (hl : 16*2^d < 11*17^x)
    (hg : 256*2^d < 143*17^x ∨ 8*17^x < 13*2^d) : x ≠ 9 := by
  rintro rfl
  by_cases hm : d = 36
  · subst d
    norm_num at hg
  · have hb := Nat.pow_le_pow_right (by decide : 0 < 2) (show 37 ≤ d by omega)
    norm_num at hl hb
    omega

private theorem mod_constraints {P : Finset ℕ}
    (hp : ∀ p ∈ P, Nat.Prime p ∧ p ≠ 2) (h17 : 17 ∉ P) (h5 : 5 ∉ P)
    (hs : ∀ p ∈ P, 5 ∣ p+1 → 5 ∈ P) (hu : ∀ p ∈ P, 3 ∣ p+1 → p = 11) :
    ∀ p ∈ P, Nat.Prime p ∧ p ≠ 2 ∧ p ≠ 5 ∧ p ≠ 17 ∧ p % 5 ≠ 4 ∧
      (p = 3 ∨ p = 11 ∨ p % 3 = 1) := by
  intro p h
  obtain ⟨pr,h2⟩ := hp p h
  refine ⟨pr,h2,fun e => h5 (e ▸ h),fun e => h17 (e ▸ h),fun h4 => h5 (hs p h (by omega)),?_⟩
  by_cases e : p = 3
  · exact .inl e
  have hn : ¬ 3 ∣ p := fun hd => e
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp hd).symm
  have hm := hu p h
  omega

private theorem bound_total {s D : Finset ℕ} {B L : ℕ}
    (hs : D ⊆ (s.erase 2).filter (fun p => ¬ p ∈ ({17} : Finset ℕ)))
    (hc : ((s.erase 2).filter (fun p => ¬ p ∈ ({17} : Finset ℕ)) \ D).card ≤ B)
    (hd : D.card ≤ L) : s.card ≤ B + L + 2 := by
  let P := (s.erase 2).filter (fun p => ¬ p ∈ ({17} : Finset ℕ))
  have sub : s ⊆ insert 2 (insert 17 P) := by
    intro p h
    by_cases h2 : p = 2
    · exact Finset.mem_insert.mpr (Or.inl h2)
    by_cases h17 : p = 17
    · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl h17))
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2,h⟩,by simpa using h17⟩))
  have hh : (P \ D).card + D.card = P.card := Finset.card_sdiff_add_card_eq_card hs
  have he := Finset.card_le_card sub
  have h2 := Finset.card_insert_le 2 (insert 17 P)
  have h17 := Finset.card_insert_le 17 P
  change (P \ D).card ≤ B at hc
  omega

private theorem finite_uniform {Q : ℕ → Prop} (b : ℕ)
    (h : ∀ k : ℕ, {n : ℕ | Q n ∧ n.primeFactors.card = k}.Finite) :
    ∃ A, ∀ n : ℕ, Q n → n.primeFactors.card ≤ b → padicValNat 2 n ≤ A := by
  have ht := (Set.finite_Iic b).biUnion fun k _ => h k
  obtain ⟨A,hA⟩ := (ht.image (padicValNat 2)).bddAbove
  refine ⟨A,fun n hn hk => hA ?_⟩
  exact ⟨n,Set.mem_biUnion (x := n.primeFactors.card) (Set.mem_Iic.mpr hk) ⟨hn,rfl⟩,rfl⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H2_R2_H1_R41.H4 := by
  classical
  rintro ⟨B,hB⟩ hL
  unfold H2 at hL
  choose L hL using hL
  let M := (Finset.range (B+1)).sup L
  obtain ⟨A,hA⟩ := finite_uniform (B+M+2) finite_card_primeFactors
  refine ⟨A,?_⟩
  intro n up _ _ single he ha cop h7 h11 h13 h5 P a D hD h3 h11D K x hK lo hi
  apply hA n up
  let e := n.factorization 17
  let C := P \ D
  let d := a-K
  have apos : 1 ≤ a := by change a % 8 = 4 at ha; omega
  have sub : D ⊆ P := fun p h => ((hD p).mp h).1
  obtain ⟨h17,hs⟩ := simple_of_unique_repeated up.2.ne' single
  obtain ⟨hp,bal⟩ := kernel_balance_one up (Nat.mem_primeFactors.mpr
    ⟨by decide,h17,up.2.ne'⟩) (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at bal
  change ∀ p ∈ P, Nat.Prime p ∧ p ≠ 2 at hp
  change (2^a+1)*(1+17^e)*∏ p ∈ P, (p+1) = 2^(a+1)*17^e*∏ p ∈ P, p at bal
  have absent : 17 ∉ P := by simp [P]
  have no5 : 5 ∉ P := fun h =>
    h5 (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).2)
  have h7P : 7 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
    ⟨by decide,Nat.mem_primeFactors.mpr ⟨by decide,h7,up.2.ne'⟩⟩,by decide⟩
  have h13P : 13 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
    ⟨by decide,Nat.mem_primeFactors.mpr ⟨by decide,h13,up.2.ne'⟩⟩,by decide⟩
  have pr : Nat.Prime 17 := by decide
  have only17 : ∀ c : ℕ, c.Prime → c ∣ 17^e → c ∈ ({17} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc pr).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨source,_,unq,_⟩ := facts hp only17 bal
  have modP := mod_constraints hp absent no5 (source 5 (by decide) (by decide) (by decide))
    (fun p h hd => unq 3 (by decide) (by decide) (by decide) p h 11 (sub h11D) hd (by decide))
  have modC : ∀ p ∈ C, Nat.Prime p ∧ p ≠ 2 ∧ p ≠ 5 ∧ p ≠ 17 ∧ p % 5 ≠ 4 ∧ p % 3 = 1 := by
    intro p h
    obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp h
    obtain ⟨pp,p2,p5,p17,hf,hp3⟩ := modP p hm
    refine ⟨pp,p2,p5,p17,hf,?_⟩
    rcases hp3 with rfl|rfl|r
    · exact (hn h3).elim
    · exact (hn h11D).elim
    · exact r

  -- Identify the supplied set with the forest in the imported balance lemmas.
  let F (s : ℕ) (T : Finset ℕ) := T.filter (fun c => ∃ q ∈ T, q ∣ 2^s+1 ∧
    Relation.ReflTransGen (fun c p : ℕ => p ∈ T ∧ c ∣ p+1) c q)
  have rule : ∀ (s : ℕ) (T : Finset ℕ) (c : ℕ), c ∈ F s T ↔ c ∈ T ∧ ∃ q ∈ T,
      q ∣ 2^s+1 ∧ Relation.ReflTransGen (fun c p : ℕ => p ∈ T ∧ c ∣ p+1) c q :=
    fun _ _ _ => Finset.mem_filter
  have eqD : F a P = D := Finset.ext fun c => (rule a P c).trans (hD c).symm
  have together := mem_iff_of_dvd F rule pr hp bal (by decide : Nat.Prime 7)
    (by decide) (by decide) h13P (by decide)
  have eqA := aforest_identity F rule pr (by decide) apos hp absent bal
  have eqE := eforest_identity F rule pr (by decide) apos hp absent bal
  rw [eqD] at together eqA eqE
  obtain ⟨left,right⟩ := normalize_forest hK eqA eqE
  obtain ⟨lg,rg⟩ := lock_pairs hp sub h3 h11D h7P h13P together left right
  obtain ⟨xmin,dx⟩ := gap_min lo hi
  have xn := nine_gap dx lo (em (7 ∈ D) |>.imp lg rg)
  have xe : x ≤ e := exponent_budget (C := C)
    (fun p h => ⟨(modC p h).1,(modC p h).2.2.2.1⟩) right
  have vpos : 0 < padicValNat 2 (1+17^e) := by
    have hd : 2 ∣ 1+17^e := by
      rw [add_comm, ← even_iff_two_dvd]
      exact ((show Odd (17:ℕ) by decide).pow).add_one
    exact (padicValNat_dvd_iff_le (by positivity : 1+17^e ≠ 0)).mp (by simpa using hd)
  have cardC : C.card ≤ d := side_card sub hp vpos rfl (two_budget pr (by decide) apos hp bal)
  have c7 : 7 ∈ C ↔ 7 ∉ D := by simp [C,h7P]
  have c13 : 13 ∈ C ↔ 13 ∉ D := by simp [C,h13P]
  have small : d ≤ B := hB e x d C he xmin xn xe dx cardC modC
    (c7.trans (together.not.trans c13.symm)) lo hi (fun h => rg (c7.mp h))
    (fun h => lg (not_not.mp (mt c7.mpr h))) right
  have cost : D.card ≤ L d := hL d a x D ha cop (Nat.sub_le _ _) xmin xn dx
    (fun p h => modP p (sub h)) h3 h11D together lo hi lg rg left
  have cap : L d ≤ M := Finset.le_sup (f := L) (Finset.mem_range.mpr (by omega))
  exact bound_total sub (cardC.trans small) (cost.trans cap)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R3_H2_R2_H1_R41_H4_R1
