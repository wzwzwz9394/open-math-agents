import OMAStatements.S_oeis_a227698
import Mathlib

open Finset Filter
open scoped BigOperators

namespace OMA

lemma estimates (B : ℕ) : ∃ x : ℕ, 2 ≤ x ∧
    32 * (10 * x ^ 12) * 3 ^ x < 4 ^ x ∧
    8 * (B + 1) * (32 * (10 * x ^ 12) * x) ^ 2 < 2 ^ x := by
  have ht₁ : Tendsto (fun n : ℕ => (320 : ℝ) * ((n : ℝ)^12 / (4/3)^n)) atTop (nhds 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt 12 (r := 4/3) (by norm_num)).const_mul 320
  have ht₂ : Tendsto (fun n : ℕ => (819200 * ((B : ℝ) + 1)) * ((n : ℝ)^26 / 2^n)) atTop (nhds 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt 26 (r := 2) (by norm_num)).const_mul (819200 * ((B : ℝ) + 1))
  obtain ⟨x, hx, h₁, h₂⟩ := ((eventually_ge_atTop (2 : ℕ)).and ((ht₁.eventually_lt_const (by norm_num : (0 : ℝ) < 1)).and (ht₂.eventually_lt_const (by norm_num : (0 : ℝ) < 1)))).exists
  refine ⟨x, hx, ?_, ?_⟩
  · change (320 : ℝ) * ((x : ℝ)^12 / (4 / 3)^x) < 1 at h₁
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity : (0 : ℝ) < (4 / 3)^x), one_mul, div_pow, lt_div_iff₀ (by positivity : (0 : ℝ) < 3^x)] at h₁
    have h : (32 : ℝ) * (10 * (x : ℝ)^12) * 3^x < 4^x := by
      rw [show (32 : ℝ) * (10 * (x : ℝ)^12) = 320 * (x : ℝ)^12 by ring]
      exact h₁
    exact_mod_cast h
  · change 819200 * ((B : ℝ) + 1) * ((x : ℝ)^26 / 2^x) < 1 at h₂
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity : (0 : ℝ) < 2^x), one_mul] at h₂
    have h : (8 : ℝ) * ((B : ℝ) + 1) * (32 * (10 * (x : ℝ)^12) * x)^2 < 2^x := by
      rw [show (8 : ℝ) * ((B : ℝ) + 1) * (32 * (10 * (x : ℝ)^12) * x)^2 = 819200 * ((B : ℝ) + 1) * (x : ℝ)^26 by ring]
      exact h₂
    exact_mod_cast h

def base (x : ℕ) (i j : Fin x) : ℕ := (Nat.factorial (x ^ 4) * (i.val * x + j.val + 1)) ^ 2 + 1
abbrev blk (x : ℕ) (i : Fin x) : ℕ := ∏ j : Fin x, base x i j
abbrev whole (x : ℕ) : ℕ := ∏ i : Fin x, blk x i
instance (x : ℕ) (i j : Fin x) : NeZero (base x i j) := ⟨by unfold base; positivity⟩
instance (x : ℕ) (i : Fin x) : NeZero (blk x i) := ⟨Finset.prod_ne_zero_iff.mpr fun _ _ => NeZero.ne _⟩
instance (x : ℕ) : NeZero (whole x) := ⟨Finset.prod_ne_zero_iff.mpr fun _ _ => NeZero.ne _⟩

lemma core_coprime {k u v : ℕ} (hlt : u < v) (hv : v ^ 2 ≤ k) :
    ((k.factorial * u) ^ 2 + 1).Coprime ((k.factorial * v) ^ 2 + 1) := by
  let a := (k.factorial * u) ^ 2 + 1
  let b := (k.factorial * v) ^ 2 + 1
  let d := a.gcd b
  have ha : d ∣ a := Nat.gcd_dvd_left _ _
  have hb : d ∣ b := Nat.gcd_dvd_right _ _
  have he : u^2 * b + v^2 = v^2 * a + u^2 := by dsimp [a,b]; ring
  have hsum : d ∣ u^2 * b + (v^2 - u^2) := by
    have hh := Nat.dvd_mul_left_of_dvd ha (v^2)
    have he' : u^2 * b + (v^2 - u^2) = v^2 * a := by
      have := Nat.pow_le_pow_left hlt.le 2
      omega
    simpa only [he'] using hh
  have hsub : d ∣ v^2 - u^2 := (Nat.dvd_add_iff_left (Nat.dvd_mul_left_of_dvd hb (u^2))).mpr (by simpa [Nat.add_comm] using hsum)
  have hpos : 0 < v^2 - u^2 := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hlt (by norm_num))
  have hdk : d ≤ k := le_trans (Nat.le_of_dvd hpos hsub) (by omega)
  have hd : d ∣ k.factorial := Nat.dvd_factorial (Nat.gcd_pos_of_pos_left _ (by dsimp [a]; positivity)) hdk
  have hsq : d ∣ (k.factorial * u)^2 := dvd_pow (dvd_mul_of_dvd_left hd _) (by norm_num)
  exact Nat.dvd_one.mp ((Nat.dvd_add_iff_left hsq).mpr (by simpa [a, Nat.add_comm] using ha))

lemma base_index {x : ℕ} (i j : Fin x) : i.val * x + j.val + 1 ≤ x ^ 2 := by
  have h := Nat.mul_le_mul_right x (Nat.succ_le_of_lt i.isLt)
  simp only [Nat.succ_mul, pow_two] at h ⊢
  have := j.isLt
  omega

lemma index_inj {x : ℕ} : Function.Injective (fun ij : Fin x × Fin x => ij.1.val * x + ij.2.val + 1) := by
  rintro ⟨i,j⟩ ⟨u,v⟩ he
  have h1 : (i.val * x + j.val) % x = j.val := by rw [Nat.mul_comm i.val x, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  have h2 : (u.val * x + v.val) % x = v.val := by rw [Nat.mul_comm u.val x, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
  simp only at he
  have h3 : i.val * x + j.val = u.val * x + v.val := by omega
  have hj : j = v := Fin.ext (by rw [← h2, ← h3, h1])
  subst v
  have hi := Nat.eq_of_mul_eq_mul_right (by omega : 0 < x) (show i.val*x = u.val*x by omega)
  exact Prod.ext (Fin.ext hi) rfl

lemma bases_coprime (x : ℕ) : Pairwise (Function.onFun Nat.Coprime (fun ij : Fin x × Fin x => base x ij.1 ij.2)) := by
  intro a b hab
  have hn := fun h => hab (index_inj h)
  change a.1.val * x + a.2.val + 1 ≠ b.1.val*x+b.2.val+1 at hn
  rcases lt_or_gt_of_ne hn with h | h
  · apply core_coprime h
    simpa [← pow_mul] using Nat.pow_le_pow_left (base_index b.1 b.2) 2
  · apply Nat.Coprime.symm
    apply core_coprime h
    simpa [← pow_mul] using Nat.pow_le_pow_left (base_index a.1 a.2) 2

lemma blkCoprime {x : ℕ} (i : Fin x) : Pairwise (Function.onFun Nat.Coprime (base x i)) := by
  intro j k hne
  apply bases_coprime x (i := (i,j)) (j := (i,k))
  exact fun h => hne (congrArg Prod.snd h)

lemma wholeCoprime (x : ℕ) : Pairwise (Function.onFun Nat.Coprime (blk x)) := by
  intro i k hne
  change (blk x i).Coprime (blk x k)
  apply Nat.coprime_prod_right_iff.mpr
  intro a _
  rw [Nat.coprime_comm]
  apply Nat.coprime_prod_right_iff.mpr
  intro j _
  apply bases_coprime x (i := (k,a)) (j := (i,j))
  exact fun h => hne (congrArg Prod.fst h).symm

lemma base_ge {x : ℕ} (hx : 2 ≤ x) (i j : Fin x) : 3 < base x i j := by
  have hh : 2 ≤ (x^4).factorial := by
    have hd : 2 ∣ (x^4).factorial := Nat.dvd_factorial (by norm_num) ((show 2 ≤ 2^4 by norm_num).trans (Nat.pow_le_pow_left hx 4))
    exact Nat.le_of_dvd (Nat.factorial_pos _) hd
  unfold base
  have hm : 2 ≤ (x^4).factorial * (i.val*x+j.val+1) := hh.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hn := Nat.pow_le_pow_left hm 2
  norm_num at hn
  omega

lemma base_dvd {x : ℕ} (i j : Fin x) : base x i j ∣ whole x :=
  (Finset.dvd_prod_of_mem (base x i) (mem_univ j)).trans (Finset.dvd_prod_of_mem (blk x) (mem_univ i))

lemma cast_crt {ι : Type} [Fintype ι] (a : ι → ℕ) (h : Pairwise (Function.onFun Nat.Coprime a)) (p : ℕ) (i : ι) :
    ZMod.prodEquivPi a h (p : ZMod (∏ i, a i)) i = (p : ZMod (a i)) := by simp

lemma cast_bundle_inj {x p q : ℕ} (h : ∀ i j : Fin x, (p : ZMod (base x i j)) = q)
    (hg : p / whole x = q / whole x) : p = q := by
  have h₁ (i : Fin x) : (p : ZMod (blk x i)) = q := by
    apply (ZMod.prodEquivPi (base x i) (blkCoprime i)).injective
    funext j
    simp only [cast_crt]
    exact h i j
  have h₂ : (p : ZMod (whole x)) = q := by
    apply (ZMod.prodEquivPi (blk x) (wholeCoprime x)).injective
    funext i
    simp only [cast_crt]
    exact h₁ i
  have he := (ZMod.natCast_eq_natCast_iff p q (whole x)).mp h₂
  exact (Nat.mod_add_div p (whole x)).symm.trans (by rw [show p % whole x = q % whole x from he, hg, Nat.mod_add_div])

lemma block_dvd {x n : ℕ} (i : Fin x) (h : ∀ j : Fin x, (n : ZMod (base x i j)) = 0) : blk x i ∣ n := by
  apply (ZMod.natCast_eq_zero_iff n (blk x i)).mp
  apply (ZMod.prodEquivPi (base x i) (blkCoprime i)).injective
  funext j
  simp only [cast_crt, map_zero, Pi.zero_apply]
  exact h j

def root {x : ℕ} (i j : Fin x) : ZMod (base x i j) := ((x^4).factorial * (i.val*x+j.val+1) : ℕ)

lemma root_sq {x : ℕ} (i j : Fin x) : root i j ^ 2 = -1 := by
  have h : ((base x i j : ℕ) : ZMod (base x i j)) = 0 := ZMod.natCast_self _
  change (((((x^4).factorial * (i.val*x+j.val+1))^2 + 1 : ℕ)) : ZMod (base x i j)) = 0 at h
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at h
  change root i j ^ 2 + 1 = 0 at h
  linear_combination h

def signed {x : ℕ} (i j : Fin x) (s : Bool) : ZMod (base x i j) := if s then root i j else -root i j

lemma signed_sq {x : ℕ} (i j : Fin x) (s : Bool) : signed i j s ^ 2 = -1 := by
  cases s <;> simp [signed, root_sq]

lemma flip_sq {x : ℕ} (i j : Fin x) (s : Bool) : -(signed i j s) * signed i j s = 1 := by
  rw [neg_mul, ← pow_two, signed_sq, neg_neg]

def rotate {x : ℕ} (i : Fin x) (s : Fin x → Bool) : (∀ j : Fin x, ZMod (base x i j)) ≃ (∀ j : Fin x, ZMod (base x i j)) where
  toFun p j := signed i j (s j) * p j
  invFun p j := -signed i j (s j) * p j
  left_inv p := by
    funext j
    change -(signed i j (s j)) * (signed i j (s j) * p j) = p j
    rw [← mul_assoc, flip_sq, one_mul]
  right_inv p := by
    funext j
    change signed i j (s j) * (-(signed i j (s j)) * p j) = p j
    rw [← mul_assoc, mul_comm (signed i j (s j)) _, flip_sq, one_mul]

lemma sep_sign {x p : ℕ} (hx : 2 ≤ x) (i : Fin x) (hp : p.Prime) (hp' : whole x < p) :
    Function.Injective (fun s => rotate i s (fun _ => p)) := by
  intro s t he
  funext j
  have hj := congrFun he j
  change signed i j (s j) * (p : ZMod (base x i j)) = signed i j (t j) * p at hj
  have hlt : base x i j < p := (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _)) (base_dvd i j)).trans_lt hp'
  have hcop : p.Coprime (base x i j) := hp.coprime_iff_not_dvd.mpr (fun h => (not_le.mpr hlt) (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _)) h))
  have hu : IsUnit (p : ZMod (base x i j)) := ⟨ZMod.unitOfCoprime p hcop, ZMod.coe_unitOfCoprime p hcop⟩
  have hneq : root i j ≠ - root i j := by
    intro h
    have hh := congrArg (fun z => z * root i j) h
    change root i j * root i j = - root i j * root i j at hh
    simp only [neg_mul, ←pow_two, root_sq, neg_neg] at hh
    have hzero : ((2 : ℕ) : ZMod (base x i j)) = 0 := by
      push_cast
      linear_combination -hh
    have hd := (ZMod.natCast_eq_zero_iff 2 (base x i j)).mp hzero
    have := Nat.le_of_dvd (by norm_num : 0 < 2) hd
    have := base_ge hx i j
    omega
  have heq := hu.mul_right_cancel hj
  generalize s j = v at heq ⊢
  generalize t j = w at heq ⊢
  cases v <;> cases w
  · rfl
  · exact (hneq heq.symm).elim
  · exact (hneq heq).elim
  · rfl

lemma whole_bound {x : ℕ} (hx : 2 ≤ x) : whole x ≤ 2 ^ (10 * x ^ 12) := by
  let k := x ^ 4
  have hk : 1 ≤ k := Nat.one_le_pow _ _ (by omega)
  have hk' : x ^ 2 ≤ k := Nat.pow_le_pow_right (by omega) (by omega)
  have hf : k.factorial ≤ 2 ^ (k * k) := by
    rw [pow_mul]
    exact (Nat.factorial_le_pow k).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le k)
  have hb (i j : Fin x) : base x i j ≤ 2 ^ (5 * k ^ 2) := by
    have hh := Nat.mul_le_mul hf ((base_index i j).trans (hk'.trans Nat.lt_two_pow_self.le))
    rw [← pow_add] at hh
    have hh' := Nat.pow_le_pow_left hh 2
    rw [← pow_mul] at hh'
    change (k.factorial * (i.val*x+j.val+1))^2 + 1 ≤ _
    have hexp : (k * k + k) * 2 + 1 ≤ 5 * k ^ 2 := by nlinarith [Nat.one_le_pow 2 k hk]
    apply le_trans _ (Nat.pow_le_pow_right (by norm_num) hexp)
    rw [pow_succ 2 ((k*k+k)*2)]
    have : 0 < (2 : ℕ) ^ ((k * k + k) * 2) := by positivity
    omega
  calc
    whole x ≤ ∏ _i : Fin x, ∏ _j : Fin x, 2 ^ (5 * k ^ 2) :=
      Finset.prod_le_prod' fun i _ => Finset.prod_le_prod' fun j _ => hb i j
    _ ≤ _ := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
      apply Nat.pow_le_pow_right (by norm_num)
      dsimp [k]
      have he' : 5 * (x ^ 4) ^ 2 * x * x = 5 * x ^ 10 := by ring
      rw [he']
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))

def pool (A X : ℕ) : Finset ℕ := (Nat.primesLE X).filter (fun p => A < p ∧ p < X)

lemma pool_mem {A X p : ℕ} : p ∈ pool A X ↔ p.Prime ∧ A < p ∧ p < X := by
  rw [pool, Finset.mem_filter, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨_,hp⟩,ha,hx⟩; exact ⟨hp,ha,hx⟩
  · rintro ⟨hp,ha,hx⟩; exact ⟨⟨hx.le,hp⟩,ha,hx⟩

lemma pool_large {A L : ℕ} (hA : 1 ≤ A) (hL : 1 ≤ L) (hAX : A ≤ 2 ^ L) (hbig : 32 * L < 2 ^ L) :
    let X := A * 2 ^ L
    X ≤ 8 * L * (pool A X).card := by
  dsimp only
  let X := A * 2 ^ L
  have hX : 32*L ≤ X := hbig.le.trans (by simpa [X] using Nat.mul_le_mul_right (2^L) hA)
  have hX' : X ≤ 2 ^ (L+L) := by rw [pow_add]; exact Nat.mul_le_mul_right _ hAX
  have hX'' : X+1 ≤ 2 ^ (L+L+1) := by rw [pow_succ]; omega
  have hlog : Real.log (X : ℝ) ≤ (L+L : ℕ) * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hX')
  have hlog' : Real.log ((X : ℝ)+1) ≤ (L+L+1 : ℕ) * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hX'')
  have hl₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlX : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hh := (div_le_iff₀ hlX).mp (Chebyshev.pi_ge X)
  have hh' : X ≤ 4 * L * X.primeCounting := by
    have hhh := hh.trans (mul_le_mul_of_nonneg_left hlog (show 0 ≤ (X.primeCounting : ℝ) by positivity))
    have hpow : (2 : ℝ)*((L : ℝ)+(L : ℝ)+1) ≤ X := by exact_mod_cast (show 2*(L+L+1) ≤ X by omega)
    push_cast at hhh hlog'
    have hmul := mul_le_mul_of_nonneg_right hpow hl₂.le
    have hres : (X : ℝ) * Real.log 2 ≤ (4 * (L : ℝ) * (X.primeCounting : ℝ)) * Real.log 2 := by linarith
    exact_mod_cast (le_of_mul_le_mul_right hres hl₂)
  have hcover : Nat.primesLE X ⊆ pool A X ∪ (range (A+1) ∪ {X}) := by
    intro p hp
    obtain ⟨hxp,hp⟩ := Nat.mem_primesLE.mp hp
    simp only [Finset.mem_union, pool_mem, Finset.mem_range, Finset.mem_singleton]
    by_cases h' : p ≤ A
    · exact Or.inr (Or.inl (by omega))
    by_cases h'' : p = X
    · exact Or.inr (Or.inr h'')
    exact Or.inl ⟨hp, by omega, by omega⟩
  have hcard : X.primeCounting ≤ (pool A X).card + (A + 2) := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    have hh := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    have h' := Finset.card_union_le (range (A+1)) ({X} : Finset ℕ)
    simp only [Finset.card_singleton, Finset.card_range] at h'
    omega
  have help : 8 * L * (A+2) ≤ X := by
    have hh := Nat.mul_le_mul_left (A : ℕ) hbig.le
    dsimp [X]
    nlinarith [Nat.mul_le_mul_left L (show A + 2 ≤ 3 * A by omega)]
  have hn := Nat.mul_le_mul_left (4 * L) hcard
  change X ≤ _
  nlinarith

section
variable {α β ι : Type} [DecidableEq β]

lemma sum_load (P : Finset α) (f : α → β) (S : Finset β) (h : ∀ p ∈ P, f p ∈ S) :
    ∑ a ∈ S, (P.filter fun p => f p = a).card = P.card := by
  simpa using Finset.sum_fiberwise_of_maps_to (g := f) h (fun _ => (1 : ℕ))

lemma dense [Fintype β] (S : Finset β) (e : β ≃ β)
    (h : 3 * Fintype.card β < 4 * S.card) :
    Fintype.card β ≤ 2 * (S.filter fun a => e a ∈ S).card := by
  let T := S.map e.symm.toEmbedding
  have ht : T.card = S.card := by simp [T]
  have he : S ∩ T = S.filter (fun a => e a ∈ S) := by ext a; simp [T]
  have hu : (S ∪ T).card ≤ Fintype.card β := Finset.card_le_univ _
  have hc := Finset.card_union_add_card_inter S T
  rw [ht, he] at hc
  omega

lemma heavy_exists [DecidableEq α] [Fintype ι] [DecidableEq ι]
    {R : ι → Type} [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]
    (P : Finset α) (f : α → ∀ i, R i) (g : α → ℕ) (X A Q K W : ℕ)
    (hX : X = A * Q) (hA : A = ∏ i, Fintype.card (R i)) (hAp : 0 < A) (hxpos : 0 < X)
    (hV : X ≤ K * P.card) (hW : W = 4*K*Fintype.card ι)
    (hE : 4*K*3 ^ Fintype.card ι < 4 ^ Fintype.card ι)
    (hg : ∀ p ∈ P, g p < Q) (hf : Set.InjOn (fun p => (f p, g p)) ↑P) :
    ∃ i, 3 * Fintype.card (R i) < 4 * (Finset.univ.filter (fun a : R i =>
        X ≤ W * Fintype.card (R i) * (P.filter (fun p => f p i = a)).card)).card := by
  classical
  let S (i : ι) : Finset (R i) := univ.filter fun a => X ≤ W * Fintype.card (R i) * (P.filter fun p => f p i = a).card
  change ∃ i, 3 * Fintype.card (R i) < 4 * (S i).card
  by_contra! hS
  let bad (i : ι) := P.filter (fun p => f p i ∉ S i)
  have hbad (i : ι) : W * (bad i).card ≤ X := by
    have hb := sum_load (bad i) (fun p => f p i) (univ : Finset (R i)) (fun _ _ => mem_univ _)
    have hc (a : R i) : W * Fintype.card (R i) * ((bad i).filter fun p => f p i = a).card ≤ X := by
      by_cases ha : a ∈ S i
      · have he : ((bad i).filter fun p => f p i = a) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro p hp
          simp only [bad, Finset.mem_filter] at hp
          exact hp.1.2 (hp.2 ▸ ha)
        simp [he]
      · have ha' : W * Fintype.card (R i) * (P.filter fun p => f p i = a).card < X := by
          simpa [S] using ha
        exact (Nat.mul_le_mul_left _ (Finset.card_le_card (by
          intro p hp
          simp only [bad, Finset.mem_filter] at hp ⊢
          exact ⟨hp.1.1, hp.2⟩))).trans ha'.le
    have hh := Finset.sum_le_sum (fun a (_ : a ∈ (univ : Finset (R i))) => hc a)
    rw [← Finset.mul_sum, hb] at hh
    simp only [Finset.sum_const, nsmul_eq_mul, card_univ] at hh
    have hi : 0 < Fintype.card (R i) := by
      by_contra! hn
      have hzero : Fintype.card (R i) = 0 := by omega
      rw [hA, Finset.prod_eq_zero (Finset.mem_univ i) hzero] at hAp
      omega
    apply Nat.le_of_mul_le_mul_left (c := Fintype.card (R i)) _ hi
    simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hh
  let T := P.filter (fun p => ∀ i, f p i ∈ S i)
  have hT : T.card ≤ (∏ i, (S i).card) * Q := by
    let m : {f : ∀ i, R i // ∀ i, f i ∈ S i} ≃ (∀ i, ↥(S i)) :=
      ⟨fun a i => ⟨a.1 i, a.2 i⟩, fun a => ⟨fun i => (a i).1, fun i => (a i).2⟩,
        by intro a; rfl, by intro a; rfl⟩
    have e : ↥T ↪ (∀ i, ↥(S i)) × Fin Q := by
      refine ⟨fun p => (m ⟨f p.1, (Finset.mem_filter.mp p.2).2⟩, ⟨g p.1, hg _ (Finset.mem_filter.mp p.2).1⟩), ?_⟩
      intro u v h
      apply Subtype.ext
      apply hf (Finset.mem_filter.mp u.2).1 (Finset.mem_filter.mp v.2).1
      exact Prod.ext (congrArg Subtype.val (m.injective (congrArg Prod.fst h))) (congrArg (fun a => a.2.val) h)
    simpa [Fintype.card_prod, Fintype.card_pi] using Fintype.card_le_of_injective e e.injective
  have hT' : 4 ^ Fintype.card ι * T.card ≤ 3 ^ Fintype.card ι * X := by
    have hh := Finset.prod_le_prod' (s := (univ : Finset ι)) (fun i _ => hS i)
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hh
    simp only [Finset.prod_const, card_univ, ← hA] at hh
    rw [hX]
    exact (Nat.mul_le_mul_left _ hT).trans (by simpa [Nat.mul_assoc] using Nat.mul_le_mul_right Q hh)
  have hcover : P ⊆ T ∪ univ.biUnion bad := by
    intro p hp
    by_cases hh : ∀ i, f p i ∈ S i
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hh⟩)
    · push Not at hh
      obtain ⟨i, hi⟩ := hh
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, mem_univ _, Finset.mem_filter.mpr ⟨hp,hi⟩⟩)
  have hbb : W * (univ.biUnion bad).card ≤ Fintype.card ι * X := by
    apply (Nat.mul_le_mul_left W Finset.card_biUnion_le).trans
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum (fun i _ => hbad i)).trans_eq (by simp)
  have hTT : 4 * K * T.card ≤ X := by
    apply Nat.le_of_mul_le_mul_left (c := 4 ^ Fintype.card ι) _ (by positivity)
    calc
      _ = 4 * K * (4 ^ Fintype.card ι * T.card) := by ring
      _ ≤ 4 * K * (3 ^ Fintype.card ι * X) := Nat.mul_le_mul_left _ hT'
      _ ≤ _ := by simpa [Nat.mul_assoc] using Nat.mul_le_mul_right X hE.le
  have hι : 0 < Fintype.card ι := by
    by_contra! hn
    have hz : Fintype.card ι = 0 := by omega
    simp only [hz, pow_zero, mul_one] at hE
    have hK : K = 0 := by omega
    simp [hK] at hV
    omega
  have hBB : 4 * K * (univ.biUnion bad).card ≤ X := by
    apply Nat.le_of_mul_le_mul_left (c := Fintype.card ι) _ hι
    simpa [hW, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hbb
  have hPP := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have h := Nat.mul_le_mul_left (4 * K) hPP
  have h' := Nat.mul_le_mul_left 4 hV
  rw [mul_add] at h
  rw [← mul_assoc] at h'
  omega

lemma pairs_large {σ : Type} [DecidableEq α] [Fintype β] [Fintype σ]
    (P : Finset α) (f : α → β) (e : σ → β ≃ β) (D : Finset (α × α)) (X W b : ℕ)
    (hb : b = Fintype.card β)
    (hsep : ∀ p ∈ P, Function.Injective (fun s => e s (f p)))
    (hD : ∀ p ∈ P, ∀ q ∈ P, (∃ s, f q = e s (f p)) → (p,q) ∈ D)
    (hS : 3*b < 4*(univ.filter (fun a : β => X ≤ W*b*(P.filter (fun p => f p = a)).card)).card) :
    b * Fintype.card σ * X^2 ≤ 2 * (W*b)^2 * D.card := by
  classical
  let load (a : β) := P.filter (fun p => f p = a)
  let S : Finset β := univ.filter (fun a => X ≤ W*b*(load a).card)
  let T : Finset (Σ _s : σ, β) := univ.sigma (fun s => S.filter (fun a => e s a ∈ S))
  let Q (t : Σ _s : σ, β) := (load t.2) ×ˢ (load (e t.1 t.2))
  have ht : b * Fintype.card σ ≤ 2 * T.card := by
    rw [Finset.card_sigma, Finset.mul_sum]
    have hh (s : σ) : b ≤ 2 * (S.filter fun a => e s a ∈ S).card := by
      rw [hb]
      exact dense S (e s) (by simpa only [← hb] using hS)
    simpa [Nat.mul_comm b] using Finset.sum_le_sum (s := (univ : Finset σ)) (fun s _ => hh s)
  have hQA (t : Σ _s : σ, β) (ht : t ∈ T) : X^2 ≤ (W*b)^2 * (Q t).card := by
    have h := Finset.mem_filter.mp (Finset.mem_sigma.mp ht).2
    have h1 := (Finset.mem_filter.mp h.1).2
    have h2 := (Finset.mem_filter.mp h.2).2
    simpa [pow_two, Q, Finset.card_product, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using Nat.mul_le_mul h1 h2
  have hdj : (↑T : Set (Σ _s : σ, β)).PairwiseDisjoint Q := by
    intro t _ u _ hne
    apply Finset.disjoint_left.mpr
    intro pq ht hu
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp ht
    obtain ⟨hp',hq'⟩ := Finset.mem_product.mp hu
    simp only [load, Finset.mem_filter] at hp hq hp' hq'
    have hval := hp.2.symm.trans hp'.2
    have hs : t.1 = u.1 := hsep pq.1 hp.1 (by
      change e t.1 (f pq.1) = e u.1 (f pq.1)
      rw [hp.2, ← hq.2, hq'.2, hval])
    exact hne (by cases t; cases u; cases hs; cases hval; rfl)
  have hsub : T.biUnion Q ⊆ D := by
    intro pq hpq
    obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp ht
    simp only [load, Finset.mem_filter] at hp hq
    exact hD _ hp.1 _ hq.1 ⟨t.1, by rw [hp.2, hq.2]⟩
  have hc := (Finset.sum_le_sum hQA).trans_eq (Finset.mul_sum T _ _).symm
  simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.card_biUnion hdj] at hc
  exact (Nat.mul_le_mul_right _ ht).trans <| (by
    simpa [mul_assoc] using Nat.mul_le_mul_left 2 (hc.trans (Nat.mul_le_mul_left _ (Finset.card_le_card hsub))))
end

lemma prime_square {p : ℕ} (hp : p.Prime) (h : 3 < p) : p^2 % 24 = 1 := by
  have h2 : ¬ 2 ∣ p := fun hh => by
    rcases (Nat.dvd_prime hp).mp hh with hh | hh <;> omega
  have h3 : ¬ 3 ∣ p := fun hh => by
    rcases (Nat.dvd_prime hp).mp hh with hh | hh <;> omega
  have h2' := Nat.mod_mod_of_dvd p (show 2 ∣ 24 by norm_num)
  have h3' := Nat.mod_mod_of_dvd p (show 3 ∣ 24 by norm_num)
  rw [Nat.pow_mod]
  have hr := Nat.mod_lt p (show 0 < 24 by norm_num)
  rw [Nat.dvd_iff_mod_eq_zero] at h2 h3
  interval_cases hh : p % 24 <;> norm_num [hh] at * <;> omega

lemma norm_index {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp' : 3 < p) (hq' : 3 < q) :
    p^2 + q^2 = 24 * ((p^2+q^2)/24) + 2 := by
  have h : (p^2+q^2)%24 = 2 := by rw [Nat.add_mod, prime_square hp hp', prime_square hq hq']
  have hh := Nat.mod_add_div (p^2+q^2) 24
  omega

lemma reprFinite (n : ℕ) : {pq : ℕ × ℕ | 3 < pq.1 ∧ pq.1 ≤ pq.2 ∧ pq.1.Prime ∧ pq.2.Prime ∧ pq.1^2 + pq.2^2 = 24*n+2}.Finite := by
  apply (Set.finite_Iic (a := ((24*n+2 : ℕ), 24*n+2))).subset
  intro pq hp
  rcases hp with ⟨_, _, _, _, he⟩
  change pq.1 ≤ 24*n+2 ∧ pq.2 ≤ 24*n+2
  constructor <;> nlinarith [Nat.le_mul_self pq.1, Nat.le_mul_self pq.2]

lemma pairs_small (D : Finset (ℕ × ℕ)) (b X Y B : ℕ) (hb : 0 < b) (hX : X = b*Y)
    (hD : ∀ pq ∈ D, pq.1.Prime ∧ pq.2.Prime ∧ 3 < pq.1 ∧ 3 < pq.2 ∧ pq.1 < X ∧ pq.2 < X ∧ b ∣ pq.1^2+pq.2^2)
    (hB : ∀ n, OMA.S_oeis_a227698.representations n ≤ B) :
    D.card ≤ 2*X*Y*(2*B) := by
  classical
  let f (pq : ℕ × ℕ) := (pq.1^2+pq.2^2)/b
  let norm (pq : ℕ × ℕ) := (min pq.1 pq.2, max pq.1 pq.2)
  have hmaps : ∀ pq ∈ D, f pq ∈ range (2*X*Y) := by
    intro pq hq
    have hh := hD pq hq
    have hsum : pq.1^2+pq.2^2 < 2*X*X := by nlinarith [Nat.pow_lt_pow_left hh.2.2.2.2.1 (by norm_num : 2 ≠ 0), Nat.pow_lt_pow_left hh.2.2.2.2.2.1 (by norm_num : 2 ≠ 0)]
    rw [Finset.mem_range]
    apply (Nat.div_lt_iff_lt_mul hb).mpr
    calc
      _ < 2*X*X := hsum
      _ = 2*X*Y*b := by rw [hX]; ring
  have hfib (m : ℕ) : (D.filter fun pq => f pq = m).card ≤ 2*B := by
    let n := (b*m)/24
    let S := {pq : ℕ × ℕ | 3 < pq.1 ∧ pq.1 ≤ pq.2 ∧ pq.1.Prime ∧ pq.2.Prime ∧ pq.1^2 + pq.2^2 = 24*n+2}
    have hS : S.Finite := reprFinite n
    let F := D.filter fun pq => f pq = m
    have hf (pq : ℕ × ℕ) (hp : pq ∈ F) : norm pq ∈ S := by
      obtain ⟨hp,hfm⟩ := Finset.mem_filter.mp hp
      have ⟨hp,hq,hp',hq',_,_,hd⟩ := hD pq hp
      have he := Nat.mul_div_cancel' hd
      change b * f pq = pq.1^2+pq.2^2 at he
      rw [hfm] at he
      have hh := norm_index hp hq hp' hq'
      have hh' : pq.1^2+pq.2^2 = 24*n+2 := by simpa only [← he] using hh
      change 3 < min pq.1 pq.2 ∧ min pq.1 pq.2 ≤ max pq.1 pq.2 ∧
        (min pq.1 pq.2).Prime ∧ (max pq.1 pq.2).Prime ∧ (min pq.1 pq.2)^2 + (max pq.1 pq.2)^2 = _
      rcases le_total pq.1 pq.2 with h | h
      · rw [min_eq_left h, max_eq_right h]
        exact ⟨hp', h, hp, hq, hh'⟩
      · rw [min_eq_right h, max_eq_left h, Nat.add_comm (pq.2^2)]
        exact ⟨hq', h, hq, hp, hh'⟩
    let t (pq : ℕ × ℕ) := (norm pq, if pq.1 ≤ pq.2 then true else false)
    have hinj : Function.Injective t := by
      intro p q he
      have hf := congrArg Prod.fst he
      have hs := congrArg Prod.snd he
      dsimp [t, norm] at hf hs
      by_cases hp : p.1 ≤ p.2 <;> by_cases hq : q.1 ≤ q.2
      · simpa [min_eq_left hp, max_eq_right hp, min_eq_left hq, max_eq_right hq] using hf
      · simp [hp,hq] at hs
      · simp [hp,hq] at hs
      · have hp' := (le_of_not_ge hp)
        have hq' := (le_of_not_ge hq)
        simp only [min_eq_right hp', max_eq_left hp', min_eq_right hq', max_eq_left hq', Prod.mk.injEq] at hf
        exact Prod.ext hf.2 hf.1
    have ht : F.card ≤ (hS.toFinset ×ˢ (univ : Finset Bool)).card := by
      apply Finset.card_le_card_of_injOn t _ hinj.injOn
      intro p hp
      exact Finset.mem_product.mpr ⟨hS.mem_toFinset.mpr (hf p hp), mem_univ _⟩
    simp only [Finset.card_product, Finset.card_univ, Fintype.card_bool] at ht
    have hsc : hS.toFinset.card ≤ B := by
      rw [← Set.ncard_eq_toFinset_card S hS]
      exact hB n
    change F.card ≤ _
    omega
  rw [← sum_load D f _ hmaps]
  exact (Finset.sum_le_sum (fun m _ => hfib m)).trans_eq (by simp)

end OMA

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a227698.main := by
  classical
  intro B
  by_contra! hB
  obtain ⟨x,hx,hdec,hinc⟩ := OMA.estimates B
  let L := 10*x^12
  let K := 8*L
  let W := 32*L*x
  let A := OMA.whole x
  let X := A * 2^L
  let P := OMA.pool A X
  let f (p : ℕ) (i j : Fin x) : ZMod (OMA.base x i j) := p
  change 32 * L * 3^x < 4^x at hdec
  change 8*(B+1)*W^2 < 2^x at hinc
  have hAp : 0 < A := Nat.pos_of_ne_zero (NeZero.ne _)
  have hL' : x ≤ L := by
    have ha : x ^ 1 ≤ x ^ 12 := Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_one] at ha
    dsimp [L]
    omega
  have hL : 0 < L := by omega
  have hW : 32*L ≤ W := by dsimp [W]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hK : 4*K = 32*L := by dsimp [K]; ring
  have hbig : 32*L < 2^L := by
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by norm_num) hL')
    have hW' : W ≤ W^2 := by simpa [pow_two] using Nat.le_mul_self W
    exact (hW.trans (hW'.trans (Nat.le_mul_of_pos_left _ (by positivity)))).trans_lt hinc
  have hX : 0 < X := by dsimp [X]; positivity
  have hP : X ≤ K*P.card := OMA.pool_large hAp hL (OMA.whole_bound hx) hbig
  have hcard (i : Fin x) : Fintype.card (∀ j : Fin x, ZMod (OMA.base x i j)) = OMA.blk x i := by simp [Fintype.card_pi, ZMod.card]
  have hA : A = ∏ i : Fin x, Fintype.card (∀ j : Fin x, ZMod (OMA.base x i j)) := by simp only [hcard]; rfl
  have hf : Set.InjOn (fun p => (f p, p/A)) ↑P := by
    intro p _ q _ he
    exact OMA.cast_bundle_inj (fun i j => congrFun (congrFun (congrArg Prod.fst he) i) j) (congrArg Prod.snd he)
  obtain ⟨i, hi⟩ := OMA.heavy_exists P f (fun p => p/A) X A (2^L) K W rfl hA hAp hX hP
    (by rw [hK, Fintype.card_fin]) (by simpa only [hK, Fintype.card_fin] using hdec)
    (fun p hp => (Nat.div_lt_iff_lt_mul hAp).mpr (by simpa [X, Nat.mul_comm] using (OMA.pool_mem.mp hp).2.2)) hf
  let b := OMA.blk x i
  let D := (P ×ˢ P).filter (fun pq => b ∣ pq.1^2+pq.2^2)
  have hbl : b ∣ X := (Finset.dvd_prod_of_mem (OMA.blk x) (mem_univ i)).trans (dvd_mul_right A (2^L))
  obtain ⟨Y, hY⟩ := hbl
  have hbpos : 0 < b := Nat.pos_of_ne_zero (NeZero.ne _)
  have hAge : 3 < A := by
    let j : Fin x := ⟨0, by omega⟩
    exact (OMA.base_ge hx j j).trans_le (Nat.le_of_dvd hAp (OMA.base_dvd j j))
  have hd : b * 2^x * X^2 ≤ 2*(W*b)^2*D.card := by
    have hh := OMA.pairs_large P (fun p => f p i) (OMA.rotate i) D X W b (hcard i).symm
      (fun p hp => OMA.sep_sign hx i (OMA.pool_mem.mp hp).1 (OMA.pool_mem.mp hp).2.1) (by
        intro p hp q hq he
        obtain ⟨s,hs⟩ := he
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp,hq⟩, OMA.block_dvd i (fun j => ?_)⟩
        have hj := congrFun hs j
        change (q : ZMod (OMA.base x i j)) = OMA.signed i j (s j) * (p : ZMod (OMA.base x i j)) at hj
        push_cast
        rw [hj, mul_pow, OMA.signed_sq, neg_one_mul, add_neg_cancel]) (by simpa only [hcard, b] using hi)
    simpa only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hh
  have hu := OMA.pairs_small D b X Y B hbpos hY (by
    intro pq hpq
    obtain ⟨hp,hb⟩ := Finset.mem_filter.mp hpq
    obtain ⟨hp,hq⟩ := Finset.mem_product.mp hp
    obtain ⟨hp,hpA,hpX⟩ := OMA.pool_mem.mp hp
    obtain ⟨hq,hqA,hqX⟩ := OMA.pool_mem.mp hq
    exact ⟨hp,hq,hAge.trans hpA,hAge.trans hqA,hpX,hqX,hb⟩) (fun n => (hB n).le)
  have he := hd.trans (Nat.mul_le_mul_left (2*(W*b)^2) hu)
  have he' : (b*X^2) * 2^x ≤ (b*X^2) * (8*B*W^2) := by
    calc
      _ = b*2^x*X^2 := by ring
      _ ≤ _ := he
      _ = _ := by rw [hY]; ring
  have hf' := Nat.le_of_mul_le_mul_left he' (by positivity : 0 < b*X^2)
  have hh : 8*B*W^2 ≤ 8*(B+1)*W^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ _))
  exact (not_lt_of_ge (hf'.trans hh)) hinc