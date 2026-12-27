import OMAReductions.R_mo_229275_R1_H1_R1
import Mathlib

-- Reduction mo-229275.R1.H1.R1.H2.R1 of step mo-229275.R1.H1.R1.H2
-- Credit: @kumagi

/-!
# Crowding of prime spacings from two upper bounds

Use a tuple sieve and an upper bound version of Gallagher's mean
singular series estimate (On the distribution of primes in short
intervals, 1976). The finite product stops beyond all differences of
the offsets. Adding one permits exceptional small prime solutions
even for inadmissible patterns. No asymptotic tuple formula is required.

The average in H2 is over ordinary sets without a fixed endpoint.
Translate each anchored pattern H+1 times. Its minimum remembers the
translation, and the local factors are unchanged. Counting incidences
then bounds a binomial moment on prime starts. A polynomial bound for
the tail follows uniformly, including the small indices.
-/

namespace OMA.R_mo_229275_R1_H1_R1_H2_R1

open Finset

/-- Upper bound for each configuration of r offsets in a logarithmic window. -/
def H1 : Prop :=
  let W := fun (L : ℕ) (S : Finset ℕ) =>
    1 + |∏ q ∈ L.primesLE, (1 - ((S.image fun d : ℕ => (d : ZMod q)).card : ℝ) / q) /
      (1 - 1 / (q:ℝ))^S.card|
  ∀ B r : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℕ, 2 ≤ x →
    let H := ⌊(B:ℝ) * Real.log x⌋₊
    ∀ D ∈ (Icc 1 H).powersetCard r,
      ((H:ℝ)+1)^r * ((x.primesLE.filter fun p => ∀ d ∈ D, Nat.Prime (p+d)).card : ℝ) ≤
        C * Nat.primeCounting x * W (2*(H+1)) (insert 0 D)

/-- Mean upper bound for the finite singular product, with no prescribed offset. -/
def H2 : Prop :=
  let W := fun (L : ℕ) (S : Finset ℕ) =>
    1 + |∏ q ∈ L.primesLE, (1 - ((S.image fun d : ℕ => (d : ZMod q)).card : ℝ) / q) /
      (1 - 1 / (q:ℝ))^S.card|
  ∀ k : ℕ, 1 ≤ k → ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℕ, 1 ≤ L →
    (∑ S ∈ (range L).powersetCard k, W L S) ≤ K * (L:ℝ)^k

lemma residues (D : Finset ℕ) (a q : ℕ) :
    (((D.image (a + ·)).image fun d : ℕ => (d : ZMod q)).card) =
      (D.image fun d : ℕ => (d : ZMod q)).card := by
  have he : ((D.image (a + ·)).image fun d : ℕ => (d : ZMod q)) =
      (D.image fun d : ℕ => (d : ZMod q)).image ((a:ZMod q) + ·) := by
    simp only [image_image,Function.comp_def,Nat.cast_add]
  rw [he,card_image_of_injective _ (fun _ _ h => add_left_cancel h)]

lemma translate (H r : ℕ) (W : Finset ℕ → ℝ) (hw : ∀ S, 0 ≤ W S)
    (hinv : ∀ S : Finset ℕ, ∀ a : ℕ, W (S.image (a + ·)) = W S) :
    ((H:ℝ)+1) * (∑ D ∈ (Icc 1 H).powersetCard r, W (insert 0 D)) ≤
      ∑ S ∈ (range (2*(H+1))).powersetCard (r+1), W S := by
  let A := range (H+1) ×ˢ (Icc 1 H).powersetCard r
  let g := fun z : ℕ × Finset ℕ => (insert 0 z.2).image (z.1 + ·)
  have hsub : A.image g ⊆ (range (2*(H+1))).powersetCard (r+1) := by
    intro S hS
    obtain ⟨⟨a,D⟩,hz,rfl⟩ := mem_image.mp hS
    obtain ⟨ha,hD⟩ := mem_product.mp hz
    have ha' : a < H+1 := mem_range.mp ha
    obtain ⟨hd,hc⟩ := mem_powersetCard.mp hD
    have h0 : 0 ∉ D := fun h => by have := mem_Icc.mp (hd h); omega
    apply mem_powersetCard.mpr
    constructor
    · intro t ht
      obtain ⟨d,hd',rfl⟩ := mem_image.mp ht
      change a + d ∈ range _
      rw [mem_range]
      rcases mem_insert.mp hd' with rfl|h
      · omega
      · have := mem_Icc.mp (hd h)
        omega
    · change ((insert 0 D).image (a + ·)).card = _
      rw [card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h),
        card_insert_of_notMem h0,hc]
  have hinj : Set.InjOn g ↑A := by
    rintro ⟨a,D⟩ ha ⟨b,E⟩ hb he
    change (insert 0 D).image (a + ·) = (insert 0 E).image (b + ·) at he
    have hmin (t : ℕ) (S : Finset ℕ) :
        IsLeast (↑((insert 0 S).image (t + ·)) : Set ℕ) t := by
      constructor
      · exact mem_image.mpr ⟨0,mem_insert_self _ _,Nat.add_zero _⟩
      · intro u hu
        obtain ⟨d,_,rfl⟩ := mem_image.mp hu
        exact Nat.le_add_right _ _
    have h := hmin a D
    rw [he] at h
    have hab := h.unique (hmin b E)
    subst b
    have he' := (image_inj (fun _ _ h => Nat.add_left_cancel h)).mp he
    have hD : 0 ∉ D := fun h => by
      have := mem_Icc.mp ((mem_powersetCard.mp (mem_product.mp ha).2).1 h)
      omega
    have hE : 0 ∉ E := fun h => by
      have := mem_Icc.mp ((mem_powersetCard.mp (mem_product.mp hb).2).1 h)
      omega
    have hde : D = E := by
      simpa [hD,hE] using congrArg (fun S : Finset ℕ => S.erase 0) he'
    rw [hde]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hw i))
  rw [sum_image hinj]
  unfold A g
  rw [sum_product]
  simp only [hinv,sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one]
  exact le_rfl

lemma anchored_mean (h₂ : H2) (r : ℕ) :
  let W := fun (L : ℕ) (S : Finset ℕ) =>
    1 + |∏ q ∈ L.primesLE, (1 - ((S.image fun d : ℕ => (d : ZMod q)).card : ℝ) / q) /
      (1 - 1 / (q:ℝ))^S.card|
  ∃ K : ℝ, 0 ≤ K ∧ ∀ H : ℕ,
    (∑ D ∈ (Icc 1 H).powersetCard r, W (2*(H+1)) (insert 0 D)) ≤ K * ((H:ℝ)+1)^r := by
  intro W
  obtain ⟨K,hK,h⟩ := h₂ (r+1) (by omega)
  refine ⟨K * 2^(r+1),by positivity,?_⟩
  intro H
  let L := 2*(H+1)
  have e (S : Finset ℕ) (a : ℕ) : W L (S.image (a + ·)) = W L S := by
    unfold W
    simp only [residues,card_image_of_injective _ (show Function.Injective (a + ·) from
      fun _ _ h => Nat.add_left_cancel h)]
  have g := translate H r (W L) (fun S => by unfold W; positivity) e
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (H:ℝ)+1)
  refine (g.trans (h L (by unfold L; omega))).trans ?_
  unfold L
  push_cast
  exact le_of_eq (by rw [mul_pow]; ring)

lemma incidence (x H r : ℕ) :
    (∑ p ∈ x.primesLE,
      (((Icc 1 H).filter fun d => Nat.Prime (p+d)).card.choose r : ℝ)) =
    ∑ D ∈ (Icc 1 H).powersetCard r,
      ((x.primesLE.filter fun p => ∀ d ∈ D, Nat.Prime (p+d)).card : ℝ) := by
  simp only [← sum_boole]
  rw [sum_comm (s := (Icc 1 H).powersetCard r)]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_boole,← card_powersetCard]
  have he : ((Icc 1 H).filter fun d => Nat.Prime (p+d)).powersetCard r =
      ((Icc 1 H).powersetCard r).filter (fun D => ∀ d ∈ D, Nat.Prime (p+d)) := by
    ext D
    simp only [mem_powersetCard,mem_filter,subset_iff]
    grind
  rw [he]

lemma binomial_moment (h₁ : H1) (h₂ : H2) (B r : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℕ, 2 ≤ x →
      let H := ⌊(B:ℝ) * Real.log x⌋₊
      (∑ p ∈ x.primesLE,
        (((Icc 1 H).filter fun d => Nat.Prime (p+d)).card.choose r : ℝ)) ≤
        M * Nat.primeCounting x := by
  let W := fun (L : ℕ) (S : Finset ℕ) =>
      1 + |∏ q ∈ L.primesLE, (1 - ((S.image fun d : ℕ => (d : ZMod q)).card : ℝ) / q) /
        (1 - 1 / (q:ℝ))^S.card|
  obtain ⟨C,hC,hs⟩ := h₁ B r
  obtain ⟨K,hK,ha⟩ := anchored_mean h₂ r
  refine ⟨C*K,by positivity,?_⟩
  intro x hx H
  rw [incidence]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((H:ℝ)+1)^r)
  rw [mul_sum]
  calc
    _ ≤ ∑ D ∈ (Icc 1 H).powersetCard r,
        C * Nat.primeCounting x * W (2*(H+1)) (insert 0 D) :=
      sum_le_sum fun D hD => hs x hx D hD
    _ ≤ C * Nat.primeCounting x * (K * ((H:ℝ)+1)^r) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (ha H) (by positivity)
    _ = _ := by ring

lemma power_bound (m r : ℕ) :
    ((m:ℝ)+1)^r ≤ (2*(r:ℝ)+1)^r + 2^r * (r.factorial:ℝ) * (m.choose r:ℝ) := by
  by_cases h : m ≤ 2*r
  · have hh : (m:ℝ)+1 ≤ 2*(r:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right h 1
    exact (pow_le_pow_left₀ (by positivity) hh r).trans (le_add_of_nonneg_right (by positivity))
  · have hh : (m:ℝ)+1 ≤ 2*((m+1-r:ℕ):ℝ) := by
      exact_mod_cast (by omega : m+1 ≤ 2*(m+1-r))
    have he := (div_le_iff₀ (by positivity : 0 < (r.factorial:ℝ))).mp
      (Nat.pow_le_choose (α := ℝ) r m)
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    calc
      _ ≤ (2*((m+1-r:ℕ):ℝ))^r := pow_le_pow_left₀ (by positivity) hh r
      _ ≤ 2^r * ((m.choose r:ℝ) * r.factorial) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by ring

lemma power_moment (h₁ : H1) (h₂ : H2) (B r : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℕ, 2 ≤ x →
      let H := ⌊(B:ℝ) * Real.log x⌋₊
      (∑ p ∈ x.primesLE,
        ((((Icc 1 H).filter fun d => Nat.Prime (p+d)).card : ℝ)+1)^r) ≤
        A * Nat.primeCounting x := by
  obtain ⟨M,hM,hm⟩ := binomial_moment h₁ h₂ B r
  refine ⟨(2*(r:ℝ)+1)^r + 2^r * (r.factorial:ℝ) * M,by positivity,?_⟩
  intro x hx H
  let f := fun p : ℕ => ((Icc 1 H).filter fun d => Nat.Prime (p+d)).card
  calc
    _ ≤ ∑ p ∈ x.primesLE, ((2*(r:ℝ)+1)^r + 2^r * (r.factorial:ℝ) * ((f p).choose r:ℝ)) :=
      sum_le_sum fun p _ => power_bound (f p) r
    _ ≤ (x.primeCounting:ℝ) * (2*(r:ℝ)+1)^r +
        2^r * (r.factorial:ℝ) * (M * Nat.primeCounting x) := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.primesLE_card_eq_primeCounting,← mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hm x hx) (by positivity))
    _ = _ := by ring

lemma offsets (p h : ℕ) :
    ((Icc p (p+h)).filter (fun q => Nat.Prime q ∧ q ≠ p)).card =
      ((Icc 1 h).filter fun d => Nat.Prime (p+d)).card := by
  have he : ((Icc p (p+h)).filter (fun q => Nat.Prime q ∧ q ≠ p)) =
      ((Icc 1 h).filter fun d => Nat.Prime (p+d)).image (p + ·) := by
    ext q
    simp only [mem_filter,mem_Icc,mem_image]
    constructor
    · rintro ⟨⟨hl,hu⟩,hp,hne⟩
      exact ⟨q-p,⟨⟨by omega,by omega⟩,by rwa [Nat.add_sub_of_le hl]⟩,by omega⟩
    · rintro ⟨d,⟨⟨hl,hu⟩,hp⟩,rfl⟩
      exact ⟨⟨by omega,by omega⟩,hp,by omega⟩
  rw [he,card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)]

lemma large_count (k n m B : ℕ) (hkn : k ≤ n) :
    let p := Nat.nth Nat.Prime
    let H := ⌊(B:ℝ) * Real.log (p n)⌋₊
    p (k+m) ≤ p k + ⌊(B:ℝ) * Real.log (p k)⌋₊ →
      m ≤ ((Icc 1 H).filter fun d => Nat.Prime (p k+d)).card := by
  intro p H h
  have hmono : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hlog := Real.log_le_log (by exact_mod_cast (Nat.prime_nth_prime k).pos : 0 < (p k:ℝ))
    (by exact_mod_cast hmono.monotone hkn : (p k:ℝ) ≤ p n)
  have hw := Nat.floor_mono (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg B))
  rw [← offsets]
  exact (OMA.R_mo_229275_R1_H1_R1.spacing_iff k H m).mp (h.trans (Nat.add_le_add_left hw _))

lemma tail_bound (n m B r : ℕ) :
    let p := Nat.nth Nat.Prime
    let H := ⌊(B:ℝ) * Real.log (p n)⌋₊
    let S := (Icc 1 n).filter fun k => p (k+m) ≤ p k + ⌊(B:ℝ) * Real.log (p k)⌋₊
    (S.card:ℝ) * ((m:ℝ)+1)^r ≤
      ∑ q ∈ (p n).primesLE, ((((Icc 1 H).filter fun d => Nat.Prime (q+d)).card : ℝ)+1)^r := by
  intro p H S
  have hmono : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hsub : S.image p ⊆ (p n).primesLE := by
    intro q hq
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hq
    exact Nat.mem_primesLE.mpr ⟨hmono.monotone (mem_Icc.mp (mem_filter.mp hk).1).2,
      Nat.prime_nth_prime k⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
  rw [sum_image hmono.injective.injOn,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun k hk => ?_
  obtain ⟨ht,he⟩ := mem_filter.mp hk
  have hm := large_count k n m B (mem_Icc.mp ht).2 he
  exact pow_le_pow_left₀ (by positivity) (add_le_add_left (Nat.cast_le.mpr hm) _) _

theorem main : H1 → H2 → OMA.R_mo_229275_R1_H1_R1.H2 := by
  intro h₁ h₂
  unfold OMA.R_mo_229275_R1_H1_R1.H2
  intro p B r
  obtain ⟨A,hA,ha⟩ := power_moment h₁ h₂ B r
  refine ⟨2*A,by positivity,?_⟩
  intro n m
  by_cases hn : n = 0
  · rw [hn,Nat.cast_zero,div_zero]
    positivity
  have hcount : Nat.primeCounting (p n) = n+1 := by
    change Nat.count Nat.Prime (Nat.nth Nat.Prime n + 1) = _
    rw [Nat.count_succ,if_pos (Nat.prime_nth_prime n),
      Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  refine ((tail_bound n m B r).trans (ha (p n) (Nat.prime_nth_prime n).two_le)).trans ?_
  rw [hcount]
  have he : ((n+1:ℕ):ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast (by omega : n+1 ≤ 2*n)
  exact (mul_le_mul_of_nonneg_left he hA).trans (le_of_eq (by ring))

end OMA.R_mo_229275_R1_H1_R1_H2_R1
