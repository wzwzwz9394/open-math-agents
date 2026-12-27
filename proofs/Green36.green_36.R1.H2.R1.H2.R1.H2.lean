import OMAReductions.R_Green36_green_36_R1_H2_R1_H2_R1

-- Step Green36.green_36.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Green36.green_36.R1.H2.R1.H2.R1
-- Credit: @Falcury
-- H2 := ∀ (m : ℕ) (w : Fin m → ℕ) (u p N : ℕ),     let L := ∑ i, w i     let D := ∏ i, w i ^ w i     D < L ^ L → 0 < p → u * D ^ p < (L ^ L) ^ p →     ∃ t : ℕ, 0 < t ∧       let n := Nat.card {v : Fin (L*t) → Fin m //         ∀ i, (Finset.univ.filter fun r => v r = i).card = w i * t}       N ≤ n ∧ u ^ t ≤ n ^ p ∧ n * D ^ t ≤ (L ^ L) ^ t

/-
A two-sided bound at every scale, and hence the requested lower bounds
at every sufficiently large scale. Labeling occurrences gives the exact
factorial count. A coordinatewise factorial inequality then bounds all
weighted classes by the class at the integral mean. The checker @amp2600
independently confirmed that inequality and tested small cases (#3210637).
-/
open Finset

namespace TypeWords
open Nat
open scoped Classical
variable {m n : ℕ}

def freq (v : Fin n → Fin m) (i : Fin m) := (univ.filter fun r => v r = i).card
abbrev Words (n : ℕ) (c : Fin m → ℕ) := {v : Fin n → Fin m // ∀ i, freq v i = c i}

lemma freq_card (v : Fin n → Fin m) (i : Fin m) :
    Fintype.card {r // v r = i} = freq v i := Fintype.card_subtype _

abbrev Slots (c : Fin m → ℕ) := Σ i, Fin (c i)
abbrev Lab (n : ℕ) (c : Fin m → ℕ) :=
  Σ v : Words n c, ∀ i, {r // v.val r = i} ≃ Fin (c i)

def place (c : Fin m → ℕ) (l : Lab n c) : Fin n ≃ Slots c :=
  (Equiv.sigmaFiberEquiv l.1.val).symm.trans (Equiv.sigmaCongrRight l.2)

lemma place_bij (c : Fin m → ℕ) : Function.Bijective (place (n:=n) c) := by
  constructor
  · rintro ⟨v,f⟩ ⟨w,g⟩ h
    have e : v = w := by
      apply Subtype.ext
      funext r
      exact congrArg (fun e : Fin n ≃ Slots c => (e r).1) h
    subst w
    suffices f = g by rw [this]
    funext i
    apply Equiv.ext
    rintro ⟨r,hr⟩
    subst i
    have he := DFunLike.congr_fun h r
    exact (Sigma.mk.inj he).2 |> eq_of_heq
  · intro e
    let v := fun r => (e r).1
    have lift (i : Fin m) : ∃ f : {r // v r = i} ≃ Fin (c i),
        ∀ r, (⟨i,f r⟩ : Slots c) = e r.val := by
      let g : Fin (c i) → {r // v r = i} := fun a =>
        ⟨e.symm ⟨i,a⟩,by simp [v]⟩
      have hg : Function.Bijective g := by
        constructor
        · intro a b h
          have he := e.symm.injective (congrArg Subtype.val h)
          exact eq_of_heq (Sigma.mk.inj he).2
        · rintro ⟨r,hr⟩
          change (e r).1 = i at hr
          subst i
          refine ⟨(e r).2,Subtype.ext ?_⟩
          exact e.symm_apply_apply r
      let F := Equiv.ofBijective g hg
      refine ⟨F.symm,fun r => ?_⟩
      apply e.symm.injective
      rw [e.symm_apply_apply]
      exact congrArg Subtype.val (F.apply_symm_apply r)
    choose f hf using lift
    have hv (i : Fin m) : freq v i = c i := by
      rw [← freq_card,Fintype.card_congr (f i),Fintype.card_fin]
    refine ⟨⟨⟨v,hv⟩,f⟩,?_⟩
    apply Equiv.ext
    intro r
    exact hf (v r) ⟨r,rfl⟩

lemma count (c : Fin m → ℕ) (hc : ∑ i, c i = n) :
    (Nat.card (Words n c)) * (∏ i, (c i)!) = n ! := by
  let e : Fin n ≃ Slots c := Fintype.equivOfCardEq (by simp [Slots,hc])
  have he := Fintype.card_congr (Equiv.ofBijective _ (place_bij (n:=n) c))
  rw [Fintype.card_equiv e,Fintype.card_fin] at he
  rw [Nat.card_eq_fintype_card]
  unfold Lab at he
  rw [Fintype.card_sigma] at he
  have hh (v : Words n c) : Fintype.card (∀ i, {r // v.val r = i} ≃ Fin (c i)) =
      ∏ i, (c i)! := by
    rw [Fintype.card_pi]
    apply prod_congr rfl
    intro i _
    have hs : Fintype.card {r // v.val r = i} = c i := (freq_card _ _).trans (v.property i)
    rw [Fintype.card_equiv (Fintype.equivOfCardEq (hs.trans (Fintype.card_fin _).symm)),hs]
  simp only [hh,sum_const,nsmul_eq_mul,Nat.cast_id] at he
  exact he


lemma peak (d c : ℕ) : d ! * d^c ≤ c ! * d^d := by
  rcases le_total d c with h|h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    have hu := (Nat.pow_le_pow_left (Nat.le_succ d) k).trans (pow_succ_le_ascFactorial _ _)
    rw [← factorial_mul_ascFactorial,pow_add]
    exact (show d ! * (d ^ d * d ^ k) = d ! * d ^ k * d ^ d by ring).le.trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu))
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    have hu := ascFactorial_le_pow_add c k
    rw [← factorial_mul_ascFactorial,pow_add]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu)).trans (by ring_nf;exact le_rfl)

noncomputable def mass (n : ℕ) (d c : Fin m → ℕ) :=
  Nat.card (Words n c) * ∏ i, d i ^ c i

lemma mode (d c : Fin m → ℕ) (hd : ∑ i, d i = n) (hc : ∑ i, c i = n) :
    mass n d c ≤ mass n d d := by
  have hh : (∏ i, (d i)!) * (∏ i, d i ^ c i) ≤ (∏ i, (c i)!) * (∏ i, d i ^ d i) := by
    rw [← prod_mul_distrib,← prod_mul_distrib]
    exact prod_le_prod' fun i _ => peak _ _
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (∏ i, (c i)!) * ∏ i, (d i)! from
    Nat.mul_pos (prod_pos fun _ _ => factorial_pos _) (prod_pos fun _ _ => factorial_pos _))
  unfold mass
  calc
    _ = Nat.card (Words n c) * (∏ i, (c i)!) * ((∏ i, (d i)!) * ∏ i, d i ^ c i) := by ring
    _ ≤ Nat.card (Words n d) * (∏ i, (d i)!) * ((∏ i, (c i)!) * ∏ i, d i ^ d i) := by
      rw [count c hc,count d hd]
      exact Nat.mul_le_mul_left _ hh
    _ = _ := by ring


lemma total (v : Fin n → Fin m) : ∑ i, freq v i = n := by
  have he := Finset.card_eq_sum_card_fiberwise (s:=univ) (t:=univ)
    (f:=v) (fun _ _ => mem_univ _)
  exact he.symm.trans (by simp)

lemma class_card (c : Fin m → ℕ) :
    Nat.card (Words n c) = (univ.filter fun v : Fin n → Fin m => freq v = c).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext v
  simp [funext_iff]

lemma bounds (d : Fin m → ℕ) (hd : ∑ i, d i = n) :
    mass n d d ≤ n^n ∧ n^n ≤ (n+1)^m * mass n d d := by
  let T : Finset (Fin m → ℕ) := Fintype.piFinset fun _ => range (n+1)
  have fmem (v : Fin n → Fin m) : freq v ∈ T := by
    apply Fintype.mem_piFinset.mpr
    intro i
    apply mem_range.mpr
    exact Nat.lt_succ_of_le ((card_filter_le _ _).trans (by simp))
  have hdT : d ∈ T := Fintype.mem_piFinset.mpr fun i => mem_range.mpr
    (Nat.lt_succ_of_le ((single_le_sum (f:=d) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hd.le))
  have ht : T.card = (n+1)^m := by simp [T]
  have he : n^n = ∑ c ∈ T, mass n d c := by
    calc
      n^n = (∑ i, d i)^n := congrArg (fun z => z^n) hd.symm
      _ = ∑ v : Fin n → Fin m, ∏ r, d (v r) := Fintype.sum_pow d n
      _ = ∑ v : Fin n → Fin m, ∏ i, d i ^ freq v i := by
        apply sum_congr rfl
        intro v _
        rw [← prod_fiberwise_of_maps_to' (s:=univ) (t:=univ)
          (g:=v) (fun _ _ => mem_univ _) d]
        simp only [prod_const,freq]
      _ = ∑ c ∈ T, mass n d c := by
        rw [← sum_fiberwise_of_maps_to' (s:=univ) (t:=T)
          (g:=freq (n:=n)) (fun v _ => fmem v) (fun c => ∏ i, d i ^ c i)]
        simp only [sum_const, nsmul_eq_mul,Nat.cast_id,mass,class_card]
  rw [he]
  refine ⟨single_le_sum (fun _ _ => Nat.zero_le _) hdT,?_⟩
  have hm (c : Fin m → ℕ) : mass n d c ≤ mass n d d := by
    by_cases h : Nonempty (Words n c)
    · obtain ⟨v,hv⟩ := h.some
      exact mode _ _ hd (by rw [← funext hv]; exact total v)
    · have : IsEmpty (Words n c) := not_nonempty_iff.mp h
      simp [mass]
  exact (sum_le_sum (s:=T) (fun c _ => hm c)).trans (by simp [ht])


noncomputable def number (w : Fin m → ℕ) (t : ℕ) :=
  Nat.card (Words ((∑ i, w i)*t) (fun i => w i*t))

theorem estimate (w : Fin m → ℕ) (t : ℕ) (ht : 0 < t) :
    let L := ∑ i, w i
    let D := ∏ i, w i ^ w i
    number w t * D^t ≤ (L^L)^t ∧
      (L^L)^t ≤ (L*t+1)^m * (number w t * D^t) := by
  intro L D
  let d := fun i => w i*t
  have hd : ∑ i, d i = L*t := (sum_mul ..).symm
  have he : mass (L*t) d d = number w t * D^t * t^(L*t) := by
    have hu : (∏ i, d i ^ d i) = D^t * t^(L*t) := by
      simp only [d, mul_pow,prod_mul_distrib]
      congr 1
      · simp only [D,pow_mul,prod_pow]
      · rw [Finset.prod_pow_eq_pow_sum,← sum_mul]
    unfold mass
    rw [hu,← mul_assoc]
    rfl
  have hs : (L*t)^(L*t) = (L^L)^t * t^(L*t) := by rw [mul_pow,pow_mul]
  have h := bounds d hd
  rw [he,hs,← mul_assoc ((L*t+1)^m)] at h
  exact ⟨Nat.le_of_mul_le_mul_right h.1 (Nat.pow_pos ht),
    Nat.le_of_mul_le_mul_right h.2 (Nat.pow_pos ht)⟩


open Filter
lemma absorb (a b k L C : ℕ) (h : a < b) :
    ∀ᶠ t : ℕ in atTop, (L*t+1)^k * C * a^t ≤ b^t := by
  have hb : (0:ℝ) < b := by exact_mod_cast Nat.zero_lt_of_lt h
  have hr : (a : ℝ) / b < 1 := (div_lt_one hb).mpr (by exact_mod_cast h)
  have he := (tendsto_pow_const_mul_const_pow_of_lt_one k (by positivity) hr).const_mul
    (((L:ℝ)+1)^k * C)
  rw [mul_zero] at he
  filter_upwards [he.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),
    eventually_ge_atTop 1] with t ht ht'
  change ((L:ℝ)+1)^k * C * ((t:ℝ)^k * ((a:ℝ)/b)^t) < 1 at ht
  rw [div_pow, ← mul_div_assoc, ← mul_div_assoc,div_lt_one (by positivity)] at ht
  have hh : (((L+1)*t)^k * C * a^t : ℕ) ≤ b^t := by
    rw [mul_pow,mul_right_comm ((L+1)^k) (t^k),mul_assoc]
    exact_mod_cast ht.le
  exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (by rw [Nat.add_mul,one_mul];omega) k))) hh


theorem eventually_count {m : ℕ} (w : Fin m → ℕ) (u p N : ℕ) :
    let L := ∑ i, w i
    let D := ∏ i, w i ^ w i
    D < L^L → u * D^p < (L^L)^p →
    ∀ᶠ t : ℕ in atTop, 0 < t ∧ N ≤ number w t ∧ u^t ≤ number w t ^ p ∧
      number w t * D^t ≤ (L^L)^t := by
  intro L D h hu
  have hd : 0 < D := by
    apply Finset.prod_pos
    intro i _
    by_cases hz : w i = 0
    · simp [hz]
    · exact Nat.pow_pos (Nat.pos_of_ne_zero hz)
  filter_upwards [absorb _ _ m L N h, absorb _ _ (m*p) L 1 hu,
    eventually_ge_atTop 1] with t hn hp ht
  have he : number w t * D^t ≤ (L^L)^t ∧
      (L^L)^t ≤ (L*t+1)^m * (number w t * D^t) := estimate w t ht
  have hf : 0 < (L*t+1)^m := Nat.pow_pos (Nat.succ_pos _)
  have hg : 0 < D^t := Nat.pow_pos hd
  refine ⟨ht,?_,?_,he.1⟩
  · rw [mul_assoc] at hn
    exact Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_left (hn.trans he.2) hf) hg
  · rw [mul_one,pow_mul,mul_pow,← pow_mul D, Nat.mul_comm p t,pow_mul D,
      ← pow_mul (L^L),Nat.mul_comm p t,pow_mul (L^L)] at hp
    have hc := Nat.pow_le_pow_left he.2 p
    rw [mul_pow,mul_pow] at hc
    exact Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_left
      (hp.trans hc) (Nat.pow_pos hf)) (Nat.pow_pos hg)

end TypeWords

theorem OMA.solution : OMA.R_Green36_green_36_R1_H2_R1_H2_R1.H2 := by
  intro m w u p N L D h _ hu
  exact (TypeWords.eventually_count w u p N h hu).exists
