import OMAReductions.R_oeis_a330165_R1

namespace A330165Aux
open OMA.S_oeis_a330165

def EqvM (a b c a' b' c' α β γ δ : ℤ) : Prop :=
  α*δ - β*γ = 1 ∧ a' = a*α^2 + b*α*γ + c*γ^2 ∧
  b' = 2*a*α*β + b*(α*δ+β*γ) + 2*c*γ*δ ∧ c' = a*β^2 + b*β*δ + c*δ^2

def Eqv (a b c a' b' c' : ℤ) : Prop := ∃ α β γ δ, EqvM a b c a' b' c' α β γ δ

def Prim (a b c : ℤ) : Prop := ∀ n : ℕ, (n:ℤ) ∣ a → (n:ℤ) ∣ b → (n:ℤ) ∣ c → n = 1

theorem prim_of_gcd {a b c : ℤ} (h : Int.gcd a (Int.gcd b c) = 1) : Prim a b c := by
  intro n ha hb hc
  have h1 : n ∣ Int.gcd b c := Int.dvd_gcd hb hc
  have h2 : n ∣ Int.gcd a (Int.gcd b c) := Int.dvd_gcd ha (by exact_mod_cast h1)
  rw [h] at h2
  exact Nat.dvd_one.mp h2

theorem gcd_of_prim {a b c : ℤ} (h : Prim a b c) : Int.gcd a (Int.gcd b c) = 1 := by
  apply h
  · exact Int.gcd_dvd_left ..
  · exact dvd_trans (Int.gcd_dvd_right ..) (Int.gcd_dvd_left ..)
  · exact dvd_trans (Int.gcd_dvd_right ..) (Int.gcd_dvd_right ..)

theorem eqv_refl (a b c : ℤ) : Eqv a b c a b c :=
  ⟨1, 0, 0, 1, by norm_num, by ring, by ring, by ring⟩

theorem eqv_symm {a b c a' b' c' : ℤ} (h : Eqv a b c a' b' c') : Eqv a' b' c' a b c := by
  obtain ⟨α, β, γ, δ, hd, ha, hb, hc⟩ := h
  refine ⟨δ, -β, -γ, α, by linear_combination hd, ?_, ?_, ?_⟩
  · subst ha hb hc; linear_combination (-a*(α*δ-β*γ+1)) * hd
  · subst ha hb hc; linear_combination (-b*(α*δ-β*γ+1)) * hd
  · subst ha hb hc; linear_combination (-c*(α*δ-β*γ+1)) * hd

theorem eqv_trans {a b c a' b' c' a'' b'' c'' : ℤ} (h : Eqv a b c a' b' c')
    (h' : Eqv a' b' c' a'' b'' c'') : Eqv a b c a'' b'' c'' := by
  obtain ⟨α, β, γ, δ, hd, ha, hb, hc⟩ := h
  obtain ⟨α', β', γ', δ', hd', ha', hb', hc'⟩ := h'
  refine ⟨α*α' + β*γ', α*β' + β*δ', γ*α' + δ*γ', γ*β' + δ*δ', ?_, ?_, ?_, ?_⟩
  · linear_combination (α'*δ'-β'*γ') * hd + hd'
  · subst ha' ha hb hc; ring
  · subst hb' ha hb hc; ring
  · subst hc' ha hb hc; ring

theorem eqv_opp {a b c a' b' c' : ℤ} (h : Eqv a b c a' b' c') : Eqv a (-b) c a' (-b') c' := by
  obtain ⟨α, β, γ, δ, hd, ha, hb, hc⟩ := h
  refine ⟨α, -β, -γ, δ, by linear_combination hd, ?_, ?_, ?_⟩
  · subst ha; ring
  · subst hb; ring
  · subst hc; ring

theorem eqv_disc {a b c a' b' c' : ℤ} (h : Eqv a b c a' b' c') :
    b'^2 - 4*a'*c' = b^2 - 4*a*c := by
  obtain ⟨α, β, γ, δ, hd, ha, hb, hc⟩ := h
  subst ha hb hc
  linear_combination ((b^2-4*a*c)*(α*δ-β*γ+1)) * hd

theorem eqv_dvd {a b c a' b' c' : ℤ} (h : Eqv a b c a' b' c') (n : ℤ)
    (h1 : n ∣ a) (h2 : n ∣ b) (h3 : n ∣ c) : n ∣ a' ∧ n ∣ b' ∧ n ∣ c' := by
  obtain ⟨α, β, γ, δ, hd, ha, hb, hc⟩ := h
  subst ha hb hc
  refine ⟨?_, ?_, ?_⟩
  · exact dvd_add (dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 _) _)) (dvd_mul_of_dvd_left h3 _)
  · exact dvd_add (dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 _) _) _) (dvd_mul_of_dvd_left h2 _)) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3 _) _) _)
  · exact dvd_add (dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 _) _)) (dvd_mul_of_dvd_left h3 _)

theorem eqv_prim {a b c a' b' c' : ℤ} (h : Eqv a b c a' b' c') (hp : Prim a b c) :
    Prim a' b' c' := by
  intro n h1 h2 h3
  obtain ⟨k1, k2, k3⟩ := eqv_dvd (eqv_symm h) n h1 h2 h3
  exact hp n k1 k2 k3

theorem eqv_swap (a b c : ℤ) : Eqv a b c c (-b) a :=
  ⟨0, -1, 1, 0, by norm_num, by ring, by ring, by ring⟩

theorem eqv_shift (a b c q : ℤ) : Eqv a b c a (b + 2*a*q) (a*q^2 + b*q + c) :=
  ⟨1, q, 0, 1, by norm_num, by ring, by ring, by ring⟩

theorem amb_self (a b c : ℤ) (h : b = 0 ∨ b = a ∨ a = c) : Eqv a b c a (-b) c := by
  rcases h with h | h | h
  · subst h; simpa using eqv_refl a 0 c
  · subst h; exact ⟨1, -1, 0, 1, by norm_num, by ring, by ring, by ring⟩
  · subst h; exact ⟨0, -1, 1, 0, by norm_num, by ring, by ring, by ring⟩

theorem reduce_exists : ∀ (n : ℕ) (a b c : ℤ), a.toNat = n → 0 < a → b^2 - 4*a*c < 0 →
    ∃ a' b' c', 0 < a' ∧ -a' < b' ∧ b' ≤ a' ∧ a' ≤ c' ∧ (a' = c' → 0 ≤ b') ∧
      Eqv a b c a' b' c' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b c hn ha hdisc
  set q := (a - b) / (2*a) with hq
  have hqr := Int.mul_ediv_add_emod (a - b) (2*a)
  have hr0 : 0 ≤ (a - b) % (2*a) := Int.emod_nonneg _ (by omega)
  have hr1 : (a - b) % (2*a) < 2*a := Int.emod_lt_of_pos _ (by omega)
  have e1 := eqv_shift a b c q
  set b1 := b + 2*a*q with hb1
  set c1 := a*q^2 + b*q + c with hc1
  have hb1lo : -a < b1 := by rw [hb1]; nlinarith
  have hb1hi : b1 ≤ a := by rw [hb1]; nlinarith
  have hdisc1 : b1^2 - 4*a*c1 < 0 := by rw [eqv_disc e1]; exact hdisc
  have hc1pos : 0 < c1 := by
    by_contra hneg
    have hneg := not_lt.mp hneg
    nlinarith [sq_nonneg b1]
  by_cases hac : a ≤ c1
  · by_cases hx : a = c1 ∧ b1 < 0
    · refine ⟨a, -b1, a, ha, by omega, by omega, le_refl _, fun _ => by omega, ?_⟩
      have e2 : Eqv a b1 c1 a (-b1) a :=
        ⟨0, -1, 1, 0, by norm_num, by rw [hx.1]; ring, by ring, by ring⟩
      exact eqv_trans e1 e2
    · refine ⟨a, b1, c1, ha, hb1lo, hb1hi, hac, fun h => by omega, e1⟩
  · have hac := not_le.mp hac
    have e2 := eqv_swap a b1 c1
    obtain ⟨a', b', c', h1, h2, h3, h4, h5, e3⟩ :=
      ih c1.toNat (by omega) c1 (-b1) a rfl hc1pos (by nlinarith)
    exact ⟨a', b', c', h1, h2, h3, h4, h5, eqv_trans (eqv_trans e1 e2) e3⟩

theorem ocpg_amb (D : ℕ) (hO : OneClassPerGenus D) (a b c : ℤ) (ha : 0 < a)
    (hdisc : b^2 - 4*a*c = -(D:ℤ)) (hD : 0 < D) (hp : Prim a b c) : Eqv a b c a (-b) c := by
  obtain ⟨a', b', c', h1, h2, h3, h4, h5, e⟩ :=
    reduce_exists a.toNat a b c rfl ha (by have : (0:ℤ) < D := (by exact_mod_cast hD); rw [hdisc]; linarith)
  have hd' : b'^2 - 4*a'*c' = -(D:ℤ) := by rw [eqv_disc e]; exact hdisc
  have hp' := eqv_prim e hp
  have hamb := hO a' b' c' ⟨h1, h2, h3, h4, h5, gcd_of_prim hp'⟩ hd'
  exact eqv_trans (eqv_trans e (amb_self a' b' c' hamb)) (eqv_opp (eqv_symm e))

theorem not_opp (a b c : ℤ) (ha : 0 < a) (h1 : -a < b) (h2 : b < a) (hb : b ≠ 0)
    (hac : a < c) : ¬ Eqv a b c a (-b) c := by
  rintro ⟨α, β, γ, δ, hd, h_a, h_b, h_c⟩
  have hγ : γ = 0 := by
    by_contra hγ
    have hγ1 : 1 ≤ γ^2 := by
      rcases lt_or_gt_of_ne hγ with h | h <;> nlinarith
    by_cases hα : α = 0
    · subst hα; nlinarith
    have hα1 : 1 ≤ α^2 := by
      rcases lt_or_gt_of_ne hα with h | h <;> nlinarith
    rcases le_or_gt 0 b with hb0 | hb0
    · nlinarith [mul_nonneg hb0 (sq_nonneg (α+γ))]
    · nlinarith [mul_nonneg (le_of_lt (neg_pos.mpr hb0)) (sq_nonneg (α-γ))]
  subst hγ
  have hα : α^2 = 1 := by
    have : a * (α^2 - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · omega
    · linarith
  have hαδ : α * δ = 1 := by linarith
  have hb2 : 2*b = 2*(a * (-(α*β))) := by linear_combination (-1)*h_b - b*hαδ
  have hb3 : b = a * (-(α*β)) := by linarith
  have := Int.eq_zero_of_abs_lt_dvd (Dvd.intro _ hb3.symm) (by rw [abs_lt]; omega)
  exact hb this


theorem descent (p : ℕ) (hp : p.Prime) (A B C : ℤ) (hA : ¬ (p:ℤ) ∣ A)
    (h : Eqv A (p*B) (p^2*C) A (-(p*B)) (p^2*C)) :
    ∃ α β γ δ, EqvM A B C A (-B) C α β γ δ ∧ (p:ℤ) ∣ γ := by
  obtain ⟨α, β, γ, δ, hd, ha, hb, hc⟩ := h
  have hpz : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h1 : (p:ℤ) ∣ A * β^2 :=
    ⟨p*C - B*β*δ - p*C*δ^2, by linear_combination (-1:ℤ) * hc⟩
  rcases hpz.dvd_or_dvd h1 with h2 | h2
  · exact absurd h2 hA
  obtain ⟨β', rfl⟩ := hpz.dvd_of_dvd_pow h2
  refine ⟨α, β', p*γ, δ, ⟨by linear_combination hd, by linear_combination ha, ?_, ?_⟩,
    dvd_mul_right _ _⟩
  · apply mul_left_cancel₀ hp0
    linear_combination hb
  · apply mul_left_cancel₀ (pow_ne_zero 2 hp0)
    linear_combination hc

theorem lift_amb (p : ℕ) (hp : p.Prime) (m : ℕ) (hm : 0 < m)
    (hO : OneClassPerGenus (p^2*m)) (A B C : ℤ) (hA0 : 0 < A) (hA : ¬ (p:ℤ) ∣ A)
    (hd : B^2 - 4*A*C = -(m:ℤ)) (hprim : Prim A B C) :
    ∃ α β γ δ, EqvM A B C A (-B) C α β γ δ ∧ (p:ℤ) ∣ γ := by
  apply descent p hp A B C hA
  have hpz : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  apply ocpg_amb (p^2*m) hO A (p*B) (p^2*C) hA0
  · push_cast; linear_combination (p:ℤ)^2 * hd
  · exact Nat.mul_pos (pow_pos hp.pos 2) hm
  · intro n h1 h2 h3
    have hcop : IsCoprime (n:ℤ) (p:ℤ) := by
      apply IsCoprime.symm
      rw [Prime.coprime_iff_not_dvd hpz]
      intro hpn
      exact hA (dvd_trans hpn h1)
    exact hprim n h1 (hcop.dvd_of_dvd_mul_left h2) ((hcop.pow_right (n := 2)).dvd_of_dvd_mul_left h3)

theorem partB (p m : ℕ) (hp : p.Prime) (hm : 0 < m) (hO : OneClassPerGenus (p^2*m)) :
    OneClassPerGenus m := by
  intro a b c hr hd
  obtain ⟨ha, h1, h2, h3, h4, hg⟩ := hr
  by_contra hcon
  have hb0 : b ≠ 0 := fun h => hcon (Or.inl h)
  have hba : b < a := lt_of_le_of_ne h2 (fun h => hcon (Or.inr (Or.inl h)))
  have hac : a < c := lt_of_le_of_ne h3 (fun h => hcon (Or.inr (Or.inr h)))
  have hprim := prim_of_gcd hg
  apply not_opp a b c ha h1 hba hb0 hac
  by_cases hpa : (p:ℤ) ∣ a
  · by_cases hpc : (p:ℤ) ∣ c
    · have e1 : Eqv a b c (a+b+c) (b+2*c) c :=
        ⟨1, 0, 1, 1, by norm_num, by ring, by ring, by ring⟩
      have hpabc : ¬ (p:ℤ) ∣ a+b+c := by
        intro hh
        have hpb : (p:ℤ) ∣ b := by
          have := dvd_sub (dvd_sub hh hpa) hpc
          rwa [show a + b + c - a - c = b by ring] at this
        have := hprim p hpa hpb hpc
        exact hp.one_lt.ne' this
      obtain ⟨α, β, γ, δ, e2, -⟩ := lift_amb p hp m hm hO (a+b+c) (b+2*c) c (by omega) hpabc
        (by rw [eqv_disc e1]; exact hd) (eqv_prim e1 hprim)
      have e3 := eqv_opp (eqv_symm e1)
      exact eqv_trans (eqv_trans e1 ⟨α, β, γ, δ, e2⟩) e3
    · obtain ⟨α, β, γ, δ, e2, -⟩ := lift_amb p hp m hm hO c (-b) a (by omega) hpc
        (by linear_combination hd) (eqv_prim (eqv_swap a b c) hprim)
      have e3 := eqv_swap c b a
      have e2' : Eqv c (-b) a c b a := by
        have := (⟨α, β, γ, δ, e2⟩ : Eqv c (-b) a c (-(-b)) a)
        rwa [neg_neg] at this
      exact eqv_trans (eqv_trans (eqv_swap a b c) e2') e3
  · obtain ⟨α, β, γ, δ, e2, -⟩ := lift_amb p hp m hm hO a b c ha hpa hd hprim
    exact ⟨α, β, γ, δ, e2⟩

theorem small_beta (k β δ : ℤ) (hk : 7 ≤ k) (h : 4 = (2*δ - β)^2 + k*β^2) : β = 0 := by
  by_contra hβ
  have : 1 ≤ β^2 := by rcases lt_or_gt_of_ne hβ with h | h <;> nlinarith
  nlinarith [sq_nonneg (2*δ - β)]

theorem small_beta3 (k β δ : ℤ) (hk : 7 ≤ k) (h : 4 = (2*δ - 3*β)^2 + k*β^2) : β = 0 := by
  by_contra hβ
  have : 1 ≤ β^2 := by rcases lt_or_gt_of_ne hβ with h | h <;> nlinarith
  nlinarith [sq_nonneg (2*δ - 3*β)]

theorem V1 (p : ℕ) (hp : 2 ≤ p) (c0 α β γ δ : ℤ) (hc0 : 2 ≤ c0)
    (h : EqvM c0 (-1) 1 c0 (-(-1)) 1 α β γ δ) (hγ : (p:ℤ) ∣ γ) : False := by
  obtain ⟨hd, ha, hb, hc⟩ := h
  have hβ := small_beta (4*c0-1) β δ (by omega) (by linear_combination 4 * hc)
  subst hβ
  have hγδ : γ * δ = 1 := by
    have : 2*(γ*δ) = 2 := by linear_combination (-1)*hb + hd
    omega
  have h1 : (p:ℤ) ∣ 1 := dvd_trans hγ (Dvd.intro _ hγδ)
  have := Int.eq_one_of_dvd_one (by positivity) h1
  omega

theorem V2 (p : ℕ) (hp : 5 ≤ p) (c0 α β γ δ : ℤ) (hc0 : 2 ≤ c0)
    (h : EqvM (c0+2) (-3) 1 (c0+2) (-(-3)) 1 α β γ δ) (hγ : (p:ℤ) ∣ γ) : False := by
  obtain ⟨hd, ha, hb, hc⟩ := h
  have hβ := small_beta3 (4*c0-1) β δ (by omega) (by linear_combination 4 * hc)
  subst hβ
  have hγδ : γ * δ = 3 := by
    have : 2*(γ*δ) = 6 := by linear_combination (-1)*hb + 3*hd
    omega
  have h1 : (p:ℤ) ∣ 3 := dvd_trans hγ (Dvd.intro _ hγδ)
  have h2 : p ∣ 3 := by exact_mod_cast h1
  have := Nat.le_of_dvd (by norm_num) h2
  omega


theorem prim_c1 (A B : ℤ) : Prim A B 1 := by
  intro n _ _ h
  have : n ∣ 1 := by exact_mod_cast h
  exact Nat.dvd_one.mp this

theorem partA (p m : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hm : m % 4 = 3) (hm7 : 7 ≤ m) :
    ¬ OneClassPerGenus (p^2*m) := by
  intro hO
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℤ, (m:ℤ) = 4*c0 - 1 := ⟨((m:ℤ)+1)/4, by omega⟩
  have hc02 : 2 ≤ c0 := by omega
  have hm0 : 0 < m := by omega
  by_cases hpc : (p:ℤ) ∣ c0
  · have hpc2 : ¬ (p:ℤ) ∣ c0 + 2 := by
      intro h
      have h2 : (p:ℤ) ∣ 2 := by
        have := dvd_sub h hpc
        rwa [show c0 + 2 - c0 = 2 by ring] at this
      have h2' : p ∣ 2 := by exact_mod_cast h2
      have := Nat.le_of_dvd (by norm_num) h2'
      omega
    obtain ⟨α, β, γ, δ, e, hγ⟩ := lift_amb p hp m hm0 hO (c0+2) (-3) 1 (by omega) hpc2
      (by rw [hc0]; ring) (prim_c1 _ _)
    exact V2 p hp5 c0 α β γ δ hc02 e hγ
  · obtain ⟨α, β, γ, δ, e, hγ⟩ := lift_amb p hp m hm0 hO c0 (-1) 1 (by omega) hpc
      (by rw [hc0]; ring) (prim_c1 _ _)
    exact V1 p (by omega) c0 α β γ δ hc02 e hγ

theorem m3_gen (P b : ℤ) (hP : 11 ≤ P) (hb1 : -7 < b) (hb2 : b < 7) (_hb0 : b ≠ 0)
    (h7 : ¬ (7:ℤ) ∣ b) (c : ℤ) (hc : b^2 + 3*P^2 = 28*c) (D : ℕ) (hD : (D:ℤ) = 3*P^2) :
    ¬ OneClassPerGenus D := by
  intro hO
  have hc7 : 7 < c := by nlinarith
  have hr : IsReducedPrimitive 7 b c := by
    refine ⟨by norm_num, by omega, by omega, by omega, by omega, gcd_of_prim ?_⟩
    intro n h1 h2 _
    have h1' : n ∣ 7 := by exact_mod_cast h1
    rcases (Nat.prime_seven).eq_one_or_self_of_dvd n h1' with h | h
    · exact h
    · subst h; exact absurd (by exact_mod_cast h2) h7
  have := hO 7 b c hr (by rw [hD]; linarith)
  omega

theorem m3 (p : ℕ) (hp : p.Prime) (h11 : 11 ≤ p) : ¬ OneClassPerGenus (p^2*3) := by
  have h2 : p % 2 = 1 := by
    by_contra h
    rcases hp.eq_one_or_self_of_dvd 2 (by omega) with h' | h' <;> omega
  have h7 : p % 7 ≠ 0 := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 7 (by omega) with h' | h' <;> omega
  have hD : ((p^2*3 : ℕ) : ℤ) = 3*(p:ℤ)^2 := by push_cast; ring
  have hP : (11:ℤ) ≤ p := by exact_mod_cast h11
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (p:ℤ) = 14*k + (p:ℤ) % 14 := ⟨(p:ℤ)/14, by omega⟩
  have hr : (p:ℤ) % 14 = 1 ∨ (p:ℤ) % 14 = 3 ∨ (p:ℤ) % 14 = 5 ∨ (p:ℤ) % 14 = 9 ∨
      (p:ℤ) % 14 = 11 ∨ (p:ℤ) % 14 = 13 := by omega
  rcases hr with hr | hr | hr | hr | hr | hr <;> rw [hr] at hk
  · exact m3_gen p (-5) hP (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (21*k^2 + 3*k + 1) (by rw [hk]; ring) _ hD
  · exact m3_gen p (-1) hP (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (21*k^2 + 9*k + 1) (by rw [hk]; ring) _ hD
  · exact m3_gen p 3 hP (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (21*k^2 + 15*k + 3) (by rw [hk]; ring) _ hD
  · exact m3_gen p (-3) hP (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (21*k^2 + 27*k + 9) (by rw [hk]; ring) _ hD
  · exact m3_gen p 1 hP (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (21*k^2 + 33*k + 13) (by rw [hk]; ring) _ hD
  · exact m3_gen p 5 hP (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (21*k^2 + 39*k + 19) (by rw [hk]; ring) _ hD

end A330165Aux

open OMA.S_oeis_a330165 in
theorem OMA.solution : OMA.R_oeis_a330165_R1.H2 := by
  intro d hd hsq hO
  rw [Nat.squarefree_iff_prime_squarefree] at hsq
  simp only [not_forall, not_not] at hsq
  obtain ⟨p, hp', hpd⟩ := hsq
  have hp : p.Prime := hp'
  obtain ⟨m, rfl⟩ := hpd
  have e : p*p*m = p^2*m := by ring
  rw [e] at hO hd ⊢
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hd
    · exact h
  by_cases h7 : p ≤ 7
  · exact ⟨p, m, hp, h7, rfl, A330165Aux.partB p m hp hm0 hO⟩
  · exfalso
    obtain ⟨k, hk⟩ : ∃ k, p = 2*k+1 := by
      have h2 : p % 2 = 1 := by
        by_contra h
        rcases hp.eq_one_or_self_of_dvd 2 (by omega) with h' | h' <;> omega
      exact ⟨p/2, by omega⟩
    have hx : p^2*m = 4*((k*k+k)*m) + m := by subst hk; ring
    rw [hx] at hd
    generalize (k*k+k)*m = X at hd
    have hm4 : m % 4 = 3 := by omega
    have h9 : p ≠ 9 := by rintro rfl; norm_num at hp
    have h11 : 11 ≤ p := by omega
    rcases (show m = 3 ∨ 7 ≤ m by omega) with h | h
    · subst h; exact A330165Aux.m3 p hp h11 hO
    · exact A330165Aux.partA p m hp (by omega) hm4 h hO

