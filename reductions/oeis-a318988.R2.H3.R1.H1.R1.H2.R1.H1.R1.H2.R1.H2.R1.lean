import OMAReductions.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1

-- Reduction oeis-a318988.R2.H3.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1 of step oeis-a318988.R2.H3.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2
-- Credit: @AvPrince26

namespace OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

open Nat Finset
open OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1
  (even_parts even_pred budget loss strict_loss)
open OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1 (translate)

theorem side_support {F O P U r : ℕ}
    (gap : O*P = F*U+1) (miss : ¬ r ∣ O)
    (low : ∀ q : ℕ, q.Prime → 2 < q → q ∣ F*U → 229 ≤ q) :
    F.Coprime O ∧ O.primeFactors ⊆ (O*P).primeFactors.erase r ∧
      (∀ q ∈ F.primeFactors.erase 2, 229 ≤ q) := by
  have co : (F*U).Coprime (O*P) := by
    rw [gap, Nat.coprime_self_add_right]
    exact Nat.coprime_one_right _
  refine ⟨Nat.Coprime.of_dvd (dvd_mul_right F U) (dvd_mul_right O P) co, ?_, ?_⟩
  · intro q hq
    have pq := Nat.prime_of_mem_primeFactors hq
    have qo := Nat.dvd_of_mem_primeFactors hq
    refine mem_erase.mpr ⟨?_, pq.mem_primeFactors (qo.trans (dvd_mul_right O P)) (by omega)⟩
    intro eq
    exact miss (eq ▸ qo)
  · intro q hq
    obtain ⟨ne, mem⟩ := mem_erase.mp hq
    have pq := Nat.prime_of_mem_primeFactors mem
    have h := pq.two_le
    exact low q pq (by omega) ((Nat.dvd_of_mem_primeFactors mem).trans (dvd_mul_right F U))

theorem side_parts {F O : ℕ} (fp : 0 < F) (fo : 4 ∣ F) (cop : F.Coprime O)
    (eq : F.totient = O.totient) :
    let B := ∏ q ∈ O.primeFactors, q
    let T := ∏ q ∈ O.primeFactors, (q-1)
    let W := F.primeFactors.erase 2
    let u := F / ∏ q ∈ F.primeFactors, q
    (∀ q ∈ W, q.Prime ∧ 2 < q) ∧ F = 2*u*(∏ q ∈ W, q) ∧
    2 ≤ u ∧ 2 ∣ u ∧ u ∣ T ∧ 0 < T ∧ B*(u*(∏ q ∈ W, (q-1))) = T*O := by
  intro B T W u
  let v := O/B
  have pt : 0 < T := Finset.prod_pos fun _ h =>
    Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors h).one_lt
  obtain ⟨hw,ef,et,du,_⟩ := even_parts fp fo
  change F = 2*u*(∏ q ∈ W, q) at ef
  change F.totient = u*(∏ q ∈ W, (q-1)) at et
  have prod : O = v*B := (Nat.div_mul_cancel (Nat.prod_primeFactors_dvd O)).symm
  have cross : u*(∏ q ∈ W, (q-1)) = v*T := by
    rw [← et, eq]
    exact Nat.totient_eq_div_primeFactors_mul O
  have cp : u.Coprime v :=
    Nat.Coprime.of_dvd
      (show u ∣ F from ⟨∏ q ∈ F.primeFactors, q,
        (Nat.div_mul_cancel (Nat.prod_primeFactors_dvd F)).symm⟩)
      (show v ∣ O from ⟨B,prod⟩) cop
  have dv : u ∣ T := cp.dvd_of_dvd_mul_left ⟨∏ q ∈ W, (q-1),cross.symm⟩
  have up : 0 < u := by
    by_contra! h
    have zero : u = 0 := Nat.eq_zero_of_le_zero h
    rw [zero, mul_zero, zero_mul] at ef
    exact fp.ne' ef
  refine ⟨hw,ef,Nat.le_of_dvd up du,du,dv,pt,?_⟩
  rw [cross,prod]
  ac_rfl

theorem scale_two {F u : ℕ} (fp : 0 < F)
    (hu : u = F / ∏ t ∈ F.primeFactors, t)
    (sq : ∀ t : ℕ, t.Prime → 2 < t → ¬ t^2 ∣ F) :
    ∀ t : ℕ, t.Prime → t ∣ u → t = 2 := by
  have eq : u * (∏ t ∈ F.primeFactors, t) = F := by
    rw [hu, Nat.div_mul_cancel (Nat.prod_primeFactors_dvd F)]
  intro t ht dt
  have du : u ∣ F := ⟨∏ p ∈ F.primeFactors, p, eq.symm⟩
  have mem : t ∈ F.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨ht, dt.trans du, fp.ne'⟩
  have dr : t ∣ ∏ p ∈ F.primeFactors, p :=
    ⟨∏ p ∈ F.primeFactors.erase t, p,
      (mul_prod_erase F.primeFactors (fun p => p) mem).symm⟩
  have d2 : t^2 ∣ F := by
    rw [pow_two, ← eq]
    exact mul_dvd_mul dt dr
  have hle := ht.two_le
  have hn : ¬ 2 < t := fun h => sq t ht h d2
  omega

theorem prefix_cost {O u : ℕ} {W : Finset ℕ}
    (hw : ∀ q ∈ W, q.Prime ∧ 2 < q) (du : 2 ∣ u) (odd : ¬ 2 ∣ O)
    (eq : O.totient = u*(∏ q ∈ W, (q-1))) :
    2^(W.card+1) ∣ ∏ q ∈ O.primeFactors, (q-1) := by
  by_contra no
  apply budget (S := O.primeFactors) odd (by intro q hq; exact hq) no
  rw [eq, pow_succ, Nat.mul_comm (2 ^ W.card) 2]
  exact Nat.mul_dvd_mul du (even_pred hw)

theorem peel_pair {W : Finset ℕ} {u : ℕ} (hw : ∀ q ∈ W, 2 < q) (pu : 2 ≤ u)
    (du : 2 ∣ u) (large : 8 ≤ 2*u*(∏ q ∈ W, q)) :
    ∃ (X : Finset ℕ) (g a b : ℕ), X ⊆ W ∧ W.card ≤ X.card+2 ∧
      (g = 2*u ∨ (X = ∅ ∧ (g = u ∨ 2*g = u))) ∧ 1 < a ∧ a ≤ b ∧
      4 ≤ (g * (∏ q ∈ X, q))*a ∧ 2*u*(∏ q ∈ W, q) = (g * (∏ q ∈ X, q))*a*b ∧
      (∏ q ∈ W, (q-1)) = (∏ q ∈ X, (q-1))*(a-1)*(b-1) ∧
      (∀ q ∈ X, q ≤ a) ∧ (∀ q ∈ W, q ∈ X ∨ a ≤ q) := by
  by_cases hn : W.Nonempty
  · obtain ⟨b, hb, hmax⟩ := W.exists_max_image (fun q => q) hn
    have pb := hw b hb
    have cb := Finset.card_erase_add_one hb
    by_cases hn' : (W.erase b).Nonempty
    · obtain ⟨a, ha, hmaxa⟩ := (W.erase b).exists_max_image (fun q => q) hn'
      have pa := hw a (mem_of_mem_erase ha)
      have ca := Finset.card_erase_add_one ha
      have sub : (W.erase b).erase a ⊆ W := by
        intro q hq
        exact mem_of_mem_erase (mem_of_mem_erase hq)
      have pos : 0 < ∏ q ∈ (W.erase b).erase a, q := by
        apply Finset.prod_pos
        intro q hq
        exact Nat.lt_trans (by decide : 0 < 2) (hw q (sub hq))
      refine ⟨(W.erase b).erase a, 2*u, a, b, sub, by omega, Or.inl rfl,
        by omega, hmax a (mem_of_mem_erase ha), ?_, ?_, ?_, ?_, ?_⟩
      · exact Nat.mul_le_mul (Nat.mul_le_mul (show 4 ≤ 2*u by omega)
          (show 1 ≤ ∏ q ∈ (W.erase b).erase a, q from pos)) (show 1 ≤ a by omega)
      · rw [← mul_prod_erase W (fun q => q) hb,
            ← mul_prod_erase (W.erase b) (fun q => q) ha]
        ac_rfl
      · rw [← mul_prod_erase W (fun q => q-1) hb,
            ← mul_prod_erase (W.erase b) (fun q => q-1) ha]
        ac_rfl
      · intro q hq
        exact hmaxa q (mem_of_mem_erase hq)
      · intro q hq
        by_cases eqb : q = b
        · exact Or.inr (eqb.symm ▸ (show a ≤ b from hmax a (mem_of_mem_erase ha)))
        by_cases eqa : q = a
        · exact Or.inr (le_of_eq eqa.symm)
        exact Or.inl (mem_erase.mpr ⟨eqa, mem_erase.mpr ⟨eqb, hq⟩⟩)
    · have he : W.erase b = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn'
      rw [he, card_empty] at cb
      refine ⟨∅, u, 2, b, Finset.empty_subset _, by simp only [card_empty]; omega,
        Or.inr ⟨rfl, Or.inl rfl⟩, by decide, by omega, ?_, ?_, ?_, by simp, ?_⟩
      · rw [prod_empty, Nat.mul_one]
        omega
      · rw [← mul_prod_erase W (fun q => q) hb, he, prod_empty]
        ac_rfl
      · rw [← mul_prod_erase W (fun q => q-1) hb, he]
        simp
      · intro q hq
        exact Or.inr (Nat.le_of_lt (hw q hq))
  · have he : W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    subst W
    rw [prod_empty, Nat.mul_one] at large
    refine ⟨∅, u/2, 2, 2, Finset.empty_subset _, by simp,
      Or.inr ⟨rfl, Or.inr (by omega)⟩, by decide, le_rfl, ?_, ?_, ?_, by simp, by simp⟩
    · rw [prod_empty, Nat.mul_one]
      omega
    · simp only [prod_empty, Nat.mul_one]
      omega
    · simp

theorem pair_bounds {A B T a b l h : ℕ} (ht : 0 < T) (ha : 1 < a)
    (ab : a ≤ b) (la : l < A*a)
    (eq : B * (a-1) * (b-1) + T*l = T * (A*a*b + h)) :
    T*A < B ∧ B < (B-T*A)*a ∧ B < (B-T*A)*b := by
  have gap : T*A*a + B < B*a := by
    by_contra! bad
    have bound : B*(a-1) ≤ T*A*a := by
      rw [Nat.mul_sub, Nat.mul_one]
      omega
    have weak := Nat.mul_le_mul_right (b-1) bound
    have strict := Nat.mul_lt_mul_of_pos_left la ht
    have restore : T*A*a*(b-1) + T*(A*a) = T*(A*a*b) := by
      rw [← Nat.mul_assoc T A a, ← Nat.mul_succ, show (b-1).succ = b by omega]
      ac_rfl
    nlinarith only [eq, weak, strict, restore, Nat.zero_le (T*h)]
  have left : B < (B-T*A)*a := by
    rw [Nat.sub_mul]
    omega
  have pos : T*A < B := by
    by_contra! bad
    rw [Nat.sub_eq_zero_of_le bad, Nat.zero_mul] at left
    omega
  exact ⟨pos, left, left.trans_le (Nat.mul_le_mul_left _ ab)⟩

theorem pair_product {A B T a b l h : ℕ} (ha : 1 < a) (ab : a ≤ b)
    (eq : B * (a-1) * (b-1) + T*l = T * (A*a*b + h)) (lt : T*A < B)
    (pa : B < (B-T*A)*a) (pb : B < (B-T*A)*b) :
    let D := B-T*A
    (D*a-B)*(D*b-B) + D*T*l = (T*A)*B + D*T*h := by
  let D := B-T*A
  let x := D*a-B
  let y := D*b-B
  change x*y + D*T*l = (T*A)*B + D*T*h
  have hd : D + T*A = B := Nat.sub_add_cancel lt.le
  have hx : x + B = D*a := Nat.sub_add_cancel pa.le
  have hy : y + B = D*b := Nat.sub_add_cancel pb.le
  have prev : (a-1)*(b-1) + a + b = a*b + 1 := by
    have ea := Nat.sub_add_cancel ha.le
    have eb := Nat.sub_add_cancel (ha.le.trans ab)
    calc
      _ = (a-1)*(b-1) + (a-1+1) + (b-1+1) := by rw [ea, eb]
      _ = (a-1+1)*(b-1+1) + 1 := by ring
      _ = _ := by rw [ea, eb]
  have cross : x*y + B*(D*a) + B*(D*b) = (D*a)*(D*b) + B*B := by
    rw [← hx, ← hy]
    ring
  have e₁ := congrArg (fun t : ℕ => D*t) eq
  have e₂ := congrArg (fun t : ℕ => D*B*t) prev
  have e₃ := congrArg (fun t : ℕ => D*a*b*t) hd
  have e₄ := congrArg (fun t : ℕ => B*t) hd
  linarith only [cross, e₁, e₂, e₃, e₄]

theorem prefix_gap {L R G H m z u : ℕ} (pu : 2 ≤ u)
    (pr : 0 < R) (pz : 0 < z) (zh : z ≤ H) (lt : G < H)
    (cost : z*H ≤ z*G+m*H)
    (low : 2*u*(R*H) ≤ 2*u*(L*G)+3*R)
    (high : 2*u*(L*G) ≤ 2*u*(R*H)+3*R) :
    R < L ∧ (L-R)*z < (m+1)*L := by
  have step : 3*R < 2*u*R :=
    Nat.mul_lt_mul_of_pos_right (by omega) pr
  have large : R < L := by
    by_contra! h
    nlinarith only [step, low, Nat.mul_le_mul_left (2*u*G) h,
      Nat.mul_le_mul_left (2*u*R) (show G+1 ≤ H from lt)]
  have up : L*G < R*H+R := by
    by_contra! h
    nlinarith only [high, step, Nat.mul_le_mul_left (2*u) h]
  refine ⟨large, ?_⟩
  have split : (L-R)*z*H + R*z*H = L*z*H := by
    rw [← Nat.add_mul, ← Nat.add_mul, Nat.sub_add_cancel large.le]
  by_contra! bad
  nlinarith only [Nat.mul_lt_mul_of_pos_left up pz, Nat.mul_le_mul_left L cost,
    Nat.mul_le_mul zh large.le, Nat.mul_le_mul_right H bad, split]

-- Apply the loss estimate to the actual tail, keeping its gap in the denominator.
lemma prefix_search {W X : Finset ℕ} {u B V O a : ℕ}
    (hw : ∀ p ∈ W, 2 < p)
    (pu : 2 ≤ u) (pv : 0 < V)
    (eq : B*(u*(∏ p ∈ W, (p-1))) = V*O)
    (lo : 2*u*(∏ p ∈ W, p) ≤ O+3) (hi : O ≤ 2*u*(∏ p ∈ W, p)+3)
    (sub : X ⊆ W) (size : W.card ≤ X.card+2)
    (cut : ∀ q ∈ X, q ≤ a) (outside : ∀ q ∈ W, q ∈ X ∨ a ≤ q) :
    ∀ Y : Finset ℕ, Y ⊆ X → Y.card < X.card →
      let L := B * (∏ q ∈ Y, (q-1))
      let R := 2*V*(∏ q ∈ Y, q)
      R < L ∧ ∃ z ∈ X \ Y, (∀ t ∈ X \ Y, z ≤ t) ∧ (L-R)*z < (X.card+3-Y.card)*L := by
  intro Y hy lt
  have within : Y ⊆ W := Finset.Subset.trans hy sub
  let S := W \ Y
  have ne' : (X \ Y).Nonempty := by
    apply card_pos.mp
    rw [card_sdiff_of_subset hy]
    omega
  let z := (X \ Y).min' ne'
  have zx : z ∈ X \ Y := min'_mem _ ne'
  have hz : z ∈ S := mem_sdiff.mpr ⟨sub (mem_sdiff.mp zx).1,(mem_sdiff.mp zx).2⟩
  have ne : S.Nonempty := ⟨z,hz⟩
  have lower : ∀ q ∈ S, z ≤ q := by
    intro q hq
    obtain ⟨qw,nq⟩ := mem_sdiff.mp hq
    rcases outside q qw with v|v
    · exact min'_le _ _ (mem_sdiff.mpr ⟨v,nq⟩)
    · exact (cut z (mem_sdiff.mp zx).1).trans v
  have pz : 0 < z := lt_trans (by decide) (hw z (mem_sdiff.mp hz).1)
  have ps : ∀ p ∈ S, 0 < p :=
    fun p h => lt_trans (by decide) (hw p (mem_sdiff.mp h).1)
  let A := ∏ p ∈ Y, p
  let T := ∏ p ∈ Y, (p-1)
  let H := ∏ p ∈ S, p
  let G := ∏ p ∈ S, (p-1)
  have pos : 0 < A := Finset.prod_pos fun p h => lt_trans (by decide) (hw p (within h))
  have ge : V ≤ V*A := by simpa using Nat.mul_le_mul_left V (show 1 ≤ A from pos)
  have dl : z ≤ H := Nat.le_of_dvd (Finset.prod_pos ps)
    (Finset.dvd_prod_of_mem (fun p => p) hz)
  have e : B*(u*(G*T)) = V*O := by
    rw [← Finset.prod_sdiff within] at eq
    exact eq
  have e' : 2*u*(H*A) ≤ O+3 := by rw [← Finset.prod_sdiff within] at lo; exact lo
  have e'' : O ≤ 2*u*(H*A)+3 := by rw [← Finset.prod_sdiff within] at hi; exact hi
  have s : 2*u*(2*V*A*H) ≤ 2*u*(B*T*G)+3*(2*V*A) := by
    nlinarith only [ge,e,Nat.mul_le_mul_left V e']
  have t : 2*u*(B*T*G) ≤ 2*u*(2*V*A*H)+3*(2*V*A) := by
    nlinarith only [ge,e,Nat.mul_le_mul_left V e'']
  obtain ⟨lt',upper⟩ := prefix_gap pu (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) pv) pos)
    pz dl (strict_loss ps ne) (loss pz lower) s t
  have n : S.card+1 ≤ X.card+3-Y.card := by
    unfold S
    rw [card_sdiff_of_subset within]
    omega
  exact ⟨lt',z,zx,(fun q h => min'_le _ q h),upper.trans_le (Nat.mul_le_mul_right _ n)⟩

-- Search only the small divisors of N. Each one fixes both missing factors.
lemma decode {A M V a b l h : ℕ} (ht : 0 < V) (ha : 1 < a) (ab : a ≤ b)
    (la : l < A*a) (eq : M * (a-1) * (b-1) + V*l = V * (A*a*b + h)) :
    let D := M-V*A
    let N := V*A*M + D*V*h - D*V*l
    0 < D ∧ 0 < N ∧
    ∃ z : ℕ, 0 < z ∧ z ∣ N ∧ z*z ≤ N ∧ D ∣ z+M ∧ D ∣ N/z+M ∧
      (z+M)/D = a ∧ (N/z+M)/D = b := by
  obtain ⟨lt,pa,pb⟩ := pair_bounds ht ha ab la eq
  have prod := pair_product ha ab eq lt pa pb
  intro D N
  let z := D*a-M
  let w := D*b-M
  have pz : 0 < z := Nat.sub_pos_of_lt pa
  have pw : 0 < w := Nat.sub_pos_of_lt pb
  have pd : 0 < D := Nat.sub_pos_of_lt lt
  have idn : N = z*w := by
    change z*w + D*V*l = V*A*M + D*V*h at prod
    unfold N
    rw [← prod,Nat.add_sub_cancel]
  have div : N/z = w := by rw [idn,Nat.mul_div_cancel_left _ pz]
  have zz : z ≤ w := Nat.sub_le_sub_right (Nat.mul_le_mul_left D ab) M
  refine ⟨pd, idn.symm ▸ Nat.mul_pos pz pw, z,pz,⟨w,idn⟩, ?_, ?_⟩
  · rw [idn]
    exact Nat.mul_le_mul_left _ zz
  · have az : z+M = D*a := Nat.sub_add_cancel pa.le
    have bw : w+M = D*b := Nat.sub_add_cancel pb.le
    rw [div,az,bw,Nat.mul_div_cancel_left _ pd,Nat.mul_div_cancel_left _ pd]
    exact ⟨dvd_mul_right _ _,dvd_mul_right _ _,rfl,rfl⟩

set_option maxHeartbeats 850000 in
theorem reconstruct {F O P U r l h : ℕ} (fp : 8 ≤ F) (fo : 4 ∣ F)
    (odd : ¬ 2 ∣ O) (gap : O*P = F*U+1) (miss : ¬ r ∣ O)
    (low : ∀ q : ℕ, q.Prime → 2 < q → q ∣ F*U → 229 ≤ q)
    (sq : ∀ q : ℕ, q.Prime → 2 < q → ¬ q^2 ∣ F)
    (eq : F.totient = O.totient) (near : O+l = F+h) (ll : l ≤ 3) (hh : h ≤ 3) :
    let C := O.primeFactors
    C ⊆ (O*P).primeFactors.erase r ∧
    let B := ∏ t ∈ C, t
    let V := ∏ t ∈ C, (t-1)
    ∃ (u : ℕ) (X : Finset ℕ) (g : ℕ),
      2 ≤ u ∧ 2 ∣ u ∧ u ∣ V ∧ (∀ t : ℕ, t.Prime → t ∣ u → t = 2) ∧
      (∀ q ∈ X, q.Prime ∧ 229 ≤ q) ∧ 2^(X.card+1) ∣ V ∧
      (∀ Y : Finset ℕ, Y ⊆ X → Y.card < X.card →
      let L := B * (∏ q ∈ Y, (q-1))
      let R := 2*V*(∏ q ∈ Y, q)
      R < L ∧ ∃ z ∈ X \ Y, (∀ t ∈ X \ Y, z ≤ t) ∧ (L-R)*z < (X.card+3-Y.card)*L) ∧
      (g = 2*u ∨ (X = ∅ ∧ (g = u ∨ 2*g = u))) ∧
      let A := g * (∏ t ∈ X, t)
      let M := B * (u * (∏ t ∈ X, (t-1)))
      let G := M-V*A
      let N := V*A*M + G*V*h - G*V*l
      0 < G ∧ 0 < N ∧
      ∃ z : ℕ, 0 < z ∧ z ∣ N ∧ z*z ≤ N ∧ G ∣ z+M ∧ G ∣ N/z+M ∧
        let a := (z+M)/G
        let b := (N/z+M)/G
        1 < a ∧ a ≤ b ∧ (∀ q ∈ X, q ≤ a) ∧ F = A*a*b := by
  intro C
  have pos : 0 < F := by omega
  obtain ⟨co,sub,lower⟩ := side_support gap miss low
  refine ⟨sub,?_⟩
  intro B V
  let W := F.primeFactors.erase 2
  let u := F / ∏ t ∈ F.primeFactors, t
  obtain ⟨hw,ef,pu,du,div,pv,prod⟩ := side_parts pos fo co eq
  change F = 2*u*(∏ t ∈ W, t) at ef
  have many := prefix_cost hw du odd (eq.symm.trans (even_parts pos fo).2.2.1)
  have small : ∀ q ∈ W, 2 < q := fun q hq => (hw q hq).2
  obtain ⟨X,g,a,b,subX,size,scale,ha,ab,tall,factors,preds,cut,out⟩ :=
    peel_pair small pu du (fp.trans_eq ef)
  have cost : 2^(X.card+1) ∣ V :=
    dvd_trans (pow_dvd_pow 2 (Nat.succ_le_succ (card_le_card subX))) many
  have lo : 2*u*(∏ t ∈ W, t) ≤ O+3 := by omega
  have hi : O ≤ 2*u*(∏ t ∈ W, t)+3 := by omega
  have pref := prefix_search small pu pv prod lo hi subX size cut out
  refine ⟨u,X,g,pu,du,div,scale_two pos rfl sq,
    (fun q hq => ⟨(hw q (subX hq)).1,lower q (subX hq)⟩),cost,pref,scale,?_⟩
  intro A M G N
  have value : F = A*a*b := ef.trans factors
  have mul : M * (a-1) * (b-1) + V*l = V * (A*a*b + h) := by
    have e : B*(u*(∏ t ∈ W, (t-1))) = V*O := prod
    rw [preds] at e
    rw [← value,← near,Nat.mul_add,← e]
    unfold M
    ac_rfl
  obtain ⟨pd,pn,z,pz,dz,sz,da,db,av,bv⟩ :=
    decode pv ha ab (Nat.lt_of_le_of_lt ll (show 3 < A*a from tall)) mul
  refine ⟨pd,pn,z,pz,dz,sz,da,db,?_⟩
  dsimp only
  change (z+M)/G = a at av
  change (N/z+M)/G = b at bv
  rw [av,bv]
  exact ⟨ha,ab,cut,value⟩

-- Reconstruct E from the support of Z, then test the other side.
def H1 : Prop :=
  ∀ S : Finset ℕ,
  (∃ a b t : ℕ,(a,b,t) ∈ ({(67,79,89),(67,83,83),(67,83,89),
    (71,79,89),(71,83,83),(71,83,89),(71,83,97),(71,83,101),
    (73,79,89),(73,79,97),(73,83,83),(73,83,89),(73,83,97),(73,83,101),(73,83,103),
    (79,83,79),(79,83,83),(79,83,89),(79,83,97),(79,83,101),(79,83,103),
    (79,83,107),(79,83,109),(79,83,113)} : Finset (ℕ × ℕ × ℕ)) ∧
    S = insert t (({3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83} : Finset ℕ) \ {a,b})) →
  ∀ C : Finset ℕ, C ⊆ S →
  let B := ∏ t ∈ C, t
  let V := ∏ t ∈ C, (t-1)
  ∀ (u : ℕ) (X : Finset ℕ) (g : ℕ),
    2≤u → 2∣u → u∣V → (∀ t : ℕ, t.Prime → t∣u → t=2) →
    (∀ q ∈ X, q.Prime ∧ 229≤q) → 2^(X.card+1)∣V →
    (∀ Y : Finset ℕ, Y ⊆ X → Y.card < X.card →
      let L := B*(∏ q ∈ Y, (q-1))
      let R := 2*V*(∏ q ∈ Y, q)
      R<L ∧ ∃ z ∈ X \ Y, (∀ t ∈ X \ Y, z≤t) ∧ (L-R)*z < (X.card+3-Y.card)*L) →
    (g=2*u ∨ (X=∅ ∧ (g=u ∨ 2*g=u))) →
  ∀ l h : ℕ, (l=0 ∧ h=1 ∨ l=1 ∧ h=0) →
    let A := g*(∏ t ∈ X, t)
    let M := B*(u*(∏ t ∈ X, (t-1)))
    let G := M-V*A
    let N := V*A*M + G*V*h - G*V*l
    0<G → 0<N →
    ∀ z : ℕ, 0<z → z∣N → z*z≤N → G∣z+M → G∣N/z+M →
      let a := (z+M)/G
      let b := (N/z+M)/G
      1<a → a≤b → (∀ q ∈ X, q≤a) →
      let E := A*a*b
      let k := if l=0 then 3*E else 3*E-4
  ∀ i : ℕ, i=2^37 → ∀ Z J D r : ℕ, C=Z.primeFactors → Z+l=E+h →
    ¬ r∣Z → (∀ p : ℕ, p.Prime → 2<p → ¬ p^2∣E) →
    1268393623316648≤k → k+4≤(2^186)^i → k%4=0 →
    ((3*E=k ∧ D=k+4 ∧ 3*Z=k+3 ∧ J=k+1) ∨
     (3*E=k+4 ∧ D=k ∧ 3*Z=k+1 ∧ J=k+3)) →
    E.totient=Z.totient → D.totient=J.totient →
    let x := E*D
    let y := Z*J
    3∣y → y.primeFactors.card=22 → r ∈ y.primeFactors →
    (∀ q ∈ y.primeFactors, q≤r) → 1109≤r →
    S=y.primeFactors.erase r →
    (∀ q : ℕ, q.Prime → 2<q → q∣x → 229≤q) →
    ∀ p : ℕ, p.Prime → 2<p → p^2∣x → 2*p∣r-1 → False

-- Reconstruct D from the support of J, then test the other side.
def H2 : Prop :=
  ∀ S : Finset ℕ,
  (∃ a b t : ℕ,(a,b,t) ∈ ({(67,79,89),(67,83,83),(67,83,89),
    (71,79,89),(71,83,83),(71,83,89),(71,83,97),(71,83,101),
    (73,79,89),(73,79,97),(73,83,83),(73,83,89),(73,83,97),(73,83,101),(73,83,103),
    (79,83,79),(79,83,83),(79,83,89),(79,83,97),(79,83,101),(79,83,103),
    (79,83,107),(79,83,109),(79,83,113)} : Finset (ℕ × ℕ × ℕ)) ∧
    S = insert t (({3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83} : Finset ℕ) \ {a,b})) →
  ∀ C : Finset ℕ, C ⊆ S →
  let B := ∏ t ∈ C, t
  let V := ∏ t ∈ C, (t-1)
  ∀ (u : ℕ) (X : Finset ℕ) (g : ℕ),
    2≤u → 2∣u → u∣V → (∀ t : ℕ, t.Prime → t∣u → t=2) →
    (∀ q ∈ X, q.Prime ∧ 229≤q) → 2^(X.card+1)∣V →
    (∀ Y : Finset ℕ, Y ⊆ X → Y.card < X.card →
      let L := B*(∏ q ∈ Y, (q-1))
      let R := 2*V*(∏ q ∈ Y, q)
      R<L ∧ ∃ z ∈ X \ Y, (∀ t ∈ X \ Y, z≤t) ∧ (L-R)*z < (X.card+3-Y.card)*L) →
    (g=2*u ∨ (X=∅ ∧ (g=u ∨ 2*g=u))) →
  ∀ l h : ℕ, (l=0 ∧ h=3 ∨ l=3 ∧ h=0) →
    let A := g*(∏ t ∈ X, t)
    let M := B*(u*(∏ t ∈ X, (t-1)))
    let G := M-V*A
    let N := V*A*M + G*V*h - G*V*l
    0<G → 0<N →
    ∀ z : ℕ, 0<z → z∣N → z*z≤N → G∣z+M → G∣N/z+M →
      let a := (z+M)/G
      let b := (N/z+M)/G
      1<a → a≤b → (∀ q ∈ X, q≤a) →
      let D := A*a*b
      let k := if l=0 then D else D-4
  ∀ i : ℕ, i=2^37 → ∀ Z J E r : ℕ, C=J.primeFactors → J+l=D+h →
    ¬ r∣J → (∀ p : ℕ, p.Prime → 2<p → ¬ p^2∣D) →
    1268393623316648≤k → k+4≤(2^186)^i → k%4=0 →
    ((3*E=k ∧ D=k+4 ∧ 3*Z=k+3 ∧ J=k+1) ∨
     (3*E=k+4 ∧ D=k ∧ 3*Z=k+1 ∧ J=k+3)) →
    E.totient=Z.totient → D.totient=J.totient →
    let x := E*D
    let y := Z*J
    3∣y → y.primeFactors.card=22 → r ∈ y.primeFactors →
    (∀ q ∈ y.primeFactors, q≤r) → 1109≤r →
    S=y.primeFactors.erase r →
    (∀ q : ℕ, q.Prime → 2<q → q∣x → 229≤q) →
    ∀ p : ℕ, p.Prime → 2<p → p^2∣x → 2*p∣r-1 → False

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
theorem main : H1 → H2 → OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro one two i hi k Z J E D r big lim div layout et dt
  dsimp only
  intro three hc hr top _ away _ listed p pp hp sq twice rr low _ _
  obtain ⟨_,_,gap,_,_⟩ := translate big div layout et dt
  rcases away with ⟨miss,free⟩|⟨miss,free⟩
  · have cases : ∃ l h : ℕ, (l = 0 ∧ h = 1 ∨ l = 1 ∧ h = 0) ∧
        Z+l = E+h ∧ k = (if l = 0 then 3*E else 3*E-4) := by
      rcases layout with lay|lay
      · exact ⟨0,1,Or.inl ⟨rfl,rfl⟩,by omega,by simp; omega⟩
      · exact ⟨1,0,Or.inr ⟨rfl,rfl⟩,by omega,by simp; omega⟩
    obtain ⟨l,h,sign,near,kval⟩ := cases
    have pe : 8 ≤ E := by rcases layout with lay|lay <;> omega
    have fe : 4 ∣ E := by rcases layout with lay|lay <;> omega
    have odd : ¬ 2 ∣ Z := by rcases layout with lay|lay <;> omega
    obtain ⟨sub,u,X,g,pu,du,dv,only2,hx,cost,pr,scale,pd,pn,z,pz,dz,zz,da,db,a,ab,cut,value⟩ :=
      reconstruct pe fe odd gap miss low free et near (by omega) (by omega)
    have last := one _ listed _ sub u X g pu du dv only2 hx cost pr scale
      l h sign pd pn z pz dz zz da db a ab cut
    dsimp only at last
    rw [← value,← kval] at last
    exact last i hi Z J D r rfl near miss free big lim div layout et dt
      three hc hr top rr rfl low p pp hp sq twice
  · have cases : ∃ l h : ℕ, (l = 0 ∧ h = 3 ∨ l = 3 ∧ h = 0) ∧
        J+l = D+h ∧ k = (if l = 0 then D else D-4) := by
      rcases layout with lay|lay
      · exact ⟨3,0,Or.inr ⟨rfl,rfl⟩,by omega,by simp; omega⟩
      · exact ⟨0,3,Or.inl ⟨rfl,rfl⟩,by omega,by simp; omega⟩
    obtain ⟨l,h,sign,near,kval⟩ := cases
    have pe : 8 ≤ D := by rcases layout with lay|lay <;> omega
    have fe : 4 ∣ D := by rcases layout with lay|lay <;> omega
    have odd : ¬ 2 ∣ J := by rcases layout with lay|lay <;> omega
    have gap' : J*Z = D*E+1 := by rw [Nat.mul_comm J Z, Nat.mul_comm D E,gap]
    have low' : ∀ q : ℕ, q.Prime → 2 < q → q ∣ D*E → 229 ≤ q := by
      rw [Nat.mul_comm D E]
      exact low
    obtain ⟨sub,u,X,g,pu,du,dv,only2,hx,cost,pr,scale,pd,pn,z,pz,dz,zz,da,db,a,ab,cut,value⟩ :=
      reconstruct pe fe odd gap' miss low' free dt near (by omega) (by omega)
    rw [Nat.mul_comm J Z] at sub
    have last := two _ listed _ sub u X g pu du dv only2 hx cost pr scale
      l h sign pd pn z pz dz zz da db a ab cut
    dsimp only at last
    rw [← value,← kval] at last
    exact last i hi Z J E r rfl near miss free big lim div layout et dt
      three hc hr top rr rfl low p pp hp sq twice

end OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
