import OMAReductions.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib.Data.Nat.Factorization.Basic

-- Reduction oeis-a318988.R2.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2.R1 of step oeis-a318988.R2.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2
-- Credit: @AvPrince26

namespace OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

open Nat Finset
open OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1
  (even_parts even_pred loss strict_loss)
open OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1 (translate)

-- The single-side factorization and prefix loss bounds adapt our work in
-- https://github.com/lefttosolve2/open-math-agents/pull/382491
-- Here the full even side has no repeated odd prime.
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

theorem peel_last {W : Finset ℕ} (hw : ∀ q ∈ W, q.Prime ∧ 229 ≤ q)
    (ne : W.Nonempty) :
    ∃ (X : Finset ℕ) (b : ℕ), X ⊆ W ∧ W.card = X.card+1 ∧
      b.Prime ∧ 229 ≤ b ∧ (∀ q ∈ X, q < b) ∧ (∀ q ∈ W, q ∈ X ∨ b ≤ q) ∧
      (∏ q ∈ W, q) = (∏ q ∈ X, q)*b ∧
      (∏ q ∈ W, (q-1)) = (∏ q ∈ X, (q-1))*(b-1) := by
  obtain ⟨b,hb,hmax⟩ := W.exists_max_image (fun q => q) ne
  obtain ⟨prime,lower⟩ := hw b hb
  have sub : W.erase b ⊆ W := by
    intro q hq
    exact mem_of_mem_erase hq
  refine ⟨W.erase b,b,sub,(Finset.card_erase_add_one hb).symm,prime,lower,?_,?_,?_,?_⟩
  · intro q hq
    exact lt_of_le_of_ne (hmax q (sub hq)) (mem_erase.mp hq).1
  · intro q hq
    by_cases eqb : q = b
    · exact Or.inr (le_of_eq eqb.symm)
    · exact Or.inl (mem_erase.mpr ⟨eqb,hq⟩)
  · rw [← mul_prod_erase W (fun q => q) hb]
    exact Nat.mul_comm _ _
  · rw [← mul_prod_erase W (fun q => q-1) hb]
    exact Nat.mul_comm _ _

theorem coprime_budget {O d : ℕ} (po : 0 < O) (hd : d ∣ O.totient)
    (hc : Nat.Coprime d (∏ q ∈ O.primeFactors, q)) :
    d ∣ ∏ q ∈ O.primeFactors, (q-1) := by
  have co : Nat.Coprime d O := by
    apply Nat.coprime_of_dvd
    intro q hq qd qo
    have mem := hq.mem_primeFactors qo po.ne'
    have dr : q ∣ ∏ t ∈ O.primeFactors, t := Finset.dvd_prod_of_mem (fun t => t) mem
    exact hq.not_dvd_one (by rw [← hc.gcd_eq_one]; exact Nat.dvd_gcd qd dr)
  have dv : O / (∏ q ∈ O.primeFactors, q) ∣ O :=
    ⟨∏ q ∈ O.primeFactors, q, (Nat.div_mul_cancel (Nat.prod_primeFactors_dvd O)).symm⟩
  rw [Nat.totient_eq_div_primeFactors_mul O] at hd
  exact (Nat.Coprime.of_dvd (dvd_refl d) dv co).dvd_of_dvd_mul_left hd

theorem full_cost {W : Finset ℕ} {u O : ℕ}
    (hw : ∀ q ∈ W, q.Prime ∧ 2 < q)
    (pu : ∀ q : ℕ, q.Prime → q ∣ u → q = 2)
    (po : 0 < O) (ho : ¬ 2 ∣ O)
    (eq : O.totient = u*(∏ q ∈ W, (q-1))) :
    u*2^W.card ∣ ∏ q ∈ O.primeFactors, (q-1) := by
  apply coprime_budget po
  · rw [eq]
    exact Nat.mul_dvd_mul_left u (even_pred hw)
  · apply Nat.coprime_of_dvd
    intro q hq hqd hqrad
    have qO : q ∣ O := hqrad.trans (Nat.prod_primeFactors_dvd O)
    have qt : q = 2 := by
      rcases hq.dvd_mul.mp hqd with hu | hp
      · exact pu q hq hu
      · exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hp)
    rw [qt] at qO
    exact ho qO

theorem short_odd {O : ℕ} (po : 0 < O) (ho : ¬ 2 ∣ O)
    (bound : ∀ q ∈ O.primeFactors, q ≤ 239)
    (pure : ∀ q : ℕ, q.Prime → q ∣ O.totient → q = 2) : O ≤ 255 := by
  let R := ∏ t ∈ O.primeFactors, t
  have eq : O / R * R = O := Nat.div_mul_cancel (Nat.prod_primeFactors_dvd O)
  have red : O / R = 1 := by
    by_contra h
    obtain ⟨q, hq, dq⟩ := Nat.exists_prime_and_dvd h
    have dt : O / R ∣ O.totient := by
      rw [Nat.totient_eq_div_primeFactors_mul O]
      exact dvd_mul_right _ _
    have qt := pure q hq (dq.trans dt)
    exact ho (qt ▸ dq.trans (show O / R ∣ O from ⟨R, eq.symm⟩))
  have support : O.primeFactors ⊆ ({3,5,17} : Finset ℕ) := by
    intro q hq
    have prime := Nat.prime_of_mem_primeFactors hq
    have pred : q-1 ∣ O.totient := by
      rw [Nat.totient_eq_div_primeFactors_mul O]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun t : ℕ => t-1) hq) _
    let k := (q-1).primeFactorsList.length
    have power : q-1 = 2^k :=
      Nat.eq_prime_pow_of_unique_prime_dvd (Nat.sub_pos_of_lt prime.one_lt).ne'
        (fun {t} ht dv => pure t ht (dv.trans pred))
    have small := bound q hq
    have hk : k < 8 := by
      by_contra! h
      have high : (2 : ℕ)^8 ≤ 2^k := Nat.pow_le_pow_right (by decide) h
      change 256 ≤ 2^k at high
      omega
    have table : ∀ i : Fin 8,
        let n : ℕ := 2^i.val+1
        2 ∣ n ∨ 3 ∣ n ∨ 5 ∣ n ∨ 17 ∣ n := by decide
    have cases : 2 ∣ q ∨ 3 ∣ q ∨ 5 ∣ q ∨ 17 ∣ q := by
      rw [show q = 2^k+1 from (Nat.sub_add_cancel prime.one_lt.le).symm.trans
        (congrArg (fun n : ℕ => n+1) power)]
      exact table ⟨k, hk⟩
    have no : ¬ 2 ∣ q := fun d => ho (d.trans (Nat.dvd_of_mem_primeFactors hq))
    have rest := cases.resolve_left no
    simp only [Nat.dvd_prime prime] at rest
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have dv := Finset.prod_dvd_prod_of_subset _ _ (fun t : ℕ => t) support
  have small : (∏ t ∈ ({3,5,17} : Finset ℕ), t) = 255 := by simp
  rw [small] at dv
  rw [red, one_mul] at eq
  exact Nat.le_of_dvd (by decide) (eq ▸ (show R ∣ 255 from dv))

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
lemma prefix_upper {W X : Finset ℕ} {u B V O a : ℕ}
    (hw : ∀ p ∈ W, 2 < p)
    (pu : 2 ≤ u) (pv : 0 < V)
    (eq : B*(u*(∏ p ∈ W, (p-1))) = V*O)
    (lo : 2*u*(∏ p ∈ W, p) ≤ O+3) (hi : O ≤ 2*u*(∏ p ∈ W, p)+3)
    (sub : X ⊆ W) (size : W.card ≤ X.card+1)
    (cut : ∀ q ∈ X, q ≤ a) (outside : ∀ q ∈ W, q ∈ X ∨ a ≤ q) :
    ∀ Y : Finset ℕ, Y ⊆ X → Y.card < X.card →
      let L := B * (∏ q ∈ Y, (q-1))
      let R := 2*V*(∏ q ∈ Y, q)
      R < L ∧ ∃ z ∈ X \ Y, (∀ t ∈ X \ Y, z ≤ t) ∧ (L-R)*z < (X.card+2-Y.card)*L := by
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
  have n : S.card+1 ≤ X.card+2-Y.card := by
    unfold S
    rw [card_sdiff_of_subset within]
    omega
  exact ⟨lt',z,zx,(fun q h => min'_le _ q h),upper.trans_le (Nat.mul_le_mul_right _ n)⟩

-- Applying the gap estimate again after adjoining z gives the strict lower endpoint.
theorem prefix_search {W X : Finset ℕ} {u B V O a : ℕ}
    (hw : ∀ p ∈ W, 2 < p)
    (pu : 2 ≤ u) (pv : 0 < V)
    (eq : B*(u*(∏ p ∈ W, (p-1))) = V*O)
    (lo : 2*u*(∏ p ∈ W, p) ≤ O+3) (hi : O ≤ 2*u*(∏ p ∈ W, p)+3)
    (sub : X ⊆ W) (size : W.card = X.card+1)
    (cut : ∀ q ∈ X, q < a) (outside : ∀ q ∈ W, q ∈ X ∨ a ≤ q) :
    ∀ Y : Finset ℕ, Y ⊆ X → Y.card < X.card →
      let L := B * (∏ q ∈ Y, (q-1))
      let R := 2*V*(∏ q ∈ Y, q)
      R < L ∧ ∃ z ∈ X \ Y, (∀ t ∈ X \ Y, z ≤ t) ∧
        L < (L-R)*z ∧ (L-R)*z < (X.card+2-Y.card)*L := by
  intro Y hy lt L R
  obtain ⟨le,z,hz,mz,upper⟩ :=
    prefix_upper hw pu pv eq lo hi sub size.le (fun q h => (cut q h).le) outside Y hy lt
  refine ⟨le,z,hz,mz,?_,upper⟩
  have within : insert z Y ⊆ W := Finset.insert_subset (sub (mem_sdiff.mp hz).1)
    (Finset.Subset.trans hy sub)
  have nz := (mem_sdiff.mp hz).2
  have sm : (insert z Y).card < W.card := by rw [card_insert_of_notMem nz]; omega
  have hb : ∀ q ∈ W, q ≤ W.max' ⟨z,sub (mem_sdiff.mp hz).1⟩ :=
    fun q h => Finset.le_max' _ q h
  have next := (prefix_upper hw pu pv eq lo hi (Finset.Subset.refl W) (by omega)
    hb (fun _ h => Or.inl h) (insert z Y) within sm).1
  rw [prod_insert nz,prod_insert nz] at next
  have more : R*z < L*(z-1) := by
    unfold R L
    rw [Nat.mul_assoc, Nat.mul_assoc B, Nat.mul_comm _ z, Nat.mul_comm _ (z-1)]
    exact next
  rw [Nat.mul_sub, Nat.mul_one] at more
  rw [Nat.sub_mul]
  omega

theorem recover_last {A M V b l h : ℕ} (ht : 0 < V) (hb : 1 < b) (la : l < A)
    (eq : M * (b-1) + V*l = V * (A*b + h)) :
    let G := M-V*A
    let N := M+V*h-V*l
    V*A < M ∧ G ∣ N ∧ N/G = b := by
  intro G N
  have split (t : ℕ) : t*(b-1) + t = t*b := by
    calc
      _ = t*(b-1+1) := (Nat.mul_succ t (b-1)).symm
      _ = t*b := by rw [Nat.sub_add_cancel hb.le]
  have left := split M
  have right := split (V*A)
  have vl : V*l < V*A := Nat.mul_lt_mul_of_pos_left la ht
  rw [Nat.mul_add, ← Nat.mul_assoc] at eq
  have lt : V*A < M := by
    apply lt_of_not_ge
    intro le
    have bound := Nat.mul_le_mul_right (b-1) le
    omega
  have val : G*b = N := by
    unfold G N
    rw [Nat.sub_mul]
    omega
  have pos : 0 < G := Nat.sub_pos_of_lt lt
  refine ⟨lt, ⟨b, val.symm⟩, ?_⟩
  rw [← val, Nat.mul_div_cancel_left _ pos]

set_option maxHeartbeats 650000 in
theorem reconstruct {F O P U r l h : ℕ} (fp : 259 ≤ F) (fo : 4 ∣ F)
    (odd : ¬ 2 ∣ O) (gap : O*P = F*U+1) (miss : ¬ r ∣ O)
    (low : ∀ q : ℕ, q.Prime → 2 < q → q ∣ F*U → 229 ≤ q)
    (sq : ∀ q : ℕ, q.Prime → 2 < q → ¬ q^2 ∣ F)
    (eq : F.totient = O.totient) (near : O+l = F+h) (ll : l ≤ 3) (hh : h ≤ 3)
    (bound : ∀ q ∈ (O*P).primeFactors.erase r, q ≤ 239) :
    let C := O.primeFactors
    C ⊆ (O*P).primeFactors.erase r ∧
    (∀ q ∈ C, q.Prime ∧ 2 < q ∧ q ≤ 239) ∧
    let B := ∏ t ∈ C, t
    let V := ∏ t ∈ C, (t-1)
    ∃ (u : ℕ) (X : Finset ℕ),
      2 ≤ u ∧ 2 ∣ u ∧ (∀ t : ℕ, t.Prime → t ∣ u → t = 2) ∧
      (∀ q ∈ X, q.Prime ∧ 229 ≤ q) ∧ u*2^(X.card+1) ∣ V ∧
      (∀ d : ℕ, d ∣ u*(∏ q ∈ X, (q-1)) → d.Coprime B → d ∣ V) ∧
      (∀ Y : Finset ℕ, Y ⊆ X → Y.card < X.card →
        let L := B * (∏ q ∈ Y, (q-1))
        let R := 2*V*(∏ q ∈ Y, q)
        R < L ∧ ∃ z ∈ X \ Y, (∀ t ∈ X \ Y, z ≤ t) ∧
          L < (L-R)*z ∧ (L-R)*z < (X.card+2-Y.card)*L) ∧
      let A := 2*u * (∏ t ∈ X, t)
      let M := B * (u * (∏ t ∈ X, (t-1)))
      let G := M-V*A
      let N := M+V*h-V*l
      V*A < M ∧ G ∣ N ∧
      let b := N/G
      b.Prime ∧ 229 ≤ b ∧ (∀ q ∈ X, q < b) ∧ F = A*b := by
  intro C
  have pos : 0 < F := by omega
  have tall : 255 < O := by omega
  have po : 0 < O := by omega
  obtain ⟨co,sub,lower⟩ := side_support gap miss low
  have smallC : ∀ q ∈ O.primeFactors, q ≤ 239 := fun q hq => bound q (sub hq)
  refine ⟨sub,?_,?_⟩
  · intro q hq
    have pq := Nat.prime_of_mem_primeFactors hq
    have lo := pq.two_le
    have ne : q ≠ 2 := fun e => odd (e ▸ Nat.dvd_of_mem_primeFactors hq)
    exact ⟨pq,by omega,smallC q hq⟩
  intro B V
  let W := F.primeFactors.erase 2
  let u := F / ∏ t ∈ F.primeFactors, t
  obtain ⟨hw,ef,pu,du,_,pv,prod⟩ := side_parts pos fo co eq
  change F = 2*u*(∏ t ∈ W, t) at ef
  have pure : ∀ t : ℕ, t.Prime → t ∣ u → t = 2 := scale_two pos rfl sq
  have phi : O.totient = u*(∏ q ∈ W, (q-1)) := eq.symm.trans (even_parts pos fo).2.2.1
  have ne : W.Nonempty := by
    by_contra no
    rw [Finset.not_nonempty_iff_eq_empty.mp no, prod_empty, mul_one] at phi
    apply tall.not_ge
    apply short_odd po odd smallC
    rw [phi]
    exact pure
  have many := full_cost hw pure po odd phi
  have large : ∀ q ∈ W, q.Prime ∧ 229 ≤ q := fun q hq => ⟨(hw q hq).1,lower q hq⟩
  obtain ⟨X,b,subX,size,pb,lb,cut,out,factors,preds⟩ := peel_last large ne
  have cost : u*2^(X.card+1) ∣ V := by rw [← size]; exact many
  have lo : 2*u*(∏ t ∈ W, t) ≤ O+3 := by omega
  have hi : O ≤ 2*u*(∏ t ∈ W, t)+3 := by omega
  have pref := prefix_search (fun q hq => (hw q hq).2) pu pv prod lo hi subX size cut out
  refine ⟨u,X,pu,du,pure,(fun q hq => large q (subX hq)),cost,?_,pref,?_⟩
  · intro d hd hc
    apply coprime_budget po _ hc
    rw [phi,preds,← Nat.mul_assoc]
    exact dvd_mul_of_dvd_left hd _
  intro A M G N
  have value : F = A*b := by unfold A; rw [ef,factors,← Nat.mul_assoc]
  have mul : M * (b-1) + V*l = V * (A*b + h) := by
    have e : B*(u*(∏ t ∈ W, (t-1))) = V*O := prod
    rw [preds] at e
    rw [← value,← near,Nat.mul_add,← e]
    unfold M
    ac_rfl
  have high : 4 ≤ A := Nat.mul_le_mul (show 4 ≤ 2*u by omega)
    (show 1 ≤ ∏ q ∈ X, q from Finset.prod_pos fun q hq => (large q (subX hq)).1.pos)
  obtain ⟨pd,dn,bv⟩ := recover_last pv pb.one_lt (show l < A by omega) mul
  refine ⟨pd,dn,?_⟩
  dsimp only
  change N/G = b at bv
  rw [bv]
  exact ⟨pb,lb,cut,value⟩

-- Reconstruct E from the support of Z, then test the other side.
def H1 : Prop :=
  ∀ C : Finset ℕ, C.card ≤ 21 → (∀ q ∈ C, q.Prime ∧ 2 < q ∧ q ≤ 239) →
  let B := ∏ t ∈ C, t
  let V := ∏ t ∈ C, (t-1)
  ∀ (u : ℕ) (X : Finset ℕ),
    2 ≤ u → 2 ∣ u → (∀ t : ℕ, t.Prime → t ∣ u → t = 2) →
    (∀ q ∈ X, q.Prime ∧ 229 ≤ q) → u*2^(X.card+1) ∣ V →
    (∀ d : ℕ, d ∣ u*(∏ q ∈ X, (q-1)) → d.Coprime B → d ∣ V) →
    (∀ Y : Finset ℕ, Y ⊆ X → Y.card < X.card →
      let L := B*(∏ q ∈ Y, (q-1))
      let R := 2*V*(∏ q ∈ Y, q)
      R < L ∧ ∃ z ∈ X \ Y, (∀ t ∈ X \ Y, z ≤ t) ∧
        L < (L-R)*z ∧ (L-R)*z < (X.card+2-Y.card)*L) →
  ∀ l h : ℕ, (l=0 ∧ h=1 ∨ l=1 ∧ h=0) →
    let A := 2*u*(∏ t ∈ X, t)
    let M := B*(u*(∏ t ∈ X, (t-1)))
    let G := M-V*A
    let N := M+V*h-V*l
    V*A < M → G ∣ N →
    let b := N/G
    b.Prime → 229 ≤ b → (∀ q ∈ X, q < b) →
    let E := A*b
    let k := if l=0 then 3*E else 3*E-4
  ∀ Z J D r : ℕ, C=Z.primeFactors → Z+l=E+h → ¬ r∣Z →
    1268393623316648≤k → k%4=0 →
    ((3*E=k ∧ D=k+4 ∧ 3*Z=k+3 ∧ J=k+1) ∨
     (3*E=k+4 ∧ D=k ∧ 3*Z=k+1 ∧ J=k+3)) →
    E.totient=Z.totient → D.totient=J.totient →
    let x := E*D
    let y := Z*J
    3∣y → y.primeFactors.card=22 → r ∈ y.primeFactors →
    (∀ q ∈ y.primeFactors, q≤r) →
    (∀ q ∈ y.primeFactors.erase r, q≤239) →
    (4096≤r → ∀ q ∈ y.primeFactors.erase r, q≤113) →
    (∀ p : ℕ, p.Prime → 2<p → ¬ p^2∣x) →
    (∀ p : ℕ, p.Prime → 2<p → p∣x → 229≤p) → False

-- Reconstruct D from the support of J, then test the other side.
def H2 : Prop :=
  ∀ C : Finset ℕ, C.card ≤ 21 → (∀ q ∈ C, q.Prime ∧ 2 < q ∧ q ≤ 239) →
  let B := ∏ t ∈ C, t
  let V := ∏ t ∈ C, (t-1)
  ∀ (u : ℕ) (X : Finset ℕ),
    2 ≤ u → 2 ∣ u → (∀ t : ℕ, t.Prime → t ∣ u → t = 2) →
    (∀ q ∈ X, q.Prime ∧ 229 ≤ q) → u*2^(X.card+1) ∣ V →
    (∀ d : ℕ, d ∣ u*(∏ q ∈ X, (q-1)) → d.Coprime B → d ∣ V) →
    (∀ Y : Finset ℕ, Y ⊆ X → Y.card < X.card →
      let L := B*(∏ q ∈ Y, (q-1))
      let R := 2*V*(∏ q ∈ Y, q)
      R < L ∧ ∃ z ∈ X \ Y, (∀ t ∈ X \ Y, z ≤ t) ∧
        L < (L-R)*z ∧ (L-R)*z < (X.card+2-Y.card)*L) →
  ∀ l h : ℕ, (l=0 ∧ h=3 ∨ l=3 ∧ h=0) →
    let A := 2*u*(∏ t ∈ X, t)
    let M := B*(u*(∏ t ∈ X, (t-1)))
    let G := M-V*A
    let N := M+V*h-V*l
    V*A < M → G ∣ N →
    let b := N/G
    b.Prime → 229 ≤ b → (∀ q ∈ X, q < b) →
    let D := A*b
    let k := if l=0 then D else D-4
  ∀ Z J E r : ℕ, C=J.primeFactors → J+l=D+h → ¬ r∣J →
    1268393623316648≤k → k%4=0 →
    ((3*E=k ∧ D=k+4 ∧ 3*Z=k+3 ∧ J=k+1) ∨
     (3*E=k+4 ∧ D=k ∧ 3*Z=k+1 ∧ J=k+3)) →
    E.totient=Z.totient → D.totient=J.totient →
    let x := E*D
    let y := Z*J
    3∣y → y.primeFactors.card=22 → r ∈ y.primeFactors →
    (∀ q ∈ y.primeFactors, q≤r) →
    (∀ q ∈ y.primeFactors.erase r, q≤239) →
    (4096≤r → ∀ q ∈ y.primeFactors.erase r, q≤113) →
    (∀ p : ℕ, p.Prime → 2<p → ¬ p^2∣x) →
    (∀ p : ℕ, p.Prime → 2<p → p∣x → 229≤p) → False

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
theorem main : H1 → H2 → OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro one two V hc R hrp _ K t _ _ _ r hr top i _ k Z J E D _ _ support big _ div layout et dt
  dsimp only
  intro three bound tighter sq primes
  clear hrp
  subst V
  have size := card_erase_add_one hr
  have small : ((Z*J).primeFactors.erase r).card ≤ 21 := by omega
  have low : ∀ q : ℕ, q.Prime → 2 < q → q ∣ E*D → 229 ≤ q :=
    fun q hq h d => (primes q hq h d).1
  obtain ⟨_,_,gap,co,_⟩ := translate big div layout et dt
  by_cases miss : ¬ r ∣ Z
  · have cases : ∃ l h : ℕ, (l = 0 ∧ h = 1 ∨ l = 1 ∧ h = 0) ∧
        Z+l = E+h ∧ k = (if l = 0 then 3*E else 3*E-4) := by
      rcases layout with lay|lay
      · exact ⟨0,1,Or.inl ⟨rfl,rfl⟩,by omega,by simp; omega⟩
      · exact ⟨1,0,Or.inr ⟨rfl,rfl⟩,by omega,by simp; omega⟩
    obtain ⟨l,h,sign,near,kval⟩ := cases
    have pe : 259 ≤ E := by rcases layout with lay|lay <;> omega
    have fe : 4 ∣ E := by rcases layout with lay|lay <;> omega
    have odd : ¬ 2 ∣ Z := by rcases layout with lay|lay <;> omega
    have free : ∀ p : ℕ, p.Prime → 2 < p → ¬ p^2 ∣ E :=
      fun p hp h d => sq p hp h (d.trans (dvd_mul_right E D))
    obtain ⟨sub,cpr,u,X,pu,du,only2,hx,cost,filtered,pr,pd,dn,pb,lb,cut,value⟩ :=
      reconstruct pe fe odd gap miss low free et near (by omega) (by omega)
        bound
    have last := one _ ((card_le_card sub).trans small) cpr u X pu du only2 hx cost filtered pr
      l h sign pd dn pb lb cut
    dsimp only at last
    rw [← value,← kval] at last
    exact last Z J D r rfl near miss big div layout et dt
      three hc hr top bound tighter sq low
  · have mr : r ∣ Z := not_not.mp miss
    have missJ : ¬ r ∣ J := by
      intro d
      apply (Nat.prime_of_mem_primeFactors hr).not_dvd_one
      rw [← co.gcd_eq_one]
      exact Nat.dvd_gcd mr d
    have cases : ∃ l h : ℕ, (l = 0 ∧ h = 3 ∨ l = 3 ∧ h = 0) ∧
        J+l = D+h ∧ k = (if l = 0 then D else D-4) := by
      rcases layout with lay|lay
      · exact ⟨3,0,Or.inr ⟨rfl,rfl⟩,by omega,by simp; omega⟩
      · exact ⟨0,3,Or.inl ⟨rfl,rfl⟩,by omega,by simp; omega⟩
    obtain ⟨l,h,sign,near,kval⟩ := cases
    have pe : 259 ≤ D := by rcases layout with lay|lay <;> omega
    have fe : 4 ∣ D := by rcases layout with lay|lay <;> omega
    have odd : ¬ 2 ∣ J := by rcases layout with lay|lay <;> omega
    have gap' : J*Z = D*E+1 := by rw [Nat.mul_comm J Z, Nat.mul_comm D E,gap]
    have low' : ∀ q : ℕ, q.Prime → 2 < q → q ∣ D*E → 229 ≤ q := by
      rw [Nat.mul_comm D E]
      exact low
    have free : ∀ p : ℕ, p.Prime → 2 < p → ¬ p^2 ∣ D :=
      fun p hp h d => sq p hp h (d.trans (dvd_mul_left D E))
    obtain ⟨sub,cpr,u,X,pu,du,only2,hx,cost,filtered,pr,pd,dn,pb,lb,cut,value⟩ :=
      reconstruct pe fe odd gap' missJ low' free dt near (by omega) (by omega)
        (by rw [Nat.mul_comm J Z]; exact bound)
    rw [Nat.mul_comm J Z] at sub
    have last := two _ ((card_le_card sub).trans small) cpr u X pu du only2 hx cost filtered pr
      l h sign pd dn pb lb cut
    dsimp only at last
    rw [← value,← kval] at last
    exact last Z J E r rfl near missJ big div layout et dt
      three hc hr top bound tighter sq low

end OMA.R_oeis_a318988_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
