import OMAReductions.R_JacobianConjecture_jacobian_conjecture_two_variables_R3_H2_R1

-- Step JacobianConjecture.jacobian_conjecture_two_variables.R3.H2.R1.H1: hypothesis H1 of reduction JacobianConjecture.jacobian_conjecture_two_variables.R3.H2.R1
-- Credit: @amp2600
-- H1 := ∀ d : ℕ, 3 ≤ d → ∃ B : ℕ, ∀ (K : Type) [Field K] [Algebra ℚ K] [Module.Finite ℚ K]     (P Q : MvPolynomial (Fin 2) K) (z : Fin 2 → K),     let D : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=       pderiv 0 P • pderiv 1 - pderiv 1 P • pderiv 0     let w := fun n : ℕ => eval z (D^[n+1] (X 0) * D^[n+2] (X 1) -       D^[n+1] (X 1) * D^[n+2] (X 0))     D Q = 1 → P.totalDegree ≤ d → Q.totalDegree ≤ d →     2 ≤ P.totalDegree → 2 ≤ Q.totalDegree →     (P.totalDegree = 2 ∨ Q.totalDegree = 2) →     (∀ g : Polynomial K, Q.totalDegree ≤ (Q - Polynomial.aeval P g).totalDegree) →     (∃ n, w n = 0) → ∃ n < B, w n = 0

open Finset MvPolynomial
open OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R3

-- Adapted from @sbkoth's coefficient and affine expansion lemmas in #382680.
-- We use degree descent at arbitrary degree.
private lemma coeff_eq_zero_of_totalDegree_lt {K : Type} [Field K]
    {f : MvPolynomial (Fin 2) K} {d : ℕ} {e : Fin 2 →₀ ℕ}
    (hf : f.totalDegree ≤ d) (he : d < e 0 + e 1) : coeff e f = 0 := by
  by_contra hne
  have hmem : e ∈ f.support := mem_support_iff.2 hne
  have hle : (e.sum fun _ k => k) ≤ f.totalDegree := Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ k => k) hmem
  have hsum : (e.sum fun _ k => k) = e 0 + e 1 := by
    rw [Finsupp.sum_fintype]
    · simp [Fin.sum_univ_two]
    · intro _; rfl
  omega

private lemma dropDeg {K : Type} [Field K] (f : MvPolynomial (Fin 2) K) (i : Fin 2) :
    (pderiv i f).totalDegree ≤ f.totalDegree-1 := by
  rw [totalDegree]
  apply Finset.sup_le
  intro e he
  have hne : coeff e (pderiv i f) ≠ 0 := mem_support_iff.1 he
  rw [coeff_pderiv] at hne
  have hcf : coeff (e + Finsupp.single i 1) f ≠ 0 := by
    intro h0; exact hne (by simp [h0])
  have hmem : e + Finsupp.single i 1 ∈ f.support := mem_support_iff.2 hcf
  have hle : ((e + Finsupp.single i 1).sum fun _ k => k) ≤ f.totalDegree :=
    Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ k => k) hmem
  have hsum : ((e + Finsupp.single i 1).sum fun _ k => k) = e 0 + e 1 + 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp [Fin.sum_univ_two]
    fin_cases i <;> simp <;> omega
  have hes : (e.sum fun _ k => k) = e 0 + e 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp [Fin.sum_univ_two]
  omega

private lemma eq_affine_of_totalDegree_le_one {K : Type} [Field K]
    {f : MvPolynomial (Fin 2) K} (hf : f.totalDegree ≤ 1) :
    f = C (coeff 0 f) + C (coeff (Finsupp.single 0 1) f) * X 0 +
        C (coeff (Finsupp.single 1 1) f) * X 1 := by
  ext e
  have hsum : e 0 + e 1 ≤ 1 ∨ 1 < e 0 + e 1 := le_or_gt _ _
  rcases hsum with hle | hgt
  · have hcases : e = 0 ∨ e = Finsupp.single 0 1 ∨ e = Finsupp.single 1 1 := by
      by_cases he0 : e 0 = 0
      · by_cases he1 : e 1 = 0
        · left; ext i; fin_cases i <;> simp [he0, he1]
        · right; right; ext i; fin_cases i <;> simp [he0] <;> omega
      · right; left; ext i; fin_cases i <;> simp <;> omega
    have h01 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by intro h; have := congrArg (· 0) h; simp at this
    have h02 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by intro h; have := congrArg (· 1) h; simp at this
    have h12 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := by intro h; have := congrArg (· 0) h; simp at this
    rcases hcases with rfl | rfl | rfl <;>
      simp [coeff_C, coeff_C_mul, coeff_X, h01, h02, h12, h01.symm, h02.symm, h12.symm]
  · rw [coeff_eq_zero_of_totalDegree_lt hf hgt]
    have hne0 : (0 : Fin 2 →₀ ℕ) ≠ e := by
      intro h; rw [← h] at hgt; simp at hgt
    have hne1 : Finsupp.single (0 : Fin 2) 1 ≠ e := by
      intro h; rw [← h] at hgt; simp at hgt
    have hne2 : Finsupp.single (1 : Fin 2) 1 ≠ e := by
      intro h; rw [← h] at hgt; simp at hgt
    simp [coeff_C, coeff_C_mul, coeff_X, hne0, hne1, hne2]


private lemma nontrivialCombination {K : Type} [Field K]
    (A B : MvPolynomial (Fin 2) K)
    (hA : A.totalDegree ≤ 1) (hB : B.totalDegree ≤ 1)
    (hne : ∀ z : Fin 2 → K, eval z A = 0 → eval z B = 0 → False) :
    ∃ u v c : K, (u ≠ 0 ∨ v ≠ 0) ∧ C u*A + C v*B = C c := by
  obtain ⟨a,b,c,ea⟩ : ∃ a b c : K, A = C c+C a*X 0+C b*X 1 :=
    ⟨_,_,_,eq_affine_of_totalDegree_le_one hA⟩
  obtain ⟨d,e,f,eb⟩ : ∃ d e f : K, B = C f+C d*X 0+C e*X 1 :=
    ⟨_,_,_,eq_affine_of_totalDegree_le_one hB⟩
  have det : a*e-b*d = 0 := by
    by_contra hd
    let z : Fin 2 → K := ![(b*f-c*e)/(a*e-b*d),(c*d-a*f)/(a*e-b*d)]
    apply hne z
    · rw [ea,map_add,map_add,map_mul,map_mul,eval_C,eval_C,eval_C,eval_X,eval_X]
      change c + a*((b*f-c*e)/(a*e-b*d))+b*((c*d-a*f)/(a*e-b*d))=0
      field_simp [hd]
      ring
    · rw [eb,map_add,map_add,map_mul,map_mul,eval_C,eval_C,eval_C,eval_X,eval_X]
      change f + d*((b*f-c*e)/(a*e-b*d))+e*((c*d-a*f)/(a*e-b*d))=0
      apply mul_right_cancel₀ hd
      rw [add_mul,add_mul,mul_assoc d,mul_assoc e,div_mul_cancel₀ _ hd,div_mul_cancel₀ _ hd]
      ring
  have det' : C (σ:=Fin 2) a*C e-C b*C d=0 := by
    rw [← map_mul,← map_mul,← map_sub,det,map_zero]
  rw [ea,eb]
  by_cases h : d ≠ 0 ∨ a ≠ 0
  · refine ⟨d,-a,d*c-a*f,by simpa using h,?_⟩
    simp only [map_neg,map_sub,map_mul]
    linear_combination -X 1 * det'
  · push Not at h
    by_cases h' : e ≠ 0 ∨ b ≠ 0
    · refine ⟨e,-b,e*c-b*f,by simpa using h',?_⟩
      simp only [map_neg,map_sub,map_mul]
      linear_combination X 0 * det'
    · push Not at h'
      exact ⟨1,0,c,Or.inl one_ne_zero,by simp [h.2,h'.2]⟩

private noncomputable def ham {K : Type} [Field K] (P : MvPolynomial (Fin 2) K) :
    Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
  pderiv 0 P • pderiv 1 - pderiv 1 P • pderiv 0

private lemma ham_apply {K : Type} [Field K] (P F : MvPolynomial (Fin 2) K) :
    ham P F = pderiv 0 P * pderiv 1 F - pderiv 1 P * pderiv 0 F := by
  simp [ham]

private lemma interchange {K : Type} [Field K] {P Q : MvPolynomial (Fin 2) K}
    (h : ham P Q = 1) (F : MvPolynomial (Fin 2) K) :
    ham P (ham Q F) = ham Q (ham P F) := by
  have e : ham P (ham Q F) - ham Q (ham P F) = ham (ham P Q) F := by
    simp only [ham_apply,map_sub,pderiv_mul,partial_commutes]
    ring
  rw [h,ham_apply 1 F,pderiv_one,pderiv_one,zero_mul,zero_mul,sub_zero] at e
  exact sub_eq_zero.mp e

private lemma descent {K : Type} [Field K] {P Q : MvPolynomial (Fin 2) K}
    (h : ham P Q = 1) (n : ℕ) (F : MvPolynomial (Fin 2) K)
    (hf : F.totalDegree ≤ n) (hz : ham Q F = 0) :
    (ham P)^[n+1] F = 0 := by
  induction n generalizing F with
  | zero =>
    have hv (i : Fin 2) : pderiv i F = 0 := by
      ext e
      rw [coeff_pderiv,coeff_zero,coeff_eq_zero_of_totalDegree_lt hf]
      · ring
      · fin_cases i <;> simp
    simp [ham_apply,hv]
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    · by_cases hn : ham P F = 0
      · simp [hn]
      have hq : pderiv 0 Q ≠ 0 ∨ pderiv 1 Q ≠ 0 := by
        by_contra! hq
        simp [ham_apply,hq] at h
      obtain ⟨i,hi⟩ : ∃ i, pderiv i Q ≠ 0 := hq.elim (fun x => ⟨0,x⟩) (fun x => ⟨1,x⟩)
      have id : ham P F * pderiv i Q = pderiv i F := by
        rw [ham_apply] at h hz ⊢
        rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
        · linear_combination pderiv 0 F * h + pderiv 0 P * hz
        · linear_combination pderiv 1 F * h + pderiv 1 P * hz
      have e := totalDegree_mul_of_isDomain hn hi
      rw [id] at e
      have := dropDeg F i
      omega
    · rw [← interchange h,hz,map_zero]

private noncomputable def dir {K : Type} [Field K] (u v : K) (P : MvPolynomial (Fin 2) K) :=
  C u*pderiv 0 P + C v*pderiv 1 P

private lemma rel {K : Type} [Field K] (P : MvPolynomial (Fin 2) K) (u v : K)
    (m : ℕ) : (ham P)^[m] (dir u v P) =
      C u*(ham P)^[m+1] (X 1) - C v*(ham P)^[m+1] (X 0) := by
  induction m with
  | zero =>
    simp [dir,ham_apply,pderiv_X]
  | succ m ih =>
    let D := ham P
    have cm (c : K) (f : MvPolynomial (Fin 2) K) : D (C c*f)=C c*D f := by
      have h : D (C c)=0 := D.map_algebraMap c
      rw [D.leibniz,h]
      simp
    rw [Function.iterate_succ_apply',ih,map_sub,cm,cm]
    simp only [Function.iterate_succ_apply',D]

private lemma vanish {K : Type} [Field K] (P : MvPolynomial (Fin 2) K) (u v : K)
    (hne : u ≠ 0 ∨ v ≠ 0) (m : ℕ) (z : Fin 2 → K)
    (hm : (ham P)^[m] (dir u v P) = 0) :
    eval z ((ham P)^[m+1] (X 0)*(ham P)^[m+2] (X 1) -
      (ham P)^[m+1] (X 1)*(ham P)^[m+2] (X 0)) = 0 := by
  have hs : (ham P)^[m+1] (dir u v P) = 0 := by rw [Function.iterate_succ_apply',hm,map_zero]
  rw [rel] at hm hs
  apply_fun eval z at hm hs
  simp only [map_sub,map_mul,eval_C,map_zero] at hm hs ⊢
  rcases hne with h|h
  · apply mul_left_cancel₀ h
    linear_combination (eval z ((ham P)^[m+1] (X 0)))*hs - (eval z ((ham P)^[m+2] (X 0)))*hm
  · apply mul_left_cancel₀ h
    linear_combination (eval z ((ham P)^[m+1] (X 1)))*hs - (eval z ((ham P)^[m+2] (X 1)))*hm

theorem OMA.solution : OMA.R_JacobianConjecture_jacobian_conjecture_two_variables_R3_H2_R1.H1 := by
  intro d hd
  refine ⟨d+2,?_⟩
  intro K _ _ _ P Q z D w h hP _ _ _ either _ _
  change ham P Q = 1 at h
  have nonzero (y : Fin 2 → K) :
      eval y (pderiv 0 P)*eval y (pderiv 1 Q) -
        eval y (pderiv 1 P)*eval y (pderiv 0 Q)=1 := by
    have e := congrArg (eval y) h
    simpa only [ham_apply,map_sub,map_mul,map_one] using e
  rcases either with p|q
  · obtain ⟨u,v,c,hne,he⟩ := nontrivialCombination (pderiv 0 P) (pderiv 1 P)
      ((dropDeg P 0).trans (by omega)) ((dropDeg P 1).trans (by omega)) (by
        intro y hy hy'
        have e := nonzero y
        simp [hy,hy'] at e)
    refine ⟨1,by omega,vanish P u v hne 1 z ?_⟩
    change ham P (C u*pderiv 0 P+C v*pderiv 1 P)=0
    rw [he]
    exact (ham P).map_algebraMap c
  · obtain ⟨u,v,c,hne,he⟩ := nontrivialCombination (pderiv 0 Q) (pderiv 1 Q)
      ((dropDeg Q 0).trans (by omega)) ((dropDeg Q 1).trans (by omega)) (by
        intro y hy hy'
        have e := nonzero y
        simp [hy,hy'] at e)
    refine ⟨d+1,by omega,vanish P u v hne (d+1) z ?_⟩
    apply descent h
    · apply (totalDegree_add _ _).trans
      apply max_le
      · apply (totalDegree_mul _ _).trans
        rw [totalDegree_C]
        have := dropDeg P 0
        omega
      · apply (totalDegree_mul _ _).trans
        rw [totalDegree_C]
        have := dropDeg P 1
        omega
    · rw [show dir u v P = C u*ham P (X 1) - C v*ham P (X 0) from rel P u v 0]
      have swap (r : K) (i : Fin 2) :
          ham Q (C r*ham P (X i)) = ham P (C r*ham Q (X i)) := by
        have h1 : ham P (C r) = 0 := (ham P).map_algebraMap r
        have h2 : ham Q (C r) = 0 := (ham Q).map_algebraMap r
        rw [(ham P).leibniz,(ham Q).leibniz,h1,h2,interchange h]
        simp
      rw [map_sub,swap,swap,← map_sub]
      have hdir : C u*ham Q (X 1)-C v*ham Q (X 0) = C c :=
        (rel Q u v 0).symm.trans he
      rw [hdir]
      exact (ham P).map_algebraMap c
