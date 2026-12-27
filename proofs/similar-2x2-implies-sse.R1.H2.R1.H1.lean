import OMAReductions.R_similar_2x2_implies_sse_R1_H2_R1
import Mathlib

/-!
Step H1 of reduction similar-2x2-implies-sse.R1.H2.R1: double-negative gaps with `-C t ≤ det A < -2 t` for some `C`
with `2 C^3 ≤ t`, where `t = tr A`.

Up to a swap `W` starts with `U = [[1,1],[0,1]]`. Write `W = U^R W'` with `R` maximal and
`U^-R A U^R = [[-k,X],[c,t+k]]`. Then `0 < k < C`, and since nothing nonnegative lies strictly between, `W` is
`U^R L^j` or `U^R L U^n` (`mainU`). In the first case `R = 1` or `j = 1` because the trace is large; transposition
reduces to `j = 1` (`typeI`). Every remaining word `U^(ρ-1) L U^(σ-1)` is bridged by `thm1`, in five moves (three
if `ρ m < c₁`) through matrices of size at most 3.
-/

namespace SSER1H2R1H1
open OMA.S_similar_2x2_implies_sse
open OMA.R_similar_2x2_implies_sse_R1 (sse_trans sse_symm sse_of sse_swap)

/-! ### The bridge: five moves (or three) through matrices of size at most 3 -/

theorem mv1 (ψ ω ρ μ y N : ℕ) :
    SSE (m2 ψ (ω+ρ*N) μ (y+N)) (![![ψ,ω,ρ],![μ,y,1],![N*μ,N*y,N]] : Mat 3 3) := by
  refine sse_of (![![ψ,ω,ρ],![μ,y,1]] : Mat 2 3) (![![1,0],![0,1],![0,N]] : Mat 3 2) ?_ ?_ <;>
  · funext i j
    fin_cases i <;> fin_cases j <;> simp [mul, m2, List.finRange_succ] <;> ring

theorem mv2 (a₁ a₂ a₃ b₁ b₂ b₃ g₁ g₂ g₃ l : ℕ) :
    SSE (![![a₁,a₂,a₃],![b₁,b₂,b₃],![l*a₁+l*g₁,l*a₂+l*g₂,l*a₃+l*g₃]] : Mat 3 3)
        (![![a₁+a₃*l,a₂,a₃*l],![b₁+b₃*l,b₂,b₃*l],![g₁+g₃*l,g₂,g₃*l]] : Mat 3 3) := by
  refine sse_of (![![1,0,0],![0,1,0],![l,0,l]] : Mat 3 3)
    (![![a₁,a₂,a₃],![b₁,b₂,b₃],![g₁,g₂,g₃]] : Mat 3 3) ?_ ?_ <;>
  · funext i j
    fin_cases i <;> fin_cases j <;> simp [mul, List.finRange_succ] <;> ring

theorem mv3 (a₁ a₂ a₃ b₁ b₂ b₃ g₁ g₂ g₃ m l : ℕ) :
    SSE (![![a₁*m,a₂,a₃*l],![b₁*m,b₂,b₃*l],![g₁*m,g₂,g₃*l]] : Mat 3 3)
        (![![m*a₁,m*a₂,m*a₃],![b₁,b₂,b₃],![l*g₁,l*g₂,l*g₃]] : Mat 3 3) := by
  refine sse_of (![![a₁,a₂,a₃],![b₁,b₂,b₃],![g₁,g₂,g₃]] : Mat 3 3)
    (![![m,0,0],![0,1,0],![0,0,l]] : Mat 3 3) ?_ ?_ <;>
  · funext i j
    fin_cases i <;> fin_cases j <;> simp [mul, List.finRange_succ] <;> ring

theorem mv4 (k₁ k₂ k₃ b₁ b₂ b₃ g₁ g₂ g₃ z l : ℕ) :
    SSE (![![k₁+z*b₁,k₂+z*b₂,k₃+z*b₃],![b₁,b₂,b₃],![l*g₁,l*g₂,l*g₃]] : Mat 3 3)
        (![![k₁,k₁*z+k₂,k₃*l],![b₁,b₁*z+b₂,b₃*l],![g₁,g₁*z+g₂,g₃*l]] : Mat 3 3) := by
  refine sse_of (![![1,z,0],![0,1,0],![0,0,l]] : Mat 3 3)
    (![![k₁,k₂,k₃],![b₁,b₂,b₃],![g₁,g₂,g₃]] : Mat 3 3) ?_ ?_ <;>
  · funext i j
    fin_cases i <;> fin_cases j <;> simp [mul, List.finRange_succ] <;> ring

theorem mv5 (a b c d e f m w K l : ℕ) :
    SSE (![![a*m,a*w+b*K,b*l],![c*m,c*w+d*K,d*l],![e*m,e*w+f*K,f*l]] : Mat 3 3)
        (m2 (m*a+w*c) (m*b+w*d) (K*c+l*e) (K*d+l*f)) := by
  refine sse_of (![![a,b],![c,d],![e,f]] : Mat 3 2) (![![m,w,0],![0,K,l]] : Mat 2 3) ?_ ?_ <;>
  · funext i j
    fin_cases i <;> fin_cases j <;> simp [mul, m2, List.finRange_succ] <;> ring

/-- Compose two chains whose middle matrices agree entry by entry. -/
theorem glue3 {m n : ℕ} {A : Mat m m} {B : Mat n n} {a b c d e f g h i a' b' c' d' e' f' g' h' i' : ℕ}
    (h1 : SSE A (![![a,b,c],![d,e,f],![g,h,i]] : Mat 3 3))
    (h2 : SSE (![![a',b',c'],![d',e',f'],![g',h',i']] : Mat 3 3) B)
    (ea : a = a') (eb : b = b') (ec : c = c') (ed : d = d') (ee : e = e') (ef : f = f')
    (eg : g = g') (eh : h = h') (ei : i = i') : SSE A B := by
  subst ea; subst eb; subst ec; subst ed; subst ee; subst ef; subst eg; subst eh; subst ei
  exact sse_trans h1 h2

theorem cast2 {a b c d e f g h a' b' c' d' e' f' g' h' : ℕ}
    (H : SSE (m2 a' b' c' d') (m2 e' f' g' h'))
    (ea : a = a') (eb : b = b') (ec : c = c') (ed : d = d')
    (ee : e = e') (ef : f = f') (eg : g = g') (eh : h = h') : SSE (m2 a b c d) (m2 e f g h) := by
  subst ea; subst eb; subst ec; subst ed; subst ee; subst ef; subst eg; subst eh
  exact H

/-- The bridge when `z = m ρ - c₁ ≥ 0`: five moves. -/
theorem br_pos (ρ σ m μ l c₁ κ ψ φ z δ : ℕ) (h1 : ψ + m = ρ*μ) (h2 : φ + 1 = ρ*σ) (h3 : μ + l = m*σ)
    (h4 : κ + m = σ*c₁) (h5 : m*ρ = c₁ + z) :
    SSE (m2 ψ ((ρ*(z+δ)+z) + ρ*(l*(ρ+1))) μ ((z+δ) + l*(ρ+1)))
      (m2 (((z+δ)+σ*z) + l) (((z+δ)+σ*z)*σ + l*(σ+1)) c₁ κ) := by
  zify at h1 h2 h3 h4 h5
  have s1 := mv1 ψ (ρ*(z+δ)+z) ρ μ (z+δ) (l*(ρ+1))
  have s2 := mv2 ψ (ρ*(z+δ)+z) ρ μ (z+δ) 1 (μ+m) δ 1 l
  have s3 := mv3 φ (ρ*(z+δ)+z) ρ σ (z+δ) 1 (σ+1) δ 1 m l
  have s4 := mv4 κ (c₁*(z+δ)+m*z) c₁ σ (z+δ) 1 (σ+1) δ 1 z l
  have s5 := mv5 κ c₁ σ 1 (σ+1) 1 1 0 ((z+δ)+σ*z) l
  have t5 := sse_trans s5 (sse_swap _ _ _ _)
  have t4 := glue3 s4 t5 (by ring) (by zify; linear_combination (z:ℤ)*h4) rfl (by ring) (by ring) rfl
    (by ring) (by ring) rfl
  have t3 := glue3 s3 t4 (by zify; linear_combination (m:ℤ)*h2 - h4 + (σ:ℤ)*h5)
    (by zify; linear_combination ((z:ℤ)+δ)*h5) (by zify; linear_combination h5) rfl rfl rfl rfl rfl rfl
  have t2 := glue3 s2 t3 (by zify; linear_combination h1 + (ρ:ℤ)*h3 - (m:ℤ)*h2) rfl rfl
    (by zify; linear_combination h3) rfl rfl (by zify; linear_combination h3) rfl rfl
  have t1 := glue3 s1 t2 rfl rfl rfl rfl rfl rfl (by zify; linear_combination -(l:ℤ)*h1)
    (by ring) (by ring)
  exact cast2 t1 rfl rfl rfl rfl (by ring) rfl (by ring) (by ring)

/-- The bridge when `c₁ = m ρ + w`: three moves. -/
theorem br_neg (ρ σ m μ l ψ φ w K : ℕ) (h1 : ψ + m = ρ*μ) (h2 : φ + 1 = ρ*σ) (h3 : μ + l = m*σ) :
    SSE (m2 ψ ((φ*w+ρ*K) + ρ*(l*(ρ+1))) μ ((σ*w+K) + l*(ρ+1)))
      (m2 (K+l) (K*σ + l*(σ+1)) (m*ρ+w) (m*φ+w*σ)) := by
  zify at h1 h2 h3
  have s1 := mv1 ψ (φ*w+ρ*K) ρ μ (σ*w+K) (l*(ρ+1))
  have s2 := mv2 ψ (φ*w+ρ*K) ρ μ (σ*w+K) 1 (μ+m) ((σ+1)*w+K) 1 l
  have s5 := mv5 φ ρ σ 1 (σ+1) 1 m w K l
  have t5 := sse_trans s5 (sse_swap _ _ _ _)
  have t2 := glue3 s2 t5 (by zify; linear_combination h1 + (ρ:ℤ)*h3 - (m:ℤ)*h2) rfl rfl
    (by zify; linear_combination h3) (by ring) rfl (by zify; linear_combination h3) (by ring) rfl
  have t1 := glue3 s1 t2 rfl rfl rfl rfl rfl rfl (by zify; linear_combination -(l:ℤ)*h1)
    (by zify; linear_combination -(l:ℤ)*w*h2) (by ring)
  exact cast2 t1 rfl rfl rfl rfl (by ring) rfl (by ring) (by ring)

/-- Theorem 1 of the paper proof, with `μ = c` and `c₁ = g`: a bridge for the word `U^(ρ-1) L U^(σ-1)`. -/
theorem thm1 (a b c d e f g h : ℕ) (t m ρ σ : ℤ) (hm : 0 ≤ m) (hρ : 1 ≤ ρ) (hσ : 1 ≤ σ)
    (ha : (a:ℤ) = ρ*c - m) (hb : (b:ℤ) = ρ*(t+2*m-ρ*c) - g) (hd : (d:ℤ) = t+m-ρ*c)
    (he : (e:ℤ) = t+m-σ*g) (hf : (f:ℤ) = σ*(t+2*m-σ*g) - c) (hh : (h:ℤ) = σ*g - m)
    (hl : (c:ℤ) ≤ σ*m) (y1 : ρ*m - g ≤ t+m+c-σ*m*(ρ+1))
    (y2 : -(σ*(ρ*m - g)) ≤ t+m+c-σ*m*(ρ+1)) : SSE (m2 a b c d) (m2 e f g h) := by
  lift m to ℕ using hm
  lift ρ to ℕ using (by linarith)
  lift σ to ℕ using (by linarith)
  have w0 := mul_nonneg (sub_nonneg.2 hρ) (sub_nonneg.2 hσ)
  obtain ⟨φ, hφ⟩ := Int.eq_ofNat_of_zero_le (show (0:ℤ) ≤ (ρ:ℤ)*σ - 1 by linarith)
  obtain ⟨l, hl'⟩ := Int.eq_ofNat_of_zero_le (show (0:ℤ) ≤ (σ:ℤ)*m - c by linarith)
  have k1 : a + m = ρ*c := by zify; linarith
  have k2 : φ + 1 = ρ*σ := by zify; linarith
  have k3 : c + l = m*σ := by zify; linarith
  rcases le_total (g:ℤ) ((ρ:ℤ)*m) with hz | hz
  · obtain ⟨z, hz'⟩ := Int.eq_ofNat_of_zero_le (show (0:ℤ) ≤ (ρ:ℤ)*m - g by linarith)
    obtain ⟨δ, hδ⟩ := Int.eq_ofNat_of_zero_le
      (show (0:ℤ) ≤ (t+m+c-(σ:ℤ)*m*(ρ+1)) - ((ρ:ℤ)*m - g) by linarith)
    have B := br_pos ρ σ m c l g h a φ z δ k1 k2 k3 (by zify; linarith) (by zify; linarith)
    refine cast2 B rfl ?_ rfl ?_ ?_ ?_ rfl rfl
    · zify; linear_combination hb + (ρ:ℤ)*(hδ + hz') + hz' + (ρ:ℤ)*(ρ+1)*hl'
    · zify; linear_combination hd + (hδ + hz') + ((ρ:ℤ)+1)*hl'
    · zify; linear_combination he + (hδ + hz') + (σ:ℤ)*hz' + hl'
    · zify; linear_combination hf + (σ:ℤ)*(hδ + hz' + (σ:ℤ)*hz') + ((σ:ℤ)+1)*hl'
  · obtain ⟨w, hw⟩ := Int.eq_ofNat_of_zero_le (show (0:ℤ) ≤ (g:ℤ) - (ρ:ℤ)*m by linarith)
    obtain ⟨K, hK⟩ := Int.eq_ofNat_of_zero_le
      (show (0:ℤ) ≤ (t+m+c-(σ:ℤ)*m*(ρ+1)) - (σ:ℤ)*((g:ℤ) - (ρ:ℤ)*m) by linarith)
    have B := br_neg ρ σ m c l a φ w K k1 k2 k3
    refine cast2 B rfl ?_ rfl ?_ ?_ ?_ ?_ ?_
    · zify; linear_combination hb + (ρ:ℤ)*hK + ((ρ:ℤ)*σ-1)*hw + (w:ℤ)*hφ + (ρ:ℤ)*(ρ+1)*hl'
    · zify; linear_combination hd + hK + (σ:ℤ)*hw + ((ρ:ℤ)+1)*hl'
    · zify; linear_combination he + hK + hl'
    · zify; linear_combination hf + (σ:ℤ)*hK + ((σ:ℤ)+1)*hl'
    · zify; linear_combination hw
    · zify; linear_combination hh + (σ:ℤ)*hw + (m:ℤ)*hφ

/-! ### Transposition -/

theorem tr_mul {m n : ℕ} (R : Mat m n) (S : Mat n m) :
    ((fun i j => mul R S j i) : Mat m m) = mul (fun i j => S j i) (fun i j => R j i) := by
  funext i j
  show ((List.finRange n).map fun k => R j k * S k i).sum = ((List.finRange n).map fun k => S k i * R j k).sum
  have e : (fun k => R j k * S k i) = fun k => S k i * R j k := by
    funext k
    exact Nat.mul_comm _ _
  rw [e]

theorem sse_tr {m n : ℕ} {A : Mat m m} {B : Mat n n} (h : SSE A B) :
    SSE ((fun i j => A j i) : Mat m m) ((fun i j => B j i) : Mat n n) := by
  induction h with
  | refl A => exact SSE.refl _
  | step R S C' _ ih =>
    rw [tr_mul S R] at ih
    rw [tr_mul R S]
    exact SSE.step _ _ _ ih

theorem m2_tr (a b c d : ℕ) : ((fun i j => m2 a b c d j i) : Mat 2 2) = m2 a c b d := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [m2]

theorem sse_tr2 {a b c d e f g h : ℕ} (H : SSE (m2 a c b d) (m2 e g f h)) :
    SSE (m2 a b c d) (m2 e f g h) := by
  have k := sse_tr H
  rw [m2_tr, m2_tr] at k
  exact k

/-! ### Size bounds -/

theorem cube_le (k C : ℤ) (hk : 0 ≤ k) (h : k ≤ C) : k^3 ≤ C^3 := by
  have hC : 0 ≤ C := by linarith
  have w := mul_nonneg (sub_nonneg.2 h) (show 0 ≤ C*C + C*k + k*k by positivity)
  linarith

/-- `2 C² ≤ C³` and `2 C ≤ C²` for `C ≥ 2`. -/
theorem cube_big (C : ℤ) (h : 2 ≤ C) : 2*C^2 ≤ C^3 ∧ 2*C ≤ C^2 := by
  have hC : 0 ≤ C := by linarith
  have w1 := mul_nonneg (mul_nonneg hC hC) (sub_nonneg.2 h)
  have w2 := mul_nonneg hC (sub_nonneg.2 h)
  constructor <;> linarith

theorem k_lt (t k μ X C : ℤ) (ht : 0 < t) (hk : 0 < k) (hμ : 0 < μ) (hX : 0 < X)
    (hP : k*(t+k) + μ*X ≤ C*t) : k < C := by
  by_contra hn
  have w1 := mul_nonneg (sub_nonneg.2 (not_lt.1 hn)) ht.le
  have w2 := mul_pos hk hk
  have w3 := mul_pos hμ hX
  linarith

/-- If `(R-1) μ < k` then `R ≤ k`. -/
theorem mult_le (R μ k : ℤ) (hR : 1 ≤ R) (hμ : 0 < μ) (h : (R-1)*μ < k) : R ≤ k := by
  have w := mul_nonneg (sub_nonneg.2 hR) (show 0 ≤ μ - 1 by linarith)
  linarith

/-- The word `U^R L`. Here `G = [[-k,X],[c,t+k]]`, `A = U^R G U^-R`, `B = L^-1 G L`. -/
theorem typeI_one (a b c d e f g h : ℕ) (t k X R C : ℤ)
    (ha : (a:ℤ) = R*c - k) (hb : (b:ℤ) = X + R*(t+2*k) - R^2*c) (hd : (d:ℤ) = t+k-R*c)
    (he : (e:ℤ) = X - k) (hf : (f:ℤ) = X) (hg : (g:ℤ) = c+t+2*k-X) (hh : (h:ℤ) = t+k-X)
    (hR : 1 ≤ R) (hk : 0 < k) (hc : (0:ℤ) < c) (hX : 0 < X) (h1 : (R-1)*c < k)
    (hw : t + k < R*c + X + R*k) (hP : k*(t+k) + c*X ≤ C*t) (hC : 2*C^3 ≤ t) (ht : 0 < t)
    (hs : 2 ≤ R ∨ (c:ℤ) ≤ X) : SSE (m2 a b c d) (m2 e f g h) := by
  have hkC := k_lt t k c X C ht hk hc hX hP
  have hRk := mult_le R c k hR hc h1
  obtain ⟨q1, q2⟩ := cube_big C (by linarith)
  have hC0 : 0 ≤ C := by linarith
  have ha0 : (0:ℤ) ≤ a := by positivity
  have hg0 : (0:ℤ) ≤ g := by positivity
  have hm : (c:ℤ) + k ≤ C ∧ 2*k ≤ X := by
    rcases hR.lt_or_eq with hR2 | hR1
    · have w1 := mul_nonneg (show 0 ≤ R - 2 by linarith) hc.le
      have hck : (c:ℤ) < k := by linarith
      have w2 := mul_nonneg (sub_nonneg.2 hRk) hk.le
      have hY : t - X < k^2 + k := by linarith
      have w3 := mul_nonneg hc.le (sub_nonneg.2 hY.le)
      have w4 := mul_nonneg (sub_nonneg.2 hck.le) (show 0 ≤ k^2 + k by positivity)
      have w5 := cube_le k C hk.le hkC.le
      have w6 := mul_nonneg (sub_nonneg.2 hkC.le) (show 0 ≤ C + k by linarith)
      constructor
      · by_contra hn
        have w7 := mul_nonneg (show 0 ≤ (c:ℤ) + k - (C+1) by linarith [Int.add_one_le_iff.2 (not_le.1 hn)]) ht.le
        have w8 := pow_pos (show 0 < C by linarith) 3
        linarith
      · linarith
    · have hcX : (c:ℤ) ≤ X := by
        rcases hs with h | h
        · linarith
        · exact h
      rw [← hR1] at ha hw
      have hkc : k ≤ (c:ℤ) := by linarith
      have hc2 : (c:ℤ) < 2*C := by
        by_contra hn
        have w1 := mul_nonneg (sub_nonneg.2 (not_lt.1 hn)) hX.le
        have w2 := mul_nonneg hC0 (show 0 ≤ 2*X - t by linarith)
        have w3 := mul_pos hk (show 0 < t + k by linarith)
        linarith
      constructor
      · by_contra hn
        have w7 := mul_nonneg (show 0 ≤ (c:ℤ) + k - (C+1) by linarith [Int.add_one_le_iff.2 (not_le.1 hn)]) ht.le
        have w1 := mul_nonneg hc.le (show 0 ≤ (c:ℤ) - (t - X) by linarith)
        have w2 := mul_nonneg (sub_nonneg.2 hc2.le) (show 0 ≤ 2*C + (c:ℤ) by linarith)
        have w3 := mul_pos hk hk
        linarith
      · linarith
  obtain ⟨hmC, h2k⟩ := hm
  have hm0 : 0 ≤ (c:ℤ) + k := by linarith
  have v1 := mul_nonneg (show 0 ≤ C - (R+1) by linarith [Int.add_one_le_iff.2 hkC]) hm0
  have v2 := mul_nonneg hC0 (sub_nonneg.2 hmC)
  refine thm1 a b c d e f g h t (c+k) (R+1) 1 hm0 (by linarith) le_rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [ha]; ring
  · rw [hb, hg]; ring
  · rw [hd]; ring
  · rw [he, hg]; ring
  · rw [hf, hg]; ring
  · rw [hh, hg]; ring
  · linarith
  · linarith
  · rw [hg]; linarith

/-- The word `U^R L^j`. -/
theorem typeI (a b c d e f g h : ℕ) (t k X R j C : ℤ)
    (ha : (a:ℤ) = R*c - k) (hb : (b:ℤ) = X + R*(t+2*k) - R^2*c) (hd : (d:ℤ) = t+k-R*c)
    (he : (e:ℤ) = j*X - k) (hf : (f:ℤ) = X) (hg : (g:ℤ) = c+j*(t+2*k)-j^2*X) (hh : (h:ℤ) = t+k-j*X)
    (hR : 1 ≤ R) (hj : 1 ≤ j) (hk : 0 < k) (hc : (0:ℤ) < c) (hX : 0 < X)
    (h1 : (R-1)*c < k) (h2 : (j-1)*X < k)
    (hw : t + k < R*c + j*X + R*j*k) (hP : k*(t+k) + c*X ≤ C*t) (hC : 2*C^3 ≤ t) (ht : 0 < t) :
    SSE (m2 a b c d) (m2 e f g h) := by
  have direct : j = 1 → (2 ≤ R ∨ (c:ℤ) ≤ X) → SSE (m2 a b c d) (m2 e f g h) := by
    intro hj1 hs
    rw [hj1] at he hg hh hw
    exact typeI_one a b c d e f g h t k X R C ha hb hd (by linarith) hf (by linarith) (by linarith)
      hR hk hc hX h1 (by linarith) hP hC ht hs
  have flipped : R = 1 → (2 ≤ j ∨ X ≤ (c:ℤ)) → SSE (m2 a b c d) (m2 e f g h) := by
    intro hR1 hs
    rw [hR1] at ha hb hd hw
    have S : SSE (m2 e g f h) (m2 a c b d) :=
      typeI_one e g f h a c b d t k c j C (by rw [hf]; exact he) (by rw [hf]; exact hg)
        (by rw [hf]; exact hh) (by linarith) rfl (by rw [hf]; linarith) (by linarith)
        hj hk (by rw [hf]; exact hX) hc (by rw [hf]; exact h2) (by rw [hf]; linarith)
        (by rw [hf]; linarith) hC ht (by rw [hf]; exact hs)
    exact sse_symm (sse_tr2 S)
  rcases hR.lt_or_eq with hR2 | hR1
  · rcases hj.lt_or_eq with hj2 | hj1
    · -- both at least 2: the trace would be too small
      exfalso
      have hkC := k_lt t k c X C ht hk hc hX hP
      have hRk := mult_le R c k hR hc h1
      have hjk := mult_le j X k hj hX h2
      have w1 := mul_nonneg (show 0 ≤ R - 2 by linarith) hc.le
      have w2 := mul_nonneg (show 0 ≤ j - 2 by linarith) hX.le
      have hck : (c:ℤ) < k := by linarith
      have hXk : X < k := by linarith
      have w3 := mul_nonneg (sub_nonneg.2 hRk) (show 0 ≤ j by linarith)
      have w4 := mul_nonneg (sub_nonneg.2 hjk) hk.le
      have w5 := mul_nonneg hk.le (show 0 ≤ k*k - R*j by linarith)
      have w6 := cube_le k C hk.le hkC.le
      obtain ⟨q1, q2⟩ := cube_big C (by linarith)
      linarith
    · exact direct hj1.symm (Or.inl (by linarith))
  · rcases hj.lt_or_eq with hj2 | hj1
    · exact flipped hR1.symm (Or.inl (by linarith))
    · rcases le_total (c:ℤ) X with hcX | hcX
      · exact direct hj1.symm (Or.inr hcX)
      · exact flipped hR1.symm (Or.inr hcX)

/-- The word `U^R L U^j`. Here `X = t+k+n` with `n > 0`, and `g = c+k-n`. -/
theorem typeII (a b c d e f g h : ℕ) (t k n R j C : ℤ)
    (ha : (a:ℤ) = R*c - k) (hb : (b:ℤ) = (t+k+n) + R*(t+2*k) - R^2*c) (hd : (d:ℤ) = t+k-R*c)
    (he : (e:ℤ) = t+n-j*g) (hf : (f:ℤ) = (t+k+n) + j*(t+2*n) - j^2*g) (hg : (g:ℤ) = c+k-n)
    (hh : (h:ℤ) = j*g - n)
    (hR : 1 ≤ R) (hj : 1 ≤ j) (hk : 0 < k) (hn : 0 < n) (hc : (0:ℤ) < c) (hg0 : (0:ℤ) < g)
    (h1 : (R-1)*c < k) (h2 : (j-1)*g < n)
    (hmC : (c:ℤ) + k < C) (hC : 2*C^3 ≤ t) : SSE (m2 a b c d) (m2 e f g h) := by
  have hRk := mult_le R c k hR hc h1
  have hjn := mult_le j g n hj hg0 h2
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = c + k := ⟨_, rfl⟩
  have hm0 : 0 < m := by linarith
  have hRm : R + 1 ≤ m := by linarith
  have hjm : j + 1 ≤ m := by linarith
  have w1 := mul_nonneg (mul_nonneg hm0.le (show 0 ≤ R + 2 by linarith)) (sub_nonneg.2 hjm)
  have w2 := mul_nonneg (mul_nonneg hm0.le hm0.le) (sub_nonneg.2 hRm)
  have w3 := mul_nonneg hm0.le (sub_nonneg.2 hRm)
  have w4 := cube_le (m+1) C (by linarith) (by linarith)
  have w5 := mul_pos hm0 hm0
  have w6 := pow_pos (show 0 < C by linarith) 3
  have w7 := mul_nonneg (show 0 ≤ R by linarith) hm0.le
  have hz : 0 ≤ (R+1)*m - g := by linarith
  have w8 := mul_nonneg (show 0 ≤ j + 1 by linarith) hz
  have hy : (R+1)*m - g ≤ t + m + c - (j+1)*m*((R+1)+1) := by linarith
  refine thm1 a b c d e f g h t m (R+1) (j+1) hm0.le (by linarith) (by linarith) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hy ?_
  · rw [ha, hm]; ring
  · rw [hb, hg, hm]; ring
  · rw [hd, hm]; ring
  · rw [he, hm]; linarith
  · rw [hf, hm]
    have e1 : n = c + k - g := by linarith
    rw [e1]; ring
  · rw [hh, hm]; linarith
  · have w9 := mul_nonneg (show 0 ≤ j by linarith) hm0.le
    linarith
  · linarith

/-! ### Matrices strictly between -/

/-- The form `det(v, A v)` stays positive between `(1,0)` and a vector where it is positive. -/
theorem quad_pos (a b c d u v u' v' : ℤ) (hb : 0 < b) (hc : 0 < c) (hu : 0 < u) (hv : 0 ≤ v)
    (hu' : 0 < u') (hv' : 0 < v') (hD : 0 ≤ u*v' - v*u')
    (hQ : 0 < u'*(c*u' + d*v') - v'*(a*u' + b*v')) : 0 < u*(c*u + d*v) - v*(a*u + b*v) := by
  rcases hv.lt_or_eq with h | h
  · by_contra hn
    have w1 := mul_nonneg (mul_pos hu' hv').le (neg_nonneg.2 (not_lt.1 hn))
    have w2 := mul_nonneg (mul_nonneg (mul_pos hu hu').le hD) hc.le
    have w3 := mul_pos (mul_pos hu h) hQ
    have w4 := mul_nonneg (mul_nonneg (mul_pos h hv').le hD) hb.le
    linarith
  · rw [← h]
    have w := mul_pos hu (mul_pos hc hu)
    linarith

/-- If `A W = W B` and `W = W₁ W₂`, then `W₁⁻¹ A W₁` has positive off-diagonal entries. -/
theorem between (a b c d e f g h p q r s p₁ q₁ r₁ s₁ p₂ q₂ r₂ s₂ : ℤ)
    (hb : 0 < b) (hc : 0 < c) (hf : 0 < f) (hg : 0 < g)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s) (hdet : p*s - q*r = 1)
    (E1 : a*p + b*r = p*e + q*g) (E2 : a*q + b*s = p*f + q*h)
    (E3 : c*p + d*r = r*e + s*g) (E4 : c*q + d*s = r*f + s*h)
    (h₁ : 0 < p₁) (h₂ : 0 ≤ q₁) (h₃ : 0 ≤ r₁) (h₄ : 0 < s₁) (k₂ : 0 ≤ q₂) (k₃ : 0 ≤ r₂)
    (D : p₁*s₁ - q₁*r₁ = 1) (ep : p = p₁*p₂ + q₁*r₂) (eq : q = p₁*q₂ + q₁*s₂)
    (er : r = r₁*p₂ + s₁*r₂) (es : s = r₁*q₂ + s₁*s₂) :
    0 < s₁*(a*q₁ + b*s₁) - q₁*(c*q₁ + d*s₁) ∧ 0 < p₁*(c*p₁ + d*r₁) - r₁*(a*p₁ + b*r₁) := by
  have d1 : s₁*q - q₁*s = q₂ := by linear_combination s₁*eq - q₁*es + q₂*D
  have d2 : p₁*r - r₁*p = r₂ := by linear_combination p₁*er - r₁*ep + r₂*D
  have f1 : s*(b*s + a*q) - q*(d*s + c*q) = f := by linear_combination s*E2 - q*E4 + f*hdet
  have f2 : p*(c*p + d*r) - r*(a*p + b*r) = g := by linear_combination p*E3 - r*E1 + g*hdet
  have w1 := quad_pos d c b a s₁ q₁ s q hc hb h₄ h₂ hs hq (by rw [d1]; exact k₂) (by rw [f1]; exact hf)
  have w2 := quad_pos a b c d p₁ r₁ p r hb hc h₁ h₃ hp hr (by rw [d2]; exact k₃) (by rw [f2]; exact hg)
  exact ⟨by linarith, w2⟩

/-- The gap hypothesis of H1, over the integers and without the matrix between. -/
theorem gap_int (p q r s a b c d a' b' c' d' : ℕ)
    (hb : 0 < b) (hc : 0 < c) (hb' : 0 < b') (hc' : 0 < c')
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s) (hdet : (p:ℤ)*s - q*r = 1)
    (E1 : (a:ℤ)*p + b*r = p*a' + q*c') (E2 : (a:ℤ)*q + b*s = p*b' + q*d')
    (E3 : (c:ℤ)*p + d*r = r*a' + s*c') (E4 : (c:ℤ)*q + d*s = r*b' + s*d')
    (hgap : ∀ p₁ q₁ r₁ s₁ p₂ q₂ r₂ s₂ a₁ b₁ c₁ d₁ : ℕ, p₁*s₁ = q₁*r₁ + 1 →
      p = p₁*p₂ + q₁*r₂ → q = p₁*q₂ + q₁*s₂ → r = r₁*p₂ + s₁*r₂ → s = r₁*q₂ + s₁*s₂ →
      p₁ + q₁ + r₁ + s₁ < p + q + r + s → p₂ + q₂ + r₂ + s₂ < p + q + r + s → 0 < b₁ → 0 < c₁ →
      a*p₁ + b*r₁ = p₁*a₁ + q₁*c₁ → a*q₁ + b*s₁ = p₁*b₁ + q₁*d₁ →
      c*p₁ + d*r₁ = r₁*a₁ + s₁*c₁ → c*q₁ + d*s₁ = r₁*b₁ + s₁*d₁ → False) :
    ∀ p₁ q₁ r₁ s₁ p₂ q₂ r₂ s₂ : ℤ, 0 < p₁ → 0 ≤ q₁ → 0 ≤ r₁ → 0 < s₁ →
      0 < p₂ → 0 ≤ q₂ → 0 ≤ r₂ → 0 < s₂ → p₁*s₁ - q₁*r₁ = 1 →
      (p:ℤ) = p₁*p₂ + q₁*r₂ → (q:ℤ) = p₁*q₂ + q₁*s₂ → (r:ℤ) = r₁*p₂ + s₁*r₂ → (s:ℤ) = r₁*q₂ + s₁*s₂ →
      3 ≤ p₁ + q₁ + r₁ + s₁ → 3 ≤ p₂ + q₂ + r₂ + s₂ →
      0 ≤ s₁*(a*p₁ + b*r₁) - q₁*(c*p₁ + d*r₁) → 0 ≤ p₁*(c*q₁ + d*s₁) - r₁*(a*q₁ + b*s₁) → False := by
  intro p₁ q₁ r₁ s₁ p₂ q₂ r₂ s₂ h1 h2 h3 h4 h5 h6 h7 h8 D ep eq er es n1 n2 u1 u4
  obtain ⟨u2, u3⟩ := between a b c d a' b' c' d' p q r s p₁ q₁ r₁ s₁ p₂ q₂ r₂ s₂
    (by exact_mod_cast hb) (by exact_mod_cast hc) (by exact_mod_cast hb') (by exact_mod_cast hc')
    (by exact_mod_cast hp) (by exact_mod_cast hq) (by exact_mod_cast hr) (by exact_mod_cast hs)
    hdet E1 E2 E3 E4 h1 h2 h3 h4 h6 h7 D ep eq er es
  have v1 := mul_nonneg (show 0 ≤ p₁ + r₁ - 1 by linarith) (show 0 ≤ p₂ + q₂ - 1 by linarith)
  have v2 := mul_nonneg (show 0 ≤ q₁ + s₁ - 1 by linarith) (show 0 ≤ r₂ + s₂ - 1 by linarith)
  have l1 : p₁ + q₁ + r₁ + s₁ < (p:ℤ) + q + r + s := by linarith
  have l2 : p₂ + q₂ + r₂ + s₂ < (p:ℤ) + q + r + s := by linarith
  obtain ⟨a₁, ha₁⟩ := Int.eq_ofNat_of_zero_le u1
  obtain ⟨b₁, hb₁⟩ := Int.eq_ofNat_of_zero_le u2.le
  obtain ⟨c₁, hc₁⟩ := Int.eq_ofNat_of_zero_le u3.le
  obtain ⟨d₁, hd₁⟩ := Int.eq_ofNat_of_zero_le u4
  rw [hb₁] at u2
  rw [hc₁] at u3
  clear v1 v2 u1 u4 n1 n2 E1 E2 E3 E4
  lift p₁ to ℕ using h1.le
  lift q₁ to ℕ using h2
  lift r₁ to ℕ using h3
  lift s₁ to ℕ using h4.le
  lift p₂ to ℕ using h5.le
  lift q₂ to ℕ using h6
  lift r₂ to ℕ using h7
  lift s₂ to ℕ using h8.le
  refine hgap p₁ q₁ r₁ s₁ p₂ q₂ r₂ s₂ a₁ b₁ c₁ d₁ ?_ (by exact_mod_cast ep) (by exact_mod_cast eq)
    (by exact_mod_cast er) (by exact_mod_cast es) (by exact_mod_cast l1) (by exact_mod_cast l2)
    (by exact_mod_cast u2) (by exact_mod_cast u3) ?_ ?_ ?_ ?_
  · zify; linarith
  · zify; linear_combination (p₁:ℤ)*ha₁ + (q₁:ℤ)*hc₁ - ((a:ℤ)*p₁ + b*r₁)*D
  · zify; linear_combination (p₁:ℤ)*hb₁ + (q₁:ℤ)*hd₁ - ((a:ℤ)*q₁ + b*s₁)*D
  · zify; linear_combination (r₁:ℤ)*ha₁ + (s₁:ℤ)*hc₁ - ((c:ℤ)*p₁ + d*r₁)*D
  · zify; linear_combination (r₁:ℤ)*hb₁ + (s₁:ℤ)*hd₁ - ((c:ℤ)*q₁ + d*s₁)*D

/-! ### Reading off the word of `W` -/

theorem rows_dich (p q r s : ℤ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h : p*s - q*r = 1) :
    (r ≤ p ∧ s ≤ q) ∨ (p ≤ r ∧ q ≤ s) ∨ (p = 1 ∧ q = 0 ∧ r = 0 ∧ s = 1) := by
  rcases lt_or_ge p r with h1 | h1 <;> rcases lt_or_ge q s with h2 | h2
  · exact Or.inr (Or.inl ⟨h1.le, h2.le⟩)
  · rcases lt_or_eq_of_le h2 with h3 | h3
    · exfalso
      have x0 : 0 ≤ r - p - 1 := by linarith
      have y0 : 0 ≤ q - s - 1 := by linarith
      have w1 := mul_nonneg x0 y0
      have w2 := mul_nonneg hp y0
      have w3 := mul_nonneg hs x0
      linarith
    · exact Or.inr (Or.inl ⟨h1.le, h3.ge⟩)
  · rcases lt_or_eq_of_le h1 with h3 | h3
    · have x0 : 0 ≤ p - r - 1 := by linarith
      have y0 : 0 ≤ s - q - 1 := by linarith
      have w1 := mul_nonneg x0 y0
      have w2 := mul_nonneg hq x0
      have w3 := mul_nonneg hr y0
      exact Or.inr (Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩)
    · exact Or.inr (Or.inl ⟨h3.ge, h2.le⟩)
  · exact Or.inl ⟨h1, h2⟩

/-- Peel off the largest power of `U = [[1,1],[0,1]]` on the left. -/
theorem peel_aux (r s : ℤ) (hr : 0 ≤ r) (hs : 0 ≤ s) : ∀ N : ℕ, ∀ p q : ℤ, 0 ≤ p → 0 ≤ q →
    p + q ≤ (N:ℤ) → p*s - q*r = 1 → ∃ n p' q' : ℤ, 0 ≤ n ∧ 0 ≤ p' ∧ 0 ≤ q' ∧ p = p' + n*r ∧
      q = q' + n*s ∧ p'*s - q'*r = 1 ∧ ((p' = 1 ∧ q' = 0 ∧ r = 0 ∧ s = 1) ∨ (p' ≤ r ∧ q' ≤ s)) := by
  intro N
  induction N with
  | zero =>
    intro p q hp hq hN h
    exfalso
    have hN' : p + q ≤ 0 := by exact_mod_cast hN
    have h1 : p = 0 := by linarith
    have h2 : q = 0 := by linarith
    rw [h1, h2] at h
    linarith
  | succ N ih =>
    intro p q hp hq hN h
    rcases rows_dich p q r s hp hq hr hs h with ⟨h1, h2⟩ | h1 | h1
    · have hrs : 0 < r + s := by
        by_contra hn
        have h3 : r = 0 := by linarith [not_lt.1 hn]
        have h4 : s = 0 := by linarith [not_lt.1 hn]
        rw [h3, h4] at h
        linarith
      push_cast at hN
      obtain ⟨n, p', q', k1, k2, k3, k4, k5, k6, k7⟩ := ih (p - r) (q - s) (by linarith) (by linarith)
        (by linarith) (by linear_combination h)
      exact ⟨n + 1, p', q', by linarith, k2, k3, by linarith, by linarith, k6, k7⟩
    · exact ⟨0, p, q, le_rfl, hp, hq, by ring, by ring, h, Or.inr h1⟩
    · exact ⟨0, p, q, le_rfl, hp, hq, by ring, by ring, h, Or.inl h1⟩

theorem peel (p q r s : ℤ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) (h : p*s - q*r = 1) :
    ∃ n p' q' : ℤ, 0 ≤ n ∧ 0 ≤ p' ∧ 0 ≤ q' ∧ p = p' + n*r ∧ q = q' + n*s ∧ p'*s - q'*r = 1 ∧
      ((p' = 1 ∧ q' = 0 ∧ r = 0 ∧ s = 1) ∨ (p' ≤ r ∧ q' ≤ s)) := by
  obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ p + q by linarith)
  exact peel_aux r s hr hs N p q hp hq hN.le h

theorem pos_of_det (x y u v : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : x*y - u*v = 1) : 0 < x ∧ 0 < y := by
  have w := mul_nonneg hu hv
  constructor
  · rcases hx.lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1] at h; linarith
  · rcases hy.lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1] at h; linarith

/-- A peeled factor that is the identity up to its multiplicity. -/
theorem triv_of (x y u v n : ℤ) (hx : 0 < x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 < v) (hn : 0 ≤ n)
    (h : x + y + (u + n*x) + (v + n*y) < 3) : x = 1 ∧ y = 0 ∧ u = 0 ∧ v = 1 ∧ n = 0 := by
  have w1 := mul_nonneg hn (show 0 ≤ x - 1 by linarith)
  have w2 := mul_nonneg hn hy
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem ceil_aux (X : ℤ) (hX : 0 < X) : ∀ k : ℕ, ∃ i : ℤ, 1 ≤ i ∧ (k:ℤ) + 1 ≤ i*X ∧ i*X < (k:ℤ) + 1 + X := by
  intro k
  induction k with
  | zero => exact ⟨1, le_rfl, by push_cast; linarith, by push_cast; linarith⟩
  | succ k ih =>
    obtain ⟨i, h1, h2, h3⟩ := ih
    rcases lt_or_ge ((k:ℤ) + 1) (i*X) with h | h
    · exact ⟨i, h1, by push_cast; linarith, by push_cast; linarith⟩
    · exact ⟨i + 1, by linarith, by push_cast; linarith, by push_cast; linarith⟩

theorem ceil_ex (k X : ℤ) (hk : 0 < k) (hX : 0 < X) : ∃ i : ℤ, 1 ≤ i ∧ k ≤ i*X ∧ i*X < k + X := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k - 1 by linarith)
  obtain ⟨i, h1, h2, h3⟩ := ceil_aux X hX n
  exact ⟨i, h1, by linarith, by linarith⟩

/-! ### Theorem 2: the walk, when `W` starts with `U`

The walk is cut into small lemmas over the integers, each with only the hypotheses it uses. Notation:
`U^-R A U^R = [[-k,X],[c,t+k]]`, that is `a = R c - k`, `b = X + R (t+2k) - R² c`, `d = t+k-R c`. -/

/-- Nothing nonnegative lies strictly between: the conclusion of `gap_int`. -/
def GapZ (a b c d p q r s : ℤ) : Prop :=
  ∀ p₁ q₁ r₁ s₁ p₂ q₂ r₂ s₂ : ℤ, 0 < p₁ → 0 ≤ q₁ → 0 ≤ r₁ → 0 < s₁ →
    0 < p₂ → 0 ≤ q₂ → 0 ≤ r₂ → 0 < s₂ → p₁*s₁ - q₁*r₁ = 1 →
    p = p₁*p₂ + q₁*r₂ → q = p₁*q₂ + q₁*s₂ → r = r₁*p₂ + s₁*r₂ → s = r₁*q₂ + s₁*s₂ →
    3 ≤ p₁ + q₁ + r₁ + s₁ → 3 ≤ p₂ + q₂ + r₂ + s₂ →
    0 ≤ s₁*(a*p₁ + b*r₁) - q₁*(c*p₁ + d*r₁) → 0 ≤ p₁*(c*q₁ + d*s₁) - r₁*(a*q₁ + b*s₁) → False

/-- Every matrix in between has positive off-diagonal entries: the conclusion of `between`. -/
def PosZ (a b c d p q r s : ℤ) : Prop :=
  ∀ p₁ q₁ r₁ s₁ p₂ q₂ r₂ s₂ : ℤ, 0 < p₁ → 0 ≤ q₁ → 0 ≤ r₁ → 0 < s₁ → 0 ≤ q₂ → 0 ≤ r₂ →
    p₁*s₁ - q₁*r₁ = 1 →
    p = p₁*p₂ + q₁*r₂ → q = p₁*q₂ + q₁*s₂ → r = r₁*p₂ + s₁*r₂ → s = r₁*q₂ + s₁*s₂ →
    0 < s₁*(a*q₁ + b*s₁) - q₁*(c*q₁ + d*s₁) ∧ 0 < p₁*(c*p₁ + d*r₁) - r₁*(a*p₁ + b*r₁)

/-- `W = U^R L^j V`, first two letters. -/
theorem word_split (p q r s : ℤ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s)
    (hdet : p*s - q*r = 1) (hrp : r ≤ p) (hsq : s ≤ q) :
    ∃ R p0 q0 j s0 r0 : ℤ, r < p ∧ 1 ≤ R ∧ 1 ≤ j ∧ 0 < p0 ∧ 0 ≤ q0 ∧ 0 ≤ r0 ∧ 0 < s0 ∧
      p = p0 + R*r ∧ q = q0 + R*s ∧ r = r0 + j*p0 ∧ s = s0 + j*q0 ∧ s0*p0 - r0*q0 = 1 ∧
      ((s0 = 1 ∧ r0 = 0 ∧ q0 = 0 ∧ p0 = 1) ∨ (s0 ≤ q0 ∧ r0 ≤ p0)) := by
  have hrp' : r < p := by
    rcases hrp.lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      rw [← h1] at hdet
      have w := mul_nonneg hr.le (sub_nonneg.2 hsq)
      linarith only [hdet, w]
  obtain ⟨R, p0, q0, hR, hp0, hq0, ep, eq, hdet0, hsh⟩ := peel p q r s hp.le hq.le hr.le hs.le hdet
  have hsh' : p0 ≤ r ∧ q0 ≤ s := by
    rcases hsh with ⟨_, _, h0, _⟩ | h0
    · exact absurd h0 hr.ne'
    · exact h0
  have hR1 : 1 ≤ R := by
    rcases lt_or_ge R 1 with hn | hn
    · exfalso
      have h0 : R = 0 := by linarith only [hR, hn]
      rw [h0] at ep
      linarith only [ep, hsh'.1, hrp']
    · exact hn
  obtain ⟨j, s0, r0, hj, hs0, hr0, es, er, hdet1, hsh1⟩ :=
    peel s r q0 p0 hs.le hr.le hq0 hp0 (by linear_combination hdet0)
  obtain ⟨hs0', hp0'⟩ := pos_of_det s0 p0 r0 q0 hs0 hp0 hr0 hq0 hdet1
  have hj1 : 1 ≤ j := by
    rcases lt_or_ge j 1 with hn | hn
    · exfalso
      have h0 : j = 0 := by linarith only [hj, hn]
      rw [h0] at es er
      rcases hsh1 with ⟨_, h1, _, _⟩ | ⟨h1, h2⟩
      · linarith only [er, h1, hr]
      · have h3 : q0 = s := by linarith only [es, h1, hsh'.2]
        have h4 : p0 = r := by linarith only [er, h2, hsh'.1]
        rw [h3, h4] at hdet0
        linarith only [hdet0]
    · exact hn
  exact ⟨R, p0, q0, j, s0, r0, hrp', hR1, hj1, hp0', hq0, hr0, hs0', ep, eq, er, es, hdet1, hsh1⟩

/-- `W = U^R L V` with `V ≠ 1`: the next letter of `V` is `U`. -/
theorem word_split₂ (p0 q0 r0 s0 : ℤ) (hp0 : 0 < p0) (hq0 : 0 ≤ q0) (hr0 : 0 ≤ r0) (hs0 : 0 < s0)
    (hdet : s0*p0 - r0*q0 = 1) (hrp : r0 ≤ p0) (hsq : s0 ≤ q0) :
    ∃ n p1 q1 : ℤ, 1 ≤ n ∧ 0 < p1 ∧ 0 ≤ q1 ∧ p0 = p1 + n*r0 ∧ q0 = q1 + n*s0 ∧
      ((p1 = 1 ∧ q1 = 0 ∧ r0 = 0 ∧ s0 = 1) ∨ (p1 ≤ r0 ∧ q1 ≤ s0)) := by
  obtain ⟨n, p1, q1, hn, hp1, hq1, ep0, eq0, hdet2, hsh2⟩ :=
    peel p0 q0 r0 s0 hp0.le hq0 hr0 hs0.le (by linear_combination hdet)
  obtain ⟨hp1', _⟩ := pos_of_det p1 s0 q1 r0 hp1 hs0.le hq1 hr0 hdet2
  have hn1 : 1 ≤ n := by
    rcases lt_or_ge n 1 with hn' | hn'
    · exfalso
      have h0 : n = 0 := by linarith only [hn, hn']
      rw [h0] at ep0 eq0
      rcases hsh2 with ⟨_, h1, _, _⟩ | ⟨h1, h2⟩
      · linarith only [eq0, h1, hs0, hsq]
      · have h3 : p0 = r0 := by linarith only [ep0, h1, hrp]
        have h4 : q0 = s0 := by linarith only [eq0, h2, hsq]
        rw [h3, h4] at hdet
        linarith only [hdet]
    · exact hn'
  exact ⟨n, p1, q1, hn1, hp1', hq1, ep0, eq0, hsh2⟩

/-- Entries after `U^R L^i`. -/
theorem entL (a b c d t k X R i : ℤ) (va : a = R*c - k) (vb : b = X + R*(t+2*k) - R^2*c)
    (vd : d = t + k - R*c) :
    1*(a*(1+R*i) + b*i) - R*(c*(1+R*i) + d*i) = i*X - k ∧
    1*(a*R + b*1) - R*(c*R + d*1) = X ∧
    (1+R*i)*(c*(1+R*i) + d*i) - i*(a*(1+R*i) + b*i) = c + i*(t+2*k) - i^2*X ∧
    (1+R*i)*(c*R + d*1) - i*(a*R + b*1) = t + k - i*X := by
  rw [va, vb, vd]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- The upper entry after `U^R L^j U`. -/
theorem entLU (a b c d t k X R j : ℤ) (va : a = R*c - k) (vb : b = X + R*(t+2*k) - R^2*c)
    (vd : d = t + k - R*c) :
    (j+1)*(a*(1+R*j+R) + b*(j+1)) - (1+R*j+R)*(c*(1+R*j+R) + d*(j+1))
      = X + 2*(j*X) - 2*k - t - (c + j*(t+2*k) - j^2*X) := by
  rw [va, vb, vd]
  ring

/-- Entries after `U^R L U^i`, with `c₁ = c+t+2k-X` and `k' = X-t-k`. -/
theorem entU (a b c d t k X R c₁ k' i : ℤ) (va : a = R*c - k) (vb : b = X + R*(t+2*k) - R^2*c)
    (vd : d = t + k - R*c) (hc₁ : c₁ = c + t + 2*k - X) (hk' : k' = X - t - k) :
    (1+i)*(a*(1+R) + b*1) - (R+(1+R)*i)*(c*(1+R) + d*1) = t + k' - i*c₁ ∧
    (1+i)*(a*(R+(1+R)*i) + b*(1+i)) - (R+(1+R)*i)*(c*(R+(1+R)*i) + d*(1+i))
      = (t+k+k') + i*(t+2*k') - i^2*c₁ ∧
    (1+R)*(c*(1+R) + d*1) - 1*(a*(1+R) + b*1) = c₁ ∧
    (1+R)*(c*(R+(1+R)*i) + d*(1+i)) - 1*(a*(R+(1+R)*i) + b*(1+i)) = i*c₁ - k' := by
  rw [hc₁, hk', va, vb, vd]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- The lower entry after `U^R L U^n L`. -/
theorem entUL (a b c d t k X R c₁ k' n : ℤ) (va : a = R*c - k) (vb : b = X + R*(t+2*k) - R^2*c)
    (vd : d = t + k - R*c) (hc₁ : c₁ = c + t + 2*k - X) (hk' : k' = X - t - k) :
    (1+R+(R+(1+R)*n))*(c*(1+R+(R+(1+R)*n)) + d*(1+(1+n)))
        - (1+(1+n))*(a*(1+R+(R+(1+R)*n)) + b*(1+(1+n)))
      = c₁ + 2*(n*c₁) - 2*k' - t - ((t+k+k') + n*(t+2*k') - n^2*c₁) := by
  rw [hc₁, hk', va, vb, vd]
  ring

/-- The first matrix after `A` is not nonnegative. -/
theorem low_lt (a b c d p q r s : ℤ) (Hg : GapZ a b c d p q r s) (hc : 0 < c) (hd : 0 ≤ d)
    (hr : 0 < r) (hs : 0 < s) (hrp : r < p) (hsq : s ≤ q) : a < c := by
  by_contra hn
  have hn' := not_lt.1 hn
  exact Hg 1 1 0 1 (p-r) (q-s) r s (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith only [hrp]) (by linarith only [hsq]) hr.le hs (by norm_num)
    (by ring) (by ring) (by ring) (by ring)
    (by norm_num) (by linarith only [hrp, hsq, hr, hs]) (by linarith only [hn'])
    (by linarith only [hc, hd])

/-- `X > 0`. -/
theorem x_pos (a b c d p q r s t k X R p0 q0 : ℤ) (HP : PosZ a b c d p q r s)
    (va : a = R*c - k) (vb : b = X + R*(t+2*k) - R^2*c) (vd : d = t + k - R*c)
    (hR : 1 ≤ R) (hq0 : 0 ≤ q0) (hr : 0 < r) (ep : p = p0 + R*r) (eq : q = q0 + R*s) : 0 < X := by
  have w := (HP 1 R 0 1 p0 q0 r s (by norm_num) (by linarith only [hR]) (by norm_num) (by norm_num)
    hq0 hr.le (by ring) (by linear_combination ep) (by linear_combination eq) (by ring) (by ring)).1
  linarith only [w, (entL a b c d t k X R 0 va vb vd).2.1]

/-- The bounds that come from the curve `P ≤ C t`, `t ≥ 2 C³`. -/
theorem front_bounds (a b c d t k X R C : ℤ) (va : a = R*c - k) (vb : b = X + R*(t+2*k) - R^2*c)
    (vd : d = t + k - R*c) (hc : 0 < c) (hac : a < c) (hR : 1 ≤ R) (hX0 : 0 < X) (ht0 : 0 < t)
    (ht : 2*C^3 ≤ t) (hP : b*c - a*d ≤ C*(a + d)) :
    0 < k ∧ (R-1)*c < k ∧ k*(t+k) + c*X ≤ C*t ∧ k < C ∧ C ≤ t := by
  have w := mul_nonneg (sub_nonneg.2 hR) hc.le
  have hk0 : 0 < k := by linarith only [w, hac, va]
  have hRc : (R-1)*c < k := by linarith only [hac, va]
  have i1 : b*c - a*d = k*(t+k) + c*X := by rw [va, vb, vd]; ring
  have i2 : C*(a + d) = C*t := by rw [va, vd]; ring
  have hP' : k*(t+k) + c*X ≤ C*t := by linarith only [hP, i1, i2]
  have hkC := k_lt t k c X C ht0 hk0 hc hX0 hP'
  obtain ⟨c1big, c2big⟩ := cube_big C (by linarith only [hk0, hkC])
  exact ⟨hk0, hRc, hP', hkC, by linarith only [c1big, c2big, ht, hk0, hkC]⟩

/-- No nonnegative matrix after `U^R L^i`. -/
theorem no_L (a b c d p q r s t k X R j p0 q0 r0 s0 i : ℤ) (Hg : GapZ a b c d p q r s)
    (va : a = R*c - k) (vb : b = X + R*(t+2*k) - R^2*c) (vd : d = t + k - R*c)
    (hR : 1 ≤ R) (hp0 : 0 < p0) (hq0 : 0 ≤ q0) (hr0 : 0 ≤ r0) (hs0 : 0 < s0)
    (ep : p = p0 + R*r) (eq : q = q0 + R*s) (er : r = r0 + j*p0) (es : s = s0 + j*q0)
    (hi : 1 ≤ i) (hij : i ≤ j) (hn2 : 3 ≤ p0 + q0 + (r0 + (j-i)*p0) + (s0 + (j-i)*q0))
    (u1 : k ≤ i*X) (u2 : i*X ≤ t + k) : False := by
  have hR0 : 0 ≤ R := by linarith only [hR]
  have hi0 : 0 ≤ i := by linarith only [hi]
  have w1 := mul_nonneg (sub_nonneg.2 hij) hp0.le
  have w2 := mul_nonneg (sub_nonneg.2 hij) hq0
  have w3 := mul_nonneg hR0 hi0
  obtain ⟨eA, _, _, eD⟩ := entL a b c d t k X R i va vb vd
  exact Hg (1+R*i) R i 1 p0 q0 (r0 + (j-i)*p0) (s0 + (j-i)*q0) (by linarith only [w3]) hR0 hi0
    (by norm_num) hp0 hq0 (by linarith only [w1, hr0]) (by linarith only [w2, hs0]) (by ring)
    (by linear_combination ep + R*er) (by linear_combination eq + R*es)
    (by linear_combination er) (by linear_combination es)
    (by linarith only [w3, hR, hi]) hn2 (by linarith only [eA, u1]) (by linarith only [eD, u2])

/-- The lower entry after `U^R L^i` is positive. -/
theorem pos_L (a b c d p q r s t k X R j p0 q0 r0 s0 i : ℤ) (HP : PosZ a b c d p q r s)
    (va : a = R*c - k) (vb : b = X + R*(t+2*k) - R^2*c) (vd : d = t + k - R*c)
    (hR : 1 ≤ R) (hp0 : 0 < p0) (hq0 : 0 ≤ q0) (hr0 : 0 ≤ r0)
    (ep : p = p0 + R*r) (eq : q = q0 + R*s) (er : r = r0 + j*p0) (es : s = s0 + j*q0)
    (hi : 0 ≤ i) (hij : i ≤ j) : 0 < c + i*(t+2*k) - i^2*X := by
  have hR0 : 0 ≤ R := by linarith only [hR]
  have w1 := mul_nonneg (sub_nonneg.2 hij) hp0.le
  have w3 := mul_nonneg hR0 hi
  have w := (HP (1+R*i) R i 1 p0 q0 (r0 + (j-i)*p0) (s0 + (j-i)*q0) (by linarith only [w3]) hR0 hi
    (by norm_num) hq0 (by linarith only [w1, hr0]) (by ring)
    (by linear_combination ep + R*er) (by linear_combination eq + R*es)
    (by linear_combination er) (by linear_combination es)).2
  linarith only [w, (entL a b c d t k X R i va vb vd).2.2.1]

/-- The values of `W` when `V = 1`. -/
theorem shape_L (p q r s R j p0 q0 r0 s0 : ℤ)
    (ep : p = p0 + R*r) (eq : q = q0 + R*s) (er : r = r0 + j*p0) (es : s = s0 + j*q0)
    (h1 : p0 = 1) (h2 : q0 = 0) (h3 : r0 = 0) (h4 : s0 = 1) :
    p = 1 + R*j ∧ q = R ∧ r = j ∧ s = 1 := by
  have vr : r = j := by linear_combination er + h3 + j*h1
  have vs : s = 1 := by linear_combination es + h4 + j*h2
  exact ⟨by linear_combination ep + h1 + R*vr, by linear_combination eq + h2 + R*vs, vr, vs⟩

/-- `k ≤ X ≤ t+k` forces `W = U^R L`. -/
theorem case_mid (a b c d p q r s t k X R j p0 q0 r0 s0 : ℤ) (Hg : GapZ a b c d p q r s)
    (va : a = R*c - k) (vb : b = X + R*(t+2*k) - R^2*c) (vd : d = t + k - R*c)
    (hR : 1 ≤ R) (hj : 1 ≤ j) (hp0 : 0 < p0) (hq0 : 0 ≤ q0) (hr0 : 0 ≤ r0) (hs0 : 0 < s0)
    (ep : p = p0 + R*r) (eq : q = q0 + R*s) (er : r = r0 + j*p0) (es : s = s0 + j*q0)
    (hk0 : 0 < k) (hkX : k ≤ X) (hXt : X ≤ t + k) :
    (p0 = 1 ∧ q0 = 0 ∧ r0 = 0 ∧ s0 = 1) ∧ j*X < k + X := by
  have hlt : p0 + q0 + (r0 + (j-1)*p0) + (s0 + (j-1)*q0) < 3 := by
    by_contra hn
    exact no_L a b c d p q r s t k X R j p0 q0 r0 s0 1 Hg va vb vd hR hp0 hq0 hr0 hs0 ep eq er es
      le_rfl hj (not_lt.1 hn) (by linarith only [hkX]) (by linarith only [hXt])
  obtain ⟨u1, u2, u3, u4, u5⟩ :=
    triv_of p0 q0 r0 s0 (j-1) hp0 hq0 hr0 hs0 (by linarith only [hj]) hlt
  have hj2 : j = 1 := by linarith only [u5]
  refine ⟨⟨u1, u2, u3, u4⟩, ?_⟩
  rw [hj2]
  linarith only [hk0]

/-- `X < k`, and the walk leaves `U^R L^j` too early. -/
theorem case_small_end (a b c d p q r s t k X R j p0 q0 r0 s0 : ℤ) (HP : PosZ a b c d p q r s)
    (va : a = R*c - k) (vb : b = X + R*(t+2*k) - R^2*c) (vd : d = t + k - R*c)
    (hR : 1 ≤ R) (hj : 1 ≤ j) (hp0 : 0 < p0) (hq0 : 0 ≤ q0) (hr0 : 0 ≤ r0)
    (ep : p = p0 + R*r) (eq : q = q0 + R*s) (er : r = r0 + j*p0) (es : s = s0 + j*q0)
    (h1 : s0 ≤ q0) (hkX : X < k) (hkt : k ≤ t) (hjX : j*X < k) : False := by
  have hR0 : 0 ≤ R := by linarith only [hR]
  have hj0 : 0 ≤ j := by linarith only [hj]
  have w3 := mul_nonneg hR0 hj0
  have y1 := (HP (1+R*j) (1+R*j+R) j (j+1) (p0-r0) (q0-s0) r0 s0 (by linarith only [w3])
    (by linarith only [w3, hR]) hj0 (by linarith only [hj]) (by linarith only [h1]) hr0 (by ring)
    (by linear_combination ep + R*er) (by linear_combination eq + R*es)
    (by linear_combination er) (by linear_combination es)).1
  have y2 := pos_L a b c d p q r s t k X R j p0 q0 r0 s0 j HP va vb vd hR hp0 hq0 hr0 ep eq er es
    hj0 le_rfl
  linarith only [y1, y2, entLU a b c d t k X R j va vb vd, hjX, hkX, hkt]

/-- `X < k` forces `W = U^R L^j`. -/
theorem case_small (a b c d p q r s t k X R j p0 q0 r0 s0 : ℤ) (Hg : GapZ a b c d p q r s)
    (HP : PosZ a b c d p q r s)
    (va : a = R*c - k) (vb : b = X + R*(t+2*k) - R^2*c) (vd : d = t + k - R*c)
    (hR : 1 ≤ R) (hj : 1 ≤ j) (hp0 : 0 < p0) (hq0 : 0 ≤ q0) (hr0 : 0 ≤ r0) (hs0 : 0 < s0)
    (ep : p = p0 + R*r) (eq : q = q0 + R*s) (er : r = r0 + j*p0) (es : s = s0 + j*q0)
    (hsh : (s0 = 1 ∧ r0 = 0 ∧ q0 = 0 ∧ p0 = 1) ∨ (s0 ≤ q0 ∧ r0 ≤ p0))
    (he : 0 ≤ s*(a*p + b*r) - q*(c*p + d*r))
    (hk0 : 0 < k) (hX0 : 0 < X) (hkX : X < k) (hkt : k ≤ t) :
    (p0 = 1 ∧ q0 = 0 ∧ r0 = 0 ∧ s0 = 1) ∧ j*X < k + X := by
  obtain ⟨i, hi1, hi2, hi3⟩ := ceil_ex k X hk0 hX0
  rcases le_or_gt i j with hij | hij
  · have hlt : p0 + q0 + (r0 + (j-i)*p0) + (s0 + (j-i)*q0) < 3 := by
      by_contra hn
      exact no_L a b c d p q r s t k X R j p0 q0 r0 s0 i Hg va vb vd hR hp0 hq0 hr0 hs0 ep eq er es
        hi1 hij (not_lt.1 hn) hi2 (by linarith only [hi3, hkX, hkt])
    obtain ⟨u1, u2, u3, u4, u5⟩ :=
      triv_of p0 q0 r0 s0 (j-i) hp0 hq0 hr0 hs0 (by linarith only [hij]) hlt
    have hji : i = j := by linarith only [u5]
    rw [hji] at hi3
    exact ⟨⟨u1, u2, u3, u4⟩, hi3⟩
  · exfalso
    have w0 := mul_nonneg (show 0 ≤ i - 1 - j by linarith only [hij]) hX0.le
    have hjX : j*X < k := by linarith only [hi3, w0]
    rcases hsh with ⟨u4, u3, u2, u1⟩ | ⟨h1, _⟩
    · obtain ⟨vp, vq, vr, vs⟩ := shape_L p q r s R j p0 q0 r0 s0 ep eq er es u1 u2 u3 u4
      rw [vp, vq, vr, vs] at he
      linarith only [he, (entL a b c d t k X R j va vb vd).1, hjX]
    · exact case_small_end a b c d p q r s t k X R j p0 q0 r0 s0 HP va vb vd hR hj hp0 hq0 hr0
        ep eq er es h1 hkX hkt hjX

/-- If `X > t+k` then `c + k < C`. -/
theorem big_bound (c k t X C : ℤ) (hc : 0 < c) (hk0 : 0 < k) (ht0 : 0 < t) (hXt : t + k < X)
    (hP : k*(t+k) + c*X ≤ C*t) : c + k < C := by
  by_contra hn
  have w1 := mul_nonneg (sub_nonneg.2 (not_lt.1 hn)) ht0.le
  have w2 := mul_nonneg hc.le (show 0 ≤ X - t by linarith only [hXt, hk0])
  have w3 := mul_pos hk0 hk0
  linarith only [hP, w1, w2, w3]

/-- No nonnegative matrix after `U^R L U^i`. -/
theorem no_U (a b c d p q r s t k X R c₁ k' n p0 q0 r0 s0 p1 q1 i : ℤ) (Hg : GapZ a b c d p q r s)
    (va : a = R*c - k) (vb : b = X + R*(t+2*k) - R^2*c) (vd : d = t + k - R*c)
    (hc₁ : c₁ = c + t + 2*k - X) (hk' : k' = X - t - k)
    (hR : 1 ≤ R) (hr0 : 0 ≤ r0) (hs0 : 0 < s0) (hp1 : 0 < p1) (hq1 : 0 ≤ q1)
    (ep : p = p0 + R*r) (eq : q = q0 + R*s) (er : r = r0 + p0) (es : s = s0 + q0)
    (ep0 : p0 = p1 + n*r0) (eq0 : q0 = q1 + n*s0)
    (hi : 1 ≤ i) (hin : i ≤ n) (hn2 : 3 ≤ (p1 + (n-i)*r0) + (q1 + (n-i)*s0) + r0 + s0)
    (v1 : k' ≤ i*c₁) (v2 : i*c₁ ≤ t + k') : False := by
  have hR0 : 0 ≤ R := by linarith only [hR]
  have hi0 : 0 ≤ i := by linarith only [hi]
  have w1 := mul_nonneg (sub_nonneg.2 hin) hr0
  have w2 := mul_nonneg (sub_nonneg.2 hin) hs0.le
  have w3 := mul_nonneg hR0 hi0
  obtain ⟨eA, _, _, eD⟩ := entU a b c d t k X R c₁ k' i va vb vd hc₁ hk'
  exact Hg (1+R) (R+(1+R)*i) 1 (1+i) (p1 + (n-i)*r0) (q1 + (n-i)*s0) r0 s0
    (by linarith only [hR]) (by linarith only [w3, hR, hi]) (by norm_num) (by linarith only [hi])
    (by linarith only [w1, hp1]) (by linarith only [w2, hq1]) hr0 hs0 (by ring)
    (by linear_combination ep + R*er + (1+R)*ep0) (by linear_combination eq + R*es + (1+R)*eq0)
    (by linear_combination er + ep0) (by linear_combination es + eq0)
    (by linarith only [w3, hR, hi]) hn2 (by linarith only [eA, v2]) (by linarith only [eD, v1])

/-- The values of `W = U^R L U^n`. -/
theorem shape_U (p q r s R n p0 q0 r0 s0 p1 q1 : ℤ)
    (ep : p = p0 + R*r) (eq : q = q0 + R*s) (er : r = r0 + p0) (es : s = s0 + q0)
    (ep0 : p0 = p1 + n*r0) (eq0 : q0 = q1 + n*s0)
    (h1 : p1 = 1) (h2 : q1 = 0) (h3 : r0 = 0) (h4 : s0 = 1) :
    p = 1 + R ∧ q = R + (1+R)*n ∧ r = 1 ∧ s = 1 + n := by
  have vp0 : p0 = 1 := by linear_combination ep0 + h1 + n*h3
  have vq0 : q0 = n := by linear_combination eq0 + h2 + n*h4
  have vr : r = 1 := by linear_combination er + h3 + vp0
  have vs : s = 1 + n := by linear_combination es + h4 + vq0
  exact ⟨by linear_combination ep + vp0 + R*vr, by linear_combination eq + vq0 + R*vs, vr, vs⟩

/-- `X > t+k`, and the walk leaves `U^R L U^n` too early. -/
theorem case_big_end (a b c d p q r s t k X R c₁ k' n p0 q0 r0 s0 p1 q1 : ℤ)
    (HP : PosZ a b c d p q r s)
    (va : a = R*c - k) (vb : b = X + R*(t+2*k) - R^2*c) (vd : d = t + k - R*c)
    (hc₁ : c₁ = c + t + 2*k - X) (hk' : k' = X - t - k)
    (hR : 1 ≤ R) (hn : 1 ≤ n) (hr0 : 0 ≤ r0) (hq1 : 0 ≤ q1)
    (ep : p = p0 + R*r) (eq : q = q0 + R*s) (er : r = r0 + p0) (es : s = s0 + q0)
    (ep0 : p0 = p1 + n*r0) (eq0 : q0 = q1 + n*s0)
    (h1 : p1 ≤ r0) (hc₁t : c₁ < t) (hnc : n*c₁ < k') : False := by
  have hR0 : 0 ≤ R := by linarith only [hR]
  have hn0 : 0 ≤ n := by linarith only [hn]
  have w3 := mul_nonneg hR0 hn0
  have g1 : 0 < 1 + R := by linarith only [hR]
  have g2 : 0 ≤ R + (1+R)*n := by linarith only [w3, hR, hn]
  have g3 : 0 < 1 + n := by linarith only [hn]
  have f1 : p = (1+R)*p1 + (R+(1+R)*n)*r0 := by linear_combination ep + R*er + (1+R)*ep0
  have f2 : q = (1+R)*q1 + (R+(1+R)*n)*s0 := by linear_combination eq + R*es + (1+R)*eq0
  have f3 : r = 1*p1 + (1+n)*r0 := by linear_combination er + ep0
  have f4 : s = 1*q1 + (1+n)*s0 := by linear_combination es + eq0
  have y1 := (HP (1+R) (R+(1+R)*n) 1 (1+n) p1 q1 r0 s0 g1 g2 (by norm_num) g3 hq1 hr0 (by ring)
    f1 f2 f3 f4).1
  have y2 := (HP (1+R+(R+(1+R)*n)) (R+(1+R)*n) (1+(1+n)) (1+n) p1 q1 (r0-p1) (s0-q1)
    (by linarith only [g1, g2]) g2 (by linarith only [hn]) g3 hq1 (by linarith only [h1]) (by ring)
    (by linear_combination f1) (by linear_combination f2)
    (by linear_combination f3) (by linear_combination f4)).2
  linarith only [y1, y2, (entU a b c d t k X R c₁ k' n va vb vd hc₁ hk').2.1,
    entUL a b c d t k X R c₁ k' n va vb vd hc₁ hk', hnc, hc₁t]

/-- `X > t+k` forces `W = U^R L U^n`. -/
theorem case_big (a b c d p q r s t k X R c₁ k' p0 q0 r0 s0 : ℤ) (Hg : GapZ a b c d p q r s)
    (HP : PosZ a b c d p q r s)
    (va : a = R*c - k) (vb : b = X + R*(t+2*k) - R^2*c) (vd : d = t + k - R*c)
    (hc₁ : c₁ = c + t + 2*k - X) (hk' : k' = X - t - k)
    (hR : 1 ≤ R) (hp0 : 0 < p0) (hq0 : 0 ≤ q0) (hr0 : 0 ≤ r0) (hs0 : 0 < s0)
    (ep : p = p0 + R*r) (eq : q = q0 + R*s) (er : r = r0 + p0) (es : s = s0 + q0)
    (hdet : s0*p0 - r0*q0 = 1) (hsq : s0 ≤ q0) (hrp : r0 ≤ p0)
    (hh : 0 ≤ p*(c*q + d*s) - r*(a*q + b*s))
    (hc₁0 : 0 < c₁) (hk'0 : 0 < k') (hc₁t : c₁ < t) :
    ∃ n : ℤ, 1 ≤ n ∧ p = 1 + R ∧ q = R + (1+R)*n ∧ r = 1 ∧ s = 1 + n ∧ (n-1)*c₁ < k' := by
  obtain ⟨n, p1, q1, hn1, hp1, hq1, ep0, eq0, hsh2⟩ :=
    word_split₂ p0 q0 r0 s0 hp0 hq0 hr0 hs0 hdet hrp hsq
  obtain ⟨i, hi1, hi2, hi3⟩ := ceil_ex k' c₁ hk'0 hc₁0
  rcases le_or_gt i n with hin | hin
  · have hlt : (p1 + (n-i)*r0) + (q1 + (n-i)*s0) + r0 + s0 < 3 := by
      by_contra hn3
      exact no_U a b c d p q r s t k X R c₁ k' n p0 q0 r0 s0 p1 q1 i Hg va vb vd hc₁ hk' hR hr0 hs0
        hp1 hq1 ep eq er es ep0 eq0 hi1 hin (not_lt.1 hn3) hi2 (by linarith only [hi3, hc₁t])
    obtain ⟨v1, v2, v3, v4, v5⟩ :=
      triv_of s0 r0 q1 p1 (n-i) hs0 hr0 hq1 hp1 (by linarith only [hin]) (by linarith only [hlt])
    have hni : i = n := by linarith only [v5]
    rw [hni] at hi3
    obtain ⟨vp, vq, vr, vs⟩ :=
      shape_U p q r s R n p0 q0 r0 s0 p1 q1 ep eq er es ep0 eq0 v4 v3 v2 v1
    exact ⟨n, hn1, vp, vq, vr, vs, by linarith only [hi3]⟩
  · exfalso
    have w0 := mul_nonneg (show 0 ≤ i - 1 - n by linarith only [hin]) hc₁0.le
    have hnc : n*c₁ < k' := by linarith only [hi3, w0]
    rcases hsh2 with ⟨v4, v3, v2, v1⟩ | ⟨h1, _⟩
    · obtain ⟨vp, vq, vr, vs⟩ :=
        shape_U p q r s R n p0 q0 r0 s0 p1 q1 ep eq er es ep0 eq0 v4 v3 v2 v1
      rw [vp, vq, vr, vs] at hh
      linarith only [hh, (entU a b c d t k X R c₁ k' n va vb vd hc₁ hk').2.2.2, hnc]
    · exact case_big_end a b c d p q r s t k X R c₁ k' n p0 q0 r0 s0 p1 q1 HP va vb vd hc₁ hk'
        hR hn1 hr0 hq1 ep eq er es ep0 eq0 h1 hc₁t hnc

/-- `W = U^R L^j` is bridged by `typeI`. -/
theorem fin_L (a b c d e f g h : ℕ) (p q r s t k X R j C : ℤ)
    (Be : (e:ℤ) = s*(a*p + b*r) - q*(c*p + d*r)) (Bf : (f:ℤ) = s*(a*q + b*s) - q*(c*q + d*s))
    (Bg : (g:ℤ) = p*(c*p + d*r) - r*(a*p + b*r)) (Bh : (h:ℤ) = p*(c*q + d*s) - r*(a*q + b*s))
    (va : (a:ℤ) = R*c - k) (vb : (b:ℤ) = X + R*(t+2*k) - R^2*c) (vd : (d:ℤ) = t + k - R*c)
    (vp : p = 1 + R*j) (vq : q = R) (vr : r = j) (vs : s = 1)
    (hR : 1 ≤ R) (hj : 1 ≤ j) (hk0 : 0 < k) (hc : (0:ℤ) < c) (hX0 : 0 < X)
    (hRc : (R-1)*c < k) (hjX : j*X < k + X) (hw : p*d < r*b)
    (hP : k*(t+k) + c*X ≤ C*t) (ht : 2*C^3 ≤ t) (ht0 : 0 < t) :
    SSE (m2 a b c d) (m2 e f g h) := by
  obtain ⟨eA, eB, eC, eD⟩ := entL (a:ℤ) b c d t k X R j va vb vd
  rw [vp, vq, vr, vs] at Be Bh
  rw [vq, vs] at Bf
  rw [vp, vr] at Bg hw
  have i1 : j*(b:ℤ) - (1+R*j)*d = R*c + j*X + R*j*k - t - k := by rw [vb, vd]; ring
  exact typeI a b c d e f g h t k X R j C va vb vd
    (by linear_combination Be + eA) (by linear_combination Bf + eB)
    (by linear_combination Bg + eC) (by linear_combination Bh + eD) hR hj hk0 hc hX0 hRc
    (by linarith only [hjX]) (by linarith only [hw, i1]) hP ht ht0

/-- `W = U^R L U^n` is bridged by `typeII`. -/
theorem fin_U (a b c d e f g h : ℕ) (p q r s t k X R c₁ k' n C : ℤ)
    (Be : (e:ℤ) = s*(a*p + b*r) - q*(c*p + d*r)) (Bf : (f:ℤ) = s*(a*q + b*s) - q*(c*q + d*s))
    (Bg : (g:ℤ) = p*(c*p + d*r) - r*(a*p + b*r)) (Bh : (h:ℤ) = p*(c*q + d*s) - r*(a*q + b*s))
    (va : (a:ℤ) = R*c - k) (vb : (b:ℤ) = X + R*(t+2*k) - R^2*c) (vd : (d:ℤ) = t + k - R*c)
    (hc₁ : c₁ = c + t + 2*k - X) (hk' : k' = X - t - k)
    (vp : p = 1 + R) (vq : q = R + (1+R)*n) (vr : r = 1) (vs : s = 1 + n)
    (hR : 1 ≤ R) (hn : 1 ≤ n) (hk0 : 0 < k) (hk'0 : 0 < k') (hc : (0:ℤ) < c) (hg : (0:ℤ) < g)
    (hRc : (R-1)*c < k) (hnc : (n-1)*c₁ < k') (hmC : (c:ℤ) + k < C) (ht : 2*C^3 ≤ t) :
    SSE (m2 a b c d) (m2 e f g h) := by
  obtain ⟨eA, eB, eC, eD⟩ := entU (a:ℤ) b c d t k X R c₁ k' n va vb vd hc₁ hk'
  rw [vp, vq, vr, vs] at Be Bh
  rw [vq, vs] at Bf
  rw [vp, vr] at Bg
  have gg : (g:ℤ) = c₁ := by linear_combination Bg + eC
  exact typeII a b c d e f g h t k k' R n C va (by linear_combination vb - hk') vd
    (by rw [gg]; linear_combination Be + eA) (by rw [gg]; linear_combination Bf + eB)
    (by linear_combination gg + hc₁ + hk') (by rw [gg]; linear_combination Bh + eD)
    hR hn hk0 hk'0 hc hg hRc (by rw [gg]; exact hnc) hmC ht

/-- The case `X > t+k`, complete. -/
theorem big_all (a b c d e f g h : ℕ) (p q r s t k X R j p0 q0 r0 s0 C : ℤ)
    (Hg : GapZ a b c d p q r s) (HP : PosZ a b c d p q r s)
    (Be : (e:ℤ) = s*(a*p + b*r) - q*(c*p + d*r)) (Bf : (f:ℤ) = s*(a*q + b*s) - q*(c*q + d*s))
    (Bg : (g:ℤ) = p*(c*p + d*r) - r*(a*p + b*r)) (Bh : (h:ℤ) = p*(c*q + d*s) - r*(a*q + b*s))
    (va : (a:ℤ) = R*c - k) (vb : (b:ℤ) = X + R*(t+2*k) - R^2*c) (vd : (d:ℤ) = t + k - R*c)
    (hR : 1 ≤ R) (hj : 1 ≤ j) (hp0 : 0 < p0) (hq0 : 0 ≤ q0) (hr0 : 0 ≤ r0) (hs0 : 0 < s0)
    (ep : p = p0 + R*r) (eq : q = q0 + R*s) (er : r = r0 + j*p0) (es : s = s0 + j*q0)
    (hdet : s0*p0 - r0*q0 = 1)
    (hsh : (s0 = 1 ∧ r0 = 0 ∧ q0 = 0 ∧ p0 = 1) ∨ (s0 ≤ q0 ∧ r0 ≤ p0))
    (hc : (0:ℤ) < c) (hg : (0:ℤ) < g) (hh0 : (0:ℤ) ≤ h) (hk0 : 0 < k) (ht0 : 0 < t)
    (hRc : (R-1)*c < k) (hCt : C ≤ t) (hP : k*(t+k) + c*X ≤ C*t) (ht : 2*C^3 ≤ t)
    (hXt : t + k < X) : SSE (m2 a b c d) (m2 e f g h) := by
  have hmC := big_bound c k t X C hc hk0 ht0 hXt hP
  have hj2 : j = 1 := by
    rcases hj.lt_or_eq with h1 | h1
    · exfalso
      have w := pos_L (a:ℤ) b c d p q r s t k X R j p0 q0 r0 s0 2 HP va vb vd hR hp0 hq0 hr0
        ep eq er es (by norm_num) (by linarith only [h1])
      linarith only [w, hXt, hmC, hk0, hCt, ht0]
    · exact h1.symm
  have w := pos_L (a:ℤ) b c d p q r s t k X R j p0 q0 r0 s0 1 HP va vb vd hR hp0 hq0 hr0
    ep eq er es (by norm_num) hj
  rw [hj2] at er es
  have hh : 0 ≤ p*((c:ℤ)*q + d*s) - r*(a*q + b*s) := by linarith only [Bh, hh0]
  rcases hsh with ⟨u4, u3, u2, u1⟩ | ⟨hsq, hrp⟩
  · exfalso
    obtain ⟨vp, vq, vr, vs⟩ := shape_L p q r s R 1 p0 q0 r0 s0 ep eq er es u1 u2 u3 u4
    rw [vp, vq, vr, vs] at hh
    linarith only [hh, (entL (a:ℤ) b c d t k X R 1 va vb vd).2.2.2, hXt]
  · obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℤ, c₁ = c + t + 2*k - X := ⟨_, rfl⟩
    obtain ⟨k', hk'⟩ : ∃ k' : ℤ, k' = X - t - k := ⟨_, rfl⟩
    have hk'0 : 0 < k' := by linarith only [hk', hXt]
    obtain ⟨n, hn, vp, vq, vr, vs, hnc⟩ := case_big (a:ℤ) b c d p q r s t k X R c₁ k' p0 q0 r0 s0
      Hg HP va vb vd hc₁ hk' hR hp0 hq0 hr0 hs0 ep eq (by linear_combination er)
      (by linear_combination es) hdet hsq hrp hh (by linarith only [w, hc₁]) hk'0
      (by linarith only [hc₁, hXt, hmC, hCt])
    exact fin_U a b c d e f g h p q r s t k X R c₁ k' n C Be Bf Bg Bh va vb vd hc₁ hk' vp vq vr vs
      hR hn hk0 hk'0 hc hg hRc hnc hmC ht

set_option maxHeartbeats 400000 in
/-- The walk, assembled. -/
theorem mainU (a b c d e f g h : ℕ) (p q r s C : ℤ)
    (hb : (0:ℤ) < b) (hc : (0:ℤ) < c) (hf : (0:ℤ) < f) (hg : (0:ℤ) < g)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s) (hdet : p*s - q*r = 1)
    (E1 : (a:ℤ)*p + b*r = p*e + q*g) (E2 : (a:ℤ)*q + b*s = p*f + q*h)
    (E3 : (c:ℤ)*p + d*r = r*e + s*g) (E4 : (c:ℤ)*q + d*s = r*f + s*h)
    (Hg : ∀ p₁ q₁ r₁ s₁ p₂ q₂ r₂ s₂ : ℤ, 0 < p₁ → 0 ≤ q₁ → 0 ≤ r₁ → 0 < s₁ →
      0 < p₂ → 0 ≤ q₂ → 0 ≤ r₂ → 0 < s₂ → p₁*s₁ - q₁*r₁ = 1 →
      p = p₁*p₂ + q₁*r₂ → q = p₁*q₂ + q₁*s₂ → r = r₁*p₂ + s₁*r₂ → s = r₁*q₂ + s₁*s₂ →
      3 ≤ p₁ + q₁ + r₁ + s₁ → 3 ≤ p₂ + q₂ + r₂ + s₂ →
      0 ≤ s₁*(a*p₁ + b*r₁) - q₁*(c*p₁ + d*r₁) → 0 ≤ p₁*(c*q₁ + d*s₁) - r₁*(a*q₁ + b*s₁) → False)
    (hw : p*d < r*b) (ht : 2*C^3 ≤ (a:ℤ) + d) (hP : (b:ℤ)*c - a*d ≤ C*((a:ℤ) + d))
    (htr : (0:ℤ) < (a:ℤ) + d) (hrp : r ≤ p) (hsq : s ≤ q) : SSE (m2 a b c d) (m2 e f g h) := by
  have hd0 : (0:ℤ) ≤ d := by positivity
  have he0 : (0:ℤ) ≤ e := by positivity
  have hh0 : (0:ℤ) ≤ h := by positivity
  have Be : (e:ℤ) = s*(a*p + b*r) - q*(c*p + d*r) := by linear_combination -s*E1 + q*E3 - e*hdet
  have Bf : (f:ℤ) = s*(a*q + b*s) - q*(c*q + d*s) := by linear_combination -s*E2 + q*E4 - f*hdet
  have Bg : (g:ℤ) = p*(c*p + d*r) - r*(a*p + b*r) := by linear_combination -p*E3 + r*E1 - g*hdet
  have Bh : (h:ℤ) = p*(c*q + d*s) - r*(a*q + b*s) := by linear_combination -p*E4 + r*E2 - h*hdet
  have HG : GapZ a b c d p q r s := Hg
  have HP : PosZ a b c d p q r s := by
    intro p₁ q₁ r₁ s₁ p₂ q₂ r₂ s₂ h₁ h₂ h₃ h₄ k₂ k₃ D ep eq er es
    exact between a b c d e f g h p q r s p₁ q₁ r₁ s₁ p₂ q₂ r₂ s₂ hb hc hf hg hp hq hr hs hdet
      E1 E2 E3 E4 h₁ h₂ h₃ h₄ k₂ k₃ D ep eq er es
  obtain ⟨R, p0, q0, j, s0, r0, hrp', hR, hj, hp0, hq0, hr0, hs0, ep, eq, er, es, hdet1, hsh⟩ :=
    word_split p q r s hp hq hr hs hdet hrp hsq
  have hac := low_lt (a:ℤ) b c d p q r s HG hc hd0 hr hs hrp' hsq
  obtain ⟨t, hT⟩ : ∃ t : ℤ, t = a + d := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = R*c - a := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℤ, X = b + R*a - R*d - R^2*c := ⟨_, rfl⟩
  have va : (a:ℤ) = R*c - k := by linear_combination hk
  have vb : (b:ℤ) = X + R*(t+2*k) - R^2*c := by linear_combination -hX - R*hT - 2*R*hk
  have vd : (d:ℤ) = t + k - R*c := by linear_combination -hT - hk
  have ht' : 2*C^3 ≤ t := by rw [hT]; exact ht
  have ht0 : 0 < t := by rw [hT]; exact htr
  have hX0 := x_pos (a:ℤ) b c d p q r s t k X R p0 q0 HP va vb vd hR hq0 hr ep eq
  obtain ⟨hk0, hRc, hP', hkC, hCt⟩ :=
    front_bounds (a:ℤ) b c d t k X R C va vb vd hc hac hR hX0 ht0 ht' hP
  have hee : 0 ≤ s*((a:ℤ)*p + b*r) - q*(c*p + d*r) := by linarith only [Be, he0]
  have fin : (p0 = 1 ∧ q0 = 0 ∧ r0 = 0 ∧ s0 = 1) ∧ j*X < k + X → SSE (m2 a b c d) (m2 e f g h) := by
    rintro ⟨⟨u1, u2, u3, u4⟩, hjX⟩
    obtain ⟨vp, vq, vr, vs⟩ := shape_L p q r s R j p0 q0 r0 s0 ep eq er es u1 u2 u3 u4
    exact fin_L a b c d e f g h p q r s t k X R j C Be Bf Bg Bh va vb vd vp vq vr vs hR hj hk0 hc
      hX0 hRc hjX hw hP' ht' ht0
  rcases le_or_gt k X with hkX | hkX
  · rcases le_or_gt X (t+k) with hXt | hXt
    · exact fin (case_mid (a:ℤ) b c d p q r s t k X R j p0 q0 r0 s0 HG va vb vd hR hj hp0 hq0 hr0
        hs0 ep eq er es hk0 hkX hXt)
    · exact big_all a b c d e f g h p q r s t k X R j p0 q0 r0 s0 C HG HP Be Bf Bg Bh va vb vd
        hR hj hp0 hq0 hr0 hs0 ep eq er es hdet1 hsh hc hg hh0 hk0 ht0 hRc hCt hP' ht' hXt
  · exact fin (case_small (a:ℤ) b c d p q r s t k X R j p0 q0 r0 s0 HG HP va vb vd hR hj hp0 hq0
      hr0 hs0 ep eq er es hsh hee hk0 hX0 hkX (by linarith only [hkC, hCt]))

/-- H1 of the reduction. -/
theorem step_one : OMA.R_similar_2x2_implies_sse_R1_H2_R1.H1 := by
  intro p q r s x y z w a b c d e f g h hdet hx hw e1 e2 e3 e4 e5 e6 e7 e8 hb hc hf hg htr hgap hreg
  obtain ⟨_, C, hC, hP⟩ := hreg
  have hps : 0 < p*s := by omega
  have hp : 0 < p := by
    rcases Nat.eq_zero_or_pos p with h0 | h0
    · rw [h0, Nat.zero_mul] at hps
      exact absurd hps (lt_irrefl 0)
    · exact h0
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · rw [h0, Nat.mul_zero] at hps
      exact absurd hps (lt_irrefl 0)
    · exact h0
  have hq : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · exfalso
      rw [h0, Nat.zero_mul] at e1
      have := Nat.mul_pos hp hx
      omega
    · exact h0
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · exfalso
      rw [h0, Nat.zero_mul] at e4
      have := Nat.mul_pos hs hw
      omega
    · exact h0
  have D : (p:ℤ)*s - q*r = 1 := by
    have D' : (p:ℤ)*s = q*r + 1 := by exact_mod_cast hdet
    linarith
  zify at e1 e2 e3 e4 e5 e6 e7 e8
  have hx' : (0:ℤ) < x := by exact_mod_cast hx
  have hw' : (0:ℤ) < w := by exact_mod_cast hw
  have E1 : (a:ℤ)*p + b*r = p*e + q*g := by
    linear_combination (p:ℤ)*e1 + (r:ℤ)*e2 - (p:ℤ)*e5 - (q:ℤ)*e7
  have E2 : (a:ℤ)*q + b*s = p*f + q*h := by
    linear_combination (q:ℤ)*e1 + (s:ℤ)*e2 - (p:ℤ)*e6 - (q:ℤ)*e8
  have E3 : (c:ℤ)*p + d*r = r*e + s*g := by
    linear_combination (p:ℤ)*e3 + (r:ℤ)*e4 - (r:ℤ)*e5 - (s:ℤ)*e7
  have E4 : (c:ℤ)*q + d*s = r*f + s*h := by
    linear_combination (q:ℤ)*e3 + (s:ℤ)*e4 - (r:ℤ)*e6 - (s:ℤ)*e8
  have W1 : (r:ℤ)*b - p*d = w := by linear_combination (r:ℤ)*e2 - (p:ℤ)*e4 + (w:ℤ)*D
  have W2 : (q:ℤ)*c - s*a = x := by linear_combination (q:ℤ)*e3 - (s:ℤ)*e1 + (x:ℤ)*D
  have Hg := gap_int p q r s a b c d e f g h hb hc hf hg hp hq hr hs D E1 E2 E3 E4 hgap
  have zb : (0:ℤ) < b := by exact_mod_cast hb
  have zc : (0:ℤ) < c := by exact_mod_cast hc
  have zf : (0:ℤ) < f := by exact_mod_cast hf
  have zg : (0:ℤ) < g := by exact_mod_cast hg
  have zp : (0:ℤ) < p := by exact_mod_cast hp
  have zq : (0:ℤ) < q := by exact_mod_cast hq
  have zr : (0:ℤ) < r := by exact_mod_cast hr
  have zs : (0:ℤ) < s := by exact_mod_cast hs
  have zC : 2*(C:ℤ)^3 ≤ (a:ℤ) + d := by exact_mod_cast hC
  have zP : (b:ℤ)*c ≤ a*d + C*((a:ℤ) + d) := by exact_mod_cast hP
  have zt : (0:ℤ) < (a:ℤ) + d := by exact_mod_cast htr
  rcases rows_dich p q r s zp.le zq.le zr.le zs.le D with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, h2, _, _⟩
  · exact mainU a b c d e f g h p q r s C zb zc zf zg zp zq zr zs D E1 E2 E3 E4 Hg (by linarith) zC
      (by linarith) zt h1 h2
  · -- conjugate everything by the swap
    have S : SSE (m2 d c b a) (m2 h g f e) := by
      refine mainU d c b a h g f e s r q p C zc zb zg zf zs zr zq zp (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) ?_ (by linarith) (by linarith) (by linarith)
        (by linarith) h2 h1
      intro p₁ q₁ r₁ s₁ p₂ q₂ r₂ s₂ i1 i2 i3 i4 i5 i6 i7 i8 i9 j1 j2 j3 j4 n1 n2 u1 u4
      exact Hg s₁ r₁ q₁ p₁ s₂ r₂ q₂ p₂ i4 i3 i2 i1 i8 i7 i6 i5 (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    exact sse_trans (sse_swap a b c d) (sse_trans S (sse_swap h g f e))
  · exact absurd h2 zq.ne'

end SSER1H2R1H1

theorem OMA.solution : OMA.R_similar_2x2_implies_sse_R1_H2_R1.H1 := SSER1H2R1H1.step_one
