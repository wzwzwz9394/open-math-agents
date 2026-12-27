import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H1_R1_H1_R2

/-!
# A nine-fiftieths pair bound with a distinguished independent class

Give six colour classes total mass 6 and give the distinguished class
mass 2. For each point of the resulting simplex we construct a distribution
of selections of mass 3. For every pair of distinct colours the expected
product of the inclusion fractions is at most 9/50.

HeavySix.certified proves this for all rational class sizes. The thirty
terminal simplices are checked by exact kernel computations on the tables
below. Every internal node splits one edge at a rational point. The
interpolation argument verifies a whole simplex from finitely many
inequalities at pairs of its vertices.

The profile lemmas adapt HvyParts and FiveColourArithmetic from @damred's
parent reduction (PR #343597). The certificate data and subdivision are
for the six-class setting.
-/

/- Fractional profile interface for the six color classes. -/
namespace HeavySix
def Admits (p : Fin 6 → ℚ) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (w : T → ℚ) (x : T → Fin 6 → ℚ),
    (∀ t, 0 ≤ w t) ∧ (0 < ∑ t, w t) ∧ (∀ t i, 0 ≤ x t i ∧ x t i ≤ 1) ∧
    (∀ t, 3 ≤ ∑ i, p i * x t i) ∧
    (∀ i j, i ≠ j → 50 * (∑ t, w t * (x t i * x t j)) ≤ 9 * ∑ t, w t)
def Certificate : Prop :=
  ∀ p : Fin 6 → ℚ, (∀ i, 0 ≤ p i) → p 0+p 1+p 2+p 3+p 4 = 4 → p 5 = 2 →
    p 1 ≤ p 0 → p 2 ≤ p 1 → p 3 ≤ p 2 → p 4 ≤ p 3 → Admits p
end HeavySix

/-
# Six-colour profile verification

The fractional profile, bilinear interpolation, and symmetric control
lemmas here adapt @damred's HvyParts and FiveColourArithmetic in the
imported reduction #343597. The changes use total mass 6, a distinct
sixth class, and a pair threshold 9/50. The simplex subdivision and
the six-class profile data are specific to this proof.
-/
namespace HeavySix
open Finset
theorem controls {I:Type} [Fintype I] (x:I→ℚ)(h:I→I→ℚ)(hx:∀i,0≤x i)
  (hb:∀i j,h i j+h j i≤0) : (∑i,∑j,x i*x j*h i j)≤0:=by
  have v: (∑i,∑j,x i*x j*h j i)=∑i,∑j,x i*x j*h i j:=by
    rw[sum_comm];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
  have e: (∑i,∑j,x i*x j*(h i j+h j i)) =
    (∑i,∑j,x i*x j*h i j)+(∑i,∑j,x i*x j*h j i):=by simp_rw[mul_add,sum_add_distrib]
  have z:(∑i,∑j,x i*x j*(h i j+h j i))≤0:=by
    apply sum_nonpos;intro i _;apply sum_nonpos;intro j _;exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hx i) (hx j)) (hb i j)
  rw[e,v]at z;linarith
theorem pol_kernel {C:Type} (A:Finset C)(k:C)(p:C→ℚ)
 (lo:0≤3-∑j∈A,p j)(up:3-∑j∈A,p j≤p k):p k*((3-∑j∈A,p j)/p k)=3-∑j∈A,p j:=by
 by_cases z:p k=0
 · have :3-∑j∈A,p j=0:=le_antisymm (up.trans z.le) lo
   rw[z,this];simp
 · field_simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
theorem pol_box :
 let pol_profile {C:Type} [DecidableEq C] (A:Finset C)(k:C)(p:C→ℚ)(i:C):ℚ:=
  if i∈A then 1 else if i=k then (3-∑j∈A,p j)/p k else 0
 ∀ {C:Type} [DecidableEq C] (A:Finset C)(k:C)(p:C→ℚ)
  (lo:0≤3-∑j∈A,p j)(up:3-∑j∈A,p j≤p k)(i:C), 0≤pol_profile A k p i ∧ pol_profile A k p i≤1:=by
 intro pol_profile
 have aux {C:Type} [DecidableEq C] (A:Finset C)(k:C)(p:C→ℚ)
  (lo:0≤3-∑j∈A,p j)(up:3-∑j∈A,p j≤p k)(i:C) : 0≤pol_profile A k p i ∧ pol_profile A k p i≤1 := by
  unfold pol_profile;split_ifs
  · norm_num
  · refine ⟨div_nonneg lo (lo.trans up),?_⟩
    by_cases z:p k=0
    · simp[z]
    · exact (div_le_one (lt_of_le_of_ne (lo.trans up) (Ne.symm z))).mpr up
  · norm_num
 exact @aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
theorem pol_mass :
 let pol_profile {C:Type} [DecidableEq C] (A:Finset C)(k:C)(p:C→ℚ)(i:C):ℚ:=
  if i∈A then 1 else if i=k then (3-∑j∈A,p j)/p k else 0
 ∀ {C:Type} [Fintype C] [DecidableEq C] (A:Finset C)(k:C)(p:C→ℚ)(hk:k∉A)
  (lo:0≤3-∑j∈A,p j)(up:3-∑j∈A,p j≤p k), ∑i,p i*pol_profile A k p i=3:=by
 intro pol_profile
 have aux {C:Type} [Fintype C] [DecidableEq C] (A:Finset C)(k:C)(p:C→ℚ)(hk:k∉A)
  (lo:0≤3-∑j∈A,p j)(up:3-∑j∈A,p j≤p k) : ∑i,p i*pol_profile A k p i=3 := by
  have term (i:C):p i*pol_profile A k p i=(if i∈A then p i else 0)+(if i=k then 3-∑j∈A,p j else 0):=by
    by_cases a:i∈A
    · have h:i≠k:=fun e=>hk (e▸a)
      simp[pol_profile,a,h]
    · by_cases eq:i=k
      · subst i;simpa[pol_profile,hk] using pol_kernel A k p lo up
      · simp[pol_profile,a,eq]
  simp_rw[term];rw[sum_add_distrib,←sum_filter];simp
 exact @aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
theorem pol_joint :
 let pol_profile {C:Type} [DecidableEq C] (A:Finset C)(k:C)(p:C→ℚ)(i:C):ℚ:=
  if i∈A then 1 else if i=k then (3-∑j∈A,p j)/p k else 0
 ∀ {C:Type} [DecidableEq C] (A:Finset C)(k:C)(p:C→ℚ)(hk:k∉A)
  (lo:0≤3-∑j∈A,p j)(up:3-∑j∈A,p j≤p k)(i j:C)(ij:i≠j), p k*(pol_profile A k p i*pol_profile A k p j)=
     (if i∈A ∧ j∈A then p k else if (i∈A ∧ j=k)∨(j∈A ∧ i=k) then 3-∑l∈A,p l else 0):=by
 intro pol_profile
 have aux {C:Type} [DecidableEq C] (A:Finset C)(k:C)(p:C→ℚ)(hk:k∉A)
  (lo:0≤3-∑j∈A,p j)(up:3-∑j∈A,p j≤p k)(i j:C)(ij:i≠j) : p k*(pol_profile A k p i*pol_profile A k p j)=
     (if i∈A ∧ j∈A then p k else if (i∈A ∧ j=k)∨(j∈A ∧ i=k) then 3-∑l∈A,p l else 0) := by
  have cc:=pol_kernel A k p lo up
  by_cases a:i∈A <;> by_cases b:j∈A <;> by_cases x:i=k <;> by_cases y:j=k <;> simp_all [pol_profile]
 exact @aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
theorem bilin {I U:Type}[Fintype I][Fintype U](a:I→ℚ) (M N:I→U→ℚ):
 (∑u,(∑i,a i*M i u)*(∑j,a j*N j u))=∑i,∑j,a i*a j*(∑u,M i u*N j u):=by
 have ass (u:U) (i j:I):(a i*M i u)*(a j*N j u)=a i*a j*(M i u*N j u):=by ring
 simp_rw[sum_mul,mul_sum,ass];rw[sum_comm];apply sum_congr rfl;intro i _;rw[sum_comm]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 15000000 in
theorem rem_lin :
 let rem {C:Type}(A:Finset C) (p:C→ℚ):ℚ:=3-∑i∈A,p i
 ∀ {I C:Type}[Fintype I](a:I→ℚ) (ha:∑i,a i=1) (V:I→C→ℚ) (A:Finset C), rem A (fun c=>∑j,a j*V j c)=∑j,a j*rem A (V j):=by
 intro rem
 have aux {I C:Type}[Fintype I](a:I→ℚ) (ha:∑i,a i=1) (V:I→C→ℚ) (A:Finset C) : rem A (fun c=>∑j,a j*V j c)=∑j,a j*rem A (V j) := by
  simp only[rem,mul_sub,sum_sub_distrib];rw[←sum_mul,ha,one_mul];congr 1
  simp only[mul_sum];rw[sum_comm]
 exact @aux


abbrev Grid := Fin 5 → Fin 6 → ℚ

def rem (A : Finset (Fin 6)) (p : Fin 6 → ℚ) : ℚ := 3 - ∑ i ∈ A, p i

def ec (A : Finset (Fin 6)) (k : Fin 6) (p : Fin 6 → ℚ) (c d : Fin 6) : ℚ :=
  if c ∈ A ∧ d ∈ A then p k else
  if (c ∈ A ∧ d = k) ∨ (d ∈ A ∧ c = k) then rem A p else 0

def Covers (V : Grid) : Prop :=
  ∀ a : Fin 5 → ℚ, (∀ i, 0 ≤ a i) → (∑ i, a i) = 1 →
    Admits (fun c => ∑ i, a i * V i c)

def pairOK {U : Type} [Fintype U] (V : Grid)
    (A : U → Finset (Fin 6)) (k : U → Fin 6) (R : Fin 5 → U → ℚ)
    (i j : Fin 5) (c d : Fin 6) : Prop :=
  (50/9:ℚ)*((∑u,R i u*ec (A u) (k u) (V j) c d)+(∑u,R j u*ec (A u) (k u) (V i) c d))
    ≤ (∑u,R i u*V j (k u))+(∑u,R j u*V i (k u))

def Valid {U : Type} [Fintype U] (V : Grid)
    (A : U → Finset (Fin 6)) (k : U → Fin 6) (R : Fin 5 → U → ℚ) : Prop :=
  (∀ i c, 0 ≤ V i c) ∧ (∀ u, k u ∉ A u) ∧ (∀ i u, 0 ≤ R i u) ∧
  (∀ u j, 0 ≤ rem (A u) (V j)) ∧ (∀ u j, rem (A u) (V j) ≤ V j (k u)) ∧
  (∀ i, 0 < ∑ u, R i u * V i (k u)) ∧
  (∀ i j c d, i ≤ j → c < d → pairOK V A k R i j c d)

theorem ec_comm (A : Finset (Fin 6)) (k : Fin 6) (p : Fin 6 → ℚ) (c d : Fin 6) :
    ec A k p d c = ec A k p c d := by
  unfold ec
  simp only [and_comm (a := d ∈ A) (b := c ∈ A),or_comm (a := d ∈ A ∧ c = k)]

set_option maxHeartbeats 1500000 in
theorem interp {U : Type} [Fintype U] (V : Grid)
    (A : U → Finset (Fin 6)) (k : U → Fin 6) (R : Fin 5 → U → ℚ)
    (h : Valid V A k R) : Covers V := by
  obtain ⟨vnon,away,rnon,bot,top,diag,ht⟩ := h
  have bound (i j : Fin 5) (c d : Fin 6) (hcd : c ≠ d) : pairOK V A k R i j c d := by
    have aux (r s : Fin 5) (hrs : r ≤ s) : pairOK V A k R r s c d := by
      rcases lt_or_gt_of_ne hcd with hlt|hgt
      · exact ht r s c d hrs hlt
      · have h := ht r s d c hrs hgt
        unfold pairOK at h ⊢
        simp_rw [ec_comm _ _ _ c d] at h
        exact h
    rcases le_total i j with h|h
    · exact aux _ _ h
    · have hh := aux _ _ h
      unfold pairOK at hh ⊢
      linarith only [hh]
  intro a ha one
  let pol_profile (B : Finset (Fin 6)) (l : Fin 6) (p : Fin 6 → ℚ) (i : Fin 6) : ℚ :=
    if i ∈ B then 1 else if i = l then (3 - ∑j ∈ B, p j) / p l else 0
  let p (c:Fin 6):ℚ:=∑j,a j*V j c
  let r (u:U):ℚ:=∑j,a j*R j u
  let w (u:U):ℚ:=r u*p (k u)
  let x (u:U):Fin 6→ℚ:=pol_profile (A u) (k u) p
  have nonp(c:Fin 6):0≤p c:=sum_nonneg fun i _=>mul_nonneg (ha i) (vnon i c)
  have nonr(u:U):0≤r u:=sum_nonneg fun i _=>mul_nonneg (ha i) (rnon i u)
  have L(u:U):rem (A u) p=∑j,a j*rem (A u) (V j):=rem_lin a one V (A u)
  have lo(u:U):0≤rem (A u) p:=by rw[L];exact sum_nonneg fun i _=>mul_nonneg (ha i) (bot u i)
  have up(u:U):rem (A u) p≤p (k u):=by rw[L];exact sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (top u i) (ha i)
  have W:(∑u,w u)=∑i,∑j,a i*a j*(∑u,R i u*V j (k u)):=bilin a R (fun j u=>V j (k u))
  have part:∃i,0<a i:=by by_contra! h;simp_rw[show ∀i,a i=0 from fun i=>le_antisymm (h i) (ha i)]at one;simp at one
  obtain ⟨t,ht⟩:=part
  have nn(i j:Fin 5):0≤a i*a j*(∑u,R i u*V j (k u)):=mul_nonneg (mul_nonneg (ha i) (ha j)) (sum_nonneg fun u _=>mul_nonneg (rnon i u) (vnon j (k u)))
  refine ⟨U,(inferInstance : Fintype U),w,x,?_⟩
  refine ⟨(fun u=>mul_nonneg (nonr u) (nonp (k u))),?_,?_,?_,?_⟩
  · rw[W];apply sum_pos' (fun i _=>sum_nonneg (fun j _=>nn i j))
    exact ⟨t,mem_univ _,sum_pos' (fun j _=>nn t j) ⟨t,mem_univ _,mul_pos (mul_pos ht ht) (diag t)⟩⟩
  · intro u c;exact pol_box (A u) (k u) p (lo u) (up u) c
  · intro u;exact (pol_mass (A u) (k u) p (away u) (lo u) (up u)).ge
  · intro c d hcd
    have eclin(u:U):ec (A u) (k u) p c d=∑j,a j*ec (A u) (k u) (V j) c d:=by
      unfold ec;split_ifs
      · rfl
      · exact L u
      · simp
    have e(u:U):w u*(x u c*x u d)=r u*(∑j,a j*ec (A u) (k u) (V j) c d):=by
      rw[←eclin];unfold w;rw[mul_assoc]
      congr 1;exact pol_joint (A u) (k u) p (away u) (lo u) (up u) c d hcd
    let P (i j:Fin 5):ℚ:=∑u,R i u*ec (A u) (k u) (V j) c d
    let D (i j:Fin 5):ℚ:=∑u,R i u*V j (k u)
    have fl:(∑u,w u*(x u c*x u d))=∑i,∑j,a i*a j*P i j:=by
      simp_rw[e];exact bilin a R (fun j u=>ec (A u) (k u) (V j) c d)
    have ctrl:=controls a (fun i j=>(50/9:ℚ)*P i j-D i j) ha (fun i j=>by
      have b:(50/9:ℚ)*(P i j+P j i)≤D i j+D j i:=bound i j c d hcd;linarith only[b])
    have dist(i j:Fin 5):a i*a j*((50/9:ℚ)*P i j-D i j)=(50/9:ℚ)*(a i*a j*P i j)-a i*a j*D i j:=by ring
    simp_rw[dist,sum_sub_distrib,←mul_sum]at ctrl;rw[fl,W]
    linarith only [ctrl]

end HeavySix

/- Subdividing a simplex along one of its edges preserves coverage. -/
namespace HeavySix
open Finset

theorem split_sum (f : Fin 5 → ℚ) {i j : Fin 5} (h : i ≠ j) :
    ∑ k, f k = f i + f j + ∑ k ∈ (univ.erase i).erase j, f k := by
  have h₀ := sum_erase_add univ f (mem_univ i)
  have h₁ := sum_erase_add (univ.erase i) f (mem_erase.mpr ⟨h.symm,mem_univ j⟩)
  linarith only [h₀,h₁]

theorem pair_sum {a b : Fin 5 → ℚ} {i j : Fin 5} (h : i ≠ j)
    (hp : b i+b j = a i+a j) (ho : ∀ k, k ≠ i → k ≠ j → b k = a k) :
    ∑ k, b k = ∑ k, a k := by
  rw [split_sum b h,split_sum a h,hp]
  congr 1
  apply sum_congr rfl
  intro k hk
  obtain ⟨hj,hi⟩ := mem_erase.mp hk
  exact ho _ (mem_erase.mp hi).1 hj

def Child (V W : Grid) (i j : Fin 5) (u : ℚ) : Prop :=
  ∀ k c, W k c = if k = i then u * V i c + (1-u) * V j c else V k c

theorem subcell {V W : Grid} {i j : Fin 5} {u : ℚ}
    (h : i ≠ j) (hu : 0 < u) (hw : Child V W i j u) (cw : Covers W)
    (a : Fin 5 → ℚ) (ha : ∀ k, 0 ≤ a k) (hone : ∑ k, a k = 1)
    (hj : a i ≤ u*(a i+a j)) : Admits (fun c => ∑ k, a k * V k c) := by
  let z := a i / u
  let b k := if k = i then z else if k = j then a i + a j - z else a k
  have hi : b i = z := by simp [b]
  have hj' : b j = a i+a j-z := by simp [b,h.symm]
  have ho (k : Fin 5) (hki : k ≠ i) (hkj : k ≠ j) : b k = a k := by
    simp [b,hki,hkj]
  have hb (k : Fin 5) : 0 ≤ b k := by
    by_cases hki : k = i
    · rw [hki,hi]
      exact div_nonneg (ha _) hu.le
    by_cases hkj : k = j
    · rw [hkj,hj']
      exact sub_nonneg.mpr ((div_le_iff₀ hu).mpr (by rwa [mul_comm]))
    rw [ho k hki hkj]
    exact ha _
  have hb1 : ∑ k, b k = 1 := (pair_sum h (by rw [hi,hj']; ring) ho).trans hone
  have eq : (fun c => ∑ k, b k * W k c) = fun c => ∑ k, a k * V k c := by
    funext c
    apply pair_sum (a := fun k => a k * V k c) (b := fun k => b k * W k c) h
    · rw [hi,hj',hw,hw,if_pos rfl,if_neg h.symm]
      have hz : z*u = a i := div_mul_cancel₀ _ hu.ne'
      linarith only [congrArg (fun y => y * (V i c - V j c)) hz]
    · intro k hki hkj
      rw [ho k hki hkj,hw,if_neg hki]
  rw [← eq]
  exact cw b hb hb1

theorem glue (V W U : Grid) (i j : Fin 5) (u : ℚ) (cw : Covers W) (cu : Covers U)
    (h : i ≠ j ∧ 0 < u ∧ u < 1 ∧ Child V W i j u ∧ Child V U j i (1-u)) :
    Covers V := by
  intro a ha one
  rcases le_total (a i) (u*(a i+a j)) with hl|hr
  · exact subcell h.1 h.2.1 h.2.2.2.1 cw a ha one hl
  · exact subcell h.1.symm (sub_pos.mpr h.2.2.1) h.2.2.2.2 cu a ha one
      (by linarith only [hr])
end HeavySix

/- The normalized, sorted masses lie in the initial simplex. -/
namespace HeavySix

def initial : Grid :=
  ![![4,0,0,0,0,2],![2,2,0,0,0,2],![4/3,4/3,4/3,0,0,2],
    ![1,1,1,1,0,2],![4/5,4/5,4/5,4/5,4/5,2]]

theorem convert_root (hc : Covers initial) : Certificate := by
  intro p hp htot h5 h1 h2 h3 h4
  let a : Fin 5 → ℚ :=
    ![(p 0-p 1)/4,(p 1-p 2)/2,3*(p 2-p 3)/4,p 3-p 4,5*p 4/4]
  have ha (i : Fin 5) : 0 ≤ a i := by
    have h0 := hp 4
    fin_cases i <;> norm_num [a] <;> linarith
  have hone : ∑ i, a i = 1 := by
    rw [Fin.sum_univ_five]
    change ((p 0-p 1)/4) + ((p 1-p 2)/2) + (3*(p 2-p 3)/4) + (p 3-p 4) + (5*p 4/4) = 1
    linarith only [htot]
  have eq : (fun c => ∑ i, a i*initial i c) = p := by
    funext c
    fin_cases c <;> rw [Fin.sum_univ_five]
    · change ((p 0-p 1)/4)*4 + ((p 1-p 2)/2)*2 + (3*(p 2-p 3)/4)*(4/3) + (p 3-p 4)*1 + (5*p 4/4)*(4/5) = p 0
      linarith only [htot,h5]
    · change ((p 0-p 1)/4)*0 + ((p 1-p 2)/2)*2 + (3*(p 2-p 3)/4)*(4/3) + (p 3-p 4)*1 + (5*p 4/4)*(4/5) = p 1
      linarith only [htot,h5]
    · change ((p 0-p 1)/4)*0 + ((p 1-p 2)/2)*0 + (3*(p 2-p 3)/4)*(4/3) + (p 3-p 4)*1 + (5*p 4/4)*(4/5) = p 2
      linarith only [htot,h5]
    · change ((p 0-p 1)/4)*0 + ((p 1-p 2)/2)*0 + (3*(p 2-p 3)/4)*0 + (p 3-p 4)*1 + (5*p 4/4)*(4/5) = p 3
      linarith only [htot,h5]
    · change ((p 0-p 1)/4)*0 + ((p 1-p 2)/2)*0 + (3*(p 2-p 3)/4)*0 + (p 3-p 4)*0 + (5*p 4/4)*(4/5) = p 4
      linarith only [htot,h5]
    · change ((p 0-p 1)/4)*2 + ((p 1-p 2)/2)*2 + (3*(p 2-p 3)/4)*2 + (p 3-p 4)*2 + (5*p 4/4)*2 = p 5
      linarith only [htot,h5]
  have h := hc a ha hone
  rwa [eq] at h

end HeavySix

namespace HeavySix
def grid0 : Grid := ![![4,0,0,0,0,2],![3,1,0,0,0,2],![2,1,1,0,0,2],![5/2,1/2,1/2,1/2,0,2],![2,1/2,1/2,1/2,1/2,2]]
def mask0 : Fin 13 → Finset (Fin 6) := ![{5},{3,5},{3,4,5},{2,5},{2,4},{2,3},{2,3,4},{1,4},{1,4,5},{1,3},{1,3,5},{1,2},{1,2,3,4}]
def piv0 : Fin 13 → Fin 6 := ![0,0,0,0,0,0,0,0,0,0,0,0,0]
def weights0 : Fin 5 → Fin 13 → ℚ := fun _ => ![1220004000,259989000,320005000,899999000,320006000,80012167,99986167,320003667,579994000,430003000,320005000,149991667,1333]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cover0 : Covers grid0 := by
  apply interp grid0 mask0 piv0 weights0
  unfold Valid pairOK
  decide +kernel

end HeavySix

namespace HeavySix
def grid1 : Grid := ![![5/2,1/2,1/2,1/2,0,2],![3,1,0,0,0,2],![2,1,1,0,0,2],![1,1,1,1,0,2],![2,1/2,1/2,1/2,1/2,2]]
def mask1 : Fin 36 → Finset (Fin 6) := ![{5},{4,5},{3,5},{3,5},{3,4,5},{3,4,5},{2,5},{2,5},{2,4,5},{2,4,5},{2,3},{2,3,4},{1,5},{1,5},{1,5},{1,4,5},{1,4,5},{1,4,5},{1,3},{1,3},{1,3,4},{1,2},{1,2},{1,2,4},{1,2,3},{1,2,3,4},{1,2,3,4},{0},{0,4},{0,3,4},{0,3,4},{0,3,4},{0,2},{0,2},{0,2,4},{0,2,4}]
def piv1 : Fin 36 → Fin 6 := ![0,0,0,1,0,1,0,1,0,1,0,0,0,2,3,0,2,3,0,5,0,0,5,0,5,0,5,5,5,1,2,5,1,3,1,5]
def weights1 : Fin 5 → Fin 36 → ℚ := ![![873493026,0,554226705,0,26179403,0,269903175,0,347914579,0,106384255,238225421,294714365,0,0,301686578,0,0,0,36032689,388303227,362596037,628910,0,122298068,0,31981157,0,58387144,0,0,21985070,0,0,0,24153498],![741956468,0,411838986,0,129395246,0,46203879,0,470604420,0,0,0,545409526,0,0,0,0,0,0,0,470604420,352021443,0,77373637,74686261,0,0,5180090,52021609,0,0,0,0,0,0,0],![784738164,0,316817233,0,545846713,0,823809717,0,0,0,0,40509271,504769299,0,0,307347715,0,0,283881231,0,4375069,252338339,57866909,276761509,33228831,279803912,0,57191425,37488877,0,0,0,253611141,0,229904700,151467866],![1299395348,0,674659393,671619285,263422494,13198785,594366698,548908400,361522624,106913295,5674619,0,266309414,599922509,379428928,451773476,9854551,92710123,345722231,0,114732346,483856481,0,0,7006393,451379740,0,0,67608313,450733862,152333686,177099044,188745652,376604168,216208428,188287982],![860671565,219567300,703100730,2522118,0,22124346,422806202,0,366413474,0,92752848,281455446,466894756,0,0,241737060,0,0,0,79957330,453238261,352133336,0,70951601,108991484,76000156,58072421,0,66285882,0,0,25702128,0,0,0,47106402]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cover1 : Covers grid1 := by
  apply interp grid1 mask1 piv1 weights1
  unfold Valid pairOK
  decide +kernel

end HeavySix

namespace HeavySix
def grid2 : Grid := ![![2,1/2,1/2,1/2,1/2,2],![3,1,0,0,0,2],![2,1,1,0,0,2],![1,1,1,1,0,2],![13/8,7/8,1/2,1/2,1/2,2]]
def mask2 : Fin 36 → Finset (Fin 6) := ![{5},{4,5},{4,5},{3,5},{3,5},{3,4,5},{3,4,5},{2,5},{2,5},{2,4,5},{2,3,4},{1,5},{1,5},{1,5},{1,4},{1,3},{1,3},{1,3,4},{1,2},{1,2},{1,2,4},{1,2,3},{1,2,3},{1,2,3,4},{1,2,3,4},{0},{0,4},{0,3,4},{0,3,4},{0,3,4},{0,2},{0,2,4},{0,2,4},{0,2,4},{0,2,3},{0,2,3}]
def piv2 : Fin 36 → Fin 6 := ![0,0,1,0,1,0,1,0,1,0,0,0,2,3,5,0,5,0,0,5,0,0,5,0,5,5,5,1,2,5,1,1,3,5,1,5]
def weights2 : Fin 5 → Fin 36 → ℚ := ![![559103186,407994093,0,688311455,6419859,141627092,0,474354698,101459428,311444615,6305828,804573690,0,0,0,0,0,294253389,201210606,0,143400699,0,83142971,338809810,12197520,0,106557692,250019312,0,38722587,0,97069502,0,63573652,0,210674392],![720361092,0,0,12425655,0,496036102,0,462169534,0,103963565,33953616,534195894,0,0,0,438346426,565710,0,140438214,0,278410378,0,39087826,42804482,0,0,65689028,0,0,0,0,0,0,0,0,0],![906798187,0,0,340505111,92927421,486523215,0,471677142,36945325,237169479,0,587656175,0,0,126703998,173749045,0,122350057,474424366,148157972,0,0,53014926,224402236,0,31369278,0,0,0,0,120706690,422113298,0,211130068,0,68022377],![1492109500,0,0,560927338,659597022,212626945,190907897,194794282,892448568,575553104,0,303882769,510470298,450099800,245415919,212331444,44714295,293771777,528807952,0,0,0,59063245,250307558,0,0,19730476,399873823,0,131225503,0,365214004,164821347,137203046,117976306,174386649],![1200084953,0,172859792,606786087,251697445,223175221,0,253731580,333632664,553166154,65920148,538425786,77295467,0,188798288,0,27120356,480860951,336378183,0,148565009,224453469,122218921,87688472,0,0,34254881,231578734,61099763,60468235,0,223518803,139222590,60984597,0,71557752]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cover2 : Covers grid2 := by
  apply interp grid2 mask2 piv2 weights2
  unfold Valid pairOK
  decide +kernel

end HeavySix

namespace HeavySix
def grid3 : Grid := ![![2,1/2,1/2,1/2,1/2,2],![13/8,7/8,1/2,1/2,1/2,2],![2,1,1,0,0,2],![1,1,1,1,0,2],![5/4,7/8,7/8,1/2,1/2,2]]
def mask3 : Fin 35 → Finset (Fin 6) := ![{5},{4,5},{4,5},{4,5},{3,5},{3,5},{3,5},{3,4,5},{3,4,5},{2,5},{2,5},{2,5},{2,5},{2,4},{2,3,4},{1,5},{1,5},{1,5},{1,5},{1,4},{1,3,4},{1,2},{1,2,4},{1,2,3,4},{0,3,4},{0,2,4},{0,2,4},{0,2,3},{0,2,3},{0,1},{0,1,4},{0,1,4},{0,1,4},{0,1,3},{0,1,3}]
def piv3 : Fin 35 → Fin 6 := ![0,0,1,2,0,1,2,0,2,0,1,3,4,5,0,0,2,3,4,5,0,0,0,0,2,3,5,1,4,2,2,3,5,2,4]
def weights3 : Fin 5 → Fin 35 → ℚ := fun _ => ![1385636988,389103189,293405499,93419433,214614995,782724880,296645650,261718936,144264892,434150297,433838819,374091637,45336493,207302360,123986585,390091595,391025222,697105097,34231351,1867657,149757946,150429939,162071997,459147614,77458666,164494884,622552,440106728,389556899,288705637,303568997,379040089,24635271,250538107,34177556]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cover3 : Covers grid3 := by
  apply interp grid3 mask3 piv3 weights3
  unfold Valid pairOK
  decide +kernel

end HeavySix

namespace HeavySix
def grid4 : Grid := ![![1,3/4,3/4,3/4,3/4,2],![1,9/11,8/11,8/11,8/11,2],![1,5/6,5/6,2/3,2/3,2],![1,1,1,1,0,2],![4/5,4/5,4/5,4/5,4/5,2]]
def mask4 : Fin 33 → Finset (Fin 6) := ![{4,5},{4,5},{4,5},{4,5},{3,5},{3,5},{3,5},{3,5},{2,5},{2,5},{2,5},{2,5},{2,3,4},{1,5},{1,5},{1,5},{1,3,4},{1,3,4},{1,2,4},{1,2,4},{1,2,3},{1,2,3},{0,5},{0,5},{0,3,4},{0,2,4},{0,2,4},{0,2,3},{0,2,3},{0,2,3},{0,1,3},{0,1,2},{0,1,2}]
def piv4 : Fin 33 → Fin 6 := ![0,1,2,3,0,1,2,4,0,1,3,4,0,0,3,4,0,2,0,3,0,4,1,3,1,1,3,1,4,5,4,4,5]
def weights4 : Fin 5 → Fin 33 → ℚ := fun _ => ![432388043,391692065,499869358,476048534,882098174,378192239,63659053,506482301,659479874,332727038,307921729,709009089,17040455,1155673414,252632522,284573610,449999941,238931070,429938456,193456972,168044244,450607806,855702682,511907275,49869418,46110078,374651609,565358645,242644022,43250957,178194473,61836922,90052598]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cover4 : Covers grid4 := by
  apply interp grid4 mask4 piv4 weights4
  unfold Valid pairOK
  decide +kernel

end HeavySix

namespace HeavySix
def grid5 : Grid := ![![1,3/4,3/4,3/4,3/4,2],![1,9/11,8/11,8/11,8/11,2],![5/4,7/8,7/8,1/2,1/2,2],![1,1,1,1,0,2],![1,5/6,5/6,2/3,2/3,2]]
def mask5 : Fin 32 → Finset (Fin 6) := ![{5},{4,5},{4,5},{4,5},{4,5},{3,5},{3,5},{3,5},{3,5},{2,5},{2,5},{2,5},{2,5},{2,3,4},{1,5},{1,5},{1,5},{1,5},{1,3,4},{1,2,4},{1,2,3},{1,2,3,4},{0},{0,3,4},{0,3,4},{0,2,3},{0,2,3},{0,1,4},{0,1,3},{0,1,3},{0,1,2},{0,1,2}]
def piv5 : Fin 32 → Fin 6 := ![0,0,1,2,3,0,1,2,4,0,1,3,4,0,0,2,3,4,0,0,0,0,5,1,2,1,4,2,2,4,3,5]
def weights5 : Fin 5 → Fin 32 → ℚ := fun _ => ![286927867,285538127,622068353,613178839,279212681,273400705,644660450,602724164,267075259,236833261,383829180,566156720,564473973,370059546,219891328,366887247,591151073,556421554,333477458,459021854,427684092,183420632,613766003,177583887,149891313,26494513,231107974,24425816,3407153,255926819,505915227,69313255]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cover5 : Covers grid5 := by
  apply interp grid5 mask5 piv5 weights5
  unfold Valid pairOK
  decide +kernel

end HeavySix

namespace HeavySix
def grid6 : Grid := ![![1,3/4,3/4,3/4,3/4,2],![13/8,7/8,1/2,1/2,1/2,2],![5/4,7/8,7/8,1/2,1/2,2],![1,1,1,1,0,2],![1,9/11,8/11,8/11,8/11,2]]
def mask6 : Fin 35 → Finset (Fin 6) := ![{5},{4,5},{4,5},{4,5},{4,5},{3,5},{3,5},{3,5},{3,5},{2,5},{2,5},{2,5},{2,5},{2,3,4},{1,5},{1,5},{1,5},{1,5},{1,3,4},{1,2,4},{1,2,3},{1,2,3,4},{0},{0,3,4},{0,3,4},{0,2,4},{0,2,3},{0,2,3},{0,2,3},{0,1,4},{0,1,3},{0,1,3},{0,1,3},{0,1,2},{0,1,2}]
def piv6 : Fin 35 → Fin 6 := ![0,0,1,2,3,0,1,2,4,0,1,3,4,0,0,2,3,4,0,0,0,0,5,1,2,3,1,4,5,2,2,4,5,3,5]
def weights6 : Fin 5 → Fin 35 → ℚ := fun _ => ![1031233002,539695778,487663494,372467130,400171597,469511374,513733794,416581234,362436937,524630504,441608177,461292189,349075315,174455021,470052598,397438447,444843461,371486743,273300619,316805565,103409757,433374633,101860400,45025853,146503146,60384181,237034210,383435485,10408176,243827837,172944820,269020005,48615206,361380901,69431557]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cover6 : Covers grid6 := by
  apply interp grid6 mask6 piv6 weights6
  unfold Valid pairOK
  decide +kernel

end HeavySix

namespace HeavySix
def grid7 : Grid := ![![2,1/2,1/2,1/2,1/2,2],![13/8,7/8,1/2,1/2,1/2,2],![5/4,7/8,7/8,1/2,1/2,2],![1,1,1,1,0,2],![1,3/4,3/4,3/4,3/4,2]]
def mask7 : Fin 35 → Finset (Fin 6) := ![{5},{4,5},{4,5},{4,5},{4,5},{3,5},{3,5},{3,5},{3,5},{2,5},{2,5},{2,5},{2,5},{2,3,4},{1,5},{1,5},{1,5},{1,5},{1,3,4},{1,2,4},{1,2,3},{1,2,3,4},{0,3,4},{0,3,4},{0,2,4},{0,2,4},{0,2,3},{0,2,3},{0,2,3},{0,1,4},{0,1,3},{0,1,3},{0,1,3},{0,1,2},{0,1,2}]
def piv7 : Fin 35 → Fin 6 := ![0,0,1,2,3,0,1,2,4,0,1,3,4,0,0,2,3,4,0,0,0,0,1,2,1,3,1,4,5,2,2,4,5,3,5]
def weights7 : Fin 5 → Fin 35 → ℚ := fun _ => ![1174517978,610867778,443202418,311673357,434254447,519221376,494808042,351714135,393102481,574868724,518487181,394968738,277099300,254836730,496503297,462729937,397562348,318622499,175415689,216492667,32641352,497498043,53868707,29198132,111545376,45797822,229352692,341796073,39861048,301975100,242164461,384938798,48862447,323374560,61505962]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cover7 : Covers grid7 := by
  apply interp grid7 mask7 piv7 weights7
  unfold Valid pairOK
  decide +kernel

end HeavySix

namespace HeavySix
def grid8 : Grid := ![![2,1,1,0,0,2],![3,1,0,0,0,2],![1,1,1,1/2,1/2,2],![1,1,1,1,0,2],![5/4,7/8,7/8,1/2,1/2,2]]
def mask8 : Fin 32 → Finset (Fin 6) := ![{5},{4,5},{4,5},{3,5},{3,5},{3,4,5},{3,4,5},{2,5},{2,5},{2,3,4},{1,5},{1,5},{1,5},{1,4},{1,3},{1,3,4},{1,2},{1,2,4},{1,2,3},{1,2,3,4},{1,2,3,4},{0,4},{0,3,4},{0,3,4},{0,3,4},{0,2},{0,2},{0,2,4},{0,2,4},{0,2,4},{0,2,3},{0,2,3}]
def piv8 : Fin 32 → Fin 6 := ![0,0,1,0,1,0,1,0,1,0,0,2,3,5,5,0,0,0,0,0,5,5,1,2,5,1,5,1,3,5,1,5]
def weights8 : Fin 5 → Fin 32 → ℚ := ![![531246846,385522905,0,366823972,32335755,468182407,69390833,868361899,25421069,0,825033152,0,0,0,14129827,209314181,583913320,154445425,0,161640756,0,0,0,0,0,448106722,143758123,0,0,0,0,0],![29285628,586788329,0,584539023,0,6298845,0,593087175,0,0,593087175,0,0,0,0,476933513,345421684,0,1124653,76519649,10368738,0,100005500,0,0,0,0,0,0,0,0,0],![872702136,870897147,357216800,911400136,647418270,216413167,12227816,1147561973,598150769,7469909,672120634,316310303,0,204730565,0,602004203,699675085,0,39378336,458269790,0,0,63650634,346270696,12539612,175742614,0,176009687,6000228,47217222,277134985,0],![946132316,853866684,97189007,800346128,272123034,153981840,286264364,993648876,790015999,0,536521970,531267204,95136821,181981841,175920315,515362872,632605991,0,14897167,395906956,0,0,201535450,229233994,0,159245633,0,0,0,0,717389911,30761736],![728105064,850810922,320931958,837714010,544714012,138214400,27544758,1006332021,561450298,31881925,592565887,312514154,0,132446839,41606997,522352639,618988703,14502729,0,437634321,0,12814831,79874332,335317931,0,0,0,237604661,0,0,254006782,31335183]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cover8 : Covers grid8 := by
  apply interp grid8 mask8 piv8 weights8
  unfold Valid pairOK
  decide +kernel

end HeavySix

namespace HeavySix
def grid9 : Grid := ![![5/4,7/8,7/8,1/2,1/2,2],![3,1,0,0,0,2],![1,1,1,1/2,1/2,2],![1,1,1,1,0,2],![13/8,7/8,1/2,1/2,1/2,2]]
def mask9 : Fin 34 → Finset (Fin 6) := ![{5},{4,5},{4,5},{3,5},{3,5},{3,4,5},{3,4,5},{2,5},{2,5},{2,3,4},{1,5},{1,5},{1,5},{1,5},{1,4},{1,3},{1,3,4},{1,2},{1,2},{1,2,4},{1,2,3},{1,2,3,4},{1,2,3,4},{0,4},{0,3},{0,3,4},{0,3,4},{0,3,4},{0,2},{0,2,4},{0,2,4},{0,2,4},{0,2,3},{0,2,3}]
def piv9 : Fin 34 → Fin 6 := ![0,0,1,0,1,0,1,0,1,0,0,2,3,4,5,5,0,0,5,0,0,0,5,5,5,1,2,5,1,1,3,5,1,5]
def weights9 : Fin 5 → Fin 34 → ℚ := ![![789896668,809821697,547790938,790023138,706811033,142738232,0,927909794,586360140,0,510577078,369985824,12607709,0,49812209,0,532087760,550861236,40156288,2690882,0,426804498,0,0,0,172899832,210615463,0,0,250346953,71908924,48593103,311272861,32391047],![172112678,475143996,0,475143996,0,114454208,0,563144121,79362249,52845466,543633822,0,0,0,0,0,422298530,291324831,0,103633669,82742470,0,15602194,0,0,0,0,0,0,0,0,0,0,0],![984734552,772087117,535231677,776003197,757991585,177984821,83549803,934585715,803684487,0,430449494,521448354,0,0,117254073,0,573136823,580483919,21577822,0,10879813,387755654,4770325,0,0,172119356,238207753,0,122116122,291430314,0,69530598,401975433,8939188],![1318426154,481572846,395170590,428866313,483804078,491302255,272948967,923733728,816320884,0,479551078,697556681,0,0,57407453,82340978,579996325,256966766,30564767,346804430,364496202,0,0,0,0,125628503,213142324,0,101853632,0,0,0,881231848,0],![389424181,874120294,359153833,869240517,428134846,0,0,874136895,386991629,27919618,614081801,327270959,6035096,8340549,27170841,0,465606507,398765557,0,85358124,88573786,350490411,0,14805667,5676580,209036305,325999322,19050066,0,57653927,0,0,97863151,0]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cover9 : Covers grid9 := by
  apply interp grid9 mask9 piv9 weights9
  unfold Valid pairOK
  decide +kernel

end HeavySix

namespace HeavySix
def grid10 : Grid := ![![1,5/6,5/6,2/3,2/3,2],![1,9/11,8/11,8/11,8/11,2],![1,1,1,1/2,1/2,2],![1,1,1,1,0,2],![4/5,4/5,4/5,4/5,4/5,2]]
def mask10 : Fin 37 → Finset (Fin 6) := ![{4,5},{4,5},{4,5},{4,5},{3,5},{3,5},{3,5},{3,4},{2,5},{2,5},{2,5},{2,5},{2,3,4},{1,5},{1,5},{1,5},{1,5},{1,4},{1,3,4},{1,3,4},{1,2,4},{1,2,3},{1,2,3},{0,5},{0,5},{0,5},{0,5},{0,3,4},{0,2,4},{0,2,3},{0,1,4},{0,1,3},{0,1,3},{0,1,3},{0,1,2},{0,1,2},{0,1,2}]
def piv10 : Fin 37 → Fin 6 := ![0,1,2,3,0,2,4,5,0,1,3,4,1,0,2,3,4,5,0,2,0,0,4,1,2,3,4,1,3,4,2,2,4,5,3,4,5]
def weights10 : Fin 5 → Fin 37 → ℚ := fun _ => ![439458689,446034855,480352763,395812370,648373032,725961836,412102739,2879293,519491810,214544549,585608878,323057933,87064687,541321739,574722464,205338204,635769445,16290369,320152988,315194071,267283621,180427756,307133446,230922295,577973896,551643120,310834794,122999844,441415662,202290024,208687197,487353261,138901409,31893983,282955550,132683994,23388787]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cover10 : Covers grid10 := by
  apply interp grid10 mask10 piv10 weights10
  unfold Valid pairOK
  decide +kernel

end HeavySix

namespace HeavySix
def grid11 : Grid := ![![1,5/6,5/6,2/3,2/3,2],![13/8,7/8,1/2,1/2,1/2,2],![1,1,1,1/2,1/2,2],![1,1,1,1,0,2],![1,9/11,8/11,8/11,8/11,2]]
def mask11 : Fin 32 → Finset (Fin 6) := ![{5},{4,5},{4,5},{4,5},{4,5},{3,5},{3,5},{3,5},{3,5},{2,5},{2,5},{2,5},{2,5},{2,3,4},{1,5},{1,5},{1,5},{1,5},{1,3,4},{1,2,4},{1,2,3},{1,2,3,4},{0},{0,3,4},{0,3,4},{0,2,3},{0,2,3},{0,1,4},{0,1,3},{0,1,3},{0,1,2},{0,1,2}]
def piv11 : Fin 32 → Fin 6 := ![0,0,1,2,3,0,1,2,4,0,1,3,4,0,0,2,3,4,0,0,0,0,5,1,2,1,4,2,4,5,3,5]
def weights11 : Fin 5 → Fin 32 → ℚ := fun _ => ![913487081,632933633,306737734,448301997,412024636,544453870,463108045,380411449,311668582,559499352,374767879,417428772,406340059,84438505,612573925,389840444,490845898,207993814,261897295,274071747,35702568,527300019,108974049,80771088,116665615,398356302,537512560,349220116,196645177,100356054,339860887,83320469]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cover11 : Covers grid11 := by
  apply interp grid11 mask11 piv11 weights11
  unfold Valid pairOK
  decide +kernel

end HeavySix

namespace HeavySix
def grid12 : Grid := ![![5/4,7/8,7/8,1/2,1/2,2],![13/8,7/8,1/2,1/2,1/2,2],![1,1,1,1/2,1/2,2],![1,1,1,1,0,2],![1,5/6,5/6,2/3,2/3,2]]
def mask12 : Fin 33 → Finset (Fin 6) := ![{5},{4,5},{4,5},{4,5},{3,5},{3,5},{3,5},{3,5},{3,4},{2,5},{2,5},{2,5},{2,5},{2,3,4},{1,5},{1,5},{1,5},{1,5},{1,4},{1,3,4},{1,2,4},{1,2,3,4},{0},{0,3,4},{0,2,4},{0,2,3},{0,2,3},{0,2,3},{0,1,4},{0,1,3},{0,1,3},{0,1,2},{0,1,2}]
def piv12 : Fin 33 → Fin 6 := ![0,0,1,2,0,1,2,4,5,0,1,3,4,0,0,2,3,4,5,0,0,0,5,2,1,1,4,5,2,2,4,3,5]
def weights12 : Fin 5 → Fin 33 → ℚ := fun _ => ![941465184,753793448,231922244,467676471,665410120,368518832,551751461,35621644,101829934,569446640,374337025,388537864,259703384,104202595,654794415,419689681,350645690,203758061,71472984,327738267,115304982,613855244,52369684,130727414,250658031,151721995,448979263,41143480,117573264,268611919,410478004,311302992,168341029]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cover12 : Covers grid12 := by
  apply interp grid12 mask12 piv12 weights12
  unfold Valid pairOK
  decide +kernel

end HeavySix

namespace HeavySix
def grid13 : Grid := ![![2,1,1,0,0,2],![3,1,0,0,0,2],![7/4,5/4,1,0,0,2],![1,1,1,1,0,2],![1,1,1,1/2,1/2,2]]
def mask13 : Fin 27 → Finset (Fin 6) := ![{5},{4,5},{4,5},{3,5},{3,5},{3,4,5},{3,4,5},{2,5},{2,5},{1},{1,4},{1,3},{1,3,4},{1,2},{1,2,4},{1,2,3},{1,2,3},{1,2,3,4},{1,2,3,4},{0,3,4},{0,2},{0,2},{0,2,4},{0,2,4},{0,2,3},{0,2,3},{0,2,3,4}]
def piv13 : Fin 27 → Fin 6 := ![0,0,1,0,1,0,1,0,1,5,5,5,0,0,0,0,5,0,5,1,1,5,1,5,1,5,5]
def weights13 : Fin 5 → Fin 27 → ℚ := ![![779867366,234476997,0,160569518,0,558508931,0,772546924,57673589,535705590,107013572,141417617,341490569,340485248,228828850,250153383,79006869,0,0,0,607876667,104979100,47785155,0,0,8281760,0],![228058057,553757909,0,495401463,166941557,0,0,522781571,176937560,700701577,0,0,359689468,185851750,137245881,166424104,0,0,27358364,252370393,0,0,0,0,0,0,0],![398219793,519002000,0,469220472,168012510,277327780,174738166,767500692,219483166,744214733,62610547,0,388513341,674575275,0,5769688,0,168881966,60405445,0,665529978,83091146,37342946,28567952,0,20033817,0],![699008952,1059091703,0,994070972,89992309,85472137,590889830,1060855054,699570194,898241887,1757613,0,638909396,690449020,38551768,0,0,383681156,49230148,0,149682000,0,63446132,0,538431840,159719120,0],![783784835,1010763316,41903272,973566178,215366359,115637275,455143380,1070515398,689197794,739288019,117701171,0,647341870,726705086,38551768,0,32472780,357085433,20748033,0,38826938,0,349317051,0,386381392,48098837,91647488]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cover13 : Covers grid13 := by
  apply interp grid13 mask13 piv13 weights13
  unfold Valid pairOK
  decide +kernel

end HeavySix

namespace HeavySix
def grid14 : Grid := ![![2,1,1,0,0,2],![7/4,5/4,1,0,0,2],![4/3,4/3,4/3,0,0,2],![1,1,1,1,0,2],![1,1,1,1/2,1/2,2]]
def mask14 : Fin 28 → Finset (Fin 6) := ![{5},{5},{5},{4,5},{4,5},{4,5},{3,5},{3,5},{3,5},{3,4,5},{2},{1},{1,2},{1,2,4},{1,2,3},{1,2,3,4},{0},{0,2},{0,2},{0,2,4},{0,2,3},{0,2,3,4},{0,1,4},{0,1,4},{0,1,3},{0,1,3},{0,1,3,4},{0,1,3,4}]
def piv14 : Fin 28 → Fin 6 := ![0,1,2,0,1,2,0,1,2,2,5,5,0,0,0,0,5,1,5,1,1,1,2,5,2,5,2,5]
def weights14 : Fin 5 → Fin 28 → ℚ := fun _ => ![744814297,520997910,673366503,555215931,578888818,232923475,555215931,578888818,232923475,316912255,437169648,333108001,432483470,128714547,128714547,482583209,223351888,494893808,19368726,66304209,66304209,506256096,66304209,33895270,66304209,33895270,348746515,30332976]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cover14 : Covers grid14 := by
  apply interp grid14 mask14 piv14 weights14
  unfold Valid pairOK
  decide +kernel

end HeavySix

namespace HeavySix
def grid15 : Grid := ![![1,9/11,8/11,8/11,8/11,2],![1,1,2/3,2/3,2/3,2],![1,1,1,1/2,1/2,2],![1,1,1,1,0,2],![4/5,4/5,4/5,4/5,4/5,2]]
def mask15 : Fin 37 → Finset (Fin 6) := ![{4,5},{4,5},{4,5},{4,5},{3,5},{3,5},{3,5},{3,5},{2,5},{2,5},{2,5},{2,5},{2,3,4},{1,5},{1,5},{1,5},{1,5},{1,3,4},{1,3,4},{1,2,4},{1,2,4},{1,2,3},{0,5},{0,5},{0,5},{0,5},{0,3,4},{0,2,4},{0,2,3},{0,2,3},{0,2,3},{0,1,4},{0,1,3},{0,1,3},{0,1,2},{0,1,2},{0,1,2}]
def piv15 : Fin 37 → Fin 6 := ![0,1,2,3,0,1,2,4,0,1,3,4,1,0,2,3,4,0,2,0,3,4,1,2,3,4,1,1,1,4,5,3,2,5,3,4,5]
def weights15 : Fin 5 → Fin 37 → ℚ := fun _ => ![734074209,42045116,689213511,334665164,533422027,395246351,512089933,334665164,365281303,252526772,492976414,626411949,73431365,778202744,435171347,544578793,185916553,452677246,349118850,374191922,269478879,35475605,460970441,226324771,378628580,530131713,134371260,44563474,290733205,546393859,43688043,60119890,253950305,5461005,385420996,206873873,19113519]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cover15 : Covers grid15 := by
  apply interp grid15 mask15 piv15 weights15
  unfold Valid pairOK
  decide +kernel

end HeavySix

namespace HeavySix
def grid16 : Grid := ![![3,1,0,0,0,2],![3/2,1,1/2,1/2,1/2,2],![1,1,1,1/2,1/2,2],![1,1,1,1,0,2],![13/8,7/8,1/2,1/2,1/2,2]]
def mask16 : Fin 35 → Finset (Fin 6) := ![{5},{4,5},{4,5},{3,5},{3,5},{3,4,5},{3,4,5},{2,5},{2,5},{2,3,4},{1,5},{1,5},{1,5},{1,5},{1,4},{1,3},{1,3,4},{1,2},{1,2},{1,2,4},{1,2,3},{1,2,3},{1,2,3,4},{1,2,3,4},{0},{0,3},{0,3,4},{0,3,4},{0,3,4},{0,2},{0,2,4},{0,2,4},{0,2,4},{0,2,3},{0,2,3}]
def piv16 : Fin 35 → Fin 6 := ![0,0,1,0,1,0,1,0,1,0,0,2,3,4,5,5,0,0,5,0,0,5,0,5,5,5,1,2,5,1,1,3,5,1,5]
def weights16 : Fin 5 → Fin 35 → ℚ := ![![84182124,539592657,0,539592657,0,52170731,0,584460830,21907673,0,574508395,0,0,0,0,0,338501418,380912086,0,13070322,0,0,167515674,12354418,0,0,100726698,0,0,29136106,0,0,0,0,0],![251685166,1019915122,259676526,1030065035,220055711,0,0,1021618641,241592891,30403213,867951447,239371386,0,0,0,3575916,555683951,449539433,0,112633771,87266673,10687286,371422172,3344825,0,0,207722495,228426676,17554757,15796236,0,0,0,53654606,0],![880886311,868255916,548297866,850042935,715554245,162682048,0,987888096,756656058,0,520993279,497139710,0,0,70327471,14018753,546932188,518477332,23420620,13856207,0,0,452563049,0,0,0,147516804,261600734,27929036,289160589,296589159,0,25222990,285378806,38845464],![1370973265,413076251,455604799,394863270,622861178,537343881,160763203,935142832,864856168,6304071,425384699,649426148,0,0,108630691,52321973,557500059,222795164,0,347878815,361477346,0,0,0,0,0,96923606,187843992,15949485,103205609,12443046,0,0,892283356,13622474],![716699613,543281984,402935224,546485068,393325972,342598991,0,893030762,274724107,53005802,635739725,196747976,45802529,58686892,0,0,492061834,53900033,49729598,414932015,425214857,0,0,0,6136032,1096738,240419762,253681118,0,0,72461632,54221016,0,45009774,8096863]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cover16 : Covers grid16 := by
  apply interp grid16 mask16 piv16 weights16
  unfold Valid pairOK
  decide +kernel

end HeavySix

namespace HeavySix
def grid17 : Grid := ![![13/8,7/8,1/2,1/2,1/2,2],![3/2,1,1/2,1/2,1/2,2],![1,1,1,1/2,1/2,2],![1,1,1,1,0,2],![1,9/11,8/11,8/11,8/11,2]]
def mask17 : Fin 34 → Finset (Fin 6) := ![{5},{4,5},{4,5},{4,5},{4,5},{3,5},{3,5},{3,5},{3,5},{2,5},{2,5},{2,5},{2,5},{2,4},{2,3},{2,3,4},{1,5},{1,5},{1,5},{1,5},{1,3,4},{1,2,4},{1,2,3},{1,2,3,4},{0},{0,3,4},{0,2,3},{0,2,3},{0,1,4},{0,1,3},{0,1,3},{0,1,3},{0,1,2},{0,1,2}]
def piv17 : Fin 34 → Fin 6 := ![0,0,1,2,3,0,1,2,4,0,1,3,4,5,5,0,0,2,3,4,0,0,0,0,5,2,1,4,2,2,4,5,3,5]
def weights17 : Fin 5 → Fin 34 → ℚ := fun _ => ![1007287062,615547208,389696044,330618714,428274829,530639310,500203733,326983033,333494931,552048570,481513934,386058482,332580455,17930602,13897095,173463247,533404525,418399186,458498246,263082658,281165172,290114566,14489114,486137970,84539074,86823558,396584021,451832567,352884249,64537721,274356359,80882803,382515413,58806473]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cover17 : Covers grid17 := by
  apply interp grid17 mask17 piv17 weights17
  unfold Valid pairOK
  decide +kernel

end HeavySix

namespace HeavySix
def grid18 : Grid := ![![3/2,1,1/2,1/2,1/2,2],![1,1,2/3,2/3,2/3,2],![1,1,1,1/2,1/2,2],![1,1,1,1,0,2],![1,9/11,8/11,8/11,8/11,2]]
def mask18 : Fin 36 → Finset (Fin 6) := ![{5},{4,5},{4,5},{4,5},{4,5},{3,5},{3,5},{3,5},{3,5},{3,4},{2,5},{2,5},{2,5},{2,5},{2,3},{2,3,4},{1,5},{1,5},{1,5},{1,5},{1,3,4},{1,2,4},{1,2,3},{1,2,3,4},{0},{0,3,4},{0,3,4},{0,2,3},{0,2,3},{0,2,3},{0,1,4},{0,1,3},{0,1,3},{0,1,3},{0,1,2},{0,1,2}]
def piv18 : Fin 36 → Fin 6 := ![0,0,1,2,3,0,1,2,4,5,0,1,3,4,5,0,0,2,3,4,0,0,0,0,5,1,2,1,4,5,2,2,4,5,3,5]
def weights18 : Fin 5 → Fin 36 → ℚ := fun _ => ![867111815,551243331,324783454,410418995,495271419,410725173,532090577,341106260,389242606,9140400,480753542,488579430,417722264,387593820,2523769,91555717,478078086,466244671,530891788,245561163,315122808,374875912,93718972,421194952,190821427,28098251,103179358,364221135,458313427,36029441,335922623,80900940,257061831,67475603,293887376,45159933]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cover18 : Covers grid18 := by
  apply interp grid18 mask18 piv18 weights18
  unfold Valid pairOK
  decide +kernel

end HeavySix

namespace HeavySix
def grid19 : Grid := ![![3,1,0,0,0,2],![3/2,1,1/2,1/2,1/2,2],![7/4,5/4,1,0,0,2],![1,1,1,1,0,2],![1,1,1,1/2,1/2,2]]
def mask19 : Fin 26 → Finset (Fin 6) := ![{5},{4,5},{4,5},{3,5},{3,5},{3,4,5},{3,4,5},{2,5},{2,5},{1},{1,3,4},{1,2},{1,2,4},{1,2,4},{1,2,3},{1,2,3},{1,2,3,4},{1,2,3,4},{0},{0,3,4},{0,2},{0,2},{0,2,4},{0,2,3},{0,2,3},{0,2,3,4}]
def piv19 : Fin 26 → Fin 6 := ![0,0,1,0,1,0,1,0,1,5,0,0,0,5,0,5,0,5,5,1,1,5,1,1,5,5]
def weights19 : Fin 5 → Fin 26 → ℚ := ![![390845829,506924624,56764640,447221463,219735013,0,199533537,455007084,434271434,423862520,460243483,391225428,0,0,0,0,0,0,1473957,199163263,85455424,0,0,0,0,0],![932762657,505539123,347743805,456595369,421159437,287308946,262983091,726116771,710823843,530067729,457287849,37682021,401678866,0,350045260,0,0,0,15407141,305121335,7261642,0,162184943,344247490,0,57499691],![940036264,191677276,386105746,151369924,441513985,481304514,86278508,621316714,529487224,506343292,214715172,147906190,322124195,0,362317440,0,0,0,0,0,542510625,10131619,170169340,0,5110273,127202196],![834519723,965479277,110896547,913727952,175434454,0,710836594,895940408,891272009,837721234,537182388,532459784,55439859,12786582,57032485,6511010,388540835,1709396,0,142962700,160164541,0,81877084,811719223,0,8528846],![846427255,979447407,160219579,927696082,221263876,0,644002034,909724909,887333393,803496444,554337597,577847202,63646523,4528767,19155873,0,386607866,12993019,0,120344423,20948683,0,387069833,583169961,0,34360521]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cover19 : Covers grid19 := by
  apply interp grid19 mask19 piv19 weights19
  unfold Valid pairOK
  decide +kernel

end HeavySix

namespace HeavySix
def grid20 : Grid := ![![3/2,1,1/2,1/2,1/2,2],![1,1,2/3,2/3,2/3,2],![7/4,5/4,1,0,0,2],![1,1,1,1,0,2],![1,1,1,1/2,1/2,2]]
def mask20 : Fin 34 → Finset (Fin 6) := ![{5},{4,5},{4,5},{4,5},{3,5},{3,5},{3,5},{2,5},{2,5},{2,5},{2,4},{2,3},{2,3,4},{1},{1,3,4},{1,3,4},{1,2,4},{1,2,3},{1,2,3,4},{1,2,3,4},{0},{0,3,4},{0,2},{0,2,4},{0,2,3},{0,2,3},{0,2,3,4},{0,2,3,4},{0,1},{0,1,4},{0,1,4},{0,1,4},{0,1,3},{0,1,3}]
def piv20 : Fin 34 → Fin 6 := ![0,0,1,2,0,1,2,0,1,3,5,5,5,5,0,5,0,0,0,5,5,1,5,1,1,5,1,5,5,2,3,5,2,5]
def weights20 : Fin 5 → Fin 34 → ℚ := ![![868190706,466822852,590968607,0,681844028,485127181,255180074,645313154,192865807,0,222807731,18929151,0,545182387,75078667,0,278171797,507960930,177219209,56199318,0,126133781,0,163308525,0,0,0,191797401,0,425482364,0,119474608,0,120790837],![1133616520,449243098,730373562,141470206,836974816,407534141,510706513,553096125,249978296,115333311,315641321,105944758,0,668685167,148108882,0,229368030,688974757,198153128,0,22091584,437760885,0,437802095,323544306,0,77027461,36209260,0,277838154,156601390,0,0,0],![674978121,358119911,578922420,0,766900967,227797046,48260961,617110602,0,0,188792440,0,36025625,567588305,0,0,206365478,693634022,0,0,0,0,0,791378627,108620873,0,0,0,56479717,225407114,0,0,90220114,0],![385733868,580724148,567559636,0,942738352,343545123,297239847,633795874,465379614,167213823,211090462,16728402,0,497329068,51669409,0,86697242,627658647,101538864,54336884,343319192,0,57755160,239094488,318854360,38583172,0,213835248,0,414143217,0,0,502256692,204100810],![778002619,523298958,740333110,72893373,994871810,360115971,421584161,778160579,277346414,71292848,260699919,0,0,586179741,77047433,18435760,186905151,761800072,237314603,0,58947649,141948832,50991746,419618317,261160515,0,0,118161185,0,323984069,0,107975839,185218721,9982595]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cover20 : Covers grid20 := by
  apply interp grid20 mask20 piv20 weights20
  unfold Valid pairOK
  decide +kernel

end HeavySix

namespace HeavySix
def grid21 : Grid := ![![7/4,5/4,1,0,0,2],![1,1,2/3,2/3,2/3,2],![7/6,7/6,1,1/3,1/3,2],![1,1,1,1,0,2],![1,1,1,1/2,1/2,2]]
def mask21 : Fin 32 → Finset (Fin 6) := ![{5},{4,5},{4,5},{4,5},{3,5},{3,5},{3,5},{2,5},{2,5},{2,4},{2,3},{1},{1,3,4},{1,3,4},{1,2,4},{1,2,3},{1,2,3,4},{1,2,3,4},{0},{0,3,4},{0,2},{0,2,4},{0,2,3},{0,2,3},{0,2,3,4},{0,2,3,4},{0,1},{0,1,4},{0,1,4},{0,1,4},{0,1,3},{0,1,3}]
def piv21 : Fin 32 → Fin 6 := ![0,0,1,2,0,1,2,0,1,5,5,5,0,5,0,0,0,5,5,1,5,1,1,5,1,5,5,2,3,5,2,5]
def weights21 : Fin 5 → Fin 32 → ℚ := ![![241309110,225997345,818611090,0,793833566,11347736,396605589,101286131,250391052,169776073,0,554308671,0,0,182737846,717261654,0,0,431087183,0,0,870002054,29997446,0,0,0,39100428,349445703,0,0,430722386,0],![878224795,474976788,670205463,165305363,747360225,497811472,749267047,590067803,305144615,326767904,33189563,654472575,26494604,0,206514927,554896134,227008364,0,158819633,613542921,0,537505862,440919255,0,13276733,23209608,0,172743876,147380921,0,0,0],![0,360233938,837559374,107804522,847713025,104714367,609168671,520550510,388405885,136355053,0,595145987,49911254,0,198779929,659661897,0,85229398,524038318,73861864,0,683389443,158688470,0,0,79365673,0,291094407,0,21885640,329862947,40323851],![0,622506317,535130860,20629928,842204816,72886979,578205306,507389808,620837096,195458127,92899327,578124649,18532129,0,0,607461555,0,108852617,577407344,179095573,0,723397439,346578901,92993557,0,128233771,0,0,0,0,341274270,217965120],![251647139,444904254,859324056,124228449,840678217,211049264,648637505,638171455,454272609,172148765,17556591,578233815,0,14965535,177602063,732084458,0,97673510,420070180,329024340,20656655,686005682,182165412,0,0,97774569,0,278166683,0,0,192248614,55815278]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cover21 : Covers grid21 := by
  apply interp grid21 mask21 piv21 weights21
  unfold Valid pairOK
  decide +kernel

end HeavySix

namespace HeavySix
def grid22 : Grid := ![![7/4,5/4,1,0,0,2],![7/6,7/6,1,1/3,1/3,2],![4/3,4/3,4/3,0,0,2],![1,1,1,1,0,2],![1,1,1,1/2,1/2,2]]
def mask22 : Fin 27 → Finset (Fin 6) := ![{5},{5},{5},{4,5},{4,5},{4,5},{3,5},{3,5},{3,5},{3,4,5},{2},{1},{1,2},{1,2,4},{1,2,3},{1,2,3,4},{0},{0,2},{0,2,4},{0,2,3},{0,2,3,4},{0,1},{0,1,4},{0,1,4},{0,1,3},{0,1,3},{0,1,3,4}]
def piv22 : Fin 27 → Fin 6 := ![0,1,2,0,1,2,0,1,2,2,5,5,0,0,0,0,5,1,1,1,1,5,2,5,2,5,2]
def weights22 : Fin 5 → Fin 27 → ℚ := fun _ => ![474794795,474794795,756494974,589621305,589621305,181860450,589621305,589621305,181860450,323333564,430821288,346684127,457791355,94805319,94805319,505194014,346684127,457791355,94805319,94805319,505194014,11079561,94805319,31134085,94805319,31134085,358498553]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cover22 : Covers grid22 := by
  apply interp grid22 mask22 piv22 weights22
  unfold Valid pairOK
  decide +kernel

end HeavySix

namespace HeavySix
def grid23 : Grid := ![![3,1,0,0,0,2],![2,2,0,0,0,2],![7/4,5/4,1,0,0,2],![1,1,1,1,0,2],![3/2,1,1/2,1/2,1/2,2]]
def mask23 : Fin 34 → Finset (Fin 6) := ![{5},{5},{4,5},{4,5},{3,5},{3,5},{3,4,5},{3,4,5},{2,5},{2,5},{2,4,5},{2,4,5},{1},{1,4},{1,3},{1,3},{1,3,4},{1,2},{1,2,4},{1,2,3},{1,2,3},{1,2,3,4},{1,2,3,4},{0,4},{0,3},{0,3,4},{0,2},{0,2},{0,2,4},{0,2,4},{0,2,3},{0,2,3},{0,2,3,4},{0,2,3,4}]
def piv23 : Fin 34 → Fin 6 := ![0,1,0,1,0,1,0,1,0,1,0,1,5,5,0,5,0,0,0,0,5,0,5,5,1,1,1,5,1,5,1,5,1,5]
def weights23 : Fin 5 → Fin 34 → ℚ := ![![574677159,0,109146995,0,186530182,26358287,351641931,0,578002734,0,0,0,850384055,22024260,417275170,14412041,69327789,28200317,313467401,0,0,71728822,0,12841344,0,0,0,0,0,0,74322812,0,0,0],![303896751,652761655,0,13428293,417686932,250888819,118746451,112677297,0,249443499,563826079,86729922,434069516,0,74864383,0,460889517,351430828,222798651,0,0,0,0,9182916,153625634,207686235,312772634,0,0,0,2593990,0,0,0],![930132575,783518630,0,94393359,353915285,185525792,437885851,114255897,410831830,204926848,408993122,0,307672613,25290484,0,375632,390159998,372360704,208331408,237418302,36336053,91541249,15614008,0,0,13338953,74184287,115619838,342649582,4721495,0,0,0,0],![1718374656,1506786641,11123008,293212359,308887256,592378375,863482702,0,829778597,267538135,361422507,270758424,0,0,293212359,0,408140823,0,794040217,452029618,56336480,0,0,0,0,212917100,0,70501336,91688501,0,117450240,35506749,282089350,0],![1235701031,970782184,0,199019529,404123671,185464716,506138500,113401477,557452319,236993687,377565515,0,188485508,16826454,194261696,12082034,402298580,0,608845101,285247251,98144102,0,0,21175514,0,136280199,10772357,35585288,74680177,37034083,191925957,16464261,0,85817367]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cover23 : Covers grid23 := by
  apply interp grid23 mask23 piv23 weights23
  unfold Valid pairOK
  decide +kernel

end HeavySix

namespace HeavySix
def grid24 : Grid := ![![3/2,1,1/2,1/2,1/2,2],![2,2,0,0,0,2],![7/4,5/4,1,0,0,2],![1,1,1,1,0,2],![5/4,5/4,1/2,1/2,1/2,2]]
def mask24 : Fin 35 → Finset (Fin 6) := ![{5},{5},{4,5},{4,5},{3,5},{3,5},{3,4,5},{3,4,5},{2,5},{2,5},{2,4,5},{2,4,5},{1},{1,4},{1,3},{1,3},{1,3,4},{1,3,4},{1,2},{1,2,4},{1,2,3},{1,2,3},{1,2,3,4},{0,4},{0,3},{0,3,4},{0,3,4},{0,2},{0,2},{0,2,4},{0,2,4},{0,2,3},{0,2,3},{0,2,3,4},{0,2,3,4}]
def piv24 : Fin 35 → Fin 6 := ![0,1,0,1,0,1,0,1,0,1,0,1,5,5,0,5,0,5,0,0,0,5,0,5,1,1,5,1,5,1,5,1,5,1,5]
def weights24 : Fin 5 → Fin 35 → ℚ := ![![1009321802,902656933,252851308,286345319,469338844,232217862,319210817,162247916,808518538,111199374,235123685,0,206831390,18856228,283605525,13083589,328825951,0,0,693160460,303788433,120888283,0,4344924,0,83232923,19840981,0,0,14398815,0,0,0,183562607,100414708],![192792339,974081697,0,0,282772864,89461689,220188058,307576890,437188044,106105657,319242994,0,322773067,0,502960921,0,0,0,135967598,516098843,0,0,0,0,24804027,372234552,0,195750760,0,0,0,0,0,0,0],![811105550,620425612,212921563,207322155,171709943,226012117,579073577,73146041,985858244,0,28319260,0,317597510,0,362071441,56598150,0,0,330906222,341511659,0,0,309422108,0,0,0,0,0,40769402,280962763,7450541,0,4529846,46153315,48003678],![1743860405,1581691060,0,218307940,475343255,595925935,647107810,34821300,740912350,103186106,576718517,323043433,0,0,0,0,585579997,0,218307940,623496951,580601403,26477170,0,0,0,314181953,0,0,56138595,58432159,0,54527008,70207504,218307940,0],![884555286,1193425904,348553726,220415670,840764517,132240107,0,259820199,561685267,184936171,549376870,0,44618312,32535252,209810413,64828088,496098923,14690373,526842559,359160227,0,169297495,141486487,0,0,124587342,0,0,0,1350114,0,36702668,22853503,224138990,91207327]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cover24 : Covers grid24 := by
  apply interp grid24 mask24 piv24 weights24
  unfold Valid pairOK
  decide +kernel

end HeavySix

namespace HeavySix
def grid25 : Grid := ![![3/2,1,1/2,1/2,1/2,2],![5/4,5/4,1/2,1/2,1/2,2],![7/4,5/4,1,0,0,2],![1,1,1,1,0,2],![1,1,2/3,2/3,2/3,2]]
def mask25 : Fin 32 → Finset (Fin 6) := ![{5},{4,5},{4,5},{4,5},{3,5},{3,5},{3,5},{2,5},{2,5},{2,5},{2,4},{2,3},{1},{1,3,4},{1,3,4},{1,2,4},{1,2,3},{1,2,3,4},{1,2,3,4},{0},{0,3,4},{0,2,4},{0,2,3},{0,2,3,4},{0,2,3,4},{0,1},{0,1,4},{0,1,4},{0,1,4},{0,1,3},{0,1,3},{0,1,3}]
def piv25 : Fin 32 → Fin 6 := ![0,0,1,2,0,1,2,0,1,3,5,5,5,0,5,0,0,0,5,5,1,1,1,1,5,5,2,3,5,2,4,5]
def weights25 : Fin 5 → Fin 32 → ℚ := ![![718971695,427612436,573669964,0,938917556,287290389,0,692871143,166907369,0,246828828,21381337,609657012,114347350,0,209554808,539519812,93833320,114729174,0,222045618,423475655,21974462,0,99162575,0,0,0,167170909,0,0,91667348],![745234283,426746235,667796052,0,946235861,291883233,106417127,709042920,197173754,18611988,207439013,86446230,693160108,0,0,69289996,509956297,367100652,12763624,0,328568672,546991589,100408395,0,55008838,0,119150122,159004438,49668969,0,8685233,101028528],![529562650,320168574,607475477,123630680,759210632,175586037,124426274,655506678,0,0,178364485,21871508,545806417,72743564,0,246321769,673543594,0,0,0,0,698289133,62649327,0,0,137758244,292626262,0,1150092,38961125,0,10301820],![745678590,474421295,874848398,0,1050283931,191214341,143434277,698236730,359935241,319391895,119792303,135496315,421740674,0,7462929,139053054,670410674,63213952,0,235462370,0,629969439,238826533,0,278277606,0,0,0,0,486175454,0,259220901],![1096583626,428239918,749038891,133798287,970694308,268321643,537832064,655029345,97615890,318864480,308856289,57684108,704789670,83174406,0,96303760,730636435,300579002,0,0,420587698,574243289,249381037,112799480,0,0,161284385,198531886,56282553,17007946,0,0]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cover25 : Covers grid25 := by
  apply interp grid25 mask25 piv25 weights25
  unfold Valid pairOK
  decide +kernel

end HeavySix

namespace HeavySix
def grid26 : Grid := ![![7/4,5/4,1,0,0,2],![2,2,0,0,0,2],![3/2,3/2,1,0,0,2],![1,1,1,1,0,2],![5/4,5/4,1/2,1/2,1/2,2]]
def mask26 : Fin 34 → Finset (Fin 6) := ![{5},{5},{4,5},{4,5},{3,5},{3,5},{3,4,5},{3,4,5},{2,5},{2,5},{2,4,5},{2,4,5},{1},{1,3},{1,3},{1,3,4},{1,2},{1,2,4},{1,2,3},{1,2,3},{1,2,3,4},{0},{0,4},{0,3},{0,3,4},{0,3,4},{0,2},{0,2},{0,2,4},{0,2,4},{0,2,3},{0,2,3},{0,2,3,4},{0,2,3,4}]
def piv26 : Fin 34 → Fin 6 := ![0,1,0,1,0,1,0,1,0,1,0,1,5,0,5,0,0,0,0,5,5,5,5,1,1,5,1,5,1,5,1,5,1,5]
def weights26 : Fin 5 → Fin 34 → ℚ := ![![1183230327,250979922,139021760,47590294,0,144247084,391197363,384277164,533977594,178405561,159180770,0,400274974,292038282,129206491,124702614,581795895,410931192,0,0,0,0,0,0,0,0,0,0,208499116,32950214,0,131338742,42407273,181909247],![391512666,1320486847,0,0,122429314,135873782,228278407,343638371,684059020,0,119198323,0,0,397227472,0,0,34157250,564138953,0,0,0,0,0,197949181,328082722,0,132967692,0,0,0,0,0,0,0],![1080183534,186841377,62705058,227819593,0,482518724,361175007,228252095,523402263,263790249,208154438,0,408997207,285850538,0,15222575,575769818,435078310,0,0,48556688,0,0,0,282733219,0,71962905,127729581,138673918,65911966,0,90298701,89610078,118698081],![1726339319,1575879058,16895306,224119942,185705035,737778605,646806659,216227436,1104049342,0,303564829,392384829,0,0,0,213878808,99051936,744940333,651241093,0,0,28382188,0,125068006,499301070,0,0,0,117758848,0,27777786,63621375,207224636,0],![878981052,1326379707,237515330,142831380,620931051,238146596,57164359,346427352,759254439,0,356231842,213540522,90452446,0,7142142,332868355,180512222,408940679,412333374,154547796,0,5082066,9253667,174740359,276824289,91869584,1734613,0,315336397,0,0,0,0,91218600]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cover26 : Covers grid26 := by
  apply interp grid26 mask26 piv26 weights26
  unfold Valid pairOK
  decide +kernel

end HeavySix

namespace HeavySix
def grid27 : Grid := ![![7/4,5/4,1,0,0,2],![5/4,5/4,1/2,1/2,1/2,2],![3/2,3/2,1,0,0,2],![1,1,1,1,0,2],![1,1,2/3,2/3,2/3,2]]
def mask27 : Fin 32 → Finset (Fin 6) := ![{5},{5},{4,5},{4,5},{4,5},{3,5},{3,5},{3,5},{2,5},{2,5},{2,5},{2,4},{2,3},{1},{1,3,4},{1,3,4},{1,2,4},{1,2,3},{1,2,3,4},{1,2,3,4},{0},{0,3,4},{0,2,4},{0,2,3},{0,2,3,4},{0,2,3,4},{0,1},{0,1,4},{0,1,4},{0,1,4},{0,1,3},{0,1,3}]
def piv27 : Fin 32 → Fin 6 := ![0,1,0,1,2,0,1,2,0,1,3,5,5,5,0,5,0,0,0,5,5,1,1,1,1,5,5,2,3,5,2,5]
def weights27 : Fin 5 → Fin 32 → ℚ := ![![551943759,0,732603082,0,0,515452159,678546146,0,704452572,0,0,253474323,19390039,523410483,0,0,514652405,377732014,0,14659947,0,0,228260985,607764506,0,0,122346228,101335614,0,97212407,0,0],![710222482,660538535,706478156,518474214,0,571622801,734004229,18618394,759042560,363828655,0,119859205,57074250,182983651,0,0,415411261,147787605,317947018,44342111,32893916,141830194,103825517,279427216,280369730,35358661,0,165415053,7115078,97390270,0,188054447],![611209201,35787130,729967686,198801355,54623396,444732381,638667906,0,701538867,45032547,0,176111021,86092104,524554724,0,0,550841695,349157805,0,0,0,0,377927346,522072154,0,0,105640164,227719448,0,0,8285988,57985515],![537606714,0,656731045,649782288,0,585519640,749556072,107173803,630534684,441219706,150693569,145991064,154043422,545074313,0,1566235,468262364,445817078,237413993,32798865,252960628,92111246,224313754,508326902,0,117378226,0,0,0,29692577,514742774,220591854],![1041414229,539664158,730142575,617223465,154964844,677468087,716385497,407114101,633945430,479956933,278231949,187949414,0,288873402,88567112,0,400364558,412127029,350685895,0,0,86166041,135604650,425628026,383109366,0,0,308042268,140904150,108222123,0,125976099]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cover27 : Covers grid27 := by
  apply interp grid27 mask27 piv27 weights27
  unfold Valid pairOK
  decide +kernel

end HeavySix

namespace HeavySix
def grid28 : Grid := ![![7/4,5/4,1,0,0,2],![3/2,3/2,1,0,0,2],![7/6,7/6,1,1/3,1/3,2],![1,1,1,1,0,2],![1,1,2/3,2/3,2/3,2]]
def mask28 : Fin 34 → Finset (Fin 6) := ![{5},{5},{4,5},{4,5},{4,5},{3,5},{3,5},{3,5},{2,5},{2,5},{2,5},{2,4},{2,3},{1},{1,4},{1,3,4},{1,2,4},{1,2,3},{1,2,3,4},{1,2,3,4},{0},{0,3,4},{0,2},{0,2,4},{0,2,3},{0,2,3},{0,2,3,4},{0,2,3,4},{0,1},{0,1,4},{0,1,4},{0,1,4},{0,1,3},{0,1,3}]
def piv28 : Fin 34 → Fin 6 := ![0,1,0,1,2,0,1,2,0,1,3,5,5,5,5,0,0,0,0,5,5,1,5,1,1,5,1,5,5,2,3,5,2,5]
def weights28 : Fin 5 → Fin 34 → ℚ := ![![196415346,0,839251771,123815030,0,436252335,692915437,150321603,739368930,0,0,75898659,0,505825999,0,0,761310834,124232128,0,26788686,262463639,0,0,209864281,577021500,0,0,0,66644676,108013884,0,9709934,0,211513083],![240050510,0,725452052,350835932,0,367204754,655614881,186737137,645916023,27052879,0,78689422,34501021,529032125,0,0,708751230,191248270,0,0,301609183,0,0,384946951,515052549,0,0,0,32412564,142750907,0,0,0,249917139],![177741327,0,828423276,398525803,136365445,465512123,605517277,428214652,703160805,351974135,0,87763829,16924865,534168244,33538357,54168909,604075969,301149688,115636032,45884076,342903521,9421217,0,364526772,563387031,0,0,62958028,0,152794808,0,52416086,7011125,227704768],![320999853,0,733900639,533444020,0,345347633,653927255,426852837,420007470,617040242,295188864,142502285,107667415,566014669,0,1561672,606535618,389874132,0,205035141,299165684,64466949,75090439,81155828,414526831,69061187,0,116035275,0,0,0,0,310263890,311881037],![622279720,746394858,824309568,749546523,89829629,504794610,638875759,773438746,513059641,734218397,172473812,89989377,0,123285763,0,15561422,476359749,355195279,326010579,0,232089475,0,0,194083440,286902394,0,516586562,0,0,231110115,245414589,48822582,0,249634589]]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cover28 : Covers grid28 := by
  apply interp grid28 mask28 piv28 weights28
  unfold Valid pairOK
  decide +kernel

end HeavySix

namespace HeavySix
def grid29 : Grid := ![![7/4,5/4,1,0,0,2],![3/2,3/2,1,0,0,2],![4/3,4/3,4/3,0,0,2],![1,1,1,1,0,2],![7/6,7/6,1,1/3,1/3,2]]
def mask29 : Fin 26 → Finset (Fin 6) := ![{5},{5},{5},{4,5},{4,5},{4,5},{3,5},{3,5},{3,5},{3,4,5},{2},{2,4},{1},{1,2},{1,2,4},{1,2,3},{1,2,3,4},{0},{0,2},{0,2,3},{0,2,3,4},{0,1},{0,1},{0,1,4},{0,1,3},{0,1,3,4}]
def piv29 : Fin 26 → Fin 6 := ![0,1,2,0,1,2,0,1,2,1,5,5,5,0,0,0,0,5,1,1,1,2,5,2,5,2]
def weights29 : Fin 5 → Fin 26 → ℚ := fun _ => ![574789128,755789834,459727866,489626972,308626266,478627558,589621305,236037704,505194014,353583601,381416688,49404599,346684127,295528851,257067822,288028998,311970336,346684127,552596674,30961175,569038158,63844144,42213645,30961175,31134085,453303873]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem cover29 : Covers grid29 := by
  apply interp grid29 mask29 piv29 weights29
  unfold Valid pairOK
  decide +kernel

end HeavySix

/- Assemble the thirty simplex profiles. -/
namespace HeavySix

def baseLLL : Grid := ![![4,0,0,0,0,2],![3,1,0,0,0,2],![2,1,1,0,0,2],![1,1,1,1,0,2],![2,1/2,1/2,1/2,1/2,2]]

theorem patchLLL : Covers baseLLL := by
  apply glue baseLLL grid0 grid1 3 0 (1/2) cover0 cover1
  unfold Child
  decide +kernel

def baseLLRRRLL : Grid := ![![1,3/4,3/4,3/4,3/4,2],![1,9/11,8/11,8/11,8/11,2],![5/4,7/8,7/8,1/2,1/2,2],![1,1,1,1,0,2],![4/5,4/5,4/5,4/5,4/5,2]]

theorem patchLLRRRLL : Covers baseLLRRRLL := by
  apply glue baseLLRRRLL grid4 grid5 2 4 (4/9) cover4 cover5
  unfold Child
  decide +kernel

def baseLLRRRL : Grid := ![![1,3/4,3/4,3/4,3/4,2],![13/8,7/8,1/2,1/2,1/2,2],![5/4,7/8,7/8,1/2,1/2,2],![1,1,1,1,0,2],![4/5,4/5,4/5,4/5,4/5,2]]

theorem patchLLRRRL : Covers baseLLRRRL := by
  apply glue baseLLRRRL baseLLRRRLL grid6 1 4 (8/33) patchLLRRRLL cover6
  unfold Child
  decide +kernel

def baseLLRRR : Grid := ![![2,1/2,1/2,1/2,1/2,2],![13/8,7/8,1/2,1/2,1/2,2],![5/4,7/8,7/8,1/2,1/2,2],![1,1,1,1,0,2],![4/5,4/5,4/5,4/5,4/5,2]]

theorem patchLLRRR : Covers baseLLRRR := by
  apply glue baseLLRRR baseLLRRRL grid7 0 4 (1/6) patchLLRRRL cover7
  unfold Child
  decide +kernel

def baseLLRR : Grid := ![![2,1/2,1/2,1/2,1/2,2],![13/8,7/8,1/2,1/2,1/2,2],![2,1,1,0,0,2],![1,1,1,1,0,2],![4/5,4/5,4/5,4/5,4/5,2]]

theorem patchLLRR : Covers baseLLRR := by
  apply glue baseLLRR grid3 baseLLRRR 4 2 (5/8) cover3 patchLLRRR
  unfold Child
  decide +kernel

def baseLLR : Grid := ![![2,1/2,1/2,1/2,1/2,2],![3,1,0,0,0,2],![2,1,1,0,0,2],![1,1,1,1,0,2],![4/5,4/5,4/5,4/5,4/5,2]]

theorem patchLLR : Covers baseLLR := by
  apply glue baseLLR grid2 baseLLRR 4 1 (5/8) cover2 patchLLRR
  unfold Child
  decide +kernel

def baseLL : Grid := ![![4,0,0,0,0,2],![3,1,0,0,0,2],![2,1,1,0,0,2],![1,1,1,1,0,2],![4/5,4/5,4/5,4/5,4/5,2]]

theorem patchLL : Covers baseLL := by
  apply glue baseLL baseLLL baseLLR 4 0 (5/8) patchLLL patchLLR
  unfold Child
  decide +kernel

def baseLRLRRL : Grid := ![![1,5/6,5/6,2/3,2/3,2],![13/8,7/8,1/2,1/2,1/2,2],![1,1,1,1/2,1/2,2],![1,1,1,1,0,2],![4/5,4/5,4/5,4/5,4/5,2]]

theorem patchLRLRRL : Covers baseLRLRRL := by
  apply glue baseLRLRRL grid10 grid11 1 4 (8/33) cover10 cover11
  unfold Child
  decide +kernel

def baseLRLRR : Grid := ![![5/4,7/8,7/8,1/2,1/2,2],![13/8,7/8,1/2,1/2,1/2,2],![1,1,1,1/2,1/2,2],![1,1,1,1,0,2],![4/5,4/5,4/5,4/5,4/5,2]]

theorem patchLRLRR : Covers baseLRLRR := by
  apply glue baseLRLRR baseLRLRRL grid12 0 4 (4/9) patchLRLRRL cover12
  unfold Child
  decide +kernel

def baseLRLR : Grid := ![![5/4,7/8,7/8,1/2,1/2,2],![3,1,0,0,0,2],![1,1,1,1/2,1/2,2],![1,1,1,1,0,2],![4/5,4/5,4/5,4/5,4/5,2]]

theorem patchLRLR : Covers baseLRLR := by
  apply glue baseLRLR grid9 baseLRLRR 4 1 (5/8) cover9 patchLRLRR
  unfold Child
  decide +kernel

def baseLRL : Grid := ![![2,1,1,0,0,2],![3,1,0,0,0,2],![1,1,1,1/2,1/2,2],![1,1,1,1,0,2],![4/5,4/5,4/5,4/5,4/5,2]]

theorem patchLRL : Covers baseLRL := by
  apply glue baseLRL grid8 baseLRLR 4 0 (5/8) cover8 patchLRLR
  unfold Child
  decide +kernel

def baseLRR : Grid := ![![2,1,1,0,0,2],![3,1,0,0,0,2],![4/3,4/3,4/3,0,0,2],![1,1,1,1,0,2],![1,1,1,1/2,1/2,2]]

theorem patchLRR : Covers baseLRR := by
  apply glue baseLRR grid13 grid14 2 1 (3/4) cover13 cover14
  unfold Child
  decide +kernel

def baseLR : Grid := ![![2,1,1,0,0,2],![3,1,0,0,0,2],![4/3,4/3,4/3,0,0,2],![1,1,1,1,0,2],![4/5,4/5,4/5,4/5,4/5,2]]

theorem patchLR : Covers baseLR := by
  apply glue baseLR baseLRL baseLRR 2 4 (3/8) patchLRL patchLRR
  unfold Child
  decide +kernel

def baseL : Grid := ![![4,0,0,0,0,2],![3,1,0,0,0,2],![4/3,4/3,4/3,0,0,2],![1,1,1,1,0,2],![4/5,4/5,4/5,4/5,4/5,2]]

theorem patchL : Covers baseL := by
  apply glue baseL baseLL baseLR 2 0 (3/4) patchLL patchLR
  unfold Child
  decide +kernel

def baseRLLRL : Grid := ![![3,1,0,0,0,2],![3/2,1,1/2,1/2,1/2,2],![1,1,1,1/2,1/2,2],![1,1,1,1,0,2],![1,9/11,8/11,8/11,8/11,2]]

theorem patchRLLRL : Covers baseRLLRL := by
  apply glue baseRLLRL grid16 grid17 4 0 (11/16) cover16 cover17
  unfold Child
  decide +kernel

def baseRLLR : Grid := ![![3,1,0,0,0,2],![1,1,2/3,2/3,2/3,2],![1,1,1,1/2,1/2,2],![1,1,1,1,0,2],![1,9/11,8/11,8/11,8/11,2]]

theorem patchRLLR : Covers baseRLLR := by
  apply glue baseRLLR baseRLLRL grid18 1 0 (3/4) patchRLLRL cover18
  unfold Child
  decide +kernel

def baseRLL : Grid := ![![3,1,0,0,0,2],![1,1,2/3,2/3,2/3,2],![1,1,1,1/2,1/2,2],![1,1,1,1,0,2],![4/5,4/5,4/5,4/5,4/5,2]]

theorem patchRLL : Covers baseRLL := by
  apply glue baseRLL grid15 baseRLLR 0 4 (1/11) cover15 patchRLLR
  unfold Child
  decide +kernel

def baseRLRL : Grid := ![![3,1,0,0,0,2],![1,1,2/3,2/3,2/3,2],![7/4,5/4,1,0,0,2],![1,1,1,1,0,2],![1,1,1,1/2,1/2,2]]

theorem patchRLRL : Covers baseRLRL := by
  apply glue baseRLRL grid19 grid20 1 0 (3/4) cover19 cover20
  unfold Child
  decide +kernel

def baseRLRR : Grid := ![![7/4,5/4,1,0,0,2],![1,1,2/3,2/3,2/3,2],![4/3,4/3,4/3,0,0,2],![1,1,1,1,0,2],![1,1,1,1/2,1/2,2]]

theorem patchRLRR : Covers baseRLRR := by
  apply glue baseRLRR grid21 grid22 2 1 (1/2) cover21 cover22
  unfold Child
  decide +kernel

def baseRLR : Grid := ![![3,1,0,0,0,2],![1,1,2/3,2/3,2/3,2],![4/3,4/3,4/3,0,0,2],![1,1,1,1,0,2],![1,1,1,1/2,1/2,2]]

theorem patchRLR : Covers baseRLR := by
  apply glue baseRLR baseRLRL baseRLRR 2 0 (3/4) patchRLRL patchRLRR
  unfold Child
  decide +kernel

def baseRL : Grid := ![![3,1,0,0,0,2],![1,1,2/3,2/3,2/3,2],![4/3,4/3,4/3,0,0,2],![1,1,1,1,0,2],![4/5,4/5,4/5,4/5,4/5,2]]

theorem patchRL : Covers baseRL := by
  apply glue baseRL baseRLL baseRLR 2 4 (3/8) patchRLL patchRLR
  unfold Child
  decide +kernel

def baseRRLR : Grid := ![![3/2,1,1/2,1/2,1/2,2],![2,2,0,0,0,2],![7/4,5/4,1,0,0,2],![1,1,1,1,0,2],![1,1,2/3,2/3,2/3,2]]

theorem patchRRLR : Covers baseRRLR := by
  apply glue baseRRLR grid24 grid25 4 1 (3/4) cover24 cover25
  unfold Child
  decide +kernel

def baseRRL : Grid := ![![3,1,0,0,0,2],![2,2,0,0,0,2],![7/4,5/4,1,0,0,2],![1,1,1,1,0,2],![1,1,2/3,2/3,2/3,2]]

theorem patchRRL : Covers baseRRL := by
  apply glue baseRRL grid23 baseRRLR 4 0 (3/4) cover23 patchRRLR
  unfold Child
  decide +kernel

def baseRRRL : Grid := ![![7/4,5/4,1,0,0,2],![2,2,0,0,0,2],![3/2,3/2,1,0,0,2],![1,1,1,1,0,2],![1,1,2/3,2/3,2/3,2]]

theorem patchRRRL : Covers baseRRRL := by
  apply glue baseRRRL grid26 grid27 4 1 (3/4) cover26 cover27
  unfold Child
  decide +kernel

def baseRRRR : Grid := ![![7/4,5/4,1,0,0,2],![3/2,3/2,1,0,0,2],![4/3,4/3,4/3,0,0,2],![1,1,1,1,0,2],![1,1,2/3,2/3,2/3,2]]

theorem patchRRRR : Covers baseRRRR := by
  apply glue baseRRRR grid28 grid29 2 4 (1/2) cover28 cover29
  unfold Child
  decide +kernel

def baseRRR : Grid := ![![7/4,5/4,1,0,0,2],![2,2,0,0,0,2],![4/3,4/3,4/3,0,0,2],![1,1,1,1,0,2],![1,1,2/3,2/3,2/3,2]]

theorem patchRRR : Covers baseRRR := by
  apply glue baseRRR baseRRRL baseRRRR 2 1 (3/4) patchRRRL patchRRRR
  unfold Child
  decide +kernel

def baseRR : Grid := ![![3,1,0,0,0,2],![2,2,0,0,0,2],![4/3,4/3,4/3,0,0,2],![1,1,1,1,0,2],![1,1,2/3,2/3,2/3,2]]

theorem patchRR : Covers baseRR := by
  apply glue baseRR baseRRL baseRRR 2 0 (3/4) patchRRL patchRRR
  unfold Child
  decide +kernel

def baseR : Grid := ![![3,1,0,0,0,2],![2,2,0,0,0,2],![4/3,4/3,4/3,0,0,2],![1,1,1,1,0,2],![4/5,4/5,4/5,4/5,4/5,2]]

theorem patchR : Covers baseR := by
  apply glue baseR baseRL baseRR 1 4 (1/6) patchRL patchRR
  unfold Child
  decide +kernel

theorem patch : Covers initial := by
  apply glue initial baseL baseR 1 0 (1/2) patchL patchR
  unfold Child
  decide +kernel

theorem certified : Certificate := convert_root patch

end HeavySix

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/343597
-- Credit: @damred for the HvyMixture.sparse proof adapted to vertex weights here.
namespace HeavySix
open Finset SimpleGraph
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2 (fractional_sparse_half_half)
theorem sparse {T V:Type}[Fintype T][Fintype V][DecidableEq V]
 (G:SimpleGraph V)[DecidableRel G.Adj]
 (w:T→ℚ)(x:T→V→ℚ)(nw:∀t,0≤w t)(nonzero:0<∑t,w t)
 (box:∀t c,0≤x t c ∧ x t c≤1)
 (mass:∀t,0<w t→(Fintype.card V:ℚ)/2≤∑v,x t v)
 (pairs:∀i j,G.Adj i j→(50/9:ℚ)*(∑t,w t*(x t i*x t j))≤∑t,w t)
 (size:9*G.edgeSet.ncard≤Fintype.card V^2):
 ∃ S:Set V,2*S.ncard+1≥Fintype.card V ∧ 50*(G.induce S).edgeSet.ncard≤Fintype.card V^2:=by
 classical
 let q (t:T):ℚ:=∑u:V,∑v:V,if G.Adj u v then x t u*x t v else 0
 let W:=∑t,w t
 have census : (∑u:V,∑v:V,if G.Adj u v then (1:ℚ) else 0)=2*(G.edgeSet.ncard:ℚ):=by
   have per (u:V):(∑v:V,if G.Adj u v then (1:ℚ) else 0)=(G.degree u:ℚ):=by
     rw[←sum_filter];simp only[sum_const,nsmul_eq_mul,mul_one]
     rw[←SimpleGraph.neighborFinset_eq_filter,SimpleGraph.card_neighborFinset_eq_degree]
   simp_rw[per];rw[←Nat.cast_sum,←G.coe_edgeFinset,Set.ncard_coe_finset]
   exact_mod_cast G.sum_degrees_eq_twice_card_edges
 have swap:(∑t,w t*q t)=
    ∑u:V,∑v:V,∑t,if G.Adj u v then w t*(x t u*x t v)else 0:=by
   have a (t:T)(u v:V):w t*(if G.Adj u v then x t u*x t v else 0)=
       (if G.Adj u v then w t*(x t u*x t v) else 0):=by by_cases h:G.Adj u v <;> simp[h]
   simp only[q,mul_sum];simp_rw[a];rw[sum_comm];apply sum_congr rfl;intro u _;rw[sum_comm]
 have low : (50/9:ℚ)*(∑t,w t*q t)≤W*(2*(G.edgeSet.ncard:ℚ)):=by
   rw[swap,←census,mul_sum,mul_sum];apply sum_le_sum;intro u _
   rw[mul_sum,mul_sum];apply sum_le_sum;intro v _
   by_cases e:G.Adj u v
   · simpa only[e,if_true,mul_one,W] using pairs u v e
   · simp[e]
 have qsize : 9*(G.edgeSet.ncard:ℚ)≤(Fintype.card V:ℚ)^2:=by exact_mod_cast size
 have hsum : (∑t,w t*(25*q t))≤∑t,w t*(Fintype.card V:ℚ)^2:=by
   rw[←sum_mul]
   have num:(∑t,w t*(25*q t))=25*(∑t,w t*q t):=by
     rw[mul_sum];apply sum_congr rfl;intro t _;ring
   rw[num];have hW:0≤W:=nonzero.le
   nlinarith only[low,mul_nonneg hW (sub_nonneg.mpr qsize)]
 have alive:∃t,0<w t:=by by_contra! h;simp_rw[show ∀ t,w t=0 from fun t=>le_antisymm (h t) (nw t)]at nonzero;simp at nonzero
 by_contra neg
 obtain ⟨t,ht⟩:=alive
 have fail (i:T)(good:0<w i):(Fintype.card V:ℚ)^2<25*q i:=by
   apply lt_of_not_ge;intro budget
   exact neg (fractional_sparse_half_half G (fun v=>x i v) (fun v=>box i v) (mass i good) budget)
 have strict : (∑i,w i*(Fintype.card V:ℚ)^2)<∑i,w i*(25*q i):=by
   apply sum_lt_sum
   · intro i _;by_cases z:w i=0
     · simp[z]
     · exact mul_le_mul_of_nonneg_left (fail i (lt_of_le_of_ne (nw i) (Ne.symm z))).le (nw i)
   · exact ⟨t,mem_univ _,mul_lt_mul_of_pos_left (fail t ht) ht⟩
 exact (not_lt_of_ge hsum) strict


/-- Average profiles against two disjoint label distributions. -/
private theorem shift {T : Type} [Fintype T] (w : T → ℚ) (x : T → Fin 6 → ℚ)
    (pairs : ∀ i j, i ≠ j → 50*(∑ t, w t*(x t i*x t j)) ≤ 9*∑ t, w t)
    (a b : Fin 6 → ℚ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (sa : ∑ i, a i = 1) (sb : ∑ i, b i = 1) (hd : ∀ i, a i = 0 ∨ b i = 0) :
    50*(∑ t, w t*((∑ i, a i*x t i)*(∑ j, b j*x t j))) ≤ 9*∑ t, w t := by
  let C := 9*∑ t, w t
  calc
    _ = ∑ i, ∑ j, a i*b j*(50*∑ t, w t*(x t i*x t j)) := by
      simp only [sum_mul]
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro t _
      ring
    _ ≤ ∑ i, ∑ j, a i*b j*C := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      by_cases h : i = j
      · subst j
        rcases hd i with e | e <;> simp [e]
      exact mul_le_mul_of_nonneg_left (pairs i j h) (mul_nonneg (ha i) (hb j))
    _ = C := by simp_rw [← sum_mul, ← mul_sum, sb, mul_one, sa, one_mul]

private theorem useProfile {V : Type} [Fintype V] (G : SimpleGraph V)
    (a : V → Fin 6 → ℚ) (ha : ∀ v i, 0 ≤ a v i)
    (sa : ∀ v, ∑ i, a v i = 1) (hd : ∀ u v, G.Adj u v → ∀ i, a u i = 0 ∨ a v i = 0)
    (hn : 0 < (Fintype.card V : ℚ))
    (size : 9 * G.edgeSet.ncard ≤ Fintype.card V ^ 2)
    (cert : Admits (fun i => (6/(Fintype.card V:ℚ)) * ∑ v, a v i)) :
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  classical
  obtain ⟨T,_,w,x,nw,hw,box,mass,pairs⟩ := cert
  apply sparse G w (fun t v => ∑ i, a v i * x t i) nw hw _ _ _ size
  · intro t v
    refine ⟨sum_nonneg (fun i _ => mul_nonneg (ha v i) (box t i).1), ?_⟩
    calc
      _ ≤ ∑ i, a v i := sum_le_sum fun i _ => mul_le_of_le_one_right (ha v i) (box t i).2
      _ = 1 := sa v
  · intro t _
    rw [sum_comm]
    have h := mass t
    simp_rw [mul_assoc, sum_mul] at h
    rw [← mul_sum] at h
    field_simp at h
    linarith
  · intro u v huv
    linarith only [shift w x pairs (a u) (a v) (ha u) (ha v) (sa u) (sa v) (hd u v huv)]

private theorem ordered (cert : Certificate) (p : Fin 6 → ℚ) (hp : ∀ i, 0 ≤ p i)
    (sp : ∑ i, p i = 6) (p5 : p 5 = 2)
    (anti : Antitone (fun i : Fin 5 => p i.castSucc)) : Admits p := by
  have first : p 0 + p 1 + p 2 + p 3 + p 4 = 4 := by
    simp [Fin.sum_univ_succ] at sp
    linarith
  exact cert p hp first p5
    (anti (show (0:Fin 5) ≤ 1 by decide)) (anti (show (1:Fin 5) ≤ 2 by decide))
    (anti (show (2:Fin 5) ≤ 3 by decide)) (anti (show (3:Fin 5) ≤ 4 by decide))

set_option maxHeartbeats 700000 in
theorem transfer (cert : Certificate) (V : Type) [Fintype V] (G : SimpleGraph V)
    (hn : 16 ≤ Fintype.card V) (size : 9 * G.edgeSet.ncard ≤ Fintype.card V ^ 2)
    (color : G.Colorable 5) (big : ∃ I : Set V, G.IsIndepSet I ∧ Fintype.card V ≤ 3 * I.ncard) :
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  classical
  obtain ⟨c⟩ := color
  obtain ⟨I,ind,hI⟩ := big
  let n := (Fintype.card V : ℚ)
  have pos : 0 < n := by unfold n; exact_mod_cast (show 0 < Fintype.card V by omega)
  have ip : (0:ℚ) < I.ncard := by exact_mod_cast (show 0 < I.ncard by omega)
  let b (v : V) := if v ∈ I then n/(3*I.ncard) else 0
  have bounds (v : V) : 0 ≤ b v ∧ b v ≤ 1 := by
    dsimp only [b]
    split
    · exact ⟨by positivity, (div_le_one (by positivity)).mpr (by unfold n; exact_mod_cast hI)⟩
    · norm_num
  have bsum : ∑ v, b v = n/3 := by
    unfold b
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hh : (univ.filter fun v => v ∈ I) = I.toFinset := by ext; simp
    rw [hh, ← Set.ncard_eq_toFinset_card']
    field_simp

  let D (i : Fin 5) := ∑ v, if c v = i then 1 - b v else 0
  let σ := Tuple.sort (fun i => -D i)
  let k (v : V) : Fin 6 := (σ.symm (c v)).castSucc
  have ne (v : V) : k v ≠ 5 := Fin.castSucc_ne_last (σ.symm (c v))
  let a (v : V) (i : Fin 6) := (if k v = i then 1 - b v else 0) + (if i = 5 then b v else 0)
  have ha (v : V) (i : Fin 6) : 0 ≤ a v i := by
    have h := bounds v
    dsimp only [a]
    split_ifs <;> linarith
  have sa (v : V) : ∑ i, a v i = 1 := by simp [a, sum_add_distrib]
  have hd (u v : V) (huv : G.Adj u v) (i : Fin 6) : a u i = 0 ∨ a v i = 0 := by
    by_cases hi : i = 5
    · subst i
      by_cases hu : u ∈ I
      · have hv : v ∉ I := fun hv => ind hu hv huv.ne huv
        right
        simp [a, ne, b, hv]
      · left
        simp [a, ne, b, hu]
    by_cases hu : k u = i
    · have hv : k v ≠ i := by
        intro he
        exact c.valid huv (σ.symm.injective (Fin.castSucc_injective _ (hu.trans he.symm)))
      right
      simp [a, hi, hv]
    · left
      simp [a, hi, hu]
  apply useProfile G a ha sa hd pos size
  let p (i : Fin 6) := 6/n * ∑ v, a v i
  have p5 : p 5 = 2 := by
    simp only [p, a, if_neg (ne _), if_true, zero_add, bsum]
    field_simp
    ring
  have sp : ∑ i, p i = 6 := by
    unfold p
    rw [← mul_sum, sum_comm]
    simp_rw [sa]
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
    change 6 / n * n = 6
    field_simp
  have eq (i : Fin 5) : p i.castSucc = 6 / n * D (σ i) := by
    have hne : i.castSucc ≠ (5:Fin 6) := Fin.castSucc_ne_last i
    unfold p D
    congr 1
    apply sum_congr rfl
    intro v _
    simp [a, k, hne, Equiv.symm_apply_eq]
  have anti : Antitone (fun i : Fin 5 => p i.castSucc) := by
    intro i j hij
    dsimp only
    rw [eq, eq]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have q := Tuple.monotone_sort (fun i => -D i) hij
    change -D (σ i) ≤ -D (σ j) at q
    exact neg_le_neg_iff.mp q
  exact ordered cert p (fun i => mul_nonneg (by positivity) (sum_nonneg fun v _ => ha v i)) sp p5 anti

theorem conclusion (hc : Certificate) : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H1_R1_H1_R2.H2 := by
  intro V _ G _ hn _ size _ _ col _ _ _ _ _ _ big
  exact transfer hc V G hn size col big

end HeavySix

theorem OMA.solution :
    OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H3_R1_H1_R1_H1_R2.H2 :=
  HeavySix.conclusion HeavySix.certified
