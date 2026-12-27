import OMAReductions.R_oeis_a331729_R1_H2_R1_H2_R1

-- Reduction oeis-a331729.R1.H2.R1.H2.R1.H1.R1 of step oeis-a331729.R1.H2.R1.H2.R1.H1
-- Credit: @minimumnz
-- Source: https://oeis.org/A331729
-- The reflection about q was suggested in the notes of @EugeneDraitsev.
-- The preceding reduction and the lemmas forced_pair and unique_old are by @rongou.

/-!
A counterexample with repeated gap d would force coprime steps d < e < 2d
and two progressions t - i*d and t - j*e, where t > d*e. Any Ulam
pair x, x+r*d with 0 < x < d and 1 ≤ r ≤ 4 would then have starting
value 2*e or 3*e modulo d. The proof of this last restriction also
handles a possible diagonal sum by using its two neighbors instead.

H1 changes from the recursive minimum to a membership rule on a finite
interval. H2 asks for three distinct starting values for each d with
no multiple among d, 2d, 3d, 4d, 5d. It uses only the first 5d integers
and no reference to the position of the late gap or to the next term.
-/

namespace OMA.R_oeis_a331729_R1_H2_R1_H2_R1_H1_R1
open OMA.S_oeis_a331729 OMA.R_oeis_a331729_R1 OMA.R_oeis_a331729_R1_H2_R1_H2_R1

private lemma positive_prefix (j v : ℕ) (hv : v ∈ terms j) : 0 < v := by
  induction j with
  | zero => simp [terms] at hv; omega
  | succ j ih =>
    change v ∈ next (terms j) :: terms j at hv
    rcases List.mem_cons.mp hv with rfl | hv
    · obtain ⟨h,s,r,hl,o,p,_⟩ := terms_shape j
      rw [hl]
      have a := (next_spec h s r o p).1
      omega
    · exact ih hv

private lemma first_four (j v : ℕ) (hj : 2 ≤ j) (hv : 1 ≤ v) (h : v ≤ 4) :
    v ∈ terms j := by
  induction j, hj using Nat.le_induction with
  | base => rw [terms2]; simp only [List.mem_cons,List.not_mem_nil]; omega
  | succ j _ ih => exact List.mem_cons_of_mem _ ih

private lemma represented (j : ℕ) :
    ∃ a ∈ terms j, ∃ b ∈ terms j, a < b ∧ a + b = next (terms j) := by
  obtain ⟨h,s,r,hl,o,p,_⟩ := terms_shape j
  have eq := (Nat.sInf_mem ⟨_, cand_mem h s r o p⟩).2
  change (((h::s::r).toFinset ×ˢ (h::s::r).toFinset).filter
    fun z => z.1 < z.2 ∧ z.1 + z.2 = next (h::s::r)).card = 1 at eq
  rw [← hl] at eq
  obtain ⟨⟨a,b⟩,hpair⟩ := Finset.card_eq_one.mp eq
  have mem := Finset.mem_singleton_self (a,b)
  rw [← hpair] at mem
  simp only [Finset.mem_filter,Finset.mem_product,List.mem_toFinset] at mem
  exact ⟨a,mem.1.1,b,mem.1.2,mem.2⟩


private lemma plus_coordinates {d e x y : ℕ}
    (hx : ∃ i j : ℕ, x = i*d + j*e ∧ (i = 0 → j = 1) ∧ (j = 0 → i = 1))
    (hy : ∃ i j : ℕ, y = i*d + j*e ∧ (i = 0 → j = 1) ∧ (j = 0 → i = 1))
    (ne : x ≠ y) :
    ∃ i j : ℕ, x + y = i*d + j*e ∧ 0 < i ∧ 0 < j := by
  obtain ⟨i,j,xi,hi,hj⟩ := hx
  obtain ⟨k,l,yk,hk,hl⟩ := hy
  refine ⟨i+k,j+l,by rw [xi,yk,Nat.add_mul,Nat.add_mul]; omega,?_,?_⟩
  · by_contra! h
    have ii : i = 0 := by omega
    have kk : k = 0 := by omega
    exact ne (by simp [xi,yk,hi ii,hk kk,ii,kk])
  · by_contra! h
    have jj : j = 0 := by omega
    have ll : l = 0 := by omega
    exact ne (by simp [xi,yk,hj jj,hl ll,jj,ll])

private lemma coordinates {l : List ℕ} {q h s t d e : ℕ}
    (hi : ∀ u ∈ l, u < q) (pos : ∀ u ∈ l, 0 < u)
    (top : ∀ u ∈ l, u = h ∨ u = s ∨ u ≤ t)
    (hd : q = h+d) (he : q = s+e) (ht : s = t+d) (de : d < e)
    (bad : 2*h ≤ next (q::l)) (x : ℕ) (hx : x ∈ l) :
    ∃ i j : ℕ, q-x = i*d + j*e ∧ (i = 0 → j = 1) ∧ (j = 0 → i = 1) := by
  generalize hb : q-x = b
  induction b using Nat.strong_induction_on generalizing x with
  | h b ih =>
    rcases top x hx with rfl | rfl | le
    · exact ⟨1,0,by simp; omega,by simp,by simp⟩
    · exact ⟨0,1,by simp; omega,by simp,by simp⟩
    obtain ⟨u,hu,v,hv,lt,eq⟩ := forced_pair l hi hx (pos x hx) (by omega) bad
    have uq := hi u hu
    have vq := hi v hv
    have U := ih (q-u) (by omega) u hu rfl
    have V := ih (q-v) (by omega) v hv rfl
    obtain ⟨i,j,hij,pi,pj⟩ := plus_coordinates U V (by omega)
    exact ⟨i,j,by omega,by omega,by omega⟩


private lemma arm_key {d e u a b : ℕ}
    (pd : 0 < d) (pe : 0 < e) (cop : d.Coprime e)
    (hu : u < e) (ha : 0 < a) (hb : 0 < b)
    (eq : a*d+b*e=(u+1)*d+e) : b = 1 := by
  have be : e ≤ b*e := by simpa using Nat.mul_le_mul_right e hb
  have ad : a ≤ u+1 := Nat.le_of_mul_le_mul_right (by omega) pd
  have dvd : e ∣ (u+1-a)*d := by
    rw [Nat.sub_mul, show (u+1)*d-a*d = b*e-e by omega]
    exact Nat.dvd_sub (dvd_mul_left _ _) (dvd_refl _)
  have ua := Nat.eq_zero_of_dvd_of_lt (cop.symm.dvd_of_dvd_mul_right dvd) (by omega)
  rw [show a = u+1 by omega] at eq
  exact Nat.eq_of_mul_eq_mul_right pe (by rw [one_mul]; omega)

private lemma gcd_one {q d e : ℕ} (hq : 2 < q)
    (c : ∀ x : ℕ, x = 1 ∨ x = 2 → ∃ i j : ℕ, q-x = i*d + j*e) :
    Nat.Coprime d e := by
  have v (x : ℕ) (hx : x = 1 ∨ x = 2) : d.gcd e ∣ q-x := by
    obtain ⟨i,j,he⟩ := c x hx
    rw [he]
    exact dvd_add (dvd_mul_of_dvd_right (Nat.gcd_dvd_left d e) i)
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_right d e) j)
  have h := Nat.dvd_sub (v 1 (Or.inl rfl)) (v 2 (Or.inr rfl))
  rw [show q-1-(q-2) = 1 by omega] at h
  exact Nat.dvd_one.mp h


private lemma force_progression {l : List ℕ} {q t d e bound : ℕ}
    (pd : 0 < d) (pe : 0 < e) (cop : d.Coprime e)
    (qt : q = t+d+e) (hi : ∀ u ∈ l, u < q)
    (root : t ∈ l) (first : q-d ∈ l) (endpt : q+t < bound)
    (co : ∀ x ∈ l, ∃ i j : ℕ, q-x = i*d+j*e ∧ (i = 0 → j = 1) ∧ (j = 0 → i = 1))
    (bad : bound ≤ next (q::l)) (i : ℕ) (small : i < e) (live : i*d < t) :
    t-i*d ∈ l := by
  induction i with
  | zero => simpa using root
  | succ i ih =>
    let x := t-(i+1)*d
    have prev : x+d ∈ l := by
      rw [Nat.succ_mul] at live
      rw [show x+d = t-i*d by unfold x; rw [Nat.succ_mul]; omega]
      exact ih (by omega) (by omega)
    have xp : 0 < x := Nat.sub_pos_of_lt live
    have xle : x+d ≤ t := by unfold x; rw [Nat.succ_mul] at *; omega
    change x ∈ l
    by_contra no
    have one : next (q::l) ≤ q+x := by
      refine OMA.R_oeis_a331729_R1_H2_R1.survives l _ q hi (by omega) ?_ (by simpa using no)
      change ((l.toFinset ×ˢ l.toFinset).filter
        fun z => z.1 < z.2 ∧ z.1 + z.2 = q+x).card = 1
      apply Finset.card_eq_one.mpr
      refine ⟨(x+d,q-d),?_⟩
      ext ⟨u,v⟩
      simp only [Finset.mem_filter, Finset.mem_product, List.mem_toFinset,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hu,hv⟩,lt,eq⟩
        have uq := hi u hu
        have vq := hi v hv
        obtain ⟨a,b,ha,ia,ib⟩ := co u hu
        obtain ⟨c,f,hc,ic,if'⟩ := co v hv
        have hpos : 0 < a+c := by
          by_contra! h
          have az : a = 0 := by omega
          have cz : c = 0 := by omega
          rw [ia az, az, zero_mul, one_mul] at ha
          rw [ic cz, cz, zero_mul, one_mul] at hc
          omega
        have hpos' : 0 < b+f := by
          by_contra! h
          have bz : b = 0 := by omega
          have fz : f = 0 := by omega
          rw [ib bz, bz, zero_mul, one_mul] at ha
          rw [if' fz, fz, zero_mul, one_mul] at hc
          omega
        have key := arm_key pd pe cop small hpos hpos' (by
          rw [Nat.add_mul a c, Nat.add_mul b f, Nat.succ_mul (i+1)]
          unfold x at *
          omega)
        rcases (show b = 0 ∨ f = 0 by omega) with bz | fz
        · rw [ib bz, bz, zero_mul, one_mul] at ha
          omega
        · rw [if' fz, fz, zero_mul, one_mul] at hc
          omega
      · rintro ⟨rfl,rfl⟩
        exact ⟨⟨prev,first⟩,by omega,by omega⟩
    omega


private lemma strip_generators {q t x d e : ℕ}
    (pd : 0 < d) (pe : 0 < e) (qt : q = t+d+e) (xt : x ≤ t)
    (c : ∃ i j : ℕ, q-x = i*d+j*e ∧ (i = 0 → j = 1) ∧ (j = 0 → i = 1)) :
    ∃ i j : ℕ, t-x = i*d+j*e := by
  obtain ⟨i,j,eq,ia,jb⟩ := c
  have ip : 0 < i := by
    by_contra! h
    have iz : i = 0 := by omega
    rw [ia iz,iz,zero_mul,one_mul] at eq
    omega
  have jp : 0 < j := by
    by_contra! h
    have jz : j = 0 := by omega
    rw [jb jz,jz,zero_mul,one_mul] at eq
    omega
  refine ⟨i-1,j-1,?_⟩
  have il : d ≤ i*d := by simpa using Nat.mul_le_mul_right d ip
  have jl : e ≤ j*e := by simpa using Nat.mul_le_mul_right e jp
  rw [Nat.sub_mul,Nat.sub_mul,one_mul,one_mul]
  omega

private lemma two_pairs {j z a b c f : ℕ}
    (hz : z ∈ terms j) (ha : a ∈ terms j) (hb : b ∈ terms j)
    (hc : c ∈ terms j) (hf : f ∈ terms j)
    (s₁ : a+b=z) (s₂ : c+f=z) (ab : a<b) (cf : c ≠ f) :
    a = c ∨ a = f := by
  rcases lt_or_gt_of_ne cf with lt | gt
  · exact Or.inl (unique_old j z a b c f hz ha hb hc hf
      (positive_prefix _ _ ha) (positive_prefix _ _ hc) ab lt s₁ s₂)
  · exact Or.inr (unique_old j z a b f c hz ha hb hf hc
      (positive_prefix _ _ ha) (positive_prefix _ _ hf) ab gt s₁ (by omega))

private lemma separate {t d e u v k l m n : ℕ} (hd : 4 ≤ d) (hu : 1 ≤ u)
    (hv : v ≤ 4) (uv : u < v) (bt : 4 ≤ t)
    (f : t-u=k*d+l*e) (g : t-v=m*d+n*e) : l ≠ n := by
  rintro rfl
  have hkm : m < k := by
    by_contra! h
    have := Nat.mul_le_mul_right d h
    omega
  have := Nat.mul_le_mul_right d hkm
  rw [Nat.succ_mul] at this
  omega


private lemma pure_bound {j t d e : ℕ} (hd : 4 ≤ d) (pe : 0 < e) (bt : 4 ≤ t)
    (bound : t ≤ d*e) (up : t+e ∈ terms j)
    (ray : ∀ i : ℕ, i < d → i*e < t → t-i*e ∈ terms j)
    (sm : ∀ r : ℕ, 1 ≤ r → r ≤ 4 → ∃ k l : ℕ, t-r = k*d+l*e)
    (n : ℕ) (eq : t=n*e) : False := by
  by_cases long : 4 ≤ n
  · have nd : n ≤ d := Nat.le_of_mul_le_mul_right (by omega) pe
    have old (b : ℕ) (bp : 0 < b) (bs : b ≤ 5) : b*e ∈ terms j := by
      by_cases bn : b ≤ n
      · have gap := Nat.mul_lt_mul_of_pos_right (show n-b < n by omega) pe
        rw [← eq] at gap
        have r := ray (n-b) (by omega) gap
        have le := Nat.mul_le_mul_right e bn
        rw [Nat.sub_mul,show t-(n*e-b*e) = b*e by omega] at r
        exact r
      · rw [show b = n+1 by omega, Nat.succ_mul, ← eq]
        exact up
    have a := unique_old j (5*e) (1*e) (4*e) (2*e) (3*e) (old 5 (by decide) le_rfl)
      (old 1 (by decide) (by decide)) (old 4 (by decide) (by decide))
      (old 2 (by decide) (by decide)) (old 3 (by decide) (by decide))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    omega
  · have short (r : ℕ) (hp : 1 ≤ r) (hs : r ≤ 4) :
        ∃ k l : ℕ, t-r=k*d+l*e ∧ l < 3 := by
      obtain ⟨k,l,b⟩ := sm r hp hs
      refine ⟨k,l,b,?_⟩
      have ln : l < n := by
        by_contra! hn
        have := Nat.mul_le_mul_right e hn
        omega
      omega
    obtain ⟨a,b,A,bb⟩ := short 1 (by decide) (by decide)
    obtain ⟨c,f,C,ff⟩ := short 2 (by decide) (by decide)
    obtain ⟨g,i,G,ii⟩ := short 3 (by decide) (by decide)
    obtain ⟨k,l,K,ll⟩ := short 4 (by decide) (by decide)
    have neAC := separate hd (by decide) (by decide) (by decide) bt A C
    have neAG := separate hd (by decide) (by decide) (by decide) bt A G
    have neAK := separate hd (by decide) (by decide) (by decide) bt A K
    have neCG := separate hd (by decide) (by decide) (by decide) bt C G
    have neCK := separate hd (by decide) (by decide) (by decide) bt C K
    have neGK := separate hd (by decide) (by decide) (by decide) bt G K
    omega


private lemma mark {t d e : ℕ} (hd : 4 ≤ d) (he : 4 ≤ e) (bt : 4 ≤ t)
    (sm : ∀ r : ℕ, 1 ≤ r → r ≤ 4 → ∃ k l : ℕ, t-r = k*d+l*e) :
    ∃ r k l : ℕ, 1 ≤ r ∧ r ≤ 3 ∧ t-r=k*d+l*e ∧ 0 < k ∧ 0 < l := by
  obtain ⟨a,b,A⟩ := sm 1 (by decide) (by decide)
  obtain ⟨c,f,C⟩ := sm 2 (by decide) (by decide)
  obtain ⟨g,i,G⟩ := sm 3 (by decide) (by decide)
  by_cases both : 0 < a ∧ 0 < b
  · exact ⟨1,a,b,by decide,by decide,A,both⟩
  by_cases more : 0 < c ∧ 0 < f
  · exact ⟨2,c,f,by decide,by decide,C,more⟩
  refine ⟨3,g,i,by decide,by decide,G,?_⟩
  have a' : t-1=b*e+a*d := A.trans (Nat.add_comm _ _)
  have c' : t-2=f*e+c*d := C.trans (Nat.add_comm _ _)
  have g' : t-3=i*e+g*d := G.trans (Nat.add_comm _ _)
  have h0 := separate hd (by decide) (by decide) (by decide) bt A C
  have h1 := separate hd (by decide) (by decide) (by decide) bt A G
  have h2 := separate hd (by decide) (by decide) (by decide) bt C G
  have h3 := separate he (by decide) (by decide) (by decide) bt a' c'
  have h4 := separate he (by decide) (by decide) (by decide) bt a' g'
  have h5 := separate he (by decide) (by decide) (by decide) bt c' g'
  omega


private lemma cross_conflict {j t d e m n k l r : ℕ}
    (pd : r < d) (pe : r < e) (cop : d.Coprime e)
    (xr : ∀ i : ℕ, i < e → i*d < t → t-i*d ∈ terms j)
    (yr : ∀ i : ℕ, i < d → i*e < t → t-i*e ∈ terms j)
    (rm : r ∈ terms j) (rt : r ≤ t)
    (total : t=m*d+n*e) (rem : t-r=k*d+l*e)
    (pm : 0 < m) (pl : 0 < l) (inc : m < k)
    (box : t ≤ d*e) : False := by
  have md : d ≤ m*d := by simpa using Nat.mul_le_mul_right d pm
  have le : e ≤ l*e := by simpa using Nat.mul_le_mul_right e pl
  have kd := Nat.mul_lt_mul_of_pos_right inc (show 0 < d by omega)
  have dec : l < n := by
    by_contra! h
    have := Nat.mul_le_mul_right e h
    omega
  have ne := Nat.mul_lt_mul_of_pos_right dec (show 0 < e by omega)
  have ke : k < e := by
    by_contra! h
    have := Nat.mul_le_mul_right d h
    rw [Nat.mul_comm e d] at this
    omega
  have nd : n < d := by
    by_contra! h
    have := Nat.mul_le_mul_right e h
    omega
  have hA := yr n nd (by omega)
  have hBr := xr k ke (by omega)
  have hAB := yr (n-l) (by omega) (by rw [Nat.sub_mul]; omega)
  have hABr := xr (k-m) (by omega) (by rw [Nat.sub_mul]; omega)
  rw [Nat.sub_mul] at hAB hABr
  have diff : t-n*e ≠ t-k*d := by
    intro eq
    have dv : e ∣ k*d := by rw [show k*d = n*e by omega]; exact dvd_mul_left _ _
    have := Nat.eq_zero_of_dvd_of_lt (cop.symm.dvd_of_dvd_mul_right dv) ke
    omega
  have := two_pairs hABr rm hAB hA hBr (by omega) (by omega) (by omega) diff
  omega


private lemma beyond_rectangle {j t d e : ℕ} (hj : 2 ≤ j) (ht : 19 ≤ t)
    (de : d < e) (ed : e ≤ 2*d) (cop : d.Coprime e)
    (sd : t+d ∈ terms j) (he : t+e ∈ terms j)
    (xr : ∀ i : ℕ, i < e → i*d < t → t-i*d ∈ terms j)
    (yr : ∀ i : ℕ, i < d → i*e < t → t-i*e ∈ terms j)
    (sm : ∀ r : ℕ, 1 ≤ r → r ≤ 4 → ∃ k l : ℕ, t-r = k*d+l*e)
    (gen : ∃ m n : ℕ, t=m*d+n*e) : d*e < t := by
  by_contra! box
  have hd : 4 ≤ d := by
    by_contra! lt
    have := Nat.mul_le_mul (show d ≤ 3 by omega) (show e ≤ 6 by omega)
    omega
  obtain ⟨m,n,mn⟩ := gen
  have pm : 0 < m := by
    by_contra! zero
    rw [show m = 0 by omega, zero_mul, zero_add] at mn
    exact pure_bound hd (by omega) (by omega) box he yr sm n mn
  have pn : 0 < n := by
    by_contra! zero
    rw [show n = 0 by omega, zero_mul, add_zero] at mn
    apply pure_bound (d := e) (e := d) (by omega) (by omega) (by omega)
      (by rwa [Nat.mul_comm]) sd xr _ m mn
    intro r rp rs
    obtain ⟨k,l,h⟩ := sm r rp rs
    exact ⟨l,k,h.trans (Nat.add_comm _ _)⟩
  obtain ⟨r,k,l,rp,rs,rem,pk,pl⟩ := mark hd (by omega) (by omega) sm
  have rm := first_four j r hj rp (by omega)
  by_cases mk : m < k
  · exact cross_conflict (by omega) (by omega) cop xr yr rm
      (by omega) mn rem pm pl mk box
  by_cases nl : n < l
  · exact cross_conflict (by omega) (by omega) cop.symm yr xr rm
      (by omega) (mn.trans (Nat.add_comm _ _)) (rem.trans (Nat.add_comm _ _))
      pn pk nl (by rwa [Nat.mul_comm])
  have kd := Nat.mul_le_mul_right d (le_of_not_gt mk)
  have le := Nat.mul_le_mul_right e (le_of_not_gt nl)
  by_cases km : k < m
  · have := Nat.mul_le_mul_right d km
    rw [Nat.succ_mul] at this
    omega
  by_cases ln : l < n
  · have := Nat.mul_le_mul_right e ln
    rw [Nat.succ_mul] at this
    omega
  rw [show k=m by omega, show l=n by omega] at rem
  omega


/-- Consequences of a skipped interval in the repeated-gap branch. -/
private lemma reflected_prefix {k h s t q d e : ℕ} {r : List ℕ}
    (hk : 18 ≤ k) (hl : terms (k+1) = h::s::t::r)
    (qn : q = next (terms (k+1))) (dh : d = q-h) (es : e = q-s)
    (gap : d = s-t) (left : h-s ≤ d) (bad : 2*h ≤ next (terms (k+2))) :
    0 < d ∧ d < e ∧ e < 2*d ∧ d.Coprime e ∧ d*e < t ∧
    19 ≤ t ∧ t ∈ terms (k+1) ∧ t+d ∈ terms (k+1) ∧ t+e ∈ terms (k+1) ∧
    (∃ m n : ℕ, t = m*d+n*e) ∧
    (∀ i : ℕ, i < e → t-i*d ∈ terms (k+1)) ∧
    (∀ j : ℕ, j < d → t-j*e ∈ terms (k+1)) := by
  have hx : h ∈ terms (k+1) := by rw [hl]; simp
  have sx : s ∈ terms (k+1) := by rw [hl]; simp
  have tx : t ∈ terms (k+1) := by rw [hl]; simp
  have ht : 19 ≤ t := by
    have tl : terms k = s::t::r := (List.cons.inj hl).2
    have len := terms_length k
    rw [tl] at len
    simp only [List.length_cons] at len
    have tu := (u_head k s t r tl (by omega)).2
    have := u_ge (k+1) (by omega)
    omega
  have ord : (h::s::t::r).Pairwise (· > ·) := by
    obtain ⟨a,b,y,hy,o,_,_⟩ := terms_shape (k+1)
    rwa [← hl,hy]
  have hs : s < h := List.rel_of_pairwise_cons ord List.mem_cons_self
  have str := (List.pairwise_cons.mp ord).2
  have st : t < s := List.rel_of_pairwise_cons str List.mem_cons_self
  have hq : h < q := by
    rw [qn,hl]
    exact (next_spec h s _ ord (by omega)).1
  have top (x : ℕ) (hx : x ∈ terms (k+1)) : x=h ∨ x=s ∨ x≤t := by
    rw [hl] at hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | hr
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · omega
    · have := List.rel_of_pairwise_cons (List.pairwise_cons.mp str).2 hr
      omega
  have hi (x : ℕ) (hx : x ∈ terms (k+1)) : x < q := by
    have := top x hx
    omega

  have pd : 0 < d := by omega
  have pe : 0 < e := by omega
  have de : d < e := by omega
  have qt : q = t+d+e := by omega
  have nq : terms (k+2) = q::terms (k+1) := by rw [qn]; rfl
  rw [nq] at bad
  have c := coordinates hi (positive_prefix _) top (show q = h+d by omega)
    (show q=s+e by omega) (by omega) de bad
  have cop : d.Coprime e := by
    refine gcd_one (q := q) (by omega) ?_
    intro x hx
    obtain ⟨a,b,f,_,_⟩ := c x (first_four _ _ (by omega) (by omega) (by omega))
    exact ⟨a,b,f⟩
  have lt : e < 2*d := by
    by_contra! ge
    have gd : d ∣ Nat.gcd d e :=
      Nat.dvd_gcd (dvd_refl _) ⟨2,by omega⟩
    rw [cop.gcd_eq_one] at gd
    have one := Nat.dvd_one.mp gd
    have mem (u : ℕ) (hu : u ∈ terms (k+1)) : u ∈ terms (k+2) := by
      rw [nq]; exact List.mem_cons_of_mem _ hu
    have := unique_old (k+2) q 1 h 2 s (by rw [nq]; simp)
      (first_four _ _ (by omega) (by decide) (by decide)) (mem h hx)
      (first_four _ _ (by omega) (by decide) (by decide)) (mem s sx)
      (by decide) (by decide) (by omega) (by omega) (by omega) (by omega)
    omega
  have gen : ∃ m n : ℕ, t=m*d+n*e := by
    obtain ⟨a,ha,b,hb,ab,eq⟩ := represented (k+1)
    rw [← qn] at eq
    have au := hi a ha
    have bu := hi b hb
    obtain ⟨m,n,f,mp,np⟩ := plus_coordinates (c a ha) (c b hb) (by omega)
    exact strip_generators pd pe qt (Nat.zero_le t) ⟨m,n,by omega,by omega,by omega⟩
  have xr := force_progression pd pe cop qt hi tx
    (by rwa [show q-d=h by omega]) (by omega) c bad
  have yr := force_progression pe pd cop.symm (q := q) (t := t) (by omega) hi tx
    (by rwa [show q-e=s by omega]) (by omega) (by
      intro x hx
      obtain ⟨a,b,f,pa,pb⟩ := c x hx
      exact ⟨b,a,f.trans (Nat.add_comm _ _),pb,pa⟩) bad

  have sm (r : ℕ) (p : 1 ≤ r) (b : r ≤ 4) : ∃ i j : ℕ, t-r=i*d+j*e :=
    strip_generators pd pe qt (by omega) (c r (first_four _ _ (by omega) p b))
  have bt := beyond_rectangle (j := k+1) (by omega) ht de lt.le cop
    (by rwa [show t+d=s by omega]) (by rwa [show t+e=h by omega]) xr yr sm gen
  refine ⟨pd,de,lt,cop,bt,ht,tx,?_,?_,gen,?_,?_⟩
  · rwa [show t+d=s by omega]
  · rwa [show t+e=h by omega]
  · intro i ie
    apply xr _ ie
    have := Nat.mul_lt_mul_of_pos_right ie pd
    rw [Nat.mul_comm e d] at this
    omega
  · intro i id
    exact yr _ id (lt_trans (Nat.mul_lt_mul_of_pos_right id pe) bt)


/-- Realize an offset as a crossing of the two progressions. -/
private lemma crossing {A B x : ℕ} (cop : A.Coprime B)
    (xp : 0 < x) (xa : x < A) (xb : x < B) :
    ∃ i j : ℕ, i < B ∧ j < A ∧ x+i*A = j*B := by
  let z := Nat.chineseRemainder cop x 0
  have l : z.val < A*B := Nat.chineseRemainder_lt_mul cop _ _ (by omega) (by omega)
  have r₁ : z.val % A = x := by
    have h : z.val % A = x % A := z.property.1
    exact h.trans (Nat.mod_eq_of_lt xa)
  have r₂ : z.val % B = 0 := by
    have h : z.val % B = 0 % B := z.property.2
    exact h.trans (Nat.zero_mod _)
  refine ⟨z.val / A, z.val / B, Nat.div_lt_iff_lt_mul (by omega) |>.mpr ?_,
    Nat.div_lt_iff_lt_mul (by omega) |>.mpr l, ?_⟩
  · rwa [Nat.mul_comm]
  · have a := Nat.mod_add_div z.val A
    have b := Nat.mod_add_div z.val B
    rw [r₁,Nat.mul_comm] at a
    rw [r₂,Nat.mul_comm] at b
    omega

private lemma ray_large {t A B i : ℕ}
    (bt : A*B < t) (ib : i < B) : A < t-i*A := by
  have := Nat.mul_le_mul_right A ib
  rw [Nat.succ_mul,Nat.mul_comm B A] at this
  omega

private lemma congr_small {x y i j d : ℕ}
    (xd : x < d) (yd : y < d) (eq : x+i*d=y+j*d) : x = y := by
  have h := congrArg (fun z => z % d) eq
  simpa only [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt xd,Nat.mod_eq_of_lt yd] using h

private lemma unique_offset {x y i j a b : ℕ}
    (xb : x < b) (yb : y < b) {n : ℕ}
    (eq : x+n*a=i*b) (eq' : y+n*a=j*b) : x=y := by
  apply congr_small (i:=j) (j:=i) xb yb
  omega

/-- A small multiple of either step cannot occur if enough small offsets exist. -/
private lemma multiple_bound {j t A B : ℕ} (ap : 0 < A)
    (cop : A.Coprime B) (bt : A*B < t)
    (xs : ∀ i : ℕ, i < B → t-i*A ∈ terms j)
    (ys : ∀ v : ℕ, v < A → t-v*B ∈ terms j)
    (S : Finset ℕ) (good : ∀ x ∈ S, 0 < x ∧ x < A ∧ x < B ∧ x ∈ terms j)
    (m : ℕ) (mp : 0 < m) (mem : m*A ∈ terms j) : S.card ≤ m+1 := by
  have choose_cross (x : ℕ) (hx : x ∈ S) :
      ∃ i v : ℕ, i < B ∧ v < A ∧ x+i*A = v*B := by
    obtain ⟨p,l,r,_⟩ := good x hx
    exact crossing cop p l r
  choose! i v info using choose_cross
  have inj (x y : ℕ) (hx : x ∈ S) (hy : y ∈ S) (h : i x = i y) : x = y := by
    have a := (info x hx).2.2
    rw [h] at a
    exact unique_offset (good x hx).2.2.1 (good y hy).2.2.1 a (info y hy).2.2
  let T := S.filter fun x => i x + m < B
  have diag (x : ℕ) (h : x ∈ T) : t-(i x+m)*A = m*A := by
    obtain ⟨hx,lo⟩ := Finset.mem_filter.mp h
    obtain ⟨p,l,r,memx⟩ := good x hx
    obtain ⟨hi,hv,eq⟩ := info x hx
    have big := ray_large bt lo
    have big' := ray_large (A:=B) (B:=A) (t:=t) (by rwa [Nat.mul_comm]) hv
    have ml : A ≤ m*A := by simpa using Nat.mul_le_mul_right A mp
    by_contra hne
    have := two_pairs (xs _ hi) memx (ys _ hv) (xs _ lo) mem
      (by omega) (by rw [Nat.add_mul] at big ⊢; omega) (by omega) hne
    omega
  have one : T.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hx
    obtain ⟨c,d⟩ := Finset.mem_filter.mp hy
    apply inj _ _ a c
    have f := ray_large bt b
    have g := ray_large bt d
    have f' := diag _ hx
    have g' := diag _ hy
    have h : (i x+m)*A = (i y+m)*A := by omega
    have := Nat.eq_of_mul_eq_mul_right ap h
    omega
  have rest : (S \ T).card ≤ (Finset.Ico (B-m) B).card := by
    apply Finset.card_le_card_of_injOn i
    · intro x hx
      obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hx
      have ge : ¬i x + m < B := fun q => b (Finset.mem_filter.mpr ⟨a,q⟩)
      exact Finset.mem_Ico.mpr ⟨by omega,(info x a).1⟩
    · intro x hx y hy he
      exact inj x y (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 he
  have ts : T ⊆ S := Finset.filter_subset _ _
  have := Finset.card_sdiff_add_card_eq_card ts
  rw [Nat.card_Ico] at rest
  omega

/-- If a second offset would give a diagonal representation, its neighbors
give an actual second pair unless the end of the progression is reached. -/
private lemma hit_edge {n t d e i j x r : ℕ}
    (bt : d*e < t)
    (xs : ∀ u : ℕ, u < e → t-u*d ∈ terms n)
    (ys : ∀ v : ℕ, v < d → t-v*e ∈ terms n)
    (ii : i < e) (jj : j < d) (eq : x+j*e=i*d)
    (xd : x < d) (mem : x ∈ terms n) (rp : 0 < r) (hit : x+r*d ∈ terms n) :
    e ≤ i+r ∨ (i+r+1=e ∧ x+(r+1)*d ∈ terms n) := by
  by_cases close : e ≤ i+r
  · exact Or.inl close
  have ir : i+r < e := by omega
  have big := ray_large bt ii
  have big' := ray_large bt ir
  have y := ys _ jj
  have yd : x+(t-i*d) = t-j*e := by omega
  have rp' : 0 < r*d := Nat.mul_pos rp (by omega)
  have diag : x+r*d = t-(i+r)*d := by
    by_contra h
    have := two_pairs y mem (xs _ ii) hit (xs _ ir) yd
      (by rw [Nat.add_mul] at big' ⊢; omega) (by omega) h
    omega
  have pred : (i+r-1)*d+d=(i+r)*d := by
    conv => rhs; rw [← Nat.sub_add_cancel (show 1 ≤ i+r by omega),Nat.succ_mul]
  have low : i+r-1 < e := by omega
  have hi : i+r+1 = e := by
    by_contra h
    have high : i+r+1 < e := by omega
    have top := ray_large bt high
    have nextmul : (i+r+1)*d = (i+r)*d+d := Nat.succ_mul _ _
    have := two_pairs y mem (xs _ ii) (xs _ low) (xs _ high) yd
      (by have f : (i+r)*d=i*d+r*d := Nat.add_mul _ _ _; omega)
      (by omega) (by omega)
    omega
  have y' : x+(r+1)*d=t-(i+r-1)*d := by rw [Nat.succ_mul]; omega
  exact Or.inr ⟨hi,y'.symm ▸ xs _ low⟩

private lemma step_exclusion {n t d e x r : ℕ}
    (de : d < e) (up : e < 2*d) (cop : d.Coprime e) (bt : d*e < t)
    (xs : ∀ i : ℕ, i < e → t-i*d ∈ terms n)
    (ys : ∀ j : ℕ, j < d → t-j*e ∈ terms n)
    (s : t+d ∈ terms n) (h : t+e ∈ terms n)
    (xd : x < d) (mem : x ∈ terms n) (rp : 0 < r) (rb : 2*r ≤ d)
    (hit : x+r*d ∈ terms n)
    (block : ∀ b : ℕ, 0 < b → b ≤ r+1 → b*e ∉ terms n) :
    ∃ b : ℕ, 2 ≤ b ∧ b < r ∧ x = b*e % d := by
  have xp := positive_prefix _ _ mem
  obtain ⟨j,i,jj,ii,eq⟩ := crossing cop.symm xp (show x<e by omega) xd
  have edge := hit_edge bt xs ys ii jj eq xd mem rp hit
  let w := e-i
  let b := d-j
  have wp : 0 < w := by unfold w; omega
  have bp : 0 < b := by unfold b; omega
  have wrap : x+w*d=b*e := by
    unfold w b
    have be := Nat.mul_le_mul_right e (Nat.le_of_lt jj)
    have id := Nat.mul_le_mul_right d (Nat.le_of_lt ii)
    rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_comm e d]
    rw [Nat.mul_comm e d] at id
    omega
  have bw : b ≤ w := by
    by_contra! ha
    have le := Nat.mul_le_mul_right d ha
    rw [Nat.succ_mul] at le
    have := Nat.mul_le_mul_left b (Nat.le_of_lt de)
    omega
  have wr : w < r := by
    rcases edge with edge | ⟨edge,extra⟩
    · have wl : w ≤ r := by unfold w; omega
      by_contra! hr
      have we : w = r := by omega
      apply block _ bp (by omega)
      rwa [← wrap,we]
    · have we : w = r+1 := by unfold w; omega
      exfalso
      apply block _ bp (by omega)
      rwa [← wrap,we]
  have nb : 2 ≤ b := by
    by_contra! hl
    have bo : b = 1 := by omega
    rw [bo,one_mul] at wrap
    have wo : w = 1 := by
      by_contra hn
      have := Nat.mul_le_mul_right d (show 2 ≤ w by omega)
      omega
    rw [wo,one_mul] at wrap
    have le := Nat.mul_le_mul_right d (show 2*r ≤ e from by omega)
    rw [Nat.mul_assoc] at le
    rw [Nat.mul_comm e d] at le
    have pred : (r-1)*d+d=r*d := by
      conv => rhs; rw [← Nat.sub_add_cancel (show 1 ≤ r by omega),Nat.succ_mul]
    have prev := xs (r-1) (by omega)
    have pos : 0 < r*d := Nat.mul_pos rp (by omega)
    have := two_pairs h mem s hit prev (by omega) (by omega) (by omega) (by omega)
    omega
  refine ⟨b,nb,by omega,?_⟩
  rw [← wrap,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt xd]

private lemma first_seven {n : ℕ} (nn : 5 ≤ n) :
    ∀ x ∈ ({1,2,3,4,6,8,11} : Finset ℕ), x ∈ terms n := by
  have nx : next [8,6,4,3,2,1] = 11 := by
    unfold next
    apply le_antisymm
    · exact Nat.sInf_le ⟨by decide, by decide⟩
    · refine le_csInf ⟨11, by decide, by decide⟩ ?_
      rintro m ⟨hm,hc⟩
      simp at hm
      by_contra! he
      interval_cases m <;> revert hc <;> decide
  have u4 : terms 4 = [8,6,4,3,2,1] := by
    rw [show terms 4 = next (terms 3) :: terms 3 from rfl,terms3,next64321]
  have u5 : terms 5 = [11,8,6,4,3,2,1] := by
    rw [show terms 5 = next (terms 4) :: terms 4 from rfl,u4,nx]
  induction n, nn using Nat.le_induction with
  | base => rw [u5]; decide
  | succ n _ ih => exact fun x hx => List.mem_cons_of_mem _ (ih x hx)

private lemma small_gap {n t d e : ℕ} (nn : 5 ≤ n) (ht : 19 ≤ t)
    (de : d < e) (up : e < 2*d) (cop : d.Coprime e) (bt : d*e < t)
    (xs : ∀ i : ℕ, i < e → t-i*d ∈ terms n)
    (ys : ∀ j : ℕ, j < d → t-j*e ∈ terms n)
    (u : t ∈ terms n) (s : t+d ∈ terms n) (h : t+e ∈ terms n) : 12 ≤ d := by
  have early := first_seven nn
  have dp : 0 < d := by omega
  have four : 4 ≤ d := by
    by_contra! lt
    have a : d ∈ terms n := first_four _ _ (by omega) dp (by omega)
    have b : 2*d ∈ terms n := by
      apply early
      interval_cases d <;> decide
    have z : t-d ∈ terms n := by simpa using xs 1 (by omega)
    have := two_pairs s a u b z (by omega) (by omega) (by omega) (by omega)
    omega
  have nd : d ∉ terms n := by
    intro mem
    have card := multiple_bound dp cop bt xs ys {1,2,3} (by
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      exact ⟨by omega,by omega,by omega,first_four _ _ (by omega) (by omega) (by omega)⟩)
      1 (by decide) (by simpa)
    revert card; decide
  have f : d ≠ 4 := fun hd => nd (first_four _ _ (by omega) dp (by omega))
  have l : d ≠ 11 := fun hd => nd (early _ (by rw [hd]; decide))
  by_contra! low
  have block (b : ℕ) (pos : 0 < b) (ub : b ≤ 1+1) : b*e ∉ terms n := by
    intro mem
    have card := multiple_bound (by omega) cop.symm (by rwa [Nat.mul_comm]) ys xs
      {1,2,3,4} (by
        intro x hx
        simp only [Finset.mem_insert,Finset.mem_singleton] at hx
        exact ⟨by omega,by omega,by omega,first_four _ _ (by omega) (by omega) (by omega)⟩)
      b pos mem
    rw [show ({1,2,3,4} : Finset ℕ).card = 4 by decide] at card
    omega
  have off : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 3 ∧ (x+d=8 ∨ x+d=11) := by
    by_cases hl : d ≤ 7
    · exact ⟨8-d,by omega,by omega,by omega⟩
    · exact ⟨11-d,by omega,by omega,by omega⟩
  obtain ⟨x,xp,xl,hit⟩ := off
  have mem : x+1*d ∈ terms n := by
    rw [one_mul]
    apply early
    rcases hit with hit|hit <;> rw [hit] <;> decide
  obtain ⟨b,bp,bl,_⟩ := step_exclusion de up cop bt xs ys s h (by omega)
    (first_four _ x (by omega) xp (by omega)) (by decide) (by omega) mem block
  omega

private lemma restricted_count {n t d e : ℕ} (nn : 5 ≤ n) (dl : 12 ≤ d)
    (de : d < e) (up : e < 2*d) (cop : d.Coprime e) (bt : d*e < t)
    (xs : ∀ i : ℕ, i < e → t-i*d ∈ terms n)
    (ys : ∀ j : ℕ, j < d → t-j*e ∈ terms n)
    (s : t+d ∈ terms n) (h : t+e ∈ terms n)
    (U : Finset ℕ) (sub : ∀ v ∈ U, v ∈ terms n) :
    (∀ m ∈ Finset.Icc 1 5, m*d ∉ U) ∧
    ((Finset.Ico 1 d).filter fun x =>
      x ∈ U ∧ (x+d ∈ U ∨ x+2*d ∈ U ∨ x+3*d ∈ U ∨ x+4*d ∈ U)).card ≤ 2 := by
  let S : Finset ℕ := {1,2,3,4,6,8,11}
  have good (v : ℕ) (hv : v ∈ S) : 0 < v ∧ v < d ∧ v < e ∧ v ∈ terms n := by
    have u := first_seven nn _ hv
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hv
    exact ⟨by omega,by omega,by omega,u⟩
  have card : S.card = 7 := by decide
  constructor
  · intro m hm mem
    obtain ⟨mp,ml⟩ := Finset.mem_Icc.mp hm
    have := multiple_bound (by omega) cop bt xs ys S good m mp (sub _ mem)
    omega
  · have small : ({2*e % d, 3*e % d} : Finset ℕ).card ≤ 2 := by
      have := Finset.card_insert_le (2*e % d) ({3*e % d} : Finset ℕ)
      rw [Finset.card_singleton] at this
      exact this
    refine le_trans (Finset.card_le_card ?_) small
    intro x hx
    obtain ⟨bounds,mem,offset⟩ := Finset.mem_filter.mp hx
    obtain ⟨_,xd⟩ := Finset.mem_Ico.mp bounds
    have witness : ∃ r : ℕ, 0 < r ∧ r ≤ 4 ∧ x+r*d ∈ U := by
      rcases offset with a | a | a | a
      · exact ⟨1,by decide,by decide,by simpa⟩
      · exact ⟨2,by decide,by decide,a⟩
      · exact ⟨3,by decide,by decide,a⟩
      · exact ⟨4,by decide,by decide,a⟩
    obtain ⟨r,rp,rl,hit⟩ := witness
    have block (b : ℕ) (bp : 0 < b) (bl : b ≤ r+1) : b*e ∉ terms n := by
      intro he
      have swapped (v : ℕ) (h : v ∈ S) : 0 < v ∧ v < e ∧ v < d ∧ v ∈ terms n := by
        obtain ⟨p,l,g,a⟩ := good v h
        exact ⟨p,g,l,a⟩
      have := multiple_bound (by omega) cop.symm (by rwa [Nat.mul_comm]) ys xs S swapped b bp he
      omega
    obtain ⟨b,bp,bl,eq⟩ := step_exclusion de up cop bt xs ys s h xd (sub _ mem)
      rp (by omega) (sub _ hit) block
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rcases (show b=2 ∨ b=3 by omega) with rfl | rfl
    · exact Or.inl eq
    · exact Or.inr eq

/-- Conversion to the unique-representation rule on finite initial intervals. -/
def H1 : Prop :=
  ∀ n N : ℕ, N ≤ (terms n).headD 0 →
    let U := (terms n).toFinset.filter fun v => v ≤ N
    ∀ v ∈ Finset.Icc 1 N,
      v ∈ U ↔ v ≤ 2 ∨ ((U ×ˢ U).filter fun p => p.1 < p.2 ∧ p.1+p.2=v).card = 1

/-- A finite correlation inequality. Count starting values, not pairs.
Only the Ulam rule up to 5d is used, and the first five multiples may be excluded. -/
def H2 : Prop :=
  ∀ d : ℕ, 12 ≤ d → ∀ U : Finset ℕ, U ⊆ Finset.Icc 1 (5*d) →
    (∀ v ∈ Finset.Icc 1 (5*d),
      v ∈ U ↔ v ≤ 2 ∨ ((U ×ˢ U).filter fun p => p.1 < p.2 ∧ p.1+p.2=v).card = 1) →
    (∀ m ∈ Finset.Icc 1 5, m*d ∉ U) →
    3 ≤ ((Finset.Ico 1 d).filter fun x =>
      x ∈ U ∧ (x+d ∈ U ∨ x+2*d ∈ U ∨ x+3*d ∈ U ∨ x+4*d ∈ U)).card

theorem main : H1 → H2 → OMA.R_oeis_a331729_R1_H2_R1_H2_R1.H1 := by
  intro rule corr k h s t z r hk hl
  let q := next (terms (k+1))
  let d := q-h
  let e := q-s
  dsimp only
  intro _ _ left gap _ _
  by_contra! bad
  obtain ⟨_,de,up,cop,bt,ht,u,sm,hm,_,xs,ys⟩ :=
    reflected_prefix (d:=d) (e:=e) (q:=q) hk hl rfl rfl rfl gap left bad
  have dl := small_gap (by omega) ht de up cop bt xs ys u sm hm
  have lim : 5*d ≤ (terms (k+1)).headD 0 := by
    obtain ⟨a,b,r',ha,ord,_,_⟩ := terms_shape (k+1)
    have uh : t ≤ a := by
      rw [ha] at u
      rcases List.mem_cons.mp u with rfl | h'
      · exact le_rfl
      · exact le_of_lt (List.rel_of_pairwise_cons ord h')
    have := Nat.mul_le_mul_left d (show 5 ≤ e by omega)
    rw [Nat.mul_comm d 5] at this
    rw [ha]; simp only [List.headD_cons]; omega
  let U := (terms (k+1)).toFinset.filter fun v => v ≤ 5*d
  have sub (v : ℕ) (hv : v ∈ U) : v ∈ terms (k+1) :=
    List.mem_toFinset.mp (Finset.mem_filter.mp hv).1
  have bound : U ⊆ Finset.Icc 1 (5*d) := by
    intro v hv
    exact Finset.mem_Icc.mpr ⟨positive_prefix _ _ (sub v hv),(Finset.mem_filter.mp hv).2⟩
  obtain ⟨none,few⟩ := restricted_count (by omega) dl de up cop bt xs ys sm hm U sub
  exact (show ¬(3:ℕ) ≤ 2 by decide) (le_trans (corr _ dl U bound (rule _ _ lim) none) few)
end OMA.R_oeis_a331729_R1_H2_R1_H2_R1_H1_R1
