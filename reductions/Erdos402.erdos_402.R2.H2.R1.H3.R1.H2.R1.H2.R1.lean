import OMAReductions.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1

-- Reduction Erdos402.erdos_402.R2.H2.R1.H3.R1.H2.R1.H2.R1 of step Erdos402.erdos_402.R2.H2.R1.H3.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1

open Finset

/- The two analytic inputs follow separately from Broadbent, Kadiri,
Lumley, Ng and Wilk, "Sharper bounds for the Chebyshev function θ(x)",
Table 15, log X₀ = log X₁ = 28, k = 2 (arXiv:2002.11068).
Here 1.5 · 10^12 > exp(28) and 0.0012196 < 0.00125.

For the combinatorics we use the multiplicity viewpoint of
Balasubramanian and Soundararajan, Acta Arith. 75 (1996), §2.
We cannot assume that the set has size N. Instead we bound excess
multiplicity through factorizations of squares, remove the diagonal,
and average over a single interval of primes for the entire range of N.
The logarithm L in the window width is the integer base-two logarithm.
The analytic estimates use natural logarithms. -/

def H1 : Prop := ∀ x : ℕ, 1500000000000 ≤ x →
    ((x : ℝ) - Chebyshev.theta x) * (Real.log x)^2 ≤ 0.00125 * x

def H2 : Prop := ∀ x : ℕ, 1500000000000 ≤ x →
    (Chebyshev.theta x - (x : ℝ)) * (Real.log x)^2 ≤ 0.00125 * x

/-- Two equal reduced ratios have crossed gcd product dividing the original
gcd product. If the first coordinate exceeds N/√2, the divisibility is an
equality. Thus both pairs of cross quotients multiply to exact squares. -/
theorem cross {N a b c d x y : ℕ} (ha : 0 < a) (hc : 0 < c)
    (ax : a / a.gcd b = x) (by' : b / a.gcd b = y)
    (cx : c / c.gcd d = x) (dy : d / c.gcd d = y)
    (u : a / a.gcd d < N) (v : c / c.gcd b < N)
    (near : N^2 ≤ 2*x^2) :
    (a / a.gcd d) * (c / c.gcd b) = x^2 ∧
    (d / a.gcd d) * (b / c.gcd b) = y^2 := by
  let g := a.gcd b
  let h := c.gcd d
  let k := a.gcd d * c.gcd b
  have kg : 0 < k := Nat.mul_pos (Nat.gcd_pos_of_pos_left d ha) (Nat.gcd_pos_of_pos_left b hc)
  have gg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hh : 0 < h := Nat.gcd_pos_of_pos_left d hc
  have cop : x.Coprime y := by
    rw [← ax,← by']
    exact Nat.coprime_div_gcd_div_gcd gg
  have ea : x*g = a := by rw [← ax];exact Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have eb : y*g = b := by rw [← by'];exact Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  have ec : x*h = c := by rw [← cx];exact Nat.div_mul_cancel (Nat.gcd_dvd_left c d)
  have ed : y*h = d := by rw [← dy];exact Nat.div_mul_cancel (Nat.gcd_dvd_right c d)
  have left : k * ((a / a.gcd d) * (c / c.gcd b)) = (g*h) * x^2 := by
    calc
      _ = (a / a.gcd d * a.gcd d) * (c / c.gcd b * c.gcd b) := by unfold k; ring
      _ = a * c := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _),
        Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
      _ = _ := by rw [← ea,← ec];ring
  have right : k * ((d / a.gcd d) * (b / c.gcd b)) = (g*h) * y^2 := by
    calc
      _ = (d / a.gcd d * a.gcd d) * (b / c.gcd b * c.gcd b) := by unfold k;ring
      _ = d * b := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_right _ _),
        Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
      _ = _ := by rw [← ed,← eb];ring
  have div : k ∣ g*h := by
    have w := Nat.dvd_gcd (show k ∣ (g*h)*x^2 from ⟨_,left.symm⟩)
      (show k ∣ (g*h)*y^2 from ⟨_,right.symm⟩)
    rwa [Nat.gcd_mul_left,(cop.pow 2 2).gcd_eq_one,mul_one] at w
  obtain ⟨r,er⟩ := div
  rw [er,mul_assoc k r] at left right
  have e := Nat.eq_of_mul_eq_mul_left kg left
  have f := Nat.eq_of_mul_eq_mul_left kg right
  have pos : 0 < r := by
    have a := Nat.mul_pos gg hh
    rw [er] at a
    by_contra! eq
    rw [Nat.eq_zero_of_le_zero eq,mul_zero] at a
    omega
  have small : r < 2 := by
    have bound := Nat.mul_lt_mul_of_lt_of_lt u v
    rw [e,← pow_two] at bound
    by_contra! ge
    exact bound.not_ge (near.trans (Nat.mul_le_mul_right _ ge))
  have er1 : r = 1 := by omega
  rw [er1,one_mul] at e f
  exact ⟨e,f⟩

/-- The two stars at a minimum scale give 2m-1 distinct scale ratios. -/
theorem star {E : Finset (ℕ × ℕ)} {g : (ℕ × ℕ) → ℕ}
    (pos : ∀ z ∈ E, 0 < g z) (inj : Set.InjOn g E)
    {T : Finset ((ℕ × ℕ) × (ℕ × ℕ))}
    (f : ((ℕ × ℕ) × (ℕ × ℕ)) → ((ℕ × ℕ) × (ℕ × ℕ)))
    (ok : ∀ z ∈ E, ∀ w ∈ E, f (z,w) ∈ T)
    (ratio : ∀ z ∈ E, ∀ w ∈ E, ∀ a ∈ E, ∀ b ∈ E, f (z,w) = f (a,b) →
      g z * g b = g a * g w) :
    2*E.card ≤ T.card + 1 := by
  rcases E.eq_empty_or_nonempty with rfl | ne
  · simp
  obtain ⟨q,mq,lo⟩ := exists_min_image E g ne
  let U := ({q} : Finset (ℕ × ℕ)) ×ˢ E
  let V := E ×ˢ ({q} : Finset (ℕ × ℕ))
  have mem (z w : ℕ × ℕ) : (z,w) ∈ U ∪ V ↔ z ∈ E ∧ w ∈ E ∧ (z = q ∨ w = q) := by
    simp only [U,V,mem_union,mem_product,mem_singleton]
    grind
  have corner {a b : ℕ × ℕ} (ma : a ∈ E) (mb : b ∈ E)
      (h : g q * g q = g a * g b) : a = q ∧ b = q := by
    have la := lo a ma
    have lb := lo b mb
    have eq : g a = g q := by
      apply le_antisymm _ la
      by_contra! lt
      exact (ne_of_lt ((Nat.mul_lt_mul_of_pos_right lt (pos q mq)).trans_le
        (Nat.mul_le_mul_left _ lb))) h
    rw [eq] at h
    exact ⟨inj ma mq eq,inj mb mq (Nat.eq_of_mul_eq_mul_left (pos q mq) h.symm)⟩
  have cards : (U ∪ V).card ≤ T.card := by
    apply card_le_card_of_injOn f
    · rintro ⟨a,b⟩ h
      obtain ⟨ma,mb,_⟩ := (mem a b).mp h
      exact ok a ma b mb
    · rintro ⟨z,w⟩ m ⟨a,b⟩ h e
      obtain ⟨mz,mw,c⟩ := (mem z w).mp m
      obtain ⟨ma,mb,d⟩ := (mem a b).mp h
      have v := ratio z mz w mw a ma b mb e
      rcases c with e1 | e1 <;> rcases d with e2 | e2
      · subst z;subst a
        exact Prod.ext rfl (inj mw mb (Nat.eq_of_mul_eq_mul_left (pos _ ma) v.symm))
      · subst z; subst b
        obtain ⟨ea,ew⟩ := corner ma mw v
        exact Prod.ext ea.symm ew
      · subst w; subst a
        obtain ⟨ez,eb⟩ := corner mz mb v.symm
        exact Prod.ext ez eb.symm
      · subst w; subst b
        exact Prod.ext (inj mz ma (Nat.eq_of_mul_eq_mul_right (pos _ mb) v)) rfl
  have ec : U ∩ V = {(q,q)} := by
    ext ⟨x,y⟩
    simp only [U,V,mem_inter,mem_product,mem_singleton,Prod.mk.injEq]
    grind
  have count := card_union_add_card_inter U V
  have cu : U.card = E.card := by simp [U]
  have cv : V.card = E.card := by simp [V]
  rw [ec,card_singleton,cu,cv] at count
  omega

lemma recover {a d b c : ℕ} (u : a / a.gcd d = b / b.gcd c)
    (v : d / a.gcd d = c / b.gcd c) : a*c = b*d := by
  calc
    _ = (a / a.gcd d * a.gcd d) * (c / b.gcd c * b.gcd c) := by
      rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _), Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]
    _ = (b / b.gcd c * b.gcd c) * (d / a.gcd d * a.gcd d) := by rw [u,v];ring
    _ = _ := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left _ _),
      Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)]

/-- Multiplicity in one class of ordered pairs, independently of the size
of the initial set. K counts ordered factorizations of the square. -/
theorem multiplicity {A : Finset ℕ} {N x y : ℕ} (h0 : 0 ∉ A)
    (hr : ∀ a ∈ A, ∀ b ∈ A, a / a.gcd b < N)
    (px : 0 < x) (py : 0 < y) (near : N^2 ≤ 2*x^2)
    (E : Finset (ℕ × ℕ)) (spec : ∀ z ∈ E, z.1 ∈ A ∧ z.2 ∈ A ∧
      z.1 / z.1.gcd z.2 = x ∧ z.2 / z.1.gcd z.2 = y) :
    let K (x : ℕ) := ((range N ×ˢ range N).filter fun z => z.1*z.2 = x^2).card
    2*E.card ≤ K x * K y + 1 := by
  intro K
  let T (x : ℕ) := (range N ×ˢ range N).filter fun z => z.1*z.2 = x^2
  let g (z : ℕ × ℕ) := z.1.gcd z.2
  let f (p : (ℕ × ℕ) × (ℕ × ℕ)) :=
    ((p.1.1 / p.1.1.gcd p.2.2, p.2.1 / p.2.1.gcd p.1.2),
     (p.2.2 / p.1.1.gcd p.2.2, p.1.2 / p.2.1.gcd p.1.2))
  have pos (n : ℕ) (m : n ∈ A) : 0 < n := Nat.pos_of_ne_zero fun e => h0 (e ▸ m)
  have first (z : ℕ × ℕ) (m : z ∈ E) : z.1 = x * g z := by
    rw [← (spec z m).2.2.1]
    exact (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
  have second (z : ℕ × ℕ) (m : z ∈ E) : z.2 = y * g z := by
    rw [← (spec z m).2.2.2]
    exact (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
  have pg (z : ℕ × ℕ) (m : z ∈ E) : 0 < g z := Nat.gcd_pos_of_pos_left _ (pos _ (spec z m).1)
  have inj : Set.InjOn g E := by
    intro u hu v hv e
    exact Prod.ext ((first u hu).trans (by rw [e, ← first v hv]))
      ((second u hu).trans (by rw [e, ← second v hv]))
  have ok : ∀ z ∈ E, ∀ w ∈ E, f (z,w) ∈ T x ×ˢ T y := by
    rintro ⟨a,b⟩ hz ⟨c,d⟩ hw
    obtain ⟨ma,mb,ax,by'⟩ := spec _ hz
    obtain ⟨mc,md,cx,dy⟩ := spec _ hw
    have l := hr a ma d md
    have r := hr c mc b mb
    obtain ⟨e1,e2⟩ := cross (pos a ma) (pos c mc) ax by' cx dy l r near
    have j : d / a.gcd d < N := by rw [Nat.gcd_comm];exact hr d md a ma
    have k : b / c.gcd b < N := by rw [Nat.gcd_comm];exact hr b mb c mc
    exact mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr l,mem_range.mpr r⟩,e1⟩,
       mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr j,mem_range.mpr k⟩,e2⟩⟩
  have ratio : ∀ z ∈ E, ∀ w ∈ E, ∀ a ∈ E, ∀ b ∈ E, f (z,w) = f (a,b) →
      g z * g b = g a * g w := by
    intro z mz w mw a ma b mb h
    have eq : z.1 * b.2 = a.1 * w.2 :=
      recover (congrArg (fun p => p.1.1) h) (congrArg (fun p => p.2.1) h)
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos px py)
    calc
      _ = z.1 * b.2 := by rw [first z mz,second b mb];ring
      _ = a.1 * w.2 := eq
      _ = _ := by rw [first a ma,second w mw];ring
  have count := star pg inj f ok ratio
  rw [card_product] at count
  exact count

/-- Count all ordered pairs. The missing prime coordinates are counted
only on the first side; we do not need a cardinality hypothesis on A. -/
theorem total {N G p : ℕ} (hG : 8*G ≤ N) (pl : 2*N-2*G ≤ p)
    (pu : p ≤ 2*N-G) (pn : N < p) (pt : p < 2*N)
    {A : Finset ℕ} (h0 : 0 ∉ A)
    (hp : ∀ a ∈ A, ∀ q : ℕ, q.Prime → q ∣ a → 2*q < N)
    (hr : ∀ a ∈ A, ∀ b ∈ A, a / a.gcd b < N) :
    let K (x : ℕ) := ((range N ×ˢ range N).filter fun z => z.1*z.2 = x^2).card
    let M := ((A ×ˢ A).filter fun z => z.1 / z.1.gcd z.2 + z.2 / z.1.gcd z.2 = p).card
    2*M + 2*((Ioo (N-G) N).filter Nat.Prime).card ≤
      2*(2*N-p-1) + ∑ x ∈ Ioo (p-N) N, (K x * K (p-x) - 1) := by
  intro K M
  let C := (A ×ˢ A).filter fun z => z.1 / z.1.gcd z.2 + z.2 / z.1.gcd z.2 = p
  let I := Ioo (p-N) N
  let Q := (Ioo (N-G) N).filter Nat.Prime
  let X (z : ℕ × ℕ) := z.1 / z.1.gcd z.2
  let E (x : ℕ) := C.filter fun z => X z = x
  have inI : Set.MapsTo X C I := by
    rintro ⟨a,b⟩ m
    obtain ⟨hab,e⟩ := mem_filter.mp m
    obtain ⟨ma,mb⟩ := mem_product.mp hab
    change a / a.gcd b + b / a.gcd b = p at e
    have v : b / a.gcd b < N := by rw [Nat.gcd_comm];exact hr b mb a ma
    exact mem_Ioo.mpr ⟨show p-N < a / a.gcd b by omega,hr a ma b mb⟩
  have cM : M = ∑ x ∈ I, (E x).card := card_eq_sum_card_fiberwise inI
  have qi : Q ⊆ I := by
    intro x mx
    obtain ⟨l,r⟩ := mem_Ioo.mp (mem_filter.mp mx).1
    exact mem_Ioo.mpr ⟨by omega,r⟩
  have ci : I.card = 2*N-p-1 := by unfold I;rw [Nat.card_Ioo];omega
  have cq : (I.filter fun x => x ∈ Q) = Q := by
    ext i
    exact mem_filter.trans (and_iff_right_of_imp (fun m => qi m))
  have line (x : ℕ) (m : x ∈ I) : 2*(E x).card + (if x ∈ Q then 2 else 0) ≤
      2 + (K x * K (p-x) - 1) := by
    obtain ⟨l,r⟩ := mem_Ioo.mp m
    have spec : ∀ z ∈ E x, z.1 ∈ A ∧ z.2 ∈ A ∧ z.1 / z.1.gcd z.2 = x ∧
        z.2 / z.1.gcd z.2 = p-x := by
      intro z mz
      obtain ⟨mc,xe⟩ := mem_filter.mp mz
      obtain ⟨h,eq⟩ := mem_filter.mp mc
      change z.1 / z.1.gcd z.2 = x at xe
      exact ⟨(mem_product.mp h).1,(mem_product.mp h).2,xe,by omega⟩
    by_cases prime : x ∈ Q
    · have empty : E x = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro z mz
        obtain ⟨ma,_,e,_⟩ := spec z mz
        have dv : x ∣ z.1 := e ▸ Nat.div_dvd_of_dvd (Nat.gcd_dvd_left z.1 z.2)
        have := hp _ ma x (mem_filter.mp prime).2 dv
        omega
      rw [empty,card_empty,if_pos prime]
      omega
    rw [if_neg prime]
    have near : N^2 ≤ 2*x^2 := by
      have u : 3*N ≤ 4*x := by omega
      have v := Nat.mul_le_mul u u
      nlinarith
    have k : 2*(E x).card ≤ K x * K (p-x) + 1 :=
      multiplicity h0 hr (by omega) (by omega) near (E x) spec
    omega
  have bound := sum_le_sum line
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← cM,← sum_filter,cq] at bound
  have z : ∑ _x ∈ Q, (2:ℕ) = 2*Q.card := by simp [mul_comm]
  have w : ∑ _x ∈ I, (2:ℕ) = 2*(2*N-p-1) := by simp [ci,mul_comm]
  rw [z,w] at bound
  exact bound

lemma shape {x r s : ℕ} (hx : 0 < x) (hrs : r*s = x^2) :
    ∃ d u v : ℕ, 0 < d ∧ 0 < u ∧ 0 < v ∧ x = d*u*v ∧ r = d*u^2 ∧ s = d*v^2 := by
  have rp : 0 < r := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,zero_mul] at hrs
    exact (ne_of_gt (pow_pos hx 2)) hrs.symm
  let g := r.gcd x
  let u := r / g
  let v := x / g
  have gp : 0 < g := Nat.gcd_pos_of_pos_left x rp
  have ru : g*u = r := Nat.mul_div_cancel' (Nat.gcd_dvd_left r x)
  have xv : g*v = x := Nat.mul_div_cancel' (Nat.gcd_dvd_right r x)
  have up : 0 < u := Nat.div_pos (Nat.le_of_dvd rp (Nat.gcd_dvd_left r x)) gp
  have vp : 0 < v := Nat.div_pos (Nat.le_of_dvd hx (Nat.gcd_dvd_right r x)) gp
  have eq : u*s = g*v^2 := by
    apply Nat.eq_of_mul_eq_mul_left gp
    calc
      _ = (g*u)*s := by ring
      _ = (g*v)^2 := by rw [ru,xv,hrs]
      _ = _ := by ring
  have cop : u.Coprime v := Nat.coprime_div_gcd_div_gcd gp
  have dv : u ∣ g := (cop.pow_right 2).dvd_of_dvd_mul_right ⟨s,eq.symm⟩
  obtain ⟨d,hd⟩ := dv
  have dp : 0 < d := by
    by_contra! e
    rw [hd,Nat.eq_zero_of_le_zero e,mul_zero] at gp
    omega
  refine ⟨d,u,v,dp,up,vp,?_,?_,?_⟩
  · rw [← xv,hd];ring
  · rw [← ru,hd];ring
  · apply Nat.eq_of_mul_eq_mul_left up
    rw [eq,hd];ring

lemma dyadic (T : ℕ → ℕ) (C : ℕ) (bound : ∀ d, 0 < d → d*T d ≤ C)
    (k : ℕ) : ∑ d ∈ Ico 1 (2^k), T d ≤ k*C := by
  induction k with
  | zero => simp
  | succ k ih =>
    have pos : 0 < 2^k := by positivity
    have step : ∑ d ∈ Ico (2^k) (2^k*2), T d ≤ C := by
      apply le_of_mul_le_mul_left _ pos
      rw [mul_sum]
      calc
        _ ≤ ∑ _ ∈ Ico (2^k) (2^k*2), C := by
          apply sum_le_sum
          intro d m
          have le := (mem_Ico.mp m).1
          exact (Nat.mul_le_mul_right (T d) le).trans (bound d (pos.trans_le le))
        _ = _ := by
          rw [sum_const,Nat.card_Ico,smul_eq_mul,show 2^k*2-2^k=2^k by omega]
    rw [pow_succ, ← sum_Ico_consecutive T pos (by omega),Nat.succ_mul]
    exact Nat.add_le_add ih step

/-- Both square roots lie within 2G/(dm) of the largest permitted
root m. The diagonal does not count, even in the shortest intervals. -/
theorem area {N G d : ℕ} (dp : 0 < d) :
    let T (d : ℕ) := ((range N) ×ˢ (range N)).filter fun z =>
      z.1 ≠ z.2 ∧ d*z.1^2 < N ∧ d*z.2^2 < N ∧ N-2*G < d*z.1*z.2
    d*((N-2*G)*(T d).card) ≤ 8*G^2 := by
  intro T
  rcases (T d).eq_empty_or_nonempty with h0 | ne
  · simp [h0]
  let P := (range N).filter fun i => d*i^2 < N
  obtain ⟨⟨a,b⟩,hab⟩ := ne
  obtain ⟨mm,_,ma,mb,ab⟩ := mem_filter.mp hab
  have am : a ∈ P := mem_filter.mpr ⟨(mem_product.mp mm).1,ma⟩
  have bm : b ∈ P := mem_filter.mpr ⟨(mem_product.mp mm).2,mb⟩
  have pn : P.Nonempty := ⟨a,am⟩
  let m := P.max' pn
  have mx (i : ℕ) (mi : i ∈ P) : i ≤ m := le_max' _ i mi
  have upper : d*m^2 < N := (mem_filter.mp (max'_mem P pn)).2
  have lower : N-2*G < d*m^2 := by
    rw [pow_two,← mul_assoc]
    exact lt_of_lt_of_le ab (Nat.mul_le_mul (Nat.mul_le_mul_left _ (mx a am)) (mx b bm))
  have mp : 0 < m := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e] at lower
    simp at lower
  let j := 2*G/(d*m)
  let Z := Icc (m-j) m
  have close (u v : ℕ) (mu : u ∈ P) (mv : v ∈ P) (lo : N-2*G < d*u*v) : u ∈ Z := by
    have hi : d*u*v ≤ u*(d*m) := by
      calc
        _ ≤ d*u*m := Nat.mul_le_mul_left _ (mx v mv)
        _ = _ := by ring
    have eq : d*m^2 = m*(d*m) := by ring
    have sub : m-u ≤ j := by
      apply (Nat.le_div_iff_mul_le (Nat.mul_pos dp mp)).mpr
      rw [Nat.sub_mul];omega
    exact mem_Icc.mpr ⟨by omega,mx u mu⟩
  have inc : T d ⊆ Z ×ˢ Z := by
    rintro ⟨u,v⟩ h
    obtain ⟨muv,_,hu,hv,lo⟩ := mem_filter.mp h
    have mu : u ∈ P := mem_filter.mpr ⟨(mem_product.mp muv).1,hu⟩
    have mv : v ∈ P := mem_filter.mpr ⟨(mem_product.mp muv).2,hv⟩
    refine mem_product.mpr ⟨close u v mu mv lo,close v u mv mu ?_⟩
    rw [mul_right_comm]
    exact lo
  let diag := Z.image fun x => (x,x)
  have away : Disjoint (T d) diag := by
    rw [disjoint_left]
    intro z hz h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hz).2.1 rfl
  have total : T d ∪ diag ⊆ Z ×ˢ Z := by
    apply union_subset inc
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨hx,hx⟩
  have c := card_le_card total
  have de : diag.card = Z.card := card_image_of_injective Z (by intro u v e;exact (Prod.mk.inj e).1)
  rw [card_union_of_disjoint away, de, card_product] at c
  have aux (a b : ℕ) : (Icc (a-b) a).card ≤ b+1 := by rw [Nat.card_Icc];omega
  have zub : Z.card ≤ j+1 := aux m j
  have ct : (T d).card ≤ 2*j^2 := by
    have e' := Nat.mul_le_mul_right Z.card zub
    have f := Nat.mul_le_mul_left j zub
    have s : j ≤ j^2 := by
      rcases Nat.eq_zero_or_pos j with e | e
      · simp [e]
      · nlinarith
    nlinarith
  have u : j*(d*m) ≤ 2*G := Nat.div_mul_le_self _ _
  calc
    _ ≤ d*(d*m^2*(2*j^2)) := Nat.mul_le_mul_left d (Nat.mul_le_mul lower.le ct)
    _ = 2*((j*(d*m))*(j*(d*m))) := by ring
    _ ≤ 2*((2*G)*(2*G)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul u u)
    _ = _ := by ring

/-- Sum the excess number of square factorizations in the window. -/
lemma surplus {N G : ℕ} :
    let K (x : ℕ) := ((range N ×ˢ range N).filter fun z => z.1*z.2 = x^2).card
    (N-2*G)*(∑ x ∈ Ioo (N-2*G) N, (K x-1)) ≤ (Nat.log 2 N+1)*(8*G^2) := by
  intro K
  let I := Ioo (N-2*G) N
  let F (x : ℕ) := ((range N ×ˢ range N).filter fun z => z.1*z.2 = x^2).erase (x,x)
  let T (d : ℕ) := ((range N) ×ˢ (range N)).filter fun z =>
    z.1 ≠ z.2 ∧ d*z.1^2 < N ∧ d*z.2^2 < N ∧ N-2*G < d*z.1*z.2
  let D := Ico 1 (2^(Nat.log 2 N+1))
  have k (x : ℕ) (mx : x ∈ I) : K x-1 = (F x).card := by
    have l := (mem_Ioo.mp mx).2
    symm
    exact card_erase_of_mem (by simp [l,pow_two])
  have surj : (I.sigma F).card ≤ (D.sigma T).card := by
    apply card_le_card_of_surjOn (fun z : Σ _d : ℕ, ℕ × ℕ =>
      ⟨z.1*z.2.1*z.2.2,(z.1*z.2.1^2,z.1*z.2.2^2)⟩)
    rintro ⟨x,r,s⟩ h
    obtain ⟨mx,m⟩ := mem_sigma.mp h
    change x ∈ I at mx
    change (r,s) ∈ F x at m
    obtain ⟨nx,mm⟩ := mem_erase.mp m
    obtain ⟨mr,rs⟩ := mem_filter.mp mm
    change r*s = x^2 at rs
    obtain ⟨lo,hi⟩ := mem_Ioo.mp mx
    have xp : 0 < x := Nat.zero_lt_of_lt lo
    obtain ⟨d,u,v,dp,up,vp,hx,hr,hs⟩ := shape xp rs
    have dl : d ≤ x := Nat.le_of_dvd xp ⟨u*v,by rw [hx,mul_assoc]⟩
    have ul : u ≤ x := Nat.le_of_dvd xp ⟨d*v,by rw [hx];ring⟩
    have vl : v ≤ x := Nat.le_of_dvd xp ⟨d*u,by rw [hx];ring⟩
    have uv : u ≠ v := by
      intro e
      apply nx
      simp [hr,hs,hx,pow_two,e,mul_assoc]
    have di : d ∈ D := mem_Ico.mpr ⟨dp,lt_of_le_of_lt dl
      (hi.trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N))⟩
    have mi : (u,v) ∈ T d := by
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (ul.trans_lt hi),
        mem_range.mpr (vl.trans_lt hi)⟩,uv,?_,?_,?_⟩
      · exact hr ▸ mem_range.mp (mem_product.mp mr).1
      · exact hs ▸ mem_range.mp (mem_product.mp mr).2
      · exact hx ▸ lo
    exact ⟨⟨d,u,v⟩,mem_sigma.mpr ⟨di,mi⟩,by simp [hx,hr,hs]⟩
  rw [sum_congr (rfl : I = I) k,← card_sigma]
  refine (Nat.mul_le_mul_left _ surj).trans ?_
  rw [card_sigma,mul_sum]
  exact dyadic (fun d => (N-2*G)*(T d).card) (8*G^2)
    (fun _ dp => area (N:=N) (G:=G) dp) _
lemma logs {N t : ℕ} (n : 2220000001000 < N) (tl : N ≤ 2*t) (tu : t ≤ 2*N) :
    let L := Nat.log 2 N
    (3/5 : ℝ)*L ≤ Real.log t ∧ Real.log t ≤ (3/4 : ℝ)*L := by
  intro L
  have hl : 41 ≤ L := Nat.le_log_of_pow_le (by decide) (by norm_num;omega)
  have hl' : (41:ℝ) ≤ L := by exact_mod_cast hl
  have hh : (2:ℝ)^(L-1) ≤ t := by
    have v : 2^(L-1)*2 ≤ 2*t := by
      rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ L by omega)]
      exact (Nat.pow_log_le_self 2 (by omega)).trans tl
    exact_mod_cast (show 2^(L-1) ≤ t by omega)
  have h' : (t:ℝ) ≤ (2:ℝ)^(L+2) := by
    have v : t ≤ 2^(L+2) := by
      rw [pow_succ, mul_comm]
      exact tu.trans (Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self (by decide : 1<2) N).le)
    exact_mod_cast v
  have a := Real.log_le_log (by positivity) hh
  have b := Real.log_le_log (show 0 < (t:ℝ) by exact_mod_cast (show 0 < t by omega)) h'
  rw [Real.log_pow,Nat.cast_sub (by omega),Nat.cast_one] at a
  rw [Real.log_pow,Nat.cast_add,Nat.cast_ofNat] at b
  constructor
  · nlinarith [Real.log_two_gt_d9]
  · nlinarith [Real.log_two_lt_d9]

lemma theta_sum {x y : ℕ} (xy : x ≤ y) :
    Chebyshev.theta y - Chebyshev.theta x ≤
    ((Ioc x y).filter Nat.Prime).card * Real.log y := by
  have sub : (Ioc 0 x).filter Nat.Prime ⊆ (Ioc 0 y).filter Nat.Prime := by
    intro p m
    simp only [mem_filter,mem_Ioc] at *
    exact ⟨⟨m.1.1,m.1.2.trans xy⟩,m.2⟩
  have diff : (Ioc 0 y).filter Nat.Prime \ (Ioc 0 x).filter Nat.Prime =
      (Ioc x y).filter Nat.Prime := by
    ext p
    simp only [mem_sdiff,mem_filter,mem_Ioc]
    grind
  have eq := sum_sdiff (f:=fun i : ℕ => Real.log i) sub
  rw [diff] at eq
  simp only [Chebyshev.theta,Nat.floor_natCast,← eq,add_sub_cancel_right]
  calc
    _ ≤ ∑ _ ∈ (Ioc x y).filter Nat.Prime, Real.log y := by
      apply sum_le_sum
      intro p mp
      obtain ⟨l,r⟩ := mem_Ioc.mp (mem_filter.mp mp).1
      exact Real.log_le_log (by exact_mod_cast (show 0 < p by omega)) (by exact_mod_cast r)
    _ = _ := by rw [sum_const,nsmul_eq_mul]
lemma width {N : ℕ} (n : 2220000001000 < N) :
    let L := Nat.log 2 N
    let G := N/(20*L^2)
    20 ≤ G ∧ 8*G ≤ N ∧ N ≤ 21*L^2*G := by
  intro L G
  have hl : 41 ≤ L := Nat.le_log_of_pow_le (by decide) (by norm_num;omega)
  have logb (l : ℕ) (h : 41 ≤ l) : 400*l^2 ≤ 2^l := by
    induction l, h using Nat.le_induction with
    | base => norm_num
    | succ l h ih => rw [pow_succ 2]; nlinarith
  have nn : 400*L^2 ≤ N := (logb L hl).trans (Nat.pow_log_le_self 2 (by omega))
  have lp : 0 < L := by omega
  have divp : 0 < 20*L^2 := by positivity
  have gp : 20 ≤ G := (Nat.le_div_iff_mul_le divp).mpr (by nlinarith)
  have gg : 20*L^2*G ≤ N := Nat.mul_div_le _ _
  have hg : 8*G ≤ N := (Nat.mul_le_mul_right G (by nlinarith : 8 ≤ 20*L^2)).trans gg
  refine ⟨gp,hg,?_⟩
  have v : N < (G+1)*(20*L^2) := (Nat.div_lt_iff_lt_mul divp).mp (Nat.lt_succ_self G)
  nlinarith [Nat.mul_le_mul_right (L^2) gp]

lemma endpoint {N t a : ℕ} (n : 2220000001000 < N)
    (ta : t ≤ a*N) (tu : t ≤ 2*N) (tl : N ≤ 2*t) {e : ℝ}
    (h : e * (Real.log t)^2 ≤ 0.00125 * t) :
    (12:ℝ) * e ≤ a * ((N/(20*(Nat.log 2 N)^2) : ℕ) : ℝ) := by
  let L := Nat.log 2 N
  let G := N/(20*L^2)
  have hl : 41 ≤ L := Nat.le_log_of_pow_le (by decide) (by norm_num;omega)
  have lp : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have h1 : (3/5:ℝ)*L ≤ Real.log t := (logs n tl tu).1
  have h2 : t ≤ a*(21*L^2*G) := ta.trans (Nat.mul_le_mul_left _ (width n).2.2)
  have ht : (t:ℝ) ≤ a*(21*(L:ℝ)^2*G) := by exact_mod_cast h2
  have cmp : (a:ℝ)*G/12 * ((3/5:ℝ)*L)^2 ≤ (a:ℝ)*G/12 * (Real.log t)^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 _) (by positivity)
  have p : 0 < Real.log t := lt_of_lt_of_le (by positivity) h1
  have v : e ≤ (a:ℝ)*G/12 := by
    apply le_of_mul_le_mul_right _ (show 0 < (Real.log t)^2 by positivity)
    refine h.trans (le_trans ?_ cmp)
    nlinarith [show (0:ℝ) ≤ (a:ℝ)*L^2*G by positivity]
  change (12:ℝ)*e ≤ a * (G:ℝ)
  linarith

/-- Common window argument for both prime counts. -/
lemma window (lower : ∀ x : ℕ, 1500000000000 ≤ x →
    ((x : ℝ) - Chebyshev.theta x) * (Real.log x)^2 ≤ 0.00125 * x) (upper : ∀ x : ℕ, 1500000000000 ≤ x →
    (Chebyshev.theta x - (x : ℝ)) * (Real.log x)^2 ≤ 0.00125 * x)
    {N a : ℕ} (n : 2220000001000 < N) (ha : a = 1 ∨ a = 2) :
    let L := Nat.log 2 N
    let G := N/(20*L^2)
    let x := a*(N-G)
    let y := x+G-1
    G ≤ a*L*((Ioc x y).filter Nat.Prime).card := by
  intro L G x y
  obtain ⟨h1,h2,_⟩ := width n
  change 20 ≤ G at h1
  change 8*G ≤ N at h2
  let C := ((Ioc x y).filter Nat.Prime).card
  have loc : 1500000000000 ≤ x ∧ x ≤ y ∧ y ≤ a*N ∧ y ≤ 2*N ∧ N ≤ 2*x := by
    unfold y x
    rcases ha with rfl|rfl <;> omega
  obtain ⟨xl,xy,ya,yu,xl'⟩ := loc
  have xu := endpoint n (xy.trans ya) (xy.trans yu) xl' (upper x xl)
  have yl := endpoint n ya yu (show N ≤ 2*y by omega) (lower y (xl.trans xy))
  change (12:ℝ)*(Chebyshev.theta x - x) ≤ a*(G:ℝ) at xu
  change (12:ℝ)*((y:ℝ) - Chebyshev.theta y) ≤ a*(G:ℝ) at yl
  have ct : Chebyshev.theta y - Chebyshev.theta x ≤ (C:ℝ)*((3/4:ℝ)*L) :=
    (theta_sum xy).trans (mul_le_mul_of_nonneg_left (logs n (by omega) yu).2 (by positivity))
  have h : (y:ℝ)+1 = (x:ℝ)+G := by exact_mod_cast (show y+1=x+G by unfold y;omega)
  have u : (20:ℝ) ≤ G := by exact_mod_cast h1
  change G ≤ a*L*C
  suffices (G:ℝ) ≤ (a:ℝ)*L*C by exact_mod_cast this
  rcases ha with rfl|rfl <;> norm_num only [Nat.cast_one,Nat.cast_ofNat,one_mul] at xu yl ⊢ <;> linarith
lemma scale {N : ℕ} (n : 2220000001000 < N) :
    let L := Nat.log 2 N
    let G := N/(20*L^2)
    let K (x : ℕ) := ((range N ×ˢ range N).filter fun z => z.1*z.2 = x^2).card
    0 < G ∧ 8*G ≤ N ∧ 2*L*(∑ x ∈ Ioo (N-2*G) N, (K x-1)) ≤ G := by
  intro L G K
  have hl : 41 ≤ L := Nat.le_log_of_pow_le (by decide) (by norm_num;omega)
  have gp : 0 < G := lt_of_lt_of_le (by decide : 0 < 20) (width n).1
  have gg : 20*L^2*G ≤ N := Nat.mul_div_le _ _
  have hg : 8*G ≤ N := (width n).2.1
  refine ⟨gp,hg,?_⟩
  have a : 16*L*(L+1)*G ≤ N-2*G := by
    have := Nat.mul_le_mul_right G (show 16*L*(L+1)+2 ≤ 20*L^2 by nlinarith)
    rw [add_mul] at this
    omega
  apply le_of_mul_le_mul_left _ (show 0 < N-2*G by omega)
  rw [mul_left_comm (N-2*G)]
  refine (Nat.mul_le_mul_left (2*L) (surplus (N:=N) (G:=G))).trans ?_
  calc
    _ = 16*L*(L+1)*G*G := by ring
    _ ≤ _ := Nat.mul_le_mul_right G a
/-- Each quadratic term in the excess count is charged to just one
ordered pair in the square of the window, even after summing over p. -/
lemma avg {N G : ℕ} (P : Finset ℕ) (K : ℕ → ℕ)
    (loc : ∀ p ∈ P, N < p ∧ 2*N-2*G ≤ p) :
    let S := ∑ x ∈ Ioo (N-2*G) N, (K x-1)
    ∑ p ∈ P, ∑ x ∈ Ioo (p-N) N, (K x*K (p-x)-1) ≤ 2*P.card*S + S*S := by
  intro S
  let s (x : ℕ) := K x-1
  let I := Ioo (N-2*G) N
  let J (p : ℕ) := Ioo (p-N) N
  have mem (p : ℕ) (mp : p ∈ P) (x : ℕ) (mx : x ∈ J p) :
      x ∈ I ∧ p-x ∈ I ∧ x ≤ p := by
    obtain ⟨lo,hi⟩ := mem_Ioo.mp mx
    obtain ⟨a,b⟩ := loc p mp
    simp only [I,mem_Ioo];omega
  have row (p : ℕ) (mp : p ∈ P) :
      ∑ x ∈ J p, (K x*K (p-x)-1) ≤ 2*S + ∑ x ∈ J p, s x*s (p-x) := by
    have l : ∑ x ∈ J p, s x ≤ S :=
      sum_le_sum_of_subset_of_nonneg (fun x mx => (mem p mp x mx).1) (by intros;omega)
    have r : ∑ x ∈ J p, s (p-x) ≤ S := by
      have inj : Set.InjOn (fun x => p-x) (J p) := by
        intro x mx y my eq
        have := (mem p mp x mx).2.2
        have := (mem p mp y my).2.2
        dsimp at eq;omega
      rw [← sum_image (f:=s) inj]
      apply sum_le_sum_of_subset_of_nonneg _ (by intros;omega)
      intro y my
      obtain ⟨x,mx,rfl⟩ := mem_image.mp my
      exact (mem p mp x mx).2.1
    calc
      _ ≤ ∑ x ∈ J p, ((s x + s (p-x)) + s x * s (p-x)) := by
        apply sum_le_sum
        intro x mx
        have h (y : ℕ) : K y ≤ s y + 1 := by unfold s;omega
        have u := Nat.mul_le_mul (h x) (h (p-x))
        rw [add_mul,one_mul,mul_add,mul_one] at u
        omega
      _ ≤ _ := by rw [sum_add_distrib,sum_add_distrib];omega
  let Z := P.sigma J
  let f (z : Σ _ : ℕ, ℕ) := (z.2,z.1-z.2)
  have sub : Z.image f ⊆ I ×ˢ I := by
    intro y my
    obtain ⟨⟨p,x⟩,m,rfl⟩ := mem_image.mp my
    obtain ⟨mp,mx⟩ := mem_sigma.mp m
    have := mem p mp x mx
    exact mem_product.mpr ⟨this.1,this.2.1⟩
  have inj : Set.InjOn f Z := by
    rintro ⟨p,x⟩ h ⟨q,y⟩ k e
    have l : x ≤ p := (mem p (mem_sigma.mp h).1 x (mem_sigma.mp h).2).2.2
    have r : y ≤ q := (mem q (mem_sigma.mp k).1 y (mem_sigma.mp k).2).2.2
    simp only [f,Prod.mk.injEq] at e
    obtain ⟨rfl,eq⟩ := e
    rw [show p = q by omega]
  have dbl : ∑ p ∈ P, ∑ x ∈ J p, s x*s (p-x) ≤ S*S := by
    let w (z : ℕ × ℕ) := s z.1*s z.2
    have t : ∑ z ∈ Z.image f, w z ≤ ∑ z ∈ I ×ˢ I, w z :=
      sum_le_sum_of_subset_of_nonneg sub (by intros;omega)
    rw [sum_image inj,sum_product] at t
    rw [sum_sigma']
    change _ ≤ (∑ x ∈ I, s x) * ∑ y ∈ I, s y
    rw [sum_mul]
    simp only [mul_sum]
    exact t
  have h := sum_le_sum row
  rw [sum_add_distrib,sum_const,smul_eq_mul,show P.card*(2*S)=2*P.card*S by ring] at h
  exact h.trans (Nat.add_le_add_left dbl _)

theorem main : H1 → H2 → OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1.H2 := by
  intro lower upper
  intro N n A h0 _ hp hr
  let L := Nat.log 2 N
  let G := N/(20*L^2)
  let Q := (Ioo (N-G) N).filter Nat.Prime
  let P := (Icc (2*N-2*G) (2*N-G)).filter Nat.Prime
  let K (x : ℕ) := ((range N ×ˢ range N).filter fun z => z.1*z.2 = x^2).card
  let S := ∑ x ∈ Ioo (N-2*G) N, (K x-1)
  let E (p : ℕ) := ∑ x ∈ Ioo (p-N) N, (K x*K (p-x)-1)
  have lp : 0 < L := lt_of_lt_of_le (by decide : 0 < 41)
    (Nat.le_log_of_pow_le (by decide) (by norm_num;omega))
  obtain ⟨gp,hg,ss⟩ := scale n
  change 0 < G at gp
  change 8*G ≤ N at hg
  change 2*L*S ≤ G at ss
  have lb : G ≤ L*Q.card := by
    have z := window lower upper n (a:=1) (.inl rfl)
    change G ≤ 1*L*((Ioc (1*(N-G)) (1*(N-G)+G-1)).filter Nat.Prime).card at z
    rw [one_mul,one_mul] at z
    refine z.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro q mq
    obtain ⟨m,prime⟩ := mem_filter.mp mq
    obtain ⟨lo,hi⟩ := mem_Ioc.mp m
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨lo,by omega⟩,prime⟩
  have ub : G ≤ 2*L*P.card := by
    have z := window lower upper n (a:=2) (.inr rfl)
    change G ≤ 2*L*((Ioc (2*(N-G)) (2*(N-G)+G-1)).filter Nat.Prime).card at z
    refine z.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro q mq
    obtain ⟨m,prime⟩ := mem_filter.mp mq
    obtain ⟨lo,hi⟩ := mem_Ioc.mp m
    exact mem_filter.mpr ⟨mem_Icc.mpr (by omega),prime⟩
  have sp : S ≤ P.card := le_of_mul_le_mul_left (ss.trans ub) (by positivity)
  have sq : 2*S ≤ Q.card := by
    apply le_of_mul_le_mul_left _ lp
    rw [← mul_assoc,mul_comm L]
    exact ss.trans lb
  have near (p : ℕ) (m : p ∈ P) : N < p ∧ 2*N-2*G ≤ p := by
    have u : 2*N-2*G ≤ p := (mem_Icc.mp (mem_filter.mp m).1).1
    omega
  have bound : ∑ p ∈ P, E p ≤ P.card * (2*Q.card) := by
    calc
      _ ≤ 2*P.card*S + S*S := avg P K near
      _ ≤ 2*P.card*S + P.card*S := Nat.add_le_add_left (Nat.mul_le_mul_right _ sp) _
      _ ≤ P.card*(2*(2*S)) := by nlinarith
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ sq)
  have pex : ∃ p ∈ P, E p ≤ 2*Q.card := by
    by_contra! bad
    have ne : P.Nonempty := by
      apply card_pos.mp
      by_contra! h
      rw [Nat.eq_zero_of_le_zero h,mul_zero] at ub
      omega
    have t := sum_lt_sum_of_nonempty (f:=fun _ => 2*Q.card) (g:=E) ne bad
    rw [sum_const,smul_eq_mul] at t
    exact (not_lt_of_ge bound) t
  obtain ⟨p,mp,e⟩ := pex
  obtain ⟨pn,pl⟩ := near p mp
  have pu : p ≤ 2*N-G := (mem_Icc.mp (mem_filter.mp mp).1).2
  have pt : p < 2*N := by omega
  refine ⟨p,(mem_filter.mp mp).2,pn,pt,?_⟩
  have t := total hg pl pu pn pt h0 hp hr
  change 2*((A ×ˢ A).filter fun z => z.1 / z.1.gcd z.2 + z.2 / z.1.gcd z.2 = p).card +
    2*Q.card ≤ 2*(2*N-p-1) + E p at t
  omega

end OMA.R_Erdos402_erdos_402_R2_H2_R1_H3_R1_H2_R1_H2_R1
