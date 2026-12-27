import OMAReductions.R_mo_191889_R2_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

-- Lucas descent adapted from the contributors to mo-191889.R1.H3.R1.

namespace OMA.P_mo_191889_R2_H2_R1_H2

open OMA.R_mo_191889_R2_H2_R1 (not_four quartic_coprime quartic_norm cube_of_norm)

private theorem gaussian_cube {x y b : ℕ} (hc : x.Coprime y) (hodd : Odd b)
    (he : x^4+y^4=b^3) :
    ∃ m n : ℤ, (x:ℤ)^2=m*(m^2-3*n^2) ∧ (y:ℤ)^2=n*(3*m^2-n^2) ∧
      m^2+n^2=(b:ℤ) := by
  obtain ⟨B,fac,hn⟩ := cube_of_norm
    (quartic_coprime (z:=b) hc hodd (he.trans (by ring))) (by rw [quartic_norm,he]; push_cast; rfl)
  obtain ⟨m,n⟩ := B
  have ex := congrArg Zsqrtd.re fac
  have ey := congrArg Zsqrtd.im fac
  simp [pow_succ] at ex ey
  refine ⟨m,n,by linear_combination ex,by linear_combination ey,?_⟩
  simpa [Zsqrtd.norm,pow_two] using hn

private theorem square_class {m c X : ℕ} (hm : 0 < m) (he : m*c=X^2) (hd : m.gcd c ∣ 3) :
    ∃ u : ℕ, m=u^2 ∨ m=3*u^2 := by
  let g := m.gcd c
  have hp : 0 < g := Nat.gcd_pos_of_pos_left c hm
  have dm := Nat.gcd_dvd_left m c
  have dc := Nat.gcd_dvd_right m c
  have mm : m/g*g=m := Nat.div_mul_cancel dm
  have cc : c/g*g=c := Nat.div_mul_cancel dc
  have dvd : g^2 ∣ X^2 := by rw [←he,pow_two]; exact Nat.mul_dvd_mul dm dc
  obtain ⟨v,hv⟩ := (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp dvd
  have eq : m/g*(c/g)=v^2 := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < g^2 from pow_pos hp _)
    calc m/g*(c/g)*g^2 = (m/g*g)*(c/g*g) := by ring
         _ = X^2 := by rw [mm,cc,he]
         _ = v^2*g^2 := by rw [hv];ring
  have cp : (m/g).Coprime (c/g) := Nat.coprime_div_gcd_div_gcd hp
  obtain ⟨u,hu⟩ := exists_eq_pow_of_mul_eq_pow
    (show IsUnit (gcd (m/g) (c/g)) by change IsUnit ((m/g).gcd (c/g)); rw [cp]; exact isUnit_one) eq
  have gor : g=1 ∨ g=3 := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd
  rw [hu] at mm
  exact ⟨u, gor.elim (fun e => Or.inl (by simpa [e] using mm.symm))
    (fun e => Or.inr (by simpa [e,Nat.mul_comm] using mm.symm))⟩

private theorem coefficient {m n : ℤ} (cp : m.natAbs.Coprime n.natAbs) :
    m.natAbs.gcd (m^2-3*n^2).natAbs ∣ 3 := by
  let g := m.natAbs.gcd (m^2-3*n^2).natAbs
  have gm : g ∣ m.natAbs := Nat.gcd_dvd_left _ _
  have gf : g ∣ (m^2-3*n^2).natAbs := Nat.gcd_dvd_right _ _
  have mg : (g:ℤ) ∣ m := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr gm)
  have fg : (g:ℤ) ∣ m^2-3*n^2 := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr gf)
  have d : (g:ℤ) ∣ 3*n^2 := by
    have sub := dvd_sub (dvd_pow mg (by decide : 2≠0)) fg
    simpa only [sub_sub_cancel] using sub
  have dn : g ∣ 3*n.natAbs^2 := by
    have h := Int.dvd_natAbs.mpr d
    simpa only [Int.natAbs_mul,Int.natAbs_pow,show (3 : ℤ).natAbs = 3 by decide, Nat.cast_mul,
      Nat.cast_pow,Nat.cast_ofNat] using (Int.natCast_dvd_natCast.mp h)
  have cg : g.Coprime (n.natAbs^2) := (cp.coprime_dvd_left gm).pow_right 2
  exact cg.dvd_of_dvd_mul_right dn

private theorem coordinates_coprime {x y : ℕ} {m n : ℤ} (hc : x.Coprime y)
    (ex : (x:ℤ)^2=m*(m^2-3*n^2)) (ey : (y:ℤ)^2=n*(3*m^2-n^2)) :
    m.natAbs.Coprime n.natAbs := by
  apply Nat.coprime_of_dvd
  intro p pr pm pn
  have hx := congrArg Int.natAbs ex
  have hy := congrArg Int.natAbs ey
  simp only [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_natCast] at hx hy
  have px := pr.dvd_of_dvd_pow (show p ∣ x^2 by rw [hx]; exact dvd_mul_of_dvd_left pm _)
  have py := pr.dvd_of_dvd_pow (show p ∣ y^2 by rw [hy]; exact dvd_mul_of_dvd_left pn _)
  exact (Nat.not_coprime_of_dvd_of_dvd pr.one_lt px py) hc

/-- Squaring a natural absolute value recovers the original integer square. -/
private theorem absSquare (a : ℤ) : (a.natAbs:ℤ)^2=a^2 := by
  rw [Int.natCast_natAbs,←abs_pow,abs_of_nonneg (sq_nonneg _)]

private theorem smaller_square {A B X : ℕ} (h : A≤B)
    (he : X^2=A*((A:ℤ)^2-3*(B:ℤ)^2).natAbs) :
    X^2=A*(3*B^2-A^2) := by
  have le : A^2≤3*B^2 := by have := Nat.pow_le_pow_left h 2; omega
  have e : (A:ℤ)^2-3*(B:ℤ)^2 = -((3*B^2-A^2 : ℕ):ℤ) := by
    rw [Nat.cast_sub le];push_cast;ring
  simpa only [e,Int.natAbs_neg,Int.natAbs_natCast] using he

/-- The prime 3 has odd valuation in three times a nonzero square. -/
private theorem not_three_square_sum {a b c : ℕ} (hc : 0<c) (h : a^2+b^2=3*c^2) : False := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hn : 3*c^2≠0 := by positivity
  have hm : 3 ∈ (3*c^2).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide,dvd_mul_right _ _,hn⟩
  have even := Nat.eq_sq_add_sq_iff.mp ⟨a,b,h.symm⟩ 3 hm (by decide)
  rw [padicValNat.mul (by decide) (by positivity),padicValNat.pow (p:=3) c 2,
    padicValNat_self] at even
  rcases even with ⟨q,hq⟩
  omega

private theorem unscale {X d c : ℕ} (hd : 0<d) (h : X^2=d^2*c) : ∃ w : ℕ, w^2=c := by
  have dvd : d^2 ∣ X^2 := h ▸ dvd_mul_right _ _
  obtain ⟨w,eq⟩ := (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp dvd
  rw [eq,mul_pow] at h
  exact ⟨w,Nat.eq_of_mul_eq_mul_left (pow_pos hd 2) h⟩

/-- Congruences modulo 16 and 9 control parity and the prime 3. -/
private theorem primitive_residues {u v z : ℕ} (cp : u.Coprime v)
    (he : z^2+3*u^4=v^4) : u%2=0 ∧ v%2=1 ∧ z%2=1 ∧ ¬3∣v := by
  have red (p : ℕ) : ((z%p)^2+3*(u%p)^4)%p=(v%p)^4%p := by
    have h := ((Nat.mod_modEq z p).pow 2).add (((Nat.mod_modEq u p).pow 4).mul_left 3)
    exact h.trans (he ▸ ((Nat.mod_modEq v p).pow 4).symm)
  have tab : ∀ i j k : Fin 16, (i.val^2+3*j.val^4)%16=k.val^4%16 →
      j.val%2=0 ∧ i.val%2=k.val%2 := by decide +kernel
  have h := tab ⟨z%16,Nat.mod_lt _ (by decide)⟩ ⟨u%16,Nat.mod_lt _ (by decide)⟩
    ⟨v%16,Nat.mod_lt _ (by decide)⟩ (red 16)
  change (u%16)%2=0 ∧ (z%16)%2=(v%16)%2 at h
  simp only [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 16)] at h
  have vo : v%2=1 := by
    by_contra hn
    exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2)
      (Nat.dvd_of_mod_eq_zero h.1) (Nat.dvd_of_mod_eq_zero (by omega))) cp
  refine ⟨h.1,vo,h.2.trans vo,?_⟩
  intro dv
  have t : ∀ i j k : Fin 9, (i.val^2+3*j.val^4)%9=k.val^4%9 →
      k.val%3=0 → j.val%3=0 := by decide +kernel
  have e := t ⟨z%9,Nat.mod_lt _ (by decide)⟩ ⟨u%9,Nat.mod_lt _ (by decide)⟩
    ⟨v%9,Nat.mod_lt _ (by decide)⟩ (red 9)
  change (v%9)%3=0 → (u%9)%3=0 at e
  simp only [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)] at e
  exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3)
    (Nat.dvd_of_mod_eq_zero (e (Nat.mod_eq_zero_of_dvd dv))) dv) cp

private theorem square_pair {a b t : ℕ} (hab : a.Coprime b) (he : a*b=t^2) :
    ∃ m n : ℕ, a=m^2 ∧ b=n^2 := by
  have first {x y : ℕ} (hc : x.Coprime y) (h : x*y=t^2) : ∃ s : ℕ, x=s^2 := by
    exact exists_eq_pow_of_mul_eq_pow
      (show IsUnit (gcd x y) by change IsUnit (x.gcd y); rw [hc]; exact isUnit_one) h
  obtain ⟨m,hm⟩ := first hab he
  obtain ⟨n,hn⟩ := first hab.symm ((mul_comm b a).trans he)
  exact ⟨m,n,hm,hn⟩

/-- Split (v²+z)/2 and (v²-z)/2 into one square and three times a square. -/
private theorem split_quartic {u v z : ℕ} (up : 0<u) (cp : u.Coprime v)
    (he : z^2+3*u^4=v^4) :
    ∃ a c : ℕ, 0<a ∧ 0<c ∧ v^2=a^2+3*c^2 ∧ u^2=2*a*c := by
  obtain ⟨ue,vo,zo,h3⟩ := primitive_residues cp he
  obtain ⟨h,uh⟩ := Nat.dvd_of_mod_eq_zero ue
  have zv : z<v^2 := by
    by_contra! hn
    have le := Nat.pow_le_pow_left hn 2
    rw [show (v^2)^2=v^4 by ring] at le
    have := pow_pos up 4
    omega
  have vodd : v^2%2=1 := by rw [Nat.pow_mod,vo]
  let F := (v^2+z)/2
  let G := (v^2-z)/2
  have sum : F+G=v^2 := by dsimp [F,G]; omega
  have diff : G+z=F := by dsimp [F,G]; omega
  have gp : 0<G := by dsimp [G]; omega
  have fp : 0<F := by omega
  have prod : F*G=3*(2*h^2)^2 := by
    have hq : (F+G)^2=z^2+3*(2*h)^4 := by rw [sum,←uh,he]; ring
    rw [←diff] at hq ⊢
    nlinarith only [hq]
  have cop : F.Coprime G := by
    apply Nat.coprime_of_dvd
    intro p pr df dg
    have dv : p∣v := pr.dvd_of_dvd_pow (sum ▸ dvd_add df dg)
    have dz : p∣z := (Nat.dvd_add_iff_right dg).mpr (diff ▸ df)
    have d3 : p∣3*u^4 := (Nat.dvd_add_iff_right (dvd_pow dz (by decide : 2≠0))).mpr
      (he ▸ dvd_pow dv (by decide : 4≠0))
    rcases pr.dvd_mul.mp d3 with q|q
    · have e := (Nat.prime_dvd_prime_iff_eq pr (by decide : Nat.Prime 3)).mp q
      exact h3 (e ▸ dv)
    · exact (Nat.not_coprime_of_dvd_of_dvd pr.one_lt (pr.dvd_of_dvd_pow q) dv) cp
  have split (A B : ℕ) (ap : 0<A) (bp : 0<B) (ab : A.Coprime B)
      (su : A+B=v^2) (mul : A*B=3*(2*h^2)^2) (d : 3∣B) :
      ∃ a c : ℕ, 0<a ∧ 0<c ∧ v^2=a^2+3*c^2 ∧ u^2=2*a*c := by
    obtain ⟨D,bd⟩ := d
    have ac := ab.coprime_dvd_right (bd ▸ dvd_mul_left D 3)
    have sq : A*D=(2*h^2)^2 := by rw [bd] at mul; nlinarith only [mul]
    obtain ⟨a,c,aa,cc⟩ := square_pair ac sq
    have eq : a*c=2*h^2 := (sq_eq_sq₀ (by positivity) (by positivity)).mp (by
      rw [mul_pow,←aa,←cc]; exact sq)
    refine ⟨a,c,by by_contra! hn; simp [aa,show a=0 by omega] at ap,
      by by_contra! hn; simp [bd,cc,show c=0 by omega] at bp,?_,?_⟩
    · rw [←su,aa,bd,cc]
    · rw [uh,show 2*a*c=2*(a*c) by ring,eq]; ring
  have d : 3∣F*G := prod ▸ dvd_mul_right _ _
  rcases (show Nat.Prime 3 by decide).dvd_mul.mp d with f|g
  · exact split G F gp fp cop.symm ((add_comm G F).trans sum) ((mul_comm G F).trans prod) f
  · exact split F G fp gp cop sum prod g

/-- Reduce the slope (v+a)/c to A/B. Its denominator is a square. The
numerator must also be a square because the other square class would make
three times a nonzero square a sum of two squares. -/
private theorem descend_slope {u v a c : ℕ} (ap : 0<a) (cp : 0<c)
    (vv : v^2=a^2+3*c^2) (uu : u^2=2*a*c) :
    ∃ s t w : ℕ, 0<t ∧ t.Coprime s ∧ s<v ∧ w^2+3*t^4=s^4 := by
  let p := v+a
  let g := p.gcd c
  let A := p/g
  let B := c/g
  have pp : 0<p := by dsimp [p]; omega
  have gp : 0<g := Nat.gcd_pos_of_pos_left c pp
  have dp : g∣p := Nat.gcd_dvd_left p c
  have dc : g∣c := Nat.gcd_dvd_right p c
  have ga : g*A=p := Nat.mul_div_cancel' dp
  have gb : g*B=c := Nat.mul_div_cancel' dc
  have AP : 0<A := Nat.div_pos (Nat.le_of_dvd pp dp) gp
  have BP : 0<B := Nat.div_pos (Nat.le_of_dvd cp dc) gp
  have ab : A.Coprime B := Nat.coprime_div_gcd_div_gcd gp
  have ident : (g*A)^2=3*(g*B)^2+2*a*p := by
    rw [ga,gb]; dsimp only [p]; nlinarith only [vv]
  have ge : 3*B^2 ≤ A^2 := by
    by_contra! lt
    have neg := Nat.mul_lt_mul_of_pos_left lt (pow_pos gp 2)
    nlinarith only [neg,ident,Nat.zero_le (2*a*p)]
  let D := A^2-3*B^2
  have sub : 3*B^2+D=A^2 := Nat.add_sub_of_le ge
  have gd : g^2*D=2*a*p := by
    have eq := congrArg (fun n => g^2*n) sub
    nlinarith only [eq,ident]
  have raw : (u*p)^2=(g^2)^2*(A*B*D) := by
    calc (u*p)^2 = (2*a*p)*(p*c) := by rw [mul_pow,uu]; ring
         _ = (g^2*D)*((g*A)*(g*B)) := by rw [gd,ga,gb]
         _ = _ := by ring
  obtain ⟨w,hw⟩ := unscale (pow_pos gp 2) raw
  have bd : B.Coprime D := by
    apply Nat.coprime_of_dvd
    intro l pr lb ld
    have h : l∣A^2 := sub ▸ dvd_add (dvd_mul_of_dvd_right (dvd_pow lb (by decide : 2≠0)) 3) ld
    exact (Nat.not_coprime_of_dvd_of_dvd pr.one_lt (pr.dvd_of_dvd_pow h) lb) ab
  obtain ⟨t,w',tb,hw'⟩ := square_pair (ab.symm.mul_right bd)
    (show B*(A*D)=w^2 by rw [hw]; ring)
  have tp : 0<t := by by_contra! hn; simp [tb,show t=0 by omega] at BP
  have gcd3 : A.gcd D ∣ 3 := by
    let d := A.gcd D
    have da : d∣A := Nat.gcd_dvd_left _ _
    have dd : d∣D := Nat.gcd_dvd_right _ _
    have d3 : d∣3*B^2 := (Nat.dvd_add_iff_left dd).mpr (sub ▸ dvd_pow da (by decide : 2≠0))
    exact ((ab.coprime_dvd_left da).pow_right 2).dvd_of_dvd_mul_right d3
  obtain ⟨s,hs|hs⟩ := square_class AP hw' gcd3
  · have sp : 0<s := by by_contra! hn; simp [hs,show s=0 by omega] at AP
    obtain ⟨w0,eq⟩ := unscale sp (show w'^2=s^2*D by rw [←hw',hs])
    have av : a<v := by
      by_contra! va
      have bad := Nat.pow_le_pow_left va 2
      have pos := pow_pos cp 2
      omega
    have below : s<v := by
      have bound : A≤p := Nat.div_le_self _ _
      change A≤v+a at bound
      by_contra! vs
      have square := Nat.pow_le_pow_left vs 2
      have tw : 2≤v := by omega
      have two := Nat.mul_le_mul_right v tw
      rw [←pow_two] at two
      omega
    have cop : t.Coprime s := ab.symm.coprime_dvd_left
      (tb ▸ dvd_pow_self t (by decide : 2≠0)) |>.coprime_dvd_right
      (hs ▸ dvd_pow_self s (by decide : 2≠0))
    refine ⟨s,t,w0,tp,cop,below,?_⟩
    rw [hs,tb] at sub
    rw [eq]
    nlinarith only [sub]
  · have sp : 0<s := by by_contra! hn; simp [hs,show s=0 by omega] at AP
    have Dform : D=3*(3*s^4-t^4) := by
      dsimp only [D]; rw [hs,tb,Nat.mul_sub]; congr 1 <;> ring
    obtain ⟨j,eq⟩ := unscale (show 0<3*s by positivity)
      (show w'^2=(3*s)^2*(3*s^4-t^4) by rw [←hw',hs,Dform]; ring)
    have small : t^4 ≤ 3*s^4 := by rw [hs,tb] at ge; nlinarith only [ge]
    have add := Nat.sub_add_cancel small
    exact (not_three_square_sum (pow_pos sp 2)
      (show j^2+(t^2)^2=3*(s^2)^2 by rw [eq]; nlinarith only [add])).elim

private theorem no_primitive_quartic (v : ℕ) :
    ∀ u z : ℕ, 0<u → u.Coprime v → z^2+3*u^4=v^4 → False := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    intro u z up cp he
    obtain ⟨a,c,ap,cpos,vv,uu⟩ := split_quartic up cp he
    obtain ⟨s,t,w,tp,cop,lt,eq⟩ := descend_slope ap cpos vv uu
    exact ih s lt t w tp cop eq

/-- Infinite descent excludes z² + 3u⁴ = v⁴ for every positive u. -/
theorem quartic_three {u v z : ℕ} (up : 0<u) (he : z^2+3*u^4=v^4) : False := by
  let g := u.gcd v
  let U := u/g
  let V := v/g
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ up
  have du : g∣u := Nat.gcd_dvd_left _ _
  have gu : g*U=u := Nat.mul_div_cancel' du
  have gv : g*V=v := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have eq : z^2+g^4*(3*U^4)=g^4*V^4 := by
    rw [←gu,←gv] at he
    nlinarith only [he]
  have le : 3*U^4≤V^4 := by
    by_contra! h
    have lt := Nat.mul_lt_mul_of_pos_left h (pow_pos gp 4)
    omega
  have sq : z^2=(g^2)^2*(V^4-3*U^4) := by
    rw [show (g^2)^2=g^4 by ring,Nat.mul_sub]; omega
  obtain ⟨w,hw⟩ := unscale (pow_pos gp 2) sq
  exact no_primitive_quartic V U w (Nat.div_pos (Nat.le_of_dvd up du) gp)
    (Nat.coprime_div_gcd_div_gcd gp) (by omega)

/-- If the smaller Gaussian coordinate is a square, the local obstruction at
3 suffices. If it is three times a square, coprimality makes the other
coordinate a square, giving precisely Z² + 3u⁴ = v⁴. -/
private theorem small_magnitude {u v s t X : ℕ} (up : 0<u)
    (vp : 0<v) (ss : s=1 ∨ s=3) (tt : t=1 ∨ t=3)
    (cp : (s*u^2).Coprime (t*v^2)) (le : s*u^2 ≤ t*v^2)
    (h : X^2=(s*u^2)*(3*(t*v^2)^2-(s*u^2)^2)) : False := by
  rcases ss with rfl|rfl
  · simp only [one_mul] at h le
    obtain ⟨w,hw⟩ := unscale up h
    have posT : 0<t := by omega
    have posN : 0<t*v^2 := by positivity
    have ll : (u^2)^2≤3*(t*v^2)^2 := by have := Nat.pow_le_pow_left le 2; omega
    exact not_three_square_sum posN (show w^2+(u^2)^2=3*(t*v^2)^2 by omega)
  · rcases tt with rfl|rfl
    · simp only [one_mul] at h le
      have f : 3*(v^2)^2-(3*u^2)^2 = 3*(v^4-3*u^4) := by
        rw [Nat.mul_sub]
        congr 1 <;> ring
      have hx : X^2=(3*u)^2*(v^4-3*u^4) := by rw [h,f];ring
      obtain ⟨w,hw⟩ := unscale (show 0<3*u by positivity) hx
      have ll := Nat.pow_le_pow_left le 2
      have u4 : (3*u^2)^2 = 9*u^4 := by ring
      have v4 : (v^2)^2=v^4 := by ring
      rw [u4,v4] at ll
      exact quartic_three up (show w^2+3*u^4=v^4 by omega)
    · exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1<3) (dvd_mul_right _ _) (dvd_mul_right _ _)) cp

/-- The Gaussian cube descent excludes every odd cube. -/
private theorem cube_excluded_odd {b x y : ℕ}
    (hodd : Odd b) (hx : 0<x) (hy : 0<y) (hc : x.Coprime y) (he : x^4+y^4=b^3) : False := by
  obtain ⟨m,n,ex,ey,_⟩ := gaussian_cube hc hodd he
  let A := m.natAbs
  let B := n.natAbs
  have xx : x^2=A*(m^2-3*n^2).natAbs := by
    simpa only [A,Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_mul] using congrArg Int.natAbs ex
  have yy : y^2=B*(n^2-3*m^2).natAbs := by
    have e : (n^2-3*m^2).natAbs=(3*m^2-n^2).natAbs := by rw [←neg_sub (3*m^2) (n^2),Int.natAbs_neg]
    simpa only [B,e,Int.natAbs_pow,Int.natAbs_natCast,Int.natAbs_mul] using congrArg Int.natAbs ey
  have ap : 0<A := by
    by_contra! h
    have ha : A=0 := by omega
    simp [ha] at xx
    omega
  have bp : 0<B := by
    by_contra! h
    have hn : B=0 := by omega
    simp [hn] at yy
    omega
  have cp := coordinates_coprime hc ex ey
  obtain ⟨u,hu⟩ := square_class ap xx.symm (coefficient cp)
  obtain ⟨v,hv⟩ := square_class bp yy.symm (coefficient cp.symm)
  have pos {M t : ℕ} (h : M=t^2 ∨ M=3*t^2) (hM : 0<M) : 0<t := by
    by_contra! small
    have z : t=0 := by omega
    simp [z] at h
    omega
  have up := pos hu ap
  have vp := pos hv bp
  have repr {M t : ℕ} (h : M=t^2 ∨ M=3*t^2) :
      ∃ s : ℕ, (s=1 ∨ s=3) ∧ M=s*t^2 := by
    rcases h with e|e
    · exact ⟨1,Or.inl rfl,by simpa using e⟩
    · exact ⟨3,Or.inr rfl,e⟩
  obtain ⟨s,ss,es⟩ := repr hu
  obtain ⟨t,tt,et⟩ := repr hv
  rw [←absSquare m,←absSquare n] at xx yy
  rcases le_total A B with le|le
  · have e := smaller_square le xx
    rw [es,et] at e le
    exact small_magnitude up vp ss tt (by rwa [←es,←et]) le e
  · have e := smaller_square le yy
    rw [es,et] at e le
    exact small_magnitude vp up tt ss (by rw [←es,←et]; exact cp.symm) le e

/-- Lucas's theorem. A sum of two coprime positive fourth powers cannot be a cube. -/
theorem lucas_no_cubes {b x y : ℕ} (hx : 0<x) (hy : 0<y)
    (hc : x.Coprime y) (he : x^4+y^4=b^3) : False := by
  rcases Nat.even_or_odd b with even|odd
  · have h2 : 2 ∣ b := even_iff_two_dvd.mp even
    have d4 : 4 ∣ b^3 := (pow_dvd_pow_of_dvd h2 2).trans (pow_dvd_pow b (by decide : 2≤3))
    exact not_four hc (he ▸ d4)
  · exact cube_excluded_odd odd hx hy hc he

end OMA.P_mo_191889_R2_H2_R1_H2

theorem OMA.solution : OMA.R_mo_191889_R2_H2_R1.H2 := by
  intro d x y hx hy hcop he
  exact OMA.P_mo_191889_R2_H2_R1_H2.lucas_no_cubes hx hy hcop he
