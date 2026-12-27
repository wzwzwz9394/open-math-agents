import OMAReductions.R_mo_191889_R2_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- The bit-mask checker is adapted from the cofactor census in the parent reduction.

namespace OMA.P_mo_191889_R2_H2_R1_H4_R1_H2

open OMA.R_mo_191889_R2_H2_R1 (not_four powerful_descent)

private theorem prime_residue {x y p : ℕ} (hc : x.Coprime y) (hp : p.Prime)
    (hne : p ≠ 2) (hd : p ∣ x^4+y^4) : p%8 = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hz := (ZMod.natCast_eq_zero_iff (x^4+y^4) p).mpr hd
  push_cast at hz
  have hy : (y : ZMod p) ≠ 0 := by
    intro hy
    have hx : (x : ZMod p) = 0 := by simpa [hy] using hz
    have gd := Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff x p).mp hx)
      ((ZMod.natCast_eq_zero_iff y p).mp hy)
    rw [show x.gcd y = 1 from hc] at gd
    exact hp.not_dvd_one gd
  let u := (x : ZMod p) / y
  have hu4 : u^4 = -1 := by
    change ((x : ZMod p) / y)^4 = -1
    rw [div_pow,div_eq_iff (pow_ne_zero _ hy)]
    linear_combination hz
  have hu8 : u^8 = 1 := by rw [show 8 = 4*2 by decide,pow_mul,hu4]; norm_num
  have hnot : u^4 ≠ 1 := by
    rw [hu4]
    intro he
    have htwo : (2 : ZMod p) = 0 := by linear_combination -he
    have hle := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 p).mp htwo)
    have := hp.two_le
    omega
  have hd8 := orderOf_dvd_of_pow_eq_one hu8
  have hd4 : ¬ orderOf u ∣ 4 := fun h => hnot (orderOf_dvd_iff_pow_eq_one.mp h)
  have order : orderOf u = 8 := by
    have le := Nat.le_of_dvd (by decide : 0 < 8) hd8
    generalize hh : orderOf u = m at *
    interval_cases m <;> norm_num at *
  have une : u ≠ 0 := by intro h; simp [h] at hu8
  have div := ZMod.orderOf_dvd_card_sub_one une
  rw [order] at div
  obtain ⟨j,hj⟩ := div
  have := hp.two_le
  omega


private theorem extend_bits (p : ℕ) (seed : ℕ) (k i : ℕ) (hi : i<p*2^k)
    (hit : seed.testBit (i%p)=true) :
    (Nat.rec (motive:=fun _ => ℕ) seed (fun k w => w ||| (w <<< (p*2^k))) k).testBit i=true := by
  induction k generalizing i with
  | zero => simpa [Nat.mod_eq_of_lt (by simpa using hi : i<p)] using hit
  | succ k ih =>
    simp only [Nat.testBit_or,Bool.or_eq_true]
    by_cases h : i<p*2^k
    · exact Or.inl (ih i h hit)
    · right
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true]
      refine ⟨by simp;omega,ih _ ?_ ?_⟩
      · have eq : p*2^(k+1)=p*2^k+p*2^k := by ring
        omega
      · have eq : (i-p*2^k)%p=i%p := by
          calc (i-p*2^k)%p = (i-p*2^k+p*2^k)%p := (Nat.add_mul_mod_self_left _ _ _).symm
               _ = i%p := by rw [Nat.sub_add_cancel (by omega)]
        rwa [eq]

/-- Pack one full row period. The bit index is width times row plus column. -/
private theorem period_bit (w : ℕ) (f : ℕ → ℕ) (n i j : ℕ) (hi : i<n) (hj : j<w)
    (h : (f i).testBit j=true) :
    (Nat.rec (motive:=fun _ => ℕ) 0 (fun r v => v ||| (((f r) &&& ((1<<<w)-1)) <<< (w*r))) n).testBit
      (w*i+j)=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [Nat.testBit_or,Bool.or_eq_true]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
    · exact Or.inl (ih lt)
    · right
      have clip : ((1<<<w)-1).testBit j=true := by
        simpa only [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one] using decide_eq_true hj
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true]
      exact ⟨decide_eq_true (by omega),by rw [show w*i+j-w*i=j by omega,Nat.testBit_and,h,clip];rfl⟩

private theorem sheet_bit (w p k : ℕ) (f : ℕ → ℕ) (i j : ℕ) (hi : i<p*2^k) (hj : j<w)
    (h : (f (i%p)).testBit j=true) :
    let base := Nat.rec (motive:=fun _ => ℕ) 0 (fun r v => v ||| (((f r) &&& ((1<<<w)-1)) <<< (w*r))) p
    (Nat.rec (motive:=fun _ => ℕ) base (fun h v => v ||| (v <<< ((w*p)*2^h))) k).testBit (w*i+j)=true := by
  intro base
  have hp : 0<p := by by_contra! e; simp [show p=0 by omega] at hi
  have bound (t N : ℕ) (lt : t<N) : w*t+j<w*N := calc
    w*t+j < w*t+w := Nat.add_lt_add_left hj _
    _ = w*(t+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ lt
  have eq : (w*i+j)%(w*p)=w*(i%p)+j := by
    have de : w*i+j = (w*(i%p)+j)+(w*p)*(i/p) := by
      calc w*i+j = w*(i%p+p*(i/p))+j := by rw [Nat.mod_add_div]
           _ = _ := by ring
    rw [de,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (bound _ _ (Nat.mod_lt _ hp))]
  apply extend_bits
  · simpa only [Nat.mul_assoc] using bound _ _ hi
  · rw [eq]; exact period_bit w f p _ j (Nat.mod_lt _ hp) hj h

/-- A row containing every column except possibly one needs a single
residue check. For any other row, check every column omitted by its mask. -/
private theorem sparse_row_covers (p row j : ℕ) (pass : ℕ → Bool) (hj : j<p) (hit : pass j=true) :
    let clip := (1<<<p)-1
    let missing := (clip-row).log2
    let entry (c : ℕ) := row.testBit c || !(pass c)
    (if (row ||| (1<<<missing)) == clip then entry missing else (List.range p).all entry) = true →
      row.testBit j=true := by
  intro clip missing entry ok
  by_cases eq : (row ||| (1<<<missing))=clip
  · rw [if_pos (beq_iff_eq.mpr eq)] at ok
    by_cases same : j=missing
    · subst j
      simpa only [entry,hit,Bool.not_true,Bool.or_false] using ok
    · have full : clip.testBit j=true := by
        simpa only [clip,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one] using decide_eq_true hj
      have other : ((1:ℕ)<<<missing).testBit j=false := by
        simp [Nat.shiftLeft_eq,Ne.symm same]
      simpa only [←eq,Nat.testBit_or,other,Bool.or_false] using full
  · rw [if_neg (fun e => eq (beq_iff_eq.mp e))] at ok
    have t := List.all_eq_true.mp ok j (List.mem_range.mpr hj)
    simpa only [entry,hit,Bool.not_true,Bool.or_false] using t

/-- Check the two cubics modulo each prime. The rectangular certificate intersects
periodic masks in bounded strips and requires each intersection to be zero. -/
private theorem grid_sieve (realNeg cross : ℤ) (width origin height : ℕ) (classes : List (ℤ × ℤ))
    (gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) :
    let F (m n : ℤ) := (-realNeg)*(m^3-3*m*n^2)-cross*(3*m^2*n-n^3)
    let G (m n : ℤ) := cross*(m^3-3*m*n^2)-realNeg*(3*m^2*n-n^3)
    let res (a : ℤ) (p : ℕ) := (a%(p:ℤ)).toNat
    let seed (code p i : ℕ) := (code >>> (p*i)) &&& ((1 <<< p)-1)
    let valid (g : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
      let (p,inv,k,v,sq,code) := g
      decide (1<p ∧ width+p≤p*2^k ∧ height+p≤p*2^v ∧ (48*inv)%p=1) &&
      (List.range p).all (fun z => sq.testBit (z^2%p)) &&
      (List.range p).all (fun i =>
        let row := seed code p i
        let clip := (1<<<p)-1
        let missing := (clip-row).log2
        let entry (j : ℕ) :=
          let a := res (F i (48*(j:ℤ))) p
          let b := res (G i (48*(j:ℤ))) p
          row.testBit j || !(decide (a≠0 ∨ b≠0) && sq.testBit a && sq.testBit b)
        if (row ||| (1<<<missing)) == clip then entry missing else (List.range p).all entry)
    let sheets (c : ℤ × ℤ) := gates.map (fun g =>
      let (p,inv,k,v,_,code) := g
      let wave (i : ℕ) :=
        let s := seed code p (res (48*(i:ℤ)+c.1-origin) p)
        (Nat.rec (motive:=fun _ => ℕ) s (fun h t => t ||| (t <<< (p*2^h))) k) >>> res ((c.2-origin)*inv) p
      let base := Nat.rec (motive:=fun _ => ℕ) 0 (fun r t => t ||| ((wave r &&& ((1<<<width)-1)) <<< (width*r))) p
      (p,Nat.rec (motive:=fun _ => ℕ) base (fun h t => t ||| (t <<< ((width*p)*2^h))) v))
    let plane (c : ℤ × ℤ) (lo : ℕ) := (sheets c).foldl (fun bits g =>
      if bits == 0 then 0 else bits &&& (g.2 >>> (width*(lo%g.1)))) ((1 <<< (width*height))-1)
    0<height → gates.all valid=true →
    (∀ c ∈ classes, (List.range (width/height+1)).all (fun t => plane c (height*t) == 0)=true) →
    ∀ m n X Y : ℤ, X.natAbs.Coprime Y.natAbs →
    X^2=F m n → Y^2=G m n → ∀ c ∈ classes, ∀ i j : ℕ, i<width → j<width →
    m=48*(i:ℤ)+c.1-origin → n=48*(j:ℤ)+c.2-origin → False := by
  intro F G res seed valid sheets plane tall good empty m n X Y cop ex ey c cm i j hi hj me ne
  have reduced (a : ℤ) {p : ℕ} (hp : 0<p) : (res a p : ℤ)=a%(p:ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne'))
  have small (a : ℤ) {p : ℕ} (hp : 0<p) : res a p<p := by
    have := reduced a hp
    have := Int.emod_lt_of_pos a (by exact_mod_cast hp : (0:ℤ)<p)
    omega
  have congr (a : ℤ) {p : ℕ} (hp : 0<p) : (res a p : ℤ) ≡ a [ZMOD (p:ℤ)] := by
    rw [reduced a hp]; exact Int.mod_modEq _ _
  let lo := height*(i/height)
  let r := i%height
  have split : r+lo=i := Nat.mod_add_div _ _
  have rh : r<height := Nat.mod_lt _ tall
  have hit : ∀ g ∈ sheets c, (g.2 >>> (width*(lo%g.1))).testBit (width*r+j)=true := by
    intro g member
    obtain ⟨⟨p,inv,k,v,sq,code⟩,mem,rfl⟩ := List.mem_map.mp member
    have test := List.all_eq_true.mp good _ mem
    change (decide (1<p ∧ width+p≤p*2^k ∧ height+p≤p*2^v ∧ (48*inv)%p=1) && _ && _)=true at test
    simp only [Bool.and_eq_true,decide_eq_true_eq] at test
    obtain ⟨⟨⟨pp,cover,vcover,inverse⟩,quadratic⟩,table⟩ := test
    have hp : 0<p := by omega
    let off := res ((c.2-origin)*inv) p
    let col := (j+off)%p
    have shift : (48:ℤ)*(inv:ℤ) ≡ 1 [ZMOD (p:ℤ)] :=
      Int.natCast_modEq_iff.mpr (show 48*inv ≡ 1 [MOD p] from inverse.trans (Nat.mod_eq_of_lt pp).symm)
    have left : (res m p : ℤ) ≡ m [ZMOD (p:ℤ)] := congr _ hp
    have right : 48*(col:ℤ) ≡ n [ZMOD (p:ℤ)] := by
      have base : (col:ℤ) ≡ (j:ℤ)+(off:ℤ) [ZMOD (p:ℤ)] :=
        Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _)
      have s := (congr ((c.2-origin)*inv) hp).mul_left 48
      have t := shift.mul_left (c.2-origin)
      have o : (48:ℤ)*off ≡ c.2-origin [ZMOD (p:ℤ)] := by
        calc (48:ℤ)*off ≡ 48*((c.2-origin)*inv) [ZMOD (p:ℤ)] := s
             _ = (c.2-origin)*(48*inv) := by ring
             _ ≡ (c.2-origin)*1 [ZMOD (p:ℤ)] := t
             _ = c.2-origin := by ring
      calc (48:ℤ)*col ≡ 48*((j:ℤ)+off) [ZMOD (p:ℤ)] := base.mul_left 48
           _ = 48*(j:ℤ)+48*off := by ring
           _ ≡ 48*(j:ℤ)+(c.2-origin) [ZMOD (p:ℤ)] := o.add_left _
           _ = n := by rw [ne];ring
    have u := (left.pow 3).sub (((left.mul (right.pow 2)).mul_left 3))
    have vcong := (((left.pow 2).mul right).mul_left 3).sub (right.pow 3)
    have f : F (res m p) (48*(col:ℤ)) ≡ F m n [ZMOD (p:ℤ)] := by
      dsimp only [F]; convert (u.mul_left (-realNeg)).sub (vcong.mul_left cross) using 1 <;> ring
    have g' : G (res m p) (48*(col:ℤ)) ≡ G m n [ZMOD (p:ℤ)] := by
      dsimp only [G]; convert (u.mul_left cross).sub (vcong.mul_left realNeg) using 1 <;> ring
    have sqhit (Z : ℤ) {a : ℤ} (he : a ≡ Z^2 [ZMOD (p:ℤ)]) : sq.testBit (res a p)=true := by
      have h := List.all_eq_true.mp quadratic (res Z p) (List.mem_range.mpr (small Z hp))
      have eq : (res Z p)^2%p=res a p := by
        have w := ((congr Z hp).pow 2).trans he.symm
        dsimp only [Int.ModEq] at w
        apply Int.natCast_inj.mp
        simpa only [Int.natCast_mod,Nat.cast_pow,reduced a hp] using w
      simpa only [eq] using h
    rw [←ex] at f
    rw [←ey] at g'
    have nonzero : res (F (res m p) (48*(col:ℤ))) p≠0 ∨
        res (G (res m p) (48*(col:ℤ))) p≠0 := by
      by_contra! h
      have div {a Z : ℤ} (hz : res a p=0) (e : a ≡ Z^2 [ZMOD (p:ℤ)]) : p∣Z.natAbs^2 := by
        have z : a%(p:ℤ)=0 := by rw [←reduced a hp,hz];rfl
        have d : (p:ℤ) ∣ Z^2 := Int.dvd_of_emod_eq_zero (Eq.trans (show Z^2%(p:ℤ)=a%(p:ℤ) from e.symm) z)
        have dn := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr d)
        simpa only [Int.natAbs_pow] using dn
      exact (Nat.not_coprime_of_dvd_of_dvd pp (div h.1 f) (div h.2 g')) ((cop.pow_left 2).pow_right 2)
    let pass (j : ℕ) :=
      let a := res (F (res m p) (48*(j:ℤ))) p
      let b := res (G (res m p) (48*(j:ℤ))) p
      decide (a≠0 ∨ b≠0) && sq.testBit a && sq.testBit b
    have actual : pass col=true := by
      simp only [pass,nonzero,decide_true,sqhit X f,sqhit Y g',Bool.true_and]
    have cell := sparse_row_covers p (seed code p (res m p)) col pass (Nat.mod_lt _ hp) actual
      (List.all_eq_true.mp table _ (List.mem_range.mpr (small m hp)))
    let wave (t : ℕ) := (Nat.rec (motive:=fun _ => ℕ) (seed code p (res (48*(t:ℤ)+c.1-origin) p))
      (fun h w => w ||| (w <<< (p*2^h))) k) >>> off
    have index : (lo%p+r)%p=i%p := by rw [Nat.mod_add_mod, Nat.add_comm lo r,split]
    have hitrow : (wave ((lo%p+r)%p)).testBit j=true := by
      have cong : (48:ℤ)*(i%p:ℕ)+c.1-origin ≡ m [ZMOD (p:ℤ)] := by
        rw [me]
        exact (((Int.natCast_modEq_iff.mpr (Nat.mod_modEq i p)).mul_left 48).add_right c.1).sub_right _
      have same : res (48*(i%p:ℕ)+c.1-origin) p=res m p := congrArg Int.toNat cong
      dsimp only [wave]
      rw [index,same,Nat.testBit_shiftRight]
      apply extend_bits
      · have := small ((c.2-origin)*inv) hp
        dsimp only [off];omega
      · simpa only [col,Nat.add_comm] using cell
    have lim : lo%p+r < p*2^v := by have := Nat.mod_lt lo hp;omega
    have b := sheet_bit width p v wave (lo%p+r) j lim hj hitrow
    rw [Nat.testBit_shiftRight,show width*(lo%p)+(width*r+j)=width*(lo%p+r)+j by ring]
    exact b
  have all (gs : List (ℕ × ℕ)) (v : ℕ) (hv : v.testBit (width*r+j)=true)
      (h : ∀ g ∈ gs, (g.2 >>> (width*(lo%g.1))).testBit (width*r+j)=true) :
      (gs.foldl (fun bits g => if bits == 0 then 0 else bits &&& (g.2 >>> (width*(lo%g.1)))) v).testBit (width*r+j)=true := by
    induction gs generalizing v with
    | nil => exact hv
    | cons g gs ih =>
      have hv0 : (v == 0) = false := by
        cases h0 : (v == 0)
        · rfl
        · rw [beq_iff_eq.mp h0] at hv; simp at hv
      apply ih
      · dsimp only
        rw [if_neg (by rw [hv0]; decide)]
        simp only [Nat.testBit_and,hv,h _ List.mem_cons_self,Bool.true_and]
      · exact fun g hg => h g (List.mem_cons_of_mem _ hg)
  have pos : width*r+j<width*height := calc
    width*r+j < width*r+width := Nat.add_lt_add_left hj _
    _ = width*(r+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ rh
  have alive : (plane c lo).testBit (width*r+j)=true := all _ _
    (by simpa only [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one] using decide_eq_true pos) hit
  have cleared := List.all_eq_true.mp (empty c cm) (i/height)
    (List.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hi.le)))
  rw [beq_iff_eq.mp cleared] at alive
  simp at alive


/-- Each coordinate is smaller in magnitude than a strict bound for the Euclidean norm. -/
private theorem signed_coordinate {u v h : ℤ} (hp : 0<h) (small : u^2+v^2<h^2) :
    -h<u ∧ u<h := by
  constructor
  · by_contra! he
    nlinarith [sq_nonneg v,mul_nonneg (show 0≤ -u-h by omega) (show 0≤ -u+h by omega)]
  · by_contra! he
    nlinarith [sq_nonneg v,mul_nonneg (show 0≤u-h by omega) (show 0≤u+h by omega)]

/-- A common divisor of the coordinates of W would divide the two square
coordinates of B³W². This also removes the axial representations at k=17². -/
private theorem multiplier_primitive {e f u v : ℤ} {x y : ℕ} (hc : x.Coprime y)
    (xx : (x:ℤ)^2=(e^2-f^2)*u-(2*e*f)*v) (yy : (y:ℤ)^2=(2*e*f)*u+(e^2-f^2)*v) :
    e.natAbs.Coprime f.natAbs := by
  apply Nat.coprime_of_dvd
  intro p hp de df
  obtain ⟨a,ea⟩ := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr de)
  obtain ⟨c,fc⟩ := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr df)
  have dx : (p:ℤ) ∣ (x:ℤ)^2 :=
    ⟨(p:ℤ)*((a^2-c^2)*u-2*a*c*v),by rw [xx,ea,fc];ring⟩
  have dy : (p:ℤ) ∣ (y:ℤ)^2 :=
    ⟨(p:ℤ)*(2*a*c*u+(a^2-c^2)*v),by rw [yy,ea,fc];ring⟩
  have x2 : p∣x^2 := by exact_mod_cast dx
  have y2 : p∣y^2 := by exact_mod_cast dy
  exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt (hp.dvd_of_dvd_pow x2) (hp.dvd_of_dvd_pow y2)) hc

/-- The four sign and conjugation choices for W² give one chart, after
rotating B and, when needed, interchanging x and y. -/
private theorem fixed_cubic_chart (k h : ℕ) (A D : ℤ) (pos : 0<k) (hp : 0<h)
    (bound : (k:ℤ)<(h:ℤ)^2)
    (forms : ∀ i j : Fin (2*h+1), let e := (i.val:ℤ)-h; let f := (j.val:ℤ)-h
      e^2+f^2=(k:ℤ) → e.natAbs.Coprime f.natAbs →
      (e^2-f^2,2*e*f) ∈ [(-A,D),(A,-D),(-A,-D),(A,D)])
    {b x y : ℕ} (odd : Odd b) (hc : x.Coprime y) (he : x^4+y^4=b^3*k^2) :
    ∃ m n X Y : ℤ, m^2+n^2=(b:ℤ) ∧ X.natAbs.Coprime Y.natAbs ∧
      X^2=(-A)*(m^3-3*m*n^2)-D*(3*m^2*n-n^3) ∧
      Y^2=D*(m^3-3*m*n^2)-A*(3*m^2*n-n^3) := by
  obtain ⟨⟨m,n⟩,⟨e,f⟩,fac,bn,wn⟩ := powerful_descent odd pos hc he
  have ex := congrArg Zsqrtd.re fac
  have ey := congrArg Zsqrtd.im fac
  simp [pow_succ] at ex ey
  have xx : (x:ℤ)^2=(e^2-f^2)*(m^3-3*m*n^2)-(2*e*f)*(3*m^2*n-n^3) := by linear_combination ex
  have yy : (y:ℤ)^2=(2*e*f)*(m^3-3*m*n^2)+(e^2-f^2)*(3*m^2*n-n^3) := by linear_combination ey
  have norm : m^2+n^2=(b:ℤ) := by simpa [Zsqrtd.norm,pow_two] using bn
  have qr : e^2+f^2=(k:ℤ) := by simpa [Zsqrtd.norm,pow_two] using wn
  have boundE := signed_coordinate (by exact_mod_cast hp) (qr ▸ bound)
  have boundF := signed_coordinate (u:=f) (v:=e) (h:=(h:ℤ)) (by exact_mod_cast hp) (by rw [add_comm,qr]; exact bound)
  let i : Fin (2*h+1) := ⟨(e+h).toNat,by omega⟩
  let j : Fin (2*h+1) := ⟨(f+h).toNat,by omega⟩
  have ei : (i.val:ℤ)-h=e := by dsimp [i];omega
  have fj : (j.val:ℤ)-h=f := by dsimp [j];omega
  have choices := forms i j
  dsimp only at choices
  rw [ei,fj] at choices
  have candidates := choices qr (multiplier_primitive hc xx yy)
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at candidates
  rcases candidates with ⟨er,fr⟩|⟨er,fr⟩|⟨er,fr⟩|⟨er,fr⟩ <;> rw [er,fr] at xx yy
  · exact ⟨m,n,x,y,norm,by simpa using hc,xx,by linear_combination yy⟩
  · exact ⟨-m,-n,x,y,by linear_combination norm,by simpa using hc,
      by linear_combination xx,by linear_combination yy⟩
  · exact ⟨-n,-m,y,x,by linear_combination norm,by simpa using hc.symm,
      by linear_combination yy,by linear_combination xx⟩
  · exact ⟨n,m,y,x,by linear_combination norm,by simpa using hc.symm,
      by linear_combination yy,by linear_combination xx⟩

/-- The separate square tests modulo 16 and 9 give the chart classes modulo 48. -/
private theorem cubic_classes (A D : ℤ) (c16 c3 classes : List (ℤ × ℤ)) :
    let point (p : ℕ) (a c : ZMod p) : Prop :=
      (∃ X : ZMod p, X^2=(-A:ZMod p)*(a^3-3*a*c^2)-(D:ZMod p)*(3*a^2*c-c^3)) ∧
      (∃ Y : ZMod p, Y^2=(D:ZMod p)*(a^3-3*a*c^2)-(A:ZMod p)*(3*a^2*c-c^3))
    (∀ a c : ZMod 16, point 16 a c → (a^2+c^2).val%2=1 → ((a.val:ℤ),(c.val:ℤ)) ∈ c16) →
    (∀ a c : ZMod 9, point 9 a c → (a^2+c^2).val%3≠0 → ((a.val:ℤ)%3,(c.val:ℤ)%3) ∈ c3) →
    (∀ a c : Fin 48, ((a.val:ℤ)%16,(c.val:ℤ)%16) ∈ c16 → ((a.val:ℤ)%3,(c.val:ℤ)%3) ∈ c3 →
      ((a.val:ℤ),(c.val:ℤ)) ∈ classes) →
    ∀ {b : ℕ} {m n X Y : ℤ}, b%2=1 → b%3≠0 → m^2+n^2=(b:ℤ) →
      X^2=(-A)*(m^3-3*m*n^2)-D*(3*m^2*n-n^3) →
      Y^2=D*(m^3-3*m*n^2)-A*(3*m^2*n-n^3) → (m%48,n%48) ∈ classes := by
  intro point t16 t9 crt b m n X Y odd d3 bn ex ey
  have P (p : ℕ) : point p m n := by
    refine ⟨⟨(X:ZMod p),?_⟩,⟨(Y:ZMod p),?_⟩⟩
    · simpa using congrArg (fun z : ℤ => (z:ZMod p)) ex
    · simpa using congrArg (fun z : ℤ => (z:ZMod p)) ey
  have hn (p : ℕ) : (m:ZMod p)^2+(n:ZMod p)^2=(b:ZMod p) := by
    simpa using congrArg (fun z : ℤ => (z:ZMod p)) bn
  have h16 := t16 _ _ (P 16)
  have h9 := t9 _ _ (P 9)
  simp only [hn,ZMod.val_natCast,ZMod.val_intCast,Nat.cast_ofNat] at h16 h9
  have r16 := h16 (by omega)
  have r3 := h9 (by omega)
  have lift (t : ℤ) : ((t%48).toNat:ℤ)=t%48 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  have take (t : ℤ) : (t%48).toNat<48 := by have := lift t;omega
  have t := crt ⟨_,take m⟩ ⟨_,take n⟩
  simp only [lift] at t
  apply t
  · simpa only [Int.emod_emod_of_dvd _ (by decide : (16:ℤ)∣48)] using r16
  · simpa only [Int.emod_emod_of_dvd _ (by decide : (3:ℤ)∣48),
      Int.emod_emod_of_dvd _ (by decide : (3:ℤ)∣9)] using r3

/-- An empty signed Gaussian grid excludes the entire stated norm range. -/
private theorem exclude_fixed_cofactor (k B h width origin : ℕ) (A D : ℤ) (classes : List (ℤ × ℤ))
    (dims : 0<k ∧ 0<h ∧ (k:ℤ)<(h:ℤ)^2 ∧ 0<origin ∧ (B:ℤ)<(origin:ℤ)^2 ∧ (origin:ℤ)%48=0 ∧
      2*(origin:ℤ)=48*(width:ℤ))
    (forms : ∀ i j : Fin (2*h+1), let e := (i.val:ℤ)-h; let f := (j.val:ℤ)-h
      e^2+f^2=(k:ℤ) → e.natAbs.Coprime f.natAbs →
      (e^2-f^2,2*e*f) ∈ [(-A,D),(A,-D),(-A,-D),(A,D)])
    (residues : ∀ {b : ℕ} {m n X Y : ℤ}, b%2=1 → b%3≠0 → m^2+n^2=(b:ℤ) →
      X^2=(-A)*(m^3-3*m*n^2)-D*(3*m^2*n-n^3) →
      Y^2=D*(m^3-3*m*n^2)-A*(3*m^2*n-n^3) → (m%48,n%48) ∈ classes)
    (grid : ∀ m n X Y : ℤ, X.natAbs.Coprime Y.natAbs →
      X^2=(-A)*(m^3-3*m*n^2)-D*(3*m^2*n-n^3) →
      Y^2=D*(m^3-3*m*n^2)-A*(3*m^2*n-n^3) → ∀ c ∈ classes, ∀ i j : ℕ, i<width → j<width →
      m=48*(i:ℤ)+c.1-origin → n=48*(j:ℤ)+c.2-origin → False)
    {b x y : ℕ} (bound : b≤B) (cop : x.Coprime y) (he : x^4+y^4=b^3*k^2) : False := by
  obtain ⟨kp,hp,kh,op,bo,omod,wide⟩ := dims
  have odd : Odd b := by
    rcases Nat.even_or_odd b with ev|od
    · have d := even_iff_two_dvd.mp ev
      have q : 4∣b^3 := (pow_dvd_pow_of_dvd d 2).trans (pow_dvd_pow b (by decide : 2≤3))
      exact (not_four cop (he ▸ dvd_mul_of_dvd_left q _)).elim
    · exact od
  have unit : b%3≠0 := by
    intro z
    have d := dvd_pow (Nat.dvd_of_mod_eq_zero z) (by decide : 3≠0)
    exact (by decide : 3%8≠1) (prime_residue cop (by decide : Nat.Prime 3) (by decide)
      (he ▸ dvd_mul_of_dvd_left d _))
  obtain ⟨m,n,X,Y,bn,xy,ex,ey⟩ := fixed_cubic_chart k h A D kp hp kh forms odd cop he
  have cs := residues (Nat.odd_iff.mp odd) unit bn ex ey
  have bb : (b:ℤ)<(origin:ℤ)^2 := lt_of_le_of_lt (by exact_mod_cast bound) bo
  have index (v : ℤ) (hv : -(origin:ℤ)<v ∧ v<(origin:ℤ)) :
      ∃ i : ℕ, i<width ∧ v=48*(i:ℤ)+v%48-origin := by
    let i := ((v+origin)/48).toNat
    have vi : (i:ℤ)=(v+origin)/48 := Int.toNat_of_nonneg (by omega)
    exact ⟨i,by omega,by omega⟩
  obtain ⟨i,hi,mi⟩ := index m (signed_coordinate (by exact_mod_cast op) (bn ▸ bb))
  obtain ⟨j,hj,nj⟩ := index n (signed_coordinate (v:=m) (h:=(origin:ℤ)) (by exact_mod_cast op)
    (by rw [add_comm,bn];exact bb))
  exact grid m n X Y xy ex ey (m%48,n%48) cs i j hi hj mi nj


set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem no_cofactor_89 {b x y : ℕ} (bound : b≤73054083499) (cop : x.Coprime y)
    (he : x^4+y^4=b^3*89^2) : False := by
  let classes : List (ℤ × ℤ) := [(17,32),(17,44),(20,23),(20,47),(32,23),(32,47),(41,32),(41,44)]
  refine exclude_fixed_cofactor 89 73054083499 10 11262 270288 39 80 classes
    (by decide +kernel) (by decide +kernel) ?_ ?_ bound cop he
  · apply cubic_classes 39 80 [(0,7),(0,15),(1,0),(1,12),(4,7),(4,15),(9,0),(9,12)] [(2,2)] classes <;> decide +kernel
  · let gates : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [
      (5,2,12,6,0x13,0x19482c),
      (7,6,11,5,0x17,0x40bc039ad00),
      (11,3,11,5,0x23b,0x20c6a00004043229e1a860824a800),
      (13,3,10,4,0x161b,0x16da204dcebc3d0031088846007e1eb9d1026db49e4),
      (17,11,10,4,0x1a317,0x480200460c1c1080a315d00bc8c4c204010209189e805d462a0840c183900200901a316),
      (19,2,10,4,0x30af3,0x12101a2b00481141023915080382407480d08091181038440a908342102243018a44440626211a04103a104f50c),
      (23,12,9,4,0x5335f,0x42106009008404054800070885e08100886268610400a00070508ea40c289604021200088ca340e1592220100329a48180a800895740b224848407e20708e000000),
      (29,26,9,3,0x13d122f3,0x1600880898e11486a0183884056008502c200042049401b0040a58ac500858100408891ec47044b23760406082904408e902194c204b881104a08301037626910711bc488810040d08051a8d281006c014902100021a05080350108e0c02b094438c880880340000000),
      (31,11,9,3,0x121d47b7,0x43812620920f4200882a440ac906004050e4c42248480442a484604e5041082080517a083908509611040c2410480150a003300c4e1040c8280818549120a70000a00c80caa1c848228480600dc900065200c11c010a628800d00c3000a2598802011102c35a00800d2a00d013081c00122050606de2b848),
      (37,27,9,3,0x165e211e9b,0xe4233131c406004e00c27e05690a35c423e801520812019600000c8c0faa51c088c1001113f080c0cba22929c96c3949870a52c9a98512401121023134040020cc02144100ee9a045951814100803201948800800894c02600804140e54d102cba80411420198200101646204244032450cac9a52870c94e1b49ca4a22e9818087c44400418981c52af81098000034c0240825420be211d6284b503f210039003015c646621389a1dee164),
      (41,6,9,3,0x1b382b50737,0x1cdc00ece1007e3c7e009000120002280aaf550160d6b035ac1240000002401004080203988891119e6a314a3159029ce739408011002200010400020800018006000020400204000050028001d0d090b0ba0021021000271381c8e480101202000a83b0dc152541d86e0a900202404001389c0e47240042042000e86848585d000a00500001020010200003000c00008200010400022004400014e739ca04d4629462b3cc444888cf0200810040120000001201ad606b58340557aa80b2000240004003f1e3f00439b801d9c24c7d4af8c8),
      (43,26,9,3,0x35883a3ee53,0x5000024408048062e616d0ab4ca80ac200501600040228950652780039001200105ea30446c064728f6029800010600100a4002104002080001418c2c329810b40442180004040040081812010a0009004c0002000910240101000aa90e4c05e0669c03440b4200b04e3a780a0062040025b0f40151100021064080208880084012000000a05076c84413524c9501a7a80ec982a0e3002ce5712012a2016874a2e01054820000000ccd70e59bb0c264a400c131e38a901020110000a11000440208c1699c44488020302402062da200e1a808060010500008002031818ba11b288235883a3ee52),
      (47,1,8,3,0x4351b2753df,0x1008a3840462a10800484e001050149122244c21086a000006178100ca08218093020308001034b242301a720401000040382214380080142937400006909091e0c284034002c504340118a102c82282090208249900ca80050801449504d0c0428208400202108807e0082013c104e80220c28a89082e020148220020802094eb140d00b7000402d8044012280008544c65001180b0271082004d100464800650608406401888c0244580402c32614124a0b8025080881920c8800824180c00592a71025020180020d0063070202024000eab10200480b42a02a84084082b4ce1082040c04220262420d04814440c24c0408c74020602c2408a9008820024886a22990b82888040239a805100087bcae4d8ac20),
      (53,21,8,3,0x12dd703303aed3,0x16c0038de481468000801a200094000121a000840211415534e98520080c08400112080c2c07d9614c0d1e451805004405109000123c994803511881018a431a44bc3c6b05c1120408004150120800b1422e24e1824401142800a0800aa223320406b8a9032b0b0433090070c17f180280000422580084a00216200140050040c0140001a902094804000148042400c0080948001011000372316204a82314ca8b504909c0209100046020808082031000448601c8490568a994620a90234626600044040009480801801210094000100948204ac000140181005001400234200290800d22100004a00c7f418700486610686a604a8eb010266222a00082800a14405120c3923a214480082405410018102441d06b1e1e912c6128c0408c4560094c9e04000484501101500c513c5819434df01a18082400010818080252cb9655414420008002c240001480022c008000b54093d8e001b412dd703303aed2),
      (59,16,8,3,0x22b62183e7b92bb,0xd215011222148030601064441106ea241c1888504500a1f0124100c01084c8e05c0028200894244680320b30c0028c20b00b01c1348004338a2682089181505012609a900142a0d622080164c201c88e23a9c021249c0008030942015384821c4d168088102907a0e0b622002480810500803911d6000030da86802051222251c240a44489290280c3a004848812011081c8c316008640010ce9000800c2089055994097031248c042508302b056a849022467140940008a3104080286192c00000e22a13021a81a604c80002a2140c051c6085400491e3a2071060001ae0024d9013410904610675210c143a008409304a962454ef120180011184180400017a4c6208a052601809288481e90d182a007c001a00991cc20c019080a23844d9251430182d4040f910a0d21042600000423c150105ae8108a080c91e92900822ec402581362e0142cc000289064984022520025047838904839041501490457900800951008548c1410103090aa2a08d80890610003d5006486051846410036a4052217003240c0a93801c0380c119ada012020520352ca182114102a330100833108491c38002022a52a909800000000000000),
      (61,14,8,3,0x1713e6940a59f23b,0x1040028a10510000d09a918802008a0004000115404082010182030103040002441100089800c024104222432c606084048008410980900039008900428430c10000012000c70a82600042109200ca6024000202420240c010020900044009200490c0380000610020d0100c0080802807000001c2000041b0890000540069422300a00223400a404a4a0000012100540000142810a002086400c88001c840180400040a028180064480401984187000201a0081660901008814008005402110011c9820200120404882020440c844300d42008000251245c2081001ba0004104003500560010410002ec0040821d12452000080215806110980102020890102400a020c9c40044201100080140880404a3340802c0200070c10cc010091300040a0281000100c0509c000898013080002840a14000015004240000029290928016220028062214b001500004884c1000021c00000700a00808018040582004300000e01849002480110004820040181202120210012032980248421000320a8718002000000418610a10248804e000480c8410800901083031a61222104120180088800441120001060406020c040208101544000100028882008c4ac858000050428a001040003713e6940a59f23a)]
    apply grid_sieve 39 80 11262 270288 192 classes gates (by decide)
    · simp only [gates,List.all_cons,List.all_nil,Bool.and_eq_true]
      repeat' apply And.intro
      all_goals decide +kernel
    · intro c hc
      simp only [classes,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end OMA.P_mo_191889_R2_H2_R1_H4_R1_H2

theorem OMA.solution : OMA.R_mo_191889_R2_H2_R1_H4_R1.H2 := by
  intro d x y hd hc he
  exact OMA.P_mo_191889_R2_H2_R1_H4_R1_H2.no_cofactor_89 hd hc he
