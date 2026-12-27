import OMAStatements.S_mo_507809

namespace BC
open OMA.S_mo_507809 Real Set

def oddPart (x : ℕ) := x.divMaxPow 2
def R (x : ℕ) : Prop := ∃ n, x ∈ layer n
def V (x : ℕ) := R (oddPart x)
def D (x : ℕ) := (x+1)/2
def G (x : ℕ) := ∀ j : ℕ, V (D^[j] x)

lemma pm (x k : ℕ) : oddPart (2^k*x) = oddPart x := Nat.divMaxPow_base_pow_mul (by decide) x k
lemma po {x : ℕ} (h : Odd x) : oddPart x=x := by
  have ho := Nat.odd_iff.mp h
  exact congrArg Prod.snd (Nat.maxPowDvdDiv_of_not_dvd (show ¬2 ∣ x by omega))
lemma edge {x c : ℕ} (hr : R x) (hc : c=1 ∨ c=3) : V (3*x+c) := by
  obtain ⟨n,hn⟩ := hr
  refine ⟨n+1,?_⟩
  rw [layer, Finset.mem_union]
  rcases hc with rfl|rfl
  · exact Or.inl (Finset.mem_image.mpr ⟨x,hn,rfl⟩)
  · exact Or.inr (Finset.mem_image.mpr ⟨x,hn,rfl⟩)

lemma gsucc {x : ℕ} : G x ↔ V x ∧ G (D x) := by
  constructor
  · exact fun h => ⟨h 0,fun j => h (j+1)⟩
  · rintro ⟨h,t⟩ (_|j)
    · exact h
    · exact t j
lemma gd {x : ℕ} (h : G x) (k : ℕ) : G (D^[k] x) := fun j => by
  rw [← Function.iterate_add_apply]; exact h _
lemma gpow (k x : ℕ) : G (2^k*x) ↔ G x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : D (2^(k+1)*x) = 2^k*x := by unfold D; rw [pow_succ]; ring_nf; omega
    rw [gsucc,e]
    exact ⟨fun h => ih.mp h.2,fun h => ⟨by simpa only [V,pm,Function.iterate_zero_apply] using h 0,ih.mpr h⟩⟩
lemma dle (x y k : ℕ) : D^[k] x ≤ y ↔ x ≤ 2^k*y := by
  induction k generalizing x y with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply, ih,pow_succ]; unfold D; rw [mul_right_comm (2^k)]; omega
lemma pref {x s k : ℕ} (hs : 0<s) (e : 3*x+1+2^k=2^k*(3*s)) : D^[k] x=s := by
  have hb : 0<2^k := by positivity
  apply le_antisymm ((dle ..).mpr (by nlinarith only [e,hb]))
  by_contra! hh
  have := (dle x (s-1) k).1 (by omega)
  have hq : s-1+1=s := by omega
  nlinarith only [e,this,show 2^k*(s-1+1)=2^k*s by rw [hq],hb]
lemma step (x : ℕ) (ho : Odd x) (gx : G x) : G (3*x+3) ∧ G (3*x+1) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    have hx := Nat.odd_iff.mp ho
    have rx : R x := by simpa only [V,po ho,Function.iterate_zero_apply] using gx 0
    by_cases x1 : x=1
    · subst x
      have r3 := edge rx (c:=3) (Or.inr rfl)
      have g3 : G 3 := gsucc.mpr ⟨by exact (show V 6 ↔ V 3 by unfold V; exact congrArg R (pm 3 1) ▸ Iff.rfl).mp r3,by exact (gpow 1 1).mpr gx⟩
      exact ⟨(gpow 1 3).mpr g3,(gpow 2 1).mpr gx⟩
    obtain ⟨k,m,hm,em⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : x+1 ≠ 0)
    have hk : 0 < k := by
      cases k with
      | zero => simp only [pow_zero,one_mul] at em; have := Nat.odd_iff.mp hm; omega
      | succ k => omega
    have ed : 2*D x=x+1 := by unfold D; omega
    have gm : G m := (gpow k m).mp (by rw [←em,←ed]; exact (gpow 1 _).mpr (gd gx 1))
    have ml : m<x := by
      have hh : 2 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤k by omega)
      have := Nat.mul_le_mul_right m hh
      omega
    have g3m : G (3*m) := by
      apply gsucc.mpr
      constructor
      · have v := edge rx (c:=3) (Or.inr rfl)
        have e : 3*x+3 = 2^k*(3*m) := by nlinarith
        simpa only [V,e,pm] using v
      · have hh := (ih m ml hm gm).2
        have e : 2^1*D (3*m)=3*m+1 := by have := Nat.odd_iff.mp hm; unfold D; omega
        exact (gpow 1 _).mp (by rwa [e])
    have gg : G (3*x+3) := by rw [show 3*x+3=2^k*(3*m) by nlinarith, gpow]; exact g3m
    refine ⟨gg,?_⟩
    obtain ⟨a,p,hp,ep⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : 3*x+1≠0)
    rw [ep,gpow,gsucc]
    refine ⟨by simpa only [V,ep,pm] using edge rx (c:=1) (Or.inl rfl),?_⟩
    have hp2 := Nat.odd_iff.mp hp
    have hD : 2*D p=p+1 := by unfold D; omega
    by_cases ha : a≤1
    · interval_cases a <;> norm_num at ep
      · omega
      · exact (gpow 2 _).mp (by rwa [show 2^2*D p=3*x+3 by omega])
    have solve (b e : ℕ) (be : 2^a=2^b*e) (hb : 1≤b) (he : e=2 ∨ e=4) (h3 : (e*p+1)%3=0) : G (D p) := by
      let s := (e*p+1)/3
      have hs : Odd s := Nat.odd_iff.mpr (by dsimp [s]; rcases he with rfl|rfl <;> omega)
      have es : 3*s=e*p+1 := by dsimp [s]; omega
      have hsp : 0<s := by have := Nat.odd_iff.mp hs; omega
      have sp := pref hsp (k:=b) (x:=x) (by rw [ep,be,es]; ring)
      have hb2 : 2 ≤ 2^b := Nat.pow_le_pow_right (by decide : 0<2) hb
      have small := (dle x (x-1) b).mpr (by have := Nat.mul_le_mul_right (x-1) hb2; omega)
      have facts := ih s (by omega) hs (sp ▸ gd gx b)
      rcases he with rfl|rfl
      · exact (gpow 2 _).mp (by rw [show 2^2*D p=3*s+1 by omega]; exact facts.2)
      · exact (gpow 3 _).mp (by rw [show 2^3*D p=3*s+3 by omega]; exact facts.1)
    have hn : p%3 ≠ 0 := by
      intro he; have h1 : 3 ∣ 2^a*p := dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero he) _; omega
    by_cases h : p%3=1
    · apply solve (a-1) 2 _ (by omega) (Or.inl rfl) (by omega)
      rw [← pow_succ,show a-1+1=a by omega]
    · have h3 : 3 ≤ a := by
        by_contra! hh
        interval_cases a
        norm_num at ep
        omega
      apply solve (a-2) 4 _ (by omega) (Or.inr rfl) (by omega)
      rw [show 4=2^2 by decide, ←pow_add,show a-2+2=a by omega]

def up (x : ℕ) := if x%4=1 then (3*x+3)/2 else (3*x+1)/2
lemma up_prop {x : ℕ} (ho : Odd x) (hg : G x) : Odd (up x) ∧ G (up x) ∧ x < up x := by
  have h := Nat.odd_iff.mp ho
  obtain ⟨g3,g1⟩ := step x ho hg
  unfold up
  split <;> rename_i H
  · exact ⟨Nat.odd_iff.mpr (by omega),(gpow 1 _).mp (by rwa [show 2^1*((3*x+3)/2)=3*x+3 by omega]),by omega⟩
  · exact ⟨Nat.odd_iff.mpr (by omega),(gpow 1 _).mp (by rwa [show 2^1*((3*x+1)/2)=3*x+1 by omega]),by omega⟩
lemma it_prop {x : ℕ} (ho : Odd x) (hg : G x) (r : ℕ) : Odd (up^[r] x) ∧ G (up^[r] x) ∧ x+r ≤ up^[r] x := by
  induction r with
  | zero => exact ⟨ho,hg,by simp⟩
  | succ r ih => rw [Function.iterate_succ_apply']; obtain ⟨a,b,c⟩ := up_prop ih.1 ih.2.1; exact ⟨a,b,by omega⟩
lemma est (x r : ℕ) : (3/2:ℝ)^r*x ≤ up^[r] x ∧ (up^[r] x:ℝ)+3 ≤ (3/2:ℝ)^r*(x+3) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have lo : 3*up^[r] x ≤ 2*up (up^[r] x) := by unfold up; split <;> omega
    have hi : 2*up (up^[r] x) ≤ 3*up^[r] x+3 := by unfold up; split <;> omega
    rw [Function.iterate_succ_apply',pow_succ]
    have L : (3:ℝ)*up^[r] x ≤ 2*up (up^[r] x) := by exact_mod_cast lo
    have H : (2:ℝ)*up (up^[r] x) ≤ 3*up^[r] x+3 := by exact_mod_cast hi
    constructor <;> nlinarith only [ih.1,ih.2,L,H]

lemma incomm : Irrational (Real.log (3/2) / Real.log 2) := by
  intro ⟨q,hq⟩
  have hp : 0 < log (3/2) / log 2 := div_pos (log_pos (by norm_num)) (log_pos (by norm_num))
  have hq' : 0 < q := by exact_mod_cast (show (0:ℝ)<q by rwa [hq])
  have hn := Rat.num_pos.mpr hq'
  have hd := q.den_pos
  have eq : (q.num.toNat : ℝ)* log 2 = q.den* log (3/2) := by
    have h := hq
    rw [Rat.cast_def] at h
    have hcast : (q.num.toNat : ℝ) = q.num := by exact_mod_cast Int.toNat_of_nonneg hn.le
    rw [hcast]; exact (div_eq_div_iff (by positivity) (log_pos (by norm_num : (1:ℝ)<2)).ne').mp h |>.trans (mul_comm ..)
  have eq' : (2:ℝ)^q.num.toNat = (3/2:ℝ)^q.den := by
    apply Real.log_injOn_pos (show (0:ℝ) < 2^q.num.toNat by positivity) (show (0:ℝ)<(3/2:ℝ)^q.den by positivity)
    simpa only [Real.log_pow] using eq
  rw [div_pow,eq_div_iff (by positivity)] at eq'
  have H : 2^(q.num.toNat+q.den)=3^q.den := by exact_mod_cast (show (2:ℝ)^(q.num.toNat+q.den)=3^q.den by rwa [pow_add])
  have e : 2 ∣ (2:ℕ)^(q.num.toNat+q.den) := dvd_pow_self _ (by omega)
  have hodd : Odd ((3:ℕ)^q.den) := (by decide : Odd (3:ℕ)).pow
  rw [H] at e; have := Nat.odd_iff.mp hodd; omega

lemma scale {l u : ℝ} (hl : 0<l) (hlu : l<u) (hu : u<1) : ∃ r s : ℕ, l < (3/2:ℝ)^r/2^s ∧ (3/2:ℝ)^r/2^s < u := by
  let p := log 2
  have hp : 0<p := log_pos (by norm_num)
  letI : Fact (0<p) := ⟨hp⟩
  let a := log (3/2)
  have ha : 0<a := log_pos (by norm_num)
  have dr : DenseRange (fun n:ℕ => n • (a : AddCircle p)) := denseRange_zsmul_iff_nsmul.mp (AddCircle.denseRange_zsmul_coe_iff.mpr incomm)
  let I := Ioo (log l) (log u)
  have hop : IsOpen ((fun t:ℝ => (t:AddCircle p)) '' I) := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  obtain ⟨r, t, ht, he⟩ := dr.exists_mem_open hop ((Set.nonempty_Ioo.mpr (Real.log_lt_log hl hlu)).image _)
  have e : ((t:ℝ):AddCircle p) = ((r • a:ℝ):AddCircle p) := by simpa only [QuotientAddGroup.mk_nsmul] using he
  obtain ⟨j,hj⟩ := QuotientAddGroup.eq.mp e
  change j • p = -t + r • a at hj
  rw [zsmul_eq_mul,nsmul_eq_mul] at hj
  have hl' : log l < t := ht.1
  have hu' : t < log u := ht.2
  have ht0 := (hu'.trans (Real.log_neg (hl.trans hlu) hu)).le
  have pos : (0:ℝ) ≤ j := by by_contra! h; linarith [mul_neg_of_neg_of_pos h hp, mul_nonneg (Nat.cast_nonneg r) ha.le]
  have cast : (j.toNat : ℝ) = j := by exact_mod_cast Int.toNat_of_nonneg (by exact_mod_cast pos)
  refine ⟨r,j.toNat,?_⟩
  have hlq : log ((3/2:ℝ)^r/2^j.toNat) = t := by
    rw [Real.log_div (by positivity) (by positivity),log_pow,log_pow,cast]
    dsimp only [p,a] at hj
    linarith
  exact ⟨(Real.log_lt_log_iff hl (by positivity)).mp (hlq ▸ hl'), (Real.log_lt_log_iff (by positivity) (hl.trans hlu)).mp (hlq ▸ hu')⟩

lemma complete (y : ℕ) (hy : Odd y) : R y := by
  have base : R 1 := ⟨0,by simp [layer]⟩
  by_cases eq : y=1
  · rwa [eq]
  have yp := Nat.odd_iff.mp hy
  have yy : (1:ℝ)<y := by exact_mod_cast (show 1<y by omega)
  have g1 : G 1 := fun j => by rw [Function.IsFixedPt.iterate (f:=D) (x:=1) (by rfl) j, V, po (by decide : Odd 1)]; exact base
  let z := up^[4*y] 1
  obtain ⟨zo,zg,hz⟩ := it_prop (by decide : Odd 1) g1 (4*y)
  change 1+4*y ≤ z at hz
  have hz' : (1:ℝ)+4*y ≤ z := by exact_mod_cast hz
  have zp : (0:ℝ)<z := by linarith
  have zp3 : 0<(z:ℝ)+3 := by linarith
  obtain ⟨r,s,lr,ur⟩ := scale (l:=((y:ℝ)-1)/z) (u:=(y:ℝ)/(z+3)) (div_pos (by linarith) zp) ((div_lt_div_iff₀ zp zp3).mpr (by nlinarith)) ((div_lt_one zp3).mpr (by linarith))
  have e := est z r
  have vz := (it_prop zo zg r).2.1 s
  change V (D^[s] (up^[r] z)) at vz
  suffices he : D^[s] (up^[r] z) = y by simpa only [he,V,po hy] using vz
  have p2 : 0 < (2:ℝ)^s := by positivity
  have lower := (div_lt_div_iff₀ zp p2).mp lr
  have upper := (div_lt_div_iff₀ p2 zp3).mp ur
  apply le_antisymm ((dle ..).mpr (by exact_mod_cast (show (up^[r] z:ℝ) ≤ 2^s*y by linarith [e.2])))
  by_contra! h
  have e' := (dle (up^[r] z) (y-1) s).mp (by omega)
  have l : (up^[r] z:ℝ) ≤ (2:ℝ)^s*((y-1:ℕ):ℝ) := by exact_mod_cast e'
  rw [Nat.cast_sub (show 1≤y by omega),Nat.cast_one] at l
  nlinarith [e.1]

end BC

theorem OMA.solution : type_of% @OMA.S_mo_507809.main := by
  ext x
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨n,hn⟩
    have part (k : ℕ) (hk : 0 < k) : 0 < k.divMaxPow 2 ∧ Odd (k.divMaxPow 2) := by
      have h := Nat.not_dvd_divMaxPow (p:=2) (by decide) hk.ne'
      exact ⟨by omega,Nat.odd_iff.mpr (by omega)⟩
    cases n with
    | zero => simp [S_mo_507809.layer] at hn; subst x; decide
    | succ n =>
      simp only [Finset.mem_coe, S_mo_507809.layer, Finset.mem_union, Finset.mem_image] at hn
      rcases hn with ⟨z,_,rfl⟩ | ⟨z,_,rfl⟩ <;> apply part <;> omega
  · exact fun h => BC.complete x h.2