import OMAReductions.R_oeis_a380483_R1_H2_R1
import Mathlib

/-! Prime intervals between successive 3-smooth numbers divided by six.
Reuses the reduction and fixed-support approach of @parton69 and @Pirat91.
The intermediate gap is certified from 86 dyadic scales using 36 rational approximants.
The analytic inputs are Dusart (arXiv:1002.0442), Johnston and Yang (arXiv:2204.01980),
and Languasco et al. (doi:10.1007/s12188-025-00293-9). -/

namespace SixPrimeRanks

private def partialSum (z : ℚ) : ℚ :=
  ∑ i ∈ Finset.range 140, z^(2*i+1)/(2*(i:ℚ)+1)

private def remainder (z : ℚ) : ℚ := z^(2*140+1)/(1-z^2)

private theorem bounds (z : ℚ) (hn : 0 ≤ z) (hlt : z < 1) :
    2*(partialSum z : ℝ) ≤ Real.log ((1+(z:ℝ))/(1-z)) ∧
    Real.log ((1+(z:ℝ))/(1-z)) ≤ 2*((partialSum z : ℝ) + (remainder z : ℝ)) := by
  have z0 : 0 ≤ (z:ℝ) := by exact_mod_cast hn
  have z1 : (z:ℝ) < 1 := by exact_mod_cast hlt
  have lo := Real.sum_range_le_log_div z0 z1 140
  have hi := Real.log_div_le_sum_range_add z0 z1 140
  unfold partialSum remainder
  push_cast
  constructor <;> linarith


private theorem log2_bounds : (693147180559945309417232121458176568075500134360255254120680009493393621:ℝ)/10^72 ≤ Real.log 2 ∧ Real.log 2 ≤ (693147180559945309417232121458176568075500134360255254120680009493393622:ℝ)/10^72 := by
  have b := bounds (1/3) (by norm_num) (by norm_num)
  have el : (1 + ((1/3 : ℚ):ℝ)) / (1 - ((1/3 : ℚ):ℝ)) = 2 := by norm_num
  rw [el] at b
  have low : (693147180559945309417232121458176568075500134360255254120680009493393621:ℚ)/10^72 ≤ 2*partialSum (1/3) := by decide +kernel
  have high : 2*(partialSum (1/3)+remainder (1/3)) ≤ (693147180559945309417232121458176568075500134360255254120680009493393622:ℚ)/10^72 := by decide +kernel
  have rlo := (Rat.cast_le (K:=ℝ)).2 low
  have rhi := (Rat.cast_le (K:=ℝ)).2 high
  push_cast at rlo rhi
  exact ⟨rlo.trans b.1, b.2.trans rhi⟩

private theorem log3_bounds : (1098612288668109691395245236922525704647490557822749451734694333637494293:ℝ)/10^72 ≤ Real.log 3 ∧ Real.log 3 ≤ (1098612288668109691395245236922525704647490557822749451734694333637494294:ℝ)/10^72 := by
  have b := bounds (1/2) (by norm_num) (by norm_num)
  have el : (1 + ((1/2 : ℚ):ℝ)) / (1 - ((1/2 : ℚ):ℝ)) = 3 := by norm_num
  rw [el] at b
  have low : (1098612288668109691395245236922525704647490557822749451734694333637494293:ℚ)/10^72 ≤ 2*partialSum (1/2) := by decide +kernel
  have high : 2*(partialSum (1/2)+remainder (1/2)) ≤ (1098612288668109691395245236922525704647490557822749451734694333637494294:ℚ)/10^72 := by decide +kernel
  have rlo := (Rat.cast_le (K:=ℝ)).2 low
  have rhi := (Rat.cast_le (K:=ℝ)).2 high
  push_cast at rlo rhi
  exact ⟨rlo.trans b.1, b.2.trans rhi⟩


private def lower : ℚ := 15849625007211561814537389439478165087598144076924810604557526545 / 10^64
private def upper : ℚ := 15849625007211561814537389439478165087598144076924810604557526546 / 10^64
private noncomputable def alpha := Real.log 3 / Real.log 2

private theorem alpha_bounds : (lower : ℝ) ≤ alpha ∧ alpha ≤ (upper : ℝ) := by
  have lp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold lower upper alpha
  push_cast
  constructor
  · apply (le_div_iff₀ lp).2
    linarith only [log2_bounds.2,log3_bounds.1]
  · apply (div_le_iff₀ lp).2
    linarith only [log2_bounds.1,log3_bounds.2]

private def approximants : Array (ℕ × ℕ) := #[
  (485, 306),
  (485, 306),
  (1054, 665),
  (24727, 15601),
  (24727, 15601),
  (24727, 15601),
  (24727, 15601),
  (24727, 15601),
  (50508, 31867),
  (125743, 79335),
  (176251, 111202),
  (16785921, 10590737),
  (16785921, 10590737),
  (16785921, 10590737),
  (16785921, 10590737),
  (16785921, 10590737),
  (16785921, 10590737),
  (85137581, 53715833),
  (85137581, 53715833),
  (85137581, 53715833),
  (272500658, 171928773),
  (357638239, 225644606),
  (9809721694, 6189245291),
  (9809721694, 6189245291),
  (9809721694, 6189245291),
  (9809721694, 6189245291),
  (10439860591, 6586818670),
  (103768467013, 65470613321),
  (103768467013, 65470613321),
  (103768467013, 65470613321),
  (217976794617, 137528045312),
  (1193652440098, 753110839881),
  (1193652440098, 753110839881),
  (8573543875303, 5409303924479),
  (8573543875303, 5409303924479),
  (8573543875303, 5409303924479),
  (18340740190704, 11571718688839),
  (83130157078217, 52449289519716),
  (83130157078217, 52449289519716),
  (683381996816440, 431166034846567),
  (683381996816440, 431166034846567),
  (683381996816440, 431166034846567),
  (683381996816440, 431166034846567),
  (9115015689657667, 5750934602875680),
  (9115015689657667, 5750934602875680),
  (9115015689657667, 5750934602875680),
  (206745572560704147, 130441933147714940),
  (206745572560704147, 130441933147714940),
  (206745572560704147, 130441933147714940),
  (206745572560704147, 130441933147714940),
  (206745572560704147, 130441933147714940),
  (423372672964960618, 267118416222671843),
  (6724555128221608268, 4242721909926539673),
  (6724555128221608268, 4242721909926539673),
  (6724555128221608268, 4242721909926539673),
  (6724555128221608268, 4242721909926539673),
  (36143248623210700400, 22803850947114245497),
  (36143248623210700400, 22803850947114245497),
  (79641170620168673833, 50247984153525417450),
  (123139092617126647266, 77692117359936589403),
  (202780263237295321099, 127940101513462006853),
  (12261796429850908150604, 7736332199829210068325),
  (12261796429850908150604, 7736332199829210068325),
  (12261796429850908150604, 7736332199829210068325),
  (12261796429850908150604, 7736332199829210068325),
  (12261796429850908150604, 7736332199829210068325),
  (12261796429850908150604, 7736332199829210068325),
  (49373105075258054570781, 31150961018190238869556),
  (49373105075258054570781, 31150961018190238869556),
  (2727782575569043909543559, 1721039188200292347893905),
  (2727782575569043909543559, 1721039188200292347893905),
  (2727782575569043909543559, 1721039188200292347893905),
  (2727782575569043909543559, 1721039188200292347893905),
  (2727782575569043909543559, 1721039188200292347893905),
  (5504938256213345873657899, 3473229337418774934657366),
  (272519130235098249773351391, 171940427682738454384974395),
  (272519130235098249773351391, 171940427682738454384974395),
  (272519130235098249773351391, 171940427682738454384974395),
  (272519130235098249773351391, 171940427682738454384974395),
  (272519130235098249773351391, 171940427682738454384974395),
  (272519130235098249773351391, 171940427682738454384974395),
  (550543198726409845420360681, 347354084702895683704606156),
  (828567267217721441067369971, 522767741723052913024237917),
  (3864812267597295609689840565, 2438425051595107335801557824),
  (3864812267597295609689840565, 2438425051595107335801557824),
  (17944950872042346761961472173, 11322003431549588082278945047)]

private def pair (i : Fin 86) : ℕ × ℕ := approximants[i.val]?.getD (0,0)
private def width (i : Fin 86) : ℕ := 2^(i.val+4)

set_option maxRecDepth 10000 in
private theorem certificates : ∀ i : Fin 86,
    let (p,d) := pair i
    6*width i ≤ d ∧ d ≤ 8*(width i)^2 ∧ d.Coprime p ∧
    (p:ℚ) - 1/d ≤ d*lower ∧ d*upper ≤ (p:ℚ) + 1/d := by decide +kernel

theorem approximant (i : Fin 86) :
    ∃ p d : ℕ, 6*width i ≤ d ∧ d ≤ 8*(width i)^2 ∧ d.Coprime p ∧
      |(d:ℝ)*alpha - p| ≤ 1/d := by
  rcases eq : pair i with ⟨p,d⟩
  have h := certificates i
  rw [eq] at h
  obtain ⟨dl,du,cp,lo,hi⟩ := h
  have l := (Rat.cast_le (K:=ℝ)).2 lo
  have u := (Rat.cast_le (K:=ℝ)).2 hi
  push_cast at l u
  refine ⟨p,d,dl,du,cp,abs_le.mpr ⟨?_,?_⟩⟩
  · have := mul_le_mul_of_nonneg_left alpha_bounds.1 (Nat.cast_nonneg (α:=ℝ) d)
    linarith
  · have := mul_le_mul_of_nonneg_left alpha_bounds.2 (Nat.cast_nonneg (α:=ℝ) d)
    linarith

/-- At all 86 scales, two different exponent vectors cannot nearly cancel
    when the power of 3 changes by at most three scale lengths. -/
theorem log_form_gap (i : Fin 86) (a b : ℤ) (nonzero : a ≠ 0 ∨ b ≠ 0)
    (small : b.natAbs ≤ 3*width i) :
    1 / (24 * (width i : ℝ)^2) < |(a:ℝ)*Real.log 2 + (b:ℝ)*Real.log 3| := by
  obtain ⟨p,d,dl,du,cop,ap⟩ := approximant i
  have wp : 0 < width i := by unfold width; positivity
  have dp : 0 < d := by omega
  have dr : 0 < (d:ℝ) := by exact_mod_cast dp
  have wr : 0 < (width i:ℝ) := by exact_mod_cast wp
  have dz : (0:ℤ) < d := by exact_mod_cast dp
  have nz : a*d+b*p ≠ (0:ℤ) := by
    intro e
    have div : (d:ℤ) ∣ b*p := ⟨-a, by linarith⟩
    have iz : IsCoprime (d:ℤ) (p:ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using cop)
    have divb := iz.dvd_of_dvd_mul_right div
    have bz : b = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs divb (by simpa using (show b.natAbs < d by omega))
    rw [bz] at e
    simp only [zero_mul,add_zero,mul_eq_zero] at e
    rcases e with az | dd
    · tauto
    · omega
  have boundZ : (1:ℤ) ≤ |a*d+b*p| := by exact Int.add_one_le_iff.mpr (abs_pos.mpr nz)
  have boundR : (1:ℝ) ≤ |(a:ℝ)*d+b*p| := by exact_mod_cast boundZ
  have smallR : |(b:ℝ)| ≤ d/2 := by
    have ab : (b.natAbs:ℝ) = |(b:ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [← ab]
    have h : 2*b.natAbs ≤ d := by omega
    have hh : 2*(b.natAbs:ℝ) ≤ (d:ℝ) := by exact_mod_cast h
    linarith
  have err : |(b:ℝ)*((d:ℝ)*alpha-p)| ≤ 1/2 := by
    rw [abs_mul]
    calc
      _ ≤ (d/2:ℝ)*(1/d) := mul_le_mul smallR ap (abs_nonneg _) (by positivity)
      _ = 1/2 := by field_simp
  have id : (a:ℝ)*d+b*p = (d:ℝ)*(a+b*alpha) - b*(d*alpha-p) := by ring
  rw [id] at boundR
  have sub := abs_sub _ _ |>.trans' boundR
  rw [abs_mul (d:ℝ), abs_of_pos dr] at sub
  have magnitude : 1/2 ≤ (d:ℝ)*|a+b*alpha| := by linarith
  have lo : (2/3:ℝ) < Real.log 2 := by linarith only [log2_bounds.1]
  have scaled : (1:ℝ)/3 < (d:ℝ) * |(a:ℝ)*Real.log 2+b*Real.log 3| := by
    have ident : (a:ℝ)*Real.log 2+b*Real.log 3 = Real.log 2*(a+b*alpha) := by
      unfold alpha
      field_simp [ne_of_gt (Real.log_pos (by norm_num : (1:ℝ)<2))]
    rw [ident, abs_mul, abs_of_pos (by linarith : 0 < Real.log 2)]
    nlinarith only [mul_le_mul_of_nonneg_left magnitude (le_of_lt (by linarith : 0 < Real.log 2)),lo]
  change 1 / (24 * (width i : ℝ)^2) < _
  apply (div_lt_iff₀ (by positivity)).2
  have ud : (d:ℝ) ≤ 8*(width i:ℝ)^2 := by exact_mod_cast du
  nlinarith only [scaled,mul_le_mul_of_nonneg_right ud (abs_nonneg ((a:ℝ)*Real.log 2+b*Real.log 3))]


private theorem select_width (L : ℝ) (lo : 16 ≤ L) (hi : L < 2^90) :
    ∃ i : Fin 86, (width i:ℝ) ≤ L ∧ L < 2*(width i:ℝ) := by
  let P := fun k : ℕ => L < (2:ℝ)^(k+5)
  have ex : ∃ k, P k := ⟨85, hi⟩
  let k := Nat.find ex
  have cap : k ≤ 85 := Nat.find_min' ex (show P 85 from hi)
  have upper : L < (2:ℝ)^(k+5) := Nat.find_spec ex
  have lower : (2:ℝ)^(k+4) ≤ L := by
    by_cases h : k=0
    · norm_num [h]; exact lo
    · have pred := Nat.find_min ex (m:=k-1) (by change k-1<k; omega)
      have e : k-1+5=k+4 := by omega
      simpa [P,e] using pred
  refine ⟨⟨k,by omega⟩,?_,?_⟩
  · simpa [width] using lower
  · simpa [width,show k+5=(k+4)+1 by omega,pow_succ,mul_comm] using upper

/-- The smooth-gap inequality needed in Dusart's interval. All exponents and
    all endpoints in the indicated range are covered. -/
theorem smooth_gap {a b c d : ℕ} {s t L : ℝ}
    (hs : s=2^a*3^b) (ht : t=2^c*3^d) (ord : s<t) (nextBound : t ≤ 2*s)
    (logx : L=Real.log (s/6)) (lo : 16 ≤ L) (hi : L < 2^90) :
    1/(25*L^2) < Real.log (t/s) := by
  obtain ⟨i,wl,wu⟩ := select_width L lo hi
  have sp : 0 < s := hs ▸ (by positivity : 0 < (2:ℝ)^a*3^b)
  have tp := sp.trans ord
  have logs : Real.log s = a*Real.log 2+b*Real.log 3 := by
    rw [hs,Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have logt : Real.log t = c*Real.log 2+d*Real.log 3 := by
    rw [ht,Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  have ln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ln3 : 1 < Real.log 3 := by linarith only [log3_bounds.1]
  have two : Real.log 2 < 1 := by linarith only [log2_bounds.2]
  have six : Real.log 6 < 2 := by
    rw [show (6:ℝ)=2*3 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith only [log2_bounds.2,log3_bounds.2]
  have big : Real.log t ≤ Real.log 2 + Real.log s := by
    rw [← Real.log_mul (by norm_num : (2:ℝ) ≠ 0) sp.ne']
    exact Real.log_le_log tp nextBound
  rw [Real.log_div sp.ne' (by norm_num)] at logx
  have w16 : 16 ≤ width i := by
    unfold width
    exact Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 4 ≤ i.val+4)
  have w16r : (16:ℝ) ≤ width i := by exact_mod_cast w16
  have wi : 0 < (width i : ℝ) := by linarith only [w16r]
  have db : (d:ℝ) ≤ 3*width i := by
    nlinarith only [logt,big,logx,wu,two,six,mul_nonneg (Nat.cast_nonneg (α:=ℝ) c) ln2.le,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (sub_nonneg.mpr ln3.le),w16r]
  have bb : (b:ℝ) ≤ 3*width i := by
    nlinarith only [logs,logx,wu,six,mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) ln2.le,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) b) (sub_nonneg.mpr ln3.le),w16r]
  have db' : d ≤ 3*width i := by exact_mod_cast db
  have bb' : b ≤ 3*width i := by exact_mod_cast bb
  have nz : (c:ℤ)-a ≠ 0 ∨ (d:ℤ)-b ≠ 0 := by
    by_contra! hh
    have ec : c=a := by omega
    have ed : d=b := by omega
    rw [hs,ht,ec,ed] at ord
    exact (lt_irrefl _ ord)
  have form := log_form_gap i ((c:ℤ)-a) ((d:ℤ)-b) nz (by omega)
  push_cast at form
  have eq : Real.log (t/s) = (c-a)*Real.log 2+(d-b)*Real.log 3 := by
    rw [Real.log_div tp.ne' sp.ne',logt,logs]
    ring
  rw [← eq,abs_of_pos (Real.log_pos ((one_lt_div sp).2 ord))] at form
  refine lt_trans ?_ form
  apply one_div_lt_one_div_of_lt (by positivity)
  nlinarith only [sq_nonneg (L-width i), mul_nonneg (sub_nonneg.mpr wl) (by positivity : (0:ℝ) ≤ width i),sq_pos_of_pos (by positivity : (0:ℝ)<width i)]

end SixPrimeRanks



namespace SixPrimeRanks
private def supported (n : ℕ) : Prop := 0<n ∧ n.primeFactors ⊆ (6:ℕ).primeFactors

-- The infinitude argument is the one used by @parton69 in the parent reduction.
private theorem infinite_supported : (Set.ofPred supported).Infinite := by
  refine (Set.infinite_range_of_injective
    (pow_right_injective₀ (by decide : 0 < (2 : ℕ)) (by decide))).mono ?_
  rintro _ ⟨k, rfl⟩
  refine ⟨by positivity, ?_⟩
  by_cases hk : k=0
  · simp [hk]
  · rw [Nat.primeFactors_pow _ hk]
    exact Nat.primeFactors_mono (by decide : 2 ∣ 6) (by decide)

private theorem smooth_exponents {m : ℕ} (h : supported m) : ∃ a b : ℕ, m=2^a*3^b := by
  refine ⟨m.factorization 2,m.factorization 3,?_⟩
  calc
    m = ∏ p ∈ m.primeFactors,p^m.factorization p := Nat.prod_primeFactors_pow_factorization h.1.ne'
    _ = ∏ p ∈ (6:ℕ).primeFactors,p^m.factorization p := by
      apply Finset.prod_subset h.2
      intro p _ hp
      have z : m.factorization p=0 := Finsupp.notMem_support_iff.mp hp
      simp [z]
    _ = _ := by rw [show (6:ℕ).primeFactors={2,3} by decide +kernel]; simp

private theorem tail_lower {k : ℕ} (hk : 507 ≤ k) : 6*2^24 ≤ Nat.nth supported k := by
  by_contra! small
  let box := ((Finset.range 27) ×ˢ (Finset.range 17)).image (fun ab : ℕ × ℕ => 2^ab.1*3^ab.2)
  have bound : ((Finset.range (k+1)).image (Nat.nth supported)) ⊆ box := by
    intro m hm
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hm
    have mi := Nat.nth_monotone infinite_supported (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    obtain ⟨a,b,eq⟩ := smooth_exponents (Nat.nth_mem_of_infinite infinite_supported i)
    have al : a<27 := by
      by_contra! h
      have ha := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) h
      have hg := Nat.le_mul_of_pos_right (2^a) (pow_pos (by decide : 0<(3:ℕ)) b)
      omega
    have bl : b<17 := by
      by_contra! h
      have hb := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) h
      have hg := Nat.le_mul_of_pos_left (3^b) (pow_pos (by decide : 0<(2:ℕ)) a)
      omega
    exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨Finset.mem_range.mpr al,Finset.mem_range.mpr bl⟩,eq.symm⟩
  have lower := Finset.card_le_card bound
  rw [Finset.card_image_of_injective _ (Nat.nth_strictMono infinite_supported).injective,Finset.card_range] at lower
  have upper : box.card ≤ 27*17 := by
    exact (Finset.card_image_le.trans (by simp))
  omega

private theorem successor_le_double (k : ℕ) : Nat.nth supported (k+1) ≤ 2*Nat.nth supported k := by
  let m := Nat.nth supported k
  have mem : supported m := Nat.nth_mem_of_infinite infinite_supported k
  by_contra! contra
  have twice : supported (2*m) := by
    refine ⟨by have := mem.1; omega,?_⟩
    rw [Nat.primeFactors_mul (by decide) mem.1.ne']
    exact Finset.union_subset (Nat.primeFactors_mono (by decide : 2 ∣ 6) (by decide)) mem.2
  have le := Nat.le_nth_of_lt_nth_succ contra twice
  change 2*m ≤ m at le
  have := mem.1
  omega
end SixPrimeRanks


namespace OMA.R_oeis_a380483_R1_H2_R1_H2_R1
open SixPrimeRanks

/-- The short prime interval in Dusart, Proposition 6.8, for the range used here. -/
def H1 : Prop := ∀ x : ℝ, 396738 < x → Real.log x < 2^90 →
  ∃ p : ℕ, p.Prime ∧ x ≤ p ∧ (p:ℝ) ≤ x*(1+1/(25*(Real.log x)^2))

/-- The very large prime interval furnished by the explicit theta error bound
of Johnston and Yang, Corollary 1.2. -/
def H2 : Prop := ∀ x : ℝ, 0 < x → 2^90 ≤ Real.log x →
  ∃ p : ℕ, p.Prime ∧ x ≤ p ∧ (p:ℝ) ≤ x*(1+1/(8*Real.log x)^2000000000)

/-- The very large smooth-number gap following from Languasco, Luca, Moree
and Togbé, Theorem 1.3 for the prime pair 2,3. -/
def H3 : Prop := ∀ a b c d : ℕ, let s : ℝ := 2^a*3^b; let t : ℝ := 2^c*3^d
  s<t → 2^90 ≤ Real.log (s/6) → s*(1+1/(8*Real.log (s/6))^2000000000)<t

theorem main : H1 → H2 → H3 → OMA.R_oeis_a380483_R1_H2_R1.H2 := by
  intro medium huge gap k hk
  let s := Nat.nth supported k
  let t := Nat.nth supported (k+1)
  let x : ℝ := s/6
  have hs : supported s := Nat.nth_mem_of_infinite infinite_supported k
  have ht : supported t := Nat.nth_mem_of_infinite infinite_supported (k+1)
  obtain ⟨a,b,ns⟩ := smooth_exponents hs
  obtain ⟨c,d,nt⟩ := smooth_exponents ht
  have rs : (s:ℝ)=2^a*3^b := by exact_mod_cast ns
  have rt : (t:ℝ)=2^c*3^d := by exact_mod_cast nt
  have ordN : s<t := Nat.nth_strictMono infinite_supported (Nat.lt_succ_self k)
  have ord : (s:ℝ)<t := by exact_mod_cast ordN
  have near : (t:ℝ)≤2*s := by exact_mod_cast successor_le_double k
  have lowN : 6*2^24 ≤ s := tail_lower hk
  have lowR : (6:ℝ)*2^24 ≤ s := by exact_mod_cast lowN
  have xlow : (2:ℝ)^24 ≤ x := by dsimp [x]; linarith
  have numeric : 396738 < x := by linarith only [xlow]
  have xp : 0 < x := by linarith
  have sp : (0:ℝ) < s := by exact_mod_cast hs.1
  have tp : (0:ℝ) < t := sp.trans ord
  have lo : 16 ≤ Real.log x := by
    have mon := Real.log_le_log (by positivity) xlow
    rw [Real.log_pow] at mon
    norm_num at mon
    linarith only [mon,log2_bounds.1]
  have existsP : ∃ p : ℕ, p.Prime ∧ x ≤ p ∧ (p:ℝ)<t/6 := by
    by_cases mid : Real.log x < 2^90
    · obtain ⟨p,pp,l,u⟩ := medium x numeric mid
      have loggap := smooth_gap rs rt ord near (L:=Real.log x) rfl lo mid
      have tangent := Real.log_le_sub_one_of_pos (div_pos tp sp)
      have rel : 1+1/(25*(Real.log x)^2) < (t:ℝ)/s := by linarith
      have prod := (lt_div_iff₀ sp).mp rel
      refine ⟨p,pp,l,?_⟩
      dsimp [x] at u ⊢
      linarith only [u,prod]
    · have hi := le_of_not_gt mid
      obtain ⟨p,pp,l,u⟩ := huge x xp hi
      have bound := gap a b c d (by simpa only [← rs,← rt] using ord) (by simpa only [← rs] using hi)
      simp only [← rs,← rt] at bound
      refine ⟨p,pp,l,?_⟩
      dsimp [x] at u
      linarith only [u,bound]
  obtain ⟨p,pp,lb,ub⟩ := existsP
  have p7 : (7:ℝ) ≤ p := by linarith
  have low : (s:ℝ) ≤ 6*p := by dsimp [x] at lb; linarith
  have high : (6:ℝ)*p<t := by linarith
  exact ⟨p,pp,by exact_mod_cast p7,by exact_mod_cast low,by exact_mod_cast high⟩

end OMA.R_oeis_a380483_R1_H2_R1_H2_R1
