import OMAReductions.R_mo_312415_R1_H1_R1_H2_R1

-- Reduction mo-312415.R1.H1.R1.H2.R1.H2.R1 of step mo-312415.R1.H1.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_mo_312415_R1_H1_R1_H2_R1_H2_R1

-- A short descent from a bounded representative. The first case has
-- unit multiplier. The second is needed only if no unit representative
-- exists in the box. Both omit all points with a short tangent move.
-- The output is an explicit certificate for the smaller integer n-j.
def H1 : Prop :=
  ∀ d : ℕ, 0 < d → Squarefree d → d % 4 ≠ 1 →
    ∃ C : ℕ, ∀ n : ℕ, 128 ≤ n → ∀ a x y : ℤ, a.natAbs = 1 →
      x^2 - (d:ℤ)*y^2 = a*n →
      x.natAbs^4 ≤ d*n^2 → d*y.natAbs^4 ≤ n^2 →
      (∀ u v : ℤ, 0 < a*((d:ℤ)*v^2-u^2) →
        ((d:ℤ)*v^2-u^2).natAbs ≤ (Nat.log 2 n)^2 →
        (Nat.log 2 n)^2 < (x*u-(d:ℤ)*y*v).natAbs) →
      ∃ (j b r : ℕ) (z w : ℤ), 0 < j ∧ j ≤ C*(Nat.log 2 n)^2 ∧
        0 < b ∧ b^2 ≤ d ∧ (b:ℤ) ∣ (r:ℤ)^2-d ∧
        (z^2-(d:ℤ)*w^2).natAbs + b*j = b*n

def H2 : Prop :=
  ∀ d : ℕ, 0 < d → Squarefree d → d % 4 ≠ 1 →
    ∃ C : ℕ, ∀ n : ℕ, 128 ≤ n → ∀ a x y : ℤ, 1 < a.natAbs →
      a.natAbs^2 ≤ d →
      (∃ r : ℕ, r < a.natAbs ∧ a ∣ (r:ℤ)^2-d ∧ a ∣ x-(r:ℤ)*y) →
      (∀ z w : ℤ, z.natAbs^4 ≤ d*n^2 → d*w.natAbs^4 ≤ n^2 →
        (z^2-(d:ℤ)*w^2).natAbs ≠ n) →
      x^2 - (d:ℤ)*y^2 = a*n →
      x.natAbs^4 ≤ d*n^2 → d*y.natAbs^4 ≤ n^2 →
      (∀ u v : ℤ, 0 < a*((d:ℤ)*v^2-u^2) →
        ((d:ℤ)*v^2-u^2).natAbs ≤ (Nat.log 2 n)^2 →
        (Nat.log 2 n)^2 < (x*u-(d:ℤ)*y*v).natAbs) →
      ∃ (j b r : ℕ) (z w : ℤ), 0 < j ∧ j ≤ C*(Nat.log 2 n)^2 ∧
        0 < b ∧ b^2 ≤ d ∧ (b:ℤ) ∣ (r:ℤ)^2-d ∧
        (z^2-(d:ℤ)*w^2).natAbs + b*j = b*n

-- A root modulo the whole squarefree part, from the prime roots.
lemma root_crt {d : ℤ} {m : ℕ} (hm : Squarefree m)
    (good : ∀ p : ℕ, p.Prime → p ∣ m → ∃ t : ℕ, (p : ℤ) ∣ (t : ℤ)^2 - d) :
    ∃ t : ℕ, (m : ℤ) ∣ (t : ℤ)^2 - d := by
  have hall (p : ℕ) : ∃ t : ℕ, p ∈ m.primeFactors → (p : ℤ) ∣ (t : ℤ)^2 - d := by
    by_cases hp : p ∈ m.primeFactors
    · obtain ⟨h₁,h₂,_⟩ := Nat.mem_primeFactors.mp hp
      obtain ⟨t, ht⟩ := good p h₁ h₂
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  choose t ht using hall
  obtain ⟨x, hx⟩ := Nat.chineseRemainderOfFinset t id m.primeFactors
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)
    (fun p hp q hq hne => (Nat.coprime_primes
      (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq)).mpr hne)
  refine ⟨x, ?_⟩
  let z : ℤ := (x : ℤ)^2 - d
  have hz (p : ℕ) (hp : p ∈ m.primeFactors) : (p : ℤ) ∣ z := by
    have h := Nat.modEq_iff_dvd.mp ((hx p hp).symm.pow 2)
    simp only [id_eq, Nat.cast_pow] at h
    dsimp [z]
    exact (show (x : ℤ)^2 - d = ((x : ℤ)^2 - (t p : ℤ)^2) + ((t p : ℤ)^2 - d)
      by ring) ▸ dvd_add h (ht p hp)
  change (m : ℤ) ∣ z
  by_cases he : z = 0
  · simp [he]
  have hd : m ∣ z.natAbs := by
    rw [← Nat.prod_primeFactors_of_squarefree hm, Nat.prod_primeFactors_dvd_iff (by omega)]
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, by
      simpa using Int.natAbs_dvd_natAbs.mpr (hz p hp),by omega⟩
  exact Int.natAbs_dvd_natAbs.mp (by simpa using hd)


-- A primitive vector and a companion in the congruence lattice.
lemma fourth_spec (n : ℕ) : n.sqrt.sqrt ^ 4 ≤ n ∧ n < (n.sqrt.sqrt+1)^4 := by
  have h := Nat.sqrt_le n.sqrt
  have hu := Nat.lt_succ_sqrt n.sqrt
  have hx := Nat.sqrt_le n
  have hux := Nat.lt_succ_sqrt n
  rw [show (4:ℕ)=2*2 by decide,pow_mul,pow_mul,pow_two n.sqrt.sqrt,pow_two (n.sqrt.sqrt+1)]
  constructor
  · exact (Nat.pow_le_pow_left h 2).trans (by rw [pow_two]; exact hx)
  · apply lt_of_lt_of_le hux
    rw [pow_two]
    exact Nat.mul_le_mul hu hu

lemma box_size {d : ℕ} (hd : 0 < d) (n : ℕ) :
    n < ((d*n^2).sqrt.sqrt+1)*((n^2/d).sqrt.sqrt+1) := by
  have h1 := (fourth_spec (d*n^2)).2
  have h2 := (Nat.div_lt_iff_lt_mul hd).mp (fourth_spec (n^2/d)).2
  have h3 := Nat.mul_lt_mul_of_lt_of_lt h1 h2
  apply (Nat.pow_lt_pow_iff_left (by decide : 4 ≠ 0)).mp
  apply (Nat.mul_lt_mul_left hd).mp
  rw [mul_pow]
  convert h3 using 1 <;> ring

lemma norm_nonzero {d x y : ℕ} (hd : 0 < d) (hs : Squarefree d) (hne : d ≠ 1)
    (h : x ≠ 0 ∨ y ≠ 0) : x^2 ≠ d*y^2 := by
  intro he
  have hy : y ≠ 0 := by
    intro e
    simp [e] at he
    omega
  have hx : x ≠ 0 := by
    intro e
    have := mul_ne_zero hd.ne' (pow_ne_zero 2 hy)
    rw [← he,e] at this
    simp at this
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hne
  have hval := congrArg (fun n : ℕ => n.factorization p) he
  rw [Nat.factorization_mul hd.ne' (pow_ne_zero 2 hy),Nat.factorization_pow,Nat.factorization_pow,
    Finsupp.add_apply,Finsupp.smul_apply,Finsupp.smul_apply,smul_eq_mul,smul_eq_mul,
    Nat.factorization_eq_one_of_squarefree hs hp hpd] at hval
  omega

lemma signed_collision {d n t X Y : ℕ} (hn : 0 < n)
    (_ht : (n : ℤ) ∣ (t : ℤ)^2 - (d : ℤ)) (hb : n < (X+1)*(Y+1)) :
    ∃ x y : ℤ, x.natAbs ≤ X ∧ y.natAbs ≤ Y ∧ (x ≠ 0 ∨ y ≠ 0) ∧
      (n : ℤ) ∣ x - (t:ℤ)*y := by
  let _ : NeZero n := ⟨hn.ne'⟩
  let f (a : Fin (X+1) × Fin (Y+1)) := (a.1.val : ZMod n) - (t : ZMod n)*a.2.val
  have hc : Fintype.card (ZMod n) < Fintype.card (Fin (X+1) × Fin (Y+1)) := by
    rwa [ZMod.card,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  obtain ⟨a,b,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  let x : ℤ := (a.1.val:ℤ)-b.1.val
  let y : ℤ := (a.2.val:ℤ)-b.2.val
  have hx := a.1.isLt
  have hx' := b.1.isLt
  have hy := a.2.isLt
  have hy' := b.2.isLt
  refine ⟨x,y,by unfold x; omega,by unfold y; omega,?_,?_⟩
  · by_contra! h
    dsimp [x,y] at h
    exact hne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    unfold x y
    push_cast
    unfold f at he
    linear_combination he

lemma primitive_vector {n t X Y : ℕ} {x y : ℤ}
    (hx : x.natAbs ≤ X) (hy : y.natAbs ≤ Y) (hxy : x ≠ 0 ∨ y ≠ 0)
    (hdiv : (n:ℤ) ∣ x - (t:ℤ)*y) :
    ∃ k v u w : ℤ, k*w-v*u=1 ∧ ((n:ℤ)*k+t*v).natAbs ≤ X ∧ v.natAbs ≤ Y ∧
        ((n:ℤ)*k+t*v ≠ 0 ∨ v ≠ 0) := by
  obtain ⟨z,hz⟩ := hdiv
  let g := z.gcd y
  obtain ⟨k,hk⟩ := Int.gcd_dvd_left z y
  obtain ⟨v,hv⟩ := Int.gcd_dvd_right z y
  have he : x = (g:ℤ)*((n:ℤ)*k+t*v) := by
    change z = (g:ℤ)*k at hk
    change y = (g:ℤ)*v at hv
    rw [hk,hv] at hz
    linear_combination hz
  change y = (g:ℤ)*v at hv
  have hg : 0 < g := by
    by_contra! h
    have h0 : g=0 := by omega
    rw [h0] at he hv
    simp at he hv
    omega
  refine ⟨k,v,-z.gcdB y,z.gcdA y,?_,?_,?_,?_⟩
  · have h := Int.gcd_eq_gcd_ab z y
    have h1 : (g:ℤ) = ((g:ℤ)*k)*z.gcdA y + ((g:ℤ)*v)*z.gcdB y := by
      rw [← hk,← hv]
      exact h
    apply mul_left_cancel₀ (show (g:ℤ) ≠ 0 by omega)
    linear_combination -h1
  · rw [he,Int.natAbs_mul,Int.natAbs_natCast] at hx
    exact (Nat.le_mul_of_pos_left _ hg).trans hx
  · rw [hv,Int.natAbs_mul,Int.natAbs_natCast] at hy
    exact (Nat.le_mul_of_pos_left _ hg).trans hy
  · by_contra! h
    rw [h.1,mul_zero] at he
    rw [h.2,mul_zero] at hv
    omega

lemma companion {n t d c k v u w : ℤ} (hc : t^2-d=n*c) (h : k*w-v*u=1) :
    ∃ a b : ℤ, (n*k+t*v)^2 - d*v^2 = a*n ∧ a ∣ b^2-d ∧ a ∣ n*k+t*v+b*v := by
  let a := n*k^2 + 2*t*k*v + c*v^2
  let b := n*k*u + t*(k*w+v*u) + c*v*w
  refine ⟨a,b,?_,?_,?_⟩
  · dsimp [a]
    linear_combination v^2*hc
  · refine ⟨n*u^2 + 2*t*u*w + c*w^2,?_⟩
    have he : b^2 - a*(n*u^2+2*t*u*w+c*w^2) = (t^2-n*c)*(k*w-v*u)^2 := by
      unfold a b
      ring
    rw [h,show t^2-n*c = d by linear_combination hc] at he
    linear_combination he
  · refine ⟨w,?_⟩
    unfold a b
    linear_combination -(n*k+t*v)*h

lemma reduce_root {a b x y d : ℤ} (ha : a ≠ 0) (hb : a ∣ b^2-d) (hx : a ∣ x-b*y) :
    ∃ r : ℕ, r < a.natAbs ∧ (a.natAbs:ℤ) ∣ (r:ℤ)^2-d ∧ (a.natAbs:ℤ) ∣ x-(r:ℤ)*y := by
  let m := (a.natAbs : ℤ)
  have hm : 0 < m := by unfold m; omega
  let r := b % m
  have hr : 0 ≤ r := Int.emod_nonneg b hm.ne'
  have hlt : r < m := Int.emod_lt_of_pos b hm
  have hdv : m ∣ b-r := ⟨b/m,by have := Int.emod_add_mul_ediv b m; unfold r; omega⟩
  have hsq := Int.modEq_iff_dvd.mp ((Int.modEq_iff_dvd.mpr hdv).pow 2)
  refine ⟨r.toNat,by unfold m at hlt; omega,?_,?_⟩
  · rw [Int.toNat_of_nonneg hr]
    have hb' : m ∣ b^2-d := Int.natAbs_dvd.mpr hb
    rw [show r^2-d = (b^2-d)-(b^2-r^2) by ring]
    exact dvd_sub hb' hsq
  · rw [Int.toNat_of_nonneg hr]
    have hx' : m ∣ x-b*y := Int.natAbs_dvd.mpr hx
    rw [show x-r*y = (x-b*y)+(b-r)*y by ring]
    exact dvd_add hx' (dvd_mul_of_dvd_left hdv _)

lemma get_frame {d n t : ℕ} (hd : 0 < d) (hs : Squarefree d) (hne : d ≠ 1)
    (hn : 0 < n) (ht : (n:ℤ) ∣ (t:ℤ)^2 - (d:ℤ)) :
    ∃ (a r : ℕ) (x y : ℤ), 0 < a ∧ a^2 ≤ d ∧ r < a ∧ (a:ℤ) ∣ (r:ℤ)^2-d ∧ (a:ℤ) ∣ x-(r:ℤ)*y ∧
  x.natAbs^4 ≤ d*n^2 ∧ d*y.natAbs^4 ≤ n^2 ∧
  (x^2 - (d:ℤ)*y^2).natAbs = a*n := by
  obtain ⟨x,y,hx,hy,hpair,hdiv⟩ := signed_collision hn ht (box_size hd n)
  obtain ⟨k,v,u,w,hbez,h₁,h₂,h₃⟩ := primitive_vector hx hy hpair hdiv
  obtain ⟨c,hc⟩ := ht
  obtain ⟨a,b,hN,hb,hbv⟩ := companion hc hbez
  let z := (n:ℤ)*k+t*v
  change z^2-(d:ℤ)*v^2 = a*n at hN
  change z.natAbs ≤ _ at h₁
  change z ≠ 0 ∨ v ≠ 0 at h₃
  have hx' := (Nat.pow_le_pow_left h₁ 4).trans (fourth_spec _).1
  have hy' : d*v.natAbs^4 ≤ n^2 := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hd).mp ((Nat.pow_le_pow_left h₂ 4).trans (fourth_spec _).1)
  have hnorm : (z^2-(d:ℤ)*v^2).natAbs = a.natAbs*n := by
    rw [hN,Int.natAbs_mul,Int.natAbs_natCast]
  have hzcast : (↑(z.natAbs^2):ℤ) = z^2 := by rw [Nat.cast_pow,Int.natAbs_sq]
  have hvcast : (↑(d*v.natAbs^2):ℤ) = d*v^2 := by rw [Nat.cast_mul,Nat.cast_pow,Int.natAbs_sq]
  have hnon := norm_nonzero (x:=z.natAbs) (y:=v.natAbs) hd hs hne (by omega)
  have ha : a ≠ 0 := by
    intro h
    rw [h,Int.natAbs_zero,zero_mul] at hnorm
    omega
  have hsmall : (a.natAbs*n)^2 ≤ d*n^2 := by
    rcases le_total (d*v.natAbs^2) (z.natAbs^2) with h|h
    · calc
        _ ≤ (z.natAbs^2)^2 := Nat.pow_le_pow_left (by omega) _
        _ = z.natAbs^4 := by ring
        _ ≤ _ := hx'
    · calc
        _ ≤ (d*v.natAbs^2)^2 := Nat.pow_le_pow_left (by omega) _
        _ = d*(d*v.natAbs^4) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hy'
  rw [mul_pow] at hsmall
  obtain ⟨r,hr,hroot,hlin⟩ := reduce_root (b:=-b) (x:=z) (y:=v) ha
    (by rw [neg_sq]; exact hb) (by rw [neg_mul,sub_neg_eq_add]; exact hbv)
  exact ⟨a.natAbs,r,z,v,Int.natAbs_pos.mpr ha,
    Nat.le_of_mul_le_mul_right hsmall (pow_pos hn _),hr,hroot,hlin,hx',hy',hnorm⟩

lemma bounded_seed {d n : ℕ} (hd : 0 < d) (hs : Squarefree d) (hne : d ≠ 1)
    (h : ¬ (∃ g m p : ℕ, g^2*m = n ∧ Squarefree m ∧ p.Prime ∧ p ∣ m ∧
      ∀ t : ℕ, ¬ (p : ℤ) ∣ (t : ℤ)^2-(d : ℤ))) :
    ∃ (a r : ℕ) (x y : ℤ), 0 < a ∧ a^2 ≤ d ∧ r < a ∧ (a:ℤ) ∣ (r:ℤ)^2-d ∧
      (a:ℤ) ∣ x-(r:ℤ)*y ∧ x.natAbs^4 ≤ d*n^2 ∧ d*y.natAbs^4 ≤ n^2 ∧
      (x^2 - (d:ℤ)*y^2).natAbs = a*n := by
  obtain ⟨m,g,he,hm⟩ := Nat.sq_mul_squarefree n
  have hroot : ∃ t : ℕ, (m:ℤ) ∣ (t:ℤ)^2-(d:ℤ) := by
    refine root_crt hm ?_
    intro p hp hpm
    by_contra! hnone
    exact h ⟨g,m,p,he,hm,hp,hpm,hnone⟩
  obtain ⟨t,ht⟩ := hroot
  obtain ⟨a,r,x,y,ha,had,hr,hc,hk,hx,hy,hval⟩ :=
    get_frame hd hs hne (Nat.pos_of_ne_zero hm.ne_zero) ht
  refine ⟨a,r,g*x,g*y,ha,had,hr,hc,?_,?_,?_,?_⟩
  · rw [show (g:ℤ)*x-r*(g*y) = g*(x-r*y) by ring]
    exact dvd_mul_of_dvd_right hk _
  · rw [Int.natAbs_mul,Int.natAbs_natCast,mul_pow,← he]
    exact (Nat.mul_le_mul_left _ hx).trans (le_of_eq (by ring))
  · rw [Int.natAbs_mul,Int.natAbs_natCast,mul_pow,← he,mul_left_comm d]
    exact (Nat.mul_le_mul_left _ hy).trans (le_of_eq (by ring))
  · rw [show ((g:ℤ)*x)^2-(d:ℤ)*(g*y)^2 =
        (g:ℤ)^2*(x^2-d*y^2) by ring,Int.natAbs_mul,hval,Int.natAbs_pow,Int.natAbs_natCast,← he]
    ring

-- An inert prime cannot occur to odd order in a signed norm.

lemma divides_coords {d p x y : ℕ} (hp : p.Prime)
    (hn : ∀ t : ℕ, ¬ (p : ℤ) ∣ (t : ℤ)^2 - (d : ℤ))
    (h : (x : ZMod p)^2 = (d : ZMod p) * (y : ZMod p)^2) :
    p ∣ x ∧ p ∣ y := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hy : (y : ZMod p) = 0 := by
    by_contra hny
    let z := (x : ZMod p) / (y : ZMod p)
    have hz : z^2 = (d : ZMod p) := by
      dsimp [z]
      rw [div_pow, h, mul_div_cancel_right₀ _ (pow_ne_zero 2 hny)]
    apply hn z.val
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, hz, sub_self]
  rw [hy, zero_pow (by decide : 2 ≠ 0), mul_zero] at h
  exact ⟨(ZMod.natCast_eq_zero_iff _ _).mp (eq_zero_of_pow_eq_zero h),
    (ZMod.natCast_eq_zero_iff _ _).mp hy⟩

lemma exclude_norm_simple {d m p : ℕ} (hm : ¬p^2 ∣ m) (hp : p.Prime) (hpm : p ∣ m)
    (hn : ∀ t : ℕ, ¬ (p : ℤ) ∣ (t : ℤ)^2 - (d : ℤ))
    (g x y : ℕ) (hg : 0 < g) (he : x^2 = d*y^2 + g^2*m) : False := by
  induction g using Nat.strong_induction_on generalizing x y with
  | h g ih =>
    have hex := congrArg (fun n : ℕ => (n : ZMod p)) he
    push_cast at hex
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hpm, mul_zero, add_zero] at hex
    obtain ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩ := divides_coords hp hn hex
    have hd : p^2 ∣ g^2*m := by
      exact (Nat.dvd_add_right (show p^2 ∣ d*(p*v)^2 by
        rw [mul_pow]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _)).mp
        (by rw [← he, mul_pow]; exact dvd_mul_right _ _)
    have hpg : p ∣ g := by
      by_contra hnp
      have hc := ((hp.coprime_iff_not_dvd.mpr hnp).pow_left 2).pow_right 2
      have hpm2 := hc.dvd_of_dvd_mul_left hd
      exact hm hpm2
    obtain ⟨w, rfl⟩ := hpg
    have hw : 0 < w := Nat.pos_of_mul_pos_left hg
    have hlt : w < p*w := by nlinarith [hp.two_le]
    apply ih w hlt u v hw
    apply Nat.eq_of_mul_eq_mul_left (show 0 < p^2 by exact pow_pos hp.pos _)
    calc
      p^2 * u^2 = (p*u)^2 := (mul_pow _ _ _).symm
      _ = _ := he
      _ = _ := by ring

lemma nonsquare_mult {m p : ℕ} (hm : Squarefree m) (hp : p.Prime) :
    ¬ p^2 ∣ m := by
  rw [pow_two]
  exact fun h => hp.ne_one (Nat.isUnit_iff.mp (hm p h))


lemma cert_good {d n b r : ℕ} {z w : ℤ} (hn : 0 < n) (_hb : 0 < b)
    (hr : (b:ℤ) ∣ (r:ℤ)^2-d) (hq : (z^2-(d:ℤ)*w^2).natAbs = b*n) :
    ¬ (∃ g m p : ℕ, g^2*m = n ∧ Squarefree m ∧ p.Prime ∧ p ∣ m ∧
      ∀ t : ℕ, ¬ (p : ℤ) ∣ (t : ℤ)^2-(d : ℤ)) := by
  rintro ⟨g,m,p,he,hm,hp,hpm,ht⟩
  have hg : 0 < g := Nat.pos_of_ne_zero (by intro h; simp [h] at he; omega)
  have hpb : ¬ p ∣ b := fun h => ht r ((show (p:ℤ) ∣ b by exact_mod_cast h).trans hr)
  have hpd : ¬ p ∣ d := by
    intro h
    apply ht 0
    have hh : (p : ℤ) ∣ (d : ℤ) := by exact_mod_cast h
    simpa using hh
  have hbm : ¬ p^2 ∣ b*m := fun h =>
    nonsquare_mult hm hp (((hp.coprime_iff_not_dvd.mpr hpb).pow_left 2).dvd_of_dvd_mul_left h)
  have hdbm : ¬ p^2 ∣ d*(b*m) := fun h =>
    hbm (((hp.coprime_iff_not_dvd.mpr hpd).pow_left 2).dvd_of_dvd_mul_left h)
  have hz : (↑(z.natAbs^2):ℤ) = z^2 := by rw [Nat.cast_pow,Int.natAbs_sq]
  have hw : (↑(d*w.natAbs^2):ℤ) = d*w^2 := by rw [Nat.cast_mul,Nat.cast_pow,Int.natAbs_sq]
  have hmul : b*n = g^2*(b*m) := by rw [← he]; ring
  have hf : z.natAbs^2 = d*w.natAbs^2 + b*n ∨ d*w.natAbs^2 = z.natAbs^2 + b*n := by omega
  rcases hf with h|h
  · exact exclude_norm_simple hbm hp (dvd_mul_of_dvd_right hpm b) ht g z.natAbs w.natAbs hg (by omega)
  · apply exclude_norm_simple hdbm hp (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hpm b) d)
      ht g (d*w.natAbs) z.natAbs hg
    calc
      (d*w.natAbs)^2 = d*(d*w.natAbs^2) := by ring
      _ = _ := by rw [h,hmul]; ring


-- A displacement in either direction has the same quadratic term.
-- Choose its sign to make the linear term nonpositive as well.
lemma tangent_move {a x y u v : ℤ} {d n M : ℕ} (ha : a.natAbs ≤ d)
    (hx : x^2 - (d:ℤ)*y^2 = a*n) (hp : 0 < a*((d:ℤ)*v^2-u^2))
    (hq : ((d:ℤ)*v^2-u^2).natAbs ≤ M) (hu : (x*u-(d:ℤ)*y*v).natAbs ≤ M) :
    ∃ j : ℕ, 0 < j ∧ j ≤ (d+2)*M ∧
      ∃ z w : ℤ, z^2-(d:ℤ)*w^2 = a*((n:ℤ)-j) := by
  let t := x*u-(d:ℤ)*y*v
  let q := a*((d:ℤ)*v^2-u^2)
  have hm : q.natAbs ≤ d*M := by
    unfold q
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul ha hq
  have hq' : 0 < q := hp
  have h₁ : (↑q.natAbs:ℤ) = q := Int.natAbs_of_nonneg hq'.le
  have ht : t.natAbs ≤ M := hu
  refine ⟨q.natAbs+2*t.natAbs,by omega,by rw [Nat.add_mul]; omega,?_⟩
  rcases Int.natAbs_eq t with h|h
  · refine ⟨x-a*u,y-a*v,?_⟩
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    rw [h₁,← h]
    dsimp [q,t]
    linear_combination hx
  · refine ⟨x+a*u,y+a*v,?_⟩
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    rw [h₁,show (↑t.natAbs:ℤ) = -t by omega]
    dsimp [q,t]
    linear_combination hx

lemma signed_seed {d n : ℕ} (hd : 0 < d) (hs : Squarefree d) (hne : d ≠ 1)
    (h : ¬ (∃ g m p : ℕ, g^2*m = n ∧ Squarefree m ∧ p.Prime ∧ p ∣ m ∧
      ∀ t : ℕ, ¬ (p : ℤ) ∣ (t : ℤ)^2-(d : ℤ))) :
    ∃ a x y : ℤ, 0 < a.natAbs ∧ a.natAbs^2 ≤ d ∧
      (∃ r : ℕ, r < a.natAbs ∧ a ∣ (r:ℤ)^2-d ∧ a ∣ x-(r:ℤ)*y) ∧
      x^2-(d:ℤ)*y^2 = a*n ∧ x.natAbs^4 ≤ d*n^2 ∧ d*y.natAbs^4 ≤ n^2 := by
  obtain ⟨a,r,x,y,ha,hlim,hr,hroot,hdiv,hx,hy,hq⟩ := bounded_seed hd hs hne h
  have hval : x^2-(d:ℤ)*y^2 = (a:ℤ)*n ∨ x^2-(d:ℤ)*y^2 = -(a:ℤ)*n := by
    rw [neg_mul,← Nat.cast_mul]
    omega
  rcases hval with hv|hv
  · refine ⟨(a:ℤ),x,y,?_⟩
    simpa only [Int.natAbs_natCast] using
      (show 0 < a ∧ a^2 ≤ d ∧ (∃ r : ℕ, r < a ∧ (a:ℤ) ∣ (r:ℤ)^2-d ∧ (a:ℤ) ∣ x-(r:ℤ)*y) ∧
        x^2-(d:ℤ)*y^2 = a*n ∧ x.natAbs^4 ≤ d*n^2 ∧ d*y.natAbs^4 ≤ n^2 from
        ⟨ha,hlim,⟨r,hr,hroot,hdiv⟩,hv,hx,hy⟩)
  · refine ⟨-(a:ℤ),x,y,?_⟩
    simp only [Int.natAbs_neg,Int.natAbs_natCast,neg_dvd]
    exact ⟨ha,hlim,⟨r,hr,hroot,hdiv⟩,hv,hx,hy⟩

lemma choose_seed {d n : ℕ} (hd : 0 < d) (hs : Squarefree d) (hne : d ≠ 1)
    (h : ¬ (∃ g m p : ℕ, g^2*m = n ∧ Squarefree m ∧ p.Prime ∧ p ∣ m ∧
      ∀ t : ℕ, ¬ (p : ℤ) ∣ (t : ℤ)^2-(d : ℤ))) :
    ∃ a x y : ℤ, 0 < a.natAbs ∧ a.natAbs^2 ≤ d ∧
      (∃ r : ℕ, r < a.natAbs ∧ a ∣ (r:ℤ)^2-d ∧ a ∣ x-(r:ℤ)*y) ∧
      x^2-(d:ℤ)*y^2 = a*n ∧ x.natAbs^4 ≤ d*n^2 ∧ d*y.natAbs^4 ≤ n^2 ∧
      (1 < a.natAbs → ∀ z w : ℤ, z.natAbs^4 ≤ d*n^2 → d*w.natAbs^4 ≤ n^2 →
        (z^2-(d:ℤ)*w^2).natAbs ≠ n) := by
  by_cases hp : ∃ z w : ℤ, z.natAbs^4 ≤ d*n^2 ∧ d*w.natAbs^4 ≤ n^2 ∧
      (z^2-(d:ℤ)*w^2).natAbs = n
  · obtain ⟨z,w,hz,hw,he⟩ := hp
    have hv : z^2-(d:ℤ)*w^2 = (n:ℤ) ∨ z^2-(d:ℤ)*w^2 = -(n:ℤ) := by omega
    rcases hv with hv|hv
    · refine ⟨1,z,w,?_,?_,⟨0,?_⟩,?_,hz,hw,?_⟩ <;> simp [hv]; omega
    · refine ⟨-1,z,w,?_,?_,⟨0,?_⟩,?_,hz,hw,?_⟩ <;> simp [hv]; omega
  · obtain ⟨a,x,y,h1,h2,h3,h4,h5,h6⟩ := signed_seed hd hs hne h
    exact ⟨a,x,y,h1,h2,h3,h4,h5,h6,fun _ z w hz hw h => hp ⟨z,w,hz,hw,h⟩⟩

lemma endpoint_bound (h₁ : H1) (h₂ : H2) {d : ℕ} (hd : 0 < d)
    (hs : Squarefree d) (h4 : d % 4 ≠ 1) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ n : ℕ, 128 ≤ n →
      ¬ (∃ g m p : ℕ, g^2*m = n ∧ Squarefree m ∧ p.Prime ∧ p ∣ m ∧
      ∀ t : ℕ, ¬ (p : ℤ) ∣ (t : ℤ)^2-(d : ℤ)) →
      ∃ (j b r : ℕ) (z w : ℤ), 0 < j ∧ j ≤ K*(Nat.log 2 n)^2 ∧
        0 < b ∧ (b:ℤ) ∣ (r:ℤ)^2-d ∧
        (z^2-(d:ℤ)*w^2).natAbs + b*j = b*n := by
  obtain ⟨C,hC⟩ := h₁ d hd hs h4
  obtain ⟨D,hD⟩ := h₂ d hd hs h4
  let K := C+D+d+2
  refine ⟨K,by unfold K; omega,?_⟩
  intro n hn h
  obtain ⟨a,x,y,ha,had,har,hxy,hx,hy,hmin⟩ := choose_seed hd hs (by omega) h
  let M := (Nat.log 2 n)^2
  by_cases ht : ∀ u v : ℤ, 0 < a*((d:ℤ)*v^2-u^2) →
      ((d:ℤ)*v^2-u^2).natAbs ≤ M → M < (x*u-(d:ℤ)*y*v).natAbs
  · rcases eq_or_lt_of_le (show 1 ≤ a.natAbs from ha) with h₀|h₀
    · obtain ⟨j,b,r,z,w,hj,hj',hb,_,hr,hval⟩ := hC n hn a x y h₀.symm hxy hx hy ht
      exact ⟨j,b,r,z,w,hj,hj'.trans (Nat.mul_le_mul_right _ (by unfold K; omega)),hb,hr,hval⟩
    · obtain ⟨j,b,r,z,w,hj,hj',hb,_,hr,hval⟩ := hD n hn a x y h₀ had har (hmin h₀) hxy hx hy ht
      exact ⟨j,b,r,z,w,hj,hj'.trans (Nat.mul_le_mul_right _ (by unfold K; omega)),hb,hr,hval⟩
  · push Not at ht
    obtain ⟨u,v,hp,hq,hu⟩ := ht
    obtain ⟨j,hj,hj',z,w,hzw⟩ := tangent_move (by nlinarith : a.natAbs ≤ d) hxy hp hq hu
    have hjk := hj'.trans (Nat.mul_le_mul_right M (show d+2 ≤ K by unfold K; omega))
    by_cases hle : j ≤ n
    · obtain ⟨r,_,hr,_⟩ := har
      refine ⟨j,a.natAbs,r,z,w,hj,hjk,ha,Int.natAbs_dvd.mpr hr,?_⟩
      rw [hzw,← Nat.cast_sub hle,Int.natAbs_mul,Int.natAbs_natCast,← Nat.mul_add,
        Nat.sub_add_cancel hle]
    · exact ⟨n,1,0,0,0,by omega,(lt_of_not_ge hle).le.trans hjk,by decide,by simp,by simp⟩

lemma bridge (h₁ : H1) (h₂ : H2) {d : ℕ} (hd : 0 < d)
    (hs : Squarefree d) (h4 : d % 4 ≠ 1) :
    ∃ C : ℕ, ∀ A k : ℕ, 128 ≤ A →
      (∀ i : ℕ, i < k^2 → ∃ g m p : ℕ, g^2*m = A+i ∧ Squarefree m ∧ p.Prime ∧ p ∣ m ∧
      ∀ t : ℕ, ¬ (p : ℤ) ∣ (t : ℤ)^2-(d : ℤ)) → 2^k ≤ A^C := by
  classical
  obtain ⟨K,hK,hstep⟩ := endpoint_bound h₁ h₂ hd hs h4
  refine ⟨2*K,?_⟩
  intro A k hA hrun
  let P (n : ℕ) := A ≤ n ∧ ¬ (∃ g m p : ℕ, g^2*m = n ∧ Squarefree m ∧ p.Prime ∧ p ∣ m ∧
      ∀ t : ℕ, ¬ (p : ℤ) ∣ (t : ℤ)^2-(d : ℤ))
  have hex : ∃ n, P n := by
    refine ⟨A^2,?_,?_⟩
    · nlinarith
    · apply cert_good (show 0 < A^2 by nlinarith) (show 0 < 1 by decide)
        (r:=0) (z:=(A:ℤ)) (w:=0) (by simp)
      simp
  let n := Nat.find hex
  have hn : P n := Nat.find_spec hex
  have hnA : A ≤ n := hn.1
  have hupper : n ≤ A^2 := by
    apply Nat.find_min' hex
    refine ⟨by nlinarith,?_⟩
    apply cert_good (show 0 < A^2 by nlinarith) (show 0 < 1 by decide)
      (r:=0) (z:=(A:ℤ)) (w:=0) (by simp)
    simp
  have hgap : A+k^2 ≤ n := by
    by_contra! h
    apply hn.2
    have hb := hrun (n-A) (by omega)
    rwa [Nat.add_sub_of_le hnA] at hb
  obtain ⟨j,b,r,z,w,hj,hjk,hb,hr,hval⟩ := hstep n (by omega) hn.2
  have hbound : k^2 ≤ j := by
    by_contra! h
    apply (Nat.find_min hex (m:=n-j) (by change n-j < n; omega))
    refine ⟨by omega,cert_good (by omega) hb hr (z:=z) (w:=w) ?_⟩
    rw [Nat.mul_sub]
    omega
  have hM : k ≤ K*Nat.log 2 n := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow]
    exact (hbound.trans hjk).trans (Nat.mul_le_mul_right _ (by nlinarith))
  calc
    2^k ≤ 2^(K*Nat.log 2 n) := Nat.pow_le_pow_right (by decide) hM
    _ = (2^(Nat.log 2 n))^K := by rw [Nat.mul_comm K, pow_mul]
    _ ≤ (A^2)^K := Nat.pow_le_pow_left ((Nat.pow_log_le_self 2 (by omega)).trans hupper) K
    _ = _ := (pow_mul _ _ _).symm

theorem main : H1 → H2 → OMA.R_mo_312415_R1_H1_R1_H2_R1.H2 := by
  intro h₁ h₂ d hd hs h4
  have he : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hd.le
  have hpos : 0 < d.natAbs := Int.natAbs_pos.mpr hd.ne'
  have hmod : d.natAbs % 4 ≠ 1 := by omega
  have h := bridge h₁ h₂ hpos hs hmod
  rw [he] at h
  exact h

end OMA.R_mo_312415_R1_H1_R1_H2_R1_H2_R1
