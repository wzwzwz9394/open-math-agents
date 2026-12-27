import OMAReductions.R_oeis_a334147_R1

-- Source: https://oeis.org/A334147
-- Credit: @StarrySky123123 (parent reduction #371494)
-- Credit: @kumagi (this reduction, adapting the character argument in #382878)

/-!
# A334147: an obstruction by pairs of primes

Set T = 24n+5. A shift x with 24x⁴ < T whose residual T−24x⁴ is
divisible by at most one distinct inert prime always works. Otherwise
the square multiplier g must absorb at least two distinct inert primes,
so one can restrict the search to kernels of size at most (T−24x⁴)/48841.
Here "inert" means a prime congruent to 13, 17, 19 or 23 modulo 24.
The argument concerns the two distinct shifts in the parent H2. Two
different triples in the original problem may have the same shift.
-/

namespace OMA.R_oeis_a334147_R1_H2_R1

lemma mod24 (a : ℕ) (h2 : ¬ 2 ∣ a) (h3 : ¬ 3 ∣ a) : a^2%24 = 1 := by
  rw [Nat.pow_mod]
  have h : a%24 < 24 := Nat.mod_lt _ (by decide)
  interval_cases he : a%24 <;> norm_num <;> omega

lemma negative (m : ℕ) (hc : m.Coprime 6) :
    jacobiSym (-6) m = -1 ↔ m%24 ∈ ([13, 17, 19, 23] : List ℕ) := by
  have ho := Nat.coprime_two_right.mp
    (hc.coprime_dvd_right (by decide : 2 ∣ 6))
  rw [jacobiSym.mod_right (-6) ho]
  change jacobiSym (-6) (m%24) = -1 ↔ _
  have h : ∀ i : Fin 24, i.val.Coprime 6 →
      i.val ∈ ([1, 5, 7, 11, 13, 17, 19, 23] : List ℕ) := by decide +kernel
  have hm : (m%24).Coprime 6 := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_rec,
      Nat.mod_mod_of_dvd m (by decide : 6 ∣ 24),← Nat.gcd_rec]
    exact hc.symm.gcd_eq_one
  have he := h ⟨m%24,Nat.mod_lt _ (by decide)⟩ hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with h|h|h|h|h|h|h|h <;> rw [h] <;> norm_num

lemma prime_char (p : ℕ) (hp : p.Prime) (hc : p.Coprime 6) :
    (∃ r : ℕ, p ∣ r^2 + 6) ↔ jacobiSym (-6) p = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  constructor
  · rintro ⟨r,hr⟩
    rw [← ZMod.natCast_eq_zero_iff] at hr
    push_cast at hr
    have hs : IsSquare ((-6 : ℤ) : ZMod p) :=
      ⟨r,by push_cast;rw [← sq];exact (eq_neg_of_add_eq_zero_left hr).symm⟩
    have hg : (-6 : ℤ).gcd p = 1 := hc.symm.gcd_eq_one
    exact (jacobiSym.eq_one_or_neg_one hg).resolve_right
      (fun h => ZMod.nonsquare_of_jacobiSym_eq_neg_one h hs)
  · intro h
    obtain ⟨r,hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one h
    refine ⟨r.val,?_⟩
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast at hr ⊢
    rw [ZMod.natCast_zmod_val,sq,← hr,neg_add_cancel]


lemma combine (m : ℕ) (hs : Squarefree m)
    (h : ∀ p : ℕ, p.Prime → p ∣ m → ∃ r : ℕ, p ∣ r^2+6) :
    ∃ r : ℕ, m ∣ r^2+6 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m = 1
    · exact ⟨0,by simp [hm]⟩
    obtain ⟨p,hp,k,rfl⟩ := Nat.exists_prime_and_dvd hm
    obtain ⟨hc,_,hk⟩ := Nat.squarefree_mul_iff.mp hs
    have hl : k < p*k := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hk.ne_zero) hp.one_lt
    obtain ⟨u,hu⟩ := h p hp (dvd_mul_right _ _)
    obtain ⟨v,hv⟩ := ih k hl hk (fun q hq hd => h q hq (dvd_mul_of_dvd_right hd _))
    obtain ⟨w,hp',hk'⟩ := Nat.chineseRemainder hc u v
    exact ⟨w,hc.mul_dvd_of_dvd_of_dvd
      ((((hp'.pow 2).add_right 6).dvd_iff (dvd_refl _)).mpr hu)
      ((((hk'.pow 2).add_right 6).dvd_iff (dvd_refl _)).mpr hv)⟩


lemma coprime (m : ℕ) (hr : m%24 = 5) : m.Coprime 6 := by
  rw [show 6 = 2*3 by decide,Nat.coprime_mul_iff_right]
  exact ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm,
    (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm⟩

lemma allowed (m : ℕ) (hr : m%24 = 5) (h : ∃ w : ℕ, m ∣ w^2+6)
    (p : ℕ) (hp : p.Prime) (hb : p%24 ∈ ([13, 17, 19, 23] : List ℕ)) : ¬ p ∣ m := by
  intro hd
  obtain ⟨w,hw⟩ := h
  have hc := (coprime m hr).coprime_dvd_left hd
  have h₁ := (prime_char p hp hc).mp ⟨w,dvd_trans hd hw⟩
  have h₂ := (negative p hc).mpr hb
  omega

/-- A failed local test has two different obstruction primes in the kernel.
The product divides the kernel even if one prime exceeds its square root. -/
theorem paired (m : ℕ) (hr : m%24 = 5) (hs : Squarefree m)
    (h : ¬ ∃ w : ℕ, m ∣ w^2+6) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
      p%24 ∈ ([13, 17, 19, 23] : List ℕ) ∧ q%24 ∈ ([13, 17, 19, 23] : List ℕ) ∧ p*q ∣ m := by
  have hc := coprime m hr
  have hg : (-6 : ℤ).gcd m = 1 := hc.symm.gcd_eq_one
  have hj : jacobiSym (-6) m = 1 := by
    apply (jacobiSym.eq_one_or_neg_one hg).resolve_right
    rw [negative m hc,hr]
    decide
  have hf := mt (combine m hs) h
  push Not at hf
  obtain ⟨p,hp,hd,hn⟩ := hf
  have hcp := hc.coprime_dvd_left hd
  have hjp := (jacobiSym.eq_one_or_neg_one (show (-6 : ℤ).gcd p = 1 from hcp.symm.gcd_eq_one)).resolve_left
    (fun he => by obtain ⟨w,hw⟩ := (prime_char p hp hcp).mpr he; exact hn w hw)
  obtain ⟨k,rfl⟩ := hd
  have hk := hs.of_mul_right.ne_zero
  rw [jacobiSym.mul_right' _ hp.ne_zero hk,hjp] at hj
  obtain ⟨q,hq,hqk,hjq⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one
    (show jacobiSym (-6) k = -1 by linarith)
  have hpq : p ≠ q := by
    intro he
    subst q
    exact Nat.squarefree_iff_prime_squarefree.mp hs p hp (mul_dvd_mul_left p hqk)
  have hcq := hc.coprime_dvd_left (dvd_mul_of_dvd_right hqk p)
  exact ⟨p,q,hp,hq,hpq,(negative p hcp).mp hjp,(negative q hcq).mp hjq,mul_dvd_mul_left p hqk⟩

theorem bounded (m : ℕ) (hr : m%24 = 5) (hs : Squarefree m) :
    (∃ w : ℕ, m ∣ w^2+6) ↔
    ∀ p : ℕ, p.Prime → p^2 < m → p%24 ∈ ([13, 17, 19, 23] : List ℕ) → ¬ p ∣ m := by
  constructor
  · exact fun h p hp _ hb => allowed m hr h p hp hb
  intro h
  by_contra hn
  obtain ⟨p,q,hp,hq,hne,hb,hc,hd⟩ := paired m hr hs hn
  have hl := Nat.le_of_dvd (Nat.pos_of_ne_zero hs.ne_zero) hd
  rcases lt_or_gt_of_ne hne with l|l
  · exact h p hp (by nlinarith [hp.pos]) hb (dvd_trans (dvd_mul_right _ _) hd)
  exact h q hq (by nlinarith [hq.pos]) hc (dvd_trans (dvd_mul_left _ _) hd)


lemma strip (g m : ℕ) (h : (g^2*m)%24 = 5) : m%24 = 5 := by
  have hd : g ∣ g^2*m := dvd_mul_of_dvd_left (dvd_pow_self g (by decide : 2 ≠ 0)) _
  have hg := mod24 g (fun e => by have := dvd_trans e hd; omega)
    (fun e => by have := dvd_trans e hd; omega)
  rwa [Nat.mul_mod,hg,one_mul,Nat.mod_mod] at h

/-- One or zero distinct inert prime divisors of the raw residual suffice. -/
theorem sparse (R : ℕ) (hr : R%24 = 5)
    (h : ¬ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
      p%24 ∈ ([13, 17, 19, 23] : List ℕ) ∧ q%24 ∈ ([13, 17, 19, 23] : List ℕ) ∧ p*q ∣ R)) :
    ∃ g d w : ℕ, d%24=5 ∧ d ∣ w^2+6 ∧ g^2*d=R := by
  obtain ⟨m,g,_,_,he,hs⟩ := Nat.sq_mul_squarefree_of_pos (show 0 < R by omega)
  have hm := strip g m (he ▸ hr : (g^2*m)%24 = 5)
  by_cases ok : ∃ w : ℕ, m ∣ w^2+6
  · obtain ⟨w,hw⟩ := ok
    exact ⟨g,m,w,hm,hw,he⟩
  obtain ⟨p,q,hp,hq,hne,hb,hc,hd⟩ := paired m hm hs ok
  apply False.elim
  apply h
  exact ⟨p,q,hp,hq,hne,hb,hc,he ▸ dvd_mul_of_dvd_right hd (g^2)⟩

lemma min_pair (p q : ℕ) (hp : p%24 ∈ ([13, 17, 19, 23] : List ℕ))
    (hq : q%24 ∈ ([13, 17, 19, 23] : List ℕ)) (hne : p ≠ q) : 221 ≤ p*q := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp hq
  have h₁ : p = 13 ∨ 17 ≤ p := by omega
  have h₂ : q = 13 ∨ 17 ≤ q := by omega
  rcases h₁ with h|h <;> rcases h₂ with e|e <;> first | omega | nlinarith

/-- Every inert prime of a represented residual already divides its square
multiplier. In particular an obstructing pair forces its square to divide R. -/
theorem force (g d w : ℕ) (hd : d%24 = 5) (hw : d ∣ w^2+6)
    (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hb : p%24 ∈ ([13, 17, 19, 23] : List ℕ)) (hc : q%24 ∈ ([13, 17, 19, 23] : List ℕ))
    (hpq : p*q ∣ g^2*d) : p*q ∣ g := by
  have aux (r : ℕ) (hr : r.Prime) (ht : r%24 ∈ ([13, 17, 19, 23] : List ℕ))
      (hh : r ∣ g^2*d) : r ∣ g :=
    hr.dvd_of_dvd_pow ((hr.dvd_mul.mp hh).resolve_right (allowed d hd ⟨w,hw⟩ r hr ht))
  exact ((Nat.coprime_primes hp hq).mpr hne).mul_dvd_of_dvd_of_dvd
    (aux p hp hb (dvd_trans (dvd_mul_right _ _) hpq))
    (aux q hq hc (dvd_trans (dvd_mul_left _ _) hpq))

/-- Exact search on a paired residual. The squarefree kernel has size
at most R / 48841 and only the four classes below its square root matter. -/
theorem shrink (R : ℕ) (hr : R%24 = 5)
    (h : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
      p%24 ∈ ([13, 17, 19, 23] : List ℕ) ∧ q%24 ∈ ([13, 17, 19, 23] : List ℕ) ∧ p*q ∣ R) :
    (∃ g d w : ℕ, d%24=5 ∧ d ∣ w^2+6 ∧ g^2*d=R) ↔
    ∃ g m : ℕ, 221 ≤ g ∧ g^2*m = R ∧ Squarefree m ∧
      ∀ p : ℕ, p.Prime → p^2 < m → p%24 ∈ ([13, 17, 19, 23] : List ℕ) → ¬ p ∣ m := by
  constructor
  · rintro ⟨g,d,w,hd,hw,he⟩
    obtain ⟨p,q,hp,hq,hne,hb,hc,hdv⟩ := h
    have hg : 0 < g := by
      apply Nat.pos_of_ne_zero
      intro e
      rw [e] at he
      norm_num at he
      omega
    have hdiv := force g d w hd hw p q hp hq hne hb hc (by rwa [he])
    have hgl := le_trans (min_pair p q hb hc hne) (Nat.le_of_dvd hg hdiv)
    obtain ⟨m,k,_,hk,heq,hs⟩ := Nat.sq_mul_squarefree_of_pos (show 0 < d by omega)
    have hm := strip k m (by rwa [heq])
    refine ⟨g*k,m,by nlinarith,?_,hs,(bounded m hm hs).mp ⟨w,?_⟩⟩
    · rw [mul_pow,mul_assoc,heq,he]
    exact dvd_trans (show m ∣ d by rw [← heq]; exact dvd_mul_left _ _) hw
  rintro ⟨g,m,_,he,hs,ht⟩
  have hm := strip g m (by rwa [he])
  obtain ⟨w,hw⟩ := (bounded m hm hs).mpr ht
  exact ⟨g,m,w,hm,hw,he⟩


/-- Full coverage by pairs. Both witnesses must come from the small kernels. -/
def H1 : Prop :=
  ∀ T : ℕ, 201326597 ≤ T → T%24 = 5 →
    (∀ d U : ℕ, 1 < d → T = d^4*U → U < 201326597) →
    (∀ a : ℕ, 24*a^4 < T →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
      p%24 ∈ ([13, 17, 19, 23] : List ℕ) ∧ q%24 ∈ ([13, 17, 19, 23] : List ℕ) ∧ p*q ∣ (T - 24*a^4)) →
    ∃ x y : ℕ, x ≠ y ∧ 24*x^4 < T ∧ 24*y^4 < T ∧
      (∃ g m : ℕ, 221 ≤ g ∧ g^2*m = (T - 24*x^4) ∧ Squarefree m ∧
      ∀ p : ℕ, p.Prime → p^2 < m → p%24 ∈ ([13, 17, 19, 23] : List ℕ) → ¬ p ∣ m) ∧
      (∃ g m : ℕ, 221 ≤ g ∧ g^2*m = (T - 24*y^4) ∧ Squarefree m ∧
      ∀ p : ℕ, p.Prime → p^2 < m → p%24 ∈ ([13, 17, 19, 23] : List ℕ) → ¬ p ∣ m)

/-- A single uncovered shift. Only one more small kernel is needed. -/
def H2 : Prop :=
  ∀ T : ℕ, 201326597 ≤ T → T%24 = 5 →
    (∀ d U : ℕ, 1 < d → T = d^4*U → U < 201326597) →
    ∀ a : ℕ, 24*a^4 < T →
    (¬ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
      p%24 ∈ ([13, 17, 19, 23] : List ℕ) ∧ q%24 ∈ ([13, 17, 19, 23] : List ℕ) ∧ p*q ∣ (T - 24*a^4))) →
    (∀ b : ℕ, 24*b^4 < T → b ≠ a →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
      p%24 ∈ ([13, 17, 19, 23] : List ℕ) ∧ q%24 ∈ ([13, 17, 19, 23] : List ℕ) ∧ p*q ∣ (T - 24*b^4)) →
    ∃ x : ℕ, x ≠ a ∧ 24*x^4 < T ∧
      ∃ g m : ℕ, 221 ≤ g ∧ g^2*m = (T - 24*x^4) ∧ Squarefree m ∧
      ∀ p : ℕ, p.Prime → p^2 < m → p%24 ∈ ([13, 17, 19, 23] : List ℕ) → ¬ p ∣ m

lemma rem24 (T x : ℕ) (hr : T%24 = 5) (hl : 24*x^4 < T) :
    (T-24*x^4)%24 = 5 := by omega

lemma lift_shift (U d x : ℕ) (hd : 0 < d)
    (h : 24*x^4 < U ∧ (∃ g d w : ℕ, d%24=5 ∧ d ∣ w^2+6 ∧ g^2*d=(U - 24*x^4))) :
    24*(d*x)^4 < (d^4*U) ∧ (∃ g e w : ℕ, e%24=5 ∧ e ∣ w^2+6 ∧ g^2*e=((d^4*U) - 24*(d*x)^4)) := by
  obtain ⟨hl,g,m,w,hm,hw,he⟩ := h
  have hr : 24*(d*x)^4 = d^4*(24*x^4) := by ring
  rw [hr,← Nat.mul_sub_left_distrib]
  refine ⟨Nat.mul_lt_mul_of_pos_left hl (by positivity),d^2*g,m,w,hm,hw,?_⟩
  rw [← he]
  ring

theorem descend (h1 : H1) (h2 : H2) (T : ℕ) (hl : 201326597 ≤ T) (hr : T%24 = 5) :
    ∃ x y : ℕ, x ≠ y ∧
      (24*x^4 < T ∧ (∃ g d w : ℕ, d%24=5 ∧ d ∣ w^2+6 ∧ g^2*d=(T - 24*x^4))) ∧
      (24*y^4 < T ∧ (∃ g d w : ℕ, d%24=5 ∧ d ∣ w^2+6 ∧ g^2*d=(T - 24*y^4))) := by
  induction T using Nat.strong_induction_on with
  | h T ih =>
    by_cases free : ∀ d U : ℕ, 1 < d → T = d^4*U → U < 201326597
    · by_cases all : ∀ a : ℕ, 24*a^4 < T → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
      p%24 ∈ ([13, 17, 19, 23] : List ℕ) ∧ q%24 ∈ ([13, 17, 19, 23] : List ℕ) ∧ p*q ∣ (T - 24*a^4)
      · obtain ⟨x,y,hxy,hx,hy,sx,sy⟩ := h1 T hl hr free all
        exact ⟨x,y,hxy,⟨hx,(shrink _ (rem24 T x hr hx) (all x hx)).mpr sx⟩,
          hy,(shrink _ (rem24 T y hr hy) (all y hy)).mpr sy⟩
      simp only [not_forall] at all
      obtain ⟨a,ha,na⟩ := all
      have wa := sparse _ (rem24 T a hr ha) na
      by_cases rest : ∀ b : ℕ, 24*b^4 < T → b ≠ a → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
      p%24 ∈ ([13, 17, 19, 23] : List ℕ) ∧ q%24 ∈ ([13, 17, 19, 23] : List ℕ) ∧ p*q ∣ (T - 24*b^4)
      · obtain ⟨x,hne,hx,sx⟩ := h2 T hl hr free a ha na rest
        exact ⟨x,a,hne,⟨hx,(shrink _ (rem24 T x hr hx) (rest x hx hne)).mpr sx⟩,ha,wa⟩
      simp only [not_forall] at rest
      obtain ⟨b,hb,hne,nb⟩ := rest
      exact ⟨b,a,hne,⟨hb,sparse _ (rem24 T b hr hb) nb⟩,ha,wa⟩
    push Not at free
    obtain ⟨d,U,hd,he,hu⟩ := free
    have hlt : U < T := by
      rw [he]
      exact lt_mul_of_one_lt_left (by omega)
        (by have := Nat.pow_le_pow_left (show 2 ≤ d by omega) 4; omega)
    have hdd : d ∣ T := by rw [he]; exact dvd_mul_of_dvd_left (dvd_pow_self d (by decide : 4 ≠ 0)) _
    have h24 := mod24 d (fun h => by have := dvd_trans h hdd; omega)
      (fun h => by have := dvd_trans h hdd; omega)
    have hd4 : d^4%24 = 1 := by rw [show d^4 = (d^2)^2 by ring,Nat.pow_mod,h24]
    have hr' : U%24 = 5 := by
      rw [he,Nat.mul_mod,hd4,one_mul,Nat.mod_mod] at hr
      exact hr
    obtain ⟨x,y,hxy,hx,hy⟩ := ih U hlt hu hr'
    rw [he]
    have hpos : 0 < d := by omega
    exact ⟨d*x,d*y,fun e => hxy (Nat.eq_of_mul_eq_mul_left hpos e),
      lift_shift U d x hpos hx,lift_shift U d y hpos hy⟩


theorem main : H1 → H2 → OMA.R_oeis_a334147_R1.H2 := by
  intro h1 h2 n hn
  obtain ⟨x,y,hxy,⟨_,g,d,w,hd,hw,he⟩,_,k,m,v,hm,hv,hf⟩ :=
    descend h1 h2 (24*n+5) (by omega) (by omega)
  exact ⟨x,y,hxy,⟨g,d,w,hd,hw,by omega⟩,k,m,v,hm,hv,by omega⟩

lemma unpack (h : OMA.R_oeis_a334147_R1.H2) (T : ℕ)
    (hl : 201326597 ≤ T) (hr : T%24 = 5) :
    ∃ x y : ℕ, x ≠ y ∧
      (24*x^4 < T ∧ (∃ g d w : ℕ, d%24=5 ∧ d ∣ w^2+6 ∧ g^2*d=(T - 24*x^4))) ∧
      (24*y^4 < T ∧ (∃ g d w : ℕ, d%24=5 ∧ d ∣ w^2+6 ∧ g^2*d=(T - 24*y^4))) := by
  obtain ⟨x,y,hxy,⟨g,d,w,hd,hw,he⟩,k,m,v,hm,hv,hf⟩ := h (T/24) (by omega)
  have hx : 24*x^4 < T := by omega
  have hy : 24*y^4 < T := by omega
  exact ⟨x,y,hxy,⟨hx,g,d,w,hd,hw,by omega⟩,hy,k,m,v,hm,hv,by omega⟩

/-- The two smaller sieve questions together are necessary as well. -/
theorem converse (h : OMA.R_oeis_a334147_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro T hl hr _ all
    obtain ⟨x,y,hxy,⟨hx,wx⟩,hy,wy⟩ := unpack h T hl hr
    exact ⟨x,y,hxy,hx,hy,(shrink _ (rem24 T x hr hx) (all x hx)).mp wx,
      (shrink _ (rem24 T y hr hy) (all y hy)).mp wy⟩
  intro T hl hr _ a _ _ rest
  obtain ⟨x,y,hxy,⟨hx,wx⟩,hy,wy⟩ := unpack h T hl hr
  by_cases ha : x = a
  · have hne : y ≠ a := by omega
    exact ⟨y,hne,hy,(shrink _ (rem24 T y hr hy) (rest y hy hne)).mp wy⟩
  exact ⟨x,ha,hx,(shrink _ (rem24 T x hr hx) (rest x hx ha)).mp wx⟩

end OMA.R_oeis_a334147_R1_H2_R1
