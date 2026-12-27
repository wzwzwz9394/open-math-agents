import OMAReductions.R_oeis_a000043_R1_H2_R1_H2_R1_H3_R1

-- Reduction oeis-a000043.R1.H2.R1.H2.R1.H3.R1.H1.R1 of step oeis-a000043.R1.H2.R1.H2.R1.H3.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H3_R1_H1_R1

open Finset
open OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H3_R1
  (double_fermat order_divisibility gcd_complement signed_root extend_sign
   odd_inj big_factor large_multiplier)

-- We use the parent lemmas from PR #383062. The local order and least common
-- multiple arguments adapt our earlier treatment in PR #382734. The new
-- counting argument uses a hexagon and works with full prime powers.

-- A common signed exponent supported on b. The multiplicity of q and
-- the auxiliary cofactor are gone. One pair (shift, sign) now accounts
-- for every prime power using it, even across different primes.
def H1 : Prop :=
  ∀ p q a u b D : ℕ, p.Prime → 4423 ≤ p → q.Prime → 139912 ≤ q →
    1 ≤ a → Odd u → 3 ≤ u → p-1=2^a*u → 0 < b → q=2*b*p+1 →
    (q%8=1 ∨ q%8=7) → 0 < D → D ∣ b →
    let M := 2^p-1
    q^2 ∣ M → 2*p*D ∣ M-1 → q^2*(2*p*D+1) ≤ M →
    ∀ I : Finset (ℕ × ℤ), (∀ v ∈ I, v.1 < p ∧ v.2^2=1) →
    (∀ t f : ℕ, t.Prime → 0 < f → t^f ∣ M →
      ∃ v ∈ I, (u:ZMod (t^f))^D=v.2*2^v.1) →
    (∀ v ∈ I, ∃ t ∈ M.primeFactors, (u:ZMod t)^D=v.2*2^v.1) →
    I.card ≤ M.primeFactors.card →
    (D=1 → 17 ≤ I.card) → (D ≤ 3 → 10 ≤ I.card) →
    (D ≤ 15 → 5 ≤ I.card) → (D ≤ 90 → 3 ≤ I.card) →
    (∀ w B s : ℕ, u^D ≤ 2^w → w*s ≤ B → p+w*s*(s+1) < (4*s+2)*B+2*s+1 →
      p ≤ (2*B+1)*I.card) →
    (∀ k l : ℕ, l.Prime → (k=2 ∨ k=4 ∨ k=6) → p=k*l+1 → k*b < 4*l →
      D ≤ 2^k-1 ∧ (k=2 → 10 ≤ I.card) ∧ (k=4 → 5 ≤ I.card) ∧ 3 ≤ I.card) → False

-- A missing odd prime power L forces a second prime t. Both t and
-- its complement y are 1 modulo 2*p*L. A prime cofactor forces D > 90.
def H2 : Prop :=
  ∀ p q a u b e D : ℕ, p.Prime → 4423 ≤ p → q.Prime → 139912 ≤ q →
    1 ≤ a → Odd u → 3 ≤ u → p-1=2^a*u → 0 < b → q=2*b*p+1 →
    (q%8=1 ∨ q%8=7) → 2 ≤ e → 0 < D → 2*p*D ∣ q^e-1 →
    let M := 2^p-1
    u^(2*p*D) ≡ 1 [MOD M] →
    ∀ l j t y : ℕ, l.Prime → l ≠ 2 → 0 < j →
    let L := l^j
    L ∣ D → ¬ L ∣ b → t.Prime → t ≠ q → M=q^e*(t*y) → ¬ q ∣ y →
    2*p*D ∣ t*y-1 → 2*p*L ∣ t-1 → 2*p*L ∣ y-1 →
    (∀ i < p, (u:ZMod t)^(D/l) ≠ 2^i ∧ (u:ZMod t)^(D/l) ≠ -(2^i)) →
    1 < orderOf (q:ZMod (2*p*L)) → orderOf (q:ZMod (2*p*L)) ∣ e →
    (e=2 → L ∣ q+1) →
    ((y=1 ∧ 90 < D) ∨ (2*p*L+1 ≤ y ∧ (2*p*L+1)^3 ≤ M)) →
    (D ≤ 3 → 10 ≤ M.primeFactors.card) → (D ≤ 15 → 5 ≤ M.primeFactors.card) →
    (D ≤ 90 → 3 ≤ M.primeFactors.card) →
    (e=2 → ∀ k z : ℕ, z.Prime → (k=2 ∨ k=4 ∨ k=6) → p=k*z+1 → k*b < 4*z →
      D ≤ 2^k-1) → False

lemma local_exponent {p q x : ℕ} (hp : p.Prime) (hq : q.Prime)
    (qd : q ∣ 2^p-1) (pd : 2*p ∣ q-1) (pe : 2*p ∣ 2^p-2) (_xp : 0 < x)
    (hx : x^(2^p-2) ≡ 1 [MOD 2^p-1]) :
    let a := (q-1)/(2*p)
    let H := (2^p-2)/(2*p)
    x^(2*p*(a.gcd H)) ≡ 1 [MOD q] := by
  have h4 : 4 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) hp.two_le
  let _ : Fact q.Prime := ⟨hq⟩
  have h := hx.of_dvd qd
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one] at h
  have nz : (x:ZMod q) ≠ 0 := by
    intro e
    rw [e,zero_pow (by omega : 2^p-2 ≠ 0)] at h
    exact zero_ne_one h
  dsimp only
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one,← Nat.gcd_mul_left,
    Nat.mul_div_cancel' pd,Nat.mul_div_cancel' pe,← orderOf_dvd_iff_pow_eq_one]
  exact Nat.dvd_gcd (ZMod.orderOf_dvd_card_sub_one nz) (orderOf_dvd_iff_pow_eq_one.mpr h)

lemma local_order {p q j : ℕ} (hp : p.Prime) (po : Odd p) (hq : q.Prime)
    (qd : q ∣ 2^p-1) (pd : 2*p ∣ q-1) (jp : 0 < j)
    (hj : j^(2^p-2) ≡ 1 [MOD 2^p-1]) :
    let d := orderOf ((j:ZMod q)^(2*p))
    0 < d ∧ Odd d ∧ d ∣ (q-1)/(2*p) ∧ d ∣ (2^p-2)/(2*p) ∧
      (∀ c : ℕ, d ∣ c ↔ ∃ i < p, (j:ZMod q)^c=2^i ∨ (j:ZMod q)^c= -(2^i)) := by
  have pe := double_fermat hp po
  have h := local_exponent hp hq qd pd pe jp hj
  have dp : 0 < 2*p := Nat.mul_pos (by decide) hp.pos
  have he : 4 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) hp.two_le
  have dg : orderOf ((j:ZMod q)^(2*p)) ∣ ((q-1)/(2*p)).gcd ((2^p-2)/(2*p)) := by
    rw [orderOf_dvd_iff_pow_eq_one,← pow_mul]
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one] at h
    exact h
  have de := dg.trans (Nat.gcd_dvd_right _ _)
  have pos : 0 < (2^p-2)/(2*p) := Nat.div_pos (Nat.le_of_dvd (by omega) pe) dp
  have odd : Odd ((2^p-2)/(2*p)) := by
    apply Nat.odd_iff.mpr
    have d4 : 4 ∣ 2^p := pow_dvd_pow 2 hp.two_le
    have no : ¬ 2 ∣ (2^p-2)/(2*p) := by
      rintro ⟨k,hk⟩
      have eq := Nat.mul_div_cancel' pe
      rw [hk,show 2*p*(2*k) = 4*(p*k) by ring] at eq
      omega
    omega
  refine ⟨Nat.pos_of_dvd_of_pos de pos,odd.of_dvd_nat de,dg.trans (Nat.gcd_dvd_left _ _),de,?_⟩
  intro c
  rw [← signed_root hp hq po qd,← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one,
    orderOf_dvd_iff_pow_eq_one,←pow_mul]

lemma exact_multiple {S : Finset ℕ} {h : ℕ → ℕ} (pos : ∀ q ∈ S, 0 < h q)
    {l : ℕ} (hl : l.Prime) (ld : l ∣ S.lcm h) :
    ∃ q ∈ S, ¬ h q ∣ S.lcm h / l ∧ (∀ e : ℕ, l^e ∣ S.lcm h → l^e ∣ h q) := by
  have dp := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun q m => (pos q m).ne'))
  have no : ¬ S.lcm h ∣ S.lcm h / l := by
    have dh := Nat.div_pos (Nat.le_of_dvd dp ld) hl.pos
    exact fun t => (Nat.div_lt_self dp hl.one_lt).not_ge (Nat.le_of_dvd dh t)
  have bad : ∃ q ∈ S, ¬ h q ∣ S.lcm h / l := by
    by_contra! x
    exact no (Finset.lcm_dvd x)
  obtain ⟨q,m,t⟩ := bad
  obtain ⟨u,hu⟩ := (show h q ∣ S.lcm h from Finset.dvd_lcm m)
  have cp : l.Coprime u := hl.coprime_iff_not_dvd.mpr (by
    intro y
    apply t
    rw [Nat.dvd_div_iff_mul_dvd ld,hu,mul_comm l]
    exact Nat.mul_dvd_mul_left _ y)
  refine ⟨q,m,t,?_⟩
  intro e he
  rw [hu] at he
  exact (cp.pow_left e).dvd_of_dvd_mul_right he

-- A prime power in the least common multiple must occur in a local
-- order. Removing even one copy of the prime loses a signed power.
lemma essential {p j : ℕ} (hp : p.Prime) (po : Odd p)
    (jp : 0 < j) (hj : j^(2^p-2) ≡ 1 [MOD 2^p-1])
    (fq : ∀ q ∈ (2^p-1).primeFactors, 2*p ∣ q-1) :
    let S := (2^p-1).primeFactors
    let h := fun q : ℕ => orderOf ((j:ZMod q)^(2*p))
    let D := S.lcm h
    0 < D ∧ D ∣ (2^p-2)/(2*p) ∧ (∀ q ∈ S, h q ∣ D) ∧
      (∀ l : ℕ, l.Prime → l ∣ D → ∃ q ∈ S,
        (∀ i < p, (j:ZMod q)^(D/l) ≠ 2^i ∧ (j:ZMod q)^(D/l) ≠ -(2^i)) ∧
        ∀ e : ℕ, l^e ∣ D → 2*p*l^e ∣ q-1) := by
  intro S h D
  have prop := fun q (m : q ∈ S) => local_order hp po (Nat.prime_of_mem_primeFactors m)
    (Nat.dvd_of_mem_primeFactors m) (fq q m) jp hj
  have ps : ∀ q ∈ S, 0 < h q := fun q m => (prop q m).1
  refine ⟨Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun q m => (ps q m).ne')),
    Finset.lcm_dvd (fun q m => (prop q m).2.2.2.1),fun q m => Finset.dvd_lcm m,?_⟩
  intro l hl ld
  obtain ⟨q,m,n,b⟩ := exact_multiple ps hl ld
  obtain ⟨_,_,t,_,a⟩ := prop q m
  refine ⟨q,m,?_,fun e he => (Nat.dvd_div_iff_mul_dvd (fq q m)).mp ((b e he).trans t)⟩
  intro i hi
  exact ⟨fun x => n ((a _).mpr ⟨i,hi,Or.inl x⟩),fun x => n ((a _).mpr ⟨i,hi,Or.inr x⟩)⟩

lemma raised_one {p m u h N : ℕ} (mM : m ∣ 2^p-1)
    (hu : ∃ i < p, (u:ZMod m)^h=2^i ∨ (u:ZMod m)^h= -(2^i))
    (hd : 2*p*h ∣ N) : u^N ≡ 1 [MOD m] := by
  have t := (ZMod.natCast_eq_zero_iff _ _).mpr mM
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide : 0 < 2)),Nat.cast_pow,
    Nat.cast_ofNat,Nat.cast_one,sub_eq_zero] at t
  obtain ⟨i,_,z⟩ := hu
  obtain ⟨k,rfl⟩ := hd
  rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one,
      show 2*p*h=h*2*p by ring,pow_mul,pow_mul,pow_mul]
  have hh : ((u:ZMod m)^h)^2=(2^i)^2 := by rcases z with z|z <;> rw [z]; ring
  rw [hh,←pow_mul (2:ZMod m) i 2,←pow_mul (2:ZMod m) (i*2) p,show i*2*p=p*(i*2) by ring,pow_mul,t,one_pow,one_pow]

lemma unite {p u q e r g d : ℕ}
    (hq : q.Prime) (up : 0 < u) (hm : 2^p-1=q^e*r) (nd : ¬q ∣ r)
    (fg : 2*p ∣ g)
    (hu : ∃ i < p, (u:ZMod (q^e))^(g/(2*p))=2^i ∨ (u:ZMod (q^e))^(g/(2*p))= -(2^i))
    (hr : ∀ t f : ℕ, t.Prime → 0 < f → t^f ∣ r →
      ∃ i < p, (u:ZMod (t^f))^d=2^i ∨ (u:ZMod (t^f))^d= -(2^i))
    (N : ℕ) (gn : g ∣ N) (dn : 2*p*d ∣ N) : u^N ≡ 1 [MOD 2^p-1] := by
  have m := Nat.one_le_pow N u up
  have a : q^e ∣ u^N-1 := (Nat.modEq_iff_dvd' m).mp
    (raised_one (show q^e ∣ 2^p-1 from ⟨r,hm⟩) hu (by rwa [Nat.mul_div_cancel' fg])).symm
  have b : r ∣ u^N-1 := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro t f ht tf
    by_cases z : f=0
    · simp [z]
    have rm : r ∣ 2^p-1 := ⟨q^e,hm.trans (mul_comm _ _)⟩
    exact (Nat.modEq_iff_dvd' m).mp (raised_one (tf.trans rm)
      (hr t f ht (by omega) tf) dn).symm
  exact ((Nat.modEq_iff_dvd' m).mpr (by
    rw [hm]
    exact ((hq.coprime_iff_not_dvd.mpr nd).pow_left e).mul_dvd_of_dvd_of_dvd a b)).symm

-- Join the two families of signed powers across the coprime factors.
-- The least common multiple works for both predecessors.
lemma common_orders {p u q e r d : ℕ}
    (hp : p.Prime) (po : Odd p) (hq : q.Prime) (up : 0 < u)
    (ep : 0 < e) (rp : 1 < r) (hm : 2^p-1=q^e*r) (nd : ¬q ∣ r)
    (hu : let g := (q-1).gcd (2^p-2)
          ∃ i < p, (u:ZMod (q^e))^(g/(2*p))=2^i ∨ (u:ZMod (q^e))^(g/(2*p))= -(2^i))
    (dq : 2*p*d ∣ q^e-1) (dr : 2*p*d ∣ r-1)
    (hr : ∀ t f : ℕ, t.Prime → 0 < f → t^f ∣ r →
      ∃ i < p, (u:ZMod (t^f))^d=2^i ∨ (u:ZMod (t^f))^d= -(2^i)) :
    let S := (2^p-1).primeFactors
    let D := S.lcm (fun t : ℕ => orderOf ((u:ZMod t)^(2*p)))
    u^(2^p-2) ≡ 1 [MOD 2^p-1] ∧ 2*p*D ∣ q^e-1 ∧ 2*p*D ∣ r-1 := by
  intro S D
  have qm : q ∣ 2^p-1 := (dvd_pow_self q ep.ne').trans ⟨r,hm⟩
  have fg := Nat.dvd_gcd (order_divisibility hp po hq qm).1 (double_fermat hp po)
  have gq : (q-1).gcd (2^p-2) ∣ q^e-1 := by
    have f := Nat.pow_sub_one_dvd_pow_sub_one q (one_dvd e)
    rw [pow_one] at f
    exact (Nat.gcd_dvd_left _ _).trans f
  have gr : (q-1).gcd (2^p-2) ∣ r-1 := by
    rw [show 2^p-2=2^p-1-1 by omega,gcd_complement hq rp hm]
    exact Nat.gcd_dvd_right _ _
  have common := unite hq up hm nd fg hu hr
  have large {N : ℕ} (pn : 2*p ∣ N) (h : u^N ≡ 1 [MOD 2^p-1]) : 2*p*D ∣ N := by
    apply (Nat.dvd_div_iff_mul_dvd pn).mp
    apply Finset.lcm_dvd
    intro t mt
    rw [orderOf_dvd_iff_pow_eq_one,←pow_mul,Nat.mul_div_cancel' pn]
    have a := h.of_dvd (Nat.dvd_of_mem_primeFactors mt)
    rwa [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one] at a
  have dm : 2*p*d ∣ 2^p-2 := by
    have z := Nat.dvd_add (Nat.dvd_mul_right_of_dvd dq r) dr
    rw [Nat.sub_mul,one_mul] at z
    have le := Nat.le_mul_of_pos_left r (show 0 < q^e from pow_pos hq.pos _)
    rwa [show 2^p-2=q^e*r-r+(r-1) by omega]
  exact ⟨common _ (Nat.gcd_dvd_right _ _) dm,large (fg.trans gq) (common _ gq dq),
    large (fg.trans gr) (common _ gr dr)⟩

-- Choose a signed power at maximum multiplicity and project it to
-- every lower power of the same prime before removing duplicates.
lemma signed_powers {p u D : ℕ} (hp : p.Prime) (po : Odd p)
    (hu : u^(2^p-2) ≡ 1 [MOD 2^p-1])
    (mult : ∀ t ∈ (2^p-1).primeFactors, orderOf ((u:ZMod t)^(2*p)) ∣ D) :
    let M := 2^p-1
    ∃ I : Finset (ℕ × ℤ), (∀ v ∈ I, v.1 < p ∧ v.2^2=1) ∧ I.card ≤ M.primeFactors.card ∧
      (∀ t f : ℕ, t.Prime → 0 < f → t^f ∣ M →
        ∃ v ∈ I, (u:ZMod (t^f))^D=v.2*2^v.1) ∧
      (∀ v ∈ I, ∃ t ∈ M.primeFactors, (u:ZMod t)^D=v.2*2^v.1) := by
  intro M
  have m4 : 4 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) hp.two_le
  have nz : M ≠ 0 := by unfold M; omega
  have each (t : ℕ) (m : t ∈ M.primeFactors) :
      ∃ v : ℕ × ℤ, (v.1 < p ∧ v.2^2=1) ∧
      (u:ZMod (t^M.factorization t))^D=v.2*2^v.1 := by
    have ht := Nat.prime_of_mem_primeFactors m
    have ep := (ht.dvd_iff_one_le_factorization nz).mp (Nat.dvd_of_mem_primeFactors m)
    have et := (ht.pow_dvd_iff_le_factorization nz).mpr (le_refl _)
    have g := mult t m
    rw [orderOf_dvd_iff_pow_eq_one,←pow_mul,←orderOf_dvd_iff_pow_eq_one] at g
    obtain ⟨i,l,h|h⟩ := extend_sign hp po ht ep et hu g
    · exact ⟨(i,1),⟨l,by norm_num⟩,by simpa using h⟩
    · exact ⟨(i,-1),⟨l,by norm_num⟩,by simpa using h⟩
  choose! f spec val using each
  have down (t e : ℕ) (ht : t.Prime) (m : t ∈ M.primeFactors) (te : t^e ∣ M) :
      (u:ZMod (t^e))^D=(f t).2*2^(f t).1 := by
    have d := pow_dvd_pow t ((ht.pow_dvd_iff_le_factorization nz).mp te)
    have z := congrArg (ZMod.castHom d (ZMod (t^e))) (val t m)
    simpa only [map_pow,map_natCast,map_mul,map_intCast,map_ofNat] using z
  refine ⟨M.primeFactors.image f,?_,card_image_le,?_,?_⟩
  · intro i hi
    obtain ⟨t,mt,rfl⟩ := mem_image.mp hi
    exact spec t mt
  · intro t e ht ep te
    have m := Nat.mem_primeFactors.mpr ⟨ht,(dvd_pow_self t ep.ne').trans te,nz⟩
    exact ⟨f t,mem_image_of_mem f m,down t e ht m te⟩
  · intro i hi
    obtain ⟨t,mt,rfl⟩ := mem_image.mp hi
    have fe : 0 < M.factorization t := (Nat.prime_of_mem_primeFactors mt).dvd_iff_one_le_factorization nz |>.mp (Nat.dvd_of_mem_primeFactors mt)
    have d := dvd_pow_self t (Nat.ne_of_gt fe)
    have z := congrArg (ZMod.castHom d (ZMod t)) (val t mt)
    exact ⟨t,mt,by simpa only [map_pow,map_natCast,map_mul,map_intCast,map_ofNat] using z⟩

lemma split_power {p q e b D l j : ℕ}
    (qe : q=2*b*p+1) (dq : 2*p*D ∣ q^e-1)
    (pp : 0 < p) (hl : l.Prime) (nl : l ≠ 2)
    (dj : l^j ∣ D) (bad : ¬l^j ∣ b) (eq : e=2) : l^j ∣ q+1 := by
  have fact : q^e-1=2*p*(b*(q+1)) := by
    rw [eq,qe,show (2*b*p+1)^2=2*p*(b*(2*b*p+1+1))+1 by ring,Nat.add_sub_cancel]
  rw [fact] at dq
  have pos : 0 < 2*p := by omega
  have z := dj.trans (Nat.dvd_of_mul_dvd_mul_left pos dq)
  by_cases h : l ∣ b
  · have no : ¬l ∣ q+1 := by
      intro g
      have t := Nat.dvd_sub g ((h.mul_left 2).mul_right p)
      rw [qe,show 2*b*p+1+1-2*b*p=2 by omega] at t
      exact nl ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp t)
    exact False.elim (bad (((hl.coprime_iff_not_dvd.mpr no).pow_left j).dvd_of_dvd_mul_right z))
  exact ((hl.coprime_iff_not_dvd.mpr h).pow_left j).dvd_of_dvd_mul_left z

lemma companion {t r m : ℕ} (ht : t.Prime) (tr : t ∣ r) (mt : m ∣ t-1)
    (mr : m ∣ r-1) (rp : 1 < r) :
    ∃ y : ℕ, r=t*y ∧ m ∣ y-1 ∧ (y=1 ∨ m+1 ≤ y) := by
  obtain ⟨y,hy⟩ := tr
  have yp := Nat.pos_of_mul_pos_left (show 0 < t*y by omega)
  have a := (Nat.modEq_iff_dvd' ht.pos).mpr mt
  have b := (Nat.modEq_iff_dvd' (by omega : 1 ≤ r)).mpr mr
  have c := b.trans (hy ▸ (a.mul_right y).symm : r ≡ 1*y [MOD m])
  rw [one_mul] at c
  have dy := (Nat.modEq_iff_dvd' yp).mp c
  refine ⟨y,hy,dy,or_iff_not_imp_left.mpr fun ne => ?_⟩
  have := Nat.le_of_dvd (by omega : 0 < y-1) dy
  omega

-- A power missing from b must be supported away from q. The residue
-- of q modulo 2*p times that power then has order greater than one.
lemma separation {p q e b D r u : ℕ}
    (hp : p.Prime) (hq : q.Prime) (qe : q=2*b*p+1)
    (qp : 1 < q^e) (rp : 1 < r) (hm : 2^p-1=q^e*r)
    (dq : 2*p*D ∣ q^e-1) (dr : 2*p*D ∣ r-1) (nb : ¬D ∣ b)
    (support : ∀ l : ℕ, l.Prime → l ∣ D → ∃ t ∈ (2^p-1).primeFactors,
      (∀ i < p, (u:ZMod t)^(D/l) ≠ 2^i ∧ (u:ZMod t)^(D/l) ≠ -(2^i)) ∧
      ∀ j : ℕ, l^j ∣ D → 2*p*l^j ∣ t-1) :
    ∃ l j t y : ℕ, l.Prime ∧ l ≠ 2 ∧ 0 < j ∧ l^j ∣ D ∧ ¬ l^j ∣ b ∧
      t.Prime ∧ t ≠ q ∧ r=t*y ∧
      2*p*l^j ∣ t-1 ∧ 2*p*l^j ∣ y-1 ∧ (y=1 ∨ 2*p*l^j+1 ≤ y) ∧
      (∀ i < p, (u:ZMod t)^(D/l) ≠ 2^i ∧ (u:ZMod t)^(D/l) ≠ -(2^i)) ∧
      1 < orderOf (q:ZMod (2*p*l^j)) ∧ orderOf (q:ZMod (2*p*l^j)) ∣ e ∧
      (e=2 → l^j ∣ q+1) := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd] at nb
  push Not at nb
  obtain ⟨l,j,hl,dj,bad⟩ := nb
  have jp : 0 < j := Nat.pos_of_ne_zero (by intro h; simp [h] at bad)
  have dl := (dvd_pow_self l jp.ne').trans dj
  have nl : l ≠ 2 := by
    rintro rfl
    have z := Nat.dvd_add (Nat.dvd_mul_right_of_dvd dq r) dr
    rw [Nat.sub_mul,one_mul] at z
    have le := Nat.le_mul_of_pos_left r (show 0 < q^e by omega)
    have k : 4 ∣ 2*p*D := by
      rw [show 2*p*D=2*D*p by ring]
      exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul (dvd_refl 2) dl) _
    have w := k.trans z
    have f : 4 ∣ 2^p := pow_dvd_pow 2 hp.two_le
    omega
  have pp := hp.pos
  have no : ¬ 2*p*l^j ∣ q-1 := by
    rw [qe,Nat.add_sub_cancel,show 2*b*p=2*p*b by ring]
    exact fun h => bad (Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 2*p) h)
  obtain ⟨t,m,need,full⟩ := support l hl dl
  have tt := full j dj
  have ne : t ≠ q := fun z => no (z ▸ tt)
  have ht := Nat.prime_of_mem_primeFactors m
  have tm := Nat.dvd_of_mem_primeFactors m
  rw [hm] at tm
  have tr := (ht.dvd_mul.mp tm).resolve_left (fun h =>
    ne ((Nat.prime_dvd_prime_iff_eq ht hq).mp (ht.dvd_of_dvd_pow h)))
  have scale := Nat.mul_dvd_mul_left (2*p) dj
  obtain ⟨y,hy,dy,low⟩ := companion ht tr tt (scale.trans dr) rp
  have Q : (q:ZMod (2*p*l^j))^e=1 := by
    rw [←Nat.cast_pow,←Nat.cast_one (R:=ZMod (2*p*l^j)),ZMod.natCast_eq_natCast_iff]
    exact ((Nat.modEq_iff_dvd' (by omega : 1 ≤ q^e)).mpr (scale.trans dq)).symm
  have div := orderOf_dvd_iff_pow_eq_one.mpr Q
  have ep : 0 < e := by by_contra! h; rw [show e=0 by omega,pow_zero] at qp;omega
  have pos := Nat.pos_of_dvd_of_pos div ep
  refine ⟨l,j,t,y,hl,nl,jp,dj,bad,ht,ne,hy,tt,dy,low,need,?_,div,
    split_power qe dq pp hl nl dj bad⟩
  by_contra! small
  have o := pow_orderOf_eq_one (q:ZMod (2*p*l^j))
  rw [show orderOf (q:ZMod (2*p*l^j))=1 by omega,pow_one,←Nat.cast_one (R:=ZMod (2*p*l^j)),
    ZMod.natCast_eq_natCast_iff] at o
  exact no ((Nat.modEq_iff_dvd' hq.pos).mp o.symm)

-- When D divides b, the projection in the parent applies regardless
-- of the multiplicity e. Only the divisibility by 2*b*(b*p+1) is needed.
lemma projected_density {p q b e D c : ℕ} (pl : 4423 ≤ p)
    (qe : q=2*b*p+1) (bp : 0 < b) (qm : q%8=1 ∨ q%8=7)
    (de : 2*p*D ∣ 2^p-2) (dq : 2*p*D ∣ q^e-1)
    (localD : e=2 ∨ D ∣ b)
    (small : (D ≤ 3 → 10 ≤ c) ∧ (D ≤ 15 → 5 ≤ c) ∧ (D ≤ 90 → 3 ≤ c))
    (k l : ℕ) (hl : l.Prime) (kp : k=2 ∨ k=4 ∨ k=6)
    (pk : p=k*l+1) (sml : k*b < 4*l) :
    D ≤ 2^k-1 ∧ (k=2 → 10 ≤ c) ∧ (k=4 → 5 ≤ c) ∧ 3 ≤ c := by
  have ll : 64 < l := by rcases kp with h|h|h <;> rw [h] at pk <;> omega
  have ol := hl.odd_of_ne_two (by omega)
  have dy : D ∣ 2*b*(b*p+1) := by
    rcases localD with h|h
    · rw [h,show q^2-1=2*p*(2*b*(b*p+1)) by
        rw [qe, Nat.sub_eq_iff_eq_add (Nat.one_le_pow _ _ (by omega))]; ring] at dq
      exact Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < 2*p) dq
    exact (h.mul_left 2).mul_right _
  have ds : D ≤ 2^k-1 := by
    by_contra! large
    have z : 2^p-2=2*(2^(p-1)-1) := by
      rw [Nat.mul_sub, ←pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ p),mul_one]
    rw [mul_assoc,z,show p-1=k*l by omega] at de
    have a := (dvd_mul_left D p).trans (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) de)
    obtain ⟨z,hz,zd,zz⟩ := big_factor hl ol (by omega : 1 ≤ k) (by omega) ll a large
    exact sml.not_ge (large_multiplier ll kp bp pk qe qm hz (zd.trans dy) zz)
  refine ⟨ds,fun k2 => small.1 ?_,fun k4 => small.2.1 ?_,small.2.2 ?_⟩
  · rw [k2] at ds; exact ds
  · rw [k4] at ds; exact ds
  rcases kp with h|h|h <;> rw [h] at ds <;> norm_num at ds <;> omega

-- Count the lattice points in a rectangle of width 2*B and height 2*s,
-- cutting off two opposite triangles. Pair rows i and s+i.
lemma hex_cells {s B w : ℕ} (sw : w*s ≤ B) :
    ∃ T : Finset (ℕ × ℕ), (4*s+2)*B + 2*s+1 ≤ T.card + w*s*(s+1) ∧
      ∀ z ∈ T, z.1 ≤ 2*B ∧ w*z.2 ≤ 2*B ∧ w*s ≤ z.1+w*z.2 ∧
        z.1+w*z.2 ≤ 2*B+w*s := by
  let row := fun y => Icc (w*(s-y)) (2*B-w*(y-s))
  let cells := (range (2*s+1)).sigma (fun y => row y)
  let f : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun z => (z.2,z.1)
  have inj : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    simp [f] at h
    obtain ⟨rfl,rfl⟩ := h
    rfl
  refine ⟨cells.image f, ?_, ?_⟩
  · rw [card_image_of_injective _ inj, card_sigma,
        sum_range_succ, two_mul s, sum_range_add]
    have pair (i : ℕ) (hi : i ∈ range s) : 4*B+2 ≤ (row i).card + (row (s+i)).card + w*s := by
      have il := mem_range.mp hi
      simp only [row,Nat.card_Icc,Nat.mul_sub,Nat.mul_add]
      have := Nat.mul_le_mul_left w il.le
      omega
    have h := sum_le_sum pair
    rw [sum_const,card_range,smul_eq_mul,sum_add_distrib,sum_add_distrib,sum_const,card_range,smul_eq_mul] at h
    have last : 2*B+1 ≤ (row (s+s)).card + w*s := by
      simp only [row,Nat.card_Icc,Nat.mul_sub,Nat.mul_add]
      omega
    change _ ≤ (∑ i ∈ range s, (row i).card) + (∑ i ∈ range s, (row (s+i)).card) + (row (s+s)).card + w*s*(s+1)
    nlinarith
  · intro z hz
    obtain ⟨⟨y,x⟩,h,rfl⟩ := mem_image.mp hz
    simp only [cells, mem_sigma, mem_range, row, mem_Icc,Nat.mul_sub] at h
    have wy := Nat.mul_le_mul_left w (show y ≤ 2*s by omega)
    rw [show w*(2*s)=2*(w*s) by ring] at wy
    simp only [f]
    omega

-- Two points have the same shift modulo p. Subtract both coordinate
-- minima. The two slanted sides keep the weight of each remainder
-- at most 2*B, including when the coordinate differences agree in sign.
lemma hex_collision {p s B w : ℕ} (hp : 0 < p) (sw : w*s ≤ B)
    (sz : p + w*s*(s+1) < (4*s+2)*B + 2*s+1) (i : ℕ) :
    ∃ x y : ℕ × ℕ, x ≠ y ∧ x.1+w*x.2 ≤ 2*B ∧ y.1+w*y.2 ≤ 2*B ∧
      x.1+i*x.2 ≡ y.1+i*y.2 [MOD p] := by
  obtain ⟨T,c,h⟩ := hex_cells sw
  let f := fun z : ℕ × ℕ => (z.1+i*z.2)%p
  have z : (range p).card < T.card := by rw [card_range]; omega
  obtain ⟨x,mx,y,my,diff,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to z
    (f:=f) (fun _ _ => mem_range.mpr (Nat.mod_lt _ hp))
  let a := min x.1 y.1
  let b := min x.2 y.2
  have ax : a ≤ x.1 := min_le_left _ _
  have bx : b ≤ x.2 := min_le_left _ _
  have ay : a ≤ y.1 := min_le_right _ _
  have by' : b ≤ y.2 := min_le_right _ _
  refine ⟨(x.1-a,x.2-b),(y.1-a,y.2-b),?_,?_,?_,?_⟩
  · intro bad
    simp only [Prod.mk.injEq] at bad
    exact diff (Prod.ext (by omega) (by omega))
  · have hx := h x mx
    have hy := h y my
    simp only [a,b,Nat.mul_sub]
    rcases le_total x.2 y.2 with hxy|hyx
    · rw [min_eq_left hxy]; omega
    · rw [min_eq_right hyx]; omega
  · have hx := h x mx
    have hy := h y my
    simp only [a,b,Nat.mul_sub]
    rcases le_total x.2 y.2 with hxy|hyx
    · rw [min_eq_left hxy]; omega
    · rw [min_eq_right hyx]; omega
  · change x.1+i*x.2 ≡ y.1+i*y.2 [MOD p] at eq
    have u := Nat.mul_le_mul_left i bx
    have v := Nat.mul_le_mul_left i by'
    have e := Nat.ModEq.sub (show a+i*b ≤ x.1+i*x.2 by omega)
      (show a+i*b ≤ y.1+i*y.2 by omega) eq (Nat.ModEq.refl _)
    simp only [Nat.mul_sub]
    rwa [show x.1-a+(i*x.2-i*b)=x.1+i*x.2-(a+i*b) by omega,
      show y.1-a+(i*y.2-i*b)=y.1+i*y.2-(a+i*b) by omega]

-- The two smaller monomials are distinct by oddness. Their sum or
-- absolute difference works simultaneously for all moduli with this pair.
lemma hex_witness {p b w B s : ℕ} (hp : 0 < p) (hb : 1 < b) (ho : Odd b)
    (bw : b ≤ 2^w) (sw : w*s ≤ B)
    (sz : p + w*s*(s+1) < (4*s+2)*B + 2*s+1) (i : ℕ) (ε : ℤ) (es : ε^2=1) :
    ∃ w : ℕ, 0 < w ∧ w < 2^(2*B+1) ∧
      ∀ q : ℕ, q ∣ 2^p-1 → (b : ZMod q) = ε*2^i → q ∣ w := by
  let phase := fun z : ℕ × ℕ => (z.1+i*z.2)%p
  let val := fun z : ℕ × ℕ => 2^z.1*b^z.2
  have bound (z : ℕ × ℕ) (m : z.1+w*z.2 ≤ 2*B) : 0 < val z ∧ val z ≤ 2^(2*B) := by
    unfold val
    refine ⟨by positivity,?_⟩
    have t := Nat.mul_le_mul_left (2^z.1) (Nat.pow_le_pow_left bw z.2)
    rw [←pow_mul,←pow_add] at t
    exact t.trans (Nat.pow_le_pow_right (by decide) m)
  obtain ⟨x,y,ne,hx,hy,e⟩ := hex_collision hp sw sz i
  change phase x = phase y at e
  have diff : val x ≠ val y := fun h => ne (odd_inj hb ho h)
  have vx := bound x hx
  have vy := bound y hy
  have ub : 2^(2*B+1) = 2*2^(2*B) := pow_succ' _ _
  have red (q : ℕ) (qd : q ∣ 2^p-1) (bq : (b : ZMod q)=ε*2^i) (z : ℕ × ℕ) :
      (val z : ZMod q) = (↑(ε^z.2) : ZMod q)*2^(phase z) := by
    have eq := (ZMod.natCast_eq_zero_iff _ _).mpr qd
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide : 0 < 2)), Nat.cast_pow,
      Nat.cast_ofNat,Nat.cast_one,sub_eq_zero] at eq
    have t : (2:ZMod q)^(z.1+i*z.2) = 2^(phase z) := by
      conv_lhs => rw [← Nat.div_add_mod (z.1+i*z.2) p,pow_add,pow_mul,eq,one_pow,one_mul]
    unfold val
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_pow,bq,mul_pow,Int.cast_pow,
      ← t,pow_add,pow_mul,mul_left_comm]
  have ee (k : ℕ) : (ε^k)^2=1 := by rw [←pow_mul,mul_comm,pow_mul,es,one_pow]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((ee x.2).trans (ee y.2).symm) with same|opp
  · have divisible (q : ℕ) (qd : q ∣ 2^p-1) (bq : (b : ZMod q)=ε*2^i) :
        val x ≡ val y [MOD q] := by
      rw [← ZMod.natCast_eq_natCast_iff,red q qd bq x,red q qd bq y,same,e]
    rcases lt_or_gt_of_ne diff with lt|lt
    · exact ⟨val y-val x,by omega,by omega,fun q hq h =>
        (Nat.modEq_iff_dvd' lt.le).mp (divisible q hq h)⟩
    · exact ⟨val x-val y,by omega,by omega,fun q hq h =>
        (Nat.modEq_iff_dvd' lt.le).mp (divisible q hq h).symm⟩
  refine ⟨val x+val y,by omega,by omega,?_⟩
  intro q qd bq
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,red q qd bq x,red q qd bq y,
    opp,e,Int.cast_neg,neg_mul,neg_add_cancel]

-- Use only one witness per pair. Every full prime power dividing M
-- divides some witness, so the whole product is divisible by M.
lemma packed_cover {p M b : ℕ} (hp : 0 < p) (mp : 1 < M)
    (md : M ∣ 2^p-1) (hb : 1 < b) (ho : Odd b)
    (I : Finset (ℕ × ℤ)) (sig : ∀ v ∈ I, v.2^2=1)
    (cov : ∀ q f : ℕ, q.Prime → 0 < f → q^f ∣ M →
      ∃ v ∈ I, (b:ZMod (q^f))=v.2*2^v.1)
    (w B s : ℕ) (bw : b ≤ 2^w) (sw : w*s ≤ B)
    (sz : p + w*s*(s+1) < (4*s+2)*B + 2*s+1) :
    M < 2^((2*B+1)*I.card) := by
  choose! a pos lt spec using fun v hv => hex_witness hp hb ho bw sw sz v.1 v.2 (sig v hv)
  have ne : I.Nonempty := by
    obtain ⟨q,hq,d⟩ := Nat.exists_prime_and_dvd mp.ne'
    obtain ⟨i,h,_⟩ := cov q 1 hq (by decide) (by simpa using d)
    exact ⟨i,h⟩
  have dv : M ∣ ∏ i ∈ I, a i := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro q f hq d
    by_cases z : f = 0
    · simp [z]
    obtain ⟨i,hi,t⟩ := cov q f hq (by omega) d
    exact (spec i hi (q^f) (d.trans md) t).trans (dvd_prod_of_mem _ hi)
  have strict := Finset.prod_lt_prod_of_nonempty (s:=I) (fun i hi => pos i hi) (fun i hi => lt i hi) ne
  rw [Finset.prod_const,←pow_mul] at strict
  exact (Nat.le_of_dvd (Finset.prod_pos (fun i hi => pos i hi)) dv).trans_lt strict

-- Use the integer bound u ≤ 2^(p/366). For each proposed small
-- cardinality, choose a width that keeps the product below M.
lemma density {p u D c : ℕ} (pl : 4423 ≤ p) (us : u ≤ (p-1)/2)
    (bound : ∀ w B s : ℕ, u^D ≤ 2^w → w*s ≤ B →
      p + w*s*(s+1) < (4*s+2)*B + 2*s+1 → 2^p-1 < 2^((2*B+1)*c)) :
    (D=1 → 17 ≤ c) ∧ (D ≤ 3 → 10 ≤ c) ∧ (D ≤ 15 → 5 ≤ c) ∧
    (D ≤ 90 → 3 ≤ c) ∧ (D ≤ 180 → 2 ≤ c) := by
  have ub : (p-1)/2 ≤ 2^(p/366) := by
    clear * - pl
    induction p using Nat.strong_induction_on with
    | h p ih =>
      by_cases h : p < 4789
      · have g : 2^12 ≤ 2^(p/366) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have b := ih (p-366) (by omega) (by omega)
      rw [show p/366=(p-366)/366+1 by omega,pow_succ]
      omega
  have lower (n B s k : ℕ) (dn : D ≤ n) (ks : c ≤ k)
      (sw : p/366*n*s ≤ B) (sz : p + p/366*n*s*(s+1) < (4*s+2)*B + 2*s+1) :
      p ≤ (2*B+1)*k := by
    have b : u^D ≤ 2^(p/366*n) := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_left (us.trans ub) D).trans (Nat.pow_le_pow_right (by positivity) dn)
    have f := (bound _ _ _ b sw sz).trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ ks))
    by_contra! h
    have g := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show (2*B+1)*k ≤ p-1 by omega)
    have e : 2^p=2^(p-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ p)]
    omega
  refine ⟨fun dn => ?_,fun dn => ?_,fun dn => ?_,fun dn => ?_,fun dn => ?_⟩ <;> by_contra! small
  · have := lower 1 ((p-17)/32) 11 16 dn.le (by omega) (by omega) (by omega); omega
  · have := lower 3 ((p-10)/18) 6 9 dn (by omega) (by omega) (by omega); omega
  · have := lower 15 ((p-5)/8) 3 4 dn (by omega) (by omega) (by omega); omega
  · have := lower 90 ((p-3)/4) 1 2 dn (by omega) (by omega) (by omega); omega
  · have := lower 180 ((p-2)/2) 1 1 dn (by omega) (by omega) (by omega); omega

lemma two_classes {p q e t : ℕ} (hq : q.Prime) (ht : t.Prime)
    (hm : 2^p-1=q^e*t) : (2^p-1).primeFactors.card ≤ 2 := by
  have sub : (2^p-1).primeFactors ⊆ ({q,t} : Finset ℕ) := by
    intro l m
    have hl := Nat.prime_of_mem_primeFactors m
    have d := Nat.dvd_of_mem_primeFactors m
    rw [hm] at d
    rw [mem_insert,mem_singleton]
    rcases hl.dvd_mul.mp d with f|f
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hl hq).mp (hl.dvd_of_dvd_pow f))
    exact Or.inr ((Nat.prime_dvd_prime_iff_eq hl ht).mp f)
  have b := card_insert_le q ({t} : Finset ℕ)
  rw [card_singleton] at b
  exact (card_le_card sub).trans b

lemma cover_size {p u D : ℕ} (pl : 4423 ≤ p) (up : 1 < u)
    (uo : Odd u) (us : u ≤ (p-1)/2) (dp : 0 < D)
    (I : Finset (ℕ × ℤ)) (sig : ∀ v ∈ I, v.1 < p ∧ v.2^2=1)
    (cov : ∀ t f : ℕ, t.Prime → 0 < f → t^f ∣ 2^p-1 →
      ∃ v ∈ I, (u:ZMod (t^f))^D=v.2*2^v.1) :
    ((D=1 → 17 ≤ I.card) ∧ (D ≤ 3 → 10 ≤ I.card) ∧
      (D ≤ 15 → 5 ≤ I.card) ∧ (D ≤ 90 → 3 ≤ I.card)) ∧
    (∀ w B s : ℕ, u^D ≤ 2^w → w*s ≤ B → p + w*s*(s+1) < (4*s+2)*B + 2*s+1 →
      p ≤ (2*B+1)*I.card) := by
  have h : 4 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ p)
  have hcov : ∀ t f : ℕ, t.Prime → 0 < f → t^f ∣ 2^p-1 →
      ∃ v ∈ I, ((u^D:ℕ):ZMod (t^f))=v.2*2^v.1 := by simpa only [Nat.cast_pow] using cov
  have bnd := packed_cover (by omega : 0 < p) (by omega : 1 < 2^p-1) (dvd_refl _)
    (Nat.one_lt_pow dp.ne' up) uo.pow I (fun v mv => (sig v mv).2) hcov
  obtain ⟨a,b,c,d,_⟩ := density pl us bnd
  refine ⟨⟨a,b,c,d⟩,?_⟩
  intro w B s bw sw sz
  have f := bnd w B s bw sw sz
  by_contra! r
  have g := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show (2*B+1)*I.card ≤ p-1 by omega)
  have j : 2^p=2^(p-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ p)]
  omega

lemma signed_index {p D u M : ℕ} (md : M ∣ 2^p-1) (up : 0 < u)
    (I : Finset (ℕ × ℤ))
    (cov : ∀ t f : ℕ, t.Prime → 0 < f → t^f ∣ 2^p-1 →
      ∃ v ∈ I, (u:ZMod (t^f))^D=v.2*2^v.1) (sig : ∀ v ∈ I, v.1 < p ∧ v.2^2=1) :
    u^(2*p*D) ≡ 1 [MOD M] := by
  apply Nat.ModEq.symm
  rw [Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ up), Nat.dvd_iff_prime_pow_dvd_dvd]
  intro t f ht tf
  by_cases z : f=0
  · simp [z]
  obtain ⟨v,m,val⟩ := cov t f ht (by omega) (tf.trans md)
  obtain ⟨lt,eps⟩ := sig v m
  have hu : ∃ i < p, (u:ZMod (t^f))^D = 2^i ∨ (u:ZMod (t^f))^D = -(2^i) := by
    refine ⟨v.1,lt,?_⟩
    rcases sq_eq_one_iff.mp eps with h|h
    · left; simpa only [h,Int.cast_one,one_mul] using val
    · right; simpa only [h,Int.cast_neg,Int.cast_one,neg_mul,one_mul] using val
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ up)).mp
    (raised_one (tf.trans md) hu (dvd_refl _)).symm

lemma gap_size {p q e l j t y : ℕ} (qp : 1 < q^e) (tp : t.Prime)
    (hm : 2^p-1=q^e*(t*y)) (qd : 2*p*l^j ∣ q^e-1)
    (td : 2*p*l^j ∣ t-1) (yl : 2*p*l^j+1 ≤ y) :
    (2*p*l^j+1)^3 ≤ 2^p-1 := by
  have h := Nat.le_of_dvd (show 0 < q^e-1 by omega) qd
  have tq := tp.one_lt
  have g := Nat.le_of_dvd (show 0 < t-1 by omega) td
  rw [hm,pow_succ',sq]
  exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) yl)

theorem main : H1 → H2 → OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro same missing p q a u b e r hp pl hq ql al uo ul pe bp qe qm el hm nd rl g c _ _ hu _ d _ dq dr hr _ _
  have po := hp.odd_of_ne_two (by omega)
  have up : 1 < u := by omega
  have rp : 1 < r := by omega
  have ep : 0 < e := by omega
  have qp := Nat.one_lt_pow ep.ne' hq.one_lt
  have us : u ≤ (p-1)/2 := by
    have h : 2*u ≤ 2^a*u := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) al)
    omega
  let M := 2^p-1
  let S := M.primeFactors
  let D := S.lcm (fun t : ℕ => orderOf ((u:ZMod t)^(2*p)))
  obtain ⟨um,dQ,dR⟩ := common_orders hp po hq (by omega : 0 < u) ep rp hm nd hu dq dr hr
  change 2*p*D ∣ q^e-1 at dQ
  change 2*p*D ∣ r-1 at dR
  have ft : ∀ t ∈ S, 2*p ∣ t-1 := fun t m =>
    (order_divisibility hp po (Nat.prime_of_mem_primeFactors m) (Nat.dvd_of_mem_primeFactors m)).1
  obtain ⟨dp,de,mult,support⟩ := essential hp po (by omega : 0 < u) um ft
  have dM : 2*p*D ∣ 2^p-2 := (Nat.dvd_div_iff_mul_dvd (double_fermat hp po)).mp de
  obtain ⟨I,sig,ic,cov,used⟩ := signed_powers hp po um mult
  obtain ⟨⟨one,three,fifteen,ninety⟩,area⟩ := cover_size pl up uo us dp I sig cov
  have proj := fun h => projected_density pl qe bp qm dM dQ h ⟨three,fifteen,ninety⟩
  by_cases includeD : D ∣ b
  · have lb := Nat.le_of_dvd (show 0 < r-1 by omega) dR
    have sz : q^2*(2*p*D+1) ≤ 2^p-1 := by
      rw [hm]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hq.pos el) (by omega)
    have qq : q^2 ∣ 2^p-1 := (pow_dvd_pow q el).trans ⟨r,hm⟩
    exact same p q a u b D hp pl hq ql al uo ul pe bp qe qm dp includeD
      qq (by simpa only [M,Nat.sub_sub] using dM) sz I sig cov used ic
      one three fifteen ninety area (proj (.inr includeD))
  obtain ⟨l,j,t,y,hl,nl,jp,ld,bad,ht,neq,hy,tt,yy,low,need,order,div,e2⟩ :=
    separation hp hq qe qp rp hm dQ dR includeD support
  have fact : M=q^e*(t*y) := by rw [←hy];exact hm
  have base := signed_index (dvd_refl (2^p-1)) (by omega : 0 < u) I cov sig
  refine missing p q a u b e D hp pl hq ql al uo ul pe bp qe qm el dp dQ base
    l j t y hl nl jp ld bad ht neq fact ?_ (by rwa [←hy]) tt yy need order div e2
    ?_ (fun h => (three h).trans ic) (fun h => (fifteen h).trans ic)
    (fun h => (ninety h).trans ic) (fun h k z hz kp pk sml => (proj (.inl h) k z hz kp pk sml).1)
  · intro yq
    apply nd
    rw [hy]
    exact yq.mul_left _
  rcases low with eq|bound
  · left
    refine ⟨eq,?_⟩
    have small := two_classes hq ht (by simpa only [eq,mul_one] using fact : 2^p-1=q^e*t)
    have two : I.card ≤ 2 := ic.trans small
    by_contra! ds
    exact (by omega : ¬ 3 ≤ I.card) (ninety ds)
  exact .inr ⟨bound,gap_size qp ht fact ((Nat.mul_dvd_mul_left _ ld).trans dQ) tt bound⟩

end OMA.R_oeis_a000043_R1_H2_R1_H2_R1_H3_R1_H1_R1
