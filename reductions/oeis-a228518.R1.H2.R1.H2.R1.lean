import OMAReductions.R_oeis_a228518_R1_H2_R1

/-!
Ordinary primes at the first three multipliers for OEIS A228518.
The two aligned residue classes force an initial progression up to
the first omitted prime. The mixed classes have a two-position test
at each of the next two multipliers. The four residual problems are open.
Research by @qtyan0721, assisted by OpenAI Codex (GPT-6).
-/
namespace OMA.R_oeis_a228518_R1_H2_R1_H2_R1

namespace RightWindow
set_option maxHeartbeats 1450000 in
theorem repeatPower (x b t m u : Nat)
    (h : x ^ b % m = u) (hh : x ^ (b + t) % m = u) (k : Nat) :
    x ^ (b + t*k) % m = u := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, Nat.pow_add, Nat.mul_mod, ih, ← h,
      ← Nat.mul_mod, ← Nat.pow_add]
    exact Eq.trans hh h.symm

set_option maxHeartbeats 1450000 in
theorem compose (x e d u m v : Nat) (he : e%d=u)
    (h : x^u%m=v) (hh : x^(u+d)%m=v) : x^e%m=v := by
  have eq : u + d*(e/d) = e := by rw [← he, Nat.mod_add_div]
  exact Eq.trans (congrArg (fun z => x^z%m) eq.symm)
    (repeatPower x u d m v h hh (e/d))


set_option maxHeartbeats 1450000 in
theorem factor_exists (j : Nat) (h : 2 ≤ j) :
    ∃ p : Nat, p.Prime ∧ p ∣ j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases hj : j.Prime
    · exact ⟨j,hj,Nat.dvd_refl j⟩
    · apply Classical.byContradiction
      intro hn
      apply hj
      refine Nat.prime_def.mpr ⟨h,?_⟩
      intro d hd
      have hu := Nat.le_of_dvd (by omega : 0 < j) hd
      have hl : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
      by_cases he : d < j ∧ 2 ≤ d
      · obtain ⟨p,hp,hpd⟩ := ih d he.1 he.2
        exact False.elim (hn ⟨p,hp,Nat.dvd_trans hpd hd⟩)
      · omega


set_option maxHeartbeats 1450000 in
theorem primeCheck (p : Nat) (hp : 2 ≤ p)
    (hv : ∀ z : Fin (p+1), 2 ≤ z.val → p % z.val = 0 → z.val=p) : p.Prime := by
  refine Nat.prime_def.mpr ⟨hp,?_⟩
  intro d hd
  have hle := Nat.le_of_dvd (by omega : 0 < p) hd
  have hpos := Nat.pos_of_dvd_of_pos hd (by omega)
  by_cases h : d = 1
  · exact Or.inl h
  · exact Or.inr (hv ⟨d, by omega⟩ (show 2 ≤ d by omega) (Nat.mod_eq_zero_of_dvd hd))

set_option maxHeartbeats 1450000 in
theorem pure (p m : Nat) (hp : 2 ≤ p) (hm : 0 < m)
    (h : ∀ d : Nat, d.Prime → d ∣ m → d=p) : ∃ u : Nat, m=p^u := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases he : m=1
    · exact ⟨0,he⟩
    obtain ⟨d,hd,hdm⟩ := factor_exists m (by omega)
    have hpdiv : p ∣ m := by rw [← h d hd hdm]; exact hdm
    have hdiv := Nat.mul_div_cancel' hpdiv
    have hpos : 0 < m/p := by
      by_cases hz : m/p=0
      · rw [hz, Nat.mul_zero] at hdiv; omega
      · exact Nat.pos_of_ne_zero hz
    have hsmall := Nat.div_lt_self hm hp
    obtain ⟨u,hu⟩ := ih (m/p) hsmall hpos (by
      intro z hz hzdiv
      apply h z hz
      exact Nat.dvd_trans hzdiv (by
        conv => rhs; rw [← hdiv]
        exact Nat.dvd_mul_left _ _))
    exact ⟨u+1,by rw [Nat.pow_succ, ← hu, Nat.mul_comm]; exact hdiv.symm⟩

set_option maxHeartbeats 1450000 in
theorem primeOfPrimeDvd {u p : Nat} (hu : u.Prime) (hp : p.Prime) (hd : u ∣ p) :
    u = p := by
  have h := hu.two_le
  exact (hp.eq_one_or_self_of_dvd _ hd).resolve_left (by omega)

set_option maxHeartbeats 1450000 in
theorem cycleNo (p a b u m d : Nat) (ht : p%m=a) (hd : 0 < d)
    (hc : a^d%m=1)
    (hs : ∀ z w : Fin d, (a^z.val + a^w.val)%m ≠ 0) :
    ¬ m ∣ p^b+p^u := by
  have shift (e : Nat) : p^e%m = a^(e%d)%m := by
    rw [Nat.pow_mod p, ht]
    apply compose a e d (e%d) m _ rfl rfl
    rw [Nat.pow_add, Nat.mul_mod, hc, Nat.mul_one, Nat.mod_mod]
  intro h
  have hh := Nat.mod_eq_zero_of_dvd h
  rw [Nat.add_mod, shift b, shift u, ← Nat.add_mod] at hh
  exact hs ⟨b%d, Nat.mod_lt _ hd⟩ ⟨u%d, Nat.mod_lt _ hd⟩ hh

set_option maxHeartbeats 1450000 in
theorem primeOdd {p : Nat} (hp : p.Prime) (hne : p ≠ 2) : p%2=1 := by
  by_cases h : p%2=0
  · have := hp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero h)
    omega
  · omega

set_option maxHeartbeats 1450000 in
theorem noSmall (N q r p b u : Nat) (hq : 11 < q) (hp : p.Prime) (hsmall : p < 2*q)
    (hmin : ∀ d : Nat, d.Prime → d < q → d ∣ N)
    (he : p^b+p^u = r*N) : False := by
  have hd (m : Nat) (h : m ∣ N) : m ∣ p^b+p^u := by
    rw [he]
    exact Nat.dvd_mul_left_of_dvd h r
  have h3 := hd 3 (hmin 3 (primeCheck 3 (by decide) (by decide)) (by omega))
  have h5 := hd 5 (hmin 5 (primeCheck 5 (by decide) (by decide)) (by omega))
  have h7 := hd 7 (hmin 7 (primeCheck 7 (by decide) (by decide)) (by omega))
  have h11 := hd 11 (hmin 11 (primeCheck 11 (by decide) (by decide)) (by omega))
  by_cases h2 : p=2
  · subst p
    exact cycleNo 2 2 b u 7 3 rfl (by decide) rfl (by decide) h7
  by_cases h3p : p=3
  · subst p
    have h35 : 35 ∣ 3^b+3^u := (show Nat.Coprime 5 7 by decide).mul_dvd_of_dvd_of_dvd h5 h7
    exact cycleNo 3 3 b u 35 12 rfl (by decide) rfl (by decide) h35
  by_cases h5p : p=5
  · subst p
    exact cycleNo 5 5 b u 11 5 rfl (by decide) rfl (by decide) h11
  have hp2 := hp.two_le
  have hodd := primeOdd hp h2
  have hf : ∀ d : Nat, d.Prime → d ∣ p-1 → d=2 := by
    intro d hdp hdiv
    by_cases hne : d=2
    · exact hne
    have hdo := primeOdd hdp hne
    have hd2 := hdp.two_le
    have hlt : d < q := by
      obtain ⟨k,hk⟩ := hdiv
      by_cases hkle : k ≤ 1
      · have hcases : k=0 ∨ k=1 := by omega
        rcases hcases with rfl|rfl
        · rw [Nat.mul_zero] at hk; omega
        · rw [Nat.mul_one] at hk; omega
      · have := Nat.mul_le_mul_left d (show 2 ≤ k by omega)
        omega
    have hv : p % d = 1 := by
      have hmod := Nat.mod_eq_zero_of_dvd hdiv
      conv => lhs; lhs; rw [← Nat.sub_add_cancel (by omega : 1 ≤ p)]
      rw [Nat.add_mod, hmod, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : 1 < d)]
    have hh := hd d (hmin d hdp hlt)
    have hl := Nat.mod_eq_zero_of_dvd hh
    rw [Nat.add_mod, Nat.pow_mod p b, Nat.pow_mod p u, hv, Nat.one_pow, Nat.one_pow,
        ← Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1+1 < d)] at hl
    omega
  obtain ⟨k,hk⟩ := pure 2 (p-1) (by decide) (by omega) hf
  have hk0 : 2 ≤ k := by
    by_cases h : 2 ≤ k
    · exact h
    · have hz : k = 0 ∨ k = 1 := by omega
      rcases hz with rfl | rfl <;> simp at hk <;> omega
  have hcases : k%4=0 ∨ k%4=1 ∨ k%4=2 ∨ k%4=3 := by omega
  rcases hcases with e|e|e|e
  · have h := compose 2 k 4 0 15 1 e rfl rfl
    have h15 : 15 ∣ p^b+p^u := (show Nat.Coprime 3 5 by decide).mul_dvd_of_dvd_of_dvd h3 h5
    exact cycleNo p 2 b u 15 4 (by omega) (by decide) rfl (by decide) h15
  · have h := compose 2 k 4 1 3 2 e rfl rfl
    have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero (by omega : p%3=0))
    omega
  · have h := compose 2 k 4 2 5 4 e rfl rfl
    have := hp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero (by omega : p%5=0))
    omega
  · have h := compose 2 k 4 3 3 2 e rfl rfl
    have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero (by omega : p%3=0))
    omega

set_option maxHeartbeats 1450000 in
theorem classify (N q r j p b : Nat) (hq : 11 < q) (hj : 1 ≤ j) (hs : j < q)
    (hmin : ∀ d : Nat, d.Prime → d < q → d ∣ N)
    (hp : p.Prime) (he : p^b+j=r*N) :
    j=1 ∧ 2*q ≤ p := by
  have haux : ∀ d : Nat, d.Prime → d ∣ j → d=p := by
    intro d hdp hd
    have hlt : d < q := Nat.lt_of_le_of_lt (Nat.le_of_dvd hj hd) hs
    have hdiv := Nat.dvd_mul_left_of_dvd (hmin d hdp hlt) r
    rw [← he] at hdiv
    exact primeOfPrimeDvd hdp hp (hdp.dvd_of_dvd_pow ((Nat.dvd_add_left hd).mp hdiv))
  obtain ⟨u,hu⟩ := pure p j hp.two_le hj haux
  have hl : 2*q ≤ p := by
    by_cases hx : p < 2*q
    · rw [hu] at he
      exact False.elim (noSmall N q r p b u hq hp hx hmin he)
    · omega
  refine ⟨?_,hl⟩
  by_cases h : j=1
  · exact h
  · obtain ⟨d,hd,hdiv⟩ := factor_exists j (by omega)
    have := Nat.le_of_dvd hj hdiv
    have := haux d hd hdiv
    omega

/- For 2 ≤ r ≤ q every prime power in the window must be rN−1, and
    its base must be at least 2q. Here N=n+1, and q can be the smallest
    prime not dividing N. -/
set_option maxHeartbeats 1450000 in
theorem rightOnly (n q r p b : Nat) (hq : 11 < q) (hr : r ≤ q)
    (hmin : ∀ d : Nat, d.Prime → d < q → d ∣ n+1)
    (hp : p.Prime) (hl : r*n < p^b) (hu : p^b < r*(n+1)) :
    p^b+1=r*(n+1) ∧ 2*q ≤ p := by
  have hm : r*(n+1)=r*n+r := by rw [Nat.mul_add,Nat.mul_one]
  have hh := classify (n+1) q r (r*(n+1)-p^b) p b hq (by omega) (by omega)
    hmin hp (by omega)
  omega

set_option maxHeartbeats 1450000 in
theorem close (n q r d : Nat) (hq : 11 < q) (hr : r ≤ q)
    (hmin : ∀ p : Nat, p.Prime → p < q → p ∣ n+1)
    (hd : d.Prime) (hs : d < 2*q) (hdiv : d ∣ r*(n+1)-1) :
    ¬ ∃ m : Nat, IsPrimePow m ∧ r*n < m ∧ m < r*(n+1) := by
  rintro ⟨m,hpow,hl,hu⟩
  obtain ⟨p,b,hp,_,rfl⟩ := (isPrimePow_nat_iff _).mp hpow
  obtain ⟨he,hbig⟩ := rightOnly n q r p b hq hr hmin hp hl hu
  rw [←he,Nat.add_sub_cancel] at hdiv
  have := primeOfPrimeDvd hd hp (hd.dvd_of_dvd_pow hdiv)
  omega


/- The smallest prime not dividing the right endpoint divides n
    whenever it exceeds 11 and all the windows are hit. -/
set_option maxHeartbeats 1450000 in
theorem missing_divides (n q : Nat) (hq : 11 < q) (hp : q.Prime) (hmiss : ¬ q ∣ n+1)
    (hmin : ∀ d : Nat, d.Prime → d < q → d ∣ n+1)
    (h : ∀ r : Nat, 1 < r → ∃ m : Nat, IsPrimePow m ∧ r*n < m ∧ m < r*(n+1)) :
    q ∣ n := by
  have hc := (hp.coprime_iff_not_dvd.mpr hmiss).symm
  obtain ⟨r,hr,hinv⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc (by omega)
  have hd : q ∣ r*(n+1)-1 := by
    rw [Nat.mul_comm r]
    have hm := Nat.mod_add_div ((n+1)*r) q
    rw [hinv] at hm
    exact ⟨((n+1)*r)/q, by omega⟩
  by_cases h1 : 1 < r
  · exact False.elim (close n q r q hq hr.le hmin hp (by omega) hd (h r h1))
  · have hcases : r=0 ∨ r=1 := by omega
    rcases hcases with rfl | rfl
    · rw [Nat.mul_zero,Nat.zero_mod] at hinv; omega
    · rw [Nat.one_mul,Nat.add_sub_cancel] at hd
      exact hd

set_option maxHeartbeats 1450000 in
theorem missing_divides_FD (n q : Nat) (hq : 11 < q) (hp : q.Prime) (hmiss : ¬ q ∣ n+1)
    (hmin : ∀ d : Nat, d.Prime → d < q → d ∣ n+1)
    (h : ∀ r : Nat, 1 < r → ∃ m : Nat, (∃ p k : Nat, p.Prime ∧ m=p^(2^k)) ∧
      r*n < m ∧ m < r*(n+1)) : q ∣ n := by
  apply missing_divides n q hq hp hmiss hmin
  intro r hr
  obtain ⟨m,⟨p,k,hp',he⟩,hl,hu⟩ := h r hr
  exact ⟨m,(isPrimePow_nat_iff _).mpr ⟨p,2^k,hp',Nat.pow_pos (by decide),he.symm⟩,hl,hu⟩

/- The Fermi–Dirac window can only be hit by an ordinary prime. -/
set_option maxHeartbeats 1450000 in
theorem right_prime_FD (n q r : Nat) (hq : 11 < q) (hr : r ≤ q)
    (hmin : ∀ d : Nat, d.Prime → d < q → d ∣ n+1)
    (h : ∃ m : Nat, (∃ p k : Nat, p.Prime ∧ m=p^(2^k)) ∧ r*n < m ∧ m < r*(n+1)) :
    (r*(n+1)-1).Prime := by
  obtain ⟨m,⟨p,k,hp,rfl⟩,hl,hu⟩ := h
  have he := (rightOnly n q r p (2^k) hq hr hmin hp hl hu).1
  rw [← he, Nat.add_sub_cancel]
  cases k with
  | zero => simpa using hp
  | succ t =>
    have h3 := Nat.dvd_mul_left_of_dvd (hmin 3 (primeCheck 3 (by decide) (by decide))
      (by omega)) r
    rw [← he, Nat.pow_succ 2 t, Nat.pow_mul] at h3
    have hm := Nat.mod_eq_zero_of_dvd h3
    rw [Nat.add_mod, Nat.pow_mod] at hm
    have hcases : p^(2^t)%3=0 ∨ p^(2^t)%3=1 ∨ p^(2^t)%3=2 := by omega
    rcases hcases with h0 | h0 | h0 <;> rw [h0] at hm <;> contradiction

end RightWindow

namespace RightWindow

set_option maxHeartbeats 1450000 in
theorem square_mod {d : ℕ} (hd : 0 < d) (P : ℕ → Prop)
    (h : ∀ z : Fin d, P (z.val^2%d)) (x : ℕ) : P (x^2%d) := by
  rw [Nat.pow_mod]
  exact h ⟨x%d,Nat.mod_lt _ hd⟩

set_option maxHeartbeats 1450000 in
theorem reject {x j d a : ℕ} (hd : 0 < d) (he : (x^2+j)%d=a)
    (h : ∀ t : Fin d, (t.val^2+j)%d ≠ a) : False := by
  rw [Nat.add_mod, Nat.pow_mod, ← Nat.add_mod] at he
  exact h ⟨x%d,Nat.mod_lt _ hd⟩ he

set_option maxHeartbeats 1450000 in
private theorem only_two {q r n j p k : ℕ} (hq : q=3 ∨ q=5 ∨ q=7 ∨ q=11)
    (hn : 1 < n) (hr : 1 < r) (hrq : r < q)
    (hmin : ∀ d : ℕ, d.Prime → d < q → d ∣ n+1)
    (hinv : q ∣ r*(n+1)-1)
    (hp : p.Prime) (hj : 1 ≤ j) (hjr : j < r)
    (he : p^(2^(k+1))+j=r*(n+1)) : False := by
  let x := p^(2^k)
  have hs : x^2+j=r*(n+1) := by
    unfold x
    rw [Nat.pow_succ 2, Nat.pow_mul] at he
    exact he
  have h4 := square_mod (d:=4) (by decide) (fun t => t=0 ∨ t=1) (by decide) x
  have h2 := hmin 2 (primeCheck 2 (by decide) (by decide)) (by omega)
  have hd (d : ℕ) (hp' : d.Prime) (hlt : d < q) : d ∣ x^2+j := by
    rw [hs]
    exact Nat.dvd_mul_left_of_dvd (hmin d hp' hlt) _
  rw [←hs] at hinv
  have hres : (x^2+j)%q=1 := by
    rw [←Nat.sub_add_cancel (show 1 ≤ x^2+j by omega),Nat.add_mod,
      Nat.mod_eq_zero_of_dvd hinv,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt (by omega : 1 < q)]
  have hsmall : q=5 ∧ j=2 := by
    rcases hq with hq|hq|hq|hq
    · have h2r : r=2 := by clear * - hr hrq hq; omega
      rw [h2r] at hs hjr
      clear * - hs h2 h4 hj hjr
      omega
    · rw [hq] at hres
      have hd3 := Nat.mod_eq_zero_of_dvd (hd 3 (primeCheck 3 (by decide) (by decide)) (by clear * - hq; omega))
      have cls : j=1 ∨ j=2 ∨ j=3 := by clear * - hq hrq hjr hj; omega
      rcases cls with rfl|rfl|rfl
      · exact False.elim (reject (by decide) hd3 (by decide))
      · exact ⟨hq,rfl⟩
      · exact False.elim (reject (by decide) hres (by decide))
    · rw [hq] at hres
      have hd3 := Nat.mod_eq_zero_of_dvd (hd 3 (primeCheck 3 (by decide) (by decide)) (by clear * - hq; omega))
      have hd5 := Nat.mod_eq_zero_of_dvd (hd 5 (primeCheck 5 (by decide) (by decide)) (by clear * - hq; omega))
      have cls : j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by clear * - hq hrq hjr hj; omega
      rcases cls with rfl|rfl|rfl|rfl|rfl
      · exact False.elim (reject (by decide) hd3 (by decide))
      · exact False.elim (reject (by decide) hd5 (by decide))
      · exact False.elim (reject (by decide) hd5 (by decide))
      · exact False.elim (reject (by decide) hd3 (by decide))
      · exact False.elim (reject (by decide) hres (by decide))
    · rw [hq] at hres
      have hd3 := Nat.mod_eq_zero_of_dvd (hd 3 (primeCheck 3 (by decide) (by decide)) (by clear * - hq; omega))
      have hd5 := Nat.mod_eq_zero_of_dvd (hd 5 (primeCheck 5 (by decide) (by decide)) (by clear * - hq; omega))
      have hd7 := Nat.mod_eq_zero_of_dvd (hd 7 (primeCheck 7 (by decide) (by decide)) (by clear * - hq; omega))
      have cls : j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 := by clear * - hq hrq hjr hj; omega
      rcases cls with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact False.elim (reject (by decide) hd3 (by decide))
      · exact False.elim (reject (by decide) hd5 (by decide))
      · exact False.elim (reject (by decide) hd5 (by decide))
      · exact False.elim (reject (by decide) hd3 (by decide))
      · exact False.elim (reject (by decide) hres (by decide))
      · exact False.elim (reject (by decide) hres (by decide))
      · exact False.elim (reject (by decide) hd3 (by decide))
      · exact False.elim (reject (by decide) hd5 (by decide))
      · exact False.elim (reject (by decide) hd7 (by decide))
  obtain ⟨rfl,rfl⟩ := hsmall
  have hp2 : p=2 := by
    have h2p := primeCheck 2 (by decide) (by decide)
    have hsum : 2 ∣ p^(2^(k+1))+2 := by
      rw [he]
      exact Nat.dvd_mul_left_of_dvd h2 _
    have hdiv := h2p.dvd_of_dvd_pow (m:=p) (n:=2^(k+1))
      ((Nat.dvd_add_left (Nat.dvd_refl 2)).mp hsum)
    exact (primeOfPrimeDvd h2p hp hdiv).symm
  subst p
  have hrl : 3 ≤ r := by clear * - hjr; omega
  have hex := Nat.mul_le_mul_right (n+1) hrl
  cases k with
  | zero => clear * - he hex hn; simp at he; omega
  | succ t =>
    have hfour : (2^(2^(t+1+1)))%5=1 := by
      rw [Nat.pow_succ 2 (t+1),Nat.pow_succ 2 t,Nat.mul_assoc,Nat.mul_comm (2^t),
        Nat.pow_mul,Nat.pow_mod,show 2^(2*2)%5=1 by decide,Nat.one_pow]
    rw [←hs] at he
    clear * - he hfour hres
    omega

/- If n>1 is a zero of A228518, the smallest prime not dividing n+1 divides n. -/
set_option maxHeartbeats 1450000 in
theorem right_divides {n q : ℕ} (hn : 1 < n) (hpq : q.Prime) (hd : ¬q ∣ n+1)
    (hmin : ∀ d : ℕ, d.Prime → d < q → d ∣ n+1)
    (H : ∀ r : ℕ, 1 < r → ∃ x : ℕ, (∃ p k : ℕ, p.Prime ∧ x=p^(2^k)) ∧
      r*n < x ∧ x < r*(n+1)) : q ∣ n := by
  by_cases hbig : 11 < q
  · exact missing_divides_FD n q hbig hpq hd hmin H
  have htwo := hpq.two_le
  by_cases h2 : q=2
  · subst q; omega
  have hq : q=3 ∨ q=5 ∨ q=7 ∨ q=11 := by
    have hc : q=3 ∨ q=4 ∨ q=5 ∨ q=6 ∨ q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 := by omega
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | omega | exact False.elim ((by decide : ¬ Nat.Prime _) hpq)
  have hqn : q ≤ n := by
    obtain ⟨d,hpd,hdn⟩ := factor_exists n hn
    have hdl := Nat.le_of_dvd (by omega : 0 < n) hdn
    by_cases hs : d < q
    · have hd1 := (Nat.dvd_add_right hdn).mp (hmin d hpd hs)
      exact False.elim (hpd.ne_one (Nat.eq_one_of_dvd_one hd1))
    · omega
  have hc := (hpq.coprime_iff_not_dvd.mpr hd).symm
  obtain ⟨r,hrq,hinv⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc (by omega)
  have hrn : q ∣ r*(n+1)-1 := by
    rw [Nat.mul_comm r]
    have hm := Nat.mod_add_div ((n+1)*r) q
    rw [hinv] at hm
    exact ⟨((n+1)*r)/q,by omega⟩
  by_cases hr : 1 < r
  · obtain ⟨x,⟨p,k,hp,rfl⟩,hl,hu⟩ := H r hr
    let j := r*(n+1)-p^(2^k)
    have hb : r*(n+1)=r*n+r := by rw [Nat.mul_add,Nat.mul_one]
    have hj : 1 ≤ j := by unfold j;omega
    have hjr : j < r := by unfold j;omega
    have he : p^(2^k)+j=r*(n+1) := by unfold j;omega
    exfalso
    cases k with
    | zero =>
      simp only [Nat.pow_zero,Nat.pow_one] at he hl
      have hlr := Nat.mul_le_mul_right n (show 1 ≤ r by omega)
      rw [Nat.one_mul] at hlr
      by_cases hj1 : j=1
      · rw [←he,hj1,Nat.add_sub_cancel] at hrn
        have := primeOfPrimeDvd hpq hp hrn
        omega
      · obtain ⟨d,hpd,hdj⟩ := factor_exists j (by omega)
        have hdl := Nat.le_of_dvd hj hdj
        have hdiv := Nat.dvd_mul_left_of_dvd (hmin d hpd (by omega)) r
        rw [←he] at hdiv
        have := primeOfPrimeDvd hpd hp ((Nat.dvd_add_left hdj).mp hdiv)
        omega
    | succ k => exact only_two hq hn hr hrq hmin hrn hp hj hjr he
  · have hcases : r=0 ∨ r=1 := by omega
    rcases hcases with rfl|rfl
    · rw [Nat.mul_zero,Nat.zero_mod] at hinv;omega
    · rw [Nat.one_mul,Nat.add_sub_cancel] at hrn; exact hrn

end RightWindow

namespace LeftWindow

set_option maxHeartbeats 1450000 in
theorem divisor_three (z : ℕ) (hz : z % 4 = 3) :
    ∃ l : ℕ, l.Prime ∧ l ∣ z ∧ l % 4 = 3 := by
  induction z using Nat.strongRecOn with
  | ind z ih =>
    obtain ⟨l,hl,hd⟩ := Nat.exists_prime_and_dvd (show z ≠ 1 by omega)
    by_cases he : l % 4 = 3
    · exact ⟨l,hl,hd,he⟩
    obtain ⟨u,hu⟩ := hd
    have hmod : l % 4 * (u % 4) % 4 = 3 := by rw [← Nat.mul_mod, ← hu, hz]
    have aux : ∀ a b : Fin 4, a.val*b.val%4 = 3 → a.val ≠ 3 → b.val = 3 := by decide
    have hu3 := aux ⟨l%4, Nat.mod_lt _ (by decide)⟩ ⟨u%4, Nat.mod_lt _ (by decide)⟩ hmod he
    have hlt : u < z := by
      have := Nat.mul_le_mul_right u hl.two_le
      omega
    obtain ⟨p,hp,hpd,hp3⟩ := ih u hlt hu3
    exact ⟨p,hp,dvd_trans hpd (by rw [hu]; exact dvd_mul_left _ _),hp3⟩

set_option maxHeartbeats 1450000 in
theorem collapse {l : ℕ} [Fact l.Prime] (hl : l%4=3) (x : ZMod l) (k : ℕ)
    (h : x^(2^k) = 1) : x^2=1 := by
  induction k with
  | zero => simp only [pow_zero, pow_one] at h; rw [h, one_pow]
  | succ k ih =>
    rw [pow_succ, pow_mul, sq_eq_one_iff] at h
    rcases h with h|h
    · exact ih h
    · cases k with
      | zero => simp only [pow_zero, pow_one] at h; rw [h]; simp
      | succ v =>
        rw [pow_succ, pow_mul] at h
        exact False.elim (ZMod.mod_four_ne_three_of_sq_eq_neg_one h hl)

set_option maxHeartbeats 1450000 in
theorem shifted {n q r p k z a : ℕ}
    (hdiv : ∀ l : ℕ, Nat.Prime l → l < q → l ∣ n)
    (he : r*n + 1 = p^(2^k))
    (hz : z % 4 = 3) (hlt : z < q)
    (ha : a=3 ∨ a=9) (hs : p = 2*z+a ∨ p+a = 2*z) : False := by
  obtain ⟨l,hl,hld,h3⟩ := divisor_three z hz
  have : Fact l.Prime := ⟨hl⟩
  have hzn : (n : ZMod l) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 (hdiv l hl
      (lt_of_le_of_lt (Nat.le_of_dvd (by omega : 0 < z) hld) hlt))
  have hzz : (z : ZMod l) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hld
  have hsq : (p:ZMod l)^2=1 := by
    apply collapse h3 _ k
    have H := congrArg (fun t : ℕ => (t:ZMod l)) he.symm
    simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_one, hzn,
      mul_zero, zero_add] using H
  have hq : (a:ZMod l)^2 = 1 := by
    rcases hs with hs|hs
    · rw [hs, Nat.cast_add, Nat.cast_mul, hzz, mul_zero, zero_add] at hsq
      exact hsq
    · have H := congrArg (fun t : ℕ => (t:ZMod l)) hs
      simp only [Nat.cast_add, Nat.cast_mul, hzz, mul_zero] at H
      rw [eq_neg_of_add_eq_zero_left H, neg_sq] at hsq
      exact hsq
  have hv : l ∣ a^2-1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).1
    rw [Nat.cast_sub (by rcases ha with rfl|rfl <;> decide), Nat.cast_pow, Nat.cast_one,
      hq, sub_self]
  have h80 : l ∣ 80 := dvd_trans hv (by rcases ha with rfl|rfl <;> decide)
  rw [show 80 = 2^4*5 by decide, hl.dvd_mul] at h80
  rcases h80 with h|h
  · have := Nat.le_of_dvd (by decide : 0 < 2) (hl.dvd_of_dvd_pow h)
    omega
  · have := (Nat.prime_five.dvd_iff_eq hl.ne_one).mp h
    omega

set_option maxHeartbeats 1450000 in
theorem no_small_base {n q r p k : ℕ} (hq : 11 ≤ q)
    (hdiv : ∀ l : ℕ, Nat.Prime l → l < q → l ∣ n)
    (hpn : q ≤ p) (hbound : p + 9 < 2*q) (he : r*n + 1 = p^(2^k)) : False := by
  have hod : p%2=1 := by
    have hn := hdiv 2 Nat.prime_two (by omega)
    by_contra h
    have hd : 2 ∣ p := by omega
    have h1 : 2 ∣ r*n+1 := he.symm ▸ dvd_pow hd (by positivity : 2^k ≠ 0)
    have h2 : 2 ∣ r*n := dvd_mul_of_dvd_right hn _
    omega
  have ht : p%8=1 ∨ p%8=3 ∨ p%8=5 ∨ p%8=7 := by omega
  rcases ht with h|h|h|h
  · exact shifted (z:=(p-3)/2) (a:=3) hdiv he (by omega) (by omega) (.inl rfl) (.inl (by omega))
  · exact shifted (z:=(p+3)/2) (a:=3) hdiv he (by omega) (by omega) (.inl rfl) (.inr (by omega))
  · exact shifted (z:=(p+9)/2) (a:=9) hdiv he (by omega) (by omega) (.inr rfl) (.inr (by omega))
  · exact shifted (z:=(p-9)/2) (a:=9) hdiv he (by omega) (by omega) (.inr rfl) (.inl (by omega))

end LeftWindow

namespace Fermi

set_option maxHeartbeats 1450000 in
theorem factor_exists (j : Nat) (h : 2 ≤ j) :
    ∃ p : Nat, p.Prime ∧ p ∣ j := Nat.exists_prime_and_dvd (by omega)

/- A positive number whose prime divisors all equal p is a power of p. -/
set_option maxHeartbeats 1450000 in
theorem only_factor {p : Nat} (hp : p.Prime) (j : Nat) (hj : 0 < j)
    (h : ∀ l : Nat, l.Prime → l ∣ j → l=p) : ∃ i : Nat, j=p^i := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases hone : j=1
    · exact ⟨0, by rw [Nat.pow_zero, hone]⟩
    obtain ⟨l,hl,hd⟩ := factor_exists j (by omega)
    have he := h l hl hd
    subst l
    obtain ⟨v,hv⟩ := hd
    have hv0 : 0 < v := by
      by_cases h0 : v=0
      · rw [h0,Nat.mul_zero] at hv
        omega
      · omega
    have hlt : v < j := by
      have ht := Nat.mul_le_mul_right v hp.two_le
      omega
    obtain ⟨i,hi⟩ := ih v hlt hv0 (by
      intro r hr hrv
      exact h r hr (Nat.dvd_trans hrv (by rw [hv];exact Nat.dvd_mul_left _ _)))
    exact ⟨i+1, by rw [Nat.pow_succ, ←hi, Nat.mul_comm, hv]⟩

/- Split an earlier power p^i and a later Fermi-Dirac power of p. -/
set_option maxHeartbeats 1450000 in
theorem split_power {p : Nat} (hp : 2 ≤ p) (k i : Nat) (hip : 0 < i)
    (hlt : i < 2^k) :
    ∃ y u v : Nat, 2 ≤ y ∧ y ≤ p^i ∧ p^i = (y*y)^u*y ∧ p^(2^k) = (y*y)^v := by
  induction k generalizing p i with
  | zero => exact False.elim (by omega)
  | succ k ih =>
    have hx := Nat.mul_le_mul_left p hp
    by_cases hi : i%2=0
    · have hk : i/2 < 2^k := by rw [Nat.pow_succ] at hlt;omega
      have hi' : 0 < i/2 := by omega
      have hpow : p^i=(p^2)^(i/2) := by rw [←Nat.pow_mul, show 2*(i/2)=i by omega]
      have h2 : p^(2^(k+1))=(p^2)^(2^k) := by
        rw [←Nat.pow_mul,Nat.pow_succ 2 k,Nat.mul_comm]
      rw [hpow,h2]
      exact ih (p:=p^2) (by rw [Nat.pow_two];omega) (i/2) hi' hk
    · refine ⟨p, i/2, 2^k, hp, ?_, ?_, ?_⟩
      · have hz := Nat.pow_le_pow_right (by omega : 0 < p) (show 1 ≤ i by omega)
        rwa [Nat.pow_one] at hz
      · rw [←Nat.pow_two, ←Nat.pow_mul, ←Nat.pow_succ, show (2*(i/2)).succ=i by omega]
      · rw [←Nat.pow_two, ←Nat.pow_mul, Nat.pow_succ 2 k, Nat.mul_comm]

/- Obtain a divisor larger than two of both y+1 and the progression step. -/
set_option maxHeartbeats 1450000 in
theorem common_modulus {T q y : Nat} (hy : 2 ≤ y) (hs : y+1 < q)
    (h4 : 4 ∣ T) (hP : ∀ p : Nat, p.Prime → p < q → p ∣ T) :
    ∃ m : Nat, 2 < m ∧ m ∣ T ∧ m ∣ y+1 := by
  by_cases he : 4 ∣ y+1
  · exact ⟨4,by decide,h4,he⟩
  by_cases hh : 2 ∣ y+1
  · obtain ⟨u,hu⟩ := hh
    obtain ⟨p,hp,hd⟩ := factor_exists u (by omega)
    have hpl := Nat.le_of_dvd (by omega : 0 < u) hd
    have hpe : p≠2 := by
      intro h
      rw [h] at hd
      exact he (by omega)
    have hp2 := hp.two_le
    exact ⟨p, by omega, hP p hp (by omega), by rw [hu];exact Nat.dvd_mul_left_of_dvd hd 2⟩
  · obtain ⟨p,hp,hd⟩ := factor_exists (y+1) (by omega)
    have hpe : p≠2 := by intro e; rw [e] at hd;exact hh hd
    have hpl := Nat.le_of_dvd (by omega : 0 < y+1) hd
    have hp2 := hp.two_le
    exact ⟨p, by omega, hP p hp (by omega), hd⟩

set_option maxHeartbeats 1450000 in
theorem no_pair {T m y u v : Nat} (hm : 2 < m) (ht : m ∣ T) (hy : m ∣ y+1)
    (hh : T + (y*y)^u*y=(y*y)^v) : False := by
  have h1 : 1%m=1 := Nat.mod_eq_of_lt (by omega)
  have hs : (y*y)%m=1 := by
    have e : y*y+1*y=y*(y+1) := by rw [Nat.mul_add,Nat.mul_one,Nat.one_mul]
    have h2 : m ∣ y*y+y := by
      rw [Nat.one_mul] at e
      rw [e]
      exact Nat.dvd_mul_left_of_dvd hy y
    have h3 := Nat.dvd_sub h2 hy
    have h4 : 1 ≤ y*y := by
      have hk := Nat.le_of_dvd (by omega : 0 < y+1) hy
      have hm' := Nat.mul_le_mul_left y (show 1≤y by omega)
      rw [Nat.mul_one] at hm'
      omega
    have h5 : m ∣ y*y-1 := by rwa [show y*y+y-(y+1)=y*y-1 by omega] at h3
    calc
      _ = (y*y-1+1)%m := by rw [Nat.sub_add_cancel h4]
      _ = 1 := by rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd h5,Nat.zero_add,h1,h1]
  have hpow (k : Nat) : (y*y)^k % m=1 := by rw [Nat.pow_mod,hs,Nat.one_pow,h1]
  have hxy : y%m=1 := by
    have hmod := congrArg (fun z : Nat => z%m) hh
    change (T + (y*y)^u*y)%m=(y*y)^v%m at hmod
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd ht,Nat.zero_add,Nat.mod_mod,Nat.mul_mod,
      hpow,Nat.one_mul,Nat.mod_mod,hpow] at hmod
    exact hmod
  have hzero := Nat.mod_eq_zero_of_dvd hy
  rw [Nat.add_mod,hxy,h1,Nat.mod_eq_of_lt (by omega : 1+1 < m)] at hzero
  omega


set_option maxHeartbeats 1450000 in
theorem choose_r {n q : ℕ} (hq : q.Prime) (hd : ¬q ∣ n) (hd1 : ¬q ∣ n+1) :
    ∃ r : ℕ, 2 ≤ r ∧ r < q ∧ q ∣ r*n+1 := by
  have : Fact q.Prime := ⟨hq⟩
  let x := -(n:ZMod q)⁻¹
  have h0 : (n:ZMod q) ≠ 0 := fun hz => hd ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  have hr : q ∣ x.val*n+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_one,ZMod.natCast_zmod_val]
    unfold x
    rw [neg_mul,inv_mul_cancel₀ h0,neg_add_cancel]
  refine ⟨x.val,?_,x.val_lt,hr⟩
  by_contra hl
  have he : x.val=0 ∨ x.val=1 := by omega
  rcases he with he|he
  · rw [he,zero_mul,zero_add] at hr
    exact hq.ne_one (Nat.eq_one_of_dvd_one hr)
  · rw [he,one_mul] at hr
    exact hd1 hr


end Fermi

namespace LeftWindow

set_option maxHeartbeats 1450000 in
theorem divisor_two (z : ℕ) (hz : z % 3 = 2) :
    ∃ l : ℕ, l.Prime ∧ l ∣ z ∧ l % 3 = 2 := by
  induction z using Nat.strongRecOn with
  | ind z ih =>
    obtain ⟨l,hl,hd⟩ := Nat.exists_prime_and_dvd (show z ≠ 1 by omega)
    by_cases he : l % 3 = 2
    · exact ⟨l,hl,hd,he⟩
    obtain ⟨u,hu⟩ := hd
    have hmod : l % 3 * (u % 3) % 3 = 2 := by rw [← Nat.mul_mod, ← hu, hz]
    have aux : ∀ a b : Fin 3, a.val*b.val%3 = 2 → a.val ≠ 2 → b.val = 2 := by decide
    have hu2 := aux ⟨l%3, Nat.mod_lt _ (by decide)⟩ ⟨u%3, Nat.mod_lt _ (by decide)⟩ hmod he
    have hlt : u < z := by
      have := Nat.mul_le_mul_right u hl.two_le
      omega
    obtain ⟨p,hp,hpd,hp2⟩ := ih u hlt hu2
    exact ⟨p,hp,dvd_trans hpd (by rw [hu]; exact dvd_mul_left _ _),hp2⟩

set_option maxHeartbeats 1450000 in
theorem no_neg3 {l : ℕ} (hp : l.Prime) (hl : 3 < l) (h : l%3=2) (x : ZMod l)
    (hx : x^2 = -3) : False := by
  have : Fact l.Prime := ⟨hp⟩
  have hn (m : ℕ) (hm : 0 < m) (hlt : m < l) : (m:ZMod l) ≠ 0 := fun hd =>
    (Nat.not_le_of_gt hlt) (Nat.le_of_dvd hm ((ZMod.natCast_eq_zero_iff _ _).1 hd))
  have h2 : (2:ZMod l) ≠ 0 := by simpa using hn 2 (by decide) (by omega)
  let w := (x-1)/2
  have hw : w^2+w+1=0 := by
    unfold w
    field_simp
    linear_combination hx
  have hc : w^3=1 := by linear_combination (w-1)*hw
  have hs : w^(3*(l/3)+2)=w := (congrArg (fun b : ℕ => w^b) (show 3*(l/3)+2 = l by omega)).trans (ZMod.pow_card w)
  rw [pow_add, pow_mul, hc, one_pow, one_mul] at hs
  have he : w = 1 := by
    calc
      w = w^3 := by rw [pow_succ, hs, ← pow_two, hs]
      _ = 1 := hc
  rw [he] at hw
  have ht : (3:ZMod l) ≠ 0 := by simpa using hn 3 (by decide) (by omega)
  exact ht (by linear_combination hw)

set_option maxHeartbeats 1450000 in
theorem special {n q r y u v : ℕ}
    (hmin : ∀ d : ℕ, d.Prime → d < q → d ∣ n)
    (hy : y < q) (h4 : y%4=3) (h3 : y%3=1)
    (he : r*n+(y*y)^u*y=(y*y)^v) : False := by
  let z := (y+3)/2
  obtain ⟨l,hl,hd,hl3⟩ := divisor_two z (by unfold z;omega)
  have hlt : l < q := by
    have hc := Nat.le_of_dvd (show 0 < z by unfold z;omega) hd
    unfold z at hc
    omega
  have hbig : 3 < l := by
    by_contra h
    have : l=2 := by omega
    rw [this] at hd
    unfold z at hd
    omega
  have : Fact l.Prime := ⟨hl⟩
  have hw : (y:ZMod l) = -3 := by
    have h0 := (ZMod.natCast_eq_zero_iff (y+3) l).2
      (show l ∣ y+3 by rw [show y+3=z*2 by unfold z;omega]; exact dvd_mul_of_dvd_left hd _)
    rw [Nat.cast_add,Nat.cast_ofNat] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hn : (n:ZMod l) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (hmin l hl hlt)
  have hh := congrArg (fun t : ℕ => (t:ZMod l)) he
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,hn,mul_zero,zero_add,←pow_two] at hh
  have hne : (y:ZMod l) ≠ 0 := by
    rw [hw,neg_ne_zero]
    intro h
    have hd3 : l ∣ 3 := (ZMod.natCast_eq_zero_iff _ _).1 (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0 < 3) hd3
    omega
  apply no_neg3 hl hbig hl3 (((y:ZMod l)^v)/((y:ZMod l)^u))
  rw [div_pow, ← pow_mul, ← pow_mul, Nat.mul_comm v 2, Nat.mul_comm u 2,
      pow_mul, pow_mul, ← hh, mul_div_cancel_left₀ _ (pow_ne_zero _ (pow_ne_zero _ hne)), hw]

set_option maxHeartbeats 1450000 in
theorem three_case (i : ℕ) : 3^i%20 = 1 ∨ 3^i%20=3 ∨ 3^i%20=9 ∨ 3^i%20=7 := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [pow_succ,Nat.mul_mod]
    rcases ih with a|a|a|a <;> rw [a] <;> decide

open Fermi
set_option maxHeartbeats 1450000 in
theorem interior {r n q j p k : ℕ} (hp : p.Prime)
    (hq : r ≤ q) (hq7 : 7 ≤ q) (hr : 0 < r) (hn : 0 < n)
    (hmin : ∀ d : ℕ, d.Prime → d < q → d ∣ n) (hj : 1 < j) (hrj : j < r)
    (he : r*n+j = p^(2^k)) : False := by
  have ho : ∀ d : ℕ, d.Prime → d ∣ j → d=p := by
    intro d hd hdj
    have hdl := Nat.le_of_dvd (by omega : 0 < j) hdj
    have hdn := hmin d hd (by omega)
    have hdp := hd.dvd_of_dvd_pow (m:=p) (n:=2^k)
      (by rw [←he]; exact Nat.dvd_add (Nat.dvd_mul_left_of_dvd hdn _) hdj)
    exact (hp.eq_one_or_self_of_dvd d hdp).resolve_left hd.ne_one
  obtain ⟨i,hi⟩ := only_factor hp j (by omega) ho
  have hip : 0 < i := by
    by_cases hh : i=0
    · rw [hh,Nat.pow_zero] at hi;omega
    · omega
  have hlt : i < 2^k := by
    have ht := Nat.mul_pos hr hn
    exact (Nat.pow_lt_pow_iff_right hp.two_le).mp (by omega)
  obtain ⟨y,u,v,hy0,hy1,hu,hv⟩ := split_power hp.two_le k i hip hlt
  have he' : r*n+(y*y)^u*y = (y*y)^v := by rw [←hu,←hv,←hi,he]
  have only : ∀ d : ℕ, d.Prime → d ∣ (y+1) → d=2 := by
    intro d hd hd1
    by_contra h2
    have hd0 := hd.two_le
    have hdn : d ∣ r*n := by
      by_cases h : d < q
      · exact dvd_mul_of_dvd_right (hmin d hd h) _
      have := Nat.le_of_dvd (by omega : 0 < y+1) hd1
      rw [show d=r by omega]
      exact dvd_mul_right _ _
    exact no_pair (by omega : 2 < d) hdn hd1 he'
  obtain ⟨e,he2⟩ := only_factor Nat.prime_two (y+1) (by omega) only
  have h4 : y%4=3 := by
    have el : 2 ≤ e := by
      by_contra h
      interval_cases e <;> norm_num at he2 <;> omega
    have hd := pow_dvd_pow (2:ℕ) el
    change 4 ∣ 2^e at hd
    omega
  by_cases h3 : y%3=1
  · exact special hmin (by omega) h4 h3 he'
  have h30 : 3 ∣ y := by
    have hn3 : ¬3 ∣ y+1 := fun hd => by have := only 3 Nat.prime_three hd; omega
    omega
  have h3j : 3 ∣ j := by
    rw [hi,hu]; exact dvd_mul_of_dvd_right h30 _
  have hp3 := ho 3 Nat.prime_three h3j
  subst p
  have hj4 : j%4=3 := by
    have hy4 : y*y%4=1 := by rw [Nat.mul_mod,h4]
    rw [hi,hu,Nat.mul_mod,Nat.pow_mod,hy4,one_pow,h4]
    decide
  have hn5 := Nat.dvd_mul_left_of_dvd (hmin 5 Nat.prime_five (by omega)) r
  have H := three_case i
  have H2 := three_case (2^k)
  have heven : 3^(2^k)%4=1 := by
    cases k with
    | zero => simp at hlt;omega
    | succ k =>
      rw [pow_succ 2 k,Nat.mul_comm,pow_mul,Nat.pow_mod,show 3^2%4=1 by decide,one_pow]
      decide
  omega

set_option maxHeartbeats 1450000 in
theorem left_only {n q r j p k : ℕ} (hp : p.Prime) (hn : 0 < n)
    (hq : 11 ≤ q) (hr : r ≤ q)
    (hmin : ∀ d : ℕ, d.Prime → d < q → d ∣ n) (hj : 0 < j) (hrj : j < r)
    (he : r*n+j = p^(2^k)) : j=1 ∧ 2*q ≤ p+9 := by
  have hj1 : j=1 := by
    by_contra h
    exact interior hp hr (by omega) (by omega) hn hmin (by omega) hrj he
  refine ⟨hj1,?_⟩
  subst j
  have hl : q ≤ p := by
    by_contra h
    have hd := dvd_mul_of_dvd_right (hmin p hp (by omega)) r
    have h1 : p ∣ r*n+1 := he.symm ▸ dvd_pow (dvd_refl p) (by positivity : 2^k ≠ 0)
    exact hp.ne_one (Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right hd).mpr h1))
  exact le_of_not_gt fun h => no_small_base hq hmin hl h he

set_option maxHeartbeats 1450000 in
theorem left_divides {n q : ℕ} (hn : 0 < n)
    (hq : 11 ≤ q) (hpq : q.Prime) (hd : ¬q ∣ n)
    (hmin : ∀ d : ℕ, d.Prime → d < q → d ∣ n)
    (H : ∀ r : ℕ, 1 < r → ∃ x : ℕ, (∃ p k : ℕ, p.Prime ∧ x=p^(2^k)) ∧
      r*n < x ∧ x < r*(n+1)) : q ∣ n+1 := by
  by_contra h
  obtain ⟨r,hr,hrq,hrn⟩ := Fermi.choose_r hpq hd h
  obtain ⟨x,⟨p,k,hp,hx⟩,hl,hu⟩ := H r hr
  rw [Nat.mul_add, Nat.mul_one] at hu
  obtain ⟨hj,hpbig⟩ := left_only (j:=x-r*n) (k:=k) hp hn hq hrq.le hmin
    (by omega) (by omega) (by omega)
  have hqp := hpq.dvd_of_dvd_pow (m:=p) (n:=2^k)
    (by rw [←hx,show x=r*n+1 by omega]; exact hrn)
  have := (hp.dvd_iff_eq hpq.ne_one).mp hqp
  omega

end LeftWindow

namespace SquareWindow

set_option maxHeartbeats 1450000 in
theorem forced {n q r : ℕ} (hn : 0 < n) (hq : 11 ≤ q)
    (hm : ∀ p : ℕ, p.Prime → p < q → p ∣ n) (hr : 1 < r) (hrq : r ≤ q)
    (H : (∀ r : ℕ, 1 < r → ∃ y : ℕ, (∃ p k : ℕ, p.Prime ∧ y=p^(2^k)) ∧ r*n < y ∧ y < r*(n+1))) :
    ∃ p k : ℕ, p.Prime ∧ q ≤ p ∧ r*n+1 = p^(2^k) := by
  obtain ⟨x,⟨p,k,hp,hx⟩,h1,h2⟩ := H r hr
  rw [Nat.mul_add,Nat.mul_one] at h2
  obtain ⟨hj,hbig⟩ := LeftWindow.left_only (j:=x-r*n) (k:=k)
    hp hn hq hrq hm (by omega) (by omega) (by omega)
  exact ⟨p,k,hp,by omega,by omega⟩

set_option maxHeartbeats 1450000 in
theorem share {p e u v c : ℕ} (hp : p.Prime) (hc : 0 < c) (hu : c < u)
    (he : u*v=c*p^e) : p ∣ u := by
  by_contra h
  have hd : p^e ∣ u*v := by rw [he];exact dvd_mul_left _ _
  have hv := ((hp.coprime_iff_not_dvd.mpr h).pow_left e).dvd_of_dvd_mul_left hd
  obtain ⟨z,rfl⟩ := hv
  rw [Nat.mul_comm (p^e) z, ← Nat.mul_assoc] at he
  have eq := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hp.pos : 0 < p^e) he
  have := Nat.le_of_dvd hc (show u ∣ c from ⟨z,eq.symm⟩)
  omega

/- If the first position is a prime power of large base, a rational
    difference of squares produces a contradiction. -/
set_option maxHeartbeats 1450000 in
theorem obstruction {n s r a b D x p e : ℕ}
    (hs : s ≤ n) (ha : a ≤ s) (hb : 0 < b) (hab : b < a)
    (hD : a^2 = D+b^2) (hscale : r*D = s*a^2)
    (hsq : s*n+1=x^2) (hp : p.Prime) (hpb : 2*b < p) (he : r*n+1 = p^e) : False := by
  have hx : s < x := by
    by_contra! h
    have := Nat.mul_le_mul h (le_trans h hs)
    nlinarith
  have hd : 0 < D := by nlinarith
  have h1 : D+b < a*x := by nlinarith
  have fac : (a*x-b)*(a*x+b)=D*p^e := by
    rw [←he, Nat.mul_comm D, Nat.add_mul, one_mul, Nat.mul_right_comm r n D,
      hscale]
    have h : a*x-b+b=a*x := by omega
    nlinarith [congrArg (fun t => a^2*t) hsq,congrArg (fun t => t*(a*x+b)) h]
  have h2 := share hp hd (show D < a*x-b by omega) fac
  have h3 := share hp hd (show D < a*x+b by omega) ((Nat.mul_comm _ _).trans fac)
  have h4 := Nat.dvd_sub h3 h2
  rw [show a*x+b-(a*x-b)=2*b by omega] at h4
  exact (Nat.not_dvd_of_pos_of_lt (by omega) hpb) h4

set_option maxHeartbeats 1450000 in
theorem transfer {n q s r a b D x : ℕ}
    (hq : 11≤q) (hm : ∀ p : ℕ, p.Prime → p < q → p ∣ n)
    (hs : s ≤ n) (hr : 1 < r) (hrq : r ≤ q)
    (ha : a ≤ s) (hb : 0 < b) (hab : b < a) (hbq : 2*b < q)
    (hD : a^2 = D+b^2) (hscale : r*D = s*a^2) (hsq : s*n+1=x^2)
    (H : (∀ r : ℕ, 1 < r → ∃ y : ℕ, (∃ p k : ℕ, p.Prime ∧ y=p^(2^k)) ∧ r*n < y ∧ y < r*(n+1))) : False := by
  obtain ⟨p,k,hp,hp1,he⟩ := forced (by omega) hq hm hr hrq H
  exact obstruction hs ha hb hab hD hscale hsq hp (by omega) he

end SquareWindow

namespace SquareWindow

set_option maxHeartbeats 1450000 in
theorem short {n q s x : ℕ} (hn : 0 < n) (hq : 11≤q)
    (hm : ∀ p : ℕ, p.Prime → p < q → p ∣ n)
    (hs : 2 ≤ s) (hr : (s+1)^2 ≤ 4*q)
    (hsq : s*n+1=x^2) (H : (∀ r : ℕ, 1 < r → ∃ y : ℕ, (∃ p k : ℕ, p.Prime ∧ y=p^(2^k)) ∧ r*n < y ∧ y < r*(n+1))) : s=2 ∨ s=4 := by
  have hsq' : s < q := by nlinarith
  have hsn : s ≤ n := by
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show n+1 ≠ 1 by omega)
    have hpn := Nat.le_of_dvd (show 0 < n+1 by omega) hd
    by_contra! hh
    have hd' := hm p hp (by omega)
    exact hp.ne_one (Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right hd').mpr hd))
  by_contra! he
  rcases he with ⟨h2,h4⟩
  by_cases h : s%2=1
  · obtain ⟨t,ht⟩ : ∃ t : ℕ, s=2*t+1 := ⟨s/2,by omega⟩
    subst s
    have ht : 1 ≤ t := by omega
    exact transfer (r:=(t+1)^2) (a:=t+1) (b:=t) (D:=2*t+1)
      hq hm hsn (by nlinarith) (by nlinarith) (by omega) (by omega) (by omega)
      (by omega) (by ring) (by ring) hsq H
  by_cases h' : s%4=2
  · obtain ⟨t,ht⟩ : ∃ t : ℕ, s=4*t+2 := ⟨s/4,by omega⟩
    subst s
    have ht : 1 ≤ t := by omega
    exact transfer (r:=2*(t+1)^2) (a:=t+1) (b:=t) (D:=2*t+1)
      hq hm hsn (by nlinarith) (by nlinarith) (by omega) (by omega) (by omega)
      (by omega) (by ring) (by ring) hsq H
  obtain ⟨t,ht⟩ : ∃ t : ℕ, s=4*t+4 := ⟨s/4-1,by omega⟩
  subst s
  have ht : 1 ≤ t := by omega
  exact transfer (r:=(t+2)^2) (a:=t+2) (b:=t) (D:=4*t+4)
    hq hm hsn (by nlinarith) (by nlinarith) (by omega) (by omega) (by omega)
    (by omega) (by ring) (by ring) hsq H

set_option maxHeartbeats 1450000 in
theorem short_prime {n q s : ℕ} (hn : 0 < n) (hq : 11≤q)
    (hm : ∀ p : ℕ, p.Prime → p < q → p ∣ n)
    (hs : 2 ≤ s) (hr : (s+1)^2 ≤ 4*q)
    (h2 : s ≠ 2) (h4 : s ≠ 4) (H : (∀ r : ℕ, 1 < r → ∃ y : ℕ, (∃ p k : ℕ, p.Prime ∧ y=p^(2^k)) ∧ r*n < y ∧ y < r*(n+1))) : (s*n+1).Prime := by
  have hle : s ≤ q := by nlinarith
  obtain ⟨p,k,hp,_,he⟩ := forced hn hq hm hs hle H
  cases k with
  | zero => rw [he,pow_zero,pow_one];exact hp
  | succ k =>
    rw [pow_succ 2 k, pow_mul] at he
    exact False.elim ((short hn hq hm hs hr he H).elim h2 h4)
end SquareWindow

/- Elementary tests on the fifth and sixth intervals. -/
set_option maxHeartbeats 1450000 in
theorem noDvd {a b : ℕ} (hp : b.Prime) (ha : 1 < a) (hb : a < b) : ¬ a ∣ b := by
  intro hd
  rcases hp.eq_one_or_self_of_dvd a hd with h|h <;> omega

set_option maxHeartbeats 1450000 in
theorem baseDvd {p k a y : ℕ} (hp : p.Prime) (ha : a.Prime)
    (he : y=p^(2^k)) (hd : a ∣ y) : p=a := by
  rw [he] at hd
  exact (RightWindow.primeOfPrimeDvd ha hp (ha.dvd_of_dvd_pow hd)).symm

set_option maxHeartbeats 1450000 in
theorem notEven {y : ℕ} (hy : 2 < y) (hd : 2 ∣ y) (hp : y.Prime) : False :=
  noDvd hp (by decide) hy hd

set_option maxHeartbeats 1450000 in
theorem ordinary {y : ℕ} (h : (∃ p k : ℕ, p.Prime ∧ y=p^(2^k)))
    (h0 : y%3=2 ∨ y%4=3 ∨ y%5=2 ∨ y%5=3) : y.Prime := by
  obtain ⟨p,k,hp,rfl⟩ := h
  cases k with
  | zero => simpa using hp
  | succ t =>
    rw [pow_succ 2 t,pow_mul] at h0
    have h3 := RightWindow.square_mod (d:=3) (by decide) (fun x => x=0 ∨ x=1) (by decide) (p^(2^t))
    have h4 := RightWindow.square_mod (d:=4) (by decide) (fun x => x=0 ∨ x=1) (by decide) (p^(2^t))
    have h5 := RightWindow.square_mod (d:=5) (by decide) (fun x => x=0 ∨ x=1 ∨ x=4) (by decide) (p^(2^t))
    omega

set_option maxHeartbeats 1450000 in
theorem evenFD {y : ℕ} (h : (∃ p k : ℕ, p.Prime ∧ y=p^(2^k))) (hy : 16 < y) (hd : 2 ∣ y) :
    ∃ t : ℕ, y=2^(2^(t+2)) ∧ y%5=1 := by
  obtain ⟨p,k,hp,h⟩ := h
  have := baseDvd hp Nat.prime_two h hd
  subst p
  rcases k with _|(_|t)
  · simp at h; omega
  · norm_num at h; omega
  refine ⟨t,h,?_⟩
  rw [h,Nat.pow_succ 2 (t+1),Nat.pow_succ 2 t,Nat.mul_assoc,Nat.mul_comm (2^t),
    Nat.pow_mul,Nat.pow_mod,show 2^(2*2)%5=1 by decide,Nat.one_pow]
set_option maxHeartbeats 1450000 in
theorem cyc5_49 (t : ℕ) :
    5^(2^(t+1))%49=25 ∨
    5^(2^(t+1))%49=37 ∨
    5^(2^(t+1))%49=46 ∨
    5^(2^(t+1))%49=9 ∨
    5^(2^(t+1))%49=32 ∨
    5^(2^(t+1))%49=44 := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show t+1+1=t+1+1 by omega, Nat.pow_succ 2 (t+1), Nat.pow_mul, Nat.pow_mod]
    rcases ih with h|h|h|h|h|h <;> rw [h] <;> decide

set_option maxHeartbeats 1450000 in
theorem cyc5_77 (t : ℕ) :
    5^(2^(t+1))%77=25 ∨
    5^(2^(t+1))%77=9 ∨
    5^(2^(t+1))%77=4 ∨
    5^(2^(t+1))%77=16 := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show t+1+1=t+1+1 by omega, Nat.pow_succ 2 (t+1), Nat.pow_mul, Nat.pow_mod]
    rcases ih with h|h|h|h <;> rw [h] <;> decide

set_option maxHeartbeats 1450000 in
theorem cyc7_715 (t : ℕ) :
    7^(2^(t+2))%715=256 ∨
    7^(2^(t+2))%715=471 ∨
    7^(2^(t+2))%715=191 ∨
    7^(2^(t+2))%715=16 := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show t+1+2=t+2+1 by omega, Nat.pow_succ 2 (t+2), Nat.pow_mul, Nat.pow_mod]
    rcases ih with h|h|h|h <;> rw [h] <;> decide

set_option maxHeartbeats 1450000 in
theorem cyc2_1925 (t : ℕ) :
    2^(2^(t+2))%1925=16 ∨
    2^(2^(t+2))%1925=256 ∨
    2^(2^(t+2))%1925=86 ∨
    2^(2^(t+2))%1925=1621 := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show t+1+2=t+2+1 by omega, Nat.pow_succ 2 (t+2), Nat.pow_mul, Nat.pow_mod]
    rcases ih with h|h|h|h <;> rw [h] <;> decide

set_option maxHeartbeats 1450000 in
theorem cyc7_9 (t : ℕ) :
    7^(2^(t+0))%9=7 ∨
    7^(2^(t+0))%9=4 := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show t+1+0=t+0+1 by omega, Nat.pow_succ 2 (t+0), Nat.pow_mul, Nat.pow_mod]
    rcases ih with h|h <;> rw [h] <;> decide

set_option maxHeartbeats 1450000 in
theorem leftFive {n : ℕ} (hn : 12 < n) (he : n%2=0) (H : (∀ r : ℕ, 1 < r → ∃ y : ℕ, (∃ p k : ℕ, p.Prime ∧ y=p^(2^k)) ∧ r*n < y ∧ y < r*(n+1))) :
    (∃ p k : ℕ, p.Prime ∧ 5*n+1=p^(2^k)) ∨ (5*n+3).Prime := by
  obtain ⟨y,hy,hl,hu⟩ := H 5 (by decide)
  have cl : y=5*n+1 ∨ y=5*n+2 ∨ y=5*n+3 ∨ y=5*n+4 := by omega
  rcases cl with rfl|rfl|rfl|rfl
  · exact .inl hy
  · exact False.elim (notEven (by omega) (by omega) (ordinary hy (by omega)))
  · exact .inr (ordinary hy (by omega))
  · obtain ⟨t,_,hs⟩ := evenFD hy (by omega) (by omega)
    omega

set_option maxHeartbeats 1450000 in
theorem oddFive {n : ℕ} (hn : 12 < n) (he : n%2=1) (h2 : (2*n+1).Prime)
    (h4 : (4*n+1).Prime) (H : (∀ r : ℕ, 1 < r → ∃ y : ℕ, (∃ p k : ℕ, p.Prime ∧ y=p^(2^k)) ∧ r*n < y ∧ y < r*(n+1))) : (5*n+2).Prime ∨ (∃ p k : ℕ, p.Prime ∧ 5*n+4=p^(2^k)) := by
  obtain ⟨y,hy,hl,hu⟩ := H 5 (by decide)
  have cl : y=5*n+1 ∨ y=5*n+2 ∨ y=5*n+3 ∨ y=5*n+4 := by omega
  rcases cl with rfl|rfl|rfl|rfl
  · obtain ⟨t,ht,_⟩ := evenFD hy (by omega) (by omega)
    have r := cyc2_1925 t
    rw [←ht] at r
    have d1 := noDvd (a:=7) h2 (by decide) (by omega)
    have d2 := noDvd (a:=5) h4 (by decide) (by omega)
    have d3 := noDvd (a:=5) h2 (by decide) (by omega)
    have d4 := noDvd (a:=11) h2 (by decide) (by omega)
    clear * - r d1 d2 d3 d4
    omega
  · exact .inl (ordinary hy (by omega))
  · exact False.elim (notEven (by omega) (by omega) (ordinary hy (by omega)))
  · exact .inr hy

set_option maxHeartbeats 1450000 in
theorem sixth {n : ℕ} (hn : 12 < n) (h2 : (2*n+1).Prime) (H : (∀ r : ℕ, 1 < r → ∃ y : ℕ, (∃ p k : ℕ, p.Prime ∧ y=p^(2^k)) ∧ r*n < y ∧ y < r*(n+1))) :
    (∃ p k : ℕ, p.Prime ∧ 6*n+1=p^(2^k)) ∨ (6*n+5).Prime := by
  obtain ⟨y,hy,hl,hu⟩ := H 6 (by decide)
  have cl : y=6*n+1 ∨ y=6*n+2 ∨ y=6*n+3 ∨ y=6*n+4 ∨ y=6*n+5 := by omega
  rcases cl with rfl|rfl|rfl|rfl|rfl
  · exact .inl hy
  · exact False.elim (notEven (by omega) (by omega) (ordinary hy (by omega)))
  · obtain ⟨p,k,hp,h⟩ := hy
    have a := baseDvd hp Nat.prime_three h (by omega)
    have b := baseDvd hp h2 h (by exact ⟨3,by ring⟩)
    omega
  · obtain ⟨t,_,hs⟩ := evenFD hy (by omega) (by omega)
    exact False.elim (noDvd (a:=5) h2 (by decide) (by omega) (by omega))
  · exact .inr (ordinary hy (by omega))

set_option maxHeartbeats 1450000 in
theorem leastMissing {m : ℕ} (hm : 0 < m) (hd : 6 ∣ m) :
    ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ ¬ q ∣ m ∧ (∀ p : ℕ, p.Prime → p < q → p ∣ m) := by
  have ex : ∃ p : ℕ, p.Prime ∧ ¬p ∣ m := by
    obtain ⟨p,hp,h⟩ := Nat.exists_prime_and_dvd (show m+1≠1 by omega)
    exact ⟨p,hp,fun he => hp.ne_one (Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_right he).mpr h))⟩
  classical
  let q := Nat.find ex
  have s : q.Prime ∧ ¬q ∣ m := Nat.find_spec ex
  refine ⟨q,s.1,?_,s.2,?_⟩
  · obtain ⟨hp,h⟩ := s
    have ht := hp.two_le
    by_contra hh
    have hs : q=2 ∨ q=3 ∨ q=4 := by omega
    rcases hs with hs|hs|hs
    · rw [hs] at h; omega
    · rw [hs] at h; omega
    · rw [hs] at hp; exact (by decide : ¬Nat.Prime 4) hp
  · intro d hp hl
    by_contra h
    exact Nat.find_min ex hl ⟨hp,h⟩

set_option maxHeartbeats 1450000 in
theorem qsmall {q : ℕ} (hp : q.Prime) (h : 5≤q) (hb : q < 11) : q=5 ∨ q=7 := by
  interval_cases q <;> first | omega | (exfalso; revert hp; decide)

set_option maxHeartbeats 1450000 in
theorem beginLeft {n r : ℕ} (hr : 2≤r) (hu : r≤4)
    (h2 : (2*n+1).Prime) (h3 : (3*n+1).Prime) (h4 : (4*n+1).Prime) :
    (r*n+1).Prime := by
  interval_cases r <;> assumption

set_option maxHeartbeats 1450000 in
theorem leftAll {n q : ℕ} (hn : 12 < n) (hd : 6 ∣ n)
    (hq : 5≤q) (hp : q.Prime) (hm : ∀ p : ℕ, p.Prime → p < q → p ∣ n)
    (h2 : (2*n+1).Prime) (h3 : (3*n+1).Prime) (h4 : (4*n+1).Prime)
    (H : (∀ r : ℕ, 1 < r → ∃ y : ℕ, (∃ p k : ℕ, p.Prime ∧ y=p^(2^k)) ∧ r*n < y ∧ y < r*(n+1))) (r : ℕ) (hr : 2≤r) (hu : r≤q) : (∃ p k : ℕ, p.Prime ∧ r*n+1=p^(2^k)) := by
  by_cases hl : r≤4
  · exact ⟨_,0,beginLeft hr hl h2 h3 h4,by simp⟩
  by_cases hb : 7≤q
  · obtain ⟨y,⟨p,k,hp',hy⟩,lo,hi⟩ := H r hr
    rw [Nat.mul_add,Nat.mul_one] at hi
    have hj : y-r*n=1 := by
      by_contra hh
      exact LeftWindow.interior (j:=y-r*n) (k:=k) hp' hu hb (by omega) (by omega) hm
        (by omega) (by omega) (by omega)
    exact ⟨p,k,hp',by omega⟩
  have he : r=5 := by have := qsmall hp hq (by omega); omega
  subst r
  rcases leftFive hn (by omega) H with h|h
  · exact h
  · exact False.elim (noDvd (a:=3) h (by decide) (by omega) (by omega))

set_option maxHeartbeats 1450000 in
theorem avoidSeven {n : ℕ} (hn : 12 < n) (hd : 6 ∣ n)
    (h2 : (2*n+1).Prime) (h3 : (3*n+1).Prime) (h4 : (4*n+1).Prime)
    (r : ℕ) (hr : 5≤r) (hu : r < 7) (hf : (∃ p k : ℕ, p.Prime ∧ r*n+1=p^(2^k))) : ¬ 7 ∣ r*n+1 := by
  intro d
  obtain ⟨p,k,hp,h⟩ := hf
  have := baseDvd hp (by decide : Nat.Prime 7) h d
  subst p
  interval_cases r
  · rcases k with _|(_|t)
    · simp at h; omega
    · norm_num at h; omega
    have v := cyc7_715 t
    rw [←h] at v
    have d1 := noDvd (a:=11) h2 (by decide) (by omega)
    have d2 := noDvd (a:=11) h3 (by decide) (by omega)
    have d3 := noDvd (a:=13) h4 (by decide) (by omega)
    clear * - v d1 d2 d3
    omega
  · have v := cyc7_9 k
    rw [Nat.add_zero,←h] at v
    omega

set_option maxHeartbeats 1450000 in
theorem leftDiv {n q : ℕ} (hn : 12 < n) (hd : 6 ∣ n)
    (hq : 5≤q) (hp : q.Prime) (d : ¬q ∣ n) (hm : ∀ p : ℕ, p.Prime → p < q → p ∣ n)
    (h2 : (2*n+1).Prime) (h3 : (3*n+1).Prime) (h4 : (4*n+1).Prime)
    (H : (∀ r : ℕ, 1 < r → ∃ y : ℕ, (∃ p k : ℕ, p.Prime ∧ y=p^(2^k)) ∧ r*n < y ∧ y < r*(n+1))) : q ∣ n+1 := by
  by_cases hb : 11≤q
  · exact LeftWindow.left_divides (by omega) hb hp d hm H
  by_contra hh
  obtain ⟨r,hr,hu,hdiv⟩ := Fermi.choose_r hp d hh
  by_cases hl : r≤4
  · have x := Nat.mul_le_mul_right n hr
    exact noDvd (beginLeft hr hl h2 h3 h4) (by omega) (by omega) hdiv
  have eq : q=7 := by have := qsmall hp hq (by omega); omega
  subst q
  exact avoidSeven hn hd h2 h3 h4 r (by omega) hu (leftAll hn hd hq hp hm h2 h3 h4 H r hr hu.le) hdiv

set_option maxHeartbeats 1450000 in
theorem leftPrimes {n q : ℕ} (hn : 12 < n) (hq : 5≤q) (hp : q.Prime)
    (hm : ∀ p : ℕ, p.Prime → p < q → p ∣ n)
    (h2 : (2*n+1).Prime) (h3 : (3*n+1).Prime) (h4 : (4*n+1).Prime)
    (H : (∀ r : ℕ, 1 < r → ∃ y : ℕ, (∃ p k : ℕ, p.Prime ∧ y=p^(2^k)) ∧ r*n < y ∧ y < r*(n+1))) (r : ℕ) (hr : 2≤r) (h : (r+1)^2≤4*q) : (r*n+1).Prime := by
  by_cases hl : r≤4
  · exact beginLeft hr hl h2 h3 h4
  have hb : 11≤q := by
    by_contra he
    have := qsmall hp hq (by omega)
    nlinarith [show q≤7 by omega]
  exact SquareWindow.short_prime (by omega) hb hm hr h (by omega) (by omega) H

/- The only exceptional offset left by square tests at small q is 5. -/
set_option maxHeartbeats 1450000 in
theorem rightFive {n q r t : ℕ}
    (hq : q=5 ∨ q=7 ∨ q=11) (hm : ∀ p : ℕ, p.Prime → p < q → p ∣ n+1)
    (hd : q ∣ n) (hr : 5 < r) (hu : r≤q)
    (he : 5^(2^(t+1))+5 = r*(n+1)) : False := by
  have hn := hm 2 Nat.prime_two (by omega)
  have hh : 5^(2^(t+1))%4=1 := by
    rw [Nat.pow_mod, show 5%4=1 by decide, one_pow]
    decide
  rcases hq with rfl|rfl|rfl
  · omega
  · have hs : r=6 ∨ r=7 := by omega
    have v := cyc5_49 t
    rcases hs with rfl|rfl <;> omega
  · have h7 := hm 7 (by decide) (by decide)
    have h7' := Nat.dvd_mul_left_of_dvd h7 r
    have h11 := Nat.dvd_mul_left_of_dvd hd r
    have v := cyc5_77 t
    rw [Nat.mul_add,Nat.mul_one] at he h7'
    have ht : r=10 := by
      clear * - hr hu he v h7' h11
      omega
    subst r
    omega

set_option maxHeartbeats 1450000 in
theorem rightSquare {n q r j p t : ℕ}
    (hq : q=5 ∨ q=7 ∨ q=11) (hm : ∀ a : ℕ, a.Prime → a < q → a ∣ n+1)
    (hd : q ∣ n) (hr : 5≤r) (hu : r≤q) (hj : 0 < j) (hl : j < r)
    (hp : p.Prime) (he : p^(2^(t+1))+j = r*(n+1)) : False := by
  let x := p^(2^t)
  have hs : x^2+j = r*(n+1) := by
    unfold x
    rw [pow_succ 2 t,pow_mul] at he
    exact he
  have h2 := Nat.dvd_mul_left_of_dvd (hm 2 Nat.prime_two (by omega)) r
  have h3 := Nat.dvd_mul_left_of_dvd (hm 3 Nat.prime_three (by omega)) r
  have h5 : 5 ∣ r*(n+1) := by
    by_cases hh : 5 < q
    · exact Nat.dvd_mul_left_of_dvd (hm 5 (by decide) hh) _
    · rw [show r=5 by omega]; exact dvd_mul_right _ _
  have hj' : j=5 ∨ j=6 := by
    have d3 := Nat.mod_eq_zero_of_dvd (show 3 ∣ x^2+j from hs.symm ▸ h3)
    have d5 := Nat.mod_eq_zero_of_dvd (show 5 ∣ x^2+j from hs.symm ▸ h5)
    have cl : j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 := by omega
    rcases cl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact False.elim (RightWindow.reject (by decide) d3 (by decide))
    · exact False.elim (RightWindow.reject (by decide) d5 (by decide))
    · exact False.elim (RightWindow.reject (by decide) d5 (by decide))
    · exact False.elim (RightWindow.reject (by decide) d3 (by decide))
    · exact .inl rfl
    · exact .inr rfl
    · exact False.elim (RightWindow.reject (by decide) d3 (by decide))
    · exact False.elim (RightWindow.reject (by decide) d5 (by decide))
    · have h7 := Nat.dvd_mul_left_of_dvd (hm 7 (by decide) (by omega)) r
      have d7 := Nat.mod_eq_zero_of_dvd (show 7 ∣ x^2+9 from hs.symm ▸ h7)
      exact False.elim (RightWindow.reject (by decide) d7 (by decide))
    · exact False.elim (RightWindow.reject (by decide) d3 (by decide))
  rcases hj' with rfl|rfl
  · have h := baseDvd (k:=t+1) hp (by decide : Nat.Prime 5) rfl (by omega)
    subst p
    exact rightFive hq hm hd hl hu he
  · have d := baseDvd (k:=t+1) hp Nat.prime_two rfl (by omega)
    have d' := baseDvd (k:=t+1) hp Nat.prime_three rfl (by omega)
    omega

set_option maxHeartbeats 1450000 in
theorem rightAll {n q : ℕ} (hn : 12 < n) (hq : 5≤q) (hp : q.Prime)
    (hm : ∀ p : ℕ, p.Prime → p < q → p ∣ n+1) (hd : q ∣ n)
    (h2 : (2*n+1).Prime) (h3 : (3*n+2).Prime) (h4 : (4*n+3).Prime)
    (H : (∀ r : ℕ, 1 < r → ∃ y : ℕ, (∃ p k : ℕ, p.Prime ∧ y=p^(2^k)) ∧ r*n < y ∧ y < r*(n+1))) (r : ℕ) (hr : 2≤r) (hu : r≤q) : (r*(n+1)-1).Prime := by
  by_cases hb : 11 < q
  · exact RightWindow.right_prime_FD n q r hb hu hm (H r hr)
  by_cases ht : r≤4
  · interval_cases r
    · rwa [show 2*(n+1)-1=2*n+1 by omega]
    · rwa [show 3*(n+1)-1=3*n+2 by omega]
    · rwa [show 4*(n+1)-1=4*n+3 by omega]
  have hs : q=5 ∨ q=7 ∨ q=11 := by
    by_cases h : q=11
    · exact .inr (.inr h)
    rcases qsmall hp hq (by omega) with h|h <;> omega
  obtain ⟨y,⟨p,k,hp',rfl⟩,lo,hi⟩ := H r hr
  let j := r*(n+1)-p^(2^k)
  have he : p^(2^k)+j=r*(n+1) := by unfold j; omega
  have hj : 0 < j := by omega
  have hl : j < r := by rw [Nat.mul_add,Nat.mul_one] at he; omega
  cases k with
  | succ t => exact False.elim (rightSquare hs hm hd (by omega) hu hj hl hp' he)
  | zero =>
    simp only [pow_zero,pow_one] at he lo
    have h1 : j=1 := by
      by_contra hh
      obtain ⟨a,ha,had⟩ := RightWindow.factor_exists j (by omega)
      have hdv := Nat.dvd_mul_left_of_dvd (hm a ha (by have := Nat.le_of_dvd hj had; omega)) r
      rw [←he] at hdv
      have heq := RightWindow.primeOfPrimeDvd ha hp' ((Nat.dvd_add_left had).mp hdv)
      have := Nat.le_of_dvd hj had
      have hrn := Nat.mul_le_mul_left r (show 1≤n by omega)
      rw [Nat.mul_one] at hrn
      omega
    rw [←he,h1,Nat.add_sub_cancel]
    exact hp'

/- Aligned at the left endpoint. Every multiplier through q is forced,
   and the initial segment gives ordinary primes. -/
def H1 : Prop := ∀ n q : ℕ, 12 < n → 6 ∣ n → n≠24 →
    q.Prime → 5≤q → ¬ q ∣ n → (∀ p : ℕ, p.Prime → p < q → p ∣ n) → q ∣ n+1 →
    (2*n+1).Prime → (3*n+1).Prime → (4*n+1).Prime →
    (∀ r : ℕ, 2≤r → r≤q → (∃ p k : ℕ, p.Prime ∧ r*n+1=p^(2^k))) →
    (∀ r : ℕ, 2≤r → (r+1)^2≤4*q → (r*n+1).Prime) → ∃ r : ℕ, 1 < r ∧ ∀ y : ℕ, (∃ p k : ℕ, p.Prime ∧ y=p^(2^k)) → ¬ (r*n < y ∧ y < r*(n+1))

/- Aligned at the right endpoint. The whole progression consists of primes. -/
def H2 : Prop := ∀ n q : ℕ, 12 < n → n%6=5 →
    q.Prime → 5≤q → ¬ q ∣ n+1 → (∀ p : ℕ, p.Prime → p < q → p ∣ n+1) → q ∣ n →
    (∀ r : ℕ, 2≤r → r≤q → (r*(n+1)-1).Prime) → ∃ r : ℕ, 1 < r ∧ ∀ y : ℕ, (∃ p k : ℕ, p.Prime ∧ y=p^(2^k)) → ¬ (r*n < y ∧ y < r*(n+1))

/- Mixed cases. Only two offsets remain at five and two at six. -/
def H3 : Prop := ∀ n : ℕ, 12 < n → n%6=2 → n≠14 → n≠56 →
    (2*n+1).Prime → (3*n+1).Prime → (4*n+3).Prime →
    ((5*n+1).Prime ∨ (5*n+3).Prime) →
    ((∃ p k : ℕ, p.Prime ∧ 6*n+1=p^(2^k)) ∨ (6*n+5).Prime) → ∃ r : ℕ, 1 < r ∧ ∀ y : ℕ, (∃ p k : ℕ, p.Prime ∧ y=p^(2^k)) → ¬ (r*n < y ∧ y < r*(n+1))

def H4 : Prop := ∀ n : ℕ, 12 < n → n%6=3 →
    (2*n+1).Prime → (3*n+2).Prime → (4*n+1).Prime →
    ((5*n+2).Prime ∨ (∃ p k : ℕ, p.Prime ∧ 5*n+4=p^(2^k))) →
    ((6*n+1).Prime ∨ (6*n+5).Prime) → ∃ r : ℕ, 1 < r ∧ ∀ y : ℕ, (∃ p k : ℕ, p.Prime ∧ y=p^(2^k)) → ¬ (r*n < y ∧ y < r*(n+1))

set_option maxHeartbeats 1450000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a228518_R1_H2_R1.H2 := by
  intro A B C D n hn he hmod h2 h3 h4
  have hw : 12 < n := by
    by_contra h
    have hl : n≤12 := by omega
    interval_cases n <;> first | (exfalso; apply he; decide) | omega | (revert h3; decide)
  have ne24 : n≠24 := by intro h; subst n; exact he (by decide)
  have ne14 : n≠14 := by intro h; subst n; exact he (by decide)
  have ne56 : n≠56 := by intro h; subst n; exact he (by decide)
  by_contra hgap
  have H : (∀ r : ℕ, 1 < r → ∃ y : ℕ, (∃ p k : ℕ, p.Prime ∧ y=p^(2^k)) ∧ r*n < y ∧ y < r*(n+1)) := by
    intro r hr
    by_contra hx
    exact hgap ⟨r,hr,fun y hy ht => hx ⟨y,hy,ht⟩⟩
  apply hgap
  have cl : n%6=0 ∨ n%6=5 ∨ n%6=2 ∨ n%6=3 := by omega
  rcases cl with hc|hc|hc|hc
  · rw [if_pos (by omega : n%2=0)] at h3
    rw [if_pos (by omega : n%3=0)] at h4
    have hd : 6 ∣ n := by omega
    obtain ⟨q,hp,hq,d,hm⟩ := leastMissing hn hd
    exact A n q hw hd ne24 hp hq d hm (leftDiv hw hd hq hp d hm h2 h3 h4 H) h2 h3 h4
      (leftAll hw hd hq hp hm h2 h3 h4 H) (leftPrimes hw hq hp hm h2 h3 h4 H)
  · rw [if_neg (by omega : n%2≠0)] at h3
    rw [if_neg (by omega : n%3≠0)] at h4
    obtain ⟨q,hp,hq,d,hm⟩ := leastMissing (m:=n+1) (by omega) (by omega)
    have hd := RightWindow.right_divides (by omega : 1 < n) hp d hm H
    exact B n q hw hc hp hq d hm hd (rightAll hw hq hp hm hd h2 h3 h4 H)
  · rw [if_pos (by omega : n%2=0)] at h3
    rw [if_neg (by omega : n%3≠0)] at h4
    apply C n hw hc ne14 ne56 h2 h3 h4 _ (sixth hw h2 H)
    rcases leftFive hw (by omega) H with h|h
    · exact .inl (ordinary h (by omega))
    · exact .inr h
  · rw [if_neg (by omega : n%2≠0)] at h3
    rw [if_pos (by omega : n%3=0)] at h4
    apply D n hw hc h2 h3 h4 (oddFive hw (by omega) h2 h4 H)
    rcases sixth hw h2 H with h|h
    · exact .inl (ordinary h (by omega))
    · exact .inr h

end OMA.R_oeis_a228518_R1_H2_R1_H2_R1
