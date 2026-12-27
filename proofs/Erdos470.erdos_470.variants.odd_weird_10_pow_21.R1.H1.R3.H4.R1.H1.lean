import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R3_H4_R1

-- For primitive abundant multiples of 315, no search through large divisors is needed.
-- Extend the interval compressed in the parent reduction, one prime at a time.
-- Fang (2022), arXiv:2207.12906, gives computational context for the root bound.
open Finset
open OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R3_H4_R1

namespace Prefix315
-- The divisor sum bounds limit gaps between successive prime factors.

abbrev total (s : Finset ℕ) := ∑ d ∈ s, d
abbrev full (a : ℕ) := total a.divisors
abbrev part (a : ℕ) := total a.properDivisors

lemma eqn (a : ℕ) : full a = part a + a :=
  Nat.sum_divisors_eq_sum_properDivisors_add_self

lemma submul (x y : ℕ) : full (x*y) ≤ full x * full y := by
  let f : ℕ × ℕ → ℕ := fun z => z.1 * z.2
  have h : (x*y).divisors ⊆ (x.divisors ×ˢ y.divisors).image f := by
    intro z hz
    obtain ⟨hd, hn⟩ := Nat.mem_divisors.mp hz
    obtain ⟨a,b,ha,hb,he⟩ := Nat.dvd_mul.mp hd
    refine mem_image.mpr ⟨(a,b), mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨ha,?_⟩,
      Nat.mem_divisors.mpr ⟨hb,?_⟩⟩, he⟩
    · exact left_ne_zero_of_mul hn
    · exact right_ne_zero_of_mul hn
  refine le_trans (sum_le_sum_of_subset (f := fun k => k) h) ?_
  have aux (s : Finset (ℕ × ℕ)) : total (s.image f) ≤ ∑ z ∈ s, f z := by
    induction s using Finset.induction_on with
    | empty => simp [total]
    | @insert z s hz ih =>
      rw [image_insert, sum_insert hz]
      by_cases he : f z ∈ s.image f
      · rw [insert_eq_of_mem he]
        omega
      · unfold total
        rw [sum_insert he]
        exact Nat.add_le_add_left ih _
  refine (aux _).trans ?_
  simp only [full, total, sum_product, f, sum_mul, mul_sum]
  exact le_of_eq sum_comm

lemma thin (k q v : ℕ) (hk : k ≤ 3) (hq : 107 ≤ q) (hv : 0 < v)
    (hl : ∀ p : ℕ, p.Prime → p ∣ v → q ≤ p) (hs : v < q^(k+1)) :
    4*q * full v ≤ (4*q+5*k) * v := by
  induction k generalizing v with
  | zero =>
    have e : v = 1 := by
      by_contra ne
      have t := hl _ (Nat.minFac_prime ne) (Nat.minFac_dvd v)
      have u := Nat.le_of_dvd hv (Nat.minFac_dvd v)
      rw [pow_one] at hs
      omega
    simp [e, full, total]
  | succ k ih =>
    by_cases h : v = 1
    · simp [h, full, total]
    obtain ⟨p,hp,w,rfl⟩ := Nat.exists_prime_and_dvd h
    have t := hl p hp (dvd_mul_right p w)
    have w0 := Nat.pos_of_mul_pos_left hv
    have ws : w < q^(k+1) := by
      by_contra! ge
      rw [pow_succ, mul_comm] at hs
      exact (not_le_of_gt hs) (Nat.mul_le_mul ge t)
    have co := ih w (by omega) w0 (fun r hr hd => hl r hr (dvd_mul_of_dvd_right hd _)) ws
    have ep : full p = p + 1 := hp.sum_divisors
    have b := submul p w
    rw [ep] at b
    have e : (p+1)*(4*q+5*k) ≤ (4*q+5*(k+1))*p := by nlinarith
    calc
      _ ≤ 4*q * ((p+1) * full w) := Nat.mul_le_mul_left _ b
      _ = (p+1)*(4*q * full w) := by ring
      _ ≤ (p+1)*((4*q+5*k) * w) := Nat.mul_le_mul_left _ co
      _ = ((p+1)*(4*q+5*k))*w := by ring
      _ ≤ (4*q+5*(k+1))*p*w := Nat.mul_le_mul_right _ e
      _ = _ := by ring

lemma co315 {m : ℕ} (hm : 107 ≤ m.minFac) : Nat.Coprime 315 m := by
  apply Nat.coprime_of_dvd
  intro k hk hkd hkm
  have h1 := Nat.minFac_le_of_dvd hk.two_le hkm
  have h2 : k ∣ 3 * 3 * 5 * 7 := hkd
  rcases hk.dvd_mul.mp h2 with h|h
  · rcases hk.dvd_mul.mp h with h|h
    · have := Nat.le_of_dvd (by decide : 0 < 3*3) h
      omega
    · have := Nat.le_of_dvd (by decide : 0 < 5) h
      omega
  · have := Nat.le_of_dvd (by decide : 0 < 7) h
    omega

lemma s315 {m : ℕ} (hm : Nat.Coprime 315 m) : full (315*m) = 624*full m := by
  have h₀ : full 315 = 624 := by decide +kernel
  exact hm.sum_divisors_mul.trans (congrArg (· * full m) h₀)

lemma ample {u : ℕ} (hc : Nat.Coprime 315 u) : 309*u ≤ part (315*u) := by
  have := s315 hc
  rw [eqn, eqn] at this
  omega

lemma closeGap {A v q k : ℕ} (hq : 107 ≤ q) (hv : 0 < v)
    (ab : (A*v).Abundant) (hl : ∀ p : ℕ, p.Prime → p ∣ v → q ≤ p)
    (hs : v < q^(k+1)) (hk : k ≤ 3) :
    (4*q) * (2*A) < full A * (4*q + 5*k) := by
  have h1 : 2*(A*v) < full (A*v) := by
    rw [eqn]
    change A*v < part (A*v) at ab
    omega
  have lt := Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le h1 (submul A v)) (by omega : 0 < 4*q)
  have le := Nat.mul_le_mul_left (full A) (thin k q v hk hq hv hl hs)
  apply Nat.lt_of_mul_lt_mul_right (a:=v)
  calc
    _ = 4*q*(2*(A*v)) := by ring
    _ < _ := lt
    _ = full A * (4*q*full v) := by ring
    _ ≤ _ := le
    _ = _ := by ring

lemma nextBound {u v q : ℕ} (hu : 107 ≤ u) (hc : Nat.Coprime 315 u)
    (he : ∀ p : ℕ, p.Prime → p ∣ u → 107 ≤ p)
    (hv : 0 < v) (hl : ∀ p : ℕ, p.Prime → p ∣ v → q ≤ p)
    (hb : (315*u)*v < 10^21) (ab : ((315*u)*v).Abundant)
    (defi : (315*u).Deficient) : q ≤ 304*u := by
  by_contra! bad
  change part (315*u) < 315*u at defi
  have sig := s315 hc
  have hq : 107 ≤ q := by omega
  by_cases uBig : 11449 ≤ u
  · have hs : v < q^(2+1) := by
      by_contra! no
      have key : 10^21 ≤ (315*u)*v :=
        le_trans (by decide : 10^21 ≤ 3000000 * 3000000^(2+1))
          (Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (show 3000000 ≤ q by omega) _).trans no))
      omega
    have g := closeGap hq hv ab hl hs (by decide)
    have d : full (315*u)+6 ≤ 2*(315*u) := by
      have := eqn (315*u)
      omega
    have z := Nat.mul_le_mul_left (4*q) d
    nlinarith
  have pu : u.Prime := by
    obtain ⟨p,hp,w,x⟩ := Nat.exists_prime_and_dvd (show u ≠ 1 by omega)
    have pa := he p hp ⟨w,x⟩
    by_cases h : w = 1
    · rwa [x,h,mul_one]
    obtain ⟨r,hr,hrd⟩ := Nat.exists_prime_and_dvd h
    have wg := he r hr (x.symm ▸ dvd_mul_of_dvd_right hrd p)
    have wo : 0 < w := Nat.pos_of_mul_pos_left (x ▸ (show 0 < u by omega) : 0 < p*w)
    have ke := Nat.mul_le_mul pa (wg.trans (Nat.le_of_dvd wo hrd))
    omega
  have hs : v < q^(3+1) := by
    by_contra! no
    have key : 10^21 ≤ (315*u)*v :=
      le_trans (by decide : 10^21 ≤ 30000 * 30000^(3+1))
        (Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (show 30000 ≤ q by omega) _).trans no))
    omega
  have g := closeGap hq hv ab hl hs (by decide)
  have ep : full u = u + 1 := pu.sum_divisors
  have d : full (315*u)+18 ≤ 2*(315*u) := by omega
  have z := Nat.mul_le_mul_left (4*q) d
  nlinarith

-- A new prime-power layer grows the attainable interval, including when the prime repeats.
def Gap (b : ℕ) : Prop := ∀ S : Finset ℕ, ¬ b.properDivisors ⊆ S →
  ∃ x ∈ b.properDivisors, x ∉ S ∧ x ≤ total S + 2

def Grows (a b : ℕ) : Prop :=
  a.properDivisors ⊆ b.properDivisors ∧
    ∀ S : Finset ℕ, a.properDivisors ⊆ S → ¬ b.properDivisors ⊆ S →
      ∃ x ∈ b.properDivisors, x ∉ S ∧ x + 5 ≤ total S

lemma monoSum {S T : Finset ℕ} (h : S ⊆ T) : total S ≤ total T := sum_le_sum_of_subset h

lemma gap315 : Gap 315 := by
  intro S h
  by_cases h1 : 1 ∈ S
  · have hu : 1 ≤ total S := by
      have a := monoSum (singleton_subset_iff.mpr h1)
      simpa [total] using a
    by_cases lo : total S = 1
    · refine ⟨3, Nat.mem_properDivisors.mpr (by decide), ?_, by omega⟩
      intro h3
      have a : 3 ≤ total S := by simpa [total] using monoSum (singleton_subset_iff.mpr h3)
      omega
    by_cases hi : total S ≤ 305
    · obtain ⟨T, ht, _, e⟩ := cover315 (S := (315 : ℕ).properDivisors) (Subset.refl _)
        (total S + 1) (by omega) (by omega)
      have n : ¬ T ⊆ S := by
        intro u
        have le := monoSum u
        change total T = _ at e
        omega
      obtain ⟨x, hx, nx⟩ := not_subset.mp n
      refine ⟨x, ht hx, nx, ?_⟩
      have le : x ≤ total T := by simpa [total] using monoSum (singleton_subset_iff.mpr hx)
      change total T = _ at e
      omega
    obtain ⟨x,hx,nx⟩ := not_subset.mp h
    have cap : ∀ x ∈ (315 : ℕ).properDivisors, x ≤ 105 := by decide +kernel
    exact ⟨x,hx,nx,(cap x hx).trans (by omega)⟩
  exact ⟨1,Nat.mem_properDivisors.mpr (by decide),h1,by omega⟩

lemma Grows.refl (a : ℕ) : Grows a a := ⟨Subset.refl _,fun _ h e => False.elim (e h)⟩

lemma Grows.trans {a b c : ℕ} (h : Grows a b) (g : Grows b c) : Grows a c := by
  refine ⟨Subset.trans h.1 g.1, ?_⟩
  intro S hs hn
  by_cases t : b.properDivisors ⊆ S
  · exact g.2 _ t hn
  obtain ⟨x,hx,nx,l⟩ := h.2 _ hs t
  exact ⟨x,g.1 hx,nx,l⟩

lemma Grows.gap {a b : ℕ} (h : Grows a b) (ha : Gap a) : Gap b := by
  intro S hn
  by_cases t : a.properDivisors ⊆ S
  · obtain ⟨x,hx,nx,l⟩ := h.2 _ t hn
    exact ⟨x,hx,nx,by omega⟩
  obtain ⟨x,hx,nx,l⟩ := ha _ t
  exact ⟨x,h.1 hx,nx,l⟩

lemma scaled {c : ℕ} {S T : Finset ℕ} (cp : 0 < c)
    (hs : ∀ d ∈ T, c*d ∈ S) (a : Finset ℕ) (ha : a ⊆ S)
    (dis : ∀ d ∈ T, c*d ∉ a) :
    total a + c * total T ≤ total S := by
  have union : a ∪ (T.image (c * ·)) ⊆ S := union_subset ha (by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    exact hs d hd)
  have adj : Disjoint a (T.image (c * ·)) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hy
    exact dis d hd hx
  have h := monoSum union
  unfold total at *
  rw [sum_union adj, sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left cp he)] at h
  rwa [mul_sum]

lemma layer {b q k : ℕ} (hb : 1 < b) (hq : q.Prime) (hc : q.Coprime b)
    (hg : Gap b) (bl : b ≤ 2 * part b) (lower : 309 * b * q^k ≤ 315 * part (b*q^k))
    (bound : 315 * q ≤ 304 * b) (b315 : 315 ≤ b) :
    Grows (b*q^k) (b*q^(k+1)) := by
  let A := b*q^k
  let c := q^(k+1)
  have q0 := hq.pos
  have A0 : 0 < A := by unfold A; positivity
  have c0 : 0 < c := by unfold c; positivity
  have mul : b*q^(k+1) = A*q := by rw [pow_succ, ← mul_assoc]
  have old : A ∈ (b*q^(k+1)).properDivisors :=
    Nat.mem_properDivisors.mpr (mul.symm ▸
      ⟨dvd_mul_right _ _, by nlinarith [hq.one_lt]⟩ : A ∣ b*q^(k+1) ∧ A < b*q^(k+1))
  refine ⟨nested (Nat.mem_properDivisors.mp old).1 (by positivity), ?_⟩
  intro S hs hn
  change A.properDivisors ⊆ S at hs
  have new (d : ℕ) (hd : d ∈ b.properDivisors) : c*d ∈ (b*q^(k+1)).properDivisors := by
    obtain ⟨h1,h2⟩ := Nat.mem_properDivisors.mp hd
    rw [mul_comm b]
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_left _ h1, Nat.mul_lt_mul_of_pos_left h2 c0⟩
  have notdvd (d : ℕ) : ¬ c*d ∣ A := by
    intro h
    have t : q^k*q ∣ q^k*b := by
      rw [← pow_succ,mul_comm _ b]
      exact (dvd_mul_right c d).trans h
    exact hq.coprime_iff_not_dvd.mp hc (Nat.dvd_of_mul_dvd_mul_left (by positivity) t)
  have B : 315*c ≤ 304*A := by
    unfold A c
    rw [pow_succ', ← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul_right _ bound
  change 309 * b * q^k ≤ 315 * part A at lower
  rw [mul_assoc] at lower
  change 309*A ≤ 315*part A at lower
  have big : 315 ≤ A := b315.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have cap : c+5 ≤ part A := by omega
  have cap2 : 2*c+5 ≤ part A + A := by omega
  have A_le : part A ≤ total S := monoSum hs
  let T := b.properDivisors.filter (fun d => c*d ∈ S)
  have sel (d : ℕ) (hd : d ∈ T) : c*d ∈ S := (mem_filter.mp hd).2
  have dis (d : ℕ) (_ : d ∈ T) : c*d ∉ A.properDivisors :=
    fun hd => notdvd d (Nat.mem_properDivisors.mp hd).1
  have basic : part A + c*total T ≤ total S := scaled c0 sel _ hs dis
  have one : 1 ∈ b.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd _,hb⟩
  by_cases small : c ∉ S
  · exact ⟨c,by simpa using new 1 one,small,cap.trans A_le⟩
  by_cases aa : A ∉ S ∧ A+5 ≤ total S
  · exact ⟨A,old,aa⟩
  have base : 2*c+5+c*total T ≤ total S := by
    by_cases x : A ∈ S
    · have add : insert A A.properDivisors ⊆ S := insert_subset_iff.mpr ⟨x,hs⟩
      have disc (d : ℕ) (h : d ∈ T) : c*d ∉ insert A A.properDivisors := by
        intro h'
        rcases mem_insert.mp h' with he|he
        · exact notdvd d (dvd_of_eq he)
        exact dis d h he
      have h := scaled c0 sel _ add disc
      have miss : A ∉ A.properDivisors := fun ha => (Nat.mem_properDivisors.mp ha).2.false
      have eq : total (insert A A.properDivisors) = A+part A := sum_insert miss
      rw [eq] at h
      omega
    have t1 : 1 ∈ T := mem_filter.mpr ⟨one, by simpa using not_not.mp small⟩
    have ts : 1 ≤ total T := by simpa [total] using monoSum (singleton_subset_iff.mpr t1)
    have ct := Nat.mul_le_mul_left c ts
    have sub : ¬ A+5 ≤ total S := fun l => aa ⟨x,l⟩
    omega
  have missing : ¬ b.properDivisors ⊆ T := by
    intro cover
    have A_in : A ∈ S := by
      by_contra no
      have h : part b ≤ total T := monoSum cover
      have b2 : b ≤ 2 * total T := by omega
      have m2 : A ≤ c*total T := by
        have u := Nat.mul_le_mul_left (q^k) b2
        have w := Nat.mul_le_mul_right (q^k * total T) hq.two_le
        unfold c A
        rw [pow_succ',mul_comm b]
        nlinarith
      exact aa ⟨no,by omega⟩
    apply hn
    intro x hx
    obtain ⟨⟨z,e⟩,lt⟩ := Nat.mem_properDivisors.mp hx
    by_cases dv : q ∣ z
    · obtain ⟨w,rfl⟩ := dv
      rw [mul,mul_comm q w,← mul_assoc] at e
      have ez := Nat.eq_of_mul_eq_mul_right hq.pos e
      have xd : x ∣ A := ⟨w,ez⟩
      rcases (Nat.le_of_dvd A0 xd).eq_or_lt with eq|le
      · rwa [eq]
      exact hs (Nat.mem_properDivisors.mpr ⟨xd,le⟩)
    have hz : z ∣ b := (hq.coprime_iff_not_dvd.mpr dv).symm.pow_right (k+1)
      |>.dvd_of_dvd_mul_right (show z ∣ b*q^(k+1) from ⟨x,e.trans (mul_comm x z)⟩)
    obtain ⟨d,ed⟩ := hz
    have zp : 0 < z := Nat.pos_of_dvd_of_pos (show z ∣ b from ⟨d,ed⟩) (by omega)
    have xd : x = c*d := by
      apply Nat.eq_of_mul_eq_mul_right zp
      rw [← e,ed]
      unfold c
      ring
    rw [xd] at lt ⊢
    rw [mul_comm b] at lt
    exact sel d (cover (Nat.mem_properDivisors.mpr
      ⟨⟨z,ed.trans (mul_comm z d)⟩,Nat.lt_of_mul_lt_mul_left lt⟩))
  obtain ⟨d,hd,dm,le⟩ := hg _ missing
  refine ⟨c*d,new d hd,fun h => dm (mem_filter.mpr ⟨hd,h⟩),?_⟩
  have z := Nat.mul_le_mul_left c le
  rw [mul_add,mul_two] at z
  omega

-- Process prime factors in increasing order. The latest layer retains its prime-free base.

lemma byPrime {u q : ℕ} (k : ℕ) (hu : 1 ≤ u) (hq : q.Prime)
    (hc : q.Coprime (315*u)) (gb : Gap (315*u))
    (cp : Nat.Coprime 315 (u * q^k)) (qb : q ≤ 304*u) :
    Grows (315*u*q^k) (315*u*q^(k+1)) := by
  have al := ample (cp.of_dvd_right (dvd_mul_right _ _))
  refine layer (by omega) hq hc gb (by omega) ?_ (by omega) (by omega)
  rw [mul_assoc 315 u]
  have al' := Nat.mul_le_mul_left 315 (ample cp)
  convert al' using 1
  ring

lemma bounded {m : ℕ} (lo : 107 ≤ m.minFac)
    {u : ℕ} (ud : u ∣ m) (p : ℕ) (hp : p.Prime) (hd : p ∣ u) :
    107 ≤ p := lo.trans (Nat.minFac_le_of_dvd hp.two_le (hd.trans ud))

lemma advance {m a : ℕ} (lo : 107 ≤ m.minFac) (m1 : 1 < m)
    (bound : 315*m < 10^21) (ab : (315*m).Abundant)
    (defi : ∀ d ∈ (315*m).properDivisors, d.Deficient)
    (v u q k : ℕ) (eq : m = u*q^k*v)
    (u1 : 1 ≤ u) (big : 107 ≤ u*q^k)
    (hq : q.Prime) (q0 : 107 ≤ q) (qb : q ≤ 304*u)
    (hc : q.Coprime (315*u))
    (maxp : ∀ r : ℕ, r.Prime → r ∣ 315*u*q^k → r ≤ q)
    (minp : ∀ r : ℕ, r.Prime → r ∣ v → q ≤ r)
    (gb : Gap (315*u)) (ga : Gap (315*u*q^k)) (prev : Grows a (315*u*q^k)) :
    Grows a (315*m) := by
  induction v using Nat.strong_induction_on generalizing u q k with
  | h v ih =>
    by_cases endv : v = 1
    · rw [eq, endv,mul_one,← mul_assoc]
      exact prev
    have pos : 0 < v := Nat.pos_of_mul_pos_left (show 0 < u*q^k*v by omega)
    let r := v.minFac
    have rp : r.Prime := Nat.minFac_prime endv
    have rd : r ∣ v := Nat.minFac_dvd _
    have rq := minp r rp rd
    obtain ⟨w,ew⟩ := rd
    have w0 : 0 < w := Nat.pos_of_mul_pos_left (show 0 < r*w by omega)
    have wv : w < v := by rw [ew]; nlinarith [rp.one_lt]
    have wm (z : ℕ) (zp : z.Prime) (zd : z ∣ w) : r ≤ z :=
      Nat.minFac_le_of_dvd zp.two_le (ew.symm ▸ dvd_mul_of_dvd_right zd r)
    have ud : u*q^k ∣ m := ⟨v,eq⟩
    have cop := (co315 lo).of_dvd_right ud
    have widen (z : ℕ) (zp : z.Prime) (zd : z ∣ 315*u*q^k*r) : z ≤ r := by
      rcases zp.dvd_mul.mp zd with t|t
      · exact (maxp z zp t).trans rq
      exact Nat.le_of_dvd rp.pos t
    rcases rq.eq_or_lt with rq'|rq'
    · subst q
      have p := byPrime k u1 hq hc gb cop qb
      refine ih w wv u r (k+1) ?_ u1 ?_ rp q0 qb hc ?_ wm gb (p.gap ga) (prev.trans p)
      · rw [eq,ew,pow_succ]
        ring
      · rw [pow_succ, ← mul_assoc]
        exact big.trans (Nat.le_mul_of_pos_right _ rp.pos)
      · rw [pow_succ, ← mul_assoc]
        exact widen
    let b := u*q^k
    have rco : r.Coprime (315*b) := by
      apply rp.coprime_iff_not_dvd.mpr
      intro h
      rw [show 315*b = 315*u*q^k by unfold b;ring] at h
      exact (not_le_of_gt rq') (maxp r rp h)
    have fullN : 315*b*v = 315*m := by rw [eq]; unfold b; ring
    have bdef : (315*b).Deficient := by
      refine defi _ (Nat.mem_properDivisors.mpr ⟨⟨v,fullN.symm⟩,?_⟩)
      rw [← fullN]
      have b0 : 0 < 315*b := by unfold b;positivity
      nlinarith
    have rb : r ≤ 304*b := nextBound big cop (bounded lo ud) pos
      (fun z zp zd => Nat.minFac_le_of_dvd zp.two_le zd)
      (show 315*b*v < 10^21 by rwa [fullN]) (by rwa [fullN]) bdef
    have h1 : Grows (315*b) (315*b*r) := by
      have gt : Gap (315*b) := by unfold b;rw [← mul_assoc]; exact ga
      have g := byPrime (u:=b) 0 (by unfold b;omega) rp rco gt (by simpa using cop) rb
      simpa using g
    have g : Gap (315*b) := by unfold b;rw [← mul_assoc]; exact ga
    have pg : Grows a (315*b) := by unfold b;rw [← mul_assoc]; exact prev
    refine ih w wv b r 1 ?_ (by unfold b;omega) ?_ rp (by omega) rb rco ?_ wm g ?_ ?_
    · rw [eq,ew,pow_one];unfold b;ring
    · rw [pow_one]; exact big.trans (Nat.le_mul_of_pos_right _ rp.pos)
    · rw [pow_one];unfold b;rw [← mul_assoc 315 u]; exact widen
    · rw [pow_one];exact h1.gap g
    · rw [pow_one];exact pg.trans h1

lemma ordered (m : ℕ) (hm : 1 < m) (bound : 315*m < 10^21)
    (ab : (315*m).Abundant) (defi : ∀ d ∈ (315*m).properDivisors, d.Deficient)
    (lo : 107 ≤ m.minFac) (hi : m.minFac ≤ 304) :
    Grows (315*m.minFac) (315*m) := by
  let p := m.minFac
  have pp : p.Prime := Nat.minFac_prime (show m ≠ 1 by omega)
  have co : p.Coprime 315 :=
    ((co315 lo).of_dvd_right (Nat.minFac_dvd m)).symm
  have gs : Grows 315 (315*p) := by
    have g := byPrime (u:=1) 0 le_rfl pp (by simpa using co) (by simpa using gap315)
      (by simp) (by simpa using hi)
    simpa using g
  obtain ⟨w,ew⟩ := Nat.minFac_dvd m
  refine advance lo hm bound ab defi w 1 p 1 (by simpa using ew) le_rfl
    (by simpa using lo) pp lo (by simpa using hi) (by simpa using co) ?_ ?_
    (by simpa using gap315) (by simpa using gs.gap gap315)
    (by simpa using Grows.refl (315*p))
  · intro r rp rd
    simp only [mul_one,pow_one] at rd
    rcases rp.dvd_mul.mp rd with h|h
    · have h2 : r ∣ 3 * 3 * 5 * 7 := h
      change 107 ≤ p at lo
      rcases rp.dvd_mul.mp h2 with h3|h3
      · have := Nat.le_of_dvd (by decide : 0 < 3*3*5) h3
        omega
      have := Nat.le_of_dvd (by decide : 0 < 7) h3
      omega
    exact Nat.le_of_dvd pp.pos h
  · intro r rp rd
    exact Nat.minFac_le_of_dvd rp.two_le (ew.symm ▸ dvd_mul_of_dvd_right rd p)

-- Record the initial divisors as a single remainder and extend by unused divisors only.

def Reach (a : ℕ) (S : Finset ℕ) : Prop := a.properDivisors ⊆ S ∧
    ∀ t : ℕ, 3 ≤ t → t + 3 ≤ total S →
      ∃ s ⊆ S \ a.properDivisors, ∃ r : ℕ, total s + r = t ∧ 3 ≤ r ∧ r + 3 ≤ part a

lemma add {a x : ℕ} {S : Finset ℕ} (h : Reach a S)
    (ne : x ∉ S) (bound : x+5 ≤ total S) : Reach a (insert x S) := by
  refine ⟨Subset.trans h.1 (subset_insert _ _),?_⟩
  intro t lo hi
  have add : total (insert x S) = x + total S := sum_insert ne
  rw [add] at hi
  by_cases small : t+3 ≤ total S
  · obtain ⟨s,hs,r,hr⟩ := h.2 t lo small
    refine ⟨s,?_,r,hr⟩
    intro d hd
    obtain ⟨l,n⟩ := mem_sdiff.mp (hs hd)
    exact mem_sdiff.mpr ⟨mem_insert_of_mem l,n⟩
  obtain ⟨s,hs,r,he,hr,hr'⟩ := h.2 (t-x) (by omega) (by omega)
  have nx : x ∉ s := fun hx => ne (mem_sdiff.mp (hs hx)).1
  refine ⟨insert x s,?_,r,?_,hr,hr'⟩
  · intro d hd
    rcases mem_insert.mp hd with rfl|hmem
    · exact mem_sdiff.mpr ⟨mem_insert_self ..,fun e => ne (h.1 e)⟩
    obtain ⟨l,n⟩ := mem_sdiff.mp (hs hmem)
    exact mem_sdiff.mpr ⟨mem_insert_of_mem l,n⟩
  have eq : total (insert x s) = x + total s := sum_insert nx
  omega

lemma Grows.reach {a n : ℕ} (h : Grows a n) : Reach a n.properDivisors := by
  classical
  let U := n.properDivisors.powerset.filter (Reach a)
  have ini : Reach a a.properDivisors := by
    refine ⟨Subset.refl _,?_⟩
    intro t tl th
    exact ⟨∅,empty_subset _,t,by simp [total],tl,th⟩
  have hu : U.Nonempty :=
    ⟨a.properDivisors,mem_filter.mpr ⟨mem_powerset.mpr h.1,ini⟩⟩
  obtain ⟨S,hS,best⟩ := exists_max_image U card hu
  obtain ⟨ss,rs⟩ := mem_filter.mp hS
  have sub := mem_powerset.mp ss
  by_cases full : n.properDivisors ⊆ S
  · exact (Subset.antisymm sub full) ▸ rs
  obtain ⟨x,hx,xn,bound⟩ := h.2 S rs.1 full
  have ex : insert x S ∈ U :=
    mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨hx,sub⟩),add rs xn bound⟩
  have big := best _ ex
  rw [card_insert_of_notMem xn] at big
  omega

end Prefix315
open Prefix315

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R3_H4_R1.H1 := by
  intro m hm bound _ ab defi lo hi E a B high _
  have gr := ordered m hm bound ab defi lo hi
  have pp := Nat.minFac_prime (show m ≠ 1 by omega)
  have hcp := (co315 lo).of_dvd_right (Nat.minFac_dvd m)
  have ep : part a = B + 3 := by
    have e : part a = 624 + 309 * m.minFac := primeSum pp hcp
    unfold B
    omega
  have hl : 3 ≤ E := by unfold B at high; omega
  have ht : E + 3 ≤ total (315*m).properDivisors := by
    change 315*m < total (315*m).properDivisors at ab
    have eq : E = total (315*m).properDivisors - 315*m := rfl
    omega
  obtain ⟨s,hs,r,he,hr,hr'⟩ := gr.reach.2 E hl ht
  change r + 3 ≤ part a at hr'
  exact ⟨s,hs,r,he,by omega,by omega,by omega⟩
