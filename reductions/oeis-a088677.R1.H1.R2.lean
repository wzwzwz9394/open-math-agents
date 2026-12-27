import OMAReductions.R_oeis_a088677_R1

-- Reduction oeis-a088677.R1.H1.R2 of step oeis-a088677.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a088677_R1_H1_R2

/- Source: OEIS A088677, https://oeis.org/A088677
   This addresses the primitive all-odd step of @jiyongparkphysics.

   Put A = a³, B = b³, C = c³, D = d³. Factor C²-A² = B²-D².
   The reduced ratio (C-A)/(B-D) = (B+D)/(C+A) = m/n
   gives a second coprime pair h,g with
     A = nh-mg,  B = mh+ng,  C = nh+mg,  D = mh-ng.
   Three identities recover all six pairwise common factors:
     gcd(m²+n²,h²+g²) = gcd(A,B) gcd(C,D)
     gcd(m²-n²,h²-g²) = gcd(A,D) gcd(C,B)
     gcd(mn,hg)       = gcd(A,C) gcd(B,D).
   Thus the three gcds on the left must be pairwise coprime odd cubes.
   Independently, cubic residues modulo 7 and 9 force 63 to divide
   both mn(m²-n²) and hg(h²-g²). The proof uses no bound on the bases.

   H1 asks for exclusion when the four cubes are pairwise coprime.
   H2 asks for exclusion when at least one shared cube is nontrivial.
   Both cases remain open. -/

private theorem cube_gcd {x y : ℕ} (hx : 0 < x) :
    Nat.gcd (x ^ 3) (y ^ 3) = (Nat.gcd x y) ^ 3 := by
  let z := Nat.gcd x y
  have hz : 0 < z := Nat.gcd_pos_of_pos_left y hx
  have hp : Nat.Coprime (x / z) (y / z) := Nat.coprime_div_gcd_div_gcd hz
  have hx' : z * (x / z) = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)
  have hy' : z * (y / z) = y := Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)
  calc
    _ = Nat.gcd ((z * (x / z)) ^ 3) ((z * (y / z)) ^ 3) := by rw [hx', hy']
    _ = z ^ 3 := by rw [mul_pow, mul_pow, Nat.gcd_mul_left,
      ((hp.pow_left 3).pow_right 3).gcd_eq_one, mul_one]

private theorem cancel_pair {z x m n : ℕ} (h : Nat.Coprime m n)
    (u : z ∣ x * m) (v : z ∣ x * n) : z ∣ x := by
  have t := Nat.dvd_gcd u v
  rwa [Nat.gcd_mul_left, h.gcd_eq_one, mul_one] at t

private theorem divides_box {x a b c d : ℕ}
    (ac : x ∣ a * c) (ad : x ∣ a * d) (bc : x ∣ b * c) (bd : x ∣ b * d) :
    x ∣ Nat.gcd a b * Nat.gcd c d := by
  have h := Nat.dvd_gcd (Nat.dvd_gcd ac ad) (Nat.dvd_gcd bc bd)
  rwa [Nat.gcd_mul_left, Nat.gcd_mul_left, Nat.gcd_mul_right] at h

private theorem lin_dvd {z x y t : ℕ} (hx : z ∣ x) (hy : z ∣ y)
    (u v : ℤ) (ht : (t : ℤ) = u * x + v * y) : z ∣ t := by
  rw [← Int.natCast_dvd_natCast, ht]
  exact dvd_add (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hx) _)
    (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hy) _)

private theorem box_eq {a b c d x y : ℕ}
    (prim : ∀ z : ℕ, z ∣ a → z ∣ b → z ∣ c → z ∣ d → z ∣ 1)
    (first : ∀ z : ℕ, z ∣ a → z ∣ b → z ∣ x ∧ z ∣ y)
    (second : ∀ z : ℕ, z ∣ c → z ∣ d → z ∣ x ∧ z ∣ y)
    (back : ∀ z : ℕ, z ∣ x → z ∣ y → z ∣ a*c ∧ z ∣ a*d ∧ z ∣ b*c ∧ z ∣ b*d) :
    Nat.gcd x y = Nat.gcd a b * Nat.gcd c d := by
  apply Nat.dvd_antisymm
  · obtain ⟨ac,ad,bc,bd⟩ := back _ (Nat.gcd_dvd_left x y) (Nat.gcd_dvd_right x y)
    exact divides_box ac ad bc bd
  · have cop : Nat.Coprime (Nat.gcd a b) (Nat.gcd c d) := by
      refine Nat.coprime_of_dvd' (fun z _ u v => prim z ?_ ?_ ?_ ?_)
      · exact u.trans (Nat.gcd_dvd_left _ _)
      · exact u.trans (Nat.gcd_dvd_right _ _)
      · exact v.trans (Nat.gcd_dvd_left _ _)
      · exact v.trans (Nat.gcd_dvd_right _ _)
    obtain ⟨u,v⟩ := first _ (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
    obtain ⟨r,s⟩ := second _ (Nat.gcd_dvd_left c d) (Nat.gcd_dvd_right c d)
    exact cop.mul_dvd_of_dvd_of_dvd (Nat.dvd_gcd u v) (Nat.dvd_gcd r s)

private theorem norms {a b c d m n h g : ℕ}
  (hm : Nat.Coprime m n) (hh : Nat.Coprime h g)
  (ha : (a : ℤ) = n*h - m*g) (hb : (b : ℤ) = m*h + n*g)
  (hc : (c : ℤ) = n*h + m*g) (hd : (d : ℤ) = m*h - n*g)
  (prim : ∀ z : ℕ, z ∣ a → z ∣ b → z ∣ c → z ∣ d → z ∣ 1) :
    Nat.gcd (m^2 + n^2) (h^2 + g^2) = Nat.gcd a b * Nat.gcd c d := by
  apply box_eq prim
  · intro z u v
    constructor
    · apply cancel_pair hh
      · exact lin_dvd u v n m (by push_cast; rw [ha,hb]; ring)
      · exact lin_dvd u v (-m) n (by push_cast; rw [ha,hb]; ring)
    · apply cancel_pair hm
      · exact lin_dvd u v (-g) h (by push_cast; rw [ha,hb]; ring)
      · exact lin_dvd u v h g (by push_cast; rw [ha,hb]; ring)
  · intro z u v
    constructor
    · apply cancel_pair hh
      · exact lin_dvd u v n m (by push_cast; rw [hc,hd]; ring)
      · exact lin_dvd u v m (-n) (by push_cast; rw [hc,hd]; ring)
    · apply cancel_pair hm
      · exact lin_dvd u v g h (by push_cast; rw [hc,hd]; ring)
      · exact lin_dvd u v h (-g) (by push_cast; rw [hc,hd]; ring)
  · intro z u v
    refine ⟨?_,?_,?_,?_⟩
    · exact lin_dvd u v (-(g:ℤ)^2) ((n:ℤ)^2) (by push_cast; rw [ha,hc]; ring)
    · exact lin_dvd u v (-(h:ℤ)*g) ((m:ℤ)*n) (by push_cast; rw [ha,hd]; ring)
    · exact lin_dvd u v ((h:ℤ)*g) ((m:ℤ)*n) (by push_cast; rw [hb,hc]; ring)
    · exact lin_dvd u v (-(g:ℤ)^2) ((m:ℤ)^2) (by push_cast; rw [hb,hd]; ring)

private theorem differences {a b c d m n h g : ℕ}
  (hm : Nat.Coprime m n) (hh : Nat.Coprime h g)
  (ha : (a : ℤ) = n*h - m*g) (hb : (b : ℤ) = m*h + n*g)
  (hc : (c : ℤ) = n*h + m*g) (hd : (d : ℤ) = m*h - n*g)
  (prim : ∀ z : ℕ, z ∣ a → z ∣ b → z ∣ c → z ∣ d → z ∣ 1)
    (hn : n ≤ m) (hg : g ≤ h) :
    Nat.gcd (m^2 - n^2) (h^2 - g^2) = Nat.gcd a d * Nat.gcd c b := by
  have sm := Int.natCast_sub (Nat.pow_le_pow_left hn 2)
  have sh := Int.natCast_sub (Nat.pow_le_pow_left hg 2)
  apply box_eq (fun z u v w t => prim z u t w v)
  · intro z u v
    constructor
    · apply cancel_pair hh
      · exact lin_dvd u v (-n) m (by rw [Int.natCast_mul, sm, ha, hd]; push_cast; ring)
      · exact lin_dvd u v (-m) n (by rw [Int.natCast_mul, sm, ha, hd]; push_cast; ring)
    · apply cancel_pair hm
      · exact lin_dvd u v g h (by rw [Int.natCast_mul, sh, ha, hd]; push_cast; ring)
      · exact lin_dvd u v h g (by rw [Int.natCast_mul, sh, ha, hd]; push_cast; ring)
  · intro z u v
    constructor
    · apply cancel_pair hh
      · exact lin_dvd u v (-n) m (by rw [Int.natCast_mul, sm, hc, hb]; push_cast; ring)
      · exact lin_dvd u v m (-n) (by rw [Int.natCast_mul, sm, hc, hb]; push_cast; ring)
    · apply cancel_pair hm
      · exact lin_dvd u v (-g) h (by rw [Int.natCast_mul, sh, hc, hb]; push_cast; ring)
      · exact lin_dvd u v h (-g) (by rw [Int.natCast_mul, sh, hc, hb]; push_cast; ring)
  · intro z u v
    refine ⟨?_,?_,?_,?_⟩
    · exact lin_dvd u v (-(g:ℤ)^2) ((n:ℤ)^2) (by rw [sm,sh]; push_cast; rw [ha,hc]; ring)
    · exact lin_dvd u v (-(h:ℤ)*g) ((m:ℤ)*n) (by rw [sm,sh]; push_cast; rw [ha,hb]; ring)
    · exact lin_dvd u v ((h:ℤ)*g) ((m:ℤ)*n) (by rw [sm,sh]; push_cast; rw [hd,hc]; ring)
    · exact lin_dvd u v ((g:ℤ)^2) ((m:ℤ)^2) (by rw [sm,sh]; push_cast; rw [hd,hb]; ring)

private theorem products {a b c d m n h g : ℕ}
  (hm : Nat.Coprime m n) (hh : Nat.Coprime h g)
  (ha : (a : ℤ) = n*h - m*g) (hb : (b : ℤ) = m*h + n*g)
  (hc : (c : ℤ) = n*h + m*g) (hd : (d : ℤ) = m*h - n*g)
  (prim : ∀ z : ℕ, z ∣ a → z ∣ b → z ∣ c → z ∣ d → z ∣ 1)
    (oa : Odd a) (ob : Odd b) :
    Nat.gcd (m*n) (h*g) = Nat.gcd a c * Nat.gcd b d := by
  apply box_eq (fun z u v w t => prim z u w v t)
  · intro z u v
    have ho : Nat.Coprime z 2 := (Nat.coprime_two_left.mpr oa).symm.of_dvd_left u
    have x : z ∣ n*h := ho.dvd_of_dvd_mul_left (lin_dvd u v 1 1 (by push_cast; rw [ha,hc]; ring))
    have y : z ∣ m*g := ho.dvd_of_dvd_mul_left (lin_dvd u v (-1) 1 (by push_cast; rw [ha,hc]; ring))
    constructor
    · apply cancel_pair hh
      · exact lin_dvd x y m 0 (by push_cast; ring)
      · exact lin_dvd x y 0 n (by push_cast; ring)
    · apply cancel_pair hm
      · exact lin_dvd x y 0 h (by push_cast; ring)
      · exact lin_dvd x y g 0 (by push_cast; ring)
  · intro z u v
    have ho : Nat.Coprime z 2 := (Nat.coprime_two_left.mpr ob).symm.of_dvd_left u
    have x : z ∣ m*h := ho.dvd_of_dvd_mul_left (lin_dvd u v 1 1 (by push_cast; rw [hb,hd]; ring))
    have y : z ∣ n*g := ho.dvd_of_dvd_mul_left (lin_dvd u v 1 (-1) (by push_cast; rw [hb,hd]; ring))
    constructor
    · apply cancel_pair hh
      · exact lin_dvd x y n 0 (by push_cast; ring)
      · exact lin_dvd x y 0 m (by push_cast; ring)
    · apply cancel_pair hm
      · exact lin_dvd x y g 0 (by push_cast; ring)
      · exact lin_dvd x y 0 h (by push_cast; ring)
  · intro z u v
    refine ⟨?_,?_,?_,?_⟩
    · exact lin_dvd u v ((h:ℤ)^2-g^2) ((n:ℤ)^2-m^2) (by push_cast; rw [ha,hb]; ring)
    · exact lin_dvd u v ((h:ℤ)^2+g^2) (-((m:ℤ)^2+n^2)) (by push_cast; rw [ha,hd]; ring)
    · exact lin_dvd u v ((h:ℤ)^2+g^2) ((m:ℤ)^2+n^2) (by push_cast; rw [hc,hb]; ring)
    · exact lin_dvd u v ((h:ℤ)^2-g^2) ((m:ℤ)^2-n^2) (by push_cast; rw [hc,hd]; ring)

private theorem halves {x y : ℕ} (hx : x % 2 = 1) (hy : y % 2 = 1) (xy : x < y) :
    ∃ u v : ℕ, 0 < v ∧ x + v = u ∧ u + v = y := by
  refine ⟨(y+x)/2, (y-x)/2, ?_⟩
  omega

private theorem primitive_cubes {a b c d : ℕ} (a0 : 0 < a) (d0 : 0 < d)
    (cop : Nat.gcd (Nat.gcd a c) (Nat.gcd d b) = 1) :
    ∀ z : ℕ, z ∣ a^3 → z ∣ b^3 → z ∣ c^3 → z ∣ d^3 → z ∣ 1 := by
  intro z ha hb hc hd
  have h := Nat.dvd_gcd (Nat.dvd_gcd ha hc) (Nat.dvd_gcd hd hb)
  have hu := Nat.gcd_pos_of_pos_left c a0
  rwa [cube_gcd a0, cube_gcd d0, cube_gcd hu, cop, one_pow] at h

private theorem parameters {A B C D : ℕ} (A0 : 0 < A) (ac : A < C) (cd : C < D)
    (db : D < B) (oa : Odd A) (ob : Odd B) (oc : Odd C) (od : Odd D)
    (prim : ∀ z : ℕ, z ∣ A → z ∣ B → z ∣ C → z ∣ D → z ∣ 1)
    (eq : A^2 + B^2 = C^2 + D^2) :
    ∃ m n h g : ℕ, 0 < n ∧ n < m ∧ 0 < g ∧ g < h ∧
      Nat.Coprime m n ∧ Nat.Coprime h g ∧
      m*g < n*h ∧ n*h + m*g + n*g < m*h ∧
      n*h = A + m*g ∧ m*h + n*g = B ∧ n*h + m*g = C ∧ m*h = D + n*g := by
  obtain ⟨u,x,x0,ax,cx⟩ := halves (Nat.odd_iff.mp oa) (Nat.odd_iff.mp oc) ac
  obtain ⟨v,y,y0,dy,by'⟩ := halves (Nat.odd_iff.mp od) (Nat.odd_iff.mp ob) db
  have u0 : 0 < u := by omega
  have uv : u < v := by omega
  have eq' : x * u = y * v := by
    rw [← cx, ← by', ← ax, ← dy] at eq
    rw [← ax, ← dy]
    nlinarith only [eq]
  let g := Nat.gcd x y
  let m := x / g
  let n := y / g
  have g0 : 0 < g := Nat.gcd_pos_of_pos_left y x0
  have mn : Nat.Coprime m n := Nat.coprime_div_gcd_div_gcd g0
  have mx : m * g = x := Nat.div_mul_cancel (Nat.gcd_dvd_left x y)
  have ny : n * g = y := Nat.div_mul_cancel (Nat.gcd_dvd_right x y)
  have n0 : 0 < n := Nat.pos_of_ne_zero (fun e => by rw [e,zero_mul] at ny; omega)
  have eq'' : m * u = n * v := by
    apply Nat.eq_of_mul_eq_mul_left g0
    calc
      _ = m * g * u := by ring
      _ = n * g * v := by rw [mx,ny,eq']
      _ = _ := by ring
  have nm : n < m := by
    by_contra! h
    have := (Nat.mul_le_mul_right u h).trans_lt (Nat.mul_lt_mul_of_pos_left uv n0)
    omega
  have nu : n ∣ u := mn.symm.dvd_of_dvd_mul_left (eq''.symm ▸ dvd_mul_right n v)
  obtain ⟨h, nh⟩ := nu
  have mh : m * h = v := by
    apply Nat.eq_of_mul_eq_mul_left n0
    calc
      _ = m * (n*h) := by ring
      _ = _ := by rw [← nh, eq'']
  have gh : g < h := by
    by_contra! h'
    have := (Nat.mul_le_mul_left n h').trans (Nat.mul_le_mul_right g nm.le)
    omega
  have hg : Nat.Coprime h g := by
    apply Nat.coprime_of_dvd'
    intro z _ zh zg
    have zu : z ∣ u := nh.symm ▸ dvd_mul_of_dvd_right zh n
    have zv : z ∣ v := mh ▸ dvd_mul_of_dvd_right zh m
    have zx : z ∣ x := mx ▸ dvd_mul_of_dvd_right zg m
    have zy : z ∣ y := ny ▸ dvd_mul_of_dvd_right zg n
    apply prim z
    · exact (Nat.dvd_add_iff_left zx).mpr (ax.symm ▸ zu)
    · rw [← by']; exact dvd_add zv zy
    · rw [← cx]; exact dvd_add zu zx
    · exact (Nat.dvd_add_iff_left zy).mpr (dy.symm ▸ zv)
  refine ⟨m,n,h,g,n0,nm,g0,gh,mn,hg,?_⟩
  omega

-- Both possible moduli give just three cubic residues. Changing
-- the signs of individual bases lets the same test handle all four
-- choices of half sums and half differences.
private theorem small_residue (N : ℤ) (hN : N = 7 ∨ N = 9) (x : ℤ) :
    ∃ i ∈ ({-1,0,1} : Finset ℤ), x^3 ≡ i [ZMOD N] := by
  have tab : ∀ r ∈ Finset.Ico (0 : ℤ) N, ∃ i ∈ ({-1,0,1} : Finset ℤ),
      r^3 ≡ i [ZMOD N] := by rcases hN with rfl|rfl <;> decide
  have hpos : 0 < N := by omega
  obtain ⟨i,hi,he⟩ := tab (x % N) (Finset.mem_Ico.mpr
    ⟨Int.emod_nonneg _ hpos.ne',Int.emod_lt_of_pos _ hpos⟩)
  have hx : x ≡ x % N [ZMOD N] := (Int.emod_emod x N).symm
  exact ⟨i,hi,(hx.pow 3).trans he⟩

private theorem local_test (N : ℤ) (hN : N = 7 ∨ N = 9) (a b c d : ℤ)
    (eq : (a^3)^2 + (b^3)^2 = (c^3)^2 + (d^3)^2) :
    N ∣ (c^3+a^3)*(d^3+b^3)*((c^3+a^3)^2-(d^3+b^3)^2) := by
  let S : Finset ℤ := {-1,0,1}
  have tab : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, ∀ l ∈ S,
      i^2+j^2 ≡ k^2+l^2 [ZMOD N] → (k+i)*(l+j)*((k+i)^2-(l+j)^2) = 0 := by
    dsimp only [S]
    rcases hN with rfl|rfl <;> decide
  obtain ⟨i,hi,ai⟩ := small_residue N hN a
  obtain ⟨j,hj,bj⟩ := small_residue N hN b
  obtain ⟨k,hk,ck⟩ := small_residue N hN c
  obtain ⟨l,hl,dl⟩ := small_residue N hN d
  have red := (ai.pow 2).add (bj.pow 2)
  rw [eq] at red
  have zero := tab i hi j hj k hk l hl (red.symm.trans ((ck.pow 2).add (dl.pow 2)))
  have x := ck.add ai
  have y := dl.add bj
  apply Int.modEq_zero_iff_dvd.mp
  rw [← zero]
  exact (x.mul y).mul ((x.pow 2).sub (y.pow 2))

private theorem scale_test (a b c d : ℤ) (x y z : ℕ)
    (eq : (a^3)^2 + (b^3)^2 = (c^3)^2 + (d^3)^2)
    (hx : c^3+a^3 = 2*x*z) (hy : d^3+b^3 = 2*y*z) (hle : y ≤ x) :
    63 ∣ x*y*(x^2-y^2)*z^4 := by
  have red (N : ℕ) (hn : (N:ℤ) = 7 ∨ (N:ℤ) = 9) :
      N ∣ 16 * (x*y*(x^2-y^2)*z^4) := by
    apply Int.natCast_dvd_natCast.mp
    have h := local_test N hn a b c d eq
    convert h using 1
    rw [hx,hy,Int.natCast_mul, Int.natCast_mul, Int.natCast_mul,
      Int.natCast_sub (Nat.pow_le_pow_left hle 2)]
    push_cast
    ring
  have hv : Nat.Coprime 63 16 := by decide
  apply hv.dvd_of_dvd_mul_left
  exact (show Nat.Coprime 7 9 by decide).mul_dvd_of_dvd_of_dvd
    (red 7 (Or.inl rfl)) (red 9 (Or.inr rfl))

private theorem residue_pairs {a b c d : ℤ} {m n h g : ℕ}
    (hm : Nat.Coprime m n) (hh : Nat.Coprime h g) (hn : n ≤ m) (hg : g ≤ h)
    (ha : a^3 = n*h - m*g) (hb : b^3 = m*h + n*g)
    (hc : c^3 = n*h + m*g) (hd : d^3 = m*h - n*g)
    (eq : (a^3)^2 + (b^3)^2 = (c^3)^2 + (d^3)^2) :
    63 ∣ m*n*(m^2-n^2) ∧ 63 ∣ h*g*(h^2-g^2) := by
  have x : b^3 + d^3 = 2*m*h := by rw [hb,hd]; ring
  have y : c^3 + a^3 = 2*n*h := by rw [hc,ha]; ring
  have u : c^3 + (-a)^3 = 2*m*g := by rw [neg_pow, hc, ha]; ring
  have v : (-d)^3 + b^3 = 2*n*g := by rw [neg_pow, hd, hb]; ring
  constructor
  · apply cancel_pair (hh.pow 4 4)
    · exact scale_test b a d c m n h (by linear_combination eq) (by rw [add_comm,x]) y hn
    · exact scale_test (-a) b c (-d) m n g (by linear_combination eq) u v hn
  · apply cancel_pair (hm.pow 4 4)
    · exact scale_test b (-a) d c h g m (by linear_combination eq)
        (by rw [add_comm,x]; ring) (by rw [u]; ring) hg
    · exact scale_test a b c (-d) h g n (by linear_combination eq)
        (by rw [y]; ring) (by rw [v]; ring) hg

private theorem coprime_tests {m n x y z : ℕ} (mn : Nat.Coprime m n) (nm : n ≤ m)
    (hx : x ∣ m^2+n^2) (hy : y ∣ m^2-n^2) (hz : z ∣ m*n) (ox : Odd x) :
    Nat.Coprime x y ∧ Nat.Coprime x z ∧ Nat.Coprime y z := by
  have sum : m^2-n^2+n^2 = m^2 := Nat.sub_add_cancel (Nat.pow_le_pow_left nm 2)
  have unit (p : ℕ) (hm : p ∣ m^2) (hn : p ∣ n^2) : p ∣ 1 := by
    have := Nat.dvd_gcd hm hn
    rwa [(mn.pow 2 2).gcd_eq_one] at this
  refine ⟨Nat.coprime_of_dvd' ?_, Nat.coprime_of_dvd' ?_, Nat.coprime_of_dvd' ?_⟩
  · intro p _ px py
    have hp : Nat.Coprime p 2 := (ox.of_dvd_nat px).coprime_two_right
    have pm : p ∣ m^2 := by
      apply hp.dvd_of_dvd_mul_left
      rw [show 2*m^2 = (m^2+n^2) + (m^2-n^2) by omega]
      exact dvd_add (px.trans hx) (py.trans hy)
    exact unit p pm ((Nat.dvd_add_iff_right pm).mpr (px.trans hx))
  · intro p pp px pz
    rcases pp.dvd_mul.mp (pz.trans hz) with u | v
    · have pm := dvd_pow u (by decide : 2 ≠ 0)
      exact unit p pm ((Nat.dvd_add_iff_right pm).mpr (px.trans hx))
    · have pn := dvd_pow v (by decide : 2 ≠ 0)
      exact unit p ((Nat.dvd_add_iff_left pn).mpr (px.trans hx)) pn
  · intro p pp py pz
    rcases pp.dvd_mul.mp (pz.trans hz) with u | v
    · have pm := dvd_pow u (by decide : 2 ≠ 0)
      exact unit p pm ((Nat.dvd_add_iff_right (py.trans hy)).mpr (sum.symm ▸ pm))
    · have pn := dvd_pow v (by decide : 2 ≠ 0)
      have pm := dvd_add (py.trans hy) pn
      rw [sum] at pm
      exact unit p pm pn

private theorem lower {m n : ℕ} (mn : Nat.Coprime m n) (hn : 0 < n) (hnm : n < m)
    (h : 63 ∣ m*n*(m^2-n^2)) : 7 ≤ m := by
  have t : ∀ i < 7, ∀ j < i, 0 < j → Nat.Coprime i j → ¬ 63 ∣ i*j*(i^2-j^2) := by decide
  exact le_of_not_gt (fun e => t m e n hnm hn mn h)

-- All three corresponding pairs of invariants are coprime.
def H1 : Prop :=
  ∀ m n h g : ℕ, 0 < n → n < m → 0 < g → g < h →
    Nat.Coprime m n → Nat.Coprime h g → m*g < n*h → n*h + m*g + n*g < m*h →
    7 ≤ m → 7 ≤ h → 63 ∣ m*n*(m^2-n^2) → 63 ∣ h*g*(h^2-g^2) →
    Nat.Coprime (m^2+n^2) (h^2+g^2) →
    Nat.Coprime (m^2-n^2) (h^2-g^2) → Nat.Coprime (m*n) (h*g) →
    (∃ a : ℕ, Odd a ∧ n*h - m*g = a^3) →
    (∃ c : ℕ, Odd c ∧ n*h + m*g = c^3) →
    (∃ d : ℕ, Odd d ∧ m*h - n*g = d^3) →
    ¬ ∃ b : ℕ, Odd b ∧ m*h + n*g = b^3

-- At least one shared cube. The three cube roots are pairwise coprime.
def H2 : Prop :=
  ∀ m n h g : ℕ, 0 < n → n < m → 0 < g → g < h →
    Nat.Coprime m n → Nat.Coprime h g → m*g < n*h → n*h + m*g + n*g < m*h →
    7 ≤ m → 7 ≤ h → 63 ∣ m*n*(m^2-n^2) → 63 ∣ h*g*(h^2-g^2) →
    ∀ x y z : ℕ, Odd x → Odd y → Odd z → 3 ≤ x*y*z →
    Nat.Coprime x y → Nat.Coprime x z → Nat.Coprime y z →
    Nat.gcd (m^2+n^2) (h^2+g^2) = x^3 →
    Nat.gcd (m^2-n^2) (h^2-g^2) = y^3 → Nat.gcd (m*n) (h*g) = z^3 →
    (∃ a : ℕ, Odd a ∧ n*h - m*g = a^3) →
    (∃ c : ℕ, Odd c ∧ n*h + m*g = c^3) →
    (∃ d : ℕ, Odd d ∧ m*h - n*g = d^3) →
    ¬ ∃ b : ℕ, Odd b ∧ m*h + n*g = b^3

theorem main : H1 → H2 → OMA.R_oeis_a088677_R1.H1 := by
  intro h₁ h₂ a c d b a0 ac cd db cop _gap ao co do' bo eq
  have c0 := a0.trans ac
  have d0 := c0.trans cd
  have b0 := d0.trans db
  have oa := Nat.odd_iff.mpr ao
  have ob := Nat.odd_iff.mpr bo
  have oc := Nat.odd_iff.mpr co
  have od := Nat.odd_iff.mpr do'
  have prim := primitive_cubes a0 d0 cop
  have eq' : (a^3)^2 + (b^3)^2 = (c^3)^2 + (d^3)^2 := by
    simp only [← pow_mul]
    exact eq
  obtain ⟨m,n,h,g,n0,nm,g0,gh,hm,hh,lo,hi,ha,hb,hc,hd⟩ :=
    parameters (pow_pos a0 3) (Nat.pow_lt_pow_left ac (by decide : 3 ≠ 0))
      (Nat.pow_lt_pow_left cd (by decide : 3 ≠ 0))
      (Nat.pow_lt_pow_left db (by decide : 3 ≠ 0)) oa.pow ob.pow oc.pow od.pow prim eq'
  have ia : ((a^3 : ℕ) : ℤ) = n*h - m*g := by
    have t : (n:ℤ)*h = ((a^3:ℕ):ℤ) + (m:ℤ)*g := by exact_mod_cast ha
    omega
  have ib : ((b^3 : ℕ) : ℤ) = m*h + n*g := by exact_mod_cast hb.symm
  have ic : ((c^3 : ℕ) : ℤ) = n*h + m*g := by exact_mod_cast hc.symm
  have id' : ((d^3 : ℕ) : ℤ) = m*h - n*g := by
    have t : (m:ℤ)*h = ((d^3:ℕ):ℤ) + (n:ℤ)*g := by exact_mod_cast hd
    omega
  let x := Nat.gcd a b * Nat.gcd c d
  let y := Nat.gcd a d * Nat.gcd c b
  let z := Nat.gcd a c * Nat.gcd b d
  have hx : Nat.gcd (m^2+n^2) (h^2+g^2) = x^3 := by
    rw [norms hm hh ia ib ic id' prim, cube_gcd a0, cube_gcd c0, ← mul_pow]
  have hy : Nat.gcd (m^2-n^2) (h^2-g^2) = y^3 := by
    rw [differences hm hh ia ib ic id' prim nm.le gh.le,
      cube_gcd a0, cube_gcd c0, ← mul_pow]
  have hz : Nat.gcd (m*n) (h*g) = z^3 := by
    rw [products hm hh ia ib ic id' prim oa.pow ob.pow,
      cube_gcd a0, cube_gcd b0, ← mul_pow]
  have ox : Odd x := (oa.of_dvd_nat (Nat.gcd_dvd_left a b)).mul
    (oc.of_dvd_nat (Nat.gcd_dvd_left c d))
  have oy : Odd y := (oa.of_dvd_nat (Nat.gcd_dvd_left a d)).mul
    (oc.of_dvd_nat (Nat.gcd_dvd_left c b))
  have oz : Odd z := (oa.of_dvd_nat (Nat.gcd_dvd_left a c)).mul
    (ob.of_dvd_nat (Nat.gcd_dvd_left b d))
  push_cast at ia ib ic id'
  have eqz : ((a:ℤ)^3)^2 + ((b:ℤ)^3)^2 = ((c:ℤ)^3)^2 + ((d:ℤ)^3)^2 := by
    exact_mod_cast eq'
  obtain ⟨t,u⟩ := residue_pairs hm hh nm.le gh.le ia ib ic id' eqz
  have lm := lower hm n0 nm t
  have lh := lower hh g0 gh u
  have sa : ∃ r : ℕ, Odd r ∧ n*h - m*g = r^3 := ⟨a,oa,by omega⟩
  have sc : ∃ r : ℕ, Odd r ∧ n*h + m*g = r^3 := ⟨c,oc,hc⟩
  have sd : ∃ r : ℕ, Odd r ∧ m*h - n*g = r^3 := ⟨d,od,by omega⟩
  have sb : ∃ r : ℕ, Odd r ∧ m*h + n*g = r^3 := ⟨b,ob,hb⟩
  by_cases one : x*y*z = 1
  · have ex : x = 1 := Nat.dvd_one.mp (one ▸ dvd_mul_of_dvd_left (dvd_mul_right x y) z)
    have ey : y = 1 := Nat.dvd_one.mp (one ▸ dvd_mul_of_dvd_left (dvd_mul_left y x) z)
    have ez : z = 1 := Nat.dvd_one.mp (one ▸ dvd_mul_left z (x*y))
    rw [ex,one_pow] at hx
    rw [ey,one_pow] at hy
    rw [ez,one_pow] at hz
    exact h₁ m n h g n0 nm g0 gh hm hh lo hi lm lh t u hx hy hz sa sc sd sb
  · have large : 3 ≤ x*y*z := by
      have := Nat.odd_iff.mp ((ox.mul oy).mul oz)
      omega
    have dv {r i j : ℕ} (hr : Nat.gcd i j = r^3) : r ∣ i := by
      have hh' := Nat.gcd_dvd_left i j
      rw [hr] at hh'
      exact (dvd_pow_self r (by decide : 3 ≠ 0)).trans hh'
    obtain ⟨xy,xz,yz⟩ := coprime_tests hm nm.le (dv hx) (dv hy) (dv hz) ox
    exact h₂ m n h g n0 nm g0 gh hm hh lo hi lm lh t u x y z ox oy oz large
      xy xz yz hx hy hz sa sc sd sb

end OMA.R_oeis_a088677_R1_H1_R2
