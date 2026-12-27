import OMAReductions.R_oeis_a099501_R1

-- Reduction oeis-a099501.R1.H2.R3 of step oeis-a099501.R1.H2
-- Credit: @thematthewdunlop-cpu

/-!
A bounded graph for the Granville–Selfridge three-element question.

Say d hits if d times a square lies strictly between n² and (n+1)².
Draw an ordinary edge between a and b if ab hits, and a marked edge if
2ab hits. Use squarefree vertices below 2n. A marked loop at 1 suffices,
as does a pair of differently labelled edges from 1 to the same vertex.
The remaining certificates are triangles with one marked edge.

H1 and H2 prove the converse as well, so the graph size bound loses no
solutions. H3 and H4 ask only for triangles off vertex 1 on two short
endpoint ranges where neither pairs nor triangles through 1 work.

The primary source is Granville and Selfridge, EJC 8 (2001), R5, §6.
The middle triple is from @ilpoli, note 710423, also used in #220257
and #287915. The squarefree graph and its vertex bounds are independent
of the bounded-denominator searches.
-/

namespace OMA.R_oeis_a099501_R1_H2_R3

open Finset

/-- Exact two-element test. The common squarefree part divides the difference. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n →
    let I := Ioo (n^2) ((n+1)^2)
    let hit := fun d : ℕ => ∃ r : ℕ, d*r^2 ∈ I
    (∃ x ∈ I, ∃ y ∈ I, x ≠ y ∧ ∃ m : ℕ, x*y = 2*m^2) ↔
      ∃ d : ℕ, d < 2*n ∧ Squarefree d ∧ hit d ∧ hit (2*d)

/-- Exact three-element test when no singleton works. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n →
    let I := Ioo (n^2) ((n+1)^2)
    let hit := fun d : ℕ => ∃ r : ℕ, d*r^2 ∈ I
    ¬hit 2 →
    ((∃ x ∈ I, ∃ y ∈ I, ∃ z ∈ I,
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ∃ m : ℕ, x*y*z = 2*m^2) ↔
      ∃ a b c : ℕ, a < 2*n ∧ b < 2*n ∧ c < 2*n ∧ min a (min b c) < n ∧
        a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        Squarefree (a*b) ∧ Squarefree (a*c) ∧ Squarefree (b*c) ∧
        hit (a*b) ∧ hit (a*c) ∧ hit (2*b*c))

/-- Lower endpoint near a doubled square, after the tests at vertex 1. -/
def H3 : Prop :=
  ∀ n k : ℕ, 30 < n → 2*k^2 ≤ n^2 → n^2+2*n ≤ 2*k^2+3*k →
    let hit := fun d : ℕ => 0 < d ∧ d*((n^2/d).sqrt+1)^2 < (n+1)^2
    ¬hit 2 →
    (¬∃ d : ℕ, d < 2*n ∧ Squarefree d ∧ hit d ∧ hit (2*d)) →
    (¬∃ u v : ℕ, 1 < u ∧ u < 2*n ∧ 1 < v ∧ v < 2*n ∧ u ≠ v ∧
      Squarefree (u*v) ∧ hit u ∧
      ((hit v ∧ hit (2*u*v)) ∨ (hit (2*v) ∧ hit (u*v)))) →
    ∃ a b c : ℕ, 1 < a ∧ a < 2*n ∧ 1 < b ∧ b < 2*n ∧ 1 < c ∧ c < 2*n ∧
      min a (min b c) < n ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      Squarefree (a*b) ∧ Squarefree (a*c) ∧ Squarefree (b*c) ∧
      hit (a*b) ∧ hit (a*c) ∧ hit (2*b*c)

/-- Upper endpoint near a doubled square, after the tests at vertex 1. -/
def H4 : Prop :=
  ∀ n k : ℕ, 30 < n → (n+1)^2 ≤ 2*k^2 → 2*k^2+2*(n+1) ≤ (n+1)^2+3*k →
    let hit := fun d : ℕ => 0 < d ∧ d*((n^2/d).sqrt+1)^2 < (n+1)^2
    ¬hit 2 →
    (¬∃ d : ℕ, d < 2*n ∧ Squarefree d ∧ hit d ∧ hit (2*d)) →
    (¬∃ u v : ℕ, 1 < u ∧ u < 2*n ∧ 1 < v ∧ v < 2*n ∧ u ≠ v ∧
      Squarefree (u*v) ∧ hit u ∧
      ((hit v ∧ hit (2*u*v)) ∨ (hit (2*v) ∧ hit (u*v)))) →
    ∃ a b c : ℕ, 1 < a ∧ a < 2*n ∧ 1 < b ∧ b < 2*n ∧ 1 < c ∧ c < 2*n ∧
      min a (min b c) < n ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      Squarefree (a*b) ∧ Squarefree (a*c) ∧ Squarefree (b*c) ∧
      hit (a*b) ∧ hit (a*c) ∧ hit (2*b*c)

section

/-- Remove a known square factor and then the squarefree kernel. -/
lemma peel {d u v m : ℕ} (hd : Squarefree d) (hu : 0 < u)
    (he : u^2 * (d*v) = m^2) : ∃ t : ℕ, v = d*t^2 := by
  have h : u^2 ∣ m^2 := ⟨_,he.symm⟩
  obtain ⟨b, rfl⟩ := (Nat.pow_dvd_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp h
  rw [mul_pow] at he
  have h' := Nat.eq_of_mul_eq_mul_left (pow_pos hu 2) he
  obtain ⟨t, rfl⟩ := (hd.dvd_pow_iff_dvd (by decide : (2 : ℕ) ≠ 0)).mp
    (show d ∣ b^2 from ⟨v, h'.symm⟩)
  refine ⟨t, Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd.ne_zero) ?_⟩
  rw [h']
  ring

lemma diff_size {n x y d : ℕ} (hx : x ∈ Ioo (n^2) ((n+1)^2))
    (hy : y ∈ Ioo (n^2) ((n+1)^2)) (hl : x < y) (hd : d ∣ x) (he : d ∣ y) :
    x+d ≤ y ∧ d < 2*n := by
  have h := Nat.le_of_dvd (Nat.sub_pos_of_lt hl) (Nat.dvd_sub he hd)
  have h' : (n+1)^2 = n^2+2*n+1 := by ring
  rw [mem_Ioo] at hx hy
  omega

lemma vertex_bound {n x y d : ℕ} (hx : x ∈ Ioo (n^2) ((n+1)^2))
    (hy : y ∈ Ioo (n^2) ((n+1)^2)) (hl : x ≠ y) (hd : d ∣ x) (he : d ∣ y) :
    d < 2*n := by
  rcases lt_or_gt_of_ne hl with h|h
  · exact (diff_size hx hy h hd he).2
  · exact (diff_size hy hx h he hd).2

end

/-- The graph can be constructed with integer square roots alone. -/
lemma hit_iff (n d : ℕ) :
    (∃ r : ℕ, d*r^2 ∈ Ioo (n^2) ((n+1)^2)) ↔
      0 < d ∧ d*((n^2/d).sqrt+1)^2 < (n+1)^2 := by
  constructor
  · rintro ⟨r,hr⟩
    obtain ⟨h,h'⟩ := mem_Ioo.mp hr
    have hd : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
    have hl : (n^2/d).sqrt < r := Nat.sqrt_lt'.mpr
      ((Nat.div_lt_iff_lt_mul hd).mpr (by rwa [mul_comm d] at h))
    exact ⟨hd, lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl 2)) h'⟩
  · rintro ⟨hd,h⟩
    refine ⟨_,mem_Ioo.mpr ⟨?_,h⟩⟩
    rw [mul_comm d]
    exact (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_sqrt' _)

private lemma inside {n x : ℕ} (h : x ∈ Ioo (n^2) ((n+1)^2)) :
    x ∈ Icc (n^2+1) ((n+1)^2-1) := by
  rw [mem_Ioo] at h
  rw [mem_Icc]
  omega

private lemma single {n x m : ℕ} (hx : x ∈ Ioo (n^2) ((n+1)^2)) (e : x = 2*m^2) :
    ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Icc (n^2+1) ((n+1)^2-1) ∧
      S.card ≤ 3 ∧ ∃ r : ℕ, ∏ t ∈ S, t = 2*r^2 :=
  ⟨{x},singleton_nonempty _,singleton_subset_iff.mpr (inside hx),by simp,m,by simpa⟩

private lemma double {n x y m : ℕ} (hx : x ∈ Ioo (n^2) ((n+1)^2))
    (hy : y ∈ Ioo (n^2) ((n+1)^2)) (hne : x ≠ y) (e : x*y = 2*m^2) :
    ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Icc (n^2+1) ((n+1)^2-1) ∧
      S.card ≤ 3 ∧ ∃ r : ℕ, ∏ t ∈ S, t = 2*r^2 := by
  exact ⟨{x,y},insert_nonempty _ _,insert_subset (inside hx)
    (singleton_subset_iff.mpr (inside hy)), by simp [hne],m,by simpa [hne]⟩

private lemma triple {n x y z m : ℕ} (hx : x ∈ Ioo (n^2) ((n+1)^2))
    (hy : y ∈ Ioo (n^2) ((n+1)^2)) (hz : z ∈ Ioo (n^2) ((n+1)^2))
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (e : x*y*z = 2*m^2) :
    ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Icc (n^2+1) ((n+1)^2-1) ∧
      S.card ≤ 3 ∧ ∃ r : ℕ, ∏ t ∈ S, t = 2*r^2 := by
  refine ⟨{x,y,z},insert_nonempty _ _,insert_subset (inside hx) (insert_subset (inside hy)
    (singleton_subset_iff.mpr (inside hz))), by simp [hxy,hxz,hyz],m,?_⟩
  simpa [hxy,hxz,hyz,mul_assoc] using e

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a099501_R1.H2 := by
  intro pairs triangles lower upper n hg hn
  let hit := fun d : ℕ => 0 < d ∧ d*((n^2/d).sqrt+1)^2 < (n+1)^2
  let ans := ∃ S : Finset ℕ, S.Nonempty ∧ S ⊆ Icc (n^2+1) ((n+1)^2-1) ∧
    S.card ≤ 3 ∧ ∃ r : ℕ, ∏ t ∈ S, t = 2*r^2
  change ans
  by_cases hs : hit 2
  · obtain ⟨m,hm⟩ := (hit_iff n 2).mpr hs
    exact single (m := m) hm rfl
  by_cases hp : ∃ d : ℕ, d < 2*n ∧ Squarefree d ∧ hit d ∧ hit (2*d)
  · obtain ⟨d,hd,sd,h₁,h₂⟩ := hp
    obtain ⟨x,hx,y,hy,hne,m,e⟩ := (pairs n hn).mpr
      ⟨d,hd,sd,(hit_iff _ _).mpr h₁,(hit_iff _ _).mpr h₂⟩
    exact double hx hy hne e
  have finish (a b c : ℕ) (ha : a < 2*n) (hb : b < 2*n) (hc : c < 2*n)
      (hm : min a (min b c) < n) (h₁ : a ≠ b) (h₂ : a ≠ c) (h₃ : b ≠ c)
      (sab : Squarefree (a*b)) (sac : Squarefree (a*c)) (sbc : Squarefree (b*c))
      (ab : hit (a*b)) (ac : hit (a*c)) (bc : hit (2*b*c)) : ans := by
    obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz,m,e⟩ :=
      (triangles n hn (fun h => hs ((hit_iff _ _).mp h))).mpr
        ⟨a,b,c,ha,hb,hc,hm,h₁,h₂,h₃,sab,sac,sbc,
        (hit_iff _ _).mpr ab,(hit_iff _ _).mpr ac,(hit_iff _ _).mpr bc⟩
    exact triple hx hy hz hxy hxz hyz e
  by_cases hub : ∃ u v : ℕ, 1 < u ∧ u < 2*n ∧ 1 < v ∧ v < 2*n ∧ u ≠ v ∧
      Squarefree (u*v) ∧ hit u ∧
      ((hit v ∧ hit (2*u*v)) ∨ (hit (2*v) ∧ hit (u*v)))
  · obtain ⟨u,v,u₁,u₂,v₁,v₂,ne,suv,hu,hh⟩ := hub
    have su := suv.of_mul_left
    have sv := suv.of_mul_right
    rcases hh with ⟨hv,h⟩|⟨hv,h⟩
    · exact finish 1 u v (by omega) u₂ v₂ (by omega) (by omega) (by omega) ne
        (by simpa) (by simpa) suv (by simpa) (by simpa) h
    · exact finish u 1 v u₂ (by omega) v₂ (by omega) (by omega) ne (by omega)
        (by simpa) suv (by simpa) (by simpa) h (by simpa)
  let k := (n^2/2).sqrt
  have hlow : 2*k^2 ≤ n^2 := by
    have h : k^2 ≤ n^2/2 := Nat.sqrt_le' _
    omega
  have hhigh : n^2 < 2*(k+1)^2 := by
    have h : n^2/2 < (k+1)^2 := Nat.lt_succ_sqrt' _
    omega
  have htop : (n+1)^2 ≤ 2*(k+1)^2 := by
    by_contra! h
    exact hs ((hit_iff _ _).mp ⟨k+1,mem_Ioo.mpr ⟨hhigh,h⟩⟩)
  have en : (n+1)^2 = n^2+2*n+1 := by ring
  have ek : (k+1)^2 = k^2+2*k+1 := by ring
  by_cases hl : n^2+2*n ≤ 2*k^2+3*k
  · obtain ⟨a,b,c,_,ha,_,hb,_,hc,hm,h₁,h₂,h₃,sab,sac,sbc,ab,ac,bc⟩ :=
      lower n k hg hlow hl hs hp hub
    exact finish a b c ha hb hc hm h₁ h₂ h₃ sab sac sbc ab ac bc
  by_cases hu : 2*(k+1)^2+2*(n+1) ≤ (n+1)^2+3*(k+1)
  · obtain ⟨a,b,c,_,ha,_,hb,_,hc,hm,h₁,h₂,h₃,sab,sac,sbc,ab,ac,bc⟩ :=
      upper n (k+1) hg htop hu hs hp hub
    exact finish a b c ha hb hc hm h₁ h₂ h₃ sab sac sbc ab ac bc
  have hk : 0 < k := by
    by_contra! h
    have h0 : k=0 := by omega
    rw [h0] at htop
    nlinarith
  have xy : k*(2*k+1) < 2*k*(k+1) := by nlinarith
  have yz : 2*k*(k+1) < (k+1)*(2*k+1) := by nlinarith
  have hx : n^2 < k*(2*k+1) := by nlinarith
  have hz : (k+1)*(2*k+1) < (n+1)^2 := by nlinarith
  exact triple (m := k*(k+1)*(2*k+1))
    (mem_Ioo.mpr ⟨hx,xy.trans (yz.trans hz)⟩)
    (mem_Ioo.mpr ⟨hx.trans xy,yz.trans hz⟩)
    (mem_Ioo.mpr ⟨(hx.trans xy).trans yz,hz⟩)
    xy.ne (xy.trans yz).ne yz.ne (by ring)

end OMA.R_oeis_a099501_R1_H2_R3
