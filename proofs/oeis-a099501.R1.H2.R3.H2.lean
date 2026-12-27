import OMAReductions.R_oeis_a099501_R1_H2_R3

-- Credit: @thematthewdunlop-cpu

/-!
Given a triple with z even, the squarefree parts of x and y uniquely
determine that of z/2. Write the first two as ab and ac where a is
their gcd. Then bc is squarefree and is the part for z/2. Each vertex
divides a difference and two of the three differences sum to the third.
-/

open Finset OMA.R_oeis_a099501_R1_H2_R3

namespace IntervalTriangles

private lemma no_square (n t : ℕ) : t^2 ∉ Ioo (n^2) ((n+1)^2) := by
  rw [mem_Ioo]
  rintro ⟨h,h'⟩
  rcases le_or_gt t n with htn|htn
  · exact h.not_ge (Nat.pow_le_pow_left htn _)
  · exact h'.not_ge (Nat.pow_le_pow_left htn _)

private lemma small {n x y z a b c : ℕ}
    (hx : x ∈ Ioo (n^2) ((n+1)^2)) (hy : y ∈ Ioo (n^2) ((n+1)^2))
    (hz : z ∈ Ioo (n^2) ((n+1)^2)) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (ax : a ∣ x) (ay : a ∣ y) (bx : b ∣ x) (bz : b ∣ z)
    (cy : c ∣ y) (cz : c ∣ z) : min a (min b c) < n := by
  have xy : x+a ≤ y ∨ y+a ≤ x := by
    rcases lt_or_gt_of_ne hxy with h|h
    · exact .inl (diff_size hx hy h ax ay).1
    · exact .inr (diff_size hy hx h ay ax).1
  have xz : x+b ≤ z ∨ z+b ≤ x := by
    rcases lt_or_gt_of_ne hxz with h|h
    · exact .inl (diff_size hx hz h bx bz).1
    · exact .inr (diff_size hz hx h bz bx).1
  have yz : y+c ≤ z ∨ z+c ≤ y := by
    rcases lt_or_gt_of_ne hyz with h|h
    · exact .inl (diff_size hy hz h cy cz).1
    · exact .inr (diff_size hz hy h cz cy).1
  rw [mem_Ioo] at hx hy hz
  have h : (n+1)^2 = n^2 + 2*n+1 := by ring
  omega

private lemma extract {x y z m : ℕ} (hx : 0 < x) (hy : 0 < y)
    (he : x*y*z = 2*m^2) (hz : 2 ∣ z) :
    ∃ a b c u v w : ℕ, Squarefree (a*b) ∧ Squarefree (a*c) ∧ Squarefree (b*c) ∧
      x = a*b*u^2 ∧ y = a*c*v^2 ∧ z = 2*b*c*w^2 := by
  obtain ⟨z,rfl⟩ := hz
  obtain ⟨i,u,hi,hu,ei,si⟩ := Nat.sq_mul_squarefree_of_pos hx
  obtain ⟨j,v,hj,hv,ej,sj⟩ := Nat.sq_mul_squarefree_of_pos hy
  let a := i.gcd j
  let b := i/a
  let c := j/a
  have ha : 0 < a := Nat.gcd_pos_of_pos_left _ hi
  have eb : a*b = i := Nat.mul_div_cancel' (Nat.gcd_dvd_left i j)
  have ec : a*c = j := Nat.mul_div_cancel' (Nat.gcd_dvd_right i j)
  have sb : Squarefree (a*b) := eb.symm ▸ si
  have sc : Squarefree (a*c) := ec.symm ▸ sj
  have hbc : Nat.Coprime b c := Nat.coprime_div_gcd_div_gcd (m := i) (n := j) ha
  have st : Squarefree (b*c) :=
    (Nat.squarefree_mul hbc).mpr ⟨sb.of_mul_right,sc.of_mul_right⟩
  obtain ⟨w,ew⟩ := peel (m := m) (v := z) st
      (show 0 < a*u*v from mul_pos (mul_pos ha hu) hv) (by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < (2 : ℕ))
    rw [← he, ← ei, ← ej, ← eb, ← ec]
    ring)
  exact ⟨a,b,c,u,v,w,sb,sc,st, by rw [eb, mul_comm i, ei], by rw [ec, mul_comm j, ej],
    by rw [ew]; ring⟩

private lemma forward {n x y z m : ℕ}
    (hn : ¬ ∃ r : ℕ, 2*r^2 ∈ Ioo (n^2) ((n+1)^2))
    (hx : x ∈ Ioo (n^2) ((n+1)^2)) (hy : y ∈ Ioo (n^2) ((n+1)^2))
    (hz : z ∈ Ioo (n^2) ((n+1)^2)) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (he : x*y*z = 2*m^2) (hz2 : 2 ∣ z) :
    let hit := fun d : ℕ => ∃ t : ℕ, d*t^2 ∈ Ioo (n^2) ((n+1)^2)
    ∃ a b c : ℕ, a < 2*n ∧ b < 2*n ∧ c < 2*n ∧ min a (min b c) < n ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      Squarefree (a*b) ∧ Squarefree (a*c) ∧ Squarefree (b*c) ∧
      hit (a*b) ∧ hit (a*c) ∧ hit (2*b*c) := by
  obtain ⟨a,b,c,u,v,w,sb,sc,st,rfl,rfl,rfl⟩ :=
    extract (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioo.mp hx).1)
      (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioo.mp hy).1) he hz2
  have ax : a ∣ a*b*u^2 := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have ay : a ∣ a*c*v^2 := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have bx : b ∣ a*b*u^2 := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have bz : b ∣ 2*b*c*w^2 := dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have cy : c ∣ a*c*v^2 := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have cz : c ∣ 2*b*c*w^2 := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  refine ⟨a,b,c,vertex_bound hx hy hxy ax ay,vertex_bound hx hz hxz bx bz,
    vertex_bound hy hz hyz cy cz,small hx hy hz hxy hxz hyz ax ay bx bz cy cz,
    ?_,?_,?_,sb,sc,st,⟨u,hx⟩,⟨v,hy⟩,⟨w,hz⟩⟩
  · rintro rfl
    apply no_square n (a*u)
    rwa [mul_pow, sq a]
  · rintro rfl
    apply no_square n (a*v)
    rwa [mul_pow, sq a]
  · rintro rfl
    apply hn
    exact ⟨b*w, by rwa [show 2*(b*w)^2 = 2*b*b*w^2 by ring]⟩

private lemma unrepeated {n x y m : ℕ}
    (hn : ¬ ∃ r : ℕ, 2*r^2 ∈ Ioo (n^2) ((n+1)^2))
    (hx : x ∈ Ioo (n^2) ((n+1)^2)) (hy : y ∈ Ioo (n^2) ((n+1)^2))
    (he : x*x*y = 2*m^2) : False := by
  obtain ⟨r,hr⟩ := peel (d := 2) (v := y) (m := 2*m) Nat.prime_two.squarefree
    (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioo.mp hx).1) (by
      rw [show x^2 * (2*y) = 2*(x*x*y) by ring, he]
      ring)
  exact hn ⟨r, hr ▸ hy⟩

end IntervalTriangles

open IntervalTriangles

theorem OMA.solution : OMA.R_oeis_a099501_R1_H2_R3.H2 := by
  intro n _
  dsimp only
  intro hn
  constructor
  · rintro ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz,m,he⟩
    rcases Nat.prime_two.dvd_mul.mp (show 2 ∣ x*y*z from ⟨_,he⟩) with h|h
    · rcases Nat.prime_two.dvd_mul.mp h with h|h
      · exact forward (m := m) hn hy hz hx hyz hxy.symm hxz.symm
          (by rw [← he]; ring) h
      · exact forward (m := m) hn hx hz hy hxz hxy hyz.symm
          (by rw [← he]; ring) h
    · exact forward hn hx hy hz hxy hxz hyz he h
  · rintro ⟨a,b,c,_,_,_,_,_,_,_,_,_,_,⟨u,hu⟩,⟨v,hv⟩,⟨w,hw⟩⟩
    have he : a*b*u^2*(a*c*v^2)*(2*b*c*w^2) = 2*(a*b*c*u*v*w)^2 := by ring
    refine ⟨_,hu,_,hv,_,hw,?_,?_,?_,_,he⟩
    · intro e
      rw [e] at he
      exact unrepeated hn hv hw he
    · intro e
      rw [e, mul_right_comm] at he
      exact unrepeated hn hw hv he
    · intro e
      rw [e, mul_assoc, mul_comm (a*b*u^2)] at he
      exact unrepeated hn hw hu he
