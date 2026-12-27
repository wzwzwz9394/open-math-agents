import OMAReductions.R_mo_486998_R1

-- Credit: @sunidhiashtekar. Recover the numerator using the inverse of h' modulo h.
open Polynomial

theorem OMA.solution : OMA.R_mo_486998_R1.H2 := by
  intro h p hm hp hs hr
  obtain ⟨u,v,huv⟩ := hs
  let a := (-v*p) % h
  let t := (-v*p) / h
  have hmod : a + h*t = -v*p := EuclideanDomain.mod_add_div _ _
  have ha : a.natDegree < h.natDegree := natDegree_mod_lt _ hm.ne'
  have hdiv : h ∣ p + a*h.derivative := by
    refine ⟨u*p-t*h.derivative, ?_⟩
    linear_combination h.derivative * hmod - p * huv
  obtain ⟨j,hj⟩ := hdiv
  let k := j-a.derivative
  have hk : p + a*h.derivative - a.derivative*h = h*k := by
    dsimp [k]; linear_combination hj
  have hd := congrArg (fun q : ℚ[X] => q.derivative) hk
  simp only [derivative_sub, derivative_add, derivative_mul] at hd
  obtain ⟨b,hb⟩ := hr
  have hsq : h ∣ h.derivative * (h.derivative * k) := by
    refine ⟨b + j*h.derivative.derivative - h.derivative*(a.derivative.derivative+k.derivative), ?_⟩
    linear_combination hb + h.derivative.derivative*hj - h.derivative*hd
  have hc : IsCoprime h h.derivative := ⟨u,v,huv⟩
  obtain ⟨l,hl⟩ := hc.dvd_of_dvd_mul_left (hc.dvd_of_dvd_mul_left hsq)
  have hwhole : h^2 ∣ p + a*h.derivative - a.derivative*h := by
    exact ⟨l, by rw [hk,hl]; ring⟩
  have ha' := natDegree_derivative_le a
  have hh' := natDegree_derivative_le h
  have hp1 := natDegree_mul_le (p := a) (q := h.derivative)
  have hp2 := natDegree_mul_le (p := a.derivative) (q := h)
  have hsmall : (p + a*h.derivative - a.derivative*h).natDegree < (h^2).natDegree := by
    rw [natDegree_pow]
    apply lt_of_le_of_lt (natDegree_sub_le _ _)
    apply max_lt <;> try omega
    apply lt_of_le_of_lt (natDegree_add_le _ _)
    omega
  have hz := eq_zero_of_dvd_of_natDegree_lt hwhole hsmall
  exact ⟨a,ha,by linear_combination -hz⟩
