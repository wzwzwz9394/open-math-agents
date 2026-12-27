import OMAReductions.R_Erdos1093_erdos_1093_parts_ii_R1

-- Credit: @PythonProgrammer77

/-! Erdős, Lacampagne and Selfridge's single-position divisor argument can
be applied at two positions simultaneously. The product then determines
the two terms as the roots of a quadratic with prescribed difference. -/

namespace OMA.R_Erdos1093_erdos_1093_parts_ii_R1_H1_R1

/-- For a binomial coefficient having no prime factor at most k, the two
specified numerator terms are smooth exactly when their product divides
the coefficient obtained by marking both positions. This coefficient is
at most k(k-1) times the (k-2)nd power of three. -/
def H1 : Prop := ∀ n k i j : ℕ, k ≤ n → i < j → j < k →
    (∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p) →
    let Q := (k * (k-1).choose i) * ((k-i-1) * (k-i-1-1).choose (j-i-1))
    ((n-i ∈ Nat.smoothNumbers (k+1) ∧ n-j ∈ Nat.smoothNumbers (k+1)) ↔
      (n-i)*(n-j) ∣ Q) ∧ Q ≤ k*(k-1)*3^(k-2)

/-- For each width, enumerate pairs of indices and divisors of their
coefficient. A square discriminant recovers the only possible top entry.
Finiteness over the widths is the remaining arithmetic question. -/
def H2 : Prop := { k : ℕ | ∃ i j v : ℕ, i < j ∧ j < k ∧
    v ∈ ((k * (k-1).choose i) * ((k-i-1) * (k-i-1-1).choose (j-i-1))).divisors ∧
    v ≤ k*(k-1)*3^(k-2) ∧ IsSquare ((j-i)^2 + 4*v) ∧
    let n := j + (Nat.sqrt ((j-i)^2 + 4*v) - (j-i))/2
    2*k ≤ n ∧ (∀ p : ℕ, p.Prime → p ∣ n.choose k → k < p) ∧
      ∀ h : ℕ, h < k → h ≠ i → h ≠ j → ∃ p : ℕ, p.Prime ∧ k < p ∧ p ∣ n-h }.Finite

private theorem ordered_pair {F : Finset ℕ} (hc : F.card = 2) :
    ∃ i j : ℕ, i < j ∧ F = {i,j} := by
  obtain ⟨i,j,hne,rfl⟩ := Finset.card_eq_two.mp hc
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨i,j,h,rfl⟩
  · exact ⟨j,i,h,Finset.pair_comm _ _⟩

private theorem recover_product {d v : ℕ} (hs : IsSquare (d^2+4*v)) :
    let a := (Nat.sqrt (d^2+4*v)-d)/2
    a*(a+d) = v := by
  obtain ⟨b,hb⟩ := hs
  have he : d^2+4*v = b^2 := by simpa only [pow_two] using hb
  have hdb : d ≤ b := by
    by_contra! h
    nlinarith [Nat.mul_self_lt_mul_self h]
  have sqmod (t : ℕ) : t^2%2 = t%2 := by
    rw [pow_two,Nat.mul_mod]
    have ht := Nat.mod_lt t (by decide : 0<2)
    interval_cases e : t%2 <;> decide
  have hp : d%2=b%2 := by
    calc
      d%2 = d^2%2 := (sqmod d).symm
      _ = (d^2+4*v)%2 := by omega
      _ = b^2%2 := congrArg (fun t : ℕ => t%2) he
      _ = b%2 := sqmod b
  rw [he,Nat.sqrt_eq']
  let a := (b-d)/2
  have hroot : b = 2*a+d := by dsimp [a]; omega
  change a*(a+d) = v
  rw [hroot] at he
  nlinarith

theorem main : H1 → H2 → OMA.R_Erdos1093_erdos_1093_parts_ii_R1.H1 := by
  intro hjoint hfinite
  unfold OMA.R_Erdos1093_erdos_1093_parts_ii_R1.H1
  unfold H2 at hfinite
  convert hfinite using 1
  ext k
  constructor
  · rintro ⟨n, hn, hdef, hrough⟩
    let F := (Finset.range k).filter fun h => n-h ∈ Nat.smoothNumbers (k+1)
    have hc : F.card = 2 := hdef
    obtain ⟨i,j,hij,hF⟩ := ordered_pair hc
    have him : i ∈ F := by rw [hF]; simp
    have hjm : j ∈ F := by rw [hF]; simp
    have hi := Finset.mem_filter.mp him
    have hj := Finset.mem_filter.mp hjm
    have hjk := Finset.mem_range.mp hj.1
    let d := j-i
    let a := n-j
    let v := (n-i)*(n-j)
    obtain ⟨hcrit,hbound⟩ := hjoint n k i j (by omega) hij hjk hrough
    have hprod := hcrit.mp ⟨hi.2,hj.2⟩
    have hpos : 0 < (k * (k-1).choose i) * ((k-i-1) * (k-i-1-1).choose (j-i-1)) :=
      Nat.mul_pos (Nat.mul_pos (by omega) (Nat.choose_pos (by omega)))
        (Nat.mul_pos (by omega) (Nat.choose_pos (by omega)))
    have hai : n-i = a+d := by dsimp [a,d]; omega
    have hsq : d^2 + 4*v = (2*a+d)^2 := by
      dsimp only [v]; rw [hai]; change d^2+4*((a+d)*a) = _; ring
    have hrec : j + (Nat.sqrt (d^2 + 4*v) - d)/2 = n := by
      rw [hsq, Nat.sqrt_eq']; dsimp only [a,d]; omega
    refine ⟨i,j,v,hij,hjk,Nat.mem_divisors.mpr ⟨hprod,hpos.ne'⟩,
      (Nat.le_of_dvd hpos hprod).trans hbound,
      ⟨2*a+d, by simpa only [pow_two] using hsq⟩, ?_⟩
    change 2*k ≤ j+(Nat.sqrt (d^2+4*v)-d)/2 ∧ _
    rw [hrec]
    refine ⟨hn,hrough,?_⟩
    intro h hhk hhi hhj
    by_contra! hnone
    have hs : n-h ∈ Nat.smoothNumbers (k+1) := by
      apply Nat.mem_smoothNumbers'.mpr
      intro p hp hpd
      by_contra! hle
      exact hnone p hp (by omega) hpd
    have hm : h ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hhk,hs⟩
    rw [hF] at hm
    simp [hhi,hhj] at hm
  · rintro ⟨i,j,v,hij,hjk,hv,_,hs,hdata⟩
    let d := j-i
    let a := (Nat.sqrt (d^2+4*v)-d)/2
    let n := j+a
    obtain ⟨hn,hrough,hrest⟩ := hdata
    change 2*k ≤ n at hn
    have hpair := recover_product (d := d) (v := v) hs
    change a*(a+d) = v at hpair
    have hni : n-i = a+d := by dsimp only [n,d]; omega
    have hnj : n-j = a := by dsimp only [n]; omega
    have hprod : (n-i)*(n-j) ∣
        (k * (k-1).choose i) * ((k-i-1) * (k-i-1-1).choose (j-i-1)) := by
      rw [hni,hnj,mul_comm,hpair]
      exact (Nat.mem_divisors.mp hv).1
    obtain ⟨his,hjs⟩ := (hjoint n k i j (by omega) hij hjk hrough).1.mpr hprod
    refine ⟨n,hn,?_,hrough⟩
    let F := (Finset.range k).filter fun h => n-h ∈ Nat.smoothNumbers (k+1)
    have hf : F = {i,j} := by
      ext h
      constructor
      · intro hm
        have hh := Finset.mem_filter.mp hm
        by_contra hnot
        simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hnot
        obtain ⟨p,hp,hkp,hpdh⟩ := hrest h (Finset.mem_range.mp hh.1) hnot.1 hnot.2
        have hpk := Nat.mem_smoothNumbers'.mp hh.2 p hp hpdh
        omega
      · intro hm
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hij.trans hjk),his⟩
        · obtain rfl := Finset.mem_singleton.mp hm
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjk,hjs⟩
    change F.card = 2
    simp [hf,hij.ne]

end OMA.R_Erdos1093_erdos_1093_parts_ii_R1_H1_R1
