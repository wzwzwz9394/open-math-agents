import OMAReductions.R_oeis_a283239_R1_H1_R1_H2_R1

/-!
# A283239: a bounded sieve for the quartic shift

For the existence branch of Sun's OEIS A283239 (after #382554),
write T = 24n+1 and remove the factors of five from 5T−24t⁴.
A Jacobi symbol accounts for the largest prime, leaving only sixteen
residue classes strictly below the square root. The shift condition
is stable under multiplication of T by fourth powers.
-/

namespace OMA.R_oeis_a283239_R1_H1_R1_H2_R1_H1_R1

lemma coprime30 {m : ℕ} (h2 : ¬ 2 ∣ m) (h3 : ¬ 3 ∣ m) (h5 : ¬ 5 ∣ m) :
    m.Coprime 30 := by
  rw [show 30 = 2*(3*5) by decide, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
  exact ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm,
    (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm,
    (Nat.prime_five.coprime_iff_not_dvd.mpr h5).symm⟩

lemma negative (m : ℕ) (hc : m.Coprime 30) :
    jacobiSym (-30) m = -1 ↔ m%120 ∈ ([7, 19, 41, 53, 61, 71, 73, 77, 83, 89, 91, 97, 103, 107, 109, 119] : List ℕ) := by
  have ho := Nat.coprime_two_right.mp
    (hc.coprime_dvd_right (by decide : 2 ∣ 30))
  rw [jacobiSym.mod_right (-30) ho]
  change jacobiSym (-30) (m%120) = -1 ↔ _
  have h : ∀ i : Fin 120, i.val.Coprime 30 →
      i.val ∈ ([1, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 49, 53, 59, 61, 67, 71, 73, 77, 79, 83, 89, 91, 97, 101, 103, 107, 109, 113, 119] : List ℕ) := by decide +kernel
  have hm : (m%120).Coprime 30 := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_comm,Nat.gcd_rec,
      Nat.mod_mod_of_dvd m (by decide : 30 ∣ 120),← Nat.gcd_rec]
    exact hc.symm.gcd_eq_one
  have he := h ⟨m%120,Nat.mod_lt _ (by decide)⟩ hm
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> norm_num

lemma prime_char (p : ℕ) (hp : p.Prime) (hc : p.Coprime 30) :
    (∃ r : ℤ, (p : ℤ) ∣ r^2 + 30) ↔ jacobiSym (-30) p = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  constructor
  · rintro ⟨r,hr⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hr
    push_cast at hr
    have hs : IsSquare ((-30 : ℤ) : ZMod p) :=
      ⟨r,by push_cast;rw [← sq];exact (eq_neg_of_add_eq_zero_left hr).symm⟩
    have hg : (-30 : ℤ).gcd p = 1 := hc.symm.gcd_eq_one
    exact (jacobiSym.eq_one_or_neg_one hg).resolve_right
      (fun h => ZMod.nonsquare_of_jacobiSym_eq_neg_one h hs)
  · intro h
    obtain ⟨r,hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one h
    refine ⟨r.val,?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast at hr ⊢
    rw [ZMod.natCast_zmod_val,sq,← hr,neg_add_cancel]

lemma odd_dvd {m p : ℕ} (h : Odd (m.factorization p)) : p ∣ m := by
  exact Nat.dvd_of_factorization_pos (by obtain ⟨k,hk⟩ := h; omega)

lemma prod_char (m : ℕ) (hc : m.Coprime 30)
    (h : ∀ p : ℕ, p.Prime → Odd (m.factorization p) → jacobiSym (-30) p = 1) :
    jacobiSym (-30) m = 1 := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => exact jacobiSym.zero_right _
  | prime_pow p n hp =>
    rw [jacobiSym.pow_right]
    rcases Nat.even_or_odd n with ⟨k,rfl⟩ | ho
    · by_cases hk : k = 0
      · simp [hk]
      have hd : p ∣ p^(k+k) := dvd_pow_self p (by omega)
      have hg : (-30 : ℤ).gcd p = 1 := (hc.coprime_dvd_left hd).symm.gcd_eq_one
      rw [← two_mul,pow_mul,jacobiSym.sq_one hg,one_pow]
    · have hf := h p hp (by
        rw [Nat.factorization_pow,Finsupp.smul_apply,hp.factorization_self,smul_eq_mul,mul_one]
        exact ho)
      rw [hf,one_pow]
  | coprime a b ha hb hab ia ib =>
    rw [Nat.factorization_mul (by omega : a ≠ 0) (by omega : b ≠ 0)] at h
    rw [jacobiSym.mul_right' _ (by omega : a ≠ 0) (by omega : b ≠ 0)]
    have h1 : jacobiSym (-30) a = 1 := by
      apply ia (hc.coprime_dvd_left (dvd_mul_right a b))
      intro p hp ho
      have hnd : ¬p ∣ b := fun h' => hp.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd (odd_dvd ho) h')
      exact h p hp (by rw [Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hnd,add_zero];exact ho)
    rw [h1,one_mul]
    apply ib (hc.coprime_dvd_left (dvd_mul_left b a))
    intro p hp ho
    have hnd : ¬p ∣ a := fun h' => hp.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd h' (odd_dvd ho))
    exact h p hp (by rw [Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hnd,zero_add];exact ho)


lemma global_char (m : ℕ) (hc : m.Coprime 30) (hm : m%24 = 1 ∨ m%24 = 5) :
    jacobiSym (-30) m = 1 ↔ m%5 = 1 ∨ m%5 = 4 := by
  have h5 := Nat.prime_five.coprime_iff_not_dvd.mp
    (hc.coprime_dvd_right (by decide : 5 ∣ 30)).symm
  have hg : (-30 : ℤ).gcd m = 1 := hc.symm.gcd_eq_one
  have h : jacobiSym (-30) m = 1 ↔ ¬ jacobiSym (-30) m = -1 := by
    rcases jacobiSym.eq_one_or_neg_one hg with e|e <;> rw [e] <;> decide
  rw [h,negative m hc]
  have ht : m%120 ∈ ([1, 5, 25, 29, 49, 53, 73, 77, 97, 101] : List ℕ) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with e|e|e|e|e|e|e|e|e|e <;> rw [e] <;> norm_num <;> omega

/-- At most one divisor prime can exceed the square root. Multiplicativity
then determines its character from that of the whole number. -/
theorem bounded_test (m : ℕ) (hm : 0 < m) (hs : Squarefree m)
    (hc : m.Coprime 30) (hr : m%24 = 1 ∨ m%24 = 5) :
    (∀ p : ℕ, p.Prime → p ∣ m → ∃ r : ℤ, (p : ℤ) ∣ r^2+30) ↔
    (m%5 = 1 ∨ m%5 = 4) ∧
    ∀ p : ℕ, p.Prime → p^2 < m → p%120 ∈ ([7, 19, 41, 53, 61, 71, 73, 77, 83, 89, 91, 97, 103, 107, 109, 119] : List ℕ) → ¬ p ∣ m := by
  constructor
  · intro hall
    have h1 (p : ℕ) (hp : p.Prime) (hd : p ∣ m) :=
      (prime_char p hp (hc.coprime_dvd_left hd)).mp (hall p hp hd)
    refine ⟨(global_char m hc hr).mp (prod_char m hc fun p hp ho => h1 p hp (odd_dvd ho)),?_⟩
    intro p hp _ hbad hd
    have hn := (negative p (hc.coprime_dvd_left hd)).mpr hbad
    have := h1 p hp hd
    omega
  · rintro ⟨h5,test⟩ p hp hd
    have small (q : ℕ) (hq : q.Prime) (hdq : q ∣ m) (hl : q^2 < m) :
        jacobiSym (-30) q = 1 := by
      have hco := hc.coprime_dvd_left hdq
      exact (jacobiSym.eq_one_or_neg_one (show (-30 : ℤ).gcd q = 1 from hco.symm.gcd_eq_one)).resolve_right
        (fun h => test q hq hl ((negative q hco).mp h) hdq)
    apply (prime_char p hp (hc.coprime_dvd_left hd)).mpr
    by_cases hl : p^2 < m
    · exact small p hp hd hl
    have hne : p^2 ≠ m := by
      intro he
      exact (Nat.squarefree_iff_prime_squarefree.mp hs p hp) (by rw [← he,sq])
    have hj := (global_char m hc hr).mpr h5
    obtain ⟨k,rfl⟩ := hd
    have hk : 0 < k := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hm;omega)
    have hgt : p*k < p*p := by rw [← sq];omega
    have hlt : k < p := by by_contra! h; nlinarith
    have hjk : jacobiSym (-30) k = 1 := by
      apply prod_char k (hc.coprime_dvd_left (dvd_mul_left k p))
      intro q hq ho
      have hdq := odd_dvd ho
      apply small q hq (dvd_mul_of_dvd_right hdq _)
      nlinarith [Nat.le_of_dvd hk hdq]
    rw [jacobiSym.mul_right' _ hp.ne_zero hk.ne',hjk,mul_one] at hj
    exact hj


lemma mod24 (a : ℕ) (h2 : ¬ 2 ∣ a) (h3 : ¬ 3 ∣ a) : a^2%24 = 1 := by
  rw [Nat.pow_mod]
  have h : a%24 < 24 := Nat.mod_lt _ (by decide)
  interval_cases he : a%24 <;> norm_num <;> omega

lemma decompose (M : ℕ) (hm : 0 < M) :
    ∃ d e m : ℕ, (e = 1 ∨ e = 5) ∧ Squarefree m ∧ ¬ 5 ∣ m ∧ M = d^2*(e*m) := by
  obtain ⟨a,d,_,_,rfl,ha⟩ := Nat.sq_mul_squarefree_of_pos hm
  by_cases h : 5 ∣ a
  · obtain ⟨m,rfl⟩ := h
    refine ⟨d,5,m,Or.inr rfl,ha.squarefree_of_dvd (dvd_mul_left m 5),?_,rfl⟩
    intro hd
    exact Nat.squarefree_iff_prime_squarefree.mp ha 5 Nat.prime_five (mul_dvd_mul_left 5 hd)
  · exact ⟨d,1,a,Or.inl rfl,ha,h,by simp⟩

theorem kernel_test (M d e m : ℕ) (hM : M%24 = 1) (he : e = 1 ∨ e = 5)
    (hs : Squarefree m) (h5 : ¬ 5 ∣ m) (heq : M = d^2*(e*m)) :
    (∀ p : ℕ, p.Prime → Odd (M.factorization p) → ∃ r : ℤ, (p : ℤ) ∣ r^2+30) ↔
    (m%5 = 1 ∨ m%5 = 4) ∧ ∀ p : ℕ, p.Prime → p^2 < m → p%120 ∈ ([7, 19, 41, 53, 61, 71, 73, 77, 83, 89, 91, 97, 103, 107, 109, 119] : List ℕ) → ¬ p ∣ m := by
  have hd : 0 < d := Nat.pos_of_ne_zero (by intro h; rw [heq,h] at hM; norm_num at hM)
  have hm := Nat.pos_of_ne_zero hs.ne_zero
  have he' : 0 < e := by omega
  have nd : d ∣ M := by rw [heq,sq];exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have nm : m ∣ M := by rw [heq];exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hc := coprime30 (m := m) (fun h => by have := dvd_trans h nm;omega)
    (fun h => by have := dvd_trans h nm;omega) h5
  have hd24 := mod24 d (fun h => by have := dvd_trans h nd;omega)
    (fun h => by have := dvd_trans h nd;omega)
  have hr : m%24 = 1 ∨ m%24 = 5 := by
    rw [heq,Nat.mul_mod,hd24,one_mul,Nat.mod_mod] at hM
    rcases he with rfl|rfl <;> omega
  rw [← bounded_test m hm hs hc hr]
  have val (p : ℕ) (hp : p.Prime) (hn : p ≠ 5) :
      M.factorization p = 2*d.factorization p + m.factorization p := by
    have hne : ¬p ∣ e := by
      rcases he with rfl|rfl
      · exact hp.not_dvd_one
      · rwa [Nat.prime_dvd_prime_iff_eq hp Nat.prime_five]
    rw [heq,Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul he'.ne' hm.ne',Nat.factorization_pow,Finsupp.add_apply,
      Finsupp.smul_apply,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hne,
      zero_add,smul_eq_mul]
  constructor
  · intro h p hp hpm
    apply h p hp
    rw [val p hp (by intro he;subst p; contradiction),Nat.factorization_eq_one_of_squarefree hs hp hpm]
    exact ⟨_,rfl⟩
  · intro h p hp ho
    by_cases hn : p = 5
    · subst p
      exact ⟨0,by norm_num⟩
    apply h p hp
    by_contra hnd
    rw [val p hp hn,Nat.factorization_eq_zero_of_not_dvd hnd] at ho
    obtain ⟨k,hk⟩ := ho
    omega


lemma full_test (T : ℕ) (hT : T%24 = 1) :
    (∃ t M : ℕ, 0 < M ∧ M + 120*t^4 = 25*T ∧
      ∀ p : ℕ, p.Prime → Odd (M.factorization p) → ∃ r : ℤ, (p : ℤ) ∣ r^2+30) ↔
    ∃ t d e m : ℕ, (e = 1 ∨ e = 5) ∧ Squarefree m ∧ (m%5 = 1 ∨ m%5 = 4) ∧
      d^2*(e*m) + 120*t^4 = 25*T ∧
      ∀ p : ℕ, p.Prime → p^2 < m → p%120 ∈ ([7, 19, 41, 53, 61, 71, 73, 77, 83, 89, 91, 97, 103, 107, 109, 119] : List ℕ) → ¬ p ∣ m := by
  constructor
  · rintro ⟨t,M,hM,he,h⟩
    obtain ⟨d,e,m,he',hs,h5,hd⟩ := decompose M hM
    obtain ⟨hr,ht⟩ := (kernel_test M d e m (by omega) he' hs h5 hd).mp h
    exact ⟨t,d,e,m,he',hs,hr,by omega,ht⟩
  · rintro ⟨t,d,e,m,he,hs,h5,hd,ht⟩
    exact ⟨t,d^2*(e*m),by omega,hd,
      (kernel_test _ d e m (by omega) he hs (by omega) rfl).mpr ⟨h5,ht⟩⟩

lemma square_mod (x : ℕ) : (5 ∣ x ∧ x^2%5 = 0) ∨ x^2%5 = 1 ∨ x^2%5 = 4 := by
  rw [Nat.pow_mod]
  have h : x%5 < 5 := Nat.mod_lt _ (by decide)
  interval_cases he : x%5 <;> norm_num
  omega

lemma residue_product (d m : ℕ) (hd : ¬5 ∣ d) :
    (d^2*m)%5 = 1 ↔ m%5 = 1 ∧ d^2%5 = 1 ∨ m%5 = 4 ∧ d^2%5 = 4 := by
  rw [Nat.mul_mod]
  rcases square_mod d with h|h|h
  · exact (hd h.1).elim
  · rw [h]; omega
  · rw [h]; omega

lemma unit_shift (T t d e m : ℕ) (hT : T%5 = 2 ∨ T%5 = 3)
    (he : e = 1 ∨ e = 5) (hm : m%5 = 1 ∨ m%5 = 4)
    (hd : d^2*(e*m)+120*t^4 = 25*T) :
    ¬5 ∣ t ∧ e = 5 := by
  have hdiv : 5 ∣ d → False := by
    rintro ⟨k,rfl⟩
    have h5 : 5 ∣ t^4 := by rw [mul_pow,mul_assoc] at hd; omega
    obtain ⟨j,rfl⟩ := Nat.prime_five.dvd_of_dvd_pow h5
    have h : k^2*(e*m)+3000*j^4 = T := by linarith
    rcases he with rfl|rfl
    · rw [one_mul] at h
      have hh := Nat.mul_mod (k^2) m 5
      rcases square_mod k with ⟨_,hk⟩|hk|hk <;> rcases hm with hm|hm <;>
        rw [hk,hm] at hh <;> norm_num at hh <;> omega
    · rw [← mul_assoc,mul_comm _ 5,mul_assoc] at h
      omega
  have h5 : e = 5 := by
    rcases he with rfl|rfl
    · rw [one_mul] at hd
      have := (Nat.prime_five.dvd_mul.mp (show 5 ∣ d^2*m by omega)).resolve_right (by omega)
      exact (hdiv (Nat.prime_five.dvd_of_dvd_pow this)).elim
    · rfl
  refine ⟨?_,h5⟩
  intro h
  have ht : 5 ∣ t^4 := dvd_pow h (by decide)
  rw [h5,← mul_assoc,mul_comm _ 5,mul_assoc] at hd
  have := (Nat.prime_five.dvd_mul.mp (show 5 ∣ d^2*m by omega)).resolve_right (by omega)
  exact hdiv (Nat.prime_five.dvd_of_dvd_pow this)

/-- At nonsquare residues modulo five neither a power of five
nor an extra character test is needed. -/
lemma short_test (T : ℕ) (hT : T%24 = 1) (hr : T%5 = 2 ∨ T%5 = 3) :
    (∃ t M : ℕ, 0 < M ∧ M + 120*t^4 = 25*T ∧
      ∀ p : ℕ, p.Prime → Odd (M.factorization p) → ∃ r : ℤ, (p : ℤ) ∣ r^2+30) ↔
    ∃ t d m : ℕ, ¬ 5 ∣ t ∧ Squarefree m ∧ d^2*m + 24*t^4 = 5*T ∧
      ∀ p : ℕ, p.Prime → p^2 < m → p%120 ∈ ([7, 19, 41, 53, 61, 71, 73, 77, 83, 89, 91, 97, 103, 107, 109, 119] : List ℕ) → ¬ p ∣ m := by
  rw [full_test T hT]
  constructor
  · rintro ⟨t,d,e,m,he,hs,h5,hd,ht⟩
    obtain ⟨h,rfl⟩ := unit_shift T t d e m hr he h5 hd
    exact ⟨t,d,m,h,hs,by linarith,ht⟩
  · rintro ⟨t,d,m,h,hs,hd,ht⟩
    have ht4 : t^4%5 = 1 := by
      rw [show t^4 = (t^2)^2 by ring,Nat.pow_mod]
      rcases (square_mod t).resolve_left (fun hh => h hh.1) with e|e <;> rw [e]
    have hu : (d^2*m)%5 = 1 := by omega
    have hn : ¬ 5 ∣ d := fun h => by
      have := dvd_mul_of_dvd_left (dvd_pow h (by decide : 2 ≠ 0)) m
      omega
    have := (residue_product d m hn).mp hu
    exact ⟨t,d,5,m,Or.inr rfl,hs,by omega,by linarith,ht⟩


/-- An initial segment is needed for fourth-power descent.
Each 17-bit word encodes t, u, v in 4, 6, 7 bits respectively. -/
lemma initial (T : ℕ) (hr : T%24 = 1) (ht : T ≤ 7201) :
    ∃ t M : ℕ, 0 < M ∧ M + 120*t^4 = 25*T ∧
      ∀ p : ℕ, p.Prime → Odd (M.factorization p) → ∃ r : ℤ, (p : ℤ) ∣ r^2+30 := by
  let code : ℕ := 0x14c812f292b849abc08e305708cf3461ae34c5076d8c750298634c21a60011944fc610d616ee0c15c669a33ca01728c7489ab8534c18e90b57067902bde033183b6411c231d119a50356ca78a13c226ad8cf0c678433c0092691f8455bc105408e7849308ec2334506ec829782686334219a00058c00c611cd13b01492820a4276018e60af6c52bc04e127aa0414449c230cf046f047281ea263612922849089da8124319210c900209e07de00b08818457b210cc18e2835585ea231c318e10c70018ae48dc186503750209830c237688ab6417ae4f4f056b9af5c5aa8104a052c83748a08470c506e90bb3c218630c218600411c45bc0f4c156b8a564208a0c5407668c10c6084304007a503b305e866bd406e78295888b82f48152b0a55c9d94035c14ab8b53c09b62f4500ee0bb2055a80f4217a00255846b62dc7332c83b141d8448d612ec837281d80075726e11ab484eae24d906e40ab449a940dc715688b1345a90435906e280b6418982dc310ec8370000b20bcc232b0b51417982c4a06a18b5085a8008d2152782b3498902bca05668b11c51a221d710ab89950188a0a4d13a91253c18842c40052609f44578a08cf026a02f0c57842bc004a68a928129848cd21aa025304f9e065115240ab1402a8074f05618ab08558004d1252281f3449a22a431465029000f98235122e78054846a228c811688a514118e27ca04a18a508528008c503a5017309186234f046000b3c099a274810e7819280f8a04cc1321197280f8427c00324097208e86274213a000b304298444a0322805304098264312e281900059405c312e109700029404c5026110b20488a04c212600110c4884244000a388b140686234211a000514058001c310e108700028000400
  have cert : ∀ i : Fin 301,
      let w := (code / 2^(17*i.val)) % 131072
      24*(w%16)^4 + 24*(w/16%64)^2 + 5*(w/1024)^2 = 120*i.val+5 := by
    unfold code
    decide +kernel
  let n := T/24
  have he : T = 24*n+1 := by unfold n; omega
  let w := (code / 2^(17*n)) % 131072
  let t := w%16
  let u := w/16%64
  let v := w/1024
  have h : 24*t^4+24*u^2+5*v^2 = 120*n+5 := cert ⟨n,by omega⟩
  let M := (5*v)^2+30*(2*u)^2
  have hc : M+120*t^4 = 25*T := by unfold M; linarith
  have hnorm : (5*(v : ℤ))^2+30*(2*(u : ℤ))^2 = M := by unfold M;push_cast;rfl
  exact ⟨t,M,by omega,hc,fun p hp ho =>
    OMA.R_oeis_a283239_R1_H1_R1_H2_R1.local_root p hp M _ _ hnorm ho⟩

theorem scale (T d : ℕ) (hd : 0 < d) (h : ∃ t M : ℕ, 0 < M ∧ M + 120*t^4 = 25*T ∧
      ∀ p : ℕ, p.Prime → Odd (M.factorization p) → ∃ r : ℤ, (p : ℤ) ∣ r^2+30) :
    ∃ t M : ℕ, 0 < M ∧ M + 120*t^4 = 25*(d^4*T) ∧
      ∀ p : ℕ, p.Prime → Odd (M.factorization p) → ∃ r : ℤ, (p : ℤ) ∣ r^2+30 := by
  obtain ⟨t,M,hm,he,ha⟩ := h
  refine ⟨d*t,d^4*M,by positivity,?_,?_⟩
  · linear_combination d^4*he
  intro p hp ho
  apply ha p hp
  rw [Nat.factorization_mul (by positivity) hm.ne',Nat.factorization_pow,
    Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at ho
  obtain ⟨k,hk⟩ := ho
  exact ⟨k-2*d.factorization p,by omega⟩


/-- For a shift prime to five, failure requires two different
inert primes, even if the residual has high prime powers. -/
theorem pair_of_failure (T t : ℕ) (hT : T%24 = 1) (ht : ¬ 5 ∣ t) (hl : 24*t^4 < 5*T)
    (fail : ¬ (∃ t M : ℕ, 0 < M ∧ M + 120*t^4 = 25*T ∧
      ∀ p : ℕ, p.Prime → Odd (M.factorization p) → ∃ r : ℤ, (p : ℤ) ∣ r^2+30)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
      p%120 ∈ ([7, 19, 41, 53, 61, 71, 73, 77, 83, 89, 91, 97, 103, 107, 109, 119] : List ℕ) ∧
      q%120 ∈ ([7, 19, 41, 53, 61, 71, 73, 77, 83, 89, 91, 97, 103, 107, 109, 119] : List ℕ) ∧
      p*q ∣ 5*T-24*t^4 := by
  let R := 5*T-24*t^4
  have hr : R+24*t^4 = 5*T := by unfold R; omega
  have ht4 : t^4%5 = 1 := by
    rw [show t^4 = (t^2)^2 by ring,Nat.pow_mod]
    rcases (square_mod t).resolve_left (fun hh => ht hh.1) with e|e <;> rw [e]
  obtain ⟨m,d,hm,hd,he,hs⟩ := Nat.sq_mul_squarefree_of_pos (show 0 < R by omega)
  have h5 : (d^2*m)%5 = 1 := by omega
  have hnd : ¬ 5 ∣ d := fun h => by
    have := dvd_mul_of_dvd_left (dvd_pow h (by decide : 2 ≠ 0)) m
    omega
  have hnm : m%5 = 1 ∨ m%5 = 4 := by
    have := (residue_product d m hnd).mp h5
    omega
  have h24 : (d^2*m)%24 = 5 := by omega
  have hdd : d ∣ d^2*m := dvd_mul_of_dvd_left (dvd_pow_self d (by decide : 2 ≠ 0)) _
  have hd24 := mod24 d (fun h => by have := dvd_trans h hdd;omega)
    (fun h => by have := dvd_trans h hdd;omega)
  rw [Nat.mul_mod,hd24,one_mul,Nat.mod_mod] at h24
  have hc := coprime30 (m := m) (by omega) (by omega) (by omega)
  have hj := (global_char m hc (Or.inr h24)).mpr hnm
  have hbad : ¬ (∀ p : ℕ, p.Prime → p^2 < m → p%120 ∈ ([7, 19, 41, 53, 61, 71, 73, 77, 83, 89, 91, 97, 103, 107, 109, 119] : List ℕ) → ¬ p ∣ m) := by
    intro h
    apply fail
    exact (full_test T hT).mpr ⟨t,d,5,m,Or.inr rfl,hs,hnm,by linarith,h⟩
  push Not at hbad
  obtain ⟨p,hp,_,hpbad,hpm⟩ := hbad
  have hjp := (negative p (hc.coprime_dvd_left hpm)).mpr hpbad
  obtain ⟨k,rfl⟩ := hpm
  have hk : k ≠ 0 := by intro h;rw [h,mul_zero] at hm;omega
  rw [jacobiSym.mul_right' _ hp.ne_zero hk,hjp] at hj
  obtain ⟨q,hq,hqk,hjq⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one
    (show jacobiSym (-30) k = -1 by linarith)
  have hpq : p ≠ q := by
    intro h
    subst q
    exact Nat.squarefree_iff_prime_squarefree.mp hs p hp (mul_dvd_mul_left p hqk)
  have hq' := hc.coprime_dvd_left (dvd_mul_of_dvd_right hqk p)
  refine ⟨p,q,hp,hq,hpq,hpbad,(negative q hq').mp hjq,?_⟩
  change p*q ∣ R
  rw [← he]
  exact dvd_mul_of_dvd_right (mul_dvd_mul_left p hqk) _


/-- In the nonsquare classes modulo five only unit shifts can work. -/
def H1 : Prop :=
  ∀ T : ℕ, 7201 < T → T%24 = 1 →
    (∀ d : ℕ, 1 < d → ¬ d^4 ∣ T) →
    (∀ t : ℕ, ¬ 5 ∣ t → 24*t^4 < 5*T →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
      p%120 ∈ ([7, 19, 41, 53, 61, 71, 73, 77, 83, 89, 91, 97, 103, 107, 109, 119] : List ℕ) ∧
      q%120 ∈ ([7, 19, 41, 53, 61, 71, 73, 77, 83, 89, 91, 97, 103, 107, 109, 119] : List ℕ) ∧
      p*q ∣ 5*T-24*t^4) →
    (T%5 = 2 ∨ T%5 = 3) →
    ∃ t d m : ℕ, ¬ 5 ∣ t ∧ Squarefree m ∧ d^2*m + 24*t^4 = 5*T ∧
      ∀ p : ℕ, p.Prime → p^2 < m → p%120 ∈ ([7, 19, 41, 53, 61, 71, 73, 77, 83, 89, 91, 97, 103, 107, 109, 119] : List ℕ) → ¬ p ∣ m

/-- In the other classes also allow shifts divisible by five. -/
def H2 : Prop :=
  ∀ T : ℕ, 7201 < T → T%24 = 1 →
    (∀ d : ℕ, 1 < d → ¬ d^4 ∣ T) →
    (∀ t : ℕ, ¬ 5 ∣ t → 24*t^4 < 5*T →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
      p%120 ∈ ([7, 19, 41, 53, 61, 71, 73, 77, 83, 89, 91, 97, 103, 107, 109, 119] : List ℕ) ∧
      q%120 ∈ ([7, 19, 41, 53, 61, 71, 73, 77, 83, 89, 91, 97, 103, 107, 109, 119] : List ℕ) ∧
      p*q ∣ 5*T-24*t^4) →
    (T%5 = 0 ∨ T%5 = 1 ∨ T%5 = 4) →
    ∃ t d e m : ℕ, (e = 1 ∨ e = 5) ∧ Squarefree m ∧ (m%5 = 1 ∨ m%5 = 4) ∧
      d^2*(e*m) + 120*t^4 = 25*T ∧
      ∀ p : ℕ, p.Prime → p^2 < m → p%120 ∈ ([7, 19, 41, 53, 61, 71, 73, 77, 83, 89, 91, 97, 103, 107, 109, 119] : List ℕ) → ¬ p ∣ m

theorem descend (h1 : H1) (h2 : H2) (T : ℕ) (hr : T%24 = 1) :
    ∃ t M : ℕ, 0 < M ∧ M + 120*t^4 = 25*T ∧
      ∀ p : ℕ, p.Prime → Odd (M.factorization p) → ∃ r : ℤ, (p : ℤ) ∣ r^2+30 := by
  induction T using Nat.strong_induction_on with
  | h T ih =>
    by_cases hlim : T ≤ 7201
    · exact initial T hr hlim
    by_cases hfree : ∀ d : ℕ, 1 < d → ¬ d^4 ∣ T
    · by_contra fail
      have hp := fun (t : ℕ) (ht : ¬ 5 ∣ t) (hl : 24*t^4 < 5*T) =>
        pair_of_failure T t hr ht hl fail
      by_cases ht : T%5 = 2 ∨ T%5 = 3
      · exact fail ((short_test T hr ht).mpr (h1 T (by omega) hr hfree hp ht))
      exact fail ((full_test T hr).mpr (h2 T (by omega) hr hfree hp (by omega)))
    push Not at hfree
    obtain ⟨d,hd,U,hU⟩ := hfree
    have hU' : 0 < U := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hU; omega)
    have hlt : U < T := by
      rw [hU]
      exact lt_mul_of_one_lt_left hU' (by have := Nat.pow_le_pow_left (show 2 ≤ d by omega) 4; omega)
    have hdd : d ∣ T := by rw [hU]; exact dvd_mul_of_dvd_left (dvd_pow_self d (by decide : 4 ≠ 0)) _
    have h24 := mod24 d (fun h => by have := dvd_trans h hdd; omega)
      (fun h => by have := dvd_trans h hdd; omega)
    have hd4 : d^4%24 = 1 := by rw [show d^4 = (d^2)^2 by ring,Nat.pow_mod,h24]
    have hr' : U%24 = 1 := by
      rw [hU,Nat.mul_mod,hd4,one_mul,Nat.mod_mod] at hr
      exact hr
    rw [hU]
    exact scale U d (by omega) (ih U hlt hr')

theorem main : H1 → H2 → OMA.R_oeis_a283239_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 n _
  obtain ⟨t,M,hm,he,h⟩ := descend h1 h2 (24*n+1) (by omega)
  exact ⟨t,M,hm,by omega,h⟩

lemma above (h : OMA.R_oeis_a283239_R1_H1_R1_H2_R1.H1) (T : ℕ) (hl : 7201 < T) (hr : T%24 = 1) :
    ∃ t M : ℕ, 0 < M ∧ M + 120*t^4 = 25*T ∧
      ∀ p : ℕ, p.Prime → Odd (M.factorization p) → ∃ r : ℤ, (p : ℤ) ∣ r^2+30 := by
  obtain ⟨t,M,hm,he,ha⟩ := h (T/24) (by omega)
  exact ⟨t,M,hm,by omega,ha⟩

theorem converse (h : OMA.R_oeis_a283239_R1_H1_R1_H2_R1.H1) : H1 ∧ H2 := by
  constructor
  · intro T hl hr _ _ ht
    exact (short_test T hr ht).mp (above h T hl hr)
  · intro T hl hr _ _ _
    exact (full_test T hr).mp (above h T hl hr)

end OMA.R_oeis_a283239_R1_H1_R1_H2_R1_H1_R1
