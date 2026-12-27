import OMAReductions.R_oeis_a334138_R1

-- Source: https://oeis.org/A334138
-- Credit: @BlackCatAndWhiteRabbit (parent reduction #268480)
-- Credit: @kumagi (this descent and the paired-prime argument adapted from #382929)

/-!
# A334138: the exceptional fourth-power family

Write T = 24n + 5. Descent by prime fourth powers leaves a single
exceptional family, T = 1541 p⁴, since the root T = 1541 itself fails.
Jacobi reciprocity turns the bounded test into an unbounded parity test.
A residual divisible by at most one distinct inert prime passes automatically.
-/

namespace OMA.R_oeis_a334138_R1_H2_R1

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

lemma coprime (m : ℕ) (hr : m%24 = 5) : m.Coprime 6 := by
  rw [show 6 = 2*3 by decide,Nat.coprime_mul_iff_right]
  exact ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm,
    (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm⟩

theorem paired (m : ℕ) (hr : m%24 = 5) (hs : Squarefree m)
    (h : ¬ (∀ p : ℕ, p.Prime → p%24 ∈ ([13, 17, 19, 23] : List ℕ) → ¬ p ∣ m)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
      p%24 ∈ ([13, 17, 19, 23] : List ℕ) ∧ q%24 ∈ ([13, 17, 19, 23] : List ℕ) ∧ p*q ∣ m := by
  have hc := coprime m hr
  have hg : (-6 : ℤ).gcd m = 1 := hc.symm.gcd_eq_one
  have hj : jacobiSym (-6) m = 1 := by
    apply (jacobiSym.eq_one_or_neg_one hg).resolve_right
    rw [negative m hc,hr]
    decide
  push Not at h
  obtain ⟨p,hp,hb,hd⟩ := h
  have hcp := hc.coprime_dvd_left hd
  have hjp := (negative p hcp).mpr hb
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
    ((∀ p : ℕ, p.Prime → p%24 ∈ ([13, 17, 19, 23] : List ℕ) → ¬ p ∣ m)) ↔
    ∀ p : ℕ, p.Prime → p^2 < m → p%24 ∈ ([13, 17, 19, 23] : List ℕ) → ¬ p ∣ m := by
  constructor
  · exact fun h p hp _ hb => h p hp hb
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

lemma min_pair (p q : ℕ) (hp : p%24 ∈ ([13, 17, 19, 23] : List ℕ))
    (hq : q%24 ∈ ([13, 17, 19, 23] : List ℕ)) (hne : p ≠ q) : 221 ≤ p*q := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp hq
  have h₁ : p = 13 ∨ 17 ≤ p := by omega
  have h₂ : q = 13 ∨ 17 ≤ q := by omega
  rcases h₁ with h|h <;> rcases h₂ with e|e <;> first | omega | nlinarith


lemma valuation (g m p : ℕ) (hg : 0 < g) (hm : 0 < m) :
    (g^2*m).factorization p = 2*g.factorization p + m.factorization p := by
  rw [Nat.factorization_mul (by positivity) hm.ne',Nat.factorization_pow,
    Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]

lemma kernel_iff (R g m : ℕ) (hr : R%24 = 5) (hs : Squarefree m) (he : g^2*m = R) :
    (∀ p : ℕ, p.Prime → p%24 ∈ ([13, 17, 19, 23] : List ℕ) → Even (R.factorization p)) ↔
    ∀ p : ℕ, p.Prime → p%24 ∈ ([13, 17, 19, 23] : List ℕ) → ¬ p ∣ m := by
  have hg : 0 < g := by
    apply Nat.pos_of_ne_zero
    intro e
    rw [e] at he
    norm_num at he
    omega
  have hv (p : ℕ) : R.factorization p = 2*g.factorization p + m.factorization p :=
    he ▸ valuation g m p hg (Nat.pos_of_ne_zero hs.ne_zero)
  constructor
  · intro h p hp hb hd
    obtain ⟨k,hk⟩ := h p hp hb
    rw [hv p,Nat.factorization_eq_one_of_squarefree hs hp hd] at hk
    omega
  intro h p hp hb
  rw [hv p,Nat.factorization_eq_zero_of_not_dvd (h p hp hb),add_zero,two_mul]
  exact ⟨_,rfl⟩

theorem global_test (R : ℕ) (hr : R%24 = 5) :
    (∀ p : ℕ, p.Prime → p^2 ≤ R → p%24 ∉ ({1,5,7,11} : Finset ℕ) →
      Even (R.factorization p)) ↔
    ∀ p : ℕ, p.Prime → p%24 ∈ ([13, 17, 19, 23] : List ℕ) → Even (R.factorization p) := by
  constructor
  · intro h
    obtain ⟨m,g,hm,hg,he,hs⟩ := Nat.sq_mul_squarefree_of_pos (show 0 < R by omega)
    apply (kernel_iff R g m hr hs he).mpr
    apply (bounded m (strip g m (by rwa [he])) hs).mpr
    intro p hp hl hb hd
    have hle : p^2 ≤ R := le_trans hl.le (Nat.le_of_dvd (by omega) (he ▸ dvd_mul_left m (g^2)))
    have hn : p%24 ∉ ({1,5,7,11} : Finset ℕ) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      simp only [Finset.mem_insert,Finset.mem_singleton]
      omega
    obtain ⟨k,hk⟩ := h p hp hle hn
    rw [← he,valuation g m p hg hm,Nat.factorization_eq_one_of_squarefree hs hp hd] at hk
    omega
  intro h p hp _ hn
  by_cases hd : p ∣ R
  · have hc := (coprime R hr).coprime_dvd_left hd
    have h2 := Nat.prime_two.coprime_iff_not_dvd.mp (hc.coprime_dvd_right (by decide : 2 ∣ 6)).symm
    have h3 := Nat.prime_three.coprime_iff_not_dvd.mp (hc.coprime_dvd_right (by decide : 3 ∣ 6)).symm
    apply h p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hn
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  rw [Nat.factorization_eq_zero_of_not_dvd hd]
  exact ⟨0,rfl⟩


/-- The only shifts left for investigation are those simultaneously hit
by two distinct inert primes. This condition uses the raw residual. -/
lemma sparse (R : ℕ) (hr : R%24 = 5)
    (h : ¬ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
      p%24 ∈ ([13, 17, 19, 23] : List ℕ) ∧ q%24 ∈ ([13, 17, 19, 23] : List ℕ) ∧ p*q ∣ R)) :
    ∀ p : ℕ, p.Prime → p%24 ∈ ([13, 17, 19, 23] : List ℕ) → Even (R.factorization p) := by
  obtain ⟨m,g,_,_,he,hs⟩ := Nat.sq_mul_squarefree_of_pos (show 0 < R by omega)
  apply (kernel_iff R g m hr hs he).mpr
  by_contra hn
  obtain ⟨p,q,hp,hq,hne,hb,hc,hd⟩ := paired m (strip g m (by rwa [he])) hs hn
  exact h ⟨p,q,hp,hq,hne,hb,hc,he ▸ dvd_mul_of_dvd_right hd (g^2)⟩

theorem compress (R : ℕ) (hr : R%24 = 5)
    (h : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
      p%24 ∈ ([13, 17, 19, 23] : List ℕ) ∧ q%24 ∈ ([13, 17, 19, 23] : List ℕ) ∧ p*q ∣ R) :
    (∀ p : ℕ, p.Prime → p%24 ∈ ([13, 17, 19, 23] : List ℕ) → Even (R.factorization p)) ↔
    ∃ g m : ℕ, 221 ≤ g ∧ g^2*m = R ∧ Squarefree m ∧
      ∀ p : ℕ, p.Prime → p^2 < m → p%24 ∈ ([13, 17, 19, 23] : List ℕ) → ¬ p ∣ m := by
  constructor
  · intro ok
    obtain ⟨m,g,_,hg,he,hs⟩ := Nat.sq_mul_squarefree_of_pos (show 0 < R by omega)
    have clean := (kernel_iff R g m hr hs he).mp ok
    obtain ⟨p,q,hp,hq,hne,hb,hc,hd⟩ := h
    rw [← he] at hd
    have aux (r : ℕ) (hp : r.Prime) (hb : r%24 ∈ ([13, 17, 19, 23] : List ℕ)) (hd : r ∣ g^2*m) :
        r ∣ g := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hd).resolve_right (clean r hp hb))
    have hdg := ((Nat.coprime_primes hp hq).mpr hne).mul_dvd_of_dvd_of_dvd
      (aux p hp hb (dvd_trans (dvd_mul_right _ _) hd))
      (aux q hq hc (dvd_trans (dvd_mul_left _ _) hd))
    exact ⟨g,m,le_trans (min_pair p q hb hc hne) (Nat.le_of_dvd hg hdg),he,hs,
      fun p hp _ hb => clean p hp hb⟩
  rintro ⟨g,m,_,he,hs,test⟩
  exact (kernel_iff R g m hr hs he).mpr
    ((bounded m (strip g m (by rwa [he])) hs).mpr test)

lemma cancel_square (d R : ℕ) (hd : 0 < d) (hr : 0 < R) :
    (∀ p : ℕ, p.Prime → p%24 ∈ ([13, 17, 19, 23] : List ℕ) → Even ((d^2*R).factorization p)) ↔
    ∀ p : ℕ, p.Prime → p%24 ∈ ([13, 17, 19, 23] : List ℕ) → Even (R.factorization p) := by
  constructor
  · intro h p hp hb
    obtain ⟨k,hk⟩ := h p hp hb
    rw [valuation d R p hd hr] at hk
    exact ⟨k - d.factorization p,by omega⟩
  intro h p hp hb
  obtain ⟨k,hk⟩ := h p hp hb
  rw [valuation d R p hd hr]
  exact ⟨k + d.factorization p,by omega⟩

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



lemma certify (T x g m w : ℕ) (hr : T%24 = 5) (hl : 0 < g^2*m)
    (he : 24*x^4 + g^2*m = T) (hw : m ∣ w^2+6) :
    ∃ x R : ℕ, 0 < R ∧ 24*x^4 + R = T ∧
      ∀ p : ℕ, p.Prime → p%24 ∈ ([13, 17, 19, 23] : List ℕ) → Even (R.factorization p) := by
  refine ⟨x,g^2*m,hl,he,?_⟩
  have hm : 0 < m := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hl; omega)
  have hg : 0 < g := by
    apply Nat.pos_of_ne_zero
    intro e
    rw [e] at hl
    norm_num at hl
  have hc := coprime m (strip g m (by omega))
  apply (cancel_square g m hg hm).mpr
  intro p hp hb
  have hn : ¬ p ∣ m := by
    intro hd
    have hcp := hc.coprime_dvd_left hd
    have := (negative p hcp).mpr hb
    have := (prime_char p hp hcp).mp ⟨w,dvd_trans hd hw⟩
    omega
  rw [Nat.factorization_eq_zero_of_not_dvd hn]
  exact ⟨0,rfl⟩


/-- Index n uses a 32-bit block containing x, g, w in 8, 8, 16 bits.
The kernel checks the residual, square factor and root for every block used. -/
lemma initial (T : ℕ) (hr : T%24 = 5) (hn : T ≠ 1541) (hl : T < 24581) :
    ∃ x R : ℕ, 0 < R ∧ 24*x^4 + R = T ∧
      ∀ p : ℕ, p.Prime → p%24 ∈ ([13, 17, 19, 23] : List ℕ) → Even (R.factorization p) := by
  let code : ℕ := 0x27d1010127d101001c7101000f0c0100196601011966010019cd0100060a01001a240100166f01001442010024870101248701002b4f01012b4f0100035401001eb101020f7b01010f7b01002b5f01001835010002440101024401000a53010027660100078701001a9001011a90010018fd010118fd01001160010012d001001eb10100244801001ccf01000b3a01022cda01012cda010019bb010028bf010128bf01002b0701001755010021bd010014ab010229c9010207840101078401001c320100241601002c0301000b3a01000bb601010bb601002cc40100033c01021eda01011eda01002a5501012a55010014ab010029c9010014b2010114b201001c0501002410010124100100083e01001e21010000d60100086b0100033c010007c8010107c8010023c3010123c3010015df0100010501002023010201f3010101f30100244201000d1a01001a93010029e40100209d0101209d0100237f01000002430025d9010009430100150a0101150a0100202301012023010003730100000f110013cb0100144801001065010110650100277f010022290100074c010004b6010104b601000d27010012b501000d3601020a5001010a50010027db01000d4b010206ff010106ff01000c0201010c020100069701010697010015da010000ff010019e10100236c0101236c01000d36010018820100101901020d4b01010d4b010021f601000a340103233b0101233b010023a7010008990100142a010008de010004ef01001b65010000ce0100096d0101096d01001019010000250d001d590100160201001c6301021fa201011fa2010015bb010027970101279701000d67010014b601000fd701020c800103035501010355010024f1010004920100202d010019d601001c6301001c96010005d401021e7501011e750100170c010006c901000fd701010fd701001dc501011dc501001f390100272301012723010005c301001f1601011f1601001291010005d40100057201020e3f01041e0201011e0201001356010004ff010200f30102182301011823010001d5010012c301000a8301001fc9010024dd0100166b0101166b010005720100177a0101177a0100043701010437010004ff010000f30100030001001aa6010012d901001ff60103033b0101033b01001fde01000a34010007e60100180901001c4c0100072c0101072c0100252f01000bac01000d5c01000c80010212ba01020990010221fd010121fd010020aa0100000a130022f401001ab6010005a8010023bb010014f7010021c2010121c2010015c7010115c701000c80010012ba0100099001001fa401001c6501000eda010015ba010015d30100174c01001dad01021bb0010200023d0100023d0010c9010110c9010004150101041501001a70010009e3010018ab010013af010022a8010122a801000eae01001dad01011dad01001bb00100169b01021434010114340100031d0101031d010022d0010017c9010117c9010000be010009d00100082601010826010008ea01000ae901001f9f010007920100169b01001c0d010000e7010100e70100163a01040ea901010ea9010004bb010104bb01001ff6010003aa010103aa010001f00100176401011764010004320101043201001400010017b601001e0701000470010508c2010108c201000cf101010cf101002049010120490100149f0100108001000cce01001e5001011e500100127c0100000e0d0001b101001afa01001ffc01011ffc01000a6701010a6701000cde010000e1010011a8010111a8010014580100148e010001e4010101e401000f660100064701010647010010d30100155d0101155d010000b601000a9101010a910100106301001213010201a9010101a9010002f5010102f501001d6c0100040e01000f5901000daf01010daf0100115e010005b101001e440100073201000957010212130101121301000aa401000ff0010000db010100db0100143e0100155701011557010014e5010114e501000d1301001e4e01011e4e010002e70100095701000d7301010d730100075d0101075d01001c620100154801000cf7010009ad010109ad010000d50102095b0101095b0100067d0101067d01000ba901001547010000091700000a110012ee010112ee010005d90100086001000bb001010bb001001a80010000d5010002d70100104d010002a0010018a3010118a3010008f0010108f0010006f9010202c90102035e0101035e0100151a0101151a0100157f0101157f010003bc010006de01001c2b01001b9101001ae201000d3e0100126b010006f9010106f9010002c901001bc001011bc00100077c01000e3f0102082401010824010007c301000b5c010000cf010100cf010008dd01021584010205cb010105cb010005a3010009fc010019c601020bb401010bb401000e3f01000eb50100028801000af5010207dd010107dd010018ee010008dd01001584010001b801000a3e010000a601000185010019c6010004cc01000e7401030167010306190101061901000af501000f070100097b0100107001000f6a010000c9010003ae010019b5010013520100148f0101148f010002a1010204a8010208760101087601000cab01000388010103880100041501001677010116770100161e0100121e0101121e0100000f0d000e26010008d7010002a1010004a80100170b010008870101088701000c460100157e0101157e010005d0010105d00100065001010650010010f60100153b01001821010009ef010109ef010016e3010010150100111e0100038a0101038a0100117c01000f8f01010f8f01001289010212c401020e2e01010e2e0100082201000c2d01000adf01001153010111530100019c01000a700100113f010215d30102133a0101133a0100047c01001289010012c4010000bd01000fad0100009a01000283010102830100131c01000e7401010e74010001670100113f010015d30100163a0101163a010012f4010014b7010114b70100128101000db4010003290102019001010190010010f201000c0e0102149f0101149f010003be010312c0010112c00100089e0101089e010014b2010114b2010004fa010104fa01000329010005db010000022f000bcb01000c0e010005ee01000f10010006f2010106f20100026901000511010003b3010103b30100066d01000e83010010a80100107701000db901001147010013020100121501000668010013b701000bdd0100140c0101140c01000009130000b101000a4001020158010309260101092601000a4e0100099b01000c9201010c92010005a101000e4401010e44010007d3010008a201000d590100008e0100041c01000a40010006a6010106a6010009f30100032a01000dbf010207210103024b0101024b010012180101121801001234010000ab0100112301000c1f01010c1f010008e90100058e010008100102068101030dbf01010dbf01001015010110150100064d0100090101000b5d010003be010103be0100034501000d1f01000210010000022b0100022b000810010005360101053601000e8b01000dd1010000a5010100a5010001640100049f01001097010000860100000a0d000a25010010fd0100053f01000d9201000f3501000d030100029601010296010010aa01000f2601010f2601000f5601000b3301020e7701010e7701000b9001000a2f010008bd0100078301000b35010001580100009f010000022900000911000c2d0103099301010993010007af01000b330100012d010003a001020099010206980101069801000215010002b3010001ec01000ee901000b9e01010b9e010007210101072101000b6001000d50010009d301000604010003a00100009901000e450100096c0100030d01020d4a01010d4a010006810101068101000ca301010ca30100090501010905010005c701000962010004740100007a0100059701020afe01010afe0100030d01000cd701000de3010005c8010105c8010001f70100009301000b350102013c0101013c01000800010006e901020597010105970100070801000941010000760100077e01000662010009b5010109b50100000225000b3501010b35010008aa01020ae301010ae3010006e901000a8b0100049e0100008d010008ff01000ac501000c740100006c01040341010103410100008701020c2d01010c2d010008aa01000a95010202320101023201000340010005210100025f010001b001000385010006f7010002c9010102c90100094e010000870100006e010003d00100010101000a95010006150102019801020986010109860100029701000828010108280100021a010006600100044a01000ad6010008d001000a660100031401000991010008a501000615010001980100024801010248010005ae010001c70103046c010209bd010109bd010003980100055e0100065a01000732010007c9010008fd010009d2010109d2010003b40100083e010003e2010103e20100046c0101046c010000eb01000357010103570100078d010005b6010000090d0003e301000104010101040100035f010003ea0100019701010197010000e3010100e301000822010006b8010003b2010002140101021401000222010102220100071801000864010108640100005e01000567010007f301000498010003a9010006fe010200f4010100f4010004d7010003d10100069501010695010002990100042701000302010103020100015c010003960100034d010001fe010101fe010006fe0100070001010700010000e8010000cd010002620100038d010005520101055201000056010000690100006301020223010102230100026b0100035801000458010001c7010004cb010104cb01000675010001cc01000485010000520100051b0101051b010000630101006301000138010004de01000505010203dc01020584010105840100034701000133010200c5010304ee010104ee01000143010002a50100023801000434010004df010003770100054f01000505010003dc010003810100004a010001330101013301000002170100021700016a010000a9010002140100041d010000bc010003510101035101000046010001c10100047001010470010000a1010001730100025c010001520100038f0101038f010000b0010000510100017a01000231010002fb0100025801010258010003cc010001830101018301000229010002750100035e010001c30100004b010000fd010100fd010000021300008b0101008b010000e40100024d010002dc010003110100028101000246010002ee010001de0100000000000292010102920100000211010002110000df0100017201000106010001e7010101e70100011c0100019901000032010000c00100011a010001f2010001bc010101bc010000c50100018e0100002e010001d7010101d70100006701010067010000a8010001790100003301010033010000020d00005f010000a70100006801000158010000d4010001410100002d0100010c010000d5010100d501000084010000d70100002701010027010000490100007f010000a0010100a00100006c01000071010000960100003b01000040010000610100001601000053010100530100004801000015010000250100000e0100000f0100000a01000009010000020100
  have cert : ∀ i : Fin 1024, i.val ≠ 64 →
      let z := code / 2^(32*i.val) % 4294967296
      let x := z%256
      let g := z/256%256
      let m := (24*i.val+5 - 24*x^4)/g^2
      0 < g^2*m ∧ 24*x^4 + g^2*m = 24*i.val+5 ∧ m ∣ (z/65536)^2+6 := by
    unfold code
    decide +kernel
  let i := T/24
  have he : T = 24*i+5 := by unfold i; omega
  let z := code / 2^(32*i) % 4294967296
  let x := z%256
  let g := z/256%256
  let m := (24*i+5 - 24*x^4)/g^2
  have h : 0 < g^2*m ∧ 24*x^4 + g^2*m = 24*i+5 ∧ m ∣ (z/65536)^2+6 :=
    cert ⟨i,by omega⟩ (show i ≠ 64 by omega)
  exact certify T x g m _ hr h.1 (h.2.1.trans he.symm) h.2.2

/-- For p = 2i+1 the low byte is x and the next 56 bits give a root
modulo the entire residual. This works for all units in the indicated range. -/
lemma small_exception (p : ℕ) (hp : 5 ≤ p) (hl : p < 1000)
    (h2 : ¬ 2 ∣ p) (h3 : ¬ 3 ∣ p) (hr : (p^4*1541)%24 = 5) :
    ∃ x R : ℕ, 0 < R ∧ 24*x^4 + R = p^4*1541 ∧
      ∀ p : ℕ, p.Prime → p%24 ∈ ([13, 17, 19, 23] : List ℕ) → Even (R.factorization p) := by
  let code : ℕ := 0x11308972c1d77040162f9e2b0878a090000000000000000024a6725caf4e002020446deef4ddd06000000000000000001148962bd1bab0202384dd32f74db14000000000000000001ebffb1e688090a0209d3f360f0ee020000000000000000005e7a3e6ef6fe010152415e09e9340b000000000000000001186594ac5fb701010f47f7bf386a0200000000000000000150c7fdcc92520401320f1376f871010000000000000000012abe642df1d9030023975bc9f7fc020000000000000000014b682d2f0e540302283a2d85edf202000000000000000000c07ae8a0dd83020160cea6ad5828010000000000000000014e3dcf7db2f801005c74e64d974c0500000000000000000023c767cfee230500bfea5d96997206000000000000000001599b0824bd78010119707a66e986030000000000000000010e0d0c8100c20200c07885dbdb16020000000000000000007359b1ce35260300f574ea7be7ce050000000000000000016cbfdad424bd0b008bb18b79dde1040000000000000000004553e0f3030a02003ea0e2780df60a0000000000000000007b333cb191590b015815516d91940d000000000000000001056ac48a96c10500bae8bdc595540200000000000000000094285bebb00801018f99ab152d2402000000000000000000a9f2889532830300a8f8f6a7495c020000000000000000015b6f8742d74c010036cc14eb96aa1000000000000000000075958fc1d5ce02005348be0ae446010000000000000000011c7a36962a3901013d0e988543b807000000000000000000a5d93c727efd0601537c8996583603000000000000000000eb231a6edc940b003313606fce020200000000000000000052484fd4dec00200622fa8126a2a0a000000000000000000141a9244dc0801012b46afbb241a07000000000000000000bd55d10c04b503006ab4ecca560f010000000000000000004f3415e5fa48070116a45a9b869e03000000000000000000e0d6101773ed0100387262a319ec10000000000000000001029dff535c100500bb0fd9a421c30c0000000000000000009ece0b47ef4b01005bb19323c876030000000000000000004a8ca00ebba606007147de18f1010400000000000000000049fe20e993f101005eeb9f9abdd5020000000000000000000cd981715f630200658eb8aac55305000000000000000000f4e1c3134b0911002e879aadc015060000000000000000002f946d2cbd9f07005e2e1f42d9ff0200000000000000000034995963973903005d2eee76b79e010000000000000000007f1754b56053020084404b3993b7030000000000000000005f3df21fb0450a002afdb201cfac010000000000000000008a45ea6693820a0050e48f6acb430d000000000000000000572bd048bbed0200547b53c81ddf0200000000000000000061fb9b85aadb020069381a9339a1060000000000000000006588238adb8a01002c8b157ec2630100000000000000000028898761e55d010090828dfffa340a00000000000000000033bceab5a3e506009e9d7804ff040b0000000000000000004e4b2ab24e9c03002d7f1be1a21f0500000000000000000020e72eb49f7302008d304f48a267060000000000000000003ba5bd9872c0010037c3849060fb0100000000000000000077a3f20a18fc0400723363bc6bf306000000000000000000794ba4f0a56a01005bb9948cce4d04000000000000000000015ebeb7342106001162bc9124550200000000000000000072786f648b8a01005332a7cc40aa0500000000000000000001915ca479df0a000c11c759913e0400000000000000000007319a16de7c020000a2ce9650d10a000000000000000000733fb4a2bf010200063fe54a54270200000000000000000013f08e503bcb0d0003c5b6eeaab3010000000000000000001cbf8248df0006005a97ad547480020000000000000000003485be9647da0300016690459b300300000000000000000032cc3b6aabaa01005e61c7a25db7050000000000000000004ace3a9de57c060023e0852fdc0b040000000000000000002b669bd765970500319b94e73f6b050000000000000000004abb8cc3007507005bdc0bd2ea43060000000000000000002ccf915439890300144ce74fbd9e080000000000000000001fc1d7de230d02000e8b3c6fedee030000000000000000000ededbd618420a003932a60575c50100000000000000000029a4a0da357f050042241f6d045e080000000000000000003f67ec514e3206001e4fa399b99b01000000000000000000507496693d5303000f7749ab168b020000000000000000000206ed181c8301003915eb3e26e60200000000000000000005964bcd89630100137adda0705a0100000000000000000031789a7d1c79020013d877db09ec070000000000000000003c040aa1495a01001c43a275a179030000000000000000001102556939710a002e9cf52e474d050000000000000000003d4b8578de380500304ccc8e46ce010000000000000000000a480b73c8e205000f7cd9d94d98030000000000000000003479a2d540d8080007b6ab4f7f67030000000000000000001a0705a62e4606000a347e9d2dcd0200000000000000000013d7d3887e5803002d9566c3a03f050000000000000000002c9b5fecad2303001dc1ff7a7a89060000000000000000001e8e7f639abf10001d45d9f1a4a6050000000000000000000d6e00613a2e03001bf1b0836a25040000000000000000001275ff53021f1400180b86c4eb3b0100000000000000000007c4e6ce0b1906001bd11c21aefe020000000000000000000691e7e625540b001e19632161140600000000000000000014d837bffcdc02000ab0a59bdda9030000000000000000001126e13fda83020004b7ea81dff90600000000000000000004d5876150d0040004c9b687c8b00100000000000000000015d0f3e0694d0100083a20f8a7610400000000000000000018a667dc1c0f020003f69b50b45a090000000000000000001743adf257100200109565ccf06a0300000000000000000013520f2209360500038ccdd405c409000000000000000000173df93220a80800159daf83b9a709000000000000000000070b959b13f406001626732b4a160300000000000000000013cd4f2cf63f010014a96e3fa436020000000000000000000dcc28c799fe01000d5397697d07030000000000000000000cae0df98daa0600053a1f95b23702000000000000000000040b7517bd370f0011011fba02530f00000000000000000002462190b0480300012e2ba9ab0303000000000000000000116476de4c3510000413003fa448010000000000000000000fdb053637b006000304573dd0570400000000000000000009ef808316bb01000a0a35714ef90600000000000000000001ec74e170cd020000ff14ec1799020000000000000000000981a6de44060200002c29a90630030000000000000000000291e2aa7c3405000b8dbdf9f4280800000000000000000000d03cade19f02000779b1275fd20100000000000000000004dfba67704b040008d680f37fce0c000000000000000000051868de576b010002196ab6b97e040000000000000000000760b26cf7e4070008a95c21429a0100000000000000000000dc328c0ae5070005a08c1043040300000000000000000001ad5f4957210a0006c1fce229fe0a0000000000000000000304681b728101000196049172520200000000000000000006490c7e624b020002e5bf92bb5207000000000000000000010cde11831904000336146d10bc0500000000000000000002bae9b974a5010001750e9ae91d1300000000000000000004dec1c16b41080000f9473f764301000000000000000000053a909d025c0700001288d366ed04000000000000000000046e15878d65030001d53009b2b50100000000000000000000fb87927d0c0a0003fdbc3353711100000000000000000000436c513e8306000313e52d587402000000000000000000017e11baa896010002f7683b4dbc0300000000000000000002eadad13d970d00011e38f76845020000000000000000000216e9b5901c010002bbf0277726080000000000000000000151b78b0f510200008dca6c1e340300000000000000000000721ed65252040000167126c5c9030000000000000000000101a9a12b0a06000004ed61837b0100000000000000000000f43c0a9cc6060001d854fce2a707000000000000000000007276931668010001d68cecf76c0300000000000000000001286dbef67608000045001439be02000000000000000000015156b3bd3002000047d277c4d6030000000000000000000134b722d9000100005499452d1506000000000000000000006bd336e14403000027ef91ac920500000000000000000000d5ed4ad6ec0200006325ae24770300000000000000000000e6b40ffe990100004862e59b060400000000000000000000172b01b8d2010000b7a7b7026d02000000000000000000000009ff0de80e000054a26d601c0a00000000000000000000537c3fa87d020000896ad66020030000000000000000000088e1c2ec550800002b2cfb1692050000000000000000000011ec0623360700006bd20c678a0600000000000000000000399fab44b80100001b72e6ffbb0600000000000000000000279bdae52c04000004e1c76d30030000000000000000000027c47231e70200003e45a52dbe04000000000000000000000965a8f3410200003c00ef75180200000000000000000000328a6b3e1c0200000161fdf25706000000000000000000000cb74c03100100000e0bd4ff6c010000000000000000000020919a882e0400000c085a3dfb0100000000000000000000107940057d0100000aac355e140300000000000000000000015837a1ab0100000ee40f442502000000000000000000000ff952658705000001529747cc010000000000000000000009859cd2170200000b4be70ab10300000000000000000000066bcaa24d0300000673c9b8f6010000000000000000000007b833d6ee09000000d1df4f2f040000000000000000000006b5ff710106000004fb9b333d0100000000000000000000027247af800700000117de6bed0200000000000000000000031e8b794b0100000153f1662e02000000000000000000000183477bbb060000008c74eac304000000000000000000000073893bd4050000013b6c9b0a06000000000000000000000047b447e7010000009422933c0400000000000000000000006d604f2807000000133f615003000000000000000000000003872c9502000000200d1626040000000000000000000000094c3b9a09000000143d7e1c020000000000000000000000024543e501000000019a1a22010000000000000000000000051bc02e020000000001062d0200000000000000000000000079548605000000001d906a01000000000000000000000000043f65030000000002c2ff0600000000000000000000000000000000
  have cert : ∀ i : Fin 500, 5 ≤ 2*i.val+1 → ¬ 3 ∣ 2*i.val+1 →
      let z := code / 2^(64*i.val) % 18446744073709551616
      let T := (2*i.val+1)^4*1541
      24*(z%256)^4 < T ∧ (T-24*(z%256)^4) ∣ (z/256)^2+6 := by
    unfold code
    decide +kernel
  let i := p/2
  have he : p = 2*i+1 := by unfold i; omega
  let z := code / 2^(64*i) % 18446744073709551616
  have h : 24*(z%256)^4 < (2*i+1)^4*1541 ∧
      ((2*i+1)^4*1541 - 24*(z%256)^4) ∣ (z/256)^2+6 :=
    cert ⟨i,by omega⟩ (show 5 ≤ 2*i+1 by omega) (show ¬ 3 ∣ 2*i+1 by omega)
  rw [← he] at h
  apply certify (p^4*1541) (z%256) 1 (p^4*1541 - 24*(z%256)^4) (z/256) hr _ _ h.2
  · rw [one_pow,one_mul]; omega
  rw [one_pow,one_mul]; omega


/-- Exactly three shifts are possible at the exception. The respective
obstructions are 23·67, 37·41 and 13·89. -/
theorem exception : ¬ (∃ x R : ℕ, 0 < R ∧ 24*x^4 + R = 1541 ∧
      ∀ p : ℕ, p.Prime → p%24 ∈ ([13, 17, 19, 23] : List ℕ) → Even (R.factorization p)) := by
  rintro ⟨x,R,hR,he,ok⟩
  have hx : x ≤ 2 := by
    by_contra! h
    have := Nat.pow_le_pow_left (show 3 ≤ x by omega) 4
    omega
  have fail (p : ℕ) (hp : p.Prime) (hb : p%24 ∈ ([13, 17, 19, 23] : List ℕ))
      (hd : p ∣ R) (hs : Squarefree R) : False := by
    obtain ⟨k,hk⟩ := ok p hp hb
    rw [Nat.factorization_eq_one_of_squarefree hs hp hd] at hk
    omega
  interval_cases x <;> norm_num at he
  · have : R = 1541 := by omega
    subst R
    exact fail 23 (by decide) (by decide) (by decide) (by decide +kernel)
  · have : R = 1517 := by omega
    subst R
    exact fail 37 (by decide) (by decide) (by decide) (by decide +kernel)
  have : R = 1157 := by omega
  subst R
  exact fail 13 (by decide) (by decide) (by decide) (by decide +kernel)

lemma nonmultiple (p x R : ℕ) (hp : 0 < p) (hR : 0 < R)
    (he : 24*x^4 + R = p^4*1541)
    (ok : ∀ p : ℕ, p.Prime → p%24 ∈ ([13, 17, 19, 23] : List ℕ) → Even (R.factorization p)) : ¬ p ∣ x := by
  rintro ⟨y,rfl⟩
  rw [mul_pow,show 24*(p^4*y^4) = p^4*(24*y^4) by ring] at he
  have hl : 24*y^4 < 1541 := by
    by_contra! h
    have := Nat.mul_le_mul_left (p^4) h
    omega
  let m := 1541-24*y^4
  have hm : 0 < m := by unfold m; omega
  have he' : (p^2)^2*m = R := by
    rw [show (p^2)^2 = p^4 by ring]
    unfold m
    rw [Nat.mul_sub_left_distrib]
    omega
  apply exception
  exact ⟨y,m,hm,by unfold m; omega,(cancel_square (p^2) m (by positivity) hm).mp (by rwa [he'])⟩

theorem scale (U d : ℕ) (hd : 0 < d) (h : ∃ x R : ℕ, 0 < R ∧ 24*x^4 + R = U ∧
      ∀ p : ℕ, p.Prime → p%24 ∈ ([13, 17, 19, 23] : List ℕ) → Even (R.factorization p)) :
    ∃ x R : ℕ, 0 < R ∧ 24*x^4 + R = d^4*U ∧
      ∀ p : ℕ, p.Prime → p%24 ∈ ([13, 17, 19, 23] : List ℕ) → Even (R.factorization p) := by
  obtain ⟨x,R,hR,he,ok⟩ := h
  refine ⟨d*x,(d^2)^2*R,by positivity,?_,(cancel_square (d^2) R (by positivity) hR).mpr ok⟩
  rw [← he]
  ring

lemma quotient (T d U : ℕ) (hr : T%24 = 5) (he : T = d^4*U) :
    ¬ 2 ∣ d ∧ ¬ 3 ∣ d ∧ U%24 = 5 := by
  have hdd : d ∣ T := by rw [he]; exact dvd_mul_of_dvd_left (dvd_pow_self d (by decide : 4 ≠ 0)) _
  have h2 : ¬ 2 ∣ d := fun h => by have := dvd_trans h hdd; omega
  have h3 : ¬ 3 ∣ d := fun h => by have := dvd_trans h hdd; omega
  have hd4 : d^4%24 = 1 := by rw [show d^4 = (d^2)^2 by ring,Nat.pow_mod,mod24 d h2 h3]
  rw [he,Nat.mul_mod,hd4,one_mul,Nat.mod_mod] at hr
  exact ⟨h2,h3,hr⟩


/-- Fourth-power-free targets with every shift covered. -/
def H1 : Prop :=
  ∀ T : ℕ, 24581 ≤ T → T%24 = 5 →
    (∀ d : ℕ, 1 < d → ¬ d^4 ∣ T) →
    (∀ x R : ℕ, 0 < R → 24*x^4 + R = T →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
      p%24 ∈ ([13, 17, 19, 23] : List ℕ) ∧ q%24 ∈ ([13, 17, 19, 23] : List ℕ) ∧ p*q ∣ R) →
    ∃ x g m : ℕ, 221 ≤ g ∧ 24*x^4 + g^2*m = T ∧ Squarefree m ∧
      ∀ p : ℕ, p.Prime → p^2 < m → p%24 ∈ ([13, 17, 19, 23] : List ℕ) → ¬ p ∣ m

/-- Multiples of the exception by a prime fourth power. Only unit shifts
modulo the scaling prime can succeed, and then the residual is also a unit. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 1000 ≤ p →
    (∀ x R : ℕ, ¬ p ∣ x → 0 < R → 24*x^4 + R = p^4*1541 →
    ∃ a q : ℕ, a.Prime ∧ q.Prime ∧ a ≠ q ∧
      a%24 ∈ ([13, 17, 19, 23] : List ℕ) ∧ q%24 ∈ ([13, 17, 19, 23] : List ℕ) ∧ a*q ∣ R) →
    ∃ x g m : ℕ, ¬ p ∣ x ∧ ¬ p ∣ g^2*m ∧ x < 3*p ∧
      221 ≤ g ∧ 24*x^4 + g^2*m = p^4*1541 ∧ Squarefree m ∧
      ∀ q : ℕ, q.Prime → q^2 < m → q%24 ∈ ([13, 17, 19, 23] : List ℕ) → ¬ q ∣ m

lemma covered (T : ℕ) (hr : T%24 = 5)
    (fail : ¬ (∃ x R : ℕ, 0 < R ∧ 24*x^4 + R = T ∧
      ∀ p : ℕ, p.Prime → p%24 ∈ ([13, 17, 19, 23] : List ℕ) → Even (R.factorization p))) :
    ∀ x R : ℕ, 0 < R → 24*x^4 + R = T →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧
      p%24 ∈ ([13, 17, 19, 23] : List ℕ) ∧ q%24 ∈ ([13, 17, 19, 23] : List ℕ) ∧ p*q ∣ R := by
  intro x R hR he
  by_contra hn
  exact fail ⟨x,R,hR,he,sparse R (by omega) hn⟩

lemma recover (T : ℕ) (hr : T%24 = 5) (h : ∃ x g m : ℕ, 221 ≤ g ∧ 24*x^4 + g^2*m = T ∧ Squarefree m ∧
      ∀ p : ℕ, p.Prime → p^2 < m → p%24 ∈ ([13, 17, 19, 23] : List ℕ) → ¬ p ∣ m) :
    ∃ x R : ℕ, 0 < R ∧ 24*x^4 + R = T ∧
      ∀ p : ℕ, p.Prime → p%24 ∈ ([13, 17, 19, 23] : List ℕ) → Even (R.factorization p) := by
  obtain ⟨x,g,m,hg,he,hs,test⟩ := h
  have hm := Nat.pos_of_ne_zero hs.ne_zero
  have h5 : (g^2*m)%24 = 5 := by omega
  refine ⟨x,g^2*m,by positivity,he,?_⟩
  exact (kernel_iff _ g m h5 hs rfl).mpr ((bounded m (strip g m h5) hs).mpr test)

theorem descend (h1 : H1) (h2 : H2) (T : ℕ) (hr : T%24 = 5) (hn : T ≠ 1541) :
    ∃ x R : ℕ, 0 < R ∧ 24*x^4 + R = T ∧
      ∀ p : ℕ, p.Prime → p%24 ∈ ([13, 17, 19, 23] : List ℕ) → Even (R.factorization p) := by
  induction T using Nat.strong_induction_on with
  | h T ih =>
    by_cases hl : T < 24581
    · exact initial T hr hn hl
    by_contra fail
    have all := covered T hr fail
    by_cases hf : ∀ d : ℕ, 1 < d → ¬ d^4 ∣ T
    · exact fail (recover T hr (h1 T (by omega) hr hf all))
    push Not at hf
    obtain ⟨d,hd,hdt⟩ := hf
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
    obtain ⟨U,he⟩ := dvd_trans (pow_dvd_pow_of_dvd hpd 4) hdt
    obtain ⟨h2p,h3p,hu⟩ := quotient T p U hr he
    have hu' : 0 < U := by omega
    have hlt : U < T := by
      rw [he]
      exact lt_mul_of_one_lt_left hu' (by have := Nat.pow_le_pow_left hp.two_le 4; omega)
    by_cases hx : U = 1541
    · subst U
      subst T
      have hp5 : 5 ≤ p := by have := hp.two_le; omega
      by_cases hs : p < 1000
      · exact fail (small_exception p hp5 hs h2p h3p hr)
      obtain ⟨x,g,m,_,_,_,hg,he',hm,test⟩ :=
        h2 p hp (by omega) (fun x R _ => all x R)
      exact fail (recover _ hr ⟨x,g,m,hg,he',hm,test⟩)
    apply fail
    rw [he]
    exact scale U p hp.pos (ih U hlt hu hx)

theorem main : H1 → H2 → OMA.R_oeis_a334138_R1.H2 := by
  intro h1 h2 n hn
  obtain ⟨x,R,hR,he,ok⟩ := descend h1 h2 (24*n+5) (by omega) (by omega)
  have hx : x^4 ≤ n := by omega
  refine ⟨x,hx,?_⟩
  dsimp only
  rw [show 24*(n-x^4)+5 = R by omega]
  exact (global_test R (by omega)).mpr ok


lemma unpack (h : OMA.R_oeis_a334138_R1.H2) (T : ℕ)
    (hr : T%24 = 5) (hn : T ≠ 1541) :
    ∃ x R : ℕ, 0 < R ∧ 24*x^4 + R = T ∧
      ∀ p : ℕ, p.Prime → p%24 ∈ ([13, 17, 19, 23] : List ℕ) → Even (R.factorization p) := by
  obtain ⟨x,hx,ok⟩ := h (T/24) (by omega)
  let R := 24*(T/24-x^4)+5
  exact ⟨x,R,by unfold R; omega,by unfold R; omega,
    (global_test R (by unfold R; omega)).mp ok⟩

/-- The compressed problems together are also necessary. -/
theorem converse (h : OMA.R_oeis_a334138_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro T hl hr _ all
    obtain ⟨x,R,hR,he,ok⟩ := unpack h T hr (by omega)
    obtain ⟨g,m,hg,hm,hs,test⟩ := (compress R (by omega) (all x R hR he)).mp ok
    exact ⟨x,g,m,hg,by omega,hs,test⟩
  intro p hp hl all
  have hnd (k : ℕ) (hk : 0 < k) (hlt : k < p) : ¬ p ∣ k :=
    fun hd => hlt.not_ge (Nat.le_of_dvd hk hd)
  have h2 := (Nat.prime_two.coprime_iff_not_dvd).mp
    ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega))
  have h3 := (Nat.prime_three.coprime_iff_not_dvd).mp
    ((Nat.coprime_primes Nat.prime_three hp).mpr (by omega))
  have h24 := mod24 p h2 h3
  have hr : (p^4*1541)%24 = 5 := by
    rw [Nat.mul_mod,show p^4 = (p^2)^2 by ring,Nat.pow_mod,h24]
  have hn : p^4*1541 ≠ 1541 := by
    have := Nat.pow_le_pow_left hp.two_le 4
    omega
  obtain ⟨x,R,hR,he,ok⟩ := unpack h _ hr hn
  have hx := nonmultiple p x R hp.pos hR he ok
  have hx' : x < 3*p := by
    by_contra! hge
    have := Nat.pow_le_pow_left hge 4
    rw [mul_pow] at this
    omega
  have hpr : ¬ p ∣ R := by
    intro hd
    have hsum : p ∣ 24*x^4 + R := by
      rw [he]
      exact dvd_mul_of_dvd_left (dvd_pow_self p (by decide : 4 ≠ 0)) _
    have hprod := (Nat.dvd_add_left hd).mp hsum
    exact hx (hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hprod).resolve_left (hnd 24 (by omega) (by omega))))
  have hr' : R%24 = 5 := by omega
  obtain ⟨g,m,hg,hm,hs,test⟩ := (compress R hr' (all x R hx hR he)).mp ok
  exact ⟨x,g,m,hx,by rwa [hm],hx',hg,by omega,hs,test⟩

end OMA.R_oeis_a334138_R1_H2_R1
