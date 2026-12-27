import OMAReductions.R_OeisA218656_conjecture_3_R1
import Mathlib.NumberTheory.LucasPrimality
set_option maxRecDepth 16000 in
section

/-!
Mauro Fiorentini reported numerical verification of the eighth-power conjecture
through odd totals of one million (OEIS A218656, September 2023).
Here each admissible input through n = 64 has an explicit partition.
The predecessor factors and primitive roots below certify primality via Lucas's criterion.
The modular exponentiation lemma is from the project's A229232 conjecture 5 proof
by another contributor (commit ae59879b).
-/

namespace EighthPowerCertificates


def powAux (q : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | f+1, b, e, acc =>
    if e = 0 then acc
    else powAux q f (b*b % q) (e/2) (if e % 2 = 1 then acc*b % q else acc)

theorem powAux_spec (q : ℕ) :
    ∀ f b e acc, e < 2^f → powAux q f b e acc % q = acc * b^e % q := by
  intro f
  induction f with
  | zero =>
    intro b e acc he
    have : e = 0 := by simpa using he
    subst this
    simp [powAux]
  | succ f ih =>
    intro b e acc he
    unfold powAux
    by_cases h0 : e = 0
    · simp [h0]
    · rw [if_neg h0, ih _ _ _ (by rw [pow_succ] at he; omega)]
      change _ ≡ _ [MOD q]
      have hb : (b*b % q)^(e/2) ≡ b^(2*(e/2)) [MOD q] := by
        rw [pow_mul, pow_two]
        exact (Nat.mod_modEq _ _).pow _
      by_cases h1 : e % 2 = 1
      · rw [if_pos h1]
        have he2 : e = 2*(e/2) + 1 := by omega
        calc acc*b % q * (b*b % q)^(e/2) ≡ acc*b * b^(2*(e/2)) [MOD q] :=
              (Nat.mod_modEq _ _).mul hb
          _ = acc * b^(2*(e/2)+1) := by ring
          _ = acc * b^e := by rw [← he2]
      · rw [if_neg h1]
        have he2 : e = 2*(e/2) := by omega
        calc acc * (b*b % q)^(e/2) ≡ acc * b^(2*(e/2)) [MOD q] := (Nat.ModEq.refl _).mul hb
          _ = acc * b^e := by rw [← he2]

def powMod (a e q : ℕ) : ℕ := powAux q 64 a e 1 % q

theorem powMod_eq {a e q : ℕ} (he : e < 2^64) : powMod a e q = a^e % q := by
  rw [powMod, powAux_spec q 64 a e 1 he, one_mul]

theorem powMod_eq_one_iff {a e q : ℕ} (hq : 1 < q) (he : e < 2^64) :
    powMod a e q = 1 ↔ ((a : ℕ) : ZMod q)^e = 1 := by
  rw [powMod_eq he, ← Nat.cast_pow, ← Nat.cast_one (R := ZMod q), ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt hq]



private def AllPrime (ps : List ℕ) := ∀ p ∈ ps, Nat.Prime p
private theorem empty : AllPrime [] := by simp [AllPrime]
private theorem cons {p : ℕ} {ps : List ℕ} (h : p.Prime) (hs : AllPrime ps) :
    AllPrime (p :: ps) := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact h
  · exact hs _ hr

private theorem a1 {p : ℕ} (hp : p.Prime := by norm_num) : AllPrime [p] :=
  cons hp empty

private theorem a2 {p q : ℕ} (hp : p.Prime := by norm_num) (hq : q.Prime := by norm_num) : AllPrime [p, q] :=
  cons hp (cons hq empty)

private theorem a3 {p q r : ℕ} (hp : p.Prime := by norm_num) (hq : q.Prime := by norm_num) (hr : r.Prime := by norm_num) : AllPrime [p, q, r] :=
  cons hp (cons hq (cons hr empty))

private theorem a4 {p q r s : ℕ} (hp : p.Prime := by norm_num) (hq : q.Prime := by norm_num) (hr : r.Prime := by norm_num) (hs : s.Prime := by norm_num) : AllPrime [p, q, r, s] :=
  cons hp (cons hq (cons hr (cons hs empty)))

private theorem a5 {p q r s t : ℕ} (hp : p.Prime := by norm_num) (hq : q.Prime := by norm_num) (hr : r.Prime := by norm_num) (hs : s.Prime := by norm_num) (ht : t.Prime := by norm_num) : AllPrime [p, q, r, s, t] :=
  cons hp (cons hq (cons hr (cons hs (cons ht empty))))

private theorem a6 {p q r s t u : ℕ} (hp : p.Prime := by norm_num) (hq : q.Prime := by norm_num) (hr : r.Prime := by norm_num) (hs : s.Prime := by norm_num) (ht : t.Prime := by norm_num) (hu : u.Prime := by norm_num) : AllPrime [p, q, r, s, t, u] :=
  cons hp (cons hq (cons hr (cons hs (cons ht (cons hu empty)))))

private theorem a7 {p q r s t u v : ℕ} (hp : p.Prime := by norm_num) (hq : q.Prime := by norm_num) (hr : r.Prime := by norm_num) (hs : s.Prime := by norm_num) (ht : t.Prime := by norm_num) (hu : u.Prime := by norm_num) (hv : v.Prime := by norm_num) : AllPrime [p, q, r, s, t, u, v] :=
  cons hp (cons hq (cons hr (cons hs (cons ht (cons hu (cons hv empty))))))

/-- The listed primes cover all divisors of q-1; the modular checks give an element of order q-1. -/
private theorem certificate {q : ℕ} (g : ℕ) (ps : List ℕ) (hs : AllPrime ps)
    (h : 1 < q ∧ q < 2^64 ∧ ps.prod^64 % (q-1) = 0 ∧ powMod g (q-1) q = 1 ∧
      ps.all (fun p => decide (powMod g ((q-1)/p) q ≠ 1)) = true := by decide) : q.Prime := by
  obtain ⟨hq, hbound, cover, full, parts⟩ := h
  have hb : q - 1 < 2^64 := by omega
  apply lucas_primality q (g : ZMod q) ((powMod_eq_one_iff hq hb).mp full)
  intro p hp hd heq
  have hd' : p ∣ ps.prod := hp.dvd_of_dvd_pow (hd.trans (Nat.dvd_of_mod_eq_zero cover))
  obtain ⟨r, hr, hpr⟩ := (Prime.dvd_prod_iff hp.prime).mp hd'
  have eq := (Nat.prime_dvd_prime_iff_eq hp (hs _ hr)).mp hpr
  subst r
  have hne := of_decide_eq_true ((List.all_eq_true.mp parts) p hr)
  exact hne ((powMod_eq_one_iff hq (lt_of_le_of_lt (Nat.div_le_self _ _) hb)).mpr heq)

private theorem p65537 : Nat.Prime 65537 := by norm_num

private theorem p1389209 : Nat.Prime 1389209 :=
  certificate 3 [2, 173651]
    a2

private theorem p2070241 : Nat.Prime 2070241 :=
  certificate 22 [2, 3, 5, 19, 227]
    a5

private theorem p2127071 : Nat.Prime 2127071 :=
  certificate 11 [2, 5, 11, 61, 317]
    a5

private theorem p2199643 : Nat.Prime 2199643 :=
  certificate 2 [2, 3, 366607]
    a3

private theorem p2360999 : Nat.Prime 2360999 :=
  certificate 7 [2, 47, 25117]
    a3

private theorem p2416441 : Nat.Prime 2416441 :=
  certificate 7 [2, 3, 5, 13, 1549]
    a5

private theorem p2464751 : Nat.Prime 2464751 :=
  certificate 7 [2, 5, 9859]
    a3

private theorem p2602007 : Nat.Prime 2602007 :=
  certificate 5 [2, 11, 118273]
    a3

private theorem p2633783 : Nat.Prime 2633783 :=
  certificate 5 [2, 53, 24847]
    a3

private theorem p3029339 : Nat.Prime 3029339 :=
  certificate 6 [2, 13, 37, 47, 67]
    a5

private theorem p3300263 : Nat.Prime 3300263 :=
  certificate 7 [2, 7, 19, 653]
    a4

private theorem p4721999 : Nat.Prime 4721999 :=
  certificate 7 [2, 2360999]
    (a2 (hq := p2360999))

private theorem p6862333 : Nat.Prime 6862333 :=
  certificate 2 [2, 3, 571861]
    a3

private theorem p7549357 : Nat.Prime 7549357 :=
  certificate 5 [2, 3, 629113]
    a3

private theorem p8348773 : Nat.Prime 8348773 :=
  certificate 5 [2, 3, 53, 13127]
    a4

private theorem p11113673 : Nat.Prime 11113673 :=
  certificate 3 [2, 1389209]
    (a2 (hq := p1389209))

private theorem p14498647 : Nat.Prime 14498647 :=
  certificate 3 [2, 3, 2416441]
    (a3 (hr := p2416441))

private theorem p15612043 : Nat.Prime 15612043 :=
  certificate 2 [2, 3, 2602007]
    (a3 (hr := p2602007))

private theorem p17354219 : Nat.Prime 17354219 :=
  certificate 2 [2, 7, 677, 1831]
    a4

private theorem p17482847 : Nat.Prime 17482847 :=
  certificate 5 [2, 67, 130469]
    a3

private theorem p19561667 : Nat.Prime 19561667 :=
  certificate 2 [2, 89, 109897]
    a3

private theorem p25605071 : Nat.Prime 25605071 :=
  certificate 7 [2, 5, 31, 151, 547]
    a5

private theorem p29143141 : Nat.Prime 29143141 :=
  certificate 2 [2, 3, 5, 13, 37363]
    a5

private theorem p42659941 : Nat.Prime 42659941 :=
  certificate 14 [2, 3, 5, 19, 23, 1627]
    a6

private theorem p52121723 : Nat.Prime 52121723 :=
  certificate 2 [2, 881, 29581]
    a3

private theorem p57453527 : Nat.Prime 57453527 :=
  certificate 5 [2, 13, 37, 59723]
    a4

private theorem p100006561 : Nat.Prime 100006561 :=
  certificate 11 [2, 3, 5, 37, 1877]
    a5

private theorem p104897083 : Nat.Prime 104897083 :=
  certificate 7 [2, 3, 17482847]
    (a3 (hr := p17482847))

private theorem p141659971 : Nat.Prime 141659971 :=
  certificate 2 [2, 3, 5, 4721999]
    (a4 (hs := p4721999))

private theorem p352926923 : Nat.Prime 352926923 :=
  certificate 2 [2, 67, 2633783]
    (a3 (hr := p2633783))

private theorem p435746497 : Nat.Prime 435746497 :=
  certificate 5 [2, 3, 53, 42821]
    a4

private theorem p447829001 : Nat.Prime 447829001 :=
  certificate 3 [2, 5, 447829]
    a3

private theorem p476889587 : Nat.Prime 476889587 :=
  certificate 2 [2, 353, 675481]
    a3

private theorem p815730977 : Nat.Prime 815730977 :=
  certificate 3 [2, 229, 111317]
    a3

private theorem p832507937 : Nat.Prime 832507937 :=
  certificate 5 [2, 13, 59, 107, 317]
    a5

private theorem p849959827 : Nat.Prime 849959827 :=
  certificate 2 [2, 3, 141659971]
    (a3 (hr := p141659971))

private theorem p953975101 : Nat.Prime 953975101 :=
  certificate 2 [2, 3, 5, 13, 331, 739]
    a6

private theorem p1475795617 : Nat.Prime 1475795617 :=
  certificate 15 [2, 3, 29, 37, 14327]
    a5

private theorem p2112660037 : Nat.Prime 2112660037 :=
  certificate 5 [2, 3, 19561667]
    (a3 (hr := p19561667))

private theorem p2579667841 : Nat.Prime 2579667841 :=
  certificate 19 [2, 3, 5, 447859]
    a4

private theorem p3972555259 : Nat.Prime 3972555259 :=
  certificate 3 [2, 3, 7, 43, 2199643]
    (a5 (ht := p2199643))

private theorem p4338014017 : Nat.Prime 4338014017 :=
  certificate 5 [2, 3, 7, 31, 104119]
    a5

private theorem p5110698017 : Nat.Prime 5110698017 :=
  certificate 3 [2, 719, 222127]
    a3

private theorem p7621509937 : Nat.Prime 7621509937 :=
  certificate 5 [2, 3, 313, 507289]
    a4

private theorem p11246831411 : Nat.Prime 11246831411 :=
  certificate 2 [2, 5, 23, 149, 307, 1069]
    a6

private theorem p14063687591 : Nat.Prime 14063687591 :=
  certificate 14 [2, 5, 97, 14498647]
    (a4 (hs := p14498647))

private theorem p17995718017 : Nat.Prime 17995718017 :=
  certificate 10 [2, 3, 17, 918899]
    a4

private theorem p25605764801 : Nat.Prime 25605764801 :=
  certificate 3 [2, 5, 7, 11, 307, 677]
    a6

private theorem p32575757441 : Nat.Prime 32575757441 :=
  certificate 3 [2, 5, 23, 79, 109, 257]
    a6

private theorem p103910985281 : Nat.Prime 103910985281 :=
  certificate 3 [2, 5, 619, 524591]
    a4

private theorem p110081078977 : Nat.Prime 110081078977 :=
  certificate 10 [2, 3, 11, 52121723]
    (a4 (hs := p52121723))

private theorem p117051071617 : Nat.Prime 117051071617 :=
  certificate 5 [2, 3, 293, 541, 641]
    a5

private theorem p152604667841 : Nat.Prime 152604667841 :=
  certificate 3 [2, 5, 476889587]
    (a3 (hr := p476889587))

private theorem p188386299457 : Nat.Prime 188386299457 :=
  certificate 5 [2, 3, 23, 42659941]
    (a4 (hs := p42659941))

private theorem p225810627617 : Nat.Prime 225810627617 :=
  certificate 3 [2, 7, 409, 2464751]
    (a4 (hs := p2464751))

private theorem p250110826817 : Nat.Prime 250110826817 :=
  certificate 3 [2, 22279, 175411]
    a3

private theorem p378016357217 : Nat.Prime 378016357217 :=
  certificate 3 [2, 23, 19121, 26861]
    a4

private theorem p555122286497 : Nat.Prime 555122286497 :=
  certificate 3 [2, 179, 5227, 18541]
    a4

private theorem p673083563041 : Nat.Prime 673083563041 :=
  certificate 11 [2, 3, 5, 7, 109, 151, 4057]
    a7

private theorem p861859264579 : Nat.Prime 861859264579 :=
  certificate 3 [2, 3, 13, 849959827]
    (a4 (hs := p849959827))

private theorem p907766910977 : Nat.Prime 907766910977 :=
  certificate 3 [2, 811, 273271]
    a3

private theorem p1252099518401 : Nat.Prime 1252099518401 :=
  certificate 3 [2, 5, 433, 1249, 1447]
    a5

private theorem p1500664960903 : Nat.Prime 1500664960903 :=
  certificate 3 [2, 3, 250110826817]
    (a3 (hr := p250110826817))

private theorem p2068223441377 : Nat.Prime 2068223441377 :=
  certificate 5 [2, 3, 37, 5171, 112603]
    a5

private theorem p2505920246017 : Nat.Prime 2505920246017 :=
  certificate 5 [2, 3, 11, 19, 15612043]
    (a5 (ht := p15612043))

private theorem p3192202523137 : Nat.Prime 3192202523137 :=
  certificate 5 [2, 3, 11, 17, 11113673]
    (a5 (ht := p11113673))

private theorem p4500380029121 : Nat.Prime 4500380029121 :=
  certificate 3 [2, 5, 14063687591]
    (a3 (hr := p14063687591))

private theorem p4520690860027 : Nat.Prime 4520690860027 :=
  certificate 2 [2, 3, 11, 43, 211, 7549357]
    (a6 (hu := p7549357))

private theorem p5072985298081 : Nat.Prime 5072985298081 :=
  certificate 33 [2, 3, 5, 7, 29, 17354219]
    (a6 (hu := p17354219))

private theorem p6002659843613 : Nat.Prime 6002659843613 :=
  certificate 2 [2, 1500664960903]
    (a2 (hq := p1500664960903))

private theorem p10066079453921 : Nat.Prime 10066079453921 :=
  certificate 3 [2, 5, 7, 33637, 267193]
    a5

private theorem p11692495244897 : Nat.Prime 11692495244897 :=
  certificate 3 [2, 937, 2153, 181123]
    a4

private theorem p11905609260481 : Nat.Prime 11905609260481 :=
  certificate 7 [2, 3, 5, 13, 953975101]
    (a5 (ht := p953975101))

private theorem p21370852274017 : Nat.Prime 21370852274017 :=
  certificate 5 [2, 3, 7, 43, 13963, 52967]
    a6

private theorem p26632396569217 : Nat.Prime 26632396569217 :=
  certificate 7 [2, 3, 641, 1019, 106181]
    a5

private theorem p39079483563041 : Nat.Prime 39079483563041 :=
  certificate 3 [2, 5, 9539, 25605071]
    (a4 (hs := p25605071))

private theorem p66607482549857 : Nat.Prime 66607482549857 :=
  certificate 3 [2, 36229, 57453527]
    (a3 (hr := p57453527))

private theorem p80286886568257 : Nat.Prime 80286886568257 :=
  certificate 5 [2, 3, 223, 619, 3029339]
    (a5 (ht := p3029339))

private theorem p88081730029121 : Nat.Prime 88081730029121 :=
  certificate 3 [2, 5, 617, 883, 505231]
    a5

private theorem p93416589887041 : Nat.Prime 93416589887041 :=
  certificate 13 [2, 3, 5, 7, 53, 29143141]
    (a6 (hu := p29143141))

private theorem p97570202611457 : Nat.Prime 97570202611457 :=
  certificate 3 [2, 67, 19333, 294241]
    a4

private theorem p101322190411361 : Nat.Prime 101322190411361 :=
  certificate 3 [2, 5, 6037, 104897083]
    (a4 (hs := p104897083))

private theorem p173831026288417 : Nat.Prime 173831026288417 :=
  certificate 5 [2, 3, 7, 23, 11246831411]
    (a5 (ht := p11246831411))

private theorem p192085114995617 : Nat.Prime 192085114995617 :=
  certificate 3 [2, 6002659843613]
    (a2 (hq := p6002659843613))

private theorem p230221290411361 : Nat.Prime 230221290411361 :=
  certificate 11 [2, 3, 5, 151, 352926923]
    (a5 (ht := p352926923))

private theorem p281481952468097 : Nat.Prime 281481952468097 :=
  certificate 3 [2, 17, 19, 9661, 704719]
    a5

private theorem p288424624571297 : Nat.Prime 288424624571297 :=
  certificate 3 [2, 521, 2521, 6862333]
    (a4 (hs := p6862333))

private theorem p319770394715297 : Nat.Prime 319770394715297 :=
  certificate 3 [2, 7, 1823, 7577, 103349]
    a5

private theorem p320430606795521 : Nat.Prime 320430606795521 :=
  certificate 3 [2, 5, 13, 43, 447829001]
    (a5 (ht := p447829001))

private theorem p393273536839297 : Nat.Prime 393273536839297 :=
  certificate 5 [2, 3, 97, 179, 887, 66499]
    a6

private theorem p415362124464641 : Nat.Prime 415362124464641 :=
  certificate 3 [2, 5, 211, 233, 3300263]
    (a5 (ht := p3300263))

private theorem p458569648271617 : Nat.Prime 458569648271617 :=
  certificate 5 [2, 3, 7, 17, 601, 8348773]
    (a6 (hu := p8348773))

private theorem p468851439930977 : Nat.Prime 468851439930977 :=
  certificate 3 [2, 17, 861859264579]
    (a3 (hr := p861859264579))

private theorem p723310537604321 : Nat.Prime 723310537604321 :=
  certificate 3 [2, 5, 4520690860027]
    (a3 (hr := p4520690860027))

private theorem p742470842819777 : Nat.Prime 742470842819777 :=
  certificate 5 [2, 7, 503, 1549, 2127071]
    (a5 (ht := p2127071))

private theorem p808245885798977 : Nat.Prime 808245885798977 :=
  certificate 3 [2, 1657, 7621509937]
    (a3 (hr := p7621509937))

private theorem p1537156422138497 : Nat.Prime 1537156422138497 :=
  certificate 3 [2, 3023, 3972555259]
    (a3 (hr := p3972555259))

private theorem p24759631977306977 : Nat.Prime 24759631977306977 :=
  certificate 3 [2, 366239, 2112660037]
    (a3 (hr := p2112660037))

end EighthPowerCertificates

open EighthPowerCertificates

theorem OMA.solution : OMA.R_OeisA218656_conjecture_3_R1.H1 := by
  intro n hn hu he
  interval_cases n
  · exact ⟨1, by decide, by decide, (by decide)⟩
  · exact ⟨1, by decide, by decide, p65537⟩
  · exact (he (by decide)).elim
  · exact (he (by decide)).elim
  · exact ⟨5, by decide, by decide, p2070241⟩
  · exact ⟨3, by decide, by decide, p100006561⟩
  · exact ⟨2, by decide, by decide, p815730977⟩
  · exact ⟨3, by decide, by decide, p1475795617⟩
  · exact ⟨7, by decide, by decide, p435746497⟩
  · exact ⟨8, by decide, by decide, p832507937⟩
  · exact ⟨8, by decide, by decide, p2579667841⟩
  · exact ⟨9, by decide, by decide, p4338014017⟩
  · exact ⟨7, by decide, by decide, p25605764801⟩
  · exact ⟨13, by decide, by decide, p5110698017⟩
  · exact ⟨7, by decide, by decide, p110081078977⟩
  · exact ⟨8, by decide, by decide, p152604667841⟩
  · exact ⟨17, by decide, by decide, p17995718017⟩
  · exact ⟨17, by decide, by decide, p32575757441⟩
  · exact ⟨11, by decide, by decide, p378016357217⟩
  · exact ⟨17, by decide, by decide, p117051071617⟩
  · exact ⟨20, by decide, by decide, p103910985281⟩
  · exact ⟨19, by decide, by decide, p225810627617⟩
  · exact ⟨23, by decide, by decide, p188386299457⟩
  · exact ⟨19, by decide, by decide, p673083563041⟩
  · exact ⟨22, by decide, by decide, p555122286497⟩
  · exact ⟨22, by decide, by decide, p907766910977⟩
  · exact (he (by decide)).elim
  · exact ⟨25, by decide, by decide, p1252099518401⟩
  · exact ⟨16, by decide, by decide, p11692495244897⟩
  · exact ⟨27, by decide, by decide, p2068223441377⟩
  · exact ⟨25, by decide, by decide, p4500380029121⟩
  · exact ⟨32, by decide, by decide, p2505920246017⟩
  · exact ⟨33, by decide, by decide, p3192202523137⟩
  · exact ⟨19, by decide, by decide, p39079483563041⟩
  · exact ⟨35, by decide, by decide, p5072985298081⟩
  · exact (he (by decide)).elim
  · exact (he (by decide)).elim
  · exact ⟨37, by decide, by decide, p10066079453921⟩
  · exact ⟨39, by decide, by decide, p11905609260481⟩
  · exact ⟨17, by decide, by decide, p281481952468097⟩
  · exact ⟨36, by decide, by decide, p26632396569217⟩
  · exact ⟨42, by decide, by decide, p21370852274017⟩
  · exact ⟨31, by decide, by decide, p97570202611457⟩
  · exact ⟨28, by decide, by decide, p192085114995617⟩
  · exact ⟨38, by decide, by decide, p66607482549857⟩
  · exact ⟨38, by decide, by decide, p88081730029121⟩
  · exact ⟨41, by decide, by decide, p80286886568257⟩
  · exact ⟨42, by decide, by decide, p93416589887041⟩
  · exact ⟨34, by decide, by decide, p320430606795521⟩
  · exact ⟨33, by decide, by decide, p458569648271617⟩
  · exact ⟨50, by decide, by decide, p101322190411361⟩
  · exact (he (by decide)).elim
  · exact ⟨34, by decide, by decide, p808245885798977⟩
  · exact ⟨51, by decide, by decide, p173831026288417⟩
  · exact ⟨43, by decide, by decide, p468851439930977⟩
  · exact ⟨53, by decide, by decide, p230221290411361⟩
  · exact ⟨49, by decide, by decide, p393273536839297⟩
  · exact ⟨56, by decide, by decide, p288424624571297⟩
  · exact ⟨58, by decide, by decide, p319770394715297⟩
  · exact ⟨56, by decide, by decide, p415362124464641⟩
  · exact ⟨11, by decide, by decide, p24759631977306977⟩
  · exact ⟨46, by decide, by decide, p1537156422138497⟩
  · exact ⟨56, by decide, by decide, p742470842819777⟩
  · exact ⟨59, by decide, by decide, p723310537604321⟩
