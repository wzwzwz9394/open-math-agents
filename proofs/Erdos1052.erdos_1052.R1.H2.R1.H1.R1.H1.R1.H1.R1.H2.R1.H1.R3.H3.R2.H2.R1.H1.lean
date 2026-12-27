import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H3_R2_H2_R1
import Mathlib

/-! Two exact continuation states for the 17-absent next-11 branch. Uses the W43 checker adapted from @nocluetoday and the reduction of @alanaut24. -/

section
/- Common multiplier of the two sides when the primes 23, 137 and 547
are restored to the seventh-power balance. -/

namespace MathFleet.W99

theorem scale_balance (u v x y : Nat) (h : u * 256 * x = v * 243 * y) :
    u * 2188 * (24 * (138 * (548 * x))) =
      v * 2187 * (23 * (137 * (547 * y))) := by
  calc
    _ = (u * x) * (2188 * 24 * 138 * 548) := by ac_rfl
    _ = (u * x) * (15512373 * 256) := rfl
    _ = 15512373 * (u * 256 * x) := by ac_rfl
    _ = 15512373 * (v * 243 * y) := congrArg (15512373 * ·) h
    _ = (v * y) * (15512373 * 243) := by ac_rfl
    _ = (v * y) * (2187 * 23 * 137 * 547) := rfl
    _ = _ := by ac_rfl

end MathFleet.W99
end
section
/- Restore the three primes removed from the exponent-seven unitary-perfect
balance.  The next-prime hypothesis selects the W43 branch 5, 7, 13. -/

namespace MathFleet.W99

open scoped BigOperators

def restore (P : Finset ℕ) : Finset ℕ := insert 23 (insert 137 (insert 547 P))

theorem restored_balance {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ))
    (E : (2^a+1)*256*(∏ p ∈ P, (p+1)) = 2^(a+1)*243*(∏ p ∈ P, p)) :
    (2^a+1)*2188*(∏ p ∈ restore P, (p+1)) =
      2^(a+1)*2187*(∏ p ∈ restore P, p) := by
  have h23 : 23 ∉ P := fun h => (hP 23 h).2.2 (by decide)
  have h137 : 137 ∉ P := fun h => (hP 137 h).2.2 (by decide)
  have h547 : 547 ∉ P := fun h => (hP 547 h).2.2 (by decide)
  have h23' : (23 : ℕ) ∉ insert 137 (insert 547 P) := by simpa using h23
  have h137' : (137 : ℕ) ∉ insert 547 P := by simpa using h137
  simp only [restore, Finset.prod_insert h23', Finset.prod_insert h137', Finset.prod_insert h547]
  exact scale_balance _ _ _ _ E


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem prime_547 : Nat.Prime 547 := by norm_num

theorem restored_primes {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ)) :
    (∀ p ∈ restore P, p.Prime ∧ p ≠ 2) ∧ 3 ∉ restore P := by
  constructor
  · intro p hp
    simp only [restore, Finset.mem_insert] at hp
    rcases hp with rfl | rfl | rfl | hp
    · decide
    · decide
    · exact ⟨prime_547, by decide⟩
    · exact ⟨(hP p hp).1, by have := (hP p hp).2.1; omega⟩
  · simpa [restore] using (show 3 ∉ P from fun h => (lt_irrefl 3) (hP 3 h).2.1)

theorem restored_next {P : Finset ℕ}
    (hcover : insert 13 ({5,7} : Finset ℕ) ⊆ P)
    (hnext : ∀ p ∈ P, p < 14 → p ∈ insert 13 ({5,7} : Finset ℕ)) :
    (∀ x ∈ ([13,7,5,23,137,547] : List ℕ), x ∈ restore P) ∧
      ∀ p ∈ restore P, p < 14 → p ∈ ([13,7,5,23,137,547] : List ℕ) := by
  constructor
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    simp only [restore, Finset.mem_insert]
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (hcover (by decide))))
    · exact Or.inr (Or.inr (Or.inr (hcover (by decide))))
    · exact Or.inr (Or.inr (Or.inr (hcover (by decide))))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  · intro p hp hlt
    simp only [restore, Finset.mem_insert] at hp
    rcases hp with rfl | rfl | rfl | hp
    · omega
    · omega
    · omega
    · have hx := hnext p hp hlt
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> decide

end MathFleet.W99
end
section
/-
Small accepted arithmetic helpers for the exponent-seven initial states.
The proofs are copied verbatim from accepted upstream reductions credited
to @adammcarter, at immutable upstream commit
7513dc620b7c12c4237e7809dc2369311ee17733.

The first two helpers occur in
R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (lines 1351 and 1820);
the latter two occur in
R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (lines 6118 and 7364).
Only the containing namespace and import list change. These small copies
avoid loading the larger fourth reduction for development checks.
-/

open scoped BigOperators
namespace SevenInitialBudget

theorem three_not_dvd_rhs {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P) :
    ¬ 3 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := by
  intro h3
  rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3 with h | h
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp
      (Nat.prime_three.dvd_of_dvd_pow h)
    omega
  · obtain ⟨p, hp, h3p⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp h
    rw [(Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP p hp).1).mp h3p] at h3P
    exact h3P hp

theorem one_add_pow_dvd_of_odd_mul {z e0 e : ℕ} (h : e % (2 * e0) = e0) :
    1 + z ^ e0 ∣ 1 + z ^ e := by
  obtain ⟨t, rfl⟩ : ∃ t, e = e0 * (2 * t + 1) := ⟨e / (2 * e0), by
    have := Nat.div_add_mod e (2 * e0)
    rw [h] at this
    linarith [this]⟩
  have hd := Odd.nat_add_dvd_pow_add_pow (z ^ e0) 1 (n := 2 * t + 1) ⟨t, rfl⟩
  rw [one_pow, ← pow_mul] at hd
  simpa [add_comm] using hd

theorem two_pow_add_one_dvd_of_odd_mul {d m : ℕ} (h : m % (2 * d) = d) : 2 ^ d + 1 ∣ 2 ^ m + 1 := by
  have h1 := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := d) (e := m) h
  rwa [add_comm 1 (2 ^ d), add_comm 1 (2 ^ m)] at h1

theorem budget_kernel3 {m e : ℕ} {P S : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hS : S ⊆ P) (h : 3 ^ (e + 1) ∣ (2 ^ m + 1) * ∏ p ∈ S, (p + 1)) : False := by
  have h1 : (2 ^ m + 1) * ∏ p ∈ S, (p + 1) ∣ (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) := by
    have := mul_dvd_mul_left (2 ^ m + 1) (Finset.prod_dvd_prod_of_subset _ _ (fun p => p + 1) hS)
    exact this.trans ⟨1 + 3 ^ e, by ring⟩
  have h2 := h.trans h1
  rw [E, pow_succ] at h2
  have e1 : 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p = 3 ^ e * (2 ^ (m + 1) * ∏ p ∈ P, p) := by ring
  rw [e1] at h2
  exact three_not_dvd_rhs hP h3P (Nat.dvd_of_mul_dvd_mul_left (by positivity) h2)

end SevenInitialBudget
end
section
/- Adapted from @nocluetoday, open-math-agents PR #52334, immutable head
437342f54bc5f1b4e2771b7175215298c7bbe742 (2026-12-04 source inspection).
The original proof credits the ancestor reductions and PRs #42246 and #43638.
This worker adapts the generic bounds and checker to exponent seven. The
exponent-five target and PR remain untouched. No certificate is assumed. -/

namespace SevenArith
def hints (k : Nat) : Nat := (if k < 128 then (if k < 64 then (if k < 32 then (if k < 16 then (if k < 8 then (if k < 4 then (if k < 2 then (if k < 1 then 257 else 126928166903862985130902556499699827) else (if k < 3 then 352893324896725289193404383723609 else 2809684066345477146858929350614577)) else (if k < 6 then (if k < 5 then 17568916797064001 else 1616580387357433422324685866997635672603414821) else (if k < 7 then 90059724556599883120280027 else 507619355024348011049022689))) else (if k < 12 then (if k < 10 then (if k < 9 then 362783850562251006477836293 else 39809771177025946699) else (if k < 11 then 4574198928281174430271997 else 345646873042330424625552827021)) else (if k < 14 then (if k < 13 then 471802416750165527617637674853591 else 41152866781022154790785581315971080817474090001) else (if k < 15 then 54353493550090854539879 else 20365804684742884916974703027)))) else (if k < 24 then (if k < 20 then (if k < 18 then (if k < 17 then 1900093054194637910248224607807903480411 else 382865763854971643657623675965746329363253) else (if k < 19 then 3275087554490073682824457726849651009 else 17707205262992071)) else (if k < 22 then (if k < 21 then 12199495435117563807405917385547 else 12982203255580526323) else (if k < 23 then 13991703968157816463590540108191 else 140550034418618250896089))) else (if k < 28 then (if k < 26 then (if k < 25 then 466853576950732684466811873119509 else 1463104750860136516980269255890252599421365834497) else (if k < 27 then 135874595200873403030481432602463243335876429443 else 7711905741299704869639802084259664557)) else (if k < 30 then (if k < 29 then 225872379386256005653 else 3525914966476299101) else (if k < 31 then 3849125421522869296880008398313 else 52330117108865965903))))) else (if k < 48 then (if k < 40 then (if k < 36 then (if k < 34 then (if k < 33 then 3002992000111008445164346859359249 else 272800583151874749859) else (if k < 35 then 8309320334019861137588419730453423 else 591943748598707227515682328273033865553)) else (if k < 38 then (if k < 37 then 17571839419547579 else 67784888231533381696127799675817) else (if k < 39 then 816768461492276588451962364386286313213164851532283 else 10021368412956420721))) else (if k < 44 then (if k < 42 then (if k < 41 then 1612702218329821999949 else 58101506484647787998054064647) else (if k < 43 then 147266292291733 else 5816182248376444528652943757727881)) else (if k < 46 then (if k < 45 then 1358309052109276201330942905146932649 else 560021980042534769014633552274063) else (if k < 47 then 490943081901960404898560800454657401988299987 else 517802216290588751490113976847)))) else (if k < 56 then (if k < 52 then (if k < 50 then (if k < 49 then 1949313199459 else 8966645835964507712557920661) else (if k < 51 then 3646806716339906598559 else 722932919652288205461357931)) else (if k < 54 then (if k < 53 then 4807529473251460105804841917 else 422095260008988257677) else (if k < 55 then 535593843939106956627737 else 53137216070177393436233684283173839))) else (if k < 60 then (if k < 58 then (if k < 57 then 95634419074036021991660759 else 25958475677913575773629586329069644591077) else (if k < 59 then 229771185207154022228759075006208901 else 1649367454786816044666089490723361847)) else (if k < 62 then (if k < 61 then 132540633152746996353408793861351 else 127009102415645880394946067131) else (if k < 63 then 71335699578546269 else 95733786637363662538229)))))) else (if k < 96 then (if k < 80 then (if k < 72 then (if k < 68 then (if k < 66 then (if k < 65 then 153159812461910978486117 else 534119141332633) else (if k < 67 then 683626390091 else 73095545099070157940238838260961)) else (if k < 70 then (if k < 69 then 98521063551345138709 else 2792281639182264953) else (if k < 71 then 41006819229809063381 else 1254202866155329721))) else (if k < 76 then (if k < 74 then (if k < 73 then 7943655569406493548887119681 else 266129946659048774558657) else (if k < 75 then 147578600415834537876764518001529938363348821 else 538046577053550881)) else (if k < 78 then (if k < 77 then 4690474124295542063060153310523 else 172253933853017841445569683476686277) else (if k < 79 then 405789436632688226123716159628161 else 4249086131309813)))) else (if k < 88 then (if k < 84 then (if k < 82 then (if k < 81 then 34951702035897598319 else 621930356122871419786779343) else (if k < 83 then 1114100088016615367 else 497470021013279099789)) else (if k < 86 then (if k < 85 then 38936832024598174838391041 else 136203266642203374742360782357667) else (if k < 87 then 126054306625491511 else 513162401262151))) else (if k < 92 then (if k < 90 then (if k < 89 then 35117896641127936908539 else 28565527468214490720243520813961) else (if k < 91 then 4385737825158591431317 else 62335089578039967613)) else (if k < 94 then (if k < 93 then 594703559695343985145866550312933 else 1299493900286282893750524823) else (if k < 95 then 96768618415951836185023504264453 else 150826995203432109137459278387))))) else (if k < 112 then (if k < 104 then (if k < 100 then (if k < 98 then (if k < 97 then 17261416416235921 else 31861874271967401684955731191) else (if k < 99 then 8934503635702479986497 else 3271966116333682404062600390325497)) else (if k < 102 then (if k < 101 then 148686995268717646233047 else 90863258669831742689764203808722395295997) else (if k < 103 then 3384653262484541352573610588069 else 351832240065865530151849))) else (if k < 108 then (if k < 106 then (if k < 105 then 7454003 else 1487930233) else (if k < 107 then 15635224829420344258619535689363488355065781 else 24185391100331881860960422663)) else (if k < 110 then (if k < 109 then 1650031081523265551348312673073 else 25726774426785967762552275273835132109) else (if k < 111 then 749681325910729542554003560687 else 346335127065509)))) else (if k < 120 then (if k < 116 then (if k < 114 then (if k < 113 then 11851619084821426070777 else 151643336917875941543057711) else (if k < 115 then 79560659960153754825166513 else 34794955427871483592716599)) else (if k < 118 then (if k < 117 then 1746929348965716737 else 1652418065899220807466079420713214199690797) else (if k < 119 then 23564198488027 else 69700257082751552266702528049387))) else (if k < 124 then (if k < 122 then (if k < 121 then 88128041629594277 else 39923208389509941355525271693404997) else (if k < 123 then 1309653898657689229300909412572202021 else 6112221610722669746872717)) else (if k < 126 then (if k < 125 then 139220184811117 else 1967801767188772696363551774265935125801) else (if k < 127 then 59154807007939 else 508572652953316923556066118446408068778395050237))))))) else (if k < 192 then (if k < 160 then (if k < 144 then (if k < 136 then (if k < 132 then (if k < 130 then (if k < 129 then 3557302429896561472348301306343911 else 65227232740540929542912481416410586309865569353) else (if k < 131 then 82272880524308249 else 63258875543655788291)) else (if k < 134 then (if k < 133 then 674211960092244657446718848802051702053 else 1457346228695521605342359) else (if k < 135 then 2080144561123675681941849708983 else 2936895479736107))) else (if k < 140 then (if k < 138 then (if k < 137 then 254524536849957217 else 2912462873577557991329689) else (if k < 139 then 158192004281947 else 200711411056012908568192331)) else (if k < 142 then (if k < 141 then 1394510413669766166411635240083 else 552462530931619367323213) else (if k < 143 then 403465032024839186351866372934299803817390630328159120335183 else 13676359092040669871747)))) else (if k < 152 then (if k < 148 then (if k < 146 then (if k < 145 then 622915279357040822519 else 5086096512444889) else (if k < 147 then 4229717435360107159567436494571 else 1917108865206890261510437187)) else (if k < 150 then (if k < 149 then 7231930168075529639754233706911074225195935236363 else 34454763602405999) else (if k < 151 then 56894710958061260375632208536669 else 371406150295499039543094311106384513689))) else (if k < 156 then (if k < 154 then (if k < 153 then 1712587887280738478077 else 11791083319759687) else (if k < 155 then 4020238477479879270137 else 4281804531039052678560611830435920088751)) else (if k < 158 then (if k < 157 then 146396652641394621688937421119145452173939 else 57145144127096568770339819448177859) else (if k < 159 then 37861078108391899 else 376334191089114646923753571))))) else (if k < 176 then (if k < 168 then (if k < 164 then (if k < 162 then (if k < 161 then 911632834590885733477 else 31166472588691588361) else (if k < 163 then 6506649309549280096660424247581 else 117175267973733161324156069)) else (if k < 166 then (if k < 165 then 1990564533172854805911431 else 4476293657411772123818540512771) else (if k < 167 then 1390695337317722651 else 581794480722510800743368154901))) else (if k < 172 then (if k < 170 then (if k < 169 then 10228365824797013 else 51096746931897328243) else (if k < 171 then 1834682467957278972196817938303 else 84028678418467417)) else (if k < 174 then (if k < 173 then 12049053222791898133 else 4066480632287) else (if k < 175 then 3819564798264089697477162515543 else 14737461049)))) else (if k < 184 then (if k < 180 then (if k < 178 then (if k < 177 then 32097805381 else 1333922998224874871775080383955692787579) else (if k < 179 then 637534954046252613406219 else 15482661868294873823)) else (if k < 182 then (if k < 181 then 3419837047334846783266743475801 else 265939160666237647) else (if k < 183 then 1118429841019 else 13605283126448868501255417047))) else (if k < 188 then (if k < 186 then (if k < 185 then 4081398299323 else 56548214812777226915198241525202587447679) else (if k < 187 then 14790172818686436601 else 24915969623404469738237)) else (if k < 190 then (if k < 189 then 592602295764629401 else 635351527451) else (if k < 191 then 169222465120776242771 else 143083014660427720193204361922044757)))))) else (if k < 224 then (if k < 208 then (if k < 200 then (if k < 196 then (if k < 194 then (if k < 193 then 8710269822791439613202702406448121521 else 1197678189736440337455264839457533) else (if k < 195 then 867238447939260801440959512454278313 else 1737482790248417)) else (if k < 198 then (if k < 197 then 2710866180332927 else 81001099603) else (if k < 199 then 903302304029673534257557044761 else 889550311645623326632033))) else (if k < 204 then (if k < 202 then (if k < 201 then 2453144772549659 else 1995934811879726761) else (if k < 203 then 80047497896257213153819087 else 88444341945365776261218383977724767935288058271)) else (if k < 206 then (if k < 205 then 1790641957943828480129 else 569) else (if k < 207 then 3618729233272098490547141 else 112017389309075120969743)))) else (if k < 216 then (if k < 212 then (if k < 210 then (if k < 209 then 781947770121880499826521585604285607 else 245578135475909977284291371670046721341) else (if k < 211 then 464901517647770019482774982275756104130777 else 84226478981579494789)) else (if k < 214 then (if k < 213 then 951071352698639106293 else 49110154580530748293890539017859) else (if k < 215 then 1302722630514917994528677198581613942735088887 else 7999974042878922228086617745203))) else (if k < 220 then (if k < 218 then (if k < 217 then 181885103806733567 else 457387593003537140323) else (if k < 219 then 1412264914708331 else 7684406202818495550934980329235414455789437477)) else (if k < 222 then (if k < 221 then 11437842156178935656075569498523467 else 317131245701) else (if k < 223 then 289897793 else 1261949895802327))))) else (if k < 240 then (if k < 232 then (if k < 228 then (if k < 226 then (if k < 225 then 2723078178989238150995283483043735840840781 else 730199451423406624501493) else (if k < 227 then 490403 else 13939768911004755503448601)) else (if k < 230 then (if k < 229 then 156646014974510710267 else 227871122983030554586583237) else (if k < 231 then 31793687303298705091 else 208982633932573193621302624341845687))) else (if k < 236 then (if k < 234 then (if k < 233 then 7275792199615963441849 else 286463180323389517826563753699) else (if k < 235 then 8228832787757621758508330151959 else 833328034600800668202771636577867)) else (if k < 238 then (if k < 237 then 14297419299859639 else 6986565206867876355600039061876339284431256403) else (if k < 239 then 10051870847113 else 33066889504169)))) else (if k < 248 then (if k < 244 then (if k < 242 then (if k < 241 then 6019039406829286603 else 15540770892923959522877113) else (if k < 243 then 145876246273898627073453909151 else 183643879122073)) else (if k < 246 then (if k < 245 then 9295448484004971667131175307 else 741106655072274962153783) else (if k < 247 then 8432233998980965344521071 else 617678177436389519897326680168409))) else (if k < 252 then (if k < 250 then (if k < 249 then 2256909117125104274868684760922069666562731 else 167977652020725317328310321) else (if k < 251 then 17321052615947238779718607 else 84559152376067382539)) else (if k < 254 then (if k < 253 then 31120823514397 else 651673513859247662150930213803121) else (if k < 255 then 127206395251340224887844351 else (if k < 256 then 479115662600123608554428027 else 347)))))))))
def retry (p : Nat) : Nat := (if p < 18685 then (if p < 1495 then (if p < 469 then (if p < 235 then (if p < 129 then (if p < 77 then (if p < 51 then (if p < 33 then (if p < 21 then 3 else 3) else (if p < 35 then 3 else (if p < 39 then 5 else 3))) else (if p < 57 then (if p < 55 then 3 else 5) else (if p < 65 then 3 else (if p < 69 then 5 else 3)))) else (if p < 95 then (if p < 87 then (if p < 85 then 7 else 5) else (if p < 91 then 3 else (if p < 93 then 7 else 3))) else (if p < 111 then (if p < 105 then 5 else 3) else (if p < 115 then 3 else (if p < 119 then 5 else 7))))) else (if p < 187 then (if p < 155 then (if p < 141 then (if p < 133 then 3 else 7) else (if p < 143 then 3 else (if p < 145 then 11 else 5))) else (if p < 161 then (if p < 159 then 5 else 3) else (if p < 165 then 7 else (if p < 183 then 3 else 3)))) else (if p < 215 then (if p < 203 then (if p < 201 then 11 else 3) else (if p < 205 then 7 else (if p < 209 then 5 else 11))) else (if p < 219 then (if p < 217 then 5 else 7) else (if p < 221 then 3 else (if p < 231 then 13 else 3)))))) else (if p < 335 then (if p < 291 then (if p < 265 then (if p < 253 then (if p < 237 then 5 else 3) else (if p < 255 then 11 else (if p < 259 then 3 else 7))) else (if p < 273 then (if p < 267 then 5 else 3) else (if p < 285 then 3 else (if p < 287 then 3 else 7)))) else (if p < 319 then (if p < 301 then (if p < 295 then 3 else 5) else (if p < 303 then 7 else (if p < 305 then 3 else 5))) else (if p < 323 then (if p < 321 then 11 else 3) else (if p < 327 then 17 else (if p < 329 then 3 else 7))))) else (if p < 415 then (if p < 395 then (if p < 341 then (if p < 339 then 5 else 3) else (if p < 377 then 11 else (if p < 381 then 13 else 3))) else (if p < 407 then (if p < 403 then 5 else 13) else (if p < 411 then 11 else (if p < 413 then 3 else 7)))) else (if p < 445 then (if p < 429 then (if p < 417 then 5 else 3) else (if p < 435 then 3 else (if p < 437 then 3 else 19))) else (if p < 451 then (if p < 447 then 5 else 3) else (if p < 453 then 11 else (if p < 455 then 3 else 5))))))) else (if p < 791 then (if p < 627 then (if p < 535 then (if p < 511 then (if p < 473 then (if p < 471 then 7 else 3) else (if p < 493 then 11 else (if p < 505 then 17 else 5))) else (if p < 517 then (if p < 515 then 7 else 5) else (if p < 519 then 11 else (if p < 527 then 3 else 17)))) else (if p < 583 then (if p < 551 then (if p < 543 then 5 else 3) else (if p < 559 then 19 else (if p < 561 then 13 else 3))) else (if p < 597 then (if p < 591 then 11 else 3) else (if p < 615 then 3 else (if p < 623 then 3 else 7))))) else (if p < 703 then (if p < 665 then (if p < 645 then (if p < 629 then 3 else 17) else (if p < 655 then 3 else (if p < 663 then 5 else 3))) else (if p < 679 then (if p < 671 then 5 else 11) else (if p < 689 then 7 else (if p < 695 then 13 else 5)))) else (if p < 763 then (if p < 713 then (if p < 707 then 19 else 7) else (if p < 745 then 23 else (if p < 755 then 5 else 5))) else (if p < 779 then (if p < 767 then 7 else 13) else (if p < 781 then 19 else (if p < 785 then 11 else 5)))))) else (if p < 1023 then (if p < 915 then (if p < 871 then (if p < 815 then (if p < 803 then 7 else 11) else (if p < 835 then 5 else (if p < 851 then 5 else 23))) else (if p < 895 then (if p < 885 then 13 else 3) else (if p < 903 then 5 else (if p < 905 then 3 else 5)))) else (if p < 965 then (if p < 935 then (if p < 923 then 3 else 13) else (if p < 943 then 5 else (if p < 959 then 23 else 7))) else (if p < 989 then (if p < 987 then 5 else 3) else (if p < 1007 then 23 else (if p < 1015 then 19 else 5))))) else (if p < 1247 then (if p < 1141 then (if p < 1045 then (if p < 1027 then 3 else 13) else (if p < 1081 then 5 else (if p < 1095 then 23 else 3))) else (if p < 1221 then (if p < 1207 then 7 else 17) else (if p < 1235 then 3 else (if p < 1243 then 5 else 11)))) else (if p < 1333 then (if p < 1261 then (if p < 1253 then 29 else 7) else (if p < 1311 then 13 else (if p < 1313 then 3 else 13))) else (if p < 1379 then (if p < 1343 then 31 else 17) else (if p < 1407 then 7 else (if p < 1491 then 3 else 3)))))))) else (if p < 4935 then (if p < 2923 then (if p < 2065 then (if p < 1751 then (if p < 1605 then (if p < 1507 then (if p < 1501 then 5 else 19) else (if p < 1517 then 11 else (if p < 1547 then 37 else 7))) else (if p < 1633 then (if p < 1615 then 3 else 5) else (if p < 1645 then 23 else (if p < 1743 then 5 else 3)))) else (if p < 1807 then (if p < 1771 then (if p < 1767 then 17 else 3) else (if p < 1785 then 7 else (if p < 1793 then 3 else 11))) else (if p < 2047 then (if p < 1853 then 13 else 17) else (if p < 2055 then 23 else (if p < 2059 then 3 else 29))))) else (if p < 2235 then (if p < 2167 then (if p < 2091 then (if p < 2067 then 5 else 3) else (if p < 2101 then 3 else (if p < 2163 then 11 else 3))) else (if p < 2185 then (if p < 2173 then 11 else 41) else (if p < 2201 then 5 else (if p < 2233 then 31 else 7)))) else (if p < 2407 then (if p < 2255 then (if p < 2247 then 3 else 3) else (if p < 2265 then 5 else (if p < 2291 then 3 else 29))) else (if p < 2431 then (if p < 2415 then 29 else 3) else (if p < 2627 then 11 else (if p < 2751 then 37 else 3)))))) else (if p < 3567 then (if p < 3081 then (if p < 3013 then (if p < 2983 then (if p < 2941 then 37 else 17) else (if p < 3003 then 19 else (if p < 3007 then 3 else 31))) else (if p < 3045 then (if p < 3043 then 23 else 17) else (if p < 3055 then 3 else (if p < 3071 then 5 else 37)))) else (if p < 3477 then (if p < 3403 then (if p < 3255 then 3 else 3) else (if p < 3431 then 41 else (if p < 3439 then 47 else 19))) else (if p < 3531 then (if p < 3503 then 3 else 31) else (if p < 3535 then 3 else (if p < 3551 then 5 else 53))))) else (if p < 4191 then (if p < 4047 then (if p < 3795 then (if p < 3633 then 3 else 3) else (if p < 3913 then 3 else (if p < 3955 then 7 else 5))) else (if p < 4087 then (if p < 4081 then 3 else 7) else (if p < 4123 then 61 else (if p < 4183 then 7 else 47)))) else (if p < 4403 then (if p < 4321 then (if p < 4223 then 3 else 41) else (if p < 4323 then 29 else (if p < 4371 then 3 else 3))) else (if p < 4503 then (if p < 4495 then 7 else 5) else (if p < 4505 then 3 else (if p < 4531 then 5 else 23))))))) else (if p < 9727 then (if p < 6955 then (if p < 6095 then (if p < 5771 then (if p < 5005 then (if p < 4991 then 3 else 7) else (if p < 5133 then 5 else (if p < 5587 then 3 else 37))) else (if p < 5871 then (if p < 5863 then 29 else 11) else (if p < 5883 then 3 else (if p < 5983 then 3 else 31)))) else (if p < 6681 then (if p < 6601 then (if p < 6123 then 5 else 3) else (if p < 6603 then 7 else (if p < 6643 then 3 else 7))) else (if p < 6715 then (if p < 6685 then 3 else 5) else (if p < 6837 then 5 else (if p < 6851 then 3 else 13))))) else (if p < 8635 then (if p < 7141 then (if p < 7003 then (if p < 6987 then 5 else 3) else (if p < 7093 then 47 else (if p < 7095 then 41 else 3))) else (if p < 8083 then (if p < 7221 then 37 else 3) else (if p < 8255 then 59 else (if p < 8383 then 5 else 83)))) else (if p < 8827 then (if p < 8671 then (if p < 8643 then 5 else 3) else (if p < 8695 then 13 else (if p < 8823 then 5 else 3))) else (if p < 9541 then (if p < 9471 then 7 else 3) else (if p < 9545 then 7 else (if p < 9635 then 5 else 5)))))) else (if p < 13287 then (if p < 11523 then (if p < 10047 then (if p < 9951 then (if p < 9867 then 71 else 3) else (if p < 9983 then 3 else (if p < 10011 then 67 else 3))) else (if p < 10921 then (if p < 10137 then 3 else 3) else (if p < 11005 then 67 else (if p < 11387 then 5 else 59)))) else (if p < 12191 then (if p < 11935 then (if p < 11543 then 3 else 7) else (if p < 11937 then 5 else (if p < 12183 then 3 else 3))) else (if p < 12255 then (if p < 12243 then 73 else 3) else (if p < 12727 then 3 else (if p < 13015 then 11 else 5))))) else (if p < 16511 then (if p < 14287 then (if p < 13983 then (if p < 13363 then 3 else 7) else (if p < 14065 then 3 else (if p < 14091 then 5 else 3))) else (if p < 15181 then (if p < 14351 then 7 else 113) else (if p < 15655 then 17 else (if p < 16383 then 5 else 3)))) else (if p < 17391 then (if p < 16851 then (if p < 16815 then 11 else 3) else (if p < 17017 then 3 else (if p < 17143 then 7 else 7))) else (if p < 17871 then (if p < 17535 then 3 else (if p < 17655 then 3 else 3)) else (if p < 17967 then 3 else (if p < 18105 then 3 else 3))))))))) else (if p < 316407 then (if p < 77691 then (if p < 37587 then (if p < 26367 then (if p < 22015 then (if p < 19227 then (if p < 18795 then (if p < 18721 then 5 else 97) else (if p < 19057 then 3 else (if p < 19135 then 17 else 5))) else (if p < 20091 then (if p < 19303 then 3 else 97) else (if p < 20377 then 3 else (if p < 22011 then 7 else 3)))) else (if p < 23735 then (if p < 23217 then (if p < 22351 then 5 else 7) else (if p < 23305 then 3 else (if p < 23485 then 5 else 5))) else (if p < 24511 then (if p < 24495 then 5 else 3) else (if p < 25441 then 127 else (if p < 26265 then 13 else 3))))) else (if p < 32361 then (if p < 28427 then (if p < 27853 then (if p < 26727 then 3 else 3) else (if p < 28105 then 7 else (if p < 28417 then 5 else 157))) else (if p < 30481 then (if p < 28495 then 7 else 5) else (if p < 31537 then 11 else (if p < 31647 then 11 else 3)))) else (if p < 33015 then (if p < 32763 then (if p < 32383 then 3 else 13) else (if p < 32767 then 3 else (if p < 32893 then 7 else 7))) else (if p < 33681 then (if p < 33043 then 3 else 173) else (if p < 34615 then 3 else (if p < 35295 then 5 else 3)))))) else (if p < 52671 then (if p < 45543 then (if p < 39721 then (if p < 39345 then (if p < 37887 then 3 else 3) else (if p < 39463 then 3 else (if p < 39565 then 19 else 5))) else (if p < 40467 then (if p < 39831 then 11 else 3) else (if p < 40755 then 3 else (if p < 43053 then 3 else 3)))) else (if p < 48513 then (if p < 45731 then (if p < 45551 then 3 else 11) else (if p < 47541 then 7 else (if p < 48127 then 3 else 17))) else (if p < 52095 then (if p < 48895 then 3 else 5) else (if p < 52323 then 3 else (if p < 52545 then 3 else 3))))) else (if p < 66045 then (if p < 57057 then (if p < 53835 then (if p < 52735 then 3 else 5) else (if p < 55735 then 3 else (if p < 56823 then 5 else 3))) else (if p < 64477 then (if p < 61567 then 3 else 11) else (if p < 65527 then 7 else (if p < 65773 then 7 else 17)))) else (if p < 73087 then (if p < 70015 then (if p < 68901 then 3 else 3) else (if p < 70455 then 5 else (if p < 70863 then 3 else 3))) else (if p < 75601 then (if p < 73185 then 7 else 3) else (if p < 75945 then 19 else (if p < 77287 then 3 else 7))))))) else (if p < 153295 then (if p < 106743 then (if p < 81613 then (if p < 79871 then (if p < 78991 then (if p < 78207 then 3 else 3) else (if p < 79097 then 11 else (if p < 79663 then 19 else 29))) else (if p < 80367 then (if p < 80095 then 11 else 5) else (if p < 81103 then 3 else (if p < 81473 then 11 else 7)))) else (if p < 97455 then (if p < 82731 then (if p < 82705 then 7 else 5) else (if p < 95215 then 3 else (if p < 97027 then 5 else 7))) else (if p < 104095 then (if p < 101787 then 3 else 3) else (if p < 105247 then 5 else (if p < 105343 then 17 else 7))))) else (if p < 125095 then (if p < 112763 then (if p < 107601 then (if p < 107535 then 3 else 3) else (if p < 111435 then 3 else (if p < 112423 then 3 else 19))) else (if p < 114271 then (if p < 113367 then 7 else 3) else (if p < 121927 then 229 else (if p < 123123 then 13 else 3)))) else (if p < 140911 then (if p < 129007 then (if p < 126463 then 5 else 17) else (if p < 131047 then 23 else (if p < 134461 then 7 else 43))) else (if p < 148335 then (if p < 145015 then 29 else 5) else (if p < 150997 then 3 else (if p < 151845 then 7 else 3)))))) else (if p < 212583 then (if p < 178815 then (if p < 158205 then (if p < 156415 then (if p < 154623 then 5 else 3) else (if p < 157795 then 5 else (if p < 158191 then 5 else 11))) else (if p < 163081 then (if p < 160735 then 3 else 5) else (if p < 165385 then 17 else (if p < 175305 then 5 else 3)))) else (if p < 192223 then (if p < 182903 then (if p < 182207 then 3 else 29) else (if p < 185845 then 7 else (if p < 188413 then 5 else 29))) else (if p < 205545 then (if p < 200887 then 19 else 19) else (if p < 208803 then 3 else (if p < 211255 then 3 else 5))))) else (if p < 246207 then (if p < 226803 then (if p < 219583 then (if p < 212591 then 3 else 19) else (if p < 225055 then 7 else (if p < 225515 then 5 else 5))) else (if p < 227283 then (if p < 227103 then 3 else 3) else (if p < 241045 then 3 else (if p < 242905 then 5 else 5)))) else (if p < 279807 then (if p < 263245 then (if p < 262095 then 3 else 3) else (if p < 264187 then 5 else (if p < 265683 then 7 else 3))) else (if p < 306111 then (if p < 281827 then 3 else 7) else (if p < 310387 then 3 else (if p < 312823 then 7 else 7)))))))) else (if p < 3145703 then (if p < 964183 then (if p < 525271 then (if p < 391935 then (if p < 349503 then (if p < 326163 then (if p < 320271 then 3 else 3) else (if p < 327745 then 3 else (if p < 336603 then 5 else 3))) else (if p < 365781 then (if p < 365041 then 3 else 17) else (if p < 376831 then 3 else (if p < 380335 then 7 else 5)))) else (if p < 447051 then (if p < 434527 then (if p < 411091 then 3 else 31) else (if p < 441123 then 31 else (if p < 444405 then 3 else 3))) else (if p < 453607 then (if p < 451055 then 3 else 5) else (if p < 457963 then 7 else (if p < 487807 then 11 else 23))))) else (if p < 803455 then (if p < 610863 then (if p < 598015 then (if p < 584511 then 61 else 3) else (if p < 601447 then 5 else (if p < 610671 then 7 else 3))) else (if p < 638871 then (if p < 612105 then 3 else 3) else (if p < 652647 then 3 else (if p < 780283 then 3 else 7)))) else (if p < 851455 then (if p < 836605 then (if p < 832767 then 5 else 3) else (if p < 843771 then 5 else (if p < 850367 then 3 else 7))) else (if p < 856387 then (if p < 855807 then 5 else 3) else (if p < 883311 then 7 else (if p < 907207 then 3 else 7)))))) else (if p < 1729231 then (if p < 1221271 then (if p < 1097215 then (if p < 1052983 then (if p < 1009983 then 11 else 3) else (if p < 1056511 then 37 else (if p < 1056767 then 31 else 53))) else (if p < 1203405 then (if p < 1169407 then 5 else 47) else (if p < 1207983 then 3 else (if p < 1219695 then 3 else 3)))) else (if p < 1488831 then (if p < 1277951 then (if p < 1253235 then 71 else 3) else (if p < 1303583 then 83 else (if p < 1463421 then 89 else 3))) else (if p < 1653981 then (if p < 1491487 then 3 else 67) else (if p < 1700701 then 3 else (if p < 1720383 then 89 else 3))))) else (if p < 2483103 then (if p < 1948863 then (if p < 1780683 then (if p < 1730811 then 7 else 3) else (if p < 1831881 then 3 else (if p < 1928263 then 3 else 97))) else (if p < 2025343 then (if p < 1969951 then 3 else 59) else (if p < 2341887 then 19 else (if p < 2342527 then 3 else 11)))) else (if p < 2795523 then (if p < 2589951 then (if p < 2502591 then 3 else 3) else (if p < 2606797 then 3 else (if p < 2646687 then 17 else 3))) else (if p < 3076095 then (if p < 3012607 then 3 else 13) else (if p < 3079815 then 3 else (if p < 3135423 then 3 else 3))))))) else (if p < 27211135 then (if p < 8396223 then (if p < 4425661 then (if p < 3553935 then (if p < 3330607 then (if p < 3289065 then 11 else 3) else (if p < 3358761 then 7 else (if p < 3440767 then 3 else 11))) else (if p < 3819445 then (if p < 3566845 then 3 else 5) else (if p < 4222911 then 5 else (if p < 4226943 then 3 else 3)))) else (if p < 5982207 then (if p < 4683007 then (if p < 4589347 then 17 else 7) else (if p < 4847843 then 7 else (if p < 4886011 then 7 else 13))) else (if p < 6802815 then (if p < 6427135 then 3 else 5) else (if p < 7057981 then 3 else (if p < 7200127 then 7 else 11))))) else (if p < 14432533 then (if p < 12304381 then (if p < 9763923 then (if p < 8452095 then 3 else 3) else (if p < 10098177 then 3 else (if p < 11705331 then 3 else 3))) else (if p < 13435135 then (if p < 12582883 then 19 else 19) else (if p < 13933311 then 5 else (if p < 13942635 then 3 else 3)))) else (if p < 19202907 then (if p < 15398845 then (if p < 14548991 then 19 else 17) else (if p < 16033495 then 5 else (if p < 18036735 then 5 else 3))) else (if p < 20054863 then (if p < 19789455 then 3 else 3) else (if p < 20368815 then 29 else (if p < 26058747 then 3 else 3)))))) else (if p < 148514307 then (if p < 44736505 then (if p < 39099391 then (if p < 32294847 then (if p < 29028683 then 5 else 37) else (if p < 36627943 then 3 else (if p < 39030783 then 11 else 3))) else (if p < 39576495 then (if p < 39228991 then 67 else 37) else (if p < 40500733 then 3 else (if p < 44522985 then 7 else 3)))) else (if p < 74940415 then (if p < 53180983 then (if p < 48094615 then 5 else 5) else (if p < 58190847 then 29 else (if p < 66584067 then 3 else 3))) else (if p < 90166011 then (if p < 78186423 then 5 else 3) else (if p < 92263335 then 3 else (if p < 135135231 then 3 else 3))))) else (if p < 615815761 then (if p < 297007711 then (if p < 214310895 then (if p < 158301055 then 3 else 5) else (if p < 268435455 then 3 else (if p < 288585311 then 3 else 7))) else (if p < 357848407 then (if p < 356630043 then 7 else 3) else (if p < 402538503 then 7 else (if p < 411390973 then 3 else 7)))) else (if p < 1256124067 then (if p < 634447803 then (if p < 616132095 then 11 else 3) else (if p < 779997855 then 3 else (if p < 1224733263 then 3 else 3))) else (if p < 5135334915 then (if p < 1272897535 then 11 else (if p < 1337020567 then 5 else 23)) else (if p < 5368732671 then 3 else (if p < 7390100991 then 3 else 3))))))))))
def comp (v : Nat) : Bool :=
  let g := Nat.gcd v 3899961020841730776624599553164906938343998394951775472546516237434255768082350405
  let h := if g == 1 then Nat.gcd v (hints (v % 257)) else g
  let d := if h == v then retry v else h
  Nat.blt 1 d && Nat.blt d v && (v % d == 0)
end SevenArith
end
section
/-
# Fast modular arithmetic for kernel-checkable Fermat witnesses

This executable module has no finite-field imports. Exponent recursion uses
Mathlib's `Nat.binaryRec`, which halves the exponent and uses its bit length
as its termination measure. Every multiplication is reduced modulo the input.
A false witness makes no primality assertion; soundness is in FermatComposite.
-/


namespace Row6.FermatComposite

/-- Modular exponentiation by repeated squaring and exponent halving. -/
def fastModPow (a b m : Nat) : Nat :=
  Nat.binaryRec (1 % m) (fun bit _ r =>
    if bit then ((r * r) % m * (a % m)) % m else (r * r) % m) b

theorem fastModPow_bit_false (a b m : Nat) :
    fastModPow a (Nat.bit false b) m =
      (fastModPow a b m * fastModPow a b m) % m := by
  rw [fastModPow, Nat.binaryRec_eq]
  · rfl
  · left
    simp

theorem fastModPow_bit_true (a b m : Nat) :
    fastModPow a (Nat.bit true b) m =
      ((fastModPow a b m * fastModPow a b m) % m * (a % m)) % m := by
  rw [fastModPow, Nat.binaryRec_eq]
  · rfl
  · exact Or.inr (fun _ => rfl)

/-- The implementation agrees with ordinary modular exponentiation for every
natural base, exponent, and modulus, including modulus zero. -/
theorem fastModPow_eq (a b m : Nat) : fastModPow a b m = a ^ b % m := by
  refine Nat.binaryRec ?_ ?_ b
  · simp [fastModPow]
  · rintro (_ | _) n ih
    · rw [fastModPow_bit_false, ih, Nat.bit_false_apply,
        Nat.mul_comm 2 n, Nat.pow_mul, Nat.pow_two]
      exact (Nat.mul_mod _ _ _).symm
    · rw [fastModPow_bit_true, ih, Nat.bit_true_apply,
        Nat.pow_succ, Nat.mul_comm 2 n, Nat.pow_mul, Nat.pow_two]
      simp only [Nat.mod_mul_mod, Nat.mul_mod_mod]

/-- A guarded Fermat witness. False does not certify primality. -/
def fermatWitness (a p : Nat) : Bool :=
  decide (1 < a) && decide (a < p) && (fastModPow a (p - 1) p != 1)

/-- A fixed three-base compositeness filter. It is deliberately incomplete. -/
def composite235 (p : Nat) : Bool :=
  fermatWitness 2 p || fermatWitness 3 p || fermatWitness 5 p

theorem witness_fifteen : fermatWitness 2 15 = true := by decide +kernel

/-- Base two misses this Mersenne composite. -/
theorem base_two_misses_2047 : fermatWitness 2 2047 = false := by decide +kernel

theorem base_three_detects_2047 : fermatWitness 3 2047 = true := by decide +kernel

/-- A concrete limitation: all three selected bases miss this Carmichael number. -/
theorem three_bases_miss_1729 : composite235 1729 = false := by decide +kernel

/-- A 64-bit candidate verifies that exponentiation does not iterate over its
numeric exponent. This is a compositeness witness, not a primality test. -/
theorem witness_64_bit : fermatWitness 2 18446744073709551615 = true := by
  decide +kernel

end Row6.FermatComposite
end
section
/-
# Executable definitions for SevenHigh

Moved without changing declaration bodies from the verified source
SHA-256 cdc5ee5da026e55fcd1f8daac0471b3b326da41e7264cce51ae5d128c5dfed23. Original adaptation credits
@nocluetoday's PR #52334, head 437342f54bc5f1b4e2771b7175215298c7bbe742.
The mathematical soundness theorems remain in the companion module.
-/




namespace SevenHigh

def subProdsLe (N : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProdsLe N t ++ ((subProdsLe N t).map (fun d => c * d)).filter (fun d => decide (d ≤ N))

def comp (p : ℕ) : Bool := SevenArith.comp p || Row6.FermatComposite.composite235 p

def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => c != 547 && X.all (fun x => (x + 1) % c != 0))

def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => Nat.beq v x || memB v t

def upOkA (Pi S : ℕ) : Bool := Nat.ble (2 * 2187 * Pi) (2188 * S)

def upOk (X : List ℕ) : Bool := upOkA X.prod (succProd X)

def ledgerLeftA (S : ℕ) : ℕ :=
  if (3 ^ 1 * S) % 3 ^ 8 == 0 then 0 else if (3 ^ 2 * S) % 3 ^ 8 == 0 then 1 else if (3 ^ 3 * S) % 3 ^ 8 == 0 then 2 else if (3 ^ 4 * S) % 3 ^ 8 == 0 then 3 else if (3 ^ 5 * S) % 3 ^ 8 == 0 then 4 else if (3 ^ 6 * S) % 3 ^ 8 == 0 then 5 else if (3 ^ 7 * S) % 3 ^ 8 == 0 then 6 else 7

def ledgerLeft (X : List ℕ) : ℕ := ledgerLeftA (succProd X)

def reserveOk (X : List ℕ) (S : ℕ) : Bool :=
  S % 2187 == 0 && !(X.any fun p => p % 3 == 2 && p % 2097152 == 1)

def powerRange (N U w : ℕ) : List ℕ :=
  let lo := (N / w).log2 + 1
  let top := (U / w).log2 + 1
  (List.range' lo (top - lo)).map (fun i => 2 ^ i * w - 1)

def seedResidues (p : ℕ) : Bool := p % 3 == 2 && p % 2097152 == 1

def allowedPowers (free : Bool) (N U w : ℕ) : List ℕ :=
  if free then powerRange N U w else
    let p := 2 * w - 1
    if decide (N ≤ p ∧ p < U) && seedResidues p then [p] else []

def rangeCandidates (hasSeed : Bool) (O : List ℕ) (S N U : ℕ) : List ℕ :=
  ((List.range 8).filter (fun j => (3 ^ j * S) % 3 ^ 8 != 0)).flatMap fun j =>
    let free := hasSeed || (3 ^ j * S) % 2187 != 0
    (subProdsLe (U / 3 ^ j) O).flatMap fun d => allowedPowers free N U (3 ^ j * d)

def fastSkip (known : List ℕ) (S Pi p : ℕ) : Bool :=
  upOkA (p*Pi) ((p+1)*S) || p == 3 || memB p known || comp p

def firstAt (bound : ℕ) (pred : ℕ → Bool) : List ℕ → ℕ
  | [] => bound
  | p :: ps => if pred p then min p (firstAt bound pred ps) else firstAt bound pred ps

def noOpen (O : List ℕ) (p : ℕ) : Bool := O.all (fun c => (p+1) % c != 0)

def possibleRoots (X : List ℕ) (L V : ℕ) : List ℕ :=
  (rangeCandidates (X.any seedResidues) (opens X) (succProd X) L V).filter fun p =>
    decide (L ≤ p) && !fastSkip (X.filter (fun q => decide (L ≤ q))) (succProd X) X.prod p

def anchorCut (xs : List ℕ) (V c : ℕ) : ℕ := firstAt V (fun p => (p+1) % c == 0) xs

def threeCut (xs O : List ℕ) (V : ℕ) : ℕ := firstAt V (fun p => noOpen O p && (p+1)%3 == 0) xs

def twoCut (xs O : List ℕ) (V : ℕ) : ℕ := firstAt V (fun p => noOpen O p && (p+1)%3 != 0) xs

def precProd (W : List ℕ) : ℕ := (W.map (fun w => w-1)).prod

def classWeights (xs O : List ℕ) (V E : ℕ) : List ℕ :=
  O.map (anchorCut xs V) ++ List.replicate E (threeCut xs O V)

def sharpOk (X : List ℕ) (L V : ℕ) : Bool :=
  let xs := possibleRoots X L V
  let O := opens X
  let W := classWeights xs O V (ledgerLeft X)
  let t := twoCut xs O V
  decide (5 ≤ L ∧ L ≤ V) && Nat.blt ((2^256+1)*2188*succProd X*succProd W*(t+1))
    (2*2^256*2187*X.prod*precProd W*(t-3))

inductive SharpCert where
  | cut
  | node (bound window : ℕ) (children : List (ℕ × SharpCert))

def sharpCheck (holes : List (List ℕ × ℕ)) :
    ℕ → List ℕ → ℕ → SharpCert → Bool
  | 0, _, _, _ => false
  | _ + 1, X, N, .cut => holes.any (fun h => h.1 == X && h.2 == N)
  | f + 1, X, N, .node U V branches =>
    let O := opens X
    let S := succProd X
    let Z := X.prod
    sharpOk X U V && (N == U ||
      ((rangeCandidates (X.any seedResidues) O S N U).all (fun p => fastSkip (X.filter (fun q => decide (N ≤ q))) S Z p || branches.any (fun b => b.1 == p)) &&
        branches.all (fun b => sharpCheck holes f (b.1 :: X) (b.1 + 1) b.2)))

end SevenHigh
end
section
/-
# Soundness of guarded Fermat compositeness witnesses

The executable definitions and kernel computations are in `FermatCore`.
This module proves that a successful guarded Fermat witness excludes primality,
using Mathlib's Fermat little theorem. Failure of the filter is inconclusive.
-/


namespace Row6.FermatComposite

/-- No prime is rejected by a guarded Fermat witness. -/
theorem no_false_composite (a p : Nat) (hp : p.Prime) :
    fermatWitness a p = false := by
  unfold fermatWitness
  by_cases hlow : 1 < a
  · by_cases hhigh : a < p
    · have hcoprime : a.Coprime p :=
        (hp.coprime_iff_not_dvd.mpr
          (Nat.not_dvd_of_pos_of_lt (Nat.zero_lt_one.trans hlow) hhigh)).symm
      have hmod : a ^ (p - 1) % p = 1 % p :=
        Nat.ModEq.pow_card_sub_one_eq_one hp hcoprime
      have hpow : a ^ (p - 1) % p = 1 :=
        hmod.trans (Nat.mod_eq_of_lt hp.one_lt)
      simp [hlow, hhigh, fastModPow_eq, hpow]
    · simp [hhigh]
  · simp [hlow]

theorem fermatWitness_sound {a p : Nat} (h : fermatWitness a p = true) :
    ¬ p.Prime := by
  intro hp
  rw [no_false_composite a p hp] at h
  contradiction

theorem composite235_no_false_composite (p : Nat) (hp : p.Prime) :
    composite235 p = false := by
  simp [composite235, no_false_composite 2 p hp,
    no_false_composite 3 p hp, no_false_composite 5 p hp]

theorem composite235_sound {p : Nat} (h : composite235 p = true) :
    ¬ p.Prime := by
  intro hp
  rw [composite235_no_false_composite p hp] at h
  contradiction

theorem not_prime_2047 : ¬ Nat.Prime 2047 :=
  fermatWitness_sound base_three_detects_2047

end Row6.FermatComposite
end
section
/- Adapted from @nocluetoday, open-math-agents PR #52334, immutable head
437342f54bc5f1b4e2771b7175215298c7bbe742 (2026-12-04 source inspection).
The original proof credits the ancestor reductions and PRs #42246 and #43638.
This worker adapts the generic bounds and checker to exponent seven. The
exponent-five target and PR remain untouched. No certificate is assumed. -/

namespace SevenHigh
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime three_dvd_two_pow_add_one prime_dvd_prime_pow)

structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 2188 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 2187 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc61 : ∀ p ∈ P, ¬ 547 ∣ p + 1
  led : ¬ 3 ^ 8 ∣ ∏ p ∈ P, (p + 1)
  root : (∃ r ∈ P, r % 3 = 2 ∧ r % 2097152 = 1) ∨ ¬ 3 ^ 7 ∣ ∏ p ∈ P, (p+1)
  hm : 256 ≤ m

def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

theorem mem_subProdsLe (N : ℕ) : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ≤ N →
    d ∈ subProdsLe N l
  | [], _, d, hd, _ => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd, hdN => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProdsLe
    rw [List.mem_append, List.mem_filter, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd'N : d' ≤ N := (Nat.le_mul_of_pos_left d' hc.pos).trans hdN
      exact Or.inr ⟨⟨d', mem_subProdsLe N t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd) hd'N, rfl⟩,
        decide_eq_true hdN⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProdsLe N t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd) hdN)

theorem no_factor {p : ℕ} (hp : p.Prime) (d : ℕ) :
    (Nat.blt 1 d && Nat.blt d p && (p % d == 0)) = false := by
  by_contra h
  rw [Bool.not_eq_false, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq, beq_iff_eq] at h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h.2) with e | e <;> omega

theorem not_comp {p : ℕ} (hp : p.Prime) (_hp2 : p ≠ 2) : comp p = false := by
  have hd : SevenArith.comp p = false := no_factor hp _
  simp [comp, hd, Row6.FermatComposite.composite235_no_false_composite p hp]

theorem memB_iff (v : ℕ) : ∀ l : List ℕ, memB v l = true ↔ v ∈ l
  | [] => by simp [memB]
  | x :: t => by
    unfold memB
    rw [Bool.or_eq_true, memB_iff v t, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ Nat.beq_refl v)
      · exact Or.inr h

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h61 : c ≠ 547)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨h61, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 8 ∣ 3 ^ a * s) : 3 ^ 8 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

theorem reserve_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hc : reserveOk X (succProd X) = true) : False := by
  simp only [reserveOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
  rcases C.root with ⟨r,hr,h3,hm⟩ | hbudget
  · have hn : r ∉ X := by
      intro hin
      have he : (X.any fun p => p % 3 == 2 && p % 2097152 == 1) = true :=
        List.any_eq_true.mpr ⟨r,hin,by simp [h3,hm]⟩
      simp_all
    have hd := prod_mul_dvd h.1 h.2.1 (T := {r}) (Finset.singleton_subset_iff.mpr hr)
        (fun q hq => (Finset.mem_singleton.mp hq) ▸ hn)
    rw [Finset.prod_singleton] at hd
    apply C.led
    have hshift : 3 ∣ r+1 := by omega
    exact (show 3 * 2187 ∣ (r+1)*succProd X from
      Nat.mul_dvd_mul hshift (Nat.dvd_of_mod_eq_zero hc.1)).trans hd
  · apply hbudget
    have hsub : X.toFinset ⊆ P := fun q hq => h.1 q (List.mem_toFinset.mp hq)
    have hprod := Finset.prod_dvd_prod_of_subset _ _ (fun q => q+1) hsub
    rw [succProd_eq h.2.1] at hprod
    exact (Nat.dvd_of_mod_eq_zero hc.1).trans hprod

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : upOk X = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOk, upOkA, Nat.ble_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 2187 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 2188 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 2187 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 2187 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (2188 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (2188 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 2188 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 2188 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 2187 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

theorem mod_three_factor (n : ℕ) : n % 3 = 2 → ∃ r, r.Prime ∧ r ∣ n ∧ r % 3 = 2 := by
  induction n using induction_on_primes with
  | zero => norm_num
  | one => norm_num
  | prime_mul p a hp ih =>
    intro h
    rw [Nat.mul_mod] at h
    have hp3 := Nat.mod_lt p (by decide : 0 < 3)
    have ha3 := Nat.mod_lt a (by decide : 0 < 3)
    by_cases h2 : p % 3 = 2
    · exact ⟨p,hp,dvd_mul_right _ _,h2⟩
    · have ha : a % 3 = 2 := by
        interval_cases x : p % 3 <;> interval_cases y : a % 3 <;> simp_all
      obtain ⟨r,hr,hd,hm⟩ := ih ha
      exact ⟨r,hr,hd.mul_left _,hm⟩

theorem mem_powerRange {N U w i p : ℕ} (hw : 0 < w) (hi : 0 < i)
    (hN : N ≤ p) (hU : p < U) (he : 2 ^ i * w = p + 1) : p ∈ powerRange N U w := by
  have hu : 2 ^ i ≤ U / w := (Nat.le_div_iff_mul_le hw).mpr (by omega)
  have hpow : 0 < 2 ^ i := by positivity
  have hiU := (Nat.le_log2 (show U / w ≠ 0 by omega)).mpr hu
  have hn : N / w < 2 ^ i := by
    by_contra! h'
    have hmul := (Nat.le_div_iff_mul_le hw).mp h'
    omega
  have hil : (N / w).log2 < i := by
    by_cases hzero : N / w = 0
    · simpa [hzero] using hi
    · exact (Nat.log2_lt hzero).mpr hn
  apply List.mem_map.mpr
  exact ⟨i, List.mem_range'_1.mpr ⟨by omega, by omega⟩, by omega⟩

theorem seed_power_one {i p w : ℕ} (hi : 1 ≤ i) (hmod : p % 2097152 = 1)
    (hpow : p+1 = 2^i*w) : i = 1 := by
  by_contra h
  have hi2 : 2 ≤ i := by omega
  have hd : 4 ∣ 2^i := pow_dvd_pow 2 hi2
  have h4 : 4 ∣ p+1 := hpow ▸ hd.mul_right _
  omega

set_option maxHeartbeats 1200000 in
theorem rootCandidate {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N U p : ℕ}
    (state : St P X [3] N)
    (hpred : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ X) (hp : p ∈ P) (hpX : p ∉ X) (hN : N ≤ p) (hU : p < U) :
    p ∈ rangeCandidates (X.any seedResidues) (opens X) (succProd X) N U := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := state
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hpred c hc hc2 hcz hcp
    refine mem_opens hcX (fun e => C.hc61 p hp (e ▸ hcp)) fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 8 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 8 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 3 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (3 ^ j * d) := by rw [hiu, hjd]
  have hled : ¬ 3 ^ 8 ∣ 3 ^ j * succProd X := fun h2 => by
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  have hwU : 3^j * d ≤ U := by
    have hOne : 1 ≤ 2^i := Nat.one_le_pow _ _ (by decide)
    have := Nat.mul_le_mul_right (3^j * d) hOne
    simp only [one_mul] at this
    omega
  have dmem := mem_subProdsLe (U / 3^j) (opens X)
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
    ((Nat.le_div_iff_mul_le (by positivity : 0 < 3^j)).mpr (by simpa [mul_comm] using hwU))
  apply List.mem_flatMap.mpr
  refine ⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hjL, ?_⟩, List.mem_flatMap.mpr
    ⟨d, dmem, ?_⟩⟩
  · exact bne_iff_ne.mpr fun he => hled (Nat.dvd_of_mod_eq_zero he)
  · unfold allowedPowers
    split
    · exact mem_powerRange hw0 hi1 hN hU hpw.symm
    · rename_i hclosed
      have hb : X.any seedResidues = false ∧ (3^j * succProd X) % 2187 = 0 := by
        simpa only [Bool.or_eq_true, Bool.not_eq_true, bne_iff_ne, not_or, not_not] using hclosed
      have hdiv := (Nat.dvd_of_mod_eq_zero hb.2).trans (Nat.mul_dvd_mul_right hjdvd (succProd X))
      have hres : seedResidues p = true := by
        by_contra hn
        have state' : St P X [3] N := ⟨hXP,hXn,hY,hcl⟩
        apply reserve_kill C (incl state' hp hpX)
        change ((p+1)*succProd X % 2187 == 0 && !(seedResidues p || X.any seedResidues)) = true
        rw [Bool.not_eq_true] at hn
        simp [Nat.mod_eq_zero_of_dvd hdiv, hb.1, hn]
      have hshape : p % 3 = 2 ∧ p % 2097152 = 1 := by
        simpa only [seedResidues, Bool.and_eq_true, beq_iff_eq] using hres
      have hmod := hshape.2
      have hione : i = 1 := seed_power_one hi1 hmod hpw
      have val : 2 * (3^j * d) - 1 = p := by
        rw [hione, pow_one] at hpw
        rw [← hpw, Nat.add_sub_cancel]
      simp [val, hN, hU, hres]

theorem leastCandidate {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N U p : ℕ}
    (state : St P X [3] p) (hp : p ∈ P) (hpX : p ∉ X) (hN : N ≤ p) (hU : p < U) :
    p ∈ rangeCandidates (X.any seedResidues) (opens X) (succProd X) N U := by
  apply rootCandidate C ⟨state.1,state.2.1,state.2.2.1,fun q hq h => state.2.2.2 q hq (by omega)⟩ _ hp hpX hN hU
  intro c hc hc2 hc3 hd
  have hcP := C.s1 c hc hc2 hc3 p hp hd
  have h2c := two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 hd
  exact state.2.2.2 c hcP (by have := hc.two_le; omega)

theorem skip_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X known : List ℕ} {N p : ℕ}
    (state : St P X [3] N) (hp : p ∈ P) (hpX : p ∉ X) (hk : ∀ q ∈ known, q ∈ X) :
    fastSkip known (succProd X) X.prod p = false := by
  have state' := incl state hp hpX
  have h3 : p ≠ 3 := fun he => state.2.2.1 3 (by simp) (he ▸ hp)
  have hm : memB p known = false := by
    by_contra hc
    exact hpX (hk p ((memB_iff p known).mp (by simpa only [Bool.not_eq_false] using hc)))
  have hu : upOkA (p*X.prod) ((p+1)*succProd X) = false := by
    by_contra hc
    apply up_kill C state'
    change upOkA (p*X.prod) ((p+1)*succProd X) = true
    simpa only [Bool.not_eq_false] using hc
  simp [fastSkip, h3, hm, hu, not_comp (C.hP p hp).1 (C.hP p hp).2]

def fromPrefix (X : List ℕ) (p : ℕ) : Prop :=
  ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ X

theorem preferred_child (X : List ℕ) : ∃ g : ℕ → ℕ, ∀ p : ℕ, g p ∣ p+1 ∧
    (g p = 1 → ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p+1 → c ∈ ({3} : Finset ℕ)) ∧
    (g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ∉ ({3} : Finset ℕ)) ∧
    (g p = 1 ∨ g p ∈ X → fromPrefix X p) := by
  classical
  obtain ⟨a,ha⟩ := exists_child (insert 3 X.toFinset)
  obtain ⟨b,hb⟩ := exists_child ({3} : Finset ℕ)
  refine ⟨fun p => if a p = 1 then b p else a p, fun p => ?_⟩
  dsimp only
  split_ifs with h
  · exact ⟨(hb p).1, (hb p).2.1, (hb p).2.2.1, fun _ c hc h2 h3 hd =>
      List.mem_toFinset.mp ((Finset.mem_insert.mp ((ha p).2.1 h c hc h2 hd)).resolve_left h3)⟩
  · have ha' := (ha p).2.2.1 h
    have h3 : a p ≠ 3 := fun e => ha'.2.2 (e ▸ Finset.mem_insert_self _ _)
    have hX : a p ∉ X := fun he => ha'.2.2 (Finset.mem_insert_of_mem (List.mem_toFinset.mpr he))
    exact ⟨(ha p).1, fun h' => (h h').elim,
      fun _ => ⟨ha'.1, ha'.2.1, fun h' => h3 (Finset.mem_singleton.mp h')⟩,
      fun he => (he.elim h hX).elim⟩

def pathWeight (q : ℕ) : ℚ := ((q : ℚ)+1) / ((q : ℚ)-1)

theorem pathWeight_one {q : ℕ} (h : 2 ≤ q) : 1 ≤ pathWeight q := by
  have h' : (2 : ℚ) ≤ q := by exact_mod_cast h
  unfold pathWeight
  rw [le_div_iff₀ (by linarith)]
  linarith

set_option maxHeartbeats 2000000 in

theorem root_weight_envelope {P : Finset ℕ} {m N : ℕ} {X : List ℕ}
    (C : Ctx P m) (state : St P X [3] N) (w : ℕ → ℕ) (w3 w2 : ℕ)
    (hw : ∀ c ∈ opens X, 2 ≤ w c) (hw3 : 2 ≤ w3) (hw2 : 5 ≤ w2)
    (ha : ∀ q ∈ P, q ∉ X → fromPrefix X q → ∀ c ∈ opens X, c ∣ q+1 → w c ≤ q)
    (hb : ∀ q ∈ P, q ∉ X → (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c = 3) → 3 ∣ q+1 → w3 ≤ q)
    (hd : ∀ q ∈ P, q ∉ X → (∃ k : ℕ, q+1 = 2^k) → w2 ≤ q) :
    ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
    (∏ c ∈ (opens X).toFinset, pathWeight (w c)) * pathWeight w3 ^ ledgerLeft X *
    (((w2 : ℚ)+1) / ((w2 : ℚ)-3)) := by
  classical
  obtain ⟨hXP,hXn,-,hcl⟩ := state
  obtain ⟨g,hg⟩ := preferred_child X
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX (fun e => C.hc61 q hqP (e ▸ (hg q).1))
      fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hSource : ∀ q ∈ R, fromPrefix X q := by
    intro q hq
    apply (hg q).2.2.2
    by_cases hh : g q = 1
    · exact Or.inl hh
    · exact Or.inr (List.mem_filter.mp (hA q hq hh)).1
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ pathWeight q := fun q hq => B_nonneg (C.hP q (hRP q hq)).1.pos
  let A := R.filter (fun q => g q ≠ 1)
  have hsub : A.image g ⊆ (opens X).toFinset := by
    intro c hc
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hq',hg'⟩ := Finset.mem_filter.mp hq
    exact List.mem_toFinset.mpr (hA q hq' hg')
  have hinj : Set.InjOn g ↑A := by
    intro q hq q' hq' he
    obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
    obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
    obtain ⟨hc,hc2,hcz,-,-⟩ := hgp q (hRP q hqR) h1
    exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hprodA : ∏ q ∈ A, pathWeight q ≤ ∏ c ∈ (opens X).toFinset, pathWeight (w c) := by
    calc
      _ ≤ ∏ q ∈ A, pathWeight (w (g q)) := by
        apply Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
        intro q hq
        obtain ⟨hqR,hgq⟩ := Finset.mem_filter.mp hq
        have hc := hA q hqR hgq
        exact B_anti (hw _ hc) (ha q (hRP q hqR) (hQX q (hRQ q hqR)) (hSource q hqR) _ hc (hg q).1)
      _ = ∏ c ∈ A.image g, pathWeight (w c) := (Finset.prod_image (f := fun c => pathWeight (w c)) hinj).symm
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le hsub
        (fun c hc => (zero_le_one.trans (pathWeight_one (hw c (List.mem_toFinset.mp (hsub hc))))))
        (fun c hc _ => pathWeight_one (hw c (List.mem_toFinset.mp hc)))
  have hledB : ¬ 3 ^ 8 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ ledgerLeft X := by
    unfold ledgerLeft ledgerLeftA
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2 h3 h4 h5 h6 h7
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h5))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h6))
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h7))
    · exact pow_mul_dvd (by omega : 8 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((w2 : ℚ) + 1) / ((w2 : ℚ) - 3) := by
    refine tail_bound _ _ w2 rfl (by omega)
      (fun q hq => by
        have hR := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
        exact hd q (hRP q hR) (hQX q (hRQ q hR)) (hpow q hq))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  let B := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q+1)
  have hprodB : ∏ q ∈ B, pathWeight q ≤ pathWeight w3 ^ ledgerLeft X := by
    calc
      _ ≤ ∏ _q ∈ B, pathWeight w3 := by
        apply Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        intro q hq
        obtain ⟨ha',h3⟩ := Finset.mem_filter.mp hq
        obtain ⟨hR,hgq⟩ := Finset.mem_filter.mp ha'
        exact B_anti hw3 (hb q (hRP q hR) (hQX q (hRQ q hR))
          (fun c hc hc2 hdiv => Finset.mem_singleton.mp ((hg q).2.1 (not_not.mp hgq) c hc hc2 hdiv)) h3)
      _ = pathWeight w3 ^ B.card := Finset.prod_const _
      _ ≤ _ := pow_le_pow_right₀ (pathWeight_one hw3) hcardB
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  apply hpath.trans
  rw [← hsplit1, ← hsplit2, ← mul_assoc]
  have ha0 : 0 ≤ ∏ c ∈ (opens X).toFinset, pathWeight (w c) :=
    Finset.prod_nonneg fun c hc => zero_le_one.trans (pathWeight_one (hw c (List.mem_toFinset.mp hc)))
  have hb0 : 0 ≤ pathWeight w3 ^ ledgerLeft X := pow_nonneg (zero_le_one.trans (pathWeight_one hw3)) _
  exact mul_le_mul (mul_le_mul hprodA hprodB
    (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1) ha0) hprodC
    (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1) (mul_nonneg ha0 hb0)

theorem first_le_bound (V : ℕ) (f : ℕ → Bool) : ∀ ps, firstAt V f ps ≤ V := by
  intro ps
  induction ps with
  | nil => exact le_rfl
  | cons p ps ih => simp only [firstAt]; split <;> first | exact (min_le_right _ _).trans ih | exact ih

theorem first_le_member {V p : ℕ} {f : ℕ → Bool} {ps : List ℕ} (hp : p ∈ ps) (hf : f p = true) :
    firstAt V f ps ≤ p := by
  induction ps with
  | nil => exact (List.not_mem_nil hp).elim
  | cons q qs ih =>
    rcases List.mem_cons.mp hp with rfl | h
    · simp [firstAt,hf]
    · simp only [firstAt]; split <;> first | exact (min_le_right _ _).trans (ih h) | exact ih h

theorem first_ge {V n : ℕ} {f : ℕ → Bool} {ps : List ℕ} (hn : n ≤ V) (h : ∀ p ∈ ps, n ≤ p) :
    n ≤ firstAt V f ps := by
  induction ps with
  | nil => exact hn
  | cons p ps ih =>
    have hp := h p List.mem_cons_self
    have hps := ih (fun q hq => h q (List.mem_cons_of_mem p hq))
    simp only [firstAt]; split <;> first | exact le_min hp hps | exact hps

theorem root_mem {P : Finset ℕ} {m L V p : ℕ} {X : List ℕ} (C : Ctx P m)
    (state : St P X [3] L) (hp : p ∈ P) (hx : p ∉ X) (hsrc : fromPrefix X p) (hlt : p < V) :
    p ∈ possibleRoots X L V := by
  have hL : L ≤ p := by by_contra! hh; exact hx (state.2.2.2 p hp hh)
  refine List.mem_filter.mpr ⟨rootCandidate C state hsrc hp hx hL hlt, ?_⟩
  simp [hL, skip_false C state hp hx (fun q hq => (List.mem_filter.mp hq).1)]

theorem closed_filter {P : Finset ℕ} {m L p : ℕ} {X : List ℕ} (C : Ctx P m)
    (state : St P X [3] L) (only3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ p+1 → c = 3) :
    noOpen (opens X) p = true := by
  apply List.all_eq_true.mpr
  intro c hc
  have hx := (List.mem_filter.mp hc).1
  have hcp := C.hP c (state.1 c hx)
  apply bne_iff_ne.mpr
  intro hz
  exact state.2.2.1 3 (by simp) ((only3 c hcp.1 hcp.2 (Nat.dvd_of_mod_eq_zero hz)) ▸ state.1 c hx)

theorem first_bound_of_root {P : Finset ℕ} {m L V p : ℕ} {X : List ℕ} (C : Ctx P m)
    (state : St P X [3] L) (hp : p ∈ P) (hx : p ∉ X) (hsrc : fromPrefix X p)
    {f : ℕ → Bool} (hf : f p = true) : firstAt V f (possibleRoots X L V) ≤ p := by
  by_cases h : p < V
  · exact first_le_member (root_mem C state hp hx hsrc h) hf
  · exact (first_le_bound ..).trans (by omega)

theorem cut_mass {P : Finset ℕ} {m L V : ℕ} {X : List ℕ} (C : Ctx P m)
    (state : St P X [3] L) (hL : 5 ≤ L) (hV : L ≤ V) :
    let xs := possibleRoots X L V
    let O := opens X
    let w := anchorCut xs V
    let w3 := threeCut xs O V
    let w2 := twoCut xs O V
    ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
      (∏ c ∈ O.toFinset, pathWeight (w c)) * pathWeight w3 ^ ledgerLeft X *
      (((w2 : ℚ)+1)/((w2 : ℚ)-3)) := by
  dsimp only
  have hps : ∀ p ∈ possibleRoots X L V, 5 ≤ p := by
    intro p hp
    have he := (List.mem_filter.mp hp).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    exact hL.trans he.1
  have h5 : ∀ f, 5 ≤ firstAt V f (possibleRoots X L V) := fun f => first_ge (hL.trans hV) hps
  apply root_weight_envelope C state _ _ _ (fun c _ => (by decide : 2 ≤ 5).trans (h5 _))
    ((by decide : 2 ≤ 5).trans (h5 _)) (h5 _)
  · intro q hq hx hsrc c _ hd
    exact first_bound_of_root C state hq hx hsrc (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd))
  · intro q hq hx h3 hd
    have hsrc : fromPrefix X q := fun c hc hc2 hc3 hdiv => (hc3 (h3 c hc hc2 hdiv)).elim
    apply first_bound_of_root C state hq hx hsrc
    simp [closed_filter C state h3, Nat.mod_eq_zero_of_dvd hd]
  · intro q hq hx hpow
    obtain ⟨k,hk⟩ := hpow
    have hno : ∀ c : ℕ, c.Prime → c ≠ 2 → ¬ c ∣ q+1 := by
      intro c hc hc2 hd
      rw [hk] at hd
      exact hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow hd))
    have hsrc : fromPrefix X q := fun c hc hc2 _ hd => (hno c hc hc2 hd).elim
    apply first_bound_of_root C state hq hx hsrc
    have h3 : (q+1)%3 ≠ 0 := fun hz => hno 3 (by decide) (by decide) (Nat.dvd_of_mod_eq_zero hz)
    simp [closed_filter C state (fun c hc hc2 hd => (hno c hc hc2 hd).elim), h3]

theorem path_product : ∀ W : List ℕ, (∀ w ∈ W, 2 ≤ w) →
    (W.map pathWeight).prod = (succProd W : ℚ) / (precProd W : ℚ)
  | [], _ => by simp [succProd,precProd]
  | w :: ws, h => by
    have hw := h w List.mem_cons_self
    have hh := path_product ws (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have hc : ((w-1 : ℕ) : ℚ) = (w : ℚ)-1 := Nat.cast_sub (by omega)
    simp only [List.map_cons, List.prod_cons, hh]
    simp only [succProd, precProd, List.map_cons, List.prod_cons, Nat.cast_mul, Nat.cast_add_one, hc, pathWeight]
    exact div_mul_div_comm ..

theorem sharp_kill {m L V : ℕ} {P : Finset ℕ} {X : List ℕ} (C : Ctx P m)
    (state : St P X [3] L) (h : sharpOk X L V = true) : False := by
  classical
  let xs := possibleRoots X L V
  let O := opens X
  let W := classWeights xs O V (ledgerLeft X)
  let t := twoCut xs O V
  change (decide (5 ≤ L ∧ L ≤ V) && Nat.blt ((2^256+1)*2188*succProd X*succProd W*(t+1))
    (2*2^256*2187*X.prod*precProd W*(t-3))) = true at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.blt_eq] at h
  obtain ⟨⟨hL,hV⟩,hnum⟩ := h
  have hps : ∀ p ∈ xs, 5 ≤ p := by
    intro p hp
    have he := (List.mem_filter.mp hp).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    exact hL.trans he.1
  have hcut : ∀ f, 5 ≤ firstAt V f xs := fun f => first_ge (hL.trans hV) hps
  have ht : 5 ≤ t := hcut _
  have hW : ∀ w ∈ W, 2 ≤ w := by
    intro w hw
    rcases List.mem_append.mp hw with h | h
    · obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
      exact (by decide : 2 ≤ 5).trans (hcut _)
    · have he := List.eq_of_mem_replicate h
      subst w
      exact (by decide : 2 ≤ 5).trans (hcut _)
  have hWD : 0 < precProd W := by
    apply List.prod_pos
    intro d hd
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hd
    have := hW w hw
    omega
  have hWprod : (∏ c ∈ O.toFinset, pathWeight (anchorCut xs V c)) *
      pathWeight (threeCut xs O V) ^ ledgerLeft X = (succProd W : ℚ)/(precProd W : ℚ) := by
    rw [← path_product W hW]
    have hO : O.Nodup := state.2.1.filter _
    rw [List.prod_toFinset _ hO]
    simp [W, classWeights, List.map_append, List.map_map, Function.comp_def]
  have hmass := cut_mass C state hL hV
  change ∏ p ∈ P.filter (fun p => p ∉ X), (1+1/(p:ℚ)) ≤
    (∏ c ∈ O.toFinset, pathWeight (anchorCut xs V c)) * pathWeight (threeCut xs O V) ^ ledgerLeft X *
    (((t : ℚ)+1)/((t : ℚ)-3)) at hmass
  rw [hWprod] at hmass
  have hXP : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (state.1 x hx)).1.pos
  have hden : 0 < X.prod := List.prod_pos hXP
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext p
    rw [Finset.mem_filter,List.mem_toFinset]
    exact ⟨fun hh => hh.2, fun hh => ⟨state.1 p hh,hh⟩⟩
  have hprod := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1+1/(p:ℚ))
  rw [hfil, List.prod_toFinset _ state.2.1, weight_list X hXP] at hprod
  have hbal := balance_q C
  rw [← hprod] at hbal
  have hm : 1+1/(2:ℚ)^m ≤ 1+1/2^256 := add_le_add_right
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)) _
  have hfin : (1+1/(2:ℚ)^256)*(2188/2187)*(succProd X/X.prod)*
    ((succProd W : ℚ)/precProd W)*(((t:ℚ)+1)/((t:ℚ)-3)) < 2 := by
    have hD : (0:ℚ) < X.prod := by exact_mod_cast hden
    have hE : (0:ℚ) < precProd W := by exact_mod_cast hWD
    have hT : (0:ℚ) < (t:ℚ)-3 := by
      have h5 : (5:ℚ) ≤ t := by exact_mod_cast ht
      linarith
    have hh := (Nat.cast_lt (α := ℚ)).mpr hnum
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
      Nat.cast_sub (by omega : 3 ≤ t)] at hh
    field_simp at ⊢
    have pow257 : (2:ℚ)^257 = 231584178474632390847141970017375815706539969331281128078915168015826259279872 := by rw [show (257:ℕ) = 256+1 by decide, pow_succ]; norm_num
    norm_num at hh ⊢
    rw [pow257]
    norm_num
    exact hh
  have hright : (1+1/(2:ℚ)^m)*(2188/2187)*
      ((succProd X:ℚ)/X.prod * ∏ p ∈ P.filter (fun p => p ∉ X), (1+1/(p:ℚ))) ≤
      (1+1/(2:ℚ)^256)*(2188/2187)*((succProd X:ℚ)/X.prod)*((succProd W:ℚ)/precProd W)*(((t:ℚ)+1)/((t:ℚ)-3)) := by
    calc
      _ ≤ (1+1/(2:ℚ)^256)*(2188/2187)*((succProd X:ℚ)/X.prod *
          (((succProd W:ℚ)/precProd W)*(((t:ℚ)+1)/((t:ℚ)-3)))) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hm (by norm_num))
          (mul_le_mul_of_nonneg_left hmass (by positivity)) _ (by positivity)
        apply mul_nonneg (by positivity)
        exact Finset.prod_nonneg fun p _ => by positivity
      _ = _ := by ring
  linarith

theorem sharpSound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (holes : List (List ℕ × ℕ)) (hh : ∀ X N, (X,N) ∈ holes → St P X [3] N → False) :
    ∀ f X N cert, sharpCheck holes f X N cert = true → St P X [3] N → False := by
  classical
  intro f
  induction f with
  | zero => intro X N cert hv; simp [sharpCheck] at hv
  | succ f ih =>
    intro X N cert hv hs
    cases cert with
    | cut =>
      obtain ⟨⟨A,B⟩, hb, eq⟩ := List.any_eq_true.mp hv
      simp only [Bool.and_eq_true, beq_iff_eq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact hh _ _ hb hs
    | node U V branches =>
      unfold sharpCheck at hv
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hv
      obtain ⟨hlow, he | ⟨hcover,hchild⟩⟩ := hv
      · subst U
        exact sharp_kill C hs hlow
      by_cases existsMissing : ∃ p, p ∈ P ∧ p ∉ X ∧ p < U
      · let p := Nat.find existsMissing
        obtain ⟨hpP, hpX, hpU⟩ := Nat.find_spec existsMissing
        have hpN : N ≤ p := by
          by_contra! h
          exact hpX (hs.2.2.2 p hpP h)
        have prior : ∀ q ∈ P, q < p → q ∈ X := by
          intro q hq hlt
          by_contra hqx
          exact Nat.find_min existsMissing hlt ⟨hq, hqx, by omega⟩
        have stp : St P X [3] p := ⟨hs.1, hs.2.1, hs.2.2.1, prior⟩
        have hlist := leastCandidate C stp hpP hpX hpN hpU
        have hcovered := List.all_eq_true.mp hcover _ hlist
        rw [skip_false C hs hpP hpX (fun q hq => (List.mem_filter.mp hq).1), Bool.false_or] at hcovered
        obtain ⟨⟨q,t⟩, hb, hq⟩ := List.any_eq_true.mp hcovered
        simp only [beq_iff_eq] at hq
        subst q
        have hnext := incl stp hpP hpX
        refine ih _ _ _ (List.all_eq_true.mp hchild _ hb) ⟨hnext.1, hnext.2.1, hnext.2.2.1, ?_⟩
        intro q hq hlt
        by_cases he : q = p
        · simp [he]
        · exact List.mem_cons_of_mem _ (prior q hq (by omega))
      · apply sharp_kill C (X := X) (L := U) _ hlow
        refine ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩
        intro q hq hlt
        by_contra hqx
        exact existsMissing ⟨q,hq,hqx,hlt⟩
end SevenHigh
end
section
/- The prime support of an odd-exponent residual balance lifts to the High
checker context and its fourth possible prime, after the three fixed primes
have been restored. The context exposes exactly the assumptions of W43's
validated certificate soundness theorem. -/

namespace MathFleet.W99

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow three_dvd_two_pow_add_one)

theorem odd_context {a : ℕ} {P : Finset ℕ} (ha : 256 ≤ a) (hodd : a % 2 = 1)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ))
    (E : (2^a+1)*256*(∏ p ∈ P, (p+1)) = 2^(a+1)*243*(∏ p ∈ P, p)) :
    SevenHigh.Ctx (restore P) a := by
  have hfull := restored_balance hP E
  obtain ⟨good, hthree⟩ := restored_primes hP
  have hbal : (2 ^ a + 1) * (1 + 3 ^ 7) * ∏ p ∈ restore P, (p + 1) =
      2 ^ (a + 1) * 3 ^ 7 * ∏ p ∈ restore P, p := hfull
  obtain ⟨s1, _, s3, _, _, s6, _, s8⟩ :=
    facts good (prime_dvd_prime_pow (z := 3) (e := 7) (by decide)) hbal
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) :=
    fun h hx => h (Finset.mem_singleton.mp hx)
  have hbudget : ¬ 3 ^ 7 ∣ ∏ p ∈ restore P, (p + 1) := by
    intro hd
    apply SevenInitialBudget.budget_kernel3 good hthree hbal (Finset.Subset.rfl)
    change 3 * 3 ^ 7 ∣ (2 ^ a + 1) * ∏ p ∈ restore P, (p + 1)
    exact Nat.mul_dvd_mul (three_dvd_two_pow_add_one hodd) hd
  exact
    { hP := good
      E := hfull
      s1 := fun c hc hc2 hc3 => s1 c hc hc2 (hn3 hc3)
      s3 := fun c hc hc2 hc3 => s3 c hc hc2 (hn3 hc3)
      s6 := fun c hc hc2 hc3 => s6 c hc hc2 (hn3 hc3)
      hc61 := s8 547 prime_547 (by decide) (hn3 (by decide)) ⟨4, rfl⟩
      led := fun hd => hbudget ((show 3 ^ 7 ∣ (3 : ℕ) ^ 8 by decide).trans hd)
      root := Or.inr hbudget
      hm := ha }

theorem odd_next_thirteen {a : ℕ} {P : Finset ℕ} (ha : 256 ≤ a) (hodd : a % 2 = 1)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ))
    (E : (2^a+1)*256*(∏ p ∈ P, (p+1)) = 2^(a+1)*243*(∏ p ∈ P, p))
    (hcover : insert 13 ({5,7} : Finset ℕ) ⊆ P)
    (hnext : ∀ p ∈ P, p < 14 → p ∈ insert 13 ({5,7} : Finset ℕ)) :
    SevenHigh.Ctx (restore P) a ∧ SevenHigh.St (restore P) [13,7,5,23,137,547] [3] 14 := by
  obtain ⟨hxs, hsmall⟩ := restored_next hcover hnext
  refine ⟨odd_context ha hodd hP E, hxs, by decide, ?_, hsmall⟩
  intro y hy
  have hy3 : y = 3 := by simpa using hy
  simpa only [hy3] using (restored_primes hP).2

end MathFleet.W99
end
section
/- Exact computational staging of SevenHighStrong, observed source SHA-256
ccdcf996fb34ffd0757cda26470212429a59cac52a172b22e311232f2d7fdde8. Mathematical source remains untouched;
this module contains no Strong soundness claim. Adaptation provenance follows
SevenHigh and @nocluetoday's open-math-agents PR #52334. -/


open SevenHigh
namespace SevenHighStrong

def threeCapacity (X : List ℕ) : ℕ :=
  if X.any seedResidues then ledgerLeft X else ledgerLeft X - 1

def classNumerator (X xs O : List ℕ) (V : ℕ) : ℕ :=
  succProd (O.map (anchorCut xs V)) *
    (2 * (threeCut xs O V + 1)) ^ threeCapacity X

def classDenominator (X xs O : List ℕ) (V : ℕ) : ℕ :=
  precProd (O.map (anchorCut xs V)) *
    (2 * threeCut xs O V - 1) ^ threeCapacity X

def sharpOk (X : List ℕ) (L V : ℕ) : Bool :=
  let xs := (possibleRoots) X L V
  let O := (opens) X
  let A := classNumerator X xs O V
  let D := classDenominator X xs O V
  let t := twoCut xs O V
  decide (5 ≤ L ∧ L ≤ V) && Nat.blt ((2^256+1)*2188*succProd X*A*(3*(t+1)))
    (2*2^256*2187*X.prod*D*(3*t-5))

def sharpCheck (holes : List (List ℕ × ℕ)) :
    ℕ → List ℕ → ℕ → SharpCert → Bool
  | 0, _, _, _ => false
  | _ + 1, X, N, .cut => holes.any (fun h => h.1 == X && h.2 == N)
  | f + 1, X, N, .node U V branches =>
    let O := (opens) X
    let S := succProd X
    let Z := X.prod
    (sharpOk) X U V && (N == U ||
      ((rangeCandidates (X.any seedResidues) O S N U).all (fun p => fastSkip (X.filter (fun q => decide (N ≤ q))) S Z p || branches.any (fun b => b.1 == p)) &&
        branches.all (fun b => (sharpCheck) holes f (b.1 :: X) (b.1 + 1) b.2)))

end SevenHighStrong
end
section
/-
A sharper path potential at primes congruent to two modulo three.
The ordinary prime-successor edge bound doubles; its first possible prime
parent is at least four times the child minus one in this residue class.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

namespace SevenModThreePotential

def baseWeight (q : ℕ) : ℚ := ((q : ℚ) + 1) / ((q : ℚ) - 1)

def threeWeight (q : ℕ) : ℚ := 2 * ((q : ℚ) + 1) / (2 * (q : ℚ) - 1)

def weight (q : ℕ) : ℚ := if q % 3 = 2 then threeWeight q else baseWeight q

theorem threeWeight_one {q : ℕ} (hq : 2 ≤ q) : 1 ≤ threeWeight q := by
  have hq' : (2 : ℚ) ≤ q := by exact_mod_cast hq
  unfold threeWeight
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem one_add_le_threeWeight {q : ℕ} (hq : 2 ≤ q) :
    1 + 1 / (q : ℚ) ≤ threeWeight q := by
  have hq' : (2 : ℚ) ≤ q := by exact_mod_cast hq
  have he : 1 + 1 / (q : ℚ) = ((q : ℚ) + 1) / q := by field_simp
  rw [he]
  unfold threeWeight
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem threeWeight_le_baseWeight {q : ℕ} (hq : 2 ≤ q) :
    threeWeight q ≤ baseWeight q := by
  have hq' : (2 : ℚ) ≤ q := by exact_mod_cast hq
  unfold threeWeight baseWeight
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem threeWeight_anti {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    threeWeight b ≤ threeWeight a := by
  have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  unfold threeWeight
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem four_mul_le_of_mod_three {c p : ℕ}
    (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hmod : c % 3 = 2) (hd : c ∣ p + 1) :
    4 * c ≤ p + 1 := by
  have htwo : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with he | ho
    · exact (hp2 he).elim
    · omega
  have hcop : Nat.Coprime 2 c :=
    (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  have hdiv : 2 * c ∣ p + 1 := hcop.mul_dvd_of_dvd_of_dvd htwo hd
  have hc5 : 5 ≤ c := by
    have := hc.two_le
    omega
  have htwo_le := two_mul_le hc hc2 hp hp2 hd
  have hp3 : p ≠ 3 := by omega
  obtain ⟨k, hk⟩ := hdiv
  have hk0 : 0 < k := by
    by_contra hn
    have he : k = 0 := by omega
    simp [he] at hk
  have hk1 : k ≠ 1 := by
    intro he
    have heq : p + 1 = 2 * c := by simpa [he] using hk
    have hthree : 3 ∣ p := by omega
    exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hthree).symm
  have hk2 : 2 ≤ k := by omega
  calc
    4 * c = (2 * c) * 2 := by omega
    _ ≤ (2 * c) * k := Nat.mul_le_mul_left _ hk2
    _ = p + 1 := hk.symm

theorem threeWeight_step {c p : ℕ} (hc : 2 ≤ c) (hpc : 4 * c ≤ p + 1) :
    (1 + 1 / (c : ℚ)) * baseWeight p ≤ threeWeight c := by
  have hc' : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have hpc' : 4 * (c : ℚ) ≤ (p : ℚ) + 1 := by exact_mod_cast hpc
  have hden : 0 < (p : ℚ) - 1 := by linarith
  have hc0 : 0 < (c : ℚ) := by linarith
  have he : 1 + 1 / (c : ℚ) = ((c : ℚ) + 1) / c := by field_simp
  unfold baseWeight threeWeight
  rw [he, div_mul_div_comm,
    div_le_div_iff₀ (mul_pos hc0 hden) (by linarith)]
  nlinarith [mul_nonneg (by linarith : (0 : ℚ) ≤ (c : ℚ) + 1)
    (by linarith : (0 : ℚ) ≤ (p : ℚ) + 1 - 4 * c)]

theorem weight_bounds {q : ℕ} (hq : 2 ≤ q) :
    1 + 1 / (q : ℚ) ≤ weight q ∧ weight q ≤ baseWeight q := by
  unfold weight
  split_ifs
  · exact ⟨one_add_le_threeWeight hq, threeWeight_le_baseWeight hq⟩
  · exact ⟨one_add_le_B hq, le_rfl⟩

theorem weight_one {q : ℕ} (hq : 2 ≤ q) : 1 ≤ weight q := by
  have hnn : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
  linarith [(weight_bounds hq).1]

theorem weight_step {c p : ℕ}
    (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) :
    (1 + 1 / (c : ℚ)) * weight p ≤ weight c := by
  have hnn : (0 : ℚ) ≤ 1 + 1 / (c : ℚ) := by positivity
  refine (mul_le_mul_of_nonneg_left (weight_bounds hp.two_le).2 hnn).trans ?_
  unfold weight
  split_ifs with hmod
  · exact threeWeight_step hc.two_le (four_mul_le_of_mod_three hc hc2 hp hp2 hmod hd)
  · exact B_step hc.two_le (two_mul_le hc hc2 hp hp2 hd)

theorem weight_eq_three_of_dvd {q : ℕ} (h : 3 ∣ q + 1) :
    weight q = threeWeight q := by
  have hmod : q % 3 = 2 := by omega
  simp only [weight, hmod, if_true]

end SevenModThreePotential
end
section
/-
A finite-product estimate for reserving one successor factor of three.
This is the algebraic component of the exponent-seven certificate tail.
-/

open scoped BigOperators

namespace SevenReservedTail

theorem prod_le_pow_card {α : Type*} (S : Finset α) (f : α → ℚ) (b : ℚ)
    (hnonneg : ∀ x ∈ S, 0 ≤ f x) (hbound : ∀ x ∈ S, f x ≤ b) :
    ∏ x ∈ S, f x ≤ b ^ S.card := by
  calc
    ∏ x ∈ S, f x ≤ ∏ _x ∈ S, b := Finset.prod_le_prod hnonneg hbound
    _ = b ^ S.card := Finset.prod_const _

/-- Either one capacity slot is absent, or one selected factor has the sharper bound. -/
theorem prod_le_reserved_pow {α : Type*} (S : Finset α) (f : α → ℚ)
    {b d : ℚ} {c : ℕ} (hb : 1 ≤ b) (hd : 1 ≤ d)
    (hnonneg : ∀ x ∈ S, 0 ≤ f x) (hbound : ∀ x ∈ S, f x ≤ b)
    (hcase : S.card + 1 ≤ c ∨ ∃ r ∈ S, S.card ≤ c ∧ f r ≤ d) :
    ∏ x ∈ S, f x ≤ b ^ (c - 1) * d := by
  classical
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  rcases hcase with hsmall | ⟨r, hr, hcard, hspecial⟩
  · have hcard : S.card ≤ c - 1 := by omega
    calc
      ∏ x ∈ S, f x ≤ b ^ S.card := prod_le_pow_card S f b hnonneg hbound
      _ ≤ b ^ (c - 1) := pow_le_pow_right₀ hb hcard
      _ = b ^ (c - 1) * 1 := (mul_one _).symm
      _ ≤ b ^ (c - 1) * d := mul_le_mul_of_nonneg_left hd (pow_nonneg hb0 _)
  · have hcard' : (S.erase r).card ≤ c - 1 := by
      rw [Finset.card_erase_of_mem hr]
      exact Nat.sub_le_sub_right hcard 1
    have hrest : ∏ x ∈ S.erase r, f x ≤ b ^ (c - 1) :=
      (prod_le_pow_card (S.erase r) f b
        (fun x hx => hnonneg x (Finset.mem_of_mem_erase hx))
        (fun x hx => hbound x (Finset.mem_of_mem_erase hx))).trans
          (pow_le_pow_right₀ hb hcard')
    rw [← Finset.prod_erase_mul S f hr]
    exact mul_le_mul hrest hspecial (hnonneg r hr) (pow_nonneg hb0 _)

end SevenReservedTail
end
section
/-
Reserve one remaining successor factor of three when the known prefix has
no seed witness. The exact exponent-seven context either supplies a future
seed at least 2097153 or has one fewer available factor of three.
-/

open scoped BigOperators
open SevenHigh
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_nonneg B_anti)

namespace SevenReservedTail

theorem power_count_le_ledger (X : List ℕ) {k : ℕ}
    (hnot : ¬ 3 ^ 8 ∣ 3 ^ k * succProd X) :
    k ≤ ledgerLeft X := by
  unfold ledgerLeft ledgerLeftA
  by_contra hlt
  apply hnot
  split_ifs at hlt with h1 h2 h3 h4 h5 h6 h7
  · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
  · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
  · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
  · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4))
  · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h5))
  · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h6))
  · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h7))
  · exact pow_mul_dvd (by clear * - hlt; omega : 8 ≤ _) (Dvd.intro _ rfl)

theorem selected_threes_dvd {P B : Finset ℕ} {X Y : List ℕ} {N : ℕ}
    (state : St P X Y N) (hBP : B ⊆ P) (hBX : ∀ q ∈ B, q ∉ X)
    (hthree : ∀ q ∈ B, 3 ∣ q + 1) :
    3 ^ B.card * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hp : 3 ^ B.card ∣ ∏ q ∈ B, (q + 1) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ hthree
  exact (Nat.mul_dvd_mul_right hp _).trans
    (prod_mul_dvd state.1 state.2.1 hBP hBX)

theorem three_card_le_ledger {P B : Finset ℕ} {m : ℕ} {X Y : List ℕ} {N : ℕ}
    (C : Ctx P m) (state : St P X Y N) (hBP : B ⊆ P)
    (hBX : ∀ q ∈ B, q ∉ X) (hthree : ∀ q ∈ B, 3 ∣ q + 1) :
    B.card ≤ ledgerLeft X := by
  apply power_count_le_ledger X
  intro hd
  exact C.led (hd.trans (selected_threes_dvd state hBP hBX hthree))

theorem three_card_succ_le_ledger {P B : Finset ℕ} {X Y : List ℕ} {N : ℕ}
    (state : St P X Y N) (hBP : B ⊆ P) (hBX : ∀ q ∈ B, q ∉ X)
    (hthree : ∀ q ∈ B, 3 ∣ q + 1)
    (hnot : ¬ 3 ^ 7 ∣ ∏ p ∈ P, (p + 1)) :
    B.card + 1 ≤ ledgerLeft X := by
  apply power_count_le_ledger X
  intro hd
  have hd' : 3 * 3 ^ 7 ∣ 3 * (3 ^ B.card * succProd X) := by
    simpa only [show (8 : ℕ) = 7 + 1 by rfl, pow_succ,
      Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hd
  have hcancel : 3 ^ 7 ∣ 3 ^ B.card * succProd X :=
    Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) hd'
  exact hnot (hcancel.trans (selected_threes_dvd state hBP hBX hthree))

private theorem residue_one_forces_large {r M : ℕ}
    (hr : 2 ≤ r) (hmod : r % M = 1) : M + 1 ≤ r := by
  have hlt : M < r := by
    by_contra hn
    have hle : r ≤ M := Nat.le_of_not_gt hn
    rcases lt_or_eq_of_le hle with hsmall | heq
    · have hr1 : r = 1 := by simpa only [Nat.mod_eq_of_lt hsmall] using hmod
      exact (by decide : ¬ (2 : ℕ) ≤ 1) (hr1 ▸ hr)
    · have h01 : (0 : ℕ) = 1 := by simpa only [heq, Nat.mod_self] using hmod
      exact Nat.zero_ne_one h01
  exact Nat.succ_le_of_lt hlt

/-- A missing prefix seed reserves one capacity slot, or yields a distinguished large member. -/
theorem reserved_three_budget {P B : Finset ℕ} {m : ℕ} {X Y : List ℕ} {N : ℕ}
    (C : Ctx P m) (state : St P X Y N)
    (hnoSeed : (X.any fun p => p % 3 == 2 && p % 2097152 == 1) = false)
    (hBP : B ⊆ P) (hBX : ∀ q ∈ B, q ∉ X) (hthree : ∀ q ∈ B, 3 ∣ q + 1) :
    B.card + 1 ≤ ledgerLeft X ∨
      ∃ r ∈ B, r % 3 = 2 ∧ r % 2097152 = 1 ∧
        2097153 ≤ r ∧ B.card ≤ ledgerLeft X := by
  classical
  rcases C.root with ⟨r, hrP, hr3, hrmod⟩ | hnot
  · have hrX : r ∉ X := by
      intro hin
      have htrue : (X.any fun p => p % 3 == 2 && p % 2097152 == 1) = true :=
        List.any_eq_true.mpr ⟨r, hin, by rw [hr3, hrmod]; decide⟩
      rw [hnoSeed] at htrue
      cases htrue
    have hrdvd : 3 ∣ r + 1 := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, hr3]
    by_cases hrB : r ∈ B
    · right
      have htwo := (C.hP r hrP).1.two_le
      exact ⟨r, hrB, hr3, hrmod, residue_one_forces_large htwo hrmod,
        three_card_le_ledger C state hBP hBX hthree⟩
    · left
      have hsub : insert r B ⊆ P := by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hrP
        · exact hBP hq
      have hdis : ∀ q ∈ insert r B, q ∉ X := by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hrX
        · exact hBX q hq
      have hdiv : ∀ q ∈ insert r B, 3 ∣ q + 1 := by
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hrdvd
        · exact hthree q hq
      have hc := three_card_le_ledger C state hsub hdis hdiv
      simpa only [Finset.card_insert_of_notMem hrB] using hc
  · exact Or.inl (three_card_succ_le_ledger state hBP hBX hthree hnot)

theorem reserved_path_product {P B : Finset ℕ} {m w3 : ℕ}
    {X Y : List ℕ} {N : ℕ} (C : Ctx P m) (state : St P X Y N)
    (hnoSeed : (X.any fun p => p % 3 == 2 && p % 2097152 == 1) = false)
    (hBP : B ⊆ P) (hBX : ∀ q ∈ B, q ∉ X) (hthree : ∀ q ∈ B, 3 ∣ q + 1)
    (hw3 : 2 ≤ w3) (hmin : ∀ q ∈ B, w3 ≤ q) :
    ∏ q ∈ B, pathWeight q ≤
      pathWeight w3 ^ (ledgerLeft X - 1) * pathWeight (max w3 2097153) := by
  refine prod_le_reserved_pow B pathWeight (pathWeight_one hw3)
    (pathWeight_one (hw3.trans (le_max_left _ _)))
    (fun q hq => B_nonneg (C.hP q (hBP hq)).1.pos)
    (fun q hq => B_anti hw3 (hmin q hq)) ?_
  rcases reserved_three_budget C state hnoSeed hBP hBX hthree with hc |
      ⟨r, hrB, _, _, hrlarge, hc⟩
  · exact Or.inl hc
  · refine Or.inr ⟨r, hrB, hc, ?_⟩
    exact B_anti (hw3.trans (le_max_left _ _)) (max_le (hmin r hrB) hrlarge)

end SevenReservedTail
end
section
/-
A sharper bound for prime Mersenne roots. The finite-set induction follows
`tail_bound` in accepted reduction R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1,
immutable upstream base 7513dc620b7c12c4237e7809dc2369311ee17733.
The new hypothesis requires successive roots to grow by at least 4q+3.
-/

open scoped BigOperators
namespace SevenMersenneTail

theorem mersenne_exponent_odd {q k : ℕ} (hq : q.Prime) (hq3 : q ≠ 3)
    (hk : q + 1 = 2 ^ k) : k % 2 = 1 := by
  by_contra hodd
  have heven : k % 2 = 0 := by omega
  obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero heven
  have hp : 2 ^ k % 3 = 1 := by
    rw [hj, pow_mul, Nat.pow_mod]
    norm_num
  have hthree : 3 ∣ q := by
    apply Nat.dvd_of_mod_eq_zero
    rw [← hk] at hp
    omega
  exact hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hthree).symm

theorem mersenne_gap {q q' k k' : ℕ}
    (hq : q.Prime) (hq' : q'.Prime) (hq3 : q ≠ 3) (hq3' : q' ≠ 3)
    (hk : q + 1 = 2 ^ k) (hk' : q' + 1 = 2 ^ k') (hlt : q < q') :
    4 * q + 3 ≤ q' := by
  have hodd := mersenne_exponent_odd hq hq3 hk
  have hodd' := mersenne_exponent_odd hq' hq3' hk'
  have hkk : k < k' := by
    by_contra hge
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k' ≤ k)
    omega
  have hgap : k + 2 ≤ k' := by omega
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hgap
  rw [pow_add] at hp
  norm_num at hp
  omega

theorem quadruple_tail_bound : ∀ (n : ℕ) (Q : Finset ℕ) (a : ℕ), Q.card = n → 4 ≤ a → (∀ q ∈ Q, a ≤ q) →
    (∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 4 * q + 3 ≤ q') →
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ (3 * ((a : ℚ) + 1)) / (3 * (a : ℚ) - 5) := by
  intro n
  induction n with
  | zero =>
    intro Q a hQ ha _ _
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    rw [Finset.card_eq_zero.mp hQ, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro Q a hcard ha hge hdbl
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqQ, hqmin⟩ : ∃ q ∈ Q, ∀ p ∈ Q, q ≤ p :=
      ⟨Q.min' hne, Finset.min'_mem Q hne, fun p hp => Finset.min'_le Q p hp⟩
    have haq : a ≤ q := hge q hqQ
    have ih' := ih (Q.erase q) (4 * q + 3) (by rw [Finset.card_erase_of_mem hqQ, hcard]; rfl)
      (by omega)
      (fun x hx => hdbl q hqQ x (Finset.mem_of_mem_erase hx)
        (lt_of_le_of_ne (hqmin x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm))
      (fun x hx y hy => hdbl x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    have ha' : (4 : ℚ) ≤ a := by exact_mod_cast ha
    have haq' : (a : ℚ) ≤ q := by exact_mod_cast haq
    have hB0 : (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    rw [← Finset.mul_prod_erase Q _ hqQ]
    calc ((q : ℚ) + 1) / ((q : ℚ) - 1) * ∏ x ∈ Q.erase q, (((x : ℚ) + 1) / ((x : ℚ) - 1))
        ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) * ((3 * (((4 * q + 3 : ℕ) : ℚ) + 1)) / (3 * ((4 * q + 3 : ℕ) : ℚ) - 5)) :=
          mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ (3 * ((q : ℚ) + 1)) / (3 * (q : ℚ) - 5) := by
          push_cast
          rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
          nlinarith
      _ ≤ (3 * ((a : ℚ) + 1)) / (3 * (a : ℚ) - 5) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith

theorem mersenne_tail_bound (Q : Finset ℕ) (a : ℕ) (ha : 4 ≤ a)
    (hge : ∀ q ∈ Q, a ≤ q) (hprime : ∀ q ∈ Q, q.Prime)
    (hthree : ∀ q ∈ Q, q ≠ 3)
    (hpower : ∀ q ∈ Q, ∃ k, q + 1 = 2 ^ k) :
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (3 * ((a : ℚ) + 1)) / (3 * (a : ℚ) - 5) := by
  apply quadruple_tail_bound Q.card Q a rfl ha hge
  intro q hq q' hq' hlt
  obtain ⟨k, hk⟩ := hpower q hq
  obtain ⟨k', hk'⟩ := hpower q' hq'
  exact mersenne_gap (hprime q hq) (hprime q' hq')
    (hthree q hq) (hthree q' hq') hk hk' hlt


end SevenMersenneTail
end
section
/- A large binary seed cannot have a successor supported only on two and
three with three-exponent at most seven. This removes an entire extra
factor from the reserved three-bottom estimate. -/

namespace SevenSeedBudget

theorem smooth_seed_pow_impossible {r i j : ℕ} (hr : r.Prime)
    (hmod : r % 2097152 = 1) (heq : r + 1 = 2 ^ i * 3 ^ j)
    (hi : 1 ≤ i) (hj : j ≤ 7) : False := by
  have hr4 : r % 4 = 1 := by
    calc
      r % 4 = (r % 2097152) % 4 :=
        (Nat.mod_mod_of_dvd r (by decide : 4 ∣ 2097152)).symm
      _ = 1 := by rw [hmod]
  have hi1 : i = 1 := by
    by_contra hne
    have hi2 : 2 ≤ i := by clear * - hi hne; omega
    have hd : 4 ∣ r + 1 := by
      rw [heq]
      exact (pow_dvd_pow 2 hi2).mul_right _
    have hm := Nat.mod_eq_zero_of_dvd hd
    rw [Nat.add_mod, hr4] at hm
    norm_num at hm
  rw [hi1, pow_one] at heq
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 3) hj
  norm_num at hpow
  have hsmall : r < 2097152 := by clear * - heq hpow; omega
  rw [Nat.mod_eq_of_lt hsmall] at hmod
  have htwo := hr.two_le
  omega

end SevenSeedBudget
end
section
/-
Sharper high-binary exponent-seven search, using the mod-three path
potential. The base search and certificate traversal are adapted from
SevenHigh, which credits @nocluetoday's exponent-five PR #52334;
that source and its exponent-five scope are left unchanged.
-/

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open SevenHigh SevenModThreePotential

namespace SevenHighStrong

def threeMass (X : List ℕ) (w : ℕ) : ℚ :=
  threeWeight w ^ threeCapacity X

theorem threeMass_nonneg (X : List ℕ) {w : ℕ} (hw : 2 ≤ w) :
    0 ≤ threeMass X w :=
  pow_nonneg (zero_le_one.trans (threeWeight_one hw)) _

theorem seed_not_three_bottom {P : Finset ℕ} {m r : ℕ}
    (C : Ctx P m) (hrP : r ∈ P) (hmod : r % 2097152 = 1)
    (honly : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ r + 1 → c = 3) : False := by
  obtain ⟨i, j, heq⟩ := two_pow_mul_pow_of_odd_primes_eq
    (Nat.succ_ne_zero r) honly
  change r + 1 = 2 ^ i * 3 ^ j at heq
  have hj : j ≤ 7 := by
    by_contra hlarge
    have h8 : 8 ≤ j := by clear * - hlarge; omega
    have hd : 3 ^ j ∣ r + 1 := by
      rw [heq]
      exact dvd_mul_left _ _
    exact C.led (((pow_dvd_pow 3 h8).trans hd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hrP))
  have hrOdd : r % 2 = 1 := by
    rcases (C.hP r hrP).1.eq_two_or_odd with htwo | hodd
    · exact ((C.hP r hrP).2 htwo).elim
    · exact hodd
  have hi : 1 ≤ i := by
    by_contra hsmall
    have hi0 : i = 0 := by clear * - hsmall; omega
    rw [hi0, pow_zero, one_mul] at heq
    have hd : 2 ∣ r + 1 := by clear * - hrOdd; omega
    rw [heq] at hd
    have hbad : 2 ∣ 3 := Nat.prime_two.dvd_of_dvd_pow hd
    norm_num at hbad
  exact SevenSeedBudget.smooth_seed_pow_impossible (C.hP r hrP).1 hmod heq hi hj

set_option maxHeartbeats 2000000 in

theorem root_weight_envelope {P : Finset ℕ} {m N : ℕ} {X : List ℕ}
    (C : Ctx P m) (state : St P X [3] N) (w : ℕ → ℕ) (w3 w2 : ℕ)
    (hw : ∀ c ∈ (opens) X, 2 ≤ w c) (hw3 : 2 ≤ w3) (hw2 : 5 ≤ w2)
    (ha : ∀ q ∈ P, q ∉ X → fromPrefix X q → ∀ c ∈ (opens) X, c ∣ q+1 → w c ≤ q)
    (hb : ∀ q ∈ P, q ∉ X → (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q+1 → c = 3) → 3 ∣ q+1 → w3 ≤ q)
    (hd : ∀ q ∈ P, q ∉ X → (∃ k : ℕ, q+1 = 2^k) → w2 ≤ q) :
    ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
    (∏ c ∈ ((opens) X).toFinset, pathWeight (w c)) * threeMass X w3 *
    (3 * ((w2 : ℚ)+1) / (3 * (w2 : ℚ)-5)) := by
  classical
  have hstate := state
  obtain ⟨hXP,hXn,-,hcl⟩ := state
  obtain ⟨g,hg⟩ := preferred_child X
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g weight (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => (weight_bounds (C.hP q (hQP q hq)).1.two_le).1)
    (fun q hq hgq => by
      obtain ⟨hc, hc2, -, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact weight_step hc hc2 (C.hP q (hQP q hq)).1 (C.hP q (hQP q hq)).2 (hg q).1)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ (opens) X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine (mem_opens) hcX (fun e => C.hc61 q hqP (e ▸ (hg q).1))
      fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hSource : ∀ q ∈ R, fromPrefix X q := by
    intro q hq
    apply (hg q).2.2.2
    by_cases hh : g q = 1
    · exact Or.inl hh
    · exact Or.inr (List.mem_filter.mp (hA q hq hh)).1
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ weight q := fun q hq => zero_le_one.trans (weight_one (C.hP q (hRP q hq)).1.two_le)
  let A := R.filter (fun q => g q ≠ 1)
  have hsub : A.image g ⊆ ((opens) X).toFinset := by
    intro c hc
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hq',hg'⟩ := Finset.mem_filter.mp hq
    exact List.mem_toFinset.mpr (hA q hq' hg')
  have hinj : Set.InjOn g ↑A := by
    intro q hq q' hq' he
    obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
    obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
    obtain ⟨hc,hc2,hcz,-,-⟩ := hgp q (hRP q hqR) h1
    exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hprodA : ∏ q ∈ A, weight q ≤ ∏ c ∈ ((opens) X).toFinset, pathWeight (w c) := by
    calc
      _ ≤ ∏ q ∈ A, pathWeight (w (g q)) := by
        apply Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
        intro q hq
        obtain ⟨hqR,hgq⟩ := Finset.mem_filter.mp hq
        have hc := hA q hqR hgq
        exact (weight_bounds (C.hP q (hRP q hqR)).1.two_le).2.trans
          (B_anti (hw _ hc) (ha q (hRP q hqR) (hQX q (hRQ q hqR)) (hSource q hqR) _ hc (hg q).1))
      _ = ∏ c ∈ A.image g, pathWeight (w c) := (Finset.prod_image (f := fun c => pathWeight (w c)) hinj).symm
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le hsub
        (fun c hc => (zero_le_one.trans (pathWeight_one (hw c (List.mem_toFinset.mp (hsub hc))))))
        (fun c hc _ => pathWeight_one (hw c (List.mem_toFinset.mp hc)))
  have hledB : ¬ 3 ^ 8 ∣ 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤ ledgerLeft X := by
    unfold ledgerLeft ledgerLeftA
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2 h3 h4 h5 h6 h7
    · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3))
    · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h4))
    · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h5))
    · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h6))
    · exact pow_mul_dvd (by clear * - hlt; omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h7))
    · exact pow_mul_dvd (by clear * - hlt; omega : 8 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC_base : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ (3 * ((w2 : ℚ) + 1)) / (3 * (w2 : ℚ) - 5) := by
    apply SevenMersenneTail.mersenne_tail_bound _ w2 (by clear * - hw2; omega)
    · intro q hq
      have hR := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      exact hd q (hRP q hR) (hQX q (hRQ q hR)) (hpow q hq)
    · intro q hq
      exact (C.hP q (hRP q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)).1
    · intro q hq he
      apply hstate.2.2.1 3 (by simp)
      simpa only [he] using hRP q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact hpow
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      weight q ≤ (3 * ((w2 : ℚ) + 1)) / (3 * (w2 : ℚ) - 5) := by
    refine (Finset.prod_le_prod (fun q hq =>
      hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1) ?_).trans hprodC_base
    intro q hq
    exact (weight_bounds (C.hP q (hRP q
      (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)).1.two_le).2
  let B := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q+1)
  have hBP : B ⊆ P := fun q hq =>
    hRP q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hBX : ∀ q ∈ B, q ∉ X := fun q hq =>
    hQX q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hthreeB : ∀ q ∈ B, 3 ∣ q + 1 := fun q hq => (Finset.mem_filter.mp hq).2
  have hminB : ∀ q ∈ B, w3 ≤ q := by
    intro q hq
    obtain ⟨ha', h3⟩ := Finset.mem_filter.mp hq
    obtain ⟨hR, hgq⟩ := Finset.mem_filter.mp ha'
    exact hb q (hRP q hR) (hQX q (hRQ q hR))
      (fun c hc hc2 hdiv => Finset.mem_singleton.mp
        ((hg q).2.1 (not_not.mp hgq) c hc hc2 hdiv)) h3
  have hweightB : ∀ q ∈ B, weight q ≤ threeWeight w3 := by
    intro q hq
    rw [weight_eq_three_of_dvd (hthreeB q hq)]
    exact threeWeight_anti hw3 (hminB q hq)
  have hnonnegB : ∀ q ∈ B, 0 ≤ weight q := fun q hq =>
    zero_le_one.trans (weight_one (C.hP q (hBP hq)).1.two_le)
  have hprodB : ∏ q ∈ B, weight q ≤ threeMass X w3 := by
    cases hs : X.any seedResidues with
    | true =>
      have hpow := (SevenReservedTail.prod_le_pow_card B weight (threeWeight w3)
        hnonnegB hweightB).trans (pow_le_pow_right₀ (threeWeight_one hw3) hcardB)
      simpa [threeMass, threeCapacity, hs] using hpow
    | false =>
      have hcase := SevenReservedTail.reserved_three_budget C hstate
        (by change X.any SevenHigh.seedResidues = false; exact hs) hBP hBX hthreeB
      have hsmall : B.card + 1 ≤ ledgerLeft X := by
        rcases hcase with hc | ⟨r, hrB, _, hrmod, _, _⟩
        · exact hc
        · exact (seed_not_three_bottom C (hBP hrB) hrmod (by
            intro c hc hc2 hdiv
            have hg1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hrB).1).2
            exact Finset.mem_singleton.mp
              ((hg r).2.1 (not_not.mp hg1) c hc hc2 hdiv))).elim
      have hcard : B.card ≤ ledgerLeft X - 1 := by clear * - hsmall; omega
      have hbound := (SevenReservedTail.prod_le_pow_card B weight (threeWeight w3)
        hnonnegB hweightB).trans (pow_le_pow_right₀ (threeWeight_one hw3) hcard)
      simpa [threeMass, threeCapacity, hs] using hbound
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    weight
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    weight
  apply hpath.trans
  rw [← hsplit1, ← hsplit2, ← mul_assoc]
  have ha0 : 0 ≤ ∏ c ∈ ((opens) X).toFinset, pathWeight (w c) :=
    Finset.prod_nonneg fun c hc => zero_le_one.trans (pathWeight_one (hw c (List.mem_toFinset.mp hc)))
  have hb0 : 0 ≤ threeMass X w3 := threeMass_nonneg X hw3
  exact mul_le_mul (mul_le_mul hprodA hprodB
    (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1) ha0) hprodC
    (Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1) (mul_nonneg ha0 hb0)

theorem cut_mass {P : Finset ℕ} {m L V : ℕ} {X : List ℕ} (C : (Ctx) P m)
    (state : St P X [3] L) (hL : 5 ≤ L) (hV : L ≤ V) :
    let xs := (possibleRoots) X L V
    let O := (opens) X
    let w := anchorCut xs V
    let w3 := threeCut xs O V
    let w2 := twoCut xs O V
    ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
      (∏ c ∈ O.toFinset, pathWeight (w c)) * threeMass X w3 *
      (3 * ((w2 : ℚ)+1) / (3 * (w2 : ℚ)-5)) := by
  dsimp only
  have hps : ∀ p ∈ (possibleRoots) X L V, 5 ≤ p := by
    intro p hp
    have he := (List.mem_filter.mp hp).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    exact hL.trans he.1
  have h5 : ∀ f, 5 ≤ firstAt V f ((possibleRoots) X L V) := fun f => first_ge (hL.trans hV) hps
  apply (root_weight_envelope) C state _ _ _ (fun c _ => (by decide : 2 ≤ 5).trans (h5 _))
    ((by decide : 2 ≤ 5).trans (h5 _)) (h5 _)
  · intro q hq hx hsrc c _ hd
    exact (first_bound_of_root) C state hq hx hsrc (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hd))
  · intro q hq hx h3 hd
    have hsrc : fromPrefix X q := fun c hc hc2 hc3 hdiv => (hc3 (h3 c hc hc2 hdiv)).elim
    apply (first_bound_of_root) C state hq hx hsrc
    simp [(closed_filter) C state h3, Nat.mod_eq_zero_of_dvd hd]
  · intro q hq hx hpow
    obtain ⟨k,hk⟩ := hpow
    have hno : ∀ c : ℕ, c.Prime → c ≠ 2 → ¬ c ∣ q+1 := by
      intro c hc hc2 hd
      rw [hk] at hd
      exact hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow hd))
    have hsrc : fromPrefix X q := fun c hc hc2 _ hd => (hno c hc hc2 hd).elim
    apply (first_bound_of_root) C state hq hx hsrc
    have h3 : (q+1)%3 ≠ 0 := fun hz => hno 3 (by decide) (by decide) (Nat.dvd_of_mod_eq_zero hz)
    simp [(closed_filter) C state (fun c hc hc2 hd => (hno c hc hc2 hd).elim), h3]

theorem sharp_kill {m L V : ℕ} {P : Finset ℕ} {X : List ℕ} (C : (Ctx) P m)
    (state : St P X [3] L) (h : (sharpOk) X L V = true) : False := by
  classical
  let xs := (possibleRoots) X L V
  let O := (opens) X
  let W := O.map (anchorCut xs V)
  let A := classNumerator X xs O V
  let D := classDenominator X xs O V
  let t := twoCut xs O V
  change (decide (5 ≤ L ∧ L ≤ V) && Nat.blt ((2^256+1)*2188*succProd X*A*(3*(t+1)))
    (2*2^256*2187*X.prod*D*(3*t-5))) = true at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.blt_eq] at h
  obtain ⟨⟨hL,hV⟩,hnum⟩ := h
  have hps : ∀ p ∈ xs, 5 ≤ p := by
    intro p hp
    have he := (List.mem_filter.mp hp).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at he
    exact hL.trans he.1
  have hcut : ∀ f, 5 ≤ firstAt V f xs := fun f => first_ge (hL.trans hV) hps
  have ht : 5 ≤ t := hcut _
  have hW : ∀ w ∈ W, 2 ≤ w := by
    intro w hw
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hw
    exact (by decide : 2 ≤ 5).trans (hcut _)
  have hWden : 0 < precProd W := by
    apply List.prod_pos
    intro d hd
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hd
    have := hW w hw
    omega
  have hthree : 5 ≤ threeCut xs O V := hcut _
  have hthreeDen : 0 < 2 * threeCut xs O V - 1 := by omega
  have hWD : 0 < D := by
    change 0 < precProd W * (2 * threeCut xs O V - 1) ^ threeCapacity X
    exact Nat.mul_pos hWden (pow_pos hthreeDen _)
  have hWprod : (∏ c ∈ O.toFinset, pathWeight (anchorCut xs V c)) *
      threeMass X (threeCut xs O V) = (A : ℚ)/(D : ℚ) := by
    have hO : O.Nodup := state.2.1.filter _
    have hanchor : (∏ c ∈ O.toFinset, pathWeight (anchorCut xs V c)) =
        (succProd W : ℚ) / (precProd W : ℚ) := by
      rw [← path_product W hW, List.prod_toFinset _ hO]
      simp only [W, List.map_map, Function.comp_def]
    rw [hanchor, threeMass]
    unfold threeWeight
    rw [div_pow, div_mul_div_comm]
    dsimp only [A, D, classNumerator, classDenominator]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add_one,
      Nat.cast_sub (by clear * - hthree; omega : 1 ≤ 2 * threeCut xs O V),
      Nat.cast_zero, zero_add, W]
  have hmass := (cut_mass) C state hL hV
  change ∏ p ∈ P.filter (fun p => p ∉ X), (1+1/(p:ℚ)) ≤
    (∏ c ∈ O.toFinset, pathWeight (anchorCut xs V c)) * threeMass X (threeCut xs O V) *
    (3 * ((t : ℚ)+1) / (3 * (t : ℚ)-5)) at hmass
  rw [hWprod] at hmass
  have hXP : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (state.1 x hx)).1.pos
  have hden : 0 < X.prod := List.prod_pos hXP
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext p
    rw [Finset.mem_filter,List.mem_toFinset]
    exact ⟨fun hh => hh.2, fun hh => ⟨state.1 p hh,hh⟩⟩
  have hprod := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1+1/(p:ℚ))
  rw [hfil, List.prod_toFinset _ state.2.1, weight_list X hXP] at hprod
  have hbal := (balance_q) C
  rw [← hprod] at hbal
  have hm : 1+1/(2:ℚ)^m ≤ 1+1/2^256 := add_le_add_right
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)) _
  have hfin : (1+1/(2:ℚ)^256)*(2188/2187)*(succProd X/X.prod)*
    ((A : ℚ)/D)*(3 * ((t : ℚ)+1) / (3 * (t : ℚ)-5)) < 2 := by
    have hD : (0:ℚ) < X.prod := by exact_mod_cast hden
    have hE : (0:ℚ) < D := by exact_mod_cast hWD
    have hT : (0:ℚ) < 3*(t:ℚ)-5 := by
      have h5 : (5:ℚ) ≤ t := by exact_mod_cast ht
      linarith
    have hh := (Nat.cast_lt (α := ℚ)).mpr hnum
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
      Nat.cast_sub (by clear * - ht; omega : 5 ≤ 3*t)] at hh
    field_simp at ⊢
    have pow257 : (2:ℚ)^257 = 231584178474632390847141970017375815706539969331281128078915168015826259279872 := by rw [show (257:ℕ) = 256+1 by decide, pow_succ]; norm_num
    norm_num at hh ⊢
    rw [pow257]
    norm_num
    nlinarith only [hh]
  have hright : (1+1/(2:ℚ)^m)*(2188/2187)*
      ((succProd X:ℚ)/X.prod * ∏ p ∈ P.filter (fun p => p ∉ X), (1+1/(p:ℚ))) ≤
      (1+1/(2:ℚ)^256)*(2188/2187)*((succProd X:ℚ)/X.prod)*((A:ℚ)/D)*(3 * ((t : ℚ)+1) / (3 * (t : ℚ)-5)) := by
    calc
      _ ≤ (1+1/(2:ℚ)^256)*(2188/2187)*((succProd X:ℚ)/X.prod *
          (((A:ℚ)/D)*(3 * ((t : ℚ)+1) / (3 * (t : ℚ)-5)))) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right hm (by norm_num))
          (mul_le_mul_of_nonneg_left hmass (by positivity)) _ (by positivity)
        apply mul_nonneg (by positivity)
        exact Finset.prod_nonneg fun p _ => by positivity
      _ = _ := by ring
  linarith

theorem sharpSound {m : ℕ} {P : Finset ℕ} (C : (Ctx) P m)
    (holes : List (List ℕ × ℕ)) (hh : ∀ X N, (X,N) ∈ holes → St P X [3] N → False) :
    ∀ f X N cert, (sharpCheck) holes f X N cert = true → St P X [3] N → False := by
  classical
  intro f
  induction f with
  | zero => intro X N cert hv; simp [sharpCheck] at hv
  | succ f ih =>
    intro X N cert hv hs
    cases cert with
    | cut =>
      obtain ⟨⟨A,B⟩, hb, eq⟩ := List.any_eq_true.mp hv
      simp only [Bool.and_eq_true, beq_iff_eq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact hh _ _ hb hs
    | node U V branches =>
      unfold sharpCheck at hv
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hv
      obtain ⟨hlow, he | ⟨hcover,hchild⟩⟩ := hv
      · subst U
        exact (sharp_kill) C hs hlow
      by_cases existsMissing : ∃ p, p ∈ P ∧ p ∉ X ∧ p < U
      · let p := Nat.find existsMissing
        obtain ⟨hpP, hpX, hpU⟩ := Nat.find_spec existsMissing
        have hpN : N ≤ p := by
          by_contra! h
          exact hpX (hs.2.2.2 p hpP h)
        have prior : ∀ q ∈ P, q < p → q ∈ X := by
          intro q hq hlt
          by_contra hqx
          exact Nat.find_min existsMissing hlt ⟨hq, hqx, by omega⟩
        have stp : St P X [3] p := ⟨hs.1, hs.2.1, hs.2.2.1, prior⟩
        have hlist := (leastCandidate) C stp hpP hpX hpN hpU
        have hcovered := List.all_eq_true.mp hcover _ hlist
        rw [(skip_false) C hs hpP hpX (fun q hq => (List.mem_filter.mp hq).1), Bool.false_or] at hcovered
        obtain ⟨⟨q,t⟩, hb, hq⟩ := List.any_eq_true.mp hcovered
        simp only [beq_iff_eq] at hq
        subst q
        have hnext := incl stp hpP hpX
        refine ih _ _ _ (List.all_eq_true.mp hchild _ hb) ⟨hnext.1, hnext.2.1, hnext.2.2.1, ?_⟩
        intro q hq hlt
        by_cases he : q = p
        · simp [he]
        · exact List.mem_cons_of_mem _ (prior q hq (by omega))
      · apply sharp_kill (X := X) (L := U) C _ hlow
        refine ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩
        intro q hq hlt
        by_contra hqx
        exact existsMissing ⟨q,hq,hqx,hlt⟩

end SevenHighStrong
end
namespace OMA.OddBothSearch

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime five_dvd_two_pow_add_one
  three_dvd_two_pow_add_one prime_dvd_prime_pow)

-- Section 1. The checks, as functions that the kernel evaluates. They are written with the kernel's own
-- arithmetic on numerals (`Nat.mul`, `Nat.beq`, ...) and avoid `Nat.log2`.

/-- The product of the odd primes up to 47. -/
def PRIM : ℕ := 307444891294245705

/-- `powMod v f b e` is `b ^ e % v` when `e < 256 ^ f` (eight bits of the exponent at a time). -/
def powMod (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => Nat.mod 1 v
  | Nat.succ f, b, e => Nat.mod (Nat.mul (Nat.pow (powMod v f b (Nat.div e 256)) 256) (Nat.pow b (Nat.mod e 256))) v

/-- A certificate that `v` is not prime: a prime factor up to 47 (for `v > 47`), or the failure of Fermat's test
to the base 3. -/
def comp (fu v : ℕ) : Bool :=
  or (and (Nat.blt 47 v) (not (Nat.beq (Nat.gcd v PRIM) 1)))
    (and (Nat.blt 3 v) (not (Nat.beq (powMod v fu 3 (Nat.sub v 1)) 1)))

/-- Membership in a list of numbers. -/
def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => or (Nat.beq v x) (memB v t)

/-- From the power of two `pw` that brings `w` into `(N, 2 * N]`, the one for `cw = c * w`, where `pc` is the power
of two with `pc ≤ c < 2 * pc`. -/
def stepP (N cw pc pw : ℕ) : ℕ :=
  cond (Nat.ble (Nat.mul (Nat.div pw pc) cw) (Nat.mul 2 N)) (Nat.div pw pc) (Nat.div (Nat.div pw pc) 2)

/-- The candidates `2 ^ i * (w * d) - 1` of the window `(N, 2 * N)`, for the products `d` of the first components
of a sublist; `pw` is the power of two for `w`. -/
def gen (N : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → List ℕ → List ℕ
  | [], w, pw, acc =>
    cond (and (Nat.blt N (Nat.mul pw w)) (Nat.blt (Nat.mul pw w) (Nat.mul 2 N))) (Nat.sub (Nat.mul pw w) 1 :: acc) acc
  | e :: t, w, pw, acc =>
    cond (Nat.ble (Nat.mul e.1 w) N)
      (gen N t (Nat.mul e.1 w) (stepP N (Nat.mul e.1 w) e.2 pw) (gen N t w pw acc))
      (gen N t w pw acc)

/-- The same for `w`, `3 * w`, `3 ^ 2 * w`, ... as long as the ledger allows the power of `3`. -/
def genZ (N : ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ) : ℕ → ℕ → ℕ → List ℕ → List ℕ
  | 0, _, _, acc => acc
  | Nat.succ k, w, pw, acc =>
    cond (and (Nat.ble w N) (not (Nat.beq (Nat.mod (Nat.mul w S) (Nat.pow 3 7)) 0)))
      (genZ N OQ S k (Nat.mul 3 w) (stepP N (Nat.mul 3 w) 2 pw) (gen N OQ w pw acc))
      acc

/-- The numbers known not to be simple primes of `n`. -/
def isBad (v : ℕ) : Bool := Nat.beq v 3

/-- A candidate that needs no attention: certainly not prime, known not to be a simple prime, or one of the listed
members. -/
def dead (fu : ℕ) (F : List ℕ) (v : ℕ) : Bool := or (comp fu v) (or (isBad v) (memB v F))

/-- The first member of the list that is not dead, with the members after it. -/
def firstLive (fu : ℕ) (F : List ℕ) : List ℕ → Option (ℕ × List ℕ)
  | [] => none
  | v :: r => cond (dead fu F v) (firstLive fu F r) (some (v, r))

/-- The open members that do not divide `y1`. -/
def keepO (y1 : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | e :: t => cond (Nat.beq (Nat.mod y1 e.1) 0) (keepO y1 t) (e :: keepO y1 t)

/-- The primes known to divide no `p + 1`. -/
def isClosed (y : ℕ) : Bool := or (Nat.beq y 547) (Nat.beq y 547)

/-- The new member `y` of the window of `N` joins the open members, with its power of two, unless it is closed. -/
def consO (y PN : ℕ) (OQ : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  cond (isClosed y) OQ ((y, cond (Nat.ble (Nat.mul 2 PN) y) (Nat.mul 2 PN) PN) :: OQ)

/-- The candidates that remain possible once `y` is a member: not `y`, sharing no member with `y + 1` (`D` is
`gcd (y + 1) Pi`), and within the ledger. -/
def keepR (y D S2 : ℕ) : List ℕ → List ℕ
  | [] => []
  | v :: t =>
    cond (and (not (Nat.beq v y)) (and (Nat.beq (Nat.gcd (Nat.succ v) D) 1)
        (not (Nat.beq (Nat.mod (Nat.mul (Nat.succ v) S2) (Nat.pow 3 7)) 0))))
      (v :: keepR y D S2 t) (keepR y D S2 t)

/-- The members that are at least `N`. -/
def keepGe (N : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: t => cond (Nat.ble N x) (x :: keepGe N t) (keepGe N t)

/-- The weight of the known members alone is already too large. -/
def upOkA (Pi S : ℕ) : Bool := Nat.ble (Nat.mul (Nat.mul 2 2187) Pi) (Nat.mul 2188 S)

/-- `ledgerGo S k r`: the first `t ≥ r` with `3 ^ (8)` dividing `3 ^ (t + 1) * S`, at most `r + k`. -/
def ledgerGo (S : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | Nat.succ k, r =>
    cond (Nat.beq (Nat.mod (Nat.mul (Nat.pow 3 (Nat.succ r)) S) (Nat.pow 3 7)) 0) r (ledgerGo S k (Nat.succ r))

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeftA (S : ℕ) : ℕ := ledgerGo S 6 0

/-- The weight of the known members together with everything that can still come above `N` is too small. -/
def lowOkA (OQ : List (ℕ × ℕ)) (S Pi N : ℕ) : Bool :=
  and (Nat.ble 5 N)
    (Nat.blt (Nat.mul (Nat.mul (Nat.mul (Nat.add (Nat.pow 2 256) 1) 2188) S)
        (Nat.pow (Nat.succ N) (Nat.succ (Nat.add (List.length OQ) (ledgerLeftA S)))))
      (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 (Nat.pow 2 256)) 2187) Pi)
        (Nat.pow (Nat.sub N 1) (Nat.add (List.length OQ) (ledgerLeftA S)))) (Nat.sub N 3)))

/-- The next window starts at `2 * N - 1`. -/
def advN (N : ℕ) : ℕ := Nat.sub (Nat.mul 2 N) 1
/-- The power of two of the next window. -/
def advP (PN N' : ℕ) : ℕ := cond (Nat.ble (Nat.mul 2 PN) N') (Nat.mul 2 PN) PN
/-- The number of steps of the Fermat test in the next window. -/
def advFu (fu N' : ℕ) : ℕ := cond (Nat.ble (Nat.mul 2 N') (Nat.pow 256 fu)) fu (Nat.succ fu)

/-- Equality of lists of numbers. -/
def eqL : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: s, b :: t => and (Nat.beq a b) (eqL s t)
  | _, _ => false

/-- Equality of lists of pairs of numbers. -/
def eqP : List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | [], [] => true
  | a :: s, b :: t => and (Nat.beq a.1 b.1) (and (Nat.beq a.2 b.2) (eqP s t))
  | _, _ => false

/-- Is the state at the start of a window one of the listed states (proved by another evaluation)? -/
def isHole : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ)) → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List (ℕ × ℕ) → Bool
  | [], _, _, _, _, _, _, _ => false
  | h :: t, Pi, N, S, PN, fu, F, OQ =>
    or (and (Nat.beq h.1 Pi) (and (Nat.beq h.2.1 N) (and (Nat.beq h.2.2.1 S) (and (Nat.beq h.2.2.2.1 PN)
        (and (Nat.beq h.2.2.2.2.1 fu) (and (eqL h.2.2.2.2.2.1 F) (eqP h.2.2.2.2.2.2 OQ)))))))
      (isHole t Pi N S PN fu F OQ)

/-- The search with fuel. A step is a contradiction of one of the two kinds; or a split on the first live candidate
`y` of the window (with `y` as a member, or without it); or, when no candidate is left, the next window, which is
either a listed state or searched in turn. -/
def search (holes : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ))) :
    ℕ → ℕ → ℕ → ℕ → List ℕ → List (ℕ × ℕ) → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _, _, _, _ => false
  | Nat.succ f, N, PN, fu, F, OQ, S, Pi, l =>
    or (upOkA Pi S) (or (lowOkA OQ S Pi N)
      (match firstLive fu F l with
      | none =>
        or (isHole holes Pi (advN N) S (advP PN (advN N)) (advFu fu (advN N)) (keepGe (advN N) F) OQ)
          (search holes f (advN N) (advP PN (advN N)) (advFu fu (advN N)) (keepGe (advN N) F) OQ S Pi
            (genZ (advN N) OQ S 7 1 (Nat.mul 2 (advP PN (advN N))) []))
      | some (y, r) =>
        and (search holes f N PN fu F (consO y PN (keepO (Nat.succ y) OQ)) (Nat.mul (Nat.succ y) S) (Nat.mul y Pi)
            (keepR y (Nat.gcd (Nat.succ y) Pi) (Nat.mul (Nat.succ y) S) r))
          (search holes f N PN fu F OQ S Pi r)))

-- Section 2. The same functions in the usual notation (all by unfolding).

theorem powMod_zero (v b e : ℕ) : powMod v 0 b e = 1 % v := rfl
theorem powMod_succ (v f b e : ℕ) :
    powMod v (f + 1) b e = (powMod v f b (e / 256)) ^ 256 * b ^ (e % 256) % v := rfl
theorem comp_eq (fu v : ℕ) : comp fu v =
    ((Nat.blt 47 v && !(Nat.beq (Nat.gcd v PRIM) 1)) || (Nat.blt 3 v && !(Nat.beq (powMod v fu 3 (v - 1)) 1))) := rfl
theorem memB_cons (v x : ℕ) (t : List ℕ) : memB v (x :: t) = (Nat.beq v x || memB v t) := rfl
theorem stepP_eq (N cw pc pw : ℕ) :
    stepP N cw pc pw = cond (Nat.ble (pw / pc * cw) (2 * N)) (pw / pc) (pw / pc / 2) := rfl
theorem gen_nil (N w pw : ℕ) (acc : List ℕ) : gen N [] w pw acc =
    cond (Nat.blt N (pw * w) && Nat.blt (pw * w) (2 * N)) ((pw * w - 1) :: acc) acc := rfl
theorem gen_cons (N : ℕ) (e : ℕ × ℕ) (t : List (ℕ × ℕ)) (w pw : ℕ) (acc : List ℕ) : gen N (e :: t) w pw acc =
    cond (Nat.ble (e.1 * w) N) (gen N t (e.1 * w) (stepP N (e.1 * w) e.2 pw) (gen N t w pw acc))
      (gen N t w pw acc) := rfl
theorem genZ_zero (N : ℕ) (OQ : List (ℕ × ℕ)) (S w pw : ℕ) (acc : List ℕ) : genZ N OQ S 0 w pw acc = acc := rfl
theorem genZ_succ (N : ℕ) (OQ : List (ℕ × ℕ)) (S k w pw : ℕ) (acc : List ℕ) : genZ N OQ S (k + 1) w pw acc =
    cond (Nat.ble w N && !(Nat.beq (w * S % 3 ^ 7) 0))
      (genZ N OQ S k (3 * w) (stepP N (3 * w) 2 pw) (gen N OQ w pw acc)) acc := rfl
theorem dead_eq (fu : ℕ) (F : List ℕ) (v : ℕ) : dead fu F v = (comp fu v || (isBad v || memB v F)) := rfl
theorem firstLive_cons (fu : ℕ) (F : List ℕ) (v : ℕ) (r : List ℕ) :
    firstLive fu F (v :: r) = cond (dead fu F v) (firstLive fu F r) (some (v, r)) := rfl
theorem keepO_cons (y1 : ℕ) (e : ℕ × ℕ) (t : List (ℕ × ℕ)) :
    keepO y1 (e :: t) = cond (Nat.beq (y1 % e.1) 0) (keepO y1 t) (e :: keepO y1 t) := rfl
theorem consO_eq (y PN : ℕ) (OQ : List (ℕ × ℕ)) :
    consO y PN OQ = cond (isClosed y) OQ ((y, cond (Nat.ble (2 * PN) y) (2 * PN) PN) :: OQ) := rfl
theorem keepR_cons (y D S2 v : ℕ) (t : List ℕ) : keepR y D S2 (v :: t) =
    cond (!(Nat.beq v y) && (Nat.beq (Nat.gcd (v + 1) D) 1 && !(Nat.beq ((v + 1) * S2 % 3 ^ 7) 0)))
      (v :: keepR y D S2 t) (keepR y D S2 t) := rfl
theorem keepGe_cons (N x : ℕ) (t : List ℕ) :
    keepGe N (x :: t) = cond (Nat.ble N x) (x :: keepGe N t) (keepGe N t) := rfl
theorem upOkA_eq (Pi S : ℕ) : upOkA Pi S = Nat.ble (2 * 2187 * Pi) (2188 * S) := rfl
theorem ledgerGo_succ (S k r : ℕ) : ledgerGo S (k + 1) r =
    cond (Nat.beq (3 ^ (r + 1) * S % 3 ^ 7) 0) r (ledgerGo S k (r + 1)) := rfl
theorem lowOkA_eq (OQ : List (ℕ × ℕ)) (S Pi N : ℕ) : lowOkA OQ S Pi N =
    (Nat.ble 5 N && Nat.blt ((2 ^ 256 + 1) * 2188 * S * (N + 1) ^ (OQ.length + ledgerLeftA S + 1))
      (2 * 2 ^ 256 * 2187 * Pi * (N - 1) ^ (OQ.length + ledgerLeftA S) * (N - 3))) := rfl
theorem advN_eq (N : ℕ) : advN N = 2 * N - 1 := rfl
theorem advP_eq (PN N' : ℕ) : advP PN N' = cond (Nat.ble (2 * PN) N') (2 * PN) PN := rfl
theorem advFu_eq (fu N' : ℕ) : advFu fu N' = cond (Nat.ble (2 * N') (256 ^ fu)) fu (fu + 1) := rfl

theorem beq_false_iff {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  constructor
  · intro h he
    rw [he, Nat.beq_refl] at h
    exact absurd h (by simp)
  · intro h
    cases hb : Nat.beq a b
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem ble_false {a b : ℕ} : Nat.ble a b = false ↔ b < a := by
  constructor
  · intro h
    by_contra hlt
    rw [Nat.ble_eq_true_of_le (not_lt.mp hlt)] at h
    exact absurd h (by simp)
  · intro h
    cases hb : Nat.ble a b
    · rfl
    · exact absurd (Nat.le_of_ble_eq_true hb) (not_le.mpr h)

theorem blt_false {a b : ℕ} : Nat.blt a b = false ↔ b ≤ a := by
  constructor
  · intro h
    by_contra hlt
    have h2 : Nat.blt a b = true := by
      rw [Nat.blt_eq]
      exact not_le.mp hlt
    rw [h2] at h
    exact absurd h (by simp)
  · intro h
    cases hb : Nat.blt a b
    · rfl
    · rw [Nat.blt_eq] at hb
      exact absurd hb (not_lt.mpr h)

-- Section 3. The setting.

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => !(isClosed c) && X.all (fun x => (x + 1) % c != 0))

/-- What is known about the set `P` of simple odd primes. -/
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  hz : 3 ∉ P
  E : (2 ^ m + 1) * 2188 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 2187 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc547 : ∀ p ∈ P, ¬ 547 ∣ p + 1
  hc5 : ∀ p ∈ P, ¬ 547 ∣ p + 1
  led : ¬ 3 ^ 7 ∣ ∏ p ∈ P, (p + 1)
  hm : 256 ≤ m

/-- What the numbers of a state say about the list `X` of known simple primes. -/
structure Base (P : Finset ℕ) (X : List ℕ) (N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) : Prop where
  xP : ∀ x ∈ X, x ∈ P
  nd : X.Nodup
  hS : S = succProd X
  hPi : Pi = X.prod
  oq : ∀ e ∈ OQ, e.1 ∈ X ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2
  op : ∀ c ∈ opens X, ∃ e ∈ OQ, e.1 = c
  fX : ∀ x ∈ F, x ∈ X
  pn : ∃ k, PN = 2 ^ k
  pn1 : PN ≤ N
  pn2 : N < 2 * PN
  hfu : 2 * N ≤ 256 ^ fu

/-- The state at the start of a window: every simple prime below `N` is in `X`, and the members of `X` that are
at least `N` are listed in `F`. -/
structure Inv (P : Finset ℕ) (X : List ℕ) (N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) : Prop where
  base : Base P X N PN fu F OQ S Pi
  cl : ∀ p ∈ P, p < N → p ∈ X
  fge : ∀ x ∈ X, N ≤ x → x ∈ F

/-- The state inside a window: every simple prime below `2 * N - 1` is in `X` or among the candidates `l` still
to be decided. -/
structure Win (P : Finset ℕ) (X : List ℕ) (N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ)
    (l : List ℕ) : Prop where
  base : Base P X N PN fu F OQ S Pi
  cov : ∀ p ∈ P, p + 1 < 2 * N → p ∈ X ∨ p ∈ l
  xb : ∀ x ∈ X, x ∈ F ∨ x + 1 < 2 * N
  lX : ∀ v ∈ l, v ∈ X → v ∈ F
  lb : ∀ v ∈ l, N ≤ v ∧ v + 1 < 2 * N

-- Section 4. Elementary lemmas.

theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 256 ^ f → powMod v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero, powMod_zero]
  | f + 1, b, e, h => by
    have hlt : e / 256 < 256 ^ f := by
      rw [pow_succ] at h
      omega
    rw [powMod_succ, powMod_eq v f b (e / 256) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 256, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem prim_coprime {p : ℕ} (hp : p.Prime) (h47 : 47 < p) : Nat.gcd p PRIM = 1 := by
  have hP : PRIM = ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ).prod := by decide
  have hsm : ∀ a ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ), 0 < a ∧ a ≤ 47 := by decide
  refine (Nat.Prime.coprime_iff_not_dvd hp).mpr fun hd => ?_
  rw [hP] at hd
  obtain ⟨a, ha, hpa⟩ := (Prime.dvd_prod_iff (Nat.Prime.prime hp)).mp hd
  have h1 := Nat.le_of_dvd (hsm a ha).1 hpa
  have h2 := (hsm a ha).2
  omega

theorem not_comp {p fu : ℕ} (hp : p.Prime) (hfu : p - 1 < 256 ^ fu) : comp fu p = false := by
  rw [comp_eq, Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.and_eq_false_iff]
  refine ⟨?_, ?_⟩
  · by_cases h47 : 47 < p
    · right
      rw [prim_coprime hp h47]
      rfl
    · left
      rw [blt_false]
      omega
  · by_cases h3 : 3 < p
    · right
      have hcop : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three hp).mpr (by omega)
      have h := Nat.ModEq.pow_totient hcop
      rw [Nat.totient_prime hp] at h
      have h1 : 3 ^ (p - 1) % p = 1 := by
        have h2 : 3 ^ (p - 1) % p = 1 % p := h
        rw [Nat.mod_eq_of_lt (by omega : 1 < p)] at h2
        exact h2
      rw [powMod_eq p fu 3 (p - 1) hfu, h1]
      rfl
    · left
      rw [blt_false]
      omega

theorem memB_iff (v : ℕ) : ∀ l : List ℕ, memB v l = true ↔ v ∈ l
  | [] => by simp [memB]
  | x :: t => by
    rw [memB_cons, Bool.or_eq_true, memB_iff v t, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ Nat.beq_refl v)
      · exact Or.inr h

theorem firstLive_none (fu : ℕ) (F : List ℕ) :
    ∀ l : List ℕ, firstLive fu F l = none → ∀ v ∈ l, dead fu F v = true
  | [], _, v, hv => absurd hv List.not_mem_nil
  | u :: r, h, v, hv => by
    rw [firstLive_cons] at h
    cases hd : dead fu F u
    · rw [hd, cond_false] at h
      exact absurd h (by simp)
    · rw [hd, cond_true] at h
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hd
      · exact firstLive_none fu F r h v hv

theorem firstLive_some (fu : ℕ) (F : List ℕ) : ∀ (l : List ℕ) (y : ℕ) (r : List ℕ),
    firstLive fu F l = some (y, r) →
    ∃ pre : List ℕ, l = pre ++ y :: r ∧ (∀ v ∈ pre, dead fu F v = true) ∧ dead fu F y = false
  | [], y, r, h => by
    have h0 : firstLive fu F [] = none := rfl
    rw [h0] at h
    exact absurd h (by simp)
  | u :: t, y, r, h => by
    rw [firstLive_cons] at h
    cases hd : dead fu F u
    · rw [hd, cond_false, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], rfl, fun v hv => absurd hv List.not_mem_nil, hd⟩
    · rw [hd, cond_true] at h
      obtain ⟨pre, hl, hpre, hy⟩ := firstLive_some fu F t y r h
      refine ⟨u :: pre, by rw [hl]; rfl, fun v hv => ?_, hy⟩
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hd
      · exact hpre v hv

theorem mem_keepO (y1 : ℕ) : ∀ (t : List (ℕ × ℕ)) (e : ℕ × ℕ), e ∈ keepO y1 t ↔ e ∈ t ∧ ¬ e.1 ∣ y1
  | [], e => by
    have h0 : keepO y1 [] = [] := rfl
    rw [h0]
    simp
  | a :: t, e => by
    rw [keepO_cons]
    cases hd : Nat.beq (y1 % a.1) 0
    · have hna : ¬ a.1 ∣ y1 := fun hdv => beq_false_iff.mp hd (Nat.mod_eq_zero_of_dvd hdv)
      rw [cond_false, List.mem_cons, List.mem_cons, mem_keepO y1 t e]
      constructor
      · rintro (rfl | h)
        · exact ⟨Or.inl rfl, hna⟩
        · exact ⟨Or.inr h.1, h.2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h, h2⟩
    · have ha : a.1 ∣ y1 := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hd)
      rw [cond_true, List.mem_cons, mem_keepO y1 t e]
      constructor
      · rintro ⟨h, h2⟩
        exact ⟨Or.inr h, h2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact absurd ha h2
        · exact ⟨h, h2⟩

theorem mem_keepR (y D S2 : ℕ) : ∀ (t : List ℕ) (v : ℕ), v ∈ keepR y D S2 t ↔
    v ∈ t ∧ v ≠ y ∧ Nat.gcd (v + 1) D = 1 ∧ ¬ 3 ^ 7 ∣ (v + 1) * S2
  | [], v => by
    have h0 : keepR y D S2 [] = [] := rfl
    rw [h0]
    simp
  | a :: t, v => by
    rw [keepR_cons]
    cases hd : (!(Nat.beq a y) && (Nat.beq (Nat.gcd (a + 1) D) 1 && !(Nat.beq ((a + 1) * S2 % 3 ^ 7) 0)))
    · have hna : ¬ (a ≠ y ∧ Nat.gcd (a + 1) D = 1 ∧ ¬ 3 ^ 7 ∣ (a + 1) * S2) := by
        rintro ⟨h1, h2, h3⟩
        have hb : (!(Nat.beq a y) && (Nat.beq (Nat.gcd (a + 1) D) 1 &&
            !(Nat.beq ((a + 1) * S2 % 3 ^ 7) 0))) = true := by
          rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', beq_false_iff, beq_false_iff]
          exact ⟨h1, by rw [h2]; rfl, fun h0 => h3 (Nat.dvd_of_mod_eq_zero h0)⟩
        rw [hb] at hd
        exact absurd hd (by simp)
      rw [cond_false, List.mem_cons, mem_keepR y D S2 t v]
      constructor
      · rintro ⟨h, h2⟩
        exact ⟨Or.inr h, h2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact absurd h2 hna
        · exact ⟨h, h2⟩
    · rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', beq_false_iff, beq_false_iff] at hd
      have ha : a ≠ y ∧ Nat.gcd (a + 1) D = 1 ∧ ¬ 3 ^ 7 ∣ (a + 1) * S2 :=
        ⟨hd.1, Nat.eq_of_beq_eq_true hd.2.1, fun h0 => hd.2.2 (Nat.mod_eq_zero_of_dvd h0)⟩
      rw [cond_true, List.mem_cons, List.mem_cons, mem_keepR y D S2 t v]
      constructor
      · rintro (rfl | h)
        · exact ⟨Or.inl rfl, ha⟩
        · exact ⟨Or.inr h.1, h.2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h, h2⟩

theorem mem_keepGe (N : ℕ) : ∀ (t : List ℕ) (x : ℕ), x ∈ keepGe N t ↔ x ∈ t ∧ N ≤ x
  | [], x => by
    have h0 : keepGe N [] = [] := rfl
    rw [h0]
    simp
  | a :: t, x => by
    rw [keepGe_cons]
    cases hd : Nat.ble N a
    · have hna : ¬ N ≤ a := not_le.mpr (ble_false.mp hd)
      rw [cond_false, List.mem_cons, mem_keepGe N t x]
      constructor
      · rintro ⟨h, h2⟩
        exact ⟨Or.inr h, h2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact absurd h2 hna
        · exact ⟨h, h2⟩
    · have ha : N ≤ a := Nat.le_of_ble_eq_true hd
      rw [cond_true, List.mem_cons, List.mem_cons, mem_keepGe N t x]
      constructor
      · rintro (rfl | h)
        · exact ⟨Or.inl rfl, ha⟩
        · exact ⟨Or.inr h.1, h.2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h, h2⟩

theorem eqL_eq : ∀ (s t : List ℕ), eqL s t = true → s = t
  | [], [], _ => rfl
  | [], b :: t, h => by
    have h0 : eqL [] (b :: t) = false := rfl
    rw [h0] at h
    exact absurd h (by simp)
  | a :: s, [], h => by
    have h0 : eqL (a :: s) [] = false := rfl
    rw [h0] at h
    exact absurd h (by simp)
  | a :: s, b :: t, h => by
    have h0 : eqL (a :: s) (b :: t) = (Nat.beq a b && eqL s t) := rfl
    rw [h0, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, eqL_eq s t h.2]

theorem eqP_eq : ∀ (s t : List (ℕ × ℕ)), eqP s t = true → s = t
  | [], [], _ => rfl
  | [], b :: t, h => by
    have h0 : eqP [] (b :: t) = false := rfl
    rw [h0] at h
    exact absurd h (by simp)
  | a :: s, [], h => by
    have h0 : eqP (a :: s) [] = false := rfl
    rw [h0] at h
    exact absurd h (by simp)
  | (a1, a2) :: s, (b1, b2) :: t, h => by
    have h0 : eqP ((a1, a2) :: s) ((b1, b2) :: t) = (Nat.beq a1 b1 && (Nat.beq a2 b2 && eqP s t)) := rfl
    rw [h0, Bool.and_eq_true, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2.1, eqP_eq s t h.2.2]

theorem isHole_mem : ∀ (hs : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ))) (Pi N S PN fu : ℕ) (F : List ℕ)
    (OQ : List (ℕ × ℕ)), isHole hs Pi N S PN fu F OQ = true → (Pi, N, S, PN, fu, F, OQ) ∈ hs
  | [], Pi, N, S, PN, fu, F, OQ, h => by
    have h0 : isHole [] Pi N S PN fu F OQ = false := rfl
    rw [h0] at h
    exact absurd h (by simp)
  | (a1, a2, a3, a4, a5, a6, a7) :: t, Pi, N, S, PN, fu, F, OQ, h => by
    have h0 : isHole ((a1, a2, a3, a4, a5, a6, a7) :: t) Pi N S PN fu F OQ =
        ((Nat.beq a1 Pi && (Nat.beq a2 N && (Nat.beq a3 S && (Nat.beq a4 PN && (Nat.beq a5 fu &&
          (eqL a6 F && eqP a7 OQ)))))) || isHole t Pi N S PN fu F OQ) := rfl
    rw [h0, Bool.or_eq_true] at h
    rcases h with h | h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
      rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3,
        Nat.eq_of_beq_eq_true h4, Nat.eq_of_beq_eq_true h5, eqL_eq _ _ h6, eqP_eq _ _ h7]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (isHole_mem t _ _ _ _ _ _ _ h)

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem isClosed_false {c : ℕ} : isClosed c = false ↔ c ≠ 547 ∧ c ≠ 547 := by
  unfold isClosed
  simp only [Bool.or_eq_false_iff, beq_false_iff]

theorem mem_opens_iff {X : List ℕ} {c : ℕ} :
    c ∈ opens X ↔ c ∈ X ∧ isClosed c = false ∧ ∀ x ∈ X, ¬ c ∣ x + 1 := by
  unfold opens
  rw [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun x hx hd => ?_⟩
    have h4 := h3 x hx
    rw [bne_iff_ne] at h4
    exact h4 (Nat.mod_eq_zero_of_dvd hd)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun x hx => ?_⟩
    rw [bne_iff_ne]
    exact fun h0 => h3 x hx (Nat.dvd_of_mod_eq_zero h0)

theorem succProd_cons (y : ℕ) (X : List ℕ) : succProd (y :: X) = (y + 1) * succProd X := by
  unfold succProd
  rw [List.map_cons, List.prod_cons]

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/-- The ledger: a set `T` of simple primes outside `X` contributes its `q + 1` next to those of `X`. -/
theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 7 ∣ 3 ^ a * s) :
    3 ^ 7 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

theorem ledgerGo_spec (S : ℕ) : ∀ (k r c : ℕ), ¬ 3 ^ 7 ∣ 3 ^ c * S → c ≤ r + k → c ≤ ledgerGo S k r
  | 0, r, c, _, hc => by
    have h0 : ledgerGo S 0 r = r := rfl
    rw [h0]
    omega
  | k + 1, r, c, h, hc => by
    rw [ledgerGo_succ]
    cases hb : Nat.beq (3 ^ (r + 1) * S % 3 ^ 7) 0
    · rw [cond_false]
      exact ledgerGo_spec S k (r + 1) c h (by omega)
    · rw [cond_true]
      by_contra hlt
      exact h (pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb)))

theorem ledger_spec {S c : ℕ} (h : ¬ 3 ^ 7 ∣ 3 ^ c * S) : c ≤ ledgerLeftA S := by
  refine ledgerGo_spec S 6 0 c h ?_
  by_contra hlt
  exact h (Dvd.dvd.mul_right (pow_dvd_pow 3 (by omega)) S)

-- Section 5. The candidates.

theorem pow_unique {N w a i : ℕ} (h1 : N < 2 ^ a * w) (h2 : 2 ^ a * w ≤ 2 * N)
    (h3 : N < 2 ^ i * w) (h4 : 2 ^ i * w < 2 * N) : 2 ^ a * w = 2 ^ i * w := by
  rcases Nat.lt_trichotomy a i with h | h | h
  · have h5 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt h))
    have e : 2 ^ (a + 1) * w = 2 * (2 ^ a * w) := by rw [pow_succ]; ring
    rw [Nat.succ_eq_add_one, e] at h5
    omega
  · rw [h]
  · have h5 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt h))
    have e : 2 ^ (i + 1) * w = 2 * (2 ^ i * w) := by rw [pow_succ]; ring
    rw [Nat.succ_eq_add_one, e] at h5
    omega

theorem stepP_inv {N c pc w pw k : ℕ} (hpw : ∃ a, pw = 2 ^ a) (h1 : N < pw * w) (h2 : pw * w ≤ 2 * N)
    (hk : pc = 2 ^ k) (hk1 : pc ≤ c) (hk2 : c < 2 * pc) (hcw : c * w ≤ N) :
    (∃ a', stepP N (c * w) pc pw = 2 ^ a') ∧ N < stepP N (c * w) pc pw * (c * w) ∧
      stepP N (c * w) pc pw * (c * w) ≤ 2 * N := by
  obtain ⟨a, rfl⟩ := hpw
  subst hk
  have hka : k < a := by
    by_contra hge
    have h3 : 2 ^ a ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge)
    have h4 : 2 ^ a * w ≤ c * w := Nat.mul_le_mul_right w (h3.trans hk1)
    omega
  obtain ⟨b, rfl⟩ : ∃ b, a = k + (b + 1) := ⟨a - k - 1, by omega⟩
  have hdiv : 2 ^ (k + (b + 1)) / 2 ^ k = 2 ^ (b + 1) := by
    rw [pow_add]
    exact Nat.mul_div_cancel_left _ (by positivity)
  have hlow : 2 ^ (k + (b + 1)) * w ≤ 2 ^ (b + 1) * (c * w) := by
    have e : 2 ^ (k + (b + 1)) * w = 2 ^ (b + 1) * (2 ^ k * w) := by rw [pow_add]; ring
    rw [e]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right w hk1)
  rw [stepP_eq, hdiv]
  cases hg : Nat.ble (2 ^ (b + 1) * (c * w)) (2 * N)
  · have hgt : 2 * N < 2 ^ (b + 1) * (c * w) := ble_false.mp hg
    have hhalf : 2 ^ (b + 1) / 2 = 2 ^ b := by
      rw [pow_succ]
      exact Nat.mul_div_cancel _ (by norm_num)
    rw [cond_false, hhalf]
    refine ⟨⟨b, rfl⟩, ?_, ?_⟩
    · have e : 2 ^ (b + 1) * (c * w) = 2 * (2 ^ b * (c * w)) := by rw [pow_succ]; ring
      rw [e] at hgt
      omega
    · have h5 : 2 ^ b * (c * w) ≤ 2 ^ b * (2 * 2 ^ k * w) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right w (Nat.le_of_lt hk2))
      have e : 2 ^ b * (2 * 2 ^ k * w) = 2 ^ (k + (b + 1)) * w := by rw [pow_add, pow_succ]; ring
      rw [e] at h5
      exact h5.trans h2
  · rw [cond_true]
    exact ⟨⟨b + 1, rfl⟩, lt_of_lt_of_le h1 hlow, Nat.le_of_ble_eq_true hg⟩

theorem acc_sub_gen (N : ℕ) : ∀ (t : List (ℕ × ℕ)) (w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ acc → v ∈ gen N t w pw acc
  | [], w, pw, acc, v, h => by
    rw [gen_nil]
    cases (Nat.blt N (pw * w) && Nat.blt (pw * w) (2 * N))
    · rw [cond_false]
      exact h
    · rw [cond_true]
      exact List.mem_cons_of_mem _ h
  | e :: t, w, pw, acc, v, h => by
    rw [gen_cons]
    cases Nat.ble (e.1 * w) N
    · rw [cond_false]
      exact acc_sub_gen N t w pw acc v h
    · rw [cond_true]
      exact acc_sub_gen N t _ _ _ v (acc_sub_gen N t w pw acc v h)

theorem gen_bounds (N : ℕ) : ∀ (t : List (ℕ × ℕ)) (w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ gen N t w pw acc → v ∈ acc ∨ (N ≤ v ∧ v + 1 < 2 * N)
  | [], w, pw, acc, v, h => by
    rw [gen_nil] at h
    cases hb : (Nat.blt N (pw * w) && Nat.blt (pw * w) (2 * N))
    · rw [hb, cond_false] at h
      exact Or.inl h
    · rw [hb, cond_true] at h
      rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at hb
      rcases List.mem_cons.mp h with rfl | h
      · right
        omega
      · exact Or.inl h
  | e :: t, w, pw, acc, v, h => by
    rw [gen_cons] at h
    cases hb : Nat.ble (e.1 * w) N
    · rw [hb, cond_false] at h
      exact gen_bounds N t w pw acc v h
    · rw [hb, cond_true] at h
      rcases gen_bounds N t _ _ _ v h with h | h
      · exact gen_bounds N t w pw acc v h
      · exact Or.inr h

theorem mem_gen (N : ℕ) : ∀ (t : List (ℕ × ℕ)),
    (∀ e ∈ t, e.1.Prime ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2) →
    ∀ (w pw : ℕ) (acc : List ℕ), (∃ a, pw = 2 ^ a) → N < pw * w → pw * w ≤ 2 * N →
    ∀ d : ℕ, d ∣ (t.map Prod.fst).prod → d * w ≤ N →
    ∀ (T i : ℕ), T = 2 ^ i * (d * w) → N < T → T < 2 * N → T - 1 ∈ gen N t w pw acc
  | [], _, w, pw, acc, ⟨a, ha⟩, h1, h2, d, hd, _, T, i, hT, hNT, hT2 => by
    rw [List.map_nil, List.prod_nil, Nat.dvd_one] at hd
    subst hd
    rw [one_mul] at hT
    have hEq : pw * w = T := by
      rw [ha, hT]
      rw [ha] at h1 h2
      rw [hT] at hNT hT2
      exact pow_unique h1 h2 hNT hT2
    have hg : (Nat.blt N T && Nat.blt T (2 * N)) = true := by
      rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq]
      exact ⟨hNT, hT2⟩
    rw [gen_nil, hEq, hg, cond_true]
    exact List.mem_cons_self
  | e :: t, hl, w, pw, acc, hpw, h1, h2, d, hd, hle, T, i, hT, hNT, hT2 => by
    have he := hl e List.mem_cons_self
    have ht : ∀ x ∈ t, x.1.Prime ∧ ∃ k, x.2 = 2 ^ k ∧ x.2 ≤ x.1 ∧ x.1 < 2 * x.2 :=
      fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.map_cons, List.prod_cons] at hd
    rw [gen_cons]
    by_cases hcd : e.1 ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd' : d' ∣ (t.map Prod.fst).prod := Nat.dvd_of_mul_dvd_mul_left he.1.pos hd
      have hd'0 : 0 < d' := by
        rcases Nat.eq_zero_or_pos d' with h0 | h0
        · rw [h0, mul_zero, zero_mul, mul_zero] at hT
          omega
        · exact h0
      have hcw : e.1 * w ≤ N := (Nat.mul_le_mul_right w (Nat.le_mul_of_pos_right e.1 hd'0)).trans hle
      have hg : Nat.ble (e.1 * w) N = true := Nat.ble_eq_true_of_le hcw
      obtain ⟨k, hk, hk1, hk2⟩ := he.2
      obtain ⟨hpw', h1', h2'⟩ := stepP_inv hpw h1 h2 hk hk1 hk2 hcw
      rw [hg, cond_true]
      refine mem_gen N t ht (e.1 * w) (stepP N (e.1 * w) e.2 pw) _ hpw' h1' h2' d' hd' ?_ T i ?_ hNT hT2
      · have e2 : d' * (e.1 * w) = e.1 * d' * w := by ring
        rw [e2]
        exact hle
      · rw [hT]
        ring
    · have hcop : Nat.Coprime d e.1 := ((Nat.Prime.coprime_iff_not_dvd he.1).mpr hcd).symm
      rw [mul_comm] at hd
      have hd' : d ∣ (t.map Prod.fst).prod := Nat.Coprime.dvd_of_dvd_mul_right hcop hd
      have ih := mem_gen N t ht w pw acc hpw h1 h2 d hd' hle T i hT hNT hT2
      cases hg : Nat.ble (e.1 * w) N
      · rw [cond_false]
        exact ih
      · rw [cond_true]
        exact acc_sub_gen N t _ _ _ _ ih

theorem acc_sub_genZ (N : ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ) : ∀ (k w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ acc → v ∈ genZ N OQ S k w pw acc
  | 0, _, _, _, _, h => h
  | k + 1, w, pw, acc, v, h => by
    rw [genZ_succ]
    cases (Nat.ble w N && !(Nat.beq (w * S % 3 ^ 7) 0))
    · rw [cond_false]
      exact h
    · rw [cond_true]
      exact acc_sub_genZ N OQ S k _ _ _ v (acc_sub_gen N OQ w pw acc v h)

theorem genZ_bounds (N : ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ) : ∀ (k w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ genZ N OQ S k w pw acc → v ∈ acc ∨ (N ≤ v ∧ v + 1 < 2 * N)
  | 0, _, _, _, _, h => Or.inl h
  | k + 1, w, pw, acc, v, h => by
    rw [genZ_succ] at h
    cases hb : (Nat.ble w N && !(Nat.beq (w * S % 3 ^ 7) 0))
    · rw [hb, cond_false] at h
      exact Or.inl h
    · rw [hb, cond_true] at h
      rcases genZ_bounds N OQ S k _ _ _ v h with h | h
      · exact gen_bounds N OQ w pw acc v h
      · exact Or.inr h

theorem mem_genZ (N : ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ)
    (hOQ : ∀ e ∈ OQ, e.1.Prime ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2) :
    ∀ (k w pw : ℕ) (acc : List ℕ), (∃ a, pw = 2 ^ a) → N < pw * w → pw * w ≤ 2 * N →
    ∀ (j d : ℕ), j < k → d ∣ (OQ.map Prod.fst).prod → 3 ^ j * w * d ≤ N →
    ¬ 3 ^ 7 ∣ 3 ^ j * w * S →
    ∀ (T i : ℕ), T = 2 ^ i * (3 ^ j * w * d) → N < T → T < 2 * N → T - 1 ∈ genZ N OQ S k w pw acc
  | 0, _, _, _, _, _, _, _, _, hj, _, _, _, _, _, _, _, _ => absurd hj (Nat.not_lt_zero _)
  | k + 1, w, pw, acc, hpw, h1, h2, j, d, hj, hd, hle, hled, T, i, hT, hNT, hT2 => by
    have hd0 : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · rw [h0, mul_zero, mul_zero] at hT
        omega
      · exact h0
    have hw0 : 0 < w := by
      rcases Nat.eq_zero_or_pos w with h0 | h0
      · rw [h0, mul_zero, zero_mul, mul_zero] at hT
        omega
      · exact h0
    have hzj : 0 < 3 ^ j := by positivity
    have hwN : w ≤ N := by
      have h3 : w ≤ 3 ^ j * w := Nat.le_mul_of_pos_left w hzj
      exact (h3.trans (Nat.le_mul_of_pos_right _ hd0)).trans hle
    have hguard : (Nat.ble w N && !(Nat.beq (w * S % 3 ^ 7) 0)) = true := by
      rw [Bool.and_eq_true, Bool.not_eq_true', beq_false_iff]
      refine ⟨Nat.ble_eq_true_of_le hwN, fun h0 => hled ?_⟩
      have e : 3 ^ j * w * S = 3 ^ j * (w * S) := by ring
      rw [e]
      exact Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero h0) _
    rw [genZ_succ, hguard, cond_true]
    rcases j with _ | j
    · apply acc_sub_genZ
      rw [pow_zero, one_mul] at hT hle
      refine mem_gen N OQ hOQ w pw acc hpw h1 h2 d hd ?_ T i ?_ hNT hT2
      · rw [mul_comm]
        exact hle
      · rw [hT, mul_comm d w]
    · have hZw : 3 * w ≤ N := by
        have h3 : 3 * w ≤ 3 ^ (j + 1) * w :=
          Nat.mul_le_mul_right w (Nat.le_self_pow (by omega) 3)
        exact (h3.trans (Nat.le_mul_of_pos_right _ hd0)).trans hle
      obtain ⟨hpw', h1', h2'⟩ := stepP_inv (c := 3) (pc := 2) (k := 1) hpw h1 h2 (by norm_num)
        (by norm_num) (by norm_num) hZw
      have e : 3 ^ j * (3 * w) = 3 ^ (j + 1) * w := by rw [pow_succ]; ring
      refine mem_genZ N OQ S hOQ k (3 * w) (stepP N (3 * w) 2 pw) _ hpw' h1' h2' j d (by omega) hd ?_ ?_
        T i ?_ hNT hT2
      · rw [e]
        exact hle
      · rw [e]
        exact hled
      · rw [e]
        exact hT

/-- A simple prime of the window `[N, 2 * N - 1)` outside `X` is one of the candidates. -/
theorem cand_mem {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (b : Base P X N PN fu F OQ S Pi) (hcl : ∀ p ∈ P, p < N → p ∈ X)
    {p : ℕ} (hp : p ∈ P) (hpN : ¬ p < N) (hpN' : p + 1 < 2 * N) (hpX : p ∉ X) :
    p ∈ genZ N OQ S 7 1 (2 * PN) [] := by
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr ⟨fun e => C.hc547 p hp (e ▸ hcp), fun e => C.hc5 p hp (e ▸ hcp)⟩, fun x hx hcx => ?_⟩
    exact hpX ((C.s3 c hc hc2 hcz p hp x (b.xP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (OQ.map Prod.fst).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => by
      obtain ⟨e, he, hec⟩ := b.op c (hopen c hc hcd)
      exact hec ▸ List.dvd_prod (List.mem_map.mpr ⟨e, he, rfl⟩))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 7 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 7 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hpw : p + 1 = 2 ^ i * (3 ^ j * 1 * d) := by rw [hiu, hjd]; ring
  have hwN : 3 ^ j * 1 * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ j * 1 * d) ≤ 2 ^ i * (3 ^ j * 1 * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hled : ¬ 3 ^ 7 ∣ 3 ^ j * 1 * S := fun h2 => by
    rw [mul_one, b.hS] at h2
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd b.xP b.nd (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  obtain ⟨kp, hkp⟩ := b.pn
  have hmem := mem_genZ N OQ S
    (fun e he => ⟨(C.hP _ (b.xP _ (b.oq e he).1)).1, (b.oq e he).2⟩) 7 1 (2 * PN) []
    ⟨kp + 1, by rw [hkp, pow_succ]; ring⟩ (by have := b.pn2; omega) (by have := b.pn1; omega)
    j d hjL hdD hwN hled (p + 1) i hpw (by omega) hpN'
  rwa [Nat.add_sub_cancel] at hmem

theorem bad_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {p : ℕ} (hp : p ∈ P) : isBad p = false := by
  unfold isBad
  simp only [beq_false_iff]
  exact fun e => C.hz (e ▸ hp)

/-- A simple prime of the window that the scan skips is one of the listed members. -/
theorem live_of_mem {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {N fu : ℕ} {F : List ℕ} (hfu : 2 * N ≤ 256 ^ fu)
    {p : ℕ} (hp : p ∈ P) (hpb : p + 1 < 2 * N) (hd : dead fu F p = true) : p ∈ F := by
  rw [dead_eq, Bool.or_eq_true, Bool.or_eq_true] at hd
  rcases hd with hd | hd | hd
  · rw [not_comp (C.hP p hp).1 (by omega)] at hd
    exact absurd hd (by simp)
  · rw [bad_false C hp] at hd
    exact absurd hd (by simp)
  · exact (memB_iff p F).mp hd

-- Section 6. The two contradictions.

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (b : Base P X N PN fu F OQ S Pi) (hchk : upOkA Pi S = true) : False := by
  have hXP := b.xP
  have hXn := b.nd
  rw [upOkA_eq, b.hS, b.hPi, Nat.ble_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 2187 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 2188 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 2187 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 2187 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (2188 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (2188 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 2188 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 2188 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 2187 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

theorem final_ineq {S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 256 + 1) * 2188 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 256 * 2187 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 256) * (2188 / 2187) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) < 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have e : (1 + 1 / (2 : ℚ) ^ 256) * (2188 / 2187) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 256 + 1) * 2188 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 256 * 2187 * Pi * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (b : Base P X N PN fu F OQ S Pi) (hcl : ∀ p ∈ P, p < N → p ∈ X)
    (hchk : lowOkA OQ S Pi N = true) : False := by
  have hXP := b.xP
  have hXn := b.nd
  rw [lowOkA_eq, b.hS, b.hPi, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ OQ.map Prod.fst := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    have hop : g q ∈ opens X := mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr ⟨fun e => C.hc547 q hqP (e ▸ (hg q).1), fun e => C.hc5 q hqP (e ▸ (hg q).1)⟩,
      fun x hx hcx => hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)⟩
    obtain ⟨e, he, hec⟩ := b.op _ hop
    exact List.mem_map.mpr ⟨e, he, hec⟩
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ OQ.length := by
    have hlen : (OQ.map Prod.fst).toFinset.card ≤ OQ.length :=
      (List.toFinset_card_le _).trans (le_of_eq (List.length_map _))
    refine (Finset.card_le_card_of_injOn g (t := (OQ.map Prod.fst).toFinset) ?_ ?_).trans hlen
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 3 ^ 7 ∣
      3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤
      ledgerLeftA (succProd X) := ledger_spec hledB
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (OQ.length + ledgerLeftA (succProd X)) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    have : (5 : ℚ) ≤ N := by exact_mod_cast hN5
    exact div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (OQ.length + ledgerLeftA (succProd X)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq hN5 hPipos hnum
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 256 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 256) * (2188 / 2187) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (OQ.length + ledgerLeftA (succProd X)) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) ≤ (1 + 1 / (2 : ℚ) ^ 256) * (2188 / 2187) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (OQ.length + ledgerLeftA (succProd X)) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 256) * (2188 / 2187) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (OQ.length + ledgerLeftA (succProd X)) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith

-- Section 7. The search is sound.

theorem win_cl {P : Finset ℕ} {X : List ℕ} {N PN fu : ℕ} {F : List ℕ} {OQ : List (ℕ × ℕ)} {S Pi : ℕ}
    {l : List ℕ} (hN : 1 ≤ N) (w : Win P X N PN fu F OQ S Pi l) : ∀ p ∈ P, p < N → p ∈ X := fun p hp hpN => by
  rcases w.cov p hp (by omega) with h | h
  · exact h
  · have := (w.lb p h).1
    omega

/-- The start of a window: the candidates are those of `genZ`. -/
theorem win_of_inv {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (hN : 1 ≤ N) (i : Inv P X N PN fu F OQ S Pi) :
    Win P X N PN fu F OQ S Pi (genZ N OQ S 7 1 (2 * PN) []) := by
  have hbnd : ∀ v ∈ genZ N OQ S 7 1 (2 * PN) [], N ≤ v ∧ v + 1 < 2 * N := fun v hv => by
    rcases genZ_bounds N OQ S _ _ _ _ v hv with h | h
    · exact absurd h List.not_mem_nil
    · exact h
  refine ⟨i.base, fun p hp hp2 => ?_, fun x hx => ?_, fun v hv hvX => i.fge v hvX (hbnd v hv).1, hbnd⟩
  · by_cases hpN : p < N
    · exact Or.inl (i.cl p hp hpN)
    · by_cases hpX : p ∈ X
      · exact Or.inl hpX
      · exact Or.inr (cand_mem C i.base i.cl hp hpN hp2 hpX)
  · by_cases hxN : N ≤ x
    · exact Or.inl (i.fge x hx hxN)
    · right
      omega

/-- When no candidate of the window is left, the next window starts. -/
theorem adv_inv {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} {l : List ℕ} (hN : 1 ≤ N) (w : Win P X N PN fu F OQ S Pi l)
    (hall : ∀ v ∈ l, dead fu F v = true) :
    Inv P X (advN N) (advP PN (advN N)) (advFu fu (advN N)) (keepGe (advN N) F) OQ S Pi := by
  have b := w.base
  obtain ⟨kp, hkp⟩ := b.pn
  have hp1 := b.pn1
  have hp2 := b.pn2
  have hf := b.hfu
  rw [advN_eq]
  refine ⟨⟨b.xP, b.nd, b.hS, b.hPi, b.oq, b.op, fun x hx => b.fX x ((mem_keepGe _ F x).mp hx).1, ?_, ?_, ?_, ?_⟩,
    fun p hp hpN => ?_, fun x hx hxN => ?_⟩
  · rw [advP_eq]
    cases Nat.ble (2 * PN) (2 * N - 1)
    · rw [cond_false]
      exact ⟨kp, hkp⟩
    · rw [cond_true]
      exact ⟨kp + 1, by rw [hkp, pow_succ]; ring⟩
  · rw [advP_eq]
    cases hb : Nat.ble (2 * PN) (2 * N - 1)
    · rw [cond_false]
      omega
    · rw [cond_true]
      exact Nat.le_of_ble_eq_true hb
  · rw [advP_eq]
    cases hb : Nat.ble (2 * PN) (2 * N - 1)
    · rw [cond_false]
      exact ble_false.mp hb
    · rw [cond_true]
      omega
  · rw [advFu_eq]
    cases hb : Nat.ble (2 * (2 * N - 1)) (256 ^ fu)
    · rw [cond_false, pow_succ]
      omega
    · rw [cond_true]
      exact Nat.le_of_ble_eq_true hb
  · rcases w.cov p hp (by omega) with h | h
    · exact h
    · exact b.fX p (live_of_mem C hf hp (by omega) (hall p h))
  · rcases w.xb x hx with h | h
    · exact (mem_keepGe _ F x).mpr ⟨h, hxN⟩
    · omega

/-- The candidate `y` is a simple prime: it joins the members. -/
theorem incl_win {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} {pre r : List ℕ} {y : ℕ} (w : Win P X N PN fu F OQ S Pi (pre ++ y :: r))
    (hpre : ∀ v ∈ pre, dead fu F v = true) (hy : dead fu F y = false) (hyP : y ∈ P) :
    Win P (y :: X) N PN fu F (consO y PN (keepO (y + 1) OQ)) ((y + 1) * S) (y * Pi)
      (keepR y (Nat.gcd (y + 1) Pi) ((y + 1) * S) r) := by
  have b := w.base
  have hyl : y ∈ pre ++ y :: r := List.mem_append.mpr (Or.inr List.mem_cons_self)
  have hrl : ∀ v ∈ r, v ∈ pre ++ y :: r := fun v hv => List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hv))
  obtain ⟨hyN, hy2⟩ := w.lb y hyl
  have hyX : y ∉ X := fun hm => by
    have hF := w.lX y hyl hm
    rw [dead_eq, (memB_iff y F).mpr hF, Bool.or_true, Bool.or_true] at hy
    exact absurd hy (by simp)
  have hyp := (C.hP y hyP).1
  obtain ⟨kp, hkp⟩ := b.pn
  have hp1 := b.pn1
  have hp2 := b.pn2
  have hXP' : ∀ x ∈ y :: X, x ∈ P := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hyP
    · exact b.xP x hx
  have hnd' : (y :: X).Nodup := List.nodup_cons.mpr ⟨hyX, b.nd⟩
  have hS' : (y + 1) * S = succProd (y :: X) := by rw [succProd_cons, b.hS]
  refine ⟨⟨hXP', hnd', hS', by rw [List.prod_cons, b.hPi], fun e he => ?_, fun c hc => ?_,
    fun x hx => List.mem_cons_of_mem _ (b.fX x hx), b.pn, b.pn1, b.pn2, b.hfu⟩, fun p hp hpb => ?_,
    fun x hx => ?_, fun v hv hvX => ?_, fun v hv => w.lb v (hrl v ((mem_keepR _ _ _ r v).mp hv).1)⟩
  · rw [consO_eq] at he
    cases hcl : isClosed y
    · rw [hcl, cond_false] at he
      rcases List.mem_cons.mp he with rfl | he
      · refine ⟨List.mem_cons_self, ?_⟩
        cases hb : Nat.ble (2 * PN) y
        · rw [cond_false]
          exact ⟨kp, hkp, by omega, by have := ble_false.mp hb; omega⟩
        · rw [cond_true]
          have := Nat.le_of_ble_eq_true hb
          exact ⟨kp + 1, by rw [hkp, pow_succ]; ring, this, by omega⟩
      · have h1 := ((mem_keepO _ OQ e).mp he).1
        exact ⟨List.mem_cons_of_mem _ (b.oq e h1).1, (b.oq e h1).2⟩
    · rw [hcl, cond_true] at he
      have h1 := ((mem_keepO _ OQ e).mp he).1
      exact ⟨List.mem_cons_of_mem _ (b.oq e h1).1, (b.oq e h1).2⟩
  · obtain ⟨hcm, hcc, hcd⟩ := mem_opens_iff.mp hc
    rw [consO_eq]
    rcases List.mem_cons.mp hcm with rfl | hcX
    · rw [hcc, cond_false]
      exact ⟨_, List.mem_cons_self, rfl⟩
    · have hop : c ∈ opens X :=
        mem_opens_iff.mpr ⟨hcX, hcc, fun x hx => hcd x (List.mem_cons_of_mem _ hx)⟩
      obtain ⟨e, he, hec⟩ := b.op c hop
      have hk : e ∈ keepO (y + 1) OQ :=
        (mem_keepO _ OQ e).mpr ⟨he, by rw [hec]; exact hcd y List.mem_cons_self⟩
      cases isClosed y
      · rw [cond_false]
        exact ⟨e, List.mem_cons_of_mem _ hk, hec⟩
      · rw [cond_true]
        exact ⟨e, hk, hec⟩
  · rcases w.cov p hp hpb with h | h
    · exact Or.inl (List.mem_cons_of_mem _ h)
    · rcases List.mem_append.mp h with h | h
      · exact Or.inl (List.mem_cons_of_mem _ (b.fX p (live_of_mem C b.hfu hp hpb (hpre p h))))
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inl List.mem_cons_self
        · by_cases hpy : p = y
          · exact Or.inl (hpy ▸ List.mem_cons_self)
          · by_cases hpX : p ∈ X
            · exact Or.inl (List.mem_cons_of_mem _ hpX)
            · right
              refine (mem_keepR _ _ _ r p).mpr ⟨h, hpy, ?_, fun hd => ?_⟩
              · by_contra hg
                obtain ⟨c, hc, hcg⟩ := Nat.exists_prime_and_dvd hg
                have hcp : c ∣ p + 1 := hcg.trans (Nat.gcd_dvd_left _ _)
                have hcy : c ∣ y + 1 := (hcg.trans (Nat.gcd_dvd_right _ _)).trans (Nat.gcd_dvd_left _ _)
                have hcPi : c ∣ X.prod := by
                  rw [← b.hPi]
                  exact (hcg.trans (Nat.gcd_dvd_right _ _)).trans (Nat.gcd_dvd_right _ _)
                obtain ⟨x, hx, hcx⟩ := (Prime.dvd_prod_iff (Nat.Prime.prime hc)).mp hcPi
                have hxP := b.xP x hx
                have hcx' : c = x := (Nat.prime_dvd_prime_iff_eq hc (C.hP x hxP).1).mp hcx
                have hcP : c ∈ P := hcx' ▸ hxP
                exact hpy (C.s3 c hc (C.hP c hcP).2 (fun hz => C.hz (hz ▸ hcP)) p hp y hyP hcp hcy)
              · have h4 := prod_mul_dvd hXP' hnd' (T := {p}) (Finset.singleton_subset_iff.mpr hp)
                  (fun q hq => by
                    rw [Finset.mem_singleton.mp hq]
                    exact fun hm => (List.mem_cons.mp hm).elim hpy hpX)
                rw [Finset.prod_singleton, ← hS'] at h4
                exact C.led (hd.trans h4)
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inr hy2
    · exact w.xb x hx
  · obtain ⟨hvr, hvy, -, -⟩ := (mem_keepR _ _ _ r v).mp hv
    rcases List.mem_cons.mp hvX with h | h
    · exact absurd h hvy
    · exact w.lX v (hrl v hvr) h

/-- The candidate `y` is not a simple prime: it is dropped. -/
theorem excl_win {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} {pre r : List ℕ} {y : ℕ} (w : Win P X N PN fu F OQ S Pi (pre ++ y :: r))
    (hpre : ∀ v ∈ pre, dead fu F v = true) (hyP : y ∉ P) : Win P X N PN fu F OQ S Pi r := by
  have b := w.base
  have hrl : ∀ v ∈ r, v ∈ pre ++ y :: r := fun v hv => List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hv))
  refine ⟨b, fun p hp hpb => ?_, w.xb, fun v hv hvX => w.lX v (hrl v hv) hvX, fun v hv => w.lb v (hrl v hv)⟩
  rcases w.cov p hp hpb with h | h
  · exact Or.inl h
  · rcases List.mem_append.mp h with h | h
    · exact Or.inl (b.fX p (live_of_mem C b.hfu hp hpb (hpre p h)))
    · rcases List.mem_cons.mp h with rfl | h
      · exact absurd hp hyP
      · exact Or.inr h

theorem sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) (holes : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ)))
    (hh : ∀ Pi N S PN fu F OQ, (Pi, N, S, PN, fu, F, OQ) ∈ holes → ∀ X, Inv P X N PN fu F OQ S Pi → False) :
    ∀ (f N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) (l X : List ℕ), 1 ≤ N →
      Win P X N PN fu F OQ S Pi l → search holes f N PN fu F OQ S Pi l = true → False
  | 0, _, _, _, _, _, _, _, _, _, _, _, h => by simp [search] at h
  | f + 1, N, PN, fu, F, OQ, S, Pi, l, X, hN, w, h => by
    unfold search at h
    rw [Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with h | h | h
    · exact up_kill C w.base h
    · exact low_kill C w.base (win_cl hN w) h
    · split at h
      · rename_i hnone
        have hi := adv_inv C hN w (firstLive_none fu F l hnone)
        have hN' : 1 ≤ advN N := by
          rw [advN_eq]
          omega
        rw [Bool.or_eq_true] at h
        rcases h with h | h
        · exact hh _ _ _ _ _ _ _ (isHole_mem _ _ _ _ _ _ _ _ h) X hi
        · exact sound C holes hh f _ _ _ _ _ _ _ _ X hN' (win_of_inv C hN' hi) h
      · rename_i y r hsome
        obtain ⟨pre, hl, hpre, hy⟩ := firstLive_some fu F l y r hsome
        subst hl
        rw [Bool.and_eq_true] at h
        by_cases hyP : y ∈ P
        · exact sound C holes hh f _ _ _ _ _ _ _ _ (y :: X) hN (incl_win C w hpre hy hyP) h.1
        · exact sound C holes hh f _ _ _ _ _ _ _ _ X hN (excl_win C w hpre hyP) h.2

/-- One evaluation of the search, started at the beginning of a window. -/
theorem chunk_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (holes : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ)))
    (hh : ∀ Pi N S PN fu F OQ, (Pi, N, S, PN, fu, F, OQ) ∈ holes → ∀ X, Inv P X N PN fu F OQ S Pi → False)
    (f N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) (hN : 1 ≤ N)
    (h : search holes f N PN fu F OQ S Pi (genZ N OQ S 7 1 (2 * PN) []) = true) :
    ∀ X, Inv P X N PN fu F OQ S Pi → False :=
  fun X i => sound C holes hh f N PN fu F OQ S Pi _ X hN (win_of_inv C hN i) h

/-- The open members of a list with their powers of two, for the root of the search. -/
def mkOQ (X : List ℕ) : List (ℕ × ℕ) := (opens X).map (fun c => (c, 2 ^ Nat.log2 c))

/-- The root: the state made from a list of simple primes that contains all those below `N`. -/
theorem inv_root {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X : List ℕ} {N fu : ℕ} (hXP : ∀ x ∈ X, x ∈ P)
    (hn : X.Nodup) (hcl : ∀ p ∈ P, p < N → p ∈ X) (hN : 1 ≤ N) (hfu : 2 * N ≤ 256 ^ fu) :
    Inv P X N (2 ^ Nat.log2 N) fu (keepGe N X) (mkOQ X) (succProd X) X.prod := by
  have hN0 : N ≠ 0 := by omega
  refine ⟨⟨hXP, hn, rfl, rfl, fun e he => ?_, fun c hc => ⟨(c, 2 ^ Nat.log2 c), ?_, rfl⟩,
    fun x hx => ((mem_keepGe N X x).mp hx).1, ⟨_, rfl⟩, Nat.log2_self_le hN0, ?_, hfu⟩, hcl,
    fun x hx hxN => (mem_keepGe N X x).mpr ⟨hx, hxN⟩⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
    have hcX := (mem_opens_iff.mp hc).1
    have hc0 : c ≠ 0 := (C.hP c (hXP c hcX)).1.ne_zero
    refine ⟨hcX, Nat.log2 c, rfl, Nat.log2_self_le hc0, ?_⟩
    have h1 : c < 2 ^ (Nat.log2 c + 1) := Nat.lt_log2_self
    rw [pow_succ] at h1
    omega
  · exact List.mem_map.mpr ⟨c, hc, rfl⟩
  · have h1 : N < 2 ^ (Nat.log2 N + 1) := Nat.lt_log2_self
    rw [pow_succ] at h1
    omega

def x0 : List ℕ := [5,7,11,17,23,137,547]

set_option maxHeartbeats 0 in
theorem root_false {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : ∀ X, Inv P X 13 (2 ^ Nat.log2 13) 1 (keepGe 13 x0) (mkOQ x0) (succProd x0) x0.prod → False := by
  have d0 : ∀ X, Inv P X 98305 65536 3 [] [(8191, 4096), (541, 512), (103, 64), (73, 64), (11, 8)] 1860932824326928069935759360 930909847517905230499488965 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d1 : ∀ X, Inv P X 97 64 1 [137, 547] [(73, 64), (13, 8), (11, 8), (17, 16)] 14816281570836480 7526046855982655 → False := by
    refine chunk_sound C [(930909847517905230499488965,98305,1860932824326928069935759360,65536,3,[],[(8191, 4096), (541, 512), (103, 64), (73, 64), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d0
  have d2 : ∀ X, Inv P X 3073 2048 2 [] [(1663, 1024), (31, 16), (43, 32), (19, 16), (17, 16)] 12344681325637140480 6176816965330756745 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d3 : ∀ X, Inv P X 97 64 1 [137, 547] [(67, 64), (43, 32), (13, 8), (19, 16)] 15764692197703680 8027597553530555 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d4 : ∀ X, Inv P X 12289 8192 2 [] [(8191, 4096), (4831, 4096), (1951, 1024), (13, 8), (11, 8), (17, 16)] 122773841501548221803381391360 61424558360214751370039075705 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d5 : ∀ X, Inv P X 1537 1024 2 [] [(151, 128), (61, 32), (13, 8), (11, 8), (17, 16)] 1588946088461598720 795629376269582855 → False := by
    refine chunk_sound C [(61424558360214751370039075705,12289,122773841501548221803381391360,8192,2,[],[(8191, 4096), (4831, 4096), (1951, 1024), (13, 8), (11, 8), (17, 16)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d4
  have d6 : ∀ X, Inv P X 25165825 16777216 4 [] [(131071, 65536), (16381, 8192), (4327, 4096), (607, 512), (61, 32), (13, 8), (11, 8)] 71333147584414286850975652441812872724480 35682884471958156877216392553469449008095 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d7 : ∀ X, Inv P X 3145729 2097152 3 [] [(1048573, 524288), (131071, 65536), (155383, 131072), (8191, 4096), (4327, 4096), (61, 32), (13, 8), (11, 8)] 7225009712467717684710218640420273976239404750075729018880 3614157843868201964207919046363004349906976924712689829705 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d8 : ∀ X, Inv P X 3145729 2097152 3 [] [(1048447, 524288), (524287, 262144), (131071, 65536), (155383, 131072), (4327, 4096), (61, 32), (13, 8), (11, 8)] 7224141532230775959635714134730934974394035548666472693760 3613723554707287661200412465705442369436291260393168156995 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d9 : ∀ X, Inv P X 98305 65536 3 [] [(19423, 16384), (8191, 4096), (4327, 4096), (61, 32), (13, 8), (11, 8)] 645287435925223999523316562793594880 322796814938006663574629542465667435 → False := by
    refine chunk_sound C [(3614157843868201964207919046363004349906976924712689829705,3145729,7225009712467717684710218640420273976239404750075729018880,2097152,3,[],[(1048573, 524288), (131071, 65536), (155383, 131072), (8191, 4096), (4327, 4096), (61, 32), (13, 8), (11, 8)]), (3613723554707287661200412465705442369436291260393168156995,3145729,7224141532230775959635714134730934974394035548666472693760,2097152,3,[],[(1048447, 524288), (524287, 262144), (131071, 65536), (155383, 131072), (4327, 4096), (61, 32), (13, 8), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d7
    · exact d8
  have d10 : ∀ X, Inv P X 6145 4096 2 [] [(607, 512), (541, 512), (61, 32), (13, 8), (11, 8)] 936995152581450918789120 468909584238051032161085 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d11 : ∀ X, Inv P X 196609 131072 3 [] [(131071, 65536), (34687, 32768), (19423, 16384), (8191, 4096), (487, 256), (13, 8), (11, 8)] 610345405148634210897949463615811448995840 305314475146303694111518232448186230032295 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d12 : ∀ X, Inv P X 24577 16384 2 [] [(19423, 16384), (8191, 4096), (487, 256), (271, 256), (13, 8), (11, 8)] 134241406140871639818711796285440 67154333288255041811077751991335 → False := by
    refine chunk_sound C [(305314475146303694111518232448186230032295,196609,610345405148634210897949463615811448995840,131072,3,[],[(131071, 65536), (34687, 32768), (19423, 16384), (8191, 4096), (487, 256), (13, 8), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d11
  have d13 : ∀ X, Inv P X 12289 8192 2 [] [(8191, 4096), (607, 512), (487, 256), (271, 256), (13, 8), (11, 8)] 6911110283199734339925442560 3457464515690420728573225145 → False := by
    refine chunk_sound C [(67154333288255041811077751991335,24577,134241406140871639818711796285440,16384,2,[],[(19423, 16384), (8191, 4096), (487, 256), (271, 256), (13, 8), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d12
  have d14 : ∀ X, Inv P X 49153 32768 3 [] [(19423, 16384), (8191, 4096), (9133, 8192), (271, 256), (61, 32)] 6565227831761212287467225145923673784320 3284170215022219058154491886738944324105 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d15 : ∀ X, Inv P X 385 256 2 [547] [(271, 256), (61, 32), (13, 8), (19, 16), (11, 8)] 2843377210931281920 1427917622311635455 → False := by
    refine chunk_sound C [(35682884471958156877216392553469449008095,25165825,71333147584414286850975652441812872724480,16777216,4,[],[(131071, 65536), (16381, 8192), (4327, 4096), (607, 512), (61, 32), (13, 8), (11, 8)]), (322796814938006663574629542465667435,98305,645287435925223999523316562793594880,65536,3,[],[(19423, 16384), (8191, 4096), (4327, 4096), (61, 32), (13, 8), (11, 8)]), (468909584238051032161085,6145,936995152581450918789120,4096,2,[],[(607, 512), (541, 512), (61, 32), (13, 8), (11, 8)]), (3457464515690420728573225145,12289,6911110283199734339925442560,8192,2,[],[(8191, 4096), (607, 512), (487, 256), (271, 256), (13, 8), (11, 8)]), (3284170215022219058154491886738944324105,49153,6565227831761212287467225145923673784320,32768,3,[],[(19423, 16384), (8191, 4096), (9133, 8192), (271, 256), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d6
    · exact d9
    · exact d10
    · exact d13
    · exact d14
  have d16 : ∀ X, Inv P X 196609 131072 3 [] [(131071, 65536), (154591, 131072), (73063, 65536), (8191, 4096), (67, 64), (31, 16)] 2437399808742671664216487517403113106814170908590080 1219266491170281659761497318071184392224085789580455 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d17 : ∀ X, Inv P X 49153 32768 3 [] [(8191, 4096), (9133, 8192), (4831, 4096), (67, 64), (31, 16)] 1646365989856152440956899009264353280 823588584561284617352543607020865185 → False := by
    refine chunk_sound C [(1219266491170281659761497318071184392224085789580455,196609,2437399808742671664216487517403113106814170908590080,131072,3,[],[(131071, 65536), (154591, 131072), (73063, 65536), (8191, 4096), (67, 64), (31, 16)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d16
  have d18 : ∀ X, Inv P X 6145 4096 2 [] [(3967, 2048), (4831, 4096), (571, 512), (67, 64)] 19112654245022011219519733760 9562933234813359174349971395 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d19 : ∀ X, Inv P X 3073 2048 2 [] [(571, 512), (151, 128), (67, 64), (31, 16)] 996833017045199093760 498990049966318545635 → False := by
    refine chunk_sound C [(823588584561284617352543607020865185,49153,1646365989856152440956899009264353280,32768,3,[],[(8191, 4096), (9133, 8192), (4831, 4096), (67, 64), (31, 16)]), (9562933234813359174349971395,6145,19112654245022011219519733760,4096,2,[],[(3967, 2048), (4831, 4096), (571, 512), (67, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d17
    · exact d18
  have d20 : ∀ X, Inv P X 385 256 2 [547] [(151, 128), (67, 64), (31, 16), (13, 8), (11, 8)] 1742715064764334080 873888003443640185 → False := by
    refine chunk_sound C [(498990049966318545635,3073,996833017045199093760,2048,2,[],[(571, 512), (151, 128), (67, 64), (31, 16)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d19
  have d21 : ∀ X, Inv P X 12582913 8388608 4 [] [(4194271, 2097152), (2029567, 1048576), (16381, 8192), (127, 64), (67, 64), (13, 8), (19, 16), (11, 8)] 217987418739858845096693006576466827481836421120 109043563393783463452409944760734604309791484915 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d22 : ∀ X, Inv P X 1572865 1048576 3 [] [(131071, 65536), (16381, 8192), (991, 512), (127, 64), (67, 64), (13, 8), (19, 16), (11, 8)] 25607738768942190684685342573854720 12809735275367429636607209437192595 → False := by
    refine chunk_sound C [(109043563393783463452409944760734604309791484915,12582913,217987418739858845096693006576466827481836421120,8388608,4,[],[(4194271, 2097152), (2029567, 1048576), (16381, 8192), (127, 64), (67, 64), (13, 8), (19, 16), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d21
  have d23 : ∀ X, Inv P X 98305 65536 3 [] [(34303, 32768), (37657, 32768), (8191, 4096), (127, 64), (13, 8), (11, 8)] 15406230728556703843647944927477760 7706744359501614157096249017629495 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d24 : ∀ X, Inv P X 24577 16384 2 [] [(8191, 4096), (991, 512), (127, 64), (67, 64), (13, 8), (19, 16), (11, 8)] 11925988409317919482183680 5966135760152889871895345 → False := by
    refine chunk_sound C [(7706744359501614157096249017629495,98305,15406230728556703843647944927477760,65536,3,[],[(34303, 32768), (37657, 32768), (8191, 4096), (127, 64), (13, 8), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d23
  have d25 : ∀ X, Inv P X 6145 4096 2 [] [(991, 512), (127, 64), (67, 64), (13, 8), (19, 16), (11, 8)] 1455809131996816343040 728376969863617369295 → False := by
    refine chunk_sound C [(12809735275367429636607209437192595,1572865,25607738768942190684685342573854720,1048576,3,[],[(131071, 65536), (16381, 8192), (991, 512), (127, 64), (67, 64), (13, 8), (19, 16), (11, 8)]), (5966135760152889871895345,24577,11925988409317919482183680,16384,2,[],[(8191, 4096), (991, 512), (127, 64), (67, 64), (13, 8), (19, 16), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d22
    · exact d24
  have d26 : ∀ X, Inv P X 3145729 2097152 3 [] [(1508671, 1048576), (524287, 262144), (131071, 65536), (8191, 4096), (1663, 1024), (127, 64), (31, 16), (19, 16)] 4446676014455975582874214317521168042431610880 2224355211679692006878429296672960533349318385 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d27 : ∀ X, Inv P X 3145729 2097152 3 [] [(524287, 262144), (131071, 65536), (8191, 4096), (1663, 1024), (2143, 2048), (127, 64), (31, 16), (19, 16), (11, 8)] 2947410712504756224596343219414934487040 1474380571827583354408236982531619241935 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d28 : ∀ X, Inv P X 1572865 1048576 3 [] [(524287, 262144), (131071, 65536), (8191, 4096), (1663, 1024), (2143, 2048), (127, 64), (31, 16), (19, 16), (11, 8)] 2947410712504756224596343219414934487040 1474380571827583354408236982531619241935 → False := by
    refine chunk_sound C [(1474380571827583354408236982531619241935,3145729,2947410712504756224596343219414934487040,2097152,3,[],[(524287, 262144), (131071, 65536), (8191, 4096), (1663, 1024), (2143, 2048), (127, 64), (31, 16), (19, 16), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d27
  have d29 : ∀ X, Inv P X 786433 524288 3 [] [(131071, 65536), (8191, 4096), (1663, 1024), (2143, 2048), (127, 64), (31, 16), (19, 16), (11, 8)] 5621739792832863282387434424238080 2812163131696157551890924212371505 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d30 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (253951, 131072), (262111, 131072), (1663, 1024), (2143, 2048), (127, 64), (19, 16), (11, 8)] 1496818951059840410611456133234119159767367680 748752285882362011954770948373148941168469585 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d31 : ∀ X, Inv P X 196609 131072 3 [] [(8191, 4096), (1663, 1024), (2143, 2048), (127, 64), (31, 16), (19, 16), (11, 8)] 42890470831549555071925616640 21455265708632401918738120655 → False := by
    refine chunk_sound C [(748752285882362011954770948373148941168469585,786433,1496818951059840410611456133234119159767367680,524288,3,[],[(524287, 262144), (253951, 131072), (262111, 131072), (1663, 1024), (2143, 2048), (127, 64), (19, 16), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d30
  have d32 : ∀ X, Inv P X 12582913 8388608 4 [] [(4194271, 2097152), (1048447, 524288), (524287, 262144), (126943, 65536), (26407, 16384), (2143, 2048), (19, 16), (11, 8)] 342126917894667121876731970734545532108244580250055974057431531520 171141710044112792183069489185909927072778207379473866620677266355 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d33 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (131071, 65536), (126943, 65536), (26407, 16384), (8191, 4096), (2143, 2048), (19, 16), (11, 8)] 77800745451209589003520005847502496130748704012369920 38918213671737161810919788916980150702327538757928915 → False := by
    refine chunk_sound C [(171141710044112792183069489185909927072778207379473866620677266355,12582913,342126917894667121876731970734545532108244580250055974057431531520,8388608,4,[],[(4194271, 2097152), (1048447, 524288), (524287, 262144), (126943, 65536), (26407, 16384), (2143, 2048), (19, 16), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d32
  have d34 : ∀ X, Inv P X 3073 2048 2 [] [(2143, 2048), (127, 64), (31, 16), (13, 8), (19, 16), (11, 8)] 3146426188509248225280 1575087635133937459535 → False := by
    refine chunk_sound C [(38918213671737161810919788916980150702327538757928915,786433,77800745451209589003520005847502496130748704012369920,524288,3,[],[(524287, 262144), (131071, 65536), (126943, 65536), (26407, 16384), (8191, 4096), (2143, 2048), (19, 16), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d33
  have d35 : ∀ X, Inv P X 12582913 8388608 4 [] [(1015423, 524288), (131071, 65536), (34303, 32768), (16381, 8192), (1663, 1024), (127, 64), (19, 16), (11, 8)] 47105208218651851348269163530121842357021771804180480 23563375483386318045983921925943462905381811271242265 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d36 : ∀ X, Inv P X 393217 262144 3 [] [(274423, 262144), (16381, 8192), (7933, 4096), (1663, 1024), (127, 64), (19, 16), (11, 8)] 97125589540978447978900604830720457313185955840 48585245599804990167737173689354897340539117215 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d37 : ∀ X, Inv P X 98305 65536 3 [] [(34303, 32768), (16381, 8192), (7933, 4096), (1663, 1024), (127, 64), (19, 16), (11, 8)] 353925274542235547834375290902838153052160 177045093158390478085791546952532759063705 → False := by
    refine chunk_sound C [(23563375483386318045983921925943462905381811271242265,12582913,47105208218651851348269163530121842357021771804180480,8388608,4,[],[(1015423, 524288), (131071, 65536), (34303, 32768), (16381, 8192), (1663, 1024), (127, 64), (19, 16), (11, 8)]), (48585245599804990167737173689354897340539117215,393217,97125589540978447978900604830720457313185955840,262144,3,[],[(274423, 262144), (16381, 8192), (7933, 4096), (1663, 1024), (127, 64), (19, 16), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d35
    · exact d36
  have d38 : ∀ X, Inv P X 3073 2048 2 [] [(1663, 1024), (127, 64), (67, 64), (31, 16), (19, 16), (11, 8)] 2442002414962401607680 1222291524604637421935 → False := by
    refine chunk_sound C [(177045093158390478085791546952532759063705,98305,353925274542235547834375290902838153052160,65536,3,[],[(34303, 32768), (16381, 8192), (7933, 4096), (1663, 1024), (127, 64), (19, 16), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d37
  have d39 : ∀ X, Inv P X 1537 1024 2 [] [(127, 64), (67, 64), (31, 16), (13, 8), (19, 16), (11, 8)] 1467549528222597120 734991896936041745 → False := by
    refine chunk_sound C [(2224355211679692006878429296672960533349318385,3145729,4446676014455975582874214317521168042431610880,2097152,3,[],[(1508671, 1048576), (524287, 262144), (131071, 65536), (8191, 4096), (1663, 1024), (127, 64), (31, 16), (19, 16)]), (1474380571827583354408236982531619241935,1572865,2947410712504756224596343219414934487040,1048576,3,[],[(524287, 262144), (131071, 65536), (8191, 4096), (1663, 1024), (2143, 2048), (127, 64), (31, 16), (19, 16), (11, 8)]), (2812163131696157551890924212371505,786433,5621739792832863282387434424238080,524288,3,[],[(131071, 65536), (8191, 4096), (1663, 1024), (2143, 2048), (127, 64), (31, 16), (19, 16), (11, 8)]), (21455265708632401918738120655,196609,42890470831549555071925616640,131072,3,[],[(8191, 4096), (1663, 1024), (2143, 2048), (127, 64), (31, 16), (19, 16), (11, 8)]), (1575087635133937459535,3073,3146426188509248225280,2048,2,[],[(2143, 2048), (127, 64), (31, 16), (13, 8), (19, 16), (11, 8)]), (1222291524604637421935,3073,2442002414962401607680,2048,2,[],[(1663, 1024), (127, 64), (67, 64), (31, 16), (19, 16), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d26
    · exact d28
    · exact d29
    · exact d31
    · exact d34
    · exact d38
  have d40 : ∀ X, Inv P X 49153 32768 3 [] [(8191, 4096), (9661, 8192), (7933, 4096), (823, 512), (541, 512), (11, 8)] 3898468023210097104347452470694673163894128640 1950205114088529351627036291380301844276477295 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d41 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (210943, 131072), (131071, 65536), (63463, 32768), (16381, 8192), (4327, 4096), (127, 64), (19, 16), (11, 8)] 5566315562023529613503353808168802162079916735729234482047221760 2784433394442751044429114668009806701293929339444257686562182705 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d42 : ∀ X, Inv P X 98305 65536 3 [] [(63463, 32768), (16381, 8192), (4327, 4096), (127, 64), (103, 64), (19, 16), (11, 8)] 383990785198467801868308965745851477013446000640 192086132916562145768374238324672473135454728655 → False := by
    refine chunk_sound C [(2784433394442751044429114668009806701293929339444257686562182705,786433,5566315562023529613503353808168802162079916735729234482047221760,524288,3,[],[(524287, 262144), (210943, 131072), (131071, 65536), (63463, 32768), (16381, 8192), (4327, 4096), (127, 64), (19, 16), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d41
  have d43 : ∀ X, Inv P X 6291457 4194304 3 [] [(1048573, 524288), (524221, 262144), (131071, 65536), (13183, 8192), (7933, 4096), (4327, 4096), (127, 64), (19, 16), (11, 8)] 48211951400221954293736853349890996670861511391071850053547127755243520 24117000472157611697647997946193670950410123971516989681061327404837205 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d44 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (524221, 262144), (131071, 65536), (13183, 8192), (7933, 4096), (4327, 4096), (127, 64), (19, 16), (11, 8)] 45978587491414010164029294403533748377187982337032817954237972480 22999829742094839079060778740434543851892165802015681961161814585 → False := by
    refine chunk_sound C [(24117000472157611697647997946193670950410123971516989681061327404837205,6291457,48211951400221954293736853349890996670861511391071850053547127755243520,4194304,3,[],[(1048573, 524288), (524221, 262144), (131071, 65536), (13183, 8192), (7933, 4096), (4327, 4096), (127, 64), (19, 16), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d43
  have d45 : ∀ X, Inv P X 393217 262144 3 [] [(262111, 131072), (131071, 65536), (13183, 8192), (7933, 4096), (4327, 4096), (127, 64), (19, 16), (11, 8)] 167290186200499838558414666967008543395608899805511680 83683746905518145855718329992754632816507554813094355 → False := by
    refine chunk_sound C [(22999829742094839079060778740434543851892165802015681961161814585,786433,45978587491414010164029294403533748377187982337032817954237972480,524288,3,[],[(524287, 262144), (524221, 262144), (131071, 65536), (13183, 8192), (7933, 4096), (4327, 4096), (127, 64), (19, 16), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d44
  have d46 : ∀ X, Inv P X 196609 131072 3 [] [(131071, 65536), (13183, 8192), (8191, 4096), (7933, 4096), (4327, 4096), (127, 64), (19, 16), (11, 8)] 638239325938910994378031783996949942755802480640 319268351597293306483582642440624898674636145805 → False := by
    refine chunk_sound C [(83683746905518145855718329992754632816507554813094355,393217,167290186200499838558414666967008543395608899805511680,262144,3,[],[(262111, 131072), (131071, 65536), (13183, 8192), (7933, 4096), (4327, 4096), (127, 64), (19, 16), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d45
  have d47 : ∀ X, Inv P X 98305 65536 3 [] [(13183, 8192), (8191, 4096), (7933, 4096), (4327, 4096), (127, 64), (19, 16), (11, 8)] 4869379622947013812088255187965011159941120 2435842799683326643449600921947836658563955 → False := by
    refine chunk_sound C [(319268351597293306483582642440624898674636145805,196609,638239325938910994378031783996949942755802480640,131072,3,[],[(131071, 65536), (13183, 8192), (8191, 4096), (7933, 4096), (4327, 4096), (127, 64), (19, 16), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d46
  have d48 : ∀ X, Inv P X 49153 32768 3 [] [(26161, 16384), (8191, 4096), (7933, 4096), (4327, 4096), (19, 16), (11, 8)] 9662675189285480533362631388618069020508160 4833807440075514550503300441407673126351485 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d49 : ∀ X, Inv P X 12289 8192 2 [] [(8191, 4096), (7933, 4096), (4327, 4096), (127, 64), (103, 64), (19, 16), (11, 8)] 369340080624015003950868870446375239680 184771508737262128760494646282927759885 → False := by
    refine chunk_sound C [(192086132916562145768374238324672473135454728655,98305,383990785198467801868308965745851477013446000640,65536,3,[],[(63463, 32768), (16381, 8192), (4327, 4096), (127, 64), (103, 64), (19, 16), (11, 8)]), (2435842799683326643449600921947836658563955,98305,4869379622947013812088255187965011159941120,65536,3,[],[(13183, 8192), (8191, 4096), (7933, 4096), (4327, 4096), (127, 64), (19, 16), (11, 8)]), (4833807440075514550503300441407673126351485,49153,9662675189285480533362631388618069020508160,32768,3,[],[(26161, 16384), (8191, 4096), (7933, 4096), (4327, 4096), (19, 16), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d42
    · exact d47
    · exact d48
  have d50 : ∀ X, Inv P X 49153 32768 3 [] [(8191, 4096), (7933, 4096), (3343, 2048), (541, 512), (127, 64), (103, 64)] 285368121443323977174608480307920240640 142752751030429234214544396238462560965 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d51 : ∀ X, Inv P X 50331649 33554432 4 [] [(8126431, 4194304), (524287, 262144), (308101, 262144), (131071, 65536), (16381, 8192), (271, 256), (103, 64), (11, 8)] 2642354810806122049768086688209327156946368771097994947807150080 1321781538635162152082379239120111259441847234286331384607358135 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d52 : ∀ X, Inv P X 196609 131072 3 [] [(131071, 65536), (16381, 8192), (1213, 1024), (271, 256), (127, 64), (103, 64), (31, 16), (11, 8)] 7926384858608998621242196081043539230720 3965041206749934334927377815334361573205 → False := by
    refine chunk_sound C [(1321781538635162152082379239120111259441847234286331384607358135,50331649,2642354810806122049768086688209327156946368771097994947807150080,33554432,4,[],[(8126431, 4194304), (524287, 262144), (308101, 262144), (131071, 65536), (16381, 8192), (271, 256), (103, 64), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d51
  have d53 : ∀ X, Inv P X 98305 65536 3 [] [(16381, 8192), (1213, 1024), (271, 256), (127, 64), (103, 64), (31, 16), (11, 8)] 60473517292854298562944000862453760 30251094496493765477698177440733355 → False := by
    refine chunk_sound C [(3965041206749934334927377815334361573205,196609,7926384858608998621242196081043539230720,131072,3,[],[(131071, 65536), (16381, 8192), (1213, 1024), (271, 256), (127, 64), (103, 64), (31, 16), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d52
  have d54 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (131071, 65536), (26161, 16384), (34687, 32768), (8191, 4096), (1213, 1024), (31, 16), (11, 8)] 230212209542381659210206472018780602654255879290880 115158888683717410740050886383236907280880801936745 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d55 : ∀ X, Inv P X 196609 131072 3 [] [(131071, 65536), (190783, 131072), (52321, 32768), (8191, 4096), (1213, 1024), (31, 16)] 126358790878716874032173779791481996167026269224960 63208770852623388216945659670383541532390141409015 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d56 : ∀ X, Inv P X 6291457 4194304 3 [] [(4194271, 2097152), (1048573, 524288), (524221, 262144), (253951, 131072), (52321, 32768), (1213, 1024), (271, 256), (11, 8)] 53289652711618843773509130271494196606610156676620028930173677377191619833364480 26657014512989791296280069704445201488308668861568826539866920217523308579298705 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d57 : ∀ X, Inv P X 196609 131072 3 [] [(131071, 65536), (52321, 32768), (8191, 4096), (1213, 1024), (271, 256), (31, 16), (11, 8)] 662313353733630042520199701188160412650045440 331312385551246118453665471611115987967429705 → False := by
    refine chunk_sound C [(26657014512989791296280069704445201488308668861568826539866920217523308579298705,6291457,53289652711618843773509130271494196606610156676620028930173677377191619833364480,4194304,3,[],[(4194271, 2097152), (1048573, 524288), (524221, 262144), (253951, 131072), (52321, 32768), (1213, 1024), (271, 256), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d56
  have d58 : ∀ X, Inv P X 24577 16384 2 [] [(8191, 4096), (1213, 1024), (271, 256), (127, 64), (103, 64), (31, 16), (11, 8)] 3691461194778067303317299527680 1846718423569609027391378880455 → False := by
    refine chunk_sound C [(115158888683717410740050886383236907280880801936745,786433,230212209542381659210206472018780602654255879290880,524288,3,[],[(524287, 262144), (131071, 65536), (26161, 16384), (34687, 32768), (8191, 4096), (1213, 1024), (31, 16), (11, 8)]), (63208770852623388216945659670383541532390141409015,196609,126358790878716874032173779791481996167026269224960,131072,3,[],[(131071, 65536), (190783, 131072), (52321, 32768), (8191, 4096), (1213, 1024), (31, 16)]), (331312385551246118453665471611115987967429705,196609,662313353733630042520199701188160412650045440,131072,3,[],[(131071, 65536), (52321, 32768), (8191, 4096), (1213, 1024), (271, 256), (31, 16), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d54
    · exact d55
    · exact d57
  have d59 : ∀ X, Inv P X 12289 8192 2 [] [(8191, 4096), (1213, 1024), (271, 256), (127, 64), (103, 64), (31, 16), (11, 8)] 3691461194778067303317299527680 1846718423569609027391378880455 → False := by
    refine chunk_sound C [(30251094496493765477698177440733355,98305,60473517292854298562944000862453760,65536,3,[],[(16381, 8192), (1213, 1024), (271, 256), (127, 64), (103, 64), (31, 16), (11, 8)]), (1846718423569609027391378880455,24577,3691461194778067303317299527680,16384,2,[],[(8191, 4096), (1213, 1024), (271, 256), (127, 64), (103, 64), (31, 16), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d53
    · exact d58
  have d60 : ∀ X, Inv P X 98305 65536 3 [] [(991, 512), (607, 512), (271, 256), (127, 64), (103, 64), (11, 8)] 368214892137690764012421120 184194479408962881177354035 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d61 : ∀ X, Inv P X 385 256 2 [547] [(271, 256), (127, 64), (103, 64), (31, 16), (19, 16), (11, 8)] 610500603740600401920 306206400286204973555 → False := by
    refine chunk_sound C [(184771508737262128760494646282927759885,12289,369340080624015003950868870446375239680,8192,2,[],[(8191, 4096), (7933, 4096), (4327, 4096), (127, 64), (103, 64), (19, 16), (11, 8)]), (142752751030429234214544396238462560965,49153,285368121443323977174608480307920240640,32768,3,[],[(8191, 4096), (7933, 4096), (3343, 2048), (541, 512), (127, 64), (103, 64)]), (1846718423569609027391378880455,12289,3691461194778067303317299527680,8192,2,[],[(8191, 4096), (1213, 1024), (271, 256), (127, 64), (103, 64), (31, 16), (11, 8)]), (184194479408962881177354035,98305,368214892137690764012421120,65536,3,[],[(991, 512), (607, 512), (271, 256), (127, 64), (103, 64), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d49
    · exact d50
    · exact d59
    · exact d60
  have d62 : ∀ X, Inv P X 193 128 2 [547] [(127, 64), (103, 64), (31, 16), (19, 16), (11, 8), (17, 16)] 2244487513752207360 1129912916185258205 → False := by
    refine chunk_sound C [(306206400286204973555,385,610500603740600401920,256,2,[547],[(271, 256), (127, 64), (103, 64), (31, 16), (19, 16), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d61
  have d63 : ∀ X, Inv P X 97 64 1 [137, 547] [(31, 16), (13, 8), (19, 16), (11, 8), (17, 16)] 168606333665280 86378175688805 → False := by
    refine chunk_sound C [(1950205114088529351627036291380301844276477295,49153,3898468023210097104347452470694673163894128640,32768,3,[],[(8191, 4096), (9661, 8192), (7933, 4096), (823, 512), (541, 512), (11, 8)]), (1129912916185258205,193,2244487513752207360,128,2,[547],[(127, 64), (103, 64), (31, 16), (19, 16), (11, 8), (17, 16)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d40
    · exact d62
  have d64 : ∀ X, Inv P X 25 16 1 [137, 547] [(13, 8), (19, 16), (11, 8), (17, 16)] 5268947927040 2786392764155 → False := by
    refine chunk_sound C [(7526046855982655,97,14816281570836480,64,1,[137, 547],[(73, 64), (13, 8), (11, 8), (17, 16)]), (6176816965330756745,3073,12344681325637140480,2048,2,[],[(1663, 1024), (31, 16), (43, 32), (19, 16), (17, 16)]), (8027597553530555,97,15764692197703680,64,1,[137, 547],[(67, 64), (43, 32), (13, 8), (19, 16)]), (795629376269582855,1537,1588946088461598720,1024,2,[],[(151, 128), (61, 32), (13, 8), (11, 8), (17, 16)]), (1427917622311635455,385,2843377210931281920,256,2,[547],[(271, 256), (61, 32), (13, 8), (19, 16), (11, 8)]), (873888003443640185,385,1742715064764334080,256,2,[547],[(151, 128), (67, 64), (31, 16), (13, 8), (11, 8)]), (728376969863617369295,6145,1455809131996816343040,4096,2,[],[(991, 512), (127, 64), (67, 64), (13, 8), (19, 16), (11, 8)]), (734991896936041745,1537,1467549528222597120,1024,2,[],[(127, 64), (67, 64), (31, 16), (13, 8), (19, 16), (11, 8)]), (86378175688805,97,168606333665280,64,1,[137, 547],[(31, 16), (13, 8), (19, 16), (11, 8), (17, 16)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d1
    · exact d2
    · exact d3
    · exact d5
    · exact d15
    · exact d20
    · exact d25
    · exact d39
    · exact d63
  have d65 : ∀ X, Inv P X 385 256 2 [547] [(67, 64), (73, 64), (61, 32), (43, 32), (7, 4)] 6282238849180458024960 3153975770464206226385 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d66 : ∀ X, Inv P X 98305 65536 3 [] [(69247, 65536), (1783, 1024), (127, 64), (73, 64), (61, 32), (43, 32)] 48242943140040572834213949386910597120 24132982404510513672169742862338415305 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d67 : ∀ X, Inv P X 24577 16384 2 [] [(1783, 1024), (541, 512), (127, 64), (73, 64), (61, 32), (43, 32)] 696669118819901987555076672061440 348505818367734539722583546757815 → False := by
    refine chunk_sound C [(24132982404510513672169742862338415305,98305,48242943140040572834213949386910597120,65536,3,[],[(69247, 65536), (1783, 1024), (127, 64), (73, 64), (61, 32), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d66
  have d68 : ∀ X, Inv P X 49153 32768 3 [] [(15607, 8192), (541, 512), (223, 128), (127, 64), (73, 64), (43, 32)] 11897583999982113785243728045733314560 5951622674971659847330148692765129385 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d69 : ∀ X, Inv P X 12289 8192 2 [] [(1951, 1024), (541, 512), (223, 128), (127, 64), (73, 64), (43, 32)] 762274730906081098490756538040320 381343158516797581042490465353055 → False := by
    refine chunk_sound C [(5951622674971659847330148692765129385,49153,11897583999982113785243728045733314560,32768,3,[],[(15607, 8192), (541, 512), (223, 128), (127, 64), (73, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d68
  have d70 : ∀ X, Inv P X 196609 131072 3 [] [(18541, 16384), (8191, 4096), (5503, 4096), (4327, 4096), (223, 128), (61, 32)] 1413005680207006475311050260842951172035706880 706830331687751034716761958377566181266547355 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d71 : ∀ X, Inv P X 3073 2048 2 [] [(541, 512), (223, 128), (127, 64), (73, 64), (61, 32), (43, 32)] 390509595751066136521903964160 195460358030137150713731658305 → False := by
    refine chunk_sound C [(706830331687751034716761958377566181266547355,196609,1413005680207006475311050260842951172035706880,131072,3,[],[(18541, 16384), (8191, 4096), (5503, 4096), (4327, 4096), (223, 128), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d70
  have d72 : ∀ X, Inv P X 98305 65536 3 [] [(74167, 65536), (15583, 8192), (8191, 4096), (5503, 4096), (271, 256), (223, 128)] 18323824429832759118839539231893508876759203840 9166184781177388334029873127321848370267262155 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d73 : ∀ X, Inv P X 98305 65536 3 [] [(15583, 8192), (8191, 4096), (5503, 4096), (271, 256), (223, 128), (127, 64), (73, 64)] 247058359802512662048855830437567534202880 123588452831817227797131785394068094573965 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d74 : ∀ X, Inv P X 3073 2048 2 [] [(487, 256), (271, 256), (223, 128), (127, 64), (73, 64), (43, 32)] 351602735657786484543706890240 175950451683321242879089311635 → False := by
    refine chunk_sound C [(9166184781177388334029873127321848370267262155,98305,18323824429832759118839539231893508876759203840,65536,3,[],[(74167, 65536), (15583, 8192), (8191, 4096), (5503, 4096), (271, 256), (223, 128)]), (123588452831817227797131785394068094573965,98305,247058359802512662048855830437567534202880,65536,3,[],[(15583, 8192), (8191, 4096), (5503, 4096), (271, 256), (223, 128), (127, 64), (73, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d72
    · exact d73
  have d75 : ∀ X, Inv P X 25 16 1 [137, 547] [(19, 16), (7, 4), (11, 8), (17, 16)] 376353423360 214337904935 → False := by
    refine chunk_sound C [(3153975770464206226385,385,6282238849180458024960,256,2,[547],[(67, 64), (73, 64), (61, 32), (43, 32), (7, 4)]), (348505818367734539722583546757815,24577,696669118819901987555076672061440,16384,2,[],[(1783, 1024), (541, 512), (127, 64), (73, 64), (61, 32), (43, 32)]), (381343158516797581042490465353055,12289,762274730906081098490756538040320,8192,2,[],[(1951, 1024), (541, 512), (223, 128), (127, 64), (73, 64), (43, 32)]), (195460358030137150713731658305,3073,390509595751066136521903964160,2048,2,[],[(541, 512), (223, 128), (127, 64), (73, 64), (61, 32), (43, 32)]), (175950451683321242879089311635,3073,351602735657786484543706890240,2048,2,[],[(487, 256), (271, 256), (223, 128), (127, 64), (73, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d65
    · exact d67
    · exact d69
    · exact d71
    · exact d74
  have d76 : ∀ X, Inv P X 385 256 2 [547] [(157, 128), (67, 64), (61, 32), (43, 32), (13, 8)] 19767158370394271907840 9909466265006686563185 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d77 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (131071, 65536), (15493, 8192), (8191, 4096), (2143, 2048), (79, 64), (43, 32), (13, 8)] 299471325358194313343623999384436793755566080 149804428481484840170007519132948718462433255 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d78 : ∀ X, Inv P X 12289 8192 2 [] [(8191, 4096), (2143, 2048), (127, 64), (79, 64), (61, 32), (43, 32), (13, 8)] 281262510645353813067819909120 140706263073889306845433336955 → False := by
    refine chunk_sound C [(149804428481484840170007519132948718462433255,786433,299471325358194313343623999384436793755566080,524288,3,[],[(524287, 262144), (131071, 65536), (15493, 8192), (8191, 4096), (2143, 2048), (79, 64), (43, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d77
  have d79 : ∀ X, Inv P X 98305 65536 3 [] [(34303, 32768), (8191, 4096), (2053, 2048), (127, 64), (61, 32), (43, 32)] 9243411149848907712660833493319680 4623941284360756838428325339377415 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d80 : ∀ X, Inv P X 393217 262144 3 [] [(262111, 131072), (131071, 65536), (68071, 65536), (1951, 1024), (79, 64), (43, 32), (13, 8)] 598869537599846098778716840565898871497031680 299572896334130646096880712940768470414158685 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d81 : ∀ X, Inv P X 1572865 1048576 3 [] [(1048447, 524288), (524287, 262144), (249727, 131072), (131071, 65536), (68071, 65536), (79, 64), (43, 32), (13, 8)] 313638501767151598291252987372955591520992839352797102080 156891112129423579114327911900343338605464398701680419005 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d82 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (249727, 131072), (131071, 65536), (68071, 65536), (8191, 4096), (79, 64), (43, 32), (13, 8)] 299145500556204597930706136473106526523960024104960 149641433595998251808940186676430318943603633470915 → False := by
    refine chunk_sound C [(156891112129423579114327911900343338605464398701680419005,1572865,313638501767151598291252987372955591520992839352797102080,1048576,3,[],[(1048447, 524288), (524287, 262144), (249727, 131072), (131071, 65536), (68071, 65536), (79, 64), (43, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d81
  have d83 : ∀ X, Inv P X 196609 131072 3 [] [(131071, 65536), (80263, 65536), (8191, 4096), (1951, 1024), (67, 64), (43, 32), (13, 8)] 2694000096483071256511892740206420295680 1347629560215431659853606507987659014755 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d84 : ∀ X, Inv P X 196609 131072 3 [] [(131071, 65536), (71551, 65536), (8191, 4096), (1951, 1024), (127, 64), (67, 64), (79, 64)] 2401588444427847036603445496701507338240 1201353583381811677786594062681746136635 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d85 : ∀ X, Inv P X 49153 32768 3 [] [(8191, 4096), (1951, 1024), (127, 64), (67, 64), (79, 64), (43, 32), (13, 8)] 256074823124874367121447976960 128099822331851627464041269435 → False := by
    refine chunk_sound C [(299572896334130646096880712940768470414158685,393217,598869537599846098778716840565898871497031680,262144,3,[],[(262111, 131072), (131071, 65536), (68071, 65536), (1951, 1024), (79, 64), (43, 32), (13, 8)]), (149641433595998251808940186676430318943603633470915,786433,299145500556204597930706136473106526523960024104960,524288,3,[],[(524287, 262144), (249727, 131072), (131071, 65536), (68071, 65536), (8191, 4096), (79, 64), (43, 32), (13, 8)]), (1347629560215431659853606507987659014755,196609,2694000096483071256511892740206420295680,131072,3,[],[(131071, 65536), (80263, 65536), (8191, 4096), (1951, 1024), (67, 64), (43, 32), (13, 8)]), (1201353583381811677786594062681746136635,196609,2401588444427847036603445496701507338240,131072,3,[],[(131071, 65536), (71551, 65536), (8191, 4096), (1951, 1024), (127, 64), (67, 64), (79, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d80
    · exact d82
    · exact d83
    · exact d84
  have d86 : ∀ X, Inv P X 12289 8192 2 [] [(1663, 1024), (127, 64), (67, 64), (79, 64), (61, 32), (43, 32)] 26647130352069726343004160 13330504360736797508479205 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d87 : ∀ X, Inv P X 24577 16384 2 [] [(8191, 4096), (5503, 4096), (3301, 2048), (67, 64), (79, 64), (61, 32)] 2384199333521863074761043439779840 1192713939972570245561341705750055 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d88 : ∀ X, Inv P X 24577 16384 2 [] [(16381, 8192), (10111, 8192), (3301, 2048), (67, 64), (61, 32), (43, 32)] 71757635466480411869025527367613808640 35898086776219043548932466362058237835 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d89 : ∀ X, Inv P X 6145 4096 2 [] [(5503, 4096), (127, 64), (67, 64), (79, 64), (61, 32), (13, 8)] 88140508087615248673013760 44111705049389414725893605 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d90 : ∀ X, Inv P X 3073 2048 2 [] [(127, 64), (67, 64), (79, 64), (61, 32), (43, 32), (13, 8)] 16013900451964979773440 8015937679336619067035 → False := by
    refine chunk_sound C [(1192713939972570245561341705750055,24577,2384199333521863074761043439779840,16384,2,[],[(8191, 4096), (5503, 4096), (3301, 2048), (67, 64), (79, 64), (61, 32)]), (35898086776219043548932466362058237835,24577,71757635466480411869025527367613808640,16384,2,[],[(16381, 8192), (10111, 8192), (3301, 2048), (67, 64), (61, 32), (43, 32)]), (44111705049389414725893605,6145,88140508087615248673013760,4096,2,[],[(5503, 4096), (127, 64), (67, 64), (79, 64), (61, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d87
    · exact d88
    · exact d89
  have d91 : ∀ X, Inv P X 1537 1024 2 [] [(127, 64), (67, 64), (79, 64), (61, 32), (43, 32), (13, 8)] 16013900451964979773440 8015937679336619067035 → False := by
    refine chunk_sound C [(140706263073889306845433336955,12289,281262510645353813067819909120,8192,2,[],[(8191, 4096), (2143, 2048), (127, 64), (79, 64), (61, 32), (43, 32), (13, 8)]), (4623941284360756838428325339377415,98305,9243411149848907712660833493319680,65536,3,[],[(34303, 32768), (8191, 4096), (2053, 2048), (127, 64), (61, 32), (43, 32)]), (128099822331851627464041269435,49153,256074823124874367121447976960,32768,3,[],[(8191, 4096), (1951, 1024), (127, 64), (67, 64), (79, 64), (43, 32), (13, 8)]), (13330504360736797508479205,12289,26647130352069726343004160,8192,2,[],[(1663, 1024), (127, 64), (67, 64), (79, 64), (61, 32), (43, 32)]), (8015937679336619067035,3073,16013900451964979773440,2048,2,[],[(127, 64), (67, 64), (79, 64), (61, 32), (43, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d78
    · exact d79
    · exact d85
    · exact d86
    · exact d90
  have d92 : ∀ X, Inv P X 1537 1024 2 [] [(271, 256), (313, 256), (103, 64), (61, 32), (43, 32)] 2582065294974381373689692160 1292189815979943342655988795 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d93 : ∀ X, Inv P X 393217 262144 3 [] [(262111, 131072), (131071, 65536), (5023, 4096), (4327, 4096), (823, 512), (61, 32), (43, 32)] 22474380409760203784779300575755723587854791312670720 11242371601905878690417498124791880388013470093420295 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d94 : ∀ X, Inv P X 196609 131072 3 [] [(131071, 65536), (8191, 4096), (5023, 4096), (4327, 4096), (823, 512), (61, 32), (43, 32)] 85743424222317954861964734829980022234215874560 42891643623906965714592283898012217678821072345 → False := by
    refine chunk_sound C [(11242371601905878690417498124791880388013470093420295,393217,22474380409760203784779300575755723587854791312670720,262144,3,[],[(262111, 131072), (131071, 65536), (5023, 4096), (4327, 4096), (823, 512), (61, 32), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d93
  have d95 : ∀ X, Inv P X 3073 2048 2 [] [(823, 512), (487, 256), (271, 256), (157, 128), (43, 32)] 3306622420040568289608628961280 1654667637171173391948443977715 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d96 : ∀ X, Inv P X 193 128 2 [547] [(103, 64), (157, 128), (61, 32), (43, 32), (17, 16)] 30232124566485357035520 15233955601428189791165 → False := by
    refine chunk_sound C [(1292189815979943342655988795,1537,2582065294974381373689692160,1024,2,[],[(271, 256), (313, 256), (103, 64), (61, 32), (43, 32)]), (42891643623906965714592283898012217678821072345,196609,85743424222317954861964734829980022234215874560,131072,3,[],[(131071, 65536), (8191, 4096), (5023, 4096), (4327, 4096), (823, 512), (61, 32), (43, 32)]), (1654667637171173391948443977715,3073,3306622420040568289608628961280,2048,2,[],[(823, 512), (487, 256), (271, 256), (157, 128), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d92
    · exact d94
    · exact d95
  have d97 : ∀ X, Inv P X 6291457 4194304 3 [] [(4431871, 4194304), (524287, 262144), (699007, 524288), (131071, 65536), (2503, 2048), (61, 32), (13, 8)] 918177530791443492532705623473875160615473352005134581760 459298749163368550118969910870758606118414510074121151985 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d98 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (131071, 65536), (2503, 2048), (541, 512), (127, 64), (61, 32), (43, 32), (13, 8)] 296385740804010164252517874837306478438645760 148260898267702565377802394435687475113019505 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d99 : ∀ X, Inv P X 393217 262144 3 [] [(131071, 65536), (2503, 2048), (541, 512), (127, 64), (61, 32), (43, 32), (13, 8)] 565310937507648781304393529581654507520 282785760981490224586538278530056009615 → False := by
    refine chunk_sound C [(459298749163368550118969910870758606118414510074121151985,6291457,918177530791443492532705623473875160615473352005134581760,4194304,3,[],[(4431871, 4194304), (524287, 262144), (699007, 524288), (131071, 65536), (2503, 2048), (61, 32), (13, 8)]), (148260898267702565377802394435687475113019505,786433,296385740804010164252517874837306478438645760,524288,3,[],[(524287, 262144), (131071, 65536), (2503, 2048), (541, 512), (127, 64), (61, 32), (43, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d97
    · exact d98
  have d100 : ∀ X, Inv P X 98305 65536 3 [] [(31231, 16384), (8191, 4096), (4327, 4096), (313, 256), (127, 64), (43, 32), (13, 8)] 1907304919993857373221857213518127069921280 954112941833697321282567312936702037704785 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d101 : ∀ X, Inv P X 24577 16384 2 [] [(8191, 4096), (4327, 4096), (313, 256), (127, 64), (61, 32), (43, 32), (13, 8)] 61068933145295125935638358527091671040 30550188653379569059030044280897250735 → False := by
    refine chunk_sound C [(954112941833697321282567312936702037704785,98305,1907304919993857373221857213518127069921280,65536,3,[],[(31231, 16384), (8191, 4096), (4327, 4096), (313, 256), (127, 64), (43, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d100
  have d102 : ∀ X, Inv P X 98305 65536 3 [] [(40063, 32768), (16381, 8192), (5503, 4096), (541, 512), (127, 64), (61, 32), (13, 8)] 50972124475489664053648475708043079438628290560 25498250970232446875103429073933312450639092245 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d103 : ∀ X, Inv P X 24577 16384 2 [] [(16381, 8192), (5503, 4096), (541, 512), (313, 256), (127, 64), (61, 32), (13, 8)] 1272267483912980832009995899262257374167040 636453859427213310912897912635931219595115 → False := by
    refine chunk_sound C [(25498250970232446875103429073933312450639092245,98305,50972124475489664053648475708043079438628290560,65536,3,[],[(40063, 32768), (16381, 8192), (5503, 4096), (541, 512), (127, 64), (61, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d102
  have d104 : ∀ X, Inv P X 196609 131072 3 [] [(131071, 65536), (40063, 32768), (15493, 8192), (8191, 4096), (5503, 4096), (541, 512), (13, 8)] 6318868119191850875261632446955415769853447309885440 3160909886544123608349490097518613512545087669206435 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d105 : ∀ X, Inv P X 3073 2048 2 [] [(541, 512), (313, 256), (127, 64), (61, 32), (43, 32), (13, 8)] 1722436172155218097895154647040 861965880451786089746262350855 → False := by
    refine chunk_sound C [(30550188653379569059030044280897250735,24577,61068933145295125935638358527091671040,16384,2,[],[(8191, 4096), (4327, 4096), (313, 256), (127, 64), (61, 32), (43, 32), (13, 8)]), (636453859427213310912897912635931219595115,24577,1272267483912980832009995899262257374167040,16384,2,[],[(16381, 8192), (5503, 4096), (541, 512), (313, 256), (127, 64), (61, 32), (13, 8)]), (3160909886544123608349490097518613512545087669206435,196609,6318868119191850875261632446955415769853447309885440,131072,3,[],[(131071, 65536), (40063, 32768), (15493, 8192), (8191, 4096), (5503, 4096), (541, 512), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d101
    · exact d103
    · exact d104
  have d106 : ∀ X, Inv P X 196609 131072 3 [] [(131071, 65536), (15583, 8192), (8191, 4096), (271, 256), (313, 256), (127, 64), (43, 32), (13, 8)] 25950305937259734828553424506890417560616960 12981246024851402614546785732049217372582555 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d107 : ∀ X, Inv P X 49153 32768 3 [] [(15583, 8192), (8191, 4096), (271, 256), (313, 256), (127, 64), (43, 32), (13, 8)] 197985122201993826511790653281329479680 99039803044543816821011403987527503205 → False := by
    refine chunk_sound C [(12981246024851402614546785732049217372582555,196609,25950305937259734828553424506890417560616960,131072,3,[],[(131071, 65536), (15583, 8192), (8191, 4096), (271, 256), (313, 256), (127, 64), (43, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d106
  have d108 : ∀ X, Inv P X 24577 16384 2 [] [(8191, 4096), (487, 256), (271, 256), (313, 256), (127, 64), (43, 32), (13, 8)] 12704384124871267101629277032939520 6355631331870873183662414425176635 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d109 : ∀ X, Inv P X 385 256 2 [547] [(271, 256), (313, 256), (127, 64), (61, 32), (43, 32), (13, 8)] 3177926516891546306079621120 1593282588635464121527287155 → False := by
    refine chunk_sound C [(282785760981490224586538278530056009615,393217,565310937507648781304393529581654507520,262144,3,[],[(131071, 65536), (2503, 2048), (541, 512), (127, 64), (61, 32), (43, 32), (13, 8)]), (861965880451786089746262350855,3073,1722436172155218097895154647040,2048,2,[],[(541, 512), (313, 256), (127, 64), (61, 32), (43, 32), (13, 8)]), (99039803044543816821011403987527503205,49153,197985122201993826511790653281329479680,32768,3,[],[(15583, 8192), (8191, 4096), (271, 256), (313, 256), (127, 64), (43, 32), (13, 8)]), (6355631331870873183662414425176635,24577,12704384124871267101629277032939520,16384,2,[],[(8191, 4096), (487, 256), (271, 256), (313, 256), (127, 64), (43, 32), (13, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d99
    · exact d105
    · exact d107
    · exact d108
  have d110 : ∀ X, Inv P X 6145 4096 2 [] [(5503, 4096), (541, 512), (127, 64), (103, 64), (79, 64), (61, 32)] 19873216639530785348801758494720 9942207499501361831118398421395 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d111 : ∀ X, Inv P X 196609 131072 3 [] [(131071, 65536), (8191, 4096), (6793, 4096), (541, 512), (127, 64), (103, 64), (61, 32)] 26339962605919967831272113032214431662080 13176147972284328159034186322702998783445 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d112 : ∀ X, Inv P X 49153 32768 3 [] [(8191, 4096), (6793, 4096), (541, 512), (127, 64), (103, 64), (61, 32)] 200957966658935301447083381898608640 100526798241291576008683738757642795 → False := by
    refine chunk_sound C [(13176147972284328159034186322702998783445,196609,26339962605919967831272113032214431662080,131072,3,[],[(131071, 65536), (8191, 4096), (6793, 4096), (541, 512), (127, 64), (103, 64), (61, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d111
  have d113 : ∀ X, Inv P X 393217 262144 3 [] [(131071, 65536), (52321, 32768), (8191, 4096), (10111, 8192), (541, 512), (61, 32), (43, 32)] 53663865232286070320782725519698154619448076533760 26844253788375175211042308965641214472188738523715 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d114 : ∀ X, Inv P X 393217 262144 3 [] [(262111, 131072), (131071, 65536), (69247, 65536), (26161, 16384), (10111, 8192), (61, 32), (43, 32)] 18616230723111433005114512619591594529639107647326126080 9312397606211246151697222676451465717941188329801431555 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d115 : ∀ X, Inv P X 49153 32768 3 [] [(26161, 16384), (8191, 4096), (10111, 8192), (541, 512), (61, 32), (43, 32)] 7825060202762515879380235069367663984640 3914431406159285560098287259463687110365 → False := by
    refine chunk_sound C [(26844253788375175211042308965641214472188738523715,393217,53663865232286070320782725519698154619448076533760,262144,3,[],[(131071, 65536), (52321, 32768), (8191, 4096), (10111, 8192), (541, 512), (61, 32), (43, 32)]), (9312397606211246151697222676451465717941188329801431555,393217,18616230723111433005114512619591594529639107647326126080,262144,3,[],[(262111, 131072), (131071, 65536), (69247, 65536), (26161, 16384), (10111, 8192), (61, 32), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d113
    · exact d114
  have d116 : ∀ X, Inv P X 98305 65536 3 [] [(69247, 65536), (31231, 16384), (8191, 4096), (10111, 8192), (127, 64), (103, 64), (43, 32)] 646880078852438964390557024875243504580689920 323594550932578553781679529151916788720705005 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d117 : ∀ X, Inv P X 12289 8192 2 [] [(8191, 4096), (10111, 8192), (541, 512), (127, 64), (103, 64), (61, 32), (43, 32)] 299100229445857192851472940500254720 149628508319991038572619061177465965 → False := by
    refine chunk_sound C [(3914431406159285560098287259463687110365,49153,7825060202762515879380235069367663984640,32768,3,[],[(26161, 16384), (8191, 4096), (10111, 8192), (541, 512), (61, 32), (43, 32)]), (323594550932578553781679529151916788720705005,98305,646880078852438964390557024875243504580689920,65536,3,[],[(69247, 65536), (31231, 16384), (8191, 4096), (10111, 8192), (127, 64), (103, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d115
    · exact d116
  have d118 : ∀ X, Inv P X 98305 65536 3 [] [(69247, 65536), (13183, 8192), (16381, 8192), (127, 64), (79, 64), (61, 32), (43, 32)] 442385655061405486748640162027562864151101440 221297170719954117643071890408309230701059015 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d119 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (131071, 65536), (69247, 65536), (13183, 8192), (15493, 8192), (8191, 4096), (79, 64), (43, 32)] 28752625642245380186811345364119479347029597970791137280 14382907062868472207968000952749784315738396862432885215 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d120 : ∀ X, Inv P X 12289 8192 2 [] [(8191, 4096), (541, 512), (127, 64), (103, 64), (79, 64), (61, 32), (43, 32)] 29578741044883029356356105666560 14798586521609241279064292471315 → False := by
    refine chunk_sound C [(221297170719954117643071890408309230701059015,98305,442385655061405486748640162027562864151101440,65536,3,[],[(69247, 65536), (13183, 8192), (16381, 8192), (127, 64), (79, 64), (61, 32), (43, 32)]), (14382907062868472207968000952749784315738396862432885215,786433,28752625642245380186811345364119479347029597970791137280,524288,3,[],[(524287, 262144), (131071, 65536), (69247, 65536), (13183, 8192), (15493, 8192), (8191, 4096), (79, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d118
    · exact d119
  have d121 : ∀ X, Inv P X 3145729 2097152 3 [] [(524287, 262144), (131071, 65536), (34687, 32768), (1951, 1024), (631, 512), (127, 64), (103, 64), (43, 32)] 19590541981364805901247479289382605506561966080 9799752695043419360722688600351839074275004935 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d122 : ∀ X, Inv P X 1572865 1048576 3 [] [(524287, 262144), (249727, 131072), (131071, 65536), (34687, 32768), (16381, 8192), (5503, 4096), (823, 512), (127, 64), (79, 64)] 4711499116666764405840021708657120861643002772816345343648071680 2356828281848009292206883933910804839542800742351093290465995605 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d123 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (131071, 65536), (34687, 32768), (15607, 8192), (8191, 4096), (5503, 4096), (823, 512), (127, 64), (79, 64)] 17975137027937539699975665778968993642576466444940885360640 8991692805547963613668687113854348393105424028447406667905 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d124 : ∀ X, Inv P X 393217 262144 3 [] [(131071, 65536), (34687, 32768), (15607, 8192), (8191, 4096), (5503, 4096), (823, 512), (127, 64), (79, 64)] 34284853034854010963393527563035952839997227563745280 17150325690982159797341317091315154472846788168402815 → False := by
    refine chunk_sound C [(8991692805547963613668687113854348393105424028447406667905,786433,17975137027937539699975665778968993642576466444940885360640,524288,3,[],[(524287, 262144), (131071, 65536), (34687, 32768), (15607, 8192), (8191, 4096), (5503, 4096), (823, 512), (127, 64), (79, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d123
  have d125 : ∀ X, Inv P X 12289 8192 2 [] [(8191, 4096), (5503, 4096), (1951, 1024), (823, 512), (271, 256), (127, 64), (79, 64)] 483132050343883290566708762031748546560 241701635046142420745566238943015926585 → False := by
    refine chunk_sound C [(2356828281848009292206883933910804839542800742351093290465995605,1572865,4711499116666764405840021708657120861643002772816345343648071680,1048576,3,[],[(524287, 262144), (249727, 131072), (131071, 65536), (34687, 32768), (16381, 8192), (5503, 4096), (823, 512), (127, 64), (79, 64)]), (17150325690982159797341317091315154472846788168402815,393217,34284853034854010963393527563035952839997227563745280,262144,3,[],[(131071, 65536), (34687, 32768), (15607, 8192), (8191, 4096), (5503, 4096), (823, 512), (127, 64), (79, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d122
    · exact d124
  have d126 : ∀ X, Inv P X 3073 2048 2 [] [(1951, 1024), (823, 512), (271, 256), (127, 64), (79, 64), (43, 32)] 10715130880131461799238088785920 5362201743880535051946920617145 → False := by
    refine chunk_sound C [(241701635046142420745566238943015926585,12289,483132050343883290566708762031748546560,8192,2,[],[(8191, 4096), (5503, 4096), (1951, 1024), (823, 512), (271, 256), (127, 64), (79, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d125
  have d127 : ∀ X, Inv P X 385 256 2 [547] [(271, 256), (127, 64), (103, 64), (79, 64), (61, 32), (43, 32)] 6661782588017431585751040 3339535349900344000270865 → False := by
    refine chunk_sound C [(9942207499501361831118398421395,6145,19873216639530785348801758494720,4096,2,[],[(5503, 4096), (541, 512), (127, 64), (103, 64), (79, 64), (61, 32)]), (100526798241291576008683738757642795,49153,200957966658935301447083381898608640,32768,3,[],[(8191, 4096), (6793, 4096), (541, 512), (127, 64), (103, 64), (61, 32)]), (149628508319991038572619061177465965,12289,299100229445857192851472940500254720,8192,2,[],[(8191, 4096), (10111, 8192), (541, 512), (127, 64), (103, 64), (61, 32), (43, 32)]), (14798586521609241279064292471315,12289,29578741044883029356356105666560,8192,2,[],[(8191, 4096), (541, 512), (127, 64), (103, 64), (79, 64), (61, 32), (43, 32)]), (9799752695043419360722688600351839074275004935,3145729,19590541981364805901247479289382605506561966080,2097152,3,[],[(524287, 262144), (131071, 65536), (34687, 32768), (1951, 1024), (631, 512), (127, 64), (103, 64), (43, 32)]), (5362201743880535051946920617145,3073,10715130880131461799238088785920,2048,2,[],[(1951, 1024), (823, 512), (271, 256), (127, 64), (79, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d110
    · exact d112
    · exact d117
    · exact d120
    · exact d121
    · exact d126
  have d128 : ∀ X, Inv P X 402653185 268435456 4 [] [(4194271, 2097152), (2096893, 1048576), (1048573, 524288), (5503, 4096), (823, 512), (487, 256), (127, 64), (67, 64), (5, 4)] 250792631230224145121358095423521900361243958234364461350756084499873792 125453653198843685101756136240746343280849235304718012063191386003984235 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d129 : ∀ X, Inv P X 1572865 1048576 3 [] [(1397761, 1048576), (1048573, 524288), (131071, 65536), (8191, 4096), (823, 512), (487, 256), (67, 64), (5, 4)] 38016141685886179913421731817997597867420364768274636865536 19016780437161308985821050741691058390390506780668708944935 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d130 : ∀ X, Inv P X 1572865 1048576 3 [] [(1397761, 1048576), (1048447, 524288), (524287, 262144), (131071, 65536), (823, 512), (487, 256), (67, 64), (5, 4)] 38011573544913371452913373668540270394746719450003534774272 19014495317922989550805831531971322069354976394272755341965 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d131 : ∀ X, Inv P X 1572865 1048576 3 [] [(1310719, 1048576), (1048447, 524288), (524287, 262144), (131071, 65536), (5503, 4096), (823, 512), (487, 256), (127, 64), (67, 64)] 35644501479356896403509765707487471552240238407903944376320 17830416135957937688233302188109354382775657143477884709235 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d132 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (823, 512), (487, 256), (127, 64), (67, 64), (5, 4)] 25937954448455053582810992991037581514634166272 12974941331736374664519932516884293259858833395 → False := by
    refine chunk_sound C [(125453653198843685101756136240746343280849235304718012063191386003984235,402653185,250792631230224145121358095423521900361243958234364461350756084499873792,268435456,4,[],[(4194271, 2097152), (2096893, 1048576), (1048573, 524288), (5503, 4096), (823, 512), (487, 256), (127, 64), (67, 64), (5, 4)]), (19016780437161308985821050741691058390390506780668708944935,1572865,38016141685886179913421731817997597867420364768274636865536,1048576,3,[],[(1397761, 1048576), (1048573, 524288), (131071, 65536), (8191, 4096), (823, 512), (487, 256), (67, 64), (5, 4)]), (19014495317922989550805831531971322069354976394272755341965,1572865,38011573544913371452913373668540270394746719450003534774272,1048576,3,[],[(1397761, 1048576), (1048447, 524288), (524287, 262144), (131071, 65536), (823, 512), (487, 256), (67, 64), (5, 4)]), (17830416135957937688233302188109354382775657143477884709235,1572865,35644501479356896403509765707487471552240238407903944376320,1048576,3,[],[(1310719, 1048576), (1048447, 524288), (524287, 262144), (131071, 65536), (5503, 4096), (823, 512), (487, 256), (127, 64), (67, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d128
    · exact d129
    · exact d130
    · exact d131
  have d133 : ∀ X, Inv P X 196609 131072 3 [] [(131071, 65536), (8191, 4096), (5503, 4096), (823, 512), (487, 256), (127, 64), (67, 64), (5, 4)] 49472721955213648954030977232051051167744 24747783812561392261337650021618489987085 → False := by
    refine chunk_sound C [(12974941331736374664519932516884293259858833395,786433,25937954448455053582810992991037581514634166272,524288,3,[],[(524287, 262144), (131071, 65536), (8191, 4096), (5503, 4096), (823, 512), (487, 256), (127, 64), (67, 64), (5, 4)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d132
  have d134 : ∀ X, Inv P X 196609 131072 3 [] [(8191, 4096), (5503, 4096), (823, 512), (487, 256), (127, 64), (67, 64), (5, 4)] 377446914331158820755241220337303552 188812047001711990152952598375067635 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d135 : ∀ X, Inv P X 6145 4096 2 [] [(5503, 4096), (823, 512), (487, 256), (127, 64), (67, 64), (5, 4)] 46075062784565285736723781779456 23051159443500426096075277545485 → False := by
    refine chunk_sound C [(24747783812561392261337650021618489987085,196609,49472721955213648954030977232051051167744,131072,3,[],[(131071, 65536), (8191, 4096), (5503, 4096), (823, 512), (487, 256), (127, 64), (67, 64), (5, 4)]), (188812047001711990152952598375067635,196609,377446914331158820755241220337303552,131072,3,[],[(8191, 4096), (5503, 4096), (823, 512), (487, 256), (127, 64), (67, 64), (5, 4)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d133
    · exact d134
  have d136 : ∀ X, Inv P X 98305 65536 3 [] [(38953, 32768), (8191, 4096), (823, 512), (127, 64), (67, 64), (43, 32)] 506795596156831613589042313452379839072829440 253517257918551276505921893199287208409271155 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d137 : ∀ X, Inv P X 98305 65536 3 [] [(34303, 32768), (19477, 16384), (8191, 4096), (823, 512), (127, 64), (43, 32)] 446298611967036804244968617360744416479805440 223253728811133017687537255215648322595518405 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d138 : ∀ X, Inv P X 12289 8192 2 [] [(8191, 4096), (823, 512), (487, 256), (127, 64), (67, 64), (43, 32), (5, 4)] 68576837632841355515123768229888 34310748137690712366518734940045 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d139 : ∀ X, Inv P X 6145 4096 2 [] [(823, 512), (487, 256), (127, 64), (67, 64), (43, 32), (5, 4)] 8371196000102704530654756864 4188835079683886261325690995 → False := by
    refine chunk_sound C [(253517257918551276505921893199287208409271155,98305,506795596156831613589042313452379839072829440,65536,3,[],[(38953, 32768), (8191, 4096), (823, 512), (127, 64), (67, 64), (43, 32)]), (223253728811133017687537255215648322595518405,98305,446298611967036804244968617360744416479805440,65536,3,[],[(34303, 32768), (19477, 16384), (8191, 4096), (823, 512), (127, 64), (43, 32)]), (34310748137690712366518734940045,12289,68576837632841355515123768229888,8192,2,[],[(8191, 4096), (823, 512), (487, 256), (127, 64), (67, 64), (43, 32), (5, 4)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d136
    · exact d137
    · exact d138
  have d140 : ∀ X, Inv P X 49153 32768 3 [] [(15583, 8192), (8191, 4096), (6871, 4096), (127, 64), (103, 64), (67, 64)] 7664975728781391405970986671231320719360 3834374569745659121994799596444469739105 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d141 : ∀ X, Inv P X 12289 8192 2 [] [(8191, 4096), (6871, 4096), (487, 256), (127, 64), (103, 64), (67, 64)] 491849058571701193914976044098519040 246061385467859790925675389619743935 → False := by
    refine chunk_sound C [(3834374569745659121994799596444469739105,49153,7664975728781391405970986671231320719360,32768,3,[],[(15583, 8192), (8191, 4096), (6871, 4096), (127, 64), (103, 64), (67, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d140
  have d142 : ∀ X, Inv P X 1572865 1048576 3 [] [(524287, 262144), (274423, 262144), (131071, 65536), (13183, 8192), (15583, 8192), (16381, 8192), (859, 512), (127, 64)] 155843411652832502085341294309310107634237645657466441678077296640 77957438851484460116815990759197853251580311557860386116224845245 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d143 : ∀ X, Inv P X 12289 8192 2 [] [(8191, 4096), (859, 512), (487, 256), (127, 64), (103, 64), (67, 64)] 71572913063402385610444709560320 35811582807140123843061474256985 → False := by
    refine chunk_sound C [(77957438851484460116815990759197853251580311557860386116224845245,1572865,155843411652832502085341294309310107634237645657466441678077296640,1048576,3,[],[(524287, 262144), (274423, 262144), (131071, 65536), (13183, 8192), (15583, 8192), (16381, 8192), (859, 512), (127, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d142
  have d144 : ∀ X, Inv P X 6291457 4194304 3 [] [(4194271, 2097152), (524287, 262144), (524221, 262144), (40903, 32768), (487, 256), (127, 64), (103, 64), (67, 64), (43, 32)] 2257490014308898762591405970052761443651643073475401976239650496986480640 1129261265378217742644698552311822104586447789218350990920107443118895235 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d145 : ∀ X, Inv P X 3145729 2097152 3 [] [(1605151, 1048576), (1048573, 524288), (262111, 131072), (131071, 65536), (40903, 32768), (127, 64), (67, 64), (43, 32)] 1728101522873551293824411119325620764831409841447643464536949707065262080 864446447651298768219656878455976646282207738642857713924008564456557955 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d146 : ∀ X, Inv P X 393217 262144 3 [] [(262111, 131072), (131071, 65536), (40903, 32768), (487, 256), (127, 64), (103, 64), (67, 64), (43, 32)] 1958321924606793722998832561755710977832457160538193920 979612775443229224544960862905514805695362142461487455 → False := by
    refine chunk_sound C [(1129261265378217742644698552311822104586447789218350990920107443118895235,6291457,2257490014308898762591405970052761443651643073475401976239650496986480640,4194304,3,[],[(4194271, 2097152), (524287, 262144), (524221, 262144), (40903, 32768), (487, 256), (127, 64), (103, 64), (67, 64), (43, 32)]), (864446447651298768219656878455976646282207738642857713924008564456557955,3145729,1728101522873551293824411119325620764831409841447643464536949707065262080,2097152,3,[],[(1605151, 1048576), (1048573, 524288), (262111, 131072), (131071, 65536), (40903, 32768), (127, 64), (67, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d144
    · exact d145
  have d147 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (210943, 131072), (131071, 65536), (40903, 32768), (8191, 4096), (487, 256), (127, 64), (67, 64), (43, 32)] 826293386020359178584823564534273455693476644143299580395520 413336159928753008337972190481102624649317649840993361727105 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d148 : ∀ X, Inv P X 196609 131072 3 [] [(131071, 65536), (40903, 32768), (8191, 4096), (487, 256), (127, 64), (103, 64), (67, 64), (43, 32)] 7471317317050702459249605366239283122605821788160 3737396658069402751296057254008854285761994507905 → False := by
    refine chunk_sound C [(979612775443229224544960862905514805695362142461487455,393217,1958321924606793722998832561755710977832457160538193920,262144,3,[],[(262111, 131072), (131071, 65536), (40903, 32768), (487, 256), (127, 64), (103, 64), (67, 64), (43, 32)]), (413336159928753008337972190481102624649317649840993361727105,786433,826293386020359178584823564534273455693476644143299580395520,524288,3,[],[(524287, 262144), (210943, 131072), (131071, 65536), (40903, 32768), (8191, 4096), (487, 256), (127, 64), (67, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d146
    · exact d147
  have d149 : ∀ X, Inv P X 3145729 2097152 3 [] [(1048573, 524288), (131071, 65536), (34303, 32768), (8191, 4096), (5113, 4096), (487, 256), (127, 64), (103, 64), (43, 32)] 3444650532898550469154510166830563966346741777215178848337920 1723113536031574277645189334692169769929829883006970482784155 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d150 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (131071, 65536), (34303, 32768), (8191, 4096), (5113, 4096), (487, 256), (127, 64), (103, 64), (43, 32)] 3285081008015219211190159365796371039475270011668398080 1643293825066613652692935384271929345815532044985871735 → False := by
    refine chunk_sound C [(1723113536031574277645189334692169769929829883006970482784155,3145729,3444650532898550469154510166830563966346741777215178848337920,2097152,3,[],[(1048573, 524288), (131071, 65536), (34303, 32768), (8191, 4096), (5113, 4096), (487, 256), (127, 64), (103, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d149
  have d151 : ∀ X, Inv P X 196609 131072 3 [] [(34303, 32768), (8191, 4096), (5113, 4096), (487, 256), (127, 64), (103, 64), (43, 32)] 47804220346955396397827416742749789256417280 23913300492325084667654272831110831899848055 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d152 : ∀ X, Inv P X 49153 32768 3 [] [(8191, 4096), (5113, 4096), (487, 256), (127, 64), (103, 64), (67, 64), (43, 32)] 1393546535300705352082189154114674360320 697119799793752286029043314902802434185 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d153 : ∀ X, Inv P X 24577 16384 2 [] [(8191, 4096), (5113, 4096), (487, 256), (127, 64), (103, 64), (67, 64), (43, 32)] 1393546535300705352082189154114674360320 697119799793752286029043314902802434185 → False := by
    refine chunk_sound C [(3737396658069402751296057254008854285761994507905,196609,7471317317050702459249605366239283122605821788160,131072,3,[],[(131071, 65536), (40903, 32768), (8191, 4096), (487, 256), (127, 64), (103, 64), (67, 64), (43, 32)]), (1643293825066613652692935384271929345815532044985871735,786433,3285081008015219211190159365796371039475270011668398080,524288,3,[],[(524287, 262144), (131071, 65536), (34303, 32768), (8191, 4096), (5113, 4096), (487, 256), (127, 64), (103, 64), (43, 32)]), (23913300492325084667654272831110831899848055,196609,47804220346955396397827416742749789256417280,131072,3,[],[(34303, 32768), (8191, 4096), (5113, 4096), (487, 256), (127, 64), (103, 64), (43, 32)]), (697119799793752286029043314902802434185,49153,1393546535300705352082189154114674360320,32768,3,[],[(8191, 4096), (5113, 4096), (487, 256), (127, 64), (103, 64), (67, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d148
    · exact d150
    · exact d151
    · exact d152
  have d154 : ∀ X, Inv P X 196609 131072 3 [] [(131071, 65536), (34303, 32768), (8191, 4096), (5503, 4096), (2557, 2048), (487, 256), (127, 64), (103, 64)] 6743632070847872896455771912563663448827504885760 3373415640365531991418940916866544640571337619055 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d155 : ∀ X, Inv P X 6145 4096 2 [] [(5503, 4096), (2557, 2048), (487, 256), (127, 64), (103, 64), (67, 64)] 183083511616183302391517567055298560 91599733897329433786005924557213585 → False := by
    refine chunk_sound C [(3373415640365531991418940916866544640571337619055,196609,6743632070847872896455771912563663448827504885760,131072,3,[],[(131071, 65536), (34303, 32768), (8191, 4096), (5503, 4096), (2557, 2048), (487, 256), (127, 64), (103, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d154
  have d156 : ∀ X, Inv P X 12289 8192 2 [] [(8191, 4096), (2143, 2048), (1279, 1024), (487, 256), (127, 64), (103, 64), (43, 32)] 228394159044367947533087936442531840 114267590083052321328376793488413755 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d157 : ∀ X, Inv P X 1537 1024 2 [] [(1279, 1024), (487, 256), (127, 64), (103, 64), (67, 64), (43, 32)] 13003799611810026455386030080 6509744917273014007576620635 → False := by
    refine chunk_sound C [(697119799793752286029043314902802434185,24577,1393546535300705352082189154114674360320,16384,2,[],[(8191, 4096), (5113, 4096), (487, 256), (127, 64), (103, 64), (67, 64), (43, 32)]), (91599733897329433786005924557213585,6145,183083511616183302391517567055298560,4096,2,[],[(5503, 4096), (2557, 2048), (487, 256), (127, 64), (103, 64), (67, 64)]), (114267590083052321328376793488413755,12289,228394159044367947533087936442531840,8192,2,[],[(8191, 4096), (2143, 2048), (1279, 1024), (487, 256), (127, 64), (103, 64), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d153
    · exact d155
    · exact d156
  have d158 : ∀ X, Inv P X 769 512 2 [] [(127, 64), (103, 64), (67, 64), (61, 32), (43, 32), (5, 4)] 20818070587554473705472 10451159252805971694995 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d159 : ∀ X, Inv P X 393217 262144 3 [] [(131071, 65536), (5503, 4096), (3967, 2048), (2143, 2048), (127, 64), (103, 64), (157, 128)] 26048376304009414681848436504182537584640 13030223691794650474471373904945180509405 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d160 : ∀ X, Inv P X 393217 262144 3 [] [(131071, 65536), (16381, 8192), (3967, 2048), (2143, 2048), (127, 64), (103, 64), (157, 128), (43, 32)] 635124838120606111729177431533422631756759040 317709129633419116070904394421080365757604585 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d161 : ∀ X, Inv P X 196609 131072 3 [] [(131071, 65536), (52321, 32768), (8191, 4096), (3967, 2048), (2143, 2048), (157, 128), (43, 32)] 53069800303515375815386606787007769143956031406080 26547257433558557502208276743375883762493117095085 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d162 : ∀ X, Inv P X 12289 8192 2 [] [(8191, 4096), (3967, 2048), (2143, 2048), (127, 64), (103, 64), (157, 128), (43, 32)] 295789156795165046805146671786229760 147973065710260924797001514514172835 → False := by
    refine chunk_sound C [(317709129633419116070904394421080365757604585,393217,635124838120606111729177431533422631756759040,262144,3,[],[(131071, 65536), (16381, 8192), (3967, 2048), (2143, 2048), (127, 64), (103, 64), (157, 128), (43, 32)]), (26547257433558557502208276743375883762493117095085,196609,53069800303515375815386606787007769143956031406080,131072,3,[],[(131071, 65536), (52321, 32768), (8191, 4096), (3967, 2048), (2143, 2048), (157, 128), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d160
    · exact d161
  have d163 : ∀ X, Inv P X 196609 131072 3 [] [(131071, 65536), (8191, 4096), (7873, 4096), (5503, 4096), (2143, 2048), (103, 64), (157, 128)] 423442405197977045068128183811991330975907840 211819943702789167777297207269728063972553245 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d164 : ∀ X, Inv P X 12289 8192 2 [] [(8191, 4096), (5503, 4096), (2143, 2048), (127, 64), (103, 64), (157, 128), (31, 16)] 410288185232003129439396996348641280 205267401210881237498840265785604515 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d165 : ∀ X, Inv P X 3073 2048 2 [] [(2143, 2048), (127, 64), (103, 64), (157, 128), (31, 16), (43, 32)] 9099565222806778163452968960 4553900582942621912089643555 → False := by
    refine chunk_sound C [(13030223691794650474471373904945180509405,393217,26048376304009414681848436504182537584640,262144,3,[],[(131071, 65536), (5503, 4096), (3967, 2048), (2143, 2048), (127, 64), (103, 64), (157, 128)]), (147973065710260924797001514514172835,12289,295789156795165046805146671786229760,8192,2,[],[(8191, 4096), (3967, 2048), (2143, 2048), (127, 64), (103, 64), (157, 128), (43, 32)]), (211819943702789167777297207269728063972553245,196609,423442405197977045068128183811991330975907840,131072,3,[],[(131071, 65536), (8191, 4096), (7873, 4096), (5503, 4096), (2143, 2048), (103, 64), (157, 128)]), (205267401210881237498840265785604515,12289,410288185232003129439396996348641280,8192,2,[],[(8191, 4096), (5503, 4096), (2143, 2048), (127, 64), (103, 64), (157, 128), (31, 16)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d159
    · exact d162
    · exact d163
    · exact d164
  have d166 : ∀ X, Inv P X 786433 524288 3 [] [(524287, 262144), (34303, 32768), (8191, 4096), (7933, 4096), (5503, 4096), (5023, 4096), (127, 64), (103, 64)] 544367766720928933287027711937767899429279162821509120 272308901632059823773619950097544011742030678203271465 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d167 : ∀ X, Inv P X 98305 65536 3 [] [(63463, 32768), (8191, 4096), (5503, 4096), (5023, 4096), (127, 64), (103, 64), (67, 64)] 1920901791994753714713583614756061401906507939840 960906749459873169669406721874994489474492452095 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d168 : ∀ X, Inv P X 49153 32768 3 [] [(8191, 4096), (7933, 4096), (5503, 4096), (5023, 4096), (127, 64), (103, 64), (67, 64)] 30267581494938133661817465252049372902850560 15141212193874748588459523216283416943329065 → False := by
    refine chunk_sound C [(960906749459873169669406721874994489474492452095,98305,1920901791994753714713583614756061401906507939840,65536,3,[],[(63463, 32768), (8191, 4096), (5503, 4096), (5023, 4096), (127, 64), (103, 64), (67, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d167
  have d169 : ∀ X, Inv P X 3073 2048 2 [] [(127, 64), (103, 64), (157, 128), (67, 64), (31, 16), (43, 32)] 4244200197204653994147840 2125011937910696179229885 → False := by
    refine chunk_sound C [(272308901632059823773619950097544011742030678203271465,786433,544367766720928933287027711937767899429279162821509120,524288,3,[],[(524287, 262144), (34303, 32768), (8191, 4096), (7933, 4096), (5503, 4096), (5023, 4096), (127, 64), (103, 64)]), (15141212193874748588459523216283416943329065,49153,30267581494938133661817465252049372902850560,32768,3,[],[(8191, 4096), (7933, 4096), (5503, 4096), (5023, 4096), (127, 64), (103, 64), (67, 64)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d166
    · exact d168
  have d170 : ∀ X, Inv P X 49 32 1 [137, 547] [(31, 16), (43, 32), (13, 8), (5, 4), (17, 16)] 370933934063616 195487450243085 → False := by
    refine chunk_sound C [(9909466265006686563185,385,19767158370394271907840,256,2,[547],[(157, 128), (67, 64), (61, 32), (43, 32), (13, 8)]), (8015937679336619067035,1537,16013900451964979773440,1024,2,[],[(127, 64), (67, 64), (79, 64), (61, 32), (43, 32), (13, 8)]), (15233955601428189791165,193,30232124566485357035520,128,2,[547],[(103, 64), (157, 128), (61, 32), (43, 32), (17, 16)]), (1593282588635464121527287155,385,3177926516891546306079621120,256,2,[547],[(271, 256), (313, 256), (127, 64), (61, 32), (43, 32), (13, 8)]), (3339535349900344000270865,385,6661782588017431585751040,256,2,[547],[(271, 256), (127, 64), (103, 64), (79, 64), (61, 32), (43, 32)]), (23051159443500426096075277545485,6145,46075062784565285736723781779456,4096,2,[],[(5503, 4096), (823, 512), (487, 256), (127, 64), (67, 64), (5, 4)]), (4188835079683886261325690995,6145,8371196000102704530654756864,4096,2,[],[(823, 512), (487, 256), (127, 64), (67, 64), (43, 32), (5, 4)]), (246061385467859790925675389619743935,12289,491849058571701193914976044098519040,8192,2,[],[(8191, 4096), (6871, 4096), (487, 256), (127, 64), (103, 64), (67, 64)]), (35811582807140123843061474256985,12289,71572913063402385610444709560320,8192,2,[],[(8191, 4096), (859, 512), (487, 256), (127, 64), (103, 64), (67, 64)]), (6509744917273014007576620635,1537,13003799611810026455386030080,1024,2,[],[(1279, 1024), (487, 256), (127, 64), (103, 64), (67, 64), (43, 32)]), (10451159252805971694995,769,20818070587554473705472,512,2,[],[(127, 64), (103, 64), (67, 64), (61, 32), (43, 32), (5, 4)]), (4553900582942621912089643555,3073,9099565222806778163452968960,2048,2,[],[(2143, 2048), (127, 64), (103, 64), (157, 128), (31, 16), (43, 32)]), (2125011937910696179229885,3073,4244200197204653994147840,2048,2,[],[(127, 64), (103, 64), (157, 128), (67, 64), (31, 16), (43, 32)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d76
    · exact d91
    · exact d96
    · exact d109
    · exact d127
    · exact d135
    · exact d139
    · exact d141
    · exact d143
    · exact d157
    · exact d158
    · exact d165
    · exact d169
  have d171 : ∀ X, Inv P X 98305 65536 3 [] [(15583, 8192), (20023, 16384), (16381, 8192), (2143, 2048), (823, 512), (127, 64), (11, 8)] 169768574850079825720504352833960492477493074231075799040 84925177355544160958716962511950006500618160631320918185 → False := by
    refine chunk_sound C [] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    exact fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil
  have d172 : ∀ X, Inv P X 13 8 1 [17, 23, 137, 547] [(5, 4), (7, 4), (11, 8), (17, 16)] 18817671168 11280942365 → False := by
    refine chunk_sound C [(2786392764155,25,5268947927040,16,1,[137, 547],[(13, 8), (19, 16), (11, 8), (17, 16)]), (214337904935,25,376353423360,16,1,[137, 547],[(19, 16), (7, 4), (11, 8), (17, 16)]), (195487450243085,49,370933934063616,32,1,[137, 547],[(31, 16), (43, 32), (13, 8), (5, 4), (17, 16)]), (84925177355544160958716962511950006500618160631320918185,98305,169768574850079825720504352833960492477493074231075799040,65536,3,[],[(15583, 8192), (20023, 16384), (16381, 8192), (2143, 2048), (823, 512), (127, 64), (11, 8)])] ?_ 1000 _ _ _ _ _ _ _ (by decide) (by decide +kernel)
    intro Pi N S PN fu F OQ h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · exact d64
    · exact d75
    · exact d170
    · exact d171
  exact d172


end OMA.OddBothSearch
section
namespace MathFleet.W99.NextEleven
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow three_dvd_two_pow_add_one)
open OMA.OddBothSearch

theorem seventeen_impossible {a : ℕ} {P : Finset ℕ} (ha : 256 ≤ a) (hodd : a%2=1)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23,137,547} : Finset ℕ))
    (E : (2^a+1)*256*(∏ p ∈ P,(p+1)) = 2^(a+1)*243*(∏ p ∈ P,p))
    (h5 : 5 ∈ P) (h7 : 7 ∈ P) (h11 : 11 ∈ P) (h17 : 17 ∈ P) : False := by
  obtain ⟨good,h3⟩ := restored_primes hP
  have hfull : (2^a+1)*(1+3^7)*(∏ p ∈ restore P,(p+1)) =
      2^(a+1)*3^7*(∏ p ∈ restore P,p) := restored_balance hP E
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h hx =>
    h (Finset.mem_singleton.mp hx)
  obtain ⟨s1, _, s3, _, _, s6, _, s8⟩ :=
    facts good (prime_dvd_prime_pow (z := 3) (e := 7) (by decide)) hfull
  have h547 := s8 547 prime_547 (by decide) (hn3 (by decide)) ⟨4,rfl⟩
  have led : ¬ 3^7 ∣ ∏ p ∈ restore P,(p+1) := by
    intro h
    have hm := Nat.mul_dvd_mul (three_dvd_two_pow_add_one hodd) h
    have h8 : 3^7*3 ∣ (2^a+1)*(1+3^7)*(∏ p ∈ restore P,(p+1)) := by
      convert Nat.dvd_mul_right_of_dvd hm (1+3^7) using 1 <;> ring
    rw [hfull,show 2^(a+1)*3^7*(∏ p ∈ restore P,p) =
      3^7*(2^(a+1)*(∏ p ∈ restore P,p)) by ring] at h8
    have hh := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3^7) h8
    rcases Nat.prime_three.dvd_mul.mp hh with hd | hd
    · exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)
    · obtain ⟨p,hp,hd⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp hd
      exact h3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three (good p hp).1).mp hd).symm ▸ hp)
  have C : Ctx (restore P) a :=
    { hP := good
      hz := h3
      E := hfull
      s1 := fun c hc hc2 hc3 => s1 c hc hc2 (hn3 hc3)
      s3 := fun c hc hc2 hc3 => s3 c hc hc2 (hn3 hc3)
      s6 := fun c hc hc2 hc3 => s6 c hc hc2 (hn3 hc3)
      hc547 := h547
      hc5 := h547
      led := led
      hm := ha }
  apply root_false C x0
  apply inv_root C _ (by decide +kernel) _ (by decide) (by decide)
  · intro x hx
    simp only [x0,List.mem_cons,List.not_mem_nil,or_false] at hx
    simp only [restore,Finset.mem_insert]
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
  · intro p hp hlt
    have hpr := (good p hp).1
    have hn2 := (good p hp).2
    interval_cases p <;> first | decide | exact absurd hpr (by decide) | exact False.elim (h3 hp) | exact False.elim (hn2 rfl)

end MathFleet.W99.NextEleven

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R3_H3_R2_H2_R1.H1 := by
  intro a P _prime large hp eq _floor hmod pos neg h17
  have ha : 256 ≤ a := Nat.le_trans (by decide : 256 ≤ 2^80) large.le
  have ho : a%2=1 := by omega
  exact MathFleet.W99.NextEleven.seventeen_impossible ha ho hp eq
    (pos (by decide)) (pos (by decide)) (pos (by decide)) h17