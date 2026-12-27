import OMAReductions.R_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1

-- Credit: @inho6019-star

/-!
Finite case n=4, k=6 only. Not a proof of the universal H2.
Candidate word found by independent AI-assisted research.
Prior art: yaosio/open-math-agents, cs-open-research, research/cs/
de-bruijn-minimum-discrepancy/{FiniteBalance,PackedAny}.lean.
These files already use inverse windows and bounded prefix potentials. The
interface below works on ordinary finite tables, independent of a packing format.
-/
namespace DotDBWitness
open OMA.S_de_bruijn_minimum_discrepancy
open OMA.R_de_bruijn_minimum_discrepancy_R2 (occ_succ)

/-- An actual nonempty period is necessary to define a cyclic array. -/
def residue {q : ℕ} (hq : 0 < q) (i : ℕ) : Fin q := ⟨i % q, Nat.mod_lt _ hq⟩

def next {q : ℕ} (hq : 0 < q) (i : Fin q) : Fin q := residue hq (i.val + 1)

theorem next_residue {q : ℕ} (hq : 0 < q) (i : ℕ) :
    next hq (residue hq i) = residue hq (i + 1) := by
  apply Fin.ext
  exact Nat.mod_add_mod i q 1

/-- Little-endian base-k encoding; no injectivity proof for this implementation
is required, since the certificate explicitly supplies its inverse on windows. -/
def code {n k : ℕ} (v : Fin n → Fin k) : ℕ :=
  (List.ofFn v).foldr (fun a acc => a.val + k * acc) 0

def indicator {k : ℕ} (c a : Fin k) : ℤ := if c = a then 1 else 0

private theorem cast_indicator {k : ℕ} (c a : Fin k) :
    ((if c = a then 1 else 0 : ℕ) : ℤ) = indicator c a := by
  by_cases h : c = a <;> simp [indicator, h]

private theorem telescopes {k : ℕ} (w : ℕ → Fin k) (P : ℕ → Fin k → ℤ)
    (step : ∀ i a b, (P (i+1) a - P (i+1) b) - (P i a - P i b)
      = indicator (w i) a - indicator (w i) b)
    (s L : ℕ) (a b : Fin k) :
    (occ w a s L : ℤ) - (occ w b s L : ℤ)
      = (P (s+L) a - P (s+L) b) - (P s a - P s b) := by
  induction L with
  | zero => simp [occ]
  | succ L ih =>
    have d := step (s+L) a b
    change (occ w a s (L+1) : ℤ) - (occ w b s (L+1) : ℤ) = _
    rw [occ_succ w a s L, occ_succ w b s L,
      show s + (L + 1) = (s + L) + 1 by omega]
    simp only [Int.natCast_add, cast_indicator]
    omega

/-- The three finite checks: (1) each window points back to its index,
(2) each column of P steps by an indicator minus the common reference
letter-0 indicator, including the last-to-first step, and (3) every pair
potential lies in an interval of width n at *every* residue. -/
theorem of_tables {n k : ℕ} (hk : 0 < k)
    (letters : Fin (k^n) → Fin k) (inverse : ℕ → ℕ)
    (P : Fin (k^n) → Fin k → ℤ) (lower : Fin k → Fin k → ℤ)
    (win : ∀ i : Fin (k^n),
      inverse (code (fun t : Fin n =>
        letters (residue (Nat.pow_pos hk) (i.val + t.val)))) = i.val)
    (step : ∀ (i : Fin (k^n)) (a : Fin k),
      P (next (Nat.pow_pos hk) i) a - P i a =
        indicator (letters i) a - (if (letters i).val = 0 then (1 : ℤ) else 0))
    (band : ∀ (i : Fin (k^n)) (a b : Fin k),
      lower a b ≤ P i a - P i b ∧ P i a - P i b ≤ lower a b + (n : ℤ)) :
    ∃ w : ℕ → Fin k, IsDeBruijn n k w ∧
      ∀ s L (a b : Fin k), L ≤ k^n → occ w a s L ≤ occ w b s L + n := by
  let hq : 0 < k^n := Nat.pow_pos hk
  let w : ℕ → Fin k := fun i => letters (residue hq i)
  let Q : ℕ → Fin k → ℤ := fun i => P (residue hq i)
  refine ⟨w, ⟨?_, ?_⟩, ?_⟩
  · intro i
    apply congrArg letters
    apply Fin.ext
    exact Nat.add_mod_right i (k^n)
  · intro i j hi hj heq
    have hw : (fun t : Fin n => w (i + t.val)) =
        (fun t : Fin n => w (j + t.val)) :=
      funext (fun t => heq t.val t.isLt)
    have E := congrArg (fun f : Fin n → Fin k => inverse (code f)) hw
    exact (win ⟨i, hi⟩).symm.trans (E.trans (win ⟨j, hj⟩))
  · intro s L a b _hL
    have single (i : ℕ) (x : Fin k) :
        Q (i+1) x - Q i x =
          indicator (w i) x - (if (w i).val = 0 then (1 : ℤ) else 0) := by
      simpa only [Q, w, next_residue] using step (residue hq i) x
    have diff (i : ℕ) (x y : Fin k) :
        (Q (i+1) x - Q (i+1) y) - (Q i x - Q i y) =
          indicator (w i) x - indicator (w i) y := by
      have ex := single i x
      have ey := single i y
      omega
    have tel := telescopes w Q diff s L a b
    have lo : lower a b ≤ Q s a - Q s b := (band (residue hq s) a b).1
    have hi : Q (s+L) a - Q (s+L) b ≤ lower a b + (n : ℤ) :=
      (band (residue hq (s+L)) a b).2
    omega

end DotDBWitness


namespace DotDBConcrete
open DotDBWitness
open OMA.S_de_bruijn_minimum_discrepancy
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private inductive Table
  | leaf : Nat → Table
  | node : Nat → Table → Table → Table
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def readTable (d : Table) (width i : Nat) : Nat :=
  match d with
  | .leaf x => (x >>> (i*width)) % (2^width)
  | .node m a b => if i < m then readTable a width i else readTable b width (i-m)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def lettersData : Table := (.node 648 (.node 324 (.node 162 (.node 81 (.node 40 (.node 20 (.leaf 0x54029d8a466b400) (.leaf 0x29986070d0d4a29)) (.node 20 (.leaf 0x56068d052b2b4c4) (.leaf 0x125808574c910759))) (.node 40 (.node 20 (.leaf 0x816e8925b5c413) (.leaf 0x2ec12375d48424a)) (.node 20 (.leaf 0x8e321c541a48495) (.leaf 0x275a801aaa055708)))) (.node 81 (.node 40 (.node 20 (.leaf 0x86131a4c5a282e4) (.leaf 0x8c74382815368c)) (.node 20 (.leaf 0xb4012b2e551aa51) (.leaf 0x54242eb128652889))) (.node 40 (.node 20 (.leaf 0x418ac512a65188b) (.leaf 0x2d242966088c363)) (.node 20 (.leaf 0x90274d488ae511d) (.leaf 0x3a4a49426b020ad9))))) (.node 162 (.node 81 (.node 40 (.node 20 (.leaf 0x41225d024aeb900) (.leaf 0xac991276d88464b)) (.node 20 (.leaf 0x120b6d4a425b000) (.leaf 0x38d872504aa922d9))) (.node 40 (.node 20 (.leaf 0x60b0d4d22ad840) (.leaf 0xa8b4543298c261d)) (.node 20 (.leaf 0x4d422994069d160) (.leaf 0x110c663899b5010b)))) (.node 81 (.node 40 (.node 20 (.leaf 0x6db2a4068a8555a) (.leaf 0x522369080a4d814)) (.node 20 (.leaf 0x6da109497024db) (.leaf 0x4323848685acc513))) (.node 40 (.node 20 (.leaf 0x2cb110a2d54229b) (.leaf 0x8182d440d6418ac)) (.node 20 (.leaf 0x26549ab410ac763) (.leaf 0x550aa4102c6d3908)))))) (.node 324 (.node 162 (.node 81 (.node 40 (.node 20 (.leaf 0x4c851536c02365a) (.leaf 0x1b25448d768823)) (.node 20 (.leaf 0x35050b6c48ada60) (.leaf 0x452d6e2829a62019))) (.node 40 (.node 20 (.leaf 0xada50134801366a) (.leaf 0x52535c0116688a3)) (.node 20 (.leaf 0x34b090659422ae8) (.leaf 0x185072d0c2acd914)))) (.node 81 (.node 40 (.node 20 (.leaf 0x8e5218143aac851) (.leaf 0x2285436ac45170a)) (.node 20 (.leaf 0x553a8c06171a8c5) (.leaf 0x36e486d6140cd280))) (.node 40 (.node 20 (.leaf 0x903b4a4112680a5) (.leaf 0x6c20a926041b754)) (.node 20 (.leaf 0x1693124cbb6410d) (.leaf 0x270106c293958620))))) (.node 162 (.node 81 (.node 40 (.node 20 (.leaf 0x22c551a8a06571d) (.leaf 0xb54aa98427188c3)) (.node 20 (.leaf 0x91dad200924089b) (.leaf 0x52e24096404ab764))) (.node 40 (.node 20 (.leaf 0x152aad44031b825) (.leaf 0x34d094a5b8e4609)) (.node 20 (.leaf 0x89465b4202e9102) (.leaf 0x162a8206e9502b4d)))) (.node 81 (.node 40 (.node 20 (.leaf 0x41aac112c653888) (.leaf 0x2c192c253408b65)) (.node 20 (.leaf 0x72ca5300876589a) (.leaf 0x48d120a165a98443))) (.node 40 (.node 20 (.leaf 0xa8946ca134d82a5) (.leaf 0x45232d8c061b164)) (.node 20 (.leaf 0x69515aa210ccb01) (.leaf 0x1648895aec313858)))))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def inverseData : Table := (.node 648 (.node 324 (.node 162 (.node 81 (.node 40 (.node 20 (.leaf 0x589365b237c5bb0397a84913108e8700e7f9278b58d855ab7a8796c) (.leaf 0x93a995e2a7d7689ecb50bb400ccc6b94c518fd8e913328464d561c3)) (.node 20 (.leaf 0x89428c2fa58a1b1ac48cc001a0c272cb55c69c2099887f70c242c78) (.leaf 0x2397052ac24219728e7430a0243cf0d290970fe7b9e8490844935ad1a5))) (.node 40 (.node 20 (.leaf 0x5fc7e54aabd6da4a5f32dc98c140d5c0d87a8403d15361b10c632f4) (.leaf 0x456daa75b0a1c6b0def1027713618ea5a66b16d31b1b6c6e6da5b7b)) (.node 20 (.leaf 0x660504d432231a6484201d18118a54392690aae6b47d03070a7c035) (.leaf 0x3045dcfd68410c486e8cf09d104c19e7713253b19222c4c76ce264d83d)))) (.node 81 (.node 40 (.node 20 (.leaf 0x14a2f60e4761ac3ed0b8e629616838ab61da5f08d88a516a6cad3e1) (.leaf 0x2613ccb49003d11a05d42d3747ad659c822404cffb504803f59934d)) (.node 20 (.leaf 0x4f8fdcca40f848b7cbcc834508f9d98a896534d3d3db3446f423120) (.leaf 0x5093c511a4e0859528b2763364c8a59f387b18e80de224e8d92d938a7e))) (.node 40 (.node 20 (.leaf 0x73013432bfa7f30be8522d0f92ddfc4847b8486171c969d1dcbe88b) (.leaf 0x6fe9bcb30af760c9dcb9504285c0abc1209861d5448a27d33432380)) (.node 20 (.leaf 0x27b389c2ccc1ecd06723291932d1833240c6f49b30dc3fa4dd60ae2) (.leaf 0x199072240c32810232fcf933c54e6d22f00c8e28de448249420bc70bbf))))) (.node 162 (.node 81 (.node 40 (.node 20 (.leaf 0x3005bd43a5739e45cdb9565e444123b08a19046352459f4c3e4904b) (.leaf 0x3ee59ae2af7521d4750f189253c690a26af0619fa130bd0e15d450)) (.node 20 (.leaf 0x188772108ae3be6b9262249feebc7a2c7212085acb26162fa4d210e) (.leaf 0x3680fcb84f6af00350fc1937e9bf3a5e7a6e36271a478424645945a12c))) (.node 40 (.node 20 (.leaf 0x62e41e2bbc23f8a897cba10069449b0965b067c92bd558110564b11) (.leaf 0xc494de8860125052432013a6b15b2bfd000875483713ac8186dcca)) (.node 20 (.leaf 0x3d244d20a181dc56d8286889a0f991b938fcc2c81b9c57c144aa383) (.leaf 0x19a36a8e271b427a63759415199ce065c1223c72a86446d84a8a659847)))) (.node 81 (.node 40 (.node 20 (.leaf 0x82aff903ccb546f5a210339c02d4628f5214d74793403026e179c93) (.leaf 0x41e9add60ab0f24edd693c306455524e130466ca91232281a586384)) (.node 20 (.leaf 0x1540a0d54ad4412828302e8190ac3c4f68785d22a0e0274b98b13be) (.leaf 0x4709faf21f9a3641c2e16dcc34d47366299d92b220ec0237563e027a98))) (.node 40 (.node 20 (.leaf 0x366af141939396b363336c8bab944d161016279b0128380ef53abe5) (.leaf 0x2cbf5c68074145ccf8aec6767e0674536a6a516b22254c37d2ab13)) (.node 20 (.leaf 0x30af604a2927d61dc65b9a5013d67834a476204082d497cde9f743b) (.leaf 0x2b33314161445a4d00b596a6268a9281c30211f02cf331a8f70a942b62)))))) (.node 324 (.node 162 (.node 81 (.node 40 (.node 20 (.leaf 0x7beee58e36e358c3a5639e43f2452ccc18631e59a1349b412a4f96d) (.leaf 0x10ca5d27c1015335080c696a23f873ab77c491013bb735263a6bcf9)) (.node 20 (.leaf 0x75434e28a886129181d1f38e43887bb0758459cac2a909d42dee97e) (.leaf 0x1b69727911544e208556438013aec60022d96d2bc67512d3ba8941110f))) (.node 40 (.node 20 (.leaf 0x416d512b1cc1367053b4c439ca6414cf75ce2b08b19c7fe0d05b494) (.leaf 0x89eb68972893e8aa8bfcd557063dcfcc22dc9a5a347c50c33278817)) (.node 20 (.leaf 0x7211842eca76ed0dd6823583ee45bb9f641a7d55cb474189dd740b7) (.leaf 0x8359e76a0bc6f0a60711a4fc67c8bc468bf83c971093c75eefca0486e)))) (.node 81 (.node 40 (.node 20 (.leaf 0x34e53990ca67783459c91e318dd61a0a14e8515e6436322d58443e4) (.leaf 0x5d42741e0e965ee3de506b6be3c093844233180a044837e17061300)) (.node 20 (.leaf 0x76aa34a1af6132ab8b03a8804fc5c42a09350212f80aa041d036947) (.leaf 0x10d749195c501e8c60d9b5a5b8b87e895211888e54f7b5b897399723c6))) (.node 40 (.node 20 (.leaf 0x1605c64586645c728464ed7d09c8ca97a3464c4ddacc17d0743929c) (.leaf 0x366c9199e0a002c8100eb6b0aece82489f6a099e825780ca992938)) (.node 20 (.leaf 0x75ca960b2082163cda18de8dc908ae03f0a495163372210e88d0312) (.leaf 0x2b4496c0deca93104b54042ed446c516709f9fcfd24b1d944341e2a963))))) (.node 162 (.node 81 (.node 40 (.node 20 (.leaf 0x51464066b555342b65d10500a77a294732b221da93e37c06b6194db) (.leaf 0x7164acf814480698175bcb23430d9d43511276d1825d0df080fba78)) (.node 20 (.leaf 0x8088c4384bb00d0cd5ab15140591048406e62cc7632b2e49ccbdba5) (.leaf 0x4a342cce00a91d1cb320c51c50b1238a54d15f862c2cc0680a105ba38c))) (.node 40 (.node 20 (.leaf 0x97b1d64c48d9d0525e7379056355ddbed1a03e936cd0900becd843a) (.leaf 0x434200d30a4062625330bc29a711be80f1b215e6f2d396106d904a5)) (.node 20 (.leaf 0x3d8050530fc0b647177cef53ccc460b490323918f34c5ff31e1f23a) (.leaf 0x128bf289c30ca6ce7f9d8a1527ee643eb4f88ecdd0227f5c08fcdf4f4)))) (.node 81 (.node 40 (.node 20 (.leaf 0x12675148c585f44996544038e10cd7ac87d4ac03b41987246088b10) (.leaf 0x1726787ccae8585d5361842481a9ebb5e372f5267c263d43be3fabf)) (.node 20 (.leaf 0x1fe3a1dd36f8f44d614b2e3ce255f623c7dee3867ad750919db0bc9) (.leaf 0x5411cbe2052d16f0ba497ba09e4270154003ca0098ca261a80ecb4250))) (.node 40 (.node 20 (.leaf 0xa02925e0c8c32c6f0398373f739d472a1a065203604560247ca33cd) (.leaf 0x99334a03cbc62ccb1d32614bc9e4834749b8f6804c978acd10ae9a1)) (.node 20 (.leaf 0x2ed09ceac59563069c3bb240a29d4fb1f43699c6d4b19320b240ca4) (.leaf 0x1782be158bbab2439209d3cdd2bc65d47d040aab4a00a276e08f5f84af)))))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def prefixData : Table := (.node 3888 (.node 1944 (.node 972 (.node 486 (.node 243 (.node 121 (.node 60 (.node 30 (.leaf 0x111214111114222224333334444444) (.leaf 0x223224213224212224212214112214)) (.node 30 (.leaf 0x344324343324243324233324233224) (.leaf 0x4222214122214233324344434344424))) (.node 61 (.node 30 (.leaf 0x431121421121432232422232422231) (.leaf 0x1431120421120432231432131432121)) (.node 30 (.leaf 0x142211042111043222143212143112) (.leaf 0x2342322242321242311242311142211)))) (.node 121 (.node 60 (.node 30 (.leaf 0x224132224132124131124242234232) (.leaf 0x424343324343224243224233224133)) (.node 30 (.leaf 0x434332334332324232324343434343) (.leaf 0x2424332324232324222324333434332))) (.node 61 (.node 30 (.leaf 0x332443443443343433343433243433) (.leaf 0x5343435342434342433342432342432)) (.node 30 (.leaf 0x434244433245544344544344534343) (.leaf 0x2222242222142222042212043323144))))) (.node 243 (.node 121 (.node 60 (.node 30 (.leaf 0x112324112224223334223234222234) (.leaf 0x423324323324223324123324122324)) (.node 30 (.leaf 0x442214342214453324443324433324) (.leaf 0x4333214333114444224444214443214))) (.node 61 (.node 30 (.leaf 0x422223422222422221422220422210) (.leaf 0x2422132412132412122412112423223)) (.node 30 (.leaf 0x243343243243243233243223242223) (.leaf 0x2243442143432142432142332143443)))) (.node 121 (.node 60 (.node 30 (.leaf 0x414444524444424444324444224344) (.leaf 0x334433444433434333434333424333)) (.node 30 (.leaf 0x324433434432434422434422334322) (.leaf 0x4334334334333334323334322334322))) (.node 61 (.node 30 (.leaf 0x423424423424323423323423322434) (.leaf 0x3333423333423323434434434433434)) (.node 30 (.leaf 0x112243223344334444334343334343) (.leaf 0x3233243223242223242213242212242)))))) (.node 486 (.node 243 (.node 121 (.node 60 (.node 30 (.leaf 0x344434344424343424333424323424) (.leaf 0x422214322214222214333324233324)) (.node 30 (.leaf 0x313304312304312204312104311104) (.leaf 0x4333334333324323324323314323304))) (.node 61 (.node 30 (.leaf 0x435444435344435334435333434333) (.leaf 0x2423332434443445554435554435544)) (.node 30 (.leaf 0x41221042332142322142222143333) (.leaf 0x1042332142331142331042231042221)))) (.node 121 (.node 60 (.node 30 (.leaf 0x324222224122224122214122114122) (.leaf 0x424333424233424233324223324222)) (.node 30 (.leaf 0x434445434345434344434344424343) (.leaf 0x2104222104122104233214344324455))) (.node 61 (.node 30 (.leaf 0x232433222432222432212432211432) (.leaf 0x2232422232433343433243433242433)) (.node 30 (.leaf 0x232143222142222142212143323243) (.leaf 0x2322142321143432243332243232243))))) (.node 243 (.node 121 (.node 60 (.node 30 (.leaf 0x343324333324333224333214332214) (.leaf 0x344544344444343444343434343334)) (.node 30 (.leaf 0x332324443434343434454544444544) (.leaf 0x4212104323214322214433324333324))) (.node 61 (.node 30 (.leaf 0x432321432320422320421320421220) (.leaf 0x1423221434332433332433322433321)) (.node 30 (.leaf 0x243432342432342432242422242422) (.leaf 0x4342334242324242323242322242321)))) (.node 121 (.node 60 (.node 30 (.leaf 0x324233324344434334434333434233) (.leaf 0x224333214444324344324343324333)) (.node 30 (.leaf 0x434433434433424333424333324333) (.leaf 0x3424433424423424534534534434533))) (.node 61 (.node 30 (.leaf 0x432454543444543444443444343444) (.leaf 0x2310422310422210433321444432443)) (.node 30 (.leaf 0x333243332243331243231243231143) (.leaf 0x4335443335443335343335243334243))))))) (.node 972 (.node 486 (.node 243 (.node 121 (.node 60 (.node 30 (.leaf 0x232324222324212324323434434544) (.leaf 0x444324434324334324333324233324)) (.node 30 (.leaf 0x333104332104232104343214454324) (.leaf 0x4222214333324333224333124333114))) (.node 61 (.node 30 (.leaf 0x422433422333422332422331422231) (.leaf 0x2423332413332412332412322423433)) (.node 30 (.leaf 0x244345244344244343244333243333) (.leaf 0x5444555444545444545344545244445)))) (.node 121 (.node 60 (.node 30 (.leaf 0x104111104222214333324444434555) (.leaf 0x124123124113124113114113104112)) (.node 30 (.leaf 0x324333324233324133324133224133) (.leaf 0x1104442214432214422214533324433))) (.node 61 (.node 30 (.leaf 0x322433312433311433211433111433) (.leaf 0x3353443352443342433342433332433)) (.node 30 (.leaf 0x424344324344224343224344335444) (.leaf 0x3443243343243333243323244434344))))) (.node 243 (.node 121 (.node 60 (.node 30 (.leaf 0x133114123114123104234214345324) (.leaf 0x333324333224333214333114233114)) (.node 30 (.leaf 0x434534434524334524334424333424) (.leaf 0x4443434443424433424544534444534))) (.node 61 (.node 30 (.leaf 0x432321432221443332443232433232) (.leaf 0x1422321422320421320421220432331)) (.node 30 (.leaf 0x343433243432243332243332143232) (.leaf 0x5443445443444443444343434343433)))) (.node 121 (.node 60 (.node 30 (.leaf 0x324332324443434343434333434444) (.leaf 0x204323314434424433424433324432)) (.node 30 (.leaf 0x104422214322214322204312204212) (.leaf 0x2314322214321214321114311114311))) (.node 61 (.node 30 (.leaf 0x110422221433332432332432331432) (.leaf 0x1221431121431120421120411120411)) (.node 30 (.leaf 0x333243333143233143223143123143) (.leaf 0x2432243543343443343443243343243)))))) (.node 486 (.node 243 (.node 121 (.node 60 (.node 30 (.leaf 0x344434344334244334243334243234) (.leaf 0x322314433424333424333324444434)) (.node 30 (.leaf 0x331214321214311214422324422314) (.leaf 0x4334324333324332324331324331314))) (.node 61 (.node 30 (.leaf 0x424431423431434542434532433532) (.leaf 0x1433322444433434433434432434431)) (.node 30 (.leaf 0x142111141111141111042222142221) (.leaf 0x3243312243212243112243111243111)))) (.node 121 (.node 60 (.node 30 (.leaf 0x524334424334324333324332324331) (.leaf 0x434234424234414233414223414334)) (.node 30 (.leaf 0x314233424233324344434334434234) (.leaf 0x1214422324422314322314222314122))) (.node 61 (.node 30 (.leaf 0x241432241432231431231431221431) (.leaf 0x2231453342443342433342433242433)) (.node 30 (.leaf 0x123243123143123044234144224144) (.leaf 0x3433343433243333243233243223243))))) (.node 243 (.node 121 (.node 60 (.node 30 (.leaf 0x355444355434355334354334353334) (.leaf 0x444534344534344434244434355544)) (.node 30 (.leaf 0x422414422314533424433424544534) (.leaf 0x4323314322314322304321304432414))) (.node 61 (.node 30 (.leaf 0x444342443342443332433332432332) (.leaf 0x4443333433333433233433232444343)) (.node 30 (.leaf 0x343324343323343223343222344333) (.leaf 0x2241122242233342223343334443334)))) (.node 121 (.node 60 (.node 30 (.leaf 0x224234224233224133224123224122) (.leaf 0x114233224233214344324344224244)) (.node 30 (.leaf 0x314323214322214322114222114122) (.leaf 0x3434433424433414423414323414323))) (.node 61 (.node 30 (.leaf 0x333434233433233432233432232443) (.leaf 0x5543435543434543434443434343434)) (.node 30 (.leaf 0x221241221142332242332143443244) (.leaf 0x2323342322342222342222242221241)))))))) (.node 1944 (.node 972 (.node 486 (.node 243 (.node 121 (.node 60 (.node 30 (.leaf 0x334444333444333434332434332334) (.leaf 0x133224123224234334345444335444)) (.node 30 (.leaf 0x433334433234333234333224233224) (.leaf 0x4333334332334332324443434443334))) (.node 61 (.node 30 (.leaf 0x424332423332434443433443433343) (.leaf 0x2443321433321433221423221413221)) (.node 30 (.leaf 0x344435244434244334244333244332) (.leaf 0x3243344344455444445444435444435)))) (.node 121 (.node 60 (.node 30 (.leaf 0x224222224122224122214112214223) (.leaf 0x214442324432324422324422224322)) (.node 30 (.leaf 0x224334224334214333214332214331) (.leaf 0x3324333314233314233214344324344))) (.node 61 (.node 30 (.leaf 0x221411211422322433433433333433) (.leaf 0x2223422223422222412222412221411)) (.node 30 (.leaf 0x322242312242212242211242111243) (.leaf 0x4433244432244332243332242332242))))) (.node 243 (.node 121 (.node 60 (.node 30 (.leaf 0x554434553434553424453424453324) (.leaf 0x222204333314444424555534555434)) (.node 30 (.leaf 0x211124322234322224322214222214) (.leaf 0x4223324222324221324221224221124))) (.node 61 (.node 30 (.leaf 0x434442433442433432432432432332) (.leaf 0x3433433433432433332433331423331)) (.node 30 (.leaf 0x141232141222141122142233243344) (.leaf 0x3243432243332243232242232242232)))) (.node 121 (.node 60 (.node 30 (.leaf 0x314433214333214332214232214343) (.leaf 0x314332314332304332204443314433)) (.node 30 (.leaf 0x414223314223214334324333324333) (.leaf 0x3324213314113314113304112304223))) (.node 61 (.node 30 (.leaf 0x342424342423342422342422332421) (.leaf 0x3342444453444443434443434343434)) (.node 30 (.leaf 0x333144233143233142233143344243) (.leaf 0x3333143233143233043232044343144)))))) (.node 486 (.node 243 (.node 121 (.node 60 (.node 30 (.leaf 0x343444333444333434333334333324) (.leaf 0x554544553544453544453444353444)) (.node 30 (.leaf 0x322214321214432324543434443434) (.leaf 0x4322114321114311114211114211104))) (.node 61 (.node 30 (.leaf 0x434322434222433222433221433211) (.leaf 0x4435344434344434334434333434323)) (.node 30 (.leaf 0x343444344555444545444535444534) (.leaf 0x3243223144334243334244445344444)))) (.node 121 (.node 60 (.node 30 (.leaf 0x314322214312214311214422324322) (.leaf 0x324334324334314333314323314322)) (.node 30 (.leaf 0x334243234243224233224344334344) (.leaf 0x4534444434344434344334343334243))) (.node 61 (.node 30 (.leaf 0x242422242422241422231433342444) (.leaf 0x2242422232421232432343432243432)) (.node 30 (.leaf 0x123243123142123141123141113142) (.leaf 0x3443243433243423243323243223243))))) (.node 243 (.node 121 (.node 60 (.node 30 (.leaf 0x344314455424455324445324345324) (.leaf 0x333234333224333214333204233204)) (.node 30 (.leaf 0x222434222424222324222224333334) (.leaf 0x4322324312324423434422434322434))) (.node 61 (.node 30 (.leaf 0x444342444242434242434232433232) (.leaf 0x422330433441433431444542444442)) (.node 30 (.leaf 0x343333342333342333242333142333) (.leaf 0x3141123141113142224242223243334)))) (.node 121 (.node 60 (.node 30 (.leaf 0x214112214223324213324213314113) (.leaf 0x224333214332214232214132214122)) (.node 30 (.leaf 0x524334524334424334324334224333) (.leaf 0x3434544544444544344544344534344))) (.node 61 (.node 30 (.leaf 0x110422221422121433232432232443) (.leaf 0x2320422310422210421210411210411)) (.node 30 (.leaf 0x333243333142333142233142233042) (.leaf 0x1221141211141111142222242222143))))))) (.node 972 (.node 486 (.node 243 (.node 121 (.node 60 (.node 30 (.leaf 0x234214233214223214222214122214) (.leaf 0x233214233114344224344214334214)) (.node 30 (.leaf 0x333434333334333324233324233224) (.leaf 0x4432424543534443534433534433434))) (.node 61 (.node 30 (.leaf 0x433332432332432232443343443243) (.leaf 0x423431423421423321422321422221)) (.node 30 (.leaf 0x242332241332241332141232141232) (.leaf 0x4244434243434243433243333242333)))) (.node 121 (.node 60 (.node 30 (.leaf 0x414555524545524545424544424543) (.leaf 0x344333334333324333314333304444)) (.node 30 (.leaf 0x324111324111224111124222234333) (.leaf 0x3324323324313324312324212324112))) (.node 61 (.node 30 (.leaf 0x532445432445332435332434332433) (.leaf 0x3330444441455552455542455532445)) (.node 30 (.leaf 0x232243343343343243343143333143) (.leaf 0x2344342344242334242234242233242))))) (.node 243 (.node 121 (.node 60 (.node 30 (.leaf 0x343324333324444434434434334434) (.leaf 0x244224355334355324345324344324)) (.node 30 (.leaf 0x333224233224133224133124133114) (.leaf 0x4533524433524433424433324333324))) (.node 61 (.node 30 (.leaf 0x431232431132442243442242442241) (.leaf 0x2434432434332433332433232432232)) (.node 30 (.leaf 0x344554344553344453343453343453) (.leaf 0x4445444344444344444243444244555)))) (.node 121 (.node 60 (.node 30 (.leaf 0x334332324443434433434544544544) (.leaf 0x234322234433344433334432334332)) (.node 30 (.leaf 0x234223224222224221224221124332) (.leaf 0x4434234434234334234234224234223))) (.node 61 (.node 30 (.leaf 0x454454444444444434444434443424) (.leaf 0x4354444354444353444343443343454)) (.node 30 (.leaf 0x333244444344344345455445445445) (.leaf 0x3333143323144434243434243433243)))))) (.node 486 (.node 243 (.node 121 (.node 60 (.node 30 (.leaf 0x232324222324222224222214333324) (.leaf 0x244434234434233434233424233324)) (.node 30 (.leaf 0x132224243334243324354434344434) (.leaf 0x4123214234324233324233224133224))) (.node 61 (.node 30 (.leaf 0x443331433331423331422331412331) (.leaf 0x421220421120421110432221432220)) (.node 30 (.leaf 0x243223242223242123242123142123) (.leaf 0x2342322242312243423343423243323)))) (.node 121 (.node 60 (.node 30 (.leaf 0x434243434233434233334232334232) (.leaf 0x334343324454434453434353434343)) (.node 30 (.leaf 0x224122214122114121114232224343) (.leaf 0x3224342224332224232224222224122))) (.node 61 (.node 30 (.leaf 0x211423322423312423311434422434) (.leaf 0x3321432321422321412321412311412)) (.node 30 (.leaf 0x111043222143222043221044332143) (.leaf 0x2222242122242112242111242111142))))) (.node 243 (.node 121 (.node 60 (.node 30 (.leaf 0x342334342324342224332224232224) (.leaf 0x234324233324233224232224231224)) (.node 30 (.leaf 0x333314233314223314123314234424) (.leaf 0x4333544333444333434333424333324))) (.node 61 (.node 30 (.leaf 0x444243455354445354444354443354) (.leaf 0x422321433432433332444443444343)) (.node 30 (.leaf 0x43231042231041231041131041121) (.leaf 0x4243333243333143332143331143331)))) (.node 121 (.node 60 (.node 30 (.leaf 0x324332324232324222324333434333) (.leaf 0x234232234232224343334342334342)) (.node 30 (.leaf 0x224232224231224231124131124242) (.leaf 0x2314321314321214321114221114332))) (.node 61 (.node 30 (.leaf 0x321422221421221421220421120432) (.leaf 0x4332424332423332423331422331422)) (.node 30 (.leaf 0x445245444245443244443243443243) (.leaf 0x4444344434344434244434145545245)))))))))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def lowerData : Table := (.node 18 (.leaf 0x222431111140333344) (.leaf 0x422231242231224231))
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def W (i : Fin (6^4)) : Fin 6 :=
  ⟨readTable lettersData 3 i.val % 6, Nat.mod_lt _ (by decide)⟩
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def I (v : Nat) : Nat := readTable inverseData 11 v
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def P (i : Fin (6^4)) (a : Fin 6) : Int :=
  Int.ofNat (readTable prefixData 4 (i.val * 6 + a.val)) - 4
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def B (a b : Fin 6) : Int := Int.ofNat (readTable lowerData 4 (a.val*6+b.val)) - 4
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private def good (j : Nat) : Prop :=
  let h : 0 < 6^4 := by decide
  let i := residue h j
  (I (code (fun t : Fin 4 => W (residue h (i.val+t.val)))) = i.val) ∧
    (∀ a : Fin 6, P (next h i) a - P i a =
        indicator (W i) a - (if (W i).val = 0 then (1 : Int) else 0)) ∧
    (∀ a b : Fin 6, B a b ≤ P i a - P i b ∧ P i a - P i b ≤ B a b + 4)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private instance (j : Nat) : Decidable (good j) := by unfold good; infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem splitGood (s a b : Nat)
    (left : ∀ x : Fin a, good (s+x.val))
    (right : ∀ x : Fin b, good (s+a+x.val)) :
    ∀ x : Fin (a+b), good (s+x.val) := by
  intro x
  by_cases h : x.val < a
  · exact left ⟨x.val,h⟩
  · have hb : x.val-a < b := by have := x.isLt; omega
    have e : s + a + (x.val-a) = s + x.val := by omega
    simpa only [e] using right ⟨x.val-a,hb⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_0_5 : ∀ x : Fin 5, good (0+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_5_5 : ∀ x : Fin 5, good (5+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_0_10 : ∀ x : Fin 10, good (0+x.val) := splitGood 0 5 5 block_0_5 block_5_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_10_5 : ∀ x : Fin 5, good (10+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_15_5 : ∀ x : Fin 5, good (15+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_10_10 : ∀ x : Fin 10, good (10+x.val) := splitGood 10 5 5 block_10_5 block_15_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_0_20 : ∀ x : Fin 20, good (0+x.val) := splitGood 0 10 10 block_0_10 block_10_10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_20_5 : ∀ x : Fin 5, good (20+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_25_5 : ∀ x : Fin 5, good (25+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_20_10 : ∀ x : Fin 10, good (20+x.val) := splitGood 20 5 5 block_20_5 block_25_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_30_5 : ∀ x : Fin 5, good (30+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_35_5 : ∀ x : Fin 5, good (35+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_30_10 : ∀ x : Fin 10, good (30+x.val) := splitGood 30 5 5 block_30_5 block_35_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_20_20 : ∀ x : Fin 20, good (20+x.val) := splitGood 20 10 10 block_20_10 block_30_10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_0_40 : ∀ x : Fin 40, good (0+x.val) := splitGood 0 20 20 block_0_20 block_20_20
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_40_5 : ∀ x : Fin 5, good (40+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_45_5 : ∀ x : Fin 5, good (45+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_40_10 : ∀ x : Fin 10, good (40+x.val) := splitGood 40 5 5 block_40_5 block_45_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_50_5 : ∀ x : Fin 5, good (50+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_55_5 : ∀ x : Fin 5, good (55+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_50_10 : ∀ x : Fin 10, good (50+x.val) := splitGood 50 5 5 block_50_5 block_55_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_40_20 : ∀ x : Fin 20, good (40+x.val) := splitGood 40 10 10 block_40_10 block_50_10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_60_5 : ∀ x : Fin 5, good (60+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_65_5 : ∀ x : Fin 5, good (65+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_60_10 : ∀ x : Fin 10, good (60+x.val) := splitGood 60 5 5 block_60_5 block_65_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_70_5 : ∀ x : Fin 5, good (70+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_75_6 : ∀ x : Fin 6, good (75+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_70_11 : ∀ x : Fin 11, good (70+x.val) := splitGood 70 5 6 block_70_5 block_75_6
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_60_21 : ∀ x : Fin 21, good (60+x.val) := splitGood 60 10 11 block_60_10 block_70_11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_40_41 : ∀ x : Fin 41, good (40+x.val) := splitGood 40 20 21 block_40_20 block_60_21
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_0_81 : ∀ x : Fin 81, good (0+x.val) := splitGood 0 40 41 block_0_40 block_40_41
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_81_5 : ∀ x : Fin 5, good (81+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_86_5 : ∀ x : Fin 5, good (86+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_81_10 : ∀ x : Fin 10, good (81+x.val) := splitGood 81 5 5 block_81_5 block_86_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_91_5 : ∀ x : Fin 5, good (91+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_96_5 : ∀ x : Fin 5, good (96+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_91_10 : ∀ x : Fin 10, good (91+x.val) := splitGood 91 5 5 block_91_5 block_96_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_81_20 : ∀ x : Fin 20, good (81+x.val) := splitGood 81 10 10 block_81_10 block_91_10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_101_5 : ∀ x : Fin 5, good (101+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_106_5 : ∀ x : Fin 5, good (106+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_101_10 : ∀ x : Fin 10, good (101+x.val) := splitGood 101 5 5 block_101_5 block_106_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_111_5 : ∀ x : Fin 5, good (111+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_116_5 : ∀ x : Fin 5, good (116+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_111_10 : ∀ x : Fin 10, good (111+x.val) := splitGood 111 5 5 block_111_5 block_116_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_101_20 : ∀ x : Fin 20, good (101+x.val) := splitGood 101 10 10 block_101_10 block_111_10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_81_40 : ∀ x : Fin 40, good (81+x.val) := splitGood 81 20 20 block_81_20 block_101_20
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_121_5 : ∀ x : Fin 5, good (121+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_126_5 : ∀ x : Fin 5, good (126+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_121_10 : ∀ x : Fin 10, good (121+x.val) := splitGood 121 5 5 block_121_5 block_126_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_131_5 : ∀ x : Fin 5, good (131+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_136_5 : ∀ x : Fin 5, good (136+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_131_10 : ∀ x : Fin 10, good (131+x.val) := splitGood 131 5 5 block_131_5 block_136_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_121_20 : ∀ x : Fin 20, good (121+x.val) := splitGood 121 10 10 block_121_10 block_131_10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_141_5 : ∀ x : Fin 5, good (141+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_146_5 : ∀ x : Fin 5, good (146+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_141_10 : ∀ x : Fin 10, good (141+x.val) := splitGood 141 5 5 block_141_5 block_146_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_151_5 : ∀ x : Fin 5, good (151+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_156_6 : ∀ x : Fin 6, good (156+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_151_11 : ∀ x : Fin 11, good (151+x.val) := splitGood 151 5 6 block_151_5 block_156_6
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_141_21 : ∀ x : Fin 21, good (141+x.val) := splitGood 141 10 11 block_141_10 block_151_11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_121_41 : ∀ x : Fin 41, good (121+x.val) := splitGood 121 20 21 block_121_20 block_141_21
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_81_81 : ∀ x : Fin 81, good (81+x.val) := splitGood 81 40 41 block_81_40 block_121_41
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_0_162 : ∀ x : Fin 162, good (0+x.val) := splitGood 0 81 81 block_0_81 block_81_81
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_162_5 : ∀ x : Fin 5, good (162+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_167_5 : ∀ x : Fin 5, good (167+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_162_10 : ∀ x : Fin 10, good (162+x.val) := splitGood 162 5 5 block_162_5 block_167_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_172_5 : ∀ x : Fin 5, good (172+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_177_5 : ∀ x : Fin 5, good (177+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_172_10 : ∀ x : Fin 10, good (172+x.val) := splitGood 172 5 5 block_172_5 block_177_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_162_20 : ∀ x : Fin 20, good (162+x.val) := splitGood 162 10 10 block_162_10 block_172_10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_182_5 : ∀ x : Fin 5, good (182+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_187_5 : ∀ x : Fin 5, good (187+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_182_10 : ∀ x : Fin 10, good (182+x.val) := splitGood 182 5 5 block_182_5 block_187_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_192_5 : ∀ x : Fin 5, good (192+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_197_5 : ∀ x : Fin 5, good (197+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_192_10 : ∀ x : Fin 10, good (192+x.val) := splitGood 192 5 5 block_192_5 block_197_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_182_20 : ∀ x : Fin 20, good (182+x.val) := splitGood 182 10 10 block_182_10 block_192_10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_162_40 : ∀ x : Fin 40, good (162+x.val) := splitGood 162 20 20 block_162_20 block_182_20
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_202_5 : ∀ x : Fin 5, good (202+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_207_5 : ∀ x : Fin 5, good (207+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_202_10 : ∀ x : Fin 10, good (202+x.val) := splitGood 202 5 5 block_202_5 block_207_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_212_5 : ∀ x : Fin 5, good (212+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_217_5 : ∀ x : Fin 5, good (217+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_212_10 : ∀ x : Fin 10, good (212+x.val) := splitGood 212 5 5 block_212_5 block_217_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_202_20 : ∀ x : Fin 20, good (202+x.val) := splitGood 202 10 10 block_202_10 block_212_10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_222_5 : ∀ x : Fin 5, good (222+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_227_5 : ∀ x : Fin 5, good (227+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_222_10 : ∀ x : Fin 10, good (222+x.val) := splitGood 222 5 5 block_222_5 block_227_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_232_5 : ∀ x : Fin 5, good (232+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_237_6 : ∀ x : Fin 6, good (237+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_232_11 : ∀ x : Fin 11, good (232+x.val) := splitGood 232 5 6 block_232_5 block_237_6
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_222_21 : ∀ x : Fin 21, good (222+x.val) := splitGood 222 10 11 block_222_10 block_232_11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_202_41 : ∀ x : Fin 41, good (202+x.val) := splitGood 202 20 21 block_202_20 block_222_21
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_162_81 : ∀ x : Fin 81, good (162+x.val) := splitGood 162 40 41 block_162_40 block_202_41
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_243_5 : ∀ x : Fin 5, good (243+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_248_5 : ∀ x : Fin 5, good (248+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_243_10 : ∀ x : Fin 10, good (243+x.val) := splitGood 243 5 5 block_243_5 block_248_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_253_5 : ∀ x : Fin 5, good (253+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_258_5 : ∀ x : Fin 5, good (258+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_253_10 : ∀ x : Fin 10, good (253+x.val) := splitGood 253 5 5 block_253_5 block_258_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_243_20 : ∀ x : Fin 20, good (243+x.val) := splitGood 243 10 10 block_243_10 block_253_10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_263_5 : ∀ x : Fin 5, good (263+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_268_5 : ∀ x : Fin 5, good (268+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_263_10 : ∀ x : Fin 10, good (263+x.val) := splitGood 263 5 5 block_263_5 block_268_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_273_5 : ∀ x : Fin 5, good (273+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_278_5 : ∀ x : Fin 5, good (278+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_273_10 : ∀ x : Fin 10, good (273+x.val) := splitGood 273 5 5 block_273_5 block_278_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_263_20 : ∀ x : Fin 20, good (263+x.val) := splitGood 263 10 10 block_263_10 block_273_10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_243_40 : ∀ x : Fin 40, good (243+x.val) := splitGood 243 20 20 block_243_20 block_263_20
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_283_5 : ∀ x : Fin 5, good (283+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_288_5 : ∀ x : Fin 5, good (288+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_283_10 : ∀ x : Fin 10, good (283+x.val) := splitGood 283 5 5 block_283_5 block_288_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_293_5 : ∀ x : Fin 5, good (293+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_298_5 : ∀ x : Fin 5, good (298+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_293_10 : ∀ x : Fin 10, good (293+x.val) := splitGood 293 5 5 block_293_5 block_298_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_283_20 : ∀ x : Fin 20, good (283+x.val) := splitGood 283 10 10 block_283_10 block_293_10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_303_5 : ∀ x : Fin 5, good (303+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_308_5 : ∀ x : Fin 5, good (308+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_303_10 : ∀ x : Fin 10, good (303+x.val) := splitGood 303 5 5 block_303_5 block_308_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_313_5 : ∀ x : Fin 5, good (313+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_318_6 : ∀ x : Fin 6, good (318+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_313_11 : ∀ x : Fin 11, good (313+x.val) := splitGood 313 5 6 block_313_5 block_318_6
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_303_21 : ∀ x : Fin 21, good (303+x.val) := splitGood 303 10 11 block_303_10 block_313_11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_283_41 : ∀ x : Fin 41, good (283+x.val) := splitGood 283 20 21 block_283_20 block_303_21
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_243_81 : ∀ x : Fin 81, good (243+x.val) := splitGood 243 40 41 block_243_40 block_283_41
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_162_162 : ∀ x : Fin 162, good (162+x.val) := splitGood 162 81 81 block_162_81 block_243_81
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_0_324 : ∀ x : Fin 324, good (0+x.val) := splitGood 0 162 162 block_0_162 block_162_162
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_324_5 : ∀ x : Fin 5, good (324+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_329_5 : ∀ x : Fin 5, good (329+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_324_10 : ∀ x : Fin 10, good (324+x.val) := splitGood 324 5 5 block_324_5 block_329_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_334_5 : ∀ x : Fin 5, good (334+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_339_5 : ∀ x : Fin 5, good (339+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_334_10 : ∀ x : Fin 10, good (334+x.val) := splitGood 334 5 5 block_334_5 block_339_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_324_20 : ∀ x : Fin 20, good (324+x.val) := splitGood 324 10 10 block_324_10 block_334_10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_344_5 : ∀ x : Fin 5, good (344+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_349_5 : ∀ x : Fin 5, good (349+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_344_10 : ∀ x : Fin 10, good (344+x.val) := splitGood 344 5 5 block_344_5 block_349_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_354_5 : ∀ x : Fin 5, good (354+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_359_5 : ∀ x : Fin 5, good (359+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_354_10 : ∀ x : Fin 10, good (354+x.val) := splitGood 354 5 5 block_354_5 block_359_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_344_20 : ∀ x : Fin 20, good (344+x.val) := splitGood 344 10 10 block_344_10 block_354_10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_324_40 : ∀ x : Fin 40, good (324+x.val) := splitGood 324 20 20 block_324_20 block_344_20
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_364_5 : ∀ x : Fin 5, good (364+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_369_5 : ∀ x : Fin 5, good (369+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_364_10 : ∀ x : Fin 10, good (364+x.val) := splitGood 364 5 5 block_364_5 block_369_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_374_5 : ∀ x : Fin 5, good (374+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_379_5 : ∀ x : Fin 5, good (379+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_374_10 : ∀ x : Fin 10, good (374+x.val) := splitGood 374 5 5 block_374_5 block_379_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_364_20 : ∀ x : Fin 20, good (364+x.val) := splitGood 364 10 10 block_364_10 block_374_10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_384_5 : ∀ x : Fin 5, good (384+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_389_5 : ∀ x : Fin 5, good (389+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_384_10 : ∀ x : Fin 10, good (384+x.val) := splitGood 384 5 5 block_384_5 block_389_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_394_5 : ∀ x : Fin 5, good (394+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_399_6 : ∀ x : Fin 6, good (399+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_394_11 : ∀ x : Fin 11, good (394+x.val) := splitGood 394 5 6 block_394_5 block_399_6
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_384_21 : ∀ x : Fin 21, good (384+x.val) := splitGood 384 10 11 block_384_10 block_394_11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_364_41 : ∀ x : Fin 41, good (364+x.val) := splitGood 364 20 21 block_364_20 block_384_21
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_324_81 : ∀ x : Fin 81, good (324+x.val) := splitGood 324 40 41 block_324_40 block_364_41
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_405_5 : ∀ x : Fin 5, good (405+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_410_5 : ∀ x : Fin 5, good (410+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_405_10 : ∀ x : Fin 10, good (405+x.val) := splitGood 405 5 5 block_405_5 block_410_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_415_5 : ∀ x : Fin 5, good (415+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_420_5 : ∀ x : Fin 5, good (420+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_415_10 : ∀ x : Fin 10, good (415+x.val) := splitGood 415 5 5 block_415_5 block_420_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_405_20 : ∀ x : Fin 20, good (405+x.val) := splitGood 405 10 10 block_405_10 block_415_10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_425_5 : ∀ x : Fin 5, good (425+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_430_5 : ∀ x : Fin 5, good (430+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_425_10 : ∀ x : Fin 10, good (425+x.val) := splitGood 425 5 5 block_425_5 block_430_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_435_5 : ∀ x : Fin 5, good (435+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_440_5 : ∀ x : Fin 5, good (440+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_435_10 : ∀ x : Fin 10, good (435+x.val) := splitGood 435 5 5 block_435_5 block_440_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_425_20 : ∀ x : Fin 20, good (425+x.val) := splitGood 425 10 10 block_425_10 block_435_10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_405_40 : ∀ x : Fin 40, good (405+x.val) := splitGood 405 20 20 block_405_20 block_425_20
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_445_5 : ∀ x : Fin 5, good (445+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_450_5 : ∀ x : Fin 5, good (450+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_445_10 : ∀ x : Fin 10, good (445+x.val) := splitGood 445 5 5 block_445_5 block_450_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_455_5 : ∀ x : Fin 5, good (455+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_460_5 : ∀ x : Fin 5, good (460+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_455_10 : ∀ x : Fin 10, good (455+x.val) := splitGood 455 5 5 block_455_5 block_460_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_445_20 : ∀ x : Fin 20, good (445+x.val) := splitGood 445 10 10 block_445_10 block_455_10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_465_5 : ∀ x : Fin 5, good (465+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_470_5 : ∀ x : Fin 5, good (470+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_465_10 : ∀ x : Fin 10, good (465+x.val) := splitGood 465 5 5 block_465_5 block_470_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_475_5 : ∀ x : Fin 5, good (475+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_480_6 : ∀ x : Fin 6, good (480+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_475_11 : ∀ x : Fin 11, good (475+x.val) := splitGood 475 5 6 block_475_5 block_480_6
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_465_21 : ∀ x : Fin 21, good (465+x.val) := splitGood 465 10 11 block_465_10 block_475_11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_445_41 : ∀ x : Fin 41, good (445+x.val) := splitGood 445 20 21 block_445_20 block_465_21
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_405_81 : ∀ x : Fin 81, good (405+x.val) := splitGood 405 40 41 block_405_40 block_445_41
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_324_162 : ∀ x : Fin 162, good (324+x.val) := splitGood 324 81 81 block_324_81 block_405_81
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_486_5 : ∀ x : Fin 5, good (486+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_491_5 : ∀ x : Fin 5, good (491+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_486_10 : ∀ x : Fin 10, good (486+x.val) := splitGood 486 5 5 block_486_5 block_491_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_496_5 : ∀ x : Fin 5, good (496+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_501_5 : ∀ x : Fin 5, good (501+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_496_10 : ∀ x : Fin 10, good (496+x.val) := splitGood 496 5 5 block_496_5 block_501_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_486_20 : ∀ x : Fin 20, good (486+x.val) := splitGood 486 10 10 block_486_10 block_496_10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_506_5 : ∀ x : Fin 5, good (506+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_511_5 : ∀ x : Fin 5, good (511+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_506_10 : ∀ x : Fin 10, good (506+x.val) := splitGood 506 5 5 block_506_5 block_511_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_516_5 : ∀ x : Fin 5, good (516+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_521_5 : ∀ x : Fin 5, good (521+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_516_10 : ∀ x : Fin 10, good (516+x.val) := splitGood 516 5 5 block_516_5 block_521_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_506_20 : ∀ x : Fin 20, good (506+x.val) := splitGood 506 10 10 block_506_10 block_516_10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_486_40 : ∀ x : Fin 40, good (486+x.val) := splitGood 486 20 20 block_486_20 block_506_20
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_526_5 : ∀ x : Fin 5, good (526+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_531_5 : ∀ x : Fin 5, good (531+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_526_10 : ∀ x : Fin 10, good (526+x.val) := splitGood 526 5 5 block_526_5 block_531_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_536_5 : ∀ x : Fin 5, good (536+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_541_5 : ∀ x : Fin 5, good (541+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_536_10 : ∀ x : Fin 10, good (536+x.val) := splitGood 536 5 5 block_536_5 block_541_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_526_20 : ∀ x : Fin 20, good (526+x.val) := splitGood 526 10 10 block_526_10 block_536_10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_546_5 : ∀ x : Fin 5, good (546+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_551_5 : ∀ x : Fin 5, good (551+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_546_10 : ∀ x : Fin 10, good (546+x.val) := splitGood 546 5 5 block_546_5 block_551_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_556_5 : ∀ x : Fin 5, good (556+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_561_6 : ∀ x : Fin 6, good (561+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_556_11 : ∀ x : Fin 11, good (556+x.val) := splitGood 556 5 6 block_556_5 block_561_6
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_546_21 : ∀ x : Fin 21, good (546+x.val) := splitGood 546 10 11 block_546_10 block_556_11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_526_41 : ∀ x : Fin 41, good (526+x.val) := splitGood 526 20 21 block_526_20 block_546_21
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_486_81 : ∀ x : Fin 81, good (486+x.val) := splitGood 486 40 41 block_486_40 block_526_41
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_567_5 : ∀ x : Fin 5, good (567+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_572_5 : ∀ x : Fin 5, good (572+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_567_10 : ∀ x : Fin 10, good (567+x.val) := splitGood 567 5 5 block_567_5 block_572_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_577_5 : ∀ x : Fin 5, good (577+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_582_5 : ∀ x : Fin 5, good (582+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_577_10 : ∀ x : Fin 10, good (577+x.val) := splitGood 577 5 5 block_577_5 block_582_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_567_20 : ∀ x : Fin 20, good (567+x.val) := splitGood 567 10 10 block_567_10 block_577_10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_587_5 : ∀ x : Fin 5, good (587+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_592_5 : ∀ x : Fin 5, good (592+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_587_10 : ∀ x : Fin 10, good (587+x.val) := splitGood 587 5 5 block_587_5 block_592_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_597_5 : ∀ x : Fin 5, good (597+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_602_5 : ∀ x : Fin 5, good (602+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_597_10 : ∀ x : Fin 10, good (597+x.val) := splitGood 597 5 5 block_597_5 block_602_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_587_20 : ∀ x : Fin 20, good (587+x.val) := splitGood 587 10 10 block_587_10 block_597_10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_567_40 : ∀ x : Fin 40, good (567+x.val) := splitGood 567 20 20 block_567_20 block_587_20
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_607_5 : ∀ x : Fin 5, good (607+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_612_5 : ∀ x : Fin 5, good (612+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_607_10 : ∀ x : Fin 10, good (607+x.val) := splitGood 607 5 5 block_607_5 block_612_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_617_5 : ∀ x : Fin 5, good (617+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_622_5 : ∀ x : Fin 5, good (622+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_617_10 : ∀ x : Fin 10, good (617+x.val) := splitGood 617 5 5 block_617_5 block_622_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_607_20 : ∀ x : Fin 20, good (607+x.val) := splitGood 607 10 10 block_607_10 block_617_10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_627_5 : ∀ x : Fin 5, good (627+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_632_5 : ∀ x : Fin 5, good (632+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_627_10 : ∀ x : Fin 10, good (627+x.val) := splitGood 627 5 5 block_627_5 block_632_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_637_5 : ∀ x : Fin 5, good (637+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_642_6 : ∀ x : Fin 6, good (642+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_637_11 : ∀ x : Fin 11, good (637+x.val) := splitGood 637 5 6 block_637_5 block_642_6
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_627_21 : ∀ x : Fin 21, good (627+x.val) := splitGood 627 10 11 block_627_10 block_637_11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_607_41 : ∀ x : Fin 41, good (607+x.val) := splitGood 607 20 21 block_607_20 block_627_21
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_567_81 : ∀ x : Fin 81, good (567+x.val) := splitGood 567 40 41 block_567_40 block_607_41
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_486_162 : ∀ x : Fin 162, good (486+x.val) := splitGood 486 81 81 block_486_81 block_567_81
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_324_324 : ∀ x : Fin 324, good (324+x.val) := splitGood 324 162 162 block_324_162 block_486_162
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_0_648 : ∀ x : Fin 648, good (0+x.val) := splitGood 0 324 324 block_0_324 block_324_324
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_648_5 : ∀ x : Fin 5, good (648+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_653_5 : ∀ x : Fin 5, good (653+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_648_10 : ∀ x : Fin 10, good (648+x.val) := splitGood 648 5 5 block_648_5 block_653_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_658_5 : ∀ x : Fin 5, good (658+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_663_5 : ∀ x : Fin 5, good (663+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_658_10 : ∀ x : Fin 10, good (658+x.val) := splitGood 658 5 5 block_658_5 block_663_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_648_20 : ∀ x : Fin 20, good (648+x.val) := splitGood 648 10 10 block_648_10 block_658_10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_668_5 : ∀ x : Fin 5, good (668+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_673_5 : ∀ x : Fin 5, good (673+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_668_10 : ∀ x : Fin 10, good (668+x.val) := splitGood 668 5 5 block_668_5 block_673_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_678_5 : ∀ x : Fin 5, good (678+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_683_5 : ∀ x : Fin 5, good (683+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_678_10 : ∀ x : Fin 10, good (678+x.val) := splitGood 678 5 5 block_678_5 block_683_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_668_20 : ∀ x : Fin 20, good (668+x.val) := splitGood 668 10 10 block_668_10 block_678_10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_648_40 : ∀ x : Fin 40, good (648+x.val) := splitGood 648 20 20 block_648_20 block_668_20
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_688_5 : ∀ x : Fin 5, good (688+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_693_5 : ∀ x : Fin 5, good (693+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_688_10 : ∀ x : Fin 10, good (688+x.val) := splitGood 688 5 5 block_688_5 block_693_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_698_5 : ∀ x : Fin 5, good (698+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_703_5 : ∀ x : Fin 5, good (703+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_698_10 : ∀ x : Fin 10, good (698+x.val) := splitGood 698 5 5 block_698_5 block_703_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_688_20 : ∀ x : Fin 20, good (688+x.val) := splitGood 688 10 10 block_688_10 block_698_10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_708_5 : ∀ x : Fin 5, good (708+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_713_5 : ∀ x : Fin 5, good (713+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_708_10 : ∀ x : Fin 10, good (708+x.val) := splitGood 708 5 5 block_708_5 block_713_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_718_5 : ∀ x : Fin 5, good (718+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_723_6 : ∀ x : Fin 6, good (723+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_718_11 : ∀ x : Fin 11, good (718+x.val) := splitGood 718 5 6 block_718_5 block_723_6
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_708_21 : ∀ x : Fin 21, good (708+x.val) := splitGood 708 10 11 block_708_10 block_718_11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_688_41 : ∀ x : Fin 41, good (688+x.val) := splitGood 688 20 21 block_688_20 block_708_21
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_648_81 : ∀ x : Fin 81, good (648+x.val) := splitGood 648 40 41 block_648_40 block_688_41
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_729_5 : ∀ x : Fin 5, good (729+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_734_5 : ∀ x : Fin 5, good (734+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_729_10 : ∀ x : Fin 10, good (729+x.val) := splitGood 729 5 5 block_729_5 block_734_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_739_5 : ∀ x : Fin 5, good (739+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_744_5 : ∀ x : Fin 5, good (744+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_739_10 : ∀ x : Fin 10, good (739+x.val) := splitGood 739 5 5 block_739_5 block_744_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_729_20 : ∀ x : Fin 20, good (729+x.val) := splitGood 729 10 10 block_729_10 block_739_10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_749_5 : ∀ x : Fin 5, good (749+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_754_5 : ∀ x : Fin 5, good (754+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_749_10 : ∀ x : Fin 10, good (749+x.val) := splitGood 749 5 5 block_749_5 block_754_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_759_5 : ∀ x : Fin 5, good (759+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_764_5 : ∀ x : Fin 5, good (764+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_759_10 : ∀ x : Fin 10, good (759+x.val) := splitGood 759 5 5 block_759_5 block_764_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_749_20 : ∀ x : Fin 20, good (749+x.val) := splitGood 749 10 10 block_749_10 block_759_10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_729_40 : ∀ x : Fin 40, good (729+x.val) := splitGood 729 20 20 block_729_20 block_749_20
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_769_5 : ∀ x : Fin 5, good (769+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_774_5 : ∀ x : Fin 5, good (774+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_769_10 : ∀ x : Fin 10, good (769+x.val) := splitGood 769 5 5 block_769_5 block_774_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_779_5 : ∀ x : Fin 5, good (779+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_784_5 : ∀ x : Fin 5, good (784+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_779_10 : ∀ x : Fin 10, good (779+x.val) := splitGood 779 5 5 block_779_5 block_784_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_769_20 : ∀ x : Fin 20, good (769+x.val) := splitGood 769 10 10 block_769_10 block_779_10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_789_5 : ∀ x : Fin 5, good (789+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_794_5 : ∀ x : Fin 5, good (794+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_789_10 : ∀ x : Fin 10, good (789+x.val) := splitGood 789 5 5 block_789_5 block_794_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_799_5 : ∀ x : Fin 5, good (799+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_804_6 : ∀ x : Fin 6, good (804+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_799_11 : ∀ x : Fin 11, good (799+x.val) := splitGood 799 5 6 block_799_5 block_804_6
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_789_21 : ∀ x : Fin 21, good (789+x.val) := splitGood 789 10 11 block_789_10 block_799_11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_769_41 : ∀ x : Fin 41, good (769+x.val) := splitGood 769 20 21 block_769_20 block_789_21
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_729_81 : ∀ x : Fin 81, good (729+x.val) := splitGood 729 40 41 block_729_40 block_769_41
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_648_162 : ∀ x : Fin 162, good (648+x.val) := splitGood 648 81 81 block_648_81 block_729_81
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_810_5 : ∀ x : Fin 5, good (810+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_815_5 : ∀ x : Fin 5, good (815+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_810_10 : ∀ x : Fin 10, good (810+x.val) := splitGood 810 5 5 block_810_5 block_815_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_820_5 : ∀ x : Fin 5, good (820+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_825_5 : ∀ x : Fin 5, good (825+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_820_10 : ∀ x : Fin 10, good (820+x.val) := splitGood 820 5 5 block_820_5 block_825_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_810_20 : ∀ x : Fin 20, good (810+x.val) := splitGood 810 10 10 block_810_10 block_820_10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_830_5 : ∀ x : Fin 5, good (830+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_835_5 : ∀ x : Fin 5, good (835+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_830_10 : ∀ x : Fin 10, good (830+x.val) := splitGood 830 5 5 block_830_5 block_835_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_840_5 : ∀ x : Fin 5, good (840+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_845_5 : ∀ x : Fin 5, good (845+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_840_10 : ∀ x : Fin 10, good (840+x.val) := splitGood 840 5 5 block_840_5 block_845_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_830_20 : ∀ x : Fin 20, good (830+x.val) := splitGood 830 10 10 block_830_10 block_840_10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_810_40 : ∀ x : Fin 40, good (810+x.val) := splitGood 810 20 20 block_810_20 block_830_20
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_850_5 : ∀ x : Fin 5, good (850+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_855_5 : ∀ x : Fin 5, good (855+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_850_10 : ∀ x : Fin 10, good (850+x.val) := splitGood 850 5 5 block_850_5 block_855_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_860_5 : ∀ x : Fin 5, good (860+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_865_5 : ∀ x : Fin 5, good (865+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_860_10 : ∀ x : Fin 10, good (860+x.val) := splitGood 860 5 5 block_860_5 block_865_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_850_20 : ∀ x : Fin 20, good (850+x.val) := splitGood 850 10 10 block_850_10 block_860_10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_870_5 : ∀ x : Fin 5, good (870+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_875_5 : ∀ x : Fin 5, good (875+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_870_10 : ∀ x : Fin 10, good (870+x.val) := splitGood 870 5 5 block_870_5 block_875_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_880_5 : ∀ x : Fin 5, good (880+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_885_6 : ∀ x : Fin 6, good (885+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_880_11 : ∀ x : Fin 11, good (880+x.val) := splitGood 880 5 6 block_880_5 block_885_6
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_870_21 : ∀ x : Fin 21, good (870+x.val) := splitGood 870 10 11 block_870_10 block_880_11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_850_41 : ∀ x : Fin 41, good (850+x.val) := splitGood 850 20 21 block_850_20 block_870_21
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_810_81 : ∀ x : Fin 81, good (810+x.val) := splitGood 810 40 41 block_810_40 block_850_41
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_891_5 : ∀ x : Fin 5, good (891+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_896_5 : ∀ x : Fin 5, good (896+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_891_10 : ∀ x : Fin 10, good (891+x.val) := splitGood 891 5 5 block_891_5 block_896_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_901_5 : ∀ x : Fin 5, good (901+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_906_5 : ∀ x : Fin 5, good (906+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_901_10 : ∀ x : Fin 10, good (901+x.val) := splitGood 901 5 5 block_901_5 block_906_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_891_20 : ∀ x : Fin 20, good (891+x.val) := splitGood 891 10 10 block_891_10 block_901_10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_911_5 : ∀ x : Fin 5, good (911+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_916_5 : ∀ x : Fin 5, good (916+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_911_10 : ∀ x : Fin 10, good (911+x.val) := splitGood 911 5 5 block_911_5 block_916_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_921_5 : ∀ x : Fin 5, good (921+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_926_5 : ∀ x : Fin 5, good (926+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_921_10 : ∀ x : Fin 10, good (921+x.val) := splitGood 921 5 5 block_921_5 block_926_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_911_20 : ∀ x : Fin 20, good (911+x.val) := splitGood 911 10 10 block_911_10 block_921_10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_891_40 : ∀ x : Fin 40, good (891+x.val) := splitGood 891 20 20 block_891_20 block_911_20
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_931_5 : ∀ x : Fin 5, good (931+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_936_5 : ∀ x : Fin 5, good (936+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_931_10 : ∀ x : Fin 10, good (931+x.val) := splitGood 931 5 5 block_931_5 block_936_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_941_5 : ∀ x : Fin 5, good (941+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_946_5 : ∀ x : Fin 5, good (946+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_941_10 : ∀ x : Fin 10, good (941+x.val) := splitGood 941 5 5 block_941_5 block_946_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_931_20 : ∀ x : Fin 20, good (931+x.val) := splitGood 931 10 10 block_931_10 block_941_10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_951_5 : ∀ x : Fin 5, good (951+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_956_5 : ∀ x : Fin 5, good (956+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_951_10 : ∀ x : Fin 10, good (951+x.val) := splitGood 951 5 5 block_951_5 block_956_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_961_5 : ∀ x : Fin 5, good (961+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_966_6 : ∀ x : Fin 6, good (966+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_961_11 : ∀ x : Fin 11, good (961+x.val) := splitGood 961 5 6 block_961_5 block_966_6
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_951_21 : ∀ x : Fin 21, good (951+x.val) := splitGood 951 10 11 block_951_10 block_961_11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_931_41 : ∀ x : Fin 41, good (931+x.val) := splitGood 931 20 21 block_931_20 block_951_21
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_891_81 : ∀ x : Fin 81, good (891+x.val) := splitGood 891 40 41 block_891_40 block_931_41
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_810_162 : ∀ x : Fin 162, good (810+x.val) := splitGood 810 81 81 block_810_81 block_891_81
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_648_324 : ∀ x : Fin 324, good (648+x.val) := splitGood 648 162 162 block_648_162 block_810_162
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_972_5 : ∀ x : Fin 5, good (972+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_977_5 : ∀ x : Fin 5, good (977+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_972_10 : ∀ x : Fin 10, good (972+x.val) := splitGood 972 5 5 block_972_5 block_977_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_982_5 : ∀ x : Fin 5, good (982+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_987_5 : ∀ x : Fin 5, good (987+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_982_10 : ∀ x : Fin 10, good (982+x.val) := splitGood 982 5 5 block_982_5 block_987_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_972_20 : ∀ x : Fin 20, good (972+x.val) := splitGood 972 10 10 block_972_10 block_982_10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_992_5 : ∀ x : Fin 5, good (992+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_997_5 : ∀ x : Fin 5, good (997+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_992_10 : ∀ x : Fin 10, good (992+x.val) := splitGood 992 5 5 block_992_5 block_997_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1002_5 : ∀ x : Fin 5, good (1002+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1007_5 : ∀ x : Fin 5, good (1007+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1002_10 : ∀ x : Fin 10, good (1002+x.val) := splitGood 1002 5 5 block_1002_5 block_1007_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_992_20 : ∀ x : Fin 20, good (992+x.val) := splitGood 992 10 10 block_992_10 block_1002_10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_972_40 : ∀ x : Fin 40, good (972+x.val) := splitGood 972 20 20 block_972_20 block_992_20
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1012_5 : ∀ x : Fin 5, good (1012+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1017_5 : ∀ x : Fin 5, good (1017+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1012_10 : ∀ x : Fin 10, good (1012+x.val) := splitGood 1012 5 5 block_1012_5 block_1017_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1022_5 : ∀ x : Fin 5, good (1022+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1027_5 : ∀ x : Fin 5, good (1027+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1022_10 : ∀ x : Fin 10, good (1022+x.val) := splitGood 1022 5 5 block_1022_5 block_1027_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1012_20 : ∀ x : Fin 20, good (1012+x.val) := splitGood 1012 10 10 block_1012_10 block_1022_10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1032_5 : ∀ x : Fin 5, good (1032+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1037_5 : ∀ x : Fin 5, good (1037+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1032_10 : ∀ x : Fin 10, good (1032+x.val) := splitGood 1032 5 5 block_1032_5 block_1037_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1042_5 : ∀ x : Fin 5, good (1042+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1047_6 : ∀ x : Fin 6, good (1047+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1042_11 : ∀ x : Fin 11, good (1042+x.val) := splitGood 1042 5 6 block_1042_5 block_1047_6
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1032_21 : ∀ x : Fin 21, good (1032+x.val) := splitGood 1032 10 11 block_1032_10 block_1042_11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1012_41 : ∀ x : Fin 41, good (1012+x.val) := splitGood 1012 20 21 block_1012_20 block_1032_21
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_972_81 : ∀ x : Fin 81, good (972+x.val) := splitGood 972 40 41 block_972_40 block_1012_41
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1053_5 : ∀ x : Fin 5, good (1053+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1058_5 : ∀ x : Fin 5, good (1058+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1053_10 : ∀ x : Fin 10, good (1053+x.val) := splitGood 1053 5 5 block_1053_5 block_1058_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1063_5 : ∀ x : Fin 5, good (1063+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1068_5 : ∀ x : Fin 5, good (1068+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1063_10 : ∀ x : Fin 10, good (1063+x.val) := splitGood 1063 5 5 block_1063_5 block_1068_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1053_20 : ∀ x : Fin 20, good (1053+x.val) := splitGood 1053 10 10 block_1053_10 block_1063_10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1073_5 : ∀ x : Fin 5, good (1073+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1078_5 : ∀ x : Fin 5, good (1078+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1073_10 : ∀ x : Fin 10, good (1073+x.val) := splitGood 1073 5 5 block_1073_5 block_1078_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1083_5 : ∀ x : Fin 5, good (1083+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1088_5 : ∀ x : Fin 5, good (1088+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1083_10 : ∀ x : Fin 10, good (1083+x.val) := splitGood 1083 5 5 block_1083_5 block_1088_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1073_20 : ∀ x : Fin 20, good (1073+x.val) := splitGood 1073 10 10 block_1073_10 block_1083_10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1053_40 : ∀ x : Fin 40, good (1053+x.val) := splitGood 1053 20 20 block_1053_20 block_1073_20
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1093_5 : ∀ x : Fin 5, good (1093+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1098_5 : ∀ x : Fin 5, good (1098+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1093_10 : ∀ x : Fin 10, good (1093+x.val) := splitGood 1093 5 5 block_1093_5 block_1098_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1103_5 : ∀ x : Fin 5, good (1103+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1108_5 : ∀ x : Fin 5, good (1108+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1103_10 : ∀ x : Fin 10, good (1103+x.val) := splitGood 1103 5 5 block_1103_5 block_1108_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1093_20 : ∀ x : Fin 20, good (1093+x.val) := splitGood 1093 10 10 block_1093_10 block_1103_10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1113_5 : ∀ x : Fin 5, good (1113+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1118_5 : ∀ x : Fin 5, good (1118+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1113_10 : ∀ x : Fin 10, good (1113+x.val) := splitGood 1113 5 5 block_1113_5 block_1118_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1123_5 : ∀ x : Fin 5, good (1123+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1128_6 : ∀ x : Fin 6, good (1128+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1123_11 : ∀ x : Fin 11, good (1123+x.val) := splitGood 1123 5 6 block_1123_5 block_1128_6
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1113_21 : ∀ x : Fin 21, good (1113+x.val) := splitGood 1113 10 11 block_1113_10 block_1123_11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1093_41 : ∀ x : Fin 41, good (1093+x.val) := splitGood 1093 20 21 block_1093_20 block_1113_21
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1053_81 : ∀ x : Fin 81, good (1053+x.val) := splitGood 1053 40 41 block_1053_40 block_1093_41
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_972_162 : ∀ x : Fin 162, good (972+x.val) := splitGood 972 81 81 block_972_81 block_1053_81
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1134_5 : ∀ x : Fin 5, good (1134+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1139_5 : ∀ x : Fin 5, good (1139+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1134_10 : ∀ x : Fin 10, good (1134+x.val) := splitGood 1134 5 5 block_1134_5 block_1139_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1144_5 : ∀ x : Fin 5, good (1144+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1149_5 : ∀ x : Fin 5, good (1149+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1144_10 : ∀ x : Fin 10, good (1144+x.val) := splitGood 1144 5 5 block_1144_5 block_1149_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1134_20 : ∀ x : Fin 20, good (1134+x.val) := splitGood 1134 10 10 block_1134_10 block_1144_10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1154_5 : ∀ x : Fin 5, good (1154+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1159_5 : ∀ x : Fin 5, good (1159+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1154_10 : ∀ x : Fin 10, good (1154+x.val) := splitGood 1154 5 5 block_1154_5 block_1159_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1164_5 : ∀ x : Fin 5, good (1164+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1169_5 : ∀ x : Fin 5, good (1169+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1164_10 : ∀ x : Fin 10, good (1164+x.val) := splitGood 1164 5 5 block_1164_5 block_1169_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1154_20 : ∀ x : Fin 20, good (1154+x.val) := splitGood 1154 10 10 block_1154_10 block_1164_10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1134_40 : ∀ x : Fin 40, good (1134+x.val) := splitGood 1134 20 20 block_1134_20 block_1154_20
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1174_5 : ∀ x : Fin 5, good (1174+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1179_5 : ∀ x : Fin 5, good (1179+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1174_10 : ∀ x : Fin 10, good (1174+x.val) := splitGood 1174 5 5 block_1174_5 block_1179_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1184_5 : ∀ x : Fin 5, good (1184+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1189_5 : ∀ x : Fin 5, good (1189+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1184_10 : ∀ x : Fin 10, good (1184+x.val) := splitGood 1184 5 5 block_1184_5 block_1189_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1174_20 : ∀ x : Fin 20, good (1174+x.val) := splitGood 1174 10 10 block_1174_10 block_1184_10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1194_5 : ∀ x : Fin 5, good (1194+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1199_5 : ∀ x : Fin 5, good (1199+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1194_10 : ∀ x : Fin 10, good (1194+x.val) := splitGood 1194 5 5 block_1194_5 block_1199_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1204_5 : ∀ x : Fin 5, good (1204+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1209_6 : ∀ x : Fin 6, good (1209+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1204_11 : ∀ x : Fin 11, good (1204+x.val) := splitGood 1204 5 6 block_1204_5 block_1209_6
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1194_21 : ∀ x : Fin 21, good (1194+x.val) := splitGood 1194 10 11 block_1194_10 block_1204_11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1174_41 : ∀ x : Fin 41, good (1174+x.val) := splitGood 1174 20 21 block_1174_20 block_1194_21
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1134_81 : ∀ x : Fin 81, good (1134+x.val) := splitGood 1134 40 41 block_1134_40 block_1174_41
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1215_5 : ∀ x : Fin 5, good (1215+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1220_5 : ∀ x : Fin 5, good (1220+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1215_10 : ∀ x : Fin 10, good (1215+x.val) := splitGood 1215 5 5 block_1215_5 block_1220_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1225_5 : ∀ x : Fin 5, good (1225+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1230_5 : ∀ x : Fin 5, good (1230+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1225_10 : ∀ x : Fin 10, good (1225+x.val) := splitGood 1225 5 5 block_1225_5 block_1230_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1215_20 : ∀ x : Fin 20, good (1215+x.val) := splitGood 1215 10 10 block_1215_10 block_1225_10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1235_5 : ∀ x : Fin 5, good (1235+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1240_5 : ∀ x : Fin 5, good (1240+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1235_10 : ∀ x : Fin 10, good (1235+x.val) := splitGood 1235 5 5 block_1235_5 block_1240_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1245_5 : ∀ x : Fin 5, good (1245+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1250_5 : ∀ x : Fin 5, good (1250+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1245_10 : ∀ x : Fin 10, good (1245+x.val) := splitGood 1245 5 5 block_1245_5 block_1250_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1235_20 : ∀ x : Fin 20, good (1235+x.val) := splitGood 1235 10 10 block_1235_10 block_1245_10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1215_40 : ∀ x : Fin 40, good (1215+x.val) := splitGood 1215 20 20 block_1215_20 block_1235_20
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1255_5 : ∀ x : Fin 5, good (1255+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1260_5 : ∀ x : Fin 5, good (1260+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1255_10 : ∀ x : Fin 10, good (1255+x.val) := splitGood 1255 5 5 block_1255_5 block_1260_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1265_5 : ∀ x : Fin 5, good (1265+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1270_5 : ∀ x : Fin 5, good (1270+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1265_10 : ∀ x : Fin 10, good (1265+x.val) := splitGood 1265 5 5 block_1265_5 block_1270_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1255_20 : ∀ x : Fin 20, good (1255+x.val) := splitGood 1255 10 10 block_1255_10 block_1265_10
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1275_5 : ∀ x : Fin 5, good (1275+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1280_5 : ∀ x : Fin 5, good (1280+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1275_10 : ∀ x : Fin 10, good (1275+x.val) := splitGood 1275 5 5 block_1275_5 block_1280_5
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1285_5 : ∀ x : Fin 5, good (1285+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1290_6 : ∀ x : Fin 6, good (1290+x.val) := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1285_11 : ∀ x : Fin 11, good (1285+x.val) := splitGood 1285 5 6 block_1285_5 block_1290_6
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1275_21 : ∀ x : Fin 21, good (1275+x.val) := splitGood 1275 10 11 block_1275_10 block_1285_11
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1255_41 : ∀ x : Fin 41, good (1255+x.val) := splitGood 1255 20 21 block_1255_20 block_1275_21
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1215_81 : ∀ x : Fin 81, good (1215+x.val) := splitGood 1215 40 41 block_1215_40 block_1255_41
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_1134_162 : ∀ x : Fin 162, good (1134+x.val) := splitGood 1134 81 81 block_1134_81 block_1215_81
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_972_324 : ∀ x : Fin 324, good (972+x.val) := splitGood 972 162 162 block_972_162 block_1134_162
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_648_648 : ∀ x : Fin 648, good (648+x.val) := splitGood 648 324 324 block_648_324 block_972_324
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem block_0_1296 : ∀ x : Fin 1296, good (0+x.val) := splitGood 0 648 648 block_0_648 block_648_648

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem flags (i : Fin (6^4)) :
    (I (code (fun t : Fin 4 => W (residue (by decide : 0 < 6^4) (i.val+t.val)))) = i.val) ∧
    (∀ a : Fin 6, P (next (by decide : 0 < 6^4) i) a - P i a =
      indicator (W i) a - (if (W i).val = 0 then (1 : Int) else 0)) ∧
    (∀ a b : Fin 6, B a b ≤ P i a - P i b ∧ P i a - P i b ≤ B a b + 4) := by
  have f : good i.val := by simpa only [Nat.zero_add] using block_0_1296 i
  have eqr : residue (by decide : 0 < 6^4) i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simpa only [good, eqr] using f

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem certified : ∃ w : ℕ → Fin 6, IsDeBruijn 4 6 w ∧
    ∀ s L (a b : Fin 6), L ≤ 6^4 → occ w a s L ≤ occ w b s L + 4 :=
  of_tables (by decide : 0 < 6) W I P B (fun i => (flags i).1)
    (fun i => (flags i).2.1) (fun i => (flags i).2.2)
end DotDBConcrete


theorem OMA.solution : OMA.R_de_bruijn_minimum_discrepancy_R2_H2_R1_H4_R1.H1 := DotDBConcrete.certified
