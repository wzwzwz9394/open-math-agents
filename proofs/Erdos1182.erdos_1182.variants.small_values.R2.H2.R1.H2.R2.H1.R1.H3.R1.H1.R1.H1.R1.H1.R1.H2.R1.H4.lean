import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @MonMothma1ABY
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/377133
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/376867
-- Source: https://ftp.gwdg.de/pub/misc/EMIS/journals/EJC/Volume_5/PDF/v5i1r7.pdf

/- H4. Decode the cyclic edge lists as symmetric adjacency matrices.
The neighbors of each of the original seven vertices form a maximal
independent subset of the exterior. These rows intersect pairwise.
They cover every exterior vertex and every exterior nonedge with no
common exterior neighbor.

For each matrix, branch on the largest available row witnessing a
chosen requirement, permuting the seven vertices to place it next.
A branch closes by exhausting the witnesses, exceeding the edge
budget, violating the small-support condition, exhibiting a forbidden
placement, or finding one of six profiles. In the last case the
witness permutes exactly the original seven vertices, preserving
multiplicity of the three-bit columns. All branches are checked
in the kernel. -/

open Finset SimpleGraph

namespace Joint22

abbrev V := Fin 11 ⊕ Fin 7

def ext (w : ℕ) (i j : Fin 11) := w.testBit (11*i.val+j.val) = true

def rel (w : ℕ) (r : Fin 7 → ℕ) : V → V → Prop
  | .inl i, .inl j => ext w i j
  | .inl i, .inr a | .inr a, .inl i => (r a).testBit i.val = true
  | .inr _, .inr _ => False

def freq (r : Fin 7 → ℕ) (i : Fin 11) := univ.filter fun a => (r a).testBit i.val = true

def wt (n : ℕ) := ((univ : Finset (Fin 11)).filter fun i => n.testBit i.val = true).card

def de (w : ℕ) := ∑ i : Fin 11, ((univ : Finset (Fin 11)).filter
  fun j => w.testBit (11*i.val+j.val) = true).card

structure Bad (w : ℕ) (r : Fin 7 → ℕ) : Prop where
  small : ∀ a, r a < 2048
  sym : ∀ i j, ext w i j → ext w j i
  row : ∀ a (i : Fin 11), (r a).testBit i.val = true ↔ ∀ j : Fin 11, (r a).testBit j.val = true → ¬ext w i j
  meet : ∀ a b, a ≠ b → ∃ i : Fin 11, (r a).testBit i.val = true ∧ (r b).testBit i.val = true
  cover : ∀ i j, ¬ext w i j → (i = j ∨ ¬∃ k, ext w i k ∧ ext w j k) →
    ∃ a, (r a).testBit i.val = true ∧ (r a).testBit j.val = true
  loopless : ∀ i, ¬ext w i i
  budget : 2 * (∑ a, wt (r a)) + de w ≤ 92
  low : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    (freq r i).card ≤ 2 → (freq r j).card ≤ 2 → (freq r k).card ≤ 2 →
    (freq r i).card = 2 ∧ Disjoint (freq r i) (freq r j)
  block : ∀ a b : Fin 7, ∀ f : Fin 10 ↪ V,
    (∀ i, f i = .inr a ∨ f i = .inr b ∨ ∃ j, f i = .inl j) →
    (∀ i j, i < j → (72057645653176374 : ℕ).testBit (i.val*10+j.val) = false →
      ¬rel w r (f i) (f j)) → False
  deny : ∀ (t : Fin 3 ↪ V) (s : Fin 7 ↪ V), (∀ i, ∃ u, t i = .inl u) →
    (∀ j, ∃ a, s j = .inr a) →
    ∀ c ∈ ([13471746,14004224,14029312,14033409,14372864,16388608] : List ℕ),
      (∀ i j, i < j → (rel w r (t i) (t j) ↔ c.testBit (i.val+j.val-1) = true)) →
      (∀ i j, rel w r (t i) (s j) ↔ c.testBit (3*(j.val+1)+i.val) = true) → False

def Kill (w : ℕ) : Prop := ∀ r : Fin 7 → ℕ, (∀ p : Equiv.Perm (Fin 7), Bad w (r ∘ p)) → False

end Joint22

open Finset
namespace Joint22

/- The bit at position r stands for the entire eleven-bit row r. -/
def plane (j : Fin 11) : ℕ :=
  match j.val with
  | 0 => 21544670714207338200476584459113301306962735113143656021420230285016436759245260595464800941015275642459145307281265346329413039433660614063392101590965522080420584911533997394500131833593101404530705092256045045517861479095079837441225396225650780313721097234690870028591717261027377205738368266082620257014609555593112228280456649857709712996570784023550881372051870439554017461805640209433505728576118077817295735812307904905065567434867763936269131742155524820818083789807213473150104734484620882313119028387104465290030664845568665758810350110926291557029068090288819736430212319069968098795703902407373064153770
  | 1 => 25853604857048805840571901350935961568355282135772387225704276342019724111094312714557761129218330770950974368737518415595295647320392736876070521909158626496504701893840796873400158200311721685436846110707254054621433774914095804929470475470780936376465316681629044034310060713232852646886041919299144308417531466711734673936547979829251655595884940828261057646462244527464820954166768251320206874291341693380754882974769485886078680921841316723522958090586629784981700547768656167780125681381545058775742834064525358348036797814682398910572420133111549868434881708346583683716254782883961718554844682888847676984524
  | 2 => 30416005714175065694790472177571719492182684865614573206710913343552616601287426723009130740256859730530558080867668724229759585082814984560082966951951325290005531639812702204000186118013790218160995424361475358378157382251877417564082912318565807501723901978387110628600071427332767819865931669763699186373566431425570204631232917446178418348099930386189479584073228855840965828431492060376713969754519639271476332911493512807151389319813313792379950694807799747037294762080771962094265507507700069147932745958265127468278585664332234012438141333072411609923390245113627863195593862216425551240993744575114914099440
  | 3 => 32191258965975166805381355767702364598730312386953945183756297390841679827043502212678924363229049987176310498038933435760679405223835314398220105100897900696036982902836789881276461572372571748403855079479849406532524544640119290184554677628987936344236970187242389459063110615698493568107133907298545442387587818473755236029943009904126575061024050836745285785478281123691605857328271752616599999117623898372924367906327764527413143560269343780262048984388021522156203016676925967663969720008149489526216758368280601834131421403495593974253597052901540692214638702999637271553313348338006809095526453402456251498240
  | 4 => 32316512960456508147453349385365121560029673505996215291052295923497502161845157660200677353335759292556934560431168784130592175847026458411091401113848279332188918918220823044523566226246795557791574734716850819454473882554323944334074207708109530615683335254269363676864674514061298027570754749667911282871724029983449112545310443072040154819642253271451940772360453967833714276902233168258408946731567076945106428632575740174062980318251379617483264824158211574922576695198259201131389838088044481970625035728915228891636395882917773452463381865274549723395723172372127735020455495580422417626880638757562929315840
  | 5 => 32317006063786617977917430647786889867906369439928774745874403061933612682200576450810216481426203250827948543126557362463291876111646222960360790085163651852238641429717120847798370265322261673906889097924268663692940257295126353200399956021066277899174676540581348497257723324380162489733907944315511759482739072698058393384635692285896212301876001058488500506831120565403102471120452564365415396618005887063102909747528554645081362840155633503159179847489820241277356288078525972093195870585301724764277428214574822136154041715694457110709920357539707654728889907475699213364849177130473778351627777064507057111040
  | 6 => 32317006071311007298962968279132820423318564169544585575840362784271006144270719271112334871465990491032121249854708136351097131222229533897039842809000575024469795858601452903608286950487291036173656424642694699111215656720330692156806652878176294560992911131049744850351554674082581482982160517647675979048835286736621524221873911053756802868040397366267058518789526418606983189736261563041441886139662520217871559010598356884184331324030205339382405674779699808810844071987274263786247133048684130104820097246644482379610721840409187043258179179795737779347699068638486420172878212978512006155262375419323025981440
  | 7 => 32317006071311007300714876688669951960349131524534694890724875563828770168877477517674144147156520330032050859708107053367541780354298485118594865664828671846811824087147165337278333530998363043786544832224103197459486604404605511324149101655290064231896878300552753692653117794267740933710191915457110569482353408144600202632326067708533016730171645788373932339760925266412651919717201339056200596183833289262707915216292923080049316321410249206727677420171938451885976792643871821700059247191423513203065085185628574928209860250798213758159017512799345696238071622024309939738578610163879497403419196726710621962240
  | 8 => 32317006071311007300714876688669951960444102669715484032130345427524655138867611798085573559146505641014799895848992131558773898897874931575600122725169680536153603186965708812344954253910382450831936435667181350651846563501034918154134916228896586215374039929970959986026631115266885080258995661844475996688216120407152368914262326688954297921116905358475567711539686747169438627081137712541397537050050280114428159335126130122919957080213913170378129944336867880090300295888143939010064438356220959263775585323618856951444769654532129484978655322733173025761463008789789037153537230130181217227468995996591943843840
  | 9 => 32317006071311007300714876688669951960444102669715484032130345427524655138867890893197201411522913463688717960921898019494119559150490921095088152386448280710318450446268407511633591722075539194702809692695116208601753153385228164358637425253452063124531982403270024154882788029124087013649227429510942494747442647489815192386233134523565554286718296887677415327531178143142900963914851815895844970678619654931422375297655621241901859303687650732732577258002390973227976426601145541195422760363881209530177954039354611088039227582300249931078656601680784145297277963248059010428202344946224651318834406502274474967040
  | 10 => 32317006071311007300714876688669951960444102669715484032130345427524655138867890893197201411522913463688717960921898019494119559150490921095088152386448283120630877367300996091750197750389652106796057638384067568276792218642619756161838094338476170470581645852036305042887575891541065808607552399123930385521734564076182110829912044267485667021494378337432091400804375578173293516902959351017550115541769580704823489838590463999939561383487229281910850182593813106849357791285954724448854882125685229350225459628571692166207846586010535756741612055848610098380251624748643306405371232666472431888720497281435372093440
  | _ => 0

/-- Double the range of row indices at each step. The new top coordinate
is constant on each half, and every earlier coordinate repeats. -/
private def stripe : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, j =>
    if j = n then (2^(2^n)-1) <<< (2^n)
    else
      let s := stripe n j
      (s % 2^(2^n)) ||| (s <<< (2^n))

private lemma stripe_bit (n j r : ℕ) (hj : j < n) (hr : r < 2^n) :
    (stripe n j).testBit r = r.testBit j := by
  induction n generalizing r with
  | zero => omega
  | succ n ih =>
    rw [stripe]
    by_cases top : j = n
    · subst j
      rw [if_pos rfl, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
      by_cases small : r < 2^n
      · simp [Nat.not_le.mpr small, Nat.testBit_lt_two_pow small]
      · have ge := le_of_not_gt small
        have h := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt ge hr
        rw [pow_succ] at hr
        have low : r-2^n < 2^n := by omega
        simp [ge, low, h]
    have lt : j < n := by omega
    rw [if_neg top, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
    by_cases small : r < 2^n
    · simp [small, Nat.not_le.mpr small, ih r lt small]
    · have ge := le_of_not_gt small
      rw [pow_succ] at hr
      have low : r-2^n < 2^n := by omega
      have eq := Nat.testBit_two_pow_add_gt lt (r-2^n)
      rw [Nat.add_sub_of_le ge] at eq
      simp [small, ge, ih _ lt low, eq]

lemma plane_test (j : Fin 11) (r : ℕ) (h : r < 2048) :
    (plane j).testBit r = r.testBit j.val := by
  have check : ∀ i : Fin 11, plane i = stripe 11 i.val := by decide +kernel
  rw [check]
  exact stripe_bit 11 j.val r j.isLt h

end Joint22

open Finset

namespace Joint22

/-- Bit r selects row r when it has exactly k set bits. -/
def weight (k : ℕ) : ℕ :=
  match k with
  | 0 => 1
  | 1 => 179769313486231590772930519078902473361797697894230657273430081157732675805500963132708477322407536021120113879871393357658789768814416622492847430639474137785575823367462584850327217807092221598818903544478383492399594404106492955136682001652441599490349185725132392579608366724924030754344708122696132657430
  | 2 => 2410312426921032588580116606028314112912093247945688951359675039065257391591824016533474352905509900144103494451965296484684443235475071898222658368829255180482953399512369941847013126361974890620550984997027949443944532917106183479668104502023203572183749058944382918032018372642386665224410530249876456841339497713264291035871937159637907791472919270875087843821492073515367643372930617460949209938294552740226842361650211883753910474535993914703963399002658408
  | 3 => 279095111627852376407822673918065072906708122163311893103354461712884642205142861434192485347138706027240834368586533537133190739040082674138612363046121519318672146739210186084456150754792306907990161873493147136641499322327357934083238276835453590634136702858952629708364109477609388885192783383733771088279388900920745501814256705663441809518118520928818211259868422112619688773314781133366631253014216797526576807875198800107420847760864041577616653282424011814722611704091050384700229410511044937808509182312225600726929124334546479232
  | 4 => 94971145180789141410618259793506084329666453574771587414877914304385187779968579959107397480065519351847829916088912284781246091841784589855470256989333966423345645862314723528557757385328265642817679807255544576423097802370246213537366987860234872795877148145078473324399250180412693483349194426970144341723766268193185786464612494168206482427001769949702370472310284496619626237541952367652407868977325108169221657037255968763390046264914221840710167131125392152711784308392228385148851956061921732673615086921110248332008223472187528831726452025682549409511276971926927474688
  | 5 => 1751908409945035750266615943638765129068846031046325083288914226122824880982094687959738469840545329867823648152572052590216249677007485250234320724390333253064254665955068014185035012521348162310515028534374475936159084157282844624613351021014369479438365473568592362573356476061821791727870009249130840400926289791323942340161117192170102964790555991689929700191205779939738657110663312726144603067087651916068253734139202281752948865410335903491923893844964666782239896484046894701989098481139614773177728689363055186780029098715335598367029666363748757975828855689162975876606677157279384469504
  | 6 => 7524504624649446572185528676635300568431178264212244210737446673776412957921921441877900339979010684667552628574133104860819977029257224373881785655582968017086828599227344594239981602810274587778143007230959719470257585554766212668153541136675885795554972767703543274392611028418817944154731925141298127006118883645946152678307997311707163220893613894595542116337791639335450818211256615054965954860764614507251090708525956582363805700257768018131294498002979167322193673107123656155633223668162252497548531996889382409919007141378799835264024677828286891726838100082332892210219386049448218461500298231808
  | 7 => 495210190933973496468325969700249724590249280588471023445044163248177007576812552628452813590088173341381202313968562418229561131625082293847788147338457465398039285554856179220898708464908438339928314067421991335096206761217346471568582859000911969643986028457212993860706233597661174367794375377042241020628956399772624941621392938879545111769835550162730789415340201825314859274981267687918409865198093958890182252603684622152895730593590190699391445726837513205966989440586657423150131254127056307740470771660852484672461761294468808089439759165321003351378522919847536078011282717800468016263189570684715008
  | _ => 0

/-- Split the rows by their highest bit. In the upper block this bit
contributes one to the required weight. -/
private def layer : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | n+1, k =>
    let top := if k = 0 then 0 else layer n (k-1)
    (layer n k % 2^(2^n)) ||| (top <<< (2^n))

private def wtN (n r : ℕ) := ((univ : Finset (Fin n)).filter fun i => r.testBit i.val = true).card

private lemma wtN_step (n r : ℕ) :
    wtN (n+1) r = wtN n r + if r.testBit n then 1 else 0 := by
  have eq (m) : wtN m r = ∑ i : Fin m, if r.testBit i.val then (1 : ℕ) else 0 := by
    rw [sum_boole, Nat.cast_id]
    rfl
  rw [eq, eq, Fin.sum_univ_castSucc]
  rfl

private lemma layer_bit (n k r : ℕ) (hr : r < 2^n) :
    (layer n k).testBit r = true ↔ wtN n r = k := by
  induction n generalizing k r with
  | zero =>
    have e : r = 0 := by simpa using hr
    subst r
    by_cases hk : k = 0 <;> simp [layer, wtN, Ne.symm, *]
  | succ n ih =>
    rw [layer, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, wtN_step]
    by_cases small : r < 2^n
    · simp [small, Nat.not_le.mpr small, Nat.testBit_lt_two_pow small, ih _ _ small]
    · have ge := le_of_not_gt small
      have h := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt ge hr
      rw [pow_succ] at hr
      have low : r-2^n < 2^n := by omega
      have eq : wtN n r = wtN n (r-2^n) := by
        unfold wtN
        congr 1
        ext i
        have b := Nat.testBit_two_pow_add_gt i.isLt (r-2^n)
        rw [Nat.add_sub_of_le ge] at b
        simp only [mem_filter, b]
      by_cases hk : k = 0
      · simp [hk, small, ge, h]
      · simp [hk, small, ge, h, eq, ih _ _ low]
        omega

lemma weight_test (k r : ℕ) (hk : k ≤ 7) (hr : r < 2048) :
    (weight k).testBit r = true ↔ wt r = k := by
  have check : ∀ i : Fin 8, weight i.val = layer 11 i.val := by decide +kernel
  have eq : weight k = layer 11 k := check ⟨k, by omega⟩
  rw [eq]
  exact layer_bit 11 k r hr

end Joint22

namespace Joint22

def touches (a : ℕ) : ℕ :=
  (List.finRange 11).foldr (fun j t => if a.testBit j.val then plane j ||| t else t) 0

def rowX (w : ℕ) (i : Fin 11) := (w >>> (11*i.val)) % 2048

lemma rowX_bit (w : ℕ) (i j : Fin 11) :
    (rowX w i).testBit j.val = true ↔ ext w i j := by
  unfold rowX ext
  rw [show 2048 = 2^11 by decide, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp [j.isLt, Nat.add_comm]

lemma touches_bit {v : ℕ} (hv : v < 2048) (a : ℕ) :
    (touches a).testBit v = true ↔
    ∃ j : Fin 11, a.testBit j.val = true ∧ v.testBit j.val = true := by
  have fold (xs : List (Fin 11)) :
      (xs.foldr (fun j t => if a.testBit j.val then plane j ||| t else t) (0:ℕ)).testBit v = true ↔
      ∃ j ∈ xs, a.testBit j.val = true ∧ v.testBit j.val = true := by
    induction xs with
    | nil => simp
    | cons j xs ih =>
      cases h : a.testBit j.val <;>
        simp [h, plane_test j v hv, ih]
  simp [touches, fold]

def start (w : ℕ) := (List.finRange 11).foldr
    (fun i d => (plane i ^^^ touches (rowX w i)) &&& d) (2^2048-1)

variable {w : ℕ} {r : Fin 7 → ℕ}

lemma start_ok (h : Bad w r) (a : Fin 7) : (start w).testBit (r a) = true := by
  have hd (i : Fin 11) : (plane i ^^^ touches (rowX w i)).testBit (r a) = true := by
    have hn : (r a).testBit i.val = true ↔ ¬(touches (rowX w i)).testBit (r a) = true := by
      rw [h.row, touches_bit (h.small a)]
      simp only [rowX_bit, not_exists, not_and]
      exact forall_congr' fun j => ⟨fun t e b => t b e, fun t b e => t e b⟩
    rw [Nat.testBit_xor, plane_test _ _ (h.small a)]
    revert hn
    cases (r a).testBit i.val <;> cases (touches (rowX w i)).testBit (r a) <;> decide
  have fold (l : List (Fin 11)) :
      (l.foldr (fun i d => (plane i ^^^ touches (rowX w i)) &&& d) (2^2048-1)).testBit (r a) = true := by
    induction l with
    | nil => rw [List.foldr_nil, Nat.testBit_two_pow_sub_one, decide_eq_true (h.small a)]
    | cons i l ih => simp only [List.foldr_cons, Nat.testBit_land, hd, ih, Bool.true_and]
  exact fold _

end Joint22

namespace Joint22

private def total : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => total n f + f n

private theorem sum_total (n : ℕ) (f : ℕ → ℕ) : total n f = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, ih, Fin.sum_univ_castSucc]
    rfl

private def cnt (r : ℕ) := total 11 (fun j => if r.testBit j then 1 else 0)

private lemma cnt_eq (r : ℕ) : cnt r = wt r := by
  rw [cnt, sum_total, sum_boole, Nat.cast_id]
  rfl

private def mx (w : ℕ) := total 11 fun i => cnt ((w >>> (11*i)) % 2048)

private lemma mx_eq (w : ℕ) : mx w = de w := by
  rw [mx, sum_total, de]
  apply sum_congr rfl
  intro i _
  change cnt (rowX w i) = _
  rw [cnt_eq, wt]
  simp only [rowX_bit, ext]

def excess (w k : ℕ) (p : Fin 7 → ℕ) (D t : ℕ) : Bool :=
  let l := t >>> 4
  decide (l ≤ 8) &&
    (List.range l).all (fun i => (D &&& weight i) == 0) &&
    decide (92 < mx w + 2 * total 7 (fun a => if a < k then cnt (p ⟨a % 7, Nat.mod_lt _ (by decide)⟩) else l))

lemma excess_ok {w k D t : ℕ} {p r : Fin 7 → ℕ} (h : Bad w r)
    (pre : ∀ a : Fin 7, a.val < k → p a = r a)
    (dom : ∀ a : Fin 7, k ≤ a.val → D.testBit (r a) = true)
    (ok : excess w k p D t = true) : False := by
  simp only [excess, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq, mx_eq, sum_total] at ok
  have le : (∑ a : Fin 7, if a.val < k then cnt (p ⟨a.val % 7, Nat.mod_lt _ (by decide)⟩) else t >>> 4) ≤
      ∑ a, wt (r a) := by
    apply sum_le_sum
    intro a _
    split
    · next ha =>
      have e : (⟨a.val % 7, Nat.mod_lt _ (by decide)⟩ : Fin 7) = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
      rw [e, pre a ha, cnt_eq]
    · next ha =>
      by_contra! hl
      have z := congrArg (fun u : ℕ => u.testBit (r a)) (ok.1.2 _ hl)
      have eq := (weight_test (wt (r a)) (r a) (by have := ok.1.1; omega) (h.small a)).mpr (rfl : wt (r a) = _)
      simp [dom a (by omega), eq] at z
  have := h.budget
  omega

end Joint22

open Finset

namespace Joint22

private def lowCol (k : ℕ) (p : Fin 7 → ℕ) (i : Fin 11) : ℕ :=
  let b := fun a : Fin 7 => (decide (k ≤ a.val) || (p a).testBit i.val).toNat
  b 0 + 2*b 1 + 4*b 2 + 8*b 3 + 16*b 4 + 32*b 5 + 64*b 6

/-- Each unassigned row counts as a possible member of each support.
The tables recognize masks of cardinality at most two and at most three. -/
def lowCheck (k : ℕ) (p : Fin 7 → ℕ) (t : ℕ) : Bool :=
  let x : Fin 11 := ⟨t%11, Nat.mod_lt _ (by decide)⟩
  let y : Fin 11 := ⟨t/11%11, Nat.mod_lt _ (by decide)⟩
  let z : Fin 11 := ⟨t/121%11, Nat.mod_lt _ (by decide)⟩
  let A := lowCol k p x
  let B := lowCol k p y
  let C := lowCol k p z
  let two : ℕ := 79229376586725831460974434175
  let three : ℕ := 5214401853277568295361350912147455
  decide (x ≠ y ∧ x ≠ z ∧ y ≠ z) &&
    two.testBit A && two.testBit B && two.testBit C && three.testBit (A ||| B)

private def lowSet (n : ℕ) := (univ : Finset (Fin 7)).filter fun a => n.testBit a.val = true

set_option maxHeartbeats 800000 in
private lemma low_tables (n : ℕ) :
    ((79229376586725831460974434175 : ℕ).testBit n = true → (lowSet n).card ≤ 2) ∧
    ((5214401853277568295361350912147455 : ℕ).testBit n = true → (lowSet n).card ≤ 3) := by
  by_cases hn : n < 128
  · have tab : ∀ a : Fin 128,
        ((79229376586725831460974434175 : ℕ).testBit a.val = true → (lowSet a.val).card ≤ 2) ∧
        ((5214401853277568295361350912147455 : ℕ).testBit a.val = true → (lowSet a.val).card ≤ 3) := by
      decide +kernel
    exact tab ⟨n, hn⟩
  · have ub : 2^128 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide) (by omega)
    have t := Nat.testBit_lt_two_pow ((show (79229376586725831460974434175 : ℕ) < 2^128 by decide).trans_le ub)
    have u := Nat.testBit_lt_two_pow ((show (5214401853277568295361350912147455 : ℕ) < 2^128 by decide).trans_le ub)
    simp [t, u]

private lemma low_subset {k : ℕ} {p r : Fin 7 → ℕ}
    (pre : ∀ a : Fin 7, a.val < k → p a = r a) (i : Fin 11) :
    freq r i ⊆ lowSet (lowCol k p i) := by
  have tab : ∀ a b c d e f g : Bool,
      let n := a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat +
        16*e.toNat + 32*f.toNat + 64*g.toNat
      n.testBit 0 = a ∧ n.testBit 1 = b ∧ n.testBit 2 = c ∧ n.testBit 3 = d ∧
      n.testBit 4 = e ∧ n.testBit 5 = f ∧ n.testBit 6 = g := by decide +kernel
  let b := fun a : Fin 7 => decide (k ≤ a.val) || (p a).testBit i.val
  have v := tab (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6)
  have read (a : Fin 7) : (lowCol k p i).testBit a.val = b a := by
    fin_cases a
    · exact v.1
    · exact v.2.1
    · exact v.2.2.1
    · exact v.2.2.2.1
    · exact v.2.2.2.2.1
    · exact v.2.2.2.2.2.1
    · exact v.2.2.2.2.2.2
  intro a ha
  refine mem_filter.mpr ⟨mem_univ a, ?_⟩
  rw [read]
  by_cases h : a.val < k
  · simp [b, pre a h, (mem_filter.mp ha).2]
  · simp [b, le_of_not_gt h]

lemma lowCheck_ok {w k : ℕ} {p r : Fin 7 → ℕ} {t : ℕ}
    (h : Bad w r) (pre : ∀ a : Fin 7, a.val < k → p a = r a)
    (ok : lowCheck k p t = true) : False := by
  let x : Fin 11 := ⟨t%11, Nat.mod_lt _ (by decide)⟩
  let y : Fin 11 := ⟨t/11%11, Nat.mod_lt _ (by decide)⟩
  let z : Fin 11 := ⟨t/121%11, Nat.mod_lt _ (by decide)⟩
  let m := lowCol k p
  simp only [lowCheck, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨xy, xz, yz⟩, tx⟩, ty⟩, tz⟩, tu⟩ := ok
  have sx := (card_le_card (low_subset pre x)).trans ((low_tables (m x)).1 tx)
  have sy := (card_le_card (low_subset pre y)).trans ((low_tables (m y)).1 ty)
  have sz := (card_le_card (low_subset pre z)).trans ((low_tables (m z)).1 tz)
  have sub : freq r x ∪ freq r y ⊆ lowSet (m x ||| m y) := by
    intro a ha
    refine mem_filter.mpr ⟨mem_univ a, ?_⟩
    rw [Nat.testBit_or, Bool.or_eq_true]
    exact (mem_union.mp ha).imp
      (fun hi => (mem_filter.mp (low_subset pre x hi)).2)
      (fun hi => (mem_filter.mp (low_subset pre y hi)).2)
  have bound := (card_le_card sub).trans ((low_tables _).2 tu)
  obtain ⟨cx, dis⟩ := h.low x y z xy xz yz sx sy sz
  have cy := (h.low y x z (Ne.symm xy) yz xz sy sx sz).1
  rw [card_union_of_disjoint dis, cx, cy] at bound
  omega

end Joint22

namespace Joint22

-- Evaluate universal statements on small initial segments.
private def leafAll (n : ℕ) (q : ℕ → Bool) : Bool :=
  match n with
  | 0 => true
  | j+1 => q j && leafAll j q

private def leafVertex (x : ℕ) : V :=
  if h : x < 11 then .inl ⟨x,h⟩ else .inr ⟨(x-11)%7,Nat.mod_lt _ (by decide)⟩

private def leafDigit (z i : ℕ) : ℕ := z / 18^i % 18

private def readV (z i : ℕ) := leafVertex (leafDigit z i)

private def visible (k : ℕ) : V → Bool
  | .inl _ => true
  | .inr a => decide (a.val < k)

private def leafEdge (w : ℕ) (p : Fin 7 → ℕ) : V → V → Bool
  | .inl i, .inl j => w.testBit (11*i.val+j.val)
  | .inl i, .inr a | .inr a, .inl i => (p a).testBit i.val
  | .inr _, .inr _ => false

private def validLabels (k n z : ℕ) : Bool :=
  leafAll n (fun j => visible k (readV z j) &&
    leafAll j (fun i => leafDigit z i != leafDigit z j))

private def leafPair (a b : Fin 7) : V → Bool
  | .inl _ => true
  | .inr c => c.val == a.val || c.val == b.val

private def leafKey (t : ℕ) : ℕ :=
  ([13471746,14004224,14029312,14033409,14372864,16388608] :
    List ℕ).getD (t % 8) 13471746

private def checkBlock (w k : ℕ) (p : Fin 7 → ℕ) (a b : Fin 7) (z : ℕ) : Bool :=
  validLabels k 10 z && leafAll 10 (fun j =>
    leafPair a b (readV z j) && leafAll j (fun i =>
      (72057645653176374 : ℕ).testBit (i*10+j) ||
      !leafEdge w p (readV z i) (readV z j)))

private def exterior : V → Bool
  | .inl _ => true
  | .inr _ => false

private def checkProfile (w k : ℕ) (p : Fin 7 → ℕ) (c z : ℕ) : Bool :=
  validLabels k 10 z &&
  leafAll 3 (fun i => exterior (readV z i)) &&
  leafAll 7 (fun j => !exterior (readV z (j+3))) &&
  leafAll 3 (fun j => leafAll j (fun i =>
    leafEdge w p (readV z i) (readV z j) == c.testBit (i+j-1))) &&
  leafAll 3 (fun i => leafAll 7 (fun j =>
    leafEdge w p (readV z i) (readV z (j+3)) == c.testBit (3*(j+1)+i)))

def terminal (w k : ℕ) (p : Fin 7 → ℕ) (op t : ℕ) : Bool :=
  if op = 125 then
    checkBlock w k p (Fin.ofNat 7 ((t >>> 3) % 8)) (Fin.ofNat 7 (t % 8)) (t >>> 6)
  else if op = 126 then checkProfile w k p (leafKey t) (t >>> 3)
  else false

private lemma leafAll_ok {n : ℕ} {q : ℕ → Bool} (h : leafAll n q = true) :
    ∀ i < n, q i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [leafAll, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
    · exact h.1
    · exact ih h.2 i lt

private def leafName : V → ℕ
  | .inl i => i.val
  | .inr a => a.val + 11

private lemma name_digit (z i : ℕ) : leafName (readV z i) = leafDigit z i := by
  have lt : leafDigit z i < 18 := Nat.mod_lt _ (by decide)
  unfold readV leafVertex
  split
  · rfl
  · simp only [leafName]
    omega

private lemma distinct_labels {k n z : ℕ} (h : validLabels k n z = true)
    (i j : ℕ) (hi : i < n) (hj : j < n) (e : readV z i = readV z j) : i = j := by
  have sep (x y : ℕ) (hy : y < n) (lt : x < y) : leafDigit z x ≠ leafDigit z y := by
    have a := leafAll_ok h y hy
    rw [Bool.and_eq_true] at a
    exact bne_iff_ne.mp (leafAll_ok a.2 x lt)
  have q := congrArg leafName e
  rw [name_digit, name_digit] at q
  rcases lt_trichotomy i j with lt | eq | gt
  · exact (sep i j hj lt q).elim
  · exact eq
  · exact (sep j i hi gt q.symm).elim

private lemma realEdge {w k : ℕ} {p r : Fin 7 → ℕ}
    (pre : ∀ a : Fin 7, a.val < k → p a = r a)
    {n z : ℕ} (h : validLabels k n z = true) (i j : ℕ) (hi : i < n) (hj : j < n) :
    rel w r (readV z i) (readV z j) ↔ leafEdge w p (readV z i) (readV z j) = true := by
  have seen (x : ℕ) (hx : x < n) : visible k (readV z x) = true :=
    (Bool.and_eq_true _ _ |>.mp (leafAll_ok h x hx)).1
  have a := seen i hi
  have b := seen j hj
  generalize readV z i = u at a ⊢
  generalize readV z j = v at b ⊢
  rcases u with i | i <;> rcases v with j | j
  · exact Iff.rfl
  · simp only [visible, decide_eq_true_eq] at b
    simp only [rel, leafEdge, pre j b]
  · simp only [visible, decide_eq_true_eq] at a
    simp only [rel, leafEdge, pre i a]
  · simp [rel, leafEdge]

private lemma pair_ok (a b : Fin 7) (v : V) (h : leafPair a b v = true) :
    v = .inr a ∨ v = .inr b ∨ ∃ j, v = .inl j := by
  rcases v with j | c
  · exact .inr (.inr ⟨j,rfl⟩)
  · simp only [leafPair, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact .inl (congrArg Sum.inr (Fin.ext h))
    · exact .inr (.inl (congrArg Sum.inr (Fin.ext h)))

private lemma leafKey_mem (t : ℕ) :
    leafKey t ∈ ([13471746,14004224,14029312,14033409,14372864,16388608] :
      List ℕ) := by
  have f : ∀ i : Fin 8,
      ([13471746,14004224,14029312,14033409,14372864,16388608] :
        List ℕ).getD i.val 13471746 ∈
      [13471746,14004224,14029312,14033409,14372864,16388608] := by decide
  exact f ⟨t % 8, Nat.mod_lt _ (by decide)⟩

private lemma block_ok {w k z : ℕ} {p r : Fin 7 → ℕ} {a b : Fin 7} (h : Bad w r)
    (pre : ∀ a : Fin 7, a.val < k → p a = r a)
    (ok : checkBlock w k p a b z = true) : False := by
  rw [checkBlock, Bool.and_eq_true] at ok
  let f : Fin 10 ↪ V := ⟨fun i => readV z i.val, fun i j e =>
    Fin.ext (distinct_labels ok.1 _ _ i.isLt j.isLt e)⟩
  apply h.block a b f
  · intro i
    have q := leafAll_ok ok.2 i.val i.isLt
    rw [Bool.and_eq_true] at q
    exact pair_ok a b _ q.1
  · intro i j lt mask edge
    have q := leafAll_ok ok.2 j.val j.isLt
    rw [Bool.and_eq_true] at q
    have yes := (realEdge (w := w) pre ok.1 i.val j.val i.isLt j.isLt).mp edge
    have no := leafAll_ok q.2 i.val lt
    simp [yes, mask] at no

private lemma profile_ok {w k z c : ℕ} {p r : Fin 7 → ℕ} (h : Bad w r)
    (pre : ∀ a : Fin 7, a.val < k → p a = r a)
    (mem : c ∈ ([13471746,14004224,14029312,14033409,14372864,16388608] :
      List ℕ)) (ok : checkProfile w k p c z = true) : False := by
  simp only [checkProfile, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨valid, outer⟩, inner⟩, tri⟩, cross⟩ := ok
  have a (i : Fin 3) : i.val < 10 := by omega
  have b (i : Fin 7) : i.val+3 < 10 := by omega
  let t : Fin 3 ↪ V := ⟨fun i => readV z i.val, fun i j e =>
    Fin.ext (distinct_labels valid _ _ (a i) (a j) e)⟩
  let s : Fin 7 ↪ V := ⟨fun i => readV z (i.val+3), fun i j e =>
    Fin.ext (Nat.add_right_cancel (distinct_labels valid _ _ (b i) (b j) e))⟩
  refine h.deny t s ?_ ?_ c mem ?_ ?_
  · intro i
    have q : exterior (t i) = true := leafAll_ok outer i.val i.isLt
    cases h : t i with
    | inl v => exact ⟨v,rfl⟩
    | inr a => simp [h,exterior] at q
  · intro j
    have q : (!exterior (s j)) = true := leafAll_ok inner j.val j.isLt
    cases h : s j with
    | inl v => simp [h,exterior] at q
    | inr a => exact ⟨a,rfl⟩
  · intro i j lt
    have q := leafAll_ok (leafAll_ok tri j.val j.isLt) i.val lt
    exact (realEdge pre valid _ _ (a i) (a j)).trans (Bool.eq_iff_iff.mp (beq_iff_eq.mp q))
  · intro i j
    have q := leafAll_ok (leafAll_ok cross i.val i.isLt) j.val j.isLt
    exact (realEdge pre valid _ _ (a i) (b j)).trans (Bool.eq_iff_iff.mp (beq_iff_eq.mp q))

lemma terminal_ok {w k : ℕ} {p r : Fin 7 → ℕ} {op t : ℕ}
    (h : Bad w r) (pre : ∀ a : Fin 7, a.val < k → p a = r a)
    (ok : terminal w k p op t = true) : False := by
  unfold terminal at ok
  split at ok
  · exact block_ok h pre ok
  split at ok
  · exact profile_ok h pre (leafKey_mem t) ok
  contradiction

end Joint22

namespace Joint22

private def ask (w k : ℕ) (p : Fin 7 → ℕ) (D : ℕ) (i j : Fin 11) : Option ℕ :=
  if ((!w.testBit (11*i.val+j.val)) &&
      (i == j || (rowX w i &&& rowX w j) == 0) &&
      (List.finRange 7).all (fun a =>
        !(decide (a.val < k) && (p a).testBit i.val && (p a).testBit j.val))) then
    some (D &&& plane i &&& plane j)
  else none

def demand (w k : ℕ) (p : Fin 7 → ℕ) (D op : ℕ) : Option ℕ :=
  if op = 121 then (if k < 7 then some D else none)
  else ask w k p D (Fin.ofNat 11 (op / 11)) (Fin.ofNat 11 op)

variable {w k D S op : ℕ} {p r : Fin 7 → ℕ}

structure Live (w k : ℕ) (p : Fin 7 → ℕ) (D : ℕ) (r : Fin 7 → ℕ) : Prop where
  bad : ∀ q : Equiv.Perm (Fin 7), Bad w (r ∘ q)
  pre : ∀ a : Fin 7, a.val < k → p a = r a
  dom : ∀ a : Fin 7, k ≤ a.val → D.testBit (r a) = true

lemma Live.now (h : Live w k p D r) : Bad w r := h.bad (Equiv.refl _)

def Has (k S : ℕ) (r : Fin 7 → ℕ) := ∃ a : Fin 7, k ≤ a.val ∧ S.testBit (r a) = true

private lemma ask_ok (h : Live w k p D r) (i j : Fin 11) (ok : ask w k p D i j = some S) :
    Has k S r := by
  unfold ask at ok
  split at ok
  · next hc =>
    cases ok
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq,
      List.all_eq_true, List.mem_finRange, forall_const] at hc
    have hn : ¬ext w i j := by simp [ext, hc.1.1]
    have no : i = j ∨ ¬∃ b, ext w i b ∧ ext w j b := by
      rcases hc.1.2 with e | e
      · exact .inl e
      right
      rintro ⟨b, hi, hj⟩
      have f := congrArg (fun v : ℕ => v.testBit b.val) e
      simp [(rowX_bit w i b).mpr hi, (rowX_bit w j b).mpr hj] at f
    obtain ⟨a, ha, hb⟩ := h.now.cover i j hn no
    have hk : k ≤ a.val := by
      by_contra! ha'
      have u := hc.2 a
      simp [ha', h.pre a ha', ha, hb] at u
    refine ⟨a, hk, ?_⟩
    simp only [Nat.testBit_land, plane_test _ _ (h.now.small a), h.dom a hk, ha, hb, Bool.true_and]
  · contradiction

lemma demand_ok (h : Live w k p D r) (ok : demand w k p D op = some S) : Has k S r := by
  unfold demand at ok
  split at ok
  · split at ok
    · next hk =>
      cases ok
      exact ⟨⟨k,hk⟩, le_rfl, h.dom ⟨k,hk⟩ le_rfl⟩
    · contradiction
  · exact ask_ok h _ _ ok

end Joint22

namespace Joint22

/-- Commit one copy of the largest candidate, then exclude that candidate
from all remaining positions when continuing with its siblings. -/
def branches (run : ℕ → ℕ → ℕ → Option ℕ) : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _, _ => none
  | n+1, D, S, z =>
    if S = 0 then some z else
      let v := Nat.log2 S
      match run v D z with
      | none => none
      | some t => branches run n (D ^^^ 2^v) (S ^^^ 2^v) t

def put (p : Fin 7 → ℕ) (k v : ℕ) (a : Fin 7) : ℕ := if a.val = k then v else p a

def leaf (w k : ℕ) (p : Fin 7 → ℕ) (D op z : ℕ) : Option ℕ :=
  let b := if op = 122 then 8 else if op = 123 then 11
    else if op = 125 then 48 else 45
  let u := z % (2^b)
  let pass := if op = 122 then excess w k p D u else if op = 123 then lowCheck k p u
    else terminal w k p op u
  if pass then some (z >>> b) else none

def walk (w : ℕ) : ℕ → ℕ → (Fin 7 → ℕ) → ℕ → ℕ → Option ℕ
  | 0, _, _, _, _ => none
  | n+1, k, p, D, z =>
    let op := z % 128
    let t := z >>> 7
    if op < 122 then
      match demand w k p D op with
      | none => none
      | some S =>
        if k < 7 then
          branches (fun v U c => walk w n (k+1) (put p k v) (U &&& touches v) c) 23 D S t
        else some t
    else leaf w k p D op t

def audit (w z : ℕ) : Bool := walk w 8 0 (fun _ => 0) (start w) z == some 0

end Joint22

namespace Joint22

variable {w k D S z t v : ℕ} {r p : Fin 7 → ℕ}

lemma advance (h : Live w k p D r) (a : Fin 7) (ha : k ≤ a.val) (e : r a = v) :
    ∃ s, Live w (k+1) (put p k v) (D &&& touches v) s := by
  let b : Fin 7 := ⟨k, by omega⟩
  let τ := Equiv.swap b a
  let s := r ∘ τ
  have first (i : Fin 7) (hi : i.val < k) : τ i = i := by
    have ib : i ≠ b := by intro eq; subst i; exact Nat.lt_irrefl k hi
    have ia : i ≠ a := by intro eq; subst i; omega
    exact Equiv.swap_apply_of_ne_of_ne ib ia
  have sb : s b = v := by simp [s, τ, e]
  have all (q : Equiv.Perm (Fin 7)) : Bad w (s ∘ q) := h.bad (q.trans τ)
  have hs : Bad w s := all (Equiv.refl _)
  refine ⟨s, all, ?_, ?_⟩
  · intro i hi
    unfold put
    split
    · next he =>
      have eq : i = b := Fin.ext he
      exact eq.symm ▸ sb.symm
    · next he =>
      have lt : i.val < k := by omega
      exact (h.pre i lt).trans (congrArg r (first i lt)).symm
  · intro i hi
    have ne : b ≠ i := by intro eq; subst i; exact Nat.not_succ_le_self k hi
    have ge : k ≤ (τ i).val := by
      by_contra! lt
      have eq := τ.injective (first (τ i) lt)
      rw [eq] at lt
      omega
    rw [Nat.testBit_land, Bool.and_eq_true, touches_bit (hs.small i), ← sb]
    exact ⟨h.dom _ ge, hs.meet b i ne⟩

private lemma toggle {x y v : ℕ} (h : x.testBit y = true) (ne : y ≠ v) :
    (x ^^^ 2^v).testBit y = true := by
  simp [h, Ne.symm ne]

lemma branches_ok (run : ℕ → ℕ → ℕ → Option ℕ)
    (check : ∀ (v U c d : ℕ) (s : Fin 7 → ℕ), Live w (k+1) (put p k v) (U &&& touches v) s →
      run v U c = some d → False)
    (n : ℕ) (h : Live w k p D r) (mem : Has k S r)
    (ok : branches run n D S z = some t) : False := by
  induction n generalizing D S z with
  | zero => contradiction
  | succ n ih =>
    rw [branches] at ok
    split at ok
    · next eq =>
      obtain ⟨a, _, f⟩ := mem
      simp [eq] at f
    · dsimp only at ok
      split at ok
      · contradiction
      · next u e =>
        by_cases ha : ∃ a : Fin 7, k ≤ a.val ∧ r a = S.log2
        · obtain ⟨a, le, hv⟩ := ha
          obtain ⟨s, hs⟩ := advance h a le hv
          exact check _ _ _ _ s hs e
        · push Not at ha
          refine ih ?_ ?_ ok
          · exact ⟨h.bad, h.pre, fun i hi => toggle (h.dom i hi) (ha i hi)⟩
          · obtain ⟨i, hi, bit⟩ := mem
            exact ⟨i, hi, toggle bit (ha i hi)⟩

end Joint22

namespace Joint22

variable {w k D z t op : ℕ} {r p : Fin 7 → ℕ}

lemma leaf_ok (h : Live w k p D r) (ok : leaf w k p D op z = some t) : False := by
  have get {b : Bool} {u : ℕ} (e : (if b then some u else none) = some t) : b = true := by
    split at e
    · assumption
    · contradiction
  unfold leaf at ok
  dsimp only at ok
  have hc := get ok
  by_cases e : op = 122
  · simp only [e, if_true] at hc
    exact excess_ok h.now h.pre h.dom hc
  · rw [if_neg e] at hc
    by_cases f : op = 123
    · rw [if_pos f] at hc
      exact lowCheck_ok h.now h.pre hc
    · rw [if_neg f] at hc
      exact terminal_ok h.now h.pre hc

lemma walk_ok (n : ℕ) (h : Live w k p D r) (ok : walk w n k p D z = some t) : False := by
  induction n generalizing k p D r z t with
  | zero => contradiction
  | succ n ih =>
    rw [walk] at ok
    split at ok
    · split at ok
      · contradiction
      · next S e =>
        have mem := demand_ok h e
        split at ok
        · exact branches_ok _ (fun _ _ _ _ _ hs hc => ih hs hc) _ h mem ok
        · obtain ⟨a, ha, _⟩ := mem
          omega
    · exact leaf_ok h ok

lemma audit_ok (w z : ℕ) (ok : audit w z = true) : Kill w := by
  intro r h
  have hb : Bad w r := h (Equiv.refl _)
  have init : Live w 0 (fun _ => 0) (start w) r :=
    ⟨h, by simp, fun a _ => start_ok hb a⟩
  exact walk_ok _ init (beq_iff_eq.mp ok)

end Joint22

namespace Joint22

/-- The state at a cut in a large certificate. The cut rule allows the
kernel to check disjoint subtrees in separate declarations. -/
structure Context where
  w : ℕ
  k : ℕ
  p : Fin 7 → ℕ
  D : ℕ

def top (w : ℕ) : Context := ⟨w, 0, fun _ => 0, start w⟩

def Closed (c : Context) := ∀ r, Live c.w c.k c.p c.D r → False

theorem closed_kill {w : ℕ} (h : Closed (top w)) : Kill w := by
  intro r all
  have hb : Bad w r := all (Equiv.refl _)
  exact h r ⟨all, by simp [top], fun a _ => start_ok hb a⟩

theorem part (c : Context) (z : ℕ)
    (ok : walk c.w 8 c.k c.p c.D z = some 0) : Closed c :=
  fun _ h => walk_ok _ h ok

structure Fork where
  c : Context
  S : ℕ

def req (c : Context) (op : ℕ) := demand c.w c.k c.p c.D op

def fork (c : Context) (op : ℕ) : Fork := ⟨c, (req c op).getD 0⟩

def take (f : Fork) : Context :=
  let c := f.c
  let v := f.S.log2
  ⟨c.w, c.k+1, put c.p c.k v, c.D &&& touches v⟩

def drop (f : Fork) : Fork :=
  let x := 2^f.S.log2
  ⟨{ f.c with D := f.c.D ^^^ x }, f.S ^^^ x⟩

def Clear (f : Fork) := ∀ r, Live f.c.w f.c.k f.c.p f.c.D r → Has f.c.k f.S r → False

theorem divide (c : Context) (op : ℕ) (e : (req c op).isSome = true)
    (h : Clear (fork c op)) : Closed c := by
  intro r hr
  have eq : demand c.w c.k c.p c.D op = some (fork c op).S := by
    change req c op = some ((req c op).getD 0)
    cases hq : req c op with
    | some u => rfl
    | none => simp [hq] at e
  exact h r hr (demand_ok hr eq)

theorem endFork (f : Fork) (e : f.S = 0) : Clear f := by
  rintro r _ ⟨a, _, q⟩
  simp [e] at q

theorem step (f : Fork) (h : Closed (take f)) (rest : Clear (drop f)) : Clear f := by
  intro r live mem
  by_cases ha : ∃ a : Fin 7, f.c.k ≤ a.val ∧ r a = f.S.log2
  · obtain ⟨a, le, hv⟩ := ha
    obtain ⟨s, hs⟩ := advance live a le hv
    exact h s hs
  · push Not at ha
    apply rest r
    · exact ⟨live.bad, live.pre, fun i hi => toggle (live.dom i hi) (ha i hi)⟩
    · obtain ⟨i, hi, bit⟩ := mem
      exact ⟨i, hi, toggle bit (ha i hi)⟩

end Joint22

namespace Joint22

def good (ms : List ℕ) : Prop := ∀ m ∈ ms, Kill m

def scan : List ℕ → List ℕ → Bool
  | [], [] => true
  | m::ms, z::zs => audit m z && scan ms zs
  | _, _ => false

lemma verifyBlock (ms zs : List ℕ) (check : scan ms zs = true) : good ms := by
  induction ms generalizing zs with
  | nil => simp [good]
  | cons m ms ih =>
    cases zs with
    | nil => contradiction
    | cons z zs =>
      rw [scan, Bool.and_eq_true] at check
      intro a ha
      rcases List.mem_cons.mp ha with e | h
      · subst a
        exact audit_ok m z check.1
      · exact ih zs check.2 a h

lemma join {as bs : List ℕ} (ha : good as) (hb : good bs) : good (as ++ bs) := by
  intro m hm
  exact (List.mem_append.mp hm).elim (ha m) (hb m)

end Joint22

namespace Joint22

private def cyclicIndex (i j : ℕ) : Option ℕ :=
  let d := (j + 11 - i) % 11
  if d = 0 then none
  else if d ≤ 3 then some (3*i+(d-1))
  else if 8 ≤ d then some (3*j+(10-d))
  else none

private def pack26 (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => if f n then pack26 f n ||| 2^n else pack26 f n

private lemma packed26 (f : ℕ → Bool) (n i : ℕ) :
    (pack26 f n).testBit i = if i < n then f i else false := by
  induction n with
  | zero => simp [pack26]
  | succ n ih =>
    rw [pack26]
    by_cases h : f n = true
    · rw [if_pos h,Nat.testBit_or,ih,Nat.testBit_two_pow]
      rcases lt_trichotomy i n with u|rfl|u
      · simp [u,u.ne',Nat.lt_succ_of_lt u]
      · simp [h]
      · simp [u.ne,not_lt.mpr u.le,not_lt.mpr (Nat.succ_le_of_lt u)]
    · rw [if_neg h,ih]
      rcases lt_trichotomy i n with u|rfl|u
      · simp [u,Nat.lt_succ_of_lt u]
      · simp [h]
      · simp [not_lt.mpr u.le,not_lt.mpr (Nat.succ_le_of_lt u)]

def expand (c : ℕ) : ℕ :=
  pack26 (fun x => (cyclicIndex (x/11) (x%11)).elim false (fun k => c.testBit k)) 121

private lemma bit26 (c : ℕ) (i j : Fin 11) :
    (expand c).testBit (11*i.val+j.val) =
      (cyclicIndex i.val j.val).elim false (fun k => c.testBit k) := by
  rw [expand,packed26,if_pos (by omega)]
  rw [show (11*i.val+j.val)/11 = i.val by omega,
      show (11*i.val+j.val)%11 = j.val by omega]

private lemma cyclic26 : ∀ (i : Fin 11) (d : Fin 5),
    let j := i + Fin.ofNat 11 (d.val+1)
    let k := if d.val < 3 then some (3*i.val+d.val) else none
    cyclicIndex i.val j.val = k ∧ cyclicIndex j.val i.val = k := by
  decide +kernel

private lemma cover26 : ∀ i j : Fin 11, i = j ∨
    ∃ d : Fin 5, j = i + Fin.ofNat 11 (d.val+1) ∨ i = j + Fin.ofNat 11 (d.val+1) := by
  decide +kernel

lemma decode (X : SimpleGraph (Fin 11)) (c : ℕ)
    (h : ∀ i (j : Fin 5), X.Adj i (i + Fin.ofNat 11 (j.val+1)) ↔
      j.val < 3 ∧ c.testBit (3*i.val+j.val) = true) :
    ∀ i j, X.Adj i j ↔ (expand c).testBit (11*i.val+j.val) = true := by
  intro i j
  rw [bit26]
  rcases cover26 i j with rfl | ⟨d, rfl | rfl⟩
  · simp [cyclicIndex]
  · rw [h,(cyclic26 i d).1]
    by_cases b : d.val < 3 <;> simp [b]
  · rw [X.adj_comm,h,(cyclic26 j d).2]
    by_cases b : d.val < 3 <;> simp [b]

def catalog : List ℕ := [665263679040498679429372277503863562,82437328640934476837345022716170,332349148643045643937041440473884938,665264342622308353622921102555646222,665264342622308353622921128359004422,167492782700041816230028724033072898,1339946646731501607411989236190470,167615259535731356898722021035257098,167615259535731946906337462906268938,2677922183360491426500448876505866,168790856914674932697411010399578890,5193604481068391345981760998508814,5234169290632622472925328597616902,5274714341466033865309991101040910,5274714341467806625816187969243398,171347084255956788153772706112768270,171387649072781655872941757834496270,5355982556611786494196273233561870,5355982561455749878211595734124814,5355982566291457191332428603492622,670456639471162329961568830491756814,670456639471165283314680769750796550,332307989656112474886052694250801926,332389099521346415015437466079382278,332389119362220435942198428385200902,498542579337310541606009914920061702,665263679045334387319516812630076170,665263708789748193068815133297396486,665263708792163686405417868481055494,665263718693265562789209207866436362,997570994899377704712674416749751050,167492782700043589279327671715671810,167452871515573627738532891646242058,167493416525342520641700382857252102,167493426428881124726356525408357638,167533981421882707065111247651351818,167615259538149798547818529655115014,666562416836942059953170925111774470,2637396939586007626346141182864138,2677932089316947586002890526829322,2677932091734803546576591387634442,168790856914677296186425120017885962,667859827469766093243813550643751690,667859847284088020628349899256113930,168832065542472869843515662352255246,334945297072313057751306688636389646,171387035093189497093642363292666630,670455975899033507346133394764376842,670455995706092434938223218038721286,670456025452922323742911462922824458,171387688725548539088663225377523982,670456639471163510265522396582676750,670456639471162920546735190378055950,670456639471163510554315447809902862,670456639473582544515110630434310414,670456639480843181251451603179833614,166195362117768331622609004870510858,166195381963475697094404689137518854,166317205128159531224635126292949258,166357760043862465618491857657932042,332349148645463495578522498636982538,332389713544432154786267242444105994,665264352516150779048554741504157962,171345846352165804660713710646503690,5233545368852831864638816296938242,171387658976301978802508359581845766,167492782702459667727394302163218178,167493416525341339904943984621956362,167493426428880535007428461456313606,167615259535731947194532929496722698,666562416829679060592858960889949450,2677922185777162475234924114750218,2677932089316357289137696371919622,6531579933137506476391883094413058]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 5000000 in
lemma expands : List.map expand ([469911917,610306957,638651277,740563239,740563299,1418857577,1680873827,1702896941,1702898061,2487363981,2492597133,4901312807,4902100067,4903672103,4903700067,4907910183,4908913703,4915800359,4915992871,4916054311,5035268391,5035304035,371464563,373891443,375431539,381722995,469977453,471916915,471937395,472009069,503466349,1418888041,1686786253,1687299283,1687685987,1690438541,1702914451,1814301539,2486313869,2487772557,2487821197,2492629837,2617396109,2618164045,2764587911,2786134919,4642052211,4764880173,4765402227,4767360109,4911010087,5035273511,5035275559,5035276583,5035313447,5035530535,614081421,615654611,629711757,630331597,638667661,642000781,740467533,4372704557,4633795689,4909041299,1418873145,1687290733,1687687539,1702898989,1814056237,2487372237,2487766803,5705452657] : List ℕ) = catalog := by
  decide +kernel

end Joint22

namespace Joint22
private def verified (ms zs : List ℕ) (pass : scan ms zs = true) :
    {cs : List ℕ // good cs} :=
  ⟨ms, verifyBlock ms zs pass⟩
private def wrap (c : Context) (hc : Closed c) : {s : Context // Closed s} := ⟨c,hc⟩
private def single (w : ℕ) (h : Closed (top w)) : {cs : List ℕ // good cs} :=
  ⟨[w], by simpa [good] using closed_kill h⟩

private def x1 := top 0x802008210200208208208a0a80ab0a
private def b2 := fork x1 70
private def x3 := take b2
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def p4 := wrap x3 (part x3 37769399795644424258468490947865738457603349633560808150136727700642733777243851934883952799687226204199517113345570633583758907065401847640427224701896286656304316258665903483257754803492619724248365899063399113807348853205807138007125691735514245009544519867156286960999114816700751132937284049490950386970081190556192169196708333862373738440081344733124858390057630744468001880245971918832066267486838725047711959902174881964688710627754117972032380989289822909187168293699657998395649379586092272463462542727583693 (by decide +kernel))
private def b5 := drop b2
private def x6 := take b5
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def p7 := wrap x6 (part x6 31258893261887243592401323710356746569101105403065751525 (by decide +kernel))
private def b8 := drop b5
private def x9 := take b8
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def p10 := wrap x9 (part x9 1912101432864353924030608319751234419095488610467515 (by decide +kernel))
private def b11 := drop b8
private def x12 := take b11
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def p13 := wrap x12 (part x12 192027638539839656746495262292133605989436111569506642200737946896277877799767990182371013030517058613507948091172649705612289859194023460115135275619548732213123675135212370742744986132445212646098778087976438963883166350301273034217697423408517914792482278147003505680245019960097599781407266922426981053018576986627585578673973607013139022254606976104738535089916633943143790298680735273626030983011527971185888965149674839929607652623690586058599640229765285826633471806038690375839071717002607098098636570623976418979108358374425298965335636064974439395352903765659399755058285660866467165970744400907078943717869693792622133428705798492716199774576264339667973721529867029891673427530840894921149237770057033287655668259452746326175716652953939551655992966411403524694548475326548350472875531225859266848042944839247007351855982017255438837198320809081727810593766272796113153318481986450505458 (by decide +kernel))
private def b14 := drop b11
private def x15 := take b14
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def p16 := wrap x15 (part x15 34458706256386423981011110356960694179746697759149465411945941321374234528004632284130807389566884379963568968958737561109048154483906533024471865692759441243213337874862579893294647897983509196618299095690447714437971132619362465194258899614720530465124375036912225244509329117780553318329629238554734854416339682290467641785545333258096658305334879940855222801952991215339731446916611891487005584468836407266256015554162955297905269040733681656771798368852513062950240340867144683327628675635298704726910389555142452096411202101141713450973541 (by decide +kernel))
private def b17 := drop b14
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def p18 := wrap x1 (divide x1 70 (by decide +kernel) (step b2 p4.property (step b5 p7.property (step b8 p10.property (step b11 p13.property (step b14 p16.property (endFork b17 (by decide +kernel))))))))
private def u0 := single 0x802008210200208208208a0a80ab0a p18.property
private def x20 := top 0x410816000a02200c0a20c90290a
private def b21 := fork x20 55
private def x22 := take b21
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def p23 := wrap x22 (part x22 5672594276609109835377450710173993280043510691264482596743131717604617734317805408200313463372558575501239556192138207718569954347290694061683893763200957628849906629793168781193455351456446685826009745883789407288913575930011130883357255867409566606041515008006069362894657281317278221953691526022155826013854889066378608862389364746538687756556543639955329351993847370446681482185297665785003071999938352149784877365615564876034422222397529220230046567978020498217283598103875766918107601320456961286410212114781004949456 (by decide +kernel))
private def b24 := drop b21
private def x25 := take b24
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def p26 := wrap x25 (part x25 1601782669200466049137645874684137358417894028057551310590073532206120651017561675343137403011126787418850834051048171375376954831890156736121840915847475492595544876468210693711856793712283669414365854881381347079014595670242807702733985059741755938460429397789833332592940504016407874062408359572619732251935926823387802296477219627051825646504187894676574907144753955361789003544941737202929631336239219037967364572357366973848771851495502223737370148221874810840616474029001050716728083318712304269264071590512367145375572820229609704205594543882768870023738978245199817057568945607703040297154871947861709850091531417092043961968714472619227873381328239499084428367796257925742202183710069218793584784472867956161166838233891974479 (by decide +kernel))
private def b27 := drop b24
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def p28 := wrap x20 (divide x20 55 (by decide +kernel) (step b21 p23.property (step b24 p26.property (endFork b27 (by decide +kernel)))))
private def u1 := single 0x410816000a02200c0a20c90290a p28.property
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def u2 := verified [0x400214010408204200c0a20c90290a,0x802010812802200a0220820850890e,0x802010812802200a0220880a508906,0x20420821800820840020c80280af02]
  [13998369880373314253863121858301342115350101822691976299703490958962276075842498554454544125589171943326924806516980563296542336144339089721165634708267958337428091240488647982122967159031693886562832491564044227304717511994,337352120615994158075341897972200407395861317390519697198823192263520319894039250761628582119353186292842577119124823948375793179576077758244621628762067907453780188133802109710406449650280433328066789139744756847109591331151175799261129443404182342519582966215736525889076487499752752967596158214331604385019714894320920434405600950132600508780396723200012413318973188212752155013108697841763826269378484347067510506752192077640370537501283725760446149949132358303830419269370522524518425292824512666723228223039109305000166701421310232800338190487121715846667802582054942019,130254035792462032848021835258838150290054536641634054201146285594803921152523334959959990215571124898,15199930281521124379193980235392714273533267712997126418110990773620378898835771951247191476193486946282645529863837321060727459985512535675504105164795534193807247388909623293327945653631393] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def u3 := verified [0x4210812008200a0220880a508d06]
  [65674123110994571289197818138612847580828375734154560004514404141747044875660644428488362194895035873700571936345341346523883734164918338742817545760195226445803571142387363091967907057103868203315228535659397461087129264428699535663717027532860179290544215952710303753782757672099052175119473878649157621059981582475200731829452927472660589505301489288927535718559298] (by decide +kernel)
private def x32 := top 0x20481201800040060420420890ad0a
private def b33 := fork x32 66
private def x34 := take b33
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def p35 := wrap x34 (part x34 1327766615436186519036438289013756506319403810484051951003540191928924160962739717662650233953150386456336446077035154396405112525404180112709591443678740021007154083850898381815044451295361176150978850604957339698812279328290187320082467994112767795313524622840868298236934754460491135858487650870419612649965895063215962047114369289577838771820185941298678115671043157605971942540512077171940731906569718978151400945706641490851913711900536236951641203187204636045279311595502289350217861200138232438778706811779919852193512784943101127461846749 (by decide +kernel))
private def b36 := drop b33
private def x37 := take b36
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def p38 := wrap x37 (part x37 108292474227295999248830958197086867243652975208233623208912544277949936770109711557661510920860610367384843540089381260117784067022349642301495622182533349713022690059467156709489617612621417261173055131351877967476273994447864469690128136709611290778427635544627471506534090569939464973495285543957735715033002374693224162315509434864856314131144052998086631056970360596169656104491885122530232171190922421191060218657059825600533154609461896178321243600030323609610635246974445664653355636023569537075187798576892320848896050458953836803527400306015365063234931634436388638250982564896611928012670869853972158730366490374361175349135845050768896421695928825988265069930902801774070426395478716657096325408426255394061090662263910634244248146678603597314466735233418539239244062460896023638651604599522920 (by decide +kernel))
private def b39 := drop b36
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def p40 := wrap x32 (divide x32 66 (by decide +kernel) (step b33 p35.property (step b36 p38.property (endFork b39 (by decide +kernel)))))
private def u4 := single 0x20481201800040060420420890ad0a p40.property
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def u5 := verified [0x20481201800060020440820c902d0a,0x840821400060820440820ca02b0a,0x208208218008008200c0220ca02b0a]
  [3094178364770083290055529265707190296580699189843361819866447459446917967153473031803325270956180718444068050983895381583888179578932719085186696959368607907302777679078700842080253996,1171397445907585277071758092938325039824810015028295734795843195580562977302795364331877431038018342744374019225520946150400086914020288242709952834488308244852202100360519301163149150068073731364584075011168579389039113687063177909193722002305066028323548580611200770345564968635235497343657840412517045902398561849318462360847180028770423650839188072230138126337078755772930056164408524861408473618531335074935103305989828287214182679315668066871180664766650306736118796886573751201854824572265794160107071322270033410109833509507308963802587114978187933913366143458243690508751144843560376431703549082323603867180661513987636325864919589373049574968930065687388680876,26422688899626870909731847179702759006581640826504517256216459905895626519759643439052430273627463583692134946409801004595831144800441477852318306501524659705118452078856954536244210816825787058990033914928621823865300474391551916328583416369834993933219559761000694817051772706006495069004110364843766477] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def u6 := verified [0x10010812802200a0220830850890e,0x10210812008200c0220c902508906]
  [17913205944931109189696552625684023724677027684203477226044329064494175573095049269813036314571458193886345576916600432553370320118404347283642209849334692873022975610485068794662376876883146406544305323096340506803644353541972078981419126901329664548355318920854474240270237979932240348698015107461769479032343654599955978769912404837590375822812314518979668709439956906084195489263129534310667748195907644845891900218828811323351444790005203987812358261853942443967512650912798300575098298918989352285196000877469172018450156501849815039449008311517606047409601147642088866909324845725683153895549627054796921182127577715383609544347175861880957427561653114906286662140844055595936276572752280541741367118578736222605919474503871529139851559547482351334104220743081759368932868745945754337343344892659255846851,119357913735388450009618851088202217871711467358006084378696460104490433762324973287263906576086595869947340303659750010477360495798008924985734434703471571493077539504919511189503700294660825132128511436742429459442785686650107109425592498345762] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def u7 := verified [0x10410414004200a0220830850890e,0x10410414004802400a06902508906]
  [74234263020040667974079447977191489997822508445955146645873091605563055891520403421905525062202798689463216030205724989677734624346502934270025497092537932820343218646367312085350111943224338128082006874128353048376872286874807553828205597477167853698121373452516415340625145121058479189755567602640315192719938950062526945445751700696832114322490557744513392321206642405989482311446820553313691790279837807299273460248730441922531886206914502068903272302034969176347295528468050117406421073836557829198805756764780578867100346350238741262032945333303057098817935923079761202866569043183785570966560040866021673823098316039079185436239699849639335424093297628466178602479927034985382716610430089866810211774912183316637144129605522186182107233097800273593746659613067289766605546506369518422090812032473128952324043077168676551,29271908996852014336329980377937489252447022519776878393565209429383917944771816591666560441485637883152022043503748731461734497380955669253129823249612253726652576713028291] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def u8 := verified [0x21001041820480240820430050890e,0x21021041800c000c0220430050890e]
  [25354783682151151283637011992680391242717123616050502620600279374683596201964063340153882863340855108098354808928504520152005901510039047840266663904598561789118508007431804728377240706894384677401497858191696906224276202755672258735928846576609576542127343223327688351972340589198203287193727983200853424088018166341316634980176117753573425642546466619073782842539422052526295923269434687405484950793416114712849899389968885325161016,10279240280602079975835067547665708290274735152791217289124363528775817405107510714069561779908096186846711639818825703492827564365704075132052806836922015767350630405123340979027336497039441572817067447029110020247286133698943369389960251849600863568817423185733340472268640788196522485121385099097866653077926910273829791716815688217036201432620393393837880148040806888322922802170546344098861371771791654350372499421016957130075085405542971530738462589342586005247920298815248220] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def u9 := verified [0x1081201040060420420830850890e,0x10812010802200a0220830850890e,0x10812010c0220420020830850890e]
  [1316875572791544884448614927137703982632370317107910770724272235294947680706224462517865186477618372542708572905064535609216534118150593618728583696055057553039008426753940911511678099236667629123080209764689917848939602539948526490123483038594910162239368661173548787438941384855559922836253189790159953688923477836359858954425428545358988852006858364052786011868504850458799314168420372794898156766539864309356707691166783288,17571625499965937819714947625909650237548159689008655113365846756154695924493795406541546030168475948165542758983374214173576903459882297411982261870009261326066338625272269664213058000801536725141515959259047118772308828798009673407773258621336841174992838015881142933933550605549317424756141598804379410964941,281600183496272477095753804799215186158324913740831631031958589281881935934232527801246826418513421475616904191563671216827406168709204837001241078662902293390827258505988619802696917097450176021986452466427483836657486034729271943623023124077928429566067094059674432227385027519990894546414273775990190907214372098482144387230482792917499812277055974705041168641061918695885] (by decide +kernel)
private def x47 := top 0x812010812000200a0220830850890e
private def b48 := fork x47 107
private def x49 := take b48
private def b50 := fork x49 47
private def x51 := take b50
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def p52 := wrap x51 (part x51 994292277206715662733499627702892156658633767809834330245180587908095908697931401388778555703601361386990726555362666595516391500762275339107400100811225997908682060126658417792967964274209063649465810049460502417548297213326209280948532603487750106362913879973956699392632332477503158122763871421855637222975211733966498811028776222451299138052990926 (by decide +kernel))
private def b53 := drop b50
private def x54 := take b53
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def p55 := wrap x54 (part x54 27687733914063869297612611501244153476131208269847094950188790037596920254975080511514345246980109181691144684371173863754255253031277174134502059128299577957396785813989476027222181079042891101395557958067351229954178767 (by decide +kernel))
private def b56 := drop b53
private def x57 := take b56
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def p58 := wrap x57 (part x57 2803615327109460709051723808739250215276796259342657063974785243454492745140786168223219905329839565260951946342767831859875667872032671540344553788237603644378965958900003461241281656173467274584275578076824256240152457169803262149164140711917476633206550075051800059336962219383001346754063223106576031361954835334717288831981350529776176388883225003248350411548173798153275279364398611896487886025989792152135448814172850147936370856223248590233139600862060460434561121630239197718681748326342101635819087867564114929457564834691653287768763075666763824692879262099819380532713100364155229219472128375334679294852315923887329581667606487626917857439020121458981084 (by decide +kernel))
private def b59 := drop b56
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def p60 := wrap x49 (divide x49 47 (by decide +kernel) (step b50 p52.property (step b53 p55.property (step b56 p58.property (endFork b59 (by decide +kernel))))))
private def b61 := drop b48
private def x62 := take b61
private def b63 := fork x62 47
private def x64 := take b63
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def p65 := wrap x64 (part x64 30725302971496829498088221908666708444475783613159616796003147400207207867088763608977482263228994602307200729960821040531051830903211485539643491033107404119178353903358701660108892203261915998752712938815331736003896590056 (by decide +kernel))
private def b66 := drop b63
private def x67 := take b66
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def p68 := wrap x67 (part x67 9297241409017706868152497700576645981738246202909546969164658112102323928691427487213598568343051383923935520453489538583033934276613331097247985005679211484507543721987449127281349661969646596381547172078131269034060958938207735982136015902082277661069624905363026691571871145682366924982643183829439729318831994415159341149126684011863067573636297469665929208318981038173720203152959220295920097474344978693858180647250633132050198936102992315320814548273191531947965468875589350286100781434520239987208013697282600276750709944682773581146086297715075468244805324359360282373286843013302394887430570323704107807583904561859062571349699175579834168058978788368044240683907336918626674940518609308331872005243913714640067675024881907489468087718346640961618356967291163249844427011476413023007483926126480642562643551904068163138097882114909173539232646463774066992129995840610984620757905363781969125361290311561333354339058076711691071331817530433934970871337681517281272027953637308461457894 (by decide +kernel))
private def b69 := drop b66
private def x70 := take b69
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def p71 := wrap x70 (part x70 16737797468160253 (by decide +kernel))
private def b72 := drop b69
private def x73 := take b72
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def p74 := wrap x73 (part x73 16708127814279421 (by decide +kernel))
private def b75 := drop b72
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def p76 := wrap x62 (divide x62 47 (by decide +kernel) (step b63 p65.property (step b66 p68.property (step b69 p71.property (step b72 p74.property (endFork b75 (by decide +kernel)))))))
private def b77 := drop b61
private def x78 := take b77
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def p79 := wrap x78 (part x78 500929310172179892923927215641631884353596858824276220079371449767100370788233443208306913465851896446666536859423210061244249948746224912816332863460723967690654939948209769866419438798173133904315021082703758313141910848140801031142976526850263051724065632928972148821712580411635780056857474661485244987206771292 (by decide +kernel))
private def b80 := drop b77
private def x81 := take b80
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def p82 := wrap x81 (part x81 108378395734967589000374773163970180992187925916273034025157774898233429684222265605065027880633871827528445782173908683287529598008859632697156989108846972106861761914175769578762644437411108970843891092532046997258706662132920595527107361361483466225083968876072262393759346858040419991290954963839402257887077695313836249025833143766048071 (by decide +kernel))
private def b83 := drop b80
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def p84 := wrap x47 (divide x47 107 (by decide +kernel) (step b48 p60.property (step b61 p76.property (step b77 p79.property (step b80 p82.property (endFork b83 (by decide +kernel)))))))
private def u10 := single 0x812010812000200a0220830850890e p84.property
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def u11 := verified [0x812010812000c02404204902508906]
  [4257363341992162088971018768729986085808488040811877869956571966048822217104072910803682779145000536679694945353930957228961927470806445879] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def u12 := verified [0x40000c812802200a02208c0a40cb06]
  [1172658744757270610406622090815865385512348202960991469869052791369905103312775253697315204399139693262738064432661637147318289822790722348794098902167588489890252046610358887845964739362872761103350230901501419460889179420055030370192960725946402892265969010386731654059052372377513688288653820518884993667570039171494745144281254475780768074498090135324908810943245712996856461639059655714001734125529194988814981962942374661263785948019773044546629656377853294478818960963147764825932536537128005955712261004678489356328246223820658810749500352207488499889730854320827920881484383097975431046673797091300098888961048408986749856554228165457784439657792901872615219610476996155981362985511679261951063278510908558089528435361817453200426725880008058644014768119052316544966991170570773978986702360875606440142447329232730128893378216592442655707805924232416637762009882256032363074196684041256026188736403089963952761677882195848365015055187850607644389556599000829494503718952295732385538123813319788522712496359537082502138759818631121965544639750182136634878001866619481544594640999963495442102490890442712959659458] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def u13 := verified [0x40040c414404404204200c0a40cb06,0x40040c816000c02204200c0a40cb06,0x60040c01c000c02204200c0a40cb06,0x80200821060020c208208a0a80ab0a]
  [1397057303829239025262858062538212568458591140108051665470774579950717876727464774113639543072736740474292355566174978488904702993206488526,1522898496732209006776523106277707247711937575500535036829014536058316361677608393788006229762251740641325544737527839733430467349074457793640259878008255038403403025451372733433513702252792354565151885509429104941105430758027606168045648155860919507123641678213621722690,155343180763644551098749767921251227686648426490831772321226025321710667961078901850609338384115260381802283830826155042222671050242504163589806198300485417683563825034734351959776372242038058106077950340839019926119844557387673464253734031234092268418258074439560243227850273892456750601003660852729666,4169579491915490928453544617098736403522931003322023626343347966573960997565154018797418666705175872461996709903462263041778749610490588430658928129125259595040713073339960129139252259829425535921377651658526634488425460799682342352534378211441807058153006391158011808633441601752112856282015339757995175906905485275514744161922784206902954262891142642405794257280776466470861] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def u14 := verified [0x802008812200c0220c200c0a40cb06,0x802008812400404a06200c0a40cb06]
  [19823834325607968943221061632640964544263652886729015246093082143899311378234419727026489056125998552374426234780922694052114620103289258752457779310223140834868401309786464152603016833570476823353612098,55730074348004155484993183015480283744330066224020321687436665401242746039571727734590843551162787425137077304147821309441322964264888619322509196352342820908462243274284354659119540675990945684343682665234820236616193300067575690671086911855570893194469528145794276358691459378882032515589617349739319167767805201172571806526936191516276796024489280982428348321933193437230295915254812330016652544517446873122849786229182195079054306906145217751651645339258778215399086372016435607586244171282261296853613409425475072267728371648716900952338686315616096512574855274492798169590881466619989617184060563666692855322033603952400793151920267318478156262646120163987422796223707587300680061148351128451679448887392892508747160192334503155785692050888517868931265294827296483547174244335339740063860174581789613575465984415719257435198428188557375158672143918233629332035906670203908480490967416113752480434351682568702102491638647901826691795435044863000730733782887] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def u15 := verified [0x802008a12200208208208a0a80ab0a,0xc0200c210200208208208a0a80ab0a]
  [68690418731491311408858372311443095823670465118293347715522907385085757133892007331030026950242474363491731860960922945273658505811342206353789183977847836829130859482058898588499617920829487056542466662503034453418599326483381426434998987096470119008567482973519599775473302532584230432338274904287568630977287445591707869344951972400885454464528686308169531076759452073350944184644537157010648488154242032797498911963430906443136678668134071976720230554450506843130192591289518465809364559840676359099062809092633855620360208987238020414057169769220782258921186457854634701094221570997277196458314859101548536468074355174610257634849392419936639409104999157798940588285918682426952224947046003598333398489443175503596696240142860664728558244067171074034488057855824276602043454988678416518799575636041555929055957034370658290464374854236978819595750050004362223349276890312311000739330557112152898127887801347182983751948866688318201396974563447347681575524228064575741962351105999,246540033022201057056123908863248838606891835987823256423088738133618789346664035954982357295131021101977811740676197769478076221284746810587843688412] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def u16 := verified [0x20420821800880a200a0280a80af02,0x20401061820400880a400a06902d0a]
  [4327772935710494421108605461943859392466807794942674767172524317252235989980621980179199397663267818323120347689633,6545454825215361204275831993081127485192123732960760930696130000380111908778596143765308418883573017532779939206897405095134902409875250942387659217850068049107368541894239690565523486194787884846236673716257552794266891209126787975816882136431150250723318497959981914051423495980791383019545329007105011410701055036327660135794238108120473328702117911471528601965337328897434557779533907902877892919243830494127447798496344198539398009457802823696050560752407874196145528840321973209511040305820776342588564299126623113460258125189833691413917922799272206659206212745196144359689928659852819465862482920374997720439376868363858827877107592266699788854480574394643061351560843903605790336565751159566372017342352203309934767615746168296960] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def u17 := verified [0x204210218008408404404c06504d06]
  [69008999698824079547646095902021787117804619228003409935445648900263047025124220313146823193076954505264602076519639780998074962610931671611000464546378076728812924304590494328049216032691448576805195722556784093978103620991135023925156756820583976294490019607626553047965806102655716026367270163810537656973286912443950431224603161040888930527613989103983204726978] (by decide +kernel)
private def x93 := top 0x20421041800c200200a0a80a508d06
private def b94 := fork x93 113
private def x95 := take b94
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def p96 := wrap x95 (part x95 2926334876776368059865276618879483149081750038656950727663433448016292652198569356963947160313978770000916760455061996475372646387216045688656860121062408247959848380501392425555639757433124622275745673133192796740995025350697762647747002651670585800005598968052718918076408013918896344164422774257136070425100054240402419631837771971457014379073531848383015788338958062635731596834380521902659519216449544153074014458126260082687794070867125628076373211811169351751267159533977619992815213258382163317174424716716029572720399038558463350014038757755883701833167448030027767235506125874650685547067332690425705352860734181874613198968663855882058689966870256192233930129165718617892096719020691139590880941527267301638345555648777002985759563972624159031859237531201090094437737733705704323870917812672170435547697536654287122423452420468672477941482673361512668274972162643 (by decide +kernel))
private def b97 := drop b94
private def x98 := take b97
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def p99 := wrap x98 (part x98 17563296615013546003405701630608002342701769652390177298169502982204535419272608279402259063281278550179637276589289663725255425548636498303618522217235884462297368057235130668145232072838910048300004727504442019112433775195798857261624375797019538537523239327297286540629355325899280803746755616652147959446743758392492650579028001681467264310166214728995606342088779951294565085468186250441633927383957193454959034181429364741720912901135758668604120644141244017982867725928297071382314816521339469269723043298350080822070221541889429658638302596050032676739864134614475789325322432814486618868482000267814384529996150172900288167403054718566844279250580027396707752991187871348974838188755117340877360706284512011429278390408873943124671188521317550659401459692177560536332031154087278986008513210911189243843843640601091661633854512079479507777222289871031536198946813921012711644016105278312312788001565157 (by decide +kernel))
private def b100 := drop b97
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def p101 := wrap x93 (divide x93 113 (by decide +kernel) (step b94 p96.property (step b97 p99.property (endFork b100 (by decide +kernel)))))
private def u18 := single 0x20421041800c200200a0a80a508d06 p101.property
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def u19 := verified [0x20441021c000208200c0a20c902d0a,0x20481201820060020c40840c504d06,0x806010812802200200a0a80a508d06]
  [179761314829965035736962260292898247913848768287075920607885697915450235825772390406455739075066661193691435560862859395694572145563643916053443140852563700532146596404705101239194589887609286843748227930732684162914296547447904226994619623450459546933950141779009044316108121742925723421134823020395299279328623879424853727555512290016945601095642332951768569501138091401509408031568131532033510134342533368439186530382632865657797172403235430702520915048640229488895722618444522813115303297734452244188638700748808756255831827998213618235825500870046167746803958664433764342327096083135610291987072181407745996477195827288705391657881942927590,231900217248783507309626966069665304239818465330950648355191499842059451690626013740461504965091953713453,11537106371267195706828890616187353672190829556000363834607555684796448551572087331841775524660584694148355806169752283124703779477874498] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def u20 := verified [0x8208a12008408204c0220ca02b0a,0x840841420440060c40420ca02b0a,0x8408414404404204c0220ca02b0a]
  [694939834895888134193195968543156596202761119385179346319087187064766321450195587160079659685086735740442221844708674117528013487388744889418329103032859025229535422146655803094520678176134448829817474099794938844452669466403461931384284534800177636310405176113885304694909149750107948510804011283645493914668479708901761534578388832970970497895596725928991112592492152860003326748126117569967919142080739391647525738539958755744003034389100638066014253287627588121459286043324340780881084079193407801442347158832577817987789698456332537054129965498536717578677164558400290303457386972,4181097837137641534703172684011618841696558230602888833106688055620615733137583102735361204009460283791562406703049452410766944693548,13042437304468754636617931825434216431896814676336851180569624829402269398795799307150410060293747112388682444839948485569247561341685434018033282625330786250572754905902100467292772106897425858405611156630988851645599711946827580720690457713275998586004118824759] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def u21 := verified [0x20820821800880a200802a0aa02b0a,0x80a008210200208208c0a20ca02b0a,0x80a008610806008200802a0aa02b0a]
  [293972250558078802345380786468975770194293707925227068399673121274962405510769649443274934649646098024102164616232033616850008432020951566928826109224271906045433784701235609878107739402586309292294431183574043234405433056592849666164799126009579477922073105310094606784690484849555509605034068488584672971829726407574898568428893598240467192273329000124031683,3142762904227112781616366152145605448968427930711081090442921935435861607767660491364882970566545376417863794936790101911458664892728043780373597396760367638126225323512120021609216694579261117799741903570706610676580999298223138604583875110427719549487689638740159503161234980677621277150176237369616735462462142121287190547248272342743718692293361606124042879946116648940600749973768658078658502848938030114211852735884650004831542500450347741882,180163471591520320568615871092334445523113283513736172208835728752331686592328310821889634498021325854889118453363952030195384096392817374477791220798265123870221876742426807727758852590543025786805729065575981217179018798995837682526275640026163591373838575684] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def u22 := verified [0x20841041c204000208c0220c70090e,0x408214010408204200c0a20c70090e,0x21020881a008200802208d0240cb06]
  [383075397678182093156803701303652227902567181539399842259852538288805577288837448762636047932093287034656018673727313649172591212467890075929256362143971641333192943878281951464840989360153463719204675933554316779178644846609022075740050925448422859918097136576526889424549736077042225257355614570243372341372120053060588803520858835239582582574802814061450883106412516841056864164084126120114845406391000307001778611053410277667654108540848432999462892687487635262478926231344741156279641626709685189588398060237,559429603077773751375509225926685586314536027835225204884583334945451203637944,1283836993631140079188507795049433110818375131610681702956096955506798288914347277129332825909005452594628975314964394502683059042366881104347286983805289818848275271260528672207370835917203714693780075954287055103679771986310372346442922443682374532264854162591320668859327792082322517706055122974446112172732899222114493732707910608476368837092635824138962056941045948613744591290941411820828719489082656309761392451663647428720753056578914839744916471670590911559084143] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def u23 := verified [0x81200821020020860820c30880ab0a,0x812008610204008408204d0240cb06]
  [153426753851708855206295415191668049947344748598679329917534137282650071830732974570804073609575523274042209192288475358702922166726017885020665132637001612320050859495858502361637460739788473493632382090172285013593419750937821240894444215626497326883315706674791427658250421018558645537928901035942333263777767694473115928162784530721910577156745414045736840681441973526169917991129845605360291522479912360759043032178242214178658358190111293535847448228548546450629300496256100295419003039137282941691727186582399513818267556670767949155795903122191189748461788592754611244296858907399899053526264487156087668730724171203866532636197003396243660316619111374829104401772342588269967363236482902133887407387092571800389020062008402431304518560328316167136683367184005347990650128287589638690521537765942891941695976399423290517910781750463255737321231055113130178066487457827082733764187656571730748909458764678703163,16997035993885828782470619099546849202717887723004152880717741370256300214231903446994653235687200475705077673098857264250013816148564625460815472682512460517042369618485993759965555662758005024655629382174763262453355956214234456682934298286] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def u24 := verified [0x812008c12004400404204b0280ab0a,0x210210c1a00c000a0220030850890e,0x81201081200060060420c30850890e]
  [3114236149655363805323087027790842919689895952451038955702053302006067776990027597145799248500964375585229788231728143466587893311767787939563536156255795681856397874565461767565612273085175743484952085596703752239877830762222515725018,625979772441173372696947924140397328048993404933245759479093810608002310479755002192302948493165834585924337887347319933834060640771392863886693153465993923595135316062420598684814793244443437765892001716076866157992120925228982047287451735334953623492533122849465348062212517444,328811868759387501866994117605280957123102283431514198681380794493268976838964672539667422999545309062801831996549594837945875797614310058991373507179946971459197825949108688812580996602308440246923699277654631185972754959773960898336631412208125911484395358147763270657017658924003708719757448447456833138589913233142931789343892588816178544555969190629074498197778001309190096705944149316930166595470429919345944135979820491826214605536902683568701316791920417825642174516333169243292981785302070967311904104447559641028904945341775649059471843615197589880820736161988] (by decide +kernel)
private def x109 := top 0x812010812000400e0620430850890e
private def b110 := fork x109 92
private def x111 := take b110
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def p112 := wrap x111 (part x111 5540674385312125049170643318334733994394550049993767691851810465195132242768667366914454071523143051703955907608830314254214885991163099469598026230483802810808894240572691208670311515728727143858057920554594864182342197393871403342141185766761712026856384503043507385966349648326812417245940593335410834381561252271860189676616332598493967899913617744081943974044459799179947602445285539697222935351885465103148724978324446338719955579009743674943371078204183749241443412447367173972263794872100721901124901142183683871017580245437571916786140374418044645057680610951692588407998961146030773617314478919531183503954721708271887870492958823397818528087794296446915789116853763589926231390760298949734578990443510448353350526650473394331314748009653672715204634127851155223910875999052089590135392856169373417792206336186533920003193355162940994264781236674142604897173646886357177252529707462055405217770707303889503424621023013475121007099328196215645250535633162386288408833255855808083010 (by decide +kernel))
private def b113 := drop b110
private def x114 := take b113
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def p115 := wrap x114 (part x114 966711502097981323529904921289955541761415918907119999838988309873364202152592102636892154491603001193596973037760685147634362977915808445027904958639745094615206182419945519824869952840330419423670930612221285935631341846914394160858759233691248377391960074947634497798237 (by decide +kernel))
private def b116 := drop b113
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def p117 := wrap x109 (divide x109 92 (by decide +kernel) (step b110 p112.property (step b113 p115.property (endFork b116 (by decide +kernel)))))
private def u25 := single 0x812010812000400e0620430850890e p117.property
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def u26 := verified [0x812010812000600a0620830850890e,0x812010812200a0220820830850890e]
  [1896330818575022230827917518992583822656928169786854752442132455944472664668251966636121712923738272715402323487248851203062360711083028258907578402732579183074159517096011067113640229181539158235874228845870704979841736873530999569913034566519496171860565900770620547206697882625689704262177827371291814894255069898050100412689232050452803234068241174862394085754090390750989528768991867286986835410503368233747034817192540,4036255196272674414516280192817705874604709653637620595774614571816607854896240336368421274921942324617365140718130562459138052268072352155004154641786164049521511730746022006677772800066764388998341093011048249244894568786419603972903127308421790784558] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def u27 := verified [0x812010812802200a0220830850890e,0x20021061800c408204c0220c90290a,0x200210a1a008408404404c06504906,0x200812418004c02204c0220c90290a]
  [15194211604891443565785814237325321305471583503372404321042549156659925988856119803612282636712710779784213804144154054154744360320212430461129260808711330570539366383040642834733942621187576024083571461805004201416343529292747045437580869774742360643672154581168218480848656263669120708537429953418686331338637043746400500452394638637016026650497567197045790153616122823057275636890181435775904707666204792113131187905734543970653262875780860592724971642919780202502463694197583187999384012567396116215799822605677149397761207997075400643,6942291491132667804558106770240418571575789539118393545353661642635652540036358651026920499668576536359138202576815287462542773759446395573285333958414266353829664619245835594259525589221242908865363536847770808755473416343999248827070941092972697583796382086990,331832608623406244185889091041317146271216435140640999782220797362190950185406736235736089934671068533315807227470,176303660997553253211791011903607536173985825206532441819129038940254664728223161030913476229591374560411155121701366854346675811451564397208480560541730084669910934022813307022171398583] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def u28 := verified [0x200a12218008208802408a0690290a,0x400214010608204208c0a20c90290a,0x400414014802400604c0620c90290a,0x802010a12000c0a204802a0a90290a]
  [72537410010830603091968324469014409413635528669903698332189420797659151756288711986790161211883140163301523706259546,1169886855722578311784957284495001668593745523865703732214660702481915164886364369208352054251533931791602575378718412919265650551925657037559973129724835700748181782310192343555191158006742429728287726706795063,5399360003189502606663007427643765121578146500832743869591403588930,64796289714201880521819694178824231508865603854455146548909544571568460787080494983041662495519964362193881889092042019829501918528929007441657278518647825803538372817289932020262827764109138052823508130602024234349357] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def u29 := verified [0x210000a1a00060860420c30880a90a]
  [3267665147760045327745209779516322380977390690001247378615804242844871339096730343232899826277833975531029106879623874528538692101493012464666830113375754801182071951695483745803360161681389805213636877524155151059672521416789173295731702066601307770571916254433557709203980716441093757887269353376379063597154698477093316128444398682837211882136182128922663509125180376379958628421065196197823807298417398526047117447081172706596220379128816589804915471771580652663342899357237694951720447334918825534694788058351422714660604091293246891698036926689891080347878390836603478858170208578239470785102234251965625235353395032876682593035677524582417472607680699754263648005144432444846346736758238565320492549261768396267804380031302243292868304819785012066316369976197818347000792350138641550742040645303308348905157100010277421666522958432639264398022995283724845582627576582887839463542775090282670729038509228225532414330095813231648446619105842898135139669974255039584430433387453191506145780283] (by decide +kernel)
private def x123 := top 0x10208a12008208c0220c90280ab02
private def b124 := fork x123 33
private def x125 := take b124
private def b126 := fork x125 67
private def x127 := take b126
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def p128 := wrap x127 (part x127 270270417240486112631551838406709228130411052323417491432013114919498144040864610021235584820483424248669758505731412577649423082256508428468009081923875747972391281609890501393138756419994800749090973076748527861044436744931244568521693140675234224769016815591393279586376802253741050232969215004377461920407627018597065010388210743877635288218226858530941830958724802076958669493714305490136459482642959841460068319703351541096188654985521680655309538857785921306903055576981147814299771100627628980254432708363080939429047855314994647288587626248989538956264 (by decide +kernel))
private def b129 := drop b126
private def x130 := take b129
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def p131 := wrap x130 (part x130 4575018895745290181825614696299217797067983480749352257510529264514024910955810206232644760328461339610334455394886629406814134925347926884239377532196979656254716195158407781528901252456647361231722389873035195669529910039783433666269768420200158331872775926665345520675354775735004344348928370875927506063842490329077525333930412585037435798239319551480355181235748086178554372697988933941897657641394318647712284097199202819019834769034510602541010980169076038646166107136860010605456075217495058138412846069217755732029950114651223818277848829140271524948456876217437174999372283611613082065274064362852579622773579324838873811581819456211801958634825633246328305293301243357007368765686127702483428661152705325061346538586 (by decide +kernel))
private def b132 := drop b129
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def p133 := wrap x125 (divide x125 67 (by decide +kernel) (step b126 p128.property (step b129 p131.property (endFork b132 (by decide +kernel)))))
private def b134 := drop b124
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def p135 := wrap x123 (divide x123 33 (by decide +kernel) (step b124 p133.property (endFork b134 (by decide +kernel))))
private def u30 := single 0x10208a12008208c0220c90280ab02 p135.property
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def u31 := verified [0x21021061800c008400c06504504906]
  [15441370549121706106114375952298308354431672164079103470294113569339358985489832780338705152196] (by decide +kernel)
private def x138 := top 0x20420821820820820820840880ef02
private def b139 := fork x138 91
private def x140 := take b139
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def p141 := wrap x140 (part x140 47591717413063588547631200684229029195146983703228319078805686703433464661303418852278284 (by decide +kernel))
private def b142 := drop b139
private def x143 := take b142
private def b144 := fork x143 92
private def x145 := take b144
private def b146 := fork x145 103
private def x147 := take b146
private def b148 := fork x147 12
private def x149 := take b148
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def p150 := wrap x149 (part x149 0 (by decide +kernel))
private def b151 := drop b148
private def x152 := take b151
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def p153 := wrap x152 (part x152 11074866815171511541699648793174990933242608335249408137003161112130646243857893097785059247694386256033937605629184899277990168777497105180431558973899854596408281244040538377128612354825291565990592827836474578070249455901868574740958851847588673232979936541929616945382947317942775660591718920525609263384908401396544913095 (by decide +kernel))
private def b154 := drop b151
private def x155 := take b154
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def p156 := wrap x155 (part x155 8531758953269625576361252364572297202809356596466044323576364748782249538103941246569722961750972339404875310411075524238895517763425855622320381129664544855171920998287213967275975573764400746398172187062975754056607418885783323150869054139191334556193637688758404434813715034874772164394695 (by decide +kernel))
private def b157 := drop b154
private def x158 := take b157
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def p159 := wrap x158 (part x158 201614953140139914839532484172760418972720893884011904425651454752190839340250202642640428318696475349140710238374891944094517585625406350912658467498879938747804762767828020105986684233014102717898664131792927081521941715332010160975897902791 (by decide +kernel))
private def b160 := drop b157
private def x161 := take b160
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def p162 := wrap x161 (part x161 771134340095970704170237464813831929426266525574271506725304038149277097694450705407956873148565619315832839173810106864556355332751964857723658597800282869728853135038672577610531802383707931580038217882691498168469603287059352226186128017052660540908696505729154605681306828766303548332951793909711035371004901093332031329226979455952011393766913454426756485609941392287625198078670791776705826923904456688516874031781133779426813968137813201109278814078776134659322542056368820929923546069800181169835199317247899995029084350689564949486734112507263970807958782161613514786430168859263799836104938527997125193409680144090113595404415090594252616332662905020349410877110700384155998971097463020858247732266515663554710032080310699763339593954677030500376384799894864498287988216816097945386523251917684359383766093181848765543859813388468771900650067603703361010616803550038581721910928187106551486490534015631298915862613031043978905997870251859607902006039271228470151966933704569207229077647712083200231489225948866350950626780984537852906190930776796130602160539972441514754256791393005797846448624238263680593103411901900751460593995512960 (by decide +kernel))
private def b163 := drop b160
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def p164 := wrap x147 (divide x147 12 (by decide +kernel) (step b148 p150.property (step b151 p153.property (step b154 p156.property (step b157 p159.property (step b160 p162.property (endFork b163 (by decide +kernel))))))))
private def b165 := drop b146
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def p166 := wrap x145 (divide x145 103 (by decide +kernel) (step b146 p164.property (endFork b165 (by decide +kernel))))
private def b167 := drop b144
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def p168 := wrap x143 (divide x143 92 (by decide +kernel) (step b144 p166.property (endFork b167 (by decide +kernel))))
private def b169 := drop b142
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def p170 := wrap x138 (divide x138 91 (by decide +kernel) (step b139 p141.property (step b142 p168.property (endFork b169 (by decide +kernel)))))
private def u32 := single 0x20420821820820820820840880ef02 p170.property
private def x172 := top 0x204210218008008200a02a0a90ad0a
private def b173 := fork x172 36
private def x174 := take b173
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def p175 := wrap x174 (part x174 66 (by decide +kernel))
private def b176 := drop b173
private def x177 := take b176
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def p178 := wrap x177 (part x177 1031555958429735898392714002459893069000800510896708122663199998805652142685935268971009145194024273882667429735887210271008201383040760712066721676401487244767870418808213866976277514355467111024757098217547058804476904056937543471103559060852743283264727678563191431980701151168298052825835517825712068301345102510001933718458376728059482741731953335668189886104923045948314996497888138626937309474177252782370750965420253591865930781543680999878792909605895210574842756820628391814554499994861682979721565134799761448421441219378176948082471357031870814742475121218 (by decide +kernel))
private def b179 := drop b176
private def x180 := take b179
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def p181 := wrap x180 (part x180 7534234410931626711366672814362373960645942527992765409542482352818994733100633503945400351930229717396056531319665742 (by decide +kernel))
private def b182 := drop b179
private def x183 := take b182
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def p184 := wrap x183 (part x183 2022455649709322558877495435366688728912408374429320277562245335045205720812918121760465638677835430624625165947781453641792462 (by decide +kernel))
private def b185 := drop b182
private def x186 := take b185
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def p187 := wrap x186 (part x186 6784090576528015631550711903178332803273568968939503401377065209910497051199999357474219185457882724397860494673513247803646055547378577314560268746910124602664873821182167767313897470861843577496927619848135104635994242732166437633650958404876397794917213619984364486306428394002362833438916961569224373396418210921808466416707658189571993979893450424447346579866942850282767363481407369866235988117733198975759949180589299125341649853939709731397941539779120723009864214513267 (by decide +kernel))
private def b188 := drop b185
private def x189 := take b188
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def p190 := wrap x189 (part x189 218259355812277203633386700778093944060680965521215246406799544423185579729476569769135383813287770717961245827587033785085392223057653168034823113865217882881571940310310326249902125313828405654580575712439874870099097853610921079054597741244401738237920342151929631065307074988620745863834214852325920792612857961438749398318217890881837077594696404538600206154353067822367403016379038484080 (by decide +kernel))
private def b191 := drop b188
private def x192 := take b191
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def p193 := wrap x192 (part x192 102 (by decide +kernel))
private def b194 := drop b191
private def x195 := take b194
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def p196 := wrap x195 (part x195 102 (by decide +kernel))
private def b197 := drop b194
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def p198 := wrap x172 (divide x172 36 (by decide +kernel) (step b173 p175.property (step b176 p178.property (step b179 p181.property (step b182 p184.property (step b185 p187.property (step b188 p190.property (step b191 p193.property (step b194 p196.property (endFork b197 (by decide +kernel)))))))))))
private def u33 := single 0x204210218008008200a02a0a90ad0a p198.property
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def u34 := verified [0x20421041800c000a02200c0a50cd06]
  [5367412228938999389413523750724233628655494941547238292474635535258244713597262927890363307024973598562367930622067510978685210006281949668126865347991860089819802928161088739115669071232816443028979282537708874756119196327905668700386029928151178862892592339216745134747725285160372560640188554541340428634611367243068487188371390537683272844272418355768889956698537218127228559170033972500810949489361222123199764868707727517542458307960015706978253905825685656180891019935187163568982455721888091547512908038283412219830601511741963997042764358398884068442587388176536020221040263761699093552637406860080780858826130781142062393960429983124383729448734036091744849525566147226945428218896843183700683931071503370656704798296156023979261250267440050226811711561038007711930762834778533496012785081059967986934238202479905406578257016515741869189578937484092397807350470951443277632806229640834465235646329445392774014233993246777406965420985902760836618832105993644253725129460788090591486949] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def u35 := verified [0x20481201800060060420c20890ad0a]
  [857295471881535600569337819918554847178867965259822364055132510797483067172156707085302210076050786577356185596733014388431326904668765475499776106130056141507425986599565746715217677303035989981225509525162770378915885046848497998355544510711183845105137282837964698132220673270439080981513895933698197565151384733468007178214526921073670892684145759999071281150813408676904430490132126217851681371775910632217879759406709357647191206121982468824557950633591329230035847936190088646775873333228495208543580861603714454214363547941370599651458216480580826716865358588227587266614891084928255975090277466696100122890766095855711810428565000795595870856506937350683493160795341096847018556763184558739321153496721081653960286776833237277122847491273485896160972792308850107435301599922523777676850400481671395815690088072930805258518365168796921040812388786593512235330068460545783803194112549827180742968645740137225469242562479588767098317526917560003627245304083278] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def u36 := verified [0x80601081220020060820c20890ad0a]
  [66317977352141012226620779943415904585403874171834361551367366161575301871830858401178240458586584574772702551568460925318184200356126274927888892578765512232769803189706954652169693831205506934140714794388151723729366174925491259387794827901818579863265501837673439320373780197632522170319177705216154358915957305488917299518663184454278093539313124477423084296128924728052733658049894628502013573559732722522794777764775084767519762305920986806379296055050006120251530825810729675169085761155829057433698212187042381226868571518150354302485383229476922896492633655674393851402831310589188017842576057085464209511254046277893726923632105787032862679467798331229041793488897979473970044777284686071523850511848047197806950196021256638817886259719666964578311049699315093807133177384221562788148708138543589213926644736421323347035241568279426466452717493351821157046731423659112084028047833807112784434057829687369527308875759833393406277509437723699901187133243454403002308001466114448005323876873212429171907018242555443563988720292642190704164493617366031363921728381225741202763024365555120306653023287682397452652037445482518638851597143262608398276820914518206767] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def u37 := verified [0x8408214200208208408a0ea02b0a]
  [3497171598425478195965092053318559560413678173264177478093805714180375178913867897928324798355699014368786133288557669899234320702238938127091998982637029303944214104317067264938014765362130543685993955498216132098408617443573865557564975467389101436277176305855509525756413619035429244060568969604521560585615923265919564616876477470361265475137365005683548978479460875232287412005351598505413744433538717158959873408117866200457228912067467358202138460771864232423802177580751905601642816761247723630977395653427496807703671664187720241184649791775558243607659048856447069617788033383095924206275310029802230294702054455804498191951504917123446001705480269449435118068102978487648241361364631926963427423824015131785273917132348616185767973480520918056345611584446239552686842507342843329369964901008280547732176765893473322191774292615664181986908614049806325129978092069934849500816936812316064035319781] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def u38 := verified [0x840841420420060880e408604b06]
  [3015216079183897726862534541364222231347582237105877596672482046199963792756809398890301406125999098302013582928121678382229422895913938801514739697800959831294301314894157969017780169954306955152929009007837884181765504949261204340014739622355106131687303575758277575902425644583661084962551634597076369921925920898809051011027445704144242977393975514486368698603374938024410213970316963059565199835050285929873655715384322505322184313727878616310490866004337347047960380776506779396664028318073536198684273808056317899663542488304666436970144033518858101773756352605152839889678083218152331607664119399937033134894335768094653557890265789620490354475600491828965699889903068975262229728377344721198556586337586654561965678761348658074267363302] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
private def u39 := verified [0x1420821020820840820cd0200cf02]
  [5584577835151993193002195726766800726882209310252278095692215013974749829729455786765253400629554558013098459859317642837064632249972100616672099517974567635115027128525961175054056178884830770583789837757689301473435470140159229147420741325396499201800613337616985128661178888256334192200992430686747842745333597513522729515400938744575285290909540260292251127659734587843648593498109369671367562080270146721055246368862201229264844207149572664841330613037135628061415215691199173934276491803380872334026035397557010799942733132699409665525251212684514575733983205003448678435202013066593714353456270952070287736061418079904428737360869474518549825581858050570233920737387750264562405345333667596140246500100498781027504939357309848534261244534772166065925878421532148279717583039709332092132609194583536641543967073735374814347442921745498278942016708996536997154666354097982990463970701599969288276845193818625146375266305212014332750939536224621461032627376345485624497355999678256536321723527710187516604135189956152614493510682296483663997969499406843379368370622954593178716301614125988044579130499527289413210581143430427034493654641381926697461856727803981] (by decide +kernel)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 22000 in
theorem checked : good catalog := by
  have h := (join (join (join (join (join u0.property u1.property) (join u2.property (join u3.property u4.property))) (join (join u5.property u6.property) (join u7.property (join u8.property u9.property)))) (join (join (join u10.property u11.property) (join u12.property (join u13.property u14.property))) (join (join u15.property u16.property) (join u17.property (join u18.property u19.property))))) (join (join (join (join u20.property u21.property) (join u22.property (join u23.property u24.property))) (join (join u25.property u26.property) (join u27.property (join u28.property u29.property)))) (join (join (join u30.property u31.property) (join u32.property (join u33.property u34.property))) (join (join u35.property u36.property) (join u37.property (join u38.property u39.property))))))
  exact h
end Joint22

open Finset SimpleGraph

namespace Joint22

/-- Sum degrees on the two parts. Cross edges are counted once from
each side and the exterior matrix contributes its full ordered count. -/
private lemma budget26 (G : SimpleGraph (Fin 7 ⊕ Fin 11)) [DecidableRel G.Adj]
    (ind : ∀ a b, ¬G.Adj (.inl a) (.inl b)) (he : Nat.card G.edgeSet ≤ 46)
    (w : ℕ) (r : Fin 7 → ℕ) (p : Equiv.Perm (Fin 7))
    (edge : ∀ i j, ext w i j ↔ G.Adj (.inr i) (.inr j))
    (bit : ∀ a (i : Fin 11), (r a).testBit i.val = true ↔ G.Adj (.inl (p a)) (.inr i)) :
    2 * (∑ a, wt (r a)) + de w ≤ 92 := by
  have dg (x) : G.degree x = ∑ y, if G.Adj x y then (1 : ℕ) else 0 := by
    simpa only [Nat.cast_id] using G.degree_eq_sum_if_adj (R := ℕ) x
  have left : (∑ a, G.degree (.inl a)) = ∑ a, wt (r a) := by
    rw [← Equiv.sum_comp p (fun a => G.degree (.inl a))]
    apply sum_congr rfl
    intro a _
    rw [dg, Fintype.sum_sum_type]
    simp only [ind, if_false, sum_const_zero, zero_add, sum_boole, Nat.cast_id]
    unfold wt
    apply card_equiv (Equiv.refl (Fin 11))
    intro i
    simp only [Equiv.refl_apply, mem_filter, bit]
  have cross : (∑ i, ∑ a, if G.Adj (.inr i) (.inl a) then (1 : ℕ) else 0) =
      ∑ a, wt (r a) := by
    rw [sum_comm, ← left]
    apply sum_congr rfl
    intro a _
    rw [dg, Fintype.sum_sum_type]
    simp only [ind, if_false, sum_const_zero, zero_add]
    apply sum_congr rfl
    intro i _
    simp only [G.adj_comm (.inr i) (.inl a)]
  have internal : (∑ i, ∑ j, if G.Adj (.inr i) (.inr j) then (1 : ℕ) else 0) = de w := by
    unfold de
    apply sum_congr rfl
    intro i _
    rw [sum_boole, Nat.cast_id]
    apply card_equiv (Equiv.refl (Fin 11))
    intro j
    simp only [Equiv.refl_apply, mem_filter, mem_univ, true_and]
    exact (edge i j).symm
  have right : (∑ i, G.degree (.inr i)) = (∑ a, wt (r a)) + de w := by
    simp only [dg, Fintype.sum_sum_type, sum_add_distrib, cross, internal]
  have eq := G.sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type, left, right, edgeFinset_card, ← Nat.card_eq_fintype_card] at eq
  omega

/-- Recover the row multiset from a permutation identifying each of
the three bits of every row. The order of repeated rows is immaterial. -/
private lemma rows26 (f : Fin 3 → Fin 7 → Bool) (q : Equiv.Perm (Fin 7)) (k : ℕ)
    (hit : ∀ i j, f i (q j) = true ↔ k.testBit (3*(j.val+1)+i.val) = true) :
    univ.val.map (fun a => Nat.ofBits (fun i => f i a)) =
      univ.val.map (fun a : Fin 7 => (k >>> (3*(a.val+1))) % 8) := by
  let r := fun a => Nat.ofBits (fun i => f i a)
  have digit (j : Fin 7) : r (q j) = (k >>> (3*(j.val+1))) % 8 := by
    apply Nat.eq_of_testBit_eq
    intro i
    unfold r
    rw [Nat.testBit_ofBits, show 8 = 2^3 by decide, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    by_cases h : i < 3
    · rw [dif_pos h, decide_eq_true h, Bool.true_and]
      exact Bool.eq_iff_iff.mpr (hit ⟨i,h⟩ j)
    · simp [h]
  have perm : univ.val.map q = (univ : Finset (Fin 7)).val :=
    congrArg Finset.val (map_univ_equiv q)
  calc
    _ = (univ.val.map q).map r := by rw [perm]
    _ = _ := by rw [Multiset.map_map]; simp only [Function.comp_def, digit]

set_option maxHeartbeats 800000 in
lemma conclude (expand : ℕ → ℕ)
    (decode : ∀ (X : SimpleGraph (Fin 11)) (c : ℕ),
      (∀ i (j : Fin 5), X.Adj i (i + Fin.ofNat 11 (j.val+1)) ↔
        j.val < 3 ∧ c.testBit (3*i.val+j.val) = true) →
      ∀ i j, X.Adj i j ↔ (expand c).testBit (11*i.val+j.val) = true)
    (kill : ∀ c ∈ [469911917,610306957,638651277,740563239,740563299,1418857577,1680873827,1702896941,1702898061,2487363981,2492597133,4901312807,4902100067,4903672103,4903700067,4907910183,4908913703,4915800359,4915992871,4916054311,5035268391,5035304035,371464563,373891443,375431539,381722995,469977453,471916915,471937395,472009069,503466349,1418888041,1686786253,1687299283,1687685987,1690438541,1702914451,1814301539,2486313869,2487772557,2487821197,2492629837,2617396109,2618164045,2764587911,2786134919,4642052211,4764880173,4765402227,4767360109,4911010087,5035273511,5035275559,5035276583,5035313447,5035530535,614081421,615654611,629711757,630331597,638667661,642000781,740467533,4372704557,4633795689,4909041299,1418873145,1687290733,1687687539,1702898989,1814056237,2487372237,2487766803,5705452657], Kill (expand c)) :
  let V := Fin 7 ⊕ Fin 11
  let L : Fin 7 → V := Sum.inl
  let Z : Fin 11 → V := Sum.inr
  ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
  let S := fun j => univ.filter (fun i => G.Adj (L i) (Z j))
  (∀ a b, ¬G.Adj (L a) (L b)) →
  G.CliqueFree 3 →
  (∀ u v, u ≠ v → ¬G.Adj u v → ∃ t, G.Adj u t ∧ G.Adj v t) →
  (∀ j, (S j).Nonempty) →
  Nat.card G.edgeSet ≤ 46 →
  (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
    (S i).card ≤ 2 → (S j).card ≤ 2 → (S k).card ≤ 2 →
    (S i).card = 2 ∧ Disjoint (S i) (S j)) →
  (∀ a b (f : Fin 10 ↪ V), (∀ i, f i = L a ∨ f i = L b ∨ ∃ j, f i = Z j) →
    ∃ i j, i < j ∧ (72057645653176374 : ℕ).testBit (i.val*10+j.val) = false ∧ G.Adj (f i) (f j)) →
  ∀ c ∈ [469911917,610306957,638651277,740563239,740563299,1418857577,1680873827,1702896941,1702898061,2487363981,2492597133,4901312807,4902100067,4903672103,4903700067,4907910183,4908913703,4915800359,4915992871,4916054311,5035268391,5035304035,371464563,373891443,375431539,381722995,469977453,471916915,471937395,472009069,503466349,1418888041,1686786253,1687299283,1687685987,1690438541,1702914451,1814301539,2486313869,2487772557,2487821197,2492629837,2617396109,2618164045,2764587911,2786134919,4642052211,4764880173,4765402227,4767360109,4911010087,5035273511,5035275559,5035276583,5035313447,5035530535,614081421,615654611,629711757,630331597,638667661,642000781,740467533,4372704557,4633795689,4909041299,1418873145,1687290733,1687687539,1702898989,1814056237,2487372237,2487766803,5705452657],
  (∀ i (j : Fin 5),
    G.Adj (Z i) (Z (i + Fin.ofNat 11 (j.val+1))) ↔
      j.val < 3 ∧ c.testBit (3*i.val+j.val) = true) →
  let U := (univ : Finset (Fin 7)).val
  ∃ t : Fin 3 ↪ Fin 11, ∃ k ∈ [13471746,14004224,14029312,14033409,14372864,16388608],
    (∀ i j, i < j → (G.Adj (Z (t i)) (Z (t j)) ↔ k.testBit (i.val+j.val-1) = true)) ∧
    U.map (fun a =>
      Nat.ofBits (fun i => decide (G.Adj (Z (t i)) (L a)))) =
    U.map (fun a => (k >>> (3*(a.val+1))) % 8) := by
  intro U L Z G _ S ind tri cm pos he triple block c hc cyc M
  let w := expand c
  have edge (i j) : ext w i j ↔ G.Adj (Z i) (Z j) :=
    (decode (G.comap Z) c cyc i j).symm
  let r := fun a => Nat.ofBits (fun i => decide (G.Adj (L a) (Z i)))
  by_contra deny
  apply kill c hc r
  intro p
  let R := r ∘ p
  let e : V ≃ U := (Equiv.sumCongr (Equiv.refl (Fin 11)) p).trans (Equiv.sumComm _ _)
  have bit (a) (i : Fin 11) : (R a).testBit i.val = true ↔ G.Adj (L (p a)) (Z i) := by
    unfold R r
    rw [Function.comp_apply, Nat.testBit_ofBits, dif_pos i.isLt, decide_eq_true_eq]
  have graph (u v) : rel w R u v ↔ G.Adj (e u) (e v) := by
    rcases u with i | a <;> rcases v with j | b
    · exact edge i j
    · exact (bit b i).trans (G.adj_comm _ _)
    · exact bit a j
    · exact (iff_false_intro (ind (p a) (p b))).symm
  have supp (i a) : a ∈ freq R i ↔ p a ∈ S i := by
    simp only [freq, S, mem_filter, mem_univ, bit]
  have card (i) : (freq R i).card = (S i).card := card_equiv p (supp i)
  refine ⟨fun a => Nat.ofBits_lt_two_pow (fun i : Fin 11 => decide (G.Adj (L (p a)) (Z i))),
    fun i j h => (edge j i).mpr ((edge i j).mp h).symm, ?_, ?_, ?_,
    fun i h => ((edge i i).mp h).ne rfl, budget26 G ind he w R p edge bit, ?_, ?_, ?_⟩
  · intro a i
    constructor
    · intro h j k h'
      have u := (edge i j).mp h'
      exact G.isIndepSet_neighborSet_of_triangleFree tri (L (p a))
        ((bit a i).mp h) ((bit a j).mp k) u.ne u
    · intro h
      apply (bit a i).mpr
      by_contra missing
      obtain ⟨t, ht, ad⟩ := cm (L (p a)) (Z i) (by simp [L,Z]) missing
      rcases t with b | j
      · exact ind _ _ ht
      · exact h j ((bit a j).mpr ht) ((edge i j).mpr ad)
  · intro a b ne
    have diff : L (p a) ≠ L (p b) := fun h => ne (p.injective (Sum.inl.inj h))
    obtain ⟨t, u, v⟩ := cm (L (p a)) (L (p b)) diff (ind _ _)
    rcases t with d | i
    · exact (ind _ _ u).elim
    · exact ⟨i, (bit a i).mpr u, (bit b i).mpr v⟩
  · intro i j no pair
    by_cases eq : i = j
    · subst j
      obtain ⟨a, ha⟩ := pos i
      obtain ⟨k, rfl⟩ := p.surjective a
      exact ⟨k, (bit k i).mpr (mem_filter.mp ha).2, (bit k i).mpr (mem_filter.mp ha).2⟩
    · have none := pair.resolve_left eq
      obtain ⟨v, u, v'⟩ := cm (Z i) (Z j) (fun h => eq (Sum.inr.inj h))
        (fun h => no ((edge i j).mpr h))
      rcases v with a | t
      · obtain ⟨k, rfl⟩ := p.surjective a
        exact ⟨k, (bit k i).mpr u.symm, (bit k j).mpr v'.symm⟩
      · exact (none ⟨t, (edge i t).mpr u, (edge j t).mpr v'⟩).elim
  · intro i j k ij ik jk si sj sk
    rw [card] at si sj sk ⊢
    obtain ⟨bound, dis⟩ := triple i j k ij ik jk si sj sk
    exact ⟨bound, Finset.disjoint_left.mpr (fun {a} u v =>
      Finset.disjoint_left.mp dis ((supp i a).mp u) ((supp j a).mp v))⟩
  · intro a b f image non
    obtain ⟨i, j, lt, mask, ad⟩ := block (p a) (p b) (f.trans e.toEmbedding) (by
      intro i
      rcases image i with h | h | ⟨k, h⟩
      · exact Or.inl (congrArg e h)
      · exact Or.inr (Or.inl (congrArg e h))
      · exact Or.inr (Or.inr ⟨k, congrArg e h⟩))
    exact non i j lt mask ((graph _ _).mpr ad)
  · intro t s ht hs k hk pair hit
    choose u hu using ht
    choose v hv using hs
    have ui : Function.Injective u := by
      intro i j h
      apply t.injective
      rw [hu, hu, h]
    have vi : Function.Injective v := by
      intro i j h
      apply s.injective
      rw [hv, hv, h]
    let g : Fin 3 ↪ Fin 11 := ⟨u, ui⟩
    let q := (Equiv.ofBijective v ((Fintype.bijective_iff_injective_and_card v).mpr
      ⟨vi, rfl⟩)).trans p
    apply deny
    refine ⟨g, k, hk, ?_, ?_⟩
    · intro i j lt
      have h := (graph (t i) (t j)).symm.trans (pair i j lt)
      rw [hu, hu] at h
      exact h
    · apply rows26 (fun i a => decide (G.Adj (Z (g i)) (L a))) q k
      intro i j
      rw [decide_eq_true_eq]
      have h := (graph (t i) (s j)).symm.trans (hit i j)
      rw [hu, hv] at h
      exact h

end Joint22

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
  apply Joint22.conclude Joint22.expand Joint22.decode
  intro c hc
  apply Joint22.checked
  rw [← Joint22.expands]
  exact List.mem_map.mpr ⟨c, hc, rfl⟩
