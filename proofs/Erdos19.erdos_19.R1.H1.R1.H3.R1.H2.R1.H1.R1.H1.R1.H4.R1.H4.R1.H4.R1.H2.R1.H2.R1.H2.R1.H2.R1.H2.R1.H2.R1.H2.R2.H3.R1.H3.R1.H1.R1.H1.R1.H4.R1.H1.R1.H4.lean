import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def tree328Child7 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x517096378a43854ba569b41273a9b256776389a5ba12430201640, (packedPaletteRows 12 0x1a400d020680512809888442822120f04298181409118210a10)) [(0x405a9672b86365728951347a9681b9a4b29134755712430301260, (packedPaletteRows 12 0xad005d202a5015240a91054822a404f0a018485c209e0496c10)), (0xa038b1596725a32913434176a898a4657726a98bb821430406210, (packedPaletteRows 7 0x44c022501120478812c108e024ea10))] [exclude, reject 1, exclude, exclude, reject 40, reject 40, exclude, exclude, exclude, reject 40, reject 40, reject 40, exclude, exclude, exclude, color 0x408959467826a92163318951a535678427596a7721340304210, reject 40, reject 40, exclude, reject 40, reject 1, reject 1, reject 1, reject 1, reject 1, reject 1, reject 1, reject 1, exclude, exclude, reject 1],
    reject 40,
    shareMany (0x93a054b815478964527a51376886a476b296384bb612130203450, (packedPaletteRows 12 0x3e004e4027020f240a8880c282a12030827821540c0a0254d00)) [(0x67b0286715439591637a328964b8984ab4a2b8755a12130308760, (packedPaletteRows 14 0x1f800f404a9085c820a240510448814c280612030823821540c260496c10))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x32609184739a683a46a1543927896475965285a128510021630, exclude, exclude, color 0x32495178b6538a37468a03ba79098676b4a2967121647024150, exclude, color 0x54b360a8615158b7283b7a6a727a82823567197012430613540, color 0x30657786a4b198b4672a813ba74567814357b58212130306420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3249053b486a9576a2bb76a45a7165278613a7b58712430013240, (packedPaletteRows 11 0x5d040a805330049404c8826411320499013410860496c04)) [(0x3944052883b5762a569b6957a1216837b75946836712340014820, (packedPaletteRows 15 0x4f002688174109a044d012a410f202b88844281e104503018125c04ada010c04)), (0x324b05389865a97149b47ba6ab716527889a27136712430013840, (packedPaletteRows 9 0x54202a081502164817204b901242416084cc04))] [reject 1, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2075456a986b371a3b93875b8736a9726b3a283115210209a50, color 0x49355ab76415681769a4805b7868ab3b9758667012437013940, exclude, color 0x40689a49377569523b56767a2a437b5293841a7121250103960, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x355749088b71648b93562a7946832724b693867012150235410, color 0x3445a9108b5157b626873a8b567329738456b67012140234510, exclude, exclude, exclude],
    shareMany (0x30982778356443a8b6b194a7a5b9847521a5b472ba12310201830, (packedPaletteRows 12 0x3c0844901a421120268884c411a120d03098123404ad8208c04)) [(0x63b70284a564a5346251b9374899476521926b74b812310071630, (packedPaletteRows 15 0x1f0027009542089402c901e41151208850442422104b042a8184c0929820ec04))] [reject 1, reject 1, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7096527948a32748ab186499a483417b6ba73b4121360306720, exclude, exclude, exclude, exclude, color 0xa0486594657278a316354794897a967162a4893312310201a50, exclude, exclude, color 0x374910564a3249258967ab6aa634b7697a42387121720036410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 1,
    reject 1,
    reject 1,
    shareMany (0x309a45b828377632781b7b59469a6685b344965a4612410105320, (packedPaletteRows 8 0xad002e400a8415300a94054882a40970a0)) [(0x809a237855787632461a5274696a99354a83b6984614210105320, (packedPaletteRows 15 0x5f002b4017900bc025d402e9017440ba105d022e809524038904c410a1417024))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 1, reject 1, reject 1, reject 1, reject 1, reject 1, exclude, exclude, exclude, reject 1],
    color 0x5a3490682968897439531254a8271456761a3749781253001a620,
    shareMany (0x304a25836863698874b9b5729547129b627b913846151a0102350, (packedPaletteRows 8 0xad001e012a6015240a9015c410a204d042)) [(0x209a35a783646475b624a59798681293473249a646151a0103250, (packedPaletteRows 13 0x17c002c8046012ea017480ba205d022e8097402b8825c40ae1057042))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 1, reject 1, reject 1, reject 1, reject 1, reject 1, exclude, exclude, exclude, reject 1],
    color 0x8614aa9450735659826932185a2a77589613278437123400146a0,
    color 0x3760449285689aa35746103579547278961a23789a12134106250,
    color 0x64718038217756a9465529a15a384359796a58472932160043810,
    color 0x3742749a156690246a80527381a0a897556834a99512534307620,
    color 0x3218597a0434a6562477a91283a8994576a346756712310051420,
    color 0xa273846508784251923723a946456594a9a1765869113200a7130,
    shareMany (0x3920a5b7b89456538649a3611748645a9a62957b6421320102530, (packedPaletteRows 4 0x7c024d101e8117280)) [(0x5028b6573896459641b39a7817674b385b3295714721320102560, (packedPaletteRows 12 0xae0046802b0095480aa2055082a8115404aa014490224111202))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 1, reject 1, reject 1, reject 1, reject 1, reject 1, exclude, exclude, reject 1],
    color 0x90823a6089775628a52a473634547398567a3541a611260143820,
    color 0x54179a2407589a7a2632653089a86396875356746312341014720,
    color 0x20a8a78547a567842659426381134594a659134a7931260103520,
    color 0x56234672036a989a785371958257185a424a97168a14320016430,
    color 0x609293a5a84546768155247a15728796443a86718431230103650,
    color 0x9482746a05389535656192842a6a12897674821a3a17340012750,
    color 0x3076246a495552918914283a8a76984537189a65a812310304620,
    color 0x90474a1893261a5378571946a69728a6965428735621530304210,
    color 0x2073a4a8796531829793486545665a97489a65425411320207130,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x056a24874157b932168894236797b98b55649781a812130304520 (packedPaletteRows 0 0x0),
    color 0xa45305324767689246a8a95769726197835189a68712430013240,
    color 0x6834a903a45692587a9127535788a972424158767512310061430,
    color 0x73654906358a216873425789a5296a725498a5618712340014630,
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask2240 : Classical.choose (branch_form_goal 1 3 [84, 140, 328, 2240]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 328, 2240] tree328Child7 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def tree328Child8 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x3b1856304372684575946567926a5a4b1428a1739712180023450, (packedPaletteRows 9 0x11900ba405d101e8417408ba01444822220f024)) [(0x35b85640426a67184a8b76539298774a113a75482712230013460, (packedPaletteRows 14 0x2320158405a202d0816810b404b9405c902e4213208b90144412a180d030)), (0x32854690583165744a679748a264aa93b97ba283b712270013540, (packedPaletteRows 9 0xb3001920448822410b12058822c40860853012))] [exclude, exclude, exclude, exclude, color 0xa0786435a9375a89182324965685567496a4848131120206a30, color 0x160b48275695ab334a61598ab889a5239586156423120102340, color 0x582074a3076a934789758933569a354692a51a9124120152470, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x315a64502697a8a49349682a759385723195a57012410621340, exclude, exclude, exclude],
    shareMany (0x397053946526b98b4271483706b76a68921568795721435013240, (packedPaletteRows 7 0x252026811540489100441060615024)) [(0x304852976b195a58ab92468357a57b7a61a678396712630302150, (packedPaletteRows 12 0x8c8024c01250092404910248212405110418813c300a1205012)), (0x3b0169a45a6a78562796478213789953a813579a2721420401560, (packedPaletteRows 12 0x3c405d402e9017420ba085d022e809740259104440921409082))] [exclude, exclude, reject 42, reject 42, exclude, exclude, exclude, exclude, reject 42, reject 42, reject 42, reject 42, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 42, reject 42, reject 42, reject 42, reject 42, reject 42, reject 42, exclude, exclude, reject 42],
    shareMany (0x3604753b9a438772185168594b9b6576489726532512130406710, (packedPaletteRows 8 0xac2055102e501524048815430221055042)) [(0x34104377b27649b9628a5b3861958576462594b78612130053410, (packedPaletteRows 12 0xac0855042a4213208b89054440a180f0a0a848540c160495012)), (0x6038b372a978b4198574a6129b7b65764a294867b912130402810, (packedPaletteRows 11 0x464013020b404aa011c900e4407210390144412a2055042))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x60722a84a6b168b773b186aa87576434ba87298412130302410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x37163054626853ba497a497b828b99376428a97157124100213b0, (packedPaletteRows 8 0xac083d022e441521068883440ae1415090)) [(0x348b50436267455298775816a3a679a7615a49826712310021430, (packedPaletteRows 11 0x2508128097300894044822e241711098825c4096048f012)), (0x384780596267519a154a4236875691396b57a3896712470023140, (packedPaletteRows 12 0xac084508228111404ba0154842e4057102a8485c208a0857012))] [exclude, exclude, color 0x20a62516787b53398aa789b9a678a632b78a646153120102350, exclude, exclude, exclude, exclude, color 0x341985936a972a642465078a5787535867129b7012461025340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3b8424386275a621450a96396ba96b641b95817012351504230, exclude, exclude, exclude, exclude, exclude, color 0x3593145a75a08418b362597a892986637429187021174402350, exclude, color 0x349a65126385473924a0178a89738a17853a987021745501320, color 0x31b0694586a86345243a5899586a8ba95642157012310421630, exclude, exclude, exclude],
    color 0x203a51628a73382967964275839a9476a78849574615a10105230,
    color 0x583308452497a7618249541793a871a569a876526a12230013540,
    color 0x204a65245a86893575973792849a776a437891464613120102350,
    color 0xa833082495486a577965a291a6384795674529646411320012530,
    color 0x209734a8a368643991528578a943a696574746a24511520207130,
    color 0x8033241967469a789586a59a87a45567478659244711320201630,
    color 0x426603728535784935635198a4897a4979a857627911120042630,
    color 0x60573a8424842a87216a8152792a956744965a839711630305420,
    color 0x50783569623a86413a748419a75278964813549824122a0105670,
    color 0x9352a46a4836724957826821a9031a76449581a77801325051630,
    color 0xa0772463984841952938783a6596565744a85169561132020a430,
    color 0x7a96a5485430417669298307a448a203a37561825611275203140,
    color 0x327081949a6863a796843a1543826937465875965a12510021730,
    color 0x34798370584749a6526a162185a958a64a6349871621130023450,
    color 0x6120854a73534a79873a65938194a5674786241a4a21620012730,
    color 0x3097685682a85a63645571839243995a7243971aa112210709680,
    color 0xa074589145a82989263291837a63756747a528649631120407530,
    color 0x87634099823147a972392a364513a65745468a914501520216730,
    color 0xa458367043498a71628128953a97556742a745168601620215430,
    color 0x327a49505624a5895a473298637187964893647597112a0016420,
    color 0x6a3298785644879393651732049aa4864512a7681401125502630,
    color 0x730456726543a498a8391589617259a84678391a8911230206450,
    color 0x456093236988713498a6535471a4956741748a697821520012630,
    color 0x53262780467478395433a49056a949a37751a8628916521012740,
    color 0x633085449864971782aa71563979a567484795629221320015430,
    color 0x3297950781867429a3665824a1a45576441685398401230315720,
    color 0x6a3468950a279613827278453a94a56747158a494801320215630,
    color 0x7350594842346185a817957a623699a862463a786712270013450,
    color 0xa376548045375931492562178a48989a726a37499712260016350,
    color 0x04438902a86a19219a55a7816378665749652834a512530347210,
    color 0x53847047626843963a5751a9823a9a96842189766712510021450,
    color 0x345780386a639592167546709865a8935745928a2712241014360]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask2564 : Classical.choose (branch_form_goal 1 3 [84, 140, 328, 2564]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 328, 2564] tree328Child8 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def tree328Child9 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 40,
    shareMany (0x3510483697594882765937b4a6b4678592459768b712130023510, (packedPaletteRows 6 0x2a810d280191054821a1205042)) [(0x37a0453b785a9452468167ab9b626859743b89256712130023810, (packedPaletteRows 14 0x23080f4407a042500aa6011240a91054822a4095202b8602c28060609012)), (0x34204a36515b9478469b5982a98961b8583a5b645721230013620, (packedPaletteRows 12 0x9c023d0812810940469403c881e241711078500c109e060f024))] [exclude, exclude, exclude, exclude, color 0x309843bab5863a42952a58b618569318b46a947121240501320, exclude, exclude, exclude, color 0x627ab58901ab746892908b135658904a8459aab142216165420, color 0x38552673946856571943708a746b94241987617012321042530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x391432a7768035a3867946788594a721a984547021512501a30, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 40,
    color 0x537a084524a36a8199187656748694196322498779122500153a0,
    color 0x67528a4302369718427595678439438a94a92753a811650013260,
    reject 40,
    reject 40,
    color 0x2088416a973675183a756a39527499a1678952a75614320204130,
    shareMany (0x61b8752b9a232478a84619435632835074568b9a9401146035210, (packedPaletteRows 9 0x17c007c801e101ea017300a91044822a240f102)) [(0x75336b0891292847125486734a928403789623b4b401165756210, (packedPaletteRows 15 0x2f001b2015840ac022d02168055300392054880e4115204a90154482a2095102))] [exclude, exclude, reject 40, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x30789684456289376a54a3897356947a3a1973655a11120204680,
    color 0x73a4082561a4731863956784a98854762652a783932113004a210,
    reject 40,
    reject 40,
    reject 40,
    reject 40,
    color 0x3066a145897842a6238919874a47375a93442a96a912520507180,
    color 0x90332a66a43769518291556784a57814317a9243472189080a260,
    color 0x417956a38497a3508a435098a75638709a2317955621412021340,
    reject 40,
    reject 40,
    color 0x98526047a329641489556783a794a278671236846801530317250,
    reject 40,
    color 0x7a0a341269745793524988365a385645873354679812210601420,
    color 0x340723a2a95962738a95457683a54984268217544811860601230,
    color 0x6202946a39595a424725656873a3a8719759a8348411740301260,
    color 0x947a59212833820451a4976363443a98227835948a01175507210,
    reject 40,
    reject 40,
    color 0x85232804a73a6291546567836431a3462a2893144601570718250,
    reject 40,
    color 0x23904533586a647951872478a68a1649a79a64136712270013920,
    reject 40,
    color 0x435a4685605839217543a908679862a7979438269712134026510,
    reject 40,
    color 0x02345643975248987a2391a685aa678944a185375712610601420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask2576 : Classical.choose (branch_form_goal 1 3 [84, 140, 328, 2576]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 328, 2576] tree328Child9 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def tree328Child10 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    reject 1,
    shareMany (0x3980656a58796138a14357297592674954a25738b721180032610, (packedPaletteRows 7 0x56100f0089402a9202440921049042)) [(0x3750ab995a381698a2458167416a6879584237696721720052310, (packedPaletteRows 9 0x138403c025d2012410b202b8605c282e1217082)), (0x36a0679867935183614857294a225349795784a6b721180052310, (packedPaletteRows 7 0x461012810d404a98054882a4215204))] [color 0x90a37846193a23816a264575847369a4a569446152210105320, color 0x325a30a654877b5494367828ba687476183a547112250063120, reject 42, reject 42, exclude, exclude, exclude, exclude, reject 42, reject 42, reject 42, reject 42, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 42, reject 42, reject 42, reject 42, reject 42, reject 42, reject 42, exclude, exclude, reject 42],
    color 0x803a2416566a84795873279a8674539a754938424711920201360,
    color 0x70948a2665341a8a7942548376a793654582136998115203021a0,
    color 0x7022481a93348757938694575a36358748452693a511620602810,
    color 0x802a3412659738567932695a7493643a871896437a11520402150,
    color 0x9034352656a9877659427438618a75179488a739a812130102560,
    color 0x52a0320964736818a63412a989463587494385a6a871120742310,
    color 0xa0668379529347952382a16494851a74878364194512a30106720,
    color 0x7820450978931a7652614a3894a536874a3624753461120582710,
    color 0xa86445759087537283627306a9946390a85a9845651227110a820,
    color 0x902a73965439285a8432485671716673986724133811520407950,
    color 0x872070245941382a59363a78a865367846984a253511520467910,
    color 0xa3425290546938a57987a4366145367847863a528711720062510,
    color 0x324563a0975a43813474769082a76690785876959812241516320,
    color 0x62972185635048859a44a32976a8384571a543789401621702560,
    color 0x31a463804947a6796586825791552879a869a723a521130023410,
    color 0x41386a256370482731492475a4965983a78a93269201521506340,
    color 0x32a476508764a39365174892a386819a4856941a9412270018620,
    color 0x70948a09765a18795351624a83953687462a5379a221120463710,
    color 0x6354940784a621657128965a8a55368749732a54a701120289310,
    color 0x9a0436263a78927268932987a1257867a95357645811140403620,
    color 0x8473a72564730819864962347a6a95a832149365a901521502870,
    color 0x87046329829a36a269334591a8553687469a54727211820405610,
    color 0x82673125635408193546487a4a9a93547258a3799a01621702560,
    color 0x26039765aa38765479524a8384974982665289474711130302610,
    color 0x75a0284838966a71924639789465378643927a454611320052a10,
    color 0x2a41430854a9617a53956278a75536874783542a9701620283410,
    color 0x6882575249a61a3693514782a495367844763a599701120248610,
    color 0x2340541695678aa169537698428a5576478a31959412230073120,
    color 0x239a45606461787a3844537258485917667a95383712230015620,
    color 0x7390465a92655a438854397165746182728174363712830019250,
    color 0x234a8099673a74523641a358a8685679a35178295712410061240,
    color 0x303549885a765286724397a167a7641934968315a712250014820]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask2688 : Classical.choose (branch_form_goal 1 3 [84, 140, 328, 2688]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 328, 2688] tree328Child10 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def tree328Child11 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x63109940358a27a2135714374a96a9874568a2644521510679230,
    color 0x3580561972387901562a6a987441a842657734a69712293408510,
    shareMany (0x2049539688a4b9383712a82b5657b73b65a5a4984661210105320, (packedPaletteRows 7 0x17001f009740499104c8226408f104)) [(0x2950a318647293b8237a7495b65b77365aba4b574661210105320, (packedPaletteRows 7 0x568026a0134209a044d01224415104))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 1, reject 1, reject 1, reject 1, exclude, exclude, exclude, reject 1],
    shareSome 0x43a0969a924353268a85318675a98b41786524676521150104230 (packedPaletteRows 7 0x5e801f10178403a045ca02e4817220) [color 0xb045693a327428a936921974b5a51367a846b9a251140105320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x30157691685a89342483560749476728936a38979a2151a201350,
    color 0x4036324771535869a6789278a6939a5a98124567a921140104230,
    color 0x90454a79382aa2839867317942655713859a68575621140104320,
    color 0x30146758589785a343429861a546a72453679a319a12210207380,
    color 0x50837a2632951378491a9548626a79468537a3464621410105320,
    color 0x8025318445674a39367a9a768257873695493a784621210105320,
    color 0x904587376471238836122586976a9538a94973564621410105320,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    color 0x7931081a5627638949a638a587328344567625a7a521210091630,
    color 0x0657725368198433a8479401a5471843a699684a9a12927206310,
    color 0x59066479037348538a565a13894158a67123487a97122902a1650,
    color 0x520542681373a1936a97a39845476890431976a89612526802150,
    color 0x0263a2584779546398414157964768a60958953a9612123302840,
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4114 : Classical.choose (branch_form_goal 1 3 [84, 140, 328, 4114]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 328, 4114] tree328Child11 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def tree328Child12 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x3719a064245386824a839682a15975674567a958716291320015430, (packedPaletteRows 7 0x3f000f020f44099204c822a2049082)) [(0x369a7052456834819732942a486978a145679758a6172132001a530, (packedPaletteRows 5 0x78106a0454c0161809042)), (0x32aa90642753642918589a9183546874465751789a2681320017a30, (packedPaletteRows 4 0x7c4054c01e1209042))] [exclude, exclude, exclude, exclude, exclude, color 0x937515240683a24896a94392588a745674198a672861320015430, color 0x57920814973541698a39663287a1a464576854298612310027530, exclude, color 0x70328629618a9547364378715a49545675a84962a931a20102630, exclude, color 0x64a8830298316a2759a52914637294567914658aa501530314820, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4132 : Classical.choose (branch_form_goal 1 3 [84, 140, 328, 4132]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 328, 4132] tree328Child12 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def tree328Child13 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x924472193565831038a7976a2385a73198665a796501624042130,
    shareMany (0x29304b1665b5a7137632a7a94584a4987a1b84266531920204130, (packedPaletteRows 4 0xac204d08164815208)) [(0x20a97b6438b7831a51a864b5928934156ab482ba6531520204130, (packedPaletteRows 7 0x57002740058407a204c90264413204))] [exclude, exclude, exclude, exclude, reject 1, reject 1, reject 1, reject 1, exclude, exclude, exclude, reject 1],
    color 0x35208a04596794a2634617958a485843269a79639721170138250,
    color 0x739a4568385260499712482a3976516457849a856801321205430,
    color 0x703854835268294a46978367a2915914765a59686921130103420,
    color 0x203456719858157671923a94769a64768a54a9256531320204130,
    color 0x3069614783575984897527486a4a68713525a3199412290203160,
    color 0x36a52859476215937a88703492794498a75486755601326204130,
    color 0x8051967399423838a1472a4369698461587465785a21a20706130,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    share 0x02b87a344564ba5839781936a274649829673b91a712130102840 (packedPaletteRows 0 0x0),
    color 0x045768515307a968384a66a3724a8827395197549312210241560,
    share 0x0553793882b4673842a64725314a9819a4767a899721150105820 (packedPaletteRows 0 0x0),
    color 0x5807396a87206437a69691423846584937241a959a1281a201760,
    color 0x05694a69878a953648752167494358473128754a97122a0201860,
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4226 : Classical.choose (branch_form_goal 1 3 [84, 140, 328, 4226]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 328, 4226] tree328Child13 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def tree328Child14 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x9128a237519334a76a4967681a54565764037329a54650129042310, (packedPaletteRows 8 0x8d000d0822601124089104482224091202)) [(0x8611334527982a79392a81584a754649a573a379452720126064310, (packedPaletteRows 5 0xdc008c2046011a840d402))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4240 : Classical.choose (branch_form_goal 1 3 [84, 140, 328, 4240]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 328, 4240] tree328Child14 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def tree328Child15 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x4850667423657a0987a92934a7859798a3563281465a21321105670, (packedPaletteRows 6 0x1308098048a804502024201204)) [(0x7a4824923356350489a89860a746850a79532371465561721102380, (packedPaletteRows 4 0xaa2055022a8049104)), (0x237088923356740a897a9a45672a6465a9485821463461521103870, (packedPaletteRows 5 0x58403a041d01024201204))] [color 0x302514307548619a4a669a2735468758613936789a21520782140, exclude, reject 40, color 0x3069582679382a74783613495a48a7512a947a989a12160506230, exclude, color 0x892336047a0597648927a6852356147954357681052113018a420, exclude, color 0x2719946135773825845032698463894a66a27498a601521804750, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4256 : Classical.choose (branch_form_goal 1 3 [84, 140, 328, 4256]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 328, 4256] tree328Child15 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def tree328Child16 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x371a405329a18961876326598744656a4895923784a875120042310, (packedPaletteRows 7 0x16040f008f4087a0254c02a4415208)) [(0x1283205313a947889467796a852456a6479591578a45a6210041320, (packedPaletteRows 5 0x381039101c810e4055104)), (0x3156a093142979887246214587a56496a375487a35978a210051320, (packedPaletteRows 5 0x58101a0134c01a420d202))] [reject 40, exclude, reject 40, reject 40, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4288 : Classical.choose (branch_form_goal 1 3 [84, 140, 328, 4288]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 328, 4288] tree328Child16 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def treeFor4610 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa27203487985981644976a365a92186961a47535674541230013720 (packedPaletteRows 3 0x56402b0805420)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4610 : Classical.choose (branch_form_goal 1 3 [84, 140, 328, 4610]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 328, 4610] treeFor4610 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def treeFor4612 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x62749802a1533587079a4682a5691546a638139a867490124172350 (packedPaletteRows 2 0xf0805402)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4612 : Classical.choose (branch_form_goal 1 3 [84, 140, 328, 4612]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 328, 4612] treeFor4612 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def treeFor4616 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x32188a977564a48696a24809356275974a054793a58561231013420 (packedPaletteRows 1 0x5c00)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4616 : Classical.choose (branch_form_goal 1 3 [84, 140, 328, 4616]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 328, 4616] treeFor4616 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def treeFor4624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x87322498a1859a643543767264845616073a3a95781650125102340 (packedPaletteRows 4 0x9c2046011e880f408)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4624 : Classical.choose (branch_form_goal 1 3 [84, 140, 328, 4624]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 328, 4624] treeFor4624 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def treeFor4736 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x102724399568a54864a7754268948aa396859785631563120102340 (packedPaletteRows 1 0x3804)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4736 : Classical.choose (branch_form_goal 1 3 [84, 140, 328, 4736]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 328, 4736] treeFor4736 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def treeFor6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x37520924a843948a7761892a1956349856748a76514651320012730 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask6148 : Classical.choose (branch_form_goal 1 3 [84, 140, 328, 6148]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 328, 6148] treeFor6148 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def treeFor6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x94722a360954a81325a8936587448a8379426217843371560016250 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask6160 : Classical.choose (branch_form_goal 1 3 [84, 140, 328, 6160]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 328, 6160] treeFor6160 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def treeFor6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x4a079804655273928157641928339a83567473864a5a91120236710 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask6272 : Classical.choose (branch_form_goal 1 3 [84, 140, 328, 6272]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 328, 6272] treeFor6272 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private def treeFor6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x7204562367864396987a95823413a4a7198453a9876481250015720 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask6656 : Classical.choose (branch_form_goal 1 3 [84, 140, 328, 6656]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 328, 6656] treeFor6656 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H4 := by
  apply (Classical.choose_spec (cover_form_goal 1 3 [84, 140, 328] [2240, 2564, 2576, 2688, 4114, 4132, 4226, 4240, 4256, 4288, 4610, 4612, 4616, 4624, 4736, 6148, 6160, 6272, 6656])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 328, 2240])).mp certifyMask2240 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 328, 2564])).mp certifyMask2564 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 328, 2576])).mp certifyMask2576 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 328, 2688])).mp certifyMask2688 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 328, 4114])).mp certifyMask4114 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 328, 4132])).mp certifyMask4132 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 328, 4226])).mp certifyMask4226 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 328, 4240])).mp certifyMask4240 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 328, 4256])).mp certifyMask4256 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 328, 4288])).mp certifyMask4288 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 328, 4610])).mp certifyMask4610 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 328, 4612])).mp certifyMask4612 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 328, 4616])).mp certifyMask4616 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 328, 4624])).mp certifyMask4624 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 328, 4736])).mp certifyMask4736 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 328, 6148])).mp certifyMask6148 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 328, 6160])).mp certifyMask6160 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 328, 6272])).mp certifyMask6272 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 328, 6656])).mp certifyMask6656 ht
