import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treeFor2240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 16,
    shareMany (0x3240857473b69a21b5684758a3a87b3b6a79a6285621140104230, (packedPaletteRows 7 0x1e400a841320288823c209a0903024)) [(0x703342a9627892617a8b95b643a485bb87226ba75641190104230, (packedPaletteRows 13 0xf81039801ca00e4807208b88234282a091104298180c090da00ac10)), (0x743062588b63629293bab5a93697a481278a854b5641150104230, (packedPaletteRows 13 0xf8104a085c840e280d10868821428221207048a8210c090da014c10))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5632a5b02987a9a78b918a679182a8793457698161250065310, exclude, exclude, exclude, exclude, color 0x32405a357949a637a86573278693a6199156767121440025130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x324b756409815ab985248ab65729846198bab7596712330013420, (packedPaletteRows 10 0xf8005410b9043c501e240f104a8410c12060853030)) [(0xb91149360542a5778b565674678a4364a82a23868a23110021370, (packedPaletteRows 15 0x5f001320178049a404d102684134109a044d0126804f220a84114120e0488c04)), (0x81bb9a5604343ab28536567469847a624893a9827925110021350, (packedPaletteRows 12 0x1e005ca02e4417208b9025c80a6280d048482154091da00ec04))] [reject 1, exclude, exclude, exclude, exclude, exclude, exclude, color 0x94a02385675149a5814796b9438526ab19258b7312610306540, color 0x5740213b568654a7840756845bb6287439247a7132631103250, exclude, color 0xa0477689842169895316574a945873463ba5846113220207310, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8499b8665731514733a867653926084917945b5012217208430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7165039b037482879165a984b98618a467b45376a812250245710, (packedPaletteRows 10 0x2a003410b9045c421a12130823824340c0a0488c04)) [(0x713509ba0ab48976b865891424861846732453673b12250245710, (packedPaletteRows 15 0x36042300815001a105ca02a481514098505c242e1055048a8214c090d820cc04)), (0x374ab908495372168386b279529a84568376379b1712410064320, (packedPaletteRows 15 0x46041e8115280a92054882a420b208a90254808a240b108b8823410a98214c04))] [reject 1, reject 1, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 1,
    reject 1,
    reject 1,
    color 0x83a210643489a2857685579a63617944657954a17513220019830,
    color 0x986a55a430244798387645677a29128916a3178a6213250015340,
    color 0x371125a47035a6969837a6238496a834789655468524110021730,
    shareMany (0x36b094a25793ab923781a4726958b918a35846a35612140104320, (packedPaletteRows 8 0xbe0035401a840d40449805c282e120f082)) [(0x30584273a4638b9795619847a2a28a176436b97a5612190104320, (packedPaletteRows 14 0x2f2013810ac0215402e805128089104481224057120b8825c282e1209082))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3045479685963a7382a8745248618a399a73856212170104320, exclude, exclude, exclude, reject 1, reject 1, reject 1, reject 1, reject 1, reject 1, exclude, exclude, exclude, exclude, reject 1],
    color 0x43729081357921a6a87456940378654856a41456a213227065130,
    color 0xa7352059843826341a2775466817496a743369871421150065320,
    color 0x739482589569704a27830a79647150465a852348a612631103270,
    color 0x96a03432546359a1756325087aa945768a9427868771124102350,
    color 0x465a1a308a720475894609184745637968a973187813225251340,
    color 0x52a72385a4949606a507138963198947863354678911225072410,
    shareMany (0x43a1750809a5b56914a91382784936345789b6588b2142023a510, (packedPaletteRows 6 0x1b00874207a041d00825003208)) [(0xa08934724a7651268b2b4a5785b6a67b4537386b5632110104320, (packedPaletteRows 10 0x274017810ac025d0126501322099084c82264093202))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 1, reject 1, reject 1, reject 1, reject 1, reject 1, exclude, exclude, exclude, reject 1],
    color 0x591846a7035a839659873a748172a3189625a4652712240014530,
    color 0xa26217345467a8695783850a74375a44851693854801223102670,
    color 0x83760289754915aa67385428a1456619a742a3984a13620012350,
    color 0x9325635856720944a623a985a4375167498782468401123107650,
    color 0x8a72056732849583477184a594a37241396659415a16250012670,
    color 0x702864322799a85693a5674294a8213845a4a5865631160104320,
    color 0x70946382a8257936a24a6795a784312495725a465631160104230,
    color 0x8a46a556708472789342038a7398a639041915433911625206180,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    color 0x23368745067718a4a925a5924668a955467571869a12330013720,
    color 0x7324052365946a9a158447829a671568147398758712630013520,
    color 0x7328930a95174a647565814942a588756a2345769a12230063710,
    color 0x635496a59087a3257486430a9a48345720971a892712261016530,
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask2240 : Classical.choose (branch_form_goal 1 3 [84, 140, 274, 2240]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 274, 2240] treeFor2240 (by decide +kernel)

private def treeFor2564 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x8167534098537918426b9357644b8a2956ab4976ab23110025380, (packedPaletteRows 10 0x1ea003420291034821e240f10878825c208e0845024)) [(0x148037ab8323a572929b4a56477a498ab83983746425110051320, (packedPaletteRows 9 0x178804a024488224213202b8605c242e104b030))] [exclude, reject 18, exclude, reject 18, exclude, exclude, color 0x8b5a9816346ba970486068736745710549a719a153324053160, exclude, reject 18, reject 18, reject 18, reject 18, exclude, exclude, exclude, exclude, color 0xa036b523849a85653175764829a6b948938a448112210602350, color 0x5083a6714687233ba767485148b9b648a734564221150501320, color 0xb884740a21346b12736a93839b5756746758947052110125630, reject 18, reject 18, reject 18, reject 18, reject 18, reject 18, reject 18, exclude, exclude, reject 18],
    shareMany (0x10b275949383761675828546797634898b1a92655624150104230, (packedPaletteRows 13 0x11810aa015ca02e4817220b9085c822a404714028822420aa084d024)) [(0x32084537541489aa35b95679249a426b9a1687b31712180602350, (packedPaletteRows 11 0x46400f10174042a01548822240f0c078503420920855030))] [exclude, exclude, exclude, color 0x430954271b578aa7b3227a89559b8971b843556123140104320, exclude, color 0x3267460598538aa743168a28495210954a73997012167526380, exclude, exclude, exclude, color 0x306483954a27938357157918a5464759b697879118220204310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3559240743268693a96358117689a8647219867012450415230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1708763a629385195a23659487389474a98b279a5642150104230, (packedPaletteRows 9 0x119007a025d00ae40450c0a8485c20ae084d030)) [(0x1b0439a892736853675aa543689786a6a79785495624110104230, (packedPaletteRows 15 0xe102b0217500ba205d082e8217408ba025d008a480514048841c281e1045042)), (0x6013ab445234b789281b8b6a737a6815764b876aa812230306410, (packedPaletteRows 12 0x9a102d0126440321098902c410a18130a04841141226060b024))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3745805368497a112a982685479a346ab64b61926712370023180, (packedPaletteRows 12 0x8c203d00a6410920258a02c4816210b104b84144122e0843024)) [(0x9205748711784638963b6b43953a845b3877695ba312260502140, (packedPaletteRows 10 0x1310138406c0815200a811740458822428060851030)), (0x365b6043895a17672a51267458a539b89a61b7924712370023150, (packedPaletteRows 8 0x9c20350222808d402b9804c902e2411104))] [exclude, exclude, exclude, exclude, exclude, color 0x36983524748093536796784291b6a05814b8547012271562390, exclude, color 0x380569346597425367b43199a148168bb98546a212270701530, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8a097ab2374581b83565684258a962ba437565b114230042710, color 0x305824a74589317a37634859234aa4788ba9767112250502130, exclude, color 0x60578237406978a3593a87625348a3844953185112265602170, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x483a35472856610327798a079836965a8a67249a5612145104230,
    color 0x372259380543a619479a784576864a598636a5934a11220012370,
    color 0x392208544a369a738a19651748938739156748a77561220012a30,
    color 0x829a04377689a7384415636758a9465569a3a4599511220012370,
    color 0x25949a81537387250628340163877194a8a05456a716224061530,
    color 0x203498a69487a132518537679269a54567485769a531120206830,
    color 0x475206238968719433459245a668795a6873a8565911120072340,
    color 0x10479a2387a596838561a968478395a45796a4575622160104230,
    color 0xa54689713043672489a3264230987153a6482a792901125851630,
    color 0x62a489a0543731548187698739a556956749786aa931220012430,
    color 0x62384530714597102628a1869749a787a89347569215234063510,
    color 0x809363a63784a95a1729275643784935674945124511820206130,
    color 0x59a093647588367192138671253937a5264758a5a812410024630,
    color 0x3084a35216759a41861895864a932867564976a3a412230902510,
    color 0x3159824078686a732273a4a43873a64a975468a56452110051230,
    color 0x371459a265904687343767a405825695309983a5a812241012360,
    color 0x32589677a4819a29362147093868a371a47a74685602196104230,
    color 0x10342a68537298a8679365834a97a367952a48755624110104230,
    color 0x379845a06128a392185396a387837646574a69754701220216530,
    color 0xa2259830736735948864753847919a86147a95466411220012530,
    color 0x970342a136871a9658937268354aa849381257a85642170104230,
    color 0x940619745712734865893a7a65946458a5735a89a813220201360,
    color 0x983073575a8a4291625689643a84a935764467156a11220047530,
    color 0x850a48149269a68754535139762a5943967743816312210702850,
    color 0x9306a48175a15397962334a9658739aa871467285622140104230,
    color 0x6932430a5134a869167878a432a58975764867424701520215630,
    color 0x2a385157084962a65798974862a1467567448a957601120241530,
    color 0x6227a35094343a985516975764a984198633718686142200123a0,
    color 0x6393576042593a885a475687912a1857493a18364712260012350,
    color 0x06895a44a2479155213939168a6958a756448763a812230306410,
    color 0x733a50417a529868516326845754673694a468919712380024150,
    color 0x47435035665a19782961264387a678398a5578923712140024560]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask2564 : Classical.choose (branch_form_goal 1 3 [84, 140, 274, 2564]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 274, 2564] treeFor2564 (by decide +kernel)

private def treeFor2624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    shareMany (0x9a03492b81267637827a49652657847865987ba55653110104320, (packedPaletteRows 10 0x2aa015440aa1055022a808920438825c302e1417090)) [(0x36704799b4583a43655694a212a59258137b35768712160021340, (packedPaletteRows 11 0x55082e804f210790454481218130a0984124122e0855024)), (0x13082a796296b76235b57439a5b4747b59a629755643110104230, (packedPaletteRows 13 0x11900bc0845400e8111300a9044450222411108888214302a0917030))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x965b9a083187a356485a639782352a5948456b8124260012430, exclude, exclude, exclude, color 0x8237869806454576479087149849570659367a6132221013580, color 0x109328765b23578458b266b748a754698765356342110104320, exclude, exclude, exclude, exclude, color 0x38945776a38541523628728b6965703856347b7021114406320, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 16,
    color 0x68370576249a9a835346391587a28378429569744711250012630,
    reject 16,
    color 0x30a94173642885726a838734a5745a3a856279755612610104230,
    reject 16,
    color 0x432206545476a39a83768a9531978147816a96985311220082640,
    color 0x43220964576a9548137a3a75789a36a4539158365691220012470,
    color 0x67220714963483a598a597043456754389a9a6858a11226052170,
    color 0x7042a937285263698a45967285a479a74516a8355613160104320,
    reject 16,
    reject 16,
    reject 16,
    reject 16,
    color 0x40931a6724a162985973973861a748568259a85a5623410104230,
    color 0x1023765758a87922a9866497359384a8527a42955643110104230,
    reject 16,
    reject 16,
    color 0x62709a5a5397168674938a658463551938a358744812220013760,
    color 0x103649576873a98725254986a24894856737a8465632110104320,
    reject 16,
    color 0x622750937605a8183519a45786476399841674560a13220842130,
    color 0x6220a655874a870453868316a914936479a7a8349531225012760,
    reject 16,
    reject 16,
    color 0x7a0248a569885735346843274726aa23796329a69311110602580,
    color 0x15082473764a9638924879a5a9257948a377a6855623110104320,
    color 0x52207943534891536aa936489683a6a17594a9657681220012530,
    reject 16,
    color 0x09a482387a473612765964893a3457857a8968255612160104230,
    reject 16,
    color 0x23504536a87a9946733694727a16365198aa87544712140021530,
    reject 16,
    color 0x37489432663a05a769057483a9538964a02861a72712271014630]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask2624 : Classical.choose (branch_form_goal 1 3 [84, 140, 274, 2624]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 274, 2624] treeFor2624 (by decide +kernel)

private def treeFor2688 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    reject 1,
    shareSome 0x3490783546187a5369b675a11284a258437796436712260052310 (packedPaletteRows 17 0x178104a102504266013240a9104c84264113204a890442822121108258242c10ae0615024) [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x36187b48b6756b3467589b284525340854317a7012271052360, reject 18, reject 18, exclude, reject 18, color 0x3089952435a65a843457a1964b39769452248a71126a0601230, exclude, exclude, exclude, exclude, exclude, exclude, reject 18, reject 18, reject 18, exclude, exclude, reject 18, reject 18, exclude, exclude, exclude],
    color 0xa07614607328a539189686945a45376349a387419551220287160,
    color 0x24750813a3742a5992655876864916358743a9869611220048310,
    color 0x9286851945a920376a390738a554367a37541a763211226078190,
    color 0x207938a445417636831a1546899a5536874a35697681220205310,
    color 0xa097172958314a6376846842794a867928a416595621330302170,
    color 0x8925041281639857683997a245367a746916a7422a31520074130,
    color 0x307619455451986876a493718a4727268a453a479821230203610,
    color 0x103a3956489728237547693a975437584a62a8755662110104230,
    color 0x728693a45931807a97530475865437656983a4958a1122a062170,
    color 0x907aa386532649728673134789a958693147154858412202016a0,
    color 0x5062470436814922a97398a58a9639a873634675a211250587410,
    color 0x426928607845a713a5a792385a49363587483a693511520042610,
    color 0x302457884546729a893797a654154687615929636821130301240,
    color 0x80962593815763a9a372734a96a354876a5427595624110104230,
    color 0x9046a541371238a8673242965aa76a3859137a655628140104320,
    color 0x647029a9a7a8416136874539a1953536874327898921620042710,
    color 0x3265a1604489a055786574a98394271a59298371a912263036140,
    color 0x8074a6523129a7862969478319a3792a871a59765634160104230,
    color 0x635a7560218674a78374038289a3413804692643a82112a409670,
    color 0x3706487892815949341a76a83546357194637973a551220206180,
    color 0x7229518574a5736a86433640878a47935a9169486401221302570,
    color 0xa54863a573208962691304938574a6340789864778112212046a0,
    color 0x2730a249484369a79a166958687515368744a275a911320082410,
    color 0x28064529aa34978437862a45438913a7586793565911120602740,
    color 0x7404285836a346231aa59268357985378642a4599811720607410,
    color 0x195027935a7688463a486a9278249973485a58746423110051320,
    color 0x54064362937589a5377a9856453768376a168941a711220204150,
    color 0x0aa435873286395697218746a3375a1896a9246a5612140104230,
    color 0x135056397a45786649a894a1486127628453a2598721730023510,
    color 0xa370465957a366439845813a328a9261985896a55712240012630,
    color 0x23445015487a965374856a393789676918a9a671a712250062140,
    color 0x904683a7346586357446875a524912571388937aa712260012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask2688 : Classical.choose (branch_form_goal 1 3 [84, 140, 274, 2688]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 274, 2688] treeFor2688 (by decide +kernel)

private def treeFor4132 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x5278206347965319a5447836381a9a139845674a986981220012430, (packedPaletteRows 5 0xb810a8843c301e120f082)) [(0x9822a05347346517968978a3618944539a46576a154a81220012730, (packedPaletteRows 4 0x7c40450222804f082)), (0x87a2106434539a28756289a39148769583456796a71571220014a30, (packedPaletteRows 5 0x78107a045450121053042))] [exclude, share 0x30782682a41399a372659794865a4b55974754a85612180104230 (packedPaletteRows 11 0x5f000f20178803c085d402e9017410ba0154c02e1215082), exclude, exclude, exclude, exclude, exclude, color 0x593608143978428375a5946129a88623a45764697a12510021430, color 0x7025934638928937216a856a53498a547852a9765641160104230, color 0xa92508345968864a1313943a78382694567479a27112510025430, color 0x80527346217472a56a836498a743758a8929a5865631160104230, color 0x40577843173a8629285383945763a952a96965875621140104230, color 0x70428265392a8531a398839a7537659957a968275641140104230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4132 : Classical.choose (branch_form_goal 1 3 [84, 140, 274, 4132]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 274, 4132] treeFor4132 (by decide +kernel)

private def treeFor4162 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x6988237490435327a821367516a987a68549715a546a51220019430, (packedPaletteRows 4 0x6c024d02224087108)) [(0x39827863a0453a2498a16477561935a973417859456691220015830, (packedPaletteRows 4 0x2d0014882224150a0)), (0xa352196a309744968a6287343178958a43786954456871220015630, (packedPaletteRows 4 0x2d0056042b0093108))] [color 0x792210a638a53869743789649581a54697841546a531220012730, exclude, color 0x89221a7803459375836a97641398589347a65546a541220012730, exclude, exclude, exclude, color 0x4282836465381790aa957496a7014560a16935a75713228012340, color 0x3047289365a29365872513187a9687a8279465a45641610104230, exclude, color 0x372a869753186a71583a680392a695397a2064565402115129730, color 0x40891373947a8963275a6a738194583826a795625621410104230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4162 : Classical.choose (branch_form_goal 1 3 [84, 140, 274, 4162]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 274, 4162] treeFor4162 (by decide +kernel)

private def treeFor4226 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x8033174a0a6829453797684a7893551a6846975a546651220291430, (packedPaletteRows 5 0x58408c021c880e410f108)) [(0xa2972841335a3781905a678063874679a595640145648122a062130, (packedPaletteRows 4 0x79022c48222111104)), (0x862239a41435a97830596870617833a951478a01546751225062430, (packedPaletteRows 3 0x35021a8093104))] [exclude, exclude, exclude, color 0x3018593064a2735286a9a897357a9189a61745465741220281430, exclude, exclude, color 0x3029a672a53186a375379859647845997a5864656482110102a30, exclude, color 0x75638426a789375a825938a94649a389504a74566202162104530, color 0xa6716138692307a254a705a843897547809464565431221208630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4226 : Classical.choose (branch_form_goal 1 3 [84, 140, 274, 4226]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 274, 4226] treeFor4226 (by decide +kernel)

private def treeFor4240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x1089382316a06452a854793794a425673a784671a43a52510671320, (packedPaletteRows 8 0x9d00054026481320899024c80a22411108)) [(0x1833702594a1a87263526a9645791a8479683469485452150071320, (packedPaletteRows 5 0x158401c0245080e4407202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4240 : Classical.choose (branch_form_goal 1 3 [84, 140, 274, 4240]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 274, 4240] treeFor4240 (by decide +kernel)

private def treeFor4256 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x64281a915473759a20874576289354760a39869a651281324063170, (packedPaletteRows 6 0x12805124089044480aa2101104)) [(0xa81085437356290367649354a877a91546958a6714a971221208630, (packedPaletteRows 6 0x2b20058408a044500824201204)), (0x861270321a589583a476972349a34576569a844a971a41520062130, (packedPaletteRows 5 0x138408c0835041a8045202))] [exclude, exclude, shareMany (0xb4a078b4365139896384537261a54798165a78465621120207b30, (packedPaletteRows 4 0xbd004e01128087210)) [(0x208876353561ba7742594b86ba3897491b5619429b41720208130, (packedPaletteRows 7 0x16042b00954086a011c82224091202))] [exclude, exclude, exclude, exclude, reject 1, reject 1, reject 1, reject 1, exclude, exclude, exclude, reject 1], exclude, exclude, exclude, exclude, exclude, color 0x687819356924087a54046382a3465750936327464921521103780, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4256 : Classical.choose (branch_form_goal 1 3 [84, 140, 274, 4256]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 274, 4256] treeFor4256 (by decide +kernel)

private def treeFor4288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 16,
    reject 16,
    reject 16,
    color 0x6212843676aa570374a8a389057a3580598764565814221012630,
    color 0x10236437a8486927a692894a73975a179584589a5623160104230,
    color 0x30892436a722a57967a367284595885439175a835641160104320,
    color 0x70432839152a2769a8762695185a989765169a785643140104320,
    color 0x42120657869386934737a5066943779438597834a515221012860,
    color 0x10524a39a9768728966a85439346548692a8475a5632110104230,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    color 0x322a08439543976978535789614169565746a1747618220012a30,
    color 0x92290736843a58931a856574587a183a45947193a416220012360,
    color 0x977a835698a4553271835674a28676241a8415a33912230046170,
    color 0x62534275a487a214789578037a68546350a89342a813621016470,
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4288 : Classical.choose (branch_form_goal 1 3 [84, 140, 274, 4288]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 274, 4288] treeFor4288 (by decide +kernel)

private def treeFor4610 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x62a2043683543897a0a159757839476984497a56465951221012a30 (packedPaletteRows 2 0x1b080d810)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4610 : Classical.choose (branch_form_goal 1 3 [84, 140, 274, 4610]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 274, 4610] treeFor4610 (by decide +kernel)

private def treeFor4612 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x8042379a192773652895683653947a734118522a859564160104230 (packedPaletteRows 1 0x11810)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4612 : Classical.choose (branch_form_goal 1 3 [84, 140, 274, 4612]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 274, 4612] treeFor4612 (by decide +kernel)

private def treeFor4640 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x56830675a7289417833453a549629a358142977a946491260012830 (packedPaletteRows 1 0xb804)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4640 : Classical.choose (branch_form_goal 1 3 [84, 140, 274, 4640]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 274, 4640] treeFor4640 (by decide +kernel)

private def treeFor4672 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x103432597a439a688961265279a48a759765a3a7863562410104320 (packedPaletteRows 1 0x3810)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4672 : Classical.choose (branch_form_goal 1 3 [84, 140, 274, 4672]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 274, 4672] treeFor4672 (by decide +kernel)

private def treeFor4736 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x7049386a1a1358268735942967aa24979a35416875a562180104320 (packedPaletteRows 2 0x1f200f804)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4736 : Classical.choose (branch_form_goal 1 3 [84, 140, 274, 4736]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 274, 4736] treeFor4736 (by decide +kernel)

private def treeFor6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x52260843793a8397653795867814a4189a65749a461a41220012530 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask6148 : Classical.choose (branch_form_goal 1 3 [84, 140, 274, 6148]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 274, 6148] treeFor6148 (by decide +kernel)

private def treeFor6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x87526a210547369a31456289a179587446a93876395a41420082610 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask6208 : Classical.choose (branch_form_goal 1 3 [84, 140, 274, 6208]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 274, 6208] treeFor6208 (by decide +kernel)

private def treeFor6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x8668025473a39710712a4972a85345765931864a952241324068170 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask6272 : Classical.choose (branch_form_goal 1 3 [84, 140, 274, 6272]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 274, 6272] treeFor6272 (by decide +kernel)

private def treeFor6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x3873920975645a83243565a64878a7694519a8928a7a21120041360 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask6656 : Classical.choose (branch_form_goal 1 3 [84, 140, 274, 6656]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 274, 6656] treeFor6656 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H2_R1.H4 := by
  apply (Classical.choose_spec (cover_form_goal 1 3 [84, 140, 274] [2240, 2564, 2624, 2688, 4132, 4162, 4226, 4240, 4256, 4288, 4610, 4612, 4640, 4672, 4736, 6148, 6208, 6272, 6656])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 274, 2240])).mp certifyMask2240 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 274, 2564])).mp certifyMask2564 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 274, 2624])).mp certifyMask2624 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 274, 2688])).mp certifyMask2688 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 274, 4132])).mp certifyMask4132 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 274, 4162])).mp certifyMask4162 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 274, 4226])).mp certifyMask4226 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 274, 4240])).mp certifyMask4240 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 274, 4256])).mp certifyMask4256 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 274, 4288])).mp certifyMask4288 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 274, 4610])).mp certifyMask4610 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 274, 4612])).mp certifyMask4612 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 274, 4640])).mp certifyMask4640 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 274, 4672])).mp certifyMask4672 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 274, 4736])).mp certifyMask4736 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 274, 6148])).mp certifyMask6148 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 274, 6208])).mp certifyMask6208 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 274, 6272])).mp certifyMask6272 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 274, 6656])).mp certifyMask6656 ht
