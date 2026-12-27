import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treeFor2240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x3452409ab859675a7698a9417134856316281a371721820062540, (packedPaletteRows 13 0x174804a2025082e500f108b8505c242e105304898213404ad8096a04)) [(0x3255474801b93a5b695a96488a1b646b36829a1b1712290064250, (packedPaletteRows 10 0x1ea00f30059082c821e280f108788144122a0616c04))] [exclude, reject 1, exclude, exclude, reject 8, reject 8, exclude, exclude, exclude, reject 8, reject 8, reject 8, color 0x5647054a2941289a8b39a8128369817b37465b8123350015420, color 0x37456a84671035896328495a59b87b5329b4796012416107380, exclude, exclude, reject 8, reject 8, exclude, reject 8, reject 1, reject 1, reject 1, reject 1, reject 1, reject 1, reject 1, reject 1, exclude, exclude, reject 1],
    shareMany (0x413306842a774a99758b52934aa96755665129378721130056140, (packedPaletteRows 12 0xbc085d040e4417210b88854420a141709068415c0c1a0250d00)) [(0x4136059bba87432ab452659a489274b56871326b3721130069140, (packedPaletteRows 9 0x11402691034821e28111028821140c21a006c10)), (0x413306246a97458a784859732b98a7256251986ab721130053140, (packedPaletteRows 9 0x981069401c809a140d09098243c10ada012c10))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6173598047b2259b7923b84a86455683172969b421130068140, exclude, color 0x4736820685b96957354829b1a9b756b27386197021130152640, exclude, color 0x6705a912a57b633576a524b91b497a968274349121430302650, color 0x5b2046768594383794a836971456894283915b9112230015270, exclude, color 0xa8296a3074798456593608484a764632185a764172231013290, color 0x3710453a248678696539a748972a5621a963896421130082140, color 0x6941b8079137a35925a9467756945687a615337012230256140, exclude, exclude, exclude, exclude],
    shareMany (0x324ab539056417a6a49976835687916857924a658712240015230, (packedPaletteRows 11 0x5e402ea017300a90454812e2817110b8845c409e1050c04)) [(0x32470534a53b18696a847a935a973168569287458712240015230, (packedPaletteRows 13 0x1744079203c881e408d202b8a03420ae091704248183404ada010c04)), (0x32490537b5a81367a8947936a96871685562479a6712240014530, (packedPaletteRows 13 0x174802a0815022e5013204a8845c282e1217082a8242c10ada010c04))] [reject 1, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x790683125682b546583a741b782456873476595121930403620, exclude, exclude, exclude, color 0x3b247830756a754676985956abb598829641359112230013270, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x35490b68579b5a16985a364bb7a844638267ab311712210038250, (packedPaletteRows 12 0x8c082d0816810540299084c8212408520278a05428220254c10)) [(0x32478759461a0486a0569a8ba584996b5ba257811712217065240, (packedPaletteRows 14 0xf80078103c023c881e4117202b88104242e104d0486821240c118216c04)), (0x3b42577589850697a45639088163a063aa2983671712291063250, (packedPaletteRows 18 0x2f8017500ba405d102e8417410ba045d012a804921048882c422a204909048182404a98208c04))] [reject 1, reject 1, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 1,
    reject 1,
    reject 1,
    shareMany (0x807237125658a37b986b54b3973ba865269946724614410105230, (packedPaletteRows 8 0x8c0255102e8105280291054501e21170a0)) [(0x5230731646a8746898a38b35748597aa49572a594612210105230, (packedPaletteRows 13 0x17a00bc8056012e6017280b9205c882e411720438a01c421a1417048))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 1, reject 1, reject 1, reject 1, reject 1, reject 1, exclude, exclude, exclude, reject 1],
    shareMany (0x9830845236757ba6624a5798b49a836aba96135b5711720103680, (packedPaletteRows 10 0x1320138042a8024c0122817108488154209e0905042)) [(0x527918a95043b687546937484b6397b1a382b715a812250013240, (packedPaletteRows 11 0x36401b008d44099405c901a4113204990144421a2049048))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 1, reject 1, reject 1, reject 1, reject 1, reject 1, exclude, exclude, exclude, reject 1],
    color 0x5782406439a55678974471956aa318431682a9386912270013250,
    color 0xa4516673a01429839588973264a89546798247152873120056130,
    color 0x3846846276593012a9459038717549a0a927a356a512534106280,
    color 0x6843502a738576879a6819541529449619241537a721370042380,
    color 0x3978aa62765706984095387a6a945284053214864512531103270,
    shareMany (0x60732869b4a98545346852b3912a75674569852aa913210107430, (packedPaletteRows 5 0xd8104c022520124407208)) [(0x60b82a439502a6953b635946a148a5b74652945ba9132101b4230, (packedPaletteRows 9 0x17c008d003e011e80912808920448822420f204))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 1, reject 1, reject 1, reject 1, reject 1, reject 1, exclude, exclude, exclude, reject 1],
    color 0x908874562a932a7a61553109674566574792385a4611238309210,
    color 0x786a924557693062514a0386317a404a869483724511725208910,
    shareMany (0xa038458a7564921745b61483493b618a567b13a2b631620208a90, (packedPaletteRows 4 0x9c084d02224111202)) [(0x42708682756b986a43245a81934186a931a74329a951720103750, (packedPaletteRows 10 0x2f40078104c0215082e5017220b9085c822e4097202))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 1, reject 1, reject 1, reject 1, reject 1, reject 1, exclude, exclude, exclude, reject 1],
    color 0x46a93527056a75859832143987782a9931a347658712640014620,
    color 0x536aa3456588267273418042794879a497a263459701123105680,
    color 0x6219073486747899a35529a8414567a853562917a513620012340,
    color 0xa494172856793653724213858a197750368943272301624508610,
    color 0x326a6835057a794464713985596a871849a274168412230013250,
    color 0x68253a14568571324290657a47a8698a1a4723987401624908150,
    color 0x32456a04a5678a936167924883614495a782593a9701720132560,
    color 0x40853a56787499564392058a1938a7a396487321a221126103450,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    color 0x631405897458a23a9784628a9397a46565132a973721130065140,
    color 0x233465a7098415894a576348a69477651582973a8712230016240,
    color 0x2374890458a3556a33576419918a6a6516927a484712270061230,
    color 0x23645879a54908a753576904465780684912387aa712231013250,
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask2240 : Classical.choose (branch_form_goal 1 3 [84, 140, 292, 2240]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 292, 2240] treeFor2240 (by decide +kernel)

private def treeFor2564 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x356968304794567a2b2a828769a942114731459a8712530013560, (packedPaletteRows 8 0x9c805d082a810d22069045c282e0605012)) [(0x374164804ba8526b3a8b695a74b57346326375a85712510021640, (packedPaletteRows 13 0x118407a203d081e808330099084c440620510c098484412260605012)), (0x325149b967805b781761b4a328b847a8aa4925376712539302510, (packedPaletteRows 10 0x2710014402a040490062115102985024242a1049030))] [exclude, exclude, color 0x250947381a478b56a6736a2783468a7b2865446135120102530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3515a7642063b8a7437539824385b08b6451247012674812630, color 0x82a674051351973893573896278652656894747142140026130, exclude, exclude, exclude, exclude, color 0x35250363149b6a628ba9b43b6a939a4b5a92887012450415230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 8,
    shareMany (0xb84943507a3216427683758b646b9a8561a385b27812130025140, (packedPaletteRows 11 0x4e402b08135008a02549012411314098884c40aa1807030)) [(0x6248a7507a7913493683958467b49625618395627312130025140, (packedPaletteRows 13 0x11900aa2015082e811524049105c82222811108a8604c282a0915042)), (0x6a43759077ab34624681325a4b97ab156b3165278b12130025640, (packedPaletteRows 8 0xaa104d022a809540249045c80ae1053048))] [color 0x7390b14a325863787b43b76894987b546289464121260051230, exclude, exclude, exclude, exclude, color 0x3072a40a14893667599265895467568917253a5412130382140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa2690595483758468761a93496121537948a274012730321560, color 0x64480617ab942b857b3468a925b856871ab32a8312130026140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 8,
    color 0x208a5128839469327a3a76a46378953a876796544615410105230,
    color 0x82a6a968053754137845665429789464937254989711320012360,
    reject 8,
    reject 8,
    color 0x40675386934a715982a37387925189a1365487269511420206430,
    color 0x9074634845926835773a6295a4a1794568a612973511230201640,
    color 0x27a36834427015298464318705861a4a958a16799615236053240,
    color 0x2039645354867484a57371a968897a2567861a52a811230203540,
    reject 8,
    reject 8,
    reject 8,
    reject 8,
    color 0x7290136a6483569878a3554179329857265759484812410021630,
    color 0x827054aa9645413979875463978aa826579561823112130026540,
    color 0x72a0653a4794986a194765398a895425661a75323112130025640,
    reject 8,
    reject 8,
    color 0x10385429a489567a765625a9137283a28967a2185634160102430,
    reject 8,
    color 0x7a5396a0274245978a26963928519432183753644811460013720,
    color 0x8a42918156336704858a792367a4a473972954186401625502130,
    color 0x5803a2471a88376524695a7918435646524719a59412730301280,
    color 0x3a20643972878945a68a4498574567156835962aa511230013240,
    reject 8,
    reject 8,
    color 0x84363a0a8458a76a97419748269164256239571a7601230213540,
    reject 8,
    color 0x43a765405233467895816a6279698a58127598149712340012360,
    reject 8,
    color 0x09756482938a4269738846537a486a16523a9571a312130105240,
    reject 8,
    color 0x0259a63a43647198351542837a97368a875982a64712450602130]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask2564 : Classical.choose (branch_form_goal 1 3 [84, 140, 292, 2564]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 292, 2564] treeFor2564 (by decide +kernel)

private def treeFor2576 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    shareMany (0x35a746305494697984683a276a281167521758a6b721230013540, (packedPaletteRows 7 0x2d082a5015220a9023c42120913030)) [(0x309257b14655869457878a3b6a187a6b4b2647358712320302410, (packedPaletteRows 12 0xac02250826601322099044c812640430a018485c20960917042)), (0x325059474636928856ba875193b8516484716a3bb712320014650, (packedPaletteRows 9 0x5420aa0815009e501511078603c282a0609012))] [exclude, exclude, reject 10, reject 10, exclude, exclude, exclude, exclude, reject 10, reject 10, reject 10, reject 10, exclude, exclude, exclude, exclude, color 0x6297ab03795a73151538aab589546789a127bb5312210068730, exclude, exclude, reject 10, reject 10, reject 10, reject 10, reject 10, reject 10, reject 10, exclude, exclude, reject 10],
    shareMany (0x3640548a914726589677394595a7856172b53698b721230013240, (packedPaletteRows 12 0x8a1035041a810922049045430221415090a8410c1206084f012)) [(0x3a9054654645279478ab38797b598168a29738168721230013240, (packedPaletteRows 15 0x55401a8815410aa040d012a8053204b888343016140b09058413412120617012))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5383890a7453a96a472974897248476547825a8121210051630, color 0x802374684b21a9a4b7368a19a77456987b432ba119230308410, exclude, color 0x3ab4b995513a25a874a095872b1698472839b87021342014350, color 0x30452b7324589aa862567b49378b86b9a367867112140403120, exclude, exclude, exclude, color 0x352493a55a1b98141b89ab39a8760842ab89387012524402510, color 0x38940b45386a613bab238ba531164225a84b657021580612430, color 0x32549554b386894a1598ba8b69b6a9638ab2447012340621350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x342b3045875946396a7689a38a651167551976a2a721420012430, (packedPaletteRows 10 0x12805730079205c502e2211108b8814c281e090b012)) [(0x34b98053a1483a7a518795436293526758a479215712410029830, (packedPaletteRows 11 0x25022e6017280b9205c881a4117204b90134421a090f030)), (0x352a8043985b39748766ab5379a311674b1578a29721520012830, (packedPaletteRows 9 0x118404a10350416811720268885c2092060d012))] [exclude, exclude, color 0x50a783a49476359a56269148374967549257a46123120102530, exclude, exclude, color 0x386a354b9425085691a58b5a96269843186a917012431023450, exclude, color 0x347a453647382198860479a26b16856b8721ab7021372016340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x357615389450174a7b67ba8819a663ab2468927021542403510, exclude, exclude, exclude, color 0x34a56437534957929485b75b6886901b2987627021312601340, color 0x32505814856b89baa6942b19a296ba453b9a867021430413520, exclude, exclude, exclude],
    color 0x5843072446a82815399613567479a84a1763795a6a12520017340,
    color 0x542714750834379a856895676829489a6913a624a621310021350,
    color 0x9a620517572a2498368498396a453677498753843811210045260,
    color 0x217406389523a4756659a56784a59389aa8647137481240013250,
    color 0x962a0514a453492871379589364537676a97631a8721210065240,
    color 0x95220817798854632789aa9546357a67513465973a61210041280,
    color 0x48370524945387a616365784518a4a7929a687231a21160035240,
    color 0x9725081769854a3a8476a9534536784361625a843a21210041290,
    color 0x307a6372593512986864768a419a543745648a79481221010a730,
    color 0x802964535625317947a816587474a2a9648a7923a911380306210,
    color 0x359a8142a461482306a7379446375873992568a37601216059240,
    color 0x7265817397224a8a3658a304453676498184563795012150412a0,
    color 0x341a62325a494658059a883096789520756796a56812431013420,
    color 0x5074a138249983725795a6587438a569a1287643a421610601250,
    color 0x3896819473594780a5a69067844567a5412a4639a621312021380,
    color 0x316498062a45893a04807593a3824850a729156a9a21612531640,
    color 0x80a961542365738783a65874368a4149a52741a3a321250406280,
    color 0x376480624a487231925657848a451952a21897535701360316240,
    color 0x4363728037915261269658745a8638792a8795439501540418260,
    color 0x9a2784507688593a232796324848697547943567a611630014520,
    color 0x655321807941437a898237a064473658a8469a25a921719056230,
    color 0x5440973869537621a2a81628796547389a5723849a11620045310,
    color 0x567295407856248a14a62765a1365832a17289349431140037250,
    color 0x28307498a67a594825447536938a673a665239185911250013240,
    color 0x260389a495658727253586746a453a34987241939711180306250,
    color 0x69508147a74a23938749378a47356a358149a3858a21210061270,
    color 0x398a56280982463a169568741437a24a975294134601350715280,
    color 0x83616a5045335689797485279a7498a9aa1746284721310021350,
    color 0x4336589042596a751899678487a4276a12573a81a712230013540,
    color 0x633059786241935a28775a394a568867a9418a765712190026130,
    color 0x53a6905483427a64967614959a4752675781539a8712310021340,
    color 0xa054394676351782385798a65869a862447961233712130024150]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask2576 : Classical.choose (branch_form_goal 1 3 [84, 140, 292, 2576]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 292, 2576] treeFor2576 (by decide +kernel)

private def treeFor2688 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 1,
    reject 1,
    shareMany (0x314b608a4678553a72578a648597376959425a1b6721120042130, (packedPaletteRows 13 0x158403c0855102e600920849025c502e211310298415412260853012)) [(0x32a670674538b9b57b591246846b2567413b49674712310051320, (packedPaletteRows 11 0x5e040a8411408a9805490264415210890454812a404f048))] [exclude, color 0x3867a04243157259598269576856794638597b7112410036420, reject 10, reject 10, exclude, color 0x3497835473066a18527a386a3926851549a86a7012471052430, color 0x3240a564798a43856749a93625a6917a5931257112570062140, color 0x3647855263a87184a3075935a8567a241587617012241064230, reject 10, reject 10, reject 10, reject 10, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 10, reject 10, reject 10, reject 10, reject 10, reject 10, reject 10, exclude, exclude, reject 10],
    color 0x23140781a97a4632965495746387a6556a928a796413210051230,
    color 0x30887a19655234676347954894a3849a7176239aa521520201680,
    color 0x729a8412478349a3a5892870345436703695839a6a11725052140,
    color 0x403a982565274387934568247149735a8217a3698a11620605340,
    color 0x7863a9365240957628403748659a7185890452a94512731103260,
    color 0xa0873598a19352727a5659a354376876491643826341120204150,
    color 0x3a64657851809a6470a3697598547879071324585921132203160,
    color 0x6185270862945379475469a84536789a0a3749129401123236150,
    color 0x82a7239061482a349a836748925437697561879aa961120047130,
    color 0x809353665547a982684a289475a769345714a3264611720201380,
    color 0x804a937654385277a842648359386371927643a59511520201780,
    color 0x27459280a58a4a9486837492453673716862359a9a11520076140,
    color 0x32861530a564a87a3684718a65874937495675239512210041280,
    color 0x70894a5563579282534193a876a98163481763a24a61720201590,
    color 0x7033618a55a897219579523a6845649a767a98148221230603150,
    color 0x62843a856840927a124a578317653379494513627201621305480,
    color 0x3028573965437a29346a9278a1568675a7864a151821140406320,
    color 0x82716a9654328a824590347636579739841783529501521407860,
    color 0x87359560954371a64a21048534561940362713894621826802750,
    color 0x35908a646897125527824837197984a674a53746a112130093520,
    color 0x95078268a3a4519592427894364635768634972aa311320708150,
    color 0x6793847580a962786a42403a69465a3507a893414911128203760,
    color 0x4282619579a8036167452a833a687a93469a73547301521502980,
    color 0x6205136a84a92855639617247a496974a25947188413210703560,
    color 0x85a349657a3789174792086a169a446a868213542301521406570,
    color 0x567839432a058a4952735096453766978186249a9401124267150,
    color 0xa9734342830698297950826346375048657298146711527504130,
    color 0x178953704786a496a274923a68a9481563896a215621130023740,
    color 0x736456804245709319a94758a839186a192538a65712273016240,
    color 0x2350458a649758a673597684471967614683a4219712230013250,
    color 0x53493012586a9a67834a18699784176458296a456712230053210,
    color 0xa03654a742986634925934813417a9678586931a8712250015640]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask2688 : Classical.choose (branch_form_goal 1 3 [84, 140, 292, 2688]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 292, 2688] treeFor2688 (by decide +kernel)

private def treeFor4114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x5973103a8a63295a18819542697a4564a67847936221210047350,
    shareMany (0x30158763957162ba48977642b848b598953468939421160205370, (packedPaletteRows 11 0x57002b2015804aa805d102a8115404a9205c821e280f108)) [(0x356017a195846428393b94327a4b26a8276978a59821510a01540, (packedPaletteRows 6 0x1f20178403c025d021e2809108))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 1, reject 1, reject 1, reject 1, exclude, exclude, exclude, exclude, reject 1],
    share 0x50b9321354869276862784a75375b84627894b284631910105230 (packedPaletteRows 9 0x15c00ac802e012aa015420aa045501264115108),
    color 0x73669a039480417593a97554a7265465328a25780821410162390,
    shareSome 0x58308a72692716982a437539a67465a92b59a6574631810105230 (packedPaletteRows 8 0xbd005e202a8411408ba025ca02e4417208) [color 0x70134a196372458b892b7894389ab65b2465748231710601230, exclude, exclude, exclude, exclude, exclude, exclude, reject 1, exclude, exclude, exclude, exclude],
    color 0x5036349761788263a9789284a5369a581a524657a721140104230,
    color 0xa83574205903317986958489a52746542a76498a07213101a2350,
    color 0x305457896a7571a3293896834549a65864726a349221120106750,
    color 0x2893513765288743369440a8977546a97a546a724601216105230,
    color 0x50a2718332243897379a85a4968475a976594a564661210105230,
    color 0x5094a3736831297a873274a6599a6586257859464621410105230,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    reject 1,
    color 0x634895420a913927a887356a583971936568a7255121140064230,
    color 0x580276296415045a39a85a6894478368947614389a12123302150,
    share 0x09567a54476378ba389683a694461328713ab1349412250201760 (packedPaletteRows 0 0x0),
    color 0x02546267937a365435816894a74a73885704a7599312921182560,
    color 0x47928a0436a524313a283586745697868971349676121200591a0,
    reject 1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4114 : Classical.choose (branch_form_goal 1 3 [84, 140, 292, 4114]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 292, 4114] treeFor4114 (by decide +kernel)

private def treeFor4144 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x2783a873904524517a8456628495a1699164a965723691230013780, (packedPaletteRows 6 0xf400f40488845420920909042)) [(0x4862867a30527529148456a34897569a917a3195467a91230013280, (packedPaletteRows 4 0x4c0245020a404f048)), (0x3987967a305244271984566328981a56a15626847a55a1230013790, (packedPaletteRows 4 0x4c204d021e4089048))] [exclude, exclude, exclude, color 0x7534a98a3572618445692708a8672649126954a38201235013470, color 0x453615643a7872830545661a808a2760897294a3a712314021560, exclude, color 0x23573896047292184567a45991a7551686893572a641230013840, exclude, exclude, color 0x403a3718568772649395a176a9465a9536a921859512420201370, color 0x653734814198576a4652a396219a89805a6472988901234203510, color 0x6513870a2348765a456a67982986135a17894523a901240213560, color 0x853597628331098a465492509a4654a27268194a7601316142350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4144 : Classical.choose (branch_form_goal 1 3 [84, 140, 292, 4144]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 292, 4144] treeFor4144 (by decide +kernel)

private def treeFor4226 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x507429a20938386a57895621436a7687317456a9748a61120142530, (packedPaletteRows 6 0xf080922049044c50262213108)) [(0x36291063a548481523572a27a4563a83977456974a8891120076130, (packedPaletteRows 5 0xd40899204c88264213204)), (0x2310a8703947936548a98356712a4684a17456a9528481120267930, (packedPaletteRows 4 0x5c081d040e8113140))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x63a18946359174887a57325a9698463475649568a521120072130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4226 : Classical.choose (branch_form_goal 1 3 [84, 140, 292, 4226]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 292, 4226] treeFor4226 (by decide +kernel)

private def treeFor4240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x682490538751a8932624691a298175a4546791a68757a3120045630, (packedPaletteRows 3 0x4502228089202)) [(0x70228437094661395a95435839a39a6854678a52746a61120182730, (packedPaletteRows 2 0x1f0809108)), (0x12a0273099684735a1a86784a595938664578742591953120142730, (packedPaletteRows 1 0xd804))] [reject 8, exclude, color 0x91a21245384798a46a9639a7873967456a2761546535120072130, exclude, color 0xa029541a198476532837a876947a3896598276a56513240401230, color 0x62137452938076a845a76579044658a95984a532481a321012370, color 0x23158a70427970468453a9566824a7698a5396285810231613740, color 0x73950829168386797436a1328435164574167a981225120045730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4240 : Classical.choose (branch_form_goal 1 3 [84, 140, 292, 4240]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 292, 4240] treeFor4240 (by decide +kernel)

private def treeFor4256 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x6730837a9564490167452183596a1645845759a18249a123a203760, (packedPaletteRows 5 0x58107a010484024087102)) [(0xa243851369a772094654039a84646571678087295a1951235103240, (packedPaletteRows 3 0x56401b0087202)), (0x82736615293a9a0486454280a765674104a9a987531751325102360, (packedPaletteRows 4 0x3d0046010a8053140))] [exclude, color 0x451325369787804a56763908458560a298412a979712431a03250, color 0x94201a7586467094a5638a7451893a6977a213598521321302640, exclude, exclude, exclude, color 0x504296a87148125369a79864536546a793572891a812130307240, exclude, exclude, color 0x392846735098a76547a09846847a545a0a7318425621321102390, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4256 : Classical.choose (branch_form_goal 1 3 [84, 140, 292, 4256]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 292, 4256] treeFor4256 (by decide +kernel)

private def treeFor4288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x398410257763a398a289894a6537a63564755129847251120047130, (packedPaletteRows 5 0xd8049a044d01124409208)) [(0x3215205a368a89749483673129a874937456a698524491120076530, (packedPaletteRows 3 0x150816440d110)), (0x34a81092373626a528497692853957a86475519784aa81120047130, (packedPaletteRows 3 0x2504128111204))] [reject 8, reject 8, exclude, color 0x8245037278961a9597aa9638219546271a6356746a14430013720, exclude, exclude, color 0x5032496564882a7894aa7296689a374562a785419731120105430, exclude, color 0x20843415976a981376937a824a5789a787968a145613620204130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4288 : Classical.choose (branch_form_goal 1 3 [84, 140, 292, 4288]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 292, 4288] treeFor4288 (by decide +kernel)

private def treeFor4610 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x945406283a62a273595897219748a6a591781637546871340016320 (packedPaletteRows 3 0x1e20270089420)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4610 : Classical.choose (branch_form_goal 1 3 [84, 140, 292, 4610]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 292, 4610] treeFor4610 (by decide +kernel)

private def treeFor4612 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x1356a27197488a2903563a031496878a349a495627a642415051230 (packedPaletteRows 1 0x11840)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4612 : Classical.choose (branch_form_goal 1 3 [84, 140, 292, 4612]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 292, 4612] treeFor4612 (by decide +kernel)

private def treeFor4616 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x32749267463809138a79656a5207845681a958a4971a81324012360 (packedPaletteRows 1 0x5402)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4616 : Classical.choose (branch_form_goal 1 3 [84, 140, 292, 4616]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 292, 4616] treeFor4616 (by decide +kernel)

private def treeFor4624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x8295a273013443a6987486658933896154679124a576a1120052430 (packedPaletteRows 1 0x11804)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4624 : Classical.choose (branch_form_goal 1 3 [84, 140, 292, 4624]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 292, 4624] treeFor4624 (by decide +kernel)

private def treeFor4736 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x70a224399585936a36571328a69a8651684797a8145564120102430 (packedPaletteRows 3 0x3e401f0803810)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask4736 : Classical.choose (branch_form_goal 1 3 [84, 140, 292, 4736]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 292, 4736] treeFor4736 (by decide +kernel)

private def treeFor6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x93260724587349576a61a47541a98a8953653a896128a1320012640 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask6148 : Classical.choose (branch_form_goal 1 3 [84, 140, 292, 6148]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 292, 6148] treeFor6148 (by decide +kernel)

private def treeFor6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask6160 : Classical.choose (branch_form_goal 1 3 [84, 140, 292, 6160]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 292, 6160] treeFor6160 (by decide +kernel)

private def treeFor6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x2775584a63023198a92449863073546796a8619254a8a1125076130 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask6272 : Classical.choose (branch_form_goal 1 3 [84, 140, 292, 6272]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 292, 6272] treeFor6272 (by decide +kernel)

private def treeFor6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x09628957437615a2457685743923a679943a268513aa31180208170 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certifyMask6656 : Classical.choose (branch_form_goal 1 3 [84, 140, 292, 6656]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 292, 6656] treeFor6656 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1.H4 := by
  apply (Classical.choose_spec (cover_form_goal 1 3 [84, 140, 292] [2240, 2564, 2576, 2688, 4114, 4144, 4226, 4240, 4256, 4288, 4610, 4612, 4616, 4624, 4736, 6148, 6160, 6272, 6656])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 292, 2240])).mp certifyMask2240 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 292, 2564])).mp certifyMask2564 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 292, 2576])).mp certifyMask2576 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 292, 2688])).mp certifyMask2688 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 292, 4114])).mp certifyMask4114 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 292, 4144])).mp certifyMask4144 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 292, 4226])).mp certifyMask4226 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 292, 4240])).mp certifyMask4240 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 292, 4256])).mp certifyMask4256 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 292, 4288])).mp certifyMask4288 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 292, 4610])).mp certifyMask4610 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 292, 4612])).mp certifyMask4612 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 292, 4616])).mp certifyMask4616 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 292, 4624])).mp certifyMask4624 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 292, 4736])).mp certifyMask4736 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 292, 6148])).mp certifyMask6148 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 292, 6160])).mp certifyMask6160 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 292, 6272])).mp certifyMask6272 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 292, 6656])).mp certifyMask6656 ht
