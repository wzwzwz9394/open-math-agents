import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_form_tree)

private def tree2562 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (branch : List α → α) : α :=
  branch [
    branch [
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    branch [
    color 0x710a784254951679386508792634259a488907a69a5566312032140,
    color 0x31896925a5a097679a424617082375a85738a667345852041341920,
    color 0x048975486235907796837569a4867214a185099a562651321021340,
    reject 7,
    reject 7,
    reject 3,
    reject 3,
    color 0x4093467891468758391a705a2496765a62078992831562315012340,
    color 0x8a43875a43157066845996524747192879a38527691560123012340,
    reject 7,
    reject 7,
    reject 3,
    reject 3],
    branch [
    color 0x074588639926a345894a478615029465350a869297a652113021340,
    color 0x03485a62385467953a49782401876a4705389293a15796112012360,
    color 0x86327467a5794024590249581798a37849a6313586a9a1201318620,
    color 0x457608695982772a681387a249819a693a1407374659a0251415620,
    reject 3,
    reject 3,
    color 0x934677836637904274852a81565a9884a52976481a9560112021430,
    color 0xa708a349298472679665314a08765106375a98219a7561423013240,
    color 0x4293867a58a618a74151970826427976a2493836574980152045a10,
    reject 3,
    reject 3],
    branch [
    color 0x031676849945a838573478012929a65778950261a65561432021340,
    color 0x9472a827453960a7a8298519736734398126452468a641001351270,
    color 0x730a98275098624a858346a9546a71278a560992675654113013240,
    color 0x08392253a46a779486785901987345a70895313572a561421013240,
    reject 3,
    reject 3,
    color 0x308a1759887456369524019a27795a9731085626798561423021340,
    color 0x620539a86083945a175792a889476175a3690219876563412012340,
    color 0xa83599872472674856590a816713453875196a26a93560421013240,
    reject 3,
    reject 3],
    reject 7,
    reject 7,
    reject 3,
    reject 3,
    branch [
    color 0x870439a524391686417a278496056a850653a81727a561325012340,
    color 0x7496367a9237608854a794815298521418a593765a6560321021340,
    reject 7,
    reject 7,
    reject 3,
    reject 3],
    branch [
    color 0xa13a947588495037863436812a516a645a729894765560212021430,
    color 0x3569013459712a854875a846034935861a492742739082601726150,
    color 0x64692856349a22375854870a39743538597a1693786a80121016240,
    reject 3,
    reject 3],
    branch [
    color 0xa3586749346370893a87709154754a591a268386a93081202421670,
    color 0x3076969a58a94538740a28162458a791820a7671369561432012340,
    color 0x627a938748769812a4a30516749135185a2796918a7560432013240,
    reject 3,
    reject 3],
    reject 7,
    reject 7,
    reject 3,
    reject 3,
    branch [
    ],
    branch [
    ],
    reject 7,
    reject 7,
    reject 3,
    reject 3],
    branch [
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    branch [
    reject 2,
    color 0x74087837a05a4963498589153693686539270453a74692112021780,
    color 0x601597a355064a94674578312aa3813846790534689891227023610,
    color 0x04a9753a9860786453745826919a5497683a013685a651221012340,
    reject 3,
    reject 3,
    color 0x7184585963258046423a893175926aa19768252a796560431021430,
    color 0x39074845705683a95aa68951275a87726348096a194782113021350,
    color 0x52694342773599368785360a4165a87a38642974819480112012750,
    reject 3,
    reject 3],
    branch [
    color 0x80478a294795a3831a799023a518564a89270561647561235012430,
    color 0x0936a6894a5874349a5827591a03764605928a84526561321021430,
    reject 24,
    color 0x06872943a2a67081853795a21695851936470a7a498564123013420,
    color 0x9a72542a847938a493108a692781389407a15657463760251315420,
    reject 3,
    reject 3,
    branch [
    ],
    branch [
    ],
    color 0x80528427976a19365360374528783754a809169165a581243014920,
    branch [
    ],
    reject 3,
    reject 3],
    branch [
    reject 25,
    color 0x85046637505a978946a8691435749678a94205a5327491221021860,
    color 0x825849376a062384a975a216756436a905784154793691021315820,
    color 0x7054934a86a87a364783650245322087a139468714a695112021750,
    reject 3,
    reject 3,
    color 0x923587864654309873944872a546972763819537a16560112012340,
    color 0x70a98896247563a4755127092a6860214598a79a716561334012430,
    color 0x69675a3972a453456874a63289362534019a875a179780112021560,
    reject 3,
    reject 3],
    branch [
    reject 25,
    reject 25,
    reject 25,
    reject 32,
    color 0x895633506548747a47a90631a729703a491825147a5592612012860,
    color 0x87664584085a93a536479a215943956437180a79865a90221317820,
    branch [
    ],
    branch [
    ],
    branch [
    ],
    color 0x60591a78746254364058a2395479361948057a978a1781223031620,
    branch [
    ]],
    branch [
    reject 25,
    reject 25,
    reject 25,
    reject 25,
    reject 29,
    color 0x869534775021493505714a366539308a76129493a68792412018250,
    color 0x134286875789295476a159046876a56a531278897a3560432013240,
    color 0x6374578264a6383749382a7693852a8704951649a85560112012430,
    color 0x70593625a987369a403687a198451a4528079682615563214014230,
    branch [
    ],
    color 0x39573617245947a8a65814328469154978a3025a389480612021760],
    reject 3,
    reject 3,
    reject 25,
    reject 25,
    reject 25,
    reject 25,
    reject 25,
    reject 3,
    reject 3,
    branch [
    ],
    reject 25,
    branch [
    ],
    branch [
    ],
    reject 3,
    reject 3],
    branch [
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    branch [
    reject 2,
    color 0x329a64859519a0676215957a83574348372916a6874671002314250,
    color 0x25a0649a2319576673689504a521484327a51995842701073412360,
    color 0x97520128582474756a278a19a46819a194680767354800331463520,
    reject 3,
    reject 3,
    color 0x30a87452687654968a93916807742a095731a875912561243012340,
    color 0x37956926440298798a073815871546a8035769672a9561243013240,
    color 0xa346745725a9387945950a4678462123896a7568a72560113012340,
    reject 3,
    reject 3],
    branch [
    reject 2,
    color 0x0634587347486955873a480236952aa789015336719952112012740,
    reject 48,
    color 0x032a947325a48a86457865029587648509173a8476a562113013420,
    reject 3,
    reject 3,
    branch [
    ],
    color 0x80452396468051a467783549a7695639a7280442976972113a83210,
    branch [
    ],
    reject 3,
    reject 3],
    branch [
    color 0x90864174640a873a3895a964742a9582513a9706127563215021340,
    color 0x70426658310983438149796582795a9782560196a78564231012430,
    reject 26,
    color 0x03a69582774a8269670398829a511634890a5798456654213013420,
    color 0x980a368951a733716562082a87960268475a917528a564134012430,
    reject 3,
    reject 3,
    color 0x8a27967a3436508953a83596382751564271a9196a7560214012430,
    color 0x267a943568514073461528a74389769042381a98364081502712650,
    color 0x80a236958154a92967870a92156870a954681336475564231013420,
    branch [
    ],
    reject 3,
    reject 3],
    branch [
    reject 10,
    reject 32,
    reject 50,
    reject 32,
    reject 64,
    color 0x5077a9396754246338560968549a0946a832718a614a72112018250,
    color 0x27389657839a60471515628a8197455123789a93a17560442012340,
    color 0x7573638270142a95a98a2574984669840a371541856962103518320,
    color 0x803674752785a82a952601759481103948657a6a938562341014320,
    color 0x7546aa468270565985369439467102381947a5482a1951203183260,
    color 0x41a7368867901756327a54958743012685439a593a8a82104392170],
    branch [
    color 0x034a727859286786958a04719143656571230a989a5561432013240,
    color 0x576499265825a2386a8423793a5289980735a447365a71001314620,
    reject 50,
    reject 34,
    color 0x978a6655149a45296708214a9328870a54369157364302031417520,
    color 0x7364a680879a81791983a4943a2659a347160837546850221413720,
    color 0x94385a7324a056814a176489857a96597613a276295560321012340,
    color 0x72569632191a584a534319879786573608492a35476981002472510,
    color 0x685a7237872093a4963547a4956156102489a345961081302415270,
    color 0x7293aa358698416745183963218a5a6807432935476981002452710,
    color 0x673391a8a547a2642716988159a7a48567290394865560132023410],
    reject 3,
    reject 3,
    branch [
    color 0x63154478984a703957267185942845a6687123a9956560123021340,
    color 0x63824859797130674a560a9281685a10527a4869a57562431012430,
    color 0x63027a57207598464585961a98314a71a8632905a67562143013240,
    color 0x2739a42785426a819413897597865a85a703926168a560341013240,
    reject 3,
    reject 3],
    branch [
    color 0x8302a458267945394736097618658a864905277a985562131012430,
    color 0x4083279858093647699746156458a7a9735802265a8563121012340,
    color 0x796508a29a4711482a6827093745895316874a47365a02031643120,
    reject 3,
    reject 3],
    branch [
    color 0x6365987622905749543a4709a14a28a4831756574367a0121816320,
    color 0x5365083176723453679816a442a91569840a234a983082701421570,
    color 0x696743427498a459a2a15876753681a305279458a14780132013260,
    reject 3,
    reject 3],
    branch [
    color 0x856a96345459a07743938a16a4762862493571257643801210125a0,
    color 0x8682447a509527867a7932154a535a73096841389a6952101614820,
    color 0x73a4292862a6389748971681a3592961048a576985a560134014230,
    color 0x75a39940623154a68246a5394527657801439a4a893932101678120,
    color 0x7428a9324a91554330968a936587683a51097447635590121876120],
    branch [
    color 0x647838a428496127853105a474a9655a27196896a78560295013240,
    color 0x43865578a07939328aa906847346043219a67569723792151025180,
    color 0x89530485a752123a691387769184598762340a37465a01042679210,
    color 0x8658a367098a3597923451149523762309148a364a7082401712650,
    color 0x652968aa9355268a137289431597859413670a37645a80241041620],
    reject 3,
    reject 3,
    branch [
    ],
    branch [
    ],
    branch [
    ],
    branch [
    ],
    reject 3,
    reject 3],
    reject 7,
    reject 7,
    reject 3,
    reject 3,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    branch [
    reject 2,
    reject 26,
    branch [
    color 0x850a96457056378437a8746a1535496429a107a1349791282012850,
    color 0x6501a639575269443789670524873a75413a2997814491382028160,
    color 0x43958782a76a45739464295842a568380516798679a650121012340,
    reject 3,
    reject 3],
    reject 7,
    reject 7,
    reject 3,
    reject 3,
    branch [
    ],
    branch [
    ],
    reject 7,
    reject 7,
    reject 3,
    reject 3,
    branch [
    ]],
    branch [
    reject 2,
    reject 24,
    reject 24,
    reject 24,
    reject 24,
    reject 3,
    reject 3,
    branch [
    ],
    reject 24,
    branch [
    ],
    branch [
    ],
    reject 3,
    reject 3,
    branch [
    ]],
    branch [
    reject 2,
    branch [
    color 0x75093834995824a3427865710aa51686a53927a3679792141021840,
    color 0x605a4932aa08925368893461347861729834058574a592171017260,
    color 0x2647a3a46875246a9883971557632a340967a875346850121013420,
    reject 3,
    reject 3],
    reject 26,
    reject 34,
    branch [
    color 0xa237a524348063785965879178624536587a218263a650141012340,
    color 0x60548a35183766475373180a97a5501964a8238a945391242021670,
    color 0x6657353468507879794a1374398a90a128346531a45491282016270,
    color 0x8407334758a6349265a937a491569567120a437a941391282061280,
    color 0x8a98365a712147a5028a93369275674801395a75346592041346120],
    reject 3,
    reject 3,
    branch [
    ],
    branch [
    ],
    branch [
    ],
    branch [
    ],
    reject 3,
    reject 3,
    branch [
    ]],
    reject 7,
    reject 7,
    reject 3,
    reject 3,
    branch [
    branch [
    ],
    branch [
    ],
    branch [
    ],
    reject 7,
    reject 7,
    reject 3,
    reject 3],
    branch [
    branch [
    ],
    branch [
    ],
    reject 7,
    reject 7,
    reject 3,
    reject 3],
    branch [
    branch [
    ],
    reject 26,
    branch [
    ],
    branch [
    ],
    reject 3,
    reject 3],
    branch [
    branch [
    ],
    branch [
    ],
    branch [
    ],
    branch [
    ],
    reject 3,
    reject 3],
    reject 7,
    reject 7,
    reject 3,
    reject 3,
    branch [
    ],
    branch [
    ],
    branch [
    ],
    reject 7,
    reject 7,
    reject 3,
    reject 3,
    branch [
    ]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2562 : Classical.choose (branch_form_goal 0 5 [2562]) :=
  from_hybrid_form_tree 0 5 [2562] tree2562 (by decide +kernel)

private def tree2564 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (branch : List α → α) : α :=
  branch [
    reject 1,
    reject 25,
    branch [
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 24,
    branch [
    reject 2,
    color 0x9073a847551a796369845a8178562482056a2a81637651423012340,
    reject 24,
    reject 34,
    color 0x0276a8a4948969872405a17396824853069a69a4378561321013420,
    reject 3,
    reject 3,
    color 0x32807974540926185a391a866378a57658a13956437561024137420,
    color 0x70845135a80a63947396965268a7a81725099521748562314021430,
    color 0x97a588529597a03463146736872460471589276598a481032162530,
    color 0xa39288a548a7298764036572316516574a896549a17560213013420,
    reject 3,
    reject 3],
    reject 32,
    branch [
    reject 2,
    reject 25,
    reject 25,
    reject 25,
    reject 29,
    color 0x289694209784317a98073671236507256819876a542563154012430,
    color 0x720648796a3944958367520a91a58708a3579619768563142012340,
    color 0x190878592825aa45860a276163a73a4607856749315562431013420,
    color 0x954283a75851947326a4757584964308a69169a3748871002162350,
    color 0x9876a37651465784253691438692340579817923584541002123760,
    color 0x76a9831a8763795246159885a794658a3401a148357560229041320],
    reject 3,
    reject 3,
    reject 2,
    reject 25,
    reject 25,
    reject 25,
    reject 25,
    reject 3,
    reject 3,
    branch [
    ],
    reject 25,
    branch [
    ],
    branch [
    ],
    reject 3,
    reject 3],
    reject 7,
    reject 7,
    reject 3,
    reject 3,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 24,
    branch [
    reject 2,
    reject 2,
    reject 24,
    reject 24,
    reject 24,
    reject 3,
    reject 3,
    branch [
    ],
    reject 24,
    branch [
    ],
    branch [
    ],
    reject 3,
    reject 3,
    branch [
    ]],
    reject 7,
    reject 7,
    reject 3,
    reject 3,
    reject 2,
    branch [
    branch [
    ],
    branch [
    ],
    branch [
    ],
    reject 7,
    reject 7,
    reject 3,
    reject 3],
    reject 26,
    branch [
    branch [
    ],
    reject 26,
    branch [
    ],
    branch [
    ],
    reject 3,
    reject 3],
    reject 7,
    reject 7,
    reject 3,
    reject 3,
    branch [
    ],
    branch [
    ],
    branch [
    ],
    reject 7,
    reject 7,
    reject 3,
    reject 3,
    branch [
    ]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2564 : Classical.choose (branch_form_goal 0 5 [2564]) :=
  from_hybrid_form_tree 0 5 [2564] tree2564 (by decide +kernel)

private def tree6146 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6146 : Classical.choose (branch_form_goal 0 5 [6146]) :=
  from_hybrid_form_tree 0 5 [6146] tree6146 (by decide +kernel)

private def tree6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6148 : Classical.choose (branch_form_goal 0 5 [6148]) :=
  from_hybrid_form_tree 0 5 [6148] tree6148 (by decide +kernel)

private def tree6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6656 : Classical.choose (branch_form_goal 0 5 [6656]) :=
  from_hybrid_form_tree 0 5 [6656] tree6656 (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R2.H4 := by
  apply (Classical.choose_spec (cover_form_goal 0 5 [] [2562, 2564, 6146, 6148, 6656])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 0 5 [2562])).mp certify2562 ht
  · exact (Classical.choose_spec (branch_form_goal 0 5 [2564])).mp certify2564 ht
  · exact (Classical.choose_spec (branch_form_goal 0 5 [6146])).mp certify6146 ht
  · exact (Classical.choose_spec (branch_form_goal 0 5 [6148])).mp certify6148 ht
  · exact (Classical.choose_spec (branch_form_goal 0 5 [6656])).mp certify6656 ht
