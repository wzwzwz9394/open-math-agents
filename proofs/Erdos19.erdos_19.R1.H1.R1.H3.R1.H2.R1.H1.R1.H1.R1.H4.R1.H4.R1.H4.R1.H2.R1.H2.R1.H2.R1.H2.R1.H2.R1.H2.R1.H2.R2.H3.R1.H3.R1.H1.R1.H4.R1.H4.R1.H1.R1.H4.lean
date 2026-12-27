import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treecertify530_2320 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 19,
    reject 19,
    shareMany (0x90b871956b194271a763278b4263a378ab965843a62a110308920, (packedPaletteRows 13 0x78044a045c9022410910878812c3016140b090b82434108a0608c04)) [(0x809931b56243a57a264314854a89b6384a975846ba17220708610, (packedPaletteRows 12 0x2c2036010e601324028a01c421a2087102a8500c0c258816c04)), (0x60a9834a83b472527ab356744b86a7356a812568b521310106240, (packedPaletteRows 15 0x3e0126601324099104c8226408f104a84854208e090304258181409118812c04))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3249a875051a98b7986ba49b76568204a752b671124a7042510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb234459094a9167b3186355764a15747b6969ab58632120012340, (packedPaletteRows 4 0xaa041500a60903024)) [(0x2a17793364253b960824a7479393ab70629b14a2645151a051230, (packedPaletteRows 10 0x228411220889004411e20510a0b8412c12220611024)), (0xa0b54892457364a791b86a57646942b86a796b817b21210102340, (packedPaletteRows 9 0x78403a205ca00e481720438a01c300e084b030))] [exclude, reject 19, exclude, reject 19, exclude, color 0x192a8413245863ab43829b6ba9623607a836964059514051320, exclude, exclude, exclude, exclude, color 0xb92986867367310b517390a186453876729a8a8152529052310, exclude, exclude, reject 19, reject 19, reject 19, reject 19, exclude, color 0xa6983b0a827396136272b587a8b157649578a47013120215630, reject 19, reject 19, reject 19, reject 19, reject 19, reject 19, color 0x57341a2b06a25927ab48075a491b90734ba3764312154501320, exclude, exclude, reject 19],
    shareMany (0x367545a147ba0b92896590678b69706487bba3825712425204310, (packedPaletteRows 11 0x1e800f10078049a083500865009108a8600c28061211048)) [(0x390974a6432a63b17b5a25764b5278a67b3ba6515621410104320, (packedPaletteRows 15 0x1e802300935009a404d082682134088a024d00a24091104788154120a0611024)), (0x390516b845a74ab2b956641aa8139563894ba4954712320203510, (packedPaletteRows 11 0x1e2026820f24078a00c481e18110a0884844209e090f042))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3624a855915a690978160975b5a7376310a8b6a74712328032150, (packedPaletteRows 9 0xd4106a045c821e409710888415c12060853024)) [(0x32a4091b5856749186ba9b65659734638597a64b5712320032410, (packedPaletteRows 16 0xad004610128085402a9805ca02a4815208a902445022180f08288244410860609024)), (0x3424061a51578969a678b8937398a8653a4695435712720032610, (packedPaletteRows 11 0x460112a0094404a0825022a5015090a8410c122e0613024))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x6a08b15684713569798732b79a759a2b358494912a230302510, exclude, color 0x680b5aa97895b23217556749a7642a7698b63b9113230306150, color 0x32a46998453670871467849145896a236912857012371032640, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x576230346849a71853869789a53a5894576927564a12120012730,
    color 0x40895348692a1a93273765687a29583765aa57385621410104320,
    color 0x7165a43803499267a2839665749a764a294577a58431210021360,
    color 0x71235839085498a769a853567446a639742a76954a21210021380,
    color 0x20a5332749a468917836457639a78939154874656915220102430,
    color 0x76a1807935785423a583269a42657a4358931a969621410041320,
    color 0x68a49012536926180784a289345677193562594a5413724073180,
    color 0x6047938583a7a64923715674874a11a9826a56484221250105370,
    color 0x704a287492331a896936286571869a72a95477a25613410104230,
    color 0x4172a4709388329a65638265749845189517a945a5321a0017360,
    color 0x30984a7687a273581a169376454969653484859a5112120204370,
    color 0x3517436269a05a148684801aa73924780a2948736812556207410,
    color 0x4039527628aa6891728325798a6977943a6a96515631410104320,
    color 0x803924842a1671a39196a8567495478a29778534a631260702310,
    color 0x8073467759824593a936a1516745636a514a89316912420208370,
    color 0xa65482347352806419780a9651a637980a434567961122570a810,
    color 0x7038197654317698a532a687426853a5946985735622410104320,
    color 0x7293a0723564a399765a6574189273a65918a4514501240162370,
    color 0x7028434a6139a6893782687a479a28a5376a63975621410104320,
    color 0x4801a2973955a67326384a37898a3799256875642916210401530,
    color 0x27754a6048393415612835567465a828496a17988a31210027350,
    color 0x4907375658a834917253915a47645713864a68329812120206350,
    color 0x840a78949639375a215238565a72835984763571a721410104320,
    color 0x582aa36069873a594453465785941914386327a86412120012350,
    color 0x263973a0354a74892167576469582a546934a5938411210025370,
    color 0x297a3a0381873968567a56749852a652983a36954601210152370,
    color 0x4a036654217589a92783287a795a6897a45a67935631410104320,
    color 0x53249a50526361748a79347695843699a866873a4712170012a50,
    color 0x839436505465287217934798a937476a84562a89571212001a630,
    color 0x6528a2473421960897140a823467559810a7396a9713527053140,
    color 0x43605089a3417922a98175649724a8a241756a48a712350835190,
    color 0x24693354683690aa51487a0393a850685a9425975712821012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify530_2320 : Classical.choose (branch_form_goal 1 3 [84, 140, 530, 2320]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 530, 2320] treecertify530_2320 (by decide +kernel)

private def treecertify530_2368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 19,
    shareMany (0x374582b059b47218a4463587b9a48a5679b687921721110035240, (packedPaletteRows 11 0x1e011e811540499202c8222208d102684134108a0494c10)) [(0x354907bba72a841325658947896a3263748a68791721110036250, (packedPaletteRows 16 0x3c082d402e900b4405a04248822411320468885c302e140d090b8413c12218216c04)), (0x394582a05ab6921b74463578ba7437589b3679a21721110035240, (packedPaletteRows 13 0x13c009a104d0426810d40289802c8222210d10268411409198210c04))] [reject 19, reject 19, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 19,
    reject 19,
    shareMany (0x36540b273948a81a6425a98bb5682469ba5a84651721110053420, (packedPaletteRows 14 0xf02078046a2035041e501324078603c281e120f08298244c108a0611024)) [(0x318429501789b56ba7654b89ab675b65781974564721240062130, (packedPaletteRows 11 0x1e800f0217804aa040d00a2441120828841441261055048)), (0x31842370a7659543a165a987a9683b671589847a4721240062130, (packedPaletteRows 14 0x234007810bc022d082e808340289205c810a210510458503c121a0617024))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x6059727a5823896445364a8517364852a89a36977311270102950,
    color 0x59304627a25337a9453668a77a946280657469858711214102530,
    color 0x809a22a9742358637618613859485799a47626595613410104230,
    color 0x7491aa380419567985468679a163735246a6a5345821280023410,
    color 0x603a82455a68549479381a87355238732976a6939771210102650,
    color 0x678a32455270a835963a467195486320967139674a81215102380,
    color 0x258a4027798936a79a7a6945345676513844a3658611220052170,
    color 0x405922466a46758a31837594a1894189576628757931120302640,
    color 0x324493851960a748637a687539985a3750a94579a612221105430,
    color 0x15446a80273892532978783465a67917156685979523140014230,
    color 0x301857454399a1676a512746a9864a6579449a756812320203510,
    color 0x39504458a3257864673978416297a7203681a873a621619102340,
    color 0x6a33a694127045698575048a274a89780528539758122311039a0,
    color 0xa53724532a876a48743648065162398587a198759401213102760,
    color 0x502a24516834387a64353856a7a968496719784a6771220102430,
    color 0x402a2757914859a435953867a876457a89669a873811220602140,
    color 0x407532779586a83a6212a865689459346a7a95385621410104320,
    color 0x6084246324a87795368967a135a96a23754178435a91210102490,
    color 0x402aa6847296a7382919763aa8943875296968275631410104230,
    color 0xa2492458356608758134083796763893590679a39611224702180,
    color 0xa74824582397a049563714865a523986a78398a56301213102740,
    color 0x89972546372580a74839023756a974a0561a28463511189602470,
    color 0x5903245628746897a63447a515497a72961978138a31230102640,
    color 0x9408627429185a734573a586a3589258937579a63a11260602410,
    color 0x4278074375a269a582254987a962581695363a975613140014320,
    color 0x62092458756a497635158794834977498613586947a12201026a0,
    color 0x870a8324673591935a938a766597a49a268a69825621410104230,
    color 0x23548460568457aa8197761a959a3787a54693413712220016480,
    color 0x83456a80453316792756679379a38564198a74852712220014530,
    color 0x235401382397a96a47654738a569876a98287a964712140061230,
    color 0x03463348571865a7192597a6a7695964a5385a736712420204310,
    color 0x045a783953486753629683a443987257698a64796712110201530]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify530_2368 : Classical.choose (branch_form_goal 1 3 [84, 140, 530, 2368]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 530, 2368] treecertify530_2368 (by decide +kernel)

private def treecertify530_2688 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 19,
    reject 19,
    reject 19,
    shareMany (0x341059524638a689a7a679857a869852674b92675712410041230, (packedPaletteRows 8 0x3c08460112811740279045c40ae1057042)) [(0x36804a514835979b3125b834539b6b62a9894a8b4712640062130, (packedPaletteRows 14 0x2f00954806a100c901e440b208789014442a180f0a0a8480c109e060f024)), (0x3074a192458978265456b389a7b26b56487986b36712130301420, (packedPaletteRows 8 0xbc0255021e601710448812c242a0917024))] [exclude, reject 19, exclude, reject 19, exclude, exclude, exclude, exclude, exclude, exclude, color 0x368309b4560a12ba6963b85a98a5b198578b147212a32053160, exclude, exclude, color 0x3259a556b7b4186649ab7184294678597ab9497012332043510, reject 19, reject 19, reject 19, reject 19, exclude, reject 19, reject 19, reject 19, reject 19, reject 19, reject 19, reject 19, exclude, reject 19, exclude],
    color 0x5023671425a8953486a37365844382664a99a8678411270702150,
    reject 19,
    color 0x407a293652657483941798a716689a372658a4568a13240102530,
    reject 19,
    color 0x51a4062798962a337a849834a575834a245198956421660051230,
    color 0x54262485396a7058931496a7754681a7835a19833801224072160,
    color 0x493538745078926a65254678627a4a60897761458a12331103920,
    color 0x5097362aa763828973637584a3614481596854629112170405230,
    color 0x20879259a673184378414a9375a14698459764655113220602830,
    color 0x294572686368740a53146573a9134953a87718394901221052860,
    color 0x892253a05367184419677182654655967436a789a413420092310,
    color 0x74258630aa4962321a9553868745163587438a659611220048a10,
    color 0x72a929504547a3636565148736481a3876445a388611220072a10,
    color 0x41358760a967582396369a4768453a748157549a9221220034160,
    reject 19,
    reject 19,
    reject 19,
    reject 19,
    color 0x721260a8549a793284589726a8642465837379866413a10051320,
    reject 19,
    reject 19,
    reject 19,
    reject 19,
    reject 19,
    reject 19,
    reject 19,
    color 0x6845356140897a19630931878457a379048758469321225702610,
    color 0x43806739864a915a26875792a1251a86754319677512430043620,
    reject 19,
    color 0x04923543a87656257485697aa7612463a8179a145712390103420,
    color 0x2366a04a47928785963517a28934596578a5a3964712810051620,
    reject 19]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify530_2688 : Classical.choose (branch_form_goal 1 3 [84, 140, 530, 2688]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 530, 2688] treecertify530_2688 (by decide +kernel)

private def treecertify530_2816 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 19,
    reject 19,
    reject 19,
    shareMany (0x31604b98462974b826a58749974b3263b877968b5721310031240, (packedPaletteRows 9 0x11840ac080d0406804d208a8885424220915030)) [(0x340ba752497311846a85b79357948a61859658ba9721230305140, (packedPaletteRows 14 0x2302158044a083500aa4085140b8905c422e208f0a0884834208a090d042)), (0x30674a414573898a568576934982626159756819b721230302140, (packedPaletteRows 7 0x460426440f108788154302a120b082))] [color 0xb2a0334546b19934a93b756675937465458ba75112120062430, reject 19, exclude, reject 19, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 19, reject 19, reject 19, reject 19, color 0x38905467292596775148ba327b46753869b4117021310453620, reject 19, reject 19, reject 19, reject 19, reject 19, reject 19, exclude, exclude, reject 19, exclude],
    color 0x5467230219982a757856635874396a44a36a89368711280043150,
    color 0x76a329543783205176a860499186409857345367a51122a409310,
    color 0xa9252407164a7984736573854a834763658a16896811220032170,
    color 0x20a872491365948a84679875a1359649783543673711220602410,
    color 0xa265957988476034837535a4066143509378a4a97311221062850,
    color 0x20969268a3815744a98556477536987345654376a411220702810,
    color 0x961840a30257319a98a69372347565486a7729580712420564130,
    color 0x2984064583a78876536a37017139237294a54376a611265024810,
    color 0x402873845a536929a267718a9369a582759486a75613410104230,
    color 0x50a9932847435611235a63587486a4294874176aa621250708130,
    color 0x3014a642595876325a798739a6492a698535738a7812170601520,
    color 0x409a36a4221a97372368289a967288376a9359765618410104320,
    color 0x3214374568503a18a996a725a4562076153694a75812884706120,
    color 0x816530546457a6a3524a7681794863728a498431a221210078360,
    color 0x71203450326954895a215368743795a8a9784791a461220863150,
    color 0x8367805161945085249767a49176a9457a8a95474a21332023510,
    color 0x597780a56a3651426846a579634a9381745249188412320037160,
    color 0x1054639467a98875a2983176a9876648729728a15623410104230,
    color 0x82940413258a99358a536784a7394178a327a5316501250427190,
    color 0x74a039a58429356825615368743769a2689734386911240027150,
    color 0x3a584043642173919362658a7476425689595786a721210058340,
    color 0xa208a653a3752189857456729a6547864932467941138209063a0,
    color 0x625490937834675a53684569784a22a6837378499711210021350,
    color 0x397065a06943a515342684376731841597682a76a712120492530,
    color 0x7359445166780193286480753547109685787695a221223034910,
    color 0x6570a2927958498625536784a4856482a91874a1341127006a150,
    color 0x87503a634879592384193a86694322a586771596a641210021530,
    color 0x13407956a6428538593456987a7a569834634987a721210021350,
    color 0x069431725389264a162857645749a654a898a5917321330805120,
    color 0xa3837045665986475325987a514a7768341426939712120012350,
    color 0x7340189645732925843594a6a467886a197265795712850061230,
    color 0x04a534734897282a39a635847639a259867978a56712110501230]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify530_2816 : Classical.choose (branch_form_goal 1 3 [84, 140, 530, 2816]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 530, 2816] treecertify530_2816 (by decide +kernel)

private def treecertify530_3328 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    color 0x2504487365158694a9583697a49423a723a83697a861110703540,
    reject 19,
    color 0x20a43813455924a837624629855a9289783545a97861160601320,
    reject 19,
    color 0x20538264a347968457a97524369347567a19393aa811820602140,
    color 0x2953866416478034a739769515a797539a8384a5a801221052360,
    color 0x29036257684617a89557349a4a732362a9775a29a811880403610,
    color 0x2693566877928751a93470521457a85a496a23164801831023670,
    color 0x301a4478252397a8a395649a37a56347928544989521510701230,
    color 0x246355497358a929723a763a05851467296a62171801431064250,
    color 0x30174592845836a8a5766849139a17259a4a38499a21230602510,
    color 0x25846754163a5801794872a643a7936975aa82979801321032540,
    color 0x3019a563448265a4387598169873164a895a64938221220509410,
    color 0x2354313696a8564a578759037918345867997684a801221042630,
    reject 19,
    reject 19,
    reject 19,
    reject 19,
    color 0x2a67279635892485a31528478394a546739976a43801310451620,
    color 0x265430194583738a751679848a651579346a38967801220462310,
    reject 19,
    reject 19,
    reject 19,
    reject 19,
    reject 19,
    reject 19,
    reject 19,
    color 0x8940313987532646458a36a957a27595a7946a785721160021430,
    reject 19,
    color 0x8349603475a3623571459186761a956794a6a897a712220054310,
    color 0x7140586832947632943692585a87695436745891a721710035420,
    reject 19]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify530_3328 : Classical.choose (branch_form_goal 1 3 [84, 140, 530, 3328]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 530, 3328] treecertify530_3328 (by decide +kernel)

private def treecertify530_4132 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x461720358a92328397696a88a745338a917a5694275561140014230, (packedPaletteRows 7 0x26801a820d4086a013c822a1815082)) [(0x293a907236a8571a854749335149a54183457686a79461220012730, (packedPaletteRows 5 0x13408694054821a180d090)), (0x4218709a4a863735269362565837a3795129a89472a561140014230, (packedPaletteRows 4 0xac402604224811208))] [shareSome 0x106837a1658395973a5a8bab842737b282a5b456b726110201630 (packedPaletteRows 9 0x9a009c8026202702092804904244426210b090) [exclude, exclude, exclude, exclude, exclude, color 0x732694b305189366354157b9869b724576a179b042210127430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude], color 0x4317a09289763576a8a2356854279573896845a95621140014320, exclude, exclude, exclude, color 0xa28317360968431a57a5937498a187942254a4569516210028630, color 0x2a147a460328897325395a54697885169277589a9531140014230, color 0x83497263097621a8935a723986715a6a825628a75641140014230, exclude, exclude, exclude, exclude, color 0x87172403a82936576a92945a676957158264285a5631140014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify530_4132 : Classical.choose (branch_form_goal 1 3 [84, 140, 530, 4132]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 530, 4132] treecertify530_4132 (by decide +kernel)

private def treecertify530_4162 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x805a334927948729562761561a7389376a4285a9682561410104230, (packedPaletteRows 4 0xad0054a02a4407120)) [(0x408a2294783a957632395a6673158753699a6852287561410104230, (packedPaletteRows 3 0x2620130095208)), (0x809a221437369a7582357a86739a14a856948672265561410104230, (packedPaletteRows 2 0x230215204))] [color 0x326a10986a57493785a8237341674357519a44568291220016a30, color 0x4083162a495a71654698963172a753853479a9768512820203410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify530_4162 : Classical.choose (branch_form_goal 1 3 [84, 140, 530, 4162]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 530, 4162] treecertify530_4162 (by decide +kernel)

private def treecertify530_4226 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x20769312565483a74948a97a56783538a6749085465981221102430, (packedPaletteRows 6 0x2b02014400a081cc01a440d204)) [(0x2a993312543707684a47a96865793586a37a0485465681221102430, (packedPaletteRows 4 0xaa080490264113204)), (0x931460467a988521932a385537a616593a728519456a71240024830, (packedPaletteRows 2 0x230813810))] [color 0x2614548a9388623703591a73a958a713989724659a01241024630, color 0x50943a3916784725a7284938a74545697802a589a612631103240, color 0x206935247a578961353a78a8616789a4157864658431220102530, color 0x3086295063a57182923585a379469a37a956847a9112110786230, color 0x456798a4536198712a398a7906a82739715684566202142014530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify530_4226 : Classical.choose (branch_form_goal 1 3 [84, 140, 530, 4226]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 530, 4226] treecertify530_4226 (by decide +kernel)

private def treecertify530_4240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x9428408393a56a172837256586916a757153a8a9473562140014320, (packedPaletteRows 4 0x9c203e011a4811208)) [(0x592a708653a91972348432665477169a41387938a76642150015320, (packedPaletteRows 4 0xad004d00aa4409204))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify530_4240 : Classical.choose (branch_form_goal 1 3 [84, 140, 530, 4240]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 530, 4240] treecertify530_4240 (by decide +kernel)

private def treecertify530_4256 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x972210a1386956389aa54a5823634657475a6869851841720072130, (packedPaletteRows 3 0x4e04270089204)) [(0x4679153a25432a18902a872308535746089576a8175891624067130, (packedPaletteRows 3 0x3700134013208)), (0x2750a680368451a927364896a3234756439815917a3a41520298160, (packedPaletteRows 3 0x3f001e820f404))] [color 0x3065142075862749a97575189448975894236a489812610361250, color 0x1a36474986292873a28589567459381615747a957523140016230, color 0x78142946a29185736987947a8265a56a381a35796523140014320, color 0x28136a38357a54096947768a6a541480916976427451123208950, exclude, exclude, exclude, color 0x541829673567948a98a28376835a1960317675427a01125203980, color 0x872141358453026a466903783879a0643a7a98472751221609450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify530_4256 : Classical.choose (branch_form_goal 1 3 [84, 140, 530, 4256]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 530, 4256] treecertify530_4256 (by decide +kernel)

private def treecertify530_4288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x421630852a685897837a292a476a7591179a357465a563140014320, (packedPaletteRows 5 0x9a009c0815021a410d204)) [(0x163240a4928797a8723694597a8a58368716259a562563140014230, (packedPaletteRows 2 0x23008d410)), (0x432750863a791a6989a23938467a18531952a664785562140014230, (packedPaletteRows 3 0x26801e410f204))] [color 0x358a7634913a698625979470838a1522596784657110241024630, color 0x1673484a3262a86952388a9576a39716157489a77525140014230, color 0x713429468a9128585732549a7665a6a8371a78599523140014320, color 0x41896a542781279a623554676958a57a361837957923140014320, exclude, exclude, exclude, reject 19, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify530_4288 : Classical.choose (branch_form_goal 1 3 [84, 140, 530, 4288]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 530, 4288] treecertify530_4288 (by decide +kernel)

private def treecertify530_4354 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x7215643a08533287696a497859743978544a6985465a91210021630, (packedPaletteRows 5 0x78407c0215080a8105404)) [(0x6288a93403579213784a1897196a5369545476a2465a51210026830, (packedPaletteRows 3 0x3e040a810b204)), (0x521a96370853326489795a483a976986476a7852465471210021530, (packedPaletteRows 4 0x2a0454a02a4815208))] [exclude, exclude, reject 19, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify530_4354 : Classical.choose (branch_form_goal 1 3 [84, 140, 530, 4354]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 530, 4354] treecertify530_4354 (by decide +kernel)

private def treecertify530_4356 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x9524a3480763183279a8952847a533a69561577968a652140014230, (packedPaletteRows 3 0xe1027020b402)) [(0x14769364082352389a3825994a756857a16157a9867752140014230, (packedPaletteRows 3 0x25009a480d208)), (0x1544937807966a3295a236898a43538751615786a27752140014230, (packedPaletteRows 2 0x168055220))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify530_4356 : Classical.choose (branch_form_goal 1 3 [84, 140, 530, 4356]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 530, 4356] treecertify530_4356 (by decide +kernel)

private def treecertify530_4360 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0xa27583a2041362349789a464957824657169853869a961120051340, (packedPaletteRows 6 0x174015880ac0856010a804f204)) [(0x5a62172303898917467389a429a714653a548697643641520052310, (packedPaletteRows 3 0x46102a8815402))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify530_4360 : Classical.choose (branch_form_goal 1 3 [84, 140, 530, 4360]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 530, 4360] treecertify530_4360 (by decide +kernel)

private def treecertify530_4368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x703a2846496321873a32975a528978268495a66a985561410104320, (packedPaletteRows 4 0x7c403e012a4415208)) [(0x40aa238629437139568652a87599274a6598a335978561410104320, (packedPaletteRows 2 0x1f0809804))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify530_4368 : Classical.choose (branch_form_goal 1 3 [84, 140, 530, 4368]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 530, 4368] treecertify530_4368 (by decide +kernel)

private def treecertify530_4384 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x7862135702786a4391354a9285749a275819a63a495951630062170, (packedPaletteRows 5 0x114408a044500924105204)) [(0x768a359802565417633549642878a24929743632a98411110072350, (packedPaletteRows 6 0x2b400d4086a0154a02a4815204))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify530_4384 : Classical.choose (branch_form_goal 1 3 [84, 140, 530, 4384]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 530, 4384] treecertify530_4384 (by decide +kernel)

private def treecertify530_4416 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x13887916a56224377258393a5046743924597649285560118041230, (packedPaletteRows 3 0x56202a5011208)) [(0x20837a45437252a6639289158a78a637a4987576958561410104230, (packedPaletteRows 2 0x270205804))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify530_4416 : Classical.choose (branch_form_goal 1 3 [84, 140, 530, 4416]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 530, 4416] treecertify530_4416 (by decide +kernel)

private def treecertify530_4736 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x40573165847a38298237a12a956679a5938645a9831562410104320 (packedPaletteRows 1 0x13804)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify530_4736 : Classical.choose (branch_form_goal 1 3 [84, 140, 530, 4736]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 530, 4736] treecertify530_4736 (by decide +kernel)

private def treecertify530_4864 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x4095a73259783a16823971786a56a85293468aa6389562410104320 (packedPaletteRows 2 0x131003810)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify530_4864 : Classical.choose (branch_form_goal 1 3 [84, 140, 530, 4864]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 530, 4864] treecertify530_4864 (by decide +kernel)

private def treecertify530_5376 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x718437093238a92627695956873653a1129568a2587564140014230 (packedPaletteRows 1 0xf804)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify530_5376 : Classical.choose (branch_form_goal 1 3 [84, 140, 530, 5376]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 530, 5376] treecertify530_5376 (by decide +kernel)

private def treecertify530_6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x933a08426479a61438768532587a98a695576442a59591120012430 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify530_6148 : Classical.choose (branch_form_goal 1 3 [84, 140, 530, 6148]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 530, 6148] treecertify530_6148 (by decide +kernel)

private def treecertify530_6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x037a5964482998a6346156273a88a27524538798234a51510102460 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify530_6208 : Classical.choose (branch_form_goal 1 3 [84, 140, 530, 6208]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 530, 6208] treecertify530_6208 (by decide +kernel)

private def treecertify530_6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x0246283198598347679a495673834756731a658a951a71220502140 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify530_6272 : Classical.choose (branch_form_goal 1 3 [84, 140, 530, 6272]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 530, 6272] treecertify530_6272 (by decide +kernel)

private def treecertify530_6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x62a55304367319255a798278493392a89674828462a481110076530 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify530_6400 : Classical.choose (branch_form_goal 1 3 [84, 140, 530, 6400]) :=
  from_hybrid_multiple_tree 1 3 [84, 140, 530, 6400] treecertify530_6400 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1.H4 := by
  apply (Classical.choose_spec (cover_form_goal 1 3 [84, 140, 530] [2320, 2368, 2688, 2816, 3328, 4132, 4162, 4226, 4240, 4256, 4288, 4354, 4356, 4360, 4368, 4384, 4416, 4736, 4864, 5376, 6148, 6208, 6272, 6400])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 530, 2320])).mp certify530_2320 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 530, 2368])).mp certify530_2368 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 530, 2688])).mp certify530_2688 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 530, 2816])).mp certify530_2816 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 530, 3328])).mp certify530_3328 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 530, 4132])).mp certify530_4132 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 530, 4162])).mp certify530_4162 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 530, 4226])).mp certify530_4226 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 530, 4240])).mp certify530_4240 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 530, 4256])).mp certify530_4256 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 530, 4288])).mp certify530_4288 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 530, 4354])).mp certify530_4354 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 530, 4356])).mp certify530_4356 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 530, 4360])).mp certify530_4360 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 530, 4368])).mp certify530_4368 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 530, 4384])).mp certify530_4384 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 530, 4416])).mp certify530_4416 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 530, 4736])).mp certify530_4736 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 530, 4864])).mp certify530_4864 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 530, 5376])).mp certify530_5376 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 530, 6148])).mp certify530_6148 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 530, 6208])).mp certify530_6208 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 530, 6272])).mp certify530_6272 ht
  · exact (Classical.choose_spec (branch_form_goal 1 3 [84, 140, 530, 6400])).mp certify530_6400 ht
