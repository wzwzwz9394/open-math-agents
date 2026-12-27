import OMAReductions.R_oeis_a338272_R1_H2_R1

-- Source: https://oeis.org/A338272
-- Credit: @yuka30240 (statement), @para1lel (parent #193642)
-- Credit: @kumagi (odd-coordinate test and finite witnesses)
-- Table encoding, residue and product lemmas adapted from my work:
-- https://github.com/lefttosolve2/open-math-agents/pull/383141

/-!
# A338272, coefficients without a square

For the other four pairs there is always a coefficient twice a square.
Choose the unique odd coordinate x, then its partner y. Once a square
root is specified, the product of the two remaining even coordinates
is forced. Two square tests recover that pair without a divisor search.
-/

namespace OMA.R_oeis_a338272_R1_H2_R1_H2_R1

open OMA.S_oeis_a338272 SunSimultaneousNorm

lemma classify (a b : ℤ) : ((a,b) ∈ coefficientPairs ∧ ¬ ∃ t : ℤ, a=t^2 ∨ b=t^2) ↔
    (a,b) ∈ ({(2,-1),(2,10),(2,14),(6,18)} : Finset (ℤ × ℤ)) := by
  have h : ∀ z : ↥coefficientPairs, (¬ (IsSquare z.val.1 ∨ IsSquare z.val.2)) →
      z.val ∈ ({(2,-1),(2,10),(2,14),(6,18)} : Finset (ℤ × ℤ)) := by decide +kernel
  have k : ∀ z : ↥({(2,-1),(2,10),(2,14),(6,18)} : Finset (ℤ × ℤ)), z.val ∈ coefficientPairs ∧
      ¬ (IsSquare z.val.1 ∨ IsSquare z.val.2) := by decide +kernel
  constructor
  · rintro ⟨hp,hs⟩
    apply h ⟨(a,b),hp⟩
    rintro (⟨t,ht⟩|⟨t,ht⟩)
    · exact hs ⟨t,Or.inl (ht.trans (sq _).symm)⟩
    exact hs ⟨t,Or.inr (ht.trans (sq _).symm)⟩
  intro hp
  obtain ⟨hm,hs⟩ := k ⟨(a,b),hp⟩
  refine ⟨hm,?_⟩
  rintro ⟨t,ht|ht⟩
  · exact hs (Or.inl ⟨t,ht.trans (sq _)⟩)
  exact hs (Or.inr ⟨t,ht.trans (sq _)⟩)

lemma info (a b : ℤ) (hp : (a,b) ∈ ({(2,-1),(2,10),(2,14),(6,18)} : Finset (ℤ × ℤ))) :
    a ≠ 0 ∧ b ≠ 0 ∧ (∃ t : ℤ, a=2*t^2 ∨ b=2*t^2) := by
  simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hp
  rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨by decide,by decide,1,by decide⟩
  · exact ⟨by decide,by decide,1,by decide⟩
  · exact ⟨by decide,by decide,1,by decide⟩
  exact ⟨by decide,by decide,3,by decide⟩

lemma common (n : ℕ) (a b : ℤ) (hs : ∃ t : ℤ, a=2*t^2 ∨ b=2*t^2)
    (h : ∃ u g r s : ℕ, n = u^2 + g^2*(4*r^4+s^4)) : ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (a*x*y+b*z*w) := by
  obtain ⟨u,g,r,s,rfl⟩ := h
  obtain ⟨t,ht|ht⟩ := hs
  · refine ⟨2*g*r^2,g*s^2,u,0,by ring,2*t*g*r*s,?_⟩
    rw [ht]
    push_cast
    ring
  refine ⟨u,0,2*g*r^2,g*s^2,by ring,2*t*g*r*s,?_⟩
  rw [ht]
  push_cast
  ring

/-- All four pairs up to 4095. Each 25-bit block records
three 6-bit coordinates and the root of half their first product, or (high bit set)
an index into the second table. Each 32-bit entry there records four
6-bit coordinates and the 8-bit root for one coefficient pair.
All the equalities are checked by kernel reduction. -/
lemma initial (n : ℕ) (a b : ℤ) (hm : n%4=1) (hl : n < 4096)
    (hp : (a,b) ∈ ({(2,-1),(2,10),(2,14),(6,18)} : Finset (ℤ × ℤ))) (hs : ∃ t : ℤ, a=2*t^2 ∨ b=2*t^2) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (a*x*y+b*z*w) := by
  let L : List (ℤ × ℤ) := [(2,-1),(2,10),(2,14),(6,18)]
  have key : ∃ j : Fin 4, L.getD j.val (0,0) = (a,b) := by
    have h : ∀ u : ↥({(2,-1),(2,10),(2,14),(6,18)} : Finset (ℤ × ℤ)), ∃ j : Fin 4, L.getD j.val (0,0) = u.val := by
      unfold L
      decide +kernel
    exact h ⟨(a,b),hp⟩
  let C : ℕ := 0x1d36007f8e1c73dc0e262d8380005a00d250007e5002378040dea4200ed800574c9003780001ea4000f150054f90803f2008000598f9b2240653810000b201f1a012d1b6007e300031a0080005885e9908074c8003f10009ea0100f500007e10003f00001f16000f13020001605308190dd301859b20426d0030000af80005700d230007c4804ee99301e9c040002b417c4030000ac0d9c8100ce40007c38003c440152e4200ed40006cf810000ab01f0a000f4c0064f80d0000aa01f06001f820407c08061fc1880005480d60007e8f1e03c3c001e94040002a200014e03770001da4004f481005d480034840016d4000f480200014d0000a580005200f0d002f0c8403864001e8c0400028c572a141bc24805e88100f4400072b0013480101e84000f4000a3f9210000a201abc0400028406ed0003190080005003e92041f848403c24001d9c000c250072dc0e0385c00dd983058b20407488003c1c001b36008ce01005d38100009f3c15b400f050074589002ca40015d4000f03000f810203c04028ee4800d5c00074780394e0701d94000e1500072900239408191e03078b10806310100009e1ba34680ec80006cc8100009d01d1a000c23002650022f658b01d8c0400027006eb00039400019bc000ec40200013617a28501d84000ec00053f90900009a016cc04000264064f8002c9c080004c00ae80007448023180480004b80d1b001744020384401f25a540002580743800fa1832744c9857b20600012a03930001d0a000d58003f070f00009401d06001e82040740800383c001b2a0400024c0725002374080193a040002482e8c840346400d6c8100b640200012203920015aa8500e0d00062f0100009001aac006d180c07230003740001b260400023c1722040391000bc14280e0b0007210003900014de4203d920600011c0345c00193600aa281406e70003824080004680d540006c8800b820128ae4840002303b98840381c0016c4000cd80200011603730080004500e05007b19130000890d5c8100e030006c78003804001aa4005c990806e5000289c0289e48400022005ef00137204159a85400021ca4d03203720001b1a0076b108062d0100008609aa0100d500006e30100008580004200b600016e20403710001b16000c1b0006e100037000800041c00020a00010300008001a9c000cd40006c480034440015460055b20416c40203160080003f80a250006c38012c8010173a000d4c003e870e52481901b0a040001f82e0c840343c001b06001d820406c08100007d01a94009c92242a990202c7c080003e075b108062b0026e6c6149e4200d480062f80c394c4801926000cd0000550801b424801a8c014768500531000305c005a88100d440034f20402790001a84000d40003a98840315000199c040001ec06488003424015150280b1d020000f40b4201281e48151b1482a19020341c0015bc000ccc0005cc8100007980003c00d050006478022980480003b80d03000e8102034040019940053b20405eb00028840146e4204cc81004f1005208190191a000cc80026280403140080003b0a8281405cb810000750198c000adc001e090212880101916000cc4020000e802f50001984000cc00006270003044026e4c983c89080644810000738000390cad83016440202c6400172a040001c4064380031300142e42051b20405e9000303c00190a0009230028990300007001906001c820406408100006f01536018364820000dc13120401726000c0d0024d002031200185e0340001b4554c901b02481b434680a1d0006230051c8190b814280c0b0004ef00031100800036070b1080621000310008000358096000054c80030240011c4000b15020000d40b02010d6a4207b8e1c052d000301c0016a4008b502005c781000069015ac000c0500a3503212480180003400c030005e50003004014d50280b1300054b8012f2040171a000b50020000ce02f200012bc0088e0101d890202960080003300ad40005e30016e285017160400019415e20402f1000169c0400019005e10002f0000152a003b890805c4810000630d5a4206a180c15c403000062015a4000b4c0005c38002c3c08000308095c007c0f1f0000600170a00091d0054cc900285c001706001b820405c080021800095a0100b0d0064e92002760080002f80b48020000bc02950080002e859990804cc8100005c0168c000b0b000548801208010159c000b44020000b700005a01684000b40001d848402c24080002c808dc000529000ac2010113a000acc0005478002c1c00760c1c00016004cb8100005780002b00b05020000ab00005401594000b03000d810202c0400151a004ac8101d090202750080002980ac800354490419810011b40400014a0000a20284400158c0069180c05270002170005588100ac40003ef0100005001584000ac000054480227408800027c000138154402029300147502c00013405438011c801013260008d80200009850c8190150a0058990805250002740001506000a0d000540801292048000258081b00a1503202920000f3a0009150004c88100004a0b414280a0b000523002a0648011ac01251b60235002029100012a400a22814052100029000800024c00012004c7800273000c9c8100913002c0c840281c00740c18a1281403ed0100004700f36000a050004e5010000460131a000a03000d01020280400112a04000114323204027200800022400010c042b00217804013160098922404e3000205c0011a40088d02014e204027100800021039890804e1000270000112600094c0014c40231480924736c400010404c380021500091a01008d00200008029c6480130a00090d0053ea1500003f013060019820404c08025a6c680001f009480003cb801148010119c00090b0004290001c6400128c0084e01200007b00003c05288100944000447800242400128400094000534c9001f50080001dc0000e81c09020241c000f2a040000e6000070211804011940009050200006e0204400c1c810090300034c8002404080001b008c8000427001108010111600f4994834260c20f8040118c040000d60000680203c0051881008c400044480021300011840008c00014440201f40000dac008360100443800196008000198080d000425010000320110a040000c452cc9010c80101106001882040440800212000b01428080b0033e60d000030800017806d40004230020980400d2a00559908032b0002110008ea010075000042100021000800017096922600005a0201c000f1a0081601003e50100002c00da40008050033c49010480100e9c000803000c010202004000f160006150002eb0001c3c016a2c5836920403e30100002b08da010074c0003c48001f10080001540000a403e10001f0008000140070d0003c3800de18300e940006130200004e01750000f0a0047481200004d00002500f060007480003c081000024800011895922423280401940000e8c0006cc001b848401c24004e881007440002e90009c20100e840007400200004401c1c000d9400539908032701000021800010007050033260c0183c000d16000703000b810201c0400c7301c00007c02c88001930000d8c0005130003448028864804d881006c40013440300001e00d840006c0000343800da18380000ec00007002c78011920400d0a00060b00290c8401920000d0600168204034080017300146a85051990803230001824000b1a0034920413220401910000a9c00509908032100019000089a01004d00002488011720400b16000605020000360172000c130180603000b010201804080000d0050d0002e3010000190099c0400006002478001710000a940400005c02e1000170000aa1428050b0200002d00001500b0a000548003a070f00001400b060015820402c08001424000a8c0400004c19890209420100994000544020000240141c000a8400054002000022011300086a01005050001e70100001080000780503000244800140400098c0400003802250100000d049881004c40002438000f300009840004c0020000180112000090a00728e1c18890201024000906001482040240800902010071600034c001222040111000680c1c00002c022100011000082a01004050001c48100000a006940004030001e300010040800004843481001c38000f100800004003480001e10000f0000070a0400001e00000c08c201007060013820401c08000c1c0046881003440001448100000500684000340001144021092040058c0003030001438000c040045881002c402000008088201005840002c0000123000081c00050600128204014080009100800001802050001210000900080000100203000901020080400030a0400000400e100007000003060001440000c0810000000028400014000088102004040001840000c000004080001000
  let E : ℕ := 0x84ed0484a8c2a0c03cf065400ab04b8396c9778a468cad0022c829c210d0290566890cc28ce194008cc681000af01504bab6a30896b246c63cf064c00eac4b8460884bd88ce1938028448f0214801d84a2c1e6c27ea9b9803c60fe0000704e0112f004837ed9560078c1e6c00290bc8478c0c8151ef8120242f871020080dd047ed906c28ce1930014a01c0000f043c87871cc0138708dc00a142f8008548e8206f800c22a683e0678a247c00ce036868ad146c232408ec62840aec014484ec412780d8160717c825ad8f68020448e8a2ac819048cc9c5c038988c0108384f0172f0c1817ee143871e289f0006504e812a502e838ce1910074e182010a744d826cc0d90232489e82425d2d8206c0498360b8a9c470e104c028805d000ad038040ce006011ce0160028508e4006b03a8224b01a8246c878806edd638002a82b0178d0e6c81c384ec050e0b5060ee0454a3cac4a8232e8340250814bc002a84ac25a48dd8c7ed9538022d0274202688d425a690cc21ce0150050a10a400abc490484d1148e70e102c06edd60800e402e420cd8060196be220878c1e44004596c8572952a8470e102401eb429800a492d44305c4d8292ba14025ad8f48004e0148296b1c6c28cc9c34014205e800a6c4d0212d006c242bc68863ca88a030090ab44a8ba230170e101405ed9038714403e040ce4030228e024015ad8f40000684d0106e800c238e043c050a109c00a40ed8384a968441e206e4228805c0000c0480318c0080364c8e6445ad8f38000e0138296d1818154e092801e289e000ca849c4a8ba21031c304e0128a04a4008304e0190b1968638e042c050814ac00a30adc25ae081811ce012800a281e0004902b015ae080c24060bc8478c1e0c004b068c418cc06042a389d8078b6030006d0158206e001811ce011804898c9c800c077066cb0e80356c8a58928805b8008d025445a593c0238e0404074c1c2010a902ac212380d810e381d8078b6020018601c865ad882463ca869011e289d8006306d8124303d82788208015a79b9800a388d4236384d4638708bc050d4c28208809b0496b1c4833840ecc078b600800c38cd034e44ec868ca2338064c942c00e8c4a8496c1a1816ab9160678a242c00c611b8624240d845490e9c06eb9a3850098a9858aa1a6c238807b0032c855800a50ac831e1c2d827ab9748222d4230414302d445ab0a7814664eb8026884a810a102d8154448c107ac1628520703b820a703b8218cc04067ea9b5003c78cac0009829815488a9c462c4e3805081494002406c815aa8a7835ac0c48166bd620406404c8154609b0c60b8e5053c60fb0012701b042a208cc226c424820a142d0004386c8106d000c25490e8c0468ce9000090a9051e300c837699a5c25a79b80000b825c27ea9454630a0480130b0568206606b422a442c0462c4e10014502bc00a308c423634ac027ca9a2c428a047c002588b420cc802035a98f7823cb4858008186c813cbc448246c870805e99760208b046050cb00601368069831eb4258000308c0112a806c27ea9b0806c8a23440668ea0566c0c1814688a8c23c90a84006bc43886cb8e3012088290128a04740028829014e492a812a546b005ab522000c8848c44ea086c23e98778226389b8204a826427eb141811c102c073ec080810eb0150618104c017081c5c010104c010298674406c000c216382b8148615902008828813c407b0632b0448114a0168004484b012abc21825288e78114502ac00888284212b80246265c2a0a3cb48300044d0a043ca046053870894050a104c00258e9c430505a8232706942509d0504044c8a820ca0060124a8250314a0160006a825031eb811821c70294016b8118208588a035ab0a2836a99540250a10440029846831e482a81368867813cb4808002903702545d090256b0c08114a01580047029015478c80354a8c3404890e60300b022c436983606162c2b021eb421800a50e98524401a8432b042422840aa4010484a44728945467081c3c01eb42080069026c23c2c8a881c7028c022208ac60a503a021e6819027081c34050a102c01634ca083c300a0f2aa833801eb0214212282ac43c40aa036299238114284ac010102b036c9d030654a8c1c03c60f8800a404a42666947463ca863035a79b4800a60294266a4e18254a8c0c02e38e9c20234ca02306c080c3ca862443c88a644009046031e2c2a821c384a401a6c2882045869424e80a6c27081c1c050a100400a6848831e186a812aa832003c90a540046828817871c4037081c140288057000a9844876698f3027081c0c012184a810c308a0348a073020e381a0014a013800e70878730a0330218302a033c90a4c000692689189c0308228c25845a79b28004208a014258a8423840e8c0468ce4000870674442a061815a8124813480860300608803127806c22a5468805a79b08008104a013c38a9054470b68628a040400a88254430405904546156005081434004904405427086c2468ca4002840a8c0042869811e1849c2387086c054758304126027c6303489022834890228805580026c47026c8142034664e6804a890242025926480c7806015a6184813c90a24000306901069800c224248904468ce18002588783488c83021c3848c0468ce1000a2c49024e78a4c6547124403c90a040006866835460f6045a8121831e783580067c4504128004833c40e74848615484006826816c7171820e3818801a8024810a4028424e84a302183018861e2898800684438606900181547123c03c78c440044078021e8813041c7025c02840a7c0081029011e3828423840e740208034020840b7845a80e181208822440a281880026026810c680601368861853c5125c0007883c81e1048835a6181832840a7400870250330744482268831020a14288004304801183008032a389780427ce102102088055a593406388072004a69510204348782125006c254712140145026c0007823c22a5836042e4086c628805180066045835a71018138807080142847c0048011842a783302287044013c60f400008011041e4026c23248858b285085c0026864050c780203224046851e783200005825814868a307387082c02e7871020248a5c4425ca4821c7023401428474008482642362ca6861a542582145025c00a3017021e4816042e30c6422a7461820a309684067800c23c54c4821e783080006034822a2886c2387081c0204c4586027022830c7401843840e5403c51234004606405184016024664e1003c60f1800440260112580483485d01043c60f100027011041e5824811c7021400a1427000a1037024250a3891c4825070a28168002206681245034822e6062851e58330a003046013c40b4841a5823c22840a4c0045823c206680181283095821c208603065863072a4044460e3815001a404481045822831e5c21823840e2c0145023400a2045832a5841851c14448e2e54a1020820358224482309245c40822a588081064024423c38e3010e1c2580224063870a5012861e1865422a4873001e3c6400004024011e5022832a546180285081c006306483065800c2284862c4121845420630b3860c5002032a487280285080c002186501120825423840e040145021c004184501065001812a4872002840a240003863833c38e10326406285224c610202406285065000c212242482145020c0004822423640a1810e38138026488081082014822a3063461c3443821e4851800234438218401206141024092840a0400a301384181044030e3812801e3c61800630624624207304142823051c208248022063421e183308142022c80e1c2382003821c2123811821c384140142842c0041823810c300203143821011e28918004208205120823831c3840401030220108206207121423021c2072001a2c6102042032820c2401841e2080811820710200202201121c21820e1821c214205080041821c2062000c20a0811860e104183001821810c1011820e1c208008101182021021810c0821030a0c21020a142080021020c2
  have cert : ∀ i : Fin 1024,
      let q := C/2^(25*i.val)%33554432
      if q < 16777216 then
        (q%64)^2+(q/64%64)^2+(q/4096%64)^2 = 4*i.val+1 ∧
        q%64*(q/64%64) = 2*(q/262144)^2
      else ∀ j : Fin 4,
        let z := E/2^(32*(4*(q-16777216)+j.val))%4294967296
        let p := L.getD j.val (0,0)
        let x := z%64
        let y := z/64%64
        let u := z/4096%64
        let v := z/262144%64
        x^2+y^2+u^2+v^2 = 4*i.val+1 ∧
          p.1*x*y+p.2*u*v = ((z/16777216 : ℕ) : ℤ)^2 := by
    unfold C E L
    decide +kernel
  let i : Fin 1024 := ⟨n/4,by omega⟩
  have hn : n = 4*i.val+1 := by dsimp [i];omega
  let q := C/2^(25*i.val)%33554432
  have h := cert i
  by_cases hc : q < 16777216
  · rw [if_pos hc] at h
    let x := q%64
    let y := q/64%64
    let u := q/4096%64
    let r := q/262144
    have h₁ : x^2+y^2+u^2 = 4*i.val+1 := h.1
    have h₂ : (x : ℤ)*y = 2*(r : ℤ)^2 := by exact_mod_cast h.2
    obtain ⟨t,ht|ht⟩ := hs
    · refine ⟨x,y,u,0,by omega,2*t*r,?_⟩
      rw [ht,mul_assoc (2*t^2),h₂]
      push_cast
      ring
    refine ⟨u,0,x,y,by omega,2*t*r,?_⟩
    rw [ht,mul_assoc (2*t^2),h₂]
    push_cast
    ring
  rw [if_neg hc] at h
  obtain ⟨j,hj⟩ := key
  let z := E/2^(32*(4*(q-16777216)+j.val))%4294967296
  let x := z%64
  let y := z/64%64
  let u := z/4096%64
  let v := z/262144%64
  have he : x^2+y^2+u^2+v^2 = 4*i.val+1 := (h j).1
  have hf : (L.getD j.val (0,0)).1*x*y+(L.getD j.val (0,0)).2*u*v =
      ((z/16777216 : ℕ) : ℤ)^2 := (h j).2
  rw [hj] at hf
  exact ⟨x,y,u,v,hn.trans he.symm,↑(z/16777216),hf.trans (sq _)⟩




lemma residue (x : ℕ) : (x^2%4 = 0 ∧ 2 ∣ x) ∨ (x^2%4 = 1 ∧ x%2=1) := by
  rw [Nat.pow_mod]
  have := Nat.mod_lt x (by decide : 0 < 4)
  interval_cases h : x%4 <;> norm_num <;> omega


lemma exclude_binary (n : ℕ) (hs : Squarefree n) (hpq : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p%4=3 ∧ q%4=3 ∧ p*q∣n) :
    ∀ x y : ℕ, n ≠ x^2+y^2 := by
  obtain ⟨p,q,hp,_,_,hm,_,hd⟩ := hpq
  have hd' := dvd_trans (dvd_mul_right p q) hd
  intro x y he
  have hv := Nat.eq_sq_add_sq_iff.mp (show ∃ u v : ℕ, n = u^2+v^2 from ⟨x,y,he⟩)
    p (Nat.mem_primeFactors.mpr ⟨hp,hd',hs.ne_zero⟩) hm
  rw [← Nat.factorization_def n hp,Nat.factorization_eq_one_of_squarefree hs hp hd'] at hv
  obtain ⟨t,ht⟩ := hv
  omega

lemma restore (R : ℕ) (q : ℤ) (hq : 0 ≤ q)
    (hu : IsSquare ((R : ℤ)+8*q)) (hv : IsSquare ((R : ℤ)-8*q)) :
    ∃ z w : ℕ, R = z^2+w^2 ∧ (z : ℤ)*w = 4*q := by
  obtain ⟨u,hu⟩ := hu
  obtain ⟨v,hv⟩ := hv
  let U := u.natAbs
  let V := v.natAbs
  have h₁ : (U : ℤ)^2 = R+8*q := by rw [Int.natAbs_sq,sq,hu]
  have h₂ : (V : ℤ)^2 = R-8*q := by rw [Int.natAbs_sq,sq,hv]
  have hl : V ≤ U := by
    by_contra! h
    have h' := Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)
    zify at h'
    omega
  have hp : U^2%4 = V^2%4 := by
    zify
    omega
  have hpar (a : ℕ) : a^2%2 = a%2 := by
    rw [Nat.pow_mod]
    have := Nat.mod_lt a (by decide : 0 < 2)
    interval_cases e : a%2 <;> decide
  have := hpar U
  have := hpar V
  let z := (U+V)/2
  let w := (U-V)/2
  have hz : 2*z = U+V := by unfold z; omega
  have hw : 2*w+V = U := by unfold w; omega
  zify at hz hw
  have eq₁ : (U : ℤ) = z+w := by omega
  have eq₂ : (V : ℤ) = z-w := by omega
  rw [eq₁] at h₁
  rw [eq₂] at h₂
  refine ⟨z,w,?_,?_⟩
  · zify
    linarith
  linarith


theorem recover (n : ℕ) (a b : ℤ) (test : ∃ x y : ℕ, x%2=1 ∧ 0 < y ∧ 2 ∣ y ∧ x^2+y^2 < n ∧
      let R := n-(x^2+y^2)
      IsSquare ((a*x*y+4*b*↑(R/8) : ℤ) : ZMod (8*b).natAbs) ∧
      (∀ p ∈ R.primeFactors, p%4=3 → Even (padicValNat p R)) ∧
      ∃ h : ℕ, 4*b ∣ 4*(h : ℤ)^2-a*x*y ∧
      let q : ℤ := (4*(h : ℤ)^2-a*x*y)/(4*b)
      0 < q ∧ 8*q ≤ (R : ℤ) ∧ IsSquare ((R : ℤ)+8*q) ∧ IsSquare ((R : ℤ)-8*q)) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (a*x*y+b*z*w) := by
  obtain ⟨x,y,_,_,_,hl,_,_,h,hd,hq,_,hu,hv⟩ := test
  let q : ℤ := (4*(h : ℤ)^2-a*x*y)/(4*b)
  have hq' : 4*b*q = 4*(h : ℤ)^2-a*x*y := Int.mul_ediv_cancel' hd
  obtain ⟨z,w,he,hw⟩ := restore (n-(x^2+y^2)) q hq.le hu hv
  refine ⟨x,y,z,w,by omega,2*(h : ℤ),?_⟩
  linear_combination b*hw + hq'

/-- For z = 2r, w = 2s the parity of rs is already encoded in
the residual norm. This doubles the modulus available before choosing h. -/
lemma product_bit (r s : ℕ) :
    (2 : ℤ) ∣ (r : ℤ)*s - ↑(((2*r)^2+(2*s)^2)/8 : ℕ) := by
  have hr := residue r
  have hs := residue s
  have hn : (2*r)^2+(2*s)^2 = 4*(r^2+s^2) := by ring
  have hp : (r*s)%2 = (r%2)*(s%2)%2 := Nat.mul_mod _ _ _
  have h : (r*s)%2 = (((2*r)^2+(2*s)^2)/8)%2 := by
    rw [hp,hn]
    have hr' : r%2 = 0 ∨ r%2 = 1 := by omega
    have hs' : s%2 = 0 ∨ s%2 = 1 := by omega
    rcases hr' with hr'|hr' <;> rcases hs' with hs'|hs' <;> rw [hr',hs'] <;> omega
  rw [← Nat.cast_mul]
  omega

theorem extract (n x y z w : ℕ) (a b : ℤ) (hb : b ≠ 0)
    (hne : ∀ i j : ℕ, n ≠ i^2+j^2)
    (h₁ : 0 < y) (h₂ : 0 < z*w)
    (hx : x%2=1) (hy : 2 ∣ y) (hz : 2 ∣ z) (hw : 2 ∣ w)
    (he : n = x^2+y^2+z^2+w^2) (hs : IsSquare (a*x*y+b*z*w)) :
    ∃ x y : ℕ, x%2=1 ∧ 0 < y ∧ 2 ∣ y ∧ x^2+y^2 < n ∧
      let R := n-(x^2+y^2)
      IsSquare ((a*x*y+4*b*↑(R/8) : ℤ) : ZMod (8*b).natAbs) ∧
      (∀ p ∈ R.primeFactors, p%4=3 → Even (padicValNat p R)) ∧
      ∃ h : ℕ, 4*b ∣ 4*(h : ℤ)^2-a*x*y ∧
      let q : ℤ := (4*(h : ℤ)^2-a*x*y)/(4*b)
      0 < q ∧ 8*q ≤ (R : ℤ) ∧ IsSquare ((R : ℤ)+8*q) ∧ IsSquare ((R : ℤ)-8*q) := by
  have hl : x^2+y^2 < n := by have := hne x y; omega
  let R := n-(x^2+y^2)
  have hr : R = z^2+w^2 := by unfold R; omega
  obtain ⟨r,hr'⟩ := hz
  obtain ⟨s,hs'⟩ := hw
  let q := r*s
  have hw' : (z : ℤ)*w = 4*q := by rw [hr',hs']; unfold q; push_cast; ring
  obtain ⟨t,ht⟩ := hs
  have hd : (2 : ℤ) ∣ t^2 := by
    obtain ⟨j,hj⟩ := hy
    zify at hj
    exact ⟨a*x*j+2*b*q,by linear_combination a*x*hj + b*hw' - ht⟩
  obtain ⟨j,rfl⟩ := (show Prime (2 : ℤ) by norm_num).dvd_of_dvd_pow hd
  have hq : 4*(j.natAbs : ℤ)^2-a*x*y = 4*b*q := by
    rw [Int.natAbs_sq]
    linear_combination b*hw' - ht
  have hd' : 4*b ∣ 4*(j.natAbs : ℤ)^2-a*x*y := ⟨q,hq⟩
  refine ⟨x,y,hx,h₁,hy,hl,?_,Nat.eq_sq_add_sq_iff.mp ⟨z,w,hr⟩,j.natAbs,hd',?_⟩
  · have he' : (2 : ℤ) ∣ (q : ℤ)-↑(R/8) := by
      rw [hr,hr',hs']
      unfold q
      rw [Nat.cast_mul]
      exact product_bit r s
    obtain ⟨m,hm⟩ := he'
    have hz' : ((4*(j.natAbs : ℤ)^2-a*x*y-4*b*↑(R/8) : ℤ) : ZMod (8*b).natAbs) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_natAbs,abs_dvd]
      exact ⟨m,by linear_combination hq + 4*b*hm⟩
    change IsSquare ((a*x*y+4*b*↑(R/8) : ℤ) : ZMod (8*b).natAbs)
    refine ⟨2*((|j| : ℤ) : ZMod (8*b).natAbs),?_⟩
    push_cast at hz' ⊢
    linear_combination -hz'
  dsimp only
  rw [hq,Int.mul_ediv_cancel_left _ (show 4*b ≠ 0 by exact mul_ne_zero (by decide) hb)]
  zify at hr
  zify at h₂
  refine ⟨by omega,?_,⟨(z : ℤ)+w,?_⟩,⟨(z : ℤ)-w,?_⟩⟩
  · nlinarith [sq_nonneg ((z : ℤ)-w)]
  · linarith
  linarith

lemma peel (a : ℤ) (g m : ℕ) (hg : 0 < g) (hm : Squarefree m)
    (h : IsSquare (a*(g : ℤ)^2*m)) : ∃ t : ℤ, a = m*t^2 := by
  obtain ⟨x,hx⟩ := h
  have hd : (g : ℤ)^2 ∣ x^2 := ⟨a*m,by linear_combination -hx⟩
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_pow,Int.natAbs_pow,
    Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0),Int.natAbs_dvd_natAbs] at hd
  obtain ⟨y,rfl⟩ := hd
  have he : a*m = y^2 := by
    apply mul_left_cancel₀ (show (g : ℤ)^2 ≠ 0 by positivity)
    linear_combination hx
  have hy : (m : ℤ) ∣ y^2 := by rw [← he]; exact dvd_mul_left _ _
  rw [← Int.natAbs_dvd_natAbs,Int.natAbs_pow,Int.natAbs_natCast,
    hm.dvd_pow_iff_dvd (by decide : 2 ≠ 0)] at hy
  obtain ⟨t,rfl⟩ := Int.natCast_dvd.mpr hy
  refine ⟨t,?_⟩
  apply mul_right_cancel₀ (show (m : ℤ) ≠ 0 by exact_mod_cast hm.ne_zero)
  linear_combination he

lemma split_product (a : ℤ) (x y : ℕ) (hx : 0 < x) (hy : 0 < y)
    (h : IsSquare (a*x*y)) :
    ∃ g c d r s : ℕ, Squarefree (c*d) ∧ (∃ t : ℤ, a = ↑(c*d)*t^2) ∧
      x = g*c*r^2 ∧ y = g*d*s^2 := by
  let g := x.gcd y
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hx
  have ex : x = g*(x/g) := Nat.eq_mul_of_div_eq_right (Nat.gcd_dvd_left _ _) rfl
  have ey : y = g*(y/g) := Nat.eq_mul_of_div_eq_right (Nat.gcd_dvd_right _ _) rfl
  have ux : 0 < x/g := Nat.pos_of_ne_zero (by intro e;rw [e,mul_zero] at ex;omega)
  have uy : 0 < y/g := Nat.pos_of_ne_zero (by intro e;rw [e,mul_zero] at ey;omega)
  obtain ⟨c,r,_,hr,er,hc⟩ := Nat.sq_mul_squarefree_of_pos ux
  obtain ⟨d,s,_,hs,es,hd⟩ := Nat.sq_mul_squarefree_of_pos uy
  have cop : (x/g).Coprime (y/g) := Nat.coprime_div_gcd_div_gcd hg
  have hcd : Squarefree (c*d) := Nat.squarefree_mul_iff.mpr
    ⟨(cop.of_dvd_left (show c ∣ x/g by rw [← er];exact dvd_mul_left _ _)).of_dvd_right
      (show d ∣ y/g by rw [← es];exact dvd_mul_left _ _),hc,hd⟩
  rw [← er] at ex
  rw [← es] at ey
  refine ⟨g,c,d,r,s,hcd,peel a (g*r*s) (c*d) (by positivity) hcd ?_,
    by rw [ex];ring,by rw [ey];ring⟩
  rw [ex,ey] at h
  convert h using 1
  push_cast
  ring

lemma quartic (n : ℕ) (a b : ℤ) (h : ∃ u g c d r s : ℕ, Squarefree (c*d) ∧
      (∃ t : ℤ, a = ↑(c*d)*t^2 ∨ b = ↑(c*d)*t^2) ∧
      n = u^2 + g^2*(c^2*r^4+d^2*s^4)) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (a*x*y+b*z*w) := by
  obtain ⟨u,g,c,d,r,s,_,⟨t,ht|ht⟩,he⟩ := h
  · refine ⟨g*c*r^2,g*d*s^2,u,0,by rw [he];ring,(c : ℤ)*d*t*g*r*s,?_⟩
    rw [ht];push_cast;ring
  refine ⟨u,0,g*c*r^2,g*d*s^2,by rw [he];ring,(c : ℤ)*d*t*g*r*s,?_⟩
  rw [ht];push_cast;ring


lemma boundary (n x y z w : ℕ) (a b : ℤ) (hne : ∀ i j : ℕ, n ≠ i^2+j^2)
    (he : n = x^2+y^2+z^2+w^2) (ht : IsSquare (a*x*y+b*z*w))
    (hz : x*y = 0 ∨ z*w = 0) : ∃ u g c d r s : ℕ, Squarefree (c*d) ∧
      (∃ t : ℤ, a = ↑(c*d)*t^2 ∨ b = ↑(c*d)*t^2) ∧
      n = u^2 + g^2*(c^2*r^4+d^2*s^4) := by
  by_cases hx : x*y = 0
  · have hxy : (x+y)^2 = x^2+y^2 := by nlinarith
    by_cases hw : z*w = 0
    · have hzw : (z+w)^2 = z^2+w^2 := by nlinarith
      exact (hne (x+y) (z+w) (by rw [he,hxy,hzw];ring)).elim
    have h : IsSquare (b*z*w) := by
      have : (x : ℤ)*y = 0 := by exact_mod_cast hx
      rwa [mul_assoc a,this,mul_zero,zero_add] at ht
    have hpos := Nat.pos_of_ne_zero hw
    obtain ⟨g,c,d,r,s,hcd,⟨t,he'⟩,h₁,h₂⟩ :=
      split_product b z w (Nat.pos_of_mul_pos_right hpos) (Nat.pos_of_mul_pos_left hpos) h
    exact ⟨x+y,g,c,d,r,s,hcd,⟨t,Or.inr he'⟩,by rw [he,hxy,h₁,h₂];ring⟩
  have hw := hz.resolve_left hx
  have hzw : (z+w)^2 = z^2+w^2 := by nlinarith
  have h : IsSquare (a*x*y) := by
    have : (z : ℤ)*w = 0 := by exact_mod_cast hw
    rwa [mul_assoc b,this,mul_zero,add_zero] at ht
  have hpos := Nat.pos_of_ne_zero hx
  obtain ⟨g,c,d,r,s,hcd,⟨t,he'⟩,h₁,h₂⟩ :=
    split_product a x y (Nat.pos_of_mul_pos_right hpos) (Nat.pos_of_mul_pos_left hpos) h
  exact ⟨z+w,g,c,d,r,s,hcd,⟨t,Or.inl he'⟩,by rw [he,hzw,h₁,h₂];ring⟩



/-- Both the odd coordinate and the location of its coefficient vary.
The two discarded coordinates are recovered by the two square tests. -/
theorem criterion (n : ℕ) (A B : ℤ) (hm : n%4=1) (hs : Squarefree n)
    (hpq : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p%4=3 ∧ q%4=3 ∧ p*q∣n)
    (ha : A ≠ 0) (hb : B ≠ 0) (free : ¬ (∃ u g c d r s : ℕ, Squarefree (c*d) ∧
      (∃ t : ℤ, A = ↑(c*d)*t^2 ∨ B = ↑(c*d)*t^2) ∧
      n = u^2 + g^2*(c^2*r^4+d^2*s^4))) :
    (∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (A*x*y+B*z*w)) ↔
    ∃ a b : ℤ, ((a=A ∧ b=B) ∨ (a=B ∧ b=A)) ∧
      ∃ x y : ℕ, x%2=1 ∧ 0 < y ∧ 2 ∣ y ∧ x^2+y^2 < n ∧
      let R := n-(x^2+y^2)
      IsSquare ((a*x*y+4*b*↑(R/8) : ℤ) : ZMod (8*b).natAbs) ∧
      (∀ p ∈ R.primeFactors, p%4=3 → Even (padicValNat p R)) ∧
      ∃ h : ℕ, 4*b ∣ 4*(h : ℤ)^2-a*x*y ∧
      let q : ℤ := (4*(h : ℤ)^2-a*x*y)/(4*b)
      0 < q ∧ 8*q ≤ (R : ℤ) ∧ IsSquare ((R : ℤ)+8*q) ∧ IsSquare ((R : ℤ)-8*q) := by
  constructor
  · rintro ⟨x,y,z,w,he,hf⟩
    have hne := exclude_binary n hs hpq
    have hpos : ¬ (x*y = 0 ∨ z*w = 0) := fun h => free (boundary n x y z w A B hne he hf h)
    have hxy : 0 < x*y := by omega
    have hzw : 0 < z*w := by omega
    have hx := residue x
    have hy := residue y
    have hz := residue z
    have hw := residue w
    by_cases ex : x%2=1
    · exact ⟨A,B,Or.inl ⟨rfl,rfl⟩,extract n x y z w A B hb hne
        (Nat.pos_of_mul_pos_left hxy) hzw ex (by omega) (by omega) (by omega) he hf⟩
    by_cases ey : y%2=1
    · refine ⟨A,B,Or.inl ⟨rfl,rfl⟩,extract n y x z w A B hb hne
        (Nat.pos_of_mul_pos_right hxy) hzw ey (by omega) (by omega) (by omega) (by omega) ?_⟩
      rwa [mul_right_comm A]
    by_cases ez : z%2=1
    · refine ⟨B,A,Or.inr ⟨rfl,rfl⟩,extract n z w x y B A ha hne
        (Nat.pos_of_mul_pos_left hzw) hxy ez (by omega) (by omega) (by omega) (by omega) ?_⟩
      rwa [add_comm]
    refine ⟨B,A,Or.inr ⟨rfl,rfl⟩,extract n w z x y B A ha hne
      (Nat.pos_of_mul_pos_right hzw) hxy (by omega) (by omega) (by omega) (by omega) (by omega) ?_⟩
    rwa [mul_right_comm B,add_comm]
  rintro ⟨a,b,⟨rfl,rfl⟩|⟨rfl,rfl⟩,h⟩
  · exact recover n a b h
  exact swap (recover n a b h)


/-- A family available even when the local -5 criterion fails.
For example 4161 = 64² + 65 has the obstructing factor 19. -/
theorem norm65 (n : ℕ) (A B : ℤ) (hp : (A,B) ∈ ({(2,-1),(2,10),(2,14),(6,18)} : Finset (ℤ × ℤ)))
    (h : ∃ u v : ℕ, n = u^2+65*v^2) : ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (A*x*y+B*z*w) := by
  obtain ⟨u,v,he⟩ := h
  exact common n A B (info A B hp).2.2 ⟨u,v,2,1,by rw [he];ring⟩

/-- Mixed sign. The half-root may vanish. -/
def H1 : Prop :=
  ∀ n : ℕ, 4096 ≤ n → n%4=1 → Squarefree n →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p%4=3 ∧ q%4=3 ∧ p*q∣n) →
    (∃ p ∈ n.primeFactors, ¬ ∃ r : ℤ, (p:ℤ)∣r^2+5) →
    (¬ (∃ u g r s : ℕ, n = u^2 + g^2*(4*r^4+s^4))) →
    (¬ (∃ u g c d r s : ℕ, Squarefree (c*d) ∧
      (∃ t : ℤ, (2 : ℤ) = ↑(c*d)*t^2 ∨ (-1 : ℤ) = ↑(c*d)*t^2) ∧
      n = u^2 + g^2*(c^2*r^4+d^2*s^4))) →
    ∃ a b : ℤ, ((a=(2 : ℤ) ∧ b=(-1 : ℤ)) ∨ (a=(-1 : ℤ) ∧ b=(2 : ℤ))) ∧
      ∃ x y : ℕ, x%2=1 ∧ 0 < y ∧ 2 ∣ y ∧ x^2+y^2 < n ∧
      let R := n-(x^2+y^2)
      IsSquare ((a*x*y+4*b*↑(R/8) : ℤ) : ZMod (8*b).natAbs) ∧
      (∀ p ∈ R.primeFactors, p%4=3 → Even (padicValNat p R)) ∧
      ∃ h : ℕ, 4*b ∣ 4*(h : ℤ)^2-a*x*y ∧
      let q : ℤ := (4*(h : ℤ)^2-a*x*y)/(4*b)
      0 < q ∧ 8*q ≤ (R : ℤ) ∧ IsSquare ((R : ℤ)+8*q) ∧ IsSquare ((R : ℤ)-8*q)

/-- The three positive pairs. Here both possible denominators are positive. -/
def H2 : Prop :=
  ∀ n : ℕ, 4096 ≤ n → n%4=1 → Squarefree n →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p%4=3 ∧ q%4=3 ∧ p*q∣n) →
    (∃ p ∈ n.primeFactors, ¬ ∃ r : ℤ, (p:ℤ)∣r^2+5) →
    (¬ (∃ u g r s : ℕ, n = u^2 + g^2*(4*r^4+s^4))) →
    ∀ A B : ℤ, (A,B) ∈ ({(2,-1),(2,10),(2,14),(6,18)} : Finset (ℤ × ℤ)) → 0 < B →
    (¬ (∃ u g c d r s : ℕ, Squarefree (c*d) ∧
      (∃ t : ℤ, A = ↑(c*d)*t^2 ∨ B = ↑(c*d)*t^2) ∧
      n = u^2 + g^2*(c^2*r^4+d^2*s^4))) →
    ∃ a b : ℤ, ((a=A ∧ b=B) ∨ (a=B ∧ b=A)) ∧
      ∃ x y : ℕ, x%2=1 ∧ 0 < y ∧ 2 ∣ y ∧ x^2+y^2 < n ∧
      let R := n-(x^2+y^2)
      IsSquare ((a*x*y+4*b*↑(R/8) : ℤ) : ZMod (8*b).natAbs) ∧
      (∀ p ∈ R.primeFactors, p%4=3 → Even (padicValNat p R)) ∧
      ∃ h : ℕ, 4*b ∣ 4*(h : ℤ)^2-a*x*y ∧
      let q : ℤ := (4*(h : ℤ)^2-a*x*y)/(4*b)
      0 < q ∧ 8*q ≤ (R : ℤ) ∧ IsSquare ((R : ℤ)+8*q) ∧ IsSquare ((R : ℤ)-8*q)

theorem main : H1 → H2 → OMA.R_oeis_a338272_R1_H2_R1.H2 := by
  intro h₁ h₂ n _ hm hs hpq A B hp ha obs
  have hk := (classify A B).mp ⟨hp,ha⟩
  obtain ⟨hA,hB,hd⟩ := info A B hk
  by_cases hl : n < 4096
  · exact initial n A B hm hl hk hd
  by_cases h : ∃ u g r s : ℕ, n = u^2 + g^2*(4*r^4+s^4)
  · exact common n A B hd h
  by_cases free : ∃ u g c d r s : ℕ, Squarefree (c*d) ∧
      (∃ t : ℤ, A = ↑(c*d)*t^2 ∨ B = ↑(c*d)*t^2) ∧
      n = u^2 + g^2*(c^2*r^4+d^2*s^4)
  · exact quartic n A B free
  apply (criterion n A B hm hs hpq hA hB free).mpr
  by_cases hpos : 0 < B
  · exact h₂ n (by omega) hm hs hpq obs h A B hk hpos free
  have e : A=2 ∧ B= -1 := by
    simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hk
    omega
  obtain ⟨rfl,rfl⟩ := e
  exact h₁ n (by omega) hm hs hpq obs h free

theorem converse (h : OMA.R_oeis_a338272_R1_H2_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro n hn hm hs hpq obs _ free
    have hp := (classify 2 (-1)).mpr (by decide)
    exact (criterion n 2 (-1) hm hs hpq (by decide) (by decide) free).mp
      (h n (by omega) hm hs hpq 2 (-1) hp.1 hp.2 obs)
  intro n hn hm hs hpq obs _ A B hk _ free
  obtain ⟨hA,hB,_⟩ := info A B hk
  have hp := (classify A B).mpr hk
  exact (criterion n A B hm hs hpq hA hB free).mp
    (h n (by omega) hm hs hpq A B hp.1 hp.2 obs)

end OMA.R_oeis_a338272_R1_H2_R1_H2_R1
