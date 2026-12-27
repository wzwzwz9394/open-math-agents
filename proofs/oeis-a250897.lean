import OMAStatements.S_oeis_a250897

namespace OMAA250897Helpers
open OMA.S_oeis_a250897 Finset
abbrev R := Fin 8 → Fin 3
abbrev cell (a b c e : Fin 3) : Prop := blk a c b e

abbrev Edge (u v : R) : Prop := ∀ i : Fin 7, cell (u i.castSucc) (v i.castSucc) (u i.succ) (v i.succ)
instance (u v : R) : Decidable (Edge u v) := by unfold Edge; infer_instance
abbrev Walk {n : ℕ} (x : Fin (n+1) → R) : Prop := ∀ i : Fin n, Edge (x i.castSucc) (x i.succ)

-- Count walks with a weight at the first column.
def count (n : ℕ) (f : R → ℕ) :=
  ∑ x : Fin (n+1) → R, if Walk x then f (x 0) else 0

def push (f : R → ℕ) (v : R) := ∑ u, if Edge u v then f u else 0

lemma count_succ (n : ℕ) (f : R → ℕ) : count (n+1) f = count n (push f) := by
  unfold count
  rw [← (Fin.consEquiv (fun _ : Fin (n+2) => R)).sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl (fun x _ => ?_)
  unfold push
  change (∑ r : R, if Walk (Fin.cons r x : Fin (n+2) → R) then f r else 0) = _
  have e (r : R) : Walk (Fin.cons r x : Fin (n+2) → R) ↔ Edge r (x 0) ∧ Walk x := by
    simp only [Walk, Fin.forall_fin_succ (n := n), Fin.cons_zero, Fin.castSucc_zero,
      ← Fin.succ_castSucc, Fin.cons_succ]
  by_cases h : Walk x
  · simp only [e, iff_true_intro h, and_true, if_true]
  · simp only [e, h, and_false, if_false, sum_const_zero]

lemma start (n : ℕ) : a n = count n (fun _ => 1) := by
  unfold a count
  rw [Finset.card_filter]
  rfl

lemma sumCons {m : ℕ} (f : (Fin (m+1) → Fin 3) → ℕ) :
    ∑ v, f v = ∑ x : Fin 3, ∑ w : Fin m → Fin 3, f (Fin.cons x w) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin 3) _ _ (fun p => rfl)).symm

lemma allRows (f : R → ℕ) : ∑ r, f r = ∑ x0 : Fin 3, ∑ x1 : Fin 3, ∑ x2 : Fin 3, ∑ x3 : Fin 3, ∑ x4 : Fin 3, ∑ x5 : Fin 3, ∑ x6 : Fin 3, ∑ x7 : Fin 3, f ![x0, x1, x2, x3, x4, x5, x6, x7] := by
  have last (g : (Fin 0 → Fin 3) → ℕ) : ∑ x, g x = g ![] := by
    rw [Fintype.sum_unique]
    exact congrArg g (Subsingleton.elim _ _)
  simp only [sumCons, last]
  rfl

lemma eta (r : R) : r = ![r 0, r 1, r 2, r 3, r 4, r 5, r 6, r 7] := by
  funext i
  fin_cases i <;> rfl

-- Sum over valid prefixes only. Consecutive positions are tested as soon as possible.
def tot (f : Fin 3 → ℕ) := f 0 + f 1 + f 2

lemma tot_eq (f : Fin 3 → ℕ) : tot f = ∑ x, f x := (Fin.sum_univ_three f).symm

def transfer (f : R → ℕ) (r : R) := tot (fun x0 =>
  tot (fun x1 => if cell x0 (r 0) x1 (r 1) then
  tot (fun x2 => if cell x1 (r 1) x2 (r 2) then
  tot (fun x3 => if cell x2 (r 2) x3 (r 3) then
  tot (fun x4 => if cell x3 (r 3) x4 (r 4) then
  tot (fun x5 => if cell x4 (r 4) x5 (r 5) then
  tot (fun x6 => if cell x5 (r 5) x6 (r 6) then
  tot (fun x7 => if cell x6 (r 6) x7 (r 7) then
  f ![x0, x1, x2, x3, x4, x5, x6, x7] else 0) else 0) else 0) else 0) else 0) else 0) else 0))

lemma eval_push (f : R → ℕ) (r : R) : push f r = transfer f r := by
  unfold push transfer
  simp only [tot_eq]
  rw [allRows]
  simp only [Edge, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  change (∑ x0 : Fin 3, ∑ x1 : Fin 3, ∑ x2 : Fin 3, ∑ x3 : Fin 3, ∑ x4 : Fin 3, ∑ x5 : Fin 3, ∑ x6 : Fin 3, ∑ x7 : Fin 3, if cell x0 (r 0) x1 (r 1) ∧ cell x1 (r 1) x2 (r 2) ∧ cell x2 (r 2) x3 (r 3) ∧ cell x3 (r 3) x4 (r 4) ∧ cell x4 (r 4) x5 (r 5) ∧ cell x5 (r 5) x6 (r 6) ∧ cell x6 (r 6) x7 (r 7) then f ![x0, x1, x2, x3, x4, x5, x6, x7] else 0) = _
  simp only [ite_and, sum_ite_irrel, sum_const_zero]

-- Source: the digit extraction lemma in proofs/oeis-a250819.lean.
theorem digit_sum (B : ℕ) (hB : 0 < B) : ∀ (L : ℕ) (f : Fin L → ℕ), (∀ q, f q < B) →
    ∀ q : Fin L, (∑ i, f i * B ^ (i : ℕ)) / B ^ (q : ℕ) % B = f q
  | 0, _, _, q => q.elim0
  | L + 1, f, hf, q => by
    rw [Fin.sum_univ_succ]
    have hs : ∑ i : Fin L, f i.succ * B ^ ((i.succ : Fin (L + 1)) : ℕ) =
        B * ∑ i : Fin L, f i.succ * B ^ (i : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Fin.val_succ, pow_succ]
      ring
    rw [hs]
    simp only [Fin.val_zero, pow_zero, mul_one]
    refine Fin.cases ?_ (fun q => ?_) q
    · simp only [Fin.val_zero, pow_zero, Nat.div_one]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0)]
    · rw [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
      rw [show (f 0 + B * ∑ i : Fin L, f i.succ * B ^ (i : ℕ)) / B = ∑ i : Fin L, f i.succ * B ^ (i : ℕ) by
        rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (hf 0), zero_add]]
      exact digit_sum B hB L (fun i => f i.succ) (fun i => hf i.succ) q


-- Equal vectors of path counts share an index. Each step looks up the
-- remaining possibilities after reading a coordinate.
def index (r : R) :=
  let i0 := (0x52469c8d1819ee335895a928398a418820 >>> (5*(((r 0).val*3+(r 1).val)*3+(r 2).val))) % 32
  let i1 := (0x29986a261a79869631a48c68a01a18067de19d7156da1996155d65544864d21914063ce18d3092ca2481c61440c2040 >>> (6*(i0*3+(r 3).val))) % 64
  let i2 := (0x25c70d2a386931c3488e1a3430d16186890c3427e1a0bf0d01f867cf033d7819dba0ce5c2a6ed43366a19a330cc98aa60bc32e5aa962b54a530650983274c192a30c9118644803214018f9e0c74e1536683193054b962a509062648311201878e0c3460916284880e182840608080 >>> (7*(i1*3+(r 4).val))) % 128
  let i3 := (0xfde437df21be790defc86f5e4378e81bbf40ddba06ebd0373de1b96f0dc7786e1bc36ed61b6eb0db3586d5a0369d01b3e60d9724bc780362c01b0e00d7ee86bd7435cb61ad599762b06af58355a81a9d297468069f3a5cd992e5460d2630691183478c1a2c20d1210687083417c1a03e0cfdf067aec33c7619d390ce1baa6cd033568199a60cc98aa60bc32e5aa962b54a530650983274c192a30c9118644803214018f9e0c74e1536683193054b962a509062648311201878e0c3460916284880e182840608080 >>> (7*(i2*3+(r 5).val))) % 128
  let i4 := (0xc9c306c8c306c7c306c6c306c5c306c4c306c2bd06c1bd06c0bd06bfbd06bebd06bcb706bbb706bab706b9b706b8b706b6b206b5b206b4b206b3b206b1ae06b0ae06afae06adab06acab06aaa906a8a77ea6a206a5a206a4a206a3a206a19e06a09e069f9e069d9b069c9b069a990698977e9693069593069493069290069190068f8e068d8c7e8b89068a890688870686857e84830682817e807f7e7d78067c78067b78067a7806797806777306767306757306747306726e06716e06706e066f6e066d6a066c6a066b6a0669670668670666650664634c625f06615f06605f065e47065d5c065b5a4c59570658570656550654534c525106504f4c4e4d4c4b47064a4706494706484706464306454306444306423f06413f06403f063e3c063d3c063b3a0639382a37350636350634330632312a302f062e2d2a2c2b2a2926062826062726062523062423062220062120061f1e061d1c151b1a061918151716151412061312061110060f0e060d0c090b0a09080706050403020100 >>> (8*(i3*3+(r 6).val))) % 256
  (0x24a4e004889c008c938011027001f64e003889c005713800f81c001da380039870006c0e000ba1c0010e38004b8ce009319c011e338021c67003b8ce005f99c01303a0024e7400454e8007e9d000c83a002627d0048cfa00851f400e03e8025e850044d0a0073a14012b4a001de94004913a0084ae4051120801f841003ac820064904009f20802364f003f89e007193c00af278024068003c0d000601a001173a801947500430fc0074a6c04f21c801b239002f07200440e401032100198420028084008294400b128801ea6a003410402620a000a214000f228003707600450ec00d2220016a700125c36002b86c00a7158011e49011701a002f0c804210980a505000468a0008914000ff28001c850002c0a0006389c00c3138017627002784e003c09c012a348023e690043cd200789a400c1348025a7600458ec00801d800cb3b002587f0042cfe00709fc012943001d086004712a007d2b406f31d001b43a002f47400448e80104218020c52002c8a4007b1ac00d14180d8a290028c52003d0a400dd1e001163c0034c8a005b1c406980e000b01c002a0580048128065d07000c0330188828038a10c010121801d8430033486005090c009e0d0012c1a0020434002a868011d29802045300394a6005994c012136001e86c00308d8008c1dc00ce3b8021a80003a93804630a800a415000f62a003787c00468f800d4230016e72022643a002c87400a916801224b0217c1e00310d008230a811f23d0036c7a005f0f4008c1e800dc0c001581800200300107238019e47002948e008415000b42a001ee6d0035508054d078005a0f001542e0024898053084000641a814481602b585a00530b4007c1680060090008012006f8fc008e1f801ae48002e0e6063184400651b0184a17032ac3e002d87c000a00801582f0024c9a07130600e6f09000cc37040c4320b >>> (9*(i4*3+(r 7).val))) % 512

-- Each length has its own bit width. The pair gives its bit offset and width.
def tab (i : ℕ) (r : R) :=
  if i = 0 then 1 else
    let (p,b) := [(0,6), (1836,8), (4284,10), (7344,12), (11016,14), (15300,16), (20196,18), (25704,19), (31518,21), (37944,22)].getD (i-1) (0,0)
    ((0xbbb80eba74dc0912e66e2fdaf9779aafbbcb07f0a8f5e50e4665aed2ce7b08233b581de6be77930b0ac3061ee90e686d09b36a9846adfcd0510755ce11579f48213d0a5c53c07c11d25d4fede722a9d28a6672b6fc86ac620c0fa42220c2a2adc528bde4a1006b83d3b024486e7698e14fa53b7d50b4cbdee215b3789cb0d11e7f4e4c7324735cb069a149e1c3460e1803e822072069c1adcbada7747c00763e69584bbfdb156d1ceeb39168988293721d328c367321cacec3937e001cb0707ca06974316ca11430949f721176ff00069127931c392ac0918c4126021fd33448cbdd068ecbf3451efbe438aad23a0343861306926800592db1c329f1ddcbc88cd706b22d2443f8b7253fc84346a31f3acac0b31379542455f17c9e4273100494c033d7e0014b87234912821c21dc50013dc80b4a0fc0941d6e607b8fc629fe09c3641245e0011700042f57219324efb2dbdf4763490d5c54a241b1557843efb70759e01edd104eaf009f00798ffb08009a35da4bbcb522b7f459f450a4234775a71aee743bc8209c01c1238c0a81e013a4e027a480035d03f0021f4b00b3f4877966161ce83950e068b88003260599640d500bdd7c4b5d8e21945856c9e09d098821591018d03531f0a8028139e00544e409e240009a012a1202b80242053197f00269a4000a2c1946b03b72c058da021c00405c6080f80150cb0276d8001fa050b740b184011c84060009346a087c7514f4001fd8b9a022c001f0065fbc0f14f0270cc0471701d4f40356800e402a59cd2433b472c991a5e0454c4514e94c36bf10f749418b9d09ffdc122c912e1b42b687080dc81505d027520001b90006301311a027f040753300d578038f6008ebc012008fcdc0910b21a3be440d40062e1c170e50329140b4fe01d4a4035540138cc023a50047d80011e03d324078b7018dc004e29008e6c027330047b00003d85c1b08073819294048d680b4200113988b802c000e7047d340a33b01e2b404e1f008e4403c70009ca4011e20000cc470620eb2682e8d2089428161420275e8000b00237a8051ad00f1980271f0047600002974cd7454ac8116718368c409df08186c00256f80a327019ba8051a300f170027150047380001f562638000420000540c62302a07008a1501b03804e0700c000011f900002c000018118d3b5b1213c04cc5c6963a74f7c2e0756d079e79d7ccb2ef0092cd835f1b3a6ad3bb1c09e79615a9e9f31d8c16a0aebd22c63c8cd3a489dcc4c4be35d7d094ea521ebc6754e64cfd1c67a3601a08d4e42c4ef0ac6983d8308721e2261d9b4460be554ba26837136653354f18a23d8d04b922134348f9bc03fae6592411d2361180a444a421780a13bfd03d2fc17e8cf35146f0d10018126f5304ab8b12fdd971bac48376126e01778f061ec45db3617ebe002eb8b44f017c950728e11cd58fc4244cc78005591ef0885f84c20c88085821945c077b762cc8a49ad618b95064df86faae16a6505ea700122a4b1b0ddaaf8775a94ae286eefe1c3741d8b2876d8899a0842c260fa9b8416644c0ce11bad0426b855df8008722c40b0eda703ca4400818322e30cc0b0355001a03e26c5b07dfd8210b00071c0036a396e2c293288c9442ef870bd360f957c43340197bc06a73033f1411da6048c0502253ffa35acda0474931acf108fcc4249002e37f14d9505cc7c1f6a0083810882e8239e4090cc002bf038402d677027eb02db04112fd05c3c0177cc0029204d7b817d01f201c44ea319e0288a59c22d9231cb40c8f38543d42200608e1f0447f012030003f2081370270030a254527c0112ee0010a02aeb80ceee02bf701e600646341932c088a4023d900067c112dc04db70119b80ae018cff835be910fe0038e5d9028c00196055b2819cb808a5c0232e019fb8069dc03480dabc21b5548af074503ce20d9110112857c14304c60b07908150820b7c3a44a10a2e0649e02212808eb000169000a2820294089dc033ee00d370068dc0236e00900607cc0e3be8534da1a5e0058a98268700abca04d65019f28069940455c011ae0047b8003ac0cdb8033a501592808a940234a0116e004770000dd62de03249a13d3e07417824c8007c22592a90002f80efa60449c019ce008a7002338019e5008b28023940005c1b3f50b5880488ac1b28c09061023be000244078260225c00cee004570011b8000254bac588514036ee815a9807ede028380088080448a0156980894c033a60115300469800070e1cde000370000981568c091b803c15017a7008a1c02b80008f900005000006c10bd0261b623f0dd0f2d92ebed8b14676147b54b2c31f33aad857aed34f2d080d3efd62647b54841507244022485f2ec90613fa2142c575cc420a6dede2ce189af3cb63a46ca8381e4481d04bd906d8c34c04383f7392214a2a473b657eda12b3e8aadbcdc0750c8861c183a61bc7886798b58c9b0241c06a2977c7f3d06c840ab0d3df1642e0804c9cd5347391883fb2290d1c3d0206f093368acfc25676274f80252919c30a97d56b707b09183631ebf801104bb6d89cb60e8760f0089c040c0bdb568c6da9899b30b0262a6a22393029fb0039dbf6e11eecabe5e9eb662afea31210b64e0cdbc38e92640c06254873b31d95a1f8841dbd08b7e006ba425e85d1086ac8006724bae450a905efe0ac7e3b27031b683af2005aa00ae52d0855bdc341d048a205214170c519a84284282f5b055f707fb608401a1c75233a899de67ff89ff80dfe20ffa84523c7c9908b600c5ca0e9a835e583f9304170008c418c03bd60116bc43370676d090d80a5ac0083420ca82a009ed5a645a89a070d6b20f2ac494884bdd8819f0d7060fd2c1b46020700032a0db7011404064f208c01e1e000d4846f105846056500d8009773098c00d91010140014d071fe085a808a68138083650529746ba0064237efd80051422ed82b0d03c52045140b5880d060180112e909e4b100c21d504313b85f2d8891a12468135183306839e615a8e188d0260c035fc03fc0004840082834b003a3605aa4067f00bf80117e01201fc5c15a22201c229e80272f83e530470a081300b5080cf601e52022dc023c000bd053de0564c092d00f210115e01ea4023800031737984c1f079140b3d40eb000dcb1bd8e80099060b206ff40ac580f190114e02b6803d0804680005228380438c06d500a7100e7000ffc00075031780382c056900799008c00008580988ca3814fc421630319b040e003d1406fb4089e00e030159401e44022c00019494f4000b400088242303db8066540a2700f0701380011e400048000176a19ab607aeb9605286b123c2477309d10c8ca9d5d722da308b2b32d79abac30a2c427e8a4cc8e5933424734c7909dfbc81c4488a2f0e692397025e50e5dd239116b832b448728110598300c27e8059fd847a88b1c3489888765595a15d8784f4af521c5ec91af179a0c2f2223f8a10b1658c476d18f682f41096d995025bca003b282264acbc1bda0c61f157a437d61bfc04a731d02c3f3e00e586abf09471afad19d288f5f17f300349222143ed50c9581aa21d0f44b8d71dc09c651ce744ad51f06c36780920802cb77d9967f26d874ae9f2038c532721f5c5688284688f9112bac31ed1646c36ac068e4374e00a685fb611b402dea009f86d8c0f7e4295008c3c57010993c19d0008c4021c30da5a7e324f7c6c8c114e481fd12e1c3dc10a46022d706fd00ed042da995e2555c890561c95c54580d96463171645432650979819670a6081bbc03a6001b305581340c0ee105e5e12b28373608e88019706c0c1230612408af31b704508f0cd7466a30dc40302d0a5281b840550c0e60004f016b103c014be118e8033b2005281c540497c0a7102f4036d806fb8150b038a0010405b800e0d0218c08a0547307a3114ac02b2f4dce400fd06d84116c03390085c026ec0655015c14bb51b29059b8145c846cc10d5433e00d4e020f409c6c18fe0f60c229906ed814d3037c000e10033014cb02fe009b40193805690111c0240512c07e1a17d9440b0087ec182a038d40d13026b4064701a100440008e40094041c808c101e7c067d010e40354008c8002b48dc06e3e162d0432a0b680181643360007804abc0afe022e80676010c8046f00d34022b0009038830c008278107c00167f037f8005c02754058a011a0034600890001d3b3bc49800f6003180096001980036000af001a94058301184033f0087400162eecc00240003c0ec3032b00a95021f806670114002390002000019be78b6da1bb7113ac95b6d99c2394dbb2c96f7d448c359742818a5948571c3eabb239dd4a412c9c96939f872e5334dd18a4afdf3d5f519b35ac712540322c061b6f14ac3a152301a224382b4a0d330e6b97a17392293ef62e1234a72697435931bb3986228f1db425ea141610567c356ff702bf9c2f3dd12d1143611faa174e28ff1ed62b5718c602aa26f80fe4818b299332b923fc02712f77187815150ba2297b1ca1876d34fb29c31e8b2b61144d0f7202148d906bdb814f3ad52e4921bd307222e635ef30dd1b8d14c7203d16ce0b54154601f020ff1a0b131701db25bc16ff11560deb1ea20e690b0601a201933e7c7b6931af26d71bff2b3b1a9b16d5112c0dc10bde06905342762f64b92f1f26cf1e7f162f21b71e37117e0e1b0ab80f7a0bb40666014509005f8818aa1f5619d2144e0eca01300ac107b06fc12d3225161cfa14de21d3131611330f500b8a081f063c00ee09160660666f24a4158c00f70ad7076b04ee051012ec09d807f5061200c408d105c003f903c067a02b051e90121b5a7900be0a3706cb055f03f30415030402705e3f22e31d8b1a971833168b12db127f0d830e730a6714a50b9109ae07cb05e800a9009a07d604c5040f02fe026a020f012062c42b7621c1180c0e5708e10575051a040902f802bf0209011a00700625036f031402b90203016f01140025578425a01ec817f011180a404d03005b06d5041f036902b301fd01c40169010e001f12aa101e0d920b06087a05ee004603be021901be0163010800194589192c154e11700d9209b405d60413026e021301b8015d010200133ab6001c000d05c304fc0435036e02a701e0011900070001c532bfccc3a360d2f378bc402dbbd78e27e62513d9562aae06654ba6c8ed62666550a0b1a2f7f47f535729033075d45b734d721ba5a690372c548ac508cd23ba1153f62b123281b2d8ea6a157046452243b9560144e1381334cbbc37288431baa41a81601f0ae514eb44555932d249503958c0d3d849620784d9a1a6a46a3ec50fb33801b93e9492b21a04fa3830a5f95d50f03958bbc398476119281789ab1e558dbd2a03eeccd6414cd3243d0fa626dc8312c748f7130c7de057cadd24d878f0540c4920b86e41574a43153c48c04a011e4df61263ea0d232a78d7523b08101b1853f13442dc6371fc96eb8e5b31a0a752208acf26a85db1460455163c4b30af80e70ea1c0427209ce21e872617480d8106c3247630dad2f149dd1fd4a6819345df15c44950c382a002ac37f0a81d9f332889a02c03f20b8c23b087062f0d782f00a0808d0cf8247073c1987660e312af074761800880e6428a08a81ca06ac163045189e297c91520647cb1c646811864537146441919fc3ae0d002d2099007901bc2cd07581a6057810f03dc0906f68de82cd4882173c31008041e9068415904880f2022c05108b014d04d411d03b409e021801f6140bda27c0806187043251a0042095c178052011803a00b1026408100685bb14404650ee830f0990033056c0c402b009401f00154b947f21b605be129038a09c016e035c0bf029c08f01dc01046bc015002c21b0760195054810f03300890018001eabd2bf15aa7f13fb8e57d3af17a2b8446f96e1c5f86d49eda47bc8415e4c38d1e6746a541cdb280689d6909787625a044038468e4b3c507407a760e91bbd3af86cc6145e25466be59d63047f44d4ba3402d69bb8b1145b2668e5d86753e23804b945051136613b47d2a296c55854d44c1214db34231f21247438797a51849a41c47b2a026e0f79a07d68df5804f546a5164804fd4b03412fb39b3371ee2c20e737031d2ca0dd3c32c22861fd3401ed1ca0c30bd5d081449641c3a23eb2d62ae2721e91d51386f87be6e74163b63562f633f2ea1ec1c91a61e91c112409916879239e2ea2a626221e08f17d13870b3d837a31c2be2fe1fd1e91d51ad1241100731481087c942833407515d1130f00d81e91241100fc05f1230de0c50a879a44d3842bb5e405b1330e90d50c10a909a0785c42dc29a25025821b2161e61d41b117c1e91241100fc0e805104b0f40af0a509607406f04870240a36d2d02330ff0b50b00a109207506b0440370bb07b0760710670450400195fe35c2ec27c20c19c4cd02d0c108107706d06304604103c0151a217c15613010a0e402307804704203d03801148b2401fe1bc17a1380f607904804303e03903400d4fe00f0090b30a008d07a067054041005001fc39efe706f6ff3edb76eeec6a1a458a3249f1bcd325d9a1f1c133084e15647419866c81e6d891ca6195c7c192b821c879d0902b6a41ed749be69de06b1c55d16d5f1354764f860bea0dd06d5bf519375b15d5ed282e15d3fe2662d7b524a958513438d4519178696855542518e838491865c77d1775894d5914d5594640cf9445022fce52210a3f4f02090e370d32ccf32bcaa1cc70655b94d1214390b358d031ca729081721a25e911408f3390e33409f26895278981d45b1f9d84b8d231cbc2c4552006f5d4fb3b0dd338ca260952488c1b06911870181d34e50d11872180591448c18c601743a1845012c426e52f42ce74c43718850130481003d0cd282e4ae278a3254982308d20c7a20c5a15c54144310b8500fc3d0e8300bc24629103d0d82f0500f83d0e8370b82c084220f42d0b02b0a41f07813518dc320b42808c3b01c0f02c0a8280981d0701b0406e19c601645212c160a01b068190600d3b49321c7b1bc6315c260641805c160540a5040a01c350c42d0a4250841d01001f5eceed3e0ddd7d3cab7b4b0aab0a89cb1a5a299aaa79c9a8fa89e9a93948c87837e857e8f87827d7986857c7b797877757370706e6c6974755b776f6e6966656464605f58625b66605a57515a555550514e645a5958544d4d465f5a585756555251504b4b4b48484645424d4c4b3f423f3f3c413c3c3837564a4443423c3939393636335b47433f3e3d3c373332323230302d2d245a4a383736352a22213c363534332d2a2a2a2a2727241f1e564842231d1c1c1b242121211e1a1919184f433e39301c181717171616152e282727262625252424231e1b1b1b1b191815141414131312453b37332f131212121211111012100f0f0f0f0e0e0d38302d2a2724210f0e0d0d0d0d0c0c0c0b1a19181716150c0b0a0a0a0a092822201e1c1a180908080808080741060511100f0e0d0c0b0301e78df4cf2cb1badb6db6aaaaa28a289e79e79e69a69a49238e38a28618617de79e79e79e79e79e79e79d71c6db6db6db6db6db6da6996596596186185d75965965965965555555555555555555555555545145134d34d249249245145145145145145140f3cf3cf3cf3cf3cf3cf3cf3ce38e38e38e38e34d34d34d34d34d34d34d34c30c30c30c30b2cb2cb2cb2cb28a28a28a28a28a28a2892492492492492492492492492492492492492082082082082082082071c71c71c71c71861861861861861861861861851451451451451451451041041041041041041040c30c2082082082081 >>> (p + b*index r)) % 2^b) % 4194304

abbrev B : ℕ := 27518828545
def pack (f : ℕ → R → ℕ) (r : R) := ∑ i : Fin 10, f i r * B ^ (i : ℕ)

lemma bound (i : ℕ) (r : R) : tab i r < 4194304 := by
  unfold tab
  split
  · decide
  · exact Nat.mod_lt _ (by decide)

lemma upper (i : ℕ) (r : R) : push (tab i) r < B := by
  calc
    _ ≤ ∑ _ : R, 4194304 := by
      apply sum_le_sum
      intro t _
      split
      · exact (bound _ _).le
      · simp
    _ < B := by simp [B, R]

lemma pack_push (r : R) : push (pack tab) r = pack (fun i => push (tab i)) r := by
  unfold push pack
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp only [sum_ite_irrel, sum_const_zero]

-- One weighted sum checks all 10 lengths. The bounds prevent carries.
set_option maxHeartbeats 3200000 in
lemma checks : ∀ x0 x1 x2 x3 x4 x5 x6 x7 : Fin 3,
    transfer (pack tab) ![x0, x1, x2, x3, x4, x5, x6, x7] = pack (fun i => tab (i+1)) ![x0, x1, x2, x3, x4, x5, x6, x7] := by
  intro x0 x1
  fin_cases x0 <;> fin_cases x1 <;> decide +kernel

lemma step (i : ℕ) (hi : i < 10) : push (tab i) = tab (i+1) := by
  funext r
  have e : push (pack tab) r = pack (fun j => tab (j+1)) r := by
    rw [eval_push, eta r]
    exact checks (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6) (r 7)
  rw [pack_push] at e
  let coeff (m : ℕ) := m / B ^ i % B
  calc
    _ = coeff (pack (fun j => push (tab j)) r) :=
      (digit_sum B (by decide) 10 (fun j => push (tab j) r) (fun _ => upper _ _) ⟨i,hi⟩).symm
    _ = coeff (pack (fun j => tab (j+1)) r) := congrArg coeff e
    _ = _ := digit_sum B (by decide) 10 (fun j => tab (j+1) r)
      (fun _ => lt_trans (bound _ _) (by decide : 4194304 < B)) ⟨i,hi⟩

lemma tally (i : ℕ) (hi : i ≤ 10) (n : ℕ) : a (n+i) = count n (tab i) := by
  induction i generalizing n with
  | zero => exact start n
  | succ i ih =>
    rw [show n+i.succ = n+1+i by omega, ih (by omega), count_succ, step i hi]

lemma small (i : ℕ) (hi : i ≤ 10) : a i = ∑ x0 : Fin 3, ∑ x1 : Fin 3, ∑ x2 : Fin 3, ∑ x3 : Fin 3, ∑ x4 : Fin 3, ∑ x5 : Fin 3, ∑ x6 : Fin 3, ∑ x7 : Fin 3, tab i ![x0, x1, x2, x3, x4, x5, x6, x7] := by
  have h := tally i hi 0
  rw [Nat.zero_add] at h
  rw [h, count, ← (Equiv.funUnique (Fin 1) R).symm.sum_comp]
  simp only [Walk, IsEmpty.forall_iff, if_true, Equiv.funUnique_symm_apply, allRows]
  rfl

lemma rel (r : R) : tab 10 r + 60 * tab 8 r + 255 * tab 6 r + 116 * tab 4 r = 12 * tab 9 r + 162 * tab 7 r + 234 * tab 5 r + 24 * tab 3 r := by
  have h : ∀ x0 x1 x2 x3 x4 x5 x6 x7 : Fin 3,
      let r : R := ![x0, x1, x2, x3, x4, x5, x6, x7]
      tab 10 r + 60 * tab 8 r + 255 * tab 6 r + 116 * tab 4 r = 12 * tab 9 r + 162 * tab 7 r + 234 * tab 5 r + 24 * tab 3 r := by decide +kernel
  rw [eta r]
  exact h (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6) (r 7)

lemma recN (n : ℕ) : a (n + 10) + 60 * a (n + 8) + 255 * a (n + 6) + 116 * a (n + 4) = 12 * a (n + 9) + 162 * a (n + 7) + 234 * a (n + 5) + 24 * a (n + 3) := by
  rw [tally 10 (by decide), tally 9 (by decide), tally 8 (by decide), tally 7 (by decide), tally 6 (by decide), tally 5 (by decide), tally 4 (by decide), tally 3 (by decide)]
  simp only [count, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun x _ => ?_)
  split_ifs
  · exact rel _
  · simp

lemma v1 : a 1 = 32095 := (small 1 (by decide)).trans (by decide +kernel)
lemma v2 : a 2 = 88421 := (small 2 (by decide)).trans (by decide +kernel)
lemma v3 : a 3 = 244200 := (small 3 (by decide)).trans (by decide +kernel)
lemma v4 : a 4 = 680504 := (small 4 (by decide)).trans (by decide +kernel)
lemma v5 : a 5 = 1893433 := (small 5 (by decide)).trans (by decide +kernel)
lemma v6 : a 6 = 5232461 := (small 6 (by decide)).trans (by decide +kernel)
lemma v7 : a 7 = 14283986 := (small 7 (by decide)).trans (by decide +kernel)
lemma v8 : a 8 = 38498188 := (small 8 (by decide)).trans (by decide +kernel)
lemma v9 : a 9 = 102731213 := (small 9 (by decide)).trans (by decide +kernel)

theorem rec0 : ∀ n : ℕ, 9 < n → (a n : ℤ) = 12 * a (n - 1) - 60 * a (n - 2) + 162 * a (n - 3) - 255 * a (n - 4) + 234 * a (n - 5) - 116 * a (n - 6) + 24 * a (n - 7) := by
  rintro (_|_|_|_|_|_|_|_|_|_|n) h <;> try omega
  have h := recN n
  simp [Nat.add_assoc] at h ⊢
  omega

set_option maxHeartbeats 3000000 in
theorem closed : ∀ n : ℕ, 2 < n → (a n : ℚ) =
      -17515 / 4 + 4833 * ((2 : ℚ)^n / 2^1) + 198025 * ((3 : ℚ)^n / 3^3) / 4 + (23737 / 2 - 28323 * ((2 : ℚ)^n / 2^5)) * n + (5071 + 53217 * ((2 : ℚ)^n / 2^5)) * n ^ 2 := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hs : n < 10
    · interval_cases n <;> norm_num [v3, v4, v5, v6, v7, v8, v9]
    · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.mp hs)
      have h := rec0 (n+10) (by omega)
      simp at h
      qify at h
      rw [h, ih (n+9) (by omega) (by omega), ih (n+8) (by omega) (by omega), ih (n+7) (by omega) (by omega), ih (n+6) (by omega) (by omega), ih (n+5) (by omega) (by omega), ih (n+4) (by omega) (by omega), ih (n+3) (by omega) (by omega)]
      push_cast
      ring

set_option maxHeartbeats 3200000 in
open PowerSeries in
theorem gen : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * ((1 - X) ^ 3 * (1 - 2 * X) ^ 3 * (1 - 3 * X)) =
      X * (32095 - 296719 * X + 1108848 * X ^ 2 - 2144026 * X ^ 3 + 2239408 * X ^ 4 - 1181770 * X ^ 5 + 162292 * X ^ 6 + 174146 * X ^ 7 - 73990 * X ^ 8) := by
  have den : (1-X : PowerSeries ℚ) ^ 3 * (1 - 2*X)^3 * (1-3*X) =
       1 - 12*X + 60*X^2 - 162*X^3 + 255*X^4 - 234*X^5 + 116*X^6 - 24*X^7 := by ring
  rw [den]
  ext (_|_|_|_|_|_|_|_|_|_|n) <;>
    simp [v1, v2, v3, v4, v5, v6, v7, v8, v9, pow_succ,mul_add,mul_sub,
        ← mul_assoc,coeff_succ_mul_X,coeff_X,coeff_mul_C,← map_ofNat (C : ℚ →+* _)] <;> try norm_num
  have h := rec0 (n+10) (by omega)
  simp at h
  qify at h
  linear_combination h

end OMAA250897Helpers

open OMA.S_oeis_a250897 OMAA250897Helpers

theorem OMA.solution : type_of% @OMA.S_oeis_a250897.main :=
  ⟨gen, fun n h => by
    rw [closed n h]
    simp [zpow_sub₀, show (2 : ℚ) ≠ 0 by norm_num, show (3 : ℚ) ≠ 0 by norm_num]⟩
