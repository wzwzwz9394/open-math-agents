import OMAReductions.R_Erdos11_erdos_11_variants_finite_bound2_R2_H2_R2
import Mathlib

-- Credit: @mjkang-estrella
-- Erdős 11 https://www.erdosproblems.com/11 and Formal Conjectures authors
-- https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66/FormalConjectures/ErdosProblems/11.lean
-- Odlyzko and Hercher established finite representation results computationally
-- (see the source above). Here we bound the number excluded by large squares.
-- The counting split is by @bennybuoy
-- https://lefttosolve.com/p/Erdos11.erdos_11.variants.finite_bound2.R2.H2.R2.H2
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos11.erdos_11.variants.finite_bound2.R2.H2.R2.lean
-- Related doubling masks for smaller ranges, credit @LordMike and contributors
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos11.erdos_11.variants.finite_bound2.R2.H1.R1.H1.R1.lean
-- Adapts the periodic masks used for my prime-counting proof
-- https://lefttosolve.com/p/OeisA38098.conjecture1.R1.H3

/-!
The exact maximum is eight, attained at n = 3530948585. The upper bound even
allows multiples of three. The sieve has one bit per odd number. At a square
modulus larger than the window it can make at most one mark. Otherwise it uses
a periodic word followed by a shift. A threshold circuit counts simultaneous
marks at the 16 offsets in parallel for all indices in one window. The list of
primes and a sharpness witness were prepared using Python. Lean verifies the
coverage of the list, the threshold bounds on all windows and the witness.
-/

namespace SquareWindows
open scoped Classical

private def D : ℕ := 4194304
private def W : ℕ := 4227072
private def rep : ℕ → ℕ → ℕ
  | _,0 => 1
  | p,j+1 => (fun z => Nat.lor z (Nat.shiftLeft z (Nat.shiftLeft p j))) (rep p j)

private lemma rep_bits (p j i : ℕ) (hp : 0 < p) :
    (rep p j).testBit i = true ↔ i < p * 2^j ∧ p ∣ i := by
  induction j generalizing i with
  | zero =>
    simp only [rep,pow_zero,mul_one, Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor
    · intro he
      subst i
      exact ⟨hp,dvd_zero p⟩
    intro h
    by_contra hn
    exact h.1.not_ge (Nat.le_of_dvd (by omega) h.2)
  | succ j ih =>
    rw [rep]
    show (rep p j ||| (rep p j <<< (p <<< j))).testBit i = true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_eq,Nat.shiftLeft_eq,ih,ih,pow_succ,← mul_assoc]
    by_cases h : p * 2^j ≤ i
    · rw [Nat.dvd_sub_iff_left h (dvd_mul_right p _)]
      omega
    omega

private def skip (s q : ℕ) := Nat.mod (Nat.add s (Nat.shiftRight (q+1) 1)) q
private def depth (q : ℕ) := Nat.log2 (W/q+1)+1
private def first (q h : ℕ) := bif Nat.beq h 0 then 0 else Nat.sub q h
private def plug (s q v : ℕ) : ℕ :=
  let h := skip s q
  bif Nat.ble W q then
    let i := first q h
    bif Nat.blt i W then ((Nat.shiftLeft 1 i) ||| v) else v
  else ((Nat.shiftRight (rep q (depth q)) h) ||| v)

private def mask (f : ℕ → ℕ) (s n : ℕ) : ℕ :=
  Nat.rec 0 (fun j v => plug s (Nat.mul (f j) (f j)) v) n

private def limit := Nat.sub (Nat.shiftLeft 1 D) 1

private def threshold (x n : ℕ) : ℕ → ℕ :=
  Nat.rec (fun r => bif Nat.beq r 0 then limit else 0)
    (fun i prev r => bif Nat.beq r 0 then limit
      else Nat.lor (prev r) (Nat.land (prev (Nat.sub r 1))
        (Nat.shiftRight x (Nat.sub 32768 (Nat.shiftLeft 1 i))))) n

private def clear (f : ℕ → ℕ) (m s : ℕ) : Bool :=
  Nat.beq (threshold (mask f (Nat.mul D s) m) 16 9) 0

private def batch (f : ℕ → ℕ) (m t : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => clear f m (t+i) && batch f m t i


private def primes (i : ℕ) :=
  Nat.land (Nat.shiftRight 0xfffffff1ffefffd9ffc7ffa9ffa7ff9dff8fff8bff85ff7fff71ff65ff5bff4dff49ff2fff2bff1dff0dff07fef5fef3fee9fed7febdfeb3fe9ffe9bfe95fe93fe8ffe7bfe75fe69fe63fe5ffe57fe4dfe4bfe41fe2ffe27fe1dfe09fe05fe03fdf3fdebfde5fdc9fdb7fda9fd9ffd99fd97fd85fd7bfd6ffd6dfd67fd55fd51fd31fd2bfd19fd0ffd0dfcfbfcebfccdfcc5fcb5fca7fc9bfc97fc95fc79fc73fc6dfc65fc61fc59fc4ffc43fc41fc37fc29fc01fbf3fbe9fbe3fbc5fbc3fbb7fbb1fb93fb8ffb7dfb75fb4dfb47fb3ffb2ffb2dfb1bfb17fb0ffaedfae7fadffad9fabdfabbfaabfa9dfa99fa97fa7bfa6dfa5bfa51fa43fa3ffa25fa21fa13fa0dfa07f9fdf9e9f9cdf9b9f9a9f9a3f99df977f971f96df961f95ff94ff941f93bf937f931f925f91df911f8fff8f9f8eff8e7f8ddf8d7f8d1f8cbf8c9f8b7f8b3f8abf8a1f89ff88df881f87bf877f871f86ff865f863f859f847f835f82df827f821f80bf805f7fff7f1f7ebf7e7f7d3f7cff7bdf7bbf7b1f7a5f79ff79df791f787f781f779f773f769f763f755f751f74ff743f731f72df70ff709f6ebf6dff6ddf6cbf6adf69bf697f689f67ff679f667f661f65bf653f637f635f60df60bf607f605f5fbf5f9f5dbf5d1f5cff5c9f5b7f5b1f599f595f58df583f56bf563f551f547f535f529f521f517f50bf503f4edf4dff4dbf4c3f4bdf4aff4a9f4a3f499f48bf485f47ff475f463f455f44bf445f42bf425f421f413f40df409f403f3fbf3d7f3d1f3c1f3aff38ff38bf377f373f367f35ff35bf359f341f319f30bf305f2fff2f9f2eff2edf2dbf2bff2bdf2b9f2b3f2b1f2a7f293f281f277f269f265f25ff257f241f23bf233f227f223f21df21bf20ff209f1fdf1edf1e7f1d5f1b7f1aff1a5f193f18df17bf175f155f13df137f121f11bf115f107f0f7f0f1f0e9f0e3f0d9f0d3f0cbf0c5f0bff0bbf0adf0a9f0a3f08ff079f077f071f06bf067f04ff047f043f035f02ff02bf01ff01df017f001efe9efe1efdbefc5efc3efb3efadef9fef9bef95ef93ef71ef6bef63ef4def45ef2fef27ef1beef1eee1eedfeed5eec9eec1eeabeea3ee81ee7bee73ee67ee63ee4fee49ee21ee19ee0fee09edfbedf7edf5edf1ede5ede3edd9edd7edc5edbbed95ed8bed79ed6bed65ed5bed59ed55ed41ed3ded37ed2fed1fed11ed07ecf5ecf3ece9ece7ecddecd7eccfecc9ecc3ecbfecb9ecadec7bec6fec69ec5dec51ec4dec29ec21ec1bec0bebfdebedebdfebd5ebc1ebb7ebb1ebabeb9deb85eb81eb6feb63eb61eb5beb3feb39eb31eb09eb07eb01eaf5eaebeae5eadfeacbeac7eac5eabbeab9eab3eaadea89ea85ea7dea71ea6dea5fea4dea43ea35ea2fea19ea11e9efe9e7e9d7e9b9e9a1e995e98fe983e97be969e963e95fe951e94be93be933e92de917e915e90fe90be903e8ede8ebe8e5e8e1e8dbe8bde8afe8a9e8a5e893e879e875e869e851e84fe84be83de837e833e831e81be819e80fe807e801e7fbe7f1e7e9e7dfe7dde7d7e7cde7c5e791e789e77fe76be767e761e755e753e749e747e73de72fe71fe717e70de705e6f3e6efe6e9e6e3e6d5e6cbe6c5e6bde6b7e6ade6abe695e68fe68de683e681e675e66fe663e657e653e63fe639e629e621e61de61be615e611e609e5cfe5a5e5a3e593e58be585e575e56de567e557e54be545e53fe537e525e521e507e4f5e4ebe4e9e4d3e4cde4c7e4b5e4afe4a9e48fe471e46de455e453e449e447e43be431e42be423e419e417e40be401e3ffe3fbe3e1e3d1e3c9e3c5e39fe383e37de377e375e369e363e35fe357e351e34de33be339e329e327e323e311e2ffe2fde2f3e2d9e2d3e2cde2c9e2c1e2bbe2afe2abe29de287e279e275e25be257e243e23de22de22be219e203e1fde1f7e1efe1e5e1d1e1cbe1c1e1bfe1bbe1b5e1ade197e189e183e17fe177e171e16de161e159e14fe143e135e131e129e125e101e0f9e0f3e0e3e0d7e0d5e0b9e0b7e09fe095e08fe07be071e053e045e035e02de027e01de017e005e003dff3dff1dfd5dfc7dfc3dfb7dfb5dfabdfa3df99df87df85df73df69df67df5bdf55df4bdf3ddf37df33df2bdf1fdf13df09df01def5def1dee3ded7ded1decddea7dea1de9dde97de83de7dde77de6dde61de5bde59de4fde4dde41de3dde3bde29de19de0bddfbddf5ddeddde9dde7ddcfddcbddc5ddbfddabdda1dd9bdd89dd87dd7ddd6fdd69dd5fdd57dd53dd39dd35dd23dd17dd15dd0fdcf9dcdfdcd5dcd3dccfdcc7dcbddcb7dcb5dca9dc9fdc9ddc99dc93dc85dc7bdc75dc6fdc61dc51dc49dc3fdc39dc31dc27dc0ddbf7dbebdbcddbcbdbc7dbb9dbafdbaddb91db8fdb85db73db6bdb67db55db43db3bdb31db25db23db1ddb17db11daf5dae9dae7dac9dac3dabddab3da9fda8dda7dda7bda77da71da5fda5dda59da51da3fda29da23da1dda15da0fda0bda09da05d9ffd9f7d9f1d9ebd9d3d9b5d9a9d9a5d99fd991d98bd981d979d973d96fd96dd957d951d94fd945d943d939d933d925d91bd8fbd8f5d8e9d8d7d8cdd8bfd8add8a1d891d88fd873d867d855d84dd837d82fd82bd829d825d823d811d7fbd7dbd7d1d7cbd7bdd7b3d7b1d7add7a7d7a1d783d77bd76bd757d74dd745d73fd727d721d715d711d70bd709d6edd6e1d6d9d6c7d6c3d6bdd6afd6a5d69dd687d685d67bd661d65dd655d643d631d62dd60fd603d5fbd5f5d5efd5dfd5c7d5c1d5b9d5b5d597d591d58bd577d567d565d55fd559d549d537d535d531d523d51fd513d50dd50bd4f9d4f5d4e7d4e3d4e1d4ddd4c5d4b1d4abd4a5d495d493d48dd489d483d481d469d463d45fd459d44bd43bd433d42fd427d415d40fd405d3fdd3ebd3c9d3b1d3a5d397d393d387d37bd375d369d355d34bd343d32bd321d315d2fdd2fbd2f1d2e9d2e3d2c7d2bfd2b3d2a7d2a3d29dd28bd289d283d27fd279d265d261d259d247d23bd235d21fd217d211d20dd1ffd1e3d1d7d1d5d1c3d1bdd1b1d199d195d187d181d17dd177d171d16bd169d15dd159d157d141d12fd12dd117d103d0ffd0e7d0cdd0c1d0bdd0abd0a3d09fd099d085d081d06fd069d04fd04bd03dd033d021d01fd015d013cff7cff1cfefcfd1cfcdcfc5cfb5cfb3cfa9cf9dcf9bcf89cf7dcf79cf6dcf65cf61cf5fcf55cf4dcf3bcf37cf19cf0bcf07cef5ceedcee7cee3ceddced7cec9ceb7cea7cea5ce99ce93ce8fce7dce7bce65ce51ce4dce47ce2fce21ce15ce0bcdfdcdf7cdf1cde7cde5cdd9cdd3cdc1cdbbcd9fcd97cd93cd81cd67cd63cd5bcd57cd51cd49cd3fcd3dcd31cd25cd1fcd15cd09cce9cce5ccd1cca7cca3cc9bcc91cc8bcc89cc61cc59cc4dcc43cc41cc2bcc23cc1dcc19cc0dcbffcbe9cbddcbd7cbd5cbd1cbc3cbb9cbb3cb9fcb99cb87cb71cb65cb63cb59cb53cb3bcb35cb29cb17cb09cb05cb03caedcae5cad9cac9cac3cabbcab5ca9fca9dca93ca8dca7fca75ca73ca69ca5bca55ca4bca39ca37ca25ca09ca07ca01c9ebc9e3c9dfc9d9c9cbc9bfc9b5c9afc99dc997c98fc989c97dc979c96bc95fc953c941c93dc937c92fc91fc919c917c911c905c8f9c8efc8edc8e7c8e3c8ddc8dbc8d5c8cfc8b7c8a1c895c893c88fc88dc881c86bc857c853c83fc839c829c827c81dc811c803c7ffc7fdc7f9c7e1c7d5c7cfc7c1c7bdc7bbc7a5c77fc775c773c767c763c757c739c731c72dc71bc719c70dc707c6f1c6ebc6ddc6cdc6cbc6b9c6b3c6a9c6a1c697c691c685c665c659c655c64fc641c635c623c613c5fbc5efc5dbc5d7c5c3c5a7c5a1c59fc59bc595c577c575c56fc56bc55fc551c547c541c51dc51bc509c4f7c4f1c4ebc4d3c4cfc4c9c4bbc4b7c4a5c49dc499c491c487c473c46fc461c457c455c437c433c42dc41fc401c3efc3e9c3e3c3d3c3d1c3cbc3c7c3bfc3b5c3adc3a7c39dc395c385c383c37fc371c367c365c34fc349c347c325c317c313c311c307c301c2ffc2e3c2d5c2cfc2bdc2b3c2a7c29fc293c28fc289c27dc27bc277c25dc253c24dc24bc23fc22fc221c211c205c203c1ffc1e7c1e1c1dbc1cdc1c3c1bdc197c18dc18bc181c17bc179c173c15bc149c145c137c133c12bc119c115c109c103c101c0f1c0efc0d9c0d7c0d3c0bbc0b5c0b3c09bc091c07fc07dc06dc065c047c03bc037c031c02fc029c019c013c011c005bff3bfe3bfe1bfddbfd5bfcfbfb9bfadbfa1bf93bf8dbf89bf87bf7bbf71bf6bbf5fbf5dbf4dbf39bf33bf0bbef9bef3bee7bee5bedbbed9becfbeb7beb5beb1bea9be9fbe93be8dbe8bbe7fbe79be75be6fbe5dbe5bbe27be25be21be15be09be07bdefbdebbde3bdd1bdcdbdbbbdb3bd9dbd9bbd95bd8fbd8bbd71bd6bbd67bd61bd5fbd59bd4fbd41bd35bd1dbd19bd17bd0dbcffbcf3bce1bcd5bcd1bcb9bcb7bcabbc99bc8fbc83bc77bc6fbc5dbc45bc41bc3bbc33bc23bc1dbc03bbf9bbf7bbedbbdbbbcfbbc9bbb1bb9dbb97bb91bb6dbb69bb61bb5bbb4fbb4bbb43bb3dbb2dbb27bb1fbb09bafdbaf1bae3baddbacbbac1babfbab5baafbaa3baa1ba7fba7dba79ba65ba61ba5fba55ba53ba41ba2bba29ba25ba17ba0dba07b9f9b9efb9e7b9ddb9d1b9cbb9b7b9adb9a7b9a1b999b993b98db989b983b963b951b947b93bb939b92fb91db91bb915b903b8f9b8f7b8ebb8d5b8cdb8c7b8c1b8bdb8b7b8afb8a5b893b885b875b867b855b839b82db82bb827b821b819b813b80fb807b7f5b7efb7d3b7d1b7cbb7c1b7a9b795b791b76db755b747b735b729b71db713b70db705b6efb6edb6e3b6e1b6dbb6d7b6b3b6b1b6a5b69fb69bb687b683b66fb663b65fb659b657b647b639b633b62fb629b61bb609b5ffb5fdb5edb5e7b5dfb5d5b5bbb5afb5abb5a3b599b58db587b579b573b56fb569b567b54bb53fb52db50fb50db501b4f7b4e5b4e3b4ddb4c7b4c1b4bfb4b5b49db495b48bb477b46bb467b465b45bb449b443b43db435b417b413b40db40bb3f9b3edb3e3b3e1b3cbb3c5b3a5b39bb393b387b381b37db377b345b33fb32db327b31db311b309b303b2ffb2fdb2f9b2d3b2c7b2c3b2bdb2b7b2a9b28bb281b27bb26db269b263b25bb249b23fb22db21fb215b213b201b1f5b1f1b1e5b1ddb1d3b1bfb1b9b1b3b1a9b17fb179b173b165b15bb14db141b131b11fb11db119b111b107b105b0fbb0edb0e9b0e1b0cfb0cbb0bfb0b1b08db087b07db07bb069b053b051b04bb047b041b03fb01bb015b005affdafd5afcfafbbafb7afabafa3af9faf99af8baf7faf75af6daf5daf57af4faf43af33af2baf27af13af09aefdaef5aee9aee5aee3aed1aec5aeb9aea7ae9dae9bae8fae8bae71ae6bae67ae61ae59ae4fae4dae49ae2bae23ae13ae05adffadf9adf5adf3ade7addbadd5add1adcbadc3ada5ada1ad81ad65ad5fad5dad53ad45ad3fad05acf9acf7acf1acedacebace7ace1acd9acbdacafacabaca9ac9dac93ac8bac7fac63ac61ac5bac57ac4fac45ac39ac37ac27ac1bac15ac09abfdabfbabf5abf1abddabd7abd3abc5abc1abbbabb9abafaba7ab9dab89ab73ab71ab5bab4dab19ab11ab0dab0bab07ab05ab01aaefaae9aac9aac5aabfaaabaa95aa8daa83aa81aa71aa6baa5daa59aa57aa4daa47aa3baa39aa35aa17aa15a9fda9eba9dfa9d9a9c1a9bba9b1a9a3a993a98ba987a985a97fa943a939a937a931a91ba913a907a8fda8e5a8d7a8c7a8c1a8b5a8a9a897a88fa87da86da85fa855a83ba837a82ba829a81da80ba805a7fba7eda7e3a7d7a7d1a7c9a7bfa7b9a7b1a7aba795a793a76fa76ba765a759a757a74da745a72da729a723a715a70fa6ffa6f7a6f1a6e7a6dfa6d5a6cfa6cda6c9a6c1a6bba6b5a6aba699a693a691a673a65da651a64ba649a63da625a60da603a5fba5f7a5e9a5e3a5dfa5dda5d9a5d3a5cba5c5a5c1a5a9a5a7a5a3a59da597a58ba585a577a56da561a55ba553a543a53ba535a52ba529a511a4ffa4f3a4efa4eda4e1a4d5a4d1a4cba4c5a4c3a4b9a4ada49ba493a475a469a463a459a457a44da43ba427a423a421a41da40fa3ffa3fda3f1a3e7a3e5a3e1a3dba3d5a3c7a3b7a3afa3a9a3a5a39fa397a387a37ba379a373a355a351a349a331a32ba321a31fa309a301a2f7a2d7a2d1a2c5a2bba2b3a2afa2a9a29ba295a291a28ba289a283a27da279a26ba24da247a243a231a22fa229a223a213a207a1fba1eda1e3a1c5a1c3a1b7a1ada1aba1a5a18da187a17da175a153a141a135a12fa129a11ba111a10fa10ba105a0fda0f3a0f1a0e5a0dfa0dba0d9a0c9a0bda0b7a0b5a0aba09da099a079a075a061a05ba057a04fa03fa039a033a021a00da0019ff59feb9fe59fdf9fc79fc19fb39faf9fa39f959f919f8f9f899f7d9f779f739f6d9f619f539f439f3b9f379f2f9f239f059efb9ef99ef59ebf9ebd9eb39ea19e959e8f9e879e819e6f9e5f9e539e519e479e3b9e339e2d9e279e239e179e0b9df19ded9deb9de79dc39da99da59d9f9d979d619d5b9d559d3d9d319d2d9d279d159d019cfd9cf19ce99ce39cd99cd79cc19cbf9cbb9caf9ca39c9d9c979c7f9c679c659c5f9c4d9c499c359c2f9c2b9c239c119c019bf99bdd9bcf9bcb9bc59bbd9bb79bb19ba79ba19b9f9b959b939b8d9b779b6f9b639b599b519b459b359b2f9b279b1d9b179aff9af79af39aeb9acf9ac79ac39ab79a9d9a919a8b9a7f9a759a619a579a559a4f9a4b9a259a1b9a139a0f99fb99f199e599d799cd99cb99c799bf99af99ad999b999599919985997d9953994999479941993d993b99319929991f9917990d98fb98f998f598e398dd98cf98c998c398bf98b998b198a7988798839881986f986b98519841983b982f98299815980b9809980597f797eb97d997d397cd97c397b797b197a597939787977f976f975d975b975197499743973997379733972b97259715970f970d96fd96fb96ef96e596d396d196cb96c196a996a796a1969d968f9665963d963b96359631962f961f95f995e995e395cf95bd95b995b795b195ad959f959b958f958995819575955f955d9557954b95399535952d9527952195179509950594e794e194c394b594a5949f9497947b946d946994679463944f944b9445943f94139409940193f793ef93e593dd93d793c793b593b393a793979395937393559343933d933b931f93199311930b930192f392e792d792d592cb92c592c392bf92b992ad92ab92a19299928d92879283927d92759271926b925792479241922f92219215920391f991f391f191ed91db91d991c991c191bd91bb919d91999185917b916791619151914f9145913d913391279113910390fd90e990df90c590c190b990af909d909b9095908b90859073906d9053904f90439041903b90379031902590239017900d90078ff98fef8fe18fd58fc98fb98fb78fb38fad8fab8f9f8f998f8d8f838f718f698f658f598f538f4b8f458f3f8f2d8f238f1d8f158eff8ef78eeb8ee78edb8ed38ecf8ec78ebd8eb18eaf8eab8e918e8d8e7f8e798e758e738e698e638e518e258e1f8e158e018df78df58ddf8dd98dd38dcb8dc58db58dad8da78d9b8d918d858d798d718d5f8d5b8d418d378d298d238d0d8d0b8d018cf38ce98ce38cdd8cc58cb18cad8cab8ca78c9f8c998c8f8c898c818c7b8c6f8c5d8c538c478c3b8c398c278c1d8c178c0b8bff8bfd8bf78be18bdb8bd98bd58bbb8baf8ba98ba38b938b918b5d8b578b218b138b0d8b098b078af58af18ad78ad18acd8acb8ac78ac18ab58ab38aa38a858a798a778a6d8a5f8a5b8a4f8a498a418a358a238a198a0b89ff89fb89f589ef89db89d189cf89c389b989b3899b89958981896389578951894d89458939892d89278923891b8911890b890988fd88f388ed88eb88d388cf88a5889388918885887b8867886188518843883d88378821881f881b8819880387f787dd87cb87c787c587bb87b387a987a1878f8785877f87778771876b875b875987478735872f872b871f871d871786f586ef86e986d786d186cf86c586c386b786b386a786a586998687867d86758663864d8641863f8639862f86218617860f860985ff85fd85f985eb85e185db85d585d385cd85b785a985a585a38587857b856f856d8563855d8551854f854b850d850984f784f184ef84e384cd84af84a984958491848b8483847784658461844f84478441843b8425842384138411840583ff83ed83e983e783dd83d783d583cb83b983b183a7838f836f83698365835d835783538351834d8341833f83358333832d83298321831b830b82fd82f982f182df82d582cf82c782bd82b582b1829382858281827b826f8261824f824982458243823f823382318225821f82158209820781df81c781bb81b381af81a7819d819b8189817f817d815f815981538143813b8131812f811d8119810d810580ff80f580e780e180db80d780cb80c980bd80ad80ab80a58095808f808d80778065804b80478041803f80238021801d8015800f800b80037fed7fcf7fcd7fc97fc37fb57faf7f8d7f877f797f6d7f637f617f5b7f4b7f437f3d7f397f337f317f197f157f137efb7ef77ef17eeb7edf7ed37ebb7eb97ead7ea77e9d7e9b7e917e7d7e797e737e717e6b7e677e617e557e477e437e417e357e2f7e2b7e297e057e017dfb7ded7de97dd57dcb7dbf7dbd7db77dad7d9f7d8f7d8d7d777d757d637d597d537d4d7d457d3f7d3b7d397d337d1d7d1b7d097d037cf77ced7ce57cdb7cd57ca37c937c8b7c817c737c697c677c497c377c317c1b7c197c077bfd7bf17bef7beb7be97bd37bc77bb37baf7ba97ba17b9b7b8b7b777b717b5f7b557b4f7b3b7b377b357b2b7b1d7b197b177b017af97af57aed7aa57aa17a9f7a9b7a937a7d7a697a657a5f7a597a577a4b7a2d7a277a237a1b7a157a117a0f7a0579ff79f779f379d979d579cf79cd79c979b779b179af79ab79a379937991797379697967795d7957794b793f7939792b79257907790178fb78e578dd78d978d378bf78ad78a178977895788b7885788378797877786d786178597853783d7835782b7825780777f977f377ef77e977e177d577cf77c577b977b377ad77a777817771775f775d7759774b77417735772d7721771d771b7705770376f176df76db76c376b776b5769f768b76857673766f766976637655763f763d7633762d7621760f760375fb75f575eb75e575d975d175bb75b975b575a775a1759d75977591758b75897577756b755f754d753d753b7525751f750774fb74e774e174dd74b974b774b174ab74a7749b748d7489747b746b745d7441743f7439742d741b741573f373e773e573df73c973c173bd73ab739f7393738d73857381737f7361735b7357733d732b7321730d730372fd72f572ef72e372d972d772cd72cb72c772b372a3729b7295728f727f72777271726772557243723b722f7225721972177211720771fb71f571ef71e171db71d171cb71c971c371ad71957187718371697163715f715d71597151713371217115710570ff70f970ed70e570cf70c770c370bb70ab70a57091708d708770797075706370577051704f703970337027701f7019700f6ffd6ff76ff56ff16fe96fe36fd76fd36fcd6fcb6fbf6fbb6fb56faf6fa36f9d6f9b6f8f6f856f836f7d6f796f656f616f536f4d6f3d6f2f6f1f6f176f116f0d6efb6ef96ef36ee96ee36ebf6ebd6e9f6e956e936e896e816e7b6e776e756e456e3b6e336e296e176e156e036df76ddb6dcf6dcd6dc36dc16db76db16da56d996d936d7f6d7b6d736d616d5d6d4f6d3f6d396d316d2b6d276d256d0f6d0d6cfd6cf56ceb6ccb6cc76cb36caf6ca96ca16c9b6c976c916c8f6c836c7d6c776c736c676c656c5f6c5b6c596c556c356c316c2b6c296c196c056bff6bef6be16bdb6bbf6bbd6b9f6b956b936b896b876b756b5f6b596b576b416b396b2d6b276b236b116b0f6b056ae76ae16ac96ac16aa36a936a916a8d6a876a7b6a756a696a676a4b6a3d6a376a2b6a0769f769e569e369df69d369c569c169bb69b569b369a36997698969836971696b6965694f694969476943692f69296917690d690b690168ff68ef68ed68e168d768d168c568bd68b1689f689968876871686b68696863685d68596857684d684b6845683f683b6839682d681768116809680367e567df67cd67c167bd67ab6791678567816779676f675b67516745673f673767316727671f67196713670366f566eb66e366d166cd66c566b966b5669b66976695668b6689667d66736661665b664d66476641663b66316629661d6607660165ff65fb65f365e365c565b965ad65a565a16593658f658d657d6571655f65576553654d654b653f6539652f65216511650b64f964f764f164db64c964c764c164ab64a3649f6493648d648564756467645d644f644964436439642b64276421641564096403640163f563ef63eb63e963d963c563c163b3637f637d63776371636d6367635f634f63436341632f631d6317630d630562ff62fb62e962dd62db62d762d562ad62a5629f629b6295628d62836265625f62536251624b6241623b62276221621d6217620961ff61f161e161cd61c961c761b5619d61936191618b61876179616f615b61576155614b6139612d611b6113610f610960f560e960df60d960cd60bf60bb60ad609d608560796073606b6065605f60536037602f602360115ffb5fe75fe35fd55fcf5fc55fbd5fb35fa15f995f955f7b5f775f655f635f5d5f575f475f3b5f355f335f275f115f095efd5ed95ebb5eb75eaf5ea55e9f5e8b5e855e755e735e695e575e495e455e395e315e2d5e2b5e275e215e1b5e135e0d5e075dfd5df15deb5ddd5dd75dd35dc75dc15db95dad5da95da35d955d795d6d5d675d655d5b5d555d4f5d475d415d3d5d315d195d175d135d0b5d055cf95ced5cdd5cd75cd15cc95cc35cbf5cbd5ca75c895c875c7d5c775c755c6f5c515c4d5c4b5c475c395c335c2f5c295c1d5c0f5c0b5c095c055bfd5bf35bf15beb5bd55bc95bb15ba35b975b875b795b675b4b5b495b3d5b2b5b255b1f5b195b0f5b015afd5afb5aef5ae55ad35abb5aa95aa35aa15a9d5a955a855a7f5a775a675a5b5a4d5a3b5a2f5a295a1f5a175a135a115a0d5a0159ff59f559f359ed59e959e359db59d159bd59b359b1599f59995989597b5975595d5957594d594b59455921591b5917590358ff58f958f158df58d558d358c758c158bd58b558ab58a958a35897588d587b5873586f586d585d585b5855582d582b58275815580f580d580357ef57e557d357d157c557b557af57a957a15789577d5777576d5761575f574d57475723571f5713570b57075705570156ff56f356e756d556b156ad569b568f568d5689568356755671566b565f565d564d564b563f56395633562f562356175615560f560b55fd55f355ed55e755d955c955b755b155a9559755855579556f55675563555b5551554f553d5539552b5527551b550d550754fd54f754eb54e954df54d154c554b354a9549d5491548f5471546d546b5461545f5455545354495441543b54375435541954135411540d53ff53fb53f553f353ef53e953db53b953ab539f53995395538f5387538353815363535d534b5347534553415323531d531552ff52eb52e552db52c952c752c352bb52b152ab52a5529d5297529352815273526d5261524b524552435227521f521b521952155213520951f751f551e351df51d351cb51c151b951a751a351a15197518f5189517951715149514751355125512351175111510d510b510750fb50ef50ed50e350d550c950b750a1509f5093508350775071505350475045503f50355029501d501b50034fff4ffd4fdb4fd94fcf4fbb4fb74faf4fa94fa54f914f874f854f814f7b4f754f6d4f674f634f494f3f4f2d4f254f194f094f074efb4ee94ed74ed14ecd4ec14eb54eb34eaf4ea14e9b4e954e914e8b4e854e794e674e5f4e534e4f4e3d4e374e354e2b4e1d4e194e174e0b4e054dfb4df94ded4de14dd74dcf4dc94db34db14d9b4d954d8d4d834d814d6b4d654d594d514d414d334d2f4d294d274d1b4d0f4d054cfd4cf34cf14ce74ce14ccd4c994c934c8d4c7f4c794c734c674c614c574c554c4b4c334c2d4c214c1b4c154c0f4c0d4c074c014bf74bf14be94be54be34bdf4bdd4bd94bcb4bbf4bbb4bb54bb34bad4b854b774b6d4b654b594b494b434b3b4b314b254b1f4b134b0d4b0b4b074aef4aed4adb4ad54ac54ac34ab14a8f4a894a874a814a7d4a6b4a5d4a574a454a414a394a234a1d4a0f4a0349e749e549e149df49d349b549ab49974973496d4969496349554945493d4937492b491f4919490d490348f748ef48e548cd48b948a1489b48974879486d486b485b485948554847483d4831481d48194813480b4807480147fb47ed47e147dd47cb47c347bf47b147a54799478947874783477d4771476f475d4751474d474b47394735472f472947234717470f470546f946e546df46d546d346cf46c946c746b146a9469d468d468b4681467f467b4679465d46454643463d4639463346274625461346094603460145f745f545ef45e345d945c745bb45af45ad45a3458f457f457d4577456145554553454945414531452b45134511450544fb44f944db44d744c944bf44bd44ad44ab44a544a1448f4483446f4465445944534451444b4445443f443b442944234417440b440943f943f143ed43eb43e743e143cf43c743bd43b543af43a943a54393438d438b43694357434f43394337433343274325431f430f430742f142e342dd42d342cb42c542b5429d42974291428942854283427d42734261425b425542534243422f42294223421f42194207420541f941f341ef41e741cb41bf41bd41b741ab4193417b4177416b41654159413f413b41354133412141154111410b410940f940f740eb40df40db40bd40b740b140a940a340914087406d40674061405d40454043403f4031402b40254021401b3ffd3ff13feb3fe93fdd3fd33fcd3fbf3fad3f913f8b3f7d3f793f673f653f5f3f593f413f3d3f3b3f373f0d3f0b3eff3eef3ee73ee13edb3ed73ec93ec53ec33ebf3ebd3eb93ea13e873e813e773e653e633e573e413e333e2f3e293e233e1d3e113e0f3e093e053df33dcf3dc93dc13dbb3db53daf3dab3d9d3d973d913d853d7b3d793d753d733d6f3d433d3f3d373d333d2d3d213d1f3d1b3d193d0d3d033cf73cf13cdf3cdd3cd13cc73cbf3cb53ca73c973c893c853c713c6b3c653c5b3c533c4f3c433c353c293c1f3c173c113c0d3c013bff3bf53be33be13bd73bd13bcb3bc33bb93bb73bad3ba73ba53b9f3b9b3b893b813b7b3b713b5f3b593b533b453b393b2d3b233b213b1b3b113b033afd3af33aeb3ae53ae13ad53acd3ab73aa93aa53a873a793a6d3a673a633a5b3a513a4b3a313a2b3a273a1f3a153a133a0339fb39ef39eb39e539dd39cd39bf39bb39b339af39a739a1399b39953991398b3983397d3979396b395b394d3941393d392f392939253923391d390138ff38e338e138dd38d738d538cf38c938c538b738a73899388f387d3871386f3865385f38573853384b38473841383538333821380b380537f737f337f137df37d537c937ab37a937a3378d377f37753761375d374f37493745373f371b37073703370136f736e936e336d136cd36bb36b936af36ad368f368b366d366b366136593653364f364d363b363736353631362336113607360535ef35e735dd35d535c335bf35bd35b735a1359b3599358f358d3581357d357b35773571356f356535513541353b3533352d351d3517350934ff34f134e134d334c934bb34af34a5349d34973491348b3481346d346934633457345534453437341b34193413340f340133fd33f133eb33d333cb33c133b933ad33a333a13383337f33793373336b3367335f335b334733413335332f332b3325330732f932f332ed32e932d132cf32cb32c932b732b332ad32a7329f3299328d327b32773275326f326b3263325d325932353229321d32173215320931ff31f731ed31db31d531c731c331b131a9319f31993191317f3173316d31673161315d314b314531433139312d3127312131193109310330fd30fb30ef30e530df30d730d130cb30c730bf30b930a930a3309530913085307d307930713067305b30593055303b303730293023300d30012ff92ff52fed2fe72fdd2fdb2fd12fcf2fc32fb32fab2fa52f832f812f7d2f752f6f2f572f512f4d2f4b2f452f412f292f272f112f0b2f092f052eeb2ee72ed32ecd2ec32ec12eb72eb12ea52ea32e9d2e972e932e852e7f2e792e6f2e5b2e572e3f2e392e372e332e2d2e252e1f2e192e0d2e072e032e012ddf2dd32dc72dc52db52db32da92da12d9d2d892d712d652d612d4d2d492d432d3b2d1f2d1d2d072cff2cef2ce92ce32ce12cdb2ccf2ccb2cb72cb32cad2c9f2c932c872c812c772c692c592c572c412c392c352c2f2c232c172c0f2c092bfd2bf92bf32beb2be72bcd2bbd2ba92ba52ba32b992b972b8d2b7b2b6f2b6d2b692b552b4f2b4b2b3f2b3d2b332b312b272b132afb2af12aeb2ae32add2acd2ac52abb2ab92a9d2a972a8b2a892a832a732a6d2a6b2a652a5f2a552a4f2a2f2a252a1d2a132a0129f329ed29e929e329d729d529c329bf29ab29a729a1299b298f298729832975296f29692965295d2947293f2923292129112905290328f728ed28df28db28d928d528c128bd28bb289f28972881287528672861285d285b28512849283f283d28312821281f281b2813280d2807280327ef27e327d127c527c127b927b327af27a7279d279b2795277f27772773276d276b275f27552753274d273727352719271726f526ef26dd26d526cb26c926c326b326ad269f269b268f26832681267b266f2669266526592653264b263f263b2635262926272615260f260b260525f925f725e125d925cf25cd25bd25b125ab259f259d25972593258d25812573254f254b2543253d25312527251925132507250124fb24f724f524df24dd24d924d724cd24cb24c524bb24b524af24a1249b2485247f247d2479246b2467245f244d24432441243d242924192417240b240523f923f323ef23e323dd23d523c923c523bf23b123ad23a72395238f2383236b2363235923532351234523352333232f23292327230b2309230322f722ed22e522e122db22bd22b722a3229f229d229122872285227f2275227322672263224f224b22392231222b22252221221b220f2209220321fb21f521f121e921e521dd21d721c721c121b521b321af21a1219721952185217d2173215f215b2159214f2149214121352113210d20ff20fb20ef20ed20e720e320c520c320b920b120ab20a12089207d2077206920652063205f2051204d20472033202d20292027201d201b20111fff1ff31feb1fe71fe11fd31fbb1fb51faf1fa51f9d1f991f971f911f851f7b1f751f671f511f4b1f491f391f1b1f0f1f0d1f011efd1ef71eef1ee31edd1ecb1ec71ec51ec11ebb1ead1ea11e951e8f1e891e711e6d1e4f1e4d1e491e3d1e2f1e2b1e251e171e131e0b1e071e011df91df51de11ddb1dd71dc51db71db31da71da51d9f1d991d951d891d871d7d1d7b1d751d711d691d631d5d1d531d4b1d411d3f1d391d351d231d211d1b1d091cf91cf31ce11cc91cb71cb51ca51ca31c991c8d1c8b1c811c731c551c4f1c4b1c451c3d1c331c2d1c2b1c271c191c131c091bf71bef1bd91bd71bd11bc51bbf1ba71b9d1b911b831b7f1b731b6b1b651b591b551b4f1b471b411b3b1b371b311b2f1b251b231b051aff1afb1af31ae31ad71ad51acf1ac91ab91ab11aad1aab1aa71a931a891a871a7d1a7b1a6b1a691a511a4d1a3f1a351a2f1a2d1a231a211a171a111a051a0319fd19ed19db19cf19c719b519b119ab19a919a319991997199319811979195b19511949194519331931191b191518fd18f518eb18e518df18d918d718d118c718c118b918b318ad18a7189d189b188f1885187f187d1877187118671855184d18491843183b18371835181d1813180717ff17f517f317e917e117d517cb17c917bf17b917b317a5179f179b1795178d177b17771763175d1741173317271723170f170916f916f716ed16eb16e516e116db16d916d316cf16c316bd16b516af16a9169f169716931675166f166d16691655164f1645163d163916331625161b161916151613160f1609160715f715d715cd15c515c115bb15b5159b15971591158f1583157f157d156b15671565155f154915431541153d1537152b15291525151f15171511150b150514e714e314d514cb14bd14b714b114a1149f1499148d14751471146f146b1459144d1445143b1433142f1421141b13ff13f913f313ed13eb13df13d913d513c313bb13af139f139d13931391138b13871381137b136d13691367135d1357134f1349134513431337132d13271319130d130712fd12df12d112cd12c112bf12b912b512b312af1297128f127d127912731271125f12531247124112371231122b12291223121f121d120d11fb11f511ef11e711d711d111c511c311ab11a711a511a1119b118d11831181116f11691163115f1159114711451139112d11271115110b110510fd10f310f110e710c910c110bb10b110af10a510a3109d1093109110871085107b1079107310691051103f103d1039102b10251021101f100f10030ffd0ffb0fef0fe90fd90fd30fd10fbb0fb50fb30fad0fa70fa30fa10f950f7f0f6b0f670f5b0f590f530f4f0f4d0f470f430f310f290f250f170f0d0f0b0f070ef90eef0eed0edb0ed50ed10ec30eb90eb70eb10e9b0e950e8f0e870e7d0e750e710e6b0e5d0e590e570e4b0e3b0e350e2f0e270e210e1d0e170e090dff0dfd0df30de70de50ddb0dd50dd30dcd0dc90dc70dbd0db70dab0da30d8d0d8b0d870d850d810d790d690d550d4f0d3f0d3d0d2d0d2b0d210d1f0d130d0f0d030d010cfb0cf70cf10ceb0ce50ce30cc70cbb0cb90cb50cb30c9d0c950c910c890c830c770c730c6d0c610c5f0c5b0c410c310c2f0c250c110c0b0c070bfb0bf50be90be10bdd0bcf0bcb0bc30bb90bb70b9b0b990b930b8d0b890b7b0b6f0b650b5d0b570b510b470b3f0b2d0b290b230b1b0b150b110b030af30af10aed0ae70ae50ad90acf0ac10abd0ab50aab0aa90a9f0a990a970a930a8b0a850a810a7f0a7b0a750a6f0a670a630a610a570a490a3d0a390a310a210a1f0a1309fd09f709f509ef09eb09e309d909c709ad09a909a3099b098f0989098509770971096b095f09590955094f094d094909430935092f092b09250923091d0907090508f908f508ef08e908e108dd08db08cb08c308bf08bd08ad08a5089f089b088308710869085f085d0859085308510841083f083308290827082308210815080f080507f707ed07eb07e107db07d307cf07cd07c907c307bb07b5079f079d078d078b07790773076d0761075707550751074f074b074507370727071f0713070906fd06fb06f706f106df06d906d306cd06c506bb06b906ad06a306a1069d06850683067f06790665065b06550653064d064906470641063d062f062b0623061f06170611060d060705fb05f305e705db05d505d105cf05cb05c905bf05b305ad05ab05a7059f059905950593058f058105770565055d05570551052f05290527051b051705150511050b0509050304ff04fd04eb04e104d504cf04cd04c704c104bd04b104a904a3049d0493048b0481047f04690463045d0455044f044904450443043f042d04270425041b0419040f0409040703fd03fb03f503f103e503df03d703d103cb03c703b903b303ad03a903a10397038f038b037703730371036d035f035b035903550347033d033b03370335032b0329031d03130305030102f902f502ef02e702e302dd02d702cf02c502bd02b302ab02a502a102950293028d0287028302810277026b02690265025f025902570251024b0241023b02390233022d0223021d020b020901fd01f701f301eb01e701df01d301cf01cd01c901c101bb01b701b101af01a501a301990191018d0185017f017b0175016f01670161015d015b0151014b013d0139013701330125011b01190115010f010d0107010100fb00f100ef00e900e500e300df00d300c700c500c100bf00b500b300ad00a700a3009d00970095008b00890083007f0071006d006b00670065006100590053004f004900470043003d003b0035002f002b00290025001f001d001700130011000d000b (Nat.mul i 16)) 65535
private def m := 6539

private lemma offset {q s i : ℕ} (hq : Odd q) (hd : q ∣ 2*(s+i)+1) :
    q ∣ skip s q + i := by
  let u := (q+1)/2
  have hu : 2*u = q+1 := by obtain ⟨k,hk⟩ := hq;unfold u;omega
  have he : (2*(s+i)+1)*u = s+u+i + q*(s+i) := by
    calc
      _ = (s+i)*(2*u) + u := by ring
      _ = _ := by rw [hu];ring
  have h := dvd_mul_of_dvd_left hd u
  rw [he,Nat.dvd_add_left (dvd_mul_right q _)] at h
  have hs : skip s q = (s+u)%q := by
    change (s+((q+1) >>> 1))%q = _
    rw [Nat.shiftRight_eq_div_pow]
  rw [hs]
  exact Nat.modEq_zero_iff_dvd.mp
    (((Nat.mod_modEq (s+u) q).add_right i).trans h.modEq_zero_nat)

private lemma space {q : ℕ} (hq : 0 < q) : W + q ≤ q * 2^depth q := by
  have h : W/q+1 < 2^depth q := by
    rw [depth,Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by decide) _
  have ht := Nat.mul_le_mul_left q (show W/q + 1 + 1 ≤ 2^depth q from h)
  rw [Nat.mul_succ,Nat.mul_succ] at ht
  have := Nat.mod_add_div W q
  have := Nat.mod_lt W hq
  omega

private lemma one_period {q h i : ℕ} (hh : h < q) (hi : i < q)
    (hd : q ∣ h+i) : first q h = i := by
  have ht : h+i = 0 ∨ h+i = q := by
    obtain ⟨m,he⟩ := hd
    have hm : m < 2 := by
      by_contra! hn
      have := Nat.mul_le_mul_left q hn
      omega
    interval_cases m <;> simp_all
  by_cases hx : h = 0
  · rw [first,Nat.beq_eq.mpr hx,cond_true]
    omega
  rw [first,show Nat.beq h 0 = false by simp [← Bool.not_eq_true,Nat.beq_eq,hx],cond_false]
  change q-h = i
  omega

private lemma plug_ok {s q v i : ℕ} (hi : i < W)
    (h : v.testBit i = true ∨ (Odd q ∧ q ∣ 2*(s+i)+1)) :
    (plug s q v).testBit i = true := by
  rcases h with h|⟨ho,hd⟩
  · cases h₁ : Nat.ble W q <;> cases h₂ : Nat.blt (first q (skip s q)) W <;>
      simp only [plug,h₁,h₂,cond_true,cond_false,Nat.testBit_or,h,Bool.or_true]
  have hq : 0 < q := by obtain ⟨m,hm⟩ := ho;omega
  have hb : skip s q < q := Nat.mod_lt _ hq
  have hs := offset ho hd
  by_cases ht : W ≤ q
  · have he := one_period hb (hi.trans_le ht) hs
    simp only [plug,Nat.ble_eq.mpr ht,cond_true,he,Nat.blt_eq.mpr hi]
    change ((1 <<< i) ||| v).testBit i = true
    simp [Nat.shiftLeft_eq]
  rw [plug,show Nat.ble W q = false by simp [← Bool.not_eq_true,Nat.ble_eq,ht],cond_false]
  change (((rep q (depth q)) >>> (skip s q)) ||| v).testBit i = true
  rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight,rep_bits _ _ _ hq]
  have := space hq
  exact Or.inl ⟨by omega,hs⟩

private lemma mask_ok {s i n : ℕ} {f : ℕ → ℕ} (hi : i < W)
    (h : ∃ j < n, Odd (f j * f j) ∧ f j * f j ∣ 2*(s+i)+1) :
    (mask f s n).testBit i = true := by
  induction n with
  | zero => obtain ⟨j,hj,_⟩ := h;omega
  | succ n ih =>
    change (plug s (f n*f n) (mask f s n)).testBit i = true
    apply plug_ok hi
    obtain ⟨j,hj,hj'⟩ := h
    by_cases he : j = n
    · subst j
      exact Or.inr hj'
    exact Or.inl (ih ⟨j,by omega,hj'⟩)

private lemma base_bit {j : ℕ} (hj : j < D) : limit.testBit j = true := by
  change ((1 <<< D) - 1 : ℕ).testBit j = true
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hj

private lemma threshold_ok {g : ℕ → Bool} {j x n r : ℕ} (hj : j < D)
    (h : ∀ i < n, g i = true → x.testBit (32768-2^i+j) = true)
    (hr : r ≤ (List.range n).countP g) : (threshold x n r).testBit j = true := by
  induction n generalizing r with
  | zero =>
    simp at hr
    subst r
    exact base_bit hj
  | succ n ih =>
    cases r with
    | zero => exact base_bit hj
    | succ r =>
      change ((threshold x n (r+1)) ||| ((threshold x n r) &&&
        (x >>> (32768-(1 <<< n))))).testBit j = true
      rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true,
        Nat.testBit_shiftRight,Nat.shiftLeft_eq,one_mul]
      have he := fun i (hi : i < n) => h i (by omega)
      by_cases hs : g n = true
      · simp [List.range_succ,hs] at hr
        exact Or.inr ⟨ih he hr,h n (by omega) hs⟩
      simp [List.range_succ,hs] at hr
      exact Or.inl (ih he hr)

-- It suffices to check that each gap in the sorted list has no prime in it.
-- The final endpoint is 65535, and need not itself be a prime.
private def excluded (p : ℕ) : Bool :=
  if p ≤ 256 then decide (¬p.Prime) else !(Nat.beq (Nat.gcd p (Nat.factorial 256)) 1)

private lemma includePrime {p : ℕ} (hp : p.Prime) : excluded p = false := by
  by_cases h : p ≤ 256
  · simp [excluded,h,hp]
  have h₁ := hp.coprime_iff_not_dvd.mpr (mt hp.dvd_factorial.mp h)
  simp [excluded,h,h₁.gcd_eq_one]

private def gap (b : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => excluded (b+i+1) && gap b i

private lemma gap_ok {b k p : ℕ} (h : gap b k = true) (hp : p.Prime) (h₁ : b < p) :
    b+k < p := by
  induction k with
  | zero => simpa using h₁
  | succ k ih =>
    rw [gap,Bool.and_eq_true] at h
    have hl := ih h.2
    by_contra! hu
    rw [show b+k+1 = p by omega,includePrime hp] at h
    cases h.1

private def prev (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 10
  | i+1 => f i

private def listed (f : ℕ → ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => gap (prev f i) (f i - prev f i - 1) && listed f i

private lemma listed_ok {f : ℕ → ℕ} {n p : ℕ} (h : listed f n = true)
    (hp : p.Prime) (h₁ : 11 ≤ p) (h₂ : p ≤ prev f n) :
    ∃ i < n, f i = p := by
  induction n with
  | zero => simp only [prev] at h₂;omega
  | succ n ih =>
    rw [listed,Bool.and_eq_true] at h
    rw [prev] at h₂
    by_cases hl : p ≤ prev f n
    · obtain ⟨i,hi,he⟩ := ih h.2 hl
      exact ⟨i,by omega,he⟩
    have := gap_ok h.1 hp (by omega)
    exact ⟨n,by omega,by omega⟩

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 24000 in
private lemma allPrimes {p : ℕ} (hp : p.Prime) (h₁ : 11 ≤ p) (h₂ : p < 65536) :
    ∃ i < m, primes i = p := by
  apply listed_ok (by decide +kernel : listed primes m = true) hp h₁
  rw [show prev primes m = 65535 by decide +kernel]
  omega

private noncomputable def bad (n i : ℕ) : Bool :=
  decide (∃ p : ℕ, p.Prime ∧ 11 ≤ p ∧ p * p ∣ n - 2 ^ (i+1))

private lemma excludes {n j s i : ℕ} (hj : j < D)
    (he : n = 2*(D*s+32768+j)+1) (hu : n < 2^32)
    (hi : i < 16) (hb : bad n i = true) :
    (mask primes (D*s) m).testBit (32768-2^i+j) = true := by
  have hx : 2^i ≤ 32768 := Nat.pow_le_pow_right (by decide) (by omega : i ≤ 15)
  have hx' : 32768-2^i ≤ 32768 := Nat.sub_le _ _
  have hw : 32768-2^i+j < W := by unfold D at hj;unfold W;omega
  have he' : n - 2^(i+1) = 2*(D*s+(32768-2^i+j))+1 := by rw [pow_succ];omega
  unfold bad at hb
  obtain ⟨p,hp,hp',hpd⟩ := of_decide_eq_true hb
  have hp₁ : p < 65536 := by
    have h₁ := Nat.le_of_dvd (show 0 < n - 2^(i+1) by omega) hpd
    have hle₁ := h₁.trans (Nat.sub_le _ _)
    by_contra! hle
    have := Nat.mul_le_mul hle hle
    omega
  obtain ⟨a,ha,hp₂⟩ := allPrimes hp hp' hp₁
  have ho := hp.odd_of_ne_two (by omega)
  apply mask_ok hw
  refine ⟨a,ha,?_⟩
  rw [hp₂,← he']
  exact ⟨ho.mul ho,hpd⟩

private lemma batch_ok {f : ℕ → ℕ} {d t k : ℕ} (h : batch f d t k = true) :
    ∀ s, t ≤ s → s < t+k → clear f d s = true := by
  induction k with
  | zero => intro s hl hu;omega
  | succ k ih =>
    rw [batch,Bool.and_eq_true] at h
    intro s hl hu
    by_cases hs : s = t+k
    · exact hs.symm ▸ h.1
    exact ih h.2 s hl (by omega)

private def rangeOK (a b : ℕ) : Prop :=
  ∀ s, a ≤ s → s < b → clear primes m s = true

private lemma join {a b c : ℕ} (h : rangeOK a b) (h' : rangeOK b c) :
    rangeOK a c := by
  intro s hl hu
  by_cases hs : s < b
  · exact h s hl hs
  exact h' s (by omega) hu

private lemma interval (t k : ℕ) (h : batch primes m t k = true) :
    rangeOK t (t+k) := batch_ok h

private lemma upper (checked : rangeOK 0 512) (n : ℕ) (ho : Odd n) (hl : 2^16 < n)
    (hu : n < 2^32) : (List.range 16).countP (bad n) ≤ 8 := by
  obtain ⟨l,he⟩ := ho
  let s := (l-32768)/4194304
  let j := (l-32768)%4194304
  have hj : j < D := by unfold j D;omega
  have hs : s < 512 := by unfold s;omega
  have hn : n = 2*(D*s+32768+j)+1 := by unfold D s j;omega
  have h := checked s (Nat.zero_le s) hs
  rw [clear,Nat.beq_eq] at h
  change threshold (mask primes (D*s) m) 16 9 = 0 at h
  by_contra! hc
  have hb : (threshold (mask primes (D*s) m) 16 9).testBit j = true :=
    threshold_ok hj (fun i hi => excludes hj hn hu hi) hc
  rw [h] at hb
  simp at hb

private def primeChoice (i : ℕ) : ℕ :=
  [0,19,0,23,11,0,0,0,37,0,0,17,163,0,13,107][i]?.getD 0

private def witness (i : ℕ) : Bool :=
  let p := primeChoice i
  decide (p.Prime ∧ 11 ≤ p ∧ p*p ∣ 3530948585 - 2^(i+1))

private lemma attained : 8 ≤ (List.range 16).countP (bad 3530948585) := by
  have h : 8 ≤ (List.range 16).countP witness := by decide +kernel
  refine h.trans (List.countP_mono_left ?_)
  intro i _ hi
  unfold witness at hi
  unfold bad
  exact decide_eq_true ⟨primeChoice i,of_decide_eq_true hi⟩

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 30000 in
private lemma verified0 : rangeOK 0 256 :=
  (join (join (join (join (join (join (join
    (interval 0 2 (by decide +kernel))
    (interval 2 2 (by decide +kernel))) (join
    (interval 4 2 (by decide +kernel))
    (interval 6 2 (by decide +kernel)))) (join (join
    (interval 8 2 (by decide +kernel))
    (interval 10 2 (by decide +kernel))) (join
    (interval 12 2 (by decide +kernel))
    (interval 14 2 (by decide +kernel))))) (join (join (join
    (interval 16 2 (by decide +kernel))
    (interval 18 2 (by decide +kernel))) (join
    (interval 20 2 (by decide +kernel))
    (interval 22 2 (by decide +kernel)))) (join (join
    (interval 24 2 (by decide +kernel))
    (interval 26 2 (by decide +kernel))) (join
    (interval 28 2 (by decide +kernel))
    (interval 30 2 (by decide +kernel)))))) (join (join (join (join
    (interval 32 2 (by decide +kernel))
    (interval 34 2 (by decide +kernel))) (join
    (interval 36 2 (by decide +kernel))
    (interval 38 2 (by decide +kernel)))) (join (join
    (interval 40 2 (by decide +kernel))
    (interval 42 2 (by decide +kernel))) (join
    (interval 44 2 (by decide +kernel))
    (interval 46 2 (by decide +kernel))))) (join (join (join
    (interval 48 2 (by decide +kernel))
    (interval 50 2 (by decide +kernel))) (join
    (interval 52 2 (by decide +kernel))
    (interval 54 2 (by decide +kernel)))) (join (join
    (interval 56 2 (by decide +kernel))
    (interval 58 2 (by decide +kernel))) (join
    (interval 60 2 (by decide +kernel))
    (interval 62 2 (by decide +kernel))))))) (join (join (join (join (join
    (interval 64 2 (by decide +kernel))
    (interval 66 2 (by decide +kernel))) (join
    (interval 68 2 (by decide +kernel))
    (interval 70 2 (by decide +kernel)))) (join (join
    (interval 72 2 (by decide +kernel))
    (interval 74 2 (by decide +kernel))) (join
    (interval 76 2 (by decide +kernel))
    (interval 78 2 (by decide +kernel))))) (join (join (join
    (interval 80 2 (by decide +kernel))
    (interval 82 2 (by decide +kernel))) (join
    (interval 84 2 (by decide +kernel))
    (interval 86 2 (by decide +kernel)))) (join (join
    (interval 88 2 (by decide +kernel))
    (interval 90 2 (by decide +kernel))) (join
    (interval 92 2 (by decide +kernel))
    (interval 94 2 (by decide +kernel)))))) (join (join (join (join
    (interval 96 2 (by decide +kernel))
    (interval 98 2 (by decide +kernel))) (join
    (interval 100 2 (by decide +kernel))
    (interval 102 2 (by decide +kernel)))) (join (join
    (interval 104 2 (by decide +kernel))
    (interval 106 2 (by decide +kernel))) (join
    (interval 108 2 (by decide +kernel))
    (interval 110 2 (by decide +kernel))))) (join (join (join
    (interval 112 2 (by decide +kernel))
    (interval 114 2 (by decide +kernel))) (join
    (interval 116 2 (by decide +kernel))
    (interval 118 2 (by decide +kernel)))) (join (join
    (interval 120 2 (by decide +kernel))
    (interval 122 2 (by decide +kernel))) (join
    (interval 124 2 (by decide +kernel))
    (interval 126 2 (by decide +kernel)))))))) (join (join (join (join (join (join
    (interval 128 2 (by decide +kernel))
    (interval 130 2 (by decide +kernel))) (join
    (interval 132 2 (by decide +kernel))
    (interval 134 2 (by decide +kernel)))) (join (join
    (interval 136 2 (by decide +kernel))
    (interval 138 2 (by decide +kernel))) (join
    (interval 140 2 (by decide +kernel))
    (interval 142 2 (by decide +kernel))))) (join (join (join
    (interval 144 2 (by decide +kernel))
    (interval 146 2 (by decide +kernel))) (join
    (interval 148 2 (by decide +kernel))
    (interval 150 2 (by decide +kernel)))) (join (join
    (interval 152 2 (by decide +kernel))
    (interval 154 2 (by decide +kernel))) (join
    (interval 156 2 (by decide +kernel))
    (interval 158 2 (by decide +kernel)))))) (join (join (join (join
    (interval 160 2 (by decide +kernel))
    (interval 162 2 (by decide +kernel))) (join
    (interval 164 2 (by decide +kernel))
    (interval 166 2 (by decide +kernel)))) (join (join
    (interval 168 2 (by decide +kernel))
    (interval 170 2 (by decide +kernel))) (join
    (interval 172 2 (by decide +kernel))
    (interval 174 2 (by decide +kernel))))) (join (join (join
    (interval 176 2 (by decide +kernel))
    (interval 178 2 (by decide +kernel))) (join
    (interval 180 2 (by decide +kernel))
    (interval 182 2 (by decide +kernel)))) (join (join
    (interval 184 2 (by decide +kernel))
    (interval 186 2 (by decide +kernel))) (join
    (interval 188 2 (by decide +kernel))
    (interval 190 2 (by decide +kernel))))))) (join (join (join (join (join
    (interval 192 2 (by decide +kernel))
    (interval 194 2 (by decide +kernel))) (join
    (interval 196 2 (by decide +kernel))
    (interval 198 2 (by decide +kernel)))) (join (join
    (interval 200 2 (by decide +kernel))
    (interval 202 2 (by decide +kernel))) (join
    (interval 204 2 (by decide +kernel))
    (interval 206 2 (by decide +kernel))))) (join (join (join
    (interval 208 2 (by decide +kernel))
    (interval 210 2 (by decide +kernel))) (join
    (interval 212 2 (by decide +kernel))
    (interval 214 2 (by decide +kernel)))) (join (join
    (interval 216 2 (by decide +kernel))
    (interval 218 2 (by decide +kernel))) (join
    (interval 220 2 (by decide +kernel))
    (interval 222 2 (by decide +kernel)))))) (join (join (join (join
    (interval 224 2 (by decide +kernel))
    (interval 226 2 (by decide +kernel))) (join
    (interval 228 2 (by decide +kernel))
    (interval 230 2 (by decide +kernel)))) (join (join
    (interval 232 2 (by decide +kernel))
    (interval 234 2 (by decide +kernel))) (join
    (interval 236 2 (by decide +kernel))
    (interval 238 2 (by decide +kernel))))) (join (join (join
    (interval 240 2 (by decide +kernel))
    (interval 242 2 (by decide +kernel))) (join
    (interval 244 2 (by decide +kernel))
    (interval 246 2 (by decide +kernel)))) (join (join
    (interval 248 2 (by decide +kernel))
    (interval 250 2 (by decide +kernel))) (join
    (interval 252 2 (by decide +kernel))
    (interval 254 2 (by decide +kernel)))))))))

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 30000 in
private lemma verified256 : rangeOK 256 512 :=
  (join (join (join (join (join (join (join
    (interval 256 2 (by decide +kernel))
    (interval 258 2 (by decide +kernel))) (join
    (interval 260 2 (by decide +kernel))
    (interval 262 2 (by decide +kernel)))) (join (join
    (interval 264 2 (by decide +kernel))
    (interval 266 2 (by decide +kernel))) (join
    (interval 268 2 (by decide +kernel))
    (interval 270 2 (by decide +kernel))))) (join (join (join
    (interval 272 2 (by decide +kernel))
    (interval 274 2 (by decide +kernel))) (join
    (interval 276 2 (by decide +kernel))
    (interval 278 2 (by decide +kernel)))) (join (join
    (interval 280 2 (by decide +kernel))
    (interval 282 2 (by decide +kernel))) (join
    (interval 284 2 (by decide +kernel))
    (interval 286 2 (by decide +kernel)))))) (join (join (join (join
    (interval 288 2 (by decide +kernel))
    (interval 290 2 (by decide +kernel))) (join
    (interval 292 2 (by decide +kernel))
    (interval 294 2 (by decide +kernel)))) (join (join
    (interval 296 2 (by decide +kernel))
    (interval 298 2 (by decide +kernel))) (join
    (interval 300 2 (by decide +kernel))
    (interval 302 2 (by decide +kernel))))) (join (join (join
    (interval 304 2 (by decide +kernel))
    (interval 306 2 (by decide +kernel))) (join
    (interval 308 2 (by decide +kernel))
    (interval 310 2 (by decide +kernel)))) (join (join
    (interval 312 2 (by decide +kernel))
    (interval 314 2 (by decide +kernel))) (join
    (interval 316 2 (by decide +kernel))
    (interval 318 2 (by decide +kernel))))))) (join (join (join (join (join
    (interval 320 2 (by decide +kernel))
    (interval 322 2 (by decide +kernel))) (join
    (interval 324 2 (by decide +kernel))
    (interval 326 2 (by decide +kernel)))) (join (join
    (interval 328 2 (by decide +kernel))
    (interval 330 2 (by decide +kernel))) (join
    (interval 332 2 (by decide +kernel))
    (interval 334 2 (by decide +kernel))))) (join (join (join
    (interval 336 2 (by decide +kernel))
    (interval 338 2 (by decide +kernel))) (join
    (interval 340 2 (by decide +kernel))
    (interval 342 2 (by decide +kernel)))) (join (join
    (interval 344 2 (by decide +kernel))
    (interval 346 2 (by decide +kernel))) (join
    (interval 348 2 (by decide +kernel))
    (interval 350 2 (by decide +kernel)))))) (join (join (join (join
    (interval 352 2 (by decide +kernel))
    (interval 354 2 (by decide +kernel))) (join
    (interval 356 2 (by decide +kernel))
    (interval 358 2 (by decide +kernel)))) (join (join
    (interval 360 2 (by decide +kernel))
    (interval 362 2 (by decide +kernel))) (join
    (interval 364 2 (by decide +kernel))
    (interval 366 2 (by decide +kernel))))) (join (join (join
    (interval 368 2 (by decide +kernel))
    (interval 370 2 (by decide +kernel))) (join
    (interval 372 2 (by decide +kernel))
    (interval 374 2 (by decide +kernel)))) (join (join
    (interval 376 2 (by decide +kernel))
    (interval 378 2 (by decide +kernel))) (join
    (interval 380 2 (by decide +kernel))
    (interval 382 2 (by decide +kernel)))))))) (join (join (join (join (join (join
    (interval 384 2 (by decide +kernel))
    (interval 386 2 (by decide +kernel))) (join
    (interval 388 2 (by decide +kernel))
    (interval 390 2 (by decide +kernel)))) (join (join
    (interval 392 2 (by decide +kernel))
    (interval 394 2 (by decide +kernel))) (join
    (interval 396 2 (by decide +kernel))
    (interval 398 2 (by decide +kernel))))) (join (join (join
    (interval 400 2 (by decide +kernel))
    (interval 402 2 (by decide +kernel))) (join
    (interval 404 2 (by decide +kernel))
    (interval 406 2 (by decide +kernel)))) (join (join
    (interval 408 2 (by decide +kernel))
    (interval 410 2 (by decide +kernel))) (join
    (interval 412 2 (by decide +kernel))
    (interval 414 2 (by decide +kernel)))))) (join (join (join (join
    (interval 416 2 (by decide +kernel))
    (interval 418 2 (by decide +kernel))) (join
    (interval 420 2 (by decide +kernel))
    (interval 422 2 (by decide +kernel)))) (join (join
    (interval 424 2 (by decide +kernel))
    (interval 426 2 (by decide +kernel))) (join
    (interval 428 2 (by decide +kernel))
    (interval 430 2 (by decide +kernel))))) (join (join (join
    (interval 432 2 (by decide +kernel))
    (interval 434 2 (by decide +kernel))) (join
    (interval 436 2 (by decide +kernel))
    (interval 438 2 (by decide +kernel)))) (join (join
    (interval 440 2 (by decide +kernel))
    (interval 442 2 (by decide +kernel))) (join
    (interval 444 2 (by decide +kernel))
    (interval 446 2 (by decide +kernel))))))) (join (join (join (join (join
    (interval 448 2 (by decide +kernel))
    (interval 450 2 (by decide +kernel))) (join
    (interval 452 2 (by decide +kernel))
    (interval 454 2 (by decide +kernel)))) (join (join
    (interval 456 2 (by decide +kernel))
    (interval 458 2 (by decide +kernel))) (join
    (interval 460 2 (by decide +kernel))
    (interval 462 2 (by decide +kernel))))) (join (join (join
    (interval 464 2 (by decide +kernel))
    (interval 466 2 (by decide +kernel))) (join
    (interval 468 2 (by decide +kernel))
    (interval 470 2 (by decide +kernel)))) (join (join
    (interval 472 2 (by decide +kernel))
    (interval 474 2 (by decide +kernel))) (join
    (interval 476 2 (by decide +kernel))
    (interval 478 2 (by decide +kernel)))))) (join (join (join (join
    (interval 480 2 (by decide +kernel))
    (interval 482 2 (by decide +kernel))) (join
    (interval 484 2 (by decide +kernel))
    (interval 486 2 (by decide +kernel)))) (join (join
    (interval 488 2 (by decide +kernel))
    (interval 490 2 (by decide +kernel))) (join
    (interval 492 2 (by decide +kernel))
    (interval 494 2 (by decide +kernel))))) (join (join (join
    (interval 496 2 (by decide +kernel))
    (interval 498 2 (by decide +kernel))) (join
    (interval 500 2 (by decide +kernel))
    (interval 502 2 (by decide +kernel)))) (join (join
    (interval 504 2 (by decide +kernel))
    (interval 506 2 (by decide +kernel))) (join
    (interval 508 2 (by decide +kernel))
    (interval 510 2 (by decide +kernel)))))))))

private lemma checked : rangeOK 0 512 :=
  (join verified0 verified256)

private theorem extremal :
    (∀ n : ℕ, Odd n → 2^16 < n → n < 2^32 → (List.range 16).countP (bad n) ≤ 8) ∧
    (List.range 16).countP (bad 3530948585) = 8 :=
  ⟨upper checked,le_antisymm (upper checked _ (by decide) (by decide) (by decide)) attained⟩

end SquareWindows

theorem OMA.solution : OMA.R_Erdos11_erdos_11_variants_finite_bound2_R2_H2_R2.H2 := by
  intro n ho _ hl hu
  exact (SquareWindows.extremal.1 n ho hl hu).trans (by decide)
