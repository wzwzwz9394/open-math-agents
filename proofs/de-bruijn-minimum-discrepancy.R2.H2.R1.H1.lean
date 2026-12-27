-- Credit: @longvvy
import OMAReductions.R_de_bruijn_minimum_discrepancy_R2_H2_R1

namespace FourLetters
open OMA.S_de_bruijn_minimum_discrepancy
open OMA.R_de_bruijn_minimum_discrepancy_R2 (occ_succ)

/- The low base-four digit is the first letter. The two recursive computations
split a block of 2^d starting positions in half. The right half reads the
same tape with its first 2^(d-1) digits removed. -/

theorem jump (w d : ℕ) :
    Nat.shiftRight w (Nat.pow 2 (Nat.succ d)) = w / 4 ^ (2 ^ d) := by
  change w >>> (2 ^ (d+1)) = _
  rw [Nat.shiftRight_eq_div_pow, pow_succ', pow_mul, show (2 : ℕ) ^ 2 = 4 by rfl]

/-- The bit at index j records whether some window has base-four value j. -/
def cover (m d : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ)
    (fun w => Nat.pow 2 (Nat.mod w m))
    (fun i f w => Nat.lor (f w) (f (Nat.shiftRight w (Nat.pow 2 (Nat.succ i))))) d

theorem hit (m d w j : ℕ) (h : (cover m d w).testBit j = true) :
    ∃ i < 2 ^ d, w / 4 ^ i % m = j := by
  induction d generalizing w with
  | zero =>
    change (2 ^ (w % m) : ℕ).testBit j = true at h
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
    exact ⟨0, by simp, by simpa using h⟩
  | succ d ih =>
    change (cover m d w ||| cover m d (Nat.shiftRight w (Nat.pow 2 (Nat.succ d)))).testBit j = true at h
    rw [jump, Nat.testBit_or, Bool.or_eq_true] at h
    rw [pow_succ]
    rcases h with h | h
    · obtain ⟨i, hi, e⟩ := ih w h
      exact ⟨i, by omega, e⟩
    · obtain ⟨i, hi, e⟩ := ih _ h
      refine ⟨2 ^ d + i, by omega, ?_⟩
      rwa [pow_add, ← Nat.div_div_eq_div_mul]

def word (m w i : ℕ) : Fin 4 := ⟨w / 4 ^ (i % m) % 4, Nat.mod_lt _ (by decide)⟩

theorem periodic (m w i : ℕ) : word m w (i + m) = word m w i := by
  simp [word]

/-- The first n digits are zero, so zero padding and circular reading agree
even for windows that cross the end of the tape. -/
theorem read_digit {n m w i : ℕ} (hn : n ≤ m) (hw : w < 4 ^ m) (hz : w % 4 ^ n = 0)
    (hi : i < m + n) : (word m w i).val = w / 4 ^ i % 4 := by
  unfold word
  dsimp
  by_cases h : i < m
  · rw [Nat.mod_eq_of_lt h]
  · have he : w / 4 ^ i = 0 :=
      Nat.div_eq_of_lt (hw.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    have hm : i % m = i - m := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have h0 : w % (4 ^ (i - m) * 4) = 0 := by
      rw [← pow_succ, ← Nat.mod_mod_of_dvd w (pow_dvd_pow 4 (show i - m + 1 ≤ n by omega)), hz]
      simp
    rw [he, hm, ← Nat.mod_mul_right_div_self, h0]
    simp

theorem same_code (n w i j : ℕ)
    (h : ∀ t < n, w / 4 ^ (i + t) % 4 = w / 4 ^ (j + t) % 4) :
    w / 4 ^ i % 4 ^ n = w / 4 ^ j % 4 ^ n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    have e := h n (by omega)
    simp only [pow_add, ← Nat.div_div_eq_div_mul] at e
    rw [Nat.mod_pow_succ, Nat.mod_pow_succ (x := w / 4 ^ j), ih (fun t ht => h t (by omega)), e]

theorem unique_windows {n m d w : ℕ} (hm : m = 4 ^ n) (hd : 2 ^ d = m)
    (hn : n ≤ m) (hw : w < 4 ^ m) (hz : w % 4 ^ n = 0)
    (hc : cover m d w = 2 ^ m - 1) : IsDeBruijn n 4 (word m w) := by
  have hp : 0 < m := hm.symm ▸ (show 0 < 4 ^ n by positivity)
  let f : Fin m → Fin m := fun i => ⟨w / 4 ^ i.val % m, Nat.mod_lt _ hp⟩
  have onto : Function.Surjective f := by
    intro j
    have hj : (cover m d w).testBit j.val = true := by
      rw [hc, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
      exact j.isLt
    obtain ⟨i, hi, e⟩ := hit m d w j.val hj
    rw [hd] at hi
    exact ⟨⟨i, hi⟩, Fin.ext e⟩
  have inj := Finite.injective_iff_surjective.mpr onto
  refine ⟨fun i => by rw [← hm]; exact periodic m w i, ?_⟩
  intro i j hi hj e
  rw [← hm] at hi hj
  apply congrArg Fin.val (inj (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) ?_)
  apply Fin.ext
  change w / 4 ^ i % m = w / 4 ^ j % m
  rw [hm]
  apply same_code
  intro t ht
  rw [← read_digit hn hw hz (by omega : i + t < m + n),
      ← read_digit hn hw hz (by omega : j + t < m + n), e t ht]

/- The state packs the three differences #0 - #i as hexadecimal digits,
plus one to reserve zero for failure. The temporary digits in q have an
extra unit of bias, so even a decrement at zero cannot borrow. -/
def bump (a : ℕ) : ℕ :=
  bif Nat.beq a 0 then 0x222 else bif Nat.beq a 1 then 0x110
    else bif Nat.beq a 2 then 0x101 else 0x011

def checkDigits (n q : ℕ) : ℕ :=
  let x := q % 16
  let y := q / 16 % 16
  let z := q / 256
  bif Nat.ble 1 x && Nat.ble 1 y && Nat.ble x z && Nat.ble y z &&
      Nat.ble z (n + 1) && Nat.ble x (y + 1) && Nat.ble (y + 1) (x + n)
    then q - 0x110 else 0

def advance (n a s : ℕ) : ℕ := checkDigits n (s - 1 + bump a)

def scan (n d : ℕ) : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ)
    (fun w s => advance n (Nat.mod w 4) s)
    (fun i f w s =>
      let b := f w s
      bif Nat.beq b 0 then 0 else f (Nat.shiftRight w (Nat.pow 2 (Nat.succ i))) b) d

/-- At prefix i the differences for 01, 02, 03, 13, 23 belong to [0,n],
and the difference for 12 belongs to [-1,n-1]. -/
def Valid (n : ℕ) (v : ℕ → Fin 4) (i s : ℕ) : Prop :=
  ∃ x y z : ℕ, s = 1 + x + 16 * y + 256 * z ∧
    occ v 0 0 i = occ v 1 0 i + x ∧
    occ v 0 0 i = occ v 2 0 i + y ∧
    occ v 0 0 i = occ v 3 0 i + z ∧
    x ≤ z ∧ y ≤ z ∧ z ≤ n ∧ x ≤ y + 1 ∧ y + 1 ≤ x + n

theorem unpack {n q x y z : ℕ} (hq : q = x + 16 * y + 256 * z)
    (hx : x < 16) (hy : y < 16) (h : checkDigits n q ≠ 0) :
    checkDigits n q = q - 272 ∧ 1 ≤ x ∧ 1 ≤ y ∧ x ≤ z ∧ y ≤ z ∧
      z ≤ n + 1 ∧ x ≤ y + 1 ∧ y + 1 ≤ x + n := by
  have e1 : q % 16 = x := by omega
  have e2 : q / 16 % 16 = y := by omega
  have e3 : q / 256 = z := by omega
  unfold checkDigits at h ⊢
  simp only [e1, e2, e3] at h ⊢
  cases e : (Nat.ble 1 x && Nat.ble 1 y && Nat.ble x z && Nat.ble y z &&
      Nat.ble z (n + 1) && Nat.ble x (y + 1) && Nat.ble (y + 1) (x + n)) with
  | false => simp [e] at h
  | true =>
    simp only [Bool.and_eq_true, Nat.ble_eq] at e
    exact ⟨rfl, by tauto⟩

theorem valid_step {n i s : ℕ} {v : ℕ → Fin 4} (hn : n ≤ 7) (hs : Valid n v i s)
    (h : advance n (v i).val s ≠ 0) : Valid n v (i + 1) (advance n (v i).val s) := by
  obtain ⟨x,y,z,hs,hx,hy,hz,hxz,hyz,hzn,_,_⟩ := hs
  unfold advance at h ⊢
  unfold Valid
  simp only [occ_succ, Nat.zero_add]
  generalize v i = a at h ⊢
  fin_cases a <;> norm_num [Fin.ext_iff, Fin.val_ofNat] at h ⊢
  · have he : bump 0 = 546 := rfl
    rw [he] at h ⊢
    have hu := unpack (x := x+2) (y := y+2) (z := z+2) (by omega)
      (by omega) (by omega) h
    refine ⟨x+1, y+1, z+1, ?_⟩
    omega
  · have he : bump 1 = 272 := rfl
    rw [he] at h ⊢
    have hu := unpack (x := x) (y := y+1) (z := z+1) (by omega)
      (by omega) (by omega) h
    refine ⟨x-1, y, z, ?_⟩
    omega
  · have he : bump 2 = 257 := rfl
    rw [he] at h ⊢
    have hu := unpack (x := x+1) (y := y) (z := z+1) (by omega)
      (by omega) (by omega) h
    refine ⟨x, y-1, z, ?_⟩
    omega
  · have he : bump 3 = 17 := rfl
    rw [he] at h ⊢
    have hu := unpack (x := x+1) (y := y+1) (z := z) (by omega)
      (by omega) (by omega) h
    refine ⟨x, y, z-1, ?_⟩
    omega

/-- The scan preserves the interpretation of its state at every prefix. -/
theorem scan_spec {n m w : ℕ} (hn : n ≤ 7) (d i s : ℕ) (hi : i + 2 ^ d ≤ m)
    (hs : Valid n (word m w) i s)
    (h : scan n d (w / 4 ^ i) s ≠ 0) :
    Valid n (word m w) (i + 2 ^ d) (scan n d (w / 4 ^ i) s) ∧
      ∀ j, i ≤ j → j < i + 2 ^ d → ∃ b, Valid n (word m w) j b := by
  induction d generalizing i s with
  | zero =>
    rw [pow_zero] at hi ⊢
    have e : scan n 0 (w / 4 ^ i) s = advance n (word m w i).val s := by
      simp only [word, Nat.mod_eq_of_lt (show i < m by omega)]
      rfl
    rw [e] at h ⊢
    exact ⟨valid_step hn hs h, fun j hj hj' => ⟨s, by rwa [show j = i by omega]⟩⟩
  | succ d ih =>
    let b := scan n d (w / 4 ^ i) s
    have e : scan n (d + 1) (w / 4 ^ i) s =
        (bif Nat.beq b 0 then 0 else scan n d (w / 4 ^ (i + 2 ^ d)) b) := by
      rw [pow_add, ← Nat.div_div_eq_div_mul, ← jump]
      rfl
    rw [e] at h ⊢
    cases hb : Nat.beq b 0 with
    | true => simp [hb] at h
    | false =>
      rw [hb] at h
      have hb' : b ≠ 0 := fun he => by simp [he] at hb
      rw [pow_succ] at hi ⊢
      obtain ⟨hm, hleft⟩ := ih i s (by omega) hs hb'
      obtain ⟨hr, hright⟩ := ih (i + 2 ^ d) b (by omega) hm h
      refine ⟨by rwa [show i + 2 ^ d * 2 = i + 2 ^ d + 2 ^ d by omega], ?_⟩
      intro j hj hj'
      by_cases hjm : j < i + 2 ^ d
      · exact hleft j hj hjm
      · exact hright j (by omega) (by omega)

theorem occ_add (v : ℕ → Fin 4) (a : Fin 4) (s L : ℕ) :
    occ v a 0 (s + L) = occ v a 0 s + occ v a s L := by
  induction L with
  | zero => simp [occ]
  | succ L ih =>
    rw [← Nat.add_assoc, occ_succ, occ_succ v a s L, ih, Nat.zero_add, Nat.add_assoc]

theorem occ_period (m w i : ℕ) (a : Fin 4) :
    occ (word m w) a 0 (i + m) = occ (word m w) a 0 m + occ (word m w) a 0 i := by
  rw [Nat.add_comm i, occ_add]
  simp [occ, Nat.add_comm m, periodic]

/-- Returning to state 1 gives balance, so the same bounds apply after
arbitrarily many complete periods. -/
theorem all_prefixes {n m d w : ℕ} (hn : 1 ≤ n) (hu : n ≤ 7) (hd : 2 ^ d = m)
    (hc : scan n d w 1 = 1) (i : ℕ) : ∃ b, Valid n (word m w) i b := by
  have h0 : Valid n (word m w) 0 1 := by
    refine ⟨0,0,0,?_⟩
    simp [occ, hn]
  have he : scan n d (w / 4 ^ 0) 1 = 1 := by simpa using hc
  have hs := scan_spec hu d 0 1 (by omega) h0 (by omega)
  rw [he, hd, Nat.zero_add] at hs
  obtain ⟨⟨x,y,z,hs,hx,hy,hz,_⟩,hall⟩ := hs
  have hm : 0 < m := hd ▸ (by positivity : 0 < 2 ^ d)
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i < m
    · exact hall i (by omega) hi
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_gt hi)
    obtain ⟨b,u,v,t,hb,h1,h2,h3,hbnd⟩ := ih j (by omega)
    refine ⟨b,u,v,t,hb,?_,?_,?_,hbnd⟩ <;> rw [occ_period, occ_period] <;> omega

theorem discrepancy {n : ℕ} {v : ℕ → Fin 4} (h : ∀ i, ∃ b, Valid n v i b)
    (s L : ℕ) (a b : Fin 4) : occ v a s L ≤ occ v b s L + n := by
  obtain ⟨_,x,y,z,_,h1,h2,h3,h4,h5,h6,h7,h8⟩ := h s
  obtain ⟨_,u,r,t,_,g1,g2,g3,g4,g5,g6,g7,g8⟩ := h (s + L)
  have ha := occ_add v a s L
  have hb := occ_add v b s L
  have split4 : ∀ c : Fin 4, c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by decide
  rcases split4 a with rfl | rfl | rfl | rfl <;>
    rcases split4 b with rfl | rfl | rfl | rfl <;> omega

theorem certify (n w : ℕ) (hn : 1 ≤ n) (hu : n ≤ 7) (hm : n ≤ 4 ^ n)
    (hw : w < 4 ^ (4 ^ n)) (hz : w % 4 ^ n = 0)
    (hc : cover (4 ^ n) (2 * n) w = 2 ^ (4 ^ n) - 1)
    (hs : scan n (2 * n) w 1 = 1) :
    ∃ v : ℕ → Fin 4, IsDeBruijn n 4 v ∧
      ∀ s L (a b : Fin 4), L ≤ 4 ^ n → occ v a s L ≤ occ v b s L + n := by
  have hd : 2 ^ (2 * n) = 4 ^ n := by rw [pow_mul]; rfl
  exact ⟨word (4 ^ n) w, unique_windows rfl hd hm hw hz hc,
    fun s L a b _ => discrepancy (all_prefixes hn hu hd hs) s L a b⟩

/- Witnesses packed two letters per hex digit, read from the low end.
They were obtained by splicing cycles of the register that appends
the first letter plus one modulo four. Only the resulting words are
needed for the two checks. -/
def tape3 : ℕ := 0xfda85c1b3b99131fa508de274bcad580

def tape4 : ℕ := 0xff6a85706f12cdb8671ac5b01ecbb6611cc9f4a35e09b4631f8af5a05f0a7520dfe897621dc8b7423be6914c39e493ceb964134e3ee994433dea540bf2ad5600

def tape5 : ℕ := 0xffdaa855d023c7ac96d063f4a8d5e027f728b5d821f7889dd22377a097d0a3d7a885dc22f76891d323b79895c01bf3ab959013f1af16b05bc2af56805fc1ab15b03bf9a915301ef2eb65841cf26b478c9ed263458c1fb2bb59811f329bd1a317b09b718b1db21b51b31bb19b11833fba9951031ffa297909393d3a39752835f829f50839f92935383e7a494f0ebe5a414d0e3efa69450c3dfaa5500b3dba19730bbd9a1171cb2db618713b39b919310bcfae965043cdee267448ceee66444ccdae367849cd2e1e724b4d8e167c0afd6a057c4acd6e0670cbeda614704bfca9e52434f8e9d9213738b9d62077c8add520b7d8a1d72036f869c52c37f8aad55800

def tape6 : ℕ := 0xfff6aa8557012f0daf85a7052fcd2b8d678127cd8b8767212dcda385e7092f4dab8467312ecd9b85270d2f8da78567001efcbab656101cfc9eb496341e349e3c9bb466311ecc9af45a305ef09abc56b016fc1ab4d6381e7c92b476321edc98b45e309ef49a3456303efe9a9454301fbce6b9164c139ce4b9364e13bcb6361e1c9cb4b6b6161c1cbcaeb596041f3ca7b5260d1f8ca6b7162c1dbc46b316ec19bc86b5d6081f70a2f5da085f7ca235de089f74a2b5360e1f9ca4b51e0c9fb4a63516cc1bbc66b1163c0ebf96a4153c1ebc16bc96b4160c3fbea695140c1fece9b9464313ecb9b646131cecadb586071f2cabb566011fcca9bd469314ec39be468317ec29b746231dec89b546330eef99a445331eec99b446031ffea296d4193c4eb396e4183c7eb295e4093f4ea395d4283d7e8297d4082f7da285d7083b7e6293d4e8397e4291e4c93b4e6391d4c83e7e9294e4393e4e9394d4383f7eaa5548033feea99544034fe3abe569014fc3a9e549334ee399e4490373e2ebd9684173c2e9d9487332eed998447372e2d9d84843f3eae95940437ce2fada585070f2f9da485370e2bbd668117cc2b9d64b136ce1b9c648d378e279d248137f22afd5a8057f02add588077fe0aaf55a005ff0a9f94a4353e0e9f64a135ce0b9f54a8357e029fd4a025fd0a8f57a035be069f14ac35fe229dd48a375e209df488367e129cd4b8377e2a1d5c80b6f61a1c5cb0b7b6261d1c8cb7f62a9c54b036fe1a9d148c379e249d348e37be269d448337ee299d54203cfeba9654103d3e8e9794243dce8b9764213dfe8a9354e039fe4a9754008ff7ba265d108cefb9a645130ce7b9264d138cfbba665110ccf7ae259d048f3bae659104cf37ab256d218dc78b276d018f87a7252d0d8fc7aa355e009ff4aa2d5d8187c32bed698147c72b2d6d8087f72a275d208df786271d2c8db78a25dd098f47a325ed088777222ddd888f77a2257d128cd7b8267d068f17ac25bd0287d7282d7d828fd798247d328ed7a4253d0e8f97a8255f00adf58a075f20aff5aa055dc08bf76a211dcc8bb766215d308ec79b246d318ef79224dd388e779a205df08af75a241d3c8eb796244d338ee799245d0c8fb7a6251c0cbfb6a6151d038fe7a9250d0f8fa7a5254d00b3f6fa1a5c50b0fafa5a5050f0f6ee199c44b33aee599044f336ea1b5c60b1f6ca19dc48b376e2197c42b3d6e8195cc0bbf66a115c70b2f6da185c4cb3b6e6191c43b3e6e9194c40bcf6ba365e109cf4ba1e5c90b4f63a16dc18bc76b2167c12bcd6b8165cd0b8f67a125c30bef69a145c10bfceab9564013fc6eb196c61b1c6cb1b6c41b3c6bb166c11bcc6ab356e019fc4ab1d6c81b7c62b176c21bdc68b15ec09bf46a3156f01afc5ab056c31bec49b346e319ec69b146c03bfe6a9154c01bff2aad556000

def tape7 : ℕ := 0xfffdaaa8555c042f0f6be85a5c142fcf2aeb5658041fcf4ae8d65e24274f48e8de5e0427cf62e8765e8425cf42e8f65c8429cf52e8365f842dcf68e85e5c242f4f6ac856de0627c74ac8d6dc062fc76ae0567e04a7cd4ae0d67c04afcd6ae8165f042bcf59e8125f342b8f5ae8465ce42e4f64e84e5cc42ecf66e8525cb42d8f61e8725c342f8f69e8565c012f33ebba5994110f336fb8699c512c336bb8599f112b335bb8199c112fc3eafa5694050fc36ef8669c452cc36bf85a9c152f036afc56ac056fc06af856bc05afc16af0569f052bc35af8169c052ff32abb5598011ff34ab8d69e0527c34af8d59e21277348b8dd9e0d27e34a78d49e0927d34a38d79e0126f346b8c59ec127f362b8799c912d3353b8399f91293363b8769c852dc362f87598811df322bbf59a8115f302bb759c822df7624874dc8e2de7628875dc812db361b8719cb12df368b85e9c252f4368f85d9c212f736a385b9c192f136b38579c092fd36ab84d9ce12e7364b8459cd12e3367b8499cc52ec364f84e9ce52e4366f8469cc12ed36638479cc92ef356b8059fc12af36678449ccd2ee366b8519e3127b349b8d19c352f8369f8529c392f936938539c312fb369b8549c0d2f63687c5cac2d6f6068785c9c2d2fe36978509c3d2fa36a78749c8d2de36278559c001fffa2a97950943d0fa3e97a50907d3ca3ad7960901d3f23ab795890353f83a9f952903d1fa3297b50983d37a38979d0923d3f93a9395390393fa3a97650847cccaeed6660447dcca2ed7660841dcf22eb7658843dcfa2e97590913d33a3b97990853dc3a2f976908135f382b9f592813dd3a2397790893df392b935938139d3923937938939e3927934938d39f3a1b93193b139b391b97190b13db3a27974908d3de3a2b97560805ffc2aaf5568005dfc22af7568807ddca22d7760887dfca2ad7558801cff2eab6558401dff22ab75528035cf82e9f6528435fc82adf5628075ff8229f7528835df82a9f550883ddf222b7758881ddfa228775c882ddf62297750823dc7a2c976d08639c792c936d3863df7228b75d8821df78289f5d28235f7a20977d08a3dd7a28935d38239f7928971d0b23db7a18975d080bdfd22a37578809dfda221777088bddda2a0757c80adfd62a17570802dff62a8755c8039cf92e936538439ff92a937538839df9229357380b9fd92a13553803effa6a94550c43ecfa6e94650c03dbfa1e97250b43d8fa1a9f152b035bf81a97350b83d9fa1297170b0bdbda1a1715cb02dbf61a87153b039bf91e93253b4398f91a93150b03defa269f4528c35ef826974d08e3de7a24974708cbdeda261745c8c2def626874538c39ef924934d38e39e7926934508c3dffa8a99d5120337fb8a96d50603c7faca95e5124334fb8e99e50643c4face96e50253f43a8f95e90243f4fa8e91e53243b4f98e95d91213373b8b99d90613c73acb96d90213f73a8b95d6120737cb82d9f6128735cb8ad9d60247f4ca8ed5e60207d7ca0ad7d60a07f7ca8ad5d50a03d4fa0e97e50a43d73a0b97d90a13d7f80a9fd52a0357fa0297f50a83d5fa0897dd0a23d77a0a17d70a0bd7da0a87d5ca02d7f60a93d53a0397f90a97c50ac3d6f90693c53ac396fa0697d50283f53a8395f90293f5fa8291f53283b5f98295f5020bf7da8a15d70203bff9aa91553003b7f98a91d53203e7fa7a94950d03e3fa4b94d90e13e73a4a94f90e93e53a4394f50e83e5fa4294e50e43e4fa4e94d53e03a7f94a90d50ec3e6fa4694c50e03fbfa9a95150303f6fac696c506c3cafad6960507c3c6fa8695c532c3b6f98691c502c3fefaa6954500c3f7faaa55520034ff8eb9e5924134f38eabe55a4014ff0ea9e55240373f8bb9d9921137338babd95a10173f0ba9d9521037cf8eeae6564404cfcee9e6524434cf8beada5614070fcbe9da5214370f8af9d6920537c38aebd65a0417cf0ae9de5224374f88e9d6520437f38abbd59a0117f30ab9dd9221377388b9d5920137ff88a9dd5220377f8aa9c552c436cf86e9c652c136f386b9c592c036ff86a9d15234378f89e9d2523137b389b9d1923037bf89a9d4524c34ef8e69e4521c372f8b69d8520c376f8869dc522c37ef8a69d5500833dfba3997910933d3ba2d97610873dcba299f5128335fb829975138339fb9299351083cdfae296750483f1fab295b50183fcfa9e95250343f8faae95650043fdf8a29e7524834df8e29db5218371f8b29d7920937d38a39d75a0817df0a2bd75228375f8829df520827df4a28d75e0836df8629c752c8379f8929d3523837dfaa291753083bdf5a28175f082bef5a68145f0c2bdf9a294751c832dfb6298750c83edf96290753c83aef96690453cc3adfa5294350f83e9fa6295350383f9f99291353393b9399391393383b9fa92957500233f7bb8999d1123337bac996d10633cbbad996110733c7ba899dd1223377b88995d10e33e7ba4994d1023cf7af8969d0523c3baf996910533c37aec966d0463ccbaed96610473cc7ae896dd0623c77ac8967d04a3cd7ae0965d0723cb7ad8961d04e3ce7ae4964d0423f3faba95950103f37abc95ad0163f07ab8b59d8121f372b89d9d21237378b8959d0d23e37a78949d0123fc7aac956d0c63ec7a6c946d0063ff3aab95590013ff4aa8f55e8025ff42a8d5de0227f74a88d55e0027ff72a8b56d8061fc72acb55d8029ff52a8355f8021ff78a89d6d20637c78ac9d5da0217f70a8bd5d22237778889ddd20236f786c9c6d2c636c78689c5d2c237f7a8895ed0263f47a8c95dd0223e77a4894dd0e23f77aa0997d10a33d7ba095bd01a3f17ab0957d80a1fd72a0b57d20a37d78a09d7d02a3f57a8095fc02aff56a8055fd00a3ed7b60987d1ca32d7a60947f0cabed5a60147d0ca3f97b90993d13a3397a90953f03abf95a90153d03a3fd7aa8855dc022fd76a0857dc0a2ff7668845dcc22efb6698451cc32ef7698851dc322fbb6998511c332fb76a4854dc0e2feb6a58541c0f2fe76a8915d3123b379b8919d3063bc79ac916d3023b7798891dd3223bd79a0917d30a3bf75a8815df022bfb5a98151f032bf7968905d3c23afb96990513c33af7998911d3323bbb99991113333bb79a4914d30e3beb9a5914130f3be79a8945d0c23ef7a68951d13233b7b98991d0363f87a9c9d2d236378789c952d03237b78989d1d2323fb7a58941d0f23eb7a98954d00e37e78a49d4d20e3fe7a64944d0ce3eeba6594410cf3ee7aa4955d000b3ffbaa995510033fdbba1997110b33dbae196790493cd3ae3967184b1cdb2e1b67124b34db8e19e7104b3cebae5964104f3cdbab195b90193f13ab395b181b1f1b2b1b5b121b371b8b19db109b3d1ba3197b101b3f2bab5958101f3f1baa395790093ed3a6394790c93fd3aa1b57180b1ddb221b77188b1f5b281b5f182b1fdb2a19d7120b37db8a1977108b35db8219f7128b3d5ba0197f10ab3ddba2195f102b375b8819df122b3f5ba819571c0b2f1b6b185b1c1b2fdb6218771c8b2ddb68185f1c2b2f5b6a18471ccb2edb661857130b38db9e1927134b3b1b9b191b131b3bdb1a1b171b1b0b1bdb921937138b39db98191f132b3b5b9a18171f0b2bdb5a190713cb3adb961913133b3b9b99191710cb3edb8619c712cb36dba4194f10eb3e5ba61947103b3f9ba918531c3b2f9b691953100bcffaea96550403cfdaea36578409cfd2ea1e57240b4fd8ea16d7060bc7daca16770489cdd2e23677848bcddae21657340b8fd9ea124734cb8ed9e61253343b8f99e91257070bcbdada1217370b8bd9da161704cb4ed8e61e4724cbcedae61647043bcf9ae91653040bffc6aac596c146f0c6bec5a6c10673c4bacd96e106d3c63ac796c906f1c6b2c5b6c186f3c5bac196f106b3c67ac496cd06e3c6b6c586c1c6f2c6bac566c046dcc62ec766c846fcc6aec556e0067cc4aecd66e0467fc0aafd56a0057fc4a8cd5ee0267f44aacc56ec066fc46acd56c806dfc62ac756c206f4c68ec5e6c246f7c688c5dec226f7468ac4d6ce06e7c64ac5d6c086fdc6a2c476cc86edc662c576c026ff4628c75ec826df46a8c45ecc26ef4668c55ec00affd6aa0557c006bfc5aec166f046bcc5aac356f8069fc52ac1d6f206b7c58ac156f00ebfe5aa4154f006efc66ec466cc46ecc66bc45acc16ef066ac456cc0eefe66a4454cc06fec6a6c746c8c6dec626c546ccc2eef6668445ccc6eec666c446c0cefee6a64544c0c6ffc9aad25e34278f49e8d25634478cc9eed26634078fc9e6d24634c78ec9ead1963147b0c9bed1a63107b1c9b2d1b63187b3c97ad0963d07a3c9b6d18631c7b2c9bad1663047b4c98ed1e63247bcc9aed156b005bfc18af1d6b205b7c1aaf156390793c93ad39638079fc90ad3d63a0797c92ad3563207b7c98ad1d63087bdc1a2f176b085bdc922d37638879dc9e2d27634878dc982d1f63287b5c9a2d0763c87adc962d1763027bc49acd16e3067bf41a8f15eb025bf4928d35e38279f4988d1de3227b749a8d15e300bb7d98a11d7320bbfd9aa11573007afc96ed0663c47acc96bd05a3c17af096ad0d63e07a7c94ad0563c0fafe96a50543c07bec9a6f146b0c5bec1a6d34638c79ec926d1c632c7b6c986d14630cfbee9a6514430c7bfca6ae45e4c24ef4e68e4564c04efce66e4464cc4eece62e4764c84edce6ad8561c072f4b68d85e1c272fcb66d8461cc72ecb6ad4960d87e1ca72d4b60d05e3c2faf6968505c3c27af4968d07e3ca7ad4664c44ecce6ee4661c472ccb6ed8660c47e4ca4ed4e60e47ec4a6cd46e0c67ecca6e54640c4feceaee5664044fccea6ed45a4c14ef0e6be45a1c172f0b6bd85a0d17e30a7bd49a0c57ec0a6fd46a0c15ef026bf45a8c176f086bdc5a2c17e70a4bd4da0e17ed0a63d47a0c97ef0a6bd4568c05efc24af4d68e05e7c26af4468cc5eec266f4562c076fc84adcd62e0767c862dc762c876dc868dc5e2c276f486adc462cc76ec866dc560e07e7ca4ad4d60c87edc262f4768c85edca42d4f60e87e5ca62d4761c872dcb62d8760c27ef4268f45e8c25ef4a48d4de0e27e74a60d47e0ca7ed4a68d45e0c0be7da4a14d70e0befda6a14570c07eeca66d4c60ec7e6ca46d4460ccfeeea6654440cc7efca9ae5164314fb0e9be51a4304fbce9ad916138739cb92d93613173b0b9bd91a13073bcb9ad61e0727cb4ad8d6160707cbcad6d60607c7cacadad5264344f8ce9ee526134738cb9ed9260747c8caded6260347f84a9cd52e0367f8c99ed1263347b8ca9ed51a0717cb0adbd61a0317db0a1bd71a0b17fb0a9bd51623074bc8dade1627077bc89add160b07dbca1ad7160387f9c892dd36238779ca12d7360b87d9ca92d6360787c9cad2d53603273b4b98d91e1327fb4898dd1e23277b4a18d71e0b27db4a98d51e030bfbda9a15170306fbc69ec526c346f8c69ac716cb06dbc61ac536c386f9c692c516f306bbc59ac116cf02ebf65a8415cf06ebc65ac416c30efbe69a4514c307bbc9dad21637078bc99ad3163b079bc91ad1363387b9c992d116330fbbe99a51143307ebce5ae4164f04ebcb5ad8161f072bca5bd41a0f17eb0a5adc162f076bc85ad4360f87e9ca52d41e0f27eb4a58d4160f0febea5a54140f07fbcaa6d94610c73ecba6d64604c7cecae6d58601c772c8b6dd8621c7f2cab6d54620c74ec8e6de4624c77ec8a6dd4608c7d2ca36d78609c7deca26d74600cbfedaa6154700c7fecaaad5558000

end FourLetters

open FourLetters

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 4000 in
theorem OMA.solution : OMA.R_de_bruijn_minimum_discrepancy_R2_H2_R1.H1 := by
  intro n hn hu
  interval_cases n
  · apply certify 3 tape3 <;> decide +kernel
  · apply certify 4 tape4 <;> decide +kernel
  · apply certify 5 tape5 <;> decide +kernel
  · apply certify 6 tape6 <;> decide +kernel
  · apply certify 7 tape7 <;> decide +kernel
