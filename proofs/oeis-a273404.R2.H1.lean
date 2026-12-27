import OMAReductions.R_oeis_a273404_R2

/-!
# Proof of `H1` of `reductions/oeis-a273404.R2.lean`

The reduction (PR 302991) splits the A273404 conjecture at `n = 632`; `H1` asks, for every `n ≤ 632`
not divisible by 16, for two representations `P n x y z w` (distinct unless `n` is one of the listed
exceptions). The original certificate by @YevhenDiachenko0 supplies two
representations for each relevant n. Its checker follows oeis-a272332.R1.H1. Here each
representation uses one base-450 digit and is checked in full after decoding.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/319379
-- Credit: @YevhenDiachenko0 (original proof and witnesses)

namespace OMA.W56_oeis_a273404_R2_H1

open OMA.S_oeis_a273404

/-- The listed exceptions, as a Boolean test. -/
def isExc (n : ℕ) : Bool :=
  n == 8 || n == 12 || n == 23 || n == 24 || n == 47 || n == 71 || n == 168 || n == 344 || n == 632

/-- `(x, y, z, w)` satisfies `P n`, with square-root witness `r`. -/
def repOk (n x y z w r : ℕ) : Bool :=
  decide (z ≤ w) && (x + 24 * y == r * r) && (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 == n)

theorem repOk_sound {n x y z w r : ℕ} (h : repOk n x y z w r = true) : P n x y z w := by
  simp only [repOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨h.1.1, ⟨r, h.1.2⟩, h.2⟩

/-- Two representations of `n`, distinct unless `n` is an exception. -/
def pairOk (n x y z w r x' y' z' w' r' : ℕ) : Bool :=
  repOk n x y z w r && repOk n x' y' z' w' r' &&
    (!(x == x' && y == y' && z == z' && w == w') || isExc n)

/-- What `H1` asks for `n`, with the two cases it excludes. -/
def Good (n : ℕ) : Prop :=
  16 ∣ n ∨ 632 < n ∨
    ∃ u v : ℕ × ℕ × ℕ × ℕ, P n u.1 u.2.1 u.2.2.1 u.2.2.2 ∧
      P n v.1 v.2.1 v.2.2.1 v.2.2.2 ∧
      (u ≠ v ∨ n ∈ ({8,12,23,24,47,71,168,344,632} : Finset ℕ))

theorem isExc_sound {n : ℕ} (h : isExc n = true) :
    n ∈ ({8,12,23,24,47,71,168,344,632} : Finset ℕ) := by
  simp only [isExc, Bool.or_eq_true, beq_iff_eq] at h
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

theorem pairOk_sound {n x y z w r x' y' z' w' r' : ℕ}
    (h : pairOk n x y z w r x' y' z' w' r' = true) : Good n := by
  simp only [pairOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine Or.inr (Or.inr ⟨(x, y, z, w), (x', y', z', w'), repOk_sound h1, repOk_sound h2, ?_⟩)
  rcases h3 with h3 | h3
  · left
    intro he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    simp at h3
  · exact Or.inr (isExc_sound h3)

/-- Each stored witness has x < 24, r < 25 and z < 18. In the code r + 25*z,
r is the square root of x + 24*y. Recover x and y by division and w by square root. -/
def fld (n d k : ℕ) : ℕ :=
  let r := d % 25
  let z := d / 25
  let x := r^2 % 24
  let y := r^2 / 24
  match k with
  | 0 => x
  | 1 => y
  | 2 => z
  | 3 => Nat.sqrt (n - (x^2 + y^2 + z^2))
  | _ => r

/-- Check the equations, ordering and distinctness on the decoded witnesses. -/
def entryOk (n e : ℕ) : Bool :=
  n % 16 == 0 || decide (632 < n) ||
    let a := fld n (e % 450)
    let b := fld n (e / 450)
    pairOk n (a 0) (a 1) (a 2) (a 3) (a 4) (b 0) (b 1) (b 2) (b 3) (b 4)

theorem entryOk_sound (n e : ℕ) (h : entryOk n e = true) : Good n := by
  unfold entryOk at h
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with (h | h) | h
  · exact Or.inl (Nat.dvd_of_mod_eq_zero h)
  · exact Or.inr (Or.inl h)
  · exact pairOk_sound h

/-- Check of `k` consecutive entries (base 450², lowest first) of a chunk `c`, starting at `n`. -/
def chunkOk : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => true
  | n, c, k + 1 => entryOk n (c % 202500) && chunkOk (n + 1) (c / 202500) k

/-- Check of a list of chunks of 32 entries each, starting at `n`. -/
def allOk : ℕ → List ℕ → Bool
  | _, [] => true
  | n, c :: cs => chunkOk n c 32 && allOk (n + 32) cs

theorem chunkOk_sound :
    ∀ k n c, chunkOk n c k = true → ∀ m, n ≤ m → m < n + k → Good m := by
  intro k
  induction k with
  | zero => intro n c _ m h1 h2; omega
  | succ k ih =>
    intro n c h m h1 h2
    simp only [chunkOk, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact entryOk_sound _ _ h.1
    · exact ih (n + 1) _ h.2 m h1 (by omega)

theorem allOk_sound :
    ∀ L n, allOk n L = true → ∀ m, n ≤ m → m < n + 32 * L.length → Good m := by
  intro L
  induction L with
  | nil => intro n _ m h1 h2; simp at h2; omega
  | cons c cs ih =>
    intro n h m h1 h2
    simp only [allOk, Bool.and_eq_true] at h
    simp only [List.length_cons] at h2
    by_cases hm : m < n + 32
    · exact chunkOk_sound 32 n c h.1 m h1 hm
    · exact ih (n + 32) h.2 m (by omega) (by omega)

/-- The certificate: chunk `j`, entry `i` (two base-450 digits) is for `n = 32 j + i`. -/
def chunks : List ℕ :=
  [0x1357ba6d78d43beaa1301018da8e60eddff655c96a0fa921e07fca95e3c3e8871b832647703b2af6fef9f96954ec4942481661a8071d61289f7d6ea6b92ab001eca5f7a255bb8,
   0x318d23915836dd0b0a7aec8e936db6d63161503f883774285818d9929fb3c1ccbf67f17397b21a3e5296721399df096cdee2e9f544b2c1569f019780a09db6ed56d8ff69246bc,
   0x35199db31f2691fa73d23c70cd07187d24768281eb609d62d275e284890e58463dc0564dcb1265b5e18c24955d7725e5811848f8723e97317930ae2c30a5d71fff1e3eec802c4,
   0x4e5ab67752ff9d050afc212541fb491b2825d9c98f526d6e55067a9cecfaa2f8f734462fdb675b026ac1c886f4ff3e4ee10b54df8e90c88d369b7627e2cd47de24d124255a2e8,
   0x3532a32a4f37cac48034882006be4c46bf6eac6e2c77375bc47d4aab26766bbf13bf56f6493527fb6f2400a3461510d276830e2748072659b2b6c156dc70bef1463709a7e9e3c,
   0x272fb8a72e3fcd5c7e77184ddb1df86db5432fa0a36a5c0a54a7901f3210c1d715cf05e13d1275c269f8ab35c2a326f9652216a8e86e049a3f61f8fa8c485cc3fa0ef9a40af70,
   0x99b9a0958525272ef7001cbf8114cc6e087125e4bb6256584216f72b259e412a5d3cde5ab26a728c69b1c20453a9e735dfff863ed70036350789a244389a7c65b4df262cbf61c,
   0x8be0aebcc60b2c6c75acfdd04408001e72f33e7a328945646294afb4830463d6a1c797db66ce1a1fe18001d4e2c2b64f1a3ce531473426f3c5782f17fa4088af3dad948ea20b8,
   0x56ed4d416cc4e8d5940aed7c4d289626061b463941236845437431fbad3a6a3f562fa54d67c66cb0668d8d9267847d9944885e1114d1327835622a0a7e23fc2f3f73023fcb9ec,
   0x4fdc4a1378257d0bae3cec714f43c5bd6fcd0a1cbfa697b30f48977446cd4e1c4123e647ae812043ecb53a4b9a4f248a578d7b36fedc58e3bdce573afcc5a29adfd72e8f8ccb0,
   0xa9fba6bae0c972ca509fea0528ed9888d9ced7e87a56462f622bbdc37a1bf165cc458afc28ffe44b85f0e66a6f07ec95b16611b0260c14ad31ee4200fd3195580723092f3a9e4,
   0x65e2029779e396a8e5f239f71232bff839b1ee73047a6897a10d346897fea9fa02cd6d026b38eb0d29dcc0c8e08537649bc22a4869634532d196d7c3950160ef6eb0a0d6185e8,
   0xaa0d87723a4e85f7dea942f9116a8d2707041a54dd943d8b47ed81455fac807bc1b44c877b7c80df488452a31f42dcce798b0d5e1f4c6594bd1b2873ed5c90541dfea19cb7984,
   0xa8adc6d70df14c431d8cce821662585e0a7eb47488bdd4fc0e6d2f31f1742e57ded64709664f79a7f2868dfa4d023eaece56269af3751deb778e0e04caa1dfa04c3e2589ea72c,
   0x9c2aca6e6bbbd82b830b34cf74bf3a33278b0d872c5d93b173c652b40fdcd38dd3d5eb6e2171cad30a4efd35aae9314cf25ac05da551fe4b68b6a5aa654d36dd13bddf57e73bc,
   0x15da2ed59421503edd6b2bd8e8c6a3ac93934bcde7b662441f5efae507f81137b5e338db805050d5ef5b02b9124bdc7a4244357921ed69c4b4a9a134832b75c9cafc049abc2ac,
   0x31b7fd9c4d93bb0d195454ad980f293bc97029fc7ec49c4a2e5115eefa3fb78078e165dc3580158e35925494b84708083c19623941b2aa0a357de8a1a0dbfe573ff9ae438c820,
   0x573a734681077153030eb9a04213608523b89d15ac47b7a59787b310f47cb13b461b100a78dc326ce8e0f51a024fc85c6328072ae8bef5bf4083848994695e3327530b7b14f40,
   0xdaf565d07ccbe9ff4620083d7a7cf2f006d3feb4d682b59458c64a463417c382e804dbbb0a4ee706373de33622190b56b382488544d454d46321a5c210796cc8e5d5390cd9ca4,
   0x14cc22ce7859b351ad6591bd787995b9ed889bd3dafbf055b7a000cd2e36281d626480b9be0d60f8ce31ef3596f741f83dca01df29daae4]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem cert_ok : allOk 0 chunks = true := by decide +kernel

theorem chunks_length : chunks.length = 20 := by decide +kernel

theorem main : OMA.R_oeis_a273404_R2.H1 := by
  intro n hn h16
  rcases allOk_sound chunks 0 cert_ok n (Nat.zero_le n)
      (by rw [chunks_length]; omega) with h | h | h
  · exact absurd h h16
  · omega
  · exact h

end OMA.W56_oeis_a273404_R2_H1

theorem OMA.solution : OMA.R_oeis_a273404_R2.H1 := OMA.W56_oeis_a273404_R2_H1.main
