import OMAReductions.R_oeis_a365740_R2

-- Reduction oeis-a365740.R2.H2.R1 of step oeis-a365740.R2.H2
-- Credit: @billylubanski

-- Source: https://oeis.org/A365740
-- The parent R2 is by @kkvirani. The two-prime extension also appears in
-- R2.H1 by @longvvy and @JasonZhu314. The starting chain adapts the proof
-- of R1.H2 by @xor2k (PR #179745).

/-!
From a chain that cannot gain three terms, Hall's theorem matches all
primes from 5 onward to distinct later elements with smaller totients.
Sort these assignments. The lower and upper interval bounds both survive.

A concrete 3491-term chain ending at 31951 gives an independent rank
constraint at each prime from 31957 on. Take the pointwise maximum of
the sorted matching and those rank witnesses. Each assigned label now
has at least 3489 earlier nonprimes from the original chain. Adding 2
and 3 to that prefix contradicts a finite chain bound whenever the label
and its totient enter one of two specified rectangles.

This separates a finite chain bound from a question about assigning
later labels to primes. For the latter, a finite search can keep the
least possible last totient for each length of a partial assignment
avoiding the rectangles. Neither hypothesis uses the original maxima.
-/

namespace OMA.R_oeis_a365740_R2_H2_R1
open Finset
open scoped Classical

private theorem phi_small_insert {T : Finset ℕ} {p : ℕ} (hp : p = 2 ∨ p = 3)
    (hc : ∀ u ∈ T, ∀ v ∈ T, u < v → Nat.totient u ≤ Nat.totient v) :
    ∀ u ∈ insert p T, ∀ v ∈ insert p T, u < v → Nat.totient u ≤ Nat.totient v := by
  have hp' : Nat.Prime p := by
    rcases hp with rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_three
  intro u hu v hv huv
  rcases mem_insert.mp hu with rfl | hu
  · rw [Nat.totient_prime hp']
    have hpos := Nat.totient_pos.mpr (show 0 < v by omega)
    have heq : v.totient = 1 ↔ v = 1 ∨ v = 2 := Nat.totient_eq_one_iff
    omega
  · rcases mem_insert.mp hv with rfl | hv
    · rw [Nat.totient_prime hp']
      exact (Nat.totient_le u).trans (by omega)
    · exact hc u hu v hv huv

/-- The two smallest primes extend any chain omitting them, independent of its other primes. -/
theorem add23 {n : ℕ} (hn : 3 ≤ n) (T : Finset ℕ) (ht : T ⊆ Icc 1 n)
    (h₂ : 2 ∉ T) (h₃ : 3 ∉ T)
    (hc : ∀ x ∈ T, ∀ y ∈ T, x < y → Nat.totient x ≤ Nat.totient y) :
    let S := insert 2 (insert 3 T)
    S ⊆ Icc 1 n ∧
    (∀ u ∈ S, ∀ v ∈ S, u < v → Nat.totient u ≤ Nat.totient v) ∧
    S.card = T.card + 2 := by
  refine ⟨?_, phi_small_insert (Or.inl rfl) (phi_small_insert (Or.inr rfl) hc), ?_⟩
  · exact insert_subset (mem_Icc.mpr ⟨by omega, by omega⟩)
      (insert_subset (mem_Icc.mpr ⟨by omega, hn⟩) ht)
  · have h : 2 ∉ insert 3 T := by simp [h₂]
    rw [card_insert_of_notMem h, card_insert_of_notMem h₃]

/-- Remove all blockers of Q, then insert Q and the two smallest primes.
If every three-term gain is impossible, at least one blocker per chosen prime must be lost. -/
theorem hall_blockers {n : ℕ} (hn : 5 ≤ n) (T : Finset ℕ)
    (ht : T ⊆ (Icc 1 n).filter (fun m => ¬ Nat.Prime m))
    (hc : ∀ x ∈ T, ∀ y ∈ T, x < y → Nat.totient x ≤ Nat.totient y)
    (bad : ¬ ∃ S : Finset ℕ, S ⊆ Icc 1 n ∧
      (∀ u ∈ S, ∀ v ∈ S, u < v → Nat.totient u ≤ Nat.totient v) ∧ T.card + 3 ≤ S.card)
    (Q : Finset ℕ) (hq : Q ⊆ (Icc 5 n).filter Nat.Prime) :
    Q.card ≤ (T.filter fun u => ∃ p ∈ Q, p < u ∧ Nat.totient u < p-1).card := by
  let blocked := fun u : ℕ => ∃ p ∈ Q, p < u ∧ Nat.totient u < p-1
  let R := T.filter fun u => ¬ blocked u
  have sub : R ⊆ T := filter_subset _ _
  have qp {p : ℕ} (hp : p ∈ Q) : Nat.Prime p := (mem_filter.mp (hq hp)).2
  have qr {p : ℕ} (hp : p ∈ Q) : 5 ≤ p ∧ p ≤ n :=
    mem_Icc.mp (mem_filter.mp (hq hp)).1
  have np {u : ℕ} (hu : u ∈ R) : ¬ Nat.Prime u := (mem_filter.mp (ht (sub hu))).2
  have dis : Disjoint R Q := disjoint_left.mpr fun _ hu hv => np hu (qp hv)
  have hs : R ∪ Q ⊆ Icc 1 n := by
    intro u hu
    rcases mem_union.mp hu with hu | hu
    · exact (mem_filter.mp (ht (sub hu))).1
    · exact mem_Icc.mpr ⟨le_trans (by decide) (qr hu).1, (qr hu).2⟩
  have hchain : ∀ u ∈ R ∪ Q, ∀ v ∈ R ∪ Q, u < v → Nat.totient u ≤ Nat.totient v := by
    intro u hu v hv huv
    rcases mem_union.mp hv with hv | hv
    · rcases mem_union.mp hu with hu | hu
      · exact hc u (sub hu) v (sub hv) huv
      · rw [Nat.totient_prime (qp hu)]
        exact le_of_not_gt fun h => (mem_filter.mp hv).2 ⟨u, hu, huv, h⟩
    · rw [Nat.totient_prime (qp hv)]
      exact (Nat.totient_le u).trans (by omega)
  have h₂ : 2 ∉ R ∪ Q := by
    intro hu
    rcases mem_union.mp hu with hu | hu
    · exact np hu Nat.prime_two
    · have := (qr hu).1
      omega
  have h₃ : 3 ∉ R ∪ Q := by
    intro hu
    rcases mem_union.mp hu with hu | hu
    · exact np hu Nat.prime_three
    · have := (qr hu).1
      omega
  obtain ⟨hsub, hmono, hsize⟩ := add23 (by omega) _ hs h₂ h₃ hchain
  by_contra h
  apply bad
  refine ⟨_, hsub, hmono, ?_⟩
  rw [hsize, card_union_of_disjoint dis]
  have hpart : (T.filter blocked).card + R.card = T.card :=
    card_filter_add_card_filter_not blocked
  change ¬ Q.card ≤ (T.filter blocked).card at h
  omega

/-- Hall gives a simultaneous assignment of distinct blockers. -/
private theorem blocker_map {n : ℕ} (hn : 5 ≤ n) (T : Finset ℕ)
    (ht : T ⊆ (Icc 1 n).filter (fun m => ¬ Nat.Prime m))
    (hc : ∀ x ∈ T, ∀ y ∈ T, x < y → Nat.totient x ≤ Nat.totient y)
    (bad : ¬ ∃ S : Finset ℕ, S ⊆ Icc 1 n ∧
      (∀ u ∈ S, ∀ v ∈ S, u < v → Nat.totient u ≤ Nat.totient v) ∧ T.card + 3 ≤ S.card) :
    let P := (Icc 5 n).filter Nat.Prime
    ∃ f : P → ℕ, Function.Injective f ∧
      ∀ p, f p ∈ T ∧ (p : ℕ) < f p ∧ Nat.totient (f p) < (p : ℕ)-1 := by
  let P := (Icc 5 n).filter Nat.Prime
  let B : P → Finset ℕ := fun p => T.filter fun u =>
    (p : ℕ) < u ∧ Nat.totient u < (p : ℕ)-1
  have hall (A : Finset P) : A.card ≤ (A.biUnion B).card := by
    let Q := A.image (fun p : P => (p : ℕ))
    have hq : Q ⊆ P := by
      intro p hp
      obtain ⟨q,_,rfl⟩ := mem_image.mp hp
      exact q.property
    have size : Q.card = A.card := card_image_of_injective _ Subtype.val_injective
    rw [← size]
    refine (hall_blockers hn T ht hc bad Q hq).trans (card_le_card ?_)
    intro u hu
    obtain ⟨hu,p,hp,hh⟩ := mem_filter.mp hu
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨hu,hh⟩⟩
  obtain ⟨f,hf,good⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' B).mp hall
  exact ⟨f,hf,fun p => mem_filter.mp (good p)⟩

/-- Each cut in a sorted assignment straddles a value of the original
assignment from either side, by cardinality. -/
private theorem straddle {I : Type} [LinearOrder I] [Fintype I]
    (f g : I → ℕ) (hf : Function.Injective f) (hg : StrictMono g)
    (cover : ∀ i, ∃ j, g j = f i) (i : I) :
    (∃ j, i ≤ j ∧ f j ≤ g i) ∧ (∃ j, j ≤ i ∧ g i ≤ f j) := by
  classical
  constructor
  · by_contra no
    let A := univ.filter fun j => i ≤ j
    have sub : A.image f ⊆ (A.erase i).image g := by
      intro y hy
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      obtain ⟨k,hk⟩ := cover j
      have lt : g i < g k := by
        rw [hk]
        exact lt_of_not_ge fun h => no ⟨j,(mem_filter.mp hj).2,h⟩
      have l := hg.lt_iff_lt.mp lt
      exact mem_image.mpr ⟨k, mem_erase.mpr ⟨ne_of_gt l,mem_filter.mpr ⟨mem_univ _,l.le⟩⟩,hk⟩
    have hh := (card_le_card sub).trans card_image_le
    rw [card_image_of_injective _ hf] at hh
    have hi : i ∈ A := mem_filter.mpr ⟨mem_univ _, le_rfl⟩
    exact (Nat.not_le_of_gt (card_erase_lt_of_mem hi)) hh
  · by_contra no
    let A := univ.filter fun j => j ≤ i
    have sub : A.image f ⊆ (A.erase i).image g := by
      intro y hy
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      obtain ⟨k,hk⟩ := cover j
      have lt : g k < g i := by
        rw [hk]
        exact lt_of_not_ge fun h => no ⟨j,(mem_filter.mp hj).2,h⟩
      have l := hg.lt_iff_lt.mp lt
      exact mem_image.mpr ⟨k, mem_erase.mpr ⟨ne_of_lt l,mem_filter.mpr ⟨mem_univ _,l.le⟩⟩,hk⟩
    have hh := (card_le_card sub).trans card_image_le
    rw [card_image_of_injective _ hf] at hh
    have hi : i ∈ A := mem_filter.mpr ⟨mem_univ _, le_rfl⟩
    exact (Nat.not_le_of_gt (card_erase_lt_of_mem hi)) hh

/-- Sorting the matched blockers respects both interval endpoints. -/
theorem sorted_blockers {n : ℕ} (hn : 5 ≤ n) (T : Finset ℕ)
    (ht : T ⊆ (Icc 1 n).filter (fun m => ¬ Nat.Prime m))
    (hc : ∀ x ∈ T, ∀ y ∈ T, x < y → Nat.totient x ≤ Nat.totient y)
    (bad : ¬ ∃ S : Finset ℕ, S ⊆ Icc 1 n ∧
      (∀ u ∈ S, ∀ v ∈ S, u < v → Nat.totient u ≤ Nat.totient v) ∧ T.card + 3 ≤ S.card) :
    let P := (Icc 5 n).filter Nat.Prime
    ∃ f : P → ℕ, StrictMono f ∧
      ∀ p, f p ∈ T ∧ (p : ℕ) < f p ∧ Nat.totient (f p) < (p : ℕ)-1 := by
  let P := (Icc 5 n).filter Nat.Prime
  obtain ⟨f,hf,bf⟩ := blocker_map hn T ht hc bad
  let B := univ.image f
  have card : B.card = P.card := by
    dsimp only [B]
    rw [card_image_of_injective _ hf,card_univ,Fintype.card_coe]
  let e : P ≃o B := (P.orderIsoOfFin rfl).symm.trans (B.orderIsoOfFin card)
  let g (p : P) : ℕ := e p
  have hg : StrictMono g := fun _ _ lt => e.strictMono lt
  have cover (i : P) : ∃ j, g j = f i := by
    let y : B := ⟨f i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
    exact ⟨e.symm y,congrArg Subtype.val (e.apply_symm_apply y)⟩
  have img (p : P) : g p ∈ T := by
    obtain ⟨i,_,hi⟩ := mem_image.mp (e p).property
    change f i = g p at hi
    rw [← hi]
    exact (bf i).1
  refine ⟨g,hg,fun p => ?_⟩
  obtain ⟨⟨u,pu,hu⟩,⟨v,vp,hv⟩⟩ := straddle f g hf hg cover p
  have hpu : (p : ℕ) ≤ u := pu
  have hvp : (v : ℕ) ≤ p := vp
  refine ⟨img p, lt_of_le_of_lt hpu (lt_of_lt_of_le (bf u).2.1 hu), ?_⟩
  have t : Nat.totient (g p) ≤ Nat.totient (f v) := by
    rcases lt_or_eq_of_le hv with l|l
    · exact hc _ (img p) _ (bf v).1 l
    · rw [l]
  exact lt_of_le_of_lt t (lt_of_lt_of_le (bf v).2.2 (Nat.sub_le_sub_right hvp 1))

/- The witness is the first 3491 terms of @xor2k's oeis-a365740.R1.H2 chain.
The monotonicity and totient checks are adapted from the same proof.
https://github.com/lefttosolve2/open-math-agents/pull/179745 -/
private theorem phi_seed_sorted {l : List ℕ} (hinc : l.IsChain (· < ·))
    (hφ : (l.map Nat.totient).IsChain (· ≤ ·)) :
    ∀ x ∈ l.toFinset, ∀ y ∈ l.toFinset, x < y → x.totient ≤ y.totient := by
  have hinc' := hinc.pairwise
  have hφ' : l.Pairwise (fun x y => x.totient ≤ y.totient) :=
    List.pairwise_map.mp hφ.pairwise
  intro x hx y hy hxy
  obtain ⟨i, rfl⟩ := List.get_of_mem (List.mem_toFinset.mp hx)
  obtain ⟨j, rfl⟩ := List.get_of_mem (List.mem_toFinset.mp hy)
  apply hφ'.rel_get_of_lt
  rcases lt_trichotomy i j with hij | hij | hij
  · exact hij
  · subst j
    exact (lt_irrefl _ hxy).elim
  · exact (hxy.not_gt (hinc'.rel_get_of_lt hij)).elim

private theorem phi_seed_check (l : List ℕ) (hinc : l.IsChain (· < ·))
    (hb : l.all (fun x => decide (1 ≤ x ∧ x ≤ 31956)) = true)
    (hl : l.length = 3491)
    (hφ : (l.map (fun n => (n / ∏ p ∈ n.primeFactors, p) *
      ∏ p ∈ n.primeFactors, (p - 1))).IsChain (· ≤ ·)) :
    ∃ S : Finset ℕ, S ⊆ Icc 1 31956 ∧
      (∀ x ∈ S, ∀ y ∈ S, x < y → Nat.totient x ≤ Nat.totient y) ∧ 3491 ≤ S.card := by
  refine ⟨l.toFinset, ?_, phi_seed_sorted hinc ?_, ?_⟩
  · intro x hx
    exact mem_Icc.mpr (of_decide_eq_true (List.all_eq_true.mp hb x (List.mem_toFinset.mp hx)))
  · have eq : Nat.totient = (fun n => (n / ∏ p ∈ n.primeFactors, p) *
        ∏ p ∈ n.primeFactors, (p - 1)) := funext Nat.totient_eq_div_primeFactors_mul
    rw [eq]
    exact hφ
  · rw [List.toFinset_card_of_nodup hinc.pairwise.nodup, hl]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
/-- The successive positive gaps of the witness are stored in six-bit little-endian fields. -/
theorem seed : ∃ S : Finset ℕ, S ⊆ Icc 1 31956 ∧
    (∀ x ∈ S, ∀ y ∈ S, x < y → Nat.totient x ≤ Nat.totient y) ∧ 3491 ≤ S.card := by
  let packed : ℕ :=
    0x218418608218618140e58620c30a08610e10c20630438690c48c18a30228c18858228228620a18e10608420641471208618a18e19210210638a09258e48c18419250629429830818611221648241410c18828e70230418638628228609608450640c19430c18c30610210c08c10c20670240c50610848c28c20a08c28e28638431208610858620640228210228e18a38450478609e31030828230a08418840620630a20c30a306486384084a8e10620a09048e48418819218a30c30608c40c20a30608c41e18828828c18618810c188a0210e60c18420c10228c21229a19210609228c38630611208c18418218a1863911c409810678e31228618631208c60688c20610c08c40e18448248a78848a08418830a30860432a08610630858618e30a20611a10e18408460c48211461008418c08628c20418858810218a2184063861022c140e40210e2a418810c48830618610e18460810828210e31020418278a48c39228c20a09218420419239618249c38a18e18a18630c38618478608c28818448c08630a48c30e10248610810620610e2a010e19020640648248419430448830c40218a1882885822981860862824aa29230228218a60818418690218640c18c08c28678810228828608a20a60870258228e30448609228650611830248418829410218a38631018734418620c28228228818450630448219230c18a09c08a30210211209218640c18620628618270231228210258240818a18811a10829848211818618e70260628840210609210620408460279008a09830460618240210649e30810228818421810211a48a18879018819021638610e18c60430c2163063024863044865042123041811d828228e28c20448c20468a20648610630c08409218a18228858660c18240e18420c28828c1865103840aa4062122823041860901881a218e18420a08c60418c38430c18668418860640608618a20628e28608418258830a188d0240e28830a20438408418e19038a38418229e30860408c18409030859a10c18230630658e10c08628e18409060e30a38418608c10e28210c08a18c08618611878210e18a38421818a48c0863181023101881a208630a30e18a19411208a20628261030608c30460639260460638630418218418229818810631448a19a10818a30270228608418e28608c18438a09e10819630828c20419218e10810660818418c08618419410c48c39008630438a09210c78818478830610240c31808c90628620610c48c30228828219218610818430648210609c08c28660620c48419428228218670210e40e28650448c09829418418620640c08611209020431428819609018638630a09828c30218419430610810638430e10e30630a30620c10e18610828c18828638c28e1841821a268408418841e18620a30c09008c28830658608c18468c28812041250618418810c60210818611a11818618230a18e28e18648490230611448448618818430638408c28849608619e40c08438c19218408c40210e40608628c48e18660421619410668628230460810608611418408610638480c78a08630a18c20610c08658c30e11440260408a80628c08610c48810848418818430810858811208438658c08a206406386108304a8c08418604730a20431221228248418261218418620c18a21021260409618229219230e10c18810830630a38a18828c08a09840609715430610609828828210e58608628620c40818460618608658888211418418630278408438430608628230a09048620610618609210e10618e30a09c08c19c08a30cb0610621210e18648450a30649831208438628638a08420658c08490818628631418430620a08a39c18248610c08631218438a18621618230628228c20618450448810c20a18620630461a10618c09e28620408451638610630210231211e20a09c18231210e18418e18628c08408a08c40228810e19228609c38c10278418879018830421618818a18270c18e30430e18460e40230628230a08430270218418618c08a50419218e18610228c50a20439018229220409830a08c18a31248210e10241818c18230628230641208430240e58630811231221818a30608c28211410c18c68610248418e18610c20610e30610828210638618a20a80421210829428210618c09008618648430e10810830408469e30c10648218a20c30612418620611808610631208610c18831228618230a20610608c40228c08430841818829238628828228c09020610618230a98a18210620c30628e40210818648630418c19821218408a30210258228609e19018c18668450418620618c70811418420418c18210e28210841410638a18618e28831819228828818408a20408628c30818a18621620a18e58240638418228e18c28630811e08610840e18628648c30260409021620408630658230610620c28c09228229418438418648c19821030240248409032011e18608c10211208408a09019410620610c38618460c08630c18408670228218408468a38618438a08418270218419a10e28210c30218418810811838631608658609210c18c20438a18848418248421c08c18438448228829209210618620c10818a08c28618e28e18619608611218650438c18a08a20c29209210620628e10630e10c08610630228810e28649a10218420a18230c18a50a08a48818419a10638418848a20610618818408a38439050468418210e10810e18a18218a08c40618840e10218a50c28668408c31030618620648a09818418828828219038610260430810618608a08658618829209008418228639008420c28608618a18c08648c70618230460248611220628e10638630419218818420c31020405120420419820610618840104418c18230c10c08618430819818631031458210228c18210828228818c10630260418618818610818450a30630210c39e10210828830618a18810630c30620418c38611208648c10818a30819009210608c10621211218230610618648618231030608438409008a21210210230a18c38450610231008419818230a38a38610608418830c28630c20a09018660e10638610c20618408c31008c10618828638420a20c10e10828219020a09228210228810618818420a20a18840618818430c20c30419218c08610218418e18438a08419208418810828c18e18640c09030228e3045121840840960861081861061821844811d020628c08618408418c18228c08628230a38421c08448830618438610828c18210818430e30448608c18c10620610210e18430231008a18620630418c30818418620618418620c30a08610604b30608610260418248420418e10230a08431410818610618230a18828230628210830a18811230608a30210c08a2041c710810818418230618418630210e30418608a08430c0861141063841822821864012c608c30610608610618620618418c08438628618218a08418218648a18210620408438610858210210828810705018608618408a08a08418604718418620408628810c20610608418e10228228210c08c1021070461061860411842041881021841c118418618104618408418810210210704a084186086102102102088182102084101042082082041041
  let l := (((List.range 3491).map fun i => (packed >>> (6 * i)) % 64).scanl (· + ·) 0).tail
  apply phi_seed_check l <;> unfold l packed <;> decide +kernel

lemma append_primes (S : Finset ℕ) (t n : ℕ)
    (hs : S ⊆ Finset.Icc 1 t)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x < y → Nat.totient x ≤ Nat.totient y)
    (ht : t ≤ n) :
    let U := (Finset.Ioc t n).filter Nat.Prime
    S ∪ U ⊆ Finset.Icc 1 n ∧
      (∀ x ∈ S ∪ U, ∀ y ∈ S ∪ U, x < y → Nat.totient x ≤ Nat.totient y) ∧
      (S ∪ U).card = S.card + U.card := by
  classical
  dsimp only
  let U := (Finset.Ioc t n).filter Nat.Prime
  change S ∪ U ⊆ _ ∧ _ ∧ _
  have hu {p : ℕ} (hp : p ∈ U) : t < p ∧ p ≤ n ∧ Nat.Prime p := by
    simpa only [U, Finset.mem_filter, Finset.mem_Ioc, and_assoc] using hp
  have hs' {x : ℕ} (hx : x ∈ S) : 1 ≤ x ∧ x ≤ t := Finset.mem_Icc.mp (hs hx)
  have hd : Disjoint S U := Finset.disjoint_left.mpr fun x hx hy =>
    (not_lt_of_ge (hs' hx).2) (hu hy).1
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.mem_Icc.mpr ⟨(hs' hx).1, (hs' hx).2.trans ht⟩
    · exact Finset.mem_Icc.mpr ⟨by have := (hu hx).1; omega, (hu hx).2.1⟩
  · intro x hx y hy hxy
    rcases Finset.mem_union.mp hx with hx | hx <;>
      rcases Finset.mem_union.mp hy with hy | hy
    · exact hc x hx y hy hxy
    · rw [Nat.totient_prime (hu hy).2.2]
      have := Nat.totient_le x
      have := (hs' hx).2
      have := (hu hy).1
      omega
    · have := (hu hx).1
      have := (hs' hy).2
      omega
    · rw [Nat.totient_prime (hu hx).2.2, Nat.totient_prime (hu hy).2.2]
      omega
  · exact Finset.card_union_of_disjoint hd

theorem seed_prefix_bound {n : ℕ} (_hn : 31957 ≤ n) (T : Finset ℕ)
    (ht : T ⊆ (Finset.Icc 1 n).filter (fun u => ¬ Nat.Prime u))
    (hc : ∀ x ∈ T, ∀ y ∈ T, x < y → Nat.totient x ≤ Nat.totient y)
    (bad : ¬ ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 n ∧
      (∀ x ∈ S, ∀ y ∈ S, x < y → Nat.totient x ≤ Nat.totient y) ∧ T.card + 3 ≤ S.card)
    (seed : ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 31956 ∧
      (∀ x ∈ S, ∀ y ∈ S, x < y → Nat.totient x ≤ Nat.totient y) ∧ 3491 ≤ S.card)
    {p : ℕ} (hp : p ∈ (Finset.Icc 31957 n).filter Nat.Prime) :
    3489 + ((Finset.Icc 31957 p).filter Nat.Prime).card ≤
      (T.filter fun u => Nat.totient u < p-1).card := by
  classical
  open Finset in
  have hp' : Nat.Prime p := (mem_filter.mp hp).2
  have hp0 : 31957 ≤ p := (mem_Icc.mp (mem_filter.mp hp).1).1
  have hpn : p ≤ n := (mem_Icc.mp (mem_filter.mp hp).1).2
  obtain ⟨S, hs, hsc, hsize⟩ := seed
  let A := S ∪ (Ioc 31956 p).filter Nat.Prime
  let H := T.filter fun u => ¬ Nat.totient u < p-1
  obtain ⟨ha, hac, hasize⟩ := append_primes S 31956 p hs hsc (by omega)
  change A ⊆ _ at ha
  change (∀ x ∈ A, ∀ y ∈ A, x < y → Nat.totient x ≤ Nat.totient y) at hac
  change A.card = S.card + ((Ioc 31956 p).filter Nat.Prime).card at hasize
  have hu {u : ℕ} (hu : u ∈ H) : p < u := by
    have hut : u ∈ T := (mem_filter.mp hu).1
    have hupr : ¬ Nat.Prime u := (mem_filter.mp (ht hut)).2
    have hu1 : 1 ≤ u := (mem_Icc.mp (mem_filter.mp (ht hut)).1).1
    have huφ : p-1 ≤ Nat.totient u := by
      have := (mem_filter.mp hu).2
      omega
    by_contra! hh
    have hne : u ≠ p := fun he => hupr (he ▸ hp')
    by_cases he : u = 1
    · subst u
      rw [Nat.totient_one] at huφ
      omega
    · have := Nat.totient_lt u (by omega)
      omega
  have haφ {u : ℕ} (hu : u ∈ A) : Nat.totient u ≤ p-1 := by
    have hu' : u ≤ p := (mem_Icc.mp (ha hu)).2
    by_cases he : u = p
    · subst u
      rw [Nat.totient_prime hp']
    · have := Nat.totient_le u
      omega
  have hd : Disjoint A H := disjoint_left.mpr fun u hu hv =>
    (not_lt_of_ge (mem_Icc.mp (ha hu)).2) (‹∀ {u : ℕ}, u ∈ H → p < u› hv)
  have hsub : A ∪ H ⊆ Icc 1 n := by
    intro u hu'
    rcases mem_union.mp hu' with hu' | hu'
    · exact mem_Icc.mpr ⟨(mem_Icc.mp (ha hu')).1, (mem_Icc.mp (ha hu')).2.trans hpn⟩
    · exact (mem_filter.mp (ht (mem_filter.mp hu').1)).1
  have hchain : ∀ x ∈ A ∪ H, ∀ y ∈ A ∪ H, x < y → Nat.totient x ≤ Nat.totient y := by
    intro x hx y hy hxy
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact hac x hx y hy hxy
    · exact (haφ hx).trans (by have := (mem_filter.mp hy).2; omega)
    · have := hu hx
      have := (mem_Icc.mp (ha hy)).2
      omega
    · exact hc x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hxy
  have hi : (Ioc 31956 p).filter Nat.Prime = (Icc 31957 p).filter Nat.Prime := by
    ext u
    simp only [mem_filter, mem_Ioc, mem_Icc]
    have hh : 31956 < u ↔ 31957 ≤ u := by omega
    rw [hh]
  have hpart : (T.filter fun u => Nat.totient u < p-1).card + H.card = T.card :=
    card_filter_add_card_filter_not _
  rw [hi] at hasize
  have hnot : ¬ T.card + 3 ≤ (A ∪ H).card :=
    fun hh => bad ⟨A ∪ H, hsub, hchain, hh⟩
  rw [card_union_of_disjoint hd] at hnot
  omega

/-- Ranks in a finite subset of the naturals fill an initial interval. -/
private theorem rank_at (T : Finset ℕ) (j : ℕ) (hj : j < T.card) :
    ∃ x ∈ T, (T.filter fun a => a < x).card = j := by
  let r (x : ℕ) := (T.filter fun a => a < x).card
  have grow {x y : ℕ} (hx : x ∈ T) (lt : x < y) : r x < r y := by
    apply card_lt_card
    refine ⟨?_,?_⟩
    · intro z hz
      obtain ⟨hz,h⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hz,lt_trans h lt⟩
    · intro sub
      exact lt_irrefl x (mem_filter.mp (sub (mem_filter.mpr ⟨hx,lt⟩))).2
  have inj : Set.InjOn r ↑T := by
    intro x hx y hy he
    rcases lt_trichotomy x y with h|h|h
    · exact ((grow hx h).ne he).elim
    · exact h
    · exact ((grow hy h).ne he.symm).elim
  have eq : T.image r = range T.card := by
    apply eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      apply mem_range.mpr
      apply card_lt_card
      exact ⟨filter_subset _ _,fun h => lt_irrefl x (mem_filter.mp (h hx)).2⟩
    · rw [card_image_of_injOn inj,card_range]
  have h : j ∈ T.image r := by rw [eq]; exact mem_range.mpr hj
  exact mem_image.mp h

/-- Take the pointwise maximum of the ordered Hall assignment and the
ordered sequence of ranks forced by the initial witness. Both respect
the upper totient cutoff, and the maximum keeps both lower bounds. -/
theorem shifted_blockers {n : ℕ} (hn : 31957 ≤ n) (T : Finset ℕ)
    (ht : T ⊆ (Icc 1 n).filter (fun m => ¬ Nat.Prime m))
    (hc : ∀ x ∈ T, ∀ y ∈ T, x < y → Nat.totient x ≤ Nat.totient y)
    (bad : ¬ ∃ S : Finset ℕ, S ⊆ Icc 1 n ∧
      (∀ u ∈ S, ∀ v ∈ S, u < v → Nat.totient u ≤ Nat.totient v) ∧ T.card + 3 ≤ S.card) :
    let P := (Icc 31957 n).filter Nat.Prime
    ∃ f : P → ℕ, StrictMono f ∧
      ∀ p, f p ∈ T ∧ (p : ℕ) < f p ∧ Nat.totient (f p) < (p : ℕ)-1 ∧
        3489 ≤ (T.filter fun x => x < f p).card := by
  let P := (Icc 31957 n).filter Nat.Prime
  let C (p : P) := (Icc 31957 (p : ℕ)).filter Nat.Prime
  have self (p : P) : (p : ℕ) ∈ C p := by
    obtain ⟨h,hp⟩ := mem_filter.mp p.property
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp h).1,le_rfl⟩,hp⟩
  have counts {p q : P} (lt : p < q) : (C p).card < (C q).card := by
    have l : (p : ℕ) < q := lt
    apply card_lt_card
    constructor
    · intro x hx
      obtain ⟨h,hx⟩ := mem_filter.mp hx
      obtain ⟨a,b⟩ := mem_Icc.mp h
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨a,b.trans l.le⟩,hx⟩
    · intro sub
      exact (not_le_of_gt l) (mem_Icc.mp (mem_filter.mp (sub (self q))).1).2
  let j (p : P) := 3488 + (C p).card
  have pre (p : P) : j p < (T.filter fun x => Nat.totient x < (p : ℕ)-1).card := by
    have h : 3489 + (C p).card ≤ (T.filter fun x => Nat.totient x < (p : ℕ)-1).card :=
      seed_prefix_bound hn T ht hc bad seed p.property
    dsimp only [j]
    omega
  have hsel (p : P) := rank_at T (j p)
    (lt_of_lt_of_le (pre p) (card_le_card (filter_subset _ _)))
  choose u hu hr using hsel
  have rmono {x y : ℕ} (h : x ≤ y) :
      (T.filter fun a => a < x).card ≤ (T.filter fun a => a < y).card := by
    apply card_le_card
    intro a ha
    obtain ⟨ha,l⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨ha,lt_of_lt_of_le l h⟩
  have mono_u : StrictMono u := by
    intro p q lt
    by_contra! rev
    have rk := rmono rev
    rw [hr,hr] at rk
    have h := counts lt
    dsimp only [j] at rk
    omega
  have cut (p : P) : Nat.totient (u p) < (p : ℕ)-1 := by
    by_contra! h
    have sub : (T.filter fun x => Nat.totient x < (p : ℕ)-1) ⊆
        (T.filter fun x => x < u p) := by
      intro x hx
      obtain ⟨hx,l⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨hx,?_⟩
      rcases lt_trichotomy x (u p) with lt|e|lt
      · exact lt
      · exact (l.not_ge (e ▸ h)).elim
      · exact (l.not_ge (h.trans (hc _ (hu p) _ hx lt))).elim
    have hh := card_le_card sub
    rw [hr] at hh
    exact (pre p).not_ge hh
  let P₀ := (Icc 5 n).filter Nat.Prime
  let emb (p : P) : P₀ := ⟨p.val,by
    obtain ⟨h,hp⟩ := mem_filter.mp p.property
    obtain ⟨a,b⟩ := mem_Icc.mp h
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,b⟩,hp⟩⟩
  obtain ⟨f,mono_f,bf⟩ := sorted_blockers (by omega : 5 ≤ n) T ht hc bad
  let g (p : P) := max (f (emb p)) (u p)
  have mono_g : StrictMono g := by
    intro p q lt
    have h := mono_f (show emb p < emb q from lt)
    have l := mono_u lt
    dsimp only [g]
    omega
  refine ⟨g,mono_g,fun p => ?_⟩
  have pp : 0 < (C p).card := card_pos.mpr ⟨_,self p⟩
  have rp := hr p
  have bound : 3489 ≤ (T.filter fun x => x < g p).card := by
    apply le_trans _ (rmono (le_max_right (f (emb p)) (u p)))
    rw [rp]
    dsimp only [j]
    omega
  obtain ⟨hmem,low,high⟩ := bf (emb p)
  have pl : (p : ℕ) < g p := lt_of_lt_of_le low (le_max_left _ _)
  refine ⟨?_,pl,?_,bound⟩
  · rcases le_total (u p) (f (emb p)) with e|e
    · simpa only [g,max_eq_left e] using hmem
    · simpa only [g,max_eq_right e] using hu p
  · rcases le_total (u p) (f (emb p)) with e|e
    · rw [show g p = f (emb p) from max_eq_left e]
      exact high
    · rw [show g p = u p from max_eq_right e]
      exact cut p

/-- A finite question on the union of two rectangles in the label-totient
plane. Primes are allowed. A cover by 3490 decreasing lists suffices. -/
def H1 : Prop :=
  ∀ A : Finset ℕ, (∀ x ∈ A, 1 ≤ x ∧
    ((x < 31983 ∧ Nat.totient x ≤ 30900) ∨ (x < 32046 ∧ Nat.totient x ≤ 16006))) →
    (∀ x ∈ A, ∀ y ∈ A, x < y → Nat.totient x ≤ Nat.totient y) → A.card ≤ 3490

/-- Assign a later label to each prime from 31957, in increasing order.
If the assigned totients are nondecreasing and each is strictly below the
corresponding prime's totient, one assignment meets the indicated bounds. -/
def H2 : Prop :=
  ∀ n : ℕ, 31957 ≤ n →
    let P := (Icc 31957 n).filter Nat.Prime
    ∀ f : P → ℕ, StrictMono f →
      (∀ p : P, (p : ℕ) < f p ∧ f p ≤ n ∧ Nat.totient (f p) < (p : ℕ)-1) →
      (∀ p q : P, p < q → Nat.totient (f p) ≤ Nat.totient (f q)) →
      ∃ p : P, (f p ≤ 31983 ∧ Nat.totient (f p) ≤ 30900) ∨
           (f p ≤ 32046 ∧ Nat.totient (f p) ≤ 16006)

theorem main : H1 → H2 → OMA.R_oeis_a365740_R2.H2 := by
  intro boxes hit n hn T ht hc _
  by_contra bad
  obtain ⟨f,hf,h⟩ := shifted_blockers hn T ht hc bad
  obtain ⟨p,cut⟩ := hit n hn f hf
    (fun p => ⟨(h p).2.1,(mem_Icc.mp (mem_filter.mp (ht (h p).1)).1).2,(h p).2.2.1⟩)
    (fun p q lt => hc _ (h p).1 _ (h q).1 (hf lt))
  let A := T.filter fun x => x < f p
  have sub : A ⊆ T := filter_subset _ _
  have ha : A ⊆ Icc 1 n := fun _ hx => (mem_filter.mp (ht (sub hx))).1
  have np : ∀ x ∈ A, ¬ Nat.Prime x := fun _ hx => (mem_filter.mp (ht (sub hx))).2
  obtain ⟨hs,hsort,hsize⟩ := add23 (by omega : 3 ≤ n) A ha
    (fun h₂ => np _ h₂ Nat.prime_two) (fun h₃ => np _ h₃ Nat.prime_three)
    (fun _ hx _ hy lt => hc _ (sub hx) _ (sub hy) lt)
  have lim := boxes (insert 2 (insert 3 A)) (by
    intro x hx
    refine ⟨(mem_Icc.mp (hs hx)).1,?_⟩
    rcases mem_insert.mp hx with rfl|hx
    · exact Or.inl ⟨by decide, (Nat.totient_le _).trans (by decide)⟩
    rcases mem_insert.mp hx with rfl|hx
    · exact Or.inl ⟨by decide, (Nat.totient_le _).trans (by decide)⟩
    have lt : x < f p := (mem_filter.mp hx).2
    have le := hc x (sub hx) _ (h p).1 lt
    rcases cut with l|r
    · exact Or.inl ⟨lt_of_lt_of_le lt l.1,le.trans l.2⟩
    · exact Or.inr ⟨lt_of_lt_of_le lt r.1,le.trans r.2⟩) hsort
  have many : 3489 ≤ A.card := (h p).2.2.2
  rw [hsize] at lim
  omega

end OMA.R_oeis_a365740_R2_H2_R1
