import OMAReductions.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_403860

open private Dec Dec.N Dec.r Dec.sz Dec.nd Dec.sid Dec.emb Dec.spl
  SplitD SplitD.i1 SplitD.i2 SplitD.inX SplitD.w SplitD.e1 SplitD.w1 SplitD.e2 SplitD.w2
  Valid is2SC isSplit sgn natE splitE encS pack from OMAReductions.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1

open private Source SourceOK ResultOK packet planBits build from OMAReductions.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1
open private blockBits rule listBits outBits outputCell matrixKey OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1.blocks from OMAReductions.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1
open private Out Out.literal Block Block.mk Source.small Source.brace Source.split from OMAReductions.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1

open private flatOf squareBits labeled layout squares suffix badFlag from
  OMAReductions.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1

namespace OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H4_R1

private abbrev Bits := List Bool

private def componentFields {m : ℕ} (D : Dec m) : List Bits :=
  List.ofFn fun c => natE (Dec.sid D c).val ++
    (List.ofFn fun a => natE (Dec.emb D c a).val).flatten

private def routeContext {m : ℕ} (D : Dec m) : Bits :=
  packet (natE m :: componentFields D)

private def job (idx : ℕ) (mat : Bits) (flag : Bool) (result split : Bits) : Bits :=
  packet [natE idx, mat, [flag], result, split]

private def jobs {m : ℕ} (D : Dec m) (res : Fin (Dec.N D) → Bits)
    (flag : Fin (Dec.N D) → Bool) : List Bits :=
  List.ofFn fun t => job t.val (squareBits (Dec.sz D t, flatOf (Dec.nd D t)))
    (flag t) (res t) (splitE (Dec.spl D t))

private def dispatch (f g : Bits → Bits) : Bits → Bits :=
  fun input => match f input with
  | false :: rest => rest
  | true :: rest => g rest
  | [] => []

private def encodeBlock {m : ℕ} {D : Dec m} {t : Fin (Dec.N D)} (s : Source D t) : Bits :=
  blockBits (Block.mk t.val (List.ofFn fun i => List.ofFn fun j => rule s i j))

private noncomputable def routing {m : ℕ} (D : Dec m) : Bits :=
  listBits outBits
    (Out.literal true ::
     ((natE m ++ natE (2 * m)).map (Out.literal) ++
       (List.ofFn fun (i : Fin m) =>
         List.ofFn fun (j : Fin (2 * m)) =>
           if h : j.val < m then outputCell (matrixKey D i ⟨j.val, h⟩) true
           else outputCell (matrixKey D i ⟨j.val - m, by omega⟩) false).flatten))

-- Detect a failed node, or collect the per-node compiler jobs and routing context.
def H1 : Prop :=
  ∃ f : Bits → Bits, Nonempty (Turing.TM2ComputableInPolyTime id id f) ∧
    ∀ (m : ℕ) (A : Fin m → Fin m → Bool) (D : Dec m)
      (res : Fin (Dec.N D) → Bits) (flag : Fin (Dec.N D) → Bool),
      let input := labeled (List.ofFn flag) (layout (squares D) (suffix A D res))
      ((∃ t, badFlag D res flag t) → f input = false :: false :: false :: true :: encode A) ∧
      ((∀ t, ¬ badFlag D res flag t) →
        f input = true :: pack (routeContext D) (jobs D res flag))

-- A single node produces its block of instructions. Small nodes have at most
-- six off-diagonal positions. Brace nodes read the supplied signing.
-- Split nodes find local indices in the two recorded vertex lists.
def H2 : Prop :=
  ∃ comp : Bits → Bits, Nonempty (Turing.TM2ComputableInPolyTime id id comp) ∧
    ∀ (m : ℕ) (D : Dec m) (t : Fin (Dec.N D)),
      let n := Dec.sz D t
      let A := Dec.nd D t
      let mat := squareBits (n, flatOf A)
      (∀ res spl, n ≤ 3 → (∀ i, A i i = true) → ¬ (n = 3 ∧ ∀ i j, A i j = true) →
        ∃ S, sgn A S ∧ Matrix.det S = matchings A ∧ (∀ i, S i i = 1) ∧
          comp (job t.val mat false res spl) = encodeBlock (Source.small S)) ∧
      (∀ S spl, 4 ≤ n → (∀ i, A i i = true) → sgn A S →
        comp (job t.val mat true (true :: encS S) spl) = encodeBlock (Source.brace S)) ∧
      (∀ s res, 4 ≤ n →
        isSplit A (Dec.nd D (SplitD.i1 s)) (Dec.nd D (SplitD.i2 s))
          (SplitD.inX s) (SplitD.w s) (SplitD.e1 s) (SplitD.w1 s) (SplitD.e2 s) (SplitD.w2 s) →
        comp (job t.val mat false res (splitE (some s))) = encodeBlock (Source.split s))

-- Run the same compiler on every job, preserving the routing context.
def H3 : Prop :=
  ∀ comp : Bits → Bits, Nonempty (Turing.TM2ComputableInPolyTime id id comp) →
    ∃ f : Bits → Bits, Nonempty (Turing.TM2ComputableInPolyTime id id f) ∧
      ∀ (ctx : Bits) (jobs : List Bits), f (pack ctx jobs) = true :: pack ctx (jobs.map comp)

-- The final stage emits the serialized block count, blocks and output instructions.
def H4 : Prop :=
  ∃ f : Bits → Bits, Nonempty (Turing.TM2ComputableInPolyTime id id f) ∧
    ∀ (m : ℕ) (A : Fin m → Fin m → Bool) (D : Dec m), Valid A D →
      ∀ codes : List Bits, f (pack (routeContext D) codes) =
        true :: (natE codes.length ++ codes.flatten ++ routing D)

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1.H4 := by
  rintro ⟨scan, ⟨hscan⟩, scanSpec⟩ ⟨compile, hcompile, compileSpec⟩ hmap
    ⟨route, ⟨hroute⟩, routeSpec⟩
  obtain ⟨mapCompile, ⟨hmapCompile⟩, mapSpec⟩ := hmap compile hcompile
  obtain ⟨htail⟩ := OMA.R_mo_403860_R1_H2_R1_H2_R1.tm2_cond_comp hmapCompile hroute
  refine ⟨dispatch scan (dispatch mapCompile route),
    OMA.R_mo_403860_R1_H2_R1_H2_R1.tm2_cond_comp hscan htail, ?_⟩
  intro m A D hd res flag hr hf
  obtain ⟨hfail, hgood⟩ := scanSpec m A D res flag
  constructor
  · intro bad
    simp only [dispatch, hfail bad]
  · intro good
    have sourceAt (t : Fin (Dec.N D)) :
        ∃ s : Source D t, SourceOK res t s ∧
          compile (job t.val (squareBits (Dec.sz D t, flatOf (Dec.nd D t)))
            (flag t) (res t) (splitE (Dec.spl D t))) = encodeBlock s := by
      obtain ⟨small, brace, split⟩ := compileSpec m D t
      try dsimp only at small brace split
      by_cases hn : Dec.sz D t ≤ 3
      · have hflag : flag t = false := by
          cases h : flag t
          · rfl
          · have := ((hf t).mp h).1
            omega
        obtain ⟨S, hS, hdet, hdiag, hcode⟩ :=
          small (res t) (splitE (Dec.spl D t)) hn (hd.2.2.2.2.2.1 t)
            (fun h => good t (Or.inl h))
        refine ⟨Source.small S, ⟨hn, hS, hdet, hdiag⟩, ?_⟩
        rw [hflag, hcode]
      by_cases hflag : flag t = true
      · have hbrace := (hf t).mp hflag
        rcases hr t hbrace with ⟨S, hS, henc⟩ | hbad
        · refine ⟨Source.brace S, ⟨hbrace, hS, henc⟩, ?_⟩
          rw [hflag, henc, brace S _ hbrace.1 (hd.2.2.2.2.2.1 t) hS]
        · exact (good t (Or.inr ⟨hflag, hbad⟩)).elim
      have hfalse : flag t = false := Bool.eq_false_iff.mpr hflag
      rcases hd.2.2.2.2.2.2 t with hsmall | hbrace | ⟨s, heq, h1, h2, hs⟩
      · exact (hn hsmall).elim
      · exact (hflag ((hf t).mpr hbrace)).elim
      · refine ⟨Source.split s, ⟨h1, h2, hs⟩, ?_⟩
        rw [hfalse, heq, split s _ (by omega) hs]
    classical
    let src : ∀ t, Source D t := fun t => (sourceAt t).choose
    have hcodes : (jobs D res flag).map compile =
        (OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1.blocks src).map blockBits := by
      simp only [jobs, OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1.blocks, List.map_ofFn, Function.comp_def]
      exact congrArg List.ofFn (funext fun t => (sourceAt t).choose_spec.2)
    refine ⟨src, fun t => (sourceAt t).choose_spec.1, ?_⟩
    rw [show dispatch scan (dispatch mapCompile route)
        (labeled (List.ofFn flag) (layout (squares D) (suffix A D res))) =
        route (pack (routeContext D) ((jobs D res flag).map compile)) by
      simp only [dispatch, hgood good, mapSpec]]
    rw [routeSpec m A D hd, hcodes]
    simp only [List.length_map]
    rfl

end OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1_H4_R1
