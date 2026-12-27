import OMAReductions.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1
open Turing StateTransition

private def expand (b : Bool) : List Bool := [true, true, true, b, true, false]

private def scan : List Bool → List Bool
  | [] => []
  | false :: xs => false :: scan xs
  | [true] => []
  | true :: b :: xs => expand b ++ scan xs

private def scanSteps : List Bool → ℕ
  | [] => 1
  | false :: xs => scanSteps xs + 1
  | [true] => 1
  | true :: _ :: xs => scanSteps xs + 1

private abbrev machine : FinTM2 where
  K := Fin 2
  k₀ := 0
  k₁ := 0
  Γ _ := Bool
  Λ := Fin 3
  main := 0
  σ := Option Bool
  initialState := none
  Γk₀Fin := inferInstanceAs (Fintype Bool)
  m
    | 0 => .push 1 (fun _ => true) (.goto fun _ => 1)
    | 1 =>
      .pop 0 (fun _ b => b)
        (.branch Option.isSome
          (.branch (fun b => b.getD false)
            (.pop 0 (fun _ b => b)
              (.branch Option.isSome
                (.push 1 (fun _ => true)
                  (.push 1 (fun _ => true)
                    (.push 1 (fun _ => true)
                      (.push 1 (fun b => b.getD false)
                        (.push 1 (fun _ => true)
                          (.push 1 (fun _ => false)
                            (.load (fun _ => none) (.goto fun _ => 1))))))))
                (.goto fun _ => 2)))
            (.push 1 (fun _ => false) (.load (fun _ => none) (.goto fun _ => 1))))
          (.goto fun _ => 2))
    | 2 =>
      .pop 1 (fun _ b => b)
        (.branch Option.isSome
          (.push 0 (fun b => b.getD false) (.load (fun _ => none) (.goto fun _ => 2)))
          .halt)

private abbrev cfg (l : Option (Fin 3)) (xs acc : List Bool) : machine.Cfg :=
  ⟨l, none, fun k => if k = 0 then xs else acc⟩

private theorem start (xs : List Bool) :
    machine.step (cfg (some 0) xs []) = some (cfg (some 1) xs [true]) := by
  change TM2.step machine.m ⟨some 0, _, _⟩ = some ⟨some 1, _, _⟩
  simp [machine, TM2.step, TM2.stepAux]
  funext k
  fin_cases k <;> rfl

private theorem scan_end (acc : List Bool) :
    machine.step (cfg (some 1) [] acc) = some (cfg (some 2) [] acc) := by
  change TM2.step machine.m ⟨some 1, _, _⟩ = some ⟨some 2, _, _⟩
  simp [machine, TM2.step, TM2.stepAux]

private theorem scan_truncated (acc : List Bool) :
    machine.step (cfg (some 1) [true] acc) = some (cfg (some 2) [] acc) := by
  change TM2.step machine.m ⟨some 1, _, _⟩ = some ⟨some 2, _, _⟩
  simp [machine, TM2.step, TM2.stepAux]
  funext k
  fin_cases k <;> rfl

private theorem scan_boundary (xs acc : List Bool) :
    machine.step (cfg (some 1) (false :: xs) acc) = some (cfg (some 1) xs (false :: acc)) := by
  change TM2.step machine.m ⟨some 1, _, _⟩ = some ⟨some 1, _, _⟩
  simp [machine, TM2.step, TM2.stepAux]
  funext k
  fin_cases k <;> rfl

private theorem scan_bit (b : Bool) (xs acc : List Bool) :
    machine.step (cfg (some 1) (true :: b :: xs) acc) =
      some (cfg (some 1) xs ((expand b).reverse ++ acc)) := by
  change TM2.step machine.m ⟨some 1, _, _⟩ = some ⟨some 1, _, _⟩
  simp [machine, TM2.step, TM2.stepAux, expand]
  funext k
  fin_cases k <;> rfl

private theorem scan_run (xs acc : List Bool) :
    (flip bind machine.step)^[scanSteps xs] (some (cfg (some 1) xs acc)) =
      some (cfg (some 2) [] ((scan xs).reverse ++ acc)) := by
  match xs with
  | [] => exact scan_end acc
  | [true] => exact scan_truncated acc
  | false :: xs =>
    rw [scanSteps, Function.iterate_succ_apply]
    change (flip bind machine.step)^[scanSteps xs] (machine.step (cfg (some 1) (false :: xs) acc)) = _
    rw [scan_boundary, scan_run xs (false :: acc)]
    simp [scan, List.reverse_cons, List.append_assoc]
  | true :: b :: xs =>
    rw [scanSteps, Function.iterate_succ_apply]
    change (flip bind machine.step)^[scanSteps xs] (machine.step (cfg (some 1) (true :: b :: xs) acc)) = _
    rw [scan_bit, scan_run xs ((expand b).reverse ++ acc)]
    simp [scan, List.reverse_append, List.append_assoc]
termination_by xs.length

private theorem reverse_run (xs acc : List Bool) :
    (flip bind machine.step)^[xs.length + 1] (some (cfg (some 2) acc xs)) =
      some (cfg none (xs.reverse ++ acc) []) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.length_nil, zero_add, Function.iterate_one]
    change TM2.step machine.m ⟨some 2, _, _⟩ = some ⟨none, _, _⟩
    simp [machine, TM2.step, TM2.stepAux]
  | cons b xs ih =>
    have hs : machine.step (cfg (some 2) acc (b :: xs)) = some (cfg (some 2) (b :: acc) xs) := by
      change TM2.step machine.m ⟨some 2, _, _⟩ = some ⟨some 2, _, _⟩
      simp [machine, TM2.step, TM2.stepAux]
      funext k
      fin_cases k <;> rfl
    rw [List.length_cons, Function.iterate_succ_apply]
    change (flip bind machine.step)^[xs.length + 1] (machine.step (cfg (some 2) acc (b :: xs))) = _
    rw [hs, ih (b :: acc), List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem scan_bounds (xs : List Bool) :
    scanSteps xs ≤ xs.length + 1 ∧ (scan xs).length ≤ 3 * xs.length := by
  match xs with
  | [] => decide
  | [true] => decide
  | false :: xs =>
    have h := scan_bounds xs
    simp only [scanSteps, scan, List.length_cons]
    omega
  | true :: b :: xs =>
    have h := scan_bounds xs
    have he : (expand b).length = 6 := rfl
    simp only [scanSteps, scan, List.length_cons, List.length_append, he]
    omega
termination_by xs.length

private def unpack (xs : List Bool) : List Bool := true :: scan xs

private theorem unpack_poly :
    Nonempty (TM2ComputableInPolyTime id id unpack) := by
  refine ⟨{
    tm := machine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 4 * Polynomial.X + Polynomial.C 4
    outputsFun := fun xs => ?_
  }⟩
  change TM2OutputsInTime machine (List.map (Equiv.refl Bool).invFun xs)
    (some (List.map (Equiv.refl Bool).invFun (unpack xs)))
    ((Polynomial.C 4 * Polynomial.X + Polynomial.C 4).eval xs.length)
  have hmap (bs : List Bool) : List.map (Equiv.refl Bool).invFun bs = bs := List.map_id bs
  rw [hmap xs, hmap (unpack xs)]
  have hinit : initList machine xs = cfg (some 0) xs [] := by
    dsimp [initList, cfg, machine]
  have hhalt : cfg none (unpack xs) [] = haltList machine (unpack xs) := by
    dsimp [haltList, cfg, machine]
  let z := (scan xs).reverse ++ [true]
  let e0 : EvalsTo machine.step (initList machine xs) (some (cfg (some 1) xs [true])) := by
    refine ⟨1, ?_⟩
    rw [hinit, Function.iterate_one]
    exact start xs
  let e1 : EvalsTo machine.step (cfg (some 1) xs [true]) (some (cfg (some 2) [] z)) :=
    ⟨scanSteps xs, scan_run xs [true]⟩
  let e2 : EvalsTo machine.step (cfg (some 2) [] z) (some (haltList machine (unpack xs))) := by
    refine ⟨z.length + 1, ?_⟩
    have hj := reverse_run z []
    have hz : z.reverse = unpack xs := by simp [z, unpack]
    rw [List.append_nil, hz, hhalt] at hj
    exact hj
  let eAll := EvalsTo.trans machine.step _ _ _ (EvalsTo.trans machine.step _ _ _ e0 e1) e2
  refine ⟨eAll, ?_⟩
  have h0 : e0.steps = 1 := rfl
  have h1 : e1.steps = scanSteps xs := rfl
  have h2 : e2.steps = z.length + 1 := rfl
  have hz : z.length = (scan xs).length + 1 := by simp [z]
  have hb := scan_bounds xs
  simp only [eAll, EvalsTo.trans, h0, h1, h2, hz,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

private def delimit (xs : List Bool) : List Bool := xs.flatMap (fun b => [true, b]) ++ [false]

private def encodePacket (xs : List (List Bool)) : List Bool :=
  (xs.map fun x => delimit (x.flatMap fun b => [true, b, false])).flatten

private theorem scan_delimit (xs rest : List Bool) :
    scan (delimit xs ++ rest) = delimit (xs.flatMap fun b => [true, b, false]) ++ scan rest := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    change expand b ++ scan (delimit xs ++ rest) =
      expand b ++ (delimit (xs.flatMap fun b => [true, b, false]) ++ scan rest)
    rw [ih]

private theorem scan_fields (xs : List (List Bool)) :
    scan (xs.map delimit).flatten = encodePacket xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.flatten_cons, scan_delimit, ih, encodePacket]

theorem unpack_packet (ctx : List Bool) (qs : List (List Bool)) :
    unpack (delimit ctx ++ (qs.map delimit).flatten) = true :: encodePacket (ctx :: qs) :=
  congrArg (List.cons true) (scan_fields (ctx :: qs))

end OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1.H1 :=
  ⟨_, OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1.unpack_poly, OMA.P_mo_403860_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R1_H2_R1_H1.unpack_packet⟩
