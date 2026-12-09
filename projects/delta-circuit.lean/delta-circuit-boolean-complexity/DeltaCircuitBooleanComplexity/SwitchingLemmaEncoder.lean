/-
# Switching Lemma：Beame 编码器与解码器

坏限制的计数通过单射：坏限制连同规范树路径被编码为

* 像限制：把路径变量固定为其文字满足值的限制；
* 建议序列：每步给出文字在原项中的位置、路径取值、是否为块尾。

解码器从像限制与建议序列恢复路径变量，从而恢复原限制。
本文件定义（燃料式）编码器与解码器及其基本性质。
-/
import DeltaCircuitBooleanComplexity.SwitchingLemmaComposition
import DeltaCircuitBooleanComplexity.SwitchingLemmaCounting

namespace DeltaCircuit.BooleanComplexity

/-- 单步建议：项内位置、路径取值、是否块尾。 -/
structure SwitchingAdvice (inputCount : Nat) where
  position : Nat
  value : Bool
  last : Bool

/-- 编码一个块：`free` 是首项的自由文字及其原始位置，`entries` 是路径条目。
返回建议、更新后的满足值函数、已消耗的路径赋值。 -/
def encodeChunk (free : List (Literal inputCount × Nat))
    (entries : List (Fin inputCount × Bool)) (gamma : Fin inputCount → Bool) :
    List (SwitchingAdvice inputCount) × (Fin inputCount → Bool) ×
      List (Fin inputCount × Bool) :=
  match free, entries with
  | [], _ => ([], gamma, [])
  | _, [] => ([], gamma, [])
  | (literal, position) :: freeRest, entry :: entryRest =>
      let gamma' := Function.update gamma literal.index literal.value
      let (advice, finalGamma, consumed) := encodeChunk freeRest entryRest gamma'
      (⟨position, entry.2, freeRest.isEmpty⟩ :: advice, finalGamma,
        (literal.index, entry.2) :: consumed)

/-- 燃料式逐块编码。 -/
def encodeFromAux : Nat → Dnf inputCount → (Fin inputCount → Option Bool) →
    (Fin inputCount → Bool) → List (Fin inputCount × Bool) →
    List (SwitchingAdvice inputCount) × (Fin inputCount → Bool) ×
      List (Fin inputCount × Bool)
  | 0, _, _, gamma, _ => ([], gamma, [])
  | fuel + 1, dnf, restriction, gamma, path =>
      match path with
      | [] => ([], gamma, [])
      | entry :: entries =>
          match Dnf.firstLive restriction dnf with
          | none => ([], gamma, [])
          | some term =>
              let free := Term.freeWithPositions restriction term
              match hfree : free with
              | [] => ([], gamma, [])
              | _ :: _ =>
                  let chunkLength := min free.length (entry :: entries).length
                  let chunkEntries := (entry :: entries).take chunkLength
                  let (advice, gamma', consumed) := encodeChunk free chunkEntries gamma
                  let restriction' := DecisionTree.updateAll restriction consumed
                  let (restAdvice, finalGamma, restConsumed) :=
                    encodeFromAux fuel dnf restriction' gamma'
                      ((entry :: entries).drop chunkLength)
                  (advice ++ restAdvice, finalGamma, consumed ++ restConsumed)

/-- 沿路径逐块编码。 -/
def encodeFrom (dnf : Dnf inputCount) (restriction : Fin inputCount → Option Bool)
    (gamma : Fin inputCount → Bool) (path : List (Fin inputCount × Bool)) :
    List (SwitchingAdvice inputCount) × (Fin inputCount → Bool) ×
      List (Fin inputCount × Bool) :=
  encodeFromAux path.length dnf restriction gamma path

/-- 解码一个块：`term` 是块开始时的首活原始项。 -/
def decodeChunk (term : Term inputCount) (assignment : Fin inputCount → Option Bool)
    (advice : List (SwitchingAdvice inputCount)) :
    Option (List (Fin inputCount) × (Fin inputCount → Option Bool) ×
      List (SwitchingAdvice inputCount)) :=
  match advice with
  | [] => some ([], assignment, [])
  | current :: rest =>
      match term[current.position]? with
      | none => none
      | some literal =>
          let assignment' := Function.update assignment literal.index (some current.value)
          if current.last then
            some ([literal.index], assignment', rest)
          else
            match decodeChunk term assignment' rest with
            | none => none
            | some (recovered, final, remaining) =>
                some (literal.index :: recovered, final, remaining)

/-- 燃料式逐块解码。 -/
def decodeFromAux : Nat → Dnf inputCount → (Fin inputCount → Option Bool) →
    List (SwitchingAdvice inputCount) →
    Option (List (Fin inputCount) × (Fin inputCount → Option Bool))
  | 0, _, assignment, advice =>
      match advice with
      | [] => some ([], assignment)
      | _ => none
  | fuel + 1, dnf, assignment, advice =>
      match advice with
      | [] => some ([], assignment)
      | current :: rest =>
          match Dnf.firstLive assignment dnf with
          | none => none
          | some term =>
              match decodeChunk term assignment (current :: rest) with
              | none => none
              | some (recovered, assignment', remaining) =>
                  match decodeFromAux fuel dnf assignment' remaining with
                  | none => none
                  | some (moreRecovered, final) =>
                      some (recovered ++ moreRecovered, final)

/-- 沿建议序列逐块解码。 -/
def decodeFrom (dnf : Dnf inputCount) (assignment : Fin inputCount → Option Bool)
    (advice : List (SwitchingAdvice inputCount)) :
    Option (List (Fin inputCount) × (Fin inputCount → Option Bool)) :=
  decodeFromAux advice.length dnf assignment advice

/-- 解码为限制：把恢复的变量加入自由集，赋值函数的其余部分保留。 -/
def decode (dnf : Dnf inputCount) (image : RandomRestriction inputCount)
    (advice : List (SwitchingAdvice inputCount)) : Option (RandomRestriction inputCount) :=
  match decodeFrom dnf image.asFunction advice with
  | none => none
  | some (recovered, assignment) =>
      some
        { free := image.free ∪ recovered.toFinset
          fixedValue := fun index => (assignment index).getD false }

/-- 解码器看到的像赋值：路径变量取 `gamma` 值，其余与 `restriction` 相同。 -/
def imageFunction (restriction : Fin inputCount → Option Bool)
    (path : List (Fin inputCount × Bool)) (gamma : Fin inputCount → Bool) :
    Fin inputCount → Option Bool :=
  fun index =>
    if index ∈ RandomRestriction.pathVariables path then some (gamma index)
    else restriction index

/-- 像限制的部分赋值正是像赋值。 -/
theorem RandomRestriction.image_asFunction (restriction : RandomRestriction inputCount)
    (path : List (Fin inputCount × Bool)) (gamma : Fin inputCount → Bool) :
    (RandomRestriction.image restriction path gamma).asFunction =
      imageFunction restriction.asFunction path gamma := by
  funext index
  by_cases member : index ∈ RandomRestriction.pathVariables path
  · have notRemoved : index ∉ restriction.free \ RandomRestriction.pathVariables path :=
      fun removed => (Finset.mem_sdiff.mp removed).2 member
    simp [RandomRestriction.asFunction, RandomRestriction.image, imageFunction, member,
      notRemoved]
  · by_cases freeMember : index ∈ restriction.free
    · have removed : index ∈ restriction.free \ RandomRestriction.pathVariables path :=
        Finset.mem_sdiff.mpr ⟨freeMember, member⟩
      simp [RandomRestriction.asFunction, RandomRestriction.image, imageFunction, member,
        freeMember, removed]
    · have notRemoved : index ∉ restriction.free \ RandomRestriction.pathVariables path :=
        fun present => freeMember (Finset.mem_sdiff.mp present).1
      simp [RandomRestriction.asFunction, RandomRestriction.image, imageFunction, member,
        freeMember, notRemoved]

end DeltaCircuit.BooleanComplexity
