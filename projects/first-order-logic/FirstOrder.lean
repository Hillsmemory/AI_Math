/-
# 一阶逻辑（Hilbert 型公理系统）的 Lean 4 形式化

本文件只用 Lean 4 核心库（不 import Mathlib），包含：

## 一、语法
* `Term`：项（变元 `var n` / 常元 `const c`；可自然扩充函数符号）
* `Formula`：合式公式（原子公式 `atom p ts` / 假 `falsum` / 蕴含 `imp φ ψ` / 全称 `all x φ`）
* `neg`、`and`、`or`、`iff`、`ex` 全部定义为派生记号：只用 `imp`、`falsum`、`all`
     ¬φ        := φ → ⊥
     φ ∧ ψ     := ¬(φ → ¬ψ)
     φ ∨ ψ     := ¬φ → ψ
     φ ↔ ψ     := (φ → ψ) ∧ (ψ → φ)
     ∃x φ      := ¬∀x ¬φ

## 二、推演
* `Ax`：逻辑公理 A0–A6（A4 带可替换性侧条件，A6 带「x 不是 φ 的自由变元」侧条件）
* `Derive Γ φ`：以 `Γ` 为假设从公理出发、经 **MP** 与 **概括规则 (Gen)** 得到 `φ`
    - `Derive` 是 **Type** 值（不是 Prop），因此一个推演就是一个可遍历的**证明树**，
      元定理就是作用在证明树上的递归函数（构造性、可计算）。

## 三、元定理
* 弱化（对蕴含右端）、三段论、演绎定理、概括定理、换位/消去
* ∀xφ ⊢ φ、∀x∀yφ ⊢ ∀y∀xφ、∀x∀yφ ⊢ ∀xφ、常数概括定理……

## 四、内定理
* 存在量词与全称量词的交换、量词对 ∧ ∨ ↔ 的分配、前束化、等词公理及等词内定理
-/

import FirstOrder.Basic
import FirstOrder.Basic.Ax
import FirstOrder.Basic.Derive
import FirstOrder.Basic.Syntax
import FirstOrder.Derive.AbsurdD
import FirstOrder.Derive.AndElim1Imp
import FirstOrder.Derive.AndElim2Imp
import FirstOrder.Derive.AndIntro
import FirstOrder.Derive.AndIntroImp
import FirstOrder.Derive.AndLeft
import FirstOrder.Derive.AndRight
import FirstOrder.Derive.Contrapos
import FirstOrder.Derive.ContraposD
import FirstOrder.Derive.Deduction
import FirstOrder.Derive.DnElim
import FirstOrder.Derive.DnIntro
import FirstOrder.Derive.IffElim1Imp
import FirstOrder.Derive.IffElim2Imp
import FirstOrder.Derive.IffIntro
import FirstOrder.Derive.IffIntroImp
import FirstOrder.Derive.IffMp
import FirstOrder.Derive.IffMpr
import FirstOrder.Derive.IffRefl
import FirstOrder.Derive.IffSymmImp
import FirstOrder.Derive.Mt
import FirstOrder.Derive.OfAx
import FirstOrder.Derive.OrElim
import FirstOrder.Derive.OrElimImp
import FirstOrder.Derive.OrIntro1Imp
import FirstOrder.Derive.OrIntro2Imp
import FirstOrder.Derive.OrLeft
import FirstOrder.Derive.OrRight
import FirstOrder.Derive.SelfImp
import FirstOrder.Derive.Syl
import FirstOrder.Derive.Weaken
import FirstOrder.Print.AxName
import FirstOrder.Print.Fstr
import FirstOrder.Print.Indent
import FirstOrder.Print.Render
import FirstOrder.Print.VarName
import FirstOrder.ProofTrees
import FirstOrder.Q.AllImp2
import FirstOrder.Q.AllNotOrIntro
import FirstOrder.Q.AllNotOrLeftImp
import FirstOrder.Q.AllNotOrRightImp
import FirstOrder.Q.ExistsElimImp
import FirstOrder.Q.ExistsIntroImp
import FirstOrder.Q.ForallDropImp
import FirstOrder.Q.ForallDropSpec
import FirstOrder.Q.ForallElim
import FirstOrder.Q.ForallElimImp
import FirstOrder.Q.ForallMonoQuant
import FirstOrder.Q.ForallSwapImp
import FirstOrder.Q.ForallSwapSpec
import FirstOrder.Q.GenRule
import FirstOrder.Q.NoSide
import FirstOrder.Q.NotFree_all_other
import FirstOrder.Q.NotFree_all_self
import FirstOrder.Q.NotFree_and
import FirstOrder.Q.NotFree_ex_other
import FirstOrder.Q.NotFree_ex_self
import FirstOrder.Q.NotFree_imp
import FirstOrder.Q.NotFree_neg
import FirstOrder.Q.NotFree_or
import FirstOrder.Q.NotImpIntro
import FirstOrder.Q.NotImpLeft
import FirstOrder.Q.NotImpRight
import FirstOrder.Q.NotOrIntro
import FirstOrder.Q.SideCons
import FirstOrder.Thm.AllAndConstIff
import FirstOrder.Thm.AllAndIff
import FirstOrder.Thm.AllAndImpAndAll
import FirstOrder.Thm.AllNotImpNotExImp
import FirstOrder.Thm.AllOrConstIff
import FirstOrder.Thm.AllOrImpAllOr
import FirstOrder.Thm.AndAllImpAllAnd
import FirstOrder.Thm.AndExImpExAnd
import FirstOrder.Thm.ConcreteExample
import FirstOrder.Thm.EqCongrAtomImp
import FirstOrder.Thm.EqReflImp
import FirstOrder.Thm.EqSymmImp
import FirstOrder.Thm.EqTransImp
import FirstOrder.Thm.ExAllToAllEx
import FirstOrder.Thm.ExAndConcrete
import FirstOrder.Thm.ExAndConstIff
import FirstOrder.Thm.ExAndIff
import FirstOrder.Thm.ExAndImpAndEx
import FirstOrder.Thm.ExElimOfNotFree
import FirstOrder.Thm.ExOrConstIff
import FirstOrder.Thm.ExOrIff
import FirstOrder.Thm.ExOrImpExOr
import FirstOrder.Thm.ExOrOfExOr
import FirstOrder.Thm.ForallExImp
import FirstOrder.Thm.ForallImpExImp
import FirstOrder.Thm.ForallMonoClosed
import FirstOrder.Thm.ForallRenameImp
import FirstOrder.Thm.NotAllIffExNot
import FirstOrder.Thm.NotExIffAllNot
import FirstOrder.Thm.P
import FirstOrder.Thm.PrenexAllImpExIff
import FirstOrder.Thm.PrenexImpAllIff
import FirstOrder.Thm.PrenexImpExIff
import FirstOrder.Thm.Q

/-!
# 全量入口（barrel）

**内容**：按目录字母序 import 本工程全部模块——`Basic` 及其子模块、`Derive.*`、`Q.*`、`Thm.*`、`Print.*`、`ProofTrees`——
除此之外不含任何声明，只是整份形式化的总入口。

**设计说明**：任何下游使用者写一句 `import FirstOrder` 就能引用全部定义与定理，无需记住文件划分。
真正的层次关系由各文件自己的 import 决定（`Basic` → `Derive` → `Q` → `Thm`，`Print` 依附于 `Basic`），
本文件不参与依赖图，只做汇总；文件开头的总览注释按「语法 / 推演 / 元定理 / 内定理」四部分介绍全工程。

**依赖**：`Basic`、`Derive.*`、`Q.*`、`Thm.*`、`Print.*`、`ProofTrees` 全部 100 余个模块。
-/

