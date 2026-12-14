import FirstOrder.Basic.Syntax
import FirstOrder.Basic.Ax
import FirstOrder.Basic.Derive

/-!
# 基础层汇总模块

**内容**：不含任何声明，只把 `Basic.Syntax`、`Basic.Ax`、`Basic.Derive` 三个模块一次导出，
上层文件（`Derive/*`、`Q/*`、`Thm/*`、`Print/*` 以及 `ProofTrees.lean`）只需 import 这一个入口，
即可同时拿到项、公式、公理模式与推演树。

**设计说明**：与 `FirstOrder.lean` 的全量 barrel 分两层：本模块只覆盖地基 `Syntax → Ax → Derive`，
让每个引理文件的 import 头保持一行，避免上百个文件重复罗列三条路径；
真正的依赖方向仍由 `Syntax`、`Ax`、`Derive` 各自的 import 决定，本文件不引入新的依赖关系。

**依赖**：`Basic.Syntax`、`Basic.Ax`、`Basic.Derive`（三者合起来就是「公理 A0–A6 + MP/Gen」的完整基础）。
-/

