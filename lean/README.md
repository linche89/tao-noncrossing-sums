# Lean 核验

本工程固定使用 Lean 4.33.0 与 mathlib 4.33.0。依赖的精确 Git 提交记录在 `lake-manifest.json`，其中 mathlib 为 `db584cd6d46c92f209a44c0f1c829460d327499d`。

从装有 Elan 的环境进入本目录。首次运行下列命令获取已编译的依赖，然后构建本地证明。

~~~sh
lake exe cache get
lake build
~~~

构建后可以检查公开定理的假设、公理依赖，并重放本工程的内核声明。

~~~sh
lake env lean Audit.lean
lake env leanchecker -v Tao68
~~~

## 建议的阅读顺序

1. [IndexedOriginal.lean](Tao68/IndexedOriginal.lean) 的 `Tao68.conjecture_6_8` 以三个任意奇长实数列表为输入。行内高度两两不同，`IndexPair` 取 $0\le p<q\le k$ 的同奇偶边，`IndexBoxes` 取三行各一条同奇偶边。`indexedAlt` 按零基下标对 $(-1)^j y_{j+1}$ 求和。`Tao68.corollary_5` 对任何同行间距下界 $\delta\ge0$ 给出 $Q<-\delta |I|$。[下标定义](Tao68/IndexedBoxes.lean)
2. [Marked.lean](Tao68/Marked.lean) 用 `none` 表示 $-\infty$。双边角点取两端点差的符号，三边角点取三项和的符号。`taoPair_iff_apart_nc`、`taoCube_iff_nonzero_box` 证明与工作稿条件的双向对应。内部使用的有限哨兵由输入自动选取。[双向等价](Tao68/Equivalence.lean) · [原始下标与匹配编码](Tao68/PathMarked.lean)
3. [Box.lean](Tao68/Box.lean) 给出最短方向引理，[MatchingCore.lean](Tao68/MatchingCore.lean) 与 [Triple.lean](Tao68/Triple.lean) 分别保持条件 (A) 与 (B)。[Direction.lean](Tao68/Direction.lean) 证明方向计数恒等式。
4. [Batch.lean](Tao68/Batch.lean) 证明 Abel 公式和非空前缀的存在性。[Paper.lean](Tao68/Paper.lean) 以实际状态及其后继组成同色删除轨迹，用此公式选取非空的一批，再作强归纳。[Engine.lean](Tao68/Engine.lean) 将每个合法步骤落实到三行的具体边，主定理与定量推论均使用这条批次证明。
5. [顶层入口](Tao68.lean) 的 `Tao68.corollary_5_min_gap` 从三条原始列表计算最小间距。[Gap.lean](Tao68/Gap.lean) 还证明正的最小间距一定由高度排序相邻的两点取得。[Sharp.lean](Tao68/Sharp.lean) 的 `Tao68.coefficient_one_optimal` 对每个实数 $C>1$ 构造一个满足原始角点条件的 $(3,1,1)$ 实例，证明普适系数不能提高至 $C$。

`Audit.lean` 检查所列定理的传递公理依赖，仅允许 Lean/mathlib 的 `propext`、`Classical.choice`、`Quot.sound`。`leanchecker` 使用同一 Lean 内核重放已编译的声明。文献优先权、论文里的几何定理及外部 Python 程序的执行，均由各自的资料另行核对。
