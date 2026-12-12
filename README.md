# Kourovka 21.98 的 Lean 4 证明

**中文** · [English](README.en.md)

M. Morigi 在 [《Kourovka Notebook》v46 第 181 页](https://arxiv.org/pdf/1401.0300v46#page=181) 问，给定群 $G$ 和多线性换位子词 $w$，如果所有词值能被有限个循环子群覆盖，那么词子群 $w(G)$ 是否必为 finite-by-cyclic 群？

**答案是肯定的。** 存在有限正规子群 $N \trianglelefteq w(G)$，使 $w(G)/N$ 为循环群。这里允许商群平凡。形式化证明没有对 $G$ 添加有限性、有限生成性或可解性假设。

## 核对命题

[主文件](Kourovka.lean) 中的 `K2198.morigi` 直接以有限循环子群族为参数。其类型如下。

```lean
theorem morigi (G : Type u) [Group G] (w : Word) (C : Set (Subgroup G))
    (fin : C.Finite) (cyc : ∀ H ∈ C, IsCyclic H)
    (cover : ∀ x : Idx w → G, ∃ H ∈ C, ev w x ∈ H) :
    ∃ N : Subgroup (verbal G w), ∃ _ : N.Normal, Finite N ∧ IsCyclic (verbal G w ⧸ N)
```

[词与取值的定义](Kourovka/Tree.lean) 使用有序二叉树。`Word.var` 表示一个变量，`Word.br l r` 表示 $[l,r]$，约定 $[a,b]=a^{-1}b^{-1}ab$。左右子树的变量集合取不交并，所以每个叶子都能独立赋值。即使两棵子树形状相同，它们也不会共用变量。变量的名字和排列不影响取值集合。

`values G w` 是所有赋值的像，`verbal G w` 是它生成的子群。`K2198.kourovka_21_98` 用有限个生成元的整数幂表示覆盖，`K2198.morigi` 把给定的循环子群族转换成这种形式。

## 复核

项目固定使用 Lean 4.19.0 和 mathlib v4.19.0。安装 elan 后，在仓库根目录运行以下命令。首次运行需要下载依赖。若环境中已有该版本的 mathlib 缓存，Lake 可以复用它。

```sh
lake exe cache get
lake build
lake env lean --run Audit.lean
```

[Audit.lean](Audit.lean) 在只导入外部依赖的环境里，让 Lean 内核重新检查本项目的数学声明。它按 Lean 的重放规则排除编译器生成的执行辅助代码，检查两个主定理是否存在，并只允许三项公理依赖，即 `propext`、`Classical.choice` 和 `Quot.sound`。本版本的复核结果为 23 个模块、370 个声明，另有 59 个编译辅助声明不参与内核重放。用 `lake env lean Kourovka.lean` 可以 单独查看两个 `#print axioms` 的输出。

## 证明路线

难点在于覆盖条件只约束单个词值。例如，在整数平面中，两个坐标轴的并集包含两个标准基向量，但它们生成的群是整个整数平面。下面第 3 步利用多线性换位子词的结构，证明这种现象不会出现在所需的同态像中。

1. [Orbit](Kourovka/Orbit.lean) 和 [FiniteDerived](Kourovka/FiniteDerived.lean) 证明每个词值的共轭类有限。关键是反复共轭并比较同一循环子群里的整数指数。词子群 $W=w(G)$ 有限生成，由共轭作用在有限生成集上的取值可知换位子集合有限，再用舒尔定理得到 $W'$ 有限。
2. [Kourovka](Kourovka.lean) 证明 $W$ 包含 $G$ 的某一项导群。取商 $G/W'$ 后，新的词子群是阿贝尔群，环境群是可解群。
3. [SolvableLines](Kourovka/SolvableLines.lean) 的 `solveH` 处理可解群中的关键情形。当词值在一个到有理平面的同态下落入有限条过原点的直线时，整个词子群的像落在其中一条直线上。证明用到[同时选取变量](Kourovka/Simultaneous.lean)、[有限差分](Kourovka/Paths.lean)、[导列深度归纳](Kourovka/Depth.lean)和[交叉同态](Kourovka/Cocycle.lean)。
4. [Bridge](Kourovka/Bridge.lean) 把循环覆盖转为直线覆盖。[TorsionFreePart](Kourovka/TorsionFreePart.lean) 和 [RankOne](Kourovka/RankOne.lean) 去掉有限挠子群后，若还存在两个独立基向量，投影到相应的两个坐标就与直线结论矛盾。因此自由部分至多秩一。[Pullback](Kourovka/Pullback.lean) 将有限核与循环商的结论拉回到 $W$。

Lean 验证了上述形式命题。原题与形式化定义的对应关系仍值得独立核对。本文不主张文献优先权。
