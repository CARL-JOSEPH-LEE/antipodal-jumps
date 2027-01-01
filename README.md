# 超立方体上的同步跳转，为什么几乎所有起点都可能很慢？

把 $n$ 位二进制串看成超立方体的顶点。每条边都有方向，整张图无有向环，每个面都有唯一的汇点。在一个顶点上，沿出边改变任意一位都能走到更高处。把这些位**一次全部翻转**，能快多少？

即便一步就能跨过任意多维，最坏运行时间的指数底数仍是 **2**。而且可以构造出这样的定向，让几乎所有起点都要走指数多步，甚至**恰好在同一步**首次抵达汇点。

**Hexagon 英文预印本**　[Long Antipodal Runs on Acyclic Cubes](https://hexagonmath.org/2701.00222v1)

[Zhongshu Li](https://hexagonmath.org/users/user_abbd0e08-0f77-45cf-b74a-f015d55821b1) · 2701.00222v1 · [阅读 PDF（8 页）](https://hexagonmath.org/pdf/2701.00222v1) · [下载 LaTeX 源码](https://hexagonmath.org/src/2701.00222v1) · [BibTeX](https://hexagonmath.org/api/bibtex/2701.00222v1) · [引用信息](CITATION.cff)

[仓库版 PDF](manuscript/main.pdf) · [仓库版源码](manuscript/main.tex) · [证明索引](#证明索引) · [复现方法](#复现方法)

## 走得越久，必须排除的起点就越多

假设有一批起点都恰好要跳 $m$ 步。沿其中一条轨道走下去，余下的 $m$ 个顶点依次还要走 $m-1,\ldots,1,0$ 步。它们全都必须算作例外。

固定维数 $n=d+e$，其中 $e\ge 1$。允许至多 $2^d$ 个例外，其余起点必须有相同的首次停止时间。换句话说，共同时间至少覆盖全部起点的 $1-2^{-e}$。记所有这类定向中最大的共同时间为 $C(d,e)$。论文的主定理是

$$
2^{d-(2+o(1))\sqrt{d\log_2 d}}
\ \le\ C(d,e)\ \le\ 2^d.
$$

上界对所有 $d\ge 0$ 成立。下界在 $d\to\infty$ 时对所有 $e\ge 1$ 一致成立。例如取 $e=10$，至少 $1023/1024$ 的起点有相同的运行时间。即使要求例外比例随维数指数下降，也能让共同时间超过任意预先指定的 $b^n$，其中 $1<b<2$，下降速度随 $b$ 选取。

## 它回答了哪些问题？

- **2005 年**，[Schurr 和 Szabó](https://page.mi.fu-berlin.de/szabo/PDF/ba.pdf#page=6) 证明，这条规则在最坏起点和均匀随机起点下都能产生 $\Omega(2^{n/2})$ 的运行时间。他们称之为对跖跳转，策略迭代文献中也称为 SwitchAll。
- **2012 年**，[Hansen 博士论文的猜想 3.3.2](https://pure.au.dk/ws/files/428869832/PhD_dissertation_Thomas_Dueholm_Hansen.pdf#page=87) 记录了 Hansen 与 Zwick 的猜想。把一次运行的各个顶点逐行写成二进制矩阵。他们预测满足相应次序条件的矩阵最多恰有 $F_{n+2}$ 行，并提出这也是算法迭代次数的上界。
- **矩阵与真实轨道之间有一道缺口。** [Gerencsér 等人](https://doi.org/10.1016/j.jda.2017.04.004) 算出七列时最大行数为 $33<34=F_9$，推翻了精确等式，但这个反例仍容许斐波那契上界成立。他们还构造了行数达 $\Omega(35^{n/10})$ 的矩阵。[Hollanders 在 2015 年博士论文第 72 页](https://perso.uclouvain.be/romain.hollanders/docs/thesis%20-%20Romain%20Hollanders.pdf#page=82) 明确问，这一级别的下界在真正的无环唯一汇点定向上能否实现？
- **本文给出肯定答案。** 在所有充分大的维数上，真实跳转次数甚至可以超过 $F_{n+2}$。最坏运行时间和最大均匀起点平均运行时间的 $n$ 次方根都趋于 2。计数只包含顶点发生变化的跳转，若计入终点查询则多一次。

## 与同期工作的关系

作者于 2026 年 12 月 28 日在 [Our Goldbach 社区的公开证明库](https://github.com/CGandGameEngineLearner/goldbach-proofs/pull/15396) 给出构造和任意固定底数 $1<b<2$ 的共同时间结论。12 月 30 日公开的 [Kozma 预印本](https://hexagonmath.org/2612.11879v1) 也得到最坏情形的指数底数 2，给出的下界为 $2^{n-O(n^{2/3}(\log n)^{1/3})}$。

两项工作都用到了格雷码、错位读取和按奇偶分组的标记。Kozma 通过改变凸集内的定向控制路径。本文用单调压缩映射一次确定全图的边方向，并让分块数随维数增长。取 $d=n-1$，最坏情形下界的指数损失降至 $O(\sqrt{n\log n})$。把长轨道推广到很多起点只需额外一步，两种构造都能使用这个技巧。

这个结论针对特定的同步跳转规则。它不限制其他求汇点的算法，也没有给出折扣马尔可夫决策过程上霍华德策略迭代的同等下界。在真正的无环唯一汇点定向上，能否把与 $2^n$ 的差距缩小到一个多项式因子，仍待解决。

## 构造的关键

1. **让每一对行都有可同时实现的见证。** [Hollanders 的定理 5.17 和第 5.4 节](https://perso.uclouvain.be/romain.hollanders/docs/thesis%20-%20Romain%20Hollanders.pdf#page=136) 说明，某一特殊类的矩阵可以实现，但一般的次序条件还不够。本文采用另一条充分条件。 给每行一个整数向量。对任意前后两行，向量差达到最大值的每一个坐标，都要在前一步发生改变，并在后一步保持改变后的值。借助这个条件，可以插值出一族单调压缩映射，再由不动点给整张立方体打分。
2. **省下记录轨道的坐标。** 把格雷码分块，相邻两块逐位异或。标记保存各层的掩码重量和两列信息。若后一步的两个端点都与前一行的标记或奇偶性不匹配，辅助位就能提供见证。若有一个端点匹配，便从相应的一侧找到第一个不同的掩码，还原见证坐标所需的数据。
3. **让大量起点汇合。** 把长轨道放进一个面，让面外所有顶点一步跳到轨道起点。共同时间于是等于面内的轨道长度再加一。

## 证明索引

下表优先指向 Goldbach 最早公开的原证明，补充证明指向本仓库的固定提交。每个链接均定位到具体行。

| 论文结果 | 形式化证明 |
| --- | --- |
| 引理 2.1 · 跳转严格上升 | [面上的方向模式](https://github.com/CARL-JOSEPH-LEE/antipodal-jumps/blob/bda428a2108030b852a94eecbca8fdd409028542/Paper/Runs.lean#L16-L81)、[严格上升与终止](https://github.com/CARL-JOSEPH-LEE/antipodal-jumps/blob/bda428a2108030b852a94eecbca8fdd409028542/Paper/Runs.lean#L83-L131) |
| 引理 2.2 · 从指定跳转构造定向 | [不动点](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f42963b3848633fe23dfe4428f39f006f687d726/lean/Conjectures/AiFoundations/AntipodalJumps.lean#L35-L82)、[评分与定向](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f42963b3848633fe23dfe4428f39f006f687d726/lean/Conjectures/AiFoundations/AntipodalJumps.lean#L85-L290)、[插值](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f42963b3848633fe23dfe4428f39f006f687d726/lean/Conjectures/AiFoundations/AntipodalJumps.lean#L299-L410)、[实现引理](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f42963b3848633fe23dfe4428f39f006f687d726/lean/Conjectures/AiFoundations/AntipodalJumps.lean#L418-L501) |
| 命题 3.1 · 分块长轨道 | [奇偶标记](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f42963b3848633fe23dfe4428f39f006f687d726/lean/Conjectures/AiFoundations/AntipodalJumps.lean#L520-L662)、[相同标记的比较](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f42963b3848633fe23dfe4428f39f006f687d726/lean/Conjectures/AiFoundations/AntipodalJumps.lean#L678-L895)、[格雷码构造](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f42963b3848633fe23dfe4428f39f006f687d726/lean/Conjectures/AiFoundations/AntipodalJumps.lean#L907-L1035) |
| 引理 4.1 · 一步汇合 | [面内外评分](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f42963b3848633fe23dfe4428f39f006f687d726/lean/Conjectures/AiFoundations/AntipodalJumps.lean#L1134-L1296)、[一步转移](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f42963b3848633fe23dfe4428f39f006f687d726/lean/Conjectures/AiFoundations/AntipodalJumps.lean#L1313-L1350)、[分块界](https://github.com/CARL-JOSEPH-LEE/antipodal-jumps/blob/bda428a2108030b852a94eecbca8fdd409028542/Paper/Budget.lean#L13-L26) |
| 定理 1.1 · 共同时间与起点比例 | [例外数上界](https://github.com/CARL-JOSEPH-LEE/antipodal-jumps/blob/bda428a2108030b852a94eecbca8fdd409028542/Paper/Frequency.lean#L9-L41)、[选择参数](https://github.com/CARL-JOSEPH-LEE/antipodal-jumps/blob/bda428a2108030b852a94eecbca8fdd409028542/Paper/Budget.lean#L28-L102)、[指数损失](https://github.com/CARL-JOSEPH-LEE/antipodal-jumps/blob/bda428a2108030b852a94eecbca8fdd409028542/Paper/Budget.lean#L105-L134)、[渐近估计](https://github.com/CARL-JOSEPH-LEE/antipodal-jumps/blob/bda428a2108030b852a94eecbca8fdd409028542/Paper/Loss.lean#L9-L77)、[最大值存在](https://github.com/CARL-JOSEPH-LEE/antipodal-jumps/blob/b6c600ec8d573e420df81781e35e3df6be014ea4/Paper/Extrema.lean#L8-L28)、[含实对数的一致下界](https://github.com/CARL-JOSEPH-LEE/antipodal-jumps/blob/b6c600ec8d573e420df81781e35e3df6be014ea4/Paper/Extrema.lean#L30-L69) |
| 推论 1.2 · 两个极限与斐波那契上界 | [固定底数](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f42963b3848633fe23dfe4428f39f006f687d726/lean/Conjectures/AiFoundations/AntipodalJumps.lean#L1352-L1410)、[原始定理](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/f42963b3848633fe23dfe4428f39f006f687d726/lean/Conjectures/AiFoundations/AntipodalJumps.lean#L1414-L1430)、[平均时间](https://github.com/CARL-JOSEPH-LEE/antipodal-jumps/blob/bda428a2108030b852a94eecbca8fdd409028542/Paper/Runs.lean#L135-L175)、[斐波那契比较](https://github.com/CARL-JOSEPH-LEE/antipodal-jumps/blob/bda428a2108030b852a94eecbca8fdd409028542/Paper/Frequency.lean#L43-L71)、[两个极值](https://github.com/CARL-JOSEPH-LEE/antipodal-jumps/blob/b6c600ec8d573e420df81781e35e3df6be014ea4/Paper/Rates.lean#L7-L61)、[两个极限](https://github.com/CARL-JOSEPH-LEE/antipodal-jumps/blob/b6c600ec8d573e420df81781e35e3df6be014ea4/Paper/Rates.lean#L63-L94)、[推翻迭代上界](https://github.com/CARL-JOSEPH-LEE/antipodal-jumps/blob/b6c600ec8d573e420df81781e35e3df6be014ea4/Paper/Rates.lean#L96-L102) |

## 复现方法

安装 [Lean 版本管理器](https://lean-lang.org/install/) 和 Git 后，在终端中执行

```sh
git clone https://github.com/CARL-JOSEPH-LEE/antipodal-jumps.git
cd antipodal-jumps
lake exe cache get
lake build
lake env lean Audit.lean
```

项目固定使用 Lean 4.36.0。[依赖清单](lake-manifest.json) 记录了数学库及其依赖的提交版本。首次构建需要联网。缓存只用于加速依赖准备，本项目的证明从源码编译。

[公理审计](https://github.com/CARL-JOSEPH-LEE/antipodal-jumps/blob/b6c600ec8d573e420df81781e35e3df6be014ea4/Audit.lean#L7-L29) 逐一检查七个证明模块中的定理声明，包括私有声明与编译器生成的辅助定理。当前版本共检查 300 项。只允许命题外延、经典选择和商类型可靠性这三项标准公理。原始文件保留了上游的导入写法，构建时可能出现模块系统迁移提示。

## 作者与致谢

[Zhongshu Li](https://orcid.org/0009-0000-8241-0182) · [Our Goldbach 社区](https://www.goldbach.tech/)

感谢提出问题的研究者、Our Goldbach 社区，以及 Lean 和数学库的贡献者。研究、形式化、文献检索、写作和独立复核均有人工智能深度参与，详见论文末尾的声明。引用信息见 [引用文件](CITATION.cff)，许可与原始证明出处见 [许可证](LICENSE) 和 [来源说明](NOTICE)。

英文预印本于 2027 年 1 月 1 日在 Hexagon 公开，采用 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) 许可。仓库代码采用 [Apache 2.0](LICENSE) 许可。引用形式化证明时，请注明所用的 Git 提交哈希。

## Palomar 核验版本

本分支将论文配套代码迁移到 Lean 模块系统。上文的历史链接、文件哈希及原样保留的说明均对应[迁移前的版本](https://github.com/CARL-JOSEPH-LEE/antipodal-jumps/tree/92b6263f517cc530c62a2106201a6cbf1ac8ae06)。

核验范围见[独立命题](Challenge.lean)、[证明入口](Solution.lean)和[来源与范围说明](formalization.yaml)。命题文件按核验规范留空。证明入口单独导入已证明的模块，不导入命题文件。

```sh
lake exe cache get
lake build Challenge Solution
```
