# Tao 猜想 6.8 的原文核对与查新记录

核查日为 2026 年 11 月 28 日。Tao 原文的条件 (i)、(ii) 与工作稿的 (A)、(B) 双向等价。一般不等式已经可以从 2026 年两份四曲线预印本的主定理推出。在下列公开来源和引用记录中，未找到此前对所有三个奇数行长给出的直接初等组合证明，也未找到工作稿的最小间距定量推论。检索结论适用于所查资料，发表优先权仍有待作者和领域同行核查。

## 原文的两个底本

arXiv 第 2 版的印刷页 30 给出定义 6.3，页 31–33 给出例 6.7，页 33 给出猜想 6.8、式 (6.2) 和定理 6.10。期刊版排版不同，定义在页 35–36，猜想和定理在页 39。两版在下表所列内容上一致。作者博客另把同一组合问题称为猜想 6。[arXiv:1611.07441v2，定义](https://arxiv.org/pdf/1611.07441v2#page=30) · [arXiv 版，猜想](https://arxiv.org/pdf/1611.07441v2#page=33) · [期刊版 PDF，定义](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/68DBDBA1E287FF36E74BFE1A656D3E03/S2050509417000238a.pdf/an-integration-approach-to-thetoeplitz-square-peg-problem.pdf#page=35) · [期刊版 PDF，猜想](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/68DBDBA1E287FF36E74BFE1A656D3E03/S2050509417000238a.pdf/an-integration-approach-to-thetoeplitz-square-peg-problem.pdf#page=39)

| 原文位置 | 核对结果 |
|---|---|
| 6.8 开头与式 (6.2) | 三行皆为正奇数长度。同一行内有限高度两两不同。两端下标分别为 $0,k_i+1$，高度都为 $-\infty$。结论首项正号，且严格小于零。 |
| 定义 6.3(i)、(ii) 应用于 6.8(i) | 第二条边的两个端点都取负，所以四个和是有序比较差 $s-t$。每个奇偶类恰有一条哨兵边，因为首边与末边的起始下标为 $0$ 和奇数 $k_i$。同色两边互异，故最多一条含哨兵，不能出现 $-\infty+(+\infty)$。两边也没有相同的有限端点，比较差均非零。 |
| 定义 6.3(iii) 应用于 6.8(i) | 把第一边两端按 $a<b$ 排好。$\mathbf1_{\{b>t\}}-\mathbf1_{\{a>t\}}$ 在另一边端点恰为 $\mathbf1_{\{a<t<b\}}$。再取一次差，得到零当且仅当另一边的两个端点都在区间内或都在区间外，即端点不严格交错。交换一边方向只改变整项符号。原文例 6.5 也直接给出了这个二元判据。 |
| 定义 6.3 应用于 6.8(ii) | 三个端点只可能取负无穷。含哨兵的三项和总为 $-\infty$，正性指标 $H=0$。每个有限顶点在每种颜色中各属于一条边，所以每个有限三元组都是一个同色方块的角点。原文逐方块要求各角非零，等价于工作稿要求全部有限三项和非零。 |
| 定义 6.3(iii) 与 (B) 的三阶差分 | 对所有相关角点 $s$ 都有 $\operatorname{sgn}(s)=2H(s)-1$，包括 $s=-\infty$。三个端点差消掉常数，原文符号交替和恰为工作稿指标交替和的两倍。原文端点标签 $1,2$ 的系数 $(-1)^1,(-1)^2$ 分别对应起点取负、终点取正。 |

因此使用 (A) 的桥接和方向计数、使用 (B) 的最短边论证都在原猜想的假设下进行。定理 6.10 给出 $6.8\Leftrightarrow6.2\Leftrightarrow6.1$。其中 6.1 是 5.6 取一条水平线的特例，已知蕴含方向是 $5.6\Rightarrow6.1$。仅证 6.8 便可得到 6.1、6.2，Tao 没有给出从这一特例返回 5.6 或一般平面 Jordan 曲线问题的归约。[Tao，§6 开头](https://arxiv.org/pdf/1611.07441v2#page=28) · [Tao，定理 6.10](https://arxiv.org/pdf/1611.07441v2#page=33)

## 最接近的先前工作

| 时间 | 来源与实际覆盖范围 |
|---|---|
| 2016–2017 | Tao 例 6.7 对三个有限且严格递增的边长计算出最短方向不影响角点符号。工作稿引理 2 的开区间证明也包括并列长度与哨兵边。第 7 节处理一行长为 1 的情形，命题 7.5 和紧随其后的讨论报告了一行长为 3 的专门论证，作者略去了其细节。命题 7.3 也实际使用最短方向。这些内容应在叙述剥离法的来源时明确归功于 Tao。[例 6.7](https://arxiv.org/pdf/1611.07441v2#page=31) · [第 7 节](https://arxiv.org/pdf/1611.07441v2#page=43) · [命题 7.5 之后](https://arxiv.org/pdf/1611.07441v2#page=49) |
| 2016 | Adam Zsolt Wagner 在作者博客留言称，对 $(7,7,7)$ 约 500 个随机合格输入，以及大量更短输入，未找到反例。作者另讨论了五阶穷举可能用到线性规划。[Wagner 留言](https://terrytao.wordpress.com/2016/11/22/an-integration-approach-to-the-toeplitz-square-peg-problem/#comment-474578) · [Tao 留言](https://terrytao.wordpress.com/2016/11/22/an-integration-approach-to-the-toeplitz-square-peg-problem/#comment-474570) |
| 2024 | Cole Hugelmeyer 解决两条周期曲线的内接正方形问题，应用了拉格朗日 Floer 同调。其定理对应较弱的周期问题。[arXiv:2407.20412](https://arxiv.org/abs/2407.20412) |
| 2026 | Lorenzo Valerio 定理 1.2 解决 Tao 5.6 的面积消失表述。Ali Naseri Sadr 的推论 1.3 和定理 1.4 也覆盖所需的四条周期折线，其中折线迹为二维零测度；若四条曲线有公共点，Tao 的联合内接定义允许该点构成退化解。由 Tao 的归约，两条路线都给出一般 6.8。[Valerio，arXiv:2610.21076v2，定理 1.2](https://arxiv.org/html/2610.21076v2#S1) · [Naseri Sadr，arXiv:2610.24376v1，定理 1.4](https://arxiv.org/html/2610.24376v1#S1) |

检索时 arXiv 的版本史显示，Tao 最新为 2017-06-07 的 v2，Valerio 最新为 2026-11-04 的 v2（备注为更新参考文献），Naseri Sadr 为 2026-10-17 的 v1。三条记录均未标记撤稿。Tao 期刊 DOI 的 Crossref 元数据未列出勘误或撤稿关系。[Tao 版本史](https://arxiv.org/abs/1611.07441) · [Valerio 版本史](https://arxiv.org/abs/2610.21076) · [Naseri Sadr 版本史](https://arxiv.org/abs/2610.24376) · [Crossref DOI 记录](https://api.crossref.org/works/10.1017%2Ffms.2017.23)

## 可复查的检索范围

- 用定理号和术语两路检索，主要词组为 <code>"Conjecture 6.8" "square peg"</code>、<code>"non-crossing sums" Tao square peg</code>、<code>"noncrossing sums" elementary proof</code>、<code>"shortest edge" "Tao" combinatorial meanders</code>、<code>"Conjecture 6.2" "square peg" elementary</code>。另针对 arXiv、MathOverflow 和公开形式化项目检索，并查阅 Tao 原帖的后续讨论。[作者原帖](https://terrytao.wordpress.com/2016/11/22/an-integration-approach-to-the-toeplitz-square-peg-problem/)
- 从 DOI 对应的 OpenAlex 记录反查引用，限定发表日期不晚于 2026-11-28。接口实际返回 37 条，逐条筛看题名，并核读与周期问题、四曲线面积问题最接近的原文。这份引文索引包含 Valerio，未含已由独立检索找到的 Naseri Sadr，故索引覆盖存在实际遗漏。[OpenAlex 原始查询及 37 项记录](https://api.openalex.org/works?filter=cites%3AW2963291216%2Cto_publication_date%3A2026-11-28&per_page=100&select=id%2Cdisplay_name%2Cdoi%2Cpublication_date)
- 核查了一个容易因术语产生的误命中。2025 年 MathOverflow 上的 *peeling sequence* 给整个 Catalan 匹配集合排序。它未设置三行实数、三项和方块条件或交错目标。[问题及作者补充](https://mathoverflow.net/questions/492647/does-a-peeling-sequence-always-exist-for-noncrossing-perfect-matchings-on-2n-poi)

公开检索仍可能遗漏不同术语下的证明、未索引讲义及未公开稿件。
