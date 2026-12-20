# 算术级数中哥德巴赫素数分布的均方估计

[英文论文](paper/main.pdf) · [在线证明导航](https://zhaorui11111.github.io/goldbach-primes-distribution/) · [Lean 复验](#复验) · [下载附件](https://github.com/ZhaoRui11111/goldbach-primes-distribution/releases/tag/v1.0.0-rc.3) · [English](README.md)

**赵瑞（Rui Zhao）** · 独立研究者

预印本第五版 · Lean 形式化证明 1.0.0-rc.3

[Lean 定理 1](lean/Goldbach/SingleInterval.lean#L54) · [推论 1](lean/Goldbach/SingleInterval.lean#L71) · [公式索引](docs/theorem-map.md) · [复验记录](verification/RESULTS.md) · [Ubuntu 构建](https://github.com/ZhaoRui11111/goldbach-primes-distribution/actions/runs/50649161454)

给定偶数 $N$，若 $p$ 和 $N-p$ 都是素数，就称 $p$ 为关于 $N$ 的**哥德巴赫素数**。项目早期称它为“双素数”。这里固定的是两个素数的和，孪生素数问题固定的是差。

对每个固定的 $0<\vartheta<1/2$，我们估计这类素数在模数 $q\le X^\vartheta$ 的算术级数中的分布误差。关键在于**知道 $N,q$ 之后，仍可选择余类和区间**。例如，筛去 $N-p-h$ 的某些因子时，固定偏移量 $h$ 就会引出随 $N$ 变化的余类 $p\equiv N-h\pmod q$，只要该余类满足下述互素条件，定理就适用。

## 定理 1

取满足 $X<N\le 2X$ 的偶数 $N$。

1. **逐对计数。** 对满足 $p+p'=N$、$p\in J$ 和 $p\equiv a\pmod q$ 的有序素数对，按 $\log p\log p'$ 加权求和。
2. **分别选取余类和区间。** 计算加权和与主项 $\mathfrak S(N)|J|/\psi_N(q)$ 的绝对偏差。对 $(0,N)$ 内的实区间 $J$ 取上确界，再对满足 $\gcd(a(N-a),q)=1$ 的余类取最大值，记为 $D(N,q)$。区间端点可开可闭。$\mathfrak S(N)$ 是哥德巴赫奇异级数，$\psi_N(q)$ 是允许的余类数。
3. **先对模数求和，再对偶数取均方。** 固定 $b\ge0$，令 $\tau$ 为除数函数，定义

$$
E(N)=\sum_{1\le q\le X^\vartheta}\tau(q)^bD(N,q).
$$

对每个固定的 $A>0$，当 $X\to\infty$ 时有

$$
\left(\frac{1}{X}\sum_{\substack{X<N\le 2X\\2\mid N}} E(N)^2\right)^{1/2}
\ll_{A,b,\vartheta}\frac{X}{(\log X)^A}.
$$

**推论 1**　对于固定的 $B,C>0$，在 $X<N\le 2X$ 的偶数中，满足 $E(N)>X/(\log X)^B$ 的至多有 $O_{B,C,b,\vartheta}(X/(\log X)^C)$ 个。随着 $X$ 增长，仍可能出现无穷多个例外。本文未证明逐个偶数的哥德巴赫猜想，也未达到 $\vartheta=1/2$ 的端点。即使区间很短，误差尺度仍是 $X$。

## 与已有结果的关系

在两个固定光滑权的情形，[Akeno 定理 1.1](https://arxiv.org/pdf/2606.29559v2#page=2) 允许余类随 $N,q$ 改变，指数可取任意固定的 $0<\vartheta<1/6$。对于本文研究的二元素数和，定理 1 保留这种选取顺序，把范围推进到任意固定的 $\vartheta<1/2$，并允许区间改变。[论文第 1.1 节](paper/main.pdf#page=2) 说明了权与尺度的转换，也比较了不同求和顺序。Akeno 所研究的一般卷积超出了本文范围。

## 怎样读证明

| 目的 | 建议入口 |
|---|---|
| 核对论文首页 | [单区间表述](lean/Goldbach/SingleInterval.lean) · [量词展开](lean/Expanded.lean) · [导出声明](verification/TARGETS.md) |
| 看论证思路 | [24 个公式对照](docs/theorem-map.md) · [两种选取方法](paper/main.pdf#page=15) · [指数限制的来源](paper/main.pdf#page=19) |
| 沿证明项查找引理 | [精简版第 4 章](lean/Reading/G04Statement.lean) · [第 29 章](lean/Reading/G29Distribution.lean) · [完整版证明](lean/Goldbach/DistributionTheorem.lean) |

用浏览器打开本地 [docs/index.html](docs/index.html)，点击右上角“中文”。可以搜索“公式 17”、声明名或 Lean 代码。精简版把同一论证整理为 29 章，证明双区间主定理。完整版还证明区间条件的等价性，并直接给出论文首页的单区间定理和例外集推论。

## 复验

**已有内核复核包。** 先按随附清单核对压缩包的 SHA-256，解压后进入对应目录。需要 Python 3.10 或更新版本和 Lean 4.36.0，无需下载 mathlib。完整包指定八个相互关联的目标，精简包只指定 `improved_distribution`。

```sh
# 完整包
python3 replay.py distribution.jsonl --paranoid

# 精简包，在另一个解压目录中执行
python3 replay.py reading.jsonl --compact --paranoid
```

**从源码重建。** 安装 Git、elan 和 Python 3.10 或更新版本。从项目根目录开始。获取 mathlib 缓存是可选步骤。最后一条命令会构建两个版本并检查定理陈述、公理、导航依赖和有限验算。

```sh
python3 verification/snapshot.py --check
cd lean
lake exe cache get
cd ..
python3 verification/verify.py --graphs
```

Windows 可将 `python3` 换成 `python`。两版共用命名空间，在 `lean/` 目录下使用时，应分文件写 `import Audit` 和 `import G29Distribution`。从源码导出及重检两版的命令见[复验指南](verification/README.md)。

## 审阅状态

本稿尚未经过外部同行评审。OpenAI Codex 参与了论证、Lean 形式化、有限验算和论文写作。[提交审阅意见](https://github.com/ZhaoRui11111/goldbach-primes-distribution/issues/new/choose)时请注明版本、公式或 Lean 声明。

**引用格式**　Rui Zhao. *A mean-square estimate for Goldbach primes in arithmetic progressions*. Preprint, revision 5, 2026. [BibTeX](CITATION.bib) · [CFF](CITATION.cff)

[论文及其 LaTeX 源文件](paper/LICENSE.md)采用 CC BY 4.0 许可。原创 Lean 代码、验证工具和证明导航采用 [Apache 2.0](LICENSE) 许可。第三方材料适用各自的许可，详见[署名与许可说明](RIGHTS.md)。
