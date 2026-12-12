# 增广数位幂和的连续吸引问题

设 $b\ge2$ 为进制，$e\ge2$ 为整数幂次，$c\ge0$ 为整数。把正整数 $x$ 的各个 $b$ 进制数位记成 $a_i$，每一步做同一件事

$$F(x)=c+\sum_i a_i^e.$$

若正整数 $u$ 经过正数次迭代回到自身，就称它为周期点。某个非负整数次迭代把 $x$ 送到 $u$ 时，称 $x$ 被 $u$ 吸引。不同起点允许在不同时间到达。

## 结论与出处

**每个周期点都能吸引任意长的一段连续正整数，当且仅当不存在同时满足以下三个条件的素数 $p$。**

$$p\mid b-1,\qquad p\mid c,\qquad p-1\mid e-1.$$

这给出了一个有限判据。只需检查 $b-1$ 的素因子。对指定的单个周期点同样适用，连续段的起点还可以大于任意预设下界。

- [全部周期点的充要条件](Orbit/Powers.lean#L84)对应 Principia 的[后续第 3 题](https://github.com/PrincipiaMathOrg/math-solutions/blob/34b8b155d7db464ad7306f70b16d3af9cee34501/site-backup/mathdb-328940/mathdb-328940-solution.tex#L210-L218)。原题问 $e\ge3$，这里同时证明了 $e=2$。
- [逐周期点的判据](Orbit/Powers.lean#L66)保留了任意下界。[正周期点存在性](Orbit/Periodic.lean#L11)排除了不存在周期点而导致全称命题自动成立的可能。
- [2014 年平方猜想的独立证明](Orbit/Happy.lean#L14)对应[首版猜想 2.3](https://arxiv.org/pdf/1410.0297v1.pdf#page=6)及[修订版猜想 3.3](https://arxiv.org/pdf/1410.0297v2#page=7)。这里的假设是 $b>2,c>0$ 且两者均为奇数。

## 原猜想的加强

当 $e=2$ 且 $b,c$ 均为奇数时，取任意 $u>c$，甚至不要求 $u$ 是周期点。取非空有限偏移集 $A\subseteq\mathbb N$，正整数 $m$ 和非负整数 $r$，预先指定任意 $k\ge |A|+2$。

可以让起点 $n$ 任意大，同时满足 $n\equiv r\pmod m$ 和 $n\equiv r\pmod2$，并使每个 $i\in A$ 都在第 $k$ 次与第 $k+1$ 次中恰好有一次到达 $u$。具体由下式决定

$$F^{k+j}(n+i)=u\quad\Longleftrightarrow\quad r+i+k+j\equiv u\pmod2,\qquad j\in\{0,1\}.$$

[交替命中定理](Orbit/Happy.lean#L30)允许根据 $k$ 重新选择 $n$。所说的命中可以是重复到达。相邻两个起点在同一时刻到达同一点则[不可能](Orbit/Square.lean#L36)。

## 更一般的结构

把每个数位的幂换成非负整数权重 $f(a)$。假设 $f(0)=0$、$f(1)=1$、$f(b-1)>0$，允许其他正数位的权重为零。此时在非负整数上迭代，规定 $F(0)=c$。设 $g$ 为同时整除 $b-1$ 和全部 $f(a)-a$ 的最大正整数。

| 研究结论 | 形式化声明 |
|---|---|
| 每个数经过 $k$ 步后与 $x+kc$ 模 $g$ 同余 | [iter_mod](Orbit/Defs.lean#L24) |
| 对步长 $m>0$ 的等差数列，单步数位和覆盖全部充分大的相容值。对 $k\ge2$，到达任意指定 $u>c$ 只需检验 $u\equiv r+kc\pmod{\gcd(g,m)}$ | [progression](Orbit/Spectrum.lean#L101)、[iterated_progression](Orbit/Preimage.lean#L36) |
| 预先按模 $g$ 的剩余类选择相容目标，各类各一个。有限集可在指定的 $k\ge\lvert A\rvert+1$ 步同时到达目标 | [finite_routing](Orbit/Routing.lean#L68) |
| 若限制平移量模 $m$ 的余数，对非空 $A$ 及 $k\ge\lvert A\rvert+2$ 有完整同余判据 | [routing_progression](Orbit/Routing.lean#L123) |
| 给定正周期点，有限集可整体平移进吸引域，当且仅当各偏移量模 $\gcd(g,c)$ 同余。还可限制平移量所在的等差数列 | [phase_pattern](Orbit/Phase.lean#L152)、[basin_progression](Orbit/Phase.lean#L108) |
| 给定正周期点，其吸引域含任意长连续段的充要条件是 $\gcd(g,c)=1$ | [phase_criterion](Orbit/Phase.lean#L175) |

证明的关键是在最小偏移量处安排一串最大数位。加上其他正偏移后会进位，其他点第一步的像就与这串数位的长度无关。先安排好其他点，再调节这串数位的长度，使最小偏移量的像沿等差数列移动，最终在指定时刻到达目标。完整推导见[证明说明](PROOF.md)。

## 如何看待优先权

平方原题有在先[完整书面解答](https://github.com/PrincipiaMathOrg/math-solutions/blob/34b8b155d7db464ad7306f70b16d3af9cee34501/site-backup/mathdb-328940/mathdb-328940-solution.tex)。其[配套 Lean 文件](https://github.com/PrincipiaMathOrg/math-solutions/blob/e1437f6e53c8d5dd466c89219df5ef0f4272ca90/mathdb/Principia/MathDB/Problem328940.lean#L113-L125)在最后一步仍以有限集结论为前提。本仓库在 Lean 内证明了该结论所需的一般定理。对平方原题不主张数学首创。

高次幂分类题的可核实出处是署期 2026 年 9 月 28 日、GitHub 归档提交日期为 10 月 27 日的文稿。未找到两篇直接研究这道新题的独立论文。它尚不足五年，选取理由是能覆盖全部参数并导出一般结构定理。无增广常数的判据、前缀法、同余障碍和进位法均有先例。详见[逐项查新与边界](PRIORITY.md)。没有足够依据宣称全球首创或首次形式化。

[检查记录](verification/lean.txt)包含实际类型、公理依赖、源码散列和内核重放结果。[复现说明](verification/README.md)给出命令。结果没有给出最小起点、最优迭代次数或首次命中的界。
