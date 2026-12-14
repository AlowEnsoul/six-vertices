# Equality in the path bound for extreme transmission sums in trees

[Read the paper (PDF)](Rank-Rigidity.pdf) · [LaTeX source](Rank-Rigidity.tex) · [Lean theorems](lean/Result.lean) · [中文复现说明](Verification.md)

**Project initiated by Guoxiang** · 14 December 2026 · AI-generated research note · Not peer reviewed

For each vertex of a tree, add up its distances to all vertices. This is its *transmission*. Let $D_k$ be the sum of the largest $k$ transmissions minus the sum of the smallest $k$, counting ties with multiplicity. Among trees of a fixed order, a path always maximizes this gap.

**When does a single gap determine the winning tree?** The note gives a classification for all finite, simple, unweighted trees with $n \ge 2$ vertices and $1 \le k \le \lfloor n/2 \rfloor$.

- For $k \ge 2$, only the path attains the maximum, except at $(n,k)=(6,3)$.
- At $(6,3)$, three shapes tie. The two other trees each have one branch point and arms of lengths $3,1,1$ or $2,2,1$.
- For $k=1$, equality holds exactly when there is a pendant path of at least $\lfloor(n-1)/2\rfloor$ edges. At $n=2$ the condition is vacuous.

![Path and two tripods. The three differences are 41−29, 38−26 and 37−25, all equal to 12.](six-vertices.svg)

Each circle shows one transmission. Orange marks the three largest values and green the three smallest. At rank two the path scores 12 and both tripods score 10.

## Context and credit

[Tamura, Palacios and Petojević](https://arxiv.org/abs/2612.03860v1) formulated the path bound as Conjecture 7.2 and proved uniqueness for rank two. [Zixuan He](https://doi.org/10.5281/zenodo.25027836) gave the general bound. The [trureturing project](https://www.trureturing.org/research/tamura-palacios-petojevic-conjecture-7-2/) also reports a Lean proof of the comparison. This note studies equality for each rank separately. No priority claim is made.

Guoxiang initiated the project and requested verification. OpenAI ChatGPT selected the problem, searched for prior work, developed the argument, wrote and ran the verification programs, and drafted the text. The project credit identifies the initiator. The note has no named mathematical author.

## What was checked

The [Lean development](lean/Result.lean) uses a recursive model of marked trees. It proves the bound and attainment on a path (`Gaps.sharp`), the precise parameter range in which equality forces a path for $k \ge 2$ (`Gaps.rigidity`), and the two explicit nonpath witnesses (`Gaps.examples`).

The paper separately explains the correspondence with ordinary trees and sorted transmissions, the exhaustive list of six-vertex shapes, and the rank-one classification. These steps lie outside the Lean statements.

| Independent finite checks | Orders | Trees | Rank comparisons |
| --- | --- | ---: | ---: |
| [Unlabeled trees by centroid](tests/counts.csv) | 2–22 | 9,114,284 | 96,146,466 |
| [Labeled trees by Prüfer words](tests/prufer.csv) | 2–9 | 5,063,361 | 20,235,047 |

## Reproduce

Run the following commands from the repository root. The Lean proof uses [Lean 4.28.0](https://github.com/leanprover/lean4/releases/tag/v4.28.0), its standard library and `leanchecker`. The finite checks use Bash, g++ with C++17, diff and Python 3.

```bash
bash lean/replay.sh
bash tests/check.sh
```

For a full kernel replay including transitive dependencies, run `bash lean/replay.sh --fresh`. The [module log](lean/replay.log) and [fresh replay log](lean/fresh.log) record the axiom checks. To verify the downloaded files before rebuilding, run `sha256sum -c SHA256SUMS` on Linux. To typeset the paper run `pdflatex -halt-on-error Rank-Rigidity.tex` twice.

## 中文摘要

**项目发起人 Guoxiang**。本项目研究一棵树在什么条件下能与路径取得相同的最高分。每组至少取两个顶点时，唯一允许非路径树打平的情形是全树六个顶点、每组三个顶点。上图给出了全部三种并列的树形。

ChatGPT 完成选题、检索、推导、写作和代码验证。手稿未经外部同行评审，分类结果的优先权尚未确认。详见[查新记录与形式化证明的范围](Verification.md)。
