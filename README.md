# Two random generators in the iterated wreath power of a cyclic group of prime order

Zirun Nie · Qiuzhen College, Tsinghua University · 16 December 2026 · Version 1.0

[Preprint](paper.pdf) · [Paper page](https://ghoulrabbit.github.io/random-pairs-rooted-trees/) · [XeLaTeX](paper.tex) · [Lean scope and rebuild](lean/README.md) · [Axiom checks](lean/verification.txt)

## The problem

Do two independent random elements of a Sylow pro-p subgroup of the automorphism group of the rooted p-ary tree generate a subgroup whose closure has Hausdorff dimension one almost surely?

This is [Conjecture 7.3 of Abért and Virág](https://arxiv.org/pdf/math/0212191#page=23). Their Theorem 7.2 treats three random generators. The deterministic construction in [Fariña-Asategui, Garaialde Ocaña and Uria-Albizuri, Corollary E](https://arxiv.org/pdf/2504.11948v1#page=5) gives pairs realizing prescribed dimensions. Here the two random elements are sampled without a construction.

## The result and proof

For each prime p, two independent Haar elements of the infinite iterated wreath product of Cₚ almost surely generate a subgroup whose closure has strong Hausdorff dimension one. The expected base-p log index at depth n for k ≥ 2 independent generators is at most C p^((1−δ)n)/(k−1), for constants C and δ > 0 depending only on p.

Theorem 1.2 compares the order of a joint image in a product of finite wreath powers with the orders of the separate projections. The first vector has uniform marginals but can be identical in every coordinate. The second vector has independent uniform coordinates and is independent of the first. The expected base-p log of the index in the product of the projections is at most C₀ r² pⁿ bⁿ for r factors and b < 1, even with additional generators.

The proof orders orbits by the least power admitting a closed walk of nonzero exponent. A commutator count allows a word selected on a target orbit to act arbitrarily elsewhere in the same coordinate. The rank recursion and the joint estimate are in Sections 2 and 6. Section 7 handles prescribed finite tops and products supported on subtrees. The paper does not settle Question 7.7 for general closed subgroups.

## 两个随机元素生成的子群有多大

在有根 p 叉树的自同构群的 Sylow pro-p 子群中，两个独立随机元素生成的子群，其闭包是否几乎必然具有满豪斯多夫维数？

Abért 和 Virág 证明了三个独立随机生成元几乎必然给出满维子群。本文将生成元个数降到两个，并估计了每个有限层上子群指数的对数期望。把树拆成第一层以下的子树，每棵子树上可用的生成元都变多了，但不同子树会共用同一批随机信息。证明按轨道排序，用交换子估计各投影的阶之积与联合像的阶之比。即使第一个生成元在所有坐标上完全相同，估计依旧成立。

## Verification and attribution

Run `python verify_small.py` with Python 3.10 or later. It uses only the standard library. Compare the output with [finite_checks.txt](finite_checks.txt). The tests enumerate 23,022 ordered pairs in five small tree groups and include 5,120 further ordered subgroup tests. These are finite checks. The [Lean files](lean/) formalize selected arguments, leaving the full proof in the paper. The main theorem has not been formally verified end to end.

Compile `paper.tex` twice with XeLaTeX, Times New Roman and TeX Gyre Termes Math installed. The PDF is included.

Zirun Nie set the research objective and requested explicit proofs and reproducible checks. Astra, the OpenAI Codex assistant, identified the conjecture, developed the arguments, wrote the manuscript and code and performed the checks. This is a research preprint.

## Citation

Zirun Nie. *Two random generators in the iterated wreath power of a cyclic group of prime order*. Version 1.0, 16 December 2026. [Versioned source](https://github.com/GhoulRabbit/random-pairs-rooted-trees/tree/v1.0). [Citation metadata](CITATION.cff).
