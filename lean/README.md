# Lean verification · version 2.0

The Lean files verify the separation of derived groups (Proposition 5.1), several supporting lemmas and the passage from a polynomial finite mean estimate to full strong Hausdorff dimension for prime cyclic local groups. The finite probabilistic estimate and the general quadratic bound are proved in the paper.

## Build

Use Lean 4.19.0 and the pinned mathlib revision in this directory. Run the following commands from the lean directory with Python 3.10+ and Lake available.

```sh
lake update
lake exe cache get
lake env python verify.py --jobs 2 --report fresh.txt
```

The script rebuilds all twenty local modules in an empty object directory, treats warnings as errors and checks the named theorems against their axiom reports. Compare the results with [verification.txt](verification.txt). The 89 theorems use only subsets of propext, Classical.choice and Quot.sound.

## Mathematical interface

- [Isolation](Isolation.lean). For a finite family of possibly different groups the conclusion of Forest.simultaneous_derived lifts every tuple of derived elements into the derived group of the common source. Its inputs are surjective coordinate maps, a lift at a chosen coordinate killing a second one, and lifts with errors in the derived groups outside one exceptional pair. Proposition 5.1 obtains the last input by correcting the chosen coordinate with a lift in the derived group. The induction does not use finite group orders or nilpotence.
- [Intersections](Intersections.lean), [CountingFactors](CountingFactors.lean) and [DisjointBrackets](DisjointBrackets.lean). These concern combining lists of kernel conditions, comparing sizes of products of commuting images and the commutator identities for disjoint translates. The paper checks the action-specific hypotheses.
- [PolynomialTail](PolynomialTail.lean) derives an almost sure polynomial bound from finite uniform marginals and a polynomial first moment. The cyclic tree files construct the level spaces, orders, metric, topology, Haar laws and subgroup dimension formula. [CyclicConclusion](CyclicConclusion.lean) combines these in Alternating.cyclic_from_average. Its explicit finiteBound hypothesis is a bound on a finite sum of base-p logarithmic defects at every depth. Theorem 1.1 supplies it by integration in the text. No Lean result here establishes that hypothesis.

The [first version](https://github.com/GhoulRabbit/random-pairs-rooted-trees/tree/v1.0/lean) contains the formal components of the earlier prime cyclic proof.
