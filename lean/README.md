# Lean verification · version 3.0

This directory accompanies [Sharp index bounds for random generators of iterated wreath products](../paper.pdf). The 43 local modules have axiom reports for 202 declarations. See [verification.txt](verification.txt) and Section 15 of the paper.

## Build

Use Lean 4.19.0 with [the pinned mathlib revision](lakefile.toml), Python 3.10 or later, and Lake. In this directory run

```sh
lake update
lake exe cache get
lake env python verify.py --jobs 2 --report fresh.txt
```

The script compiles in an empty object directory, treats warnings as errors, and checks each theorem and lemma against the axiom report. Compare `fresh.txt` with [verification.txt](verification.txt). Each declaration uses a subset of `propext`, `Classical.choice` and `Quot.sound`. The file digests refer to the LF sources in the repository. Use a checkout that preserves line endings for a byte comparison.

## A prescribed free boundary action

- [WbWords](WbWords.lean) separates all values of a finite alphabet in a finite p-group by counts of ordered subwords. [WbFactor](WbFactor.lean) passes from agreement on positive words to a continuous homomorphism on the closed generated group. These arguments also occur in [Free pro-p subgroups of branch groups and uniform Hausdorff spectra](https://github.com/GhoulRabbit/branch-groups-filtrations/tree/v3.0).
- [WpLocalized](WpLocalized.lean), [WpDecorate](WpDecorate.lean), [WpRead](WpRead.lean) and [WpColor](WpColor.lean) use functions read below one starting point. They verify the decorated subword recurrence, the identity for the marked walk and the coloring from stabilizers. [WpSignature](WpSignature.lean) and [WpExtension](WpExtension.lean) handle finite separation and compact targets. [WpPortrait](WpPortrait.lean) and [WpRowSpan](WpRowSpan.lean) pass from local character sums to the required readings.
- [WpProduct](WpProduct.lean), theorem `Odometer.Frame.span_product`, proves existence and uniqueness of a continuous extension to a compact Hausdorff group separated by finite p-group quotients. The inputs include a continuous inclusion map from the prescribed compact group, the level actions and boundary projections, freeness on the boundary, readable local characters and a span condition on their sums. Both the new generators and their assigned images must converge to the identity off finite sets.
- [WpRepeat](WpRepeat.lean) and [WpProbability](WpProbability.lean) treat a finite list of generators of the prescribed group and a finite fresh tuple. Theorem `Odometer.Frame.Portrait.almost_sure_product` assumes `Trials`, a geometric bound for missing a specified pattern on any finite set of rows. The event supplied by `supplies` concerns the rows alone. It can be used for every target. Section 14 constructs the data in the wreath product, obtains the bound from the Haar labels and proves the probability estimate for the countable case. [WpOdometer](WpOdometer.lean) also gives an alternative reading by integrating across a carry on two successive levels.

## Relations and ranks

- [WrDerivative](WrDerivative.lean), [WrCocycle](WrCocycle.lean) and [WrCorrespondence](WrCorrespondence.lean) verify the derivative identities and the isomorphism between the annihilator of relation derivatives and cocycles. The inputs include a generating tuple, representative words and a representation spanning the algebra. [WrFunctions](WrFunctions.lean) identifies functions with coefficient-valued differences with a constant and a cocycle. For a finite group `functions_dimension` gives the sum of the dimensions of this function space and the relation space.
- [WrIncidence](WrIncidence.lean) proves the cycle dimension upper bound under transitivity. [WrProbe](WrProbe.lean) controls row rank from restriction and the dimension of a space of differences. [WrDiagonal](WrDiagonal.lean) bounds the dimension read on a diagonal submatrix over any field. Their application to successive levels in Lemma 11.3 is in the paper.
- [WrEnvelope](WrEnvelope.lean) proves the optimization at the end of Section 11. The weights are indexed from zero. [WrFlag](WrFlag.lean) proves detection of independence from the sums of the two coefficient vectors when the shifts act trivially on the factors of a common flag. The single-column case sets the second vector to zero.
- Sections 8–13 prove the tree filtration, cohomology estimate, classification of functions, count of independent constraints and limiting probability laws. The formal claims concern the indicated algebraic steps.

## Bounds for general local groups

- [Isolation](Isolation.lean). For a finite family of possibly different groups the conclusion of Forest.simultaneous_derived lifts every tuple of derived elements into the derived group of the common source. Its inputs are surjective coordinate maps, a lift at a chosen coordinate killing a second one, and lifts with errors in the derived groups outside one exceptional pair. Proposition 5.1 obtains the last input by correcting the chosen coordinate with a lift in the derived group. The induction does not use finite group orders or nilpotence.
- [Intersections](Intersections.lean), [CountingFactors](CountingFactors.lean) and [DisjointBrackets](DisjointBrackets.lean). These concern combining lists of kernel conditions, comparing sizes of products of commuting images and the commutator identities for disjoint translates. The paper checks the action-specific hypotheses.
- [PolynomialTail](PolynomialTail.lean) derives an almost sure polynomial bound from finite uniform marginals and a polynomial first moment. The cyclic tree files construct the level spaces, orders, metric, topology, Haar laws and subgroup dimension formula. [CyclicConclusion](CyclicConclusion.lean) combines these in Alternating.cyclic_from_average. Its explicit finiteBound hypothesis is a bound on a finite sum of base-p logarithmic defects at every depth. Theorem 1.1 supplies it by integration in the text. No Lean result here establishes that hypothesis.

The [first version](https://github.com/GhoulRabbit/random-pairs-rooted-trees/tree/v1.0/lean) contains the formal components of the earlier prime cyclic proof.
