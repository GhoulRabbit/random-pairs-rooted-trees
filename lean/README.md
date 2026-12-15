# Lean companion to the random-pair theorem

This is a partial formalization with 13 modules and 67 named results. It does not give a Lean theorem stating the almost sure dimension result. The manuscript contains the full proof. The scope below is part of the release.

## Rebuild

Use Lean 4.19.0 and mathlib at the revision in `lakefile.toml`. From this directory the commands below install the pinned dependencies and check each file, with local object files built in a fresh temporary directory. If starting without mathlib objects, obtain them with the mathlib cache command or build them first.

```sh
lake update
lake exe cache get
lake env python verify.py --report local-verification.txt
```

The verifier uses the Lean executable on the path unless supplied via `--lean`. The published run used a prebuilt mathlib directory on `LEAN_PATH`, the pinned compiler, two simultaneous local builds and no pre-existing local object files. It checks that every axiom named in each printed dependency list belongs to `propext`, `Classical.choice`, `Quot.sound`. See [the recorded run](verification.txt). Source hashes are for LF line endings.

## Correspondence with the proof

- **Section 2.** In `Root.joint_law` (namespace `Pair`) we start after replacing the other generators by elements that fix the first level. For one child, with a prescribed cyclic top, the section of the return of the first generator and the sections of every conjugate in the displayed generating list have equal joint fiber sizes. This statement treats all the other generators at once. The root shear and the distribution of the top digits are supplied by the paper. `Rank.envelope` deduces the uniform bound for the normalized expected deficit from the scalar recurrence and the elementary character bound. Its rank argument is the number of generators minus one.
- **Section 3.** `Triangular.block_bound` compares the product of block indices to the common index times the product of centralizer orders, for an ordered family of homomorphisms. The ambient group need not act faithfully. `Cycles.central_count` counts commuting elements via a faithful action on a finite set. The latter file uses left actions, or right actions by inverses.
- **Section 4.** `Shifts.disjoint` proves disjoint short translates from the absence of marked walks for smaller powers. `Lift.sharp_lift` and `Potential.progress` check the finite-field count and the conditional reciprocal bound once the growth on independent and zero label vectors is given. They do not construct the underlying spanning tree. `Characters.marked` proves the counting inequality given a cover of failures by the prescribed number of surjective character tests. `Potential.generation_loss` turns it into the numerical bound used at a target address.
- **Section 5.** `Substitution` proves permutation by a unit word and the restriction to a prescribed fiber for finite p-groups. The representation has a coefficient before each variable and a final constant. Replacing an inverse by a sufficiently high p-power minus one copies of the letter preserves its exponent modulo p. `SectionLaw` implements the finite wreath product and specializes the substitution result. `Uniform` uses transport by permutations of the input sample space, implying equal fibers. `Foreign.return_section` ties these together. Given a connected family of vertices, an injective shift and the smaller-power exclusion, it proves this transport property for the section of the actual power of a word. Its hypotheses allow any initial segment through the first return. They involve no joint independence across different components.
- **Section 6.** `Adaptive.dependent_returns` proves a bound on the square of the sum of maxima from a second moment and marginal uniformity. The family of returns in `Adaptive.adaptive` can depend on the exposed data. `Cycles.common_power` verifies the common-power identity for a prescribed return.

The cycle recursion, the free choice of labels in the tree model, the construction of witnesses in the joint estimate, and the deduction of Hausdorff dimension are among the steps proved on paper. The formal results make their inputs explicit. Their statement names in [verification.txt](verification.txt) include namespaces.
