# lean-general-equiv

This repository formalizes in Lean 4 the correctness of a randomized approximation scheme for counting equivalence classes of trees of size $n$ accepted by a bottom-up tree automaton.

The formalization is heavily based on [`lean-symbolicnfa`](https://github.com/kuldeepmeel/lean-symbolicnfa) ([`61813bd`](https://github.com/kuldeepmeel/lean-symbolicnfa/commit/61813bdea34e53fea6e27293a70b7560b734fca3), Apache 2.0), the Lean development accompanying *Approximate Counting for Symbolic Automata* by Alexis de Colnet, Kuldeep S. Meel and Umang Mathur. The counting scheme builds on their work on [counting Mazurkiewicz traces](https://arxiv.org/abs/2512.00314).

## Getting started

From the project root, run:

```sh
lake exe cache get
lake build +LeanGeneralEquiv.TreeInput
```

The main theorem is `TreeOccurrence.inputMain_success` in the namespace `EquivalenceCounting`. It gives the relative error guarantee under Tree Congruence, a First Member Oracle and the Product-Growth Bound. The running time is analysed separately in the paper.

```lean
import LeanGeneralEquiv.TreeInput

open EquivalenceCounting

#check TreeOccurrence.inputMain_success
#print axioms TreeOccurrence.inputMain_success

-- Yield equivalence satisfies Tree Congruence.
example {ρ : Nat} (leafWord : Bool → List Bool) :
    TreeCongruence (Tree.yieldSetoid (rho := ρ) leafWord) :=
  yield_treeCongruence leafWord
```

## Structure

All source files are in [`LeanGeneralEquiv/`](LeanGeneralEquiv/).

### Trees and tree automata

- `Prereq.lean` defines ordered trees, yields, tree automata and accepting runs.
- `TreeAutomata.lean` defines the three conditions, canonical paths and the sampling algorithm.
- `TreeFinite.lean` bounds the number of trees of a given size.
- `TreeUnroll.lean` proves that merging final states, unrolling by size and position, and pruning preserve the classes being counted.
- `TreeCanonicalBank.lean` proves that each accepted class has a unique least representative.

### Dependent states

Two canonical trees may share several disjoint subtrees. The roots of the maximal shared subtrees determine the dependent states.

- `TreeConnections.lean` and `TreeSamplerBridge.lean` relate the sampling algorithm to the random process for a fixed history.
- `TreeUniformDependence.lean` and `TreeFrontier.lean` bound the probability that two representatives are sampled together.
- `TreeCuts.lean` constructs the tree contexts obtained by removing the marked subtrees.
- `TreeMoments.lean` and `TreeFixedMoments.lean` express the variance in terms of joint sampling probabilities.
- `TreeDependenceSum.lean` applies the Product-Growth Bound to obtain the variance bound.

### Accuracy of the estimates

- `TreeScaleBounds.lean` and `TreeHistoryScales.lean` bound the normalizers when the ancestor estimates are accurate.
- `TreeHistory.lean` bounds the number of histories and proves independence of the samples across replicas for a fixed history.
- `TreeEstimateCorrectness.lean` bounds the probability that some state has an inaccurate estimate.

### Sample size and correctness of the RAS

- `TreeBounds.lean`, `TreeMeasurability.lean` and `TreeIntegrability.lean` establish the bounds and integrability properties used in the sample-size argument.
- `TreeLocality.lean` identifies the random choices on which each subtree depends.
- `TreeAdaptive.lean`, `TreeRedraw.lean` and `TreeAdaptiveCorrectness.lean` prove $\mathbb E[R(q)\mathbf 1_{\{g\in S^r(q)\}}]=1$ for each class $g$ accepted at $q$ in a run without the cutoff.
- `TreeSampleBudget.lean` bounds the probability of exceeding the sample budget. `TreeCapping.lean` relates runs with and without the cutoff.
- `TreeParameters.lean` verifies the parameter bounds. `TreeAmplification.lean` bounds the failure probability of the median of independent runs.
- [`TreeRAS.lean`](LeanGeneralEquiv/TreeRAS.lean) proves `TreeAlgorithm.main_correct` for the unrolled automaton.
- [`TreeInput.lean`](LeanGeneralEquiv/TreeInput.lean) proves `inputMain_correct` and `inputMain_success` for the original automaton, including the empty language case.
