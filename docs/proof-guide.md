# Reading the proof

[Manuscript](../paper/main.pdf) · [Equation index](theorem-map.md) · [Offline reader](index.html) · [Kernel checks](../verification/README.md)

## Start with the quantifiers

Start with [SingleInterval.lean](../lean/Goldbach/SingleInterval.lean). The supremum in `paperD N q` depends only on the target and modulus. The equality `paperD_eq` holds for an even target, a positive modulus and $N\le2X$. It lets us use a proof with two intervals to deduce the statement about one interval on the first page.

Next open [Expanded.lean](../lean/Expanded.lean). Its first example spells out the asymptotic threshold, both real intervals, the coprimality tests, the ordered prime sum, the Euler product and the sum over moduli. It is discharged by `improved_distribution`. The next example checks that the two-window discrepancy is the least upper bound over the single intervals of page 1. The four remaining examples expand the mean square and exceptional set in the two formulations. These examples are source-level tests.

The unknown function in the first example can depend on $N$ and $q$. Each of its values must bound the discrepancies for every admissible class and every pair of windows at once. The modulus sum comes inside the square. The normalisation divides by $X$ even though only even targets are summed. For $p'=N-p$, the two window restrictions reduce to $p\in I\cap(N-I')$. Setting $I=J$ and $I'=(0,N)$ recovers the full single-interval range.

| Page 1 | Formal definition or proof |
|---|---|
| Local density and singular series | [Singular.lean](../lean/Goldbach/Singular.lean) |
| Ordered, logarithmically weighted pairs | [Target.lean](../lean/Goldbach/Target.lean#L28) |
| Window equivalence | [intervals_iff](../lean/Goldbach/Target.lean#L66) |
| Residue count and rounding | [RowSemantics.lean](../lean/Goldbach/RowSemantics.lean) |
| Maximum over classes | [maxDeviation](../lean/Goldbach/IntervalSupremum.lean#L68) |
| Simultaneous majorant and norm | [manuscript_iff](../lean/Goldbach/Manuscript.lean#L29) |
| Theorem 1 and Corollary 1 | [single_main](../lean/Goldbach/SingleInterval.lean#L54) and [single_exceptional](../lean/Goldbach/SingleInterval.lean#L71) |
| Two-interval versions | [manuscript_one](../lean/Goldbach/Manuscript.lean#L50) and [exceptional_rows](../lean/Goldbach/ExceptionalRows.lean#L41) |

## Follow the argument backwards

1. [Chapter 29](../lean/Reading/G29Distribution.lean) combines the full-length estimate and interval recovery. Both only require a lower bound on the bandwidth exponent. Taking the larger threshold works for both.
2. [Chapter 28](../lean/Reading/G28Recovery.lean) removes higher prime powers. [Chapter 27](../lean/Reading/G27Windows.lean) supplies the Fejér approximation. [Chapter 26](../lean/Reading/G26Rows.lean) performs the weighted summation after the bound for each frequency.
3. [Chapter 21](../lean/Reading/G21MajorArcs.lean) gives the major arcs. [Chapters 23](../lean/Reading/G23Reduction.lean), [24](../lean/Reading/G24Spectrum.lean) and [25](../lean/Reading/G25Decay.lean) give the minor arcs, including the estimate for the Fourier tail.
4. [Chapter 18](../lean/Reading/G18Remainder.lean) treats remaining coefficients by the fourth moment. [Chapter 9](../lean/Reading/G09Samples.lean) treats selected coefficients by the fractional moment.
5. [Chapters 1](../lean/Reading/G01Energy.lean) and [2](../lean/Reading/G02Selection.lean) give the finite inequalities behind the split. For the product argument compare the logarithmic formulation with the auxiliary [real-variable lemma](../lean/Goldbach/RealBounds.lean). An auxiliary lemma may be mathematically relevant without occurring in the term of the final theorem.

## How to use the reader

Open `docs/index.html` in a local browser. Everything is embedded, including the declaration excerpts and the edges between them. The language button changes the interface, chapter names and equation notes. Original source comments retain their language.

- Search for a declaration, a line of Lean or an equation such as `eq 17`. In Chinese you can also enter `公式 17`. Press Enter to open the first match.
- Selecting an equation stays in the current edition. In the reading edition, links marked ↗ open the full proof. A declaration can occur in several equations. Its page shows links to each one and retains the selected equation in the URL.
- The **Depends on** list follows elaborated proof terms through generated auxiliary declarations until a named declaration is reached. **Used by** follows the reverse direction. External library terms are omitted.
- Switching editions keeps the same name when possible. If a declaration is absent from the other edition, the reader follows the current equation when possible. Browser history retains each selected declaration.
- The reader displays excerpts. The source files also contain imports, local notation and section variables. Compile those files in their Lake environment.
- A declaration being outside the main theorem's dependency closure can mean that it is a corollary, an alternative argument, or a rewriting lemma that disappeared during elaboration.

The two editions share mathematical content. The full edition is the reference for the manuscript and its corollary. The reading edition offers a shorter traversal of the main proof. The presence of an auxiliary argument in the full edition does not imply a separate claim for the endpoint.
