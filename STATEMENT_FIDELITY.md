# Statement scope

The [template](lean/Challenge.lean) and [solution](lean/Solution.lean) use the same imported definitions. The [local check](scripts/check_release.py) compares the theorem headers, then compiles the solution with warnings treated as errors and checks live dependency reports. The check is specific to this source layout. It does not establish acceptance by an external comparator.

| Declaration | What the solution checks |
|---|---|
| Challenge.nonlinear_dyadic_split_record | Four-piece charge on admissible rational states, the universal necessary slope and a chain of constants. |
| Challenge.sa3_dual_and_allk_sa2 | The conditional affine-state upper bound, a polynomial comparison, three rate values and the fraction chain. Feasibility of 952/2475 is outside this target. |

For the exact hypotheses and additional library declarations see [claims](CLAIMS.md) and [limitations](LIMITATIONS.md). The [comparator configuration](comparator.json) and [project metadata](formalization.yaml) are local specifications.
