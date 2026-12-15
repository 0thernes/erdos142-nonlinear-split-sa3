# Statement Fidelity Audit — `NonlinearSplitSA3`

This audit confirms that every Lean 4 theorem statement in `NonlinearSplitSA3` and `lean/Challenge.lean` faithfully encodes the intended mathematical statement in `paper/main.tex` without vacuous hypotheses, division-by-zero junk values, or hidden axioms.

- `phi4` is defined over exact `Rat` on all of `Q`, matching `three_part_splits` with zero floating-point approximations.
- `bernstein3Ok_sound` algebraically links nonnegative degree-3 Bernstein coefficients on `[dLo, dHi]` to pointwise cubic nonnegativity via exact `Q.toRat` homomorphisms.
- `AffineSA3State` enforces affine/reversal invariance and vanishing on every 3-AP-containing subset, symbolically cancelling all 35 lifted inequalities down to `7776 - 20165*a - 54*y(0,2,11,23)`.

## Palomar Challenge / Solution Target Alignment
All targets declared with `sorry` in `lean/Challenge.lean` are discharged cleanly in `lean/Solution.lean` with `-DwarningAsError=true` and zero `sorry`:
- `Challenge.nonlinear_dyadic_split_record`
- `Challenge.sa3_dual_and_allk_sa2`
