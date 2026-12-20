# Limits of the results

## Comparing the slopes

The [one-step inequality](CLAIMS.md) uses the cap $4/5$. The [companion calculation](https://github.com/0thernes/erdos142-universal-cut-split-sa3/blob/f267d5778b378dc10f18eca9d1e214e062be088c/CutSplitSA3/DyadicSlopeAndTightness.lean) uses $31/40$ and proves slope $337/50$. The smaller cap excludes the step with $\ell=4/5$ in the lower-bound cycle here. This explains why $337/50<487729/72240$ poses no contradiction.

The two-step obstruction applies to the stated potential inequality. It leaves the optimal slope undetermined. A theorem for interval maxima also needs a construction of trajectories from the maxima and a comparison of the rational sum with a logarithmic drop. Erdős problem 142 remains open.

## Interpreting the relaxation

The round-two calculation concerns two polynomial constraints. An identification with a full Sherali–Adams optimum requires the reduction from all lifted inequalities and a feasible extension of the equality case.

The round-three upper bound applies to the rational canonical-shape model. Translation invariance alone does not identify a gap pattern with its dilation and reversal. Transferring the bound to a broader model requires a justification of those identifications or a different cancellation argument.

The difference $7776/20165-952/2475=9704/9981675$ is less than $1/1000$. To interpret this as a bracket on one optimum, one must separately produce a feasible lower witness for that same model. The fraction comparison alone leaves open whether $8/21$ is attainable or exceeded.

## Verification

This AI-assisted preprint makes no priority claim. The [challenge](lean/Challenge.lean) contains two statement templates with placeholders. Use [the solution](lean/Solution.lean) and the library for proofs. The [Python checker](scripts/verify_nonlinear_split_sa3.py) supplies finite cross-checks. The general quantifiers belong to the Lean statements. See [replication instructions](REPLICATION.md).
