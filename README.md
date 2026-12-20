# A nonlinear dyadic charge and rational bounds for reduced Sherali–Adams models

Alexander Stephen Donahue · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · Independent Researcher, Spokane, Washington

**Version 1.1.0** · Lean 4.35.0 without Mathlib · AI-assisted preprint, unrefereed. Erdős problem 142 remains open.

[Paper](dist/Donahue_2026_Nonlinear_Split_SA3.pdf) · [LaTeX](paper/main.tex) · [Claims and proofs](CLAIMS.md) · [Limitations](LIMITATIONS.md) · [Replication](REPLICATION.md)

At cap $4/5$, a four-piece rational potential gives slope $169/25$ with intercept $9/5$. Every potential satisfying the same one-step inequalities needs slope at least $487729/72240$. The optimal slope is still undetermined. A [different recurrence](https://github.com/0thernes/erdos142-universal-cut-split-sa3) uses a smaller cap.

The second study verifies polynomial identities for two constraints and a 35-row upper bound of $7776/20165$ for normalized rational states satisfying the stated lift conditions. The numerical comparison with $952/2475$ has no matching feasibility certificate here.

## Verification

Run the following in a clean checkout with Lean 4.35.0, Git and Python 3.11 or newer.

~~~sh
lake build
lake env leanchecker --fresh NonlinearSplitSA3
python3 -B -O scripts/check_release.py
python3 -B -O scripts/verify_nonlinear_split_sa3.py
python3 -B -O scripts/verify_bernstein.py
~~~

The checker compares 13 library dependency reports with the [recorded output](axioms.txt) and inspects both solution declarations. The [statement template](lean/Challenge.lean) intentionally has two proof holes. The [solution](lean/Solution.lean) imports the library and supplies the proofs. See [statement scope](STATEMENT_FIDELITY.md) before interpreting historical theorem names.

Code uses [Apache-2.0](LICENSE). Documentation and the manuscript use [CC BY 4.0](LICENSE-DOCS). See [changes](CHANGELOG.md) and [citation](CITATION.cff).
