# Reproduce version 1.1.0

Use a fresh Git checkout with LF line endings, Git, Python 3.11 or newer and the Lean version in [lean-toolchain](lean-toolchain). Run from the repository root.

~~~sh
lake build
lake env leanchecker --fresh NonlinearSplitSA3
lake env lean -DwarningAsError=true NonlinearSplitSA3/VerifyAxioms.lean
lake env lean -DwarningAsError=true lean/Solution.lean
python3 -B -O scripts/check_release.py
python3 -B -O scripts/verify_nonlinear_split_sa3.py
python3 -B -O scripts/verify_bernstein.py
sha256sum -c CHECKSUMS.sha256
~~~

The build and fresh replay cover the library. The release script checks the two solution targets separately. It compares the 13 named library reports with [axioms.txt](axioms.txt) and permits only propext, Classical.choice and Quot.sound. It also checks the tracked inventory against the manifest and compares VERSION with the Lake and citation versions. A modified tracked file or an unlisted staged file must cause failure. Untracked files are outside the inventory.

The independent Python checks use exact arithmetic on finite examples. They include a 20,200-point grid, rate values for 3 through 14, a two-step cycle, the weighted dual sum and four corrupted inputs. The Lean proof covers the continuous range of rational steps using Bernstein coefficients.

The independent [Bernstein replay](scripts/verify_bernstein.py) verifies the paper’s subdivision with rational arithmetic. The Lean proof uses its own subdivision.

## Manuscript and history

~~~sh
mkdir -p paper/build
tectonic --outdir paper/build paper/main.tex
tar -xOzf dist/arxiv_submission.tar.gz main.tex | cmp - paper/main.tex
~~~

The archive contains the source of the [current paper](dist/Donahue_2026_Nonlinear_Split_SA3.pdf). The name of the tarball implies no submission. PDF timestamps and TeX versions can change binary output. The [old log](VERIFICATION_RECEIPT.txt) records an earlier run with one Rust pretty-printer error. The timestamp response in dist is historical. Neither authenticates this release. Verify the exact Git revision and manifest, and check the [claim boundaries](LIMITATIONS.md).
