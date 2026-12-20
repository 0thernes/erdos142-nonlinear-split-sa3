# Claims and proof scope

Alexander Stephen Donahue · [ORCID 0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · Unrefereed preprint

## Rational dyadic transitions

[NonlinearSplit169_25.lean](NonlinearSplitSA3/NonlinearSplit169_25.lean) assumes rational $d,b,c,\ell$ with $0\le d<2$, $0\le b,c\le1$, $(2-d)c\le b+2d$ and $\ell\le\min(4/5,b+d)$. The weight $w(d)=2d/(4-d)$ has positive denominator. The loss has no required lower bound.

* `nonlinear_charge_bound_169_25` proves $\ell\le\phi_4(b)-\phi_4(c)+(169/25)w(d)$ for the four-piece potential `phi4`. The proof uses `all64_verified` and the Bernstein certificate.
* `nonlinear_telescoping_169_25` sets $c_j=b_{j+1}$ and gives $\sum_{j<N}\ell_j\le9/5+(169/25)\sum_{j<N}w(d_j)$ for every natural $N$, including zero, when the assumptions hold at each index.
* `universal_nonlinear_lower_bound` gives $C\ge487729/72240$ for **any** rational-valued potential on the rationals satisfying the one-step inequality at slope $C$ for every admissible transition. A two-step cycle cancels both potential values. `strict_linear_vs_nonlinear_separation` checks $487729/72240<169/25<34/5<7$ and a gap below $9/1000$ between the first two fractions.

## Round two

[SA3Hierarchy.lean](NonlinearSplitSA3/SA3Hierarchy.lean) works with integer polynomials. Put $D=k^2-k+1$, $C=k^2-3k+3$ and $Q=k^3-3k^2+5k-2$. In the notation of `sa2L` and `sa2U` the checked identities are

$$
C L-D U=(k-1)(Qp-Dm),\qquad
L=U=0\quad\text{at }(m,p,b)=(Q,D,k).
$$

The declarations `sa2_elimination`, `sa2_saddle_witness` and `sa2_pos_all_k` supply the identities and positivity of $D,C,Q$ for $k\ge3$. For the reduced constraints $m>0$, $L\ge0$ and $U\le0$, elementary division gives $1-p/m\le (Q-D)/Q$ with equality at that triple. This last sentence is an interpretation of the identities. Applying it to a full relaxation requires deriving the sign constraints and verifying feasibility of the witness for every other constraint.

For $k\ge3$, `sa2_strict_mono_int` and `sa2_strictly_below_round0_int` give cross-multiplied comparisons for the rate $R_k=(k-1)C/Q$. It increases strictly and lies below $(k-1)/k$. The table in `sa2_exact_table` gives $6/13,21/34,52/73,105/136,186/229$ for $k=3,\ldots,7$. In particular, $21/26-21/34=42/221$.

## Round three

In [the same module](NonlinearSplitSA3/SA3Hierarchy.lean), `upper35_length` and `upper35_all_valid` check the 35 supplied rows. For any rational map $v$ on canonical shapes, `upper35_sum_identity` proves the weighted sum equals

$$
7776v([])-20165v([0])-54v([2,9,12]).
$$

An `AffineSA3State` assumes $v([])=1$, $v([0])=a$, $v([2,9,12])\ge0$ and nonnegative evaluation of every valid lifted row. Thus the sum is nonnegative, and `sa3_affine_upper_7776_20165` gives $a\le7776/20165$. The model evaluates a site list containing a three-term progression as zero. Other lists use sorted distinct sites and primitive gaps up to reversal, with special keys for the empty list and singletons.

The declaration `sa3_refutation_and_hierarchy_chain` compares rational numbers. In particular $8/21<952/2475<7776/20165<6/13$. Its statement contains no feasible state of density $952/2475$. See [the limits of this comparison](LIMITATIONS.md).
