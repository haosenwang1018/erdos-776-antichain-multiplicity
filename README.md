# Exact Solution to Erdős Problem #776 (Lean 4 Formally Verified)

**Theorem (Exact Threshold for Erdős–Trotter Antichains with Multiplicity $r$).**
For every integer $r \ge 2$, let $n_0(r)$ be the least integer such that for every $n > n_0(r)$ there exists an antichain $\mathcal{F} \subseteq 2^{[n]}$ having $n - 3$ distinct set sizes, each occurring at least $r$ times. Then:

$$n_0(r) = \begin{cases} 3 & \text{if } r = 2, \\ 8 & \text{if } r = 3, \\ 2r + 4 & \text{if } 4 \le r \le 10, \\ 2r + 5 & \text{if } r \ge 11. \end{cases}$$

This resolves [Erdős Problem #776](https://www.erdosproblems.com/776) completely, closing the $O(\log_2 r)$ gap between the lower bound $2r + 2$ and upper bound $2r + 2\log_2 r + O(\log_2\log_2 r)$ of He and Tang (arXiv:2602.09803).

The complete proof is **formally verified in Lean 4** (`Lean 4.20.0` + `Mathlib v4.20.0`, theorem `Erdos776.erdos_776`) with **zero `sorry`** and only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Proof Overview

1. **Level Reduction ($r \ge 3, n \ge 5$):** Including level $1$ or level $n-1$ forces all other sets into a ground set of size $n - r$, leaving at most $n - r - 1 \le n - 4 < n - 3$ levels. Thus every valid antichain for $r \ge 3, n \ge 5$ must use exactly the $n - 3$ levels $\{2, 3, \dots, n - 2\}$.
2. **Exact Lower Bound ($n_0(r) \ge 2r + 5$ for $r \ge 11$):** By Daykin–Godfrey–Hilton (Kruskal–Katona) and complement duality on $2^{[2r+4]}$, impossibility at $n = 2r + 5$ reduces to $a_1(r) \ge 2r + 5$ for $a_{r+1} = r$, $a_j = \partial_j(a_{j+1}) + r$. For $r \ge 23$, an exact 6-term cascade lower bound at $j = r - 2$ propagates by monotonicity down to $j = 6$ and evaluates in 5 Pascal steps to $a_1(r) \ge 2r + 5$; $11 \le r \le 22$ are verified by kernel `decide`.
3. **Exact Upper Bound ($n_0(r) \le 2r + 5$ for all $r \ge 4$):** Splitting $[n] = [n-1] \cup \{n\}$ with $r' = \lfloor (n-6)/2 \rfloor \ge r$ reduces all $n \ge 2r + 6$ to $b_2(r') \le \binom{r'+5}{2}$. For $r' \ge 27$, a purely combinatorial dynamic-depth peel-off reaches zero remainder at depth $t = O(\log r')$ (deficit $c(t) = 120 \cdot 2^{t-5} \ge r'$), then bounds the inner tail via an explicit antichain on $2^{[r'+4-2t]}$ and Daykin–Godfrey–Hilton necessity, followed by a uniform constant-tail descent down to $b_2(r') \le \binom{r'+5}{2} - 1$. The finite cases $4 \le r' \le 26$ are verified by kernel `decide`.

## Files

- `lean/Erdos776.lean`: Main Lean 4 theorem `Erdos776.erdos_776` and `#print axioms erdos_776`.
- `lean/Erdos776/`: Six Lean 4 modules (`Cascade.lean`, `DGH.lean`, `ShadowIdentities.lean`, `ExplicitAntichain.lean`, `LowerBound.lean`, `UpperBound.lean`).
- `PROOF.md`: Complete, self-contained mathematical proof matching the Lean 4 formalization.
- `verify_776.py`: Independent Python verifier checking finite base cases, algebraic identities, and explicit antichains.
- `EXPLORATION_DAG.md`: Formal AND–OR proof-search DAG recording the derivation.

## Reproducibility

```bash
# Verify Lean 4 formalization (zero sorry, standard axioms only)
cd lean && lake exe cache get && lake build Erdos776

# Run independent Python verification
python3 verify_776.py
```
