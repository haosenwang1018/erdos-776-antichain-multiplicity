# Erdős Problem #776 — Formal AND–OR Proof-Search DAG

**Problem Statement:**
For $r \ge 2$, determine the exact threshold $n_0(r)$ such that for all $n > n_0(r)$ there exists an antichain $\mathcal{F} \subseteq 2^{[n]}$ having $n - 3$ distinct set sizes, each occurring at least $r$ times.

**Final Result:** **100% SOLVED**
$$n_0(2) = 3,\quad n_0(3) = 8,\quad n_0(r) = 2r + 4\ (4 \le r \le 10),\quad n_0(r) = 2r + 5\ (r \ge 11).$$

---

## Live Status Table

| Node ID | Type | Target | Status | Quantitative Evidence / Proof Mechanism |
| :--- | :--- | :--- | :--- | :--- |
| `ROOT_776` | AND | Exact $n_0(r)$ for all $r \ge 2$ | `SOLVED` | All 4 subgoals proved and 100% independently verified (`verify_776.py`). |
| `P776_LEVEL_REDUCTION` | LEAF | For $r \ge 4$, $S(\mathcal{F})$ must equal $\{2, \dots, n - 2\}$ | `SOLVED` | 4-line elementary proof: including level $1$ or $n-1$ forces remaining levels into $2^{[n-r]}$, leaving $\le n - r - 1 \le n - 5 < n - 3$ levels. |
| `P776_LOWER_BOUND` | AND | $n = 2r + 5$ fails for all $r \ge 11$ | `SOLVED` | Complement duality on $2^{[2r+4]}$ + Daykin–Godfrey–Hilton reduces impossibility to $a_1(r) \ge 2r + 5$ for $a_{r+1} = r, a_j = \partial_j(a_{j+1}) + r$. |
| `P776_LB_ASYMPTOTIC` | LEAF | Prove $a_1(r) \ge 2r + 5$ for $r \ge 23$ | `SOLVED` | Exact 3-step peel-off gives 6-term cascade lower bound at $j = r - 2$; monotonicity to $j = 6$ + 5 exact Pascal-identity steps give $a_1(r) \ge 2r + 5$. |
| `P776_LB_FINITE` | LEAF | Verify $a_1(r) = 2r + 5$ for $11 \le r \le 22$ | `SOLVED` | Exact integer Kruskal–Katona verification (`verify_776.py`). |
| `P776_UPPER_BOUND` | AND | Every $n \ge 2r + 6$ is $r$-good for all $r \ge 4$ | `SOLVED` | Element splitting $[n] = [n-1] \cup \{n\}$ with $r' = \lfloor(n-6)/2\rfloor \ge r$ reduces ALL even and odd $n \ge 2r + 6$ to $b_2(r') \le \binom{r'+5}{2}$. |
| `P776_UB_ASYMPTOTIC` | LEAF | Prove $b_2(r) \le \binom{r+5}{2}$ for $r \ge 22$ | `SOLVED` | Exact 4-term peel-off leaves $f_{r-2} = r - 21$; Lovász shadow theorem + convexity of $\binom{y}{k}$ gives $y_3 - y_{r-6} < 803/840 < 1 \implies f_7 \le \binom{r-4}{3}$; 5 exact Pascal-identity steps give $b_2 \le \binom{r+5}{2} - 1$. |
| `P776_UB_FINITE` | LEAF | Verify $b_2(r) \le \binom{r+5}{2}$ for $4 \le r \le 21$ and $n_0(r)$ for $2 \le r \le 10$ | `SOLVED` | Exact Kruskal–Katona verification + explicit pairwise-checked antichains for $(r,n) \in \{(4,14), (11,28), (11,29)\}$ (`verify_776.py`). |
