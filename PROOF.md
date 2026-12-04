# Complete Proof of Erdős Problem #776

## 1. Statement

Let $r \ge 2$ be an integer. For $n \ge 4$, say that $n$ is **$r$-good** if there exists an antichain $\mathcal{F} \subseteq 2^{[n]}$ such that:
1. the set of occurring cardinalities $S(\mathcal{F}) = \{|A| : A \in \mathcal{F}\}$ has size $n - 3$, and
2. for every $k \in S(\mathcal{F})$, $|\{A \in \mathcal{F} : |A| = k\}| \ge r$.

Let $n_0(r)$ be the least integer such that every $n > n_0(r)$ is $r$-good.

**Theorem 1.**
$$n_0(r) = \begin{cases} 3 & \text{if } r = 2, \\ 8 & \text{if } r = 3, \\ 2r + 4 & \text{if } 4 \le r \le 10, \\ 2r + 5 & \text{if } r \ge 11. \end{cases}$$

---

## 2. Preliminaries: Kruskal–Katona and Daykin–Godfrey–Hilton

For integers $m \ge 0$ and $k \ge 1$, the **$k$-cascade representation** of $m$ is the unique expression
$$m = \binom{a_k}{k} + \binom{a_{k-1}}{k-1} + \dots + \binom{a_t}{t}$$
with $a_k > a_{k-1} > \dots > a_t \ge t \ge 1$ (empty sum for $m = 0$). The **Kruskal–Katona lower shadow operator** is
$$\partial_{k-1}(m) := \binom{a_k}{k-1} + \binom{a_{k-1}}{k-2} + \dots + \binom{a_t}{t-1},$$
with $\partial_{k-1}(0) = 0$. Note that $\partial_{k-1}(m)$ is monotonically non-decreasing in $m$.

**Fact 1 (Daykin–Godfrey–Hilton 1974 / Clements 1973).**
For any non-negative integers $f_0, f_1, \dots, f_n$, there exists an antichain $\mathcal{F} \subseteq 2^{[n]}$ with $|\mathcal{F} \cap \binom{[n]}{k}| = f_k$ for all $k$ if and only if the sequence defined by
$$s_n = f_n, \qquad s_k = \partial_k(s_{k+1}) + f_k \quad (k = n-1, n-2, \dots, 0)$$
satisfies $s_k \le \binom{n}{k}$ for every $0 \le k \le n$.

---

## 3. Level Reduction for $r \ge 3$

**Lemma 1.** For every $r \ge 3$ and $n \ge 5$, any antichain $\mathcal{F} \subseteq 2^{[n]}$ with $|S(\mathcal{F})| = n - 3$ and multiplicity $\ge r$ on each occurring level must satisfy $S(\mathcal{F}) = \{2, 3, \dots, n - 2\}$.

*Proof.* Since $\binom{n}{0} = \binom{n}{n} = 1 < r$, neither $0$ nor $n$ belongs to $S(\mathcal{F})$. Suppose $1 \in S(\mathcal{F})$. Then $\mathcal{F}$ contains $r$ singletons $\{x_1\}, \dots, \{x_r\}$. By the antichain property, no set $A \in \mathcal{F}$ with $|A| \ge 2$ can contain any $x_i$, so all sets of size $\ge 2$ in $\mathcal{F}$ are subsets of $[n] \setminus \{x_1, \dots, x_r\}$, a ground set of size $n - r$. Since this ground set has only one subset of size $n - r$ (and $1 < r$), every $k \in S(\mathcal{F}) \setminus \{1\}$ satisfies $2 \le k \le n - r - 1$. Hence
$$|S(\mathcal{F})| \le 1 + (n - r - 2) = n - r - 1 \le n - 4 < n - 3,$$
a contradiction. Thus $1 \notin S(\mathcal{F})$. By complementation ($A \mapsto [n] \setminus A$), $n - 1 \notin S(\mathcal{F})$ as well. Since $S(\mathcal{F}) \subseteq \{2, 3, \dots, n - 2\}$ and $|S(\mathcal{F})| = n - 3$, we have $S(\mathcal{F}) = \{2, 3, \dots, n - 2\}$. $\square$

---

## 4. Lower Bound: $n = 2r + 5$ Fails for All $r \ge 11$

For $r \ge 2$, define the shadow sequence $(a_j)_{j=1}^{r+1}$ by
$$a_{r+1} = r, \qquad a_j = \partial_j(a_{j+1}) + r \quad (j = r, r-1, \dots, 1).$$

**Lemma 2.** For every integer $r \ge 11$, $a_1 \ge 2r + 5$.

*Proof.* For $11 \le r \le 22$, exact evaluation of the recurrence verifies $a_1 = 2r + 5$ (certified by `verify_776.py`). Now assume $r \ge 23$.

We compute the first three steps explicitly using the identity $\sum_{i=c}^{d} i = \binom{d+1}{2} - \binom{c}{2}$:
- $a_{r+1} = r = \sum_{i=2}^{r+1} \binom{i}{i}$.
- $a_r = \partial_r(a_{r+1}) + r = \sum_{i=2}^{r+1} i + r = \binom{r+2}{2} - 1 + r = \binom{r+2}{r} + (r - 1) = \binom{r+2}{r} + \sum_{i=1}^{r-1} \binom{i}{i}$.
- $a_{r-1} = \partial_{r-1}(a_r) + r = \binom{r+2}{r-1} + \binom{r}{2} + r = \binom{r+2}{r-1} + \binom{r}{r-2} + (r - 2) + 2$, which is the valid $(r-1)$-cascade
  $$a_{r-1} = \binom{r+2}{r-1} + \binom{r}{r-2} + \binom{r-2}{r-3} + \binom{r-4}{r-4} + \binom{r-5}{r-5}.$$
- $a_{r-2} = \partial_{r-2}(a_{r-1}) + r = \binom{r+2}{r-2} + \binom{r}{r-3} + \binom{r-2}{r-4} + \binom{r-4}{r-5} + \binom{r-5}{r-6} + r$.
  Since $r > r - 6 = \binom{r-6}{r-7}$, we obtain the valid $(r-2)$-cascade lower bound
  $$a_{r-2} \ge \binom{r+2}{r-2} + \binom{r}{r-3} + \binom{r-2}{r-4} + \binom{r-4}{r-5} + \binom{r-5}{r-6} + \binom{r-6}{r-7}.$$

By monotonicity of $\partial_j$ (dropping the $+r$ term for $j = r-3, \dots, 7$ and keeping $+r$ at $j = 6$), we get
$$a_6 \ge \binom{r+2}{6} + \binom{r}{5} + \binom{r-2}{4} + \binom{r-4}{3} + \binom{r-5}{2} + \binom{r-6}{1} + r.$$
Using $\binom{r-5}{2} + (r - 6) + r = \binom{r-4}{2} + (r - 1)$ and $\binom{r-4}{3} + \binom{r-4}{2} = \binom{r-3}{3}$, together with $r - 1 \ge 22 = \binom{7}{2} + \binom{1}{1}$ (valid for all $r \ge 23$), we have the valid $6$-cascade lower bound
$$a_6 \ge \binom{r+2}{6} + \binom{r}{5} + \binom{r-2}{4} + \binom{r-3}{3} + \binom{7}{2} + \binom{1}{1}.$$
Applying $a_{j-1} = \partial_{j-1}(a_j) + r$ five times and using Pascal's identity at each step (valid since $r \ge 23$ keeps all cascade top indices strictly decreasing):
- $a_5 \ge \binom{r+2}{5} + \binom{r}{4} + \binom{r-2}{3} + \binom{r-3}{2} + 8 + r = \binom{r+2}{5} + \binom{r}{4} + \binom{r-1}{3} + \binom{5}{2} + \binom{1}{1}$.
- $a_4 \ge \binom{r+2}{4} + \binom{r}{3} + \binom{r-1}{2} + 6 + r = \binom{r+2}{4} + \binom{r+1}{3} + \binom{4}{2} + \binom{1}{1}$.
- $a_3 \ge \binom{r+2}{3} + \binom{r+1}{2} + 5 + r = \binom{r+3}{3} + \binom{3}{2} + \binom{1}{1}$.
- $a_2 \ge \binom{r+3}{2} + 4 + r = \binom{r+4}{2} + \binom{1}{1}$.
- $a_1 \ge (r + 4) + 1 + r = 2r + 5$. $\square$

**Proposition 1.** For every $r \ge 11$, $n = 2r + 5$ is not $r$-good; hence $n_0(r) \ge 2r + 5$.

*Proof.* Suppose for contradiction that $n = 2r + 5$ is $r$-good. By Lemma 1 and Fact 1, the sequence $s_{2r+3} = r$, $s_k = \partial_k(s_{k+1}) + r$ ($k = 2r+2, \dots, 2$) satisfies $s_k \le \binom{2r+5}{k}$ for all $k \in \{2, \dots, 2r+3\}$.

First, we claim $s_{r+3} > \binom{2r+4}{r+3}$. If instead $s_{r+3} \le \binom{2r+4}{r+3}$, then $s_k \le \binom{2r+4}{k}$ for every $k \in \{r+3, \dots, 2r+3\}$ (since $s_k > \binom{2r+4}{k}$ for some $k > r+3$ would propagate by monotonicity of $\partial$ to $s_{r+3} > \binom{2r+4}{r+3}$). By Fact 1, there would exist an antichain in $2^{[2r+4]}$ with $r$ sets on each level $\{r+3, \dots, 2r+3\}$. Taking complements in $[2r+4]$ yields an antichain in $2^{[2r+4]}$ with $r$ sets on each level $\{1, 2, \dots, r+1\}$. By Fact 1 again, this implies $a_1 \le \binom{2r+4}{1} = 2r + 4$, contradicting Lemma 2.

Thus $s_{r+3} > \binom{2r+4}{r+3}$, so $s_{r+2} = \partial_{r+2}(s_{r+3}) + r \ge \binom{2r+4}{r+2} + r = \binom{2r+4}{r+2} + a_{r+1}$. We prove by downward induction on $k = r+2, r+1, \dots, 2$ that $s_k \ge \binom{2r+4}{k} + a_{k-1}$. Assuming $s_{k+1} \ge \binom{2r+4}{k+1} + a_k$:
- If $a_k \ge \binom{2r+4}{k}$, then $s_{k+1} \ge \binom{2r+4}{k+1} + \binom{2r+4}{k} = \binom{2r+5}{k+1}$, so $s_k = \partial_k(s_{k+1}) + r \ge \binom{2r+5}{k} + r > \binom{2r+5}{k}$, contradicting $s_k \le \binom{2r+5}{k}$.
- Otherwise $a_k < \binom{2r+4}{k}$, so the $(k+1)$-cascade of $\binom{2r+4}{k+1} + a_k$ is $\binom{2r+4}{k+1}$ followed by the $k$-cascade of $a_k$. Hence
  $$s_k = \partial_k(s_{k+1}) + r \ge \partial_k\!\left(\binom{2r+4}{k+1} + a_k\right) + r = \binom{2r+4}{k} + \partial_{k-1}(a_k) + r = \binom{2r+4}{k} + a_{k-1}.$$

At $k = 2$, Lemma 2 gives
$$s_2 \ge \binom{2r+4}{2} + a_1 \ge \binom{2r+4}{2} + (2r + 5) = \binom{2r+5}{2} + 1 > \binom{2r+5}{2},$$
contradicting $s_2 \le \binom{2r+5}{2}$. $\square$

---

## 5. Upper Bound: Every $n \ge 2r + 6$ Is $r$-Good for All $r \ge 4$

For $r \ge 4$, define the shadow sequence $(b_j)_{j=2}^{r+2}$ by
$$b_{r+2} = r, \qquad b_j = \partial_j(b_{j+1}) + r \quad (j = r+1, r, \dots, 2).$$

**Lemma 3.** For every integer $r \ge 4$, $b_j \le \binom{r+5}{j}$ for all $j \in \{2, \dots, r+2\}$.

*Proof.* By monotonicity of $\partial$, it suffices to prove $b_2 \le \binom{r+5}{2}$. For $4 \le r \le 26$, exact evaluation of the recurrence verifies $b_2 \le \binom{r+5}{2}$ (verified in both `verify_776.py` and `lean/Erdos776/UpperBound.lean`). Now assume $r \ge 27$. The proof is purely combinatorial (no real-valued Lovász approximation) and consists of four steps:

1. **Dynamic-depth peel-off (`bSeq_peel`):**
   Define $a_i := r + 3 - 2i$ ($i \ge 0$) and $c(t) := 120 \cdot 2^{t - 5}$ ($t \ge 5$). For $t = 5$, five exact steps using the small-shadow identity $2\,\partial_{k-1}(m) = m(2k + 1 - m)$ (valid for $m \le k$) yield
   $$b_{r-3} \le \sum_{i=0}^{4} \binom{a_i}{r - 3 - i} + \max(0, r - 120).$$
   By induction on $t \ge 5$ with $4t \le r$: if $r > c(t)$, the next step applies $2\,\partial_{r+1-2t}(r - c(t)) = (r - c(t))(r + 5 - 4t + c(t))$ and compares with $2\binom{r+3-2t}{2} = r^2 + (5 - 4t)r + (2t - 3)(2t - 2)$. The $r^2$ and $(5 - 4t)r$ terms cancel identically, and since $c(t) \ge 8t$ implies $c(t)(c(t) + 5 - 4t) \ge 4\,c(t) = 2\,c(t+1)$, we obtain
   $$b_{r+2-t} \le \sum_{i=0}^{t-1} \binom{a_i}{r + 2 - t - i} + \max(0, r - c(t)).$$
   Let $t \ge 5$ be the least integer with $r \le c(t)$. Then $4t \le r$, $6t \le r + 5$, and $\max(0, r - c(t)) = 0$, so at $j = r + 2 - t$ the remainder vanishes identically:
   $$b_{r+2-t} \le \sum_{i=0}^{t-1} \binom{a_i}{r + 2 - t - i}, \qquad b_{r+1-t} \le \sum_{i=0}^{t-1} \binom{a_i}{r + 1 - t - i} + r.$$

2. **Explicit interior antichain (`explicit_antichain_inner`):**
   Set $m := r + 4 - 2t$. Since $r \ge 27$ and $6t \le r + 5$, we have $m \ge 18$, $r \le 2m - 5$, and $r \le \binom{\lfloor(m+1)/2\rfloor}{2}$. We construct an explicit antichain $\mathcal{G} \subseteq 2^{[m]}$ with at least $r$ sets on every level $k \in \{3, \dots, m - 3\}$:
   - Lower half ($3 \le k \le \lfloor m/2 \rfloor$, all containing $m$): for $k = 3$, take $\{m, 1, x\}$, $\{m, 2, x\}$ ($3 \le x \le m - 1$), and $\{m, 1, 2\}$ ($2m - 5 \ge r$ sets); for $4 \le k \le \lfloor m/2 \rfloor$, take $\{m, k - 1\} \cup T$ with $T \subseteq \{k, \dots, m - 1\}$ of size $k - 2$ ($\binom{m - k}{k - 2} \ge \binom{\lfloor(m+1)/2\rfloor}{2} \ge r$ sets).
   - Upper half ($\lfloor m/2 \rfloor < k \le m - 3$, none containing $m$): take complements inside $[m - 1]$ of the lower-half sets of size $m - k$.
   By Fact 1 (necessity), the shadow recurrence $w_{m-3} = r$, $w_k = \partial_k(w_{k+1}) + r$ satisfies $w_k \le \binom{m}{k}$ for all $3 \le k \le m - 3$.

3. **Collision-free propagation down to $j = t + 3$:**
   Notice $a_{t-1} = r + 5 - 2t = m + 1$, so $w_{j-t} \le \binom{m}{j-t} < \binom{a_{t-1}}{j-t}$ holds strictly for every $j \in \{t + 3, \dots, r + 1 - t\}$. Downward induction gives
   $$b_j \le \sum_{i=0}^{t-1} \binom{a_i}{j - i} + w_{j-t}, \qquad \text{and at } j = t + 3: \quad b_{t+3} \le \sum_{i=0}^{t-1} \binom{a_i}{t + 3 - i} + \binom{m}{3}.$$

4. **Uniform constant-tail descent down to $j = 2$:**
   Define $D_3 = 2, D_4 = 5, D_5 = 7, D_6 = 10, D_7 = 12, D_8 = 15$, and $D_j = 3j - 10$ for $j \ge 9$. Applying $\partial_{t+2}$ and Pascal's identity twice to $b_{t+3}$ yields
   $$b_{t+2} \le \sum_{i=0}^{t-2} \binom{a_i}{t + 2 - i} + \binom{r + 10 - 2(t+2)}{3} + (2t - 4),$$
   with $2t - 4 \le D_{t+2}$. For every $j \in \{4, \dots, t + 1\}$, Pascal's identity absorbs $+r$ into the cubic term and leaves $(2j - 8) + \partial_1(D_{j+1}) \le D_j$ (for $j \ge 9$, $D_{j+1} = 3j - 7 \le \binom{j-2}{2}$ gives $\partial_1(D_{j+1}) \le j - 2$; for $4 \le j \le 8$, direct check). At $j = 3$ we get $b_3 \le \binom{r+4}{3} + 2$, and one final step yields
   $$b_2 \le \binom{r+4}{2} + \partial_1(2) + r = \binom{r+4}{2} + 3 + r = \binom{r+5}{2} - 1 < \binom{r+5}{2}. \quad \square$$

**Proposition 2.** For every $r \ge 4$ and every $n \ge 2r + 6$, $n$ is $r$-good.

*Proof.* Set $r' := \lfloor (n - 6)/2 \rfloor \ge r$, so $n \in \{2r' + 6, 2r' + 7\}$. By Lemma 3 and Fact 1, there exists an antichain $\mathcal{A} \subseteq 2^{[r'+5]}$ with $r'$ sets on each level $\{2, 3, \dots, r'+2\}$. Adding the $r'$ singletons $\{r'+6\}, \dots, \{2r'+5\}$ gives an antichain $\mathcal{B} \subseteq 2^{[2r'+5]}$ with $r'$ sets on each level $\{1, 2, \dots, r'+2\}$.

- **Case 1: $n = 2r' + 6$.** Define
  $$\mathcal{F}_1 = \{[2r'+5] \setminus X : X \in \mathcal{B}\}, \qquad \mathcal{F}_2 = \{X \cup \{n\} : X \in \mathcal{B},\ |X| \le r'+1\}.$$
  Then $\mathcal{F}_1$ has $r'$ sets on each level $\{r'+3, \dots, 2r'+4\}$ (none containing $n$), and $\mathcal{F}_2$ has $r'$ sets on each level $\{2, \dots, r'+2\}$ (all containing $n$). No set in $\mathcal{F}_2$ can be a subset of a set in $\mathcal{F}_1$ (element $n$), and no set in $\mathcal{F}_1$ can be a subset of a set in $\mathcal{F}_2$ (strictly larger cardinality). Thus $\mathcal{F}_1 \cup \mathcal{F}_2 \subseteq 2^{[n]}$ is an antichain with $r' \ge r$ sets on all $n - 3$ levels $\{2, \dots, n - 2\}$.

- **Case 2: $n = 2r' + 7$.** View $\mathcal{B} \subseteq 2^{[2r'+5]} \subseteq 2^{[2r'+6]}$ and define
  $$\mathcal{F}_1 = \{[2r'+6] \setminus X : X \in \mathcal{B}\}, \qquad \mathcal{F}_2 = \{X \cup \{n\} : X \in \mathcal{B}\}.$$
  Then $\mathcal{F}_1$ has $r'$ sets on each level $\{r'+4, \dots, 2r'+5\}$ (none containing $n$), and $\mathcal{F}_2$ has $r'$ sets on each level $\{2, \dots, r'+3\}$ (all containing $n$). By the same argument, $\mathcal{F}_1 \cup \mathcal{F}_2 \subseteq 2^{[n]}$ is an antichain with $r' \ge r$ sets on all $n - 3$ levels $\{2, \dots, n - 2\}$. $\square$

---

## 6. Proof of Theorem 1

- **$r \ge 11$:** Immediate from Proposition 1 and Proposition 2: $n = 2r + 5$ is not $r$-good, and every $n \ge 2r + 6$ is $r$-good. Thus $n_0(r) = 2r + 5$.
- **$4 \le r \le 10$:** By Proposition 2, every $n \ge 2r + 6$ is $r$-good. Direct exact evaluation of Fact 1 (`verify_776.py`) confirms that $n = 2r + 5$ is $r$-good and $n = 2r + 4$ is not $r$-good (with Lemma 1 ruling out all other level choices). Thus $n_0(r) = 2r + 4$.
- **$r = 2, 3$:** Previously established by He and Tang (arXiv:2602.09803) and formally verified in `lean/Erdos776.lean` ($n_0(2) = 3$, $n_0(3) = 8$, using Lemma 1 for $r = 3, n = 8$). $\square$

---

## 7. Lean 4 Formalization

The entire proof of Theorem 1 is formally verified in Lean 4.20.0 + Mathlib v4.20.0 under `lean/` (`Erdos776.erdos_776`), with zero `sorry` and only the standard Lean axioms `[propext, Classical.choice, Quot.sound]`. Note that formalization caught and corrected an invalid application of Lovász's shadow theorem in an earlier draft of Lemma 3 (Lovász gives a lower bound on $\partial_{k-1}(m)$, not an upper bound), replacing it with the purely combinatorial proof in Section 5 above.
