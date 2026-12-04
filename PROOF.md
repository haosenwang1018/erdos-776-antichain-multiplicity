# Complete Proof of Erdős Problem #776

## 1. Statement

Let $r \ge 2$ be an integer. For $n \ge 4$, say that $n$ is **$r$-good** if there exists an antichain $\mathcal{F} \subseteq 2^{[n]}$ such that:
1. the set of occurring cardinalities $S(\mathcal{F}) = \{|A| : A \in \mathcal{F}\}$ has size $n - 3$, and
2. for every $k \in S(\mathcal{F})$, $|\{A \in \mathcal{F} : |A| = k\}| \ge r$.

Let $n_0(r)$ be the least integer such that every $n > n_0(r)$ is $r$-good.

**Theorem 1.**
$$n_0(r) = \begin{cases} 3 & \text{if } r = 2, \\ 8 & \text{if } r = 3, \\ 2r + 4 & \text{if } 4 \le r \le 10, \\ 2r + 5 & \text{if } r \ge 11. \end{cases}$$

---

## 2. Preliminaries: Kruskal–Katona, Daykin–Godfrey–Hilton, and Lovász

For integers $m \ge 0$ and $k \ge 1$, the **$k$-cascade representation** of $m$ is the unique expression
$$m = \binom{a_k}{k} + \binom{a_{k-1}}{k-1} + \dots + \binom{a_t}{t}$$
with $a_k > a_{k-1} > \dots > a_t \ge t \ge 1$ (empty sum for $m = 0$). The **Kruskal–Katona lower shadow operator** is
$$\partial_{k-1}(m) := \binom{a_k}{k-1} + \binom{a_{k-1}}{k-2} + \dots + \binom{a_t}{t-1},$$
with $\partial_{k-1}(0) = 0$. Note that $\partial_{k-1}(m)$ is monotonically non-decreasing in $m$.

**Fact 1 (Daykin–Godfrey–Hilton 1974 / Clements 1973).**
For any non-negative integers $f_0, f_1, \dots, f_n$, there exists an antichain $\mathcal{F} \subseteq 2^{[n]}$ with $|\mathcal{F} \cap \binom{[n]}{k}| = f_k$ for all $k$ if and only if the sequence defined by
$$s_n = f_n, \qquad s_k = \partial_k(s_{k+1}) + f_k \quad (k = n-1, n-2, \dots, 0)$$
satisfies $s_k \le \binom{n}{k}$ for every $0 \le k \le n$.

**Fact 2 (Lovász 1979).**
For any integer $k \ge 1$, real $y \ge k$, and integer $m$ with $0 \le m \le \binom{y}{k} := \frac{y(y-1)\cdots(y-k+1)}{k!}$, we have
$$\partial_{k-1}(m) \le \binom{y}{k-1}.$$

---

## 3. Level Reduction for $r \ge 4$

**Lemma 1.** For every $r \ge 4$ and $n \ge 4$, any antichain $\mathcal{F} \subseteq 2^{[n]}$ with $|S(\mathcal{F})| = n - 3$ and multiplicity $\ge r$ on each occurring level must satisfy $S(\mathcal{F}) = \{2, 3, \dots, n - 2\}$.

*Proof.* Since $\binom{n}{0} = \binom{n}{n} = 1 < r$, neither $0$ nor $n$ belongs to $S(\mathcal{F})$. Suppose $1 \in S(\mathcal{F})$. Then $\mathcal{F}$ contains $r$ singletons $\{x_1\}, \dots, \{x_r\}$. By the antichain property, no set $A \in \mathcal{F}$ with $|A| \ge 2$ can contain any $x_i$, so all sets of size $\ge 2$ in $\mathcal{F}$ are subsets of $[n] \setminus \{x_1, \dots, x_r\}$, a ground set of size $n - r$. Since this ground set has only one subset of size $n - r$ (and $1 < r$), every $k \in S(\mathcal{F}) \setminus \{1\}$ satisfies $2 \le k \le n - r - 1$. Hence
$$|S(\mathcal{F})| \le 1 + (n - r - 2) = n - r - 1 \le n - 5 < n - 3,$$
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

*Proof.* Note that $b_2 \le \binom{r+5}{2}$ implies $b_j \le \binom{r+5}{j}$ for all $j \in \{2, \dots, r+2\}$ by monotonicity of $\partial$. For $4 \le r \le 21$, exact evaluation verifies $b_2 \le \binom{r+5}{2}$ (`verify_776.py`). Now assume $r \ge 22$.

We peel off four exact binomial terms in the first four steps:
- $b_{r+2} = r = \sum_{i=3}^{r+2} \binom{i}{i}$.
- $b_{r+1} = \sum_{i=3}^{r+2} i + r = \binom{r+3}{2} - 3 + r = \binom{r+3}{r+1} + (r - 3)$, where $r - 3 = \sum_{i=4}^{r} \binom{i}{i}$.
- $b_r = \binom{r+3}{r} + \sum_{i=4}^{r} i + r = \binom{r+3}{r} + \binom{r+1}{r-1} + (r - 6)$, where $r - 6 = \sum_{i=5}^{r-2} \binom{i}{i}$.
- $b_{r-1} = \binom{r+3}{r-1} + \binom{r+1}{r-2} + \sum_{i=5}^{r-2} i + r = \binom{r+3}{r-1} + \binom{r+1}{r-2} + \binom{r-1}{r-3} + (r - 10)$, where $r - 10 = \sum_{i=7}^{r-4} \binom{i}{i}$.
- $b_{r-2} = \binom{r+3}{r-2} + \binom{r+1}{r-3} + \binom{r-1}{r-4} + \sum_{i=7}^{r-4} i + r = \binom{r+3}{r-2} + \binom{r+1}{r-3} + \binom{r-1}{r-4} + \binom{r-3}{r-5} + (r - 21)$.

Define the auxiliary sequence $(f_j)_{j=7}^{r-2}$ by $f_{r-2} = r - 21$ and $f_j = \partial_{j-4}(f_{j+1}) + r$ for $j = r-3, \dots, 7$. We bound $f_j$ via Fact 2 (Lovász). Set $k = j - 4$, so $k$ runs from $r - 6$ down to $3$. Define real numbers $y_{r-6} < y_{r-7} < \dots < y_3$ by:
- $y_{r-6} = r - 5$ (note $f_{r-2} = r - 21 < r - 5 = \binom{y_{r-6}}{r-6}$);
- for $k = r - 7, \dots, 3$, define $y_k > y_{k+1}$ uniquely by $\binom{y_k}{k} = \binom{y_{k+1}}{k} + r$.

By induction and Fact 2, $f_{k+4} = \partial_k(f_{k+5}) + r \le \binom{y_{k+1}}{k} + r = \binom{y_k}{k}$ for all $k \in \{3, \dots, r-6\}$. For $y \ge r - 5 \ge k + 1$, the function $g_k(y) = \binom{y}{k}$ is strictly convex with derivative
$$g_k'(y) = \binom{y}{k} \sum_{i=0}^{k-1} \frac{1}{y - i} \ge \frac{k}{y}\binom{y}{k} = \binom{y-1}{k-1} \ge \binom{r-6}{k-1}.$$
Hence $r = g_k(y_k) - g_k(y_{k+1}) \ge (y_k - y_{k+1})\binom{r-6}{k-1}$, so $y_k - y_{k+1} \le r / \binom{r-6}{k-1}$. Summing over $k = 3, \dots, r-7$ (two endpoints equal $\binom{r-6}{2}$ and the remaining $r - 11$ interior terms are at least $\binom{r-6}{3}$), for every $r \ge 22$:
$$y_3 - y_{r-6} \le \frac{2r}{\binom{r-6}{2}} + \frac{(r-11)r}{\binom{r-6}{3}} < \frac{4r}{(r-6)(r-7)} + \frac{6r}{(r-6)(r-8)} \le \frac{88}{240} + \frac{132}{224} = \frac{803}{840} < 1,$$
because both terms are strictly decreasing for $r \ge 22$. Thus $y_k < (r - 5) + 1 = r - 4$ for all $k \in \{3, \dots, r-6\}$, which gives
$$f_j \le \binom{r-4}{j-4} < \binom{r-3}{j-4} \qquad \text{for all } j \in \{7, \dots, r-2\}.$$

By Pascal's identity, $f_j < \binom{r-3}{j-4}$ implies successively $\binom{r-3}{j-3} + f_j < \binom{r-1}{j-3}$, $\binom{r-1}{j-2} + \binom{r-3}{j-3} + f_j < \binom{r+1}{j-2}$, and $\binom{r+1}{j-1} + \binom{r-1}{j-2} + \binom{r-3}{j-3} + f_j < \binom{r+3}{j-1}$. Therefore the four peeled terms never collide with $f_j$, so by downward induction
$$b_j = \binom{r+3}{j} + \binom{r+1}{j-1} + \binom{r-1}{j-2} + \binom{r-3}{j-3} + f_j \qquad (j = r-2, \dots, 7).$$
In particular, at $j = 7$ we have the valid $7$-cascade upper bound
$$b_7 \le \binom{r+3}{7} + \binom{r+1}{6} + \binom{r-1}{5} + \binom{r-3}{4} + \binom{r-4}{3}.$$
Applying $b_{j-1} = \partial_{j-1}(b_j) + r$ five times using Pascal's identity:
- $b_6 \le \binom{r+3}{6} + \binom{r+1}{5} + \binom{r-1}{4} + \binom{r-3}{3} + \binom{r-4}{2} + r = \binom{r+3}{6} + \binom{r+1}{5} + \binom{r-1}{4} + \binom{r-2}{3} + \binom{3}{2} + \binom{1}{1}$.
- $b_5 \le \binom{r+3}{5} + \binom{r+1}{4} + \binom{r-1}{3} + \binom{r-2}{2} + 4 + r = \binom{r+3}{5} + \binom{r+1}{4} + \binom{r}{3} + \binom{4}{2}$.
- $b_4 \le \binom{r+3}{4} + \binom{r+1}{3} + \binom{r}{2} + 4 + r = \binom{r+3}{4} + \binom{r+2}{3} + \binom{3}{2} + \binom{1}{1}$.
- $b_3 \le \binom{r+3}{3} + \binom{r+2}{2} + 4 + r = \binom{r+4}{3} + \binom{2}{2} + \binom{1}{1}$.
- $b_2 \le \binom{r+4}{2} + 3 + r = \binom{r+5}{2} - 1 < \binom{r+5}{2}$. $\square$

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
- **$r = 2, 3$:** Previously established by He and Tang (arXiv:2602.09803) and independently re-verified by `verify_776.py` ($n_0(2) = 3$, $n_0(3) = 8$, checking all $\binom{n-1}{2}$ pairs of omitted levels). $\square$
