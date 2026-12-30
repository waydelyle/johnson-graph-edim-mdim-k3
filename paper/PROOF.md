# Edge and Mixed Metric Dimension of Johnson Graphs on Triples

**Author:** Wayde Lyle, Independent (Isle of Man), ORCID `0009-0002-3379-4540`

## 1. Main Theorem

**Theorem 1.** *For every integer $n \ge 7$,*

$$\operatorname{edim}(J(n, 3)) = \operatorname{mdim}(J(n, 3)) = \left\lfloor \frac{n(n-1)}{4} \right\rfloor = \left\lfloor \frac{\binom{n}{2}}{2} \right\rfloor,$$

*and for $n = 6$,*

$$\operatorname{edim}(J(6, 3)) = \operatorname{mdim}(J(6, 3)) = 8.$$

Here $\operatorname{edim}(G)$ and $\operatorname{mdim}(G)$ denote the edge metric dimension and mixed metric dimension of $G$, respectively, following Kelenc, Tratnik, and Yero [1] and Kelenc, Kuziak, Taranenko, and Yero [2].

**Context and relation to prior work.**
- Exact numerical values for $n = 6, 7, 8, 9$ ($8, 10, 14, 18$) were previously computed via integer linear programming (Gurobi) in Table 1 of Kratica, Čangalović, Kovačević-Vujčić, and Milivojević Danas [3] (*Acta Mathematica Universitatis Comenianae* 95(3), 2026, pp. 151-161; `arXiv:2407.07851`). New exact numerical values in this paper begin at $n = 10$ ($22$), while the analytic parity proof excluding $7$ at $n = 6$ and the general closed-form theorem for all $n \ge 7$ are new.
- Hypothesis 1 of Kratica et al. [3] states only the equality $\operatorname{edim}(J(n, k)) = \operatorname{mdim}(J(n, k))$ for $k \ge 3$ and $n \ge 2k$, without giving a closed-form expression. Theorem 1 resolves Hypothesis 1 **for $k = 3$** across the entire range $n \ge 2k$ ($n \ge 6$), and additionally establishes the explicit formula $\lfloor n(n-1)/4 \rfloor$ (matching OEIS `A011848`) for all $n \ge 7$. Hypothesis 1 for $k \ge 4$ remains open.
- The condition $n \ge 2k$ is necessary: for $k = 3$ and $n = 4$, $J(4, 3) \cong K_4$ satisfies $\operatorname{edim}(J(4, 3)) = 3 \ne 4 = \operatorname{mdim}(J(4, 3))$ (while $J(5, 3)$ satisfies $\operatorname{edim}(J(5, 3)) = \operatorname{mdim}(J(5, 3)) = 8$).
- The proof is constructive from finite verified certificates and uses no solver-completeness or symmetry assumptions for any lower bound.

---

## 2. Distances, Pair-Support Reduction, and Lower Bound

The vertex set of $J(n, 3)$ consists of all $3$-subsets of $\{0, 1, \dots, n-1\}$, with two vertices adjacent when their intersection has size $2$. Shortest-path distance between vertices $A, B$ is $d(A, B) = 3 - |A \cap B|$, since each edge exchanges one element. The distance from a vertex landmark $S$ to an undirected edge $e = \{u, v\}$ is $d(S, e) = \min(d(S, u), d(S, v))$ [1]. A mixed resolving set distinguishes all vertices and all edges simultaneously in a single combined list (no vertex-vertex, edge-edge, or vertex-edge collisions) [2].

Each undirected edge $e$ of $J(n, 3)$ has a unique representation $(U, P)$ where $U = u \cup v$ has size $4$, $P = \{a, b\} = U \setminus (u \cap v) \subset U$ is the omitted pair, and the endpoints are $U \setminus \{a\}$ and $U \setminus \{b\}$. For any landmark triple $S$,

$$3 - d(S, (U, P)) = \max(|S \cap (U \setminus \{a\})|, |S \cap (U \setminus \{b\})|) = |S \cap U| - \mathbf{1}[P \subseteq S].$$

Indeed, the better endpoint loses $1$ element of intersection with $S$ if and only if both omitted points $a, b$ belong to $S$. For a vertex $V$ ($|V| = 3$), $3 - d(S, V) = |S \cap V|$ (same formula with no indicator term).

**Lemma 2 (Distinct pair supports).** *Let $F$ be an edge resolving set of $J(n, 3)$ ($n \ge 4$). For each unordered pair $P \in \binom{[n]}{2}$, define its support $C(P) = \{S \in F : P \subseteq S\}$. Then all $M = \binom{n}{2}$ pair supports $C(P)$ are pairwise distinct.*

*Proof.* Let $P, Q \in \binom{[n]}{2}$ be two distinct unordered pairs, whether intersecting ($|P \cup Q| = 3$) or disjoint ($|P \cup Q| = 4$). Since $n \ge 4$, there exists a $4$-subset $U \subseteq [n]$ containing $P \cup Q$. The two distinct edges $(U, P)$ and $(U, Q)$ share the same union $U$, so for every landmark $S \in F$,

$$d(S, (U, P)) = d(S, (U, Q)) \iff \mathbf{1}[P \subseteq S] = \mathbf{1}[Q \subseteq S].$$

Hence $(U, P)$ and $(U, Q)$ have identical distance vectors to $F$ if and only if $C(P) = C(Q)$. Because $F$ resolves all edges, $C(P) \ne C(Q)$. $\square$

Lemma 2 extends Lemma 2.2 of Kratica et al. [3] from intersecting pairs ($|P \cup Q| = 3$) to all distinct pairs, including disjoint pairs ($|P \cup Q| = 4$).

**Corollary 3 (Analytic lower bound via Crowston et al., Proposition 3).** *For every $n \ge 4$,*

$$\operatorname{mdim}(J(n, 3)) \ge \operatorname{edim}(J(n, 3)) \ge \left\lceil \frac{\binom{n}{2} - 1}{2} \right\rceil = \left\lfloor \frac{n(n-1)}{4} \right\rfloor.$$

*Proof.* Let $F$ be an edge resolving set of size $b$ (discarding any duplicate landmarks cannot increase $|F|$). By Lemma 2, the $M = \binom{n}{2}$ unordered pairs in $[n]$ are separated by the family of tests $\{ \binom{S}{2} : S \in F \}$, where each test has size $r = \binom{3}{2} = 3$. Equivalently, this is a Test-$3$-Cover on $N = M$ items (and a weakly separating system of triangles for $E(K_n)$ allowing at most one uncovered edge). By **Proposition 3 of Crowston, Gutin, Jones, Muciaccia, and Yeo [4]** (*Algorithmica* 2014, DOI `10.1007/s00453-014-9948-7`, `arXiv:1209.6528`), any test cover on $N$ items with tests of size at most $r$ requires at least $\lceil 2(N - 1)/(r + 1) \rceil$ tests.

For completeness, the counting proof of [4, Proposition 3] specializes here as follows: distinctness of supports allows at most $1$ empty support ($m_0 \le 1$) and at most $1$ singleton support per landmark ($m_1 \le b$). Counting pair-landmark incidences gives

$$3b = \sum_{P} |C(P)| \ge m_1 + 2(M - m_0 - m_1) = 2M - 2m_0 - m_1 \ge 2(M - 1) - b,$$

so $4b \ge 2(M - 1)$ and $b \ge \lceil (M - 1)/2 \rceil = \lfloor M/2 \rfloor = \lfloor n(n-1)/4 \rfloor$. Since every mixed resolving set is an edge resolving set, $\operatorname{mdim}(J(n, 3)) \ge \operatorname{edim}(J(n, 3))$. $\square$

**Remark 4 (General-$k$ lower bound).** For every $k \ge 3$ and $n \ge k + 1$, every edge of $J(n, k)$ has a unique representation $(U, P)$ with $|U| = k + 1$ and omitted pair $P \subset U$, and $k - d(S, (U, P)) = |S \cap U| - \mathbf{1}[P \subseteq S]$. Because $k + 1 \ge 4$, any two distinct pairs $P, Q$ (even disjoint ones) fit in a common $(k + 1)$-set $U$, so Lemma 2 holds verbatim for all $k \ge 3$. Applying Proposition 3 of Crowston et al. [4] with $N = \binom{n}{2}$ items and test size $r = \binom{k}{2}$ immediately yields

$$\operatorname{edim}(J(n, k)) \ge \left\lceil \frac{2\left(\binom{n}{2} - 1\right)}{\binom{k}{2} + 1} \right\rceil \qquad (k \ge 3,\ n \ge k + 1).$$

For $k \ge 4$, this bound is not always tight: it gives $8$ at $J(8, 4)$ and $10$ at $J(9, 4)$, whereas Kratica et al. Table 1 [3] gives exact values $9$ and $11$. At $J(11, 5)$, however, it gives $\lceil 2(55 - 1)/(10 + 1) \rceil = \lceil 108/11 \rceil = 10$, matching Observation 2 of [3] analytically without requiring an ILP lower bound. The matching recursive construction below is specific to $k = 3$, and Hypothesis 1 for $k \ge 4$ remains open.

---

## 3. Exceptional Order $n = 6$

For $n = 6$, $M = \binom{6}{2} = 15$, so Corollary 3 gives $b \ge 7$.

**Proposition 5.** *$\operatorname{edim}(J(6, 3)) = \operatorname{mdim}(J(6, 3)) = 8$.*

*Proof.* Suppose for contradiction that an edge resolving set $F$ of size $b = 7$ exists for $J(6, 3)$. Then $3b = 21 = 2(15 - 1) - 7$ forces equality throughout the incidence inequality in Corollary 3: exactly $1$ pair is absent ($m_0 = 1$), $7$ pairs occur once ($m_1 = 7$), $7$ pairs occur twice ($m_2 = 7$), no pair occurs three or more times, and every triple in $F$ contains exactly $1$ single-occurrence pair and $2$ double-occurrence pairs.

Fix a point $x \in \{0, 1, 2, 3, 4, 5\}$ and let $p(x)$ and $d(x)$ count the single-occurrence and double-occurrence pairs incident to $x$, respectively. Each triple through $x$ contains $2$ pairs incident to $x$: either $1$ single and $1$ double (let there be $a$ such triples) or $0$ single and $2$ double (let there be $c$ such triples). Counting incidences of single and double pairs at $x$ yields

$$p(x) = a, \qquad 2d(x) = a + 2c = p(x) + 2c.$$

Hence $p(x)$ is even and $p(x) \le 2d(x)$. Because $x$ has only $5$ neighbors in $K_6$, we have $p(x) + d(x) \le 5$. If $p(x) \ge 4$, then $d(x) \le 1$, contradicting $p(x) \le 2d(x) \le 2$. Therefore $p(x) \le 2$ for every point $x$, giving

$$14 = 2 m_1 = \sum_{x=0}^{5} p(x) \le 6 \cdot 2 = 12,$$

a contradiction. Thus $\operatorname{edim}(J(6, 3)) \ge 8$. The explicit 8-triple mixed resolving set in `witnesses/J6.txt` resolves all $20$ vertices and $90$ edges simultaneously ($110/110$ distinct signatures), proving $\operatorname{edim}(J(6, 3)) = \operatorname{mdim}(J(6, 3)) = 8$. $\square$

As an independent computational cross-check, `verification/verify_all.py` exhaustively inspects all $\binom{20}{7} = 77,520$ seven-subsets of $V(J(6, 3))$ and confirms that zero of them produce $15$ distinct pair supports.

---

## 4. Comparison with the Corollary 2.4 Hitting-Set Relaxation at $J(10, 3)$

Corollaries 2.3 and 2.4 of Kratica et al. [3] enforce $C(xz) \ne C(yz)$ for all distinct $x, y, z$, capturing only intersecting pairs. Under that relaxation, absent pairs must form a matching ($m_0 \le \lfloor n/2 \rfloor$), while two single-occurrence pairs sharing a landmark triple necessarily intersect and therefore remain forbidden ($m_1 \le b$). The incidence inequality becomes

$$4b \ge 2\left(\binom{n}{2} - \left\lfloor \frac{n}{2} \right\rfloor\right).$$

Table 1 of [3] stops at $n = 9$ for $k = 3$ and already exhibits a gap of $2$ between the exact dimension and this hitting-set relaxation at $n = 8$ ($14$ vs. $12$) and $n = 9$ ($18$ vs. $16$).

At $n = 10$, $M = 45$ and $\lfloor n/2 \rfloor = 5$, so the relaxation yields $b \ge 20$. The 20 triples $\{x, x+d, x+2d\} \pmod{10}$ for $d \in \{1, 3\}$ and $x \in \mathbb{Z}/10\mathbb{Z}$ (archived in `witnesses/relaxation10.txt`) attain this bound: differences $1$ and $3$ appear twice, $2$ and $4$ appear once, and difference $5$ never appears (leaving the $5$ disjoint absent pairs $\{x, x+5\}$). All $360$ intersecting-pair constraints of Corollary 2.4 hold, yet any two absent pairs, such as $\{0, 5\}$ and $\{1, 6\}$, produce colliding opposite edges on their union $\{0, 1, 5, 6\}$ ($10$ colliding edge pairs in total; $1,250/1,260$ distinct edge signatures). Enforcing Lemma 2 raises the lower bound from $20$ to $22$, attained by `witnesses/J10.txt` ($1,380/1,380$ mutually distinct vertex and edge signatures). Note that $20$ is our evaluation of the Corollary 2.4 relaxation at $J(10, 3)$, not a previously tabulated numerical record in [3].

---

## 5. Admissible Families and Mixed Sufficiency for $n \ge 15$

**Definition 6 (Admissible family).** Call a set $F$ of triples on $v$ points *admissible* if:
1. exactly $\binom{v}{2} \bmod 2$ unordered pairs are absent from $F$,
2. every other unordered pair occurs in either $1$ or $2$ triples of $F$, and
3. every triple in $F$ contains exactly $1$ pair occurring once (and hence $2$ pairs occurring twice).

If $F$ is admissible on $v$ points with $|F| = b$, then counting single-pair incidences yields $m_1 = b$, and counting total pair incidences yields $3b = m_1 + 2m_2$, hence $m_2 = b$. Therefore $2b = m_1 + m_2 = \binom{v}{2} - (\binom{v}{2} \bmod 2)$, giving $b = \lfloor \binom{v}{2}/2 \rfloor = \lfloor v(v-1)/4 \rfloor$. Moreover, all pair supports are automatically pairwise distinct: there is at most one empty support; every triple owns a unique singleton support; and two distinct pairs cannot share the same $2$-element support $\{S_1, S_2\}$, since $|P \cup Q| \ge 3$ would force $S_1 = P \cup Q = S_2$. Note that for even $\binom{v}{2}$, checking distinct supports and maximum multiplicity $2$ alone is not sufficient to guarantee admissibility (it could allow $m_0 = 1$ with $m_2 > b$); one must verify $m_1 = m_2 = b$.

**Lemma 7 (Mixed resolution for $n \ge 15$).** *Every admissible family $F$ on $n \ge 15$ points is a mixed resolving set of $J(n, 3)$.*

*Proof.* First bound the degree $r(x)$ (number of triples in $F$ containing $x$) of any point $x \in [n]$. Because at most $1$ pair overall is absent, $x$ lies in at least $n - 2$ covered pairs. At most $r(x)$ of those pairs are single-occurrence pairs (at most one per triple through $x$). Counting pair incidences at $x$ gives

$$2r(x) = p(x) + 2d(x) \ge 2(n - 2) - p(x) \ge 2(n - 2) - r(x),$$

so $3r(x) \ge 2(n - 2)$. For $n \ge 15$, $3r(x) \ge 26$, hence $r(x) \ge 9$ for every $x \in [n]$.

Now let $\alpha, \beta \in V(J(n, 3)) \cup E(J(n, 3))$ be two distinct items, with underlying point sets $U$ and $V$ (each of size $3$ for a vertex or $4$ for an edge), and define the score $\sigma(S, \alpha) = 3 - d(S, \alpha) = |S \cap U| - \mathbf{1}[\alpha \text{ is edge } (U, P_\alpha) \text{ and } P_\alpha \subseteq S]$.

- **Case 1: $U = V$.** Since vertices have size $3$ and edges have size $4$, $\alpha$ and $\beta$ must be two distinct edges $(U, P_\alpha)$ and $(U, P_\beta)$ with $P_\alpha \ne P_\beta$. Distinctness of pair supports yields $S \in F$ distinguishing them.
- **Case 2: $U \ne V$ and $U \cap V \ne \emptyset$.** Swap $\alpha$ and $\beta$ if necessary so that $U \setminus V \ne \emptyset$ (note this covers containment $V \subsetneq U$, such as a vertex contained in an edge, by placing the larger set first so $V \setminus U = \emptyset$). Pick $x \in U \setminus V$. Since $U \cap V \ne \emptyset$ and $|V| \le 4$, we have $|V \setminus U| \le 3$. For each $y \in V \setminus U$, at most $2$ triples contain $\{x, y\}$, so at most $2 \cdot 3 = 6$ triples through $x$ meet $V \setminus U$. If $\alpha$ is an edge $(U, P_\alpha)$, at most $2$ triples contain $P_\alpha$. Since $r(x) \ge 9 > 6 + 2 = 8$, there exists a triple $S \in F$ through $x$ disjoint from $V \setminus U$ and not containing $P_\alpha$ (if $\alpha$ is an edge). For this $S$, $S \cap V \subseteq S \cap (U \cap V)$ while $x \in (S \cap U) \setminus V$, so $|S \cap U| \ge |S \cap V| + 1$. Thus
  $$\sigma(S, \alpha) = |S \cap U| \ge |S \cap V| + 1 > |S \cap V| - \mathbf{1}[\beta \text{ is edge and } P_\beta \subseteq S] = \sigma(S, \beta).$$
- **Case 3: $U \cap V = \emptyset$.** Pick $x \in U$. Since $|V| \le 4$, at most $2 \cdot 4 = 8$ triples through $x$ meet $V$. Since $r(x) \ge 9 > 8$, there exists a triple $S \in F$ through $x$ completely disjoint from $V$. Then $\sigma(S, \beta) = 0$. Meanwhile $x \in S \cap U$ gives $|S \cap U| \ge 1$; if $\alpha$ is an edge and $P_\alpha \subseteq S$, then $P_\alpha \subseteq S \cap U$ implies $|S \cap U| \ge 2$, so $\sigma(S, \alpha) \ge 2 - 1 = 1 > 0$.

In all cases $\alpha$ and $\beta$ receive distinct distance vectors, so $F$ is a mixed resolving set. $\square$

For $7 \le n \le 14$, direct exact BFS verification of `witnesses/J7.txt` through `witnesses/J14.txt` replaces Lemma 7.

---

## 6. Wilson-Type Recursive Construction for All $n \ge 7$

Our construction uses Wilson's fundamental construction for pairwise balanced designs (PBD) and truncated transversal designs $\operatorname{TD}(5, m)$ [5, 6, 7].

### 6.1 Small Explicit Admissible Families

Admissible families exist directly for orders $v \in \{0, 1, 2, 4, 5\}$:
- $v \in \{0, 1, 2\}$: the empty family $F = \emptyset$ ($b = 0$).
- $v = 4$: the $3$ triples through a fixed point, $\{\{0, 1, 2\}, \{0, 1, 3\}, \{0, 2, 3\}\}$ ($b = 3$, pairs through $0$ appear twice, remaining $3$ pairs appear once).
- $v = 5$: the $5$ cyclic translates $\{i, i+1, i+2\} \pmod 5$ ($b = 5$, difference $1$ appears twice, difference $2$ appears once).

Note that $v = 3$ and $v = 6$ admit no admissible family (for $v = 3$, $b = 1$ gives $3$ single pairs in $1$ triple; for $v = 6$, Proposition 5 excludes $b = 7$). For $v \in \{7, 8, \dots, 14\}$ and the $15$ residual orders listed in Section 6.3, explicit admissible families are archived in `witnesses/Jv.txt`.

### 6.2 Transversal Design $\operatorname{TD}(5, m)$ and PBD Filling

**Lemma 8 (Existence of $\operatorname{TD}(5, m)$).** *For every integer $m \ge 4$ with $3 \nmid m$ and $m \not\equiv 2 \pmod 4$, there exists a transversal design $\operatorname{TD}(5, m)$: a collection of $m^2$ blocks of size $5$ across $5$ groups of size $m$ such that every pair of points from distinct groups occurs in exactly one block.*

*Proof.* Write $m = 2^a m_{\text{odd}}$ where $\gcd(m_{\text{odd}}, 6) = 1$ and either $a = 0$ or $a \ge 2$.
- On the odd factor $m_{\text{odd}}$ (trivial singleton if $m_{\text{odd}} = 1$), take the $m_{\text{odd}}^2$ rows
  $$(x,\ y,\ x + y,\ x + 2y,\ x + 3y) \pmod{m_{\text{odd}}} \qquad (x, y \in \mathbb{Z}/m_{\text{odd}}\mathbb{Z}).$$
  Every $2 \times 2$ minor of the coefficient matrix $\bigl(\begin{smallmatrix} 1 & 0 & 1 & 1 & 1 \\ 0 & 1 & 1 & 2 & 3 \end{smallmatrix}\bigr)$ lies in $\{-1, 1, 2, 3\}$, all units modulo $m_{\text{odd}}$, so any two coordinates uniquely determine $(x, y)$.
- If $a \ge 2$, write $2^a$ as a product of factors $4$ and $8$. Over $\mathbb{F}_2$, the polynomials $X^2 + X + 1$ and $X^3 + X + 1$ have no binary roots and are irreducible, defining $\mathbb{F}_4$ and $\mathbb{F}_8$. Using the four distinct field coefficients $c \in \{0, 1, X, X+1\}$, the rows $(x, y, x+y, x+Xy, x+(X+1)y)$ have all $2 \times 2$ determinants nonzero, yielding $\operatorname{TD}(5, 4)$ and $\operatorname{TD}(5, 8)$.
- Taking the coordinatewise direct product of these transversal designs produces $\operatorname{TD}(5, m)$ (MacNeish's product construction [7]). $\square$

**Lemma 9 (Inductive step).** *Suppose $n \ge 15$ admits integers $m \ge 4$, $z \in \{0, 1\}$, and $t = n - 4m$ such that:*
$$3 \nmid m, \qquad m + z \equiv 0, 1 \pmod 4, \qquad 0 \le t - z \le m, \qquad t \notin \{3, 6\}.$$
*If admissible families exist for orders $m + z$ and $t$, then an admissible family exists for order $n$.*

*Proof.* Notice $m + z \equiv 0, 1 \pmod 4$ with $z \in \{0, 1\}$ implies $m \not\equiv 2 \pmod 4$, so Lemma 8 provides a $\operatorname{TD}(5, m)$. Partition $n - z$ points into four groups $G_0, G_1, G_2, G_3$ of size $m$ and one truncated fifth group $G_4$ of size $u = t - z \in [0, m]$; if $z = 1$, adjoin a single extra point $\infty$.

Truncate the fifth group of $\operatorname{TD}(5, m)$ to its first $u$ points, producing $um$ blocks of size $5$ and $m(m - u)$ blocks of size $4$. Now form a family $F$ on all $n$ points as the disjoint union of:
1. a local admissible family on each truncated transversal block (of size $4$ or $5$, using Section 6.1),
2. a local admissible family on $G_i \cup (\{\infty\} \text{ if } z = 1)$ (of size $m + z$) for each $i \in \{0, 1, 2, 3\}$, and
3. a local admissible family on $G_4 \cup (\{\infty\} \text{ if } z = 1)$ (of size $t$).

Every unordered pair of points in $[n]$ belongs to **exactly one** of these blocks (pairs across distinct $G_i, G_j$ lie in a unique transversal block; pairs within $G_i$ or involving $\infty$ lie in a unique internal group block, because $\infty$ is outside all transversal blocks).

Because $\binom{4}{2} = 6$, $\binom{5}{2} = 10$, and $\binom{m+z}{2}$ (for $m + z \equiv 0, 1 \pmod 4$) are all even, the local admissible families on every transversal block and on the first four internal groups have **zero** absent pairs. Only the fifth internal filling of size $t$ may leave an absent pair, and since $t = n - 4m \equiv n \pmod 4$, we have $\binom{t}{2} \equiv \binom{n}{2} \pmod 2$. Hence the combined family $F$ has exactly $\binom{n}{2} \bmod 2$ absent pairs, every other pair occurs once or twice, and each triple retains its unique single-occurrence pair. Thus $F$ is admissible on $n$ points. Since $m \ge 4$, both $m + z < n$ and $t = n - 4m < n$, and neither equals $3$ or $6$. $\square$

### 6.3 Finite Coverage ($15 \le n < 195$) and Infinite Tail ($n \ge 195$)

Checking all valid tuples $(m, z, u)$ with $4 \le m \le 48$, $3 \nmid m$, $z \in \{0, 1\}$, $m + z \equiv 0, 1 \pmod 4$, $0 \le u \le m$, and $u + z \notin \{3, 6\}$ shows that the **only** orders in $[15, 194]$ not expressible as $4m + u + z$ are the $15$ residual orders:

$$15,\ 19,\ 23,\ 26,\ 27,\ 28,\ 31,\ 38,\ 42,\ 43,\ 44,\ 47,\ 50,\ 58,\ 67.$$

Each of these $15$ residual orders has a serialized, independently verified admissible witness in `witnesses/Jn.txt` (in fact `witnesses/` also archives direct witnesses for all $6 \le n \le 31$).

**Lemma 10 (Infinite tail).** *Every integer $n \ge 195$ satisfies the hypotheses of Lemma 9.*

*Proof.* For $n \ge 195$, the closed interval $[n/5, (n - 7)/4]$ has length

$$\frac{n - 7}{4} - \frac{n}{5} = \frac{n - 35}{20} \ge \frac{160}{20} = 8.$$

Every closed interval of length at least $8$ contains two consecutive multiples of $4$, say $4q$ and $4(q + 1)$. Since $\gcd(4, 3) = 1$, at least one of these two multiples is not divisible by $3$. Choose it as $m$ and set $z = 0$. Then $m \ge n/5 \ge 39 \ge 4$, $m \equiv 0 \pmod 4$, $3 \nmid m$, and $t = n - 4m$ satisfies $7 \le t \le m$ (so in particular $t \notin \{3, 6\}$). $\square$

### 6.4 Completion of Proof of Theorem 1

By strong induction using Section 6.1, the verified base witnesses `J7.txt` through `J14.txt`, the $15$ residual witnesses, Lemma 9, and Lemma 10, an admissible family of size $\lfloor n(n-1)/4 \rfloor$ exists for every integer $n \ge 7$. For $n \ge 15$, Lemma 7 shows every admissible family is a mixed resolving set of $J(n, 3)$. For $7 \le n \le 14$, direct exact BFS verification confirms that `J7.txt` through `J14.txt` are mixed resolving sets of size $\lfloor n(n-1)/4 \rfloor$. Combined with Corollary 3, this establishes $\operatorname{edim}(J(n, 3)) = \operatorname{mdim}(J(n, 3)) = \lfloor n(n-1)/4 \rfloor$ for all $n \ge 7$. Together with Proposition 5 for $n = 6$, this proves Theorem 1. $\square$

---

## References

1. A. Kelenc, N. Tratnik, and I. G. Yero, *Uniquely identifying the edges of a graph: the edge metric dimension*, Discrete Applied Mathematics 251 (2018), 204-220 (`arXiv:1602.00291`).
2. A. Kelenc, D. Kuziak, A. Taranenko, and I. G. Yero, *Mixed metric dimension of graphs*, Applied Mathematics and Computation 314 (2017), 429-438 (`arXiv:1611.04292`).
3. J. Kratica, M. Čangalović, V. Kovačević-Vujčić, and J. Milivojević Danas, *Edge and mixed metric dimension of Johnson graphs*, Acta Mathematica Universitatis Comenianae 95(3) (2026), 151-161 ([AMUC](https://www.iam.fmph.uniba.sk/amuc/ojs/index.php/amuc/article/view/2321); `arXiv:2407.07851`).
4. R. Crowston, G. Gutin, M. Jones, G. Muciaccia, and A. Yeo, *Parameterizations of Test Cover with Bounded Test Sizes*, Algorithmica 74 (2016) [online 2014], 367-383 (DOI `10.1007/s00453-014-9948-7`; `arXiv:1209.6528`).
5. R. M. Wilson, *An existence theory for pairwise balanced designs, I: Composition theorems and morphism*, Journal of Combinatorial Theory, Series A 13 (1972), 220-245.
6. H. Hanani, *Balanced incomplete block designs and related designs*, Discrete Mathematics 11 (1975), 255-369.
7. C. J. Colbourn and J. H. Dinitz (eds.), *Handbook of Combinatorial Designs*, 2nd ed., Chapman & Hall/CRC, 2007.
