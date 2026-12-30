# Prior Art and Convention Audit

*Checked 30 December 2026 UTC.*

## 1. Conventions Verified

We study ordinary vertex-landmark edge metric dimension $\operatorname{edim}(G)$ and mixed metric dimension $\operatorname{mdim}(G)$ on the Johnson graph $J(n, 3)$:
- **Vertices and edges:** $V(J(n, 3)) = \binom{[n]}{3}$, with $\{u, v\} \in E(J(n, 3))$ iff $|u \cap v| = 2$. All distances start at $0$ and equal $d(u, v) = 3 - |u \cap v|$.
- **Edge distance:** $d(e, w) = \min(d(u, w), d(v, w))$ for $e = \{u, v\}$, following Kelenc, Tratnik, and Yero (`arXiv:1602.00291`). All simple undirected edges (including incident edges) are tested; line-graph distances are not used.
- **Mixed resolution:** All vertices and edges must have mutually distinct distance vectors simultaneously, including no vertex-vs-edge collisions, following Kelenc, Kuziak, Taranenko, and Yero (`arXiv:1611.04292`).

## 2. Closest Prior Art

1. **Kratica, Čangalović, Kovačević-Vujčić, and Milivojević Danas (AMUC 2026 / `arXiv:2407.07851`)**
   *Edge and mixed metric dimension of Johnson graphs*, Acta Mathematica Universitatis Comenianae 95(3) (2026), 151-161 ([journal page](https://www.iam.fmph.uniba.sk/amuc/ojs/index.php/amuc/article/view/2321), [PDF](https://www.iam.fmph.uniba.sk/amuc/ojs/index.php/amuc/article/download/2321/1112), [arXiv:2407.07851](https://arxiv.org/abs/2407.07851)).
   - Establishes the exact theorem $\operatorname{edim}(J(n, 2)) = \operatorname{mdim}(J(n, 2)) = \binom{n}{2} - \lfloor n/2 \rfloor$ for $n \ge 5$ (Theorem 2.6) and $5$ for $J(4, 2)$ (Observation 1).
   - Gives the intersecting-pair hitting-set relaxation (Corollaries 2.3 and 2.4, MHSP) and computes exact ILP (Gurobi) values in Table 1 for $k = 3$ at $n = 6, 7, 8, 9$ ($8, 10, 14, 18$, with MHSP lower bounds $6, 10, 12, 16$), as well as $(8, 4) \mapsto 9$ (MHSP $6$), $(9, 4) \mapsto 11$ (MHSP $9$), and Observation 2 for $J(11, 5) = 10$.
   - Formulates **Hypothesis 1**: *"For $k \ge 3$, it holds $\beta_E(J_{n, k}) = \beta_M(J_{n, k})$"* under the standing convention $n \ge 2k$. Note that Hypothesis 1 asserts equality only and gives no closed-form formula.
   - No exact theorem for $k = 3$ and no numerical row for $J(10, 3)$ appear in either the 2024 preprint or the 2026 published article.

2. **Crowston, Gutin, Jones, Muciaccia, and Yeo (Algorithmica 2014 / `arXiv:1209.6528`)**
   *Parameterizations of Test Cover with Bounded Test Sizes*, Algorithmica 74 (2016) [online 2014], 367-383 (DOI [`10.1007/s00453-014-9948-7`](https://doi.org/10.1007/s00453-014-9948-7), [arXiv:1209.6528](https://arxiv.org/abs/1209.6528)).
   - **Proposition 3** proves that any test cover on $N$ items using tests of size at most $r$ has at least $\lceil 2(N - 1)/(r + 1) \rceil$ tests, via the counting bound on empty and singleton item supports, and notes that exact attainment forces every item to appear in at most $2$ tests.
   - Once Lemma 2 of our proof reduces edge resolution of $J(n, 3)$ to distinct pair supports across all $N = \binom{n}{2}$ unordered pairs (including disjoint pairs), with each landmark triple acting as a test of size $r = 3$, Proposition 3 immediately supplies the analytic lower bound $\lceil (\binom{n}{2} - 1)/2 \rceil = \lfloor n(n-1)/4 \rfloor$ (and more generally $\lceil 2(\binom{n}{2} - 1)/(\binom{k}{2} + 1) \rceil$ for all $k \ge 3$).
   - We therefore credit Proposition 3 explicitly for the test-cover counting bound, claiming as new: (i) the pair-support reduction covering disjoint pairs, (ii) the analytic parity proof at $n = 6$, (iii) the mixed sufficiency theorem for $n \ge 15$, and (iv) the matching recursive construction attaining the bound for all $n \ge 7$.

3. **Wilson (1972), Hanani (1975), and Colbourn & Dinitz (2007)**
   Standard PBD closure and truncated transversal design ($\operatorname{TD}(5, m)$) composition methods from R. M. Wilson (*J. Combin. Theory Ser. A* 13, 1972, 220-245), H. Hanani (*Discrete Math.* 11, 1975, 255-369), and C. J. Colbourn & J. H. Dinitz, eds. (*Handbook of Combinatorial Designs*, 2nd ed., Chapman & Hall/CRC, 2007). Our recursive step is a standard Wilson-type construction applied to the new admissible triple families.

4. **Related Recent Work on Johnson Graphs and Separating Systems**
   - **Kratica et al. (`arXiv:2605.06837`, May 2026):** Studies strong and doubly metric dimension of Johnson graphs; cites only the $J(n, 2)$ edge and mixed formula, consistent with $k = 3$ remaining open.
   - **Drera and Spiga (`arXiv:2604.13887`, DOI `10.1007/s00009-026-03200-5`):** Studies ordinary vertex metric dimension of Johnson graphs (linear growth invariant), not edge or mixed metric dimension.
   - **Separating path and cycle systems** (`arXiv:2209.04302`, `arXiv:2312.14879`, `arXiv:2403.08210`, `arXiv:2407.02102`, `arXiv:2506.14011`): The pair-support condition is equivalent to a weakly separating system of triangles for $E(K_n)$ allowing at most one uncovered edge; these papers treat paths, cycles, or subdivisions rather than exact triangle optima for $J(n, 3)$.
   - **OEIS [A011848](https://oeis.org/A011848):** Gives $\lfloor \binom{n}{2}/2 \rfloor = \lfloor n(n-1)/4 \rfloor$ with combinatorial interpretations (e.g., matching numbers), with no entry connecting it to Johnson graph edge or mixed metric dimension. The sequence starting `8, 10, 14, 18, 22, 27, 33, ...` has no OEIS entry as of 30 December 2026.
   - **Foundational metric dimension surveys and Johnson/hypercube papers:** Kelenc, Tratnik, and Yero (`arXiv:1602.00291`), Kelenc, Kuziak, Taranenko, and Yero (`arXiv:1611.04292`), Bailey et al. (`arXiv:1203.2660`), Kelenc et al. on hypercubes (`arXiv:2102.10916`), Kuziak and Yero survey (`arXiv:2107.04877`), and Tillquist, Frongillo, and Lladser (`DOI:10.1137/21M1409512`) contain no exact edge or mixed formula for $J(n, 3)$.

## 3. Search Coverage and Priority Caveat

Targeted searches were performed across arXiv, Crossref, zbMATH Open, HAL, DataCite, Zenodo, OEIS, and public GitHub repositories for `"edge metric dimension"`, `"mixed metric dimension"`, `"Johnson graph"`, `"J(n, 3)"`, and related separating-system keywords. No prior proof or conjecture of $\operatorname{edim}(J(n, 3)) = \operatorname{mdim}(J(n, 3)) = \lfloor n(n-1)/4 \rfloor$ for any $n \ge 10$ or for all $n \ge 7$ was located. Because paywalled databases and unindexed theses or preprints cannot be exhaustively searched, priority remains provisional and concurrent work cannot be excluded.
