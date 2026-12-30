# Exact Edge and Mixed Metric Dimension of Johnson Graphs J(n, 3)

**Author:** Wayde Lyle, Independent (Isle of Man) · ORCID [0009-0002-3379-4540](https://orcid.org/0009-0002-3379-4540) · GitHub [@waydelyle](https://github.com/waydelyle)

## Main Result

For every integer $n \ge 7$, the edge metric dimension and the mixed metric dimension of the Johnson graph $J(n, 3)$ both equal

$$\operatorname{edim}(J(n, 3)) = \operatorname{mdim}(J(n, 3)) = \left\lfloor \frac{n(n-1)}{4} \right\rfloor = \left\lfloor \frac{\binom{n}{2}}{2} \right\rfloor,$$

and for $n = 6$,

$$\operatorname{edim}(J(6, 3)) = \operatorname{mdim}(J(6, 3)) = 8.$$

- **Prior computational values ($n = 6, 7, 8, 9$):** Exact numerical values $8, 10, 14, 18$ for $n = 6, 7, 8, 9$ were previously established computationally via ILP in Table 1 of [Kratica, Čangalović, Kovačević-Vujčić, and Milivojević Danas (AMUC 2026 / arXiv:2407.07851)](https://www.iam.fmph.uniba.sk/amuc/ojs/index.php/amuc/article/view/2321). New exact numerical values in this work begin at $n = 10$ ($\operatorname{edim} = \operatorname{mdim} = 22$), while the analytic parity proof excluding $7$ at $n = 6$ and the general closed-form theorem for all $n \ge 7$ are new.
- **Resolution of Kratica et al. Hypothesis 1 for $k = 3$:** Hypothesis 1 of Kratica et al. (AMUC 2026, p. 159; `arXiv:2407.07851`) asserts only the equality $\operatorname{edim}(J(n, k)) = \operatorname{mdim}(J(n, k))$ for $k \ge 3$ and $n \ge 2k$, without stating a closed-form formula. The theorem above settles Hypothesis 1 **for $k = 3$** across its full range $n \ge 2k$ ($n \ge 6$), and additionally determines the exact closed-form value $\lfloor n(n-1)/4 \rfloor$ (OEIS [A011848](https://oeis.org/A011848)) for all $n \ge 7$. Hypothesis 1 for $k \ge 4$ remains open.
- **Necessity of the $n \ge 2k$ range:** The restriction $n \ge 2k$ in Hypothesis 1 is essential because for $k = 3$ and $n = 4$, $J(4, 3) \cong K_4$ satisfies $\operatorname{edim}(J(4, 3)) = 3 \ne 4 = \operatorname{mdim}(J(4, 3))$ (while $J(5, 3)$ satisfies $\operatorname{edim}(J(5, 3)) = \operatorname{mdim}(J(5, 3)) = 8$).

| $n$ | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 67 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Kratica et al. Table 1 | 8 | 10 | 14 | 18 | - | - | - | - | - | - | - |
| Exact $\operatorname{edim} = \operatorname{mdim}$ | **8** | **10** | **14** | **18** | **22** | **27** | **33** | **39** | **45** | **52** | **1,105** |

## Method and Attribution of Ingredients

The proof combines three distinct components, with clear attribution of prior theorems:

1. **Pair-support reduction (new for disjoint pairs) + Test-Cover counting lower bound (Crowston et al., 2014):**
   Every edge of $J(n, 3)$ is uniquely represented as $(U, P)$ with $|U| = 4$ and omitted pair $P \subset U$. Because any two distinct unordered pairs $P, Q \subset [n]$ (including disjoint pairs) fit inside a common $4$-set $U$, every edge resolving set $F$ must induce pairwise distinct pair supports $C(P) = \{S \in F : P \subseteq S\}$ across all $M = \binom{n}{2}$ pairs (extending Lemma 2.2 of Kratica et al., which considers only intersecting pairs $xz, yz$). Viewing the $M$ pairs as items and the $3$ pairs in each landmark triple as a test of size $r = 3$, **Proposition 3 of Crowston, Gutin, Jones, Muciaccia, and Yeo (*Algorithmica* 2014, DOI `10.1007/s00453-014-9948-7`, `arXiv:1209.6528`)** immediately yields the counting lower bound
   $$|F| \ge \left\lceil \frac{2(N - 1)}{r + 1} \right\rceil = \left\lceil \frac{2(\binom{n}{2} - 1)}{4} \right\rceil = \left\lfloor \frac{n(n-1)}{4} \right\rfloor.$$
   Equivalently, the pair-support requirement defines a weakly separating system of triangles for $E(K_n)$ allowing at most one uncovered edge. For $n = 6$, an exact parity argument on pair incidences rules out $b = 7$ (also confirmed by exhaustive check over all $\binom{20}{7} = 77,520$ seven-subsets).
2. **Sufficiency for mixed resolution ($n \ge 15$) and direct verification ($6 \le n \le 14$):**
   Call a family of $b = \lfloor \binom{n}{2}/2 \rfloor$ triples *admissible* if $\binom{n}{2} \bmod 2$ pairs are absent, every other pair occurs once or twice, and each triple contains exactly one single-occurrence pair. Every admissible family on $n \ge 15$ points has minimum point degree $r \ge 9$, which guarantees simultaneous resolution of all vertices and all edges (including vertex-vs-edge separation). For $6 \le n \le 14$, direct exact BFS verification of the serialized witnesses `witnesses/J6.txt` through `witnesses/J14.txt` establishes mixed resolution.
3. **Wilson-type recursive construction for all $n \ge 7$ (new family via standard design composition):**
   Using truncated transversal designs $\operatorname{TD}(5, m)$ and pairwise balanced design filling in the sense of Wilson (1972), Hanani (1975), and Colbourn & Dinitz (*Handbook of Combinatorial Designs*, 2nd ed., 2007), admissible families for all $n \ge 15$ reduce by strong induction to 5 trivial small orders ($0, 1, 2, 4, 5$), the base orders $7 \le n \le 14$, and exactly 15 residual orders (`15, 19, 23, 26, 27, 28, 31, 38, 42, 43, 44, 47, 50, 58, 67`), all archived as verified certificates in `witnesses/`. For every $n \ge 195$, the interval $[n/5, (n-7)/4]$ contains a valid $m \equiv 0 \pmod 4$ with $3 \nmid m$, closing the infinite tail with zero gaps.

### General-$k$ Lower Bound Remark

For any $k \ge 3$ and $n \ge k + 1$, any two distinct pairs fit inside a $(k+1)$-set, so pair supports must still be distinct. Applying Proposition 3 of Crowston et al. (2014) with $N = \binom{n}{2}$ and $r = \binom{k}{2}$ yields the immediate analytic lower bound

$$\operatorname{edim}(J(n, k)) \ge \left\lceil \frac{2\left(\binom{n}{2} - 1\right)}{\binom{k}{2} + 1} \right\rceil.$$

For $k \ge 4$, this bound is not always tight (for example, it gives $8$ at $J(8, 4)$ and $10$ at $J(9, 4)$, whereas Kratica et al. Table 1 gives exact values $9$ and $11$), though at $J(11, 5)$ it gives $10$, matching Observation 2 of Kratica et al. analytically without an ILP lower bound.

## Comparison with the Corollary 2.4 Hitting-Set Relaxation at J(10, 3)

Kratica et al. (Corollaries 2.3 and 2.4) formulate a Minimum Hitting Set Problem (MHSP) relaxation enforcing $C(xz) \ne C(yz)$ for intersecting pairs. Table 1 of Kratica et al. stops at $n = 9$ for $k = 3$ and already exhibits a gap of $2$ between the exact dimension and the MHSP relaxation at $n = 8$ ($14$ vs. $12$) and $n = 9$ ($18$ vs. $16$).

Evaluating that same relaxation at $J(10, 3)$ yields $20$ (attained by `witnesses/relaxation10.txt`, which satisfies all $360$ intersecting-pair constraints but leaves $5$ disjoint missing pairs and produces $10$ indistinguishable opposite-edge pairs). Enforcing distinct supports across all pairs raises the lower bound from $20$ to $22$, attained simultaneously for vertices and edges by `witnesses/J10.txt` ($1,380/1,380$ mutually distinct signatures). The value $20$ is our evaluation of the Corollary 2.4 relaxation rather than a previously published numerical record.

![Pair coverage comparison between the 20-landmark hitting-set relaxation and the 22-landmark exact mixed basis at J(10, 3)](figures/diagnostic.png)

## Repository Layout

- [paper/PROOF.md](paper/PROOF.md): Complete self-contained mathematical proof (lower bound, $n = 6$ parity exclusion, relaxation comparison, $n \ge 15$ mixed sufficiency lemma, Wilson-type recursive construction, finite coverage, infinite tail, and general-$k$ remark).
- [paper/PRIOR_ART.md](paper/PRIOR_ART.md): Literature review, convention audit, and citation record.
- `witnesses/`: All 34 primary witness certificates (`J6.txt` through `J31.txt`, `J38.txt`, `J42.txt`, `J43.txt`, `J44.txt`, `J47.txt`, `J50.txt`, `J58.txt`, `J67.txt`) plus `relaxation10.txt`.
- [verification/verify_all.py](verification/verify_all.py): Self-contained Python 3.9+ clean-room verifier (zero third-party dependencies).
- [data/dead_end_ledger.csv](data/dead_end_ledger.csv): Uniform CSV ledger covering $J(6, 3)$ through $J(195, 3)$ plus $J(256, 3)$, $J(515, 3)$, and the general family formula.
- [figures/diagnostic.png](figures/diagnostic.png) and [figures/generate_diagnostic.py](figures/generate_diagnostic.py): Diagnostic figure comparing `relaxation10.txt` and `J10.txt` and its ImageMagick 7 generator script.
- [SHA256SUMS](SHA256SUMS): SHA-256 manifest covering all non-manifest repository files.

## Verification and Reproduction

Requires only standard Python 3.9+ (no external packages):

```bash
python3 verification/verify_all.py
shasum -a 256 -c SHA256SUMS
```

The verifier independently checks:
1. All **34/34** primary witness certificates (`J6.txt` through `J67.txt`), including exact mixed vertex+edge resolution on `J67.txt` (**4,646,785 / 4,646,785** distinct signatures) and explicit unweighted graph BFS cross-checks on `J6.txt` through `J12.txt`.
2. Clean-room recursive construction replay for every $n \in [7, 250]$ plus $n = 256$ and $n = 515$ (246 orders), direct exact mixed verification of recursively generated `J(16, 3)` and `J(32, 3)`, finite residual enumeration on $[15, 194]$, $\operatorname{TD}(5, m)$ verification, and gap-free tail coverage across $[195, 10000]$.
3. Exhaustive check of all $\binom{20}{7} = 77,520$ seven-subsets of $V(J(6, 3))$ confirming zero valid 7-sets, plus exact checks of $J(4, 3)$ ($\operatorname{edim} = 3 \ne 4 = \operatorname{mdim}$) and $J(5, 3)$ ($\operatorname{edim} = \operatorname{mdim} = 8$).
4. Exact verification of `witnesses/relaxation10.txt` (360/360 Corollary 2.4 constraints satisfied, 5 disjoint absent pairs, 10 colliding edge pairs).
5. **12 hostile negative controls** testing dropped landmarks, swapped triples, duplicate landmarks, out-of-range and repeated coordinates, vertex-vs-edge collisions, and the even-$\binom{n}{2}$ admissibility trap.

To regenerate `figures/diagnostic.png` (requires ImageMagick 7 and Arial fonts, or custom `REGULAR_FONT` / `BOLD_FONT` environment variables):

```bash
python3 figures/generate_diagnostic.py
```

## Priority Note

Searches of arXiv, Crossref, zbMATH Open, HAL, DataCite, Zenodo, OEIS, and public GitHub repositories as of 30 December 2026 located no prior proof of $\operatorname{edim}(J(n, 3)) = \operatorname{mdim}(J(n, 3)) = \lfloor n(n-1)/4 \rfloor$ for any $n \ge 10$ or for all $n \ge 7$. As with any literature search, unindexed or concurrent work cannot be ruled out.

## License

MIT License. Copyright (c) 2026 Wayde Lyle. See [LICENSE](LICENSE).
