# Minimal `k`-Prolific Permutations for Every Odd `k` (`MinimalProlific`)

Companion paper and verification archive (with a summary of the prior-work searches): [https://mathdiscoveries.org/results/minimal-prolific-permutations](https://mathdiscoveries.org/results/minimal-prolific-permutations).

Lean 4 + Mathlib formalization of the companion paper's proof of **Conjecture 5.1 of Bevan, Homberger, and Tenner** (*J. Combin. Theory Ser. A* 153, 2018) for every odd $k = 2m - 1 \ge 1$ in its taxicab-breadth formulation, together with 2D radius-$m$ Lee-sphere tiling rigidity, the even-$k$ factorial lower bound, and the even-$k$ torus-separated classification (Proposition 4).

- **Companion page & verification archive:** [mathdiscoveries.org/results/minimal-prolific-permutations](https://mathdiscoveries.org/results/minimal-prolific-permutations)
- **Author / director:** Tyler B. Hughes (ORCID: [0000-0001-6221-9014](https://orcid.org/0000-0001-6221-9014))
- **Disclosure:** Generated and checked by AI research agents built and directed by Tyler B. Hughes. No human mathematician has yet refereed the proof.

## Headline Unconditional Theorems (`Challenge.lean`)

All seven compared declarations in `Challenge.lean` are proved unconditionally in `Solution.lean` / `MinimalProlific/` using Lean 4 (`v4.35.0`) + Mathlib with **zero `sorry`**, **zero `native_decide`**, and **standard axioms only** (`propext`, `Quot.sound`, `Classical.choice`):

1. **`MinimalProlificChallenge.odd_minimal_prolific_classification`**: For every $m \ge 1$ (odd $k = 2m - 1$, minimal size $n = 2m^2 + 2m$, modulus $N = 2m^2 + 2m + 1$, breadth threshold $d = k + 2 = 2m + 1$), a permutation $w$ of $\{1, \ldots, n\}$ has breadth at least $d$ if and only if either $w(i) \equiv d\,i \pmod N$ for every $1 \le i \le n$, or $w(i) \equiv -d\,i \pmod N$ for every $1 \le i \le n$, with the sign fixed across all indices. (The Lean statement works on `Fin n` and shifts index and value by one.)
2. **`MinimalProlificChallenge.odd_minimal_prolific_card_eq_two`**: Exactly $2$ permutations of $\mathrm{Fin}(2m^2 + 2m)$ have taxicab breadth at least $2m + 1$.
3. **`MinimalProlificChallenge.odd_minimal_prolific_dihedral_orbit`**: Those two permutations are distinct, mutually related by reverse, complement, and inverse, and fixed by $90^\circ$ rotation (a single $D_4$ orbit of size $2$).
4. **`MinimalProlificChallenge.lee_tiling_classification`**: Every radius-$m$ Lee-sphere tiling $T \subseteq \mathbb{Z}^2$ containing $(0, 0)$ equals $\Lambda_+(m)$ or $\Lambda_-(m)$.
5. **`MinimalProlificChallenge.even_strip_lower_bound`**: For every $r \ge 2$ (even $k = 2r - 2$, minimal size $n = 2r^2 - 1$, breadth threshold $d = 2r$), at least $2(r - 1)! = 2(k/2)!$ permutations of $\mathrm{Fin}(2r^2 - 1)$ have taxicab breadth at least $2r$.
6. **`MinimalProlificChallenge.even_torus_separated_classification`**: For every $r \ge 2$ (even $k = 2r - 2$, minimal size $n = 2r^2 - 1$, period $N = 2r^2$), a permutation $w$ of $\mathrm{Fin}(2r^2 - 1)$ has $(P(w) \cup \{(0, 0)\}) + N\mathbb{Z}^2$ pairwise separated by $\ell_1$ distance at least $2r$ if and only if $w$ is a positive or mirror sheared strip permutation.
7. **`MinimalProlificChallenge.even_torus_separated_card`**: For every $r \ge 2$, exactly $2(r - 1)! = 2(k/2)!$ permutations of $\mathrm{Fin}(2r^2 - 1)$ are torus-separated.

## Scope Boundary

This Lean 4 package proves the taxicab-breadth, Lee-sphere tiling, and even-$k$ torus-separated classification theorems directly (202 public theorems in `MinimalProlific/`, all axiom-audited in `MinimalProlific/Verify.lean`). Equivalence between $\text{breadth}(w) \ge k + 2$ and $k$-prolific permutations (and the minimal size $m(k) = \lceil k^2/2 + 2k + 1 \rceil$) is cited from Bevan, Homberger, and Tenner (*JCTA* 153, 2018, Theorem 2.25 and Corollary 4.3). Only the exhaustive $k \le 8$ enumeration (Proposition 5, certificate-only) and open Conjecture 6 remain outside this Lean package.

Main results: 4 of 5 in pure-kernel Lean 4 (80%, all 4 compared in Palomar: Theorem 1 in its taxicab-breadth formulation, Theorem 2, Lemma 3, and Proposition 4 torus-separated even-k classification; 1 of 5 certificate-only, Proposition 5 exhaustive enumeration for k <= 8; 0 written-only; Conjecture 6 open and not counted). Abstract claims: 3 of 3 in pure-kernel Lean 4 (100%).

## Build & Verify

```sh
lake build MinimalProlific Challenge Solution MinimalProlific.Verify
```

## License

Apache-2.0. See `LICENSE`.
