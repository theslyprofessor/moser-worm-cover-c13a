# C_13a: Improved Upper Bound for Moser's Convex Worm Cover Constant (SO(2))

## Result

We prove the strict upper bound

$$
C_{13a} \le |K| = \frac{1374442490423093929447}{5337019430801580000000} = 0.257529976842648116\ldots < 0.257529976842649
$$

for Moser's convex worm cover constant under orientation-preserving rigid motions ($SO(2) \times \mathbb{R}^2$, no reflections).

- **Previous best upper bound ([Gu2026])**: $|K_{\mathrm{Gu}}| \in (0.257574723012771029951990, 0.257574723012771029951991) < 0.257574723012772$.
- **Strict improvement**: $\Delta > 4.4746170 \times 10^{-5}$ ($0.000044746170\ldots$).

## Construction

Define the asymmetric convex quadrilateral

$$
K = \left\{ (x, y) \in \mathbb{R}^2 : x + \alpha_0 y \ge 0,\ x - \alpha_1 y \ge 0,\ x + s_- y \le d_-,\ x + s_+ y \le d_+ \right\}
$$

with exact rational parameters:

- $\alpha_0 = \frac{107101}{125000} = 0.856808$
- $\alpha_1 = \frac{428589}{500000} = 0.857178$
- $s_- = -\frac{56681}{500000} = -0.113362$
- $s_+ = \frac{56681}{500000} = 0.113362$
- $d_- = \frac{31241}{62500} = 0.499856$
- $d_+ = \frac{99987}{200000} = 0.499935$

Compared to [Gu2026] (which kept mirror-symmetric bottom wedge slopes $\alpha_0 = \alpha_1$ and verified against a 123-ray fixed fan), this certificate:

1. Breaks symmetry on the bottom wedge slopes ($\alpha_0 \neq \alpha_1$) as well as the top intercepts ($d_- \neq d_+$), using the general Lemma 1 positive combination $n_\sigma^* = (1, s_\sigma) = -k_{0,\sigma}(-1, -\alpha_0) - k_{1,\sigma}(-1, \alpha_1)$ with $k_{0,\sigma} = (\alpha_1 + s_\sigma)/(\alpha_0 + \alpha_1) > 0$ and $k_{1,\sigma} = (\alpha_0 - s_\sigma)/(\alpha_0 + \alpha_1) > 0$.
2. Eliminates fixed-fan splitting slack by certifying directly on the actual rotated normals using the exact integer height-elimination method (Lemma 3 and Section 6 of [Gu2026]) with re-optimized per-leaf positive integer weights and exact rational chain widths $(L/B)$ across all 3,367 leaves.

## Exact Verification

Run the standalone, zero-dependency, zero-float Python 3 standard-library verifier:

```bash
python3 -W error verify_c13a.py
```

What `verify_c13a.py` checks in exact integer and `fractions.Fraction` arithmetic:

1. **Quadrilateral geometry and area**: strict convexity, CCW vertex ordering, exact area by diagonal decomposition cross-checked against the shoelace formula, and strict inequality against the [Gu2026] lower endpoint.
2. **Collinear curves**: explicit interior vertical segment of length $1$ inside $K$ (all four strict half-plane inequalities verified at both endpoints).
3. **Lemma 1 identities**: positive weights $k_{0,\sigma}, k_{1,\sigma} > 0$, exact linear combination $-k_{0,\sigma} n_0 - k_{1,\sigma} n_1 = n_\sigma^*$, and exact zero-sum of the three support vectors.
4. **Complete 3,367-leaf SO(2) covering tree**: 2,337 rotation nodes (`A`, each checked for $a^2 + b^2 = d^2, d > 0$), 422 right-chain splits (`R`), 607 left-chain splits (`Q`), and 3,367 leaves (`L`), with zero trailing commands. Every leaf clears denominators to exact integers, checks exact zero-sum of weighted rotated normals, applies outward-rounded `math.isqrt` and floor division for Lemma 3 / Section 6 height elimination (enforcing $j > 0$ for positive shifts and $j < n$ for negative shifts), and verifies the strict inequality $u + v > 0$ (minimum certified margin $(u + v)/B > 1.857 \times 10^{-5}$).
5. **Planted negative controls**: 8/8 corrupted certificates rejected (`neg_shrink_caps`, `neg_zero_weight`, `neg_non_pythagorean_rot`, `neg_bad_split_order`, `neg_truncate_tree`, `neg_trailing_cmd`, `neg_invalid_width_j_eq_n`, `neg_leaf_inequality_fail`).

Typical runtime: ~0.9s for the main certificate, ~2.6s total including all 8 negative controls.

## Files

- `verify_c13a.py`: standalone zero-dependency, zero-float Python 3 stdlib verifier.
- `cert_data.py`: exact rational parameters and 3,367-leaf integer/rational certificate tree.
- `README.md`: this summary.
