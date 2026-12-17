"""Standalone, zero-dependency, zero-float exact verifier for C_13a (Moser's convex worm cover, SO(2)).

Proves that the convex quadrilateral
    K = { (x, y) in R^2 : x + a0*y >= 0, x - a1*y >= 0, x + sm*y <= dm, x + sp*y <= dp }
contains a rotation-and-translation copy (SO(2) x R^2, no reflections) of every
rectifiable planar curve of length at most 1, with exact area
    |K| = 1374442490423093929447 / 5337019430801580000000
        = 0.257529976842648... < 0.257529976842649,
strictly improving the previous record 0.257574723012771029951990... [Gu2026].

Zero floating-point arithmetic is used anywhere in this verifier.
"""

from collections import Counter
from fractions import Fraction as F
from math import isqrt, lcm
import time

from cert_data import COMMANDS, PARAMETERS


class VerificationError(ValueError):
    """Raised when any exact certificate invariant fails."""


def require(cond, msg=""):
    if not cond:
        raise VerificationError(msg)


def fmt_decimal(frac, digits=18):
    """Format a nonnegative Fraction to `digits` truncated decimal places using pure integer math."""
    require(frac >= 0, "fmt_decimal expects nonnegative Fraction")
    scale = 10 ** digits
    scaled = (frac.numerator * scale) // frac.denominator
    whole, rem = divmod(scaled, scale)
    return f"{whole}.{rem:0{digits}d}"


def build_triangle(a0, a1, s):
    """Build the 3 zero-sum support vectors for side normal n_s^* = (1, s) against n0=(-1,-a0), n1=(-1,a1)."""
    require(a0 > 0 and a1 > 0 and -a0 < s < a1, "invalid quadrilateral slopes")
    k0 = (a1 + s) / (a0 + a1)
    k1 = (a0 - s) / (a0 + a1)
    require(k0 > 0 and k1 > 0, "nonpositive Lemma 1 weights")
    # Algebraic identity check: -k0 * (-1, -a0) - k1 * (-1, a1) == (1, s)
    require(k0 + k1 == F(1) and a0 * k0 - a1 * k1 == s, "Lemma 1 identity failed")
    tri = ((-k0, -a0 * k0), (-k1, a1 * k1), (F(1), s))
    require(sum(x for x, _ in tri) == 0 and sum(y for _, y in tri) == 0, "triangle nonzero sum")
    return tri


def verify_quadrilateral(params):
    """Verify convexity, vertices, collinear unit-segment cover, and exact area of K."""
    require(len(params) == 6, "expected 6 rational parameters")
    a0, a1, sm, sp, dm, dp = (F(n, d) for n, d in params)
    require(a0 > 0 and a1 > 0, "a0, a1 must be positive")
    require(-a0 < sm < sp < a1, "must have -a0 < sm < sp < a1")
    require(dm > 0 and dp > 0, "dm, dp must be positive")

    # Vertices in CCW order: V0=(0,0), Vm=(a0*hm,-hm), Vtop=(xs,ys), Vp=(a1*hp,hp)
    hm = dm / (a0 - sm)
    hp = dp / (a1 + sp)
    ys = (dp - dm) / (sp - sm)
    xs = (sp * dm - sm * dp) / (sp - sm)
    require(hm > 0 and hp > 0, "degenerate side heights")

    # Verify strict interiority of each opposite vertex in the other two half-planes
    require(xs + a0 * ys > 0 and xs - a1 * ys > 0, "Vtop outside bottom wedge")
    require(a0 * hm + sp * (-hm) < dp, "Vm violates top-plus half-plane")
    require(a1 * hp + sm * hp < dm, "Vp violates top-minus half-plane")

    # Exact area via diagonal V0 -> Vtop
    area_diag = (hm * (xs + a0 * ys) + hp * (xs - a1 * ys)) / 2
    # Independent shoelace cross-check on CCW vertices
    verts = ((F(0), F(0)), (a0 * hm, -hm), (xs, ys), (a1 * hp, hp))
    shoelace = F(0)
    for i in range(4):
        x1, y1 = verts[i]
        x2, y2 = verts[(i + 1) % 4]
        shoelace += x1 * y2 - x2 * y1
    area_shoelace = shoelace / 2
    require(area_diag == area_shoelace and area_diag > 0, "area cross-check failed")

    # Collinear curve (unit segment of length 1) containment:
    # Vertical segment at x_seg = max(a0, a1)/2 + 1/1000, y in [-1/2, +1/2] lies strictly inside K.
    x_seg = max(a0, a1) / 2 + F(1, 1000)
    for y_end in (F(-1, 2), F(1, 2)):
        require(x_seg + a0 * y_end > 0, "unit segment violates bottom-minus edge")
        require(x_seg - a1 * y_end > 0, "unit segment violates bottom-plus edge")
        require(x_seg + sm * y_end < dm, "unit segment violates top-minus edge")
        require(x_seg + sp * y_end < dp, "unit segment violates top-plus edge")

    return (a0, a1, sm, sp, dm, dp), area_diag


def rotate_normals(angle, normals):
    """Apply exact SO(2) rotation M = (1/d)*[[a, -b], [b, a]] with a^2 + b^2 == d^2."""
    require(len(angle) == 3, "angle must be (a, b, d)")
    a, b, d = angle
    require(type(a) is int and type(b) is int and type(d) is int, "angle entries must be ints")
    require(d > 0 and a * a + b * b == d * d, "non-Pythagorean rotation triple")
    return tuple(((a * x - b * y) / d, (b * x + a * y) / d) for x, y in normals)


def split_box(box, side, ray):
    """Split right ('R') or left ('Q') chain separating-ray interval [lo, hi]."""
    require(len(ray) == 3, "ray must be (a, b, d)")
    a, b, d = ray
    require(type(a) is int and type(b) is int and type(d) is int, "ray entries must be ints")
    require(a > 0 and d > 0 and a * a + b * b == d * d, "invalid separating ray")
    i = 0 if side == "R" else 2
    lo, hi = box[i : i + 2]
    require(lo is None or b * lo[0] > a * lo[1], "ray not strictly above lower bound")
    require(hi is None or b * hi[0] < a * hi[1], "ray not strictly below upper bound")
    low = box[: i + 1] + (ray,) + box[i + 2 :]
    high = box[:i] + (ray,) + box[i + 1 :]
    return (low, high) if i == 0 else (high, low)


def to_integer_terms(raw, bound):
    """Clear common denominator of weighted rotated normals and RHS bound B."""
    den = lcm(
        bound.denominator,
        *(z.denominator for _, vec in raw for p in vec for z in p),
    )

    def scale(val):
        return val.numerator * (den // val.denominator)

    terms = [(w * scale(x), w * scale(y)) for w, vec in raw for x, y in vec]
    require(
        sum(x for x, _ in terms) == 0 and sum(y for _, y in terms) == 0,
        "weighted rotated normals do not sum to zero",
    )
    B = scale(bound)
    require(B > 0, "nonpositive scaled bound B")
    return terms, B


def chain_lower_bound(terms, B, sign, ends, width):
    """Outward-rounded integer lower bound for one chain's admissible vertical offset (Lemma 3 + Sec 6)."""
    lo, hi = ends
    h0 = 0
    rays = {}
    for x, y in terms:
        if sign * x > 0:
            slope = F(y, sign * x)
            rays[slope] = rays.get(slope, 0) + sign * x
        elif x == 0 and y < 0 and sign == 1:
            h0 += y

    def insert_sep(t):
        if t is None:
            return None
        a, b, _ = t
        z = F(b, a)
        rays.setdefault(z, 0)
        return z

    left, right = insert_sep(lo), insert_sep(hi)
    order = sorted(rays)
    n = len(order)
    k = 0 if left is None else order.index(left) + 1
    m = n if right is None else order.index(right)
    require(0 <= k <= m <= n, "invalid chain interval indices")

    H = sum(rays.values())
    if width == "H":
        L = H
    else:
        require(
            type(width) is tuple
            and len(width) == 2
            and type(width[0]) is int
            and type(width[1]) is int
            and width[1] > 0
            and 0 <= width[0] < width[1],
            "invalid width ratio",
        )
        L = (B * width[0]) // width[1]
    require(0 <= H < B and 0 <= L < B, "chain width out of [0, B)")

    def circle_floor(x):
        return isqrt(B * B - x * x)

    C = circle_floor(L)
    delta = isqrt(3 * (B * B - L * L))

    def choose_abscissa(t, outer, inner):
        a, b = t.numerator, t.denominator
        z = isqrt((B * a) ** 2 // (a * a + b * b))
        if a < 0:
            z = -z
        if not outer:
            return z
        v = max(0, min(L, (L - delta if inner else L + delta) // 2))
        if a < 0:
            return max(0, min(v, L + z))
        return min(L, max(v, z))

    best = None
    Xcur, Ycur = 0, h0
    for j in range(n + 1):
        outer, inner = j <= m, j >= k
        u = choose_abscissa(order[j - 1], outer, inner) if j else 0
        v = choose_abscissa(order[j], outer, inner) if j < n else (L if outer else B)
        x = 0 if j == 0 else max(u, min(Xcur, v))
        require(abs(x) < B and (not outer or 0 <= x <= L), "abscissa outside domain")
        y = Ycur
        if x > Xcur:
            require(j > 0, "positive horizontal shift forbidden at j=0")
            t = order[j - 1]
            # Floor division rounds downward (conservative lower bound on y_j)
            y += ((x - Xcur) * t.numerator) // t.denominator
        elif x < Xcur:
            require(j < n, "negative horizontal shift forbidden at j=n")
            t = order[j]
            # Floor division rounds downward (conservative lower bound on y_j)
            y += ((x - Xcur) * t.numerator) // t.denominator
        if inner:
            d = circle_floor(x)
        if outer:
            a = C + circle_floor(L - x)
            d = min(a, d if inner else 2 * C + circle_floor(x))
        val = y + d
        best = val if best is None else min(best, val)
        if j < n:
            t = order[j]
            w = rays[t]
            require(w % t.denominator == 0, "non-integer vertical step")
            Xcur += w
            Ycur += (w // t.denominator) * t.numerator
    return best


def verify_tree(params, commands):
    """Verify the complete SO(2) covering tree in exact integer/rational arithmetic."""
    (a0, a1, sm, sp, dm, dp), area = verify_quadrilateral(params)
    tris = (build_triangle(a0, a1, sm), build_triangle(a0, a1, sp))
    caps = (dm, dp)

    stream = iter(commands)
    leaf_count = 0
    min_margin = None

    def subtree(box, path):
        nonlocal leaf_count, min_margin
        try:
            cmd = next(stream)
        except StopIteration as exc:
            raise VerificationError("unexpected end of command stream") from exc
        op, *data = cmd
        if op == "A":
            for i in (0, 1):
                subtree(box, path + [(rotate_normals(data, tris[i]), caps[i])])
        elif op in ("R", "Q"):
            for child_box in split_box(box, op, tuple(data)):
                subtree(child_box, path)
        elif op == "L":
            require(len(data) >= 3, "leaf missing widths or weights")
            rw, lw, *weights = data
            raw = []
            bound = F(0)
            for item in weights:
                require(type(item) is tuple and len(item) == 2, "malformed weight pair")
                idx, w = item
                require(type(idx) is int and 0 <= idx < len(path), "weight index out of range")
                require(type(w) is int and w > 0, "weight must be positive int")
                vec, cap = path[idx]
                bound += w * cap
                raw.append((w, vec))
            require(bound > 0, "nonpositive leaf bound")
            terms, B = to_integer_terms(raw, bound)
            u = chain_lower_bound(terms, B, 1, box[:2], rw)
            v = chain_lower_bound(terms, B, -1, box[2:], lw)
            require(u + v > 0, f"leaf {leaf_count} failed: u+v={u+v} <= 0")
            margin = F(u + v, B)
            if min_margin is None or margin < min_margin:
                min_margin = margin
            leaf_count += 1
        else:
            raise VerificationError(f"unknown command op: {op!r}")

    subtree((None, None, None, None), [])
    try:
        next(stream)
    except StopIteration:
        pass
    else:
        raise VerificationError("trailing commands left after tree root")

    return area, leaf_count, min_margin


def run_negative_controls():
    """Run 7 planted negative controls; every control MUST be rejected with VerificationError."""
    controls = []

    # 1. Shrink intercepts dm, dp by 0.01% (quadrilateral too small -> leaf fails u+v > 0)
    def neg_shrink_caps():
        p = list(PARAMETERS)
        dm = F(*p[4]) * F(9999, 10000)
        dp = F(*p[5]) * F(9999, 10000)
        p[4] = (dm.numerator, dm.denominator)
        p[5] = (dp.numerator, dp.denominator)
        verify_tree(tuple(p), COMMANDS)

    controls.append(("neg_shrink_caps", neg_shrink_caps))

    # 2. Zero weight in a leaf
    def neg_zero_weight():
        cmds = list(COMMANDS)
        for idx, c in enumerate(cmds):
            if c[0] == "L":
                rw, lw, (wi, _), *rest = c[1:]
                cmds[idx] = ("L", rw, lw, (wi, 0), *rest)
                break
        verify_tree(PARAMETERS, cmds)

    controls.append(("neg_zero_weight", neg_zero_weight))

    # 3. Non-Pythagorean rotation triple (a^2 + b^2 != d^2)
    def neg_non_pythagorean_rot():
        cmds = list(COMMANDS)
        for idx, c in enumerate(cmds):
            if c[0] == "A":
                cmds[idx] = ("A", c[1] + 1, c[2], c[3])
                break
        verify_tree(PARAMETERS, cmds)

    controls.append(("neg_non_pythagorean_rot", neg_non_pythagorean_rot))

    # 4. Out-of-order separating ray split
    def neg_bad_split_order():
        cmds = list(COMMANDS)
        # Find two nested R splits and corrupt the inner ray to violate monotonicity
        for idx, c in enumerate(cmds):
            if c[0] == "R" and idx > 0:
                # Flip sign of ray x-coordinate so a <= 0 (invalid ray)
                cmds[idx] = ("R", -c[1], c[2], c[3])
                break
        verify_tree(PARAMETERS, cmds)

    controls.append(("neg_bad_split_order", neg_bad_split_order))

    # 5. Truncated command stream (missing last leaf)
    def neg_truncate_tree():
        verify_tree(PARAMETERS, COMMANDS[:-1])

    controls.append(("neg_truncate_tree", neg_truncate_tree))

    # 6. Extra trailing command after tree root
    def neg_trailing_cmd():
        verify_tree(PARAMETERS, COMMANDS + [("L", "H", "H", (0, 1))])

    controls.append(("neg_trailing_cmd", neg_trailing_cmd))

    # 7. Invalid width L < H when upper separating ray is None (violates j < n rule)
    def neg_invalid_width_j_eq_n():
        cmds = list(COMMANDS)
        for idx, c in enumerate(cmds):
            if c[0] == "L":
                # Force width ratio to 1/1000000 on both chains for first leaf (where hi is None)
                cmds[idx] = ("L", (1, 1000000), (1, 1000000), *c[3:])
                break
        verify_tree(PARAMETERS, cmds)

    controls.append(("neg_invalid_width_j_eq_n", neg_invalid_width_j_eq_n))

    # 8. Shrink intercepts by 0.05% with width='H' so j<n passes and u+v > 0 fails directly
    def neg_leaf_inequality_fail():
        p = list(PARAMETERS)
        dm = F(*p[4]) * F(1999, 2000)
        dp = F(*p[5]) * F(1999, 2000)
        p[4] = (dm.numerator, dm.denominator)
        p[5] = (dp.numerator, dp.denominator)
        cmds = [("L", "H", "H", *c[3:]) if c[0] == "L" else c for c in COMMANDS]
        verify_tree(tuple(p), cmds)

    controls.append(("neg_leaf_inequality_fail", neg_leaf_inequality_fail))

    rejected = 0
    for name, fn in controls:
        try:
            fn()
        except VerificationError as exc:
            rejected += 1
            print(f"  [PASS] {name} rejected ({exc})")
        else:
            raise AssertionError(f"Negative control {name} was NOT rejected!")
    return rejected, len(controls)


def main():
    t0 = time.perf_counter_ns()

    counts = Counter(cmd[0] for cmd in COMMANDS)
    require(
        counts == {"A": 2337, "R": 422, "Q": 607, "L": 3367},
        f"unexpected tree node counts: {counts}",
    )

    area, leaf_count, min_margin = verify_tree(PARAMETERS, COMMANDS)
    require(leaf_count == 3367, f"expected 3367 leaves, got {leaf_count}")

    # Strict comparison against previous record [Gu2026]:
    # Gu2026 area > 257574723012771029951990 / 10^24
    gu2026_lb = F(257574723012771029951990, 10 ** 24)
    upper_dec = F(257529976842649, 10 ** 15)
    lower_dec = F(257529976842648, 10 ** 15)
    require(lower_dec < area < upper_dec < gu2026_lb, "area bound comparison failed")
    gain = gu2026_lb - area

    t_main_ns = time.perf_counter_ns() - t0
    print(f"OK  verified {leaf_count} leaves in {fmt_decimal(F(t_main_ns, 10**9), 3)}s")
    print(f"    exact area = {area.numerator}/{area.denominator}")
    print(f"    decimal    = {fmt_decimal(area, 18)}...")
    print(f"    strict UB  < {fmt_decimal(upper_dec, 15)}")
    print(f"    Gu2026 LB  > {fmt_decimal(gu2026_lb, 18)}")
    print(f"    strict gain> {fmt_decimal(gain, 15)}")
    print(f"    min margin = {fmt_decimal(min_margin, 12)}")

    print("Running planted negative controls...")
    rej, total = run_negative_controls()
    t_total_ns = time.perf_counter_ns() - t0
    print(f"OK  negative controls: {rej}/{total} rejected")
    print(f"OK  total runtime: {fmt_decimal(F(t_total_ns, 10**9), 3)}s")


if __name__ == "__main__":
    main()
