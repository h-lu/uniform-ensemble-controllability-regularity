#!/usr/bin/env python3
"""Exact, finite consistency checks for the analytical arguments and figures.

Run with python3 -B checks/algebra.py. This file neither establishes generic
existence nor tests an infinite approximation limit by finite sampling.
"""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import re
import sys

import sympy as sp


ROOT = Path(__file__).resolve().parents[1]
if not __debug__:
    raise RuntimeError("Assertions are required. Run without -O or -OO.")


def equal_matrices(left, right):
    diff = left - right
    assert all(sp.simplify(x) == 0 for x in diff), diff


def check_changes():
    """Adjugate identity for polynomial re-combination and its root test."""
    z, a, b, c, d = sp.symbols("z a b c d")
    poly = sp.Matrix([[z**2 + 2*z, z - 1], [z**3, 2 - z]])
    perturb = sp.Matrix([[a, b], [c, d]])
    equal_matrices(poly * poly.adjugate(), poly.det() * sp.eye(2))
    tau = sp.symbols("tau")
    det_diff = sp.diff((poly + tau*perturb).det(), tau).subs(tau, 0)
    assert sp.expand(det_diff - sp.trace(poly.adjugate()*perturb)) == 0

    # Two exact examples of (I+W* W)^(-1), including complex entries.
    for phase in (sp.Integer(1), sp.I):
        W = sp.Matrix([[1, -2, 3*phase, 0], [phase, 4, 0, -2]])
        u = sp.Matrix([1, 1 + phase, -3, 5])
        v = (sp.eye(4) + W.H*W).inv() * u
        zero = sp.zeros(4, 1)
        equal_matrices((v-u) + W.H*W*v, zero)
        cost = ((v-u).H*(v-u) + (W*v).H*(W*v))[0]
        reduced = ((W*u).H * (sp.eye(2)+W*W.H).inv() * (W*u))[0]
        assert sp.simplify(cost - reduced) == 0
        D = W.H * (sp.eye(2) + W*W.H).inv() * W
        equal_matrices(D, sp.eye(4) - (sp.eye(4)+W.H*W).inv())
    print("PASS  Polynomial adjugate and determinant differential, exact real and complex normalized minima")


def plus(x, y):
    assert len(x) == len(y)
    return tuple(a + b for a, b in zip(x, y))


def times(x, y):
    assert len(x) == len(y)
    return tuple(sum(x[j]*y[k-j] for j in range(k+1))
                 for k in range(len(x)))


def scale(c, x):
    return tuple(c*a for a in x)


def unit_inverse(x):
    assert x[0] != 0
    inverse = [Q(1)/x[0]]
    for k in range(1, len(x)):
        inverse.append(-sum(x[j]*inverse[k-j] for j in range(1, k+1))/x[0])
    return tuple(inverse)


def at_jet(p, x):
    value = (Q(0),)*len(x)
    for coeff in reversed(p):
        value = plus(times(x, value), (coeff,) + (Q(0),)*(len(x)-1))
    return value


def check_jets():
    p = (3, -2, 4, 1, 0, 5, -3, 7, 2)
    q = (-1, 0, 2, -2, 5, 3)
    pq = [0]*(len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            pq[i+j] += a*b

    for length in range(1, 10):
        one = (Q(1),) + (Q(0),)*(length-1)
        zero = (Q(0),)*length
        for z in (Q(3, 2), Q(-1, 2), Q(8, 3)):
            x = tuple([z, Q(1)] + [Q(0)]*length)[:length]
            jp, jq = at_jet(p, x), at_jet(q, x)
            assert times(jp, jq) == at_jet(pq, x)
            assert jp == tuple(sum(comb(j, k)*p[j]*z**(j-k)
                                   for j in range(k, len(p))) for k in range(length))

            # Pull back a jet across w(z)=gamma/(z-pole).
            gamma, pole = Q(5, 7), Q(1, 3)
            w = scale(gamma, unit_inverse(plus(x, scale(-pole, one))))
            predicted = []
            for r in range(length):
                coeff = (p[0] if r == 0 else 0) + sum(
                    p[k]*gamma**k*(-1)**r*comb(k+r-1, r)/(z-pole)**(k+r)
                    for k in range(1, len(p)))
                predicted.append(coeff)
            assert at_jet(p, w) == tuple(predicted)

            # A two-component unimodular column and an exact repair.
            v = (plus(one, plus(x, scale(-z, one))), jq)
            inv = unit_inverse(v[0])
            row = (times(inv, plus(one, scale(-2, v[1]))), scale(2, one))
            assert plus(times(row[0], v[0]), times(row[1], v[1])) == one
            B = (jp, w)
            D = (x, jq)
            residual = plus(times(plus(B[0], D[0]), v[0]),
                            times(plus(B[1], D[1]), v[1]))
            repaired = [plus(plus(B[i], D[i]), scale(-1, times(row[i], residual)))
                        for i in range(2)]
            assert plus(times(repaired[0], v[0]), times(repaired[1], v[1])) == zero

    # The first change can be divided into M short increments.
    eta, M = sp.symbols("eta M", nonzero=True)
    V, H, delta, t = sp.symbols("V H delta t")
    multiplier = 1/(eta*M)
    fixed = H - multiplier*V
    assert sp.expand(fixed + multiplier*(V + t*eta*delta) - H - t*delta/M) == 0
    print("PASS  Jet ring multiplication, inversion and relation repair for lengths 1..9 at 3 rational centers")
    print("PASS  Symbolic two-transition identity including the subdivision into M increments")


def check_thresholds():
    count = 0
    for s in range(25):
        for q in range(s+1):
            for lip in (0, 1):
                t = (s + q + lip)//2
                h, r, e = t+1, s-t+1, t+1-q
                assert q <= t <= s and h > q and r >= 1
                assert t-q <= s-t+lip
                assert (t+1)-q > s-(t+1)+lip
                assert h+r == s+2
                if r == 1:
                    assert h == s+1
                else:
                    assert s-h == r-2
                    assert e-1 >= s-h+lip
                for d in range(1, 11):
                    minimum = d*h+r
                    assert minimum == d*(t+1)+(s-t)+1
                    assert minimum >= d*(q+1)+1
                    if s == 1 and q == 0:
                        assert minimum == (2*d+1 if lip else d+2)
                    count += 1
    print(f"PASS  {count} rank and regularity counts for 0<=q<=s<=24, both endpoint rules, 1<=d<=10")


def check_frames():
    # Example 7.1. The two squared coordinate moduli on the Euclidean
    # unit sphere are t and 1-t. The smaller possible maximum is 1/2.
    t = sp.symbols("t", real=True)
    half = sp.Rational(1, 2)
    assert sp.reduce_inequalities([t < half, 1-t < half], t) == sp.false
    witness = sp.Matrix([1, sp.I])/sp.sqrt(2)
    assert (witness.H*witness)[0] == 1
    assert [sp.Abs(x)**2 for x in witness] == [sp.Rational(1, 2)]*2
    assert r"K(U,1/\sqrt{2})" in (ROOT/"sections/critical.tex").read_text()
    print("PASS  Two scalar evaluations with Euclidean domain, maximum range norm and sharp factor 1/sqrt(2)")

    # Rows 1,2 and 3,4 of two transposed rotations, in that order.
    c1, s1, c2, s2 = sp.symbols("c1 s1 c2 s2")
    rows = sp.Matrix([[c1, 0, s1, 0], [0, 1, 0, 0],
                      [-s2, 0, c2, 0], [0, 0, 0, 1]])
    assert sp.expand(rows.det() - c1*c2 - s1*s2) == 0

    # A small constant-input instance under the change of state.
    V = sp.Matrix([[1, 0], [1, 1], [1, 2], [1, 3]])
    B = V + sp.Matrix([[0, 1], [2, 0], [1, 1], [-1, 0]])/37
    left = (V.T*V).inv()*V.T
    S = sp.eye(4) + (B-V)*left
    assert S.det() != 0 and S*V == B
    A = sp.diag(sp.Matrix([[-2, -1], [1, -2]]),
                sp.Matrix([[-4, -1], [1, -4]]))
    change = S.inv()*A*S
    for j in range(8):
        assert S*change**j*V == A**j*B
    print("PASS  Real orientation determinant and constant-input similarity through power 7")


def parse_knots():
    source = (ROOT/"sections/interval.tex").read_text()
    fragment = source.split(r"\label{eq:folds}", 1)[1].split(r"\end{equation}", 1)[0]
    table = []
    for key in ("f", "h"):
        entries = re.search(r"^\s*" + key + r"&([0-9/&]+)", fragment, re.M)
        assert entries, key
        table.append(tuple(Q(value) for value in entries.group(1).split("&")))
    return table


def roots(data, y):
    hits = set()
    for i, (a, b) in enumerate(zip(data, data[1:])):
        assert a != b
        if min(a, b) <= y <= max(a, b):
            hits.add(i + (y-a)/(b-a))
    return sorted(hits)


def check_figure():
    f, h = parse_knots()
    assert len(f) == len(h) == 7
    picture = (ROOT/"figures/gap.tex").read_text()
    for color, values in (("curveblue", f), ("curveorange", h)):
        line = re.search(r"\\draw\[" + color + r",[^]]+\]\s*([^;]+);", picture)
        assert line
        pts = re.findall(r"\(([0-9.]+),([0-9.]+)\)", line.group(1))
        assert [(Q(x), Q(y)) for x, y in pts] == list(enumerate(values))
    assert all(a > b for a, b in zip(f[1:-1], h[1:-1]))
    assert f[0] == h[0] == 0 and f[-1] == h[-1] == 1
    assert roots(f, Q(1)) == [2, 4, 6] and roots(h, Q(0)) == [0, 2, 4]
    assert roots(f, Q(0)) == [0] and roots(h, Q(1)) == [6]

    levels = sorted(set(f+h))
    tests = sorted(levels[1:-1] + [(a+b)/2 for a, b in zip(levels, levels[1:])])
    counts = []
    for y in tests:
        n, m = len(roots(f, y)), len(roots(h, y))
        assert n+m <= 6 and min(n, m) == 1
        if y < Q(1, 4):
            assert (n, m) == (1, 5)
        if y > Q(3, 4):
            assert (n, m) == (5, 1)
        if Q(1, 4) < y < Q(3, 4):
            assert (n, m) == (1, 1)
        counts.append(f"{y}=({n},{m})")
    at = Q(7, 8)
    dots = re.search(r"\\foreach \\x in \{([0-9.,]+)\}\s*\{\s*\\fill\[curveblue\] "
                     r"\(\\x,([0-9.]+)\)", picture)
    square = re.search(r"\\fill\[curveorange\] \(([0-9.]+),([0-9.]+)\)", picture)
    assert dots and square
    assert Q(dots.group(2)) == Q(square.group(2)) == at
    assert [Q(x) for x in dots.group(1).split(",")] == roots(f, at)
    assert [Q(square.group(1))] == roots(h, at)
    print("PASS  Gap source table, both plotted polylines, fold nodes and all marked intersections")
    print("      Interior test levels and counts " + " ".join(counts))


def check_gap_algebra():
    a, b, kappa = sp.symbols("a b kappa")
    A = sp.Matrix([[a, kappa*(a-b)], [0, b]])
    Pa = sp.Matrix([[1, kappa], [0, 0]])
    Pb = sp.eye(2) - Pa
    equal_matrices(Pa*Pa, Pa)
    equal_matrices(Pb*Pb, Pb)
    equal_matrices(Pa*Pb, sp.zeros(2))
    equal_matrices(A, a*Pa + b*Pb)
    for t in range(7):
        equal_matrices(A**t, a**t*Pa + b**t*Pb)
    equal_matrices(sp.Matrix([[1, kappa]])*A, sp.Matrix([[a, kappa*a]]))
    eps, lam = sp.symbols("epsilon lambda", nonzero=True)
    k, delta, g, L, R = sp.symbols("k delta gamma L R", nonzero=True)
    cost = delta/(k*eps)
    rho = lam*cost
    component = cost*g*(lam*R + kappa*eps*(R - L))
    assert sp.simplify(component.subs(kappa, k/delta) - g*(R - L + rho*R)) == 0
    z = sp.symbols("z")
    inv_weight = sp.exp(4/(1-z**2) - 4).series(z, 0, 5).removeO().expand()
    assert inv_weight.coeff(z, 4) == 12
    print("PASS  Triangular projections, divided differences through power 6 and the reciprocal-weight coefficient")

    # A finite partition identity checks signs, scaling and endpoint terms.
    # The actual Cantor gaps need not be adjacent. The convergence proof
    # for their infinite product is analytical and is not replaced here.
    factors = [Q(i % 4, i*i + 3) for i in range(1, 14)]
    knots = [Q(j*j, len(factors)**2) for j in range(len(factors)+1)]
    totals = [Q(0) for _ in range(10)]
    gamma = Q(1)
    for l, r, rho in zip(knots, knots[1:], factors):
        for power in range(len(totals)):
            totals[power] += gamma*((r**power - l**power) + rho*r**power)
        gamma *= 1+rho
    for power, val in enumerate(totals):
        assert val + knots[0]**power - gamma*knots[-1]**power == 0
    print("PASS  Signed finite product jumps on 13 adjacent cells for degrees 0..9")


if __name__ == "__main__":
    print(f"Exact checks with Python {sys.version.split()[0]} and SymPy {sp.__version__}")
    check_changes()
    check_jets()
    check_thresholds()
    check_frames()
    check_figure()
    check_gap_algebra()
    print("All finite checks passed. No infinite-dimensional conclusion is inferred by extrapolation.")

