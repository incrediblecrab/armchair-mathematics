#!/usr/bin/env python3
"""Gate for results/ball-growth-concavity (A. Gournay, arXiv:2610.16834v1, Question 6.9).

Question 6.9: assume G is a group of exponential growth. Is the function n -> H_0(P^(2n)) concave? In other words, is the
function n -> ln|B_(2n)| (where B_n are the balls of radius n) concave?   (H_0(mu) = ln|supp mu|; for P lazy with support
S u {e}, supp P^n = B_n, page 18.)

Witness: G = Z/3 * Z/5 = <x, y | x^3, y^5>, S = {x, x^2, y, y^4}: |B_14| = 576071, |B_16| = 3271239, |B_18| = 18575943 and
|B_14| |B_18| - |B_16|^2 = 57464832 > 0, so ln|B_(2n)| is not concave at n = 8.
Standard library only, exact integers. Ball sizes three ways: (A) counting free-product normal forms by last syllable,
(B) the free-product growth series 1/f = 1/f_A + 1/f_B - 1, (C) breadth-first search of the Cayley graph (radius <= 12).
Then planted defects. Exit 0 only if every check passes.
"""
import sys
from collections import deque

OK = []


def check(name, cond):
    OK.append(bool(cond))
    print(("PASS  " if cond else "FAIL  ") + name, flush=True)


R = 60  # radii computed by methods A and B


def spheres_normal_forms(R):
    """Method A. Elements of Z/3 * Z/5 are alternating words of nontrivial syllables x^a (a = 1, 2) and y^b (b = 1..4);
    with S = {x, x^-1, y, y^-1} the length is the sum of syllable lengths: 1 for x, x^2; 1 for y, y^4; 2 for y^2, y^3."""
    e = [1] + [0] * R
    X = [0] * (R + 1)  # length n, last syllable a power of x
    Y = [0] * (R + 1)  # length n, last syllable a power of y
    for n in range(1, R + 1):
        X[n] = 2 * (e[n - 1] + Y[n - 1])
        Y[n] = 2 * (e[n - 1] + X[n - 1]) + (2 * (e[n - 2] + X[n - 2]) if n >= 2 else 0)
    return [e[n] + X[n] + Y[n] for n in range(R + 1)]


def series_div(num, den, R):
    out = []
    num = list(num) + [0] * (R + 1)
    for n in range(R + 1):
        c = num[n] - sum(den[j] * out[n - j] for j in range(1, min(n, len(den) - 1) + 1))
        out.append(c // den[0])
    return out


def series_mul(a, b, R):
    return [sum(a[i] * b[n - i] for i in range(n + 1) if i < len(a) and n - i < len(b)) for n in range(R + 1)]


def spheres_free_product(fA, fB, R):
    """Method B. Growth series of a free product: 1/f = 1/f_A + 1/f_B - 1, i.e. f = f_A f_B / (f_A + f_B - f_A f_B)."""
    pad = lambda p: list(p) + [0] * (R + 1 - len(p))
    A, Bs = pad(fA), pad(fB)
    AB = series_mul(A, Bs, R)
    den = [A[i] + Bs[i] - AB[i] for i in range(R + 1)]
    return series_div(AB, den, R)


def spheres_bfs(R):
    """Method C. Breadth-first search; an element is a reduced tuple of (factor, exponent) syllables."""
    order = {"x": 3, "y": 5}
    gens = [("x", 1), ("x", 2), ("y", 1), ("y", 4)]

    def mult(w, g):
        f, a = g
        if w and w[-1][0] == f:
            e = (w[-1][1] + a) % order[f]
            return w[:-1] + (((f, e),) if e else ())
        return w + ((f, a),)

    dist = {(): 0}
    q = deque([()])
    counts = [0] * (R + 1)
    counts[0] = 1
    while q:
        w = q.popleft()
        if dist[w] == R:
            continue
        for g in gens:
            v = mult(w, g)
            if v not in dist:
                dist[v] = dist[w] + 1
                counts[dist[v]] += 1
                q.append(v)
    return counts


def balls(spheres):
    out, s = [], 0
    for x in spheres:
        s += x
        out.append(s)
    return out


def concavity_failures(b, nmax):
    """n with ln b(2n) not concave at n: b(2n-2) b(2n+2) > b(2n)^2."""
    return [n for n in range(1, nmax + 1) if b[2 * n - 2] * b[2 * n + 2] > b[2 * n] ** 2]


def main():
    sA = spheres_normal_forms(R)
    sB = spheres_free_product([1, 2], [1, 2, 2], R)
    sC = spheres_bfs(12)
    check("sphere sizes: normal-form count equals the free-product growth series for radii 0..%d" % R, sA == sB)
    check("sphere sizes: breadth-first search of the Cayley graph agrees for radii 0..12", sC == sA[:13])
    b = balls(sA)
    print("      |B_n| for n = 0..20:", b[:21])
    check("|B_14| = 576071, |B_16| = 3271239, |B_18| = 18575943", (b[14], b[16], b[18]) == (576071, 3271239, 18575943))
    check("|B_14| |B_18| - |B_16|^2 = 57464832 > 0, so n -> ln|B_2n| is not concave at n = 8", b[14] * b[18] - b[16] ** 2 == 57464832)
    fails = concavity_failures(b, R // 2 - 1)
    print("      n in 1..%d where ln|B_2n| fails concavity:" % (R // 2 - 1), fails)
    check("over n = 1..29, concavity of ln|B_2n| fails exactly at n = 8, 9, 10, 15, 16, 17, 18, 22, 23, 24, 25",
          fails == [8, 9, 10, 15, 16, 17, 18, 22, 23, 24, 25])
    check("exponential growth: |B_(n+1)| > 2 |B_n| for every n = 1..%d" % (R - 1), all(b[n + 1] > 2 * b[n] for n in range(1, R)))

    # context: Machi's example cited by the paper, Z/2 * Z/3 with S = {s, t, t^-1}
    m = balls(spheres_free_product([1, 1], [1, 2], R))
    odd = [n for n in range(1, R - 1) if m[n - 1] * m[n + 1] > m[n] ** 2]
    print("      context, Z/2 * Z/3 with {s, t, t^-1}: n in 1..%d where ln|B_n| fails concavity: %s" % (R - 2, odd))
    check("context: in Machi's example Z/2 * Z/3 with {s, t, t^-1}, ln|B_n| fails concavity at every even n from 6 to 58 and nowhere else in 1..58",
          odd == list(range(6, 59, 2)))
    check("context: in Machi's example, ln|B_2n| is concave for n = 1..%d (so that example does not answer the question)" % (R // 2 - 1),
          concavity_failures(m, R // 2 - 1) == [])

    # ---- planted defects
    F2 = [2 * 3 ** n - 1 for n in range(R + 1)]
    F2s = [F2[0]] + [F2[n] - F2[n - 1] for n in range(1, R + 1)]
    check("plant: the free group F_2 (|B_n| = 2 3^n - 1) shows no concavity failure, and the growth series of Z * Z reproduces it",
          concavity_failures(F2, R // 2 - 1) == [] and spheres_free_product([1, 2] + [2] * R, [1, 2] + [2] * R, R) == F2s)
    bumped = list(b)
    bumped[16] += 9
    check("plant: raising |B_16| by 9 removes the failure at n = 8 (the margin is small but exact)", 8 not in concavity_failures(bumped, 9))
    wrong = spheres_free_product([1, 2], [1, 4], 12)
    check("plant: giving y^2 and y^3 length 1 (a different generating set) disagrees with the Cayley graph search", wrong != sC)

    print("%d of %d checks passed" % (sum(OK), len(OK)))
    print("ALL CHECKS PASSED" if all(OK) else "SOME CHECK FAILED")
    return 0 if all(OK) else 1


if __name__ == "__main__":
    sys.exit(main())
