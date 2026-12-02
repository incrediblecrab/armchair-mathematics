#!/usr/bin/env python3
"""Gate for results/q-binomial-double-quotient (M. Mirzavaziri, D. Yaqubi, arXiv:2610.19249v1, Problem 7.2).

Problem 7.2: characterize the quadruples (N, k, a, b) for which [N k]_q / ([a]_q [b]_q) is a polynomial whose only
negative coefficients are -1 at q^1 and at q^(D-1). In particular, is this always the case when [N k]_q / [a]_q is
weakly increasing from q^1 to its middle coefficient?   ([n]_q = 1 + q + ... + q^(n-1); [N k]_q the Gaussian polynomial.)

Witness (N, k, a, b) = (30, 3, 7, 10): U = [30 3]_q/[7]_q is a polynomial of degree 75, weakly increasing from q^1 to its
middle; P = U/[10]_q is a polynomial of degree D = 66 whose negative coefficients are -1 at q^1, q^11, q^55, q^65.
Standard library only, exact integers. Gaussian polynomial twice (q-Pascal recursion; product of (1-q^(N-j))/(1-q^(j+1))
by exact division), quotients twice (long division by [n]_q; multiplication by 1-q then division by 1-q^n via the
recurrence u_t = v_t + u_(t-n)). Then planted defects. Exit 0 only if every check passes.
"""
import sys

OK = []


def check(name, cond):
    OK.append(bool(cond))
    print(("PASS  " if cond else "FAIL  ") + name, flush=True)


N, K, A, B = 30, 3, 7, 10


def trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


# ---------------------------------------------------------------- method A
def gauss_pascal(n, k):
    """[n k]_q via [n k] = [n-1 k-1] + q^k [n-1 k]."""
    table = {(0, 0): [1]}
    for m in range(1, n + 1):
        for j in range(0, min(m, k) + 1):
            left = table.get((m - 1, j - 1), [0]) if j >= 1 else [0]
            right = table.get((m - 1, j), [0]) if j <= m - 1 else [0]
            out = [0] * max(len(left), len(right) + j)
            for i, c in enumerate(left):
                out[i] += c
            for i, c in enumerate(right):
                out[i + j] += c
            table[(m, j)] = trim(out)
    return table[(n, k)]


def long_divide(num, den):
    """Exact long division of integer polynomials with monic-at-top den; returns (quotient, remainder)."""
    num = list(num)
    dq = len(den) - 1
    if len(num) - 1 < dq:
        return [0], trim(num)
    q = [0] * (len(num) - dq)
    for t in range(len(num) - 1 - dq, -1, -1):
        c = num[t + dq] // den[-1]
        if c * den[-1] != num[t + dq]:
            return None, None
        q[t] = c
        for i, d in enumerate(den):
            num[t + i] -= c * d
    return trim(q), trim(num[:dq] if dq else [0])


def qint(n):
    return [1] * n


# ---------------------------------------------------------------- method B
def mul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return r


def divide_by_one_minus_qn(v, n):
    """u with (1 - q^n) u = v, by u_t = v_t + u_(t-n); returns u and whether the division is exact."""
    u = [0] * len(v)
    for t in range(len(v)):
        u[t] = v[t] + (u[t - n] if t >= n else 0)
    deg = len(v) - 1 - n
    exact = deg >= 0 and all(x == 0 for x in u[deg + 1:])
    return trim(u[:deg + 1]) if exact else None, exact


def gauss_product(n, k):
    """prod_(j<k) (1 - q^(n-j)) / prod_(j<k) (1 - q^(j+1)), dividing one factor at a time."""
    num = [1]
    for j in range(k):
        f = [0] * (n - j + 1)
        f[0], f[n - j] = 1, -1
        num = mul(num, f)
    for j in range(k):
        num, exact = divide_by_one_minus_qn(num, j + 1)
        assert exact
    return trim(num)


def quotient_B(v, n):
    """v / [n]_q = v (1 - q) / (1 - q^n)."""
    w = mul(v, [1, -1])
    return divide_by_one_minus_qn(w, n)


def weakly_increasing_to_middle(u):
    deg = len(u) - 1
    return all(u[t] <= u[t + 1] for t in range(1, deg // 2)), deg // 2


def negatives(p):
    return [(e, c) for e, c in enumerate(p) if c < 0]


def main():
    g_a = gauss_pascal(N, K)
    g_b = gauss_product(N, K)
    check("[30 3]_q: q-Pascal recursion and the product formula agree (degree 81, value 4060 at q = 1)",
          g_a == g_b and len(g_a) - 1 == 81 and sum(g_a) == 4060)

    u_a, r1 = long_divide(g_a, qint(A))
    u_b, ex1 = quotient_B(g_b, A)
    check("U = [30 3]_q/[7]_q is a polynomial (zero remainder; exact division the other way too), degree 75",
          r1 == [0] and ex1 and u_a == u_b and len(u_a) - 1 == 75)
    check("U is reciprocal and u_0 = 1, u_1 = 0", u_a == u_a[::-1] and u_a[0] == 1 and u_a[1] == 0)
    inc, mid = weakly_increasing_to_middle(u_a)
    check("U is weakly increasing from q^1 to its middle coefficient q^%d (and u_37 = u_38 by symmetry)" % mid,
          inc and mid == 37 and u_a[37] == u_a[38])
    check("u_10 = u_11 = 3 (the coefficients of q^b and q^(b+1) are equal, so the paper's Lemma 4.1 does not apply)",
          u_a[10] == u_a[11] == 3)
    print("      U coefficients q^0..q^37:", u_a[:38])

    p_a, r2 = long_divide(u_a, qint(B))
    p_b, ex2 = quotient_B(u_b, B)
    D = len(p_a) - 1
    check("P = U/[10]_q is a polynomial (both methods), degree D = 66", r2 == [0] and ex2 and p_a == p_b and D == 66)
    p_c, r3 = long_divide(g_a, mul(qint(A), qint(B)))
    check("P equals [30 3]_q divided by [7]_q[10]_q in one step", r3 == [0] and p_c == p_a)
    neg = negatives(p_a)
    print("      negative coefficients of P:", neg)
    check("the negative coefficients of P are exactly -1 at q^1, q^11, q^55, q^65", neg == [(1, -1), (11, -1), (55, -1), (65, -1)])
    check("so P does not have only -1 at q^1 and q^(D-1) = q^65, though U meets the hypothesis: the answer to the 'in particular' question is no",
          inc and neg != [(1, -1), (D - 1, -1)])

    # ---- planted defects
    bad = list(u_a)
    bad[20] -= 5
    check("plant: the monotonicity test rejects U with u_20 lowered by 5", not weakly_increasing_to_middle(bad)[0])
    _, rem = long_divide([1, 1, 2, 1, 1], qint(4))
    check("plant: [4 2]_q = 1+q+2q^2+q^3+q^4 is not divisible by [4]_q, and both divisions say so",
          gauss_pascal(4, 2) == [1, 1, 2, 1, 1] and rem != [0] and not quotient_B([1, 1, 2, 1, 1], 4)[1])
    bad_p = list(p_a)
    bad_p[30] = -1
    check("plant: the sign-pattern test sees an extra -1 at q^30", negatives(bad_p) != neg)
    check("plant: [6 3]_q = 1+q+2q^2+3q^3+3q^4+3q^5+3q^6+2q^7+q^8+q^9 by both Gaussian methods",
          gauss_pascal(6, 3) == gauss_product(6, 3) == [1, 1, 2, 3, 3, 3, 3, 2, 1, 1])

    print("%d of %d checks passed" % (sum(OK), len(OK)))
    print("ALL CHECKS PASSED" if all(OK) else "SOME CHECK FAILED")
    return 0 if all(OK) else 1


if __name__ == "__main__":
    sys.exit(main())
