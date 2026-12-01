import json
import sys
from math import gcd, prod


def cpet_certificate(a, b):
    if b < 2 or a != b + 3:
        raise ValueError("certificate requires a = b + 3 and b >= 2")

    # With at least three 1s, or both a 1 and a 2, use them to detach
    # both short legs. The remaining graph is a path, admitting every type.
    # Otherwise, if there is a 2 or there are two 1s, detach the length-2
    # leg using those parts. This leaves a hub packet of size h=2.
    # With just one 1 and no 2, detach the leaf (h=3); with neither, h=4.
    #
    # Keep the hub packet together. In a line of b + h + a positions,
    # an ordering of residual parts works if its partial sums avoid
    # I = [b+1, b+h-1]: then the block containing the packet is connected.
    # Residual parts are >=2 for h=2 and >=3 otherwise. Thus at most one
    # partial sum hits I. If every ordering hits, the hit rank r is fixed:
    # an adjacent swap changes only one partial sum. Consequently EVERY
    # r-subset sum lies in I, with 0 < r < the number k of residual parts.
    #
    # For h=2, I is a singleton. Exchanging any two parts across the
    # boundary shows all parts are equal, of size dividing this gcd.
    g = gcd(a + b + 2, b + 1)

    candidates = []
    for h in (3, 4):
        N = a + b + h
        # Averaging the r-subset sums gives r*N/k <= max(I) < N/2.
        # For S the sum of the r smallest parts, this implies
        # 3*(k-2*r) <= N-2*S <= N-2*(b+1) = h+1 <= 5.
        # Hence k=2*r+1. Pairing the extremes around the median m gives
        # N-2*S = m + sum(abs(x-m)). In particular N=k*m+drift with
        # |drift| <= h+1-m; for m=3 all deviations are nonnegative.
        for m in range(3, h + 2):
            budget = h + 1 - m
            low = 0 if m == 3 else -budget
            for drift in range(low, budget + 1):
                k, rem = divmod(N - drift, m)
                if rem == 0 and k >= 3 and k % 2 == 1:
                    candidates.append((h, m, drift, k))
    return g, candidates


def sign(j):
    return -1 if j % 2 else 1


def coefficient(legs):
    # Set e2=1, e3=u, all other positive-index e_i=0, and u^2=0.
    # By homogeneity [u] is exactly the requested coefficient.
    # In the tree edge-subset formula, a component of size d contributes
    # (-1)^(d-1)*p_d. These weights have series F=x*E'/E, where
    # E=1+x^2+u*x^3, by the logarithmic derivative of prod_i(1+x_i*x).
    # Path cuts are compositions, so their series is P=1/(1-F). Thus
    # P_0=1, P_1=0, P_(2j)=2 and P_(2j+1)=(4j-1)*u for j>=1.
    if sum(L % 2 for L in legs) != 2:
        raise ValueError("this coefficient formula needs exactly two odd legs")
    n = 1 + sum(legs)
    k = (n - 3) // 2

    # Beyond the hub component, each leg leaves a path tail of length
    # 2j or 2j+1, possibly empty. U,V are the signed zeroth and first
    # j-moments of the even tails; W is the signed [u] sum of odd tails.
    U, V, W = [], [], []
    for L in legs:
        m, r = L // 2, (L - 1) // 2
        U.append(sign(m))                        # 1 + sum_{j=1}^m 2*(-1)^j
        V.append(sign(m) * (m + m % 2))          # sum 2*j*(-1)^j
        W.append(sign(r) * (2*r + r % 2))        # sum_{j=1}^r (4*j-1)*(-1)^j

    # With all tails even, the hub size d=n-2*sum(j) is >=3 and its
    # weight from F is d*(-1)^(k-sum(j))*u. With one odd tail the hub
    # weight is 2*(-1)^(k-sum(j)); two odd tails vanish modulo u^2.
    p = prod(U)
    return sign(k) * (n*p + 2*sum(
        (w - v) * (p // s) for s, v, w in zip(U, V, W)
    ))


def main(t):
    if t < 0:
        raise ValueError("t must be nonnegative")
    b = 60*t + 12
    legs = (b + 3, b, 2, 1)
    n = 1 + sum(legs)
    g, candidates = cpet_certificate(legs[0], b)
    if g != 1 or candidates:
        raise ArithmeticError(f"CPET not certified: gcd={g}, candidates={candidates}")

    c = coefficient(legs)
    leaves = legs.count(1)
    print(json.dumps({
        "violates": len(legs) == 4 and leaves < 2 and n % 2 == 1 and c >= 0,
        "parameters": f"t={t}, n={n}",
        "value": (f"CPET (gcd={g}, residual median candidates={len(candidates)}); "
                  f"unique degree-4 vertex has {leaves} leaf neighbor; "
                  f"[e_(3,2^{(n-3)//2})]X={c}"),
        "construction": (f"Take four paths of edge lengths {legs}. Identify one "
                         "endpoint of each as a common hub; all other vertices "
                         "are distinct and there are no other edges.")
    }))


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 10**12)
