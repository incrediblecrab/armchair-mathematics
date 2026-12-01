```python
import json
import time
from fractions import Fraction
from math import comb

DEADLINE = time.monotonic() + 870


def tick():
    if time.monotonic() >= DEADLINE:
        raise TimeoutError


# Strict reading: d and pi are fixed first. To refute the claim for one such
# pair, we must defeat EVERY fixed real epsilon > 0 and EVERY admissible
# sequence k(n). No finite collection of deck histograms can do that.
def search_certificate(d):
    # Write n=q*k+r, 0<=r<k. Take the M=q^d disjoint windows with starts
    # 1+i*k on each axis, 0<=i<q. Their S=(q*k)^d cells have entropy S*h,
    # h=H(pi). Given D, a rank in its sorted list of L=(n-k+1)^d oriented
    # cards specifies each window, even with duplicates. Thus their joint
    # conditional entropy is <= M*log L, and H(D) >= S*h-M*log L.
    #
    # L<=n^d and the threshold give M*log L <= S*h/(1+epsilon).
    # It suffices to certify C*S >= n^d: discarding the fringe then costs
    # only a constant factor and requires no asymptotic rounding estimate.
    #
    # z=q*k-r > 0 since k<=n. Search by coefficient positivity in r,z:
    # C*S - n^d = C*(r+z)^d - (2*r+z)^d.
    for c in range(1, (1 << d) + 1):
        tick()
        for j in range(d + 1):
            tick()
            if comb(d, j) * (c - (1 << j)) < 0:
                break
        else:
            return c
    return None


def verify_from_definition(d, law, c):
    if d != 2 or len(law) != 2 or not isinstance(c, int) or c <= 0:
        return False
    p, q = map(Fraction, law)
    if p <= 0 or q <= 0 or p == q or p + q != 1:
        return False

    # With natural logs, A=exp(m*H(pi)) is rational for this law.
    m = p.denominator
    A = Fraction(1)
    for prob in (p, q):
        tick()
        weight = m * prob
        if weight.denominator != 1:
            return False
        A *= (1 / prob) ** weight.numerator
    if A <= 1:
        return False

    # Independent probability proof. Put N=n^2, M=floor(n/k)^2, S=M*k^2.
    # Let U be the cells outside the M disjoint windows. For a grid x set
    # Z(x) = P(D=D(x))*P_U(x_U) / (L^M * P_X(x)).
    # For fixed deck t and fixed outside colors y, at most L^M grids have
    # (D,x_U)=(t,y): each of the M oriented arrays must belong to t, and
    # their ordered contents together with y determine x. Consequently,
    # summing P_X(x)*Z(x) first by t,y gives E[Z] <= sum_t P(t) sum_y P_U(y)=1.
    # Jensen gives E[log Z]<=0. By the defining entropy sums and the iid law,
    # H(D) >= N*h - (N-S)*h - M*log L.
    #
    # In units of S*h the right side is R-(R-1)-u*v, where R=N/S,
    # u=1/(1+epsilon), v=log L/(u*k^2*h). The threshold gives 0<=v<=1.
    # R=(1+a)(1+b), with a=b=(n mod k)/(floor(n/k)*k) in [0,1].
    # Verify C*[R-(R-1)-u*v] >= R*(1-u) on the entire four-variable box:
    # the difference is affine in each variable separately, so its vertex
    # values suffice by successive linear interpolation. This is not sampling
    # n or epsilon. At vertices we can exponentiate exactly with base A>1.
    for mask in range(16):
        tick()
        a, b, u, v = ((mask >> i) & 1 for i in range(4))
        R = (1 + a) * (1 + b)
        deck_lower = A**R / (A ** (R - 1) * A ** (u * v))
        if deck_lower**c < A ** (R * (1 - u)):
            return False
    return True


def search():
    # Least dimension and alphabet size first, then least common denominator;
    # color relabeling does not change deck entropy.
    d = 2
    for den in range(2, 4):
        tick()
        for num in range(1, den // 2 + 1):
            tick()
            p = Fraction(num, den)
            if p.denominator != den or p == 1 - p:
                continue
            law = [str(p), str(1 - p)]
            c = search_certificate(d)
            if c is None:
                continue
            if not verify_from_definition(d, law, c):
                raise ArithmeticError("independent probability certificate rejected")

            return {
                "status": "counterexample",
                "checked": (
                    f"d=2, pi=({','.join(law)}); all real epsilon>0 and all "
                    "integers n>=1, 1<=k<=n satisfying "
                    "k^2*H(pi)>=(1+epsilon)*log(n^2), by uniform certificate"
                ),
                "witness": {
                    "d": d,
                    "pi": law,
                    "window_starts": "(1+i*k,1+j*k), 0<=i,j<floor(n/k)",
                    "lower_bound_on_H(D)/n^2": f"epsilon*H(pi)/({c}*(1+epsilon))",
                },
                "note": "For each fixed positive epsilon the verified lower bound is positive and independent of n and k.",
            }
    return {
        "status": "none_found",
        "checked": "d=2, nonuniform positive binary laws of denominator <=3 up to relabeling, coefficient certificates C=1..4",
        "witness": None,
        "note": "No uniform certificate was found in the searched family.",
    }


if __name__ == "__main__":
    try:
        result = search()
    except TimeoutError:
        result = dict(status="none_found", checked="No completed uniform certificate",
                      witness=None, note="The time budget expired before verification finished.")
    except Exception as exc:
        result = dict(status="error", checked="No independently verified range",
                      witness=None, note=f"Search failed with {type(exc).__name__}: {exc}.")
    print(json.dumps(result, separators=(",", ":")))
```
