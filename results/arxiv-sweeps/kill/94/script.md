```python
import itertools
import json
import time

DEADLINE = time.monotonic() + 840
V = range(4)
EDGES = tuple(itertools.combinations(V, 2))


class DeadlineReached(Exception):
    pass


def poll():
    if time.monotonic() >= DEADLINE:
        raise DeadlineReached


def adjacency(edges):
    a = [[0] * 4 for _ in V]
    for i, j in edges:
        if not (0 <= i < j < 4) or a[i][j]:
            raise ValueError("Invalid edge in a four-vertex simple graph")
        a[i][j] = a[j][i] = 1
    return a


def code(a, p):
    return sum(a[p[i]][p[j]] << k for k, (i, j) in enumerate(EDGES))


def canonical(a):
    best = code(a, V)
    for p in itertools.permutations(V):
        poll()
        best = min(best, code(a, p))
    return best


def det(a):
    poll()
    if not a:
        return 1
    return sum((-1)**j * v * det([r[:j] + r[j+1:] for r in a[1:]])
               for j, v in enumerate(a[0]) if v)


def largest(a, sign, d):
    # Enclose d * lambda_max(sign*A). All adjacency eigenvalues lie in [-3,3].
    lo, hi = -4*d, 4*d
    while hi - lo > 1:
        poll()
        u = (lo + hi) // 2
        b = [[u*(i == j) - sign*d*a[i][j] for j in V] for i in V]
        # Sylvester: uI - sign*d*A is positive definite iff u is above the root.
        if all(det([r[:k] for r in b[:k]]) > 0 for k in range(1, 5)):
            hi = u
        else:
            lo = u
    return lo, hi


def score(a, d):
    # CP_2 has ordered spectrum (2,0,0,-2); tr(A^2) is twice the edge count.
    lo, hi = largest(a, 1, d)
    neg_lo, neg_hi = largest(a, -1, d)
    offset = d * (8 + sum(map(sum, a)))
    return offset - 4*(hi + neg_hi), offset - 4*(lo + neg_lo)


# A distance difference is an algebraic integer. CP_2 has integral spectrum,
# so two quartic splitting fields suffice, of joint degree at most (4!)^2.
# Every conjugate of each distance is still a sum of four squares in [0,36].
# Thus a nonzero difference has magnitude >= 1/GAP_DEN by its integer norm.
GAP_DEN = 144**575


def compare(a, b):
    d = 16
    while True:
        poll()
        al, ah = score(a, d)
        bl, bh = score(b, d)
        if ah < bl:
            return -1
        if al > bh:
            return 1
        if max(ah - bl, bh - al) * GAP_DEN < d:
            return 0
        d *= d


# Independent verifier: recover characteristic polynomials by Newton's
# identities, isolate every ordered eigenvalue, and sum the defining squares.
def charpoly(a):
    b = [[int(i == j) for j in V] for i in V]
    traces, coeff = [0], [1]
    for k in range(1, 5):
        poll()
        b = [[sum(b[i][h]*a[h][j] for h in V) for j in V] for i in V]
        traces.append(sum(b[i][i] for i in V))
        q, r = divmod(-sum(coeff[k-i]*traces[i] for i in range(1, k+1)), k)
        if r:
            raise ArithmeticError("Nonintegral characteristic coefficient")
        coeff.append(q)
    return coeff


def spectrum(coeff, d):
    scaled = [c*d**i for i, c in enumerate(coeff)]
    result = []
    for rank in V:  # Descending, with multiplicity.
        lo, hi = -4*d, 4*d
        while hi - lo > 1:
            poll()
            u = (lo + hi) // 2
            q = scaled.copy()
            # Translate d^4 p(x/d) by u via repeated synthetic division.
            for end in range(4, 0, -1):
                for j in range(1, end + 1):
                    q[j] += u*q[j-1]
            # For a real-rooted polynomial Descartes' count is exact.
            signs = [v > 0 for v in q if v]
            above = sum(x != y for x, y in zip(signs, signs[1:]))
            if above > rank:
                lo = u
            else:
                hi = u
        result.append((lo, hi))
    return result


def squared_distance(a, b):
    lo = hi = 0
    for (al, ah), (bl, bh) in zip(a, b):
        poll()
        l, r = al - bh, ah - bl
        lo += 0 if l <= 0 <= r else min(l*l, r*r)
        hi += max(l*l, r*r)
    return lo, hi


def verify(w):
    if w["n"] != 2 or w["vertices"] != list(V):
        raise ValueError("Witness order is outside the searched case")
    h = adjacency(w["edges"])
    cp = [[int(i//2 != j//2) for j in V] for i in V]
    ref = [r[:] for r in cp]
    ref[0][2] = ref[2][0] = 0
    for p in itertools.permutations(V):
        poll()
        for other in (cp, ref):
            if all(h[i][j] == other[p[i]][p[j]] for i, j in EDGES):
                raise ValueError("Witness is isomorphic to CP_2 or its edge deletion")

    polys = [charpoly(a) for a in (cp, ref, h)]
    d = 16
    while True:
        poll()
        x, y, z = [spectrum(p, d) for p in polys]
        rl, rh = squared_distance(x, y)
        hl, hh = squared_distance(x, z)
        if hh < rl:
            return "The independently verified witness has strictly smaller squared spectral distance than CP_2 minus an edge."
        if hl > rh:
            raise ArithmeticError("Direct verification rejected the witness")
        if max(hh - rl, rh - hl) * GAP_DEN < d*d:
            return "The independently verified nonisomorphic witness ties CP_2 minus an edge."


        d *= d


def main():
    done = compared = 0
    witness = None
    try:
        # No n was previously checked. Start at n=2, with no connectedness
        # restriction; strictly read, uniqueness is also refuted by a tie.
        cp = adjacency((i, j) for i, j in EDGES if i//2 != j//2)
        ref = [r[:] for r in cp]
        ref[0][2] = ref[2][0] = 0
        skip = (canonical(cp), canonical(ref))
        best, rival = ref, None
        for m in range(7):
            for edges in itertools.combinations(EDGES, m):
                poll()
                a = adjacency(edges)
                c = code(a, V)
                if c not in skip and c == canonical(a):
                    order = compare(a, best)
                    if order < 0 or (order == 0 and rival is None):
                        best, rival = a, edges
                    compared += 1
                done += 1

        if rival is None:
            status, note = "none_found", "No rival refuted the claim in the searched case."
        else:
            candidate = {"n": 2, "vertices": list(V), "edges": list(rival)}
            note = verify(candidate)
            status, witness = "counterexample", candidate
    except DeadlineReached:
        status, note = "none_found", "The time budget expired before a witness was independently verified."
    except (ValueError, ArithmeticError) as exc:
        status, note = "error", f"{type(exc).__name__}: {exc}."

    checked = (f"n=2 only; first {done}/64 labelled graphs in increasing edge count "
               f"then lexicographic edge-list order on 0,1,2,3; CP_2 excluded, "
               f"CP_2-e initial incumbent, {compared} other isomorphism classes compared")
    print(json.dumps(dict(status=status, checked=checked, witness=witness, note=note)))


if __name__ == "__main__":
    main()
```
