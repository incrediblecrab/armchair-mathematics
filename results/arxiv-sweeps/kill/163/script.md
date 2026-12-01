```python
import json
import time
from itertools import permutations

DEADLINE = time.monotonic() + 870


class TimeUp(Exception):
    pass


class VerificationError(Exception):
    pass


def poll():
    if time.monotonic() >= DEADLINE:
        raise TimeUp


def twists(m):
    # Encode (x,y) by m*x+y. Stream the identity, then every single
    # transposition fixing (0,0) and commuting with coordinate interchange.
    yield 0, 0
    for a in range(1, m):
        poll()
        for b in range(a + 1, m):
            poll()
            yield (m + 1) * a, (m + 1) * b
    for a in range(m):
        poll()
        for b in range(a + 1, m):
            poll()
            yield m * a + b, m * b + a


def has_model(r, s, t):
    m = 1 << r

    def twist(p):
        return t if p == s else s if p == t else p

    # Conjugating the all-standard action by this twist preserves the group
    # law, the required swap, the origin, and the unique-fixed-point property.
    # The only proper nonempty subsets have trivial GL_1(F_2).
    #
    # The swap and lower shear generate GL_2(F_2). Every coordinatewise
    # relabeling commutes with the swap, so the shear alone decides equivalence.
    # Strict reading: ONE zero-preserving bijection for both coordinates and
    # all matrices; low k bits are standard, remaining bits inverse-transpose.
    for tail in permutations(range(1, m)):
        poll()
        f = (0,) + tail
        for k in range(r + 1):
            poll()
            low = (1 << k) - 1
            high = (m - 1) ^ low
            for p in range(m * m):
                poll()
                x, y = divmod(p, m)
                u, v = divmod(twist(p), m)
                i, j = divmod(twist(m * u + (u ^ v)), m)
                if (f[i], f[j]) != (f[x] ^ (f[y] & high),
                                    f[y] ^ (f[x] & low)):
                    break
            else:
                return True
    return False


def verify(w):
    # Independent verifier: rebuild from the witness using ordered pairs,
    # check every matrix product, then compare every proposed model directly.
    r = w["r"]
    if (w["q"], w["n"], w["zero"]) != (2, 2, 0) or r not in (1, 2):
        raise VerificationError("The witness is outside the search domain.")
    m = 1 << r
    s, t = map(tuple, w["transposition"])
    if len(s) != 2 or len(t) != 2 or any(not 0 <= z < m for z in s + t):
        raise VerificationError("The twist contains an invalid color pair.")

    def transpose_pair(p):
        if p == s:
            return t
        if p == t:
            return s
        return p

    def act(g, p):
        x, y = transpose_pair(p)
        a, b, c, d = g
        return transpose_pair(((a * x) ^ (b * y), (c * x) ^ (d * y)))

    def matrices():
        for mask in range(16):
            poll()
            a, b, c, d = ((mask >> j) & 1 for j in range(4))
            if (a * d - b * c) % 2:
                yield a, b, c, d

    def points():
        for idx in range(m * m):
            poll()
            yield divmod(idx, m)

    for g in matrices():
        a, b, c, d = g
        no_eigenvalue_one = ((a - 1) * (d - 1) - b * c) % 2 != 0
        for p in points():
            out = act(g, p)
            if not (0 <= out[0] < m and 0 <= out[1] < m):
                raise VerificationError("The action leaves the color domain.")
            # For either singleton I, its only A is [1], whose extension is
            # identity: this checks locality and its induced rule fixes zero.
            # For full I locality is automatic; test det(A-I) on I itself.
            if g == (1, 0, 0, 1) and out != p:
                raise VerificationError("The identity does not act identically.")
            if g == (0, 1, 1, 0) and out != (p[1], p[0]):
                raise VerificationError("The permutation matrix acts incorrectly.")
            if p == (0, 0) and out != p:
                raise VerificationError("The origin is not fixed.")
            if no_eigenvalue_one and p != (0, 0) and out == p:
                raise VerificationError("An eigenvalue-one-free matrix fixes a nonzero tuple.")

        for h in matrices():
            e, f, u, v = h
            gh = ((a * e + b * u) % 2, (a * f + b * v) % 2,
                  (c * e + d * u) % 2, (c * f + d * v) % 2)
            for p in points():
                if act(gh, p) != act(g, act(h, p)):
                    raise VerificationError("The group multiplication law fails.")
    # Identity and the multiplication law imply bijectivity via each inverse.

    def matches(label, k):
        for g in matrices():
            a, b, c, d = g
            for x, y in points():
                u, v = act(g, (x, y))
                for j in range(r):
                    poll()
                    i0 = (label[x] >> j) & 1
                    i1 = (label[y] >> j) & 1
                    # Every invertible binary matrix has determinant one.
                    A, B, C, D = g if j < k else (d, c, b, a)
                    expected = ((A * i0 + B * i1) % 2, (C * i0 + D * i1) % 2)
                    actual = ((label[u] >> j) & 1, (label[v] >> j) & 1)
                    if actual != expected:
                        return False
        return True

    for k in range(r + 1):
        poll()
        for tail in permutations(range(1, m)):
            poll()
            if matches((0,) + tail, k):
                raise VerificationError("A permitted relabeling realizes a model.")


def main():
    done = [0, 0]

    def result(status, note, witness=None):
        checked = (
            f"n=q=2: completed model screens for the first {done[0]} twists at r=1 "
            f"and the first {done[1]} at r=2; at each r the order is identity, "
            "then swaps (a,a)<->(b,b) for 1<=a<b<2^r, then swaps "
            "(a,b)<->(b,a) for 0<=a<b<2^r, lexicographically within each block."
        )
        return {"status": status, "checked": checked, "witness": witness, "note": note}

    try:
        # Start with the six-matrix rank-2 group and the smallest color set.
        # A verified rank-2 hit suffices; it says nothing about rank 3.
        for r in (1, 2):
            poll()
            m = 1 << r
            for s, t in twists(m):
                poll()
                modeled = has_model(r, s, t)
                done[r - 1] += 1
                if modeled:
                    continue
                w = {
                    "n": 2, "q": 2, "r": r, "zero": 0,
                    "colors": "Integers from 0 through 2^r-1, viewed as binary vectors.",
                    "transposition": [divmod(s, m), divmod(t, m)],
                    "action": (
                        "Let T swap the indicated ordered pairs and fix all others; "
                        "for g with rows (a,b),(c,d), apply T, then "
                        "(x,y)->((a*x) XOR (b*y),(c*x) XOR (d*y)), then T."
                    ),
                }
                verify(w)
                return result("counterexample", "The verified action refutes rank 2, not rank 3.", w)
    except TimeUp:
        return result("none_found", "The time budget expired before a witness was verified.")
    except VerificationError as exc:
        return result("error", str(exc))
    return result("none_found", "Every screened action admitted a permitted model.")


if __name__ == "__main__":
    print(json.dumps(main(), separators=(",", ":")))
```
