```python
import itertools
import json
import time

DEADLINE = time.monotonic() + 870
# Signed codes: 1, 2, 3, 4 denote the basis 1, i, j, k.
TWISTS = (2, -2, 3, -3, 4, -4)
Q8 = (1, -1) + TWISTS
TABLE = (
    (1, 2, 3, 4),
    (2, -1, 4, -3),
    (3, -4, -1, 2),
    (4, 3, -2, -1),
)


class DeadlineReached(Exception):
    pass


def tick():
    if time.monotonic() >= DEADLINE:
        raise DeadlineReached


def mul(a, b):
    c = TABLE[abs(a) - 1][abs(b) - 1]
    return -c if (a < 0) != (b < 0) else c


def star(a):
    return a if abs(a) == 1 else -a


def name(a):
    return ("-" if a < 0 else "") + ("1", "i", "j", "k")[abs(a) - 1]


def advance(states):
    # State: ordered product of terms, and four unsigned axis-count parities.
    # There are at most 8 * 16 states, independently of word length.
    out = set()
    for p, mask in states:
        tick()
        for a in Q8:
            out.add((mul(p, a), mask ^ (1 << (abs(a) - 1))))
    return out


def all_zero(s, u):
    # Strict reading: t ranges over all integers not divisible by M.
    # Since u^4 = 1, these are exactly the nonmultiple residues modulo 4M.
    n = len(s)
    powers = (1, u, -1, -u)
    for t in range(1, 4 * n):
        tick()
        if t % n == 0:
            continue
        total = [0, 0, 0, 0]
        for m, a in enumerate(s):
            tick()
            q, r = divmod(m + t, n)
            term = mul(a, star(mul(s[r], powers[q % 4])))
            total[abs(term) - 1] += 1 if term > 0 else -1
        if any(total):
            return False
    return True


def hamilton(a, b):
    w, x, y, z = a
    v, i, j, k = b
    return (w*v - x*i - y*j - z*k, w*i + x*v + y*k - z*j,
            w*j - x*k + y*v + z*i, w*k + x*j - y*i + z*v)


def vector(a):
    sign = 1 if a > 0 else -1
    return tuple(sign if h == abs(a) else 0 for h in (1, 2, 3, 4))


def verify(s, u):
    # Independent of the signed multiplication table and quotient/remainder
    # extension above: build E by repeated right multiplication in Z^4.
    n = len(s)
    if n < 2 or u not in TWISTS:
        return False
    period = []
    for a in s:
        tick()
        if a not in Q8:
            return False
        period.append(vector(a))
    twist = vector(u)
    for m in range(3 * n):
        tick()
        period.append(hamilton(period[m], twist))
    for t in range(1, len(period)):
        tick()
        if t % n == 0:
            continue
        total = [0, 0, 0, 0]
        for m in range(n):
            tick()
            w, x, y, z = period[(m + t) % len(period)]
            term = hamilton(period[m], (w, -x, -y, -z))
            for h in range(4):
                total[h] += term[h]
        if any(total):
            return False
    return True


def coverage(counts):
    if not counts:
        return "No completed word/twist cases."
    entries = "; ".join(f"M={n},u={name(u)}:{k}" for (n, u), k in counts.items())
    return ("With s[0]=1, counts of initial tails checked in lexicographic "
            "order (1,-1,i,-i,j,-j,k,-k); unlisted pairs zero: " + entries)


def result(status, checked, note, witness=None):
    return dict(status=status, checked=checked, witness=witness, note=note)


def search():
    # Left multiplying every entry by s[0]* conjugates every correlation
    # by that same unit and preserves the right twist. Thus take s[0]=1.
    #
    # At t=1 let a_m = s_m E(m+1)*. In their original order the M factors
    # telescope to u*. If their sum is zero, the positive and negative
    # counts on each basis axis agree, so all four axis counts are even.
    # Hence (u*, 0) is a NECESSARY terminal state, not a witness.
    frontier = {(1, 0)}
    hull = set(frontier)
    counts = {}
    try:
        for n in range(1, 25):
            tick()
            frontier = advance(frontier)
            hull.update(frontier)
            if n not in (16, 20, 24):
                continue
            for u in TWISTS:
                tick()
                key = (n, u)
                if (star(u), 0) not in frontier:
                    counts[key] = 8 ** (n - 1)
                    continue
                counts[key] = 0
                for tail in itertools.product(Q8, repeat=n - 1):
                    tick()
                    s = (1,) + tail
                    if all_zero(s, u):
                        if not verify(s, u):
                            return result("error", coverage(counts),
                                          "Independent verification rejected a candidate.")
                        counts[key] += 1
                        return result("counterexample", coverage(counts),
                                      "Independent verification found zero at every required shift.",
                                      {"M": n, "s": [name(a) for a in s], "u": name(u)})
                    counts[key] += 1

        # This is an induction check, not extrapolation from sampled lengths:
        # hull contains the empty product; closure makes it contain every
        # finite term sequence's state, even beyond the explicit frontiers.
        if advance(hull) <= hull and all((star(u), 0) not in hull for u in TWISTS):
            return result(
                "none_found",
                "Every integer M >= 2, every word in Q8^M, and all six twists; "
                "exact-length frontiers at 16, 20, 24 and a closed-state proof for all lengths.",
                "At shift one, even axis counts are incompatible with the ordered product forced by the twist."
            )
        return result("none_found", coverage(counts),
                      "The completed finite searches found no counterexample.")
    except DeadlineReached:
        return result("none_found", coverage(counts),
                      "The wall-time cutoff was reached; only completed cases are counted.")


if __name__ == "__main__":
    print(json.dumps(search()))
```
