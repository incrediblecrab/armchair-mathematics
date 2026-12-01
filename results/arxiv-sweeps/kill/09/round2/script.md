```python
import time

START = time.monotonic()
SEARCH_END = START + 810
HARD_END = START + 875

import itertools
import json
from functools import lru_cache


# A word w denotes a path with w[i]-1 leaves attached to vertex i.
# Both endpoints have a leaf, so deleting all leaves recovers exactly this
# path. Two such words give isomorphic trees iff equal up to reversal.
MAX_SUM = 300
MAX_ORDER = 1024
deadline = SEARCH_END
last_paper = None
last_product = None
pending = None


class Expired(Exception):
    pass


class Found(Exception):
    pass


def tick():
    if time.monotonic() >= deadline:
        raise Expired


def require(condition, message):
    if not condition:
        raise ValueError(message)


def excluded(v):
    s = sum(v)
    return s - v[0], s - v[1], s - v[2], s - v[3]


def parents(w):
    require(len(w) >= 2 and min(w) >= 1 and min(w[0], w[-1]) >= 2,
            "Word does not encode the stipulated nonleaf path")
    p = list(range(-1, len(w) - 1))
    for i, a in enumerate(w):
        tick()
        p.extend([i] * (a - 1))
    return p


def graph_value(p, q):
    """Definition on explicit tree edges; no spine or leaf-star formula."""
    x = (1, q, q*q, q*q*q)
    rows = [x] * len(p)
    for v in range(len(p) - 1, 0, -1):
        tick()
        child = rows.pop()
        h = p[v]
        total = sum(child)
        rows[h] = tuple(rows[h][i] * (total - child[i]) for i in range(4))
    return sum(rows[0])


def packed(w, bits):
    # Each lane is one coefficient. No coefficient can exceed 4**n.
    shifts = tuple(tuple(bits*j for j in range(4) if j != i)
                   for i in range(4))
    incoming = (1, 1, 1, 1)
    for a in w:
        tick()
        row = []
        for i in range(4):
            z = incoming[i] << (bits*i)
            b, c, d = shifts[i]
            for j in range(a - 1):
                if j % 8 == 0:
                    tick()
                z = (z << b) + (z << c) + (z << d)
            row.append(z)
        incoming = excluded(row)
    return sum(row)


def compare_tie(u, v, value):
    global deadline, pending
    if u == v or u == v[::-1]:
        return
    n = sum(u)
    require(sum(v) == n, "Mixed orders in an evaluation bucket")
    pending = "order %d, following the recorded prefix" % n
    deadline = HARD_END
    p, r = parents(u), parents(v)
    require(graph_value(p, 2) == value == graph_value(r, 2),
            "Search evaluation disagrees with explicit edges")
    bits = 2*n + 1
    z = packed(u, bits)
    if z == packed(v, bits):
        # Base 2**bits exceeds the total number of maps. Thus this second
        # computation from explicit edges checks every coefficient at once.
        base = 1 << bits
        require(graph_value(p, base) == z == graph_value(r, base),
                "Independent polynomial verification failed")
        raise Found({
            "encoding": "At path vertex i attach word[i]-1 new leaves.",
            "word_C": u, "word_D": v, "order": n
        })
    pending = None
    deadline = SEARCH_END


def insert(table, value, rep, decode):
    bucket = table.get(value)
    if bucket is None:
        table[value] = [rep]
        return
    w = decode(rep)
    for old in bucket:
        tick()
        compare_tie(decode(old), w, value)
    bucket.append(rep)


def paper_word(triple):
    # Full path: left tip --a-- degree 4 --g-- degree 3 --d-- right tip.
    a, g, d = triple
    w = [1] * (a + g + d - 1)
    w[0] += 1
    w[-1] += 1
    w[a-1] += 2
    w[a+g-1] += 1
    return tuple(w)


def extend_path(v):
    return excluded((v[0], 2*v[1], 4*v[2], 8*v[3]))


def paper_tables():
    left, right = [], []
    arm = (1, 1, 1, 1)
    x = (1, 2, 4, 8)
    for _ in range(MAX_SUM + 1):
        tick()
        # arm[i]: free terminal path conditional on its parent's color i.
        left.append(tuple(arm[i]*x[i]*(15-x[i])**2 for i in range(4)))
        right.append(excluded(tuple(arm[i]*x[i]*(15-x[i]) for i in range(4))))
        arm = extend_path(arm)
    return left, right


def dot(u, v):
    return u[0]*v[0] + u[1]*v[1] + u[2]*v[2] + u[3]*v[3]


def search_paper(left, right):
    global last_paper
    # Contains both cited families, without imposing irrelevant CPET
    # restrictions. Each is compared with every redistribution of its lengths.
    for s in range(3, MAX_SUM + 1):
        tick()
        seen = {}
        for d in range(1, s-1):
            tick()
            r = right[d]
            for g in range(1, s-d):
                tick()
                a = s-d-g
                insert(seen, dot(left[a], r), (a, g, d), paper_word)
                last_paper = (s, d, g)
                r = extend_path(r)


def expand(spec, mask):
    w = spec[0]
    for j, (b, c) in enumerate(spec[1:]):
        tick()
        if mask & (1 << j):
            b, c = c, b
        w = w + (b,) + w + (c,) + w
    return w


# If U is the prefix-sum set of w (including zero), h=max(U), then
# w,b,w,c,w has prefix set U + {0,h+b,2*h+b+c}, with unique sums.
# Swapping b,c reflects the second summand. Its signed difference multiset
# is unchanged, so convolution preserves all consecutive-sum multiplicities.
# Scaling the entire word preserves these matches, but need not preserve P4.
@lru_cache(maxsize=MAX_ORDER + 1)
def local(a):
    return (14**(a-1), 2*13**(a-1), 4*11**(a-1), 8*7**(a-1))


def product_value(w, t):
    a, b, c, d = local(t*w[0])
    for j in range(1, len(w)):
        if j % 32 == 1:
            tick()
        i, k, l, m = local(t*w[j])
        s = a+b+c+d
        a, b, c, d = (s-a)*i, (s-b)*k, (s-c)*l, (s-d)*m
    return a+b+c+d


def search_products():
    global last_product
    seeds = tuple(itertools.combinations(range(2, 6), 2))
    gaps = tuple(itertools.combinations(range(1, 5), 2))
    for h in range(2, 6):
        tick()
        for seed in seeds:
            tick()
            for tail in itertools.product(gaps, repeat=h-1):
                tick()
                spec = (seed,) + tail
                words = [expand(spec, m) for m in range(1 << (h-1))]
                for t in range(1, MAX_ORDER // sum(words[0]) + 1):
                    tick()
                    seen = {}

                    def decode(m):
                        return tuple(t*a for a in words[m])

                    for m, w in enumerate(words):
                        tick()
                        insert(seen, product_value(w, t), m, decode)
                        last_product = (h, spec, t, m)


def self_check(left, right):
    # Includes the smallest admissible member of each cited CPET family.
    for a, g, d in ((1, 1, 1), (18, 17, 2), (8, 1, 10)):
        tick()
        r = right[d]
        for _ in range(g-1):
            tick()
            r = extend_path(r)
        p = parents(paper_word((a, g, d)))
        require(len(p) == a+g+d+4 and dot(left[a], r) == graph_value(p, 2),
                "Two-mark transfer failed its explicit-tree check")

    for m in (0, 1):
        w = expand(((2, 3), (1, 2)), m)
        for t in (1, 2):
            tick()
            u = tuple(t*a for a in w)
            p = parents(u)
            bits = 2*len(p) + 1
            require(product_value(w, t) == graph_value(p, 2) and
                    packed(u, bits) == graph_value(p, 1 << bits),
                    "Product transfer failed its explicit-tree check")


def coverage():
    return (
        "Inclusive completed prefixes; each row compared against all earlier "
        "rows of its block, no cross-block comparisons. Two-mark blocks: "
        "s=3..%d ascending; full path lengths tip-to-degree4, degree4-to-degree3, "
        "degree3-to-tip are (s-d-g,g,d); rows d=1..s-2 then g=1..s-d-1 "
        "ascending; last (s,d,g)=%s. Product blocks: h=2..5, lexicographic "
        "spec of h pairs (first increasing from 2..5, others increasing from "
        "1..4), then integer scale t ascending from 1 through order %d "
        "inclusive (t*sum(unscaled word)<=%d). Start with first pair as word; "
        "for each further pair (b,c) replace w by w,b,w,c,w, swapping b,c "
        "when the corresponding mask bit is set (low bit first); scale every "
        "entry by t. Rows mask=0..2^(h-1)-1 ascending; last "
        "(h,spec,t,mask)=%s."
        % (MAX_SUM, last_paper, MAX_ORDER, MAX_ORDER, last_product)
    )


def main():
    status, witness = "none_found", None
    try:
        left, right = paper_tables()
        self_check(left, right)
        search_paper(left, right)
        search_products()
        note = "No two nonisomorphic members compared in these blocks had equal polynomials."
    except Found as result:
        status, witness = "counterexample", result.args[0]
        note = "The distinct nonleaf-path words are not reversals and their full polynomials agree by independent explicit-tree evaluation."
    except Expired:
        if pending is None:
            note = "The time cutoff stopped the search after the reported prefixes."
        else:
            status = "error"
            note = "Verification of an evaluation tie at %s did not finish before the cutoff." % pending
    except Exception as exc:
        status = "error"
        note = "%s: %s." % (type(exc).__name__, str(exc).rstrip("."))
    checked = coverage()
    if witness is not None:
        checked += " Additionally verified the reported witness pair."
    print(json.dumps(dict(status=status, checked=checked, witness=witness, note=note)))


if __name__ == "__main__":
    main()
```
