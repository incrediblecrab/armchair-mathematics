```python
from functools import cache
from itertools import product

p = 998244353
max_tip = 9
words = list(product((0, 1), repeat=4))

# Each tuple lists the children of its root. Generate each unordered rooted tip once.
tips = {1: [()]}
pool = [(1, ())]

def forests(mass, start):
    if mass == 0:
        yield ()
        return
    for i in range(start, len(pool)):
        n, t = pool[i]
        if n > mass:
            break
        for rest in forests(mass - n, i):
            yield (t,) + rest

for m in range(2, max_tip + 1):
    tips[m] = list(forests(m - 1, 0))
    pool.extend((m, t) for t in tips[m])
assert [len(v) for v in tips.values()] == [1, 1, 2, 4, 9, 20, 48, 115, 286]

def arm(w, t):
    for bit in reversed(w):
        t = ((), t) if bit == 0 else ((t,),)
    return t

def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return tuple(x % p for x in c)

def dot(a, b):
    return sum(x*y for x, y in zip(a, b)) % p

for q in (3, 243):
    max_order = 1 + 16*(8 + max_tip)
    inv = [0] + [pow((1-pow(q, j, p)) % p, -1, p) for j in range(1, max_order+1)]

    @cache
    def forbidden(t):
        b = (0, 1)
        for u in t:
            b = mul(b, forbidden(u))
        return (dot(b, inv),) + tuple(-x % p for x in b[1:])

    def moment(v, k):
        assert k + len(v) - 1 <= max_order
        return dot(v, inv[k:k+len(v)])

    print("q =", q, "columns: tip_order types unordered_tip_pairs",
          "ties[bare,matched,marked] squared_difference_products[bare,matched,marked]")
    for m, ts in tips.items():
        delta = [1, 1, 1]
        ties = [0, 0, 0]

        def record(k, a, b, obj):
            d = (a-b) % p
            delta[k] = delta[k]*d*d % p
            if d == 0:
                ties[k] += 1
                print("TIE", q, m, ("bare", "matched", "marked")[k], obj, a)

        rows = []
        for t in ts:
            g = [(1,), (1,)]
            for w in words:
                i = sum(w) % 2
                g[i] = mul(g[i], forbidden(arm(w, t)))
            e, o = g
            a, b = moment(e, 1), moment(o, 1)
            am = (inv[1]*a - moment(e, 2)) % p
            bm = (inv[1]*b - moment(o, 2)) % p
            record(0, a, b, t)
            record(1, am, bm, t)
            if t == ((),):
                expected = {3: (610009605, 147603261, 139639510, 643585254),
                            243: (118032167, 209726478, 58822986, 905669599)}
                assert (a, b, am, bm) == expected[q]
            if t in (((), ()), (((), ()), ((), ()))):
                print("complete binary tip; spider order", 1+8*(8+m),
                      "bare even/odd", a, b, "matched even/odd", am, bm)

            # H[j] = L(z^(j+1) g_even(t)); pairing H with g_odd(u)
            # uses all sixteen words, with tip t on even words and u on odd.
            h = tuple(moment(e, j+1) for j in range(len(o)))
            for u, hu, ou in rows:
                x, y = dot(h, ou), dot(hu, o)
                record(2, x, y, (t, u))
                if m == 3:
                    print("parity-swapped tips; order", 1+16*(8+m),
                          "tips", t, u, "values", x, y)
            rows.append((t, h, o))
        print(m, len(ts), len(ts)*(len(ts)-1)//2, ties, delta)
    forbidden.cache_clear()
```
