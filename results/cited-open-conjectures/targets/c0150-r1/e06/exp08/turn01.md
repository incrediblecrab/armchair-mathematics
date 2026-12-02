```python
from functools import cache
from itertools import product

p = 998244353
leaf = ()

def arm(word, tip):
    t = tip
    for bit in reversed(word):
        # Root is a_i. For bit 1 the continuation is a child of b_i.
        t = (leaf, t) if bit == 0 else ((t,),)
    return t

def host(parity, tip):
    return tuple(arm(w, tip) for w in product((0, 1), repeat=4)
                 if sum(w) % 2 == parity)

@cache
def order(t):
    return 1 + sum(map(order, t))

def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                c[i+j] += x*y
    return tuple(x % p for x in c)

for q in (3, 243):
    inv = [0] + [pow((1-pow(q, j, p)) % p, -1, p) for j in range(1, 151)]
    def L(b):
        assert b[0] == 0 and len(b) <= len(inv)
        return sum(x*inv[j] for j, x in enumerate(b)) % p

    @cache
    def B(t):
        b = (0, 1)
        for u in t:
            h = B(u)
            b = mul(b, (L(h),) + tuple(-x for x in h[1:]))
        return b

    def F(t, r=0):
        b = B(t)
        for _ in range(r):
            b = mul(b, (inv[1], -1))
        return L(b)

    print("q =", q)
    E, O = (host(i, (leaf,)) for i in (0, 1))
    for r in (0, 1):
        assert order(E) + r == order(O) + r == 81 + r
        a, b = F(E, r), F(O, r)
        print("spider", 81+r, "even", a, "odd", b, "difference", (a-b) % p)

    # 73-vertex host: four routed pairs followed by a single terminal a_5.
    E, O = (host(i, leaf) for i in (0, 1))
    assert order(E) == order(O) == 73
    print("singleton-tip hosts", F(E), F(O))
    for r in range(1, 5):
        d = (F(E, r)*F(O) - F(E)*F(O, r)) % p
        te = E + (O,) + (leaf,)*r
        to = O + (E,) + (leaf,)*r
        assert order(te) == order(to) == 146+r
        a, b = F(te), F(to)
        assert (a-b) % p == d
        print("bouquet", r, "order", 146+r, "even-side", a, "odd-side", b,
              "cross-difference", d)
    B.cache_clear()
```
