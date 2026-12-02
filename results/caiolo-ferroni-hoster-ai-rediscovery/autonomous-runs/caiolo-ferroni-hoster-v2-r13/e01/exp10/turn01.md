```python
from functools import cache
from itertools import accumulate
from math import comb, factorial, gcd

@cache
def boxes(n, h, m):
    # h distinguished optional boxes and m indistinguishable nonempty boxes.
    if m == 0:
        return h**n
    if m > n:
        return 0
    return (h + m)*boxes(n-1, h, m) + boxes(n-1, h, m-1)

@cache
def eligible(u, v, c):
    counts = [0]*(c + min(u, v) + 1)
    for h in range(c+1):
        ways = boxes(c, 0, h)  # partition the clique vertices first
        if ways:
            for m in range(min(u, v)+1):
                counts[h+m] += (ways * factorial(m) * boxes(u, h, m)
                                * boxes(v, h, m))
    return tuple((k, t) for k, t in enumerate(counts) if t)

def H(a, b, c):
    # A class of size one is itself a universal vertex.
    if a == 1:
        a, c = 0, c+1
    if b == 1:
        b, c = 0, c+1
    return chow(min(a, b), max(a, b), c)

@cache
def chow(a, b, c):
    N = a+b+c
    if N == 1:
        return (1,)
    assert c or (a and b)
    diff = [0]*(N+1)
    for i in range(a+1):
        for j in range(b+1):
            choose = comb(a, i)*comb(b, j)
            for k, t in eligible(a-i, b-j, c):
                d = N-i-j-k
                if not d:
                    continue
                scale = (1 if d % 2 else -1)*choose*t
                for e, value in enumerate(H(i, j, k)):
                    z = scale*value
                    diff[e] += z
                    diff[e+d+1] -= z
    p = list(accumulate(diff[:N]))
    p[-1] += (-1)**(N-1)
    assert p.pop() == 0
    assert p == p[::-1] and min(p) > 0

    # Independent constant-term check: signed linear coefficient of
    # (q)_c sum_s S(a,s) (q-c)_s (q-c-s)^b, the chromatic polynomial.
    mu_abs = sum((-1)**(a-s)*boxes(a, 0, s)*factorial(c+s-1)*(c+s)**b
                 for s in range(a+1) if c+s)
    assert p[0] == mu_abs
    return tuple(p)

def primitive(p):
    g = gcd(*p)
    return [v//g for v in p] if g > 1 else list(p)

def negative_remainder(a, b):
    # Every normalization uses a positive factor, preserving Sturm signs.
    r = list(a)
    while len(r) >= len(b):
        shift = len(r)-len(b)
        g = gcd(r[-1], b[-1])
        s = abs(b[-1])//g
        t = (r[-1]//g)*(1 if b[-1] > 0 else -1)
        r = [s*v for v in r]
        for j, v in enumerate(b):
            r[shift+j] -= t*v
        while r and not r[-1]:
            r.pop()
        r = primitive(r)
    return [-v for v in r]

def variations(values):
    signs = [v > 0 for v in values if v]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm(p):
    a = primitive(p)
    seq = [a]
    if len(a) > 1:
        seq.append(primitive([i*a[i] for i in range(1, len(a))]))
        while len(seq[-1]) > 1:
            r = negative_remainder(seq[-2], seq[-1])
            if not r:
                from sympy import Poly, symbols, ZZ
                q = Poly.from_list(list(reversed(p)), symbols("x"), domain=ZZ)
                sf = q.sqf_part()
                return sturm(tuple(map(int, reversed(sf.all_coeffs()))))
            seq.append(r)
    return (len(a)-1,
            variations(q[-1]*(-1)**(len(q)-1) for q in seq),
            variations(q[0] for q in seq))

def search():
    seen = set()
    samples = {(2,5,0), (2,6,0), (2,10,0), (4,4,0), (3,3,1), (3,5,2),
               (4,4,4)}
    stages = [("K2,n, 5<=n<=36", [(2,n,0) for n in range(5,37)])]
    for N in range(7,21):
        stages.append((f"N={N}", [(a,b,N-a-b) for a in range(2,N//2+1)
                                   for b in range(a,N-a+1)]))
    for label, triples in stages:
        count = repeated = 0
        variation_pairs = set()
        for triple in triples:
            if triple in seen:
                continue
            seen.add(triple)
            p = H(*triple)
            sfdeg, vm, v0 = sturm(p)
            cert = (len(p)-1, sfdeg, vm, v0)
            if triple in samples or vm-v0 != sfdeg:
                print("triple", triple, "H ascending", p,
                      "(degree,sqf_degree,Vminus,Vzero)", cert, flush=True)
            if vm-v0 != sfdeg:
                print("COUNTEREXAMPLE", triple, flush=True)
                return
            repeated += sfdeg != len(p)-1
            variation_pairs.add((vm, v0))
            count += 1
        print(label, "new triples", count, "repeated-root cases", repeated,
              "variation pairs", sorted(variation_pairs), flush=True)
    print("NO COUNTEREXAMPLE;", len(seen), "distinct triples", flush=True)

assert H(2,2,0) == (3,11,3)
assert H(0,0,6) == (120,1440,3000,1440,120)
search()
```
