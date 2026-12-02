```python
from functools import cache
from itertools import product
from math import comb, factorial
from collections import defaultdict

@cache
def gaussian(n, k, q):
    if k == 0 or k == n:
        return 1
    return gaussian(n-1, k-1, q) + q**k * gaussian(n-1, k, q)

def flag_test(a, b, r, delete):
    top = (1, a-1, b-1)
    types = sorted((t for t in product(range(2), range(a), range(b))
                    if 0 < sum(t) < r and not (delete and t == (1,0,0))),
                   key=sum) + [top]
    transitions = []
    for h, (e,i,j) in enumerate(types):
        row = []
        for u, (f,k,l) in enumerate(types[:h]):
            if f <= e and k <= i and l <= j:
                row.append((u, 1 << (f+k+l-1), i,k,j,l,(e-f)*k,(e-f)*l))
        transitions.append(row)
    full = (1 << (r-1)) - 1
    stable = [m for m in range(1 << (r-2)) if not (m & (m << 1))]

    def gamma(q, s):
        flags = []
        for h, row in enumerate(transitions):
            rank = r if h == len(types)-1 else sum(types[h])
            arr = [1] + [0]*((1 << (rank-1))-1)
            for u, bit, i,k,j,l,d,v in row:
                n = gaussian(i,k,q)*gaussian(j,l,s)*q**d*s**v
                for m, z in enumerate(flags[u]):
                    arr[bit | m] += n*z
            flags.append(arr)
        beta = flags[-1]
        for i in range(r-1):
            bit = 1 << i
            for m in range(full+1):
                if m & bit:
                    beta[m] -= beta[m ^ bit]
        g = [0]*((r-1)//2+1)
        for m in stable:
            g[m.bit_count()] += beta[full ^ m]
        return tuple(g)
    return gamma

def disc(g):
    if len(g) == 3:
        a,b,c = g
        return b*b-4*a*c
    d,c,b,a = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def interpolate(vals):
    # Monomial coefficients in X, given values at X = 0,1,... .
    out = [0]*len(vals)
    basis = [1]
    for k in range(len(out)):
        c, rem = divmod(vals[0], factorial(k))
        assert not rem
        for i,v in enumerate(basis):
            out[i] += c*v
        vals = [v-u for u,v in zip(vals, vals[1:])]
        basis = [v-k*w for v,w in zip([0]+basis, basis+[0])]
    return out

def cone(p, swap):
    # Larger shifted order = u+v, smaller shifted order = v.
    out = defaultdict(int)
    for (i,j),z in p.items():
        if swap:
            i,j = j,i
        for k in range(i+1):
            out[k,i+j-k] += z*comb(i,k)
    return {t:z for t,z in out.items() if z}

def stats(p):
    return dict(terms=len(p), negative=sum(z<0 for z in p.values()),
                minimum=min(p.values()), constant=p.get((0,0),0))

families = [(3,4,6,True), (4,4,7,True), (4,4,6,False),
            (5,4,7,False), (5,5,7,False)]
for a,b,r,delete in families:
    gamma = flag_test(a,b,r,delete)
    print("\nFAMILY", (a,b,r,"delete" if delete else "retain"), flush=True)
    for q,s in [(2,2),(2,4),(2,1024)]:
        g = gamma(q,s)
        print("sample", (q,s), "gamma", g, "disc", disc(g))
    # In a descending flag the Gaussian degrees telescope to at most
    # C(a-1,2); the unique 1->0 step adds at most a-1, and likewise for b.
    h = 2 if r == 6 else 4
    A, B = h*comb(a,2), h*comb(b,2)
    rows = [interpolate([disc(gamma(q,s)) for s in range(2,B+3)])
            for q in range(2,A+3)]
    p = {}
    for j in range(B+1):
        for i,z in enumerate(interpolate([row[j] for row in rows])):
            if z:
                p[i,j] = z
    for q,s in [(1,1),(3,47),(53,2),(64,256)]:
        assert sum(z*(q-2)**i*(s-2)**j for (i,j),z in p.items()) == disc(gamma(q,s))
    print("disc in q-2,s-2:", stats(p), flush=True)
    if any(z < 0 for z in p.values()):
        for swap in (False, True):
            print("cone", "s>=q" if swap else "q>=s", stats(cone(p,swap)))
        orders = (2,3,4,5,7,8,9,11,13,16,19,23,25,27,32,49,64,81,
                  125,128,243,256,512,1024,4096,65536)
        bad = next(((q,s,g) for q in orders for s in orders
                    if disc(g := gamma(q,s)) < 0), None)
        print("negative field-order witness:", bad, flush=True)
```
