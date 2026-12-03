```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
from math import comb

# Small-fiber reduction: take d small fibers (d = kernel rank) and give
# them fresh independent tags in C_q^d. Their d(2q-1) indexed terms
# exceed D(C_q^(2d))-1 = 2d(q-1). A nonempty zero sum therefore takes
# exactly q terms from each participating fiber. Set those fibers aside
# and repeat. At most d-1 small fibers remain; skip them. It suffices that
# the BIG block alone can realize zero at every deficit 0,...,d-1.

# Universal big-fiber certificates, represented by binary coefficient
# vectors for multiples of h=q/2 of the two rectangle directions.
# At q terms, at least three capacities are >= h; taking h from any
# pair of those three corners realizes all three nonzero binary vectors.
# At 2q terms, take q from each horizontal row. The total coefficient X
# of u ranges through [2q-a-c,b+e], with coefficient of v equal to q.
# Both column totals are >=q, so X=q is available. For size 3q-1 the
# interval has q integers, so X=h mod q is available too; transpose
# the argument for v. Verify the bounds by exact corner counts first.
def local(q, cap, j):
    a,b,c,e = cap
    n,h = j*q,q//2
    mask = 0
    for X in range(0,min(n,b+e)+1,h):
        for Y in range(0,min(n,c+e)+1,h):
            lo = max(0,X-b,Y-c,X+Y-n)
            hi = min(e,X,Y,a+X+Y-n)
            if lo <= hi:
                mask |= 1 << ((X//h)%2 + 2*((Y//h)%2))
    return mask

for q in (4,8,16,32,64):
    row = []
    for n,need in ((3*q-2,1),(3*q-1,7)):
        top,down,count = 15,15,0
        for a,b,c in product(range(q),repeat=3):
            e = n-a-b-c
            if 0 <= e < q:
                cap = a,b,c,e
                top &= local(q,cap,2)
                down &= local(q,cap,1)
                count += 1
        assert top & need == need and down & 14 == 14
        row.append((n,count,top,down))
    print("q; (size, caps, common top mask, common down mask):",q,row,flush=True)

def bits(a):
    while a:
        b = a & -a
        yield b.bit_length()-1
        a -= b

@lru_cache(None)
def plus(a,b):
    s = 0
    for x in bits(a):
        for y in bits(b):
            s |= 1 << (x^y)
    return s

def advance(state, layers):
    out = [0]*len(state)
    for i,a in enumerate(state):
        for j,b in enumerate(layers[:len(state)-i]):
            out[i+j] |= plus(a,b)
    return tuple(out)

for d,bigs in ((2,("A","B")), (3,("A","A","B","B"))):
    states = Counter({(1,)+(0,)*(d-1):1})
    for kind in bigs:  # A=3q-2, B=3q-1
        opts = Counter()
        for u,v in product(range(1<<d),repeat=2):
            cols = (0,u,v,u^v)
            def push(mask):
                return sum(1<<x for x in {cols[i] for i in bits(mask)})
            opts[(push(1 if kind=="A" else 7),push(14),1)] += 1
        nxt = Counter()
        for s,m in states.items():
            for z,k in opts.items():
                nxt[advance(s,z)] += m*k
        states = nxt
    total = sum(states.values())
    hits = [sum(k for s,k in states.items() if s[i]&1) for i in range(d)]
    joint = sum(k for s,k in states.items() if all(a&1 for a in s))
    print("kernel rank, ordered direction assignments, positive by deficit, joint:",
          d,total,hits,joint,flush=True)
    assert joint == total

# Exact indexed counts on a triple where the small fibers' individual
# two-torsion top supports are three independent singletons. This tests
# the small-block reduction without relying on a two-torsion convolution.
q,d = 4,3
O = (0,0,0)
tops = []
for i in range(d):
    cnt = Counter()
    for a,b,c in product(range(4),range(4),range(2)):
        if a+b+c == q:
            x = [0]*d
            x[i],x[(i+1)%d] = b,c
            cnt[tuple(x)] += comb(3,a)*comb(3,b)
    tops.append(cnt)
counts = []
for m in range(4):
    for J in combinations(range(3),m):
        sums = Counter({O:1})
        for i in J:
            nxt = Counter()
            for x,k in sums.items():
                for y,l in tops[i].items():
                    nxt[tuple((a+b)%q for a,b in zip(x,y))] += k*l
            sums = nxt
        counts.append((J,sums[O]))
print("cyclic small triple, cap=(3,3,1,0), u_i=e_i, v_i=e_(i+1):",counts)
```
