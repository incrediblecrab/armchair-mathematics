```python
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import lcm

def diagram(lam, mu=()):
    return tuple((i + (mu[i-1] if i <= len(mu) else 0), i + x - 1)
                 for i, x in enumerate(lam, 1))

def join(rows, height, width, overlap):
    lower = tuple((l + height, r + height) for l, r in rows)
    l = lower[0][1] - overlap + 1
    assert lower[0][0] <= l and width >= overlap
    return ((l, l + width - 1),) * height + lower

def partitions(rows):
    lam = tuple(r-i+1 for i, (l,r) in enumerate(rows,1))
    mu = tuple(l-i for i, (l,r) in enumerate(rows,1))
    assert all(x>y for x,y in zip(lam,lam[1:]))
    assert all(x>y or x==y==0 for x,y in zip(mu,mu[1:]))
    return lam,mu

def row_counts(rows, seams, t):
    # For each possible row, track the fully weak count and the count
    # satisfying all previously encountered seam-violation requirements.
    prev = [()]
    weak = violated = [1]
    pl, pr = 0, -1
    for i,(l,r) in enumerate(rows):
        cur = list(combinations_with_replacement(range(t),r-l+1))
        cols = [(j-pl,j-l) for j in range(max(l,pl),min(r,pr)+1)]
        weak2, violated2 = [], []
        total = sum(violated)
        for v in cur:
            a = b = 0
            for u,gu,bu in zip(prev,weak,violated):
                if all(u[k] <= v[q] for k,q in cols):
                    a += gu
                    b += bu
            weak2.append(a)
            violated2.append(total-b if i in seams else b)
        prev,weak,violated,pl,pr = cur,weak2,violated2,l,r
    return sum(weak),sum(violated)

def strict_chain_check(rows):
    lam,mu = partitions(rows)
    m = sum(lam)-sum(mu)
    states = []
    def visit(s, bound):
        i = len(s)
        if i == len(lam):
            states.append(s)
            return
        for v in range(mu[i],min(bound,lam[i])+1):
            visit(s+(v,),max(0,v-1))
    visit((),lam[0])
    idx = {s:i for i,s in enumerate(states)}
    assert states[0] == mu and states[-1] == lam

    # One row-prefix sum per row: first grow the top row, then the
    # next row, etc. Every comparable pair occurs exactly once.
    edges = [[] for _ in lam]
    for j,s in enumerate(states):
        for i,v in enumerate(s):
            if v > mu[i] and (i+1 == len(s) or s[i+1] == 0 or v-1 > s[i+1]):
                k = idx[s[:i]+(v-1,)+s[i+1:]]
                assert k < j
                edges[i].append((k,j))
    d = [0]*len(states)
    d[0] = 1
    c = [0]
    for k in range(1,m+1):
        z = d.copy()
        for row in edges:
            for src,dst in row:
                z[dst] += z[src]
        d = [a-b for a,b in zip(z,d)]
        c.append(d[-1])
    D = lcm(*range(1,m+1))
    S = sum((-1)**(k-1)*(D//k)*c[k] for k in range(1,m+1))
    assert len(states) == 2*c[1]+c[2]
    return Fraction(S,D), (c[1],c[2],c[3],c[-1]), S

sample = {
    (8,3,3,4): Fraction(499,14872858),
    (8,3,3,5): Fraction(419,24337404),
    (8,3,3,6): Fraction(947,102965940),
    (8,2,2,6): Fraction(3797,1338557220),
    (10,2,2,6): Fraction(294319,465817912560),
    ('stack',2,2): Fraction(67,25741485)
}
def check(key, rows, counts):
    if key not in sample:
        return
    L,(c1,c2,c3,cm),S = strict_chain_check(rows)
    assert L == sample[key]
    assert counts[0][0] == 2*c1+c2 and counts[1][0] == 3*c1+3*c2+c3
    print("STRICT", key, "L", L, "scaled numerator", S,
          "c1,c2,c3,cm", (c1,c2,c3,cm), flush=True)

for N,f,h in ((8,2,1),(10,3,1),(14,5,2)):
    cap = diagram(tuple(range(N,f,-1)),tuple(range(f,0,-1)))
    by_shared = {}
    for a,b in product((2,3),repeat=2):
        for w in range(max(a,b),7):
            rows = join(join(cap,h,w,b),2,5,a)
            shared = max(0,a+b-w)
            counts = [row_counts(rows,{2,2+h},t) for t in (2,3)]
            v2,v3 = (x[1] for x in counts)
            assert v3 > 0
            by_shared.setdefault(shared,[]).append(v2)
            if (a,b,w)==(2,2,6):
                print("CAP MIN DIRECT",N,"(Omega,V) at t=2,3:",counts,flush=True)
            check((N,a,b,w),rows,counts)
    print("CAP BINARY",N,"shared: (number of cases, number with V(2)>0, min V(2), max V(2))",
          {s:(len(g),sum(x>0 for x in g),min(g),max(g)) for s,g in sorted(by_shared.items())},
          flush=True)

for r in (2,3,4):
    V2 = []
    for word in product((2,3),repeat=r):
        rows = diagram((8,6,5,3,1))
        for overlap in word:
            rows = join(rows,2,5,overlap)
        cuts = set(range(2,2*r+1,2))
        counts = [row_counts(rows,cuts,t) for t in (2,3)]
        V2.append(counts[0][1])
        if word == (2,)*r:
            print("STACK MIN DIRECT",word,"shape",partitions(rows),"(Omega,V) at t=2,3:",
                  counts,flush=True)
        check(('stack',)+word,rows,counts)
    print("STACK BINARY",r,"V(2) range",min(V2),max(V2),flush=True)
```
