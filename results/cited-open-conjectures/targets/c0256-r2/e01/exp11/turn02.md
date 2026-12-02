```python
from itertools import combinations_with_replacement
from collections import Counter, defaultdict
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

N, target = 128, 81

def mask(xs):
    m = 0
    for x in xs:
        m |= 1 << x
    return m

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def cube(x,y,z,n):
    return (x,y,z,(x+y)%n,(x+z)%n,(y+z)%n,(x+y+z)%n)

def catalogs(q):
    M = N//q
    tab = {0} if q == 8 else set()
    if q == 8:
        for H in range(1,M+1):
            for d in range(1,M+1):
                for L in range(1,min(d,M-d*(H-1))+1):
                    for s in range(1,M,2):
                        for a in range(M):
                            b = mask((a+s*(i+d*j))%M for i in range(L) for j in range(H))
                            assert b.bit_count() == L*H
                            tab.add(b)
    else:
        for Q in range(1,M+1):
            if M%Q:
                continue
            H = M//Q
            for a in range(1,M,2):
                for b in range(1,max(2,H),2):
                    for t in range(M):
                        co = [(i,j,(t+a*i+Q*b*j)%M) for i in range(Q) for j in range(H)]
                        assert len({v for _,_,v in co}) == M
                        for L in range(Q+1):
                            for K in range(H+1):
                                g = mask(v for i,j,v in co if i>=L or (i<L and j>=K))
                                assert g.bit_count() == M-L*K
                                tab.add(g)
    return tab

tabs = {q:catalogs(q) for q in (8,16)}
def shape_ok(m,n,q):
    # m is a layer indexed by Z_n; in each lane successive indices differ by n/M.
    M = N//q
    h = n//M
    return all(mask(j for j in range(M) if m>>(r+h*j)&1) in tabs[q] for r in range(h))

def atleast(v,k,top):
    return CardEnc.atleast(lits=v,bound=k,top_id=top,encoding=EncType.seqcounter)

def orbit(m,n):
    return {mask((u*x)%n for x in bits(m)) for u in range(1,n,2)}

# E={x:2x in A} in Z64, D={x:4x in A} in Z32.
# For any cube-free S in Z_(2h), the odd triples (y,y,y) give
# |S_odd| + |{x odd in Z_h: 2x in S}| <= h by counting y,2y,3y.
# Thus target forces |D|>=81-64=17. Proposition 2 gives |E|>=81-42=39;
# the same odd-triple inequality for E forces |D_even|>=39-32=7.
v = list(range(1,33))
a1 = atleast(v,17,32)
a2 = atleast(v[::2],7,a1.nv)
pure32 = {mask(cube(x,y,z,32)) for x,y,z in combinations_with_replacement(range(32),3)}
clauses = [[-i-1 for i in bits(m)] for m in pure32] + a1.clauses + a2.clauses
ds = {}
with Solver(name='cadical195',bootstrap_with=clauses) as sol:
    while sol.solve():
        m = mask(l-1 for l in sol.get_model() if 1<=l<=32)
        orb = orbit(m,32)
        ds[min(orb)] = len(orb)
        for g in orb:
            sol.add_clause([-i-1 if g>>i&1 else i+1 for i in range(32)])
print("N, target, catalog sizes:", N,target,{q:len(t) for q,t in tabs.items()})
print("D size -> (cores, unit orbits):",
      [(k,sum(w for d,w in ds.items() if d.bit_count()==k),
        sum(d.bit_count()==k for d in ds)) for k in sorted({d.bit_count() for d in ds})],flush=True)

mixed = defaultdict(set)
for x,y,z in combinations_with_replacement(range(64),3):
    if (x|y|z)&1:
        ss = cube(x,y,z,64)
        mixed[mask(v//2 for v in ss if not v%2)].add(mask(v//2 for v in ss if v%2))

dcounts = Counter()
ecounts = Counter()
examples = {}
for d,w in ds.items():
    qs = [q for q in tabs if shape_ok(d,32,q)]
    if not qs:
        continue
    for q in qs:
        dcounts[q,d.bit_count()] += w
    bad = set()
    for f,os in mixed.items():
        if f & ~d == 0:
            bad.update(os)
    cs = [[-j-1 for j in bits(o)] for o in bad]
    cs += atleast(v,39-d.bit_count(),32).clauses
    with Solver(name='cadical195',bootstrap_with=cs) as sol:
        while sol.solve():
            o = mask(l-1 for l in sol.get_model() if 1<=l<=32)
            for q in qs:
                if shape_ok(o,32,q):
                    e = mask(2*j for j in bits(d)) | mask(2*j+1 for j in bits(o))
                    ecounts[q,e.bit_count()] += w
                    examples.setdefault((q,e.bit_count()),sorted(bits(e)))
            sol.add_clause([-i-1 if o>>i&1 else i+1 for i in range(32)])
print("shape-compatible D counts by (q,size):",sorted(dcounts.items()))
print("shape-compatible cube-free E with |E|>=39 and |D|>=17, by (q,size):",
      sorted(ecounts.items()))
print("sample E for each surviving class:",examples)
```
