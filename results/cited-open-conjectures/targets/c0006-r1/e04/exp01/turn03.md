```python
from itertools import combinations as C, product, pairwise
from functools import cache
from collections import Counter
from hashlib import sha256
from pysat.solvers import Minisat22

bits = "000011111111111110001000000001111111111110011111111111110101000011111111111111111111111111101010010001111111111000101111111111101011110111110000000111111000111111111000011111110111111111001111111000011110001111001010010101010000000"
seed = dict(zip(C(range(22),2),map(int,bits),strict=True))

def col(w,i,j):
    return seed[tuple(sorted((w[i],w[j])))]

@cache
def paths(w,n):
    out = {}
    for p in C(range(len(w)),n):
        if all(col(w,i,j) for i,j in pairwise(p)):
            out.setdefault((p[0],p[-1]),p)
    return out

@cache
def tails(w,t):
    out = {}
    for s in C(range(len(w)),7-t):
        p = tuple(s[i//2 if i%2==t%2 else -1-i//2] for i in range(len(s)))
        if all(not col(w,i,j) for i,j in pairwise(p)):
            out.setdefault(p[0],p[1:])
    return out

def edge(x,y):
    i,j = sorted((x,y))
    assert i<13<=j
    return 1+14*i+j-13

def cycle_rows(L,R):
    out = {}
    for h in range(1,5):
        for (i,k),p in paths(L,h).items():
            for (j,l),q in paths(R,5-h).items():
                c = tuple(sorted((-edge(k,13+j),-edge(i,13+l))))
                out.setdefault(c,p+tuple(13+x for x in q))
    return out

def blue_rows(L,R,t):
    out = {}
    suffix = tails(R if t%2 else L,t)
    for I in C(range(13),1+t//2):
        for J in C(range(14),(t+1)//2):
            prefix = tuple(13+J[-1-i//2] if i%2 else I[i//2] for i in range(t+1))
            end = prefix[-1]-(13 if t%2 else 0)
            if end in suffix:
                p = prefix+tuple(x+(13 if t%2 else 0) for x in suffix[end])
                c = tuple(sorted(edge(x,y) for x,y in pairwise(prefix)))
                out.setdefault(c,tuple(sorted(p)))
    return out

# Recompute the certificate clauses from actual five- and seven-tuples only.
def from_tuple(s,L,R):
    assert s==tuple(sorted(set(s))) and 0<=s[0]<=s[-1]<27
    if len(s)==5:
        sign = -1
        p = s+s[:1]
    else:
        assert len(s)==7
        a,b,c,d,e,f,g = s
        sign = 1
        p = (a,g,b,f,c,e,d)
    clause = []
    for x,y in pairwise(p):
        i,j = sorted((x,y))
        if j<13:
            assert col(L,i,j)==(sign==-1)
        elif i>=13:
            assert col(R,i-13,j-13)==(sign==-1)
        else:
            clause.append(sign*edge(i,j))
    return tuple(sorted(clause))

# Count assignments excluded by a concrete monochromatic tuple at each leaf.
def coverage(cs,n):
    if any(not c for c in cs):
        return 1<<n,1
    if not cs:
        return 0,1
    v = abs(min(cs,key=len)[0])
    count = leaves = 0
    for lit in (-v,v):
        reduced = [tuple(x for x in c if x!=-lit) for c in cs if lit not in c]
        k,l = coverage(reduced,n-1)
        count += k
        leaves += l
    return count,leaves

def certify(L,R):
    rows = cycle_rows(L,R)
    with Minisat22(bootstrap_with=list(rows)) as pre:
        for t in (1,2,3):
            new = blue_rows(L,R,t)
            pre.append_formula(list(new))
            rows.update(new)
            if not pre.solve():
                break
        else:
            raise AssertionError("all clauses of width <=3 failed to refute join")
    clauses = list(rows)
    with Minisat22(bootstrap_with=[[*c,-i] for i,c in enumerate(clauses,183)]) as S:
        assert not S.solve(assumptions=list(range(183,183+len(clauses))))
        core = sorted(S.get_core())
        for i in core.copy():
            if i in core and not S.solve(assumptions=[j for j in core if j!=i]):
                core = sorted(S.get_core())
    cert = sorted((rows[clauses[i-183]] for i in core),key=lambda p:(len(p),p))
    cs = [from_tuple(s,L,R) for s in cert]
    assert set(cs)=={clauses[i-183] for i in core}
    n = len({abs(x) for c in cs for x in c})
    count,leaves = coverage(cs,n)
    assert count==1<<n
    return t,cert,n,leaves

hist = Counter()
stats = []
digest = sha256()
keys = [(a,b,f,g) for a,b in [(0,8)]+[p for p in product(range(10),range(9)) if p!=(0,8)]
        for f,g in product(range(2),repeat=2)]
for a,b,f,g in keys:
    L = tuple(range(a,a+13))[::1-2*f]
    R = tuple(range(b,b+14))[::1-2*g]
    t,cert,n,leaves = certify(L,R)
    hist[t] += 1
    stats.append((len(cert),sum(len(s)==5 for s in cert),n,leaves))
    digest.update(bytes((a,b,f,g)))
    for s in cert:
        digest.update(bytes((len(s),*s)))
    digest.update(b'\xff')
    if (a,b)==(0,8):
        print("initial",f,g,"least width",t,"tuples/red tuples/cross bits/tree leaves",stats[-1],flush=True)
        if f==g==0:
            print("initial unflipped certificate, one-based:",[tuple(x+1 for x in s) for s in cert],flush=True)
print("least sufficient crossing prefix length:",sorted(hist.items()))
print("ranges: tuples, red tuples, cross bits, tree leaves:",
      [(min(v),max(v)) for v in zip(*stats)])
print("total independently checked decision-tree leaves:",sum(s[3] for s in stats))
print("certificate SHA-256:",digest.hexdigest())
```
