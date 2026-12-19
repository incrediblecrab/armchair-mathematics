```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from itertools import combinations
from math import prod
import numpy as np
import sympy as sp

def edge(a,b):
    return min(a,b),max(a,b)

T = [edge((a+s)%15,(b+s)%15) for s in (0,5,10)
     for a,b in ((0,5),(0,2),(2,5),(2,4))]
ix = {e:i for i,e in enumerate(T)}
bd = {edge(i,(i+1)%15) for i in range(15)}
B = sp.zeros(12)
for a,b,c in combinations(range(15),3):
    es = [edge(a,b),edge(b,c),edge(c,a)]
    if all(e in ix or e in bd for e in es):
        for e,f in zip(es,es[1:]+es[:1]):
            if e in ix and f in ix:
                B[ix[e],ix[f]] += 1
                B[ix[f],ix[e]] -= 1
V = B.inv()
s = sp.Matrix([[int(i in (0,4,8)) for i in range(12)]])*V
s = list(map(int,s))
odd = {j for j in range(12) if s[j]%2}
print("seed",T,"central parity functional mod 2",[x%2 for x in s],flush=True)

@cache
def p(e):
    if e in bd:
        return {(0,)*12:1}
    if e in ix:
        return {tuple(int(i==ix[e]) for i in range(12)):1}
    a,b = e
    for (c,d),j in reversed(ix.items()):
        if a<c<b<d or c<a<d<b:
            out = Counter()
            for g,h in ((edge(a,c),edge(b,d)),(edge(a,d),edge(b,c))):
                for x,m in p(g).items():
                    for y,n in p(h).items():
                        out[tuple(x[i]+y[i]-(i==j) for i in range(12))] += m*n
            return out
    raise AssertionError(e)

verts = (1,3,6,8,11,13)
F = [edge(a,b) for a,b in zip(verts,verts[1:]+verts[:1])] + [(1,8)]
fac = []
for e in F:
    P = p(e)
    lo = tuple(map(min,zip(*P)))
    span = tuple(b-a for a,b in zip(lo,map(max,zip(*P))))
    ref = min(P,key=lambda u:tuple(V*sp.Matrix(u)))
    E = [(sum((ui-li)<<(5*i) for i,(ui,li) in enumerate(zip(u,lo))),m,
          sum(si*(ui-ri) for ui,ri,si in zip(u,ref,s))%2) for u,m in P.items()]
    fac.append((lo,span,E))

def run(name,ids):
    orig = tuple(map(sum,zip(*(fac[i][0] for i in ids))))
    assert max(map(sum,zip(*(fac[i][1] for i in ids))))<32
    E = [fac[i][2] for i in ids]
    N = len(E)
    def cost(mask):
        a,b = (prod(len(z) for i,z in enumerate(E) if (mask>>i)&1==bit) for bit in (0,1))
        return max(a,b),abs(a-b)
    m = min(range(1,2**N-1,2),key=cost)
    def half(bit):
        D = {(0,0):1}
        for i,z in enumerate(E):
            if (m>>i)&1==bit:
                nxt = defaultdict(int)
                for (u,sig),w in D.items():
                    for k,n,b in z:
                        nxt[u+k,sig|(b<<i)] += w*n
                D = nxt
        tab = defaultdict(dict)
        for (u,sig),w in D.items():
            tab[u][sig] = w
        return tab
    A,C = half(1),half(0)
    if len(A)>len(C):
        A,C = C,A
    P = [(u,sum(t.values())) for u,t in A.items()]
    Q = [(u,sum(t.values())) for u,t in C.items()]
    D = defaultdict(int)
    for u,w in P:
        for v,n in Q:
            D[u+v] += w*n
    mass = prod(sum(n for k,n,b in z) for z in E)
    assert sum(D.values()) == mass and mass**2 < 2**63
    keys = np.fromiter(D,dtype=np.int64)
    vals = np.fromiter(D.values(),dtype=np.int64)
    def decode(k):
        return tuple(((int(k)>>(5*i))&31)+orig[i] for i in range(12))
    @cache
    def sigmass(k):
        ret = Counter()
        for u,tab in A.items():
            other = C.get(k-u)
            if other:
                for a,w in tab.items():
                    for b,n in other.items():
                        ret[a|b] += w*n
        assert sum(ret.values()) == D[k]
        return ret
    print(name,"distinct terms",len(D),"coefficient sum",mass,flush=True)
    for label,dirs in (("parity-changing",sorted(odd)),
                       ("remaining (unrestricted controls)",sorted(set(range(12))-odd))):
        rows = tests = gaps = failures = 0
        best = None
        massrange = []
        samepattern = []
        for j in dirs:
            step = 1<<(5*j)
            q = (keys//step)&31
            off = keys-q*step
            perm = np.lexsort((q,off))
            off,q,c = off[perm],q[perm],vals[perm]
            same = off[:-1]==off[1:]
            rows += len(keys)-int(same.sum())
            delta = np.diff(q)
            gaps += int(np.count_nonzero(same & (delta>1)))
            singleholes = int(np.count_nonzero(same & (delta==2)))
            adj = same & (delta==1)
            mids = np.flatnonzero(adj[1:] & adj[:-1])+1
            tests += len(mids)+singleholes
            nn,dd = c[mids]**2,c[mids-1]*c[mids+1]
            failures += int(np.count_nonzero(nn<dd))+singleholes
            for pos,a,b in zip(mids,nn,dd):
                a,b = int(a),int(b)
                k = int(keys[perm[pos]])
                if best is None or a*best[1]<b*best[0]:
                    best = (a,b,j,k,tuple(map(int,c[pos-1:pos+2])))
                if j in odd:
                    massrange.append(D[k])
                    left,mid,right = [sigmass(k+t*step) for t in (-1,0,1)]
                    assert not (mid.keys() & (left.keys() | right.keys()))
                    if left.keys() & right.keys():
                        samepattern.append((D[k],Fraction(a,b)))
        print(label,"nonempty rows",rows,"positive-neighbor tests",tests,
              "internal gaps",gaps,"failed inequalities",failures,flush=True)
        if best:
            a,b,j,k,triple = best
            print("minimum",Fraction(a,b),"direction",T[j],"alpha",decode(k),"triple",triple)
            if j in odd:
                bynumber = []
                for t in (-1,0,1):
                    h = Counter()
                    for sig,n in sigmass(k+t*(1<<(5*j))).items():
                        h[sig.bit_count()] += n
                    bynumber.append(dict(sorted(h.items())))
                print("weakest triple by number of odd factor choices",bynumber)
        if massrange:
            print("all midpoint masses",min(massrange),max(massrange),
                  "triples whose endpoints share an individual-factor signature",len(samepattern),
                  "their midpoint mass range",
                  (min(x for x,r in samepattern),max(x for x,r in samepattern)) if samepattern else None,
                  "their minimum ratio",min((r for x,r in samepattern),default=None),flush=True)

for name,extra in (("H",[]),("H*p18",[6]),("H*p18^2",[6,6]),("H*p18*p13",[6,0])):
    run(name,[*range(6),*extra])
```
