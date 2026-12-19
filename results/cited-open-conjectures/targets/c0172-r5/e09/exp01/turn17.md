```python
from itertools import combinations, product
from functools import lru_cache, reduce
from collections import Counter
from math import gcd
import time, numpy as np, sympy as sp
from pysat.solvers import Solver

# Can the cap side of the seam search be reduced to a finite library,
# independently of the size and marking of A? Add an exact linear
# necessary condition on proper cap extension COUNTS, not just Kempe swaps.
start=time.monotonic()
def norm(t):
    d={}
    return tuple(d.setdefault(x,len(d)) for x in t)
def bits(x):
    while x:
        b=x&-x; x-=b
        yield b.bit_length()-1
@lru_cache(None)
def T(k):
    return tuple(sorted({norm(t) for t in product(range(4),repeat=k)
                         if all(t[j]!=t[j-1] for j in range(k))}))
def minimal(xs):
    ans=[]
    for x in sorted(set(xs),key=lambda x:(x.bit_count(),x)):
        if not any(a&x==a for a in ans): ans.append(x)
    return ans
@lru_cache(None)
def disks(b,i):
    if b==2: return ((),) if not i else ()
    out=[]
    for j in range(1,b-1):
        for h in range(i+1):
            for A in disks(j+1,h):
                a=tuple(tuple(v if v<=j else b+v-j-1 for v in f) for f in A)
                for B in disks(b-j,i-h):
                    z=tuple(tuple(v+j if v<b-j else b+h+v-(b-j) for v in f) for f in B)
                    out.append(((0,j,b-1),)+a+z)
    if i: out.extend(((0,b-1,b),)+D for D in disks(b+1,i-1) if not any(0 in f and b-1 in f for f in D))
    return tuple(out)

@lru_cache(None)
def ncparts(k):
    ps=[()]
    for _ in range(k):
        ps=[p+(z,) for p in ps for z in range(max(p,default=-1)+2)]
    return [p for p in ps if not any(p[a]==p[c]!=p[b]==p[d] for a,b,c,d in combinations(range(k),4))]
def equations(k):
    # Inclusion-exclusion over monochromatic edges: the chosen edges
    # induce a noncrossing partition on the boundary. Components not
    # meeting the boundary give scalar factors 4. Thus the vector of
    # counts per fixed labeled trace is in this column space over Q.
    col={tuple(int(all(p[a]!=p[b] or t[a]==t[b] for a,b in combinations(range(k),2))) for t in T(k))
         for p in ncparts(k)}
    A=sp.Matrix(sorted(col))
    out=[]
    for q in A.nullspace():
        l=sp.ilcm(*[v.q for v in q])
        out.append(tuple(int(v*l) for v in q))
    return out
@lru_cache(None)
def library(k,I):
    if k==2: return {1}, {1}
    sig=set(); noch=set(); T0=T(k); n=len(T0); eq=equations(k)
    for i in range(I+1):
        h=4**i
        C=[np.repeat(row,h) for row in np.array(T0).T]+[np.tile(np.arange(h)//4**j%4,n) for j in range(i)]
        @lru_cache(None)
        def tri(f):
            a,b,c=f
            return int.from_bytes(np.packbits((C[a]!=C[b])&(C[b]!=C[c])&(C[a]!=C[c]),bitorder="little").tobytes(),"little")
        for j,D in enumerate(disks(k,i)):
            w=(1<<(n*h))-1; chordless=True
            for f in D:
                f=tuple(sorted(f)); w&=tri(f)
                if chordless: chordless=not any(b<k and 1<b-a<k-1 for a,b in combinations(f,2))
            if i==0: c=w
            elif i==1: c=sum(1<<j for j in range(n) if (w>>(4*j))&15)
            else:
                z=np.frombuffer(w.to_bytes(n*h//8,"little"),np.uint8).reshape(n,h//8)
                c=int.from_bytes(np.packbits(z.any(axis=1),bitorder="little").tobytes(),"little")
            if j<12:
                counts=[((w>>(h*u))&((1<<h)-1)).bit_count() for u in range(n)]
                assert all(sum(x*y for x,y in zip(row,counts))==0 for row in eq)
            assert c
            sig.add(c)
            if chordless: noch.add(c)
    return sig,noch

def rays(k,E):
    # Intersect the nonnegative orthant with each integer hyperplane.
    # Extreme rays of {v>=0: Ev=0} have precisely the minimal nonzero
    # supports. All arithmetic here is integer; no numerical LP decisions.
    n=len(T(k))
    G={1<<j:tuple(int(i==j) for i in range(n)) for j in range(n)}
    for row in sorted(E,key=lambda r:sum(bool(x) for x in r)):
        pos=[]; neg=[]; keep={}
        for mask,v in G.items():
            a=sum(x*y for x,y in zip(row,v))
            if a>0: pos.append((mask,v,a))
            elif a<0: neg.append((mask,v,-a))
            else: keep[mask]=v
        cand={m|p:(v,a,w,b) for m,v,a in pos for p,w,b in neg if (m|p) not in keep}
        for m in minimal(list(keep)+list(cand)):
            if m not in keep:
                v,a,w,b=cand[m]
                u=tuple(b*x+a*y for x,y in zip(v,w)); d=reduce(gcd,u)
                keep[m]=tuple(x//d for x in u)
        G={m:keep[m] for m in minimal(keep)}
    return G
def kempe(k):
    tt=T(k); idx={t:j for j,t in enumerate(tt)}; rules=[]
    for j,t in enumerate(tt):
        for d in (1,2,3):
            g=[c not in (0,d) for c in t]; opts=set()
            for p in ncparts(k):
                if any(p[a]==p[b] and g[a]!=g[b] for a,b in combinations(range(k),2)): continue
                if any(g[a]==g[a-1] and p[a]!=p[a-1] for a in range(k)): continue
                u={idx[norm(tuple(c^d if m>>z&1 else c for c,z in zip(t,p)))] for m in range(1<<(max(p)+1))}
                opts.add(sum(1<<b for b in u))
            rules.append((j,minimal(opts)))
    return rules
@lru_cache(None)
def signed(k):
    # In the exterior, contract a non-boundary diagonal. The resulting
    # two regions meet only at the identified vertex; either can carry
    # its own auxiliary disk and further contractions.
    I={2:0,3:0,4:2,5:3,6:4}[k]
    ss=set(minimal(library(k,I)[0])); tt=T(k)
    for a,b in combinations(range(k),2):
        l=b-a; r=k-l
        if min(l,r)<2: continue
        def pull(s,seg):
            dic={v:i for i,v in enumerate(T(len(seg)))}
            return sum(1<<i for i,t in enumerate(tt) if t[a]==t[b] and s>>dic[norm(tuple(t[u] for u in seg))]&1)
        L=[pull(s,list(range(a,b))) for s in signed(l)]
        R=[pull(s,list(range(b,k))+list(range(a))) for s in signed(r)]
        ss.update(v&w for v in L for w in R if v&w)
    return minimal(ss)

for k,I in ((4,2),(5,3),(6,4)):
    sig,noch=library(k,I); mins=minimal(sig); n=len(T(k)); E=equations(k)
    rays0=rays(k,E); rules=kempe(k); signed0=signed(k)
    assert all(any(m>>j&1 and m&s==m for m in rays0) for s in sig for j in bits(s))
    assert all(all(s&w for w in signed0) for s in noch)
    rayrules=[(j,[m for m in rays0 if m>>j&1]) for j in range(n)]
    def test(req,include_rays):
        clauses=[]; aux={}
        for j,opts in rules+(rayrules if include_rays else []):
            if (1<<j) in opts: continue
            c=[-1-j]
            for m in opts:
                if m not in aux:
                    z=aux[m]=1+n+len(aux)
                    clauses.extend([[-z,1+u] for u in bits(m)])
                c.append(aux[m])
            clauses.append(c)
        clauses.extend([[1+j for j in bits(w)] for w in req])
        clauses.extend([[-1-j for j in bits(s)] for s in mins])
        with Solver(name='g4',bootstrap_with=clauses) as sol:
            if not sol.solve(): return "complete"
            used={i for i in range(n) if sol.get_model()[i]>0}
            for j in sorted(used):
                if sol.solve(assumptions=[-1-u for u in range(n) if u not in used or u==j]):
                    used={i for i in range(n) if sol.get_model()[i]>0}
            return ("abstract gap",len(used),sum(1<<i for i in used))
    print("k,cyclic trace orbits,cap signatures,minimal,linear dimension,extreme rays by support size,"
          " signed exterior requirements,cover outcomes (ordinary,ordinary+counts,chordless signed,chordless signed+counts),sec:",
          k,n,len(sig),len(mins),n-len(E),dict(sorted(Counter(m.bit_count() for m in rays0).items())),
          len(signed0),[test(req,r) for req in (mins,signed0) for r in (False,True)],round(time.monotonic()-start,2),flush=True)
```
