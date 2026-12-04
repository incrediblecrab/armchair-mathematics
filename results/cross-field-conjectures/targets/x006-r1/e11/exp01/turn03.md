```python
from itertools import product, permutations
from functools import lru_cache
from collections import Counter
import base64, hashlib, json, time, zlib

levels = (0, 1, 2, 5)
C = [(s*x,s*y,s,s) for s in (1,-1) for x,y in product(levels,repeat=2)]
def le(a,b):
    return all(x<=y for x,y in zip(a,b))
def minimal(F):
    out=[]
    for z in sorted(set(F),key=lambda z:(sum(z),z)):
        if not any(le(y,z) for y in out):
            out.append(z)
    return tuple(out)
def step(F,c):
    x,y,s,_=C[c]; out=[]
    for p,b,d,q,e,h in F:
        for j in range(3):
            a,B=p+s,b+s
            if j==2:
                if s>0: B-=4*s
                else: a-=4*s
            if max(a,B)>4: continue
            dx=x*(1-4*(j==0)); dy=y*(1-4*(j==1))
            Q=min(q+dx,d+dx-4*max(0,-x if j==0 else x))
            H=min(h+dy,e+dy-4*max(0,-y if j==1 else y))
            if max(Q,H)<=0:
                out.append((min(a,B),max(a,B),d+dx,Q,e+dy,H))
    return minimal(out)
@lru_cache(maxsize=300000)
def attains(f,z):
    return any(le(y,z) for y in f)
def covers(f,g):
    return all(attains(f,z) for z in g)

F=[((0,)*6,)]; W=[()]; edges=[]
for i,f in enumerate(F):
    for c in range(32):
        v=step(f,c); edges.append(v)
        if not any(covers(v,g) for g in F):
            F.append(v); W.append(W[i]+(c,))
ids=[i for i,f in enumerate(F) if not any(i!=j and covers(f,g) for j,g in enumerate(F))]
witness=sum(len(next(F[j] for j in ids if covers(edges[32*i+c],F[j])))
            for i in ids for c in range(32))
W=[W[i] for i in ids]; F=[F[i] for i in ids]
blob=zlib.compress(bytes(v for w in W for v in (len(w),*w)),9)
print("active refs, transitions, first-target witnesses:",len(ids),len(ids)*32,witness,
      "depths:",sorted(Counter(map(len,W)).items()),flush=True)
print("word list, base85(zlib(length byte, column IDs, ...)):",
      base64.b85encode(blob).decode(),flush=True)

# Original inequalities on ownership masks, including every earlier prefix.
def labeled(w):
    m=len(w)
    rows=[]
    for i in range(4):
        row={}
        for mask in range(1<<m):
            T=U=R=0
            for t,c in enumerate(w):
                u=C[c][i]; own=(mask>>t)&1
                T+=u; U+=u*own
                R=max(R,-u if own else u)
                if T-4*U>4*R: break
            else:
                d=T-4*U; row[mask]=(d,d-4*R)
        rows.append(row)
    states=[]
    for a in product(range(4),repeat=m):
        masks=[0]*4
        for t,i in enumerate(a): masks[i]|=1<<t
        if all(masks[i] in rows[i] for i in range(4)):
            states.append(sum((rows[i][masks[i]] for i in range(4)),()))
    return minimal(states)
def cap(d,q):
    return max(k for k in range(5) if k*d+(4-k)*q<=0)
def maximal(V):
    return tuple(tuple(-a for a in v) for v in minimal(tuple(-a for a in v) for v in V))
L=[labeled(w) for w in W]
LC=[maximal(tuple(cap(*z[i:i+2]) for i in range(0,8,2)) for z in f) for f in L]
RC=[maximal((cap(d,q),cap(e,h),4-max(0,A),4-max(0,B))
            for a,b,d,q,e,h in f for A,B in ((a,b),(b,a))) for f in F]
print("labeled minimal states total/max:",sum(map(len,L)),max(map(len,L)),
      "equal labeled and lifted capacity frontiers:",sum(x==y for x,y in zip(LC,RC)),flush=True)

# For fixed suffix signs and a given descending magnitude order in a row,
# project onto each top-l set T at each suffix prefix P. Let h be the
# maximum of 0 and sum_{j in P intersect T} sign_j(1-4*own_j).
# A path is fair for EVERY magnitude vector in this order cone iff h<=cap.
# Indeed integrate the projected deficit over thresholds x. Up to the
# seed repair R, each layer contributes at most h; above R, it contributes
# at most 4 if a suffix repair is eligible, and at most 0 otherwise.
# Necessity: test a top-l indicator scaled to R, or to infinity if h>4.
def rank_masks(sign):
    k=len(sign); N=4**k; ns=1<<k
    perms=list(permutations(range(k)))
    ranktest=[]
    for pi in perms:
        s=0; subsets={0}
        for t in pi:
            s|=1<<t
            subsets.update(s&((1<<j)-1) for j in range(1,k+1))
        ranktest.append(tuple(subsets))
    arow=[]
    for m in range(ns):
        w=[v*(1-4*((m>>j)&1)) for j,v in enumerate(sign)]
        vals=[sum(w[j] for j in range(k) if S>>j&1) for S in range(ns)]
        arow.append([max(vals[S] for S in test) for test in ranktest])
    owners=[tuple(sum(1<<j for j,r in enumerate(a) if r==i) for i in range(4))
            for a in product(range(4),repeat=k)]
    result=[]
    for i in range(4):
        B=[sum(1<<n for n,ms in enumerate(owners) if ms[i]==m) for m in range(ns)]
        result.append([[sum(B[m] for m in range(ns) if arow[m][r]<=u)
                        for u in range(5)] for r in range(len(perms))])
    return result,N

def irredundant_menus(V):
    out=[]
    for v in sorted(set(V),key=int.bit_count):
        if not any((v&w)==w for w in out):
            out.append(v)
    return out

def rank_check(caps,B,N):
    whole=(1<<(len(caps)*N))-1
    choices=[]
    for i in range(4):
        menus=irredundant_menus(sum(tab[v[i]]<<(j*N) for j,v in enumerate(caps))
                                for tab in B[i])
        if menus[0]==0: return False
        choices.append(menus)
    choices.sort(key=lambda xs:(len(xs),sum(x.bit_count() for x in xs)))
    guaranteed=[whole]*5
    for i in range(3,-1,-1):
        m=guaranteed[i+1]
        for x in choices[i]: m &= x
        guaranteed[i]=m
    def visit(i,v):
        if not v: return False
        if v & guaranteed[i]: return True
        return all(visit(i+1,v&x) for x in choices[i])
    return visit(0,whole)

start=time.monotonic()
for k in range(1,5):
    for s in product((1,-1),repeat=k):
        B,N=rank_masks(s)
        @lru_cache(None)
        def test(front):
            return rank_check(front,B,N)
        bad=[i for i,front in enumerate(LC) if not test(front)]
        rbad=[i for i,front in enumerate(RC) if not test(front)]
        print("".join("+" if j==1 else "-" for j in s),
              "unresolved labeled/lifted:",len(bad),len(rbad),
              "labeled IDs:",bad[:12],"sec:",round(time.monotonic()-start,1),flush=True)
```
