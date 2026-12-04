```python
from itertools import combinations, product
from functools import reduce, lru_cache
from operator import or_
from fractions import Fraction as F
from math import lcm
from collections import Counter
import random, time
import numpy as np
from scipy.optimize import linprog

# Each edge domain consists of all gauge translates (a+t,b-t) of
# a prescribed shape pair. This fixes two-step returns on the diagonal,
# while permitting independent translations of the competing off-diagonal paths.
start=time.monotonic()
rng=random.Random(741365)
g=6
Z=range(g)
U=(1<<g)-1
pc=int.bit_count
def mk(xs): return reduce(or_,(1<<(x%g) for x in xs),0)
def bits(a): return [x for x in Z if (a>>x)&1]
rot=[[mk(x+t for x in bits(a)) for t in Z] for a in range(U+1)]
sh=[frozenset(r) for r in rot]
neg=[mk(-x for x in bits(a)) for a in range(U+1)]
ss=[[mk(x+y for x in bits(a) for y in bits(b)) for b in range(U+1)] for a in range(U+1)]
def canon(a): return min(sh[a])
def ANY(xs): return reduce(or_,xs,0)
@lru_cache(None)
def ext(keys):
    if not keys: return frozenset([0])
    return frozenset(a|b for a in ext(keys[:-1]) for b in sh[keys[-1]])
def coverings(parts): return ext(tuple(sorted(canon(a) for a in parts if a)))
@lru_cache(None)
def bounds(keys):
    sizes=list(map(pc,ext(keys)))
    return min(sizes),max(sizes)
def boxdata(A):
    n=len(A); I=range(n)
    lo=np.zeros((n,n),int); hi=lo.copy()
    paths={}; fixed={}
    for i,l in product(I,repeat=2):
        ps={k:ss[A[i][k]][A[k][l]] for k in I if k!=i and k!=l}
        if i!=l: ps[l]=A[i][l]
        paths[i,l]=ps
        if i==l:
            m=M=pc(ANY(ps.values()))
        else: m,M=bounds(tuple(sorted(canon(a) for a in ps.values() if a)))
        lo[i,l]=2*pc(A[i][l])-M; hi[i,l]=2*pc(A[i][l])-m
    return lo,hi,paths

pool={}
for a in range(U+1):
    for b in range(U+1):
        if not (a&neg[b]):
            key=pc(a),pc(b)
            if (a,b)==min((rot[a][t],rot[b][-t%g]) for t in Z):
                pool.setdefault(key,[]).append((a,b))
def sample(it):
    n=(3,4,4,5,5)[it%5]
    I=range(n); A=[[0]*n for _ in I]
    for i,d in combinations(I,2):
        deg=rng.choices([(0,0),(1,0),(1,1),(2,0),(2,1),(2,2),(3,1),(3,0),(3,2),(2,4),(3,3)],
                        [2,6,13,5,13,9,6,2,4,2,2])[0]
        if rng.randrange(2): deg=deg[::-1]
        opts=pool[deg]
        # Bias towards low return degree and repeated representations.
        a,b=min(rng.choices(opts,k=rng.choice([1,2,4,10])),
                key=lambda p:pc(ss[p[0]][p[1]]))
        A[i][d],A[d][i]=a,b
    return A

def makecuts(A,paths):
    n=len(A); I=range(n); cs=[]
    for i,d in product(I,repeat=2):
        a=A[i][d]
        if not a: continue
        extern=[]
        for l in I:
            other=[p for k,p in paths[i,l].items() if k!=d]
            extern.append([ANY(other)] if l==i else coverings(other))
        D=a
        while D:
            L=[]
            for l in I:
                old=paths[i,l][d]
                new=(a^D) if l==d else ss[a^D][A[d][l]]
                private=old & ~new
                L.append(min(pc(private&~e) for e in extern[l]))
            cs.append((i,d,D,L))
            D=(D-1)&a
    return cs
def sys(lo,hi,cs,k):
    n=len(lo); I=range(n); S=[]
    for i in I:
        S+=[(('lo',i),list(lo[i]),int(i==k)),(('hi',i),list(-hi[i]),-int(i==k))]
    for i,d,D,L in cs:
        v=L.copy(); v[d]-=2*pc(D)
        S.append(((i,d,D),v,-int(i==k)))
    return S
def lp(S):
    H=np.array([v for _,v,b in S]); b=np.array([b for _,v,b in S])
    return linprog(np.ones(H.shape[1]),A_ub=H,b_ub=b,bounds=(0,None),method='highs'),H,b
def feasible(S,r):
    x=[F(float(z)).limit_denominator(100000) for z in r.x]
    if min(x)>=0 and all(sum(int(a)*z for a,z in zip(v,x))<=int(b) for _,v,b in S):
        return list(map(str,x))
def cert(S,H,b):
    m=len(b); n=H.shape[1]
    r=linprog(np.ones(m),A_ub=np.vstack([-H.T,b]),b_ub=[0]*n+[-1],bounds=(0,None),method='highs')
    if not r.success: return None
    y=[F(float(t)).limit_denominator(100000) for t in r.x]
    D=lcm(*(a.denominator for a in y)); y=[int(a*D) for a in y]
    v=[sum(t*int(e[1][j]) for t,e in zip(y,S)) for j in range(n)]
    rhs=sum(t*int(e[2]) for t,e in zip(y,S))
    if min(y)>=0 and min(v)>=0 and rhs<0:
        return [(t,e) for t,e in zip(y,S) if t],v,rhs
def show(A,lo,hi,lights,k,proof,old):
    print("A(fwd/rev masks, opposite translates on each pair)",A)
    print("Qlo",lo.tolist(),"Qhi",hi.tolist(),"light candidates",lights,"k",k)
    print("certificate",proof,"singleton feasible columns",old,flush=True)
stats=Counter(); best=0
for it in range(50000):
    if time.monotonic()-start>260: break
    A=sample(it); I=range(len(A))
    lo,hi,paths=boxdata(A)
    if min(hi.max(axis=1))<=0: continue
    cs=makecuts(A,paths)
    lights=[d for d in I if all(sum(L)<2*pc(D) for i,j,D,L in cs if j==d)]
    if not lights: continue
    # Prefer cases where joints really strengthen the singletons.
    singles=[z for z in cs if pc(z[2])==1]
    lookup={(i,d,D):L for i,d,D,L in singles}
    if not any(any(L[l]>sum(lookup[i,d,1<<t][l] for t in bits(D)) for l in I)
               for i,d,D,L in cs if pc(D)>1): continue
    stats["light+synergy"]+=1
    k0=rng.randrange(len(A))
    S=sys(lo,hi,singles,k0); r,_,_=lp(S)
    if not r.success: continue
    cols={k0:feasible(S,r)}
    for k in I:
        if k not in cols:
            S=sys(lo,hi,singles,k); r,_,_=lp(S)
            if not r.success: break
            cols[k]=feasible(S,r)
    if len(cols)!=len(A) or not all(cols.values()): continue
    stats["singleton LP feasible"]+=1
    for k in I:
        S=sys(lo,hi,cs,k); r,H,b=lp(S)
        if r.status==2:
            proof=cert(S,H,b)
            if proof:
                print("trial",it); show(A,lo,hi,lights,k,proof,cols)
                best=2; break
    if best==2: break
    if best==0 and any(sum(L)>=2*pc(D) and all(sum(lookup[i,d,1<<t])<2 for t in bits(D))
                        for i,d,D,L in cs if pc(D)>1):
        print("joint-only light obstruction (not all light choices eliminated)",it,A,lights,
              [(i,d,D,L) for i,d,D,L in cs if pc(D)>1 and sum(L)>=2*pc(D)
               and all(sum(lookup[i,d,1<<t])<2 for t in bits(D))][:2],flush=True)
        best=1
print("trials",it+1,"counts",dict(stats),"best",best,flush=True)
```
