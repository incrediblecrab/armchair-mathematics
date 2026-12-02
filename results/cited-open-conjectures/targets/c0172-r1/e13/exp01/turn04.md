```python
from itertools import combinations
from collections import Counter, defaultdict
import numpy as np
from pysat.solvers import Solver

# Lengthen the degree-three rim chain of the smallest flip failure.
# Path lengths are (1,2,t+1); the last path runs from 1 to 0 through t
# internal vertices. Enumerate every triangular collar on the first
# sector with no leaf or one leaf at any of its three core corners.
def records():
    for site in [None,0,1,2]:
        w=[0,1,2]
        n=3
        if site is not None:
            w[site+1:site+1]=[n,w[site]]
            n+=1
        L=len(w)
        T=(n,n+1,n+2)
        D,E,Z=n+3,n+4,n+5
        for a,b,c in combinations(range(L),3):
            run=[T[0] if a<=i<b else T[1] if b<=i<c else T[2] for i in range(L)]
            used=defaultdict(set)
            F=[]
            for i,x in enumerate(w):
                s={run[i-1],run[i]}
                if used[x]&s: break
                used[x].update(s)
                F.append((x,w[(i+1)%L],run[i]))
                if len(s)==2: F.append((x,run[i-1],run[i]))
            else:
                F += [T,(0,2,D),(0,Z,D),(2,1,E),(2,D,E),(1,E,Z),(D,E,Z)]
                yield (site,(a,b,c)),F,[T,(D,E,Z)],Z

def disk(F,Z,t):
    p=[1]+list(range(Z+1,Z+1+t))+[0]
    return F+[(a,b,Z) for a,b in zip(p,p[1:])],p

def centered(F,M):
    n=max(map(max,F))+1
    H=[f for f in F if f not in M]
    for i,f in enumerate(M):
        H.extend((n+i,x,y) for x,y in combinations(f,2))
    A=[set() for _ in range(n+len(M))]
    for f in H:
        for x in f: A[x].update(set(f)-{x})
    return A

def edges(t): return [tuple(sorted(e)) for e in combinations(t,2)]

def flip(F,M,r):
    n=max(map(max,F))+1
    S=F+[(n,x,r[i-1]) for i,x in enumerate(r)]
    opp=defaultdict(list)
    for f in S:
        for i,v in enumerate(f):
            opp[tuple(sorted((f[i-1],f[(i+1)%3])))].append(v)
    assert n+1-len(opp)+len(S)==2 and all(len(l)==2 for l in opp.values())
    A=[set() for _ in range(n)]
    for f in F:
        for v in f: A[v].update(set(f)-{v})
    ix={e:i+1 for i,e in enumerate(opp)}
    cnf=[]; incoming=defaultdict(list)
    for e,(u,v) in opp.items():
        if u!=v: incoming[tuple(sorted((u,v)))].append(ix[e])
        else: cnf.append([-ix[e]])
    for f in S:
        cnf.extend([-ix[e],-ix[g]] for e,g in combinations(edges(f),2))
    k=len(ix); keep={}
    for e in sorted(set(ix)|set(incoming)):
        k+=1; keep[e]=k
        lits=([-ix[e]] if e in ix else [])+incoming[e]
        cnf.append([-k]+lits)
        cnf.extend([k,-p] for p in lits)
    for f in M: cnf.extend([keep[e]] for e in edges(f))
    touched=set().union(*M)
    for v,N in enumerate(A):
        if v in touched: continue
        choices=[]
        for Q in combinations(N,min(3,len(N))):
            es=edges(Q)
            if all(e in keep for e in es):
                k+=1; choices.append(k)
                cnf.extend([-k,keep[e]] for e in es)
        cnf.append(choices)
    with Solver(name='g3',bootstrap_with=cnf) as s: return s.solve()

pc=np.array([i.bit_count() for i in range(16)],np.uint8)
def fixedrows(n,T):
    free=sorted(set(range(n))-set(T))
    for start in range(0,4**len(free),16384):
        u=np.arange(start,min(start+16384,4**len(free)),dtype=np.uint64)
        C=np.zeros((n,len(u)),np.uint8)
        for i,x in enumerate(T): C[x]=i
        for i,x in enumerate(free): C[x]=(u>>(2*i))&3
        yield C

def seen(C,N):
    return np.bitwise_or.reduce(np.uint8(1)<<C[sorted(N)],axis=0)

# Coefficients multiply walks on two parity paths. Every chain vertex
# has neighborhood {predecessor, successor, Z}. For t>=2 this means
# the whole path avoids color(Z) and colors at distance two differ.
# All fixed vertices except the hubs and Z already have final neighborhoods.
def coefficients(F,M,Z):
    A=centered(F,M)
    coeff=[Counter(),Counter()]
    stable=0
    for C in fixedrows(len(A),M[0]):
        good=np.ones(C.shape[1],dtype=bool)
        for v,N in enumerate(A):
            if v not in (0,1,Z): good &= pc[seen(C,N)]>=min(3,len(N))
        good &= (C[1]!=C[Z]) & (C[0]!=C[Z])
        C=C[:,good]
        if not C.shape[1]: continue
        left,right=C[1],C[0]
        sz=seen(C,A[Z])
        assert np.all(pc[sz]>=2) # the other marked face is rainbow
        sl,sr=seen(C,A[1]),seen(C,A[0])
        for a in range(4):       # first internal chain color
            for b in range(4):   # last internal chain color
                ok=(a!=C[Z]) & (b!=C[Z])
                ok &= pc[sl|(1<<a)]>=min(3,len(A[1])+1)
                ok &= pc[sr|(1<<b)]>=min(3,len(A[0])+1)
                if not ok.any(): continue
                stable+=int(np.count_nonzero(ok & (pc[sz]>=3)))
                # Subtract paths confined to Z's two already seen colors.
                # If only two are seen they are precisely D's and E's,
                # hence both differ from Z; both hubs are already in sz.
                bad=ok & (pc[sz]==2) & ((sz&(1<<a))!=0) & ((sz&(1<<b))!=0)
                for parity,(eq1,eq2) in enumerate(((left==b,a==right),
                        (left==right,np.full(len(left),a==b,dtype=bool)))):
                    for k,sel,sign in ((3,ok,1),(2,bad,-1)):
                        hist=np.bincount((2*eq1+eq2)[sel].astype(int),minlength=4)
                        for i,h in enumerate(hist):
                            if h: coeff[parity][k,i//2,i%2]+=sign*int(h)
    return coeff,stable

def walks(k,e,d):
    a=(k-1)**d+(-1)**d*(k-1 if e else -1)
    assert a%k==0
    return a//k

def evaluate(cf,t):
    assert t>=2
    m,p=divmod(t,2)
    return 24*sum(h*walks(k,e,m+p)*walks(k,f,m)
                  for (k,e,f),h in cf[p].items())

def direct(F,M):
    A=centered(F,M)
    total=0
    for C in fixedrows(len(A),M[0]):
        ok=np.ones(C.shape[1],dtype=bool)
        for v,N in enumerate(A): ok &= pc[seen(C,N)]>=min(3,len(N))
        total+=int(ok.sum())
    return 24*total

stats=Counter(); ranges=defaultdict(list); stablemin=None
leafcheck=False
for key,F,M,Z in records():
    cf,stable=coefficients(F,M,Z)
    assert stable>0   # K3 has a walk of every length >=2 between any endpoints
    stablemin=stable if stablemin is None else min(stablemin,stable)
    vals={t:evaluate(cf,t) for t in (2,3,4,5,6,12,40,100)}
    assert min(vals.values())>0
    for t,v in vals.items(): ranges[t].append(v)
    for t in (2,3,4,5,6,12):
        G,r=disk(F,Z,t)
        cert=flip(G,M,r)
        stats[t,cert]+=1
        if t>=4: assert not cert
        if (key[0] is None and t in (2,3)) or (key[0] is not None and not leafcheck and t==2):
            assert vals[t]==direct(G,M)
            print("Direct centered-graph check",key,t,vals[t],flush=True)
            if key[0] is not None: leafcheck=True
    if key[0] is None:
        print("Bare family coefficients (before factor 24)",[dict(x) for x in cf],flush=True)
        print("Bare family counts",vals,flush=True)
print("Geometry records",len(ranges[2]),"minimum stable fixed-row/endpoint choices",stablemin)
print("Flip test counts",sorted(stats.items()))
print("Labeled count ranges",{t:(min(v),max(v)) for t,v in ranges.items()})
```
