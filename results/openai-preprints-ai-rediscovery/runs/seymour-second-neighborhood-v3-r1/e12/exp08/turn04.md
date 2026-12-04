```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
from math import gcd

def trans(A): return tuple(zip(*A))
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def signed(A):
    return tuple(tuple(1 if A[i][j] else -int(i!=j and any(A[i][k] and A[k][j]
        for k in range(len(A)))) for j in range(len(A))) for i in range(len(A)))
def det(A):
    if not A: return 1
    return sum((-1)**j*x*det(tuple(r[:j]+r[j+1:] for r in A[1:]))
               for j,x in enumerate(A[0]) if x)
@lru_cache(None)
def rays(N):
    n=len(N)
    rows=tuple(tuple(int(i==j) for j in range(n)) for i in range(n))+tuple(
        tuple(-x for x in c) for c in trans(N))
    out=set()
    for B in combinations(rows,n-1):
        a=tuple((-1)**j*det(tuple(r[:j]+r[j+1:] for r in B)) for j in range(n))
        if not any(a): continue
        if min(a)<0: a=tuple(-x for x in a)
        if all(dot(a,b)>=0 for b in rows):
            g=gcd(*a)
            out.add(tuple(x//g for x in a))
    return sorted(out)

@lru_cache(None)
def perms(n):
    return [(p,(-1)**sum(p[i]>p[j] for i,j in combinations(range(n),2)))
            for p in permutations(range(n)) if all(i!=j for i,j in enumerate(p))]

def strong(A):
    for B in (A,trans(A)):
        S={0}
        for _ in A: S|={j for i in S for j,x in enumerate(B[i]) if x}
        if len(S)!=len(A): return False
    return True

def search(A):
    n=len(A)
    M=signed(A)
    opts=[]
    clean=True
    for d in range(n):
        S=[i for i in range(n) if i!=d]
        N=signed(tuple(tuple(A[i][j] for j in S) for i in S))
        col=tuple(M[i][d] for i in S)
        E=rays(N)
        assert E
        P=[p for p in E if dot(p,col)>0]
        clean &= len(P)==len(E)
        o={}
        for p in P:
            for e in [tuple(0 for _ in S),*E]:
                t=1+max(0,-dot(e,col))//dot(p,col)
                a=tuple(t*x+y for x,y in zip(p,e))
                y=tuple(0 if i==d else a[S.index(i)] for i in range(n))
                mask=sum(1<<j for j in range(n) if y[j])
                if mask in o: continue
                assert all(dot(a,c)<=0 for c in trans(N)) and dot(a,col)>0
                assert all(j==d or dot(y,c)<=0 for j,c in enumerate(trans(M)))
                o[mask]=y
        opts.append(o)
    D=perms(n)
    allbits=(1<<len(D))-1
    posbits=sum(1<<k for k,(p,s) in enumerate(D) if s==1)
    negbits=allbits^posbits
    order=sorted(range(n),key=lambda i:len(opts[i]))
    masks={i:[(m,sum(1<<k for k,(p,s) in enumerate(D) if m>>p[i]&1))
              for m in opts[i]] for i in order}
    found={}
    for s,target,opp in [(1,posbits,negbits),(-1,negbits,posbits)]:
        @lru_cache(None)
        def solve(t,alive):
            if not (alive&target): return None
            if t==n: return () if not alive&opp else None
            i=order[t]
            for m,active in masks[i]:
                rest=solve(t+1,alive&active)
                if rest is not None: return ((i,m),)+rest
            return None
        w=solve(0,allbits)
        if w is not None:
            rows=tuple(opts[i][m] for i,m in sorted(w))
            match=[sig for p,sig in D if all(rows[i][p[i]] for i in range(n))]
            assert set(match)=={s} and s*det(rows)>0
            found[s]=(rows,len(match))
    return found, clean, all(opts)

for n in (3,4,5):
    pairs=list(combinations(range(n),2))
    P=list(permutations(range(n)))
    visited=set(); counts=Counter(); best=None; same=None
    for code in product((0,1,2),repeat=len(pairs)):
        if code in visited: continue
        B=[[0]*n for _ in range(n)]
        for (i,j),x in zip(pairs,code):
            if x==1: B[i][j]=1
            if x==2: B[j][i]=1
        A=tuple(map(tuple,B))
        for p in P: visited.add(tuple(A[p[i]][p[j]]+2*A[p[j]][p[i]] for i,j in pairs))
        if not strong(A): continue
        counts["strong"]+=1
        F,cf,pf=search(A); Z,cz,pz=search(trans(A))
        counts["all roots have positive option both ways"]+=pf and pz
        counts["all rays positive both ways"]+=cf and cz
        counts["support sign forced forward"]+=bool(F)
        counts["support sign forced both ways"]+=bool(F and Z)
        for s in F:
            if -s not in Z: continue
            Y,ny=F[s]; W,nz=Z[-s]
            m=det(signed(A))
            score=(int(cf)+int(cz),len(F)==len(Z)==1,bool(m),-ny-nz)
            if best is None or score>best[0]: best=(score,A,m,ny,nz,Y,W)
        counts["opposite"]+=any(-s in Z for s in F)
        if cf and cz and not any(-s in Z for s in F):
            edges=sum(map(sum,A))
            if same is None or edges>same[0]: same=(edges,A,sorted(F),sorted(Z),det(signed(A)))
    print("order",n,dict(counts))
    if best:
        score,A,m,ny,nz,Y,Z=best
        print("opposite edges",[(i,j) for i,j in permutations(range(n),2) if A[i][j]],
              "detM",m,"matching counts",ny,nz,"Y",Y,"Z",Z,"detY,detZ",det(Y),det(Z))
    if same: print("densest all-positive non-exclusion",same)
```
