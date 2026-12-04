```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
from math import gcd

def signed(A):
    return tuple(tuple(1 if A[i][j] else
                       -int(i != j and any(A[i][k] and A[k][j] for k in range(len(A))))
                       for j in range(len(A))) for i in range(len(A)))

def tr(A):
    return tuple(zip(*A))

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def det(A):
    if not A: return 1
    return sum((-1)**j * x * det([r[:j]+r[j+1:] for r in A[1:]])
               for j,x in enumerate(A[0]) if x)

@lru_cache(None)
def rays(N):
    # Extreme rays of y>=0, y^T N<=0: intersect k-1 independent active planes.
    k=len(N)
    rows=[tuple(int(i==j) for j in range(k)) for i in range(k)]
    rows+= [tuple(-x for x in c) for c in tr(N)]
    ans=set()
    for B in combinations(rows,k-1):
        a=tuple((-1)**j*det([b[:j]+b[j+1:] for b in B]) for j in range(k))
        if not any(a): continue
        if min(a)<0: a=tuple(-x for x in a)
        if all(dot(a,b)>=0 for b in rows):
            g=gcd(*a)
            ans.add(tuple(x//g for x in a))
    return sorted(ans)

def info(A):
    n=len(A)
    M=signed(A)
    opts=[]
    clean=True
    for d in range(n):
        S=[j for j in range(n) if j!=d]
        N=signed(tuple(tuple(A[i][j] for j in S) for i in S))
        col=[M[i][d] for i in S]
        E=rays(N)
        assert E
        pos=[r for r in E if dot(r,col)>0]
        if len(pos)!=len(E): clean=False
        o={}
        def add(a):
            support=sum(1<<j for j,x in zip(S,a) if x)
            if support not in o:
                y=tuple(0 if j==d else a[S.index(j)] for j in range(n))
                assert y[d]==0 and all(dot(a,c)<=0 for c in tr(N))
                assert dot(a,col)>0
                assert all(j==d or dot(y,c)<=0 for j,c in enumerate(tr(M)))
                o[support]=y
        for p in pos:
            add(p)
            # To preserve any prescribed matched coordinate under support reduction,
            # keep one ray containing it and one ray giving positive diagonal.
            for e in E:
                t=1+max(0,-dot(e,col))//dot(p,col)
                add(tuple(t*x+y for x,y in zip(p,e)))
        opts.append(o)
    @lru_cache(None)
    def peel(R,C):
        if not R: return {1:()}
        res={}
        for i in range(n):
            if not (R>>i)&1: continue
            for mask,y in opts[i].items():
                avail=C&mask
                if avail.bit_count()!=1: continue
                sign=(-1)**((R% (1<<i)).bit_count()+(C%(avail)).bit_count())
                for s,wit in peel(R^(1<<i), C^avail).items():
                    res.setdefault(sign*s, ((i,y),)+wit)
            if len(res)==2: break
        return res
    P=peel((1<<n)-1,(1<<n)-1)
    return {s:tuple(y for i,y in sorted(wit)) for s,wit in P.items()},clean

def strong(A):
    def reach(B):
        seen={0}
        for _ in B:
            seen |= {j for i in seen for j,x in enumerate(B[i]) if x}
        return len(seen)==len(B)
    return reach(A) and reach(tr(A))

for n in (3,4,5):
    pairs=list(combinations(range(n),2))
    perms=list(permutations(range(n)))
    visited=set()
    counts=Counter()
    best=None
    for code in product((0,1,2),repeat=len(pairs)):
        if code in visited: continue
        B=[[0]*n for _ in range(n)]
        for (i,j),x in zip(pairs,code):
            if x==1: B[i][j]=1
            if x==2: B[j][i]=1
        A=tuple(map(tuple,B))
        for p in perms:
            visited.add(tuple(A[p[i]][p[j]]+2*A[p[j]][p[i]] for i,j in pairs))
        if not strong(A): continue
        counts["strong"]+=1
        F,cf=info(A)
        Z,cz=info(tr(A))
        counts["both one or more"]+=bool(F and Z)
        choices=[s for s in F if -s in Z]
        if not choices: continue
        counts["opposite"]+=1
        counts["opposite and all rays positive diagonal"]+=cf and cz
        counts["opposite and unambiguous"]+=len(F)==len(Z)==1
        m=det(signed(A))
        counts["opposite and nonsingular M"]+=bool(m)
        s=choices[0]
        score=(int(cf)+int(cz),len(F)==len(Z)==1,bool(m),-sum(map(sum,B)))
        if best is None or score>best[0]:
            best=(score,code,A,m,s,F[s],Z[-s])
    print("order",n,dict(counts))
    if best:
        score,code,A,m,s,Y,Z=best
        print("score",score,"code",code,"det M",m,"edges",
              [(i,j) for i in range(n) for j in range(n) if A[i][j]])
        print("Y",Y,"det",det(Y),"Z",Z,"det",det(Z))
        assert det(Y)*det(Z)<0
```

