```python
from itertools import combinations as C, permutations, product
from functools import lru_cache
from collections import Counter
from fractions import Fraction as Q
from math import gcd

cache = lru_cache(None)

@cache
def maskmap(n,p):
    return tuple(sum(1 << j for j,i in enumerate(p) if m >> i & 1)
                 for m in range(1 << n))

def restrict(g,p):
    tab = maskmap(len(g),p)
    return tuple(tab[g[i]] for i in p)

def canonical(g):
    # Sort degree classes before permuting within them.
    blocks = {}
    for i,b in enumerate(g):
        key = b.bit_count(),sum((a >> i) & 1 for a in g)
        blocks.setdefault(key,[]).append(i)
    choices = (permutations(blocks[k]) for k in sorted(blocks))
    return min((restrict(g,p),p) for t in product(*choices)
               for p in (sum(t,()),))

def strong(g):
    for i in range(len(g)):
        s = 1 << i
        while True:
            t = s
            for j,b in enumerate(g):
                if s >> j & 1:
                    t |= b
            if t == s:
                break
            s = t
        if s != (1 << len(g))-1:
            return False
    return True

def extend(gs,n):
    out = set()
    for g in gs:
        for t in product(range(3),repeat=n-1):
            h = tuple(b | (int(t[i]==1) << (n-1)) for i,b in enumerate(g)) + (
                sum(1 << i for i,v in enumerate(t) if v==2),)
            if n < 6 or strong(h):
                out.add(canonical(h)[0])
    return sorted(out)

@cache
def matrix(g):
    M = []
    for i,b in enumerate(g):
        s = 0
        for k,a in enumerate(g):
            if b >> k & 1:
                s |= a
        s &= ~(b | (1 << i))
        M.append(tuple(((b >> j)&1)-((s >> j)&1) for j in range(len(g))))
    return tuple(M)

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

@cache
def det(A):
    if not A:
        return 1
    return sum((-1)**j*t*det(tuple(r[:j]+r[j+1:] for r in A[1:]))
               for j,t in enumerate(A[0]) if t)

def extreme(M):
    n = len(M)
    rays = set()
    for k in range(1,n+1):
        for I in C(range(n),k):
            for J in C(range(n),k-1):
                A = tuple(tuple(M[i][j] for i in I) for j in J)
                z = [(-1)**l*det(tuple(r[:l]+r[l+1:] for r in A)) for l in range(k)]
                if max(z)<0:
                    z = [-a for a in z]
                if min(z)<=0:
                    continue
                h = gcd(*z)
                y = [0]*n
                for i,a in zip(I,z):
                    y[i]=a//h
                if all(dot(y,c)<=0 for c in zip(*M)):
                    rays.add(tuple(y))
    assert rays
    return tuple(sorted(rays))

def separator(M,b):
    n = len(M)
    U = tuple(i for i in range(n) if i!=b)
    for k in range(1,len(U)+1):
        for I in C(range(n),k):
            for J in C(U,k):
                A = tuple(tuple(M[j][i] for i in I) for j in J)
                d = det(A)
                if d==0:
                    continue
                z = [0]*n
                for l,i in enumerate(I):
                    z[i]=(1 if d>0 else -1)*det(tuple(r[:l]+(1,)+r[l+1:] for r in A))
                if min(z)>=0 and all(dot(M[j],z)>=abs(d) for j in U):
                    h = gcd(*z)
                    assert z[b]>0
                    return tuple(a//h for a in z)
    raise AssertionError((M,b))

def lift(n,S,y):
    z = [0]*n
    for i,a in zip(S,y):
        z[i]=a
    return tuple(z)

@cache
def data(g):
    M = matrix(g)
    Y = extreme(M)
    return Y,{i:separator(M,i) for i in range(len(g)) if all(y[i]>0 for y in Y)}

@cache
def labeled(g):
    h,p = canonical(g)
    Y,X = data(h)
    return tuple(lift(len(g),p,y) for y in Y),{p[i]:lift(len(g),p,x) for i,x in X.items()}

def cone(rows,d,v):
    # Return either an integral gluing or the exact open interval of
    # positive prices t for which t*r[d]+r[v]>0 on every ray.
    lo,hi,L,H = Q(0),None,None,None
    for y,r in rows:
        a,b = r[d],r[v]
        if max(a,b)<=0:
            return "glue",((1,y),)
        if a>0 and -Q(b,a)>lo:
            lo,L = -Q(b,a),(y,r)
        if a<0 and (hi is None or Q(b,-a)<hi):
            hi,H = Q(b,-a),(y,r)
    if hi is not None and hi<=lo:
        y,r=L
        z,s=H
        assert all(-s[d]*a+r[d]*b<=0 for a,b in zip(r,s))
        return "glue",((-s[d],y),(r[d],z))
    t = lo+1 if hi is None else (lo+hi)/2
    assert all(t*r[d]+r[v]>0 for y,r in rows)
    return "price",(lo,hi)

gs=[()]
for n in range(1,7):
    gs=extend(gs,n)
print("strong order-six classes:",len(gs))
assert len(gs)==4232
V=tuple(range(6))
counts=Counter()
examples={}
for g in gs:
    M=matrix(g)
    def sub(S):
        H=restrict(g,S)
        Y,X=labeled(H)
        ys=[lift(6,S,y) for y in Y]
        return matrix(H),[(y,tuple(dot(y,c) for c in zip(*M))) for y in ys],{
            S[i]:lift(6,S,z) for i,z in X.items()}
    D=[tuple(i for i in V if i!=a) for a in V]
    one=[sub(S) for S in D]
    counts["ordered forced"]+=sum(len(X) for _,_,X in one)
    for d,v in C(V,2):
        if v not in one[d][2] or d not in one[v][2]:
            continue
        U=tuple(i for i in V if i not in (d,v))
        N,ys,_=sub(U)
        A,B=one[d][1],one[v][1]
        assert all(r[j]<=0 for y,r in A+B+ys for j in U)
        comparisons=[]
        for y,r in ys:
            audit=[]
            for a,b in ((d,v),(v,d)):
                S=D[a]
                T,_,X=one[a]
                z=X[b]
                I=[S.index(i) for i in U]
                local=sum(y[i]*T[ii][S.index(b)] for ii,i in zip(I,U))
                strict=sum(y[i]*dot(T[ii],tuple(z[j] for j in S)) for ii,i in zip(I,U))
                slack=-sum(y[i]*N[k][l]*z[j] for k,i in enumerate(U) for l,j in enumerate(U))
                private=sum(y[i]*(N[k][l]-T[I[k]][I[l]])*z[j]
                            for k,i in enumerate(U) for l,j in enumerate(U))
                discount=sum(y[i]*(T[ii][S.index(b)]-M[i][b]) for ii,i in zip(I,U))
                assert strict>0 and min(slack,private,discount)>=0
                assert local*z[b]==strict+slack+private and r[b]==local-discount
                assert local>0 and ((g[a]>>b)&1 or discount==0)
                audit.append((local,z[b],strict,slack,private,discount))
            comparisons.append((y,(r[d],r[v]),audit))
        edge=bool((g[d]>>v)&1 or (g[v]>>d)&1)
        p=cone(A+B,d,v)
        q=cone(A+B+ys,d,v)
        if p[0]=="glue":
            kind="single ray" if any(max(r[d],r[v])<=0 for y,r in A+B) else "two single-deletion rays"
        elif q[0]=="glue":
            kind="double deletion rescues"
        elif p!=q:
            kind="double deletion tightens price only"
        else:
            kind="separated, price unchanged"
        counts[("adjacent" if edge else "nonadjacent",kind)]+=1
        if not edge:
            assert p==q
        if kind in ("two single-deletion rays","double deletion rescues","double deletion tightens price only") and kind not in examples:
            def losses(S,h):
                W=tuple(j for j in S if j!=h)
                big,small=matrix(restrict(g,S)),matrix(restrict(g,W))
                return [(i,j) for k,i in enumerate(W) for l,j in enumerate(W)
                        if small[k][l]>big[S.index(i)][S.index(j)]]
            examples[kind]=dict(out=g,heads=(d,v),
                strict_separators=(one[d][2][v],one[v][2][d]),
                losses=(losses(V,d),losses(D[d],v),losses(V,v),losses(D[v],d)),
                single_rays=[[(y,(r[d],r[v])) for y,r in pool] for pool in (A,B)],
                common_ray_comparisons=comparisons,before=p,after=q)
print(dict(counts))
for kind,e in examples.items():
    print(kind,e)
```
