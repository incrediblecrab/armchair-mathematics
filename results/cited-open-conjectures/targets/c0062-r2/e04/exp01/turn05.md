```python
from collections import Counter
from functools import cache
from itertools import product

# Independent finite-variable check of a size-30 complement with two
# uncancelled hook factors. Work in Z[t]/(t^231), not at numeric t-values.
N, k, D = 6, 2, 230
L, M = (7,1,1,1,1,1), (2,)*6
S, T = (6,)*5, (5,)*6
def star(p,w,N):
    return tuple(w-v for v in reversed(p+(0,)*(N-len(p))) if v!=w)
assert (star(L,7,N),star(M,7,N)) == (S,T)

def hooks(p):
    return Counter((w-j,1+sum(v>=j for v in p[i+1:]))
                   for i,w in enumerate(p) for j in range(1,w+1))

@cache
def parts(n,w,h):
    if n==0: return ((),)
    if not h: return ()
    return tuple((i,)+u for i in range(min(n,w),0,-1)
                 for u in parts(n-i,i,h-1))

def trim(a):
    while a and not a[-1]: a.pop()
    return tuple(a)

def binomials(p,counts):
    if not p: return ()
    x=list(p)+[0]*(D+1-len(p))
    for d,c in counts.items():
        assert d>=1
        for _ in range(max(0,c)):
            for j in range(D,d-1,-1): x[j]-=x[j-d]
        for _ in range(max(0,-c)):
            for j in range(d,D+1): x[j]+=x[j-d]
    return trim(x)

def mul(x,y):
    if not x or not y: return ()
    a=[0]*min(D+1,len(x)+len(y)-1)
    for i,b in enumerate(x):
        if b:
            for j in range(min(len(y),len(a)-i)): a[i+j]+=b*y[j]
    return trim(a)

@cache
def strips(p,r):
    return tuple(tuple(i for i in v if i) for v in product(*(
        range((p+(0,))[i+1],w+1) for i,w in enumerate(p)))
        if sum(v)==sum(p)-r)

@cache
def psi(p,u,K):
    # Horizontal-strip branching: product b_u(s)/b_p(s) over changed
    # rows, omitting changed columns. K=None means q=0, not q=t^0.
    v=u+(0,)*(len(p)-len(u))
    cols={j for i,w in enumerate(p) for j in range(v[i]+1,w+1)}
    e=Counter()
    for i,w in enumerate(p):
        if v[i]==w: continue
        for j in range(1,v[i]+1):
            if j in cols: continue
            for z,sign in ((u,1),(p,-1)):
                a=z[i]-j
                leg=sum(x>=j for x in z[i+1:])
                if K is None:
                    if a==0: e[leg+1]+=sign
                else:
                    e[K*a+leg+1]+=sign
                    e[K*(a+1)+leg]-=sign
    return e

@cache
def monomial(p,g,K):
    if not g: return (1,) if not p else ()
    if len(p)>len(g): return ()
    out=[0]*(D+1)
    for u in strips(p,g[-1]):
        z=monomial(u,g[:-1],K)
        if z:
            for i,c in enumerate(binomials(z,psi(p,u,K))): out[i]+=c
    return trim(out)

hs=Counter()
for (a,b),m in hooks(S).items(): hs[k*a+b]+=m
hs[1]-=sum(S)
P=parts(30,6,N)
assert P[0]==S and P[-1]==T and len(P)==11
C={}
for g in P:
    assert monomial(g,g,None)==(1,)
    raw=binomials(monomial(S,g,k),hs)
    out=list(raw)+[0]*(D+1-len(raw))
    for u,z in C.items():
        for j,c in enumerate(mul(z,monomial(u,g,None))): out[j]-=c
    C[g]=trim(out)

# Independent product prediction: strip the full common column of (L,M)
# and use the single-row Macdonald Cauchy formula for (6),(1^6).
factors=list(range(1,7))+[k*a+b for a in range(6) for b in range(2,6)]
pred=(0,)*(15*k)+(1,)
for m in factors: pred=mul(pred,(1,)*m)
assert pred==C[T]
z=C[T]
print("source and complement:",L,M,S,T)
print("uncancelled source (arm,leg+1):",sorted((hooks(L)-hooks(S)).elements()))
print("direct conversion shapes:",len(P),"exact through degree:",D)
print("k:",k,"support:",(next(i for i,c in enumerate(z) if c),len(z)-1),
      "all positive on support:",all(c>0 for c in z[15*k:]))
print("coefficients:",{d:z[d] for d in (30,31,32,100,120,127,128,200,223,224,225)})
print("coefficient sum:",sum(z))
```
