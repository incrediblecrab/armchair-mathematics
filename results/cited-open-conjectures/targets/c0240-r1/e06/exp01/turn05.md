```python
from itertools import combinations as C, combinations_with_replacement as CR
from functools import lru_cache
from collections import Counter
from math import gcd, lcm
import time

# The only four-parameter template: two full order-two cycles and three
# singleton runs. Offsets range over Q/Z; no ambient modulus is fixed.
F0 = ((0,0,0,0,0),(1,0,0,0,0),
      (0,1,0,0,0),(1,1,0,0,0),
      (0,0,1,0,0),(0,0,0,1,0),(0,0,0,0,1))

def sums(F,L):
    return [tuple(map(sum,zip(*(F[i] for i in I)))) for I in L]

def comparisons(m,F,degree):
    L=list(CR(range(7),degree))
    S=sums(F,L)
    P=[]
    seen=set()
    for i,j in C(range(len(S)),2):
        a=tuple(x-y for x,y in zip(S[i],S[j]))
        s=next((1 if x>0 else -1 for x in a[1:] if x),0)
        if not s: continue
        key=((s*a[0])%m,*(s*x for x in a[1:]))
        if key not in seen:
            seen.add(key)
            P.append((i,j))
    return L,P

@lru_cache(maxsize=131072)
def cuts(m,c,a):
    g=gcd(*a)
    if not g: return ()
    s=next(1 if x>0 else -1 for x in a if x)
    e=tuple(s*x//g for x in a)
    M=m*g
    ans=[]
    for j in range(g):
        p=(m*j-s*c)%M
        d=gcd(p,M)
        ans.append((e,p//d,M//d))
    return ans

@lru_cache(None)
def basis(e):
    k=len(e)
    U=[tuple(int(i==j) for i in range(k)) for j in range(k)]
    w=list(e)
    for j in range(1,k):
        a,b=w[0],w[j]
        if not b: continue
        g,r,u,v,s,t=abs(a),abs(b),1,0,0,1
        while r:
            q=g//r
            g,r,u,v,s,t=r,g-q*r,v,u-q*v,t,s-q*t
        if a<0: u=-u
        if b<0: s=-s
        A,B=U[0],U[j]
        U[0]=tuple(u*x+s*y for x,y in zip(A,B))
        U[j]=tuple((-b//g)*x+(a//g)*y for x,y in zip(A,B))
        w[0],w[j]=g,0
    if w[0]==-1: U[0]=tuple(-x for x in U[0])
    assert [sum(a*b for a,b in zip(e,col)) for col in U]==[1]+[0]*(k-1)
    return U

def children(m,F,L,P,last):
    S=sums(F,L)
    first={}
    for idx,(i,j) in enumerate(P):
        a=tuple(x-y for x,y in zip(S[i][1:],S[j][1:]))
        for cut in cuts(m,(S[i][0]-S[j][0])%m,a):
            first.setdefault(cut,idx)
    for (e,p,d),i in first.items():
        if i<=last: continue
        M=lcm(m,d)
        if len(e)==1:
            assert e==(1,)
            vals=[(v[0]*(M//m)+v[1]*p*(M//d))%M for v in F]
            g=gcd(M,*vals)
            yield M//g,tuple((a//g,) for a in vals),i
        else:
            U=basis(e)
            G=[]
            for c,*v in F:
                z=[sum(a*b for a,b in zip(v,col)) for col in U]
                G.append(((c*(M//m)+z[0]*p*(M//d))%M,*z[1:]))
            g=gcd(M,*(v[0] for v in G))
            yield M//g,tuple((v[0]//g,*v[1:]) for v in G),i

def model(m,F):
    z=[0]*7
    stride=1
    for v in list(zip(*F))[1:]:
        lo,hi=min(v),max(v)
        z=[x+(y-lo)*stride for x,y in zip(z,v)]
        stride*=1+3*(hi-lo)
    n=m*stride
    D=[x+a[0]*stride for x,a in zip(z,F)]
    o=D[0]
    D=[(x-o)%n for x in D]
    d=gcd(n,*D)
    return n//d,tuple(x//d for x in D)

def canon(n,D):
    A=sorted(D)
    g=[y-x for x,y in zip(A,A[1:])]+[A[0]+n-A[-1]]
    s=min(h[i:]+h[:i] for h in (g,g[::-1]) for i in range(7))
    P=[0]
    for x in s[:-1]: P.append(P[-1]+x)
    return tuple(P)

@lru_cache(maxsize=65536)
def poolmax(n,D):
    V=sorted({(x-y)%n for x in D for y in D})
    ix={x:i for i,x in enumerate(V)}
    rows=[[ix[(x-y)%n] for x in D] for y in D]
    hits=[0]*len(V)
    pt=[0]*7
    for i,row in enumerate(rows):
        for j,v in enumerate(row):
            hits[v]|=1<<i
            pt[j]|=1<<v
    hs=[h for x,h in zip(V,hits) if x and h.bit_count()>=3]
    H={a&b for a,b in C(hs,2) if (a&b).bit_count()>=3}
    if not H: return 0
    E=[0]
    W=[(1<<len(V))-1]*128
    for s in range(1,128):
        b=s&-s
        W[s]=W[s^b]&pt[b.bit_length()-1]
        if W[s].bit_count()>=3: E.append(s)
    H=[h for h in H if 8+h.bit_count()*(len(E)-8)>128]
    if not H: return 0
    Z=[]
    for row in rows:
        a=[0]*128
        for s in E[1:]:
            b=s&-s
            a[s]=a[s^b]|1<<row[b.bit_length()-1]
        Z.append({a[s] for s in E})
    return max(len(set().union(*(Z[i] for i in range(7) if h>>i&1))) for h in H)

@lru_cache(maxsize=8192)
def affine(n,D):
    U={pow((x-y)%n,-1,n) for x in D for y in D if gcd(x-y,n)==1}
    return min((canon(n,[(a*x)%n for x in D]) for a in U),default=canon(n,D))

def ps(n,D):
    return len({(x+y)%n for x,y in CR(D,2)})

stats=Counter()
dimstats=Counter()
models=set()
start=time.monotonic()
L,P=comparisons(2,F0,2)

def save(n,D):
    stats['triple models']+=1
    models.add((n,affine(n,D)))

def refine(m,F,expected):
    L3,P3=comparisons(m,F,3)
    def walk(M,G,last):
        n,D=model(M,G)
        if ps(n,D)!=expected: return
        save(n,D)
        if len(G[0])>1:
            for a,b,i in children(M,G,L3,P3,last): walk(a,b,i)
    walk(m,F,-1)

def visit(m,F,last):
    k=len(F[0])-1
    if not k:
        n,D=m,tuple(a[0] for a in F)
        assert D[0]==0 and gcd(n,*D)==1
    else:
        n,D=model(m,F)
    if len(set(D))!=7 or sum((x+D[1])%n in D for x in D)!=4: return
    dimstats[k,'valid']+=1
    best=poolmax(n,canon(n,D))
    if best>128:
        dimstats[k,'surviving']+=1
        stats['maximum pool']=max(stats['maximum pool'],best)
        if k: refine(m,F,ps(n,D))
        else: save(n,D)
    if k:
        for a,b,i in children(m,F,L,P,last): visit(a,b,i)

assert poolmax(8,tuple(range(7)))==218
print("Four-dimensional template; root comparisons:",len(P),flush=True)
visit(2,F0,-1)
print("Pair components by free dimension (dimension, valid, surviving):",
      [(k,dimstats[k,'valid'],dimstats[k,'surviving']) for k in range(5)])
print("Refinement:",dict(stats),"seconds:",round(time.monotonic()-start,2))
print("All surviving representatives:",len(models),sorted(models),flush=True)
```
