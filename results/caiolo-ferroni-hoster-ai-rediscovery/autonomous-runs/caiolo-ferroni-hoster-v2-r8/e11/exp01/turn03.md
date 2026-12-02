```python
from fractions import Fraction as F
from functools import cache
from math import comb

@cache
def gb(n,k,q):
    if k==0 or k==n: return 1
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)

def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b): c[i+j]+=u*v
    return c

@cache
def G(n,q):
    if n<=1: return (1,)
    d=n-1
    c=[0]*(1+d//2)
    for j,u in enumerate(G(d,q)): c[j]=q**d*u
    for i in range(1,d):
        h=gb(d,i,q)*q**(d-i)
        for j,u in enumerate(mul(G(i,q),G(d-i,q))): c[j+1]+=h*u
    return tuple(c)

@cache
def rows(d,q):
    k=d//2
    a=[G(d,q)+(0,)*(k+1-len(G(d,q)))]
    for i in range(1,d):
        h=gb(d,i,q)
        v=(0,)+tuple(h*u for u in mul(G(i,q),G(d-i,q)))
        a.append(v+(0,)*(k+1-len(v)))
    return tuple(a)

def vals(d,q,L):
    # Argument z=-q*L. Clear L.denominator**k, independently of q.
    k=d//2
    w=[(-q*L.numerator)**j*L.denominator**(k-j) for j in range(k+1)]
    return [sum(x*y for x,y in zip(row,w)) for row in rows(d,q)]

def extrema(v,q):
    lo=hi=v[-1]
    h=1
    for u in reversed(v[:-1]):
        h*=q
        lo,hi=h*u+min(lo,q*lo),h*u+max(hi,q*hi)
    return lo,hi

def findcuts(d,qs,res):
    # Use common cuts z=-q*L for all field sizes in qs.
    grid=sorted({F(b,res)*F(2)**e for e in range(-9,8) for b in range(res,2*res)})
    signs=[]
    for L in grid:
        s=0
        for q in qs:
            lo,hi=extrema(vals(d,q,L),q)
            u=1 if lo>0 else -1 if hi<0 else 0
            if u==0 or (s and u!=s):
                s=0
                break
            s=u
        signs.append(s)
    out=[]
    j=0
    for h in range(1,d//2):
        want=(-1)**h
        while j<len(grid) and signs[j]!=want: j+=1
        if j==len(grid): break
        a=j
        while j<len(grid) and signs[j]==want: j+=1
        mid=(a+j-1)//2
        pad=(j-a)//5
        out.append(min(range(a+pad,j-pad),key=lambda u:(grid[u].denominator,abs(u-mid))))
    return [grid[u] for u in out]

def vertexvals(d,q,L):
    # Entries are q**(d-1) * L.denominator**k * Gamma(-q*L)/|A|.
    v=vals(d,q,L)
    w=[v[-1]]
    h=1
    for u in reversed(v[:-1]):
        h*=q
        w=[h*u+b for b in w]+[h*u+q*b for b in w]
    return w

def certify(d,Q,cuts):
    # deg_q gamma_k(G_n) <= binom(n,2)-k by induction in G.
    # After z=-q*L a nonconstant row has degree <= binom(d,2)+1.
    D=comb(d,2)+d
    minima=[]
    for h,L in enumerate(cuts,1):
        sign=(-1)**h
        a=[vertexvals(d,q,L) for q in range(Q,Q+D+2)]
        smallest0=min(sign*v for v in a[0])
        negative=0
        for j in range(D+1):
            negative+=sum(sign*v<0 for v in a[0])
            a=[[y-x for x,y in zip(l,r)] for l,r in zip(a,a[1:])]
        assert not any(a[0])
        minima.append((smallest0>0,negative))
    return minima

for d in range(6,11):
    Q=64
    cs=findcuts(d,(Q,256,2**12,2**28),128)
    print("d",d,"q>=",Q,"cuts/q",*[str(v) for v in cs],flush=True)
    if len(cs)==d//2-1:
        print("all-vertex Newton certificates (strict at Q, #negative signed forward differences):",
              certify(d,Q,cs),flush=True)
    misses=[]
    for q in range(2,Q):
        c=findcuts(d,(q,),32)
        if len(c)!=d//2-1: misses.append(q)
    print("finite integer q=2..63: misses",misses,flush=True)
```
