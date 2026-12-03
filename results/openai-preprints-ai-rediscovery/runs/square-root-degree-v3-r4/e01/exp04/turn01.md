```python
from math import comb, factorial
from itertools import product
from collections import Counter
import sympy as sp

def profiles(n,d):
    choose=lambda a,b: comb(a,b) if 0<=b<=a else 0
    T=[[choose(n-j,k-j) for j in range(d+1)] for k in range(n+1)]
    out=[]
    for init in product(*(range(comb(n,k)+1) for k in range(d))):
        m=[]
        for k,c in enumerate(init):
            m.append(c-sum(t*v for t,v in zip(T[k],m)))
        for e in (0,1):
            b=tuple(m+[e-sum(m)])
            if all(0<=sum(t*v for t,v in zip(row,b))<=comb(n,k)
                   for k,row in enumerate(T) if d<=k<n):
                out.append(b)
    return out

def compose(f,g):
    r=[]
    for a in reversed(f):
        s=[0]*(len(r)+len(g)-1) if r else [0]
        for j,b in enumerate(g):
            for i,c in enumerate(r): s[i+j]+=b*c
        s[0]+=a
        r=s
    return tuple(r)

def split(h):
    left=[]; right=[]; k=len(h)-1
    while h:
        left.append(h[0]<<k); right.append(h[-1]<<k)
        h=[a+b for a,b in zip(h,h[1:])]; k-=1
    return left,right[::-1]

x=sp.Symbol('x')
def sieve(b,D):
    # Bernstein coefficients of H=B-id with a common positive denominator.
    m=list(b); m[1]-=1
    n=len(m)-1; q=factorial(n)
    h=[sum(m[j]*comb(k,j)*(q//comb(n,j)) for j in range(k+1)) for k in range(n+1)]
    def walk(h,q,z,i):
        if min(h)>=0 or max(h)<=0: return False
        ds=[q+((n*(v-u))<<z) for u,v in zip(h,h[1:])]
        if max(map(abs,ds))**2<=D*q*q: return False
        if (min(ds)>0 and min(ds)**2>D*q*q or max(ds)<0 and max(ds)**2>D*q*q):
            return h[0]*h[-1]<0
        if z==14:
            H=sum(c*x**j for j,c in enumerate(m))
            G=(1+sp.diff(H,x))**2-D
            lo=sp.Rational(i,2**z); hi=sp.Rational(i+1,2**z)
            for (u,v),ids in sp.polys.polytools.intervals([H,G],inf=lo,sup=hi):
                if 0 in ids and 1 not in ids and not (u==v and u in (lo,hi)):
                    if G.subs(x,(u+v)/2)>0: return True
            return False
        a,c=split(h); Q=q<<n
        mid=a[-1]
        if mid==0 and (Q+((n*(c[1]-c[0]))<<(z+1)))**2>D*Q*Q: return True
        return walk(a,Q,z+1,2*i) or walk(c,Q,z+1,2*i+1)
    return walk(h,q,0,0)

for n,d in [(12,3),(9,4),(6,3)]:
    A=profiles(n,d)
    print("profiles",n,d,len(A))
    if n!=6:
        W=[b for b in A if sieve(b,d)]
        print("single survivors",len(W),"sample",W[:30])
    else:
        W=[(b,c) for b in A for c in A if sieve(compose(b,c),9)]
        U=sorted({b for pair in W for b in pair})
        print("pair survivors",len(W),"participating profiles",len(U))
        print("participants",U[:100],"pair sample",W[:12])
```
