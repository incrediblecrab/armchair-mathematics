```python
from pathlib import Path
src = '''
from math import comb, factorial
from fractions import Fraction
import sympy as sp
x=sp.Symbol("x")

def add(a,b):
    c=a[:] + [0]*max(0,len(b)-len(a))
    for j,v in enumerate(b): c[j]+=v
    return c
def scale(a,v): return [z*v for z in a]
def times_t(a,d):
    if d<2 or not a: return []
    c=[0]*(len(a)+d-1)
    for i,v in enumerate(a):
        for j in range(1,d): c[i+j]+=v
    return c

def pols(W,upper):
    Q=[]
    H=[]; B=[]
    for n,row in enumerate(W):
        q=[0]*(n+1); q[n]=1
        for k in range(n-1,-1,-1):
            q[k]=-sum((-1)**(n-j)*row[j]*Q[j][k] for j in range(k,n))
        Q.append(q)
        if upper:
            b=[int(n==0)]
            for j in range(n-1): b=add(b,scale(times_t(B[j],n-j),q[j]))
            B.append(b)
            h=b[:]
            for j in range(n): h=add(h,scale(B[j],q[j]))
        else:
            h=[q[0]]
            for j in range(n-1): h=add(h,scale(times_t(H[j],n-j),q[j]))
        H.append(h)
    return H

def gamma(h):
    d=len(h)-1
    assert h==h[::-1],h
    g=[]
    for i in range(d//2+1):
        g.append(h[i]-sum(c*comb(d-2*j,i-j) for j,c in enumerate(g)))
    return g
def real(g):
    p=sp.Poly.from_list(g[::-1],x)
    if p.degree()<2: return True
    p=p.sqf_part()
    return p.count_roots(-sp.oo,0)==p.degree()
def families(r,t,q):
    W=[[1]]
    for n in range(1,r+1):
        w=W[-1]
        if t in ('PG','AG'):
            w=[(w[k-1] if k else 0)+q**k*(w[k] if k<n else 0) for k in range(n+1)]
        else:
            w=[(w[k-1] if k else 0)+(1+q*k)*(w[k] if k<n else 0) for k in range(n+1)]
        W.append(w)
    if t=='AG':
        W=[[1]]+[[1]+[W[n-1][k-1]*q**(n-k) for k in range(1,n+1)] for n in range(1,r+1)]
    return pols(W,t=='Dowling')
'''
Path('dualsearch.py').write_text(src)
exec(src)
for t in ('PG','AG','Dowling'):
    for q in (1,2,10,101):
        H=families(12,t,q)
        print(t,q,'rank5 gamma',gamma(H[5]),'ranks with bad roots',[r for r in range(1,13) if not real(gamma(H[r]))])
```

