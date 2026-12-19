```python
from itertools import combinations, combinations_with_replacement
from math import gcd, lcm
import sympy as sp

def rays(q):
    # Coordinates (b,c,z=u-b,v,n=a-t*b). Every nef tuple obeys these.
    t=q//2
    forms=[(1,0,0,0,0),(0,1,0,0,0),(0,-q,1,0,0),
           (1,-q-1,1,0,0),(0,-q-1,0,1,0),
           (0,0,-q,0,1),(0,0,0,-q,1),
           (t,q,0,-q-1,1),(0,q,-t,t-q-1,1)]
    out=set()
    for rows in combinations(forms,4):
        ns=sp.Matrix(rows).nullspace()
        if len(ns)!=1: continue
        w=ns[0]
        den=lcm(*(int(x.q) for x in w))
        v=tuple(int(x*den) for x in w)
        for k in (1,-1):
            r=tuple(k*x for x in v)
            if all(sum(x*y for x,y in zip(f,r))>=0 for f in forms):
                g=gcd(*r)
                out.add(tuple(x//g for x in r))
    return sorted(out)

def six(q,w):
    b,c,z,v,n,e=w
    t=q//2; s=3*t; K=q*q+q+1; m=q*q*K
    h=t*b; a=h+n; u=b+z
    def p(x): return x*(x-e)*(x-2*e)
    return ((a-e)*(a-2*e)*(a-3*e)-p(h)-q*s*p(u)-q*(K-s)*p(v)
            +3*s*b*(b-e)*(e-a+h+q*u)
            +3*c*(c-e)*(m*(e-a)+q*q*(q+1)*(s*u+(K-s)*v))
            -2*q*(s*b*(b+e)*(b-e)+m*c*(c+e)*(c-e)))

def extended(q):
    # Homogenize the integer shift 1 to e, with 0 <= q*e <= n.
    out=set()
    for r in rays(q):
        out.add(r+(0,))
        g=gcd(q,r[-1])
        out.add(tuple(x*(q//g) for x in r)+(r[-1]//g,))
    return sorted(out)

def test(q):
    rr=extended(q)
    def add(x,y): return tuple(a+b for a,b in zip(x,y))
    single=[six(q,x) for x in rr]
    pair={(i,j):six(q,add(rr[i],rr[j])) for i,j in
          combinations_with_replacement(range(len(rr)),2)}
    neg=zero=pos=0; ex=None
    for i,j,k in combinations_with_replacement(range(len(rr)),3):
        val=(six(q,add(add(rr[i],rr[j]),rr[k]))
             -pair[i,j]-pair[j,k]-pair[i,k]+single[i]+single[j]+single[k])
        if val<0:
            neg+=1
            if ex is None: ex=(rr[i],rr[j],rr[k],val)
        elif val==0: zero+=1
        else: pos+=1
    print(q,"extended rays",len(rr),"polarizations (-,0,+)",(neg,zero,pos),
          "negative example",ex)
    if q==8: print("base rays",rays(q))
for q in (8,16,32,64,128):
    test(q)
```
