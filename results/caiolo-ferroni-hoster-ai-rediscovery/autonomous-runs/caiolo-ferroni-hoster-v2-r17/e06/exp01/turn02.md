```python
from functools import cache
from fractions import Fraction
from math import comb, gcd
import numpy as np

def mul(a,b):
    p = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            p[i+j] += x*y
    return p

@cache
def D(q,i):
    return 1 if i==0 else D(q,i-1)*q**(i-1)*(q**i-1)

@cache
def gb(q,d,i):
    if i==0: return 1
    return gb(q,d,i-1)*(q**(d-i+1)-1)//(q**i-1)

@cache
def box(k):
    # Gamma polynomial of 1+x+...+x^k, with symmetry degree k.
    return tuple((-1)**j*comb(k-j,j) for j in range(k//2+1))

@cache
def signed_aug(q,i):
    if i==0: return (1,)
    p = [0]*(i//2+1)
    for j in range(i):
        w = gb(q,i,j)
        for k,c in enumerate(mul(signed_aug(q,j),box(i-j))):
            p[k] -= w*c
    return tuple(p)

def all_h_rows(q,r):
    # N=q^h=N0(1+y). Return the gamma coefficient vectors at each y-power,
    # for the three vertices, after clearing the common denominator D(q,n).
    n = r-1
    N0 = q**(r+1)
    L = [N0**n*comb(n,j) for j in range(n+1)]
    V = [[[0]*(n//2+1) for _ in range(2*n+1)] for v in range(3)]
    p,u,v = [1],[1],[1]
    for i in range(n+1):
        g = [(-1)**n*(D(q,n)//D(q,i))*z
             for z in mul(signed_aug(q,i),box(n-i))]
        ul,vl = mul(L,u),mul(L,v)
        for j in range(max(len(p),len(ul))):
            w = p[j] if j<len(p) else 0
            weights = (w,w-(ul[j] if j<len(ul) else 0),
                         w-(vl[j] if j<len(vl) else 0))
            for W,z in zip(V,weights):
                if z:
                    for k,c in enumerate(g):
                        W[j][k] += z*c
        t = q**i
        p = mul(p,[N0*N0-t, 2*N0*N0, N0*N0])
        u = mul(u,[N0-t,N0])
        v = mul(v,[N0//q-t,N0//q])
    return V

def primitive(p):
    d = gcd(*p)
    return tuple(c//d for c in p) if d else ()

def sgn(p,t):
    a,b = t.as_integer_ratio()
    z,f = p[-1],1
    for c in reversed(p[:-1]):
        f *= b
        z = z*a+c*f
    return (z>0)-(z<0)

def sep(rows):
    if any(p[0]<=0 or p[-1]<=0 for p in rows): return None
    m = len(rows[0])-1
    lo = [-float('inf')]*(m-1)
    hi = [float('inf')]*(m-1)
    for p in rows:
        rr = np.roots([float(Fraction(c,p[0])) for c in reversed(p)])
        if any(abs(z.imag)>1e-6 or z.real>=0 for z in rr): return None
        rr = sorted(z.real for z in rr)
        lo = [max(a,b) for a,b in zip(lo,rr[:-1])]
        hi = [min(a,b) for a,b in zip(hi,rr[1:])]
    if any(a>=b for a,b in zip(lo,hi)): return None
    S = []
    for j,(a,b) in enumerate(zip(lo,hi)):
        target = Fraction(float((a+b)/2))
        for den in (8,32,256,2**16,2**40):
            s = target.limit_denominator(den)
            if s<0 and (not S or S[-1]<s) and all(
                    sgn(p,s)==(-1)**(m-1-j) for p in rows):
                S.append(s)
                break
        else: return None
    return S

qs = (2,3,4,5,7,11,31,127,1024)
failed = []
certs = row_count = 0
for r in range(5,25):
    tail = []
    for q in qs:
        V = all_h_rows(q,r)
        if (q,r)==(2,5):
            expected = [(887041543168,2610361320096,472970528668),
                        (354465598464,846740374176,112528820124),
                        (869861673984,2545399939744,457871034268)]
            assert [tuple(c//D(q,r-1) for c in W[0]) for W in V]==expected
        # Work in t=q*z; dividing each y-coefficient by its positive content
        # preserves every sign used for certification.
        rows = {primitive([c*q**i for i,c in enumerate(p)])
                for W in V for p in W} - {()}
        S = sep(rows)
        if S is None:
            failed.append((q,r))
        else:
            certs += 1
            row_count += len(rows)
        if q>=31: tail.extend(rows)
        if (q,r) in ((2,5),(2,6),(5,16),(2,24)):
            print("all-h example (q,r)",(q,r),"separators in t/q:",
                  None if S is None else list(map(str,S)),flush=True)
    S = sep(set(tail))
    print("r",r,"shared q=31,127,1024 separators in t/q:",
          None if S is None else list(map(str,S)),flush=True)
print("certified (q,r) for EVERY h>=r+1:",certs,
      "total distinct coefficient-row checks counted per (q,r):",row_count,
      "unresolved:",failed)
```
