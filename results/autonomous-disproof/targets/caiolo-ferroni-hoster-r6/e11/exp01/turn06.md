```python
from math import comb, factorial
from functools import cache
from fractions import Fraction as Q
import numpy as np

def C(n,i):
    return comb(n,i) if 0 <= i <= n else 0

def plusprod(dst,src,fac,scale,shift=0):
    for i,a in enumerate(src):
        for j,b in enumerate(fac):
            if a and b:
                dst[i+j+shift] += scale*a*b

@cache
def stable(L):
    return tuple((-1)**i*C(L+1-i,i) for i in range((L+1)//2+1))

@cache
def shape(r,ell):
    # A saturated chain has r-1 internal layers of size one, except
    # possibly layer ell of size two. The last layer has arbitrary size m.
    # Multiply its expected Gamma for a random EL ordering by |F_{r-1}|!.
    # The result is sum_p W[p]*m/(m+h[p]).
    d=(r-1)//2
    pref={0:(1,)}
    pieces=[]
    for j in [*range(1,r-1),r]:
        end=min(j,r-1)
        out=[0]*(d+1)
        for p,f in pref.items():
            if p and j-p<2: continue
            L=end-p
            marked=p<ell<=end
            h=L+int(marked)
            tot=end+int(0<ell<=end)
            # h! times the probability of decreasing minima in this
            # internal run: 1 if ordinary, 2*(ell-p) if doubled.
            w=C(tot,h)*(2*(ell-p) if marked else 1)
            fac=stable(max(0,j-p-2-int(p>0)))
            if j<r:
                plusprod(out,f,fac,w,1)
            else:
                part=[0]*(d+1)
                plusprod(part,f,fac,w)
                pieces.append((h,tuple(part)))
        if j<r:
            while len(out)>1 and not out[-1]: out.pop()
            pref[j]=tuple(out)
    return tuple(pieces)

def shape_at(r,ell,m):
    return tuple(sum(Q(m*x,m+h) for (h,p),x in zip(shape(r,ell),col))
                 for col in zip(*(p for h,p in shape(r,ell))))

assert tuple(C(8,4)*v for v in shape_at(5,0,4))==(35,559,323)
# Distinguish the all-singleton hyperplanes of a one-circuit matroid
# from the rank-(r-1) hyperplanes containing that circuit.
def actual_single(r,n,c):
    a=shape_at(r,0,n-r+1)
    ordinary=C(n,r-1)-c*C(n-c,r-c)-C(n-c,r-1-c)
    ans=[ordinary*v for v in a]
    for ell in range(c-1,r):
        b=shape_at(r,ell,n-r)
        chains=C(n-c,r-c)*C(c,2)*C(ell-1,c-2)*factorial(c-2)*factorial(r-c)
        for j,v in enumerate(b):
            ans[j]+=Q(chains,factorial(r))*v
    return tuple(ans)
assert actual_single(5,8,2)==(15,256,155)
assert actual_single(5,8,5)==(34,537,307)

@cache
def monomials(r,h):
    # Cancel m>0; clear denominators by prod_{i=1}^r (m+i).
    # All rows are polynomial coefficients in y=m-2 >= 0.
    a=[1]
    for i in range(1,r+1):
        if i!=h:
            b=[0]*(len(a)+1)
            for j,x in enumerate(a):
                b[j]+=(2+i)*x
                b[j+1]+=x
            a=b
    return a

def coeffs(r,ell):
    d=(r-1)//2
    out=[[0]*(d+1) for i in range(r)]
    for h,p in shape(r,ell):
        for i,v in enumerate(monomials(r,h)):
            for j,x in enumerate(p): out[i][j]+=v*x
    return out

def ev(p,z):
    a=-z.numerator; b=z.denominator; v=0
    for j,x in enumerate(reversed(p)): v=v*a+x*b**j
    return v

def sep(rows):
    d=len(rows[0])-1
    lo=[0.]*(d-1); hi=[float('inf')]*(d-1)
    for idx,p in enumerate(rows):
        if min(p)<=0:
            return None,("nonpositive coefficient",idx)
        zz=np.roots([float(Q(x,p[-1])) for x in reversed(p)])
        if any(abs(v.imag)>1e-8*max(1,abs(v.real)) or v.real>=0 for v in zz):
            return None,("numerical root proposal failed",idx)
        rr=sorted(-v.real for v in zz)
        for j in range(d-1):
            lo[j]=max(lo[j],rr[j]); hi[j]=min(hi[j],rr[j+1])
    nodes=[]
    for j,(a,b) in enumerate(zip(lo,hi),1):
        if a>=b:
            return None,("coefficient cone gap",j,round(a,8),round(b,8))
        t=(a*b)**.5
        for den in [max(5,int(3/t)),max(120,int(50/t)),10**10]:
            z=Q(float(t)).limit_denominator(den)
            if a<float(z)<b and all((-1)**j*ev(p,z)>0 for p in rows):
                nodes.append(str(z));break
        else: return None,("unverified gap",j)
    return nodes,None

for r in range(5,33):
    raw=[coeffs(r,ell) for ell in range(r)]
    rows=[p for arr in raw for p in arr]
    nodes,err=sep(rows)
    if nodes is not None:
        print("r",r,"ALL individual layer shapes, all m>=2:",nodes,flush=True)
        continue
    grouped=list(raw[0])
    for c in range(2,r+1):
        grouped.extend(tuple(sum(C(ell-1,c-2)*raw[ell][i][j]
                                 for ell in range(c-1,r))
                             for j in range((r-1)//2+1)) for i in range(r))
    nodes2,err2=sep(grouped)
    print("r",r,"individual:",err,"hyperplane groups:",nodes2 or err2,flush=True)
```
