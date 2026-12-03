```python
from itertools import product
from math import comb, gcd, lcm, prod
from collections import Counter
import numpy as np
from fractions import Fraction as F

st=list(product(range(4),range(3)))
def rot(p): return p[1:]+p[:1]
pts=[p for p in product(st,repeat=3) if p==min(p,rot(p),rot(rot(p)))]
def sectors(p): return tuple(map(sum,zip(*p)))
def size(p): return (1 if p==rot(p) else 3)*prod(comb(3,a)*comb(2,b) for a,b in p)
layers={(j,k):[] for j in range(10) for k in range(7)}
for p in pts: layers[sectors(p)].append(size(p))
possible={}
for jk,ws in layers.items():
    bits=1
    for w in ws: bits|=bits<<w
    possible[jk]=[i for i in range(sum(ws)+1) if bits>>i&1]
print("attainable negative counts by 2-type layer, one quadrant:")
for j in range(5):print(j,[len(possible[j,k]) for k in range(4)])

# Choose integer variables 0/1 per *actual* orbit; use only 2-type
# Fourier vanishings in this first LP screen. Bound signed singleton
# numerators more tightly by taking the integer lattice on all 21
# aggregate Fourier coefficients and Parseval on their projection.
def K(n,s,j):
    return sum((-1)**i*comb(j,i)*comb(n-j,s-i) for i in range(max(0,j+s-n),min(j,s)+1))
sh=sorted({sectors(p) for p in pts if sum(sectors(p))<=5},key=lambda p:(sum(p),p))
G=[gcd(*(size(p) for p in pts if sectors(p)==s)) for s in sh]
N=[comb(9,a)*comb(6,b) for a,b in sh]
# Projected g(j,k) = sum_s G_s*t_s*K_s(j,k)/(16*N_s).
# Integer t_s comes from summing |O|k_O within a Fourier shape.
E=np.array([[g*K(9,a,j)*K(6,b,k)/n for (a,b),g,n in zip(sh,G,N)] for j,k in layers])
print("shape lattice",list(zip(sh,G,N)))
# first derive an unweighted l1 cap by exact univariate enumeration
def interp(xs,ys,x):
    return sum(y*prod(F(x-b,a-b) for b in xs if b!=a) for a,y in zip(xs,ys))
def edge_profiles(n, choices):
    xs=sorted(range(n+1),key=lambda j:len(choices[j]))[:6]
    scale=lcm(*(comb(n,j) for j in range(n+1)))
    # Map the six chosen integer counts linearly to every remaining count.
    L=[]
    for j in range(n+1):
        cs=[F(comb(n,j),comb(n,a))*prod(F(j-b,a-b) for b in xs if b!=a) for a in xs]
        d=lcm(*(c.denominator for c in cs))
        L.append((d,[int(c*d) for c in cs]))
    allowed=[set(q) for q in choices]
    out=[]
    for v in product(*(choices[a] for a in xs)):
        row=[]
        for j,(d,c) in enumerate(L):
            t=sum(a*b for a,b in zip(c,v))
            if t%d or t//d not in allowed[j]:break
            row.append(t//d)
        else:out.append(tuple(row))
    return out
r9=edge_profiles(9,[possible[j,0] for j in range(10)])
r6=edge_profiles(6,[possible[0,k] for k in range(7)])
print("boundary profile counts",len(r9),len(r6))
# Interpolate along total Hamming weight on the *odd 16-bit* lift.
# Instead use the integer Fourier basis f_1,f_3,f_5 on the diagonal,
# with aggregate Fourier numerators multiples of the orbit gcds.
ranks=[a+b+(1-(a+b)%2) for a,b in sh]
gs=[gcd(*(g for r,g in zip(ranks,G) if r==d)) for d in (1,3,5)]
print("odd diagonal gcds",gs)
# The corner value and the common singleton numerator sum fix B+C.
# B,C bounded by Cauchy, and every layer must admit the count by its orbits.
diag={}
for t in range(17):
    # z=+ fibers at layer t; z=- fibers are antipodes of z=+ layer 16-t.
    ws=[size(p) for p in pts if sum(sectors(p)) in ()] # initialized below
    ws=[size(p) for p in pts if sum(sectors(p))==t]+[size(p) for p in pts if sum(sectors(p))==16-t]
    bits=1
    for w in ws:bits|=bits<<w
    diag[t]=bits
from math import isqrt
caps=[]
for A in range(65):
    for eps in [-1,1]:
        for B in range(-isqrt(256*comb(16,3)),isqrt(256*comb(16,3))+1,gs[1]):
            # correct residue even if lower endpoint isn't aligned
            b=(B//gs[1])*gs[1]
            c=16*eps-A-b
            if c%gs[2]:continue
            for t in range(1,9):
                s=16*comb(16,t)-sum(v*K(16,t,d) for v,d in [(A,1),(b,3),(c,5)])
                if s<0 or s%32 or not (diag[t]>>(s//32)&1):break
            else:caps.append((A,b,c))
print("achievable relaxed diagonal sums:",sorted({a for a,b,c in caps}))
print("top diagonal candidates:",sorted(set(caps),reverse=True)[:12])
# Store exact reusable small data for continuation if filesystem persists.
import os,json
with open('/tmp/quintic16_orbit_screen.json','w') as f:
    json.dump(dict(sh=sh,G=G,N=N,r9=r9,r6=r6,
                   layers=[[j,k,ws] for (j,k),ws in layers.items()]),f)
```
