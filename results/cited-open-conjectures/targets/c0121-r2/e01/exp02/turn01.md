```python
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb
import numpy as np
import sympy as sp

x,y,z,w,t,h,k = sp.symbols("x y z w t h k")
D = x*z + y*w
A = (y+h*(x+t))*(w+k*(z+t))*(D+t*(z+y*k))*(D+t*(x+w*h))
B = x*z + (w+t*k)*(y+t*h)
# Independent Ptolemy recurrences, with h=p13 and k=p68.
p04, p59, p38 = (x+t)/y, (z+t)/w, D/t
p14, p69 = (1+h*p04)/x, (1+k*p59)/z
p36, p18 = (y*k+p38)/z, (p38+w*h)/x
p46, p19 = (1+p36)/y, (1+p18)/w
p15, p06 = (y+t*h)/x, (w+t*k)/z
p16 = (1+p15*p06)/t
assert sp.cancel(x**2*y**2*z**2*w**2*t**2*p14*p46*p69*p19-A)==0
assert sp.cancel(x*z*t*p16-B)==0

terms = []
for (a,b,c,d,e,f,g), lam in sp.Poly(A,x,y,z,w,t,h,k).terms():
    L = b+f
    assert L == d+g and 1 <= L <= 3 and -2 <= e-f-g <= 2
    terms.append((L,f,g,L+a,L+c,2+e-f-g,int(lam)))
U = max(v[3] for v in terms)
V = max(v[4] for v in terms)
print("A: distinct terms, uncollected terms, max P/Q shifts:",
      len(terms), sum(v[-1] for v in terms), U, V, flush=True)

def choose(n,r):
    return comb(n,r) if 0 <= r <= n else 0

def exhaustive(m):
    # N=J+H=W+K; P=I-m+N and Q=Z-m+N.
    # Grid indices are (t offset + 2, P, Q).
    assert 625*10**m < 2**63  # sum of all nonnegative coefficients at ones
    ct = [np.array([comb(i,j) for j in range(i+1)],dtype=np.int64)
          for i in range(m+4)]
    best = [None]*3
    nslices = nfull = nlc = nuni = ngap = 0
    witnesses = []
    for N in range(1,m+4):
        for H in range(min(N,m+2)+1):
            for K in range(min(N,m+2)+1):
                grid = np.zeros((5,H+U+1,K+V+1),dtype=np.int64)
                outer = np.outer(ct[H],ct[K])
                for L,f,g,p,r,o,lam in terms:
                    s = N-L
                    if 0 <= s <= m and 0 <= H-f <= s and 0 <= K-g <= s:
                        weight = lam*comb(m,s)*comb(s,H-f)*comb(s,K-g)
                        grid[o,p:p+H+1,r:r+K+1] += weight*outer
                for P,Q in zip(*np.nonzero(np.any(grid,axis=0))):
                    v = tuple(map(int,grid[:,P,Q]))
                    nslices += 1
                    nfull += all(v)
                    nz = [i for i,a in enumerate(v) if a]
                    ngap += nz[-1]-nz[0]+1 != len(nz)
                    mode = v.index(max(v))
                    uni = (all(v[i]<=v[i+1] for i in range(mode)) and
                           all(v[i]>=v[i+1] for i in range(mode,4)))
                    nuni += not uni
                    bad = False
                    key = (m,int(P)+m-N,N-H,int(Q)+m-N,N-K,H,K)
                    for i in range(1,4):
                        den = v[i-1]*v[i+1]
                        if not den:
                            continue
                        num = v[i]**2
                        bad |= num < den
                        old = best[i-1]
                        if old is None or num*old[1] < old[0]*den:
                            best[i-1] = (num,den,key,v)
                    nlc += bad
                    if (bad or not uni) and len(witnesses)<3:
                        witnesses.append((key,v,bad,uni))
    ratios = [str(Fraction(a[0],a[1])) if a else None for a in best]
    print("m",m,"nonzero/full5/LCfail/Unifail/gaps",
          (nslices,nfull,nlc,nuni,ngap),"min squared ratios",ratios,flush=True)
    if m in (0,4,10,15) or witnesses:
        print("minimizers ((m,I,J,Z,W,H,K),five entries)",
              [a[2:] if a else None for a in best],flush=True)
    if witnesses:
        print("WITNESSES",witnesses,flush=True)
    return bool(witnesses)

for m in [*range(11),12,15]:
    if exhaustive(m):
        break
```
