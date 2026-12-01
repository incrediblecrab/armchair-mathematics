```python
import sys, pathlib, time, random, math
work = pathlib.Path("/tmp/dual_chow_9fdbe213")
sys.path.insert(0,str(work))
from engine import *
import numpy as np

# Floating point proposes separators; integer arithmetic certifies them.
checksrc = '''
import math, numpy as np
from engine import rr
def check(g):
    g=list(g)
    while g and not g[-1]: g.pop()
    assert g and min(g)>=0 and g[0]>0
    d=len(g)-1
    if d<2: return True,math.inf
    if d==2:
        disc=g[1]**2-4*g[0]*g[2]
        return disc>=0, math.sqrt(max(0,disc)/g[1]**2)
    s=g[0]/g[1]
    roots=np.roots([(a/g[0])*s**i for i,a in enumerate(g)][::-1])
    if any(z.imag or z.real>=0 for z in roots):
        return rr(g),0.
    ts=sorted(-float(z.real)*s for z in roots)
    for i,(a,b) in enumerate(zip(ts,ts[1:]),1):
        p,q=((a+b)/2).as_integer_ratio()
        v=g[-1]; den=1
        for c in g[-2::-1]:
            den*=q
            v=den*c-p*v
        if (-1)**i*v<=0: return rr(g),0.
    return True,min((b-a)/(b+a) for a,b in zip(ts,ts[1:]))
'''
(work/'check.py').write_text(checksrc)
from check import check

rng=random.Random(74193)
closest=[]; count=0; start=time.monotonic()
def test(m):
    global count
    h=FH(m)[1]; g=gamma(h); ok,gap=check(g); count+=1
    if not ok:
        print("EXACT FAILURE",m,"H =",h,"gamma =",g,flush=True)
        raise SystemExit
    closest.append((gap,m,g))
    closest.sort(key=lambda t:t[0]); del closest[4:]

for r in range(5,15):
    for q in (2,3,7,31,257):
        test(PG(r,q)); test(AG(r,q))
        if r<=9: test(D(r,q))
    test(B(r)); test(U(r,3*r)); test(U(r,10000))
    if r<=10: test(K(r+1))
print("one-type lattices:",count,"elapsed:",round(time.monotonic()-start,1),flush=True)

def block(k):
    q=rng.choice((2,3,5,11,101))
    kind=rng.randrange(7)
    if kind==0: return PG(k,q)
    if kind==1: return AG(k,q)
    if kind==2 and k<=5: return K(k+1)
    if kind==3 and k<=5: return D(k,q)
    if kind==4: return B(k)
    return U(k,k+rng.choice((1,3,10,99,9999)))

for it in range(2400):
    r=rng.randrange(5,15)
    k=rng.randrange(2,r)
    m=block(k)
    while k<r:
        j=min(r,k+rng.randrange(1,6))
        if rng.randrange(2):
            # Grow the rank and add points freely, allowing very large flats.
            m=tr(j,DS(m,B(j-k+rng.choice((0,1,3,11,199,9999)))))
        else:
            m=tr(j,DS(m,block(j-k+rng.randrange(0,4))))
        k=j
    if rng.randrange(3)==0: m=tr(r,DS(m,B(rng.choice((1,2,7,51)))))
    test(m)
    if it%100==99:
        lower.cache_clear(); FH.cache_clear()
    if time.monotonic()-start>110: break
print("exactly checked",count,"instances; closest relative root gaps:")
for gap,m,g in closest: print(round(gap,6),m,g)
```
