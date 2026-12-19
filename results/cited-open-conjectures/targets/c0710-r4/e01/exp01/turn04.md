```python
from bisect import bisect_right
from itertools import islice
from math import gcd, isqrt, prod
import numpy as np
from sympy import primerange

def B(m):
    b = 3*m - 1 - m%2
    return 1 + (b*b-1)//24

# Four distinct prime-power factors u<v<w<y. Look for L<=B, including ties.
limit = 10**8
S8, S16 = B(8)-1, B(16)-1
assert (S8, S16) == (22, 92)
# For m>=17, t=floor((m-1)/16)>=1, z-r>=2Dt, m<=32t.
# Thus L-B > (D-2304)t^2/6 > 0. For 9<=m<=16, modulo 2vwy
# at most eight residues occur: z-r>=2vwy, hence vwy<6*S16*u.
# This forces wy<552, D<(wy)^2<552^2, so no cutoff on D in that case.
# For 5<=m<=8 use modulo 2wy instead: wy<6*S8*u*v.
# The m=9..16 exceptions also satisfy this last inequality, since v>=7.
assert 552**2 < limit and 5*7*11*13 > 2304
ratio = 6*S8
powers = []
for p in primerange(5, ratio*100+1):
    v = p
    while v <= ratio*100:
        powers.append((v,p))
        v *= p
powers.sort()
values = [v for v,p in powers]

def moduli():
    for i,(u,p) in enumerate(powers):
        if u**4 >= limit:
            break
        for j in range(i+1,len(powers)):
            v,s = powers[j]
            if u*v**3 >= limit:
                break
            if s==p:
                continue
            for k in range(j+1,len(powers)):
                w,t = powers[k]
                if u*v*w*w >= limit or w*w >= ratio*u*v:
                    break
                if t in (p,s):
                    continue
                ymax = min(limit//(u*v*w),(ratio*u*v-1)//w)
                for l in range(k+1,bisect_right(values,ymax)):
                    y,b = powers[l]
                    if b not in (p,s,t):
                        yield u,v,w,y

def direct(D,m,r):
    q,a = 24*D,r*r
    for N in (B(m)-1,B(m)):
        def hits(a,q):
            return [(n,isqrt(a+q*n)) for n in range(N)
                    if isqrt(a+q*n)**2==a+q*n]
        c,b=hits(a,q),hits(1,24)
        if len(c)>=m:
            print("COUNTEREXAMPLE" if len(c)>len(b) else "THRESHOLD TIE",
                  dict(D=D,N=N,a=a,q=q,candidate=c,benchmark=b),flush=True)
            return len(c)>len(b)
    raise AssertionError("failed reconstruction")

def exact_middle(factors):
    u,v,w,y = factors
    D = prod(factors)
    # (z-r)(z+r)<=24D*S16 and z-r>=2vwy imply z<12*u*S16.
    rows = sorted((x*x%(24*D),x) for x in range(1,12*u*S16+1)
                  if gcd(x,6*D)==1)
    for m in range(9,17):
        for (a,r),(b,z) in zip(rows,rows[m-1:]):
            if a==b and z*z-r*r<=24*D*(B(m)-1):
                if direct(D,m,r):
                    raise SystemExit

# Among m-1 adjacent gaps of total size <=B(m)-1 there are at least
# two of size <=3: with at most one, the sum is >=1+4*(m-2).
assert all(B(m)-1 < 1+4*(m-2) for m in range(5,9))
# Generate every unit short pair: z=g+f, r=|g-f|, fg=6D*j, j=1,2,3.
# Each prime power of fg goes entirely into f or g; otherwise r is
# nonunit. Take f odd to remove the symmetry. There are 32 pairs per j.
assert (18*limit)**2 < 2**63
total = middle = nearby = inspected = ties = 0
it=moduli()
while batch := list(islice(it,2048)):
    total += len(batch)
    for u,v,w,y in batch:
        if v*w*y < 6*S16*u:
            middle += 1
            exact_middle((u,v,w,y))
    F=np.array(batch,dtype=np.int64)
    D=F.prod(axis=1)
    q=24*D
    odd=np.ones((len(batch),1),dtype=np.int64)
    for col in F.T:
        odd=np.concatenate((odd,odd*col[:,None]),axis=1)
    starts=[]
    for j in (1,2,3):
        f=np.concatenate((odd,odd*(9 if j==3 else 3)),axis=1)
        starts.append((6*j*D[:,None]//f-f)**2)
    A=np.concatenate(starts,axis=1)
    residues=A%q[:,None]
    order=np.lexsort((A,residues),axis=1)
    A=np.take_along_axis(A,order,axis=1)
    residues=np.take_along_axis(residues,order,axis=1)
    rr,ii=np.nonzero((residues[:,1:]==residues[:,:-1]) &
                     (A[:,1:]-A[:,:-1]<=S8*q[:,None]))
    nearby += len(ii)
    windows=set((int(D[k]),int(A[k,i])) for k,i in zip(rr,ii))
    inspected += len(windows)
    for d,center in windows:
        step=24*d
        roots=[]
        for n in range(-S8,S8+1):
            t=center+n*step
            if t>0 and (x:=isqrt(t))**2==t:
                roots.append((n,x))
        for m in range(5,9):
            for (s,r),(t,z) in zip(roots,roots[m-1:]):
                if t-s<=B(m)-1:
                    if direct(d,m,r):
                        raise SystemExit
                    ties+=1

print("omega=4, D cutoff for m=5..8:",limit)
print("residual moduli, adjacent short-pair matches, exact windows, tie sightings:",
      total,nearby,inspected,ties)
print("omega=4, unrestricted D, residual moduli for m=9..16:",middle)
```
