```python
from math import comb, gcd, isqrt, prod
from collections import Counter, defaultdict
from bisect import bisect_right

def b(m):
    r = 3*m - (1 if m % 2 == 0 else 2)
    return (r*r-1)//24

Tmin = prod((2,3,5,7,11,13,17,19,23))
W = b(23)-1
powers = sorted({p**e for p in range(2,W+1)
                 if all(p%d for d in range(2,isqrt(p)+1))
                 for e in range(1,9) if p**e<=W})

# Swapped sides and reversed pair order interchange the one-zero cases.
# Take A=0: k2=R*k1. Then D*C=2*M*R*P and gcd(C,R*P)=1.
# Hence R*P divides D; if D!=0, C<=|2M|<=4W-2(g1+g2).
# Also R*l2 and l1 are both <=W/k1, so |D|<W^2.
assert 4*W**3 < Tmin
counts = Counter()
best = None
for R in powers:
    for k in range(1,W//R+1):
        for l2 in range(1,W//(R*k)+1):
            for l1 in range(1,W//k+1):
                g1,g2 = k*l1,R*k*l2
                D = (R*l2)**2-l1*l1
                if not D:
                    counts["identical endpoint pairs"] += 1
                    continue
                counts["one zero"] += 1
                if D%R:
                    continue
                counts["R divides D"] += 1
                upper = abs(D)*(4*W-2*(g1+g2))
                best = max(best or (0,), (upper,R,k,l1,l2))
                counts["upper bound reaches nine-prime minimum"] += int(upper>=Tmin)
print("switched zero branch:",dict(counts))
print("Tmin, uniform T bound, largest triple-specific bound (bound,R,k1,l1,l2):",
      Tmin,4*W**3,best)

# Last arithmetic step of the 13-label lemma: in a 5-space of length 13
# with all nonzero weights 6 or 8, t active columns give the first moment.
moments = [(t,n8,465+13*n8,8*comb(t,2)) for t in range(14) for n8 in range(32)
           if 16*t==186+2*n8]
assert all(actual<required for _,_,actual,required in moments)
print("label lemma (active columns, weight-8 words, actual, required):",moments)

# Independently regenerate the surviving full-split branch, this time
# iterating P first and looking up representations of multiples of P.
def guaranteed(m,L):
    B = 1+(b(m)-1)//(L+1)
    k,r = divmod(m,B)
    return max(B*comb(k,2)+k*r,m-B)

ms = range(13,65)
limits = {m:b(m)-1 if m<24 else next(j for j in range(513) if guaranteed(m,j)>256)
          for m in ms}
L,W = max(limits.values()),b(64)-1
omega = bytearray(L*L+1)
for p in range(2,len(omega)):
    if not omega[p]:
        for t in range(p,len(omega),p):
            omega[t] += 1
small = defaultdict(list)
for C in range(1,4*W+1):
    small[omega[C]].append(C)
reps = defaultdict(list)
for l2 in range(2,L+1):
    for l1 in range(1,l2):
        reps[l2*l2-l1*l1].append((l1,l2))
seeds = set()
for P in range(1,L*L):
    cs = small.get(9-omega[P])
    if not cs:
        continue
    for d in range(1,1+min((L*L-1)//P,(4*W)//cs[0])):
        for l1,l2 in reps.get(P*d,()):
            for k in range(1,L//l2+1):
                end = bisect_right(cs,(4*W-2*k*(l1+l2))//d)
                for ii in range(end):
                    C = cs[ii]
                    if gcd(C,P)!=1:
                        continue
                    H,rem = divmod(d*C-2*k*(l2-l1),4)
                    span = max(k*l1,H+k*l2)-min(0,H)
                    if rem or not any(k*l2<=limits[m] and span<b(m) for m in ms):
                        continue
                    T = P*C
                    c = 2 if T%2==0 else 1
                    q = c*c*T
                    z = c*abs(k*P-l1*C)
                    if z%2 or gcd(z//2,q)!=1:
                        continue
                    seeds.add((q,z//2))
hist = Counter()
best = None
for q,u in sorted(seeds):
    hits = []
    for j in range(max(-W,-(u*u//q)),W+1):
        x = isqrt(u*u+j*q)
        if x*x==u*u+j*q:
            hits.append((j,x))
    block = max((tuple(t for t in hits if j<=t[0]<=j+W)
                 for j,_ in hits if j<=0),key=len)
    hist[len(block)] += 1
    key = (len(block),q,u,block)
    if best is None or key>best:
        best = key
    assert len(block)<13
print("independent full-split seed count; histogram of maximum hits in",
      "a span <=1519 containing the seed:",len(seeds),sorted(hist.items()))
print("example maximizing that count (count,q,seed root,(relative index,root) list):",best)
```
