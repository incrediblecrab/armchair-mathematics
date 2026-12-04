```python
from collections import Counter
from itertools import product
from math import prod

# P_i = a_i + c_i - r_i, r_i = c_i mod 3.  With s=0, call P_i>=q
# a big coordinate. If all are small, x_i=q-1-P_i, y_i=q-1-b_i
# satisfy D=sum(x+y)=sum(r)-5 <= 5, independently of q.
def compositions(total, size):
    if size == 1:
        yield (total,)
    else:
        for first in range(total+1):
            for rest in compositions(total-first, size-1):
                yield (first,)+rest

q = 9
res = list(product(range(3), repeat=5))
sorted_profiles = set()
by_D, good_sites, actual = Counter(), Counter(), Counter()
hard = None
for D in range(6):
    remainders = [r for r in res if sum(r) == D+5]
    for deficit in compositions(D, 10):
        x, y = deficit[:5], deficit[5:]
        P = tuple(8-v for v in x)
        b = tuple(8-v for v in y)
        sorted_profiles.add(tuple(sorted(zip(P,b))))
        for r in remainders:
            # Try only s_j=1, all others zero, and d_{j+2}=-1,
            # all others zero. Then n sums to 2q.  Each local lower
            # endpoint is s_i, and the negative count is n_i+offset_i.
            sites = []
            for j in range(5):
                if not r[j]:
                    continue
                s = tuple(int(i==j) for i in range(5))
                offset = tuple(3*int(i==(j+1)%5)+6*int(i==(j+2)%5) for i in range(5))
                hi = tuple(min(P[i]+s[i], b[i]-offset[i]) for i in range(5))
                if min(u-l for u,l in zip(hi,s)) >= 0 and sum(hi) >= 18:
                    sites.append((sum(hi)-18,j,s,offset,hi))
            if not sites:
                raise RuntimeError(("No singleton certificate",P,b,r))
            by_D[D] += 1
            good_sites[len(sites)] += 1
            actual[D] += prod(1+min((p-2)//3,(8-v)//3) for p,v in zip(P,r))
            best = max(sites)
            key = (len(sites),best[0])
            if hard is None or key < hard[0]:
                hard = (key,P,b,r,best)

print("q=9 distinct sorted all-small profiles:",len(sorted_profiles),
      "(compare with the 126 total s=0 failures)")
print("Ordered (P,b,r) by D:",dict(by_D),"total",sum(by_D.values()))
print("Actual ordered (a,b,c) represented:",dict(actual),"total",sum(actual.values()))
print("Successful singleton sites per compressed tuple:",dict(sorted(good_sites.items())))

key,P,b,r,(slack,j,s,offset,hi) = hard
n = list(s)
left = 18-sum(n)
for i in range(5):
    inc = min(left,hi[i]-n[i])
    n[i] += inc
    left -= inc
assert left == 0
# Least-perturbed representative a=P,c=r: select exactly s perturbed terms.
use = tuple((n[i]-s[i],n[i]+offset[i],s[i]) for i in range(5))
coord = tuple(u+w-v+3*(use[i-1][2]-use[i-2][2]) for i,(u,v,w) in enumerate(use))
assert sum(map(sum,use))==45 and all(v%9==0 for v in coord)
assert all(0<=u<=P[i] and 0<=v<=b[i] and 0<=w<=r[i] for i,(u,v,w) in enumerate(use))
print("Fewest-site example: (a,b,c), chosen j (0-based), selected triples, integer sum:",
      (P,b,r),j,use,coord)

# The all-small check lifts to every h=q/3>=3: P and b each increase
# by 3 per unit of h, and the offsets increase by 0,1,2,0,0 cyclically.
# Thus every upper endpoint increases by at least 3,2,1,3,3, while
# the required sum 2q increases by just 6. The lower endpoints stay s.
print("Increase per unit h: sum of upper endpoints at least",
      sum(3-v for v in (0,1,2,0,0)),"; target increase",6)

# Bound W=sum(P+b) if the s=0 filter fails with some big coordinates.
# In all cases a true profile must have W>=10q-15.
# For m=1,2,3 big coordinates, use j=largest odd <=m blocks of q
# positives on distinct big coordinates. Residual min-capacities M
# count available opposite pairs. Failure gives M <= (5-j)q/2-1;
# sum max-capacities <=5(q-1)+(m-j)(q-3), since P<=2q-4.
def fail_bounds(q):
    bounds = {}
    for m in (1,2,3):
        j = m if m%2 else m-1
        bounds[str(m)] = j*q + (5-j)*q//2-1 + 5*(q-1)+(m-j)*(q-3)
    # m=4: strip all four q blocks temporarily; denote remaining
    # positive caps by u_i. Let M=sum min(u,b), E=5(q-1)-sum max(u,b),
    # and G=max (b_i-u_i)_+ on big sites. Retaining the best block
    # unstripped gives M+G pairs. Failure implies M+G<=q-1.
    # If at most one big site gains, sum max(u,b)-G<=4(q-4)+(q-1).
    bounds["4, at most one gain"] = 4*q + q-1 + 4*(q-4)+(q-1)
    # With >=2 gains, at two gaining sites min=max-gain. Therefore
    # M>=2(q-1)-E-2G, hence E+G>=q-1. Use W=4q+M+5(q-1)-E.
    bounds["4, multiple gains"] = 4*q + q-1 + 5*(q-1)-(q-1)
    return bounds

at27, at28 = fail_bounds(27), fail_bounds(28)
print("W upper bounds under failure and margin below 10q-15 at q=27:")
for case,w in at27.items():
    margin = 10*27-15-w
    slope = 10-(at28[case]-w)
    assert margin>0 and slope>=0
    print(case, "bound",w,"margin",margin,"margin slope per q",slope)
print("5 big sites: taking all five q blocks already has length 5q.")
```
