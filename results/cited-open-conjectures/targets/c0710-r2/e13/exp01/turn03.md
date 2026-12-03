```python
from bisect import bisect_left, bisect_right
from collections import Counter
from math import gcd, isqrt
from sympy import factorint, integer_nthroot, primerange

H, k, den = 69, 14, 1000
caps = {1: 3966268359577338073, 2: 8703324448012931}

# Strengthen the existing rank bound to prune the SAME divisor splits.
# Retain s coordinates of product U; choose a rank-r projection K
# orthogonal to them and to 1, r=k-s-1. The omitted bit columns x give
# -tr(Kd)=2 sum(log(weight)*||Kx||²) <= (k/2)*log(P/U),
# since ||Kx||² <= ||x-mean(x)||² <= k/4. The off-diagonal estimate
# therefore gives P <= B*(P/U)^(k/r), i.e. U^k <= B^r*P^(k-r).
def top_caps(kap):
    out = {}
    for s in range(1, 7):
        r = k-s-1
        num = isqrt(den**2*(k-1)*(k-r)//r)+1
        # Round B UP, since it need not itself bound an integer.
        B = int(integer_nthroot(
            H**den * (2*H)**(num-den) // kap**num, den)[0])+1
        out[s] = int(integer_nthroot(B**r*caps[kap]**(k-r), k)[0])
    return out

limit = 138*7655
pp = []
for p in primerange(2,limit+1):
    v = p
    while v <= limit:
        pp.append(v)
        v *= p
pp.sort()

for kap, Pcap in caps.items():
    U = top_caps(kap)
    print("kappa",kap,"caps on largest 1..6 weight products:",list(U.values()))
    tcap = isqrt(isqrt(Pcap//1155))
    cnt = Counter()
    bands = Counter()
    last = None
    workload = {}
    for j in range(1,139):
        workload[j] = sum((j//n)*(H//(kap*n))
                          for n in range(1,min(j,H//kap)+1))
    for t in range(1,tcap+1):
        f = factorint(t)
        if len(f)>2:
            continue
        if len(f)==2:
            a,b = sorted(p**e for p,e in f.items())
            # Ordered disagreements start with a,b; largest >= t.
            # Thus the six weights dominate w,t,b,b,b,a in order.
            lower = [1,t,t*b,t*b*b,t*b**3,t*t*b*b]
        else:
            c = isqrt(t-1)+1
            # Singleton: any pair of disagreement weights has product
            # >= t, so at least three of the other four are >= ceil(sqrt(t)).
            # Four disagreements with t lightest also satisfy these bounds.
            # If t includes an omitted unit weight, the double-omission
            # ordering only strengthens them. At t=1 all bounds are trivial.
            lower = [1,t,t*c,t*c*c,t*c**3,t**3]
        hi = min(138*t//kap, Pcap//(1155*t**3),
                 *(U[s]//lower[s-1] for s in U))
        lo = max(31,t)
        if hi<lo:
            continue
        active=False
        for w in pp[bisect_left(pp,lo):bisect_right(pp,hi)]:
            if gcd(t,w)!=1:
                continue
            j = 138*t//(kap*w)
            cnt["(t,w)"] += 1
            cnt["(t,w,m,n,h) before divisibility"] += workload[j]
            bands[(t-1)//250] += 1
            active=True
        if active:
            cnt["t"] += 1
            last=t
    print("last admissible t:",last,"counts:",dict(cnt))
    print("(t,w) counts by successive bands of 250:",sorted(bands.items()))
```
