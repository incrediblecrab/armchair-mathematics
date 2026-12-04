```python
from math import comb
from functools import cache
from itertools import combinations_with_replacement
from fractions import Fraction
try:
    from math import sumprod
except ImportError:
    from operator import mul
    def sumprod(a, b):
        return sum(map(mul, a, b))

@cache
def K(m, t):
    if (m-t) % 2:
        return 2*K(m-1, t)
    return sum(comb(m, i) for i in range((m+t)//2, m+1))

@cache
def bound(n, p, q):
    return max((K(a,p)*K(n-a,q), a) for a in range(p,n-q+1))

@cache
def tails(m):
    T = [0]*(m+12)
    for i in range(m,-1,-1):
        T[i] = T[i+1]+comb(m,i)
    return T

sides = [(t,t+2*r) for t in range(2,11) for r in (0,1,2,4,8,16,32)]
records, counts, dots = {}, {}, {}
instances = separated = 0

def check(w):
    p,x,q,y,u,v,sp,sq,F,B,a = w
    grid = [(i,j) for i in range(u+1) for j in range(v+1)]
    def quota(m,t,s,i,j):
        d,h,k = s
        return ((m+t)//2 +
                (-d if i>=h and j>=k else
                 max(0,d-max(0,i+h-u)-max(0,j+k-v))))
    good = []
    size = 0
    for i,j in grid:
        P = quota(x,p,sp,i,j)
        Q = quota(y,q,sq,u-i,v-j)
        if P<=x and Q<=y:
            good.append((i,j,P,Q))
            size += comb(u,i)*comb(v,j)*tails(x)[P]*tails(y)[Q]
    assert size == F and K(a,p)*K(x+y+u+v-a,q)==B
    mi = min(max(0,P+P1-x)+max(0,i+ii-u)+max(0,j+jj-v)
             for i,j,P,Q in good for ii,jj,P1,Q1 in good)
    mo = min(max(0,Q+Q1-y)+max(0,u-i-ii)+max(0,v-j-jj)
             for i,j,P,Q in good for ii,jj,P1,Q1 in good)
    assert mi>=p and mo>=q
    return mi,mo

for u in range(1,9):
    for v in range(u,11):
        s = u+v
        bucket = 0 if s<=5 else 1 if s<=11 else 2
        grid = [(i,j) for i in range(u+1) for j in range(v+1)]
        weights = [comb(u,i)*comb(v,j) for i,j in grid]
        shapes = []
        for h,k in grid:
            overlap = max(0,2*h-u)+max(0,2*k-v)
            for d in range(1,min(10,overlap)//2+1):
                shifts = [-d if i>=h and j>=k else
                          max(0,d-max(0,i+h-u)-max(0,j+k-v)) for i,j in grid]
                shapes.append(((d,h,k),int(h>0)+2*int(k>0),shifts))
        profiles = {}
        for t,m in sides:
            by = {1:[],2:[],3:[]}
            A, T = (m+t)//2,tails(m)
            for seed,mask,shifts in shapes:
                if seed[0]*2>t:
                    continue
                R = tuple(T[A+e] for e in shifts)
                W = tuple(b*c for b,c in zip(weights,R))
                by[mask].append((sum(W),seed,W,R[::-1]))
            profiles[t,m] = {k:sorted(L,key=lambda row:-row[0])
                             for k,L in by.items() if L}
        for (p,x),(q,y) in combinations_with_replacement(sides,2):
            instances += 1
            n = x+y+s
            B,a = bound(n,p,q)
            for mp,P in profiles[p,x].items():
                for mq,Q in profiles[q,y].items():
                    total = len(P)*len(Q)
                    if not mp&mq:
                        # The two quota functions already use disjoint supports.
                        separated += total
                        continue
                    key = (bucket, "both shared" if mp&mq==3 else "one shared")
                    counts[key] = counts.get(key,0)+total
                    old = records.get(key)
                    threshold = B*old[0]//old[1] if old else -1
                    target = (threshold+1)<<s
                    for M,sp,W,_ in P:
                        # Opposite-monotone trace counts: F <= floor(M*N / 2**s).
                        if M*Q[0][0] < target:
                            break
                        for N,sq,_,R in Q:
                            if M*N < target:
                                break
                            F = sumprod(W,R)
                            dots[key] = dots.get(key,0)+1
                            if F>threshold:
                                witness = (p,x,q,y,u,v,sp,sq,F,B,a)
                                records[key] = (F,B,witness)
                                threshold, target = F,(F+1)<<s
                                if F>B:
                                    print("STRICT WIN",witness,"exact minima",check(witness),flush=True)
                                    raise SystemExit
    print("finished u",u,"cumulative parameter instances",instances,flush=True)

print("instances",instances,"disjoint seed pairs bounded directly by definition",separated)
print("buckets: u+v=2..5, 6..11, 12..18; witness=(p,x,q,y,u,v,seed_p,seed_q,F,2^n*B_n,optimal first block size)")
for key,(F,B,w) in sorted(records.items()):
    print(key,"seed pairs",counts[key],"exact dots",dots[key],
          "max F/product",Fraction(F,B),"witness",w,"exact minima",check(w))
```
