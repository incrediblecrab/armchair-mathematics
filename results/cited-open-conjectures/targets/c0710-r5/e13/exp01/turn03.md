```python
from math import gcd, isqrt, prod
from collections import Counter
from itertools import combinations, product

def b(m):
    r = 3*m - (1 if m % 2 == 0 else 2)
    return (r*r-1)//24

W = b(23)-1
assert W == 186
# Switched projected splits: (RP,C), (P,RC), with R the smallest
# full prime power. If A,D are nonzero, R^8 < PC <= (R*W)^4.
M = (W+1)*W
fac = [{} for _ in range(M+1)]
primes = []
for p in range(2,M+1):
    if not fac[p]:
        primes.append(p)
        for n in range(p,M+1,p):
            t=n
            e=0
            while t%p==0:
                e+=1
                t//=p
            fac[n][p]=e

def first_power_above(p,R):
    t=p
    while t<=R:
        t*=p
    return t

counts=Counter()
seeds=set()
by_R=Counter()
cap_hist=Counter()
for R in range(2,W+1):
    if len(fac[R])!=1:
        continue
    base=next(iter(fac[R]))
    # The eight cheapest allowed prime powers have bases below 300:
    # anything omitted is itself > the eighth retained value.
    cheap=sorted(first_power_above(p,R) for p in primes if p<300 and p!=base)[:8]
    assert cheap[-1]<300
    floorprod=[prod(cheap[:t]) for t in range(9)]
    cap=max(t for t in range(9) if floorprod[t]<=(R*W)**2)
    cap_hist[cap]+=1
    if cap<4:
        continue
    need=8-cap
    table={}
    for u in range(1,W+1):
        for v in range(1,W+1):
            # For (k1,k2)=(u,v), C must divide |A|.
            # The same table at (l2,l1) gives the divisors P of |D|.
            x=abs(R*u-v)
            y=R*u+v
            if x*y<floorprod[need] or len(fac[x])+len(fac[y])<need:
                continue
            f=fac[x].copy()
            for p,e in fac[y].items():
                f[p]=f.get(p,0)+e
            choices=[]
            for p,e in f.items():
                if p!=base and p**e>R:
                    choices.append([p**j for j in range(1,e+1) if p**j>R])
            if len(choices)<need:
                continue
            groups={}
            for t in range(need,min(cap,len(choices))+1):
                groups[t]=[prod(vals) for subset in combinations(choices,t)
                           for vals in product(*subset)]
            table[u,v]=(v*v-(R*u)**2,groups)
    counts["qualifying coefficient entries"]+=len(table)
    for (k1,k2),(A,cs) in table.items():
        for l2 in range(1,W//k2+1):
            for l1 in range(1,W//k1+1):
                other=table.get((l2,l1))
                if other is None:
                    continue
                negD,ps=other
                D=-negD
                g1,g2=k1*l1,k2*l2
                for wc,clist in cs.items():
                    for P in ps.get(8-wc,()):
                        for C in clist:
                            if gcd(P,C)!=1:
                                continue
                            counts["coprime nine-prime choices"]+=1
                            by_R[R]+=1
                            num=(A//C)*P+(D//P)*C-2*R*(g2-g1)
                            H,rem=divmod(num,4*R)
                            if rem:
                                continue
                            counts["integer H"]+=1
                            if max(g1,H+g2)-min(0,H)>W:
                                continue
                            counts["within W"]+=1
                            T=R*P*C
                            c=2 if T%2==0 else 1
                            q=c*c*T
                            z=c*abs(R*k1*P-l1*C)
                            z2=c*abs(k2*P-R*l2*C)
                            if z%2 or z2%2 or gcd(z//2,q)!=1:
                                continue
                            u=z//2
                            assert (z2//2)**2-u*u==H*q
                            seeds.add((q,u))
print("nonzero switched branch: W, caps by R, counts, seeds",
      W,sorted(cap_hist.items()),dict(counts),len(seeds))
print("coprime choices by smallest power",sorted(by_R.items()))
most=0
best=None
for q,u in sorted(seeds):
    hits=[]
    for j in range(max(-W,-(u*u//q)),W+1):
        v=u*u+j*q
        x=isqrt(v)
        if x*x==v:
            hits.append((j,x))
    most=max(most,len(hits))
    for m in range(13,24):
        for i in range(len(hits)-m+1):
            block=hits[i:i+m]
            if not block[0][0]<=0<=block[-1][0]:
                continue
            span=block[-1][0]-block[0][0]
            key=(span-b(m),m,span,q,block[0][1])
            if best is None or key<best:
                best=key
            if span<b(m):
                print("WIN m,q,a,N,span,roots",m,q,block[0][1]**2,b(m),
                      span,[x for _,x in block])
                raise SystemExit
print("maximum hits in seed +/-W; least observed block excess",most,best)
```
