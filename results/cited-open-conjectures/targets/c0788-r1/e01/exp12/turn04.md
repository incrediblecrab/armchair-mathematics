```python
from math import gcd
from collections import Counter
from time import monotonic

# A primitive step has gcd 1 with n; every other admissible step has gcd 2,
# since n=3b+1 is not divisible by 3. Look for an obstruction uniform in
# the actual steps, using only FULL horizontal parity fibers of exact sums.
types = ((1,1),(1,2),(2,1),(2,2))

def check(b):
    n = 3*b+1
    def supports(D,E):
        a = 3*(D*b*(b+1)//2 + E*b*(b-1)//2) % 2
        support, ban = {}, {}
        pop = Counter((D*j%2,1) for j in range(b+1))
        pop.update(((a+E*j)%2,2) for j in range(b))
        for i in range(b+1):
            for j in range(b+1-i):
                k = i+j
                if k == 0:
                    continue
                wi, wj = i*(b+1-i), j*(b-j)
                fullD, fullE = wi+1 >= n//D, wj+1 >= n//E
                if not (fullD or fullE):
                    continue
                # One index interval sweeps its entire step subgroup. If
                # the other can toggle parity, this covers both fibers.
                both = ((D==1 and (fullD or wi>0 and fullE)) or
                        (E==1 and (fullE or wj>0 and fullD)))
                p0 = (D*(i*(i-1)//2) + a*j + E*(j*(j-1)//2)) % 2
                forbidden = sum(1<<l for l in (b-k,b+1-k) if 1<=l<=b)
                for p in ((0,1) if both else (p0,)):
                    z = p,i+2*j
                    support[z] = support.get(z,0) | (1<<k)
                    ban[z] = ban.get(z,0) | forbidden
        order = sorted(((p,h,m) for (p,h),m in support.items()),
                       key=lambda z:z[2].bit_count(),reverse=True)
        return order, ban, pop
    W = {t:supports(*t) for t in types}

    # For M=(r,s;u,v), the image of {(p+2t,h): t in C_(n/2)}
    # has horizontal parity r*p+s*h, and heights precisely u*p+v*h mod g,
    # g=gcd(2u,n). Thus only the following projected map data are needed.
    classes = set()
    for u in range(n):
        g = gcd(2*u,n)
        for v in range(g):
            if gcd(u,v,g)!=1:
                continue
            for r,s in ((0,1),(1,0),(1,1)):
                if (r*v-s*u)%2:
                    classes.add((g,u%g,v,r,s))
    gs = sorted({c[0] for c in classes})
    unresolved = Counter()
    witnesses = []
    tested = fiber_hits = collisions = 0
    for A in types:
        _,ban,popA = W[A]
        targets,loads = {},{}
        for g in gs:
            tar = [[0]*g for _ in range(2)]
            for (p,h),m in ban.items():
                tar[p][-h%g] |= m
            targets[g] = tar
            load = Counter()
            for (p,h),c in popA.items():
                load[p,h%g] += c
            loads[g] = load
        for B in types:
            if A==(2,2) and B!=(2,2):
                continue  # normalize at an atom having a unit step instead
            source,_,popB = W[B]
            for g,u,v,r,s in classes:
                if A!=(2,2) and g==n and v==1 and u*B[0]%n==0:
                    continue  # mate's entire long progression lies at height 1
                tested += 1
                tar = targets[g]
                if any(tar[(r*p+s*h)&1][(u*p+v*h)%g] & mask
                       for p,h,mask in source):
                    fiber_hits += 1
                    continue
                # The quotient cell (horizontal parity, height mod g) has
                # n^2/(2g) sites. Overload forces an actual point collision.
                load = loads[g].copy()
                for (p,h),c in popB.items():
                    load[(r*p+s*h)&1,(u*p+v*h)%g] += c
                if max(load.values()) > n*n//(2*g):
                    collisions += 1
                    continue
                unresolved[A,B] += 1
                if len(witnesses)<2:
                    witnesses.append((A,B,(g,u,v,r,s)))
    return tested,fiber_hits,collisions,sum(unresolved.values()),witnesses

# If there are no unresolved classes: a triple containing an atom with
# a unit step needs 3(b+1)>n sites at height 1. An all-even-step triple
# cannot even have a compatible pair. No assumption of equal step pairs.
start = monotonic()
closed, open_cases = [], []
tot = [0]*4
for b in range(3,402,2):
    if monotonic()-start > 210:
        break
    a,z,c,o,w = check(b)
    assert a==z+c+o
    tot = [x+y for x,y in zip(tot,(a,z,c,o))]
    if o:
        open_cases.append(b)
    else:
        closed.append(b)
    if b<=25 or o and len(open_cases)<=10 or b%20==1:
        print("b,n,classes requiring exclusion,zero-sum hits,overloads,unresolved:",
              b,3*b+1,a,z,c,o,"sample unresolved",w,flush=True)
print("last b",b if b in closed or b in open_cases else b-2,
      "uniformly excluded b:",closed,"unresolved b:",open_cases,
      "total class counts:",tot,flush=True)
```
