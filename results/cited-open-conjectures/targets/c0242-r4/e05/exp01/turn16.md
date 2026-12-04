```python
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb, gcd, isqrt, log
from time import monotonic
from sympy import isprime, prevprime

# Finish the prime chain where turn 15 stopped. The overlap prime is
# counted just once; 36*(p-q)^2 <= q is the required exact gap bound.
q = 72_740_483_723
end = 77_309_411_328
count, maxgap = 3_170_632, 44_950
assert isprime(q)
while q <= end:
    p = int(prevprime(q + isqrt(q)//6 + 1))
    assert q < p < 2**64 and isprime(p) and 36*(p-q)**2 <= q
    count += 1
    maxgap = max(maxgap, p-q)
    q = p
print("COMPLETE prime chain (first,last,count,max jump):",
      34_999_969, q, count, maxgap, flush=True)

# Shorter, independent justification for the endpoint cancellation.
# A nonminimal <=4-site signature would leave a singleton after deleting
# a zero subsum (distinct weights require >=3 sites for a zero subsum).
# But B_h(r)=1/2 implies r<=sqrt(h); its reduced denominator is at
# least (h/(16r))^r > 2 for h>=H0.
H0 = 40_000_000
assert H0 > 32**2
cost = F(0)
slacks = []
for u in (F(1,4096), F(1,19), F(1,2)):
    slack = F(4,3)*u*u - cost - F(3,H0)
    assert slack > 0
    slacks.append(str(slack))
    b = 0
    while 2**b < 3*(1+u)/u:
        b += 1
    cost += b*u
# Hence at most one site has r>=h/2, i.e. j=h-r<=h/2.
# There are at least two primes 3h/2 < q1 < q2 <= 2h:
# Rosser--Schoenfeld gives pi(x)>x/log x (x>=17) and
# pi(x)<(157/125)*x/log x. Here log(3h/2)>16 and log(4/3)<1/3,
# so log(2h)/log(3h/2)<49/48. Also h/log(2h) increases.
assert 3*H0//2 > 2**24 and 2*H0 < 2**27
assert 2 - F(157,125)*F(3,2)*F(49,48) > F(1,16)
assert H0 > 2*16*27
# Mod q1 the old row cannot have a site j<=2h-q1: it alone would be
# nonzero. Thus every selected j+1 in the extended row exceeds 2h+2-q2.
# Mod q2 only the newly added endpoint pair survives; its half-sum is zero.
print("Endpoint proof: successive offset fractions 1/4096,1/19,1/2;",
      "exact positive slacks:",slacks,flush=True)

# Close the single deferred unrestricted row, m=144. At each block, group
# partial ternary sums modulo the gcd of ALL still-unassigned coefficients.
# Packed masks are just an exact encoding of the two disjoint signed sets.
m = 144
h = m//2
B = [comb(m,j) for j in range(h)]
target = comb(m,h)//2
primes = [p for p in range(2,m+1) if isprime(p)]
def terms(indices):
    v = [(0,0)]
    for j in indices:
        v += [(x+B[j],s|(1<<j)) for x,s in v] + [
              (x-B[j],s|(1<<(h+j))) for x,s in v]
    return v

rem = tuple(range(h))
plan = []
while rem:
    g = gcd(*(B[j] for j in rem))
    mass = sum(B[j] for j in rem)
    if len(rem)<=16:
        group = rem
    else:
        candidates = {(rem[0],),(rem[-1],)}
        for p in primes:
            c = tuple(j for j in rem if (B[j]//g)%p)
            if 0 < len(c) <= 16:
                candidates.add(c)
        def score(c):
            rest = [B[j] for j in rem if j not in c]
            return ((log(gcd(*rest)//g)+log(mass/sum(rest)))/len(c),-len(c),c)
        group = max(candidates,key=score)
    rem = tuple(j for j in rem if j not in group)
    G = gcd(*(B[j] for j in rem))
    cut = max(0,len(group)-10)
    table = defaultdict(list)
    for x,s in terms(group[cut:]):
        table[x%G if G else x].append((x,s))
    plan.append((terms(group[:cut]),table,G,sum(B[j] for j in rem)))

found = []
nodes = 0
start = monotonic()
def visit(i,r,mask):
    global nodes
    nodes += 1
    if i == len(plan):
        assert r == 0
        found.append(mask)
        return
    left,table,G,mass = plan[i]
    for x,s in left:
        z = r-x
        for y,t in table.get(z%G if G else z,()):
            if abs(z-y)<=mass:
                visit(i+1,z-y,mask|s|t)
visit(0,target,0)
assert len(found)==len(set(found))
sigs = [tuple(((s>>j)&1)-((s>>(h+j))&1) for j in range(h)) for s in found]
assert all(sum(x*y for x,y in zip(sig,B))==target for sig in sigs)

stats = Counter()
for a,b,f in product(sigs,sigs,(-1,1)):
    stats["ordered signed pairs"] += 1
    edges = [[] for _ in range(m+2)]
    for i,sig,flip in ((0,a,1),(1,b,f)):
        for j,t in enumerate(sig):
            k,l = i+j,i+m-j
            edges[k].append((l,flip*t))
            edges[l].append((k,flip*t))
    w = [0]*(m+2)
    w[h],w[h+1] = -1,-f
    queue = [h,h+1]
    ok = True
    while queue and ok:
        k = queue.pop()
        for l,t in edges[k]:
            v = t or -w[k]
            if (t and t!=w[k]) or (w[l] and w[l]!=v):
                ok = False
                break
            if not w[l]:
                w[l]=v
                queue.append(l)
    if not ok:
        continue
    assert all(w)
    stats["compatible prefixes"] += 1
    for d in (2,3):
        n=m+d
        for ext in product((-1,1),repeat=d-1):
            S=[k for k,u in enumerate(w+list(ext)) if u==(-1)**k]
            if len(S) in (0,n+1):
                stats[(d,"constant")]+=1
                continue
            M=tuple(sum((-1)**k*comb(n,k)*(2*k-n)**j for k in S) for j in range(4))
            r=next((j for j,x in enumerate(M) if x),4)
            stats[(d,r)]+=1
            if r==4:
                print("HIT",n,"support",S,"moments",M,flush=True)
print("m=144 unrestricted: signatures",len(sigs),"nodes",nodes,
      "extension outcomes",dict(stats),"seconds",round(monotonic()-start,1))
```
