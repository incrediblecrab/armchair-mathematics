```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from itertools import product, combinations
from math import comb, prod
from operator import add
from random import Random

T = ((1,9),(1,8),(2,8),(2,7),(3,7),(3,6),(4,6))
D = ((0,5),(0,4),(5,9),(1,4),(6,9))
zero = (0,)*7
unit = [tuple(int(i == j) for i in range(7)) for j in range(7)]

def cross(a,b):
    x,y = a
    u,v = b
    return x < u < y < v or u < x < v < y

assert not any(cross(a,b) for a,b in combinations(D,2))
assert not any(cross(a,b) for a,b in combinations(T,2))
I = [tuple(i for i,s in enumerate(T) if cross(d,s)) for d in D]
assert all(s == tuple(range(s[0],s[-1]+1)) for s in I)

def mul(A,B):
    C = Counter()
    for a,v in A.items():
        for b,w in B.items():
            C[tuple(map(add,a,b))] += v*w
    return C

@cache
def p(a,b):
    if a > b:
        return p(b,a)
    if b == a+1 or (a,b) == (0,9):
        return Counter({zero:1})
    if (a,b) in T:
        return Counter({unit[T.index((a,b))]:1})
    i = next(i for i,s in enumerate(T) if cross((a,b),s))
    u,v = T[i]
    S = mul(p(a,u),p(b,v)) + mul(p(a,v),p(b,u))
    return Counter({z[:i]+(z[i]-1,)+z[i+1:]:c for z,c in S.items()})

def BH(h):
    return tuple((1 if i%2 == 0 else -1) *
                 ((h[i-1] if i else 0)+(h[i+1] if i<6 else 0))
                 for i in range(7))

assert BH((1,0,-1,0,1,0,-1)) == zero

def increasing(left, odd_low):
    return (left%2 == 0) == odd_low

def verify(odd_low):
    shifts, ideals = [], []
    for d,sites in zip(D,I):
        hs = []
        for bits in product(range(2),repeat=len(sites)):
            h = (0,)*sites[0] + bits + (0,)*(6-sites[-1])
            if all((h[i] <= h[i+1] if increasing(i,odd_low) else h[i] >= h[i+1])
                   for i in sites[:-1]):
                hs.append(h)
        pp = p(*d)
        raw = Counter(map(BH,hs))
        g = tuple(min(x[i] for x in pp)-min(x[i] for x in raw) for i in range(7))
        if Counter({tuple(map(add,x,g)):c for x,c in raw.items()}) != pp:
            return None
        shifts.append(g)
        ideals.append(hs)
    return shifts, ideals

for odd_low in (True,False):
    verified = verify(odd_low)
    if verified is not None:
        break
assert verified is not None
gs, ideals = verified
print("Ptolemy verified; odd-numbered sites lower:",odd_low)
for d,s,g,hs in zip(D,I,gs,ideals):
    print(d,"interval",(s[0]+1,s[-1]+1),"g",g,"ideals",len(hs),
          "distinct Laurent terms",len(p(*d)))

best = {}
first_fail = None
def record(tag,ratio,witness):
    if tag not in best or ratio < best[tag][0]:
        best[tag] = ratio,witness

def experiment(m,profile,tail):
    global first_fail
    N = (m,)+tail
    G = tuple(sum(n*g[i] for n,g in zip(N,gs)) for i in range(7))
    cap = tuple(sum(n for n,s in zip(N,I) if i in s) for i in range(7))
    splits = []
    for i in range(7):
        by_total = defaultdict(list)
        for state in product(*(range(n+1) if i in s else (0,) for n,s in zip(N,I))):
            by_total[sum(state)].append(state)
        splits.append(by_total)

    # Transition multiplicities for labeled copies; only newly active types
    # choose a subset from scratch. Ending an interval imposes no condition.
    local = {}
    for i in range(1,7):
        for f,(n,s) in enumerate(zip(N,I)):
            for a,b in product(range(n+1),repeat=2):
                if i not in s:
                    w = 1
                elif i-1 not in s:
                    w = comb(n,b)
                elif increasing(i-1,odd_low):
                    w = comb(n-a,b-a) if a <= b else 0
                else:
                    w = comb(a,b) if b <= a else 0
                local[i,f,a,b] = w

    @cache
    def incoming(i,prev,cur):
        ans = []
        for b in splits[i][cur]:
            edges = []
            for j,a in enumerate(splits[i-1][prev]):
                w = 1
                for f in range(5):
                    w *= local[i,f,a[f],b[f]]
                    if not w:
                        break
                if w:
                    edges.append((j,w))
            ans.append(edges)
        return ans

    @cache
    def count_height(H):
        masses = [prod(comb(n,b) for n,b in zip(N,s)) for s in splits[0][H[0]]]
        paths = [1]*len(masses)
        for i in range(1,7):
            mm,pp = [],[]
            for edges in incoming(i,H[i-1],H[i]):
                v = k = 0
                for j,w in edges:
                    v += masses[j]*w
                    k += paths[j]
                mm.append(v)
                pp.append(k)
            if not any(pp):
                return 0,0
            masses,paths = mm,pp
        return sum(masses),sum(paths)

    def coeff(alpha):
        y = tuple(a-g for a,g in zip(alpha,G))
        mass = shifts = multi = nalloc = 0
        for t in range(cap[0]+1):
            H = [t,y[0]]
            for i in range(1,6):
                H.append(((-1)**i)*y[i]-H[i-1])
            if H[5] != y[6] or any(h<0 or h>s for h,s in zip(H,cap)):
                continue
            v,k = count_height(tuple(H))
            if v:
                mass += v
                shifts += 1
                multi += (k>1)
                nalloc += k
        return mass,shifts,multi,nalloc

    stats = Counter()
    local_best = None
    for j in range(7):
        rng = Random(0xA70000+1000*m+100*profile+j+1)
        keys = {}
        while len(keys) < 32:
            h = [0]*7
            for n,hs in zip(N,ideals):
                for _ in range(n):
                    h = list(map(add,h,rng.choice(hs)))
            a = tuple(map(add,G,BH(h)))
            keys.setdefault(a[:j]+a[j+1:],a[j])
        for off,anchor in keys.items():
            if j%2 == 0:
                qs = [anchor]  # invariant alpha_1-alpha_3+alpha_5-alpha_7
            else:
                qs = range(G[j]-cap[j-1]-cap[j+1],G[j]+1)
            entries = {q:coeff(off[:j]+(q,)+off[j:]) for q in qs}
            assert entries[anchor][0] > 0
            occ = [q for q,z in entries.items() if z[0]]
            lo,hi = min(occ),max(occ)
            detail = tuple(entries[q] for q in range(lo,hi+1))
            row = tuple(z[0] for z in detail)
            stats["rows"] += 1
            gap = 0 in row
            stats["gap_rows"] += gap
            peak = row.index(max(row))
            nonuni = (any(row[i]>row[i+1] for i in range(peak)) or
                      any(row[i]<row[i+1] for i in range(peak,len(row)-1)))
            stats["nonuni_rows"] += nonuni
            if (gap or nonuni) and first_fail is None:
                first_fail = (N,j+1,off,lo,row)
            for i in range(1,len(row)-1):
                L,C,R = row[i-1:i+2]
                stats["interior"] += 1
                stats["LC_fail"] += C*C < L*R
                if C*C < L*R and first_fail is None:
                    first_fail = (N,j+1,off,lo,row)
                mixed = [z[1]>=2 and z[2]>=1 for z in detail[i-1:i+2]]
                stats["mixed_mid"] += mixed[1]
                stats["mixed_all3"] += all(mixed)
                if L*R and mixed[1]:
                    ratio = Fraction(C*C,L*R)
                    witness = (N,j+1,off,lo,row,lo+i,detail[i-1:i+2])
                    record("mixed_mid",ratio,witness)
                    if local_best is None or ratio < local_best:
                        local_best = ratio
                    if all(mixed):
                        record("mixed_all3",ratio,witness)
    count_height.cache_clear()
    incoming.cache_clear()
    print("N",N,dict(stats),"min mixed midpoint",str(local_best),flush=True)
    return stats

total = Counter()
for m in (1,2,4,8):
    for profile,tail in enumerate(((2,1,1,2),(1,2,2,1))):
        total.update(experiment(m,profile,tail))
print("TOTAL",dict(total),"first failure",first_fail)
print("Witness format: N, direction, off-exponents, q_start, full row, q_mid,"
      " triple details=(mass, occupied H, H with multiple split paths, total split paths)")
for tag,(r,w) in best.items():
    print(tag,"ratio",str(r),"witness",w)
```
