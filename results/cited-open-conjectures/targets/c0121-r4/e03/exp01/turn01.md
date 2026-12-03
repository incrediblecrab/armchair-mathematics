```python
from itertools import combinations, product
from functools import cache
from collections import Counter, defaultdict
from fractions import Fraction
from math import prod
from time import monotonic
import sympy as sp

T = ((0,3),(3,6),(6,9),(0,9),(0,6),(0,2),(3,5),(6,8),(9,11),(9,12))
n = len(T)
ix = {a:i for i,a in enumerate(T)}
edge = lambda a,b: (min(a,b),max(a,b))
edges = set(T) | {edge(i,(i+1)%13) for i in range(13)}
B = sp.zeros(n)
for a,b,c in combinations(range(13),3):
    sides = ((a,b),(b,c),(a,c))
    if set(sides) <= edges:
        for s,t in zip(sides,sides[1:]+sides[:1]):
            if s in ix and t in ix:
                i,j = ix[s],ix[t]
                B[i,j] += 1
                B[j,i] -= 1
assert B.det() == 1
Bi = B.inv()
mat = lambda M: tuple(tuple(map(int,M.row(i))) for i in range(n))
BB, II = mat(B), mat(Bi)
mv = lambda M,x: tuple(sum(a*b for a,b in zip(row,x)) for row in M)
unit = lambda j: tuple(int(i==j) for i in range(n))
cross = lambda a,b,u,v: a<u<b<v or u<a<v<b
radix = 64
pack = lambda x: sum(int(a)*radix**i for i,a in enumerate(x))
unpack = lambda h: tuple((h//radix**i)%radix for i in range(n))
step = tuple(pack(mv(II,unit(j))) for j in range(n))

@cache
def laur(a,b,reverse=False):
    if (a,b) in edges:
        return {unit(ix.get((a,b),-1)):1}
    t = next(t for t in (reversed(T) if reverse else T) if cross(a,b,*t))
    u,v = t
    ans = Counter()
    for s,r in ((u,v),(v,u)):
        for x,c in laur(*edge(a,s),reverse).items():
            for y,d in laur(*edge(b,r),reverse).items():
                ans[tuple(x[i]+y[i]-(i==ix[t]) for i in range(n))] += c*d
    return dict(ans)

@cache
def pmask(s):
    return pack(tuple((s>>i)&1 for i in range(n)))

@cache
def factor(arc):
    P = laur(*arc)
    assert set(P.values()) == {1}
    zz = [mv(II,x) for x in P]
    origin = tuple(map(min,zip(*zz)))
    bits = []
    for z in zz:
        w = tuple(a-b for a,b in zip(z,origin))
        assert set(w) <= {0,1}
        bits.append(sum(v<<i for i,v in enumerate(w)))
    groups = defaultdict(lambda:defaultdict(set))
    for a,b in product(bits,repeat=2):
        groups[a^b][a&b].add(pmask(a)-pmask(b))
    G = {}
    for mask,by_common in groups.items():
        D = next(iter(by_common.values()))
        assert all(d==D for d in by_common.values())
        G[mask] = (D,tuple(pmask(c) for c in by_common))
    return origin,tuple(pmask(s) for s in bits),G

def sums(sets):
    z = {0}
    for s in sets:
        z = {a+b for a in z for b in s}
    return z

def mul(P,F):
    Q = defaultdict(int)
    for x,c in P.items():
        for y,d in F:
            Q[x+y] += c*d
    return Q

def run(arcs):
    start = monotonic()
    f = [factor(a) for a in arcs]
    k = len(f)
    origin = tuple(map(sum,zip(*(t[0] for t in f))))
    P = {0:1}
    for _,terms,_ in sorted(f,key=lambda t:len(t[1])):
        P = mul(P,[(x,1) for x in terms])
    assert sum(P.values()) == prod(len(t[1]) for t in f)
    def alpha(h):
        return mv(BB,tuple(a+b for a,b in zip(origin,unpack(h))))
    def verify(j,h,triple):
        x = alpha(h)
        Q = {0:1}
        for a in arcs:
            Q = mul(Q,[(pack(e),c) for e,c in laur(*a,True).items()])
        result = tuple(Q.get(pack(x)+d*radix**j,0) for d in (-1,0,1))
        assert result == triple
        print("INDEPENDENT PTOLEMY",arcs,"alpha",x,"1-based j",j+1,result,flush=True)

    def partition_score(L):
        p = prod(len(f[i][2]) for i in L)
        q = prod(len(f[i][2]) for i in range(k) if i not in L)
        return max(p,q),p
    L = min((s for m in range(1,k) for s in combinations(range(k),m)),key=partition_score)
    R = tuple(i for i in range(k) if i not in L)
    def halves(indices):
        for masks in product(*(f[i][2] for i in indices)):
            parity = 0
            for m in masks:
                parity ^= m
            yield parity,masks
    def differences(indices,masks):
        return sums(f[i][2][m][0] for i,m in zip(indices,masks))
    @cache
    def common(indices,masks):
        return sums(f[i][2][m][1] for i,m in zip(indices,masks))

    left = defaultdict(list)
    for p,m in halves(L):
        left[p].append((m,differences(L,m)))
    centers = [set() for _ in range(n)]
    even = nonzero_only = 0
    hit = Counter()
    example = None
    for p,rm in halves(R):
        if p not in left:
            continue
        rd = differences(R,rm)
        for lm,ld in left[p]:
            even += 1
            if not ld.isdisjoint(rd):
                continue
            nonzero_only += 1
            small,big = (ld,rd) if len(ld)<=len(rd) else (rd,ld)
            js = [j for j,s in enumerate(step) if any(2*s-u in big for u in small)]
            if not js:
                continue
            half = sum(pmask(m) for m in lm+rm)//2
            mid = {half+x+y for x in common(L,lm) for y in common(R,rm)}
            for j in js:
                hit[j+1] += 1
                centers[j].update(mid)
            if example is None:
                masks = dict(zip(L+R,lm+rm))
                example = (js[0],min(mid),tuple(masks[i] for i in range(k)))
    common.cache_clear()
    print("M",arcs,"P support",len(P),"labeled terms",sum(P.values()),
          "even mask tuples",even,"without zero signing",nonzero_only,
          "obstructed 2e_j mask tuples by 1-based j",dict(sorted(hit.items())),flush=True)
    tested = failures = equal = 0
    best = None
    for j,H in enumerate(centers):
        for h in H:
            A,C = P.get(h-step[j],0),P.get(h+step[j],0)
            assert A and C
            b = P.get(h,0)
            det = b*b-A*C
            tested += 1
            equal += det==0
            if det<0:
                failures += 1
                if failures==1:
                    verify(j,h,(A,b,C))
            item = (Fraction(b*b,A*C),j+1,alpha(h),(A,b,C))
            if best is None or item<best:
                best = item
    print("distinct obstructed midpoints by direction",[len(s) for s in centers],
          "tested",tested,"negative",failures,"zero determinants",equal,"min ratio witness",best,flush=True)
    if example is not None:
        j,h,m = example
        print("sample disagreement masks in factor order (bit 0 = 03)",m,
              "j",j+1,"alpha",alpha(h),"triple",tuple(P.get(h+d*step[j],0) for d in (-1,0,1)),flush=True)

    total = bad = gaps = 0
    for j,s in enumerate(step):
        for h,A in P.items():
            C = P.get(h+2*s,0)
            b = P.get(h+s,0)
            if C:
                total += 1
                if b*b<A*C:
                    if not bad:
                        verify(j,h+s,(A,b,C))
                    bad += 1
            if not b and any(h+d*s in P for d in range(2,k+1)):
                gaps += 1
    print("all positive-endpoint triples",total,"negative determinants",bad,
          "internal gap starts",gaps,"seconds",round(monotonic()-start,1),flush=True)

v = (1,4,7,10)
sides = tuple(edge(v[i],v[(i+1)%4]) for i in range(4))
for diag in ((1,7),(4,10)):
    run(sides+(diag,))
```
