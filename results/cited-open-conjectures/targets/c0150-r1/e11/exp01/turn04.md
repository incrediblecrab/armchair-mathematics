```python
from bisect import bisect_right
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache, lru_cache
import sympy as sp

# Uniform unequal-order obstruction. At zeta=exp(2*pi*i/r), the
# m-selected-edge terms of S_A/p_1^a have phase i^m. For r>=5a,
# each has magnitude <= (2*pi/r)^m since sin(j*pi/r)>=sin(pi/r).
# The loss in real part is <= sum_{even m>=2}(2*pi/5)^m/m!.
t = Fraction(44, 35)  # 2*pi/5 < t
loss = t*t / (2*(1-t*t/12))
assert loss < 1
print("uniform lower bound for Re(S_A/p_1^a), r>=5a:", 1-loss)

# Resolve the remaining same-free-tree pairs by testing *all* high
# poles 4a < r <= 5a, using integer calculations at x=16.
x, K, limit = 16, 9, 19
D = [1]
for n in range(1, 5*limit+1):
    D.append(D[-1]*(1-x**n))

@cache
def binq(n,j):
    v, rem = divmod(D[n], D[j]*D[n-j])
    assert rem == 0
    return v

@cache
def scale(n,j):
    v, rem = divmod(D[n], D[j]*(1-x**(n-j)))
    assert rem == 0
    return v

# Index k stores D_k(x) times the coefficient of u^k.
def mul(f,g,cap=None):
    n = len(f)+len(g)-1
    if cap is not None:
        n = min(n,cap+1)
    if len(f)==1 and f[0]==1:
        return g[:n]
    if len(g)==1 and g[0]==1:
        return f[:n]
    h = [0]*n
    for i,c in enumerate(f[:n]):
        if c:
            for j,b in enumerate(g[:n-i]):
                if b:
                    h[i+j] += c*b*binq(i+j,j)
    return tuple(h)

def with_tail(R):
    # R=(-1)^(n-1) u^n B(1/u); append (-1)^n D_n S_T.
    n = len(R)
    return R + (-sum(c*scale(n,j) for j,c in enumerate(R)),)

q = sp.symbols("q")
@cache
def cyclo(r):
    return int(sp.Poly(sp.cyclotomic_poly(r,q),q).eval(x))

size,kids,G,bysize = [],[],[],{}
def forests(rem,cap,first=0):
    if not rem:
        yield ()
        return
    for i in range(first,bisect_right(size,min(rem,cap))):
        for rest in forests(rem-size[i],cap,i):
            yield (i,)+rest

@lru_cache(maxsize=16384)
def forest(ids):
    if not ids:
        return (1,)
    return mul(forest(ids[:-1]),G[ids[-1]])

paths = []
unit = (1,)+(0,)*K
for s in range(1,K+1):
    begin = len(size)
    for ids in list(forests(s-1,s-1)):
        R = forest(ids)
        g = with_tail(R)
        assert len(R)==s
        # F=G/R=1+(-1)^s S u^s/R. Downward paths multiply these F's.
        F = list(unit)
        F[s] = g[s]
        for k in range(s+1,K+1):
            F[k] = -sum(binq(k,j)*R[j]*F[k-j]
                        for j in range(1,min(s-1,k-s)+1))
        F = tuple(F)
        assert mul(R,F,K) == g + (0,)*(K-s)
        i = len(size)
        spots = [(F,(i,))]
        for j in sorted(set(ids)):
            spots.extend((mul(F,h,K),(i,)+path) for h,path in paths[j])
        size.append(s)
        kids.append(ids)
        G.append(g)
        paths.append(spots)
    bysize[s] = range(begin,len(size))

@cache
def decode(i):
    return tuple(decode(j) for j in kids[i])

def reroot(ids,path):
    parent = None
    for j in path:
        p = ids.index(j)
        R = forest(ids[:p]+ids[p+1:])
        if parent is not None:
            R = mul(R,parent)
        parent = with_tail(R)
        ids = kids[j]
    R = forest(ids)
    return R if parent is None else mul(R,parent)

def chainN(A,B):
    R = A
    for V in (B,A,A,B):
        R = mul(V,with_tail(R))
    n = len(R)
    return (-1)**n * with_tail(R)[-1]

total_early = total_extra = total_fallback = 0
hist,deepest,unresolved = Counter(),None,[]
for a in range(2,limit+1):
    cap = (a-1)//2
    stop = bisect_right(size,cap)
    profiles = {unit[:cap+1]}
    for i in range(stop):
        profiles.update(h[:cap+1] for h,path in paths[i])
    for k in range(1,cap+1):
        m,seen = cyclo(5*a-k),{}
        for h in profiles:
            key = h[:k],h[k]%m
            if key in seen:
                assert seen[key]==h[k]
            seen[key]=h[k]
    index = {h:i for i,h in enumerate(sorted(profiles))}
    center = index[unit[:cap+1]]
    branch = [tuple((index[h[:cap+1]],p) for h,p in paths[i])
              for i in range(stop)]

    @lru_cache(maxsize=4096)
    def slots(ids):
        return ((center,()),)+tuple(hp for i in sorted(set(ids)) for hp in branch[i])

    def populations():
        for ids in forests(a-1,cap):
            yield ((ids,slots(ids)),)
        if a%2==0:
            halves = bysize[a//2]
            for i in halves:
                for j in range(i,halves.stop):
                    left = (kids[i]+(j,),slots(kids[i]))
                    if i==j:
                        yield (left,)
                    else:
                        yield (left,(kids[j]+(i,),slots(kids[j])))

    early = extra = fallback = tied = 0
    for blocks in populations():
        groups = defaultdict(list)
        count = 0
        for ids,loc in blocks:
            for code,path in loc:
                groups[code].append((ids,path))
                count += 1
        early += count*(count-1)//2
        for group in groups.values():
            if len(group)<2:
                continue
            early -= len(group)*(len(group)-1)//2
            rv = [reroot(ids,path) for ids,path in group]
            assert all(len(R)==a for R in rv)
            for i,V in enumerate(rv):
                for j,U in enumerate(rv[:i]):
                    tied += 1
                    k = next((k for k in range(a) if V[k]!=U[k]),None)
                    if k is not None:
                        assert k>cap
                    # At the first split at x, the cleared value of
                    # [u^k] R_v^2 R_w^2 (R_v-R_w) is exactly V[k]-U[k].
                    if k is not None and (V[k]-U[k])%cyclo(5*a-k):
                        extra += 1
                        hist[k] += 1
                        if deepest is None or k>deepest[0]:
                            def describe(loc):
                                ids,p = loc
                                return tuple(decode(h) for h in ids),tuple(decode(h) for h in p)
                            deepest = (k,a,5*a-k,describe(group[i]),describe(group[j]),
                                       (V[k]-U[k])%cyclo(5*a-k))
                    elif chainN(V,U)!=chainN(U,V):
                        fallback += 1
                    else:
                        unresolved.append((a,group[i],group[j]))
    total_early += early
    total_extra += extra
    total_fallback += fallback
    print("order, prefix-separated, prefix-tied, extra pole-separated, full q=16 separated:",
          a,early,tied,extra,fallback,flush=True)
    slots.cache_clear()

print("totals:",total_early,total_extra,total_fallback,"still unresolved",len(unresolved))
assert total_early == 50381989
assert total_extra+total_fallback+len(unresolved) == 64625
print("first splitting k for additional pole separations:",sorted(hist.items()))
print("deepest (k,a,r,centered tree and descent path for each root,cleared residue):",deepest)
print("remaining candidates:",unresolved[:10])
```
