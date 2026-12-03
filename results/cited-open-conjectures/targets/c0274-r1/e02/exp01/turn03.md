```python
from itertools import combinations
from functools import lru_cache
import numpy as np

seeds = """+++++++++++----++++++----+++---++++++++++-+--+++++++++++++++++++++++++
+++++++++++----++++++----+++---++++++++++-+--+++++-+++++++++++++++++++
+++++++++++----++++++----+++---++++++++++-+--+++++-+++++++++-+++++++++
+++++++++++----++++++----+++---++++++++++-+--++++--+++++++++-+++++++++
+++++++++++----++++++----+++---++++++++++-+--++++--++++++++--+++++++++
+++++++++++----+++-++----+--------++++++++--++++--++++-+++++++++-++---
+++++++++++----+++-++----+--------++++++++---+++--++++-+++++++++-++---
+++++++++++----+++-++----+---------+++++++---+++--++++-+++++++++-++---
++++++++++----++++++-+-++--++++-+--+++++-+-++-++++-++--++----+--+-----
+++++++++++----+++-++----+------+--+++++++---+++--++++-++++++++++++---
+++++++++++----+++-++----+------+--++++++----+++--++++-++++++++++++---
++++++++++++---+++-++----+--------++++++++--++++--++++-+++++++++-++---
++++++++-++----++++++----+-+-++-+--+++-++----++--+-+++-++-+--+-+++-++-
++++++++++++---++++++----+----+----+++-++----+--------+++-+--+++++++++
+++++++++++----+++++++-+++-+-++-++-+++++++--++-+--+-++-++++--+--++--++
+++++++++++----+++++++-+++-+-++-++-+++++++---+-+--+-++-++++--+--++--++
++++++++++++---+++++++-+++-+-++-++-+++++++---+-+-++-++-++++--+--++--++
+++++++++++----+++++++-+++-+-++-++-+++++++---+-+--+-++-++++--+--++--+-
++++++++++++---+++++++-+++-+-++-++-+++++++---+-+--+-++-++++--+--++--+-
+++++++++++----+++++++--++-+--+-++-+++++++-+++-+-++-++-+++++-++--++---
+++++++++++----+++-++----+------+--+++-++----+--------+++-+-++-+++-+++
+++++++++++----+++-++----+--------++++-++----+------+--++-++++++-+++--
+++++++++++----++++++----+++--++++-+++-++----+------+--+------+----+++
++++++++++++---+++++++-+++++-+++++-+++++++---+--------++--------+---+-""".split()
assert len(set(seeds)) == 24
assert all(len(s) == 70 and set(s) == {"+","-"} for s in seeds), list(map(len,seeds))

C = combinations
g = 10
inf = 1 << g
finite = inf - 1
E = 2*inf - 1
labels = tuple(range(8)) + (0,1)
four = list(C(range(8),4))
five = list(C(range(11),5))
idx = {b:j for j,b in enumerate(five)}
def mask(t):
    return sum(1 << i for i in t)

# The rank calculation uses only the underlying parallel classes, not signs.
def rank(x):
    k = len({v for i,v in enumerate(labels) if (x >> i) & 1})
    d = min(4,k)
    return 1+d if x & inf else min(x.bit_count(),1+d)

rk = [rank(x) for x in range(E+1)]
assert all(rk[mask(a)] == 2 for a in C(range(11),2))
flats = sorted((x for x in range(E+1)
                if all(rk[x | (1 << i)] > rk[x] for i in range(11)
                       if not (x >> i) & 1)), key=lambda x:(rk[x],x))
@lru_cache(None)
def beta(a,b):
    s = rk[b]-rk[a]
    if not s:
        return 0
    mu = {}
    for x in flats:
        if not (a & ~x or x & ~b):
            mu[x] = 1 if x == a else -sum(v for y,v in mu.items() if not y & ~x)
    return (-1)**(s-1)*sum(v*(rk[b]-rk[x]) for x,v in mu.items())

w = {x:beta(0,x)*beta(x,E) for x in flats if x not in (0,E)}
assert beta(0,E) == 85
print("nonzero flat weights (infinity bit 10):", [(x,n) for x,n in w.items() if n],flush=True)

@lru_cache(None)
def orientation(t):
    return (-1)**sum(a>b for j,a in enumerate(t) for b in t[j+1:])

def lift(seed):
    s4 = dict(zip(four,(1 if s=="+" else -1 for s in seed)))
    def direction(a):
        t = tuple(labels[i] for i in a)
        return orientation(t)*s4.get(tuple(sorted(t)),0)
    chi = {}
    for t in five:
        if t[-1] == g:
            v = direction(t[:-1])
        else:
            v = next(((-1)**(j+1)*h for j in range(5)
                      if (h := direction(t[:j]+t[j+1:]))),0)
        chi[t] = v
        assert bool(v) == (rk[mask(t)] == 5)
    assert all(chi[a+(g,)] == s4[a] for a in four)
    return chi

# Check all three-term signed GP relations, including terms that vanish.
gp_i,gp_j,gp_h = [],[],[]
for a in C(range(11),3):
    for c,d,e,f in C([v for v in range(11) if v not in a],4):
        for u,v,y,z,h in ((c,d,e,f,1),(c,e,d,f,-1),(c,f,d,e,1)):
            t,q = a+(u,v),a+(y,z)
            gp_i.append(idx[tuple(sorted(t))])
            gp_j.append(idx[tuple(sorted(q))])
            gp_h.append(h*orientation(t)*orientation(q))
gp_i,gp_j,gp_h = map(np.array,(gp_i,gp_j,gp_h))

def topes(chi):
    coc = set()
    for a in C(range(11),4):
        pos = neg = 0
        for e in range(11):
            if e in a:
                continue
            t = a+(e,)
            v = orientation(t)*chi[tuple(sorted(t))]
            if v > 0:
                pos |= 1 << e
            elif v < 0:
                neg |= 1 << e
        if pos | neg:
            coc.update(((pos,neg),(neg,pos)))
    cover = [0]*inf
    at_infinity = set()
    for pos,neg in coc:
        if neg & inf:
            continue
        support = pos | neg
        holes = finite & ~support
        h = holes
        while True:
            t = (pos & finite) | h
            cover[t] |= support
            if not support & inf:
                at_infinity.add(t)
            if not h:
                break
            h = (h-1)&holes
    T = [t for t in range(inf) if cover[t]==E]
    U = [t for t in T if t in at_infinity]
    return T,U

@lru_cache(None)
def specialization(k,p):
    den = (2,3,5,7,11,13,17,19,23,29)
    ds = den[k:]+den[:k]
    m = [1]
    for d in ds:
        b = pow(d,-1,p)
        m += [v*b % p for v in m]
    num = div = 1
    for x,n in w.items():
        factor = (1-m[E^x if x & inf else x]**2) % p
        if not x & inf and not factor:
            return None
        if x & inf:
            if n and not factor:
                return None
            num = num*pow(factor,n,p) % p
        else:
            div = div*pow(factor,n,p) % p
    return np.array(m,dtype=np.int64), num*pow(div,-1,p) % p, ds

def detmod(A,p):
    # For these primes every single product fits in signed int64.
    d = 1
    for j in range(len(A)):
        if not A[j,j]:
            nz = np.flatnonzero(A[j+1:,j])
            if not len(nz):
                return 0
            k = j+1+int(nz[0])
            A[[j,k]] = A[[k,j]]
            d = -d
        pivot = int(A[j,j])
        d = d*pivot % p
        f = A[j+1:,j] * pow(pivot,-1,p) % p
        block = A[j+1:,j+1:]
        block -= f[:,None]*A[j,j+1:]
        block %= p
    return d

results = [set() for _ in range(10)]
checks = 0
for i,seed in enumerate(seeds,1):
    chi = lift(seed)
    v = np.array([chi[a] for a in five],dtype=np.int8)
    gp = (gp_h*v[gp_i]*v[gp_j]).reshape(-1,3)
    assert np.all((gp.min(axis=1) == -gp.max(axis=1))), ("invalid GP",i)
    T,U = topes(chi)
    assert (len(T),len(U)) == (313,228), (i,len(T),len(U))
    ti,ui = np.bitwise_xor.outer(T,T),np.bitwise_xor.outer(U,U)
    for k in range(10):
        for p in (1000000007,1000000009,998244353):
            spec = specialization(k,p)
            if spec is None:
                continue
            m,rhs,ds = spec
            dv = detmod(m[ti],p)
            if not dv:
                continue
            du = detmod(m[ui],p)
            lhs = du * pow(dv,-1,p) % p
            if lhs != rhs:
                print("HIT: seed",i,"minor=(M/0) delete 1',2'; seed chi:",seed)
                print("Full chi, sorted five-subsets in label order 1..8,1',2',0:",
                      "".join({-1:"-",0:"0",1:"+"}[chi[a]] for a in five))
                print("weight reciprocals",ds,"p",p,"detV",dv,"detU",du,"LHS",lhs,"RHS",rhs)
                raise SystemExit
            results[k].add((p,dv,du,lhs))
            checks += 1
            break
        else:
            raise ArithmeticError(("no usable prime",i,k))
    print("seed",i,"all ten agree",flush=True)
print("total comparisons:",checks)
for k,entries in enumerate(results):
    print("left shift",k,"(prime, detV, detU, common residue):",sorted(entries))
```
