```python
from itertools import combinations
from functools import lru_cache
import numpy as np

seed = "++++++++++----++++++-+-++--++++-+--+++++-+-++-++++-++--++----+--+-----"
C = combinations
finite = tuple(range(10))
g = 10
E = (1 << 11) - 1
labels = tuple(range(8)) + (0, 1)
seed_bases = list(C(range(8), 4))
assert len(seed) == len(seed_bases)
s4 = dict(zip(seed_bases, (1 if x == "+" else -1 for x in seed)))

def parity(t):
    return (-1) ** sum(a > b for i, a in enumerate(t) for b in t[i+1:])

@lru_cache(None)
def direction(t):
    a = tuple(labels[i] for i in t)
    return parity(a) * s4.get(tuple(sorted(a)), 0)

def lift(priority, height_sign):
    chi = {}
    for t in C(range(11), 5):
        if t[-1] == g:
            v = direction(t[:-1])
        else:
            v = 0
            for j in (range(5) if priority == "first" else reversed(range(5))):
                v = height_sign * (-1)**j * direction(t[:j] + t[j+1:])
                if v:
                    break
        chi[t] = v
    return chi

def chambers(chi):
    coc = set()
    for a in C(range(11), 4):
        pos = neg = 0
        for e in range(11):
            if e not in a:
                v = (-1)**sum(i > e for i in a) * chi[tuple(sorted(a + (e,)))]
                if v > 0:
                    pos |= 1 << e
                if v < 0:
                    neg |= 1 << e
        if pos | neg:
            coc.update(((pos, neg), (neg, pos)))
    # Compose all conformal cocircuits; full support is exactly the tope test.
    cover = [0] * 1024
    infinity_face = [False] * 1024
    for pos, neg in coc:
        if neg >> g:
            continue
        supp = pos | neg
        holes = 1023 & ~supp
        h = holes
        while True:
            t = (pos & 1023) | h
            cover[t] |= supp
            if not (supp >> g):
                infinity_face[t] = True
            if h == 0:
                break
            h = (h-1) & holes
    T = [t for t in range(1024) if cover[t] == E]
    U = [t for t in T if infinity_face[t]]
    return T, U

# Independent underlying rank calculation: positive parallel copies followed
# by free coextension, using (13). Compute both beta factors from intervals.
def rank(x):
    n = len({labels[i] for i in finite if x & (1 << i)})
    r0 = min(4, n)
    return r0 + 1 if x >> g else min(x.bit_count(), r0 + 1)

r = list(map(rank, range(E+1)))
flats = sorted((x for x in range(E+1)
                if all(r[x | (1 << i)] > r[x] for i in range(11)
                       if not x & (1 << i))), key=lambda x: (r[x], x))
@lru_cache(None)
def beta(a, b):
    d = r[b] - r[a]
    if not d:
        return 0
    mu = {}
    for x in flats:
        if a & ~x or x & ~b:
            continue
        mu[x] = 1 if x == a else -sum(m for y, m in mu.items() if not y & ~x)
    return (-1)**(d-1) * sum(v * (r[b]-r[x]) for x, v in mu.items())

weights = {x: beta(0, x) * beta(x, E) for x in flats if x not in (0, E)}
print("nonzero flat weights (bit 10 is infinity):",
      [(x,w) for x,w in weights.items() if w], flush=True)

def detmod(A, p):
    A = A.copy()
    d = 1
    for j in range(len(A)):
        nz = np.flatnonzero(A[j:,j])
        if not len(nz):
            return 0
        k = j + int(nz[0])
        if k != j:
            A[[j,k]] = A[[k,j]]
            d = -d
        pivot = int(A[j,j])
        d = d * pivot % p
        f = A[j+1:,j] * pow(pivot,-1,p) % p
        A[j+1:,j+1:] = (A[j+1:,j+1:] - f[:,None]*A[j,j+1:]) % p
    return d

target = [(39,39),(64,47),(47,47),(163,95)]
matched = []
for prio in ("first","last"):
    for sig in (1,-1):
        chi = lift(prio,sig)
        assert all(bool(v) == (r[sum(1 << i for i in a)] == 5)
                   for a,v in chi.items())
        T,U = chambers(chi)
        blocks = [(sum(t&3 == z for t in T), sum(t&3 == z for t in U))
                  for z in (3,2,1,0)]
        print(prio,sig,"counts",len(T),len(U),"blocks",blocks,flush=True)
        if blocks == target:
            matched.append((prio,sig,chi,T,U))

den = (2,3,5,7,11,13,17,19,23,29)
for prio,sig,chi,T,U in matched:
    ti = np.bitwise_xor.outer(T,T)
    ui = np.bitwise_xor.outer(U,U)
    for k in range(10):
        ds = den[k:] + den[:k]
        for p in (1000000007,1000000009,998244353):
            bs = [pow(z,-1,p) for z in ds]
            m = [1]
            for b in bs:
                m += [a*b % p for a in m]
            num = div = 1
            for x,w in weights.items():
                z = m[(E^x) if x >> g else x]
                f = (1-z*z) % p
                if x >> g:
                    num = num * pow(f,w,p) % p
                else:
                    if not f:
                        div = 0
                    div = div * pow(f,w,p) % p
            if not div:
                continue
            arr = np.array(m,dtype=np.int64)
            dv = detmod(arr[ti],p)
            if not dv:
                continue
            du = detmod(arr[ui],p)
            lhs = du * pow(dv,-1,p) % p
            rhs = num * pow(div,-1,p) % p
            print("shift,prime,detV,detU,lhs,rhs:",k,p,dv,du,lhs,rhs,flush=True)
            if lhs != rhs:
                print("HIT",seed,prio,sig,ds,"full chi in lex order 1..8,1',2',0:",
                      "".join("0+-"[v] for v in chi.values()),flush=True)
            break
        else:
            raise ArithmeticError(("no usable prime",k))
print("matching lift conventions:",[(a,b) for a,b,*_ in matched])
```
