```python
from collections import Counter, defaultdict
from functools import lru_cache
from hashlib import sha256
from math import gcd
from random import Random

Ls = [(8,1,1),(7,2,1),(6,3,1),(6,2,2),
      (5,4,1),(5,3,2),(4,4,2),(4,3,3)]

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m -= b

def rot(m,t,n):
    return (m >> t) | ((m & ((1<<t)-1)) << (n-t))

def trans(m,n):
    return min(rot(m,t,n) for t in bits(m))

def base_freq(n,D):
    single = [sum(1<<((x-y)%n) for y in D) for x in D]
    P = [0]*1024
    for z in range(1,1024):
        b = z & -z
        m = single[b.bit_length()-1]
        P[z] = m if b==z else P[z-b]&m
    f = Counter(P[1:])
    assert all(m&1 for m in f) and sum(f.values())==1023
    return f

def live_anchors(n,f):
    live = []
    anchors = {trans(m,n) for m in f if m.bit_count()>=2}
    for A in anchors:
        k = A.bit_count()
        eligible = [(m,w) for m,w in f.items() if m.bit_count()>=k]
        if 1+k*sum(w for m,w in eligible)<1025:
            continue
        earlier,U = 0,1
        for t in bits(A):
            prev = rot(earlier,t,n)
            U += sum(w for m,w in eligible if not m&prev)
            earlier |= 1<<t
        if U>=1025:
            live.append((A,U))
    return live

LOW = [sum(1<<x for x in range(1024) if not x&(1<<i)) for i in range(10)]
ALL = (1<<1024)-1
def xor_perm(m,c):
    for j in bits(c):
        lo,b = LOW[j],1<<j
        m = ((m&lo)<<b) | ((m>>b)&lo)
    return m

def rank(cols):
    piv = [0]*10
    for c in cols:
        while c:
            j = c.bit_length()-1
            if not piv[j]:
                piv[j] = c
                break
            c ^= piv[j]
    return sum(bool(p) for p in piv)

def basis(n,D,dmask):
    rng = Random(n+dmask)
    inc = [[(x-y)%n for y in D] for x in range(n)]
    rest = sorted(set(range(n))-set(D))
    for trial in range(160):
        if trial:
            rng.shuffle(rest)
        cols,spans = [0]*n,[1]*n
        for i,x in enumerate(list(D)+rest):
            forbidden = 0
            for t in inc[x]:
                forbidden |= spans[t]
            ok = ALL ^ forbidden
            if not ok:
                break
            if i<10:
                c = 1<<i
            else:
                r = rng.randrange(1024)
                tail = ok>>r
                c = r+(tail&-tail).bit_length()-1 if tail else (ok&-ok).bit_length()-1
            assert ok>>c&1
            cols[x] = c
            for t in inc[x]:
                spans[t] |= xor_perm(spans[t],c)
        else:
            assert all(rank(cols[(x+t)%n] for x in D)==10 for t in range(n))
            return tuple(cols)
    return None

def core(n,f,live):
    # Counting each hole from every one of its placements gives its
    # multiplicity times |P|. Divide exactly, then work with true weights.
    counts = Counter()
    for m,w in f.items():
        if m.bit_count()>=2:
            for t in range(n):
                counts[rot(m,t,n)] += w
    assert all(v%m.bit_count()==0 for m,v in counts.items())
    w = {m:v//m.bit_count() for m,v in counts.items()}
    survivors = []
    for A,U in live:
        k = A.bit_count()
        pool = {m:v for m,v in w.items() if m&A and m.bit_count()>=k}
        assert sum(pool.values())==U-1
        while sum(pool.values())>=1024 and A in pool:
            nxt = {m:v for m,v in pool.items()
                   if sum(b for p,b in pool.items() if m&p)>=1024}
            if len(nxt)==len(pool):
                survivors.append((A,len(pool),sum(pool.values())))
                break
            pool = nxt
    return survivors

total, by_profile, left = Counter(), defaultdict(Counter), []
digest = sha256()
strongest = None
for n in range(10,33):
    # Keep all injective targets, including those with incidental run
    # joins or full cycles. This also covers the single outstanding
    # small-target rank-two stratum from the preceding experiments.
    cls = {}
    tags = defaultdict(set)
    ntuples = 0
    units = [u for u in range(1,n) if gcd(n,u)==1]
    for L in Ls:
        for s in range(1,n):
            if n%s or n//s<max(L):
                continue
            runs = [[sum(1<<((x+j*s)%n) for j in range(l))
                     for x in range(n)] for l in L]
            first = runs[0][0]
            for a,second in enumerate(runs[1]):
                if first&second:
                    continue
                m = first|second
                for b,third in enumerate(runs[2]):
                    if m&third or gcd(s,a,b)!=1:
                        continue
                    ntuples += 1
                    dm = trans(m|third,n)
                    if dm not in cls:
                        D = tuple(bits(dm))
                        orb = {trans(sum(1<<((u*x)%n) for x in D),n) for u in units}
                        rep = min(orb)
                        cls.update((z,rep) for z in orb)
                    tags[cls[dm]].add(L)
    row = Counter()
    for dm,profiles in sorted(tags.items()):
        D = tuple(bits(dm))
        assert len(D)==10
        f = base_freq(n,D)
        live = live_anchors(n,f)
        if not live:
            method = "anchor"
        else:
            cols = basis(n,D,dm)
            if cols is not None:
                method = "basis"
                total["verified translate ranks"] += n
                digest.update(repr((n,D,cols)).encode("ascii")+b"\n")
                ex = (max(U for _,U in live),n,D,cols)
                if strongest is None or ex>strongest:
                    strongest = ex
            else:
                remaining = core(n,f,live)
                method = "core" if not remaining else "open"
                if remaining:
                    left.append((n,D,len(remaining),remaining[:2]))
        row[method] += 1
        for L in profiles:
            by_profile[L][method] += 1
    total.update(row)
    total["injective tuples"] += ntuples
    print("order",n,"injective target tuples",ntuples,"affine classes",len(tags),
          "methods",dict(row),flush=True)

print("all upper targets, including non-maximal runs:",dict(total))
print("methods per profile (classes can occur in several profiles):",
      [(L,dict(by_profile[L])) for L in Ls])
print("verified basis digest",digest.hexdigest())
print("largest local U with explicit certificate (U,n,D,columns)",strongest)
print("remaining affine classes",len(left),left[:12])
```
