```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from fractions import Fraction
from time import monotonic
import numpy as np
import sympy as sp

start = monotonic()
s = 7
offsets = sorted(set(range(1,97)) | {2**j+t for j in range(7,14) for t in (-1,0,1)})

def spaces(rank):
    for piv in combinations(range(s),rank):
        free = [j for j in range(s) if j not in piv]
        choices = []
        for p in piv:
            row = [1 << p]
            for j in free:
                if j < p:
                    row += [h | (1 << j) for h in row]
            choices.append(row)
        for basis in product(*choices):
            yield basis, free

def span(rows):
    v = [0]
    for h in rows:
        v += [b ^ h for b in v]
    return v

basic = defaultdict(list)
flat = defaultdict(lambda: defaultdict(set))
tot = Counter()
for (h,k), _ in spaces(2):
    K = tuple(i for i in range(128) if not ((h&i).bit_count()%2 or (k&i).bit_count()%2))
    basic[K[-1]].append(("binary",K))
    tot["binary"] += 1
    if max(h.bit_count(),k.bit_count(),(h^k).bit_count()) <= s-4:
        S = tuple(sorted(sum((2**(j+1)-1) for j in range(s) if i>>j&1) for i in K))
        basic[S[-1]].append(("weighted",S))
        tot["weighted"] += 1
for basis, free in spaces(3):
    V = span(basis)
    for t in span([1 << j for j in free]):
        A = [v ^ t for v in V]
        apex = max(A)
        S = tuple(sorted(apex-v for v in A))
        flat[S[-1],(-apex-1)%64][S].add(apex)
        tot["flat"] += 1
print("7-bit templates before translation deduplication:",dict(tot),flush=True)

@lru_cache(None)
def prefix(S):
    arr = tuple(1-2*(i%2) for i in S)
    acc = 0
    low = 0
    for z in arr:
        acc += z
        low = min(low,acc)
    return min(arr)>0, low>=0

@lru_cache(None)
def idx(S):
    return np.array(S,dtype=np.intp)

def prime_after(last,W,a,e):
    p = int(sp.nextprime(last))
    while not 0 < (2*a+e+1)%p < p-2*W:
        p = int(sp.nextprime(p))
    return p

def make_tables(W,a,e,p):
    # Enumerate x=-a-e-1-h for h=0,...,p-1. Strip the unique zero
    # denominator factor modulo p rather than dividing by zero.
    h = np.arange(p,dtype=np.int64)
    inv = np.array([1]+[pow(i,-1,p) for i in range(1,p)],dtype=np.int64)
    r = np.ones(p,dtype=np.int64)
    T = np.empty((W+1,p),dtype=np.int64)
    for i in range(W+1):
        z = (2*a+2*i+e)**e * (1-2*(i%2))
        T[i] = r*(z%p)%p
        if i<W:
            r = r*((-2*a-e-1-h-i)%p)*inv[(i-h)%p]%p
    i = np.arange(W+1,dtype=np.int64)
    U = T*((2*a+2*i+e)**2%p)[:,None]%p
    mask = i[:,None]>h
    return T,U,T*mask,U*mask

def specialize(tables,w):
    T,U,T0,U0 = tables
    # If h<w, only i>h has no zero factor in the suffix of B_i.
    # Otherwise all i contribute. Remaining scaling is nonzero and common.
    return (np.concatenate((T0[:w+1,:w],T[:w+1,w:]),axis=1),
            np.concatenate((U0[:w+1,:w],U[:w+1,w:]),axis=1))

def survives(S,T,U,p):
    ii = idx(S)
    roots = np.flatnonzero(T[ii].sum(axis=0)%p==0)
    return roots.size and np.any(U[np.ix_(ii,roots)].sum(axis=0)%p==0)

# Check the sieve tables at every residue against the literal B_i products.
from math import prod
for e in (0,1):
    a,p = 17,101
    tabs = make_tables(12,a,e,p)
    for w in (3,7,12):
        T,U = specialize(tabs,w)
        for h in range(p):
            x = -a-e-1-h
            scale = prod((j-h)%p or 1 for j in range(w))%p
            for i in range(w+1):
                b = prod(x-a-j for j in range(i))*prod(x+a+e+1+j for j in range(i,w))
                z = (1-2*(i%2))*(2*a+2*i+e)**e*b
                assert (scale*int(T[i,h])-z)%p==0
                assert (scale*int(U[i,h])-z*(2*a+2*i+e)**2)%p==0

x = sp.Symbol("x")
def gcd_roots(S,a,e):
    X = sp.Poly(x,x,domain=sp.ZZ)
    D = X**0
    w = S[-1]
    z = 2*a+2*w+e
    P = D.mul_ground((-1)**w*z**e)
    Q = P.mul_ground(z*z)
    I = set(S)
    for i in reversed(range(w)):
        D *= X+(a+e+1+i)
        P *= X-(a+i)
        Q *= X-(a+i)
        if i in I:
            z = 2*a+2*i+e
            v = D.mul_ground((-1)**i*z**e)
            P += v
            Q += v.mul_ground(z*z)
    G = P.gcd(Q)
    assert not G.is_zero
    return G.degree(), [int(r) for r in G.ground_roots() if r.is_Integer]

def certificate(m,e,a,S):
    n = 2*m+e
    L = [m-a-i for i in S]
    supp = sorted(L+[n-k for k in L])
    assert len(set(supp))==len(supp)
    # Paper's uncentered moments divided by C(n,m-a), including both halves.
    R = Fraction(1)
    terms = []
    for i in range(S[-1]+1):
        k = m-a-i
        if i in S:
            terms.extend([(k,(-1)**k*R),(n-k,(-1)**(n-k)*R)])
        if i<S[-1]:
            R *= Fraction(k,n-k+1)
    for j in range(len(terms)):
        z = sum(v*k**j for k,v in terms)
        if z:
            assert j>=4
            return n,supp,j,str(z)
    raise AssertionError("nonzero finite signed measure with all moments zero")

stats = defaultdict(Counter)
exceptions = []
lastband = 0
hits = 0
cutoff = False
for W in (31,63,95,127,191,247):
    for a in offsets:
        for e in (0,1):
            if monotonic()-start>245:
                print("cutoff before band/offset/parity",lastband+1,W,a,e,flush=True)
                cutoff=True
                break
            work = defaultdict(list)
            for w in range(lastband+1,W+1):
                entries = [(tag,S,None) for tag,S in basic.get(w,()) if not e or tag=="binary"]
                if not e:
                    entries.extend(("flat",S,apices) for S,apices in flat.get((w,a%64),{}).items())
                for tag,S,apices in entries:
                    stats[tag]["cases"] += 1
                    same,pos = prefix(S)
                    if same or (not e and pos):
                        stats[tag]["strict_sign"] += 1
                    else:
                        work[w].append((tag,S,apices))
            p = 2*W+211
            for stage in range(1,6):
                if not work:
                    break
                p = prime_after(p,W,a,e)
                tables = make_tables(W,a,e,p)
                keep = defaultdict(list)
                for w,entries in work.items():
                    T,U = specialize(tables,w)
                    for tag,S,apices in entries:
                        if survives(S,T,U,p):
                            keep[w].append((tag,S,apices))
                        else:
                            stats[tag]["mod"+str(stage)] += 1
                work = keep
            for entries in work.values():
                for tag,S,apices in entries:
                    exceptions.append((tag,S,a,e,apices))
        if cutoff:
            break
    if cutoff:
        break
    print("finished support widths through",W,"elapsed seconds",round(monotonic()-start,1),flush=True)
    lastband = W

print("five-prime survivors",len(exceptions),flush=True)
for tag,S,a,e,apices in exceptions:
    degree,roots = gcd_roots(S,a,e)
    stats[tag]["Q_gcd"] += 1
    stats[tag]["nonunit_Q_gcd"] += int(degree>0)
    for m in roots:
        if m<a+S[-1] or 2*m+e<=8192:
            continue
        if apices is not None and not any(m>=a+t and (m-a-t)%128==0 for t in apices):
            continue
        hits += 1
        print("CERTIFIED:",tag,S,a,e,m,certificate(m,e,a,S),flush=True)
for tag,c in sorted(stats.items()):
    assert c["cases"] == c["strict_sign"]+sum(c["mod"+str(i)] for i in range(1,6))+c["Q_gcd"]
    print(tag,dict(c))
print("total distinct within-branch fixed (S,a,e) cases",sum(c["cases"] for c in stats.values()),
      "admissible integer roots",hits)
```
