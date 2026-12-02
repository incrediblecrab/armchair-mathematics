```python
from pathlib import Path
import pickle
from collections import Counter

work, = [p.parent for p in Path(".").glob("kempe8-*/cores.pkl")]
src = r'''
import itertools as it
import numpy as np
from functools import lru_cache

def neighbors(e):
    a = [0]*8
    for x,y in e:
        a[x] |= 1<<y
        a[y] |= 1<<x
    return tuple(a)

def mask(xs):
    return sum(1<<x for x in set(xs))

@lru_cache(1024)
def patches(w,k):
    found = set()
    L = len(w)
    for i in range(L):
        b = w[i:]+w[:i]+(w[i],)
        for r in range(min(7,L-1)+1):
            m = L-r
            if len(set(b[m:])) != r+1:
                continue
            for cuts in it.combinations_with_replacement(range(m+1),k-1):
                ends = (0,)+cuts+(m,)
                runs = tuple(b[x:y+1] for x,y in zip(ends,ends[1:]))
                if all(len(set(run)) == len(run) for run in runs):
                    found.add(tuple(mask(run) for run in runs))
    return sorted(found)

def incid(p):
    return tuple(sum((s>>i&1)<<j for j,s in enumerate(p)) for i in range(8))

def eligible(a,t):
    return all(x.bit_count()+y.bit_count()>=3 for x,y in zip(a,t))

def words(k,maxcolors):
    def rec(w,h):
        if len(w)==k:
            yield w
        else:
            for c in range(min(h+2,maxcolors)):
                yield from rec(w+(c,),max(h,c))
    yield from rec((),-1)

def canon(w):
    d = {}
    return tuple(d.setdefault(c,len(d)) for c in w)

ids = np.arange(4**8,dtype=np.uint32)
bits = [(1<<((ids>>(2*i))&3)).astype(np.uint8) for i in range(8)]
pop = np.array([x.bit_count() for x in range(16)],dtype=np.uint8)
@lru_cache(None)
def internal(s):
    if not s:
        return np.zeros(4**8,dtype=np.uint8)
    bit = s & -s
    return internal(s-bit) | bits[bit.bit_length()-1]
@lru_cache(None)
def demand(s,ext,target):
    good = pop[internal(s)|ext] >= target
    return int.from_bytes(np.packbits(good,bitorder="little").tobytes(),"little")

@lru_cache(None)
def lookup(k):
    W = tuple(words(k,4))
    return W, tuple(tuple(mask(c for j,c in enumerate(w) if y>>j&1)
                          for y in range(1<<k)) for w in W)

def badset(a,t,k):
    W,E = lookup(k)
    # Zero- and one-internal-neighbor tests eliminate many rows immediately.
    order = sorted(range(8),key=lambda i:(a[i].bit_count()+t[i].bit_count(),a[i].bit_count()))
    tests = [(a[i],t[i],min(3,a[i].bit_count()+t[i].bit_count())) for i in order]
    bad = 0
    for j,em in enumerate(E):
        ok = -1
        for s,y,h in tests:
            ok &= demand(s,em[y],h)
            if not ok:
                bad |= 1<<j
                break
    return bad

@lru_cache(None)
def kempe(k):
    W,_ = lookup(k)
    idx = {w:i for i,w in enumerate(W)}
    quads = tuple(it.combinations(range(k),4))
    parts = [p for p in words(k,k) if not any(
        p[a]==p[c] and p[b]==p[d] and p[a]!=p[b] for a,b,c,d in quads)]
    table = []
    for w in W:
        T = []
        for delta in (1,2,3):
            typ = [min(c,c^delta) for c in w]
            orbits = set()
            for p in parts:
                n = max(p)+1
                if len(set(zip(typ,p)))!=n:
                    continue
                orb = mask(idx[canon(tuple(c^(delta if subset>>b&1 else 0)
                              for c,b in zip(w,p)))] for subset in range(1<<n))
                orbits.add(orb)
            small = []
            for orb in sorted(orbits,key=int.bit_count):
                if not any(z&orb==z for z in small):
                    small.append(orb)
            T.append(tuple(small))
        table.append(T)
    return table

@lru_cache(None)
def peel(k,bad):
    T = kempe(k)
    cur = bad
    rounds = 0
    while True:
        nxt = cur
        for j,splits in enumerate(T):
            if cur>>j&1 and any(not any(z&cur==z for z in options) for options in splits):
                nxt ^= 1<<j
        if nxt==cur:
            return cur,rounds
        cur = nxt
        rounds += 1

@lru_cache(None)
def cyclic(k):
    W,_ = lookup(k)
    return mask(i for i,w in enumerate(W) if k==1 or all(w[j-1]!=w[j] for j in range(k)))

def labels(k,S):
    return [''.join(map(str,w)) for j,w in enumerate(lookup(k)[0]) if S>>j&1]
'''
with (work/"search.py").open("x") as f:
    f.write(src)
exec(compile(src,"search.py","exec"))
with (work/"cores.pkl").open("rb") as f:
    cores = pickle.load(f)

for k in (2,3,4):
    totals = Counter()
    freq = Counter()
    examples = {}
    distinct = set()
    for ci,(w,e) in enumerate(cores):
        a = neighbors(e)
        for p in patches(w,k):
            t = incid(p)
            if not eligible(a,t):
                continue
            distinct.add(ci)
            totals["eligible"] += 1
            if k==4:
                continue
            b = badset(a,t,k)
            h,n = peel(k,b)
            g,m = peel(k,b&cyclic(k))
            totals["nonempty bad"] += bool(b)
            totals["nonempty ordinary fixed point"] += bool(h)
            totals["nonempty fixed point after making disk boundary proper"] += bool(g)
            freq[b,h,g] += 1
            if g:
                examples.setdefault(g,(ci,w,e,p))
    print("k",k,"plane core records represented",len(distinct),dict(totals))
    if k<4:
        print("bad, fixed, boundary-proper fixed, frequency")
        for (b,h,g),count in sorted(freq.items()):
            print(labels(k,b),labels(k,h),labels(k,g),count)
        for g,ex in examples.items():
            print("surviving example",labels(k,g),ex)
    patches.cache_clear()
```
