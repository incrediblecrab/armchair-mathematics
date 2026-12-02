```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
import numpy as np
import time

start = time.monotonic()
terms = [(1,0,0),(-1,0,1),(1,1,0),(-1,-1,1)]
def comps(n):
    return [(a,b,c,n-a-b-c) for a in range(n+1) for b in range(n-a+1)
            for c in range(n-a-b+1)]

# Independent indexed counts: integer polynomial packed in base 2^(1+|S|).
def indexed(q,blocks,D):
    width = 1+sum(map(len,blocks))
    mask = (1<<width)-1
    out = []
    for t in range(q):
        cur = {(s,s,0):1 for s in range(q)}
        for block in blocks:
            o = Counter({(0,0,0,0):1})
            for x,y,d in block:
                for (a,b,c,k),v in list(o.items()):
                    o[(a+x)%q,(b+y)%q,(c+d)%q,k+1] += v
            nxt = Counter()
            for (x,y,d,k),v in o.items():
                s = (-t-x)%q
                for i,h in product(range(q),repeat=2):
                    p = cur.get((i,s,h),0)
                    if p:
                        nxt[i,y,(h+d)%q] += (p*v)<<(width*k)
            cur = nxt
        out.append(sum((cur.get((s,s,t),0)>>(D*width))&mask for s in range(q)))
    return out

tern = [(x,y,0) for x,y in product(range(3),repeat=2)]
W3 = [(4,4,4,4)]*3+[(5,5,5,7)]*3+[(0,4,4,4,8)]
print("Indexed N15 by t, ternary blocks",W3,indexed(3,[[tern[i] for i in b] for b in W3],15))
def expand(b):
    return [v for v,n in zip(terms,b) for _ in range(n)]
core = [expand((3,3,0,0))]*9
print("Indexed quaternary r=9 N28 by t: length-54 core",indexed(4,core,28),
      "then seven-term defect obtained by adding each possible term:",
      [indexed(4,core[:-1]+[core[-1]+[v]],28) for v in terms],flush=True)

@lru_cache(None)
def opts(B):
    e = {(0,0,0,0)}
    for x,y,d in expand(B):
        e |= {((a+x)%4,(b+y)%4,(h+d)%4,k+1) for a,b,h,k in e}
    return sorted(e)
C = comps(7)
K = sorted(set.union(*(set(opts(b)) for b in C)))
inc = np.array([[k in opts(b) for b in C] for k in K],np.int16)
T = np.arange(4)
I = np.zeros((4,4,4,4,1),np.uint64)
for s in range(4): I[:,s,0,s] = 1

def step(old,B):
    new = np.zeros_like(old)
    cache = {}
    for x,y,d,k in opts(B):
        if (x,d) not in cache:
            cache[x,d] = np.roll(old[T,(-T-x)%4],d,axis=1)
        new[:,y] |= cache[x,d]<<k
    return new

def loops(cur,k):
    return np.stack([((cur[:,s,0,s]>>k)&1)!=0 for s in range(4)],axis=1)
def close(cur,D,L=None):
    F = np.empty((cur.shape[-1],len(K)),np.int16)
    for j,(x,y,d,k) in enumerate(K):
        s = (-T-x)%4
        can = ((cur[T,s,(T-d)%4,y]>>(D-k))&1)!=0
        if L is not None: can &= L[:,y] | L[T,s]
        F[:,j] = can.any(axis=0)
    return (F@inc)!=0
def weak1(cur):
    L = loops(cur,24)
    empty = (((cur[T,(-T)%4,T,0]>>28)&1)!=0) & (L[:,0] | L[T,(-T)%4])
    ix = np.flatnonzero(~empty.any(axis=0))
    if not len(ix): return ix,np.zeros((0,len(C)),bool)
    missing = ~close(cur.take(ix,axis=-1),28,L.take(ix,axis=-1))
    w = np.flatnonzero(missing.any(axis=1))
    return ix[w],missing[w]
def advance(cur,words):
    for j in range(8):
        new = np.empty_like(cur)
        groups = {}
        for i,w in enumerate(words):
            groups.setdefault(w[j],[]).append(i)
        for B,ix in groups.items():
            new[...,ix] = step(cur.take(ix,axis=-1),B)
        cur = new
    return cur

def finish_two_alphabets(Q,h):
    n = len(Q)
    tail = [tuple(Q[(i//n**j)%n] for j in range(h)) for i in range(n**h)]
    weak = {}
    for pre in product(Q,repeat=8-h):
        cur = I
        for b in pre: cur = step(cur,b)
        for _ in range(h): cur = np.concatenate([step(cur,b) for b in Q],axis=-1)
        ix,miss = weak1(cur)
        for i,a in zip(ix,miss): weak[pre+tail[i]] = a
    words = list(weak)
    rest = {}
    for lo in range(0,len(words),96):
        ws = words[lo:lo+96]
        one = advance(np.repeat(I,len(ws),axis=-1),ws)
        two = advance(one,ws)
        L1,L2 = loops(one,24),loops(two,48)
        active = np.array([weak[w] for w in ws])
        active &= ~close(two,52,L1)
        active &= ~(close(one,28,L2)&close(two,52,L2))
        for w,a in zip(ws,active):
            if a.any(): rest[w] = a
    # Degree 192 in eight motifs. Use Python integers, not uint64, from here.
    ws = list(rest)
    misses = ordinary_zeros = 0
    worst = Counter()
    for lo in range(0,len(ws),32):
        ww = ws[lo:lo+32]
        cur = np.repeat(I.astype(object),len(ww),axis=-1)
        powers = []
        for j in range(8):
            cur = advance(cur,ww)
            powers.append(cur)
        L8 = loops(cur,192)
        active = np.array([rest[w] for w in ww])
        failed = np.zeros_like(active)
        for m,p in enumerate(powers,1):
            fail = active & ~close(p,24*m+4,L8)
            failed |= fail
            worst[m] += int(fail.sum())
            if fail.any():
                z = fail & ~close(p,24*m+4)
                ordinary_zeros += int(z.sum())
                if z.any():
                    i,j = np.argwhere(z)[0]
                    print("ZERO m,word,defect",m,ww[i],C[j],flush=True)
                    return
        misses += int(failed.sum())
    print("Alphabet",Q,"cases",n**8*120,"residual before 8-period test",
          sum(int(a.sum()) for a in rest.values()),"on",len(rest),"motifs;",
          "ordinary zeros m=1..8",ordinary_zeros,
          "cases still without all-m certificate",misses,
          "uncertified per residue",dict(worst),flush=True)

finish_two_alphabets([(a,a,3-a,3-a) for a in range(4)],5)
finish_two_alphabets([tuple(3*int(i in ij) for i in range(4))
                      for ij in combinations(range(4),2)],4)

# Broader total-48 motif, with two exceptional sites of ANY lengths summing
# to 12, any multiplicities (including zeros), and six ordinary e, u-e sites.
# In transfer notation E has only column 0, so E^g = E_00^(g-1) E for g>0.
# Hence the motif matrix depends on gaps only through their nonemptiness:
# the surplus E_00 factors are scalars in the same commutative polynomial ring.
E = (3,3,0,0)
def repeat(cur,b,g):
    for _ in range(g): cur = step(cur,b)
    return cur
def broad(gaps):
    ga,gb,gc = gaps
    seed = repeat(I,E,ga)
    zeros = no_loop = checked = 0
    weakwords = {}
    def check(buf,words):
        nonlocal zeros,no_loop,checked
        p = repeat(np.concatenate(buf,axis=-1),E,gc)
        ix,miss = weak1(p)
        if len(ix):
            z = miss & ~close(p.take(ix,axis=-1),28)
            zeros += int(z.sum())
            if z.any():
                i,j = np.argwhere(z)[0]
                print("ZERO m=1",gaps,words[ix[i]],C[j],flush=True)
            for i,a in zip(ix,miss): weakwords[words[i]] = a
        no_loop += int(miss.sum())
        checked += len(words)*len(C)
    for n in range(13):
        aa = comps(n)
        x = repeat(np.concatenate([step(seed,a) for a in aa],axis=-1),E,gb)
        buf,words = [],[]
        for b in comps(12-n):
            buf.append(step(x,b))
            words.extend((a,b) for a in aa)
            if len(words)>=512:
                check(buf,words)
                buf,words = [],[]
        if buf: check(buf,words)
    print("arbitrary exceptional pair, gaps",gaps,"m=1 cases,zeros,no immediate all-m loop",
          checked,zeros,no_loop,"weak motifs",len(weakwords),
          "elapsed",round(time.monotonic()-start,1),flush=True)
    return weakwords

pending = []
for support in product(range(2),repeat=3):
    if not any(support): continue
    g = list(support)
    g[g.index(1)] += 6-sum(g)
    ws = broad(tuple(g))
    pending.append((g,ws))
    if time.monotonic()-start>215: break

# Strengthen the exceptional-pair results for the weak cases, if any.
for g,wr in pending:
    if time.monotonic()-start>238: break
    ga,gb,gc = g
    pairs = list(wr)
    resolved = zz = processed = 0
    for lo in range(0,len(pairs),96):
        pp = pairs[lo:lo+96]
        words = [(E,)*ga+(a,)+(E,)*gb+(b,)+(E,)*gc for a,b in pp]
        one = advance(np.repeat(I,len(words),axis=-1),words)
        two = advance(one,words)
        active = np.array([wr[p] for p in pp])
        z = active & ~close(two,52)
        zz += int(z.sum())
        if z.any():
            i,j = np.argwhere(z)[0]
            print("ZERO m=2",words[i],C[j],flush=True)
            break
        L1,L2 = loops(one,24),loops(two,48)
        more = close(two,52,L1) | (close(one,28,L2)&close(two,52,L2))
        resolved += int((active&more).sum())
        processed += int(active.sum())
        if time.monotonic()-start>250: break
    print("gaps",g,"weak processed, m=2 zeros, newly certified all m:",
          processed,zz,resolved,flush=True)
```
