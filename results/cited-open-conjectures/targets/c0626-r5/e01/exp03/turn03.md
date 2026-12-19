```python
from math import comb
from random import Random

def parity_slice(core, h, q):
    # E consists of even-cardinality selections with XOR zero.
    piv, E = {}, []
    for i, (b, u) in enumerate(core):
        c, v = (1 << h) | b, 1 << i
        while c:
            j = c.bit_length() - 1
            if j not in piv:
                piv[j] = c, v
                break
            a, w = piv[j]
            c, v = c ^ a, v ^ w
        if not c:
            E.append(v)
    def dot(v, w):
        return (v & w).bit_count() & 1
    V = []
    while True:
        pair = next(((i,j) for i in range(len(E)) for j in range(i)
                     if dot(E[i], E[j])), None)
        if pair is None:
            break
        i,j = pair
        a,b = E[i],E[j]
        V.extend([a,b])
        E = [w ^ (a if dot(w,b) else 0) ^ (b if dot(w,a) else 0)
             for k,w in enumerate(E) if k not in pair]
    rank = len(V)
    d = 2*q-2
    assert rank >= d
    V = V[:d]
    assert all(dot(a,b) == (j == (i ^ 1))
               for i,a in enumerate(V) for j,b in enumerate(V))
    # Enumerate this nondegenerate slice exactly. The predicted count is odd:
    # on E the target indicator is binom(sum(u_i x_i)+q-2, d) modulo 2.
    byte = []
    for start in range(0,len(core),8):
        us = [u for _,u in core[start:start+8]]
        byte.append([sum(u for j,u in enumerate(us) if m >> j & 1)
                     for m in range(256)])
    s = hits = 0
    for z in range(1,1 << d):
        s ^= V[(z & -z).bit_length()-1]
        w = sum(tab[(s >> (8*j)) & 255] for j,tab in enumerate(byte))
        hits += (w % (2*q) == q)
    assert hits % 2 == 1
    return rank, hits

def profile(core, h, q):
    # Count indexed core subsequences by length, XOR, and actual height.
    levels = [{(0,0):1}]
    for b,u in core:
        w = ((1-u)//2) % q
        levels.append({})
        for m in range(len(levels)-1,0,-1):
            A = levels[m]
            for (x,y),c in levels[m-1].items():
                key = (x^b,(y+w)%q)
                A[key] = A.get(key,0) + c
    return levels

def N(levels, h, q, k, extra=None):
    t = k*q
    r = t-h-q
    ans = 0
    choices = [(0,0,0)]
    if extra is not None:
        b,u = extra
        choices.append((1,b,(1-u)//2))
    for m,A in enumerate(levels):
        for used,b,w in choices:
            rem = t-m-used
            if rem % 2 == 0 and 0 <= rem//2 <= r:
                j = rem//2
                ans += comb(r,j)*A.get((b,(-j-w)%q),0)
    return ans

for q,h,k in [(4,2,3),(8,3,3)]:
    seed = [(1<<i,u) for i in range(h) for u in (1,2*q-1)]
    seed += [(0,u) for u in (1,2*q-1) for _ in range(q-1)]
    dp = profile(seed,h,q)
    base = N(dp,h,q,k)
    assert base == 0
    vals, ranks, hits = [], [], []
    for b in range(1<<h):
        for u in range(1,2*q,2):
            ext = (b,u)
            rank,c = parity_slice(seed+[ext],h,q)
            ranks.append(rank)
            hits.append(c)
            vals.append(N(dp,h,q,k,ext))
    assert min(vals) > 0
    print((q,h,k),"seed N_t",base,"extensions",len(vals),
          "full N_t range",(min(vals),max(vals)),
          "dot ranks",sorted(set(ranks)),"slice counts",sorted(set(hits)))

rng = Random(2607)
for q,h,k in [(4,9,7),(8,9,5)]:
    ranks, hits, vals = [], [], []
    for _ in range(12):
        core = [(rng.randrange(1<<h),2*rng.randrange(q)+1)
                for _ in range(2*(h+q)-1)]
        rank,c = parity_slice(core,h,q)
        ranks.append(rank)
        hits.append(c)
        vals.append(N(profile(core,h,q),h,q,k))
    assert min(vals) > 0
    print((q,h,k),"dense cores",len(vals),"full N_t range",(min(vals),max(vals)),
          "dot rank range",(min(ranks),max(ranks)),
          "odd slice count range",(min(hits),max(hits)),flush=True)
```
