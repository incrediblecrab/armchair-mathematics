```python
from itertools import product, combinations, combinations_with_replacement
from functools import lru_cache
from collections import Counter

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def templates(d):
    r = 10-d
    for inner in range(1 + (r == 2)):
        for ns in product(range(d+1), repeat=(1 << r)):
            types = [t for t, n in enumerate(ns) for _ in range(n)]
            w = r + len(types)
            if w-r < 4:
                continue
            H = [0]*w
            if inner:
                H[0], H[1] = 2, 1
            for j, t in enumerate(types, r):
                H[j] = t
                for i in bits(t):
                    H[i] |= 1 << j
            if max(v.bit_count() for v in H) > d:
                continue
            h = sum(v.bit_count() for v in H)//2
            # q<=r*d and 2*b>=q, so D<=binom(d+1,2)+r*d/2+h.
            if d*(d+1)//2 + r*d//2 + h < 46:
                continue
            edges = [(i,j) for i in range(w) for j in bits(H[i]) if j>i]
            covers = []
            enc = []
            for C in combinations(range(w),r):
                mask = sum(1 << i for i in C)
                if any(not (mask & ((1<<i)|(1<<j))) for i,j in edges):
                    continue
                covers.append(mask)
                # Select a reference cover for which every row has at most
                # one neighbor outside it. All covers still authorize rows.
                if r == 2 and not (H[C[0]] & (1 << C[1])):
                    if (H[C[0]] | H[C[1]]).bit_count() <= 2:
                        continue
                for p in (C,C[::-1]) if r==2 else (C,):
                    cnt = [0]*(1<<r)
                    for j in range(w):
                        if not mask>>j & 1:
                            cnt[sum(((H[j]>>i)&1)<<k for k,i in enumerate(p))] += 1
                    edge = int(r==2 and bool(H[p[0]] & (1<<p[1])))
                    enc.append((edge,tuple(cnt)))
            # Such a reference cover always exists: if tau=1 take the
            # star center and a leaf (h>=2 for d=8). If tau=2, no W-isolate
            # can receive a row edge, hence there are no W-isolates. Two
            # disjoint 2-covers would confine all nonisolates to 4 vertices,
            # whereas |W|>=6. For d=9 the row size itself is at most one.
            if enc and (inner,ns)==min(enc):
                yield tuple(H), tuple(covers), h

def groups(d,H,covers):
    r = 10-d
    w = len(H)
    out = []
    for j in range(r,w):
        opts = tuple(t for t in range(1<<r)
                     if any(((1<<j)|t) & ~C == 0 for C in covers))
        out.append((j,H[j],opts, int(not H[j]), min(d,d-H[j].bit_count())))
    opts = tuple(t for t in range(1<<r) if any(t & ~C == 0 for C in covers))
    out.append((-1,-1,opts,0,d))
    return out

@lru_cache(None)
def signatures(opts,lo,hi,r):
    return tuple((pat, len(pat), tuple(sum(t>>i & 1 for t in pat) for i in range(r)))
                 for k in range(lo,hi+1)
                 for pat in combinations_with_replacement(opts,k))

def profile_count(d,H,covers,h):
    r = 10-d
    g = groups(d,H,covers)
    cap = tuple(d-H[i].bit_count() for i in range(r))
    @lru_cache(None)
    def rec(j, left, cap, outside, previous):
        if j==len(g):
            if left or any(cap[i]==d for i in range(r)):
                return 0
            q = outside + sum(d-H[i].bit_count()-cap[i] for i in range(r))
            return int(d*(d+1)//2 + q//2 + h >= 46)
        v,typ,opts,lo,hi = g[j]
        if v<0:
            lo=left
        if not opts and lo:
            return 0
        total=0
        same = j+1<len(g) and g[j+1][1]==typ
        for pat,k,used in signatures(opts,lo,min(hi,left),r):
            if pat<previous or any(a>b for a,b in zip(used,cap)):
                continue
            total+=rec(j+1,left-k,tuple(b-a for a,b in zip(used,cap)),
                       outside+(k if v>=0 else 0),pat if same else ())
        return total
    result=rec(0,d,cap,0,())
    rec.cache_clear()
    return result

for d in (9,8):
    counts=Counter()
    for H,covers,h in templates(d):
        c=profile_count(d,H,covers,h)
        if c:
            counts[h,"templates"]+=1
            counts[h,"profiles"]+=c
    print("degree",d,"(W edges, W templates, rooted fringe profiles):",
          [(h,counts[h,"templates"],counts[h,"profiles"])
           for h in sorted({h for h,_ in counts})],flush=True)
```
