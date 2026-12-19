```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter

def bits(m):
    while m:
        t = m & -m
        yield t.bit_length()-1
        m ^= t

def add(G,m):
    b = 1 << len(G)
    return tuple(s | (b if m >> i & 1 else 0) for i,s in enumerate(G)) + (m,)

def hasP6(G):
    full = (1 << len(G))-1
    def path(v,allowed,left):
        z = G[v] & allowed
        if left == 1:
            return bool(z)
        nxt = allowed & ~G[v]
        return any(path(w,nxt,left-1) for w in bits(z))
    return any(path(v,full ^ (1<<v),5) for v in range(len(G)))

def anchored(G,A,B):
    N = [m | (1 << i) for i,m in enumerate(G)]
    Q = ((1<<len(G))-1) ^ sum(1<<v for v in A+B)
    targets = {Q & ~(N[a]|N[b]) for a in A for b in B}
    @lru_cache(None)
    def reach(m):
        u = 0
        for v in bits(m):
            u |= N[v]
        return u
    S = [Q & ~m for m in N]
    hist = []
    while True:
        hist.append(sum(m.bit_count() for m in S))
        ok = []
        for sy in S:
            u = Q
            for t in targets:
                u &= reach(t & sy)
            ok.append(u)
        T = []
        for x,s in enumerate(S):
            for y in bits(N[x]):
                s &= ok[y]
            T.append(s)
        if T == S:
            return hist, any(s & t for s in S for t in targets)
        S = T

def permute(m,p):
    return sum(1<<p[i] for i in bits(m))

def run(h):
    full = (1<<h)-1
    hole = tuple((1<<((i+1)%h)) | (1<<((i-1)%h)) for i in range(h))
    # Opposite anchors h,h+1 miss the hole. Every extra anchor gets
    # a private hole vertex. Edges within each side are unconstrained.
    base = add(add(hole,0),1<<h)
    valid = {}
    for m in range(1,full+1):
        choices = [e for e in (0,1)
                   if not hasP6(add(base,m | (1<<(h+1)) | (e<<h)))]
        if choices:
            valid[m] = choices
    masks = sorted(valid)
    group = [tuple((i+d*j)%h for j in range(h)) for i in range(h) for d in (1,-1)]
    maps = [[permute(m,p) for m in range(full+1)] for p in group]
    counts = Counter()
    histogram = Counter()
    examples = {}
    def complete(ms):
        images = [tuple(sorted(t[m] for m in ms)) for t in maps]
        if ms != min(images):
            return
        counts['incidence families modulo dihedral'] += 1
        stab = [t for t,image in zip(maps,images) if image == ms]
        for tail in product(range(2),repeat=len(ms)-1):
            sides = (0,)+tail
            lookup = dict(zip(ms,sides))
            perms = []
            for t in stab:
                dest = [ms.index(t[m]) for m in ms]
                colors = [None]*len(ms)
                for j,k in enumerate(dest):
                    colors[k] = sides[j]
                flip = colors[0]
                if tuple(s ^ flip for s in colors) < sides:
                    break
                if tuple(s ^ flip for s in colors) == sides:
                    perms.append((dest,flip))
            else:
                counts['colored incidence families'] += 1
                seen = set()
                def build(j,G):
                    if j == len(ms):
                        # Key only needs the core edges: incidence and
                        # distinguished opposite anchors are already fixed.
                        core = tuple(m >> h for m in G[h:])
                        images = []
                        for dest,flip in perms:
                            p = [flip,1^flip]+[2+k for k in dest]
                            image = [0]*len(core)
                            for i,m in enumerate(core):
                                image[p[i]] = permute(m,p)
                            images.append(tuple(image))
                        key = min(images)
                        if key in seen:
                            return
                        seen.add(key)
                        A = (h,)+tuple(h+2+k for k,s in enumerate(sides) if s==0)
                        B = (h+1,)+tuple(h+2+k for k,s in enumerate(sides) if s==1)
                        hist,ev = anchored(G,A,B)
                        counts['P6-free core orbits'] += 1
                        counts['orbits with surviving placement'] += int(ev)
                        histogram[len(ms),len(hist)-1,ev] += 1
                        exkey = (len(hist)-1,ev)
                        examples.setdefault(exkey,(ms,sides,core,hist))
                        return
                    s = sides[j]
                    forced = ms[j] | (1<<(h+1-s))
                    free = []
                    for k in range(j):
                        if sides[k] == s:
                            free.append(h+2+k)
                        else:
                            forced |= 1<<(h+2+k)
                    for e in valid[ms[j]]:
                        for f in range(1<<len(free)):
                            m = forced | (e<<(h+s)) | sum(1<<free[i] for i in bits(f))
                            H = add(G,m)
                            if not hasP6(H):
                                build(j+1,H)
                build(0,base)
    def covers(j,ms,covered,priv):
        if covered == full:
            complete(ms)
            return
        for k in range(j,len(masks)):
            m = masks[k]
            new = m & ~covered
            if new and all(p & ~m for p in priv):
                covers(k+1,ms+(m,),covered|m,[p & ~m for p in priv]+[new])
    covers(0,(),0,[])
    print('hole',h,'individually possible nonzero masks',len(valid),
          'counts',dict(counts),flush=True)
    print('by (#extra anchors,strict rounds,has survivor)',sorted(histogram.items()),
          'example per round count:',examples,flush=True)

for h in (4,5,6):
    run(h)
```
