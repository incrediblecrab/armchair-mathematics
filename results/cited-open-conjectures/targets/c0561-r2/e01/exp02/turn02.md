```python
from math import comb
from time import monotonic
from itertools import product

def core(c):
    if c == 6:
        perms = [tuple((a+s*i) % 6 for i in range(6))
                 for a in range(6) for s in (-1, 1)]
    else:
        perms = []
        for x,y,z in product(range(1,8), repeat=3):
            if x == y or z in (x,y,x^y):
                continue
            perms.append(tuple(((x if i&1 else 0) ^ (y if i&2 else 0) ^
                                (z if i&4 else 0))-1 for i in range(1,8)))
    def image(B,p):
        return sum(1 << p[i] for i in range(c) if B >> i & 1)
    unseen = set(range(1 << c))
    O = []
    while unseen:
        b = min(unseen)
        o = sorted({image(b,p) for p in perms})
        O.append(o)
        unseen.difference_update(o)
    reps = [o[0] for o in O]
    patterns = [[{b&I for b in o} for o in O] for I in reps]
    dims = [max(I.bit_count() for I,pats in zip(reps,patterns)
                if len(pats[i]) == 1 << I.bit_count()) for i in range(len(O))]
    le = [[any((b & reps[j]) == b for b in o) for j in range(len(O))] for o in O]
    return O,reps,patterns,dims,le

def solve(c,n,d,seconds):
    O,reps,pats,dims,le = cores[c]
    L,m,k0 = len(O),n-c,d+1
    bound = comb(n,d)
    # Each option alone is a Cartesian product; VC dimensions add.
    opts = [[r for r in range(m+1) if dims[i]+min(r,m-r)<=d] for i in range(L)]
    for i in range(L):
        opts[i].sort(key=lambda r:(-comb(m,r),r))
    vert = [(i,r) for i in range(L) for r in opts[i]]
    idx = {v:t for t,v in enumerate(vert)}
    # Within each I, keep only the inclusion-minimal neighborhoods of
    # (core trace, number of tail ones): some neighborhood must be avoided.
    cover = [0]*len(vert)
    guards = fill = off = 0
    for I,ipats in zip(reps,pats):
        k = k0-I.bit_count()
        if not 0<=k<=m:
            continue
        masks = set()
        p = I
        while True:
            os = [i for i in range(L) if p in ipats[i]]
            for j in range(k+1):
                masks.add(sum(1<<idx[i,r] for i in os for r in opts[i]
                              if j<=r<=j+m-k))
            if p==0:
                break
            p = (p-1)&I
        if 0 in masks:
            continue
        minimal = []
        for h in sorted(masks,key=int.bit_count):
            if not any((g&h)==g for g in minimal):
                minimal.append(h)
        for h in minimal:
            for t in range(len(vert)):
                if h>>t & 1:
                    cover[t] |= 1<<off
            fill |= 1<<off
            off += 1
        guards |= 1<<off
        off += 1
    def admissible(missing):
        return ((missing+fill)&guards)==guards

    weights = [[len(o)*comb(m,r) for r in opts[i]] for i,o in enumerate(O)]
    compat = []
    for t,(i,r) in enumerate(vert):
        masks = []
        for j in range(L):
            v = 0
            if j != i:
                for a,s in enumerate(opts[j]):
                    if le[i][j] and r<=s or le[j][i] and s<=r:
                        continue
                    if admissible(fill & ~(cover[t] | cover[idx[j,s]])):
                        v |= 1<<a
            masks.append(v)
        compat.append(masks)
    nodes = leaves = 0
    start = monotonic()
    trail = []
    class Hit(Exception): pass
    class Budget(Exception): pass
    def dfs(dom,missing,M):
        nonlocal nodes,leaves
        nodes += 1
        if (nodes&2047)==0 and monotonic()-start>seconds:
            raise Budget
        if M>bound:
            raise Hit
        upper = M
        bestkey = (-1,-1)
        pick = -1
        for i,bits in enumerate(dom):
            if bits:
                a = (bits & -bits).bit_length()-1
                w = weights[i][a]
                upper += w
                key = (w, -bits.bit_count())
                if key>bestkey:
                    bestkey,pick = key,i
        if upper<=bound:
            leaves += 1
            return
        i = pick
        bits = dom[i]
        while bits:
            bit = bits & -bits
            a = bit.bit_length()-1
            bits ^= bit
            r = opts[i][a]
            t = idx[i,r]
            nxt = missing & ~cover[t]
            if admissible(nxt):
                trail.append((i,r))
                dfs([u&v for u,v in zip(dom,compat[t])],nxt,M+weights[i][a])
                trail.pop()
        dom[i]=0
        dfs(dom,missing,M)
    windows = range(k0//2+1) if k0<=m else [None]
    done = []
    try:
        for j in windows:
            # Complementation sends a missing pure-tail weight j to k0-j.
            dom = [sum(1<<a for a,r in enumerate(rs)
                       if j is None or not j<=r<=j+m-k0) for rs in opts]
            dfs(dom,fill,0)
            done.append(j)
        status = "EXHAUSTED"
    except Budget:
        status = "PARTIAL"
    except Hit:
        status = "HIT "+str([(reps[i],r) for i,r in trail])
    print("c,n,d",c,n,d,status,"bound",bound,"closed pure-tail branches",done,
          "nodes",nodes,"size prunes",leaves,"seconds",round(monotonic()-start,2),flush=True)

cores = {c:core(c) for c in (6,7)}
for c,(O,reps,_,dims,_) in cores.items():
    print("core",c,"(rep mask,orbit size,orbit VC)",list(zip(reps,map(len,O),dims)),flush=True)
for n,d in [(16,4),(12,4),(14,5),(18,5),(20,6),(11,4),(15,4),(13,5)]:
    for c in (7,6):
        solve(c,n,d,14)
```
