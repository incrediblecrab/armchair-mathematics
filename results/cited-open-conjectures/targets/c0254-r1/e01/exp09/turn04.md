```python
from itertools import product, permutations
from collections import Counter, defaultdict
from functools import lru_cache

# Connected graphs with exactly one bridge: row 3 is the leaf row and
# row 0 receives its bridge. Removing the bridge leaves three core rows.
# No core cut is a bridge iff each of their three core-link degrees is >=2.
def experiment(n):
    C = tuple(range(n))
    pairs = ((0,1),(0,2),(1,2))
    group = [tuple((a+s*i)%n for i in C) for a in C for s in (1,-1)]
    H = len(group)
    assert group[0] == C
    words = [x for x in product((0,1), repeat=n)
             if all(not (x[i-1] == x[i] == x[(i+1)%n]) for i in C)]
    W = len(words)
    D = [2*sum(x)-n for x in words]
    used = [tuple(x[i] in (x[i-1], x[(i+1)%n]) for i in C) for x in words]
    ALL = (1 << W**3)-1
    def lift(r, indices):
        step = W**(2-r)
        block = (1<<step)-1
        return sum(block << (i*step) for i in indices)*(ALL//((1<<(W*step))-1))
    col = [[lift(r,(t for t,x in enumerate(words) if x[i])) for i in C] for r in range(3)]
    busy = [[lift(r,(t for t,u in enumerate(used) if u[i])) for i in C] for r in range(3)]

    # A bit of a placement mask is one pair of dihedral placements of rows
    # 1 and 2 relative to row 0. Keep only matchings realizable at span <=2.
    frames = [(C,g,h) for g in group for h in group]
    FULL = (1<<len(frames))-1
    compat, places = {}, {}
    for r,s in pairs:
        for i,j in product(C,repeat=2):
            key = r,s,i,j
            compat[key] = (col[r][i]^col[s][j]) | (ALL ^ (busy[r][i]|busy[s][j]))
            places[key] = sum(1<<p for p,g in enumerate(frames)
                              if (g[r][i]-g[s][j])%n in (0,1,2,n-2,n-1))

    tilings = []
    def tile(free,e):
        if not free:
            tilings.append(e)
            return
        i = min(free)
        rest = free-{i}
        tile(rest,e)
        for j in {(i-2)%n,(i+2)%n} & rest:
            tile(rest-{j},e+((i,j),))
    tile(set(C),())
    @lru_cache(None)
    def internal(e):
        return tuple(t for t,x in enumerate(words)
                     if all(x[i]!=x[j] or not (used[t][i] or used[t][j]) for i,j in e))
    leaf, = [e for e in tilings if set(C)-{i for ij in e for i in ij} == {0}]
    L = {(v,u): {D[t] for t in internal(leaf) if
                 words[t][0]!=v or not (u or used[t][0])}
         for v in (0,1) for u in (False,True)}

    def profiles(r):
        from itertools import combinations
        result = defaultdict(list)
        seen = set()
        for e in tilings:
            free = set(C)-{i for ij in e for i in ij}
            for p in (sorted(free) if r == 0 else [None]):
                F = sorted(free-{p})
                if len(F)<2: continue
                for a in range(len(F)+1):
                    for U in combinations(F,a):
                        V = tuple(sorted(set(F)-set(U)))
                        obj = (e,p,U)
                        if obj in seen: continue
                        orb = {(tuple(sorted(tuple(sorted((g[i],g[j]))) for i,j in e)),
                                None if p is None else g[p],tuple(sorted(g[i] for i in U)))
                               for g in group}
                        seen.update(orb)
                        bins = defaultdict(list)
                        for t in internal(e):
                            extra = {0} if p is None else L[words[t][p],used[t][p]]
                            for d in extra: bins[D[t]+d].append(t)
                        result[len(U),len(V)].append(
                            (U,V,{d:lift(r,ts) for d,ts in bins.items()},len(orb),e,p))
        return result

    @lru_cache(maxsize=180)
    def links(r,s,U,V):
        options = []
        for perm in permutations(V):
            f,g = FULL,ALL
            for i,j in zip(U,perm):
                key = r,s,i,j
                f &= places[key]
                if not f: break
                g &= compat[key]
            if f: options.append((f,g,perm))
        return options

    A,B,E = map(profiles,range(3))
    hist = Counter()
    reps = 0
    examples = {}
    for (x,y), al in A.items():
        for z in range(n+1):
            if (x,z) not in B or (y,z) not in E: continue
            for a,b,c in product(al,B[x,z],E[y,z]):
                bins = defaultdict(int)
                for da,ma in a[2].items():
                    for db,mb in b[2].items():
                        ab = ma & mb
                        for dc,mc in c[2].items():
                            bins[da+db+dc] |= ab & mc
                # Color reversal lets us evaluate only nonnegative weights.
                conditions = sorted((d,mask) for d,mask in bins.items() if d>=0)
                opts = sorted([(links(0,1,a[0],b[0]),0,1,a[0]),
                               (links(0,2,a[1],c[0]),0,2,a[1]),
                               (links(1,2,b[1],c[1]),1,2,b[1])],key=lambda q:len(q[0]))
                weights = Counter()
                for f1,g1,v1 in opts[0][0]:
                    for f2,g2,v2 in opts[1][0]:
                        f12 = f1 & f2
                        if not f12: continue
                        g12 = g1 & g2
                        for f3,g3,v3 in opts[2][0]:
                            f = f12 & f3
                            if not f: continue
                            reps += 1
                            g = g12 & g3
                            pos = tuple(d for d,m in conditions if g & m)
                            weights[pos] += f.bit_count()
                            opt = min(pos,default=10**9)
                            if opt and opt not in examples:
                                frame = frames[(f & -f).bit_length()-1]
                                match = [(r*n+frame[r][i],r*n+frame[r][j])
                                         for r,o in enumerate((a,b,c)) for i,j in o[4]]
                                for (_,r,s,U),V in zip(opts,(v1,v2,v3)):
                                    match.extend((r*n+frame[r][i],s*n+frame[s][j])
                                                 for i,j in zip(U,V))
                                p = a[5]
                                match.append((p,3*n+p))
                                match.extend((3*n+(p+i)%n,3*n+(p+j)%n) for i,j in leaf)
                                examples[opt] = (tuple(sorted(match)),pos)
                for pos,w in weights.items():
                    count,rem = divmod(w*a[3]*b[3]*c[3],H**2)
                    assert rem == 0
                    hist[pos] += count
    # Leaf port normalized to its receiving column. All five possible leaf
    # placements give distinct labeled matchings, as do the 4*3 leaf/root roles.
    print("n",n,"one-bridge normalized cores by exact nonnegative support",dict(hist),
          "realizable representatives checked",reps,
          "all labeled one-bridge matchings",60*sum(hist.values()),flush=True)
    for opt,example in sorted(examples.items()):
        print("nonzero optimum",opt,"matching with vertex id n*r+j; nonnegative support",
              example,flush=True)

for n in (5,7):
    experiment(n)
```
