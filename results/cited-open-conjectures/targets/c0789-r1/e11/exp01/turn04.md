```python
from itertools import combinations, product
from collections import Counter

pairs = {
    "matched": ((14,6,8,13,0,7,11,10,9,3,2,1,5,12,15,4),
                (11,9,6,5,3,12,0,14,13,4,1,8,7,2,15,10)),
    "crossed": ((14,7,3,8,0,2,1,5,10,4,6,12,9,11,15,13),
                (5,11,9,12,3,13,10,14,0,8,4,7,2,6,15,1))}
u,v = 14,15

def sh(i,t):
    return i if i >= 14 else 7*(i//7)+(i+t)%7

def orbit(f):
    out = []
    for t in range(7):
        g = tuple(sh(f[sh(i,-t)],t) for i in range(16))
        out.extend((g,tuple(g.index(i) for i in range(16))))
    return out

def agree(f,g):
    return sum(a == b for a,b in zip(f,g))

def bitpos(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x -= b

def exact_cover(masks,ncols,extra_ban):
    cols = [0]*ncols
    for p,m in enumerate(masks):
        for c in bitpos(m):
            cols[c] |= 1<<p
    ban = []
    for p,m in enumerate(masks):
        z = (1<<p) | extra_ban[p]
        for c in bitpos(m):
            z |= cols[c]
        ban.append(z)
    def solve(pins):
        av,miss,sel = (1<<len(masks))-1,(1<<ncols)-1,0
        for p in pins:
            if not (av>>p)&1:
                return
            av &= ~ban[p]
            miss &= ~masks[p]
            sel |= 1<<p
        def dfs(av,miss,sel):
            if not miss:
                yield sel
                return
            n = 1000
            for c in bitpos(miss):
                z = cols[c] & av
                k = z.bit_count()
                if k < n:
                    best,n = z,k
                    if k <= 1:
                        break
            for p in bitpos(best):
                yield from dfs(av & ~ban[p],miss & ~masks[p],sel | (1<<p))
        yield from dfs(av,miss,sel)
    return solve

D = (1,2,3,1,2,3,0,1,2,3,4,5,6)
def arc(r,h,i):
    a = 7*int(3 <= r < 6)+i
    b = 7*int(r >= 3)+(i+D[r])%7
    return (b,a) if h else (a,b)

def orientations(x):
    seen = set()
    cycles = []
    for i in range(16):
        if i not in seen:
            C = []
            j = i
            while j not in seen:
                C.append(j)
                seen.add(j)
                j = x[j]
            cycles.append(C)
    for dirs in product((1,-1),repeat=len(cycles)):
        f = [None]*16
        for C,d in zip(cycles,dirs):
            for j,a in enumerate(C):
                f[a] = C[(j+d)%len(C)]
        if f[u] == v:
            yield tuple(f)

def companions(x):
    occ = {}
    slots = []
    for r,h in product(range(13),range(2)):
        phases = [i for i in range(7) if x[arc(r,h,i)[0]] == arc(r,h,i)[1]]
        if len(phases)>1:
            return []
        if phases:
            occ[r,h] = phases[0]
        else:
            slots.append((r,h))
    ox = orbit(x)
    if any(agree(x,g)!=1 for g in ox[2:]):
        return []
    fixed = {u:v,7:u,v:7*int(x[v]<7)+(-x[v])%7}
    tails = [a for a in range(16) if a not in fixed]
    heads = [b for b in range(16) if b not in fixed.values()]
    records,masks = [],[]
    for s,(r,h) in enumerate(slots):
        for i in range(7):
            a,b = arc(r,h,i)
            if a not in tails or b not in heads:
                continue
            m = (1<<s)|(1<<(13+tails.index(a)))|(1<<(26+heads.index(b)))
            if (r,1-h) in occ:
                m |= 1<<(39+(occ[r,1-h]-i)%7)
            records.append((a,b))
            masks.append(m)
    out = []
    for sel in exact_cover(masks,46,[0]*len(masks))([]):
        f = dict(fixed)
        f.update(records[p] for p in bitpos(sel))
        y = tuple(f[i] for i in range(16))
        if any(y[y[i]]==i for i in range(16)):
            continue
        if all(agree(y,g)==1 for g in ox+orbit(y)[2:]):
            out.append(y)
    return out

def extension_counts(x,y):
    # First enumerate WITHOUT any agreement constraints among translates of
    # a new permutation. A zero here obstructs even a noninvariant completion.
    old = orbit(x)+orbit(y)
    assert len(set(old)) == 28
    assert all(agree(f,g)==int((i^1)!=j)
               for (i,f),(j,g) in combinations(enumerate(old),2))
    E = [(a,b) for a,b in product(range(16),repeat=2)
         if a!=b and {a,b}!={u,v}]
    ix = {e:i for i,e in enumerate(E)}
    masks = [(1<<a)|(1<<(16+b))|sum(1<<(32+k) for k,f in enumerate(old) if f[a]==b)
             for a,b in E]
    solve = exact_cover(masks,60,[1<<ix[b,a] for a,b in E])
    pins = [(0,i) for i in (1,2,3)] + [(7,7+i) for i in (1,2,3)]
    pins += [(0,7+i) for i in range(7)]
    relaxed,strict = [],[]
    rejects = Counter()
    for a,b in pins:
        n = s = 0
        for sel in solve((ix[a,u],ix[u,b])):
            f = dict(E[p] for p in bitpos(sel))
            g = tuple(f[i] for i in range(16))
            assert all(g[i]!=i and g[g[i]]!=i for i in range(16))
            assert all(agree(g,h)==1 for h in old)
            n += 1
            deviations = tuple(agree(g,h) for h in orbit(g)[2:8])
            # t=1,2,3 suffice since agreement is invariant under simultaneous
            # inversion and translation, making the two signs of t equivalent.
            if deviations == (1,)*6:
                assert all(agree(g,h)==1 for h in orbit(g)[2:])
                s += 1
            else:
                rejects[deviations] += 1
        relaxed.append(n)
        strict.append(s)
    return relaxed,strict,rejects

for name,(original,known_y) in pairs.items():
    count = 0
    for x in orientations(original):
        ys = companions(x)
        assert len(ys)==len(set(ys))
        if x == original:
            assert known_y in ys
        print(name,"cycle orientation",x,"compatible Y:",len(ys),flush=True)
        for y in ys:
            count += 1
            r,s,h = extension_counts(x,y)
            print("Y",y,"counts without translate constraints",r,
                  "counts with translate constraints",s,
                  "failed translate profiles",dict(sorted(h.items())),
                  flush=True)
    print(name,"total oriented pairs for this underlying X",count,flush=True)
```
