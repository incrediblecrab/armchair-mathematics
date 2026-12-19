```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
from math import comb

# Complete the degree-five boundary of the same (3,3,4) family.
# S=N(x) for a degree-five independent vertex. For each missing pair xy,
# all five members of S must form its common K5. Hence S is universal.
# Distinct class neighborhoods imply exactly one degree-five class.
# After removing S, containment (also after any addition) is exactly P7
# containment: swap any missing universal into the center of a target.
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def mask(it):
    return sum(1 << i for i in it)

pairs = list(combinations(range(4),2))
classes = (tuple(range(4,7)),tuple(range(7,10)),tuple(range(10,14)))
sizes = tuple(map(len,classes))
P = list(permutations(range(4)))
mp = [[mask(p[i] for i in bits(m)) for m in range(16)] for p in P]
ep = [[mask(pairs.index(tuple(sorted((p[pairs[j][0]],p[pairs[j][1]]))))
            for j in bits(e)) for e in range(64)] for p in P]

def path7(G):
    def extend(v,avail,need):
        opts = G[v] & avail
        if need == 1: return bool(opts)
        while opts:
            w = opts & -opts
            if extend(w.bit_length()-1, avail ^ w, need-1): return True
            opts ^= w
        return False
    return any(extend(v,16383 ^ (1<<v),6) for v in range(14) if G[v])

def profile(e,O):
    G = [0]*14
    def toggle(u,v):
        G[u] ^= 1<<v
        G[v] ^= 1<<u
    for j in bits(e): toggle(*pairs[j])
    for n,vs in zip(O,classes):
        for i in bits(n):
            for v in vs: toggle(i,v)
    if path7(G): return None
    def fails(u,v):
        assert not (G[u] & (1<<v))
        toggle(u,v)
        ok = path7(G)
        toggle(u,v)
        return not ok
    ci = sum(len(vs) for n,vs in zip(O,classes)
             for i in bits(15^n) if fails(i,vs[0]))
    cc = sum(fails(*pairs[j]) for j in bits(63^e))
    ii = sum((comb(sizes[h],2) if h==k else sizes[h]*sizes[k])
             for h in range(3) for k in range(h,3)
             if fails(classes[h][0],classes[k][int(h==k)]))
    return ci,cc,ii

seen = set()
orbits,labeled = defaultdict(Counter),defaultdict(Counter)
best = {}
for a,b in combinations(range(16),2):
    for c in range(16):
        if c in (a,b) or 0 not in (a,b,c): continue
        cross = 3*(a.bit_count()+b.bit_count())+4*c.bit_count()
        for e in range(64):
            E = 80+cross+e.bit_count()
            if E>92 or (a,b,c,e) in seen: continue
            orbit=set()
            for f,g in zip(mp,ep):
                x,y=sorted((f[a],f[b]))
                orbit.add((x,y,f[c],g[e]))
            assert seen.isdisjoint(orbit)
            seen.update(orbit)
            p=profile(e,(a,b,c))
            k=4 if c==0 else 3
            orbits[k][p]+=1
            labeled[k][p]+=2*comb(9,5)*len(orbit)
            if p is not None:
                for name,score in (("CI failures",p[0]),("total failures",sum(p))):
                    idx=(k,name)
                    if idx not in best or score<best[idx][0]:
                        best[idx]=(score,E,p,e,(a,b,c))
                assert p[2]>=comb(k,2)
                if p==(0,0,0): print("HIT:", E,e,(a,b,c))
for k in (3,4):
    for name,F in (("orbits",orbits),("labeled",labeled)):
        f=F[k]
        print("degree-five class size",k,name,
              "eligible / free / all CI / +all CC / +all II:",
              [sum(f.values()),sum(v for p,v in f.items() if p is not None)]
              +[sum(v for p,v in f.items() if p is not None and not any(p[:j]))
                for j in (1,2,3)])
    for name in ("CI failures","total failures"):
        print(k,name,"minimum; edges, profile, residual CC mask, class-neighbor masks:",
              best[k,name])
```
