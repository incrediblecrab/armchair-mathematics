```python
from functools import lru_cache
from itertools import product, permutations

# A profile stores exact mask pairs for endpoint colors 00 and 01.
# All 16 ordered color pairs are obtained by permuting the palette.
colors = range(4)
perms = list(permutations(colors))
def renmask(m, p):
    return sum(1 << p[i] for i in colors if m >> i & 1)
rename = {p: [renmask(m, p) for m in range(16)] for p in perms}
transport = {(a,b): next(p for p in perms if p[0] == a and
                         p[int(a != b)] == b) for a,b in product(colors,repeat=2)}
def pack(x,y): return 16*x+y
bare = ((pack(1,1),), (pack(2,1),))
@lru_cache(None)
def options(P,a,b):
    r = rename[transport[a,b]]
    return tuple((r[z//16],r[z%16]) for z in P[int(a != b)])
@lru_cache(None)
def join(P,Q,pbare,qbare,mark):
    result = []
    for a,b in [(0,0),(0,1)]:
        out = set()
        for w in colors:
            if mark and len({a,b,w}) != 3: continue
            for extra in ((1,2,4,8) if mark else (0,)):
                need = 2 if pbare and qbare and not mark else 3
                for ua,wa in options(P,a,w):
                    for wb,vb in options(Q,w,b):
                        if (wa|wb|extra).bit_count() >= need:
                            out.add(pack(ua|(1<<b)|extra,vb|(1<<a)|extra))
        result.append(tuple(sorted(out)))
    return tuple(result)

sub = [sum(1<<pack(i,j) for i in range(16) for j in range(16)
           if (i & (z//16)) == i and (j & (z%16)) == j) for z in range(256)]
@lru_cache(None)
def down(P):
    keys = []
    for row in P:
        d=0
        for z in row: d |= sub[z]
        keys.append(d)
    return tuple(keys)
def harder(D,E):
    return not ((D[0] & ~E[0]) or (D[1] & ~E[1]))

# Keep bare separate during recursion: a junction with two bare children
# can have degree two. Pruning otherwise uses only realizable, harder profiles.
basis = {}  # down-closure -> (exact profile, reconstruction)
def insert(P,tree):
    d=down(P)
    if any(harder(e,d) for e in basis): return
    for e in [e for e in basis if harder(d,e)]: del basis[e]
    basis[d]=(P,tree)

for step in range(100):
    old=frozenset(basis)
    pool=[(bare,'.',True)]+[(P,t,False) for P,t in basis.values()]
    for (P,l,lb),(Q,r,rb) in product(pool,repeat=2):
        for m in (0,1):
            T=join(P,Q,lb,rb,m)
            insert(T, str(m)+'('+l+','+r+')')
    print("round",step+1,"nonbare antichain",len(basis),flush=True)
    if frozenset(basis)==old: break
else: raise RuntimeError("closure not reached")

pool=[(bare,'.',True)]+[(P,t,False) for P,t in basis.values()]
checks=0
for (P,l,lb),(Q,r,rb),m in product(pool,pool,(0,1)):
    T=join(P,Q,lb,rb,m)
    assert any(harder(d,down(T)) for d in basis)
    checks+=1
# On these deletion disks the core already has minimum degree three,
# so the bare flag is no longer needed when comparing final attachments.
allrows=[(down(P),P,t) for P,t,_ in pool]
kept=[(d,P,t) for i,(d,P,t) in enumerate(allrows) if not any(
      harder(e,d) and (d!=e or j<i) for j,(e,_,_) in enumerate(allrows))]
assert all(any(harder(e,d) for e,_,_ in kept) for d,_,_ in allrows)
print("ordered closure checks",checks,"final rim choices",len(kept))
for d,P,t in kept:
    maximal=[]
    for row in P:
        maximal.append([(z//16,z%16) for z in row
                        if not any(z!=v and (sub[v]>>z)&1 for v in row)])
    print("tree",t,"exact row sizes",tuple(map(len,P)),"maximal 00,01",maximal)
```
