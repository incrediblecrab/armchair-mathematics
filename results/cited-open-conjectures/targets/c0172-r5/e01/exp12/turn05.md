```python
from itertools import combinations, product
from collections import Counter, defaultdict
from math import perm

C = range(4)

def mask(xs):
    return sum(1 << x for x in set(xs))

def block(k, role):
    n = 4 if k == "T" else 6
    E = {e for e in combinations(range(n), 2) if k == "T" or e[1]-e[0] != 3}
    F = [f for f in combinations(range(n), 3) if all(e in E for e in combinations(f, 2))]
    P = {"tri": (0,1,2), "edge": (0,1), "root": ()}[role]
    if P:
        F.remove((0,1,2))
    V = tuple(v for v in range(n) if v != 2 or role == "tri")
    F = [tuple(v for v in f if v in V) for f in F]
    N = {v: tuple(u for u in V if tuple(sorted((u,v))) in E) for v in V}
    return V, F, N, P

def canonical(x):
    return tuple(dict.fromkeys(x)) == tuple(range(len(set(x))))

def certificate(k, role):
    V,F,N,P = block(k, role)
    meta = []
    for h in range(1 << len(F)):
        selected = [s for j,s in enumerate(F) if h & (1<<j)]
        covered = set().union(*(s for s in selected if len(s)==3))
        edge = [s for s in selected if len(s)==2]
        req = [(v,min(3,len(N[v])+sum(v in s for s in selected))) for v in V
               if v not in covered and not (role=="edge" and v in P)]
        meta.append((h,edge,req))
    edgefaces = [s for s in F if len(s)==2]
    choices = {}
    for x in product(C,repeat=len(V)):
        c = dict(zip(V,x))
        if tuple(c[v] for v in P) != tuple(range(len(P))) or (not P and not canonical(x)):
            continue
        base = {v:mask(c[u] for u in N[v]) for v in V}
        incompatible = sum(1<<j for j,s in enumerate(F) if len({c[v] for v in s}) != len(s))
        options = [sorted(set(C)-{c[u],c[v]}) if c[u]!=c[v] else [-1] for u,v in edgefaces]
        for y in product(*options):
            supplies = dict(zip(edgefaces,y))
            cov = 0
            for h,edge,req in meta:
                if h & incompatible:
                    continue
                seen = base.copy()
                for s in edge:
                    for v in s:
                        seen[v] |= 1 << supplies[s]
                if all(seen[v].bit_count()>=d for v,d in req) and (
                    role!="edge" or all(seen[v] & 4 for v in P)):
                    cov |= 1<<h
            if cov:
                choices.setdefault(cov, (''.join(map(str,x)),
                                        ''.join('-' if a<0 else str(a) for a in y)))
    # Emit a small explicit cover, not a claim of minimum size. Each pair
    # fixes one block coloring and one supply per potential edge child.
    todo = (1 << len(meta))-1
    cert = []
    while todo:
        b = max(choices, key=lambda a:(todo & a).bit_count())
        assert todo & b
        cert.append(choices[b])
        todo &= ~b
    print(k,role,"edge slots",edgefaces,"cover of",len(meta),"subsets:",cert)

for k in "TO":
    for role in ("tri","edge","root"):
        certificate(k,role)

# Exact weighted three-terminal joins, not merely the sufficient contract.
# T and O leaves are symmetric in their three ports. Two triples of wheel
# faces represent all ten up to dihedral symmetry; test all 8 words on each.
def leaf(k):
    V,_,N,P = block(k,"tri")
    tab = defaultdict(Counter)
    for x in product(C,repeat=len(V)):
        if all(len({x[u] for u in N[v]}) >= min(3,len(N[v])) for v in V if v not in P):
            tab[x[:3]][tuple(mask(x[u] for u in N[v] if u not in P) for v in P)] += 1
    return tab

L = {k:leaf(k) for k in "TO"}
W = [(0,i,1+i%5) for i in range(1,6)]
N = {v:set().union(*(set(f)-{v} for f in W if v in f)) for v in range(6)}

def satmask(x):
    # Once a nibble sees >=3 colors all supersets are equivalent at the root.
    a,b,c,d = x, x>>1, x>>2, x>>3
    return x | (15*(((a&b&(c|d)) | (c&d&(a|b))) & 0x111111))

def joinwheel(js):
    totals = {''.join(w):[0,0] for w in product("TO", repeat=3)}
    for x in product(C,repeat=6):
        if not canonical(x):
            continue
        mult = perm(4,len(set(x)))
        base = satmask(sum(mask(x[u] for u in N[v]) << (4*v) for v in N))
        tables = {}
        for j in js:
            f = W[j]
            for k in "TO":
                z = Counter()
                for m,num in L[k].get(tuple(x[v] for v in f),{}).items():
                    state = sum(b << (4*v) for v,b in zip(f,m))
                    z[satmask(base | state)] += num
                tables[j,k] = z
        for word,res in totals.items():
            dp = {base:1}
            for j,k in zip(js,word):
                nd = Counter()
                for a,i in dp.items():
                    for b,l in tables[j,k].items():
                        nd[satmask(a|b)] += i*l
                dp = nd
            ext = dp.get(0xffffff,0)
            res[0] += mult*bool(ext)
            res[1] += mult*ext
    print("wheel face indices",js,"word: [extendible core maps, full colorings]",totals)

for js in ((0,1,2),(0,1,3)):
    joinwheel(js)
```
