```python
from itertools import combinations, product
from math import perm
import numpy as np

# Exact whole tables through height two: arbitrary branching at T, up to
# two occupied child faces at O. A table key retains labelled port order.
def block(k, p):
    n = 4 if k == "T" else 6
    V = tuple(v for v in range(n) if p == 3 or v != 2)
    E = {e for e in combinations(range(n), 2) if k == "T" or e[1]-e[0] != 3}
    F = [tuple(v for v in f if v in V) for f in combinations(range(n),3)
         if f != (0,1,2) and all(e in E for e in combinations(f,2))]
    N = {v:tuple(u for u in V if tuple(sorted((u,v))) in E) for v in V}
    return V,N,F

def mask(xs):
    return sum(1 << x for x in set(xs))

def leaf(k,p):
    V,N,_ = block(k,p)
    rows = {}
    counts = tuple(min(3,sum(u>=p for u in N[v])) for v in range(p))
    for x in product(range(4),repeat=len(V)):
        c = dict(zip(V,x))
        if any(len({c[u] for u in N[v]}) < min(3,len(N[v])) for v in V if v>=p):
            continue
        ports = tuple(c[v] for v in range(p))
        m = tuple(mask(c[u] for u in N[v] if u>=p) for v in range(p))
        rows.setdefault(ports,set()).add(m)
    return counts,rows

L = {(k,p):leaf(k,p) for k in "TO" for p in (2,3)}
pop = np.array([i.bit_count() for i in range(16)],dtype=np.uint8)

def run(k,p):
    V,N,F = block(k,p)
    R = [t for t in product(range(4),repeat=p)
         if tuple(dict.fromkeys(t)) == tuple(range(len(set(t))))]
    mult = [perm(4,len(set(t))) for t in R]
    rest = [v for v in V if v>=p]
    # Lift each complete child row into the parent's packed vertex masks.
    lifted = {}
    for j,s in enumerate(F):
        for kind in "TO":
            _,tab = L[kind,len(s)]
            lifted[j,kind] = {
                cols:np.array([sum(m[i]<<(4*v) for i,v in enumerate(s)) for m in rows],
                              dtype=np.uint32) for cols,rows in tab.items()}
    maps = []
    for ri,t in enumerate(R):
        for x in product(range(4),repeat=len(rest)):
            c = dict(zip(range(p),t)) | dict(zip(rest,x))
            base = sum(mask(c[u] for u in N[v] if v>=p or u>=p)<<(4*v) for v in V)
            maps.append((ri,base,[tuple(c[v] for v in s) for s in F]))
    byheight = {1:set(),2:set()}
    sizes = {1:[],2:[]}
    checked = {1:0,2:0}
    bad = []
    width = 16**p
    idx = np.arange(width)
    for word in product(".TO",repeat=len(F)):
        active = [(j,s,a) for j,(s,a) in enumerate(zip(F,word)) if a!="."]
        if k=="O" and len(active)>2:
            continue
        h = 1+bool(active)
        checked[h] += 1
        # Boundary counts exclude other boundary vertices; forgotten counts
        # include all block neighbors. Child interiors are pairwise disjoint.
        d = {v:sum(v>=p or u>=p for u in N[v]) for v in V}
        for j,s,a in active:
            cnt,_ = L[a,len(s)]
            for v,b in zip(s,cnt):
                d[v] += b
        d = {v:min(3,b) for v,b in d.items()}
        A = np.zeros((len(R),width),dtype=np.bool_)
        for ri,base,sc in maps:
            opts = [lifted[j,a].get(sc[j]) for j,s,a in active]
            if any(z is None for z in opts):
                continue
            states = np.array([base],dtype=np.uint32)
            for z in opts:
                states = np.unique((states[:,None] | z).ravel())
            for v in rest:
                states = states[pop[(states>>(4*v)) & 15] >= d[v]]
            A[ri,states & (width-1)] = True
        key = (tuple(d[v] for v in range(p)),np.packbits(A).tobytes())
        byheight[h].add(key)
        sizes[h].append(sum(m*int(row.sum()) for m,row in zip(mult,A)))
        # Check the sufficient inductive contract against the actual joined rows.
        rainbow = tuple(range(p))
        valid = A[R.index(rainbow)].copy()
        for v in range(p):
            strict = (idx>>(4*v)) & 15
            if p==2:
                valid &= (strict & 4)!=0
            else:
                other = mask(rainbow[u] for u in range(p) if u!=v)
                valid &= pop[strict | other]>=3
        if not valid.any():
            bad.append("".join(word))
    assert sizes[1] == [sum(map(len,L[k,p][1].values()))]
    for h in (1,2):
        print(k,p,"height",h,"patterns",checked[h],"distinct tables",len(byheight[h]),
              "full row range",(min(sizes[h]),max(sizes[h])))
    print("repeat across heights",len(byheight[1]&byheight[2]),"contract failures",bad,
          flush=True)

for k in "TO":
    for p in (3,2):
        run(k,p)
```
