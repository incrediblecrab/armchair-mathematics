```python
from itertools import product, combinations
from functools import cache
from collections import Counter
import numpy as np

# Seek a constructive unequal-pole certificate: every cell except one is
# self-sufficient. One fully filled F absorbs whatever tip parity is needed.
def graph(faces):
    g = {}
    for h in faces:
        for u,v in zip(h,h[1:]+h[:1]):
            g.setdefault(u,set()).add(v)
            g.setdefault(v,set()).add(u)
    return g

@cache
def path(t,w):
    i = t%2
    a,x,b,y = w[i:]+w[:i]
    for mids in product(range(4),repeat=1+t//2):
        s = (x,)+mids+(y,)
        if all(c not in (a,b) for c in s) and all(j!=k for j,k in zip(s,s[1:])):
            return mids
    return None

def cover(options,targets):
    remaining = set(targets)
    picked = []
    while remaining:
        w = max(options,key=lambda w:len(options[w]&remaining))
        if not (options[w]&remaining):
            break
        picked.append(w)
        remaining -= options[w]
    return picked,sorted(remaining)

R = (0,2,8,3)
H = ((0,1,7,3),(1,4,8,7))
F = graph((R,*H,(0,1,6),(0,2,4),(0,4,6),(1,4,6),(2,4,8),(3,5,7),(3,5,8),(5,7,8)))
OR = (R,(2,0,3,8))
specs = sorted(set(product(range(-1,4),repeat=2))-{(-1,-1)})
for o,(p,l,q,r) in enumerate(OR):
    for d in (1,0):
        # Switch: satisfy every vertex in full AND marked F.
        # Stay: full F only; allow just vertex 2 to borrow a pole star
        # from another cell if 2 is a pole. In particular both tips pass.
        target = [s for s in specs if d or -1 not in s]
        options = {}
        for inner in product(range(4),repeat=5):
            c = dict(zip(sorted(set(F)-set(R)),inner))
            c.update({p:0,q:1,l:2,r:2+d})
            deficient = {v for v in F if len({c[u] for u in F[v]})<min(3,len(F[v]))}
            if not d and 2 in (p,q):
                deficient.discard(2)
            words = [tuple(c[v] for v in h) for h in H]
            good = set()
            for s in target:
                if any(t!=-1 and path(t,w) is None for t,w in zip(s,words)):
                    continue
                covered = {v for h,t in zip(H,s) if t!=-1 for v in h}
                if deficient<=covered:
                    good.add(s)
            if good:
                options["".join(str(c[v]) for v in range(9))] = good
        chosen,miss = cover(options,target)
        print("F (p,left,q,right)",OR[o],"switch" if d else "stay",
              "covered",len(target)-len(miss),"/",len(target),"missing",miss,
              "certificate words on 0..8:",chosen)

print("ordinary unequal-pole stay/switch choices:",
      [[d for d in (0,1) if path(t,(0,2,1,2+d)) is not None] for t in range(4)])

# For the punctured icosahedron look for words satisfying every star
# locally, simultaneously across punctures. A vertex deleted in a given
# puncture is simply ignored in the corresponding word.
U = lambda i:1+i%5
L = lambda i:6+i%5
I = graph([h for i in range(5) for h in
           ((0,U(i),U(i+1)),(U(i),U(i+1),L(i)),(U(i),L(i-1),L(i)),(11,L(i),L(i+1)))])
I[0].remove(1)
I[1].remove(0)
rim = (0,2,1,5)
off = set(I)-set(rim)
cuts = [(v,) for v in sorted(off) if I[v]<=off]
cuts += [(u,v) for u,v in combinations(sorted(off),2)
         if v in I[u] and len(I[u]&I[v])==2 and (I[u]&I[v])<=off]
def cutgraph(cut):
    g = {v:set(nei) for v,nei in I.items()}
    if len(cut)==1:
        v, = cut
        for u in g.pop(v):
            g[u].remove(v)
    else:
        u,v = cut
        g[u].remove(v)
        g[v].remove(u)
    return g

G = [cutgraph(cut) for cut in cuts]
inner = sorted(off)
k = np.arange(4**len(inner),dtype=np.uint32)
pc = np.array([m.bit_count() for m in range(16)],dtype=np.uint8)
print("icosahedral cut index order",cuts)
for p,l,q,r in (rim,(rim[1],rim[0],rim[3],rim[2])):
    for d in (0,1):
        c = {v:((k>>(2*i))&3).astype(np.uint8) for i,v in enumerate(inner)}
        c.update({v:np.uint8(j) for v,j in ((p,0),(l,2),(q,1),(r,2+d))})
        bits = {v:np.uint8(1)<<col for v,col in c.items()}
        masks = np.zeros(len(k),dtype=np.uint16)
        for i,g in enumerate(G):
            ok = np.ones(len(k),dtype=bool)
            for v,ns in g.items():
                m = np.uint8(0)
                for u in ns:
                    m = m | bits[u]
                ok &= pc[m]>=min(3,len(ns))
            masks[ok] |= 1<<i
        opt = {}
        for m,j in zip(*np.unique(masks,return_index=True)):
            w = "".join(str(int(c[v][j] if v in off else c[v])) for v in range(12))
            opt[w] = {i for i in range(len(G)) if int(m)>>i&1}
        chosen,miss = cover(opt,range(len(G)))
        common = np.count_nonzero(masks==(1<<len(G))-1)
        print("I",(p,l,q,r),"change",d,"simultaneous words",common,
              "certificate words on 0..11",chosen,"missing cut indices",miss)
```
