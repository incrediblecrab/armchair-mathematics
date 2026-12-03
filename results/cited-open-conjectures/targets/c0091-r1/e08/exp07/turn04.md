```python
from itertools import product
from functools import lru_cache
from collections import Counter
from time import monotonic

# Anchor an actual row, not a cut independent of the flips. The south
# triangles only constrain the cut below, and the north only the cut above.
# Thus disjoint intervals can be joined at a common prescribed row.
start = monotonic()
P = range(4)
pairs = [(a,b) for a,b in product(P,repeat=2) if a!=b]
states = list(product(pairs,repeat=3))
ix = {a:i for i,a in enumerate(states)}
symbols = list(product(range(2),repeat=5))
def build(sym):
    f,g,h,l,r = sym
    L = [1-f,3-g,5-h]
    R = [f,2+g,4+h]
    rows = [0]*1728
    cols = [0]*1728
    choices = {}
    for cells in states:
        c = sum(cells,())
        if c[L[0]]<2 or c[R[2]]>=2 or any(c[R[j]]==c[L[j+1]] for j in (0,1)):
            continue
        H = [None]*6
        H[L[0]],H[R[2]] = l,2+r
        for j in (0,1):
            a,b = R[j],L[j+1]
            H[a],H[b] = c[b],c[a]
        opt = [[z for z in P if z!=c[i] and len({c[i^1],H[i],z})==2]
               for i in range(6)]
        A = [ix[tuple(zip(v,c[::2]))] for v in product(*opt[::2])]
        B = [ix[tuple(zip(c[1::2],v))] for v in product(*opt[1::2])]
        aa,bb = sum(1<<v for v in A),sum(1<<v for v in B)
        choices[c] = (aa,bb)
        for i in A: rows[i] |= bb
        for i in B: cols[i] |= aa
    return rows,cols,choices
data = list(map(build,symbols))
M = [A for A,B,C in data]+[B for A,B,C in data]
@lru_cache(maxsize=90000)
def image(s,t):
    A = M[t]
    z = 0
    while s:
        b = s & -s
        z |= A[b.bit_length()-1]
        s ^= b
    return z

def minima(Z):
    if 0 in Z: return (0,)
    out = []
    for z in sorted(set(Z),key=lambda b:(b.bit_count(),b)):
        if not any((u&z)==u for u in out):
            out.append(z)
    return tuple(out)
def step(F,off):
    return minima({image(z,t) for t in range(off,off+32) for z in F})
def score(F):
    return (min(z.bit_count() for z in F),sum(z.bit_count() for z in F)/len(F))

# For each flip triple pick a row robust to unknown adjacent symbols.
# Translate the chosen row by independent swaps within the exterior
# palettes to obtain anchors for the other three exterior-colour choices.
winners = {}
for i in range(0,32,4):
    ranks = []
    for c,(a,b) in data[i][2].items():
        U,D = step((b,),0),step((a,),32)
        if U==(0,) or D==(0,): continue
        ranks.append((min(score(U),score(D)),c,U,D))
    strong = []
    for _,c,U,D in sorted(ranks,reverse=True)[:12]:
        uu,dd = step(U,0),step(D,32)
        if uu!=(0,) and dd!=(0,):
            strong.append((min(score(uu),score(dd)),c))
    print("flips",symbols[i][:3],"anchors",len(data[i][2]),
          "robust at radius 1",len(ranks),"robust among shortlist at radius 2",
          len(strong),"best",max(strong) if strong else None,flush=True)
    if strong:
        best = max(strong)[1]
        for j in range(4):
            l,r = symbols[i+j][-2:]
            winners[i+j] = tuple(z^(l if z<2 else r) for z in best)

# Are there short words that cannot be filled even with BOTH cuts free?
# For any word an inclusion-minimum reached by a word of the same length
# is a subset of its image. A zero minimum is an actual impossible word.
full = (1<<1728)-1
F = (full,)
for k in range(1,7):
    if monotonic()-start>175 or len(F)>1000: break
    F = step(F,0)
    print("all cuts initially free: depth",k,"minima",len(F),
          "smallest reachable size",min(b.bit_count() for b in F),flush=True)
    if F==(0,): break

if len(winners)==32:
    # A universal return interval of length d is certified if every
    # forward cut intersects every backward cut at distances totalling d-1.
    up = [minima([data[t][2][c][1] for t,c in winners.items()])]
    dn = [minima([data[t][2][c][0] for t,c in winners.items()])]
    def meet(A,B): return all(x & y for x in A for y in B)
    for k in range(5):
        if k:
            if monotonic()-start>227 or max(len(up[-1]),len(dn[-1]))>1500: break
            up.append(step(up[-1],0))
            dn.append(step(dn[-1],32))
        print("anchor radius",k,"minima",len(up[k]),len(dn[k]),
              "universal intervals",
              [j+q+1 for j,q in ((k,k-1),(k,k)) if q>=0 and meet(up[j],dn[q])],
              flush=True)
        if (0,) in (up[k],dn[k]): break
```

