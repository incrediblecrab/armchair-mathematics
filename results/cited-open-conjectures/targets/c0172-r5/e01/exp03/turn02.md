```python
from itertools import product, permutations
from collections import Counter
import numpy as np
import time

start = time.monotonic()
C = range(4)
bit = [1 << i for i in C]
cap = [15 if s.bit_count() >= 3 else s for s in range(16)]
M = [s for s in range(1,16) if cap[s] == s]
rows = [(a,b,m,n) for a,b in product(C,repeat=2) for m in M if m&bit[b]
        for n in M if n&bit[a]]
per = list(permutations(C))
pm = [[sum(bit[p[i]] for i in C if s&bit[i]) for s in range(16)] for p in per]
def canon(r):
    a,b,m,n = r
    return min((p[a],p[b],q[m],q[n]) for p,q in zip(per,pm))
cs = list(map(canon,rows))
reps = sorted(set(cs))
idx = dict(zip(rows,map(reps.index,cs)))
assert len(reps) == 27
def encode(rs):
    return sum(1<<k for k in {idx[r] for r in rs})
def rev(t):
    return encode((b,a,n,m) for (a,b,m,n),k in idx.items() if t>>k&1)
bare = encode((a,b,bit[b],bit[a]) for a,b in product(C,repeat=2))
ear = encode((a,b,bit[b]|bit[c],bit[a]|bit[c]) for a,b,c in product(C,repeat=3) if a!=b)
trees = {bare:"edge",ear:"ear"}
fan_tables = {}
def record(n,port,rs):
    t = encode(rs)
    fan_tables[n,port] = t
    trees.setdefault(t,("fan",n,port))
    trees.setdefault(rev(t),("reversed fan",n,port))
    return t

# P_n plus two universal poles. Try both conventions for a double fan:
# poles adjacent (root on pole chord or on a pole-to-path-end edge)
# and poles nonadjacent (root on a perimeter edge). The far end of P_n
# always has three neighbors and is forgotten, forcing unequal poles.
# Normalize their colors to 0,1. The mask is over all path colors.
S = frozenset((f,g,f,g,cap[bit[f]|bit[g]]) for f,g in product(C,repeat=2))
seen = {}
n = 2
while (min(n,3),S) not in seen:
    seen[min(n,3),S] = n
    ab,side0,side1 = set(),set(),set()
    for f,g,prev,last,s in S:
        if prev < 2:  # last path vertex needs 3 colors
            continue
        if g >= 2:    # first path vertex is forgotten for the pole-chord port
            ab.add((0,1,cap[s|2],cap[s|1]))
        for adj,out in [(0,side0),(1,side1)]:
            if (s | adj).bit_count() >= min(n+adj,3):  # forgotten pole 1
                out.add((0,f,cap[s|(2 if adj else 0)],cap[3|bit[g]]))
    tabs = [record(n,p,rs) for p,rs in zip(("pole-chord","perimeter-open","perimeter-closed"),
                                            (ab,side0,side1))]
    print("path vertices",n,"prefix states",len(S),"three whole fan tables",*map(hex,tabs))
    S = frozenset((f,g,last,c,cap[s|bit[c]]) for f,g,prev,last,s in S for c in C
                  if (3|bit[prev]|bit[c]).bit_count() >= 3)
    n += 1
print("exact transfer repeats at",n,"from",seen[min(n,3),S],flush=True)

# Independent enumeration for short fans, including the degree-two poles
# of the open diamond. Do not compare endpoint colors to their own masks.
for k in range(2,min(n,6)):
    for adj,port in [(1,"pole-chord"),(0,"perimeter-open"),(1,"perimeter-closed")]:
        N = [set() for _ in range(k+2)]
        edges = [(p,i) for p in (0,1) for i in range(2,k+2)]
        edges += [(i,i+1) for i in range(2,k+1)] + ([(0,1)] if adj else [])
        for i,j in edges:
            N[i].add(j); N[j].add(i)
        x,y = (0,1) if port=="pole-chord" else (0,2)
        out = set()
        for col in product(C,repeat=k+2):
            sets = [{col[j] for j in v} for v in N]
            if all(len(sets[i])>=min(len(N[i]),3) for i in range(k+2) if i not in (x,y)):
                out.add((col[x],col[y],cap[sum(bit[j] for j in sets[x])],
                                       cap[sum(bit[j] for j in sets[y])]))
        assert encode(out)==fan_tables[k,port],(k,port)
print("short fan brute checks passed; distinct seed tables",len(trees),flush=True)

# Chord-tree join: triangle a-c-b with child tables on a-c and c-b,
# forgetting c. In a nontrivial disk each terminal has degree >=2.
# Thus deg(c)=2 precisely if both children are bare.
raw = [[0]*27 for _ in reps]
by_a = [[(b,m,n,idx[a,b,m,n]) for x,b,m,n in rows if x==a] for a in C]
for a,c,m,n1 in rows:
    i = idx[a,c,m,n1]
    for b,n2,p,j in by_a[c]:
        if (n1|n2).bit_count() >= 3:
            raw[i][j] |= 1<<idx[a,b,cap[m|bit[b]],cap[p|bit[a]]]
def triangle_left(t):
    h = [0]*27
    for i in range(27):
        if t>>i&1:
            h = [u|v for u,v in zip(h,raw[i])]
    lk = np.zeros((3,512),dtype=np.uint32)
    for k in range(3):
        for j in range(9):
            b = 1<<j
            lk[k,b:b+b] = lk[k,:b] | h[9*k+j]
    return lk
def apply(lk,us):
    return lk[0,us&511] | lk[1,(us>>9)&511] | lk[2,us>>18]
done = 0
while True:
    ts = list(trees)
    us = np.array(ts,dtype=np.uint32)
    for i,t in enumerate(ts):
        res = apply(triangle_left(t),us)
        if t==bare: res[ts.index(bare)] = ear
        for v,j in zip(*np.unique(res,return_index=True)):
            trees.setdefault(int(v),("triangle",t,ts[int(j)]))
    print("binary chord closure",len(ts),"->",len(trees),flush=True)
    if len(ts)==len(trees):
        done = 1
        break
    if len(trees)>8000 or time.monotonic()-start>210:
        print("closure limit")
        break
diff = sum(1<<i for i,(a,b,m,n) in enumerate(reps) if a!=b)
eq = ((1<<27)-1)^diff
print("branch tables by possible endpoint equality/difference",
      dict(Counter((bool(t&eq),bool(t&diff)) for t in trees)))
print("table cardinality histogram",dict(sorted(Counter(t.bit_count() for t in trees).items())))
print("seed and derived tables (hex), one witness per table, first 100:")
for t,d in list(trees.items())[:100]:
    print(hex(t),d if d[0]!="triangle" else (d[0],hex(d[1]),hex(d[2])))

# Octahedron = K_{2,2,2}, parts {0,3},{1,4},{2,5}. Test a fixed
# coloring of all six vertices before extending independently on its
# outer triangle 0,1,2. A positive compatibility result is exact.
col = (0,1,2,3,3,3)
N = [[j for j in range(6) if j%3!=i%3] for i in range(6)]
counts = [len({col[j] for j in nb}) for nb in N]
assert min(counts)>=3
if all(t&diff for t in trees):
    print("octahedron accepts all",len(trees)**3,"ordered outer-triangle assignments;",
          "core neighborhood counts",counts,"branch closure complete",bool(done))
else:
    print("fixed core witness insufficient", [hex(t) for t in trees if not(t&diff)])
```


