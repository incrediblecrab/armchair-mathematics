```python
import itertools, math, time
from collections import Counter
from fractions import Fraction

import networkx as nx
import numpy as np
from scipy.optimize import linprog

# Self-contained: no files from earlier runs.
seed = "432434111134112233132212414344"
p = list(map(int, seed))
G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
ei = {e:i for i,e in enumerate(E)}
P = [3,27,24,26,4]
pent = sum(1 << i for i in P)

clauses = set()
for root in range(12):
    def dfs(u, second, seen, length, ev, od):
        for v in G[u]:
            if v < root or (v != root and seen >> v & 1):
                continue
            i = ei[tuple(sorted((u,v)))]
            for n,a,b in ((2*p[i],ev | (1<<i),od),(9-2*p[i],ev,od | (1<<i))):
                t = length+n
                if t > 9:
                    continue
                if v == root:
                    if 0 <= second < u and t % 2:
                        assert t == 9 and not a&b
                        clauses.add((a,b))
                elif t < 9:
                    dfs(v,v if second < 0 else second,seen | (1<<v),t,a,b)
    dfs(root,-1,1<<root,0,0,0)
assert len(clauses) == 36

# Pack the five pentagon edges last. Each bit in rows is one explicit X.
order = [i for i in range(30) if i not in P]+P
lut = [[sum(1<<order.index(5*j+b) for b in range(5) if x>>b&1)
        for x in range(32)] for j in range(6)]
def pack(x):
    return sum(t[(x>>(5*j))&31] for j,t in enumerate(lut))
def unpack(x):
    return sum(1<<e for j,e in enumerate(order) if x>>j&1)

L = 14
nlow = 1<<L
lm,hm = nlow-1,(1<<(25-L))-1
allrow = (1<<nlow)-1
lo = []
for i in range(L):
    n = 1<<i
    piece = (1<<n)-1
    length = 2*n
    while length < nlow:
        piece |= piece<<length
        length *= 2
    lo.append((piece,allrow^piece))
rows = {31^(1<<j): [allrow]*(hm+1) for j in range(5)}
def count():
    return sum(r.bit_count() for a in rows.values() for r in a)
def remove_cube(z,o):
    assert not z&o
    z,o = pack(z),pack(o)
    zp,op = z>>25,o>>25
    targets = [a for v,a in rows.items() if not (v&zp) and (v&op)==op]
    if not targets:
        return
    lowfixed = (z|o)&lm
    match = allrow
    while lowfixed:
        b = lowfixed & -lowfixed
        match &= lo[b.bit_length()-1][int(bool(b&o))]
        lowfixed ^= b
    keep = allrow^match
    forced = (o>>L)&hm
    free = hm & ~((z|o)>>L)
    s = free
    while True:
        h = s|forced
        for a in targets:
            a[h] &= keep
        if not s:
            break
        s = (s-1)&free
def remove_point(x):
    v = pack(x)
    a = rows.get(v>>25)
    if a is None:
        return 0
    h,b = (v>>L)&hm,1<<(v&lm)
    if not a[h]&b:
        return 0
    a[h] ^= b
    return 1

for ev,od in clauses:
    remove_cube(ev,od)
eligible = count()
cuts = [sum((int(((m>>u)^(m>>v))&1)<<i) for i,(u,v) in enumerate(E))
        for m in range(0,4096,2)]
cut_count = sum(remove_point(c) for c in cuts)
faces = [s for s in itertools.combinations(range(12),3)
         if all(G.has_edge(u,v) for u,v in itertools.combinations(s,2))]
dual = nx.Graph()
for a,b in itertools.combinations(range(len(faces)),2):
    edge = tuple(sorted(set(faces[a]) & set(faces[b])))
    if len(edge)==2:
        dual.add_edge(a,b,idx=ei[edge])
overlap = 0
for a,b in itertools.combinations(range(len(faces)),2):
    path = nx.shortest_path(dual,a,b)
    if len(path)>=4:
        rep = sum(1<<dual[u][v]["idx"] for u,v in zip(path,path[1:]))
        overlap += sum(remove_point(x) for c in cuts if ((x:=c^rep)&pent).bit_count()==4)
novel = count()
assert novel == eligible-cut_count-overlap
print("four-of-five assignments",5*2**25,"eligible",eligible,"eligible cuts",cut_count,
      "eligible previous two-defects",overlap,"new eligible noncuts",novel,flush=True)

masks = np.arange(4096,dtype=int)
V = ((masks[None,:]>>np.arange(12)[:,None])&1).astype(np.int8)
D = np.array([V[u]*(1-V[v]) for u,v in E],dtype=np.int8)
J = np.array([V[u]*V[v] for u,v in E],dtype=np.int8)
H = np.vstack((np.ones(4096,dtype=np.int8),V))

def law(q,k,obj):
    q = np.asarray(q,dtype=int)
    idx = np.flatnonzero(~J[q==k+1].any(axis=0))
    d = D[:,idx].astype(float)
    res = linprog(np.einsum("i,ij->j",obj,d),A_ub=np.vstack((d,-d)),
                  b_ub=np.r_[q,1-q],A_eq=H[:,idx],b_eq=[2*k+1]+[k]*12,
                  bounds=(0,None),method="highs-ds")
    if not res.success:
        return None,("solver",res.status)
    pos = np.flatnonzero(res.x>1e-9)
    mass = [Fraction(float(res.x[j])).limit_denominator(10**7) for j in pos]
    den = math.lcm(*(f.denominator for f in mass))
    ms = [(int(idx[j]),int(f*den)) for j,f in zip(pos,mass)]
    ds = [sum(n for m,n in ms if (m>>u&1) and not (m>>v&1)) for u,v in E]
    if not (all(n>0 for m,n in ms) and sum(n for m,n in ms)==(2*k+1)*den
            and all(sum(n for m,n in ms if m>>v&1)==k*den for v in range(12))
            and all((int(qi)-1)*den<=d<=int(qi)*den for d,qi in zip(ds,q))):
        return None,("rational reconstruction",)
    return (den,ms,ds),None

rng = np.random.default_rng(41193)
boxes = set()
for j in range(12):
    cert,err = law(p,3,rng.uniform(-1,1,30))
    if err:
        print("unused seed law",err,flush=True)
        continue
    den,ms,ds = cert
    low = sum(1<<i for i,d in enumerate(ds) if d<p[i]*den)
    high = sum(1<<i for i,d in enumerate(ds) if d>(p[i]-1)*den)
    for c in cuts:
        boxes.add((low & ~c,high & c))
for z,o in sorted(boxes,key=lambda box:(box[0]|box[1]).bit_count()):
    remove_cube(z,o)
postcut = count()
print("certified seed/cut reductions",novel-postcut,"uncovered",postcut,flush=True)

rng = np.random.default_rng(41194)
def pick():
    for pp in rng.permutation(list(rows)):
        a = rows[int(pp)]
        h0 = int(rng.integers(len(a)))
        for j in range(len(a)):
            h = (h0+j)&hm
            r = a[h]
            if r:
                shift = int(rng.integers(nlow))
                t = r>>shift
                low = shift+(t&-t).bit_length()-1 if t else (r&-r).bit_length()-1
                return unpack((int(pp)<<25)|(h<<L)|low)
    return None

flags, law_hist = [], Counter()
first = None
deadline = time.monotonic()+180
while time.monotonic()<deadline:
    X = pick()
    if X is None:
        break
    bits = np.array([(X>>i)&1 for i in range(30)])
    q = np.asarray(p)+bits
    cert,err = law(q,4,(2*bits-1)*rng.uniform(.8,1.2,30))
    if err:
        assert remove_point(X)
        flags.append((X,err))
        if len(flags)>=8:
            break
        continue
    den,ms,ds = cert
    z = sum(1<<i for i,d in enumerate(ds) if d<p[i]*den)
    o = sum(1<<i for i,d in enumerate(ds) if d>p[i]*den)
    assert not X&z and X&o==o
    remove_cube(z,o)
    law_hist[(z|o).bit_count()] += 1
    if first is None:
        first = X
        print("example: X edges",[i for i in range(30) if X>>i&1],
              "q","".join(map(str,q.tolist())),"zero/one masks",z,o,
              "denominator",den,"(mask,numerator)",ms,flush=True)
left = count()
print("directly covered",postcut-left-len(flags),"target laws by fixed-edge count",
      dict(law_hist),"unpriced",left,"unresolved solver or exact checks",flags,flush=True)
```
