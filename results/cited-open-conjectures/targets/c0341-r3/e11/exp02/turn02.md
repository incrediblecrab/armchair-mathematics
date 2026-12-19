```python
import itertools, math, pickle, tempfile, time
from collections import Counter
from fractions import Fraction

import networkx as nx
import numpy as np
from scipy.optimize import linprog

with open("ico4_exact_55gu14yt.pkl","rb") as f:
    prev = pickle.load(f)
seed = "432434111134112233132212414344"
p = np.array(list(map(int,seed)),dtype=int)
old = prev[seed]
E = sorted(tuple(sorted(e)) for e in nx.icosahedral_graph().edges())
P = [3,27,24,26,4]
pent = sum(1<<i for i in P)
full = (1<<30)-1
order = [i for i in range(30) if i not in P]+P
tabs = [[sum((1<<order.index(5*j+b)) for b in range(5) if x>>b&1)
         for x in range(32)] for j in range(6)]
def pack(x):
    return sum(t[(x>>(5*j))&31] for j,t in enumerate(tabs))
def unpack(x):
    return sum(1<<e for j,e in enumerate(order) if x>>j&1)

# Each bit of each row is one concrete X; only the five allowed
# pentagon patterns are allocated, so there is no sampling or #SAT estimate.
L = 14
nlow = 1<<L
lm = nlow-1
hm = (1<<(25-L))-1
allrow = (1<<nlow)-1
lo = []
for i in range(L):
    n = 1<<i
    piece = (1<<n)-1
    length = 2*n
    while length<nlow:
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
        return False
    h,b = (v>>L)&hm,1<<(v&lm)
    if not a[h]&b:
        return False
    a[h] ^= b
    return True

for ev,od in old["clauses"]:
    remove_cube(ev,od)
eligible = count()
cuts = [sum((int(((m>>u)^(m>>v))&1)<<i) for i,(u,v) in enumerate(E))
        for m in range(0,4096,2)]
cut_count = sum(remove_point(c) for c in cuts)
overlap = sum(remove_point(x) for x in old["eligible"].tolist() if (x&pent).bit_count()==4)
novel = count()
assert novel == eligible-cut_count-overlap
print("exact four-of-five: total",5*2**25,"eligible",eligible,
      "eligible cuts",cut_count,"eligible prior two-defects",overlap,
      "new eligible noncuts",novel,flush=True)

masks = np.arange(4096,dtype=int)
V = ((masks[None,:]>>np.arange(12)[:,None])&1).astype(np.int8)
D = np.array([V[u]*(1-V[v]) for u,v in E],dtype=np.int8)
J = np.array([V[u]*V[v] for u,v in E],dtype=np.int8)
H = np.vstack((np.ones(4096,dtype=np.int8),V))

def verify(cert,k):
    den,ms,ds = cert
    assert den>0 and all(0<=m<4096 and n>0 for m,n in ms)
    assert sum(n for m,n in ms)==(2*k+1)*den
    assert all(sum(n for m,n in ms if m>>v&1)==k*den for v in range(12))
    assert ds==[sum(n for m,n in ms if (m>>u&1) and not (m>>v&1)) for u,v in E]

boxes = set()
for z,o,cert in old["laws3"]:
    verify(cert,3)
    den,ms,ds = cert
    assert all((int(pi)-1)*den<=d<=int(pi)*den for d,pi in zip(ds,p))
    assert z==sum(1<<i for i,d in enumerate(ds) if d<int(p[i])*den)
    assert o==sum(1<<i for i,d in enumerate(ds) if d>(int(p[i])-1)*den)
    for c in cuts:
        boxes.add((z & ~c,o & c))
for z,o in sorted(boxes,key=lambda box:(box[0]|box[1]).bit_count()):
    remove_cube(z,o)
postcut = count()
for z,o,cert in old["laws4"]:
    verify(cert,4)
    den,ms,ds = cert
    assert all((int(pi)-1)*den<=d<=(int(pi)+1)*den for d,pi in zip(ds,p))
    assert z==sum(1<<i for i,d in enumerate(ds) if d<int(p[i])*den)
    assert o==sum(1<<i for i,d in enumerate(ds) if d>int(p[i])*den)
    remove_cube(z,o)
postcache = count()
print("new noncuts: removed by seed/cut",novel-postcut,
      "then by prior target certificates",postcut-postcache,
      "remaining",postcache,flush=True)

rng = np.random.default_rng(41194)
def target(X):
    b = np.array([(X>>i)&1 for i in range(30)])
    q = p+b
    idx = np.flatnonzero(~J[q==5].any(axis=0))
    d = D[:,idx].astype(float)
    obj = (2*b-1)*rng.uniform(.8,1.2,30)
    res = linprog(np.einsum("i,ij->j",obj,d),A_ub=np.vstack((d,-d)),
                  b_ub=np.r_[q,1-q],A_eq=H[:,idx],b_eq=[9]+[4]*12,
                  bounds=(0,None),method="highs-ds")
    if not res.success:
        return None,("solver",res.status)
    pos = np.flatnonzero(res.x>1e-9)
    mass = [Fraction(float(res.x[j])).limit_denominator(10**7) for j in pos]
    den = math.lcm(*(f.denominator for f in mass))
    ms = [(int(idx[j]),int(f*den)) for j,f in zip(pos,mass)]
    ds = [sum(n for m,n in ms if (m>>u&1) and not (m>>v&1)) for u,v in E]
    cert = (den,ms,ds)
    try:
        verify(cert,4)
        assert all((int(qi)-1)*den<=t<=int(qi)*den for qi,t in zip(q,ds))
    except AssertionError:
        return None,("rational reconstruction",)
    z = sum(1<<i for i,t in enumerate(ds) if t<int(p[i])*den)
    o = sum(1<<i for i,t in enumerate(ds) if t>int(p[i])*den)
    assert not X&z and X&o==o
    return (z,o,cert),None

def pick():
    # Pick a concrete surviving assignment without expanding the bitsets.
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

newlaws,flags = [],[]
deadline = time.monotonic()+145
while time.monotonic()<deadline:
    X = pick()
    if X is None:
        break
    ans,err = target(X)
    if err:
        assert remove_point(X)
        flags.append((X,err))
        if len(flags)<=4:
            print("needs exact follow-up",X,err,flush=True)
        if len(flags)>=12:
            break
        continue
    z,o,cert = ans
    remove_cube(z,o)
    newlaws.append((X,z,o,cert))
    if len(newlaws)==1:
        print("first fresh direct certificate: X",X,"q",
              "".join(str(int(pi)+(X>>i&1)) for i,pi in enumerate(p)),
              "zero/one masks",z,o,"denominator and (mask,numerator)",cert[:2],flush=True)

left = count()
print("new direct certificates",len(newlaws),"by fixed-edge count",
      dict(Counter((z|o).bit_count() for _,z,o,_ in newlaws)),
      "newly covered",postcache-left-len(flags),"unpriced",left,"flags",flags,flush=True)
with tempfile.NamedTemporaryFile(prefix="ico4_pent_exact_",suffix=".pkl",dir=".",delete=False) as f:
    pickle.dump(dict(counts=(eligible,cut_count,overlap,novel,postcut,postcache,left),
                     newlaws=newlaws,flags=flags,rows=rows if left else None),f)
    print("artifact",f.name,flush=True)
```
