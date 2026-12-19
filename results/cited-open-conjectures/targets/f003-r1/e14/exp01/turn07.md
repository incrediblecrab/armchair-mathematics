```python
from collections import Counter, deque
from itertools import combinations
from math import gcd, lcm
from pathlib import Path
from tempfile import NamedTemporaryFile
import numpy as np

# Build the Fi23 Fischer permutation domain from the four verified S12
# orbits. The aim is to compute ambient fusion by conjugation rather than
# identifying classes from coincident fixed-point counts.
def mask(B):
    return sum(1 << x for x in B)

def transmask(x, i):
    return x ^ ((3 << i) if ((x >> i) ^ (x >> (i+1))) & 1 else 0)

sm = [[transmask(x,i) for x in range(4096)] for i in range(11)]

# Witt design: extend the 66-block M11 orbit of pentads by complements.
g1 = tuple(range(1,11))+(0,11)
g2 = list(range(12))
for cyc in [(2,6,10,7),(3,9,4,5)]:
    for x,y in zip(cyc,cyc[1:]+cyc[:1]): g2[x]=y
def pent_orbit(B):
    S={B}; todo=[B]
    while todo:
        b=todo.pop()
        for g in (g1,g2):
            c=tuple(sorted(g[x] for x in b))
            if c not in S: S.add(c); todo.append(c)
    return S
pentads=set(combinations(range(11),5))
while pentads:
    O=pent_orbit(min(pentads))
    if len(O)==66: break
    pentads-=O
assert len(O)==66
half=[2048+mask(b) for b in O]
witt=tuple(sorted(half+[4095^b for b in half]))
assert all(sum(b & t==t for b in witt)==1 for A in combinations(range(12),5)
           for t in [mask(A)])

def orbit_action(base, move):
    at={base:0}; pts=[base]; rows=[]
    for p in pts:
        row=[]
        for i in range(11):
            q=move(p,i)
            if q not in at: at[q]=len(pts); pts.append(q)
            row.append(at[q])
        rows.append(row)
    return np.array(rows,dtype=np.int32).T, pts

def collection(p,i):
    a=sm[i]
    return tuple(sorted(a[b] for b in p))

def matching(p,i):
    blocks,orient=p
    a=[sm[i][b] for b in blocks]
    inv=sum(x>y for j,x in enumerate(a) for y in a[j+1:])
    return (tuple(sorted(a)),orient^(inv%2))

spec=[(3,lambda b,i:sm[i][b]),((15,240,3840),collection),
      ((tuple(3<<(2*j) for j in range(6)),0),matching),(witt,collection)]
offset=0; pieces=[]
for j,(base,move) in enumerate(spec):
    arr,pts=orbit_action(base,move)
    if j==0: internal={b:k for k,b in enumerate(pts)}
    if j==1: triad=offset
    assert len(pts)==[66,5775,20790,5040][j]
    pieces.append(arr+offset); offset+=len(pts)
S=np.concatenate(pieces,axis=1)
d=S.shape[1]; ix=np.arange(d,dtype=np.int32)
assert all(np.array_equal(a[a],ix) for a in S)
def swapword(i,j):
    return list(range(i,j))+list(reversed(range(i,j-1)))
def evalword(word):
    a=ix
    for i in word: a=S[i,a]
    return a
hwords=[[i] for i in (0,1,2,4,5,6,8,9,10)]
for i in [0,4]:
    hwords.append(sum((swapword(i+k,i+4+k) for k in range(4)),[]))
H=np.array([evalword(w) for w in hwords])
assert np.all(H[:,triad]==triad)
A=S[3]
assert A[triad]!=triad

def orbits(gens):
    oid=np.full(d,-1,np.int32)
    reps=[]; layers=[]
    for r in range(d):
        if oid[r]>=0: continue
        j=len(reps); reps.append(r); oid[r]=j
        cur=np.array([r],np.int32)
        lev=[]
        while len(cur):
            targets=gens[:,cur].ravel()
            edges=np.flatnonzero(oid[targets]<0)
            nxt,ii=np.unique(targets[edges],return_index=True)
            if not len(nxt): break
            picked=edges[ii]
            lev.append((nxt,cur[picked%len(cur)],picked//len(cur)))
            oid[nxt]=j; cur=nxt
        layers.append(lev)
    return oid,reps,layers

oid,reps,layers=orbits(H)
sizes=np.bincount(oid)
print("Triad stabilizer H: #orbits, orbit-size distribution:",
      len(reps),sorted(Counter(map(int,sizes)).items()))

# Enumerate H on the twelve letters. Record h(r) only for one r per
# orbit, so all stabilizers are obtained without a permutation-group
# package. Use them to bound the possible images under conjugation by t.
small=[]
for w in hwords:
    a=list(range(12))
    for i in w: a=[i+1 if x==i else i if x==i+1 else x for x in a]
    small.append(bytes(a))
tables=[bytes(list(g)+list(range(12,256))) for g in small]
e=bytes(range(12)); elements=[e]; seen={e}
par=[-1]; step=[-1]
images=np.empty((82944,len(reps)),np.int32)
images[0]=reps
for j,p in enumerate(elements):
    for k,tr in enumerate(tables):
        q=p.translate(tr)
        if q in seen: continue
        v=len(elements); elements.append(q); seen.add(q); par.append(j); step.append(k)
        images[v]=H[k,images[j]]
assert len(elements)==82944

def word(j):
    w=[]
    while j:
        w.append(step[j]); j=par[j]
    return w[::-1]

rng=np.random.default_rng(20261203)
# eq[r] contains every possible H-equivariant image of r, with *exact*
# equality of stabilizers checked by propagating along the H-Schreier
# tree and verifying every generator edge.
eq=[]
for j,r in enumerate(reps):
    cand=np.flatnonzero(sizes[oid]==sizes[j])
    stab=np.flatnonzero(images[:,j]==r)
    assert len(stab)*sizes[j]==82944
    for h in rng.choice(stab,size=min(len(stab),32),replace=False):
        a=cand
        for k in word(int(h)): a=H[k,a]
        cand=cand[a==cand]
    ok=[]
    pts=np.flatnonzero(oid==j)
    m=np.empty(d,np.int32)
    for q in cand:
        m[r]=q
        for nxt,prev,k in layers[j]: m[nxt]=H[k,m[prev]]
        if all(np.array_equal(m[g[pts]],g[m[pts]]) for g in H): ok.append(int(q))
    assert r in ok
    eq.append(ok)
print("Exact equivariant-image counts: min, max, total directed templates:",
      min(map(len,eq)),max(map(len,eq)),sum(map(len,eq)))

# C_H(A) acts on the braid constraint tAt=AtA. Closing that constraint
# need only be done at one representative per C_H(A)-orbit.
cw=[[0],[1],[5],[6],[8],[9],[10]]
cw.append(swapword(0,5)+swapword(1,6)+swapword(2,7)+swapword(3,4))
J=np.array([evalword(w) for w in cw])
assert all(np.array_equal(g[A],A[g]) and g[triad]==triad for g in J)
_,checks,_=orbits(J)
# Store only derived permutation data for the next exact constraint solve.
starts=np.cumsum([0]+[len(q) for q in eq],dtype=np.int32)
with NamedTemporaryFile(prefix="fi23-fusion-",suffix=".npz",dir=Path.cwd(),delete=False) as f:
    np.savez_compressed(f,S=S,H=H,reps=np.asarray(reps),oid=oid,
                        starts=starts,eq=np.concatenate(eq),checks=np.array(checks),
                        triad=triad,internal=np.array(sorted(internal.items())))
    print("Computed dataset:",f.name)
print("Braid constraints need",len(checks),"point representatives instead of",d)
print("Anchors: t fixes",triad,"and sends internal (4,5), index",
      internal[(1<<3)|(1<<4)],"to triad index",int(A[triad]))
```
