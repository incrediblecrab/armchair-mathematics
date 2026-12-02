```python
from itertools import combinations, product
from collections import Counter, defaultdict
from math import comb
import numpy as np

hex2 = [(1,0),(1,1),(0,1),(-1,0),(-1,-1),(0,-1)]
P = [(*u,0,0,0,0) for u in hex2] + [(0,0,*u,0,0) for u in hex2]
P += [(0,0,0,0,1,0),(0,0,0,0,0,1),(-2,-2,0,0,-1,-1)]
V = np.array([(*p,1) for p in P], dtype=np.int64).T
N = V.shape[1]

# Every pair involving a triangle vertex has a unique sum at degree two,
# even after projecting away height (distinct height copies over 0 must
# then be distinguished by height). Check the four possible projections.
Dxy = [(0,0),(1,0),(0,1),(-1,-1)]
pairs = list(combinations(range(4),2)) + [(i,i) for i in range(4)]
assert len({tuple(Dxy[i][k]+Dxy[j][k] for k in range(2))
            for i,j in pairs}) == len(pairs)
print("triangle vertices forced adjacent to every other lattice vertex: 3",flush=True)

# Exact maximal minors by Laplace expansion. Build the oriented circuits
# of each 9-subset from the 8-minors, then select the lexicographic
# pulling triangulation, with symbolic weights -epsilon**i.
S0 = [()]
val = np.array([1],dtype=np.int64)
for r in range(1,9):
    S = list(combinations(range(N),r))
    ix = {s:i for i,s in enumerate(S0)}
    sub = np.array([[ix[s[:j]+s[j+1:]] for j in range(r)] for s in S])
    arr = np.array(S)
    cof = val[sub] * np.array([(-1)**(r-1+j) for j in range(r)])
    S0 = S
    if r < 8:
        val = (cof * V[r-1,arr]).sum(axis=1)
B = arr
S9 = list(combinations(range(N),9))
ix = {s:i for i,s in enumerate(S0)}
drop = np.array([[ix[s[:j]+s[j+1:]] for j in range(9)] for s in S9])
alts = np.array([(-1)**j for j in range(9)])
rows = np.arange(len(drop))
I8 = np.eye(8,dtype=np.int64)

def orbit(m,first):
    transforms = [(1,0),(-1,2)] if first else list(product([1,-1],range(6)))
    return {sum(((m>>i)&1)<<((a*i+b)%6) for i in range(6))
            for a,b in transforms}
def classes(first):
    return [(m,len(o)) for m in range(64) if m==min(o:=orbit(m,first))]

# Each half-open simplex has b zero-colored and 8-b one-colored rays.
# A box point of bidegree (l,j) contributes to layer j' of dilation l'+j'
# via independent weak compositions among those two sets of rays.
def wc(t,n):
    return comb(t+n-1,n-1) if t>=0 and n else int(t==0)
layers = [(k-j,j) for k in range(8) for j in range(k+1)]
kernel = np.array([[[[wc(u-l,b)*wc(v-j,8-b) for u,v in layers]
                     for j in range(8)] for l in range(8)] for b in range(9)])
def count(m,n):
    h = np.array([(m>>i)&1 for i in range(6)]+[(n>>i)&1 for i in range(6)]+[1,0,0])
    W = np.vstack((V,h))
    det = (cof*h[B]).sum(axis=1)
    c = det[drop]*alts
    pivot = c[rows,(c!=0).argmax(axis=1)]
    bad = np.unique(drop[c*pivot[:,None]>0])
    live = det!=0
    live[bad] = False
    bases = B[live]
    den = np.abs(det[live])
    mats = W.T[bases].transpose(0,2,1)
    adj = np.rint(np.linalg.inv(mats)*den[:,None,None]).astype(np.int64)
    assert np.all(adj@mats == den[:,None,None]*I8)
    co = adj@W
    # q=sum_i epsilon**i W_i is interior and misses all facet spans.
    op = np.take_along_axis(co,(co!=0).argmax(axis=2)[:,:,None],axis=2)[:,:,0]<0
    bits = h[bases]
    b = 8-bits.sum(axis=1)
    box = np.zeros((9,8,8),dtype=np.int64)
    unit = den==1
    j0 = (op[unit]*bits[unit]).sum(axis=1)
    np.add.at(box,(b[unit],op[unit].sum(axis=1)-j0,j0),1)
    for i in np.flatnonzero(~unit):
        d = int(den[i])
        gens = adj[i].T % d
        # The residues of adj*z modulo d form a group of order d.
        reps = np.zeros((1,8),dtype=np.int64)
        for g in gens:
            if np.any(g) and not np.any(np.all(reps==g,axis=1)):
                reps = np.unique(((reps[:,None,:]+np.arange(d)[None,:,None]*g)%d
                                  ).reshape(-1,8),axis=0)
            if len(reps)==d:
                break
        assert len(reps)==d
        nums = reps + d*((reps==0)&op[i])
        j = nums@bits[i]
        l = nums.sum(axis=1)-j
        assert not np.any(j%d) and not np.any(l%d)
        np.add.at(box,(np.full(d,b[i]),l//d,j//d),1)
    pts = box.ravel()@kernel.reshape(-1,len(layers))
    L = tuple(sum(int(x) for x,(l,j) in zip(pts,layers) if l+j==k) for k in range(8))
    H = [sum((-1)**a*comb(8,a)*L[k-a] for a in range(k+1)) for k in range(8)]
    assert sum(H)==sum(den) and min(H)>=0
    while H[-1]==0:
        H.pop()
    return tuple(H), L, tuple(map(int,pts))

def gamma(H):
    s = len(H)-1
    G = []
    for i in range(s//2+1):
        G.append(H[i]-sum(comb(s-2*a,i-a)*x for a,x in enumerate(G)))
    return tuple(G)

tot = Counter()
pal = Counter()
nonpal_deg = Counter()
neg = defaultdict(list)
examples = {}
for m,wm in classes(True):
    for n,wn in classes(False):
        H,L,pts = count(m,n)
        w = wm*wn
        tot["classes"]+=1
        tot["assignments"]+=w
        if H!=H[::-1]:
            nonpal_deg[len(H)-1]+=w
            continue
        G = gamma(H)
        pal[(len(H)-1,G)]+=w
        if min(G)<0:
            neg[G].append((m,n,w))
            examples.setdefault(G,(m,n,H,L,pts))
print("scope",dict(tot),"nonpalindromic by degree",sorted(nonpal_deg.items()))
print("palindromic by (degree,gamma), with multiplicity",sorted(pal.items()))
for G,reps in neg.items():
    print("negative",G,"number of orbit reps",len(reps),"first 18",reps[:18])
    print("exact example (m,n,H,L,layer counts in increasing k then j)",examples[G])
```
