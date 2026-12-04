```python
from itertools import product
from functools import lru_cache
import numpy as np

# Try to extend the finite scans to all ranks. A run can be lengthened
# indefinitely if its path visits a state with a one-layer, degree-3 loop.
# Use exact Boolean supports: a bit is set iff its indexed count is positive.
alphabets = (
    ((1,0,0),(1,1,0),(1,0,1),(1,1,1)),
    ((1,0,0),(0,1,0),(0,0,1),(2,2,2)),
)
tables = [(h,m) for h in range(2) for m in product(range(6),repeat=4)
          if sum(m)==5]
n = len(tables)
T = np.zeros((n,6,9,9),dtype=np.uint8)
for j,(h,m) in enumerate(tables):
    for ns in product(*(range(v+1) for v in m)):
        x,y,z = (sum(c*g[t] for c,g in zip(ns,alphabets[h]))%3 for t in range(3))
        for b in range(3):
            T[j,sum(ns),3*((-x)%3)+b,3*((b+y)%3)+z] = 1

loops = np.diagonal(T[:,3],axis1=1,axis2=2).copy()
I = np.broadcast_to(np.eye(9,dtype=np.uint8),(n,1,9,9)).copy()
P,M = [I],[I & loops[:,None,None,:]]
def extend(A):
    Y = np.zeros((n,A.shape[1]+5,9,9),dtype=np.uint8)
    for l in range(6):
        Y[:,l:l+A.shape[1]] |= (A @ T[:,l:l+1]) != 0
    return Y

def pack(A):
    return [int.from_bytes(row.tobytes(),"little")
            for row in np.packbits(A.reshape(n,-1),axis=1)]

@lru_cache(None)
def missing(a,b,mark_a,mark_b):
    k = 3*(a+b)
    lo,hi = max(0,k-5*b),min(k,5*a)
    X = pack((M if mark_a else P)[a][:,lo:hi+1])
    Y = pack((M if mark_b else P)[b][:,k-hi:k-lo+1][:,::-1].swapaxes(2,3))
    return sum(not (x&y) for x in X for y in Y)

for B in range(1,17):
    P.append(extend(P[-1]))
    M.append(extend(M[-1]) | (P[-1] & loops[:,None,None,:]))
    if B<4:
        continue
    short = sum(missing(a,b,False,False) for a in range(1,B)
                for b in range(1,a+1) if a+b>=4)
    one = [missing(B,b,True,False) for b in range(1,B)]
    both = missing(B,B,True,True)
    print("two-run cap",B,"uncovered short/short",short,
          "long/short by short length",one,"long/long",both,flush=True)
    if short+sum(one)+both == 0:
        print("ALL two-run ranks r>=4 certified: cap each run at",B,
              "and insert one degree-3 self-loop per extra layer in its run.",flush=True)
        break

# For the three other alphabets try a stronger test than periodic sampling.
# A neutral block has an exact target-length selection whose sum is zero
# even on an OPEN strip, so neutral blocks may be concatenated in any order.
# Allow cumulative length deviations within [-3,3] at layer/cell boundaries.
masks = [(0,2,3,4,7),(0,2,3,5,6),(1,2,3,4,6)]
square = [[(1,)+(tuple((t>>h)&1 for h in range(3))) for t in mask] for mask in masks]
cells = [
    [(0,0,1,2)]*2+[(1,2,0,2)]*2+[(2,2,1,1)]+[(0,2,1,1)]*5,
    [(0,0,2,1)]*2+[(1,0,1,0)]*2+[(2,1,1,2),(0,0,0,1),(0,0,0,1)]+[(0,2,2,0)]*3,
    [(0,0,0,0)]*2+[(1,2,0,2)]*2+[(2,1,0,0)]+[(0,0,1,0)]*4+[(0,1,0,0)],
]
atoms = [
    [(0,0,0,7),(0,0,3,0),(0,7,0,0),(1,0,0,7),(7,1,5,2)],
    [(0,0,0,7),(0,0,3,0),(0,7,0,0),(1,1,5,4),(7,0,0,5)],
    [(0,0,3,0),(0,5,0,6),(0,6,0,5),(3,0,0,0),(5,5,5,5)],
]

def options(terms,q,private):
    D = {(0,(0,)*len(terms[0]))}
    for g in terms:
        D |= {(l+1,tuple((x+y)%q for x,y in zip(v,g))) for l,v in D}
    if private:
        return {(l,v[1:]) for l,v in D if v[0]==0}
    return D

def adjacency(opts,q,w,quota,B):
    boundary = q**w
    F = [0]*((2*B+1)*boundary)
    R = F.copy()
    for l,v in opts:
        shift = l-quota
        if abs(shift)>2*B:
            continue
        for tail in product(range(q),repeat=w-1):
            s = (-v[0])%q
            for x in tail:
                s = s*q+x
            t = 0
            for x,y in zip(tail+(0,),v[1:]):
                t = t*q+(x+y)%q
            for d in range(max(0,-shift),min(2*B,2*B-shift)+1):
                a,b = d*boundary+s,(d+shift)*boundary+t
                F[a] |= 1<<b
                R[b] |= 1<<a
    return F,R

def image(mask,rows):
    result = 0
    while mask:
        bit = mask & -mask
        result |= rows[bit.bit_length()-1]
        mask ^= bit
    return result

def fronts(maps,start):
    # Keep multiplicities of identical reachable sets to count labelled words.
    layers = [{start:1}]
    for _ in range(5):
        new = {}
        for mask,nword in layers[-1].items():
            for rows in maps:
                nxt = image(mask,rows)
                new[nxt] = new.get(nxt,0)+nword
        layers.append(new)
    return layers

for name,q,w,quota,private,words in (
    ("squarefree",3,3,3,False,square),
    ("private (one cell = rank two)",3,2,6,True,cells),
    ("C8",8,3,8,False,[a*3 for a in atoms]),
):
    B = 3
    F,R = zip(*(adjacency(options(W,q,private),q,w,quota,B) for W in words))
    start = 1<<(B*q**w)
    L,H = fronts(F,start),fronts(R,start)
    good,bad = [],[]
    for d in range(1,11):
        a,b = d//2,d-d//2
        assert sum(L[a].values())*sum(H[b].values())==3**d
        miss = sum(na*nb for x,na in L[a].items() for y,nb in H[b].items()
                   if not x&y)
        bad.append(miss)
        if miss==0:
            good.append(d)
    print(name,"words without a bounded-slack neutral selection by length 1..10",
          bad,"universal block lengths",good,flush=True)
    if good:
        ok = [True]
        for d in range(1,201):
            ok.append(any(d>=t and ok[d-t] for t in good))
        c = next((i for i in range(1,201-min(good))
                  if all(ok[i:i+min(good)])),None)
        print(name,"all labelled words certified at every block count >=",c,
              "by concatenation" if c is not None else "(no conductor found)",flush=True)
```
