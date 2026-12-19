```python
from itertools import combinations, permutations, groupby
from collections import deque
from fractions import Fraction
from math import lcm, gcd
from functools import reduce
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, vstack

# Reconstruct the OM(4,8) mutation graph modulo relabeling, reorientation
# and global sign, since no catalogue file was present. Keep the two
# dual classes separate unless they really are reorientation-isomorphic.
start = monotonic()
E = tuple(range(8))
B = list(combinations(E,4))
ix = {b:i for i,b in enumerate(B)}
inc = np.array([[i in b for i in E] for b in B], dtype=np.int16)
def par(s):
    return sum(a>b for i,a in enumerate(s) for b in s[i+1:])%2
terms, offsets, fixed, involved = [], [], [], []
occ = [[] for _ in B]
for S in combinations(E,2):
    for a,b,c,d in combinations(sorted(set(E)-set(S)),4):
        row,sg = [],[]
        for u,v,w,x,h in [(a,b,c,d,0),(a,c,b,d,1),(a,d,b,c,0)]:
            j,k = ix[tuple(sorted(S+(u,v)))],ix[tuple(sorted(S+(w,x)))]
            occ[j].append(3*len(terms)+len(row))
            occ[k].append(3*len(terms)+len(row))
            row.append((j,k))
            sg.append(h^par(S+(u,v))^par(S+(w,x)))
        terms.append(row); offsets.append(sg)
        fixed.append(S); involved.append(S+(a,b,c,d))
terms = np.array(terms, dtype=np.intp)
offsets = np.array(offsets, dtype=np.uint8)
left,right = terms[:,:,0].copy(),terms[:,:,1].copy()
minorocc = np.array([[[k for k in o if i in fixed[k//3] or i not in involved[k//3]]
                      for o in occ] for i in E],dtype=np.intp)
occ = np.array(occ,dtype=np.intp)

def grassmann(x):
    sg = offsets ^ x[left] ^ x[right]
    odd = (sg != sg[:,[1,2,0]]) & (sg != sg[:,[2,0,1]])
    assert odd.any(axis=1).all()
    return odd

# Precompute alternation under the 8! relabelings.
permlist = list(permutations(E))
permno = {p:i for i,p in enumerate(permlist)}
seq = np.array(permlist,dtype=np.uint8)[:,np.array(B)]
alt = np.zeros(seq.shape[:2],dtype=np.uint8)
for i,j in combinations(range(4),2):
    alt ^= seq[:,:,i]>seq[:,:,j]
num = np.zeros(256,dtype=np.uint8)
for j,b in enumerate(B): num[sum(1<<i for i in b)] = j
bperm = num[(1<<seq).sum(axis=2)]
del seq
anchors = [ix[(0,1,2,3)]] + [ix[tuple(sorted((set(range(4))-{i})|{4}))] for i in range(4)]
anchors += [ix[(0,1,2,i)] for i in (5,6,7)]
bitw = 1<<np.arange(8)
gauge = np.empty((256,70),dtype=np.uint8)
keys = set()
for i in range(256):
    bits = np.array([(i>>j)&1 for j in E],dtype=np.int16)
    g = ((inc[:,:7]@bits[:7])%2)^bits[7]
    h = int(g[anchors]@bitw)
    keys.add(h); gauge[h] = g
assert len(keys)==256

def canonical(x,odd):
    # Refine canonical vertex colors using flippable bases in every
    # one-point deletion/contraction. Colors only prune permutations;
    # the final key is the entire normalized chirotope.
    mutable = ~odd.ravel()[minorocc].any(axis=2)
    d = (mutable*(1-inc.T))@inc
    c = (mutable*inc.T)@inc
    pair = 64*d.astype(np.int32)+c
    edge = (4096*pair+pair.T).tolist()
    color = [tuple(sorted(row)) for row in edge]
    cells = [tuple(g) for k,g in groupby(sorted(E,key=color.__getitem__),key=color.__getitem__)]
    ids = []
    def visit(pre,cc):
        if all(len(g)==1 for g in cc):
            ids.append(permno[pre+tuple(g[0] for g in cc)])
            return
        for v in cc[0]:
            nxt = []
            key = edge[v].__getitem__
            for g in cc:
                if len(g)==1:
                    if g[0]!=v: nxt.append(g)
                else:
                    nxt.extend(tuple(z) for k,z in groupby(sorted((j for j in g if j!=v),key=key),key=key))
            visit(pre+(v,),nxt)
    visit((),cells)
    y = alt[ids] ^ x[bperm[ids]]
    n = y ^ gauge[y[:,anchors]@bitw]
    return min(r.tobytes() for r in n)

rows = np.arange(len(terms))
def obstruct(odd):
    win = np.repeat(terms[rows,odd.argmax(axis=1)],2,axis=0)
    lose = terms[~odd].reshape(-1,2)
    A = csr_matrix((np.tile([1,1,-1,-1],len(win)),
                    (np.repeat(np.arange(len(win)),4),np.column_stack((win,lose)).ravel())),
                   shape=(len(win),70))
    p = linprog(np.zeros(70), A_ub=-A,b_ub=-np.ones(len(win)),bounds=(None,None),method="highs")
    if p.success: return 0
    assert p.status==2
    eq = vstack((A.T,csr_matrix(np.ones((1,len(win))))))
    z = linprog(np.ones(len(win)),A_eq=eq,b_eq=np.r_[np.zeros(70),1],
                bounds=(0,None),method="highs")
    assert z.success
    ids = np.flatnonzero(z.x>1e-8)
    q = [Fraction(float(z.x[i])).limit_denominator(10**7) for i in ids]
    L = lcm(*(v.denominator for v in q))
    m = [int(v*L) for v in q]
    g = reduce(gcd,m); m = [v//g for v in m]
    check = [0]*70
    for i,v in zip(ids,m):
        for j in win[i]: check[j]+=v
        for j in lose[i]: check[j]-=v
    assert min(m)>0 and not any(check)
    return len(m)

first = np.array([c=='-' for c in "-+++----++---+-----++++++------++--+-+-+-+-++-+++-+++---+-+---+++++--+"],dtype=np.uint8)
root = canonical(first,grassmann(first))
pending,seen = deque([root]),{root}
bad = []
done = 0
while pending and monotonic()-start<265:
    s = pending.popleft()
    x = np.frombuffer(s,dtype=np.uint8)
    odd = grassmann(x)
    n = obstruct(odd)
    if n:
        word = ''.join('-' if u else '+' for u in x)
        bad.append(word)
        print("certified seed",len(bad),word,"certificate length",n,flush=True)
    for i in np.flatnonzero(~odd.ravel()[occ].any(axis=1)):
        y = x.copy(); y[i] ^= 1
        key = canonical(y,grassmann(y))
        if key not in seen:
            seen.add(key); pending.append(key)
    done+=1
print("processed",done,"discovered",len(seen),"remaining",len(pending),
      "exactly certified nonrealizable",len(bad),"seconds",round(monotonic()-start,1))
```
