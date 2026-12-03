```python
import itertools as I, time
from collections import Counter
import numpy as np

# Try to certify every rung length with bounded lookahead. A state consists
# of five ordered colour pairs (cap side, outer side). The builder knows the
# next L rungs. Before crossing the first it learns one more rung, or learns
# that the pentagon will close after the L already visible.
t0 = time.monotonic()
K = range(4)
S = list(I.permutations(K, 2))
idx = {s:i for i,s in enumerate(S)}
pw = np.array([12**j for j in range(5)], dtype=np.int32)
raw = np.arange(12**5, dtype=np.int32)
digits = (raw[:,None] // pw % 12).astype(np.int8)
canon = raw.copy()
for f in I.permutations(K):
    r = np.array([idx[f[a],f[b]] for a,b in S], dtype=np.int32)
    canon = np.minimum(canon, r[digits] @ pw)
rep, lookup = np.unique(canon, return_inverse=True)
N = len(rep)
assert N == 10376
D = digits[rep]
x,y = np.array(S,dtype=np.int8)[D].transpose(2,0,1)
pairs = list(I.combinations(range(5),2))
O = [(0,)+s for s in I.permutations(range(1,5)) if s[0]<s[-1]]
ids = np.array([[idx.get((a,b),-1) for b in K] for a in K],dtype=np.int32)

def pent(c,t,o):
    h = np.ones(N,dtype=bool)
    for k,j in enumerate(o):
        a,b = c[:,o[k-1]],c[:,o[(k+1)%5]]
        h &= (c[:,j]!=a) & np.where(a==b,t[:,j]!=a,(t[:,j]==a)|(t[:,j]==b))
    return np.append(h,False)

top = pent(y,x,O[0])
bot = np.array([pent(x,y,o) for o in O])
assert top.sum()==320
moves = []
for i,j in pairs:
    rows = np.flatnonzero(y[:,i]!=y[:,j])
    old = rep[rows]-pw[i]*D[rows,i].astype(np.int32)-pw[j]*D[rows,j].astype(np.int32)
    def ends(h,other):
        c = np.arange(4)[None,:]
        ok = (c!=y[rows,h,None]) & np.where(
            x[rows,h,None]==y[rows,other,None], c!=x[rows,h,None],
            (c==x[rows,h,None])|(c==y[rows,other,None]))
        assert np.all(ok.sum(axis=1)==2)
        return ids[y[rows,h,None],np.nonzero(ok)[1].reshape(-1,2)]
    a,b = ends(i,j),ends(j,i)
    J = np.full((4,N+1),N,dtype=np.int16)
    for k,(u,v) in enumerate(I.product(range(2),repeat=2)):
        J[k,rows] = lookup[old+pw[i]*a[:,u]+pw[j]*b[:,v]]
    moves.append(J)

F = [tuple((a+s*j)%5 for j in range(5)) for s in (1,-1) for a in range(5)]
acts = np.array([[pairs.index(tuple(sorted((f[i],f[j])))) for i,j in pairs] for f in F],dtype=np.int16)
gs = np.array([np.append(lookup[D[:,np.argsort(f)].astype(np.int32) @ pw],N) for f in F],dtype=np.int16)
for g in gs: assert np.array_equal(top[g],top)
J = [[g[m] for g in gs] for m in moves]
def pre(v,m):
    return v[m[0]]|v[m[1]]|v[m[2]]|v[m[3]]

# For each concrete word store its representative and a dihedral permutation
# taking the word to that representative. Thus each formula below is evaluated
# only once per orbit, without using any unproved symmetry of a fixed cap.
def index_level(L):
    n = 10**L
    indices = np.full(n,-1,dtype=np.int32)
    maps = np.zeros(n,dtype=np.int8)
    ws = []
    inv = [F.index(tuple(np.argsort(f))) for f in F]
    for code in range(n):
        if indices[code]>=0: continue
        w = tuple(code//10**j%10 for j in range(L-1,-1,-1))
        q = len(ws)
        ws.append(w)
        for t in range(10):
            z = 0
            for d in w: z = 10*z+int(acts[t,d])
            indices[z] = q
            maps[z] = inv[t]
    assert np.all(indices>=0)
    return ws,indices,maps

def wordcode(w):
    a=0
    for v in w: a=10*a+v
    return a

def sample_bad(a,w):
    n = np.nonzero(~np.any(bot & a,axis=1))[0]
    return None if not len(n) else (tuple(pairs[i] for i in w),O[int(n[0])])

# B_L(w) is the exact preimage of the closing pentagon for the printed
# window. W initially equals B_L. Its descending fixed point satisfies
#   W[w] <= B_L(w) and
#   W[w] <= pre_first(W[tail + next]) for every next rung.
# These inclusions, and bottom intersection for every w/order, suffice for
# all lengths. A failed lookahead strategy is NOT a failed graph colouring.
prev_idx = np.zeros(1,dtype=np.int32)
prev_map = np.zeros(1,dtype=np.int8)
prev_base = np.array([top])
prevshort = True
for L in range(1,6):
    ws,ix,mp = index_level(L)
    base = np.empty((len(ws),N+1),dtype=bool)
    arcs = []
    for q,w in enumerate(ws):
        tail = wordcode(w[1:])
        base[q] = pre(prev_base[prev_idx[tail]],J[w[0]][prev_map[tail]])
        arcs.append([(int(ix[10*tail+d]),int(mp[10*tail+d])) for d in range(10)])
    assert not base[:,-1].any()
    shortbad = next((b for q,w in enumerate(ws) if (b:=sample_bad(base[q],w)) is not None),None)
    prevshort = prevshort and shortbad is None
    print('lookahead',L,'windows',len(ws),'minimum exact stop-preimage size',int(base.sum(axis=1).min()),
          'all short lengths four-colourable',prevshort,'elapsed',round(time.monotonic()-t0,1),flush=True)
    if shortbad:
        print('exact four-empty end/window',shortbad,'not tested for rainbow',flush=True)
        break
    W = base.copy()
    success=False; unresolved=False
    for it in range(1,1001):
        changed = 0; smallest=N; bad=None
        # Gauss-Seidel descending iteration is sound: each deletion is forced
        # by a necessary condition, and a stationary pass certifies all arcs.
        for q,w in enumerate(ws):
            old = int(W[q].sum())
            tmp = W[q].copy()
            for r,f in arcs[q]:
                tmp &= pre(W[r],J[w[0]][f])
            new = int(tmp.sum())
            if old!=new:
                W[q] = tmp
                changed += old-new
                bad = sample_bad(tmp,w)
                if bad: break
            smallest = min(smallest,new)
            if q%128==0 and time.monotonic()-t0>235:
                unresolved=True; break
        if bad:
            print('no strategy at this lookahead; necessary state set misses a bottom',
                  'pass',it,'window and bottom',bad,flush=True)
            break
        if unresolved: break
        if it<=4 or changed==0 or it%10==0:
            print('pass',it,'deletions',changed,'minimum states',smallest,
                  'seconds',round(time.monotonic()-t0,1),flush=True)
        if changed==0:
            # Independent final verification of every Boolean inclusion and
            # every bottom intersection, including the orientation lookup.
            margin=N
            for q,w in enumerate(ws):
                assert not (W[q]&~base[q]).any()
                margin=min(margin,int(np.count_nonzero(bot&W[q],axis=1).min()))
                for r,f in arcs[q]:
                    rr=pre(W[r][gs[f]],moves[w[0]])
                    assert not (W[q]&~rr).any()
            assert margin>0 and prevshort
            print('ALL LENGTHS CERTIFIED. lookahead',L,'induction representatives',len(ws),
                  'inclusions',10*len(ws),'minimum bottom intersection',margin,
                  'winning-state sizes',sorted(Counter(map(int,W.sum(axis=1))).items()),flush=True)
            success=True
            break
    if unresolved:
        print('time budget reached, no fixed-point claim for this lookahead',flush=True)
    if success or unresolved: break
    prev_idx,prev_map,prev_base=ix,mp,base
    del W
print('elapsed',round(time.monotonic()-t0,1),flush=True)
```
