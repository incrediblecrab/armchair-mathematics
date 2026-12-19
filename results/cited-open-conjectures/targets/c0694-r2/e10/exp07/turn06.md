```python
from itertools import permutations, combinations
from collections import Counter
import hashlib
import numpy as np

# A second seed within the seven-label hypothesis. Each pack consists of
# four pairs under the odd relabeling tau. This halves the parity-check
# space without identifying centers at transposition distance <= 2.
def rot(w,k):
    k %= len(w)
    return w[k:]+w[:k]
def sw(w,a,b):
    v=list(w)
    v[a],v[b]=v[b],v[a]
    return tuple(v)
tau=(0,1,3,2,5,4,7,6,8)
def mate(w):
    return tuple(tau[x] for x in w)
def moves(n):
    v=tuple(range(n))
    ts=list(combinations(v,2))
    return sorted({sw(v,*s) for s in ts} |
                  {sw(sw(v,*s),*t) for s in ts for t in ts if s!=t})
def match(ok):
    # Deterministic perfect matching, smallest right vertex first.
    n=len(ok)
    adj=[np.flatnonzero(row).tolist() for row in ok]
    right=[-1]*n
    def aug(i,seen):
        for j in adj[i]:
            if j in seen:
                continue
            seen.add(j)
            if right[j]<0 or aug(right[j],seen):
                right[j]=i
                return True
        return False
    for i in range(n):
        if not aug(i,set()):
            return None
    return np.argsort(right)

D7=moves(7)
rep=[(1,)+p for p in permutations(range(2,8))]
V=[w for w in rep if w<mate(w)]
idx={u:i for i,w in enumerate(V) for u in (w,mate(w))}
bad=np.zeros((360,360),bool)
for i,w in enumerate(V):
    for d in D7:
        if d[0]==0:
            bad[i,idx[tuple(w[k] for k in d)]]=True
assert not bad.diagonal().any() and np.array_equal(bad,bad.T)
rng=np.random.Generator(np.random.PCG64(3672))
for attempt in range(50):
    layers=rng.permutation(360).reshape(4,90)
    G=layers[0,:,None]
    for layer in layers[1:]:
        sol=match(~bad[G[:,:,None],layer].any(axis=1))
        if sol is None:
            break
        G=np.column_stack((G,layer[sol]))
    if G.shape==(90,4):
        break
assert G.shape==(90,4)
group=np.empty(360,dtype=int)
group[G.ravel()]=np.repeat(np.arange(90),4)
def col(w):
    r=w.index(1)
    return 7*int(group[idx[rot(w,r)]])+r
print("tau-paired seed: degree, attempt, group uint16-LE SHA256:",
      int(bad[0].sum()),attempt,hashlib.sha256(G.astype("<u2").tobytes()).hexdigest())

# Transport the base colors for fixed position q of label 8 by changing
# phase from r to (r-q) mod 7 and permuting the 90 groups within phase.
# This gives balance for fixed position of 1 as well as of 8. Match away
# all S8 distance-one/two conflicts, not just conflicts within q-layers.
D8=moves(8)
tables={}
def color8(w):
    q=w.index(8)
    g,r=divmod(col(w[:q]+w[q+1:]),7)
    h=(r-q)%7
    return 7*int(tables[q,h][g])+h
for h in range(7):
    for q in (7,0,1,2,3,4,5,6):
        r=(q+h)%7
        p=r+int(r>=q)
        ok=np.ones((90,90),bool)
        ds=[d for d in D8 if (d.index(q),h) in tables
            and d.index(p)==(d.index(q)+h+1)%8]
        for i,v in enumerate(V):
            small=rot(v,-r)
            w=small[:q]+(8,)+small[q:]
            assert w[p]==1
            g=int(group[i])
            for d in ds:
                a=tuple(w[k] for k in d)
                old=color8(a)
                assert old%7==h
                ok[g,old//7]=False
        sol=np.arange(90) if q==7 else match(ok)
        assert sol is not None, (q,h)
        tables[q,h]=sol

S8=list(permutations(range(1,9)))
cmap={w:color8(w) for w in S8}
T8=list(combinations(range(8),2))
hist=np.zeros((2,8,630),dtype=np.int16)
for w,c in cmap.items():
    assert len({c}|{cmap[sw(w,*s)] for s in T8})==29
    for i,x in enumerate((1,8)):
        hist[i,w.index(x),c]+=1
assert (hist==8).all()
print("S8 closed balls checked; minimum/maximum counts fixing 1 or 8:",
      len(S8),int(hist.min()),int(hist.max()))
print("8-position lift uint16-LE SHA256:",
      hashlib.sha256(np.array([tables[q,h] for q in range(8) for h in range(7)],
                              dtype="<u2").tobytes()).hexdigest())

# The Turn 5 odd-parent test for arbitrary per-seven-star transports.
# Quotient by tau exactly: every possible coverage column is constant on
# each pair. The 21 small swaps have distinct contributions on each row.
W=[w for w in permutations(range(1,8)) if w<mate(w)]
N=len(W)
ALL=(1<<N)-1
def columns(order):
    z=[0]*630
    for k,w in enumerate(W):
        z[col(order(w))]|=1<<k
    assert {v.bit_count() for v in z}=={4}
    return z
parts=[columns(lambda w:w)]
for i in range(7):
    parts.append(columns(lambda w,i=i:w[:i]+w[i+1:]+w[i:i+1]))
external=list(dict.fromkeys(v for part in parts for v in part))
L=[0]*630
for s in combinations(range(7),2):
    vs=columns(lambda w,s=s:sw(w,*s))
    for j,u in enumerate(vs):
        assert not L[j]&u
        L[j]|=u
def reduce(v,basis):
    while v:
        k=v.bit_length()-1
        if k not in basis:
            break
        v^=basis[k]
    return v
basis={}
for u in external:
    u=reduce(u,basis)
    if u:
        basis[u.bit_length()-1]=u
survive=[j for j in range(630) if not reduce(ALL^L[j],basis)]
print("quotient odd parents, distinct external columns, GF(2) rank, surviving root colors:",
      N,len(external),len(basis),len(survive))
print("survivors by rank of 1:",sorted(Counter(j%7 for j in survive).items()))

# For each root choice remove columns that cover any already-covered odd
# parent. Row propagation is a necessary stronger *integer* test: a row
# with one available pack forces that pack. Omit the swap multiplicity
# constraints, so failures still apply to all transports of this seed.
ids=[[] for _ in W]
for a,u in enumerate(external):
    while u:
        b=u&-u
        ids[b.bit_length()-1].append(a)
        u-=b
inc=[sum(1<<a for a in row) for row in ids]
conf=[0]*len(external)
for a,u in enumerate(external):
    while u:
        b=u&-u
        conf[a]|=inc[b.bit_length()-1]
        u-=b
def propagate(j):
    rows=ALL^L[j]
    avail=sum(1<<a for a,u in enumerate(external) if not (u&L[j]))
    forced=0
    while True:
        u=rows
        while u:
            b=u&-u
            poss=inc[b.bit_length()-1]&avail
            if not poss:
                return False,forced
            if not (poss&(poss-1)):
                break
            u-=b
        if not u:
            return True,forced
        a=poss.bit_length()-1
        avail &= ~conf[a]
        rows ^= external[a]
        forced+=1
status=[propagate(j) for j in survive]
print("after collision-zero pruning and forced packs: feasible so far, rejected, forced range:",
      sum(x for x,k in status),sum(not x for x,k in status),
      (min((k for x,k in status),default=0),max((k for x,k in status),default=0)))
```
