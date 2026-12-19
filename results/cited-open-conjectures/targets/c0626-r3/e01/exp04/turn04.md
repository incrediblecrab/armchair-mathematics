```python
import itertools as it
from math import comb
import numpy as np

r, m = 10, 21
p = 3**np.arange(r, dtype=np.int64)
q = 3**r
idx = np.arange(q, dtype=np.int32)
half = 3**5
d = (np.arange(half)[:,None] // p[:5]) % 3
tab = (((d[:,None,:]+d[None,:,:]) % 3) @ p[:5]).astype(np.int32)
def add(x,y):
    return tab[x%half,y%half] + half*tab[x//half,y//half]
neg = add(idx,idx)
digits = (idx[:,None] // p % 3).astype(np.int8)
bits = list(it.product(range(2),repeat=2))

def extend(A,a,b,one):
    n = A.shape[-1]
    B = np.zeros((*A.shape[:-1],3*n),dtype=A.dtype)
    for y,z in bits:
        t = y+z
        T = (np.roll(A,a*y+b*z,axis=0) if one
             else np.roll(A,(a*y,b*z),axis=(0,1)))
        for c in range(3):
            B[...,c*n:(c+1)*n] |= T << (t+(t-c)%3)
    return B

def terminals(A):
    A = A.reshape(-1,q)
    return ((A>>m)&1).astype(bool), ((A>>(m-1))&1).astype(bool)

def all_w(even,cs):
    missing = [np.flatnonzero(~e).astype(np.int32) for e in even]
    order = sorted(range(len(cs)),key=lambda s:len(missing[s]))
    s = order[0]
    W = add(missing[s],neg[cs[s]])
    for s in order[1:]:
        if not len(W): break
        W = W[~even[s,add(W,cs[s])]]
    return W

def candidate(ab,U,V,W):
    print("CANDIDATE ab,U,V,W:",ab,*[digits[x].tolist() for x in (U,V,W)],flush=True)
    # Independent indexed group-sum DP, counting modulo no integer:
    # C(41,21) fits in uint64.
    groups = []
    for i,(a,b) in enumerate(ab):
        e = int(p[i])
        groups += [e,e,add(neg[e],(0,U,neg[U])[a]),add(neg[e],(0,V,neg[V])[b])]
    groups.append(W)
    T = np.zeros((m+1,q),dtype=np.uint64)
    T[0,0] = 1
    for g in groups:
        T[1:] += T[:-1,add(idx,neg[g])]
    assert int(T[m].sum()) == comb(len(groups),m)
    print("direct indexed N_21:",int(T[m,0]),flush=True)
    assert T[m,0]==0
    raise SystemExit

# Finish the nine coefficient orbits left by the two-axis screen.
# Expand both axes with labels: separately sorted U and V cannot be
# paired without accounting for their relative coordinate permutations.
left = [[0]*8+[1,3], [0]*8+[4,4], [0]*8+[4,8],
        [0]*7+[1,3,8], [0]*6+[1,2,3,6], [0]+[4]*8+[8],
        [1]+[4]*8+[5], [1]+[4]*8+[7], [4]*10]
for pat in left:
    ab = [divmod(t,3) for t in pat]
    A = np.zeros((3,3,1),dtype=np.uint32)
    A[0,0,0] = 1
    for a,b in ab:
        A = extend(A,a,b,False)
    odd,even = terminals(A)
    if len(set(pat))==1:
        # All joint row orbits; do not impose the six-type cap.
        rows = np.array(list(it.combinations_with_replacement(range(9),r)),dtype=np.int8)
        U,V = ((rows//3)@p).astype(np.int32), ((rows%3)@p).astype(np.int32)
    else:
        us = idx[(idx!=0)&~odd[3]&~odd[6,neg]]
        vs = idx[(idx!=0)&~odd[1]&~odd[2,neg]]
        U,V = np.repeat(us,len(vs)),np.tile(vs,len(us))
    independent = (U!=0)&(V!=0)&(U!=V)&(U!=neg[V])
    U,V = U[independent],V[independent]
    C,D = add(U,V),add(U,neg[V])
    corr = [np.zeros_like(U),V,neg[V],U,C,D,neg[U],neg[D],neg[C]]
    survivors = np.flatnonzero(~np.logical_or.reduce([odd[s,cs] for s,cs in enumerate(corr)]))
    print("ab codes",pat,"independent pairs screened",len(U),
          "cores requiring W",len(survivors),flush=True)
    for j in survivors:
        W = all_w(even,[cs[j] for cs in corr])
        if len(W):
            candidate(ab,int(U[j]),int(V[j]),int(W[0]))

# Also settle dependent/ineffective directions, since deleting rows from
# independent directions need not preserve independence. Test every
# single-direction sequence at rank 10 without a type cap.
pairs = list(it.combinations_with_replacement(range(3),2))
stats = [0,0,0,0]
def walk(A,pat,lo):
    if len(pat)<r:
        for j in range(lo,6):
            walk(extend(A,*pairs[j],True),pat+(j,),j)
        return
    odd,even = terminals(A)
    assert not odd[0,0]
    U = idx[~odd[1]&~odd[2,neg]]
    stats[0] += 1
    stats[1] += len(U)
    for i in range(r-1):
        if pat[i]==pat[i+1]:
            U = U[digits[U,i]<=digits[U,i+1]]
    stats[2] += len(U)
    # Reuse missing sets across all U in this coefficient orbit.
    holes = [np.flatnonzero(~e).astype(np.int32) for e in even]
    order = sorted(range(3),key=lambda s:len(holes[s]))
    if not len(holes[order[0]]):
        return
    for u in U:
        cs = (0,u,neg[u])
        s = order[0]
        W = add(holes[s],neg[cs[s]])
        for s in order[1:]:
            W = W[~even[s,add(W,cs[s])]]
            if not len(W): break
        stats[3] += len(W)
        if len(W):
            candidate([pairs[j] for j in pat],int(u),int(u),int(W[0]))
A = np.zeros((3,1),dtype=np.uint32)
A[0,0] = 1
walk(A,(),0)
assert stats[0]==comb(15,5)
print("r=10 one twist: patterns, labelled cores missing 21, orbit reps of missing cores, (rep,W) holes:",stats)
```
