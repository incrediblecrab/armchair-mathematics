```python
from itertools import combinations_with_replacement, permutations, product
from collections import Counter
from functools import lru_cache
from fractions import Fraction
from math import factorial, lcm
import numpy as np
from scipy.optimize import linprog

# Rebuild in memory: no artifact from an earlier run is needed.
vec = [2,3,4,5,6,7,8,9,16,17,24,25]
E = (1 << 12)-1
def sub(a,b):
    return (a & b) == a
def binary_rank(s):
    basis = {}
    for j,x in enumerate(vec):
        if s >> j & 1:
            while x and x.bit_length() in basis:
                x ^= basis[x.bit_length()]
            if x:
                basis[x.bit_length()] = x
    return len(basis)
rk = [binary_rank(s) for s in range(E+1)]
F = [s for s in range(E+1) if all(rk[s | (1<<j)] > rk[s]
     for j in range(12) if not (s >> j & 1))]
A, B = 63, E^63
I = [3 << (2*i) for i in range(3)]
J = [3 << (6+2*j) for j in range(3)]
T = [s for s in F if sub(s,B) and rk[s]==2 and s.bit_count()==3]
C = [i|j for i in I for j in J]
H = [A|j for j in J]+[B|i for i in I]
Y = [A,B]+T+C+H+[E]
assert len(set(Y))==22 and set(Y)<=set(F)
assert all({s for s in F if rk[s]==4 and sub(c,s)} ==
           {s for s in H if sub(c,s)} for c in C)

perms = list(permutations(range(3)))
def canon(rows):
    return min(tuple(sorted(tuple(r[j] for j in p) for r in rows)) for p in perms)
reps = [r for r in combinations_with_replacement(product(range(3),repeat=3),3)
        if r==canon(r)]
P = np.array([(*sum(r,()),v,w) for r in reps for v in range(2,6)
              for w in range(3)],dtype=np.int64)
m = P[:,:9].reshape(-1,3,3)
v,w = P[:,-2:].T
cm,rm = m.max(1),m.max(2)
one = np.ones_like(v)
n = np.column_stack([2*one,v,*([one]*4),P[:,:9],cm-m.sum(1),rm-m.sum(2),
                     w+m.sum((1,2))-cm.sum(1)-rm.sum(1)]).T.copy()
h = np.array([[int(sub(y,s)) for y in Y] for s in F],dtype=np.int64) @ n
intervals = {k:[] for k in range(1,6)}
for u,U in enumerate(F):
    for g,G in enumerate(F):
        if U!=G and sub(U,G):
            k = rk[G]-rk[U]
            mid = [j for j,S in enumerate(F) if j not in (u,g) and sub(U,S) and sub(S,G)]
            intervals[k].append((u,g,mid))

ok = np.ones(len(P),dtype=bool)
near = np.flatnonzero((P==[0,0,0,0,0,2,2,2,1,5,1]).all(1)).item()
near_fail = None
for u,g,atoms in intervals[2]:
    excess = (h[atoms]-h[u]).sum(0)-(h[g]-h[u])
    ok &= excess<=0
    if near_fail is None and excess[near]>0:
        near_fail = (F[u],F[g],[(F[a],int(h[a,near]-h[u,near])) for a in atoms],
                     int(h[g,near]-h[u,near]))
assert near_fail is not None

# Only recompute degrees on the rank-two survivors and one rejected control.
ix = np.flatnonzero(ok | (np.arange(len(P))==near))
n = n[:,ix]
good = {():0}
sizes = []
for k in range(1,5):
    prev,good = good,{}
    for t in combinations_with_replacement(range(len(Y)),k):
        if all(t[:j]+t[j+1:] in prev for j in range(k)):
            union = prev[t[:-1]] | Y[t[-1]]
            if rk[union]>k:
                good[t]=union
    sizes.append(len(good))
pw = [None,n,n**2,n**3,n**4]
z = n.copy()
z[-1]-=1
bc = [np.ones_like(z)]
for k in range(1,5):
    bc.append(bc[-1]*(z-k+1)//k)
V = np.zeros(len(ix),dtype=np.int64)
X = V.copy()
for t in good:
    coeff = 24
    vv = xx = 1
    for j in set(t):
        k=t.count(j)
        coeff//=factorial(k)
        vv=vv*pw[k][j]
        xx=xx*bc[k][j]
    V+=coeff*vv
    X+=xx
q = np.flatnonzero(ix==near).item()
print("Rejected control: V,chi =",int(V[q]),int(X[q]),
      "; rank-two failure (U,G,atom demands,budget) =",near_fail)
keep=(V>0)&ok[ix]
ix,V,X=ix[keep],V[keep],X[keep]
p,h=P[ix],h[:,ix].copy()
mixed=(p[:,:9]==1).any(1)&(p[:,:9]==2).any(1)
assert (len(ix),int(mixed.sum()),int(X[mixed].min()))==(340,128,19)
print("Degree table:",sizes,"; strict interval counts:",[len(t) for t in intervals.values()],
      flush=True)

def integerize(values):
    q = [Fraction(float(t)).limit_denominator(100000) for t in values]
    d = lcm(*(t.denominator for t in q))
    return d,tuple(int(d*t) for t in q)

@lru_cache(None)
def optimum(k,con):
    mat = [[(mask>>j)&1 for j in range(k)] for mask,b in con]
    rhs = [b for mask,b in con]
    res = linprog(np.ones(k),A_ub=-np.array(mat),b_ub=-np.array(rhs),
                  bounds=(0,None),method="highs")
    assert res.success,res.message
    d,x = integerize(res.x)
    e,y = integerize(-res.ineqlin.marginals)
    assert min(x)>=0 and min(y)>=0
    assert all(sum(a*t for a,t in zip(row,x))>=d*b for row,b in zip(mat,rhs))
    assert all(sum(row[j]*t for row,t in zip(mat,y))<=e for j in range(k))
    assert e*sum(x)==d*sum(b*t for b,t in zip(rhs,y))
    return sum(x),d

alive = np.ones(len(ix),dtype=bool)
den = [1]*len(ix)
rej = Counter()
for gap in range(3,6):
    for u,g,mid in intervals[gap]:
        U,G=F[u],F[g]
        atoms = [a for a in mid if rk[F[a]]==rk[U]+1]
        other = [s for s in mid if rk[F[s]]>rk[U]+1]
        blocks = [F[a]^U for a in atoms]
        assert sum(blocks)==(G^U) and sum(b.bit_count() for b in blocks)==(G^U).bit_count()
        rows = np.array([[int(sub(F[a],F[s])) for a in atoms] for s in other],dtype=np.int64)
        masks = [sum(int(bit)<<j for j,bit in enumerate(row)) for row in rows]
        assert all(sum(b for bit,b in zip(row,blocks) if bit)==F[s]^U
                   for row,s in zip(rows,other))
        base=h[atoms]-h[u]
        budget=h[g]-h[u]-base.sum(0)
        resid=h[other]-h[u]-rows@base
        # Each atom takes its base plus a nonnegative residual. Inactive
        # constraints are automatic. If the sum of positive demands fits,
        # meet each separately on its first atom, then pad to the budget.
        trivial=np.maximum(resid,0).sum(0)<=budget
        for i in np.flatnonzero(alive & ~trivial):
            b=int(budget[i])
            if b<0 or int(resid[:,i].max())>b:
                alive[i]=False
            else:
                con=tuple((masks[s],int(resid[s,i])) for s in np.flatnonzero(resid[:,i]>0))
                mass,d=optimum(len(atoms),con)
                if mass>d*b:
                    alive[i]=False
                else:
                    den[i]=lcm(den[i],d)
            if not alive[i]:
                rej[gap]+=1
    print("After gap",gap,"remaining",int(alive.sum()),"unequal-positive",
          int((alive & mixed).sum()),flush=True)
print("Exact LP cache:",optimum.cache_info(),"first failures:",dict(rej))
print("All big-nef:",int(alive.sum()),"Euler-zero:",int((alive&(X==0)).sum()),
      "negative:",int((alive&(X<0)).sum()))
for v0 in range(2,6):
    out=[]
    for w0 in range(3):
        ii=alive & mixed & (p[:,-2]==v0) & (p[:,-1]==w0)
        out.append((int(ii.sum()),int(X[ii].min()) if ii.any() else None))
    print("v",v0,"(unequal-positive big-nef count,min chi) for w=0,1,2:",out)
ii=np.flatnonzero(alive & mixed)
if len(ii):
    mn=int(X[ii].min())
    best=ii[X[ii]==mn]
    print("Unequal-positive minimum:",mn,"attained on",len(best),"orbit parameters")
    for i in best[:5]:
        print("m row-major,v,w:",p[i].tolist(),"V,chi:",int(V[i]),int(X[i]),
              "witness denominator:",den[i])
```
