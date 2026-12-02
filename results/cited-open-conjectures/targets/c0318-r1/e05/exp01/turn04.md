```python
from functools import cache
from itertools import combinations
from fractions import Fraction
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

chords = [e for e in combinations(range(10),2) if 1 < e[1]-e[0] < 9]
bit = {e:1<<i for i,e in enumerate(chords)}
def edge(a,b):
    return bit.get(tuple(sorted((a,b))),0)

@cache
def tri(a,b):
    if b-a <= 1:
        return (0,)
    return tuple(x|y|edge(a,k)|edge(k,b) for k in range(a+1,b)
                 for x in tri(a,k) for y in tri(k,b))

T = sorted(tri(0,9))
fans = [sum(edge(i,j) for j in range(10)) for i in range(10)]
N = sorted(set(T)-set(fans))
assert len(T)==len(set(T))==1430 and len(N)==1420
G = [(s,b) for s in (-1,1) for b in range(10)]
@cache
def image(t,s,b):
    return sum(edge((s*i+b)%10,(s*j+b)%10) for i,j in chords if t&bit[i,j])

def columns(S,H):
    ix = {t:i for i,t in enumerate(S)}
    orb = [-1]*len(S)
    reps, sizes = [], []
    for i,t in enumerate(S):
        if orb[i]<0:
            O = {image(t,*g) for g in H}
            for u in O:
                orb[ix[u]] = len(reps)
            reps.append(i)
            sizes.append(len(O))
    B = [1<<i for i in range(len(S))]
    adj = [sum(b for u,b in zip(S,B) if not t&u) for t in S]
    witness = {}
    def extend(q,p,ids):
        witness.setdefault(tuple(sorted(ids)),p)
        while q:
            b = q&-q
            q ^= b
            i = b.bit_length()-1
            extend(q&adj[i],p+(i,),ids+(orb[i],))
    for k,i in enumerate(reps):
        tail = sum(b for j,b in enumerate(B) if orb[j]>=k)
        extend(adj[i]&tail,(i,),(k,))
    C = list(witness)
    lengths = np.array([len(c) for c in C],dtype=np.int32)
    rows = np.fromiter((i for c in C for i in c),dtype=np.int32,count=int(lengths.sum()))
    A = csc_matrix((np.ones(len(rows),dtype=np.int32),rows,
                    np.r_[0,np.cumsum(lengths,dtype=np.int32)]),
                   shape=(len(reps),len(C)))
    A.sum_duplicates()
    return A,lengths,np.array(sizes,dtype=np.int64),reps,orb,C,witness

def exact_cost(A,sizes,x):
    d = 100000
    w = np.rint(x*d).astype(np.int64)
    deficit = np.maximum(0,d*sizes-A@w)
    assert np.all(A@w+deficit>=d*sizes)
    return Fraction(int(w.sum()+deficit.sum()),d)

def restricted(A,sizes,J):
    M = A[:,J]
    sol = linprog(np.ones(len(J)),A_ub=-M,b_ub=-sizes,bounds=(0,None),method="highs-ds")
    assert sol.success,sol.message
    return exact_cost(M,sizes,sol.x), -sol.ineqlin.marginals

def sampled_indices(lengths,allowed,limit,seed):
    pool = np.flatnonzero(allowed & (lengths>1))
    rng = np.random.default_rng(seed)
    take = rng.choice(pool,min(len(pool),limit),replace=False)
    return np.union1d(np.flatnonzero(allowed & (lengths==1)),take)

start = monotonic()
A,lens,sizes,reps,orb,C,wit = columns(N,G)
assert A.shape==(81,54010)
# In the zero-fan case, branch on whether the family meets an entire
# dihedral orbit. Absence preserves all 20 symmetries; presence lets us
# fix one representative and discard all its chord-disjoint partners.
degrees = [sum(not t&N[i] for t in N) for i in reps]
def exclusion(D):
    keep = np.ones(len(reps),dtype=bool)
    keep[list(D)] = False
    allowed = np.asarray(A[~keep,:].sum(axis=0)).ravel()==0
    J = sampled_indices(lens,allowed,4200,8315)
    return restricted(A[keep,:],sizes[keep],J)[0]

D = []
absent_bounds = []
while len(D)<8:
    trials = [(exclusion(D+[k]),k) for k in range(len(reps)) if k not in D]
    good = [(v,k) for v,k in trials if v<430]
    if good:
        v,k = min(good,key=lambda p:(-degrees[p[1]],sizes[p[1]],p[0],p[1]))
    else:
        v,k = min(trials,key=lambda p:(p[0],-degrees[p[1]],p[1]))
    D.append(k)
    absent_bounds.append(v)
    print("ABSENCE step",len(D),"successful choices",len(good),
          "chosen mask",hex(N[reps[k]]),"orbit size",int(sizes[k]),
          "disjoint partners",degrees[k],"exact cover upper",v,flush=True)
    if v<430:
        break
assert absent_bounds[-1]<430

for j,k in enumerate(D):
    t = N[reps[k]]
    H = [g for g in G if image(t,*g)==t]
    forbidden = set(D[:j])
    S = [u for i,u in enumerate(N) if orb[i] not in forbidden and t&u]
    A1,lens1,b1,reps1,o1,C1,wit1 = columns(S,H)
    print("PRESENCE",hex(t),"vertices",len(S),"group",len(H),
          "matrix",A1.shape,flush=True)
    J = sampled_indices(lens1,np.ones(len(lens1),dtype=bool),8500,571)
    rng = np.random.default_rng(774)
    for it in range(12):
        value,price = restricted(A1,b1,J)
        print("  round",it+1,"active",len(J),"exact cover upper",value,flush=True)
        if value<430:
            break
        score = A1.T@price
        q = np.flatnonzero(score>1+1e-8)
        if not len(q):
            # An upper bound alone doesn't prove this branch cannot be closed
            # fractionally: give an independent exact dual if available.
            z = np.maximum(0,np.rint(1000000*price).astype(np.int64))
            peak = int((A1.T@z).max())
            print("  exact fractional lower",Fraction(int(b1@z),peak),flush=True)
            break
        if len(q)>4500:
            high = q[np.argpartition(-score[q],3000)[:3000]]
            q = np.union1d(high,rng.choice(q,1500,replace=False))
        J = np.union1d(J,q)
    del A1,C1,wit1
print("Elapsed seconds",round(monotonic()-start,2))
```
