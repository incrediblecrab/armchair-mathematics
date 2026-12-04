```python
from itertools import permutations, combinations_with_replacement
from functools import lru_cache
from fractions import Fraction
from math import comb
import numpy as np

# Compute the charge of a composition without treating inner blocks as atomic
# queries. Sort the current block states, transporting the outer function by
# the associated coordinate permutation. The Bellman minimization can still
# switch to any other block after either answer to any query.
def cut(n,t,j):
    xs = [x for x in range(1 << n) if not ((x >> j) & 1)]
    return tuple(sum(((t >> (x | (v << j))) & 1) << k for k,x in enumerate(xs))
                 for v in (0,1))

@lru_cache(None)
def action(order):
    return tuple(sum(((x >> k) & 1) << j for k,j in enumerate(order))
                 for x in range(1 << len(order)))

def permute(t,order):
    return sum(((t >> x) & 1) << k for k,x in enumerate(action(order)))

@lru_cache(None)
def canonical(n,t):
    for i in range(n):
        a,b = cut(n,t,i)
        if a == b:
            return canonical(n-1,a)
    return n,min(permute(t,p) for p in permutations(range(n)))

def blocks(n,t):
    B = 1 << n
    states = []
    @lru_cache(None)
    def visit(k,u):
        opts = []
        for j in range(k):
            a,b = cut(k,u,j)
            c = (a.bit_count()-b.bit_count()) * ((2*B) >> k)
            opts.append((c,visit(*canonical(k-1,a)),visit(*canonical(k-1,b))))
        states.append(((2*u.bit_count()-(1 << k)) * (B >> k),
                       sum(c for c,_,_ in opts),sorted(set(opts))))
        return len(states)-1
    assert visit(*canonical(n,t)) == len(states)-1
    return states

def walsh(n,t):
    return [sum((2*((t >> x) & 1)-1)*(-1)**((x & s).bit_count())
                for x in range(1 << n)) for s in range(1 << n)]

def degree(n,t):
    return max(s.bit_count() for s,c in enumerate(walsh(n,t)) if c)

def compose(m,g,n,h):
    B,scale = 1 << n,1 << (m*n)
    outer = sorted({permute(g,p) for p in permutations(range(m))})
    no = len(outer)
    oid = {u:i for i,u in enumerate(outer)}
    W = np.array([walsh(m,u) for u in outer],dtype=np.int64).T
    d = degree(m,g)
    # After querying block j, its lower-numbered child is inserted at p <= j.
    move = np.zeros((m,m,no),dtype=np.int32)
    for j in range(m):
        for p in range(j+1):
            order = list(range(m))
            order.insert(p,order.pop(j))
            move[j,p] = [oid[permute(u,tuple(order))] for u in outer]
    data = blocks(n,h)
    nb = len(data)
    mean = np.array([a for a,_,_ in data])
    lin = np.array([b for _,b,_ in data])
    opts = np.full((nb,max(len(o) for _,_,o in data),3),-1,dtype=np.int32)
    for i,(_,_,o) in enumerate(data):
        if o:
            opts[i,:len(o)] = o
            assert all(max(a,b) < i for _,a,b in o)
    states = np.array(list(combinations_with_replacement(range(nb),m)),dtype=np.int16)
    weight = states.sum(axis=1)
    J = np.arange(m)
    bc = np.array([[comb(i+j,j+1) for i in range(nb)] for j in J.tolist()])
    def rank(s):
        return bc[J,s].sum(axis=1)
    assert np.array_equal(np.sort(rank(states)),np.arange(len(states)))
    D = np.full((len(states),no),-1,dtype=np.int64)
    M = [[s for s in range(1 << m) if (s >> j) & 1 and np.any(W[s])]
         for j in range(m)]
    coeff = [np.stack([W[s]*B**(d-s.bit_count()) for s in row]) for row in M]

    for wt in range(int(weight.max())+1):
        U = states[weight == wt]
        means = mean[U]
        L = np.zeros((len(U),no),dtype=np.int64)
        best = np.full_like(L,(m*n+1)*scale)
        for j in range(m):
            # All derivatives have common positive denominator 2^m * B^(d-1).
            basis = np.ones((len(U),len(M[j])),dtype=np.int64)
            for k,s in enumerate(M[j]):
                for i in range(m):
                    if i != j and (s >> i) & 1:
                        basis[:,k] *= means[:,i]
            grad = basis @ coeff[j]
            L += grad * lin[U[:,j],None]
            for k in range(opts.shape[1]):
                triples = opts[U[:,j],k]
                r = np.flatnonzero(triples[:,1] >= 0)
                if not len(r):
                    continue
                q = np.zeros((len(r),no),dtype=np.int64)
                for col in (1,2):
                    child = triples[r,col]
                    V = U[r].copy()
                    pos = (V < child[:,None]).sum(axis=1)
                    V[:,j] = child
                    V.sort(axis=1)
                    vals = D[rank(V)[:,None],move[j,pos]]
                    assert vals.min() >= 0
                    q += vals
                assert not np.any(q & 1)
                best[r] = np.minimum(best[r],q//2 + scale*(grad[r]*triples[r,0,None] > 0))
        v = np.where(L > 0,best,0)
        assert v.max() <= m*n*scale
        D[rank(U)] = v
    R = Fraction(int(D[-1,oid[g]]),scale)
    deg = d*degree(n,h)
    print(hex(g),"composed with",hex(h),"arity",m*n,"degree",deg,
          "exact R",R,"R/degree",R/deg,"DP entries",D.size,flush=True)
    return R

maj,f5,f6 = 0x17,0x111b2777,0x8007135715371ffe
assert compose(3,maj,6,f6) == Fraction(76107,8192)
for m,g,n,h in [(6,f6,6,f6),(5,f5,5,f5),(5,f5,6,f6),(6,f6,5,f5)]:
    compose(m,g,n,h)
```
