```python
from itertools import product, combinations
from math import comb
from fractions import Fraction
import numpy as np

# Same slots and truncation. Compute G symbolically for every n_i >= K_i.
K = (3, 5, 5, 3, 8)
R = 13
states = list(product(range(2), repeat=2))
shape = tuple(2*k for k in K)
lift = np.ix_(*(np.minimum(np.arange(2*k), k) for k in K))
coords = np.indices(tuple(k+1 for k in K), dtype=np.int16)

def rank_layers(s, t):
    slots = [16 | (1 << i) for i in range(4)] + [16]*4
    for triple, switch in [((1,2,4), s), ((2,4,8), t)]:
        slots.extend([sum(triple), *triple] if switch else
                     [a | b for a,b in combinations(triple, 2)])
    rank = np.full(coords.shape[1:], R, dtype=np.int16)
    for J in range(32):
        p = sum(bool(slot & J) for slot in slots)
        bound = p + sum((coords[i] for i in range(5) if not (J >> i & 1)), 0)
        np.minimum(rank, bound, out=rank)
    flat = np.ones_like(rank, dtype=bool)
    for i in range(5):
        F, D = np.moveaxis(flat,i,0), np.moveaxis(rank,i,0)
        F[:-1] &= D[1:] > D[:-1]
    labels = np.where(flat, rank, -1)[lift]
    return [np.nonzero(labels == j) for j in range(R+1)]

def symbolic_zeta(A):
    for i,k in enumerate(K):
        V = np.moveaxis(A,i,0)
        # Partial index a -> full index k+a inserts binom(n_i,a).
        # Full -> full preserves the binomial-basis index.
        V[k:] += V[:k]
        # Partial a -> partial b has binom(b,a) possible inclusions.
        for j in range(1,k):
            V[j:k] = V[j:k] + V[j-1:k-1]
    return A

def gamma_table(s,t):
    layers = rank_layers(s,t)
    base = np.zeros(shape+(1,), dtype=object)
    base[(0,)*5] = 1
    Z = [symbolic_zeta(base)]
    for j in range(1,R+1):
        I = layers[j]
        cur = np.zeros((len(I[0]), 1+(j-int(j==R))//2), dtype=object)
        for k,Zk in enumerate(Z):
            d = j-k
            m = d-int(j==R)
            prior = Zk[I]
            for ell in range(1+m//2):
                cur[:,ell:ell+prior.shape[1]] += (
                    (-1)**(d+1+ell) * comb(m-ell,ell) * prior)
        if j == R:
            assert all(np.all(I[i] >= K[i]) for i in range(5))
            C = cur.reshape(K+(7,))
            break
        A = np.zeros(shape+(cur.shape[1],), dtype=object)
        A[I] = cur
        Z.append(symbolic_zeta(A))
    # Vandermonde: shift binom(n_i,l) to binom(n_i-K_i,h).
    for i,k in enumerate(K):
        V = np.moveaxis(C,i,0)
        old = V.copy()
        for delta in range(1,k):
            V[:-delta] += comb(k,delta) * old[delta:]
    return C

def specialize(C,n):
    for k,v in zip(K,n):
        C = np.tensordot([comb(v-k,j) for j in range(k)], C, axes=(0,0))
    return list(C)

tables = {}
for st in states:
    C = tables[st] = gamma_table(*st)
    print("state",st,"at base",specialize(C,K),
          "at second n",specialize(C,(3,7,5,3,12)),flush=True)

mix = tables[1,1] - tables[0,1] - tables[1,0] + tables[0,0]
print("mixed shifted-basis (min,max,#positive,#negative) by gamma degree:")
for j in range(7):
    v = mix[...,j]
    print(j, min(v.flat), max(v.flat), np.count_nonzero(v>0), np.count_nonzero(v<0))

C = np.stack([tables[st].reshape(-1,7) for st in states])
def evaluate(q):
    a,b = q.numerator,q.denominator
    return sum(a**j * b**(6-j) * C[:,:,j] for j in range(7))
def summary(v):
    return (int(v.min()), int(v[:,0].min()), int(np.count_nonzero(v<0)))
print("signed certificate format: (min over all basis entries, min at base, #negative)")
print("constant and leading",summary(C[:,:,0]),summary(C[:,:,6]))
probes = [Fraction(-1,4096),Fraction(-1,64),Fraction(-1,16),Fraction(-1,4),Fraction(-1)]
for j,q in enumerate(probes):
    print("sample probe",str(q),summary((-1)**(j+1)*evaluate(q)))

# Find common rational separators, allowing the unbounded family to
# require different probes from the two individual specializations.
for mantissas in [(1,), (1,3,5,7,9,11,13,15)]:
    qs = sorted({-m*Fraction(2)**e for m in mantissas for e in range(-32,8)}, reverse=True)
    found = []
    for q in qs:
        v = (-1)**(len(found)+1)*evaluate(q)
        if np.all(v>=0) and np.all(v[:,0]>0):
            found.append(q)
            if len(found)==5:
                break
    print("alternating separators",list(map(str,found)),
          [summary((-1)**(j+1)*evaluate(q)) for j,q in enumerate(found)],flush=True)
    if len(found)==5:
        break
```
