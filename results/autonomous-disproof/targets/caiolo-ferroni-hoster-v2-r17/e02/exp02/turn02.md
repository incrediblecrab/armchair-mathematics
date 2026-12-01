```python
from itertools import permutations, combinations_with_replacement
from collections import Counter
from fractions import Fraction
import numpy as np
from scipy.sparse import csr_matrix

cols = [k*v for k in (1, 8, 9) for v in range(1, 8)]
def pack(a, b, c): return a | (b << 7) | (c << 14)
def unpack(m): return (m & 127, (m >> 7) & 127, m >> 14)

G = []
for p,q,r in permutations(range(1,8), 3):
    if r == p^q: continue
    g = [0,p,q,p^q,r,p^r,q^r,p^q^r]
    tab = [0]*128
    for m in range(1,128):
        v = (m & -m).bit_length()
        tab[m] = tab[m & (m-1)] | (1 << (g[v]-1))
    G.append(tab)
seen = bytearray(1 << 21)
reps, weights = [], []
for a,b,c in combinations_with_replacement(range(128),3):
    m = pack(a,b,c)
    if seen[m]: continue
    orb = {pack(*sorted((g[a],g[b],g[c]))) for g in G}
    for t in orb: seen[t] = 1
    reps.append(m)
    weights.append(len(orb)*(1 if a==c else 3 if a==b or b==c else 6))
assert len(G)==168 and len(reps)==3178 and sum(weights)==2**21

cl, dim = [], []
for m in range(128):
    s = {0}
    for v in range(1,8):
        if m & (1 << (v-1)): s |= {u^v for u in s}
    cl.append(sum(1 << (v-1) for v in s if v))
    dim.append(len(s).bit_length()-1)
cl, dim = np.array(cl), np.array(dim,dtype=np.int8)
# The kernel of (u,v,w) -> (u+w,v+w) is the common intersection.
rank = (dim[:,None,None]+dim[None,:,None]+dim[None,None,:]
        -dim[cl[:,None,None] & cl[None,:,None] & cl[None,None,:]]).ravel()
weights = dict(zip(reps,weights))
reps = [m for m in reps if rank[m]==6]
labeled = sum(weights[m] for m in reps)
assert labeled == np.count_nonzero(rank==6)
print("all orbits, spanning orbits, labeled spanning:",3178,len(reps),labeled,flush=True)

# Intersections with ambient hyperplanes give every flat of the full configuration.
full = (1<<21)-1
flats = {full}
for u in range(1,64):
    hyp = sum(1<<j for j,v in enumerate(cols) if (u&v).bit_count()%2==0)
    flats |= {f & hyp for f in flats}
F = [np.array(sorted(f for f in flats if rank[f]==i),dtype=np.int32) for i in range(7)]
inc = {(i,j):csr_matrix((F[i][:,None] & F[j])==F[i][:,None],dtype=np.int64)
       for i in range(6) for j in range(i+1,7)}

rows = []
for off in range(0,len(reps),64):
    M = np.array(reps[off:off+64],dtype=np.int32)
    n = len(M)
    U = {6:np.zeros((1,n,3),dtype=np.int64)}
    U[6][0,:,0] = 1
    for i in reversed(range(6)):
        h = np.zeros((len(F[i]),n,3),dtype=np.int64)
        if 6-i<=2: h[:,:,6-i] = 1
        for j in range(i+1,7):
            v = (inc[i,j] @ U[j].reshape(len(F[j]),3*n)).reshape(h.shape)
            h -= v
            h[:,:,1:] -= v[:,:,:2]
            if j-i>=2: h[:,:,2] -= v[:,:,0]
        # A full flat's span survives precisely when its selected columns span it.
        U[i] = h * (rank[F[i][:,None] & M]==i)[:,:,None]
    for m,(a,h1,h2) in zip(M.tolist(),U[0][0].tolist()):
        b = h1-5*a
        c = h2-10*a-3*b
        assert min(a,b,c)>0
        D = b*b-4*a*c
        rows.append((Fraction(4*a*c,b*b),m,(a,b,c),D))

best = max(z[0] for z in rows)
wins = [z for z in rows if z[0]==best]
ratio,m,gamma,D = wins[0]
print("D signs:",dict(Counter((z[3]>0)-(z[3]<0) for z in rows)))
print("max ratio, maximizing orbits:",best,len(wins))
print("maximizer masks, gamma, D:",unpack(m),gamma,D)
for n in sorted({z[1].bit_count() for z in rows}):
    sub = [z for z in rows if z[1].bit_count()==n]
    print("points, orbits, max ratio:",n,len(sub),max(z[0] for z in sub))

# Independent verification: generate spans directly from the selected columns.
spaces = {frozenset([0])}
for j,v in enumerate(cols):
    if (m>>j)&1:
        spaces |= {W.union(u^v for u in W) for W in spaces if v not in W}
levels = [[W for W in spaces if len(W)==1<<i] for i in range(7)]
dp, flag = {0:[1]}, [1]
for J in range(1,32):
    j = J.bit_length()
    I = J ^ (1<<(j-1))
    dp[J] = [sum(t for W,t in zip(levels[I.bit_length()],dp[I]) if W<V)
             for V in levels[j]]
    flag.append(sum(dp[J]))
beta = flag.copy()
for i in range(5):
    for J in range(32):
        if J & (1<<i): beta[J] -= beta[J ^ (1<<i)]
stable = [s for s in range(16) if not (s & (s<<1))]
assert gamma == tuple(sum(beta[31^s] for s in stable if s.bit_count()==k) for k in range(3))
print("flat counts:",list(map(len,levels)))
print("stable S mask, beta([5]-S):",[(s,beta[31^s]) for s in stable])
a,b,c = gamma
print("H* ascending:",[a,5*a+b,10*a+3*b+c,10*a+3*b+c,5*a+b,a])
```
