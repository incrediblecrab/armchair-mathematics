```python
from itertools import permutations, combinations_with_replacement
from collections import Counter
from fractions import Fraction

def pack(a,b,c): return a + (b<<7) + (c<<14)
def masks(m): return m&127, (m>>7)&127, m>>14

cols = [v*k for k in (1,8,9) for v in range(1,8)]
cl, dim = [], []
for a in range(128):
    W = {0}
    for v in range(1,8):
        if a & (1<<(v-1)): W |= {u^v for u in W}
    cl.append(sum(1<<(u-1) for u in W if u))
    dim.append(len(W).bit_length()-1)
rank = bytes(dim[a]+dim[b]+dim[c]-dim[cl[a]&cl[b]&cl[c]]
             for c in range(128) for b in range(128) for a in range(128))

G = []
for p,q,r in permutations(range(1,8),3):
    if r == p^q: continue
    g = (0,p,q,p^q,r,p^r,q^r,p^q^r)
    t = [0]*128
    for m in range(1,128):
        t[m] = t[m&(m-1)] | (1<<(g[(m&-m).bit_length()]-1))
    G.append(t)

full = (1<<21)-1
F = {full}
for u in range(1,64):
    h = sum(1<<j for j,v in enumerate(cols) if (u&v).bit_count()%2==0)
    F |= {f&h for f in F}
F = sorted(F,key=lambda f:(rank[f],f))
R = [rank[f] for f in F]
up = [[j for j in range(i+1,len(F)) if f&F[j]==f] for i,f in enumerate(F)]
def gamma(m):
    live = [rank[m&f]==r for f,r in zip(F,R)]
    U = [None]*len(F)
    for i in reversed(range(len(F))):
        if not live[i]: continue
        r = R[i]
        a,b,c = int(r==6),int(r==5),int(r==4)
        for j in up[i]:
            if live[j]:
                e,h,k = U[j]
                a -= e
                b -= e+h
                c -= h+k+(e if R[j]-r>=2 else 0)
        U[i] = a,b,c
    a,h,k = U[0]
    b = h-5*a
    return a,b,k-10*a-3*b

seen = bytearray(1<<21)
by_size, signs = {}, Counter()
total = labeled = nspan = 0
best = None
ties = 0
for a,b,c in combinations_with_replacement(range(128),3):
    m = pack(a,b,c)
    if seen[m]: continue
    orbit = {pack(*sorted((g[a],g[b],g[c]))) for g in G}
    for v in orbit: seen[v] = 1
    total += 1
    if rank[m]!=6: continue
    nspan += 1
    labeled += len(orbit)*(1 if a==c else 3 if a==b or b==c else 6)
    A,B,C = gamma(m)
    assert min(A,B,C)>0
    D = B*B-4*A*C
    signs[(D>0)-(D<0)] += 1
    z = Fraction(4*A*C,B*B)
    n = m.bit_count()
    by_size[n] = max(z,by_size.get(n,0))
    if best is None or z>best:
        best, winner, coeff, ties = z,m,(A,B,C),1
    elif z==best:
        ties += 1
assert total==3178 and labeled==rank.count(6)
print("orbits, spanning orbits, labeled spanning:",total,nspan,labeled)
print("D signs, maxima by size:",dict(signs),sorted(by_size.items()))
print("maximum, ties, masks, gamma:",best,ties,masks(winner),coeff)

# Rebuild the extremizer independently by adjoining selected columns to spans.
Ws = {frozenset({0})}
for j,v in enumerate(cols):
    if winner>>j&1:
        Ws |= {W.union(u^v for u in W) for W in Ws if v not in W}
L = [[W for W in Ws if len(W)==1<<r] for r in range(7)]
dp = {0:[1]}
f = [1]
for J in range(1,32):
    j = J.bit_length()
    I = J^(1<<(j-1))
    dp[J] = [sum(k for W,k in zip(L[I.bit_length()],dp[I]) if W<V) for V in L[j]]
    f.append(sum(dp[J]))
beta = f.copy()
for i in range(5):
    for J in range(32):
        if J>>i&1: beta[J] -= beta[J^(1<<i)]
S = [s for s in range(16) if not s&(s<<1)]
assert coeff==tuple(sum(beta[31^s] for s in S if s.bit_count()==k) for k in range(3))
A,B,C = coeff
print("flat counts:",list(map(len,L)))
print("stable S mask, beta(complement):",[(s,beta[31^s]) for s in S])
print("H* constant first:",[A,5*A+B,10*A+3*B+C,10*A+3*B+C,5*A+B,A])
print("D:",B*B-4*A*C)
```
