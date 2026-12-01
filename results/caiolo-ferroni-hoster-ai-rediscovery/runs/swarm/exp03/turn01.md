```python
from math import comb, prod
from collections import Counter
import sympy as sp

def ranks(mask):
    return [j for j in range(1, 6) if mask & (1 << (j - 1))]

def subchains(R):
    return prod(comb(b, a) for a, b in zip(R, R[1:]))

# Columns 0..5 multiply elementary symmetric functions of the leg lengths.
# Column 6 is the flag-count change caused by a single closed transversal.
flags = []
for mask in range(32):
    R = ranks(mask)
    row = [0] * 7
    for m in range(len(R) + 1):
        thin, thick = R[:m], R[m:]
        t = thin[-1] if thin else 0
        count = subchains(thin)
        last = t
        for r in thick:
            s = r - 1
            if not (1 <= s <= 4 and last <= s):
                count = 0
                break
            count *= comb(6 - last, s - last)
            last = s
        row[t] += count
    if 5 in R:
        low = R[:-1]
        t = low[-1] if low else 0
        row[6] = (comb(6, t) - 6*comb(5, t)) * subchains(low)
    flags.append(row)

beta = [r[:] for r in flags]
for bit in (1, 2, 4, 8, 16):
    for m in range(32):
        if m & bit:
            beta[m] = [v-w for v,w in zip(beta[m], beta[m ^ bit])]
G = [[0]*7 for _ in range(3)]
for S in range(16):
    if not S & (S << 1):
        j = S.bit_count()
        G[j] = [u+v for u,v in zip(G[j], beta[31 ^ S])]
print("Gamma rows in basis (e0,e1,e2,e3,e4,e5,B):", G)
assert [r[-1] for r in G] == [-1, -52, -136]

p,k = sp.symbols("p k")
def elementary(P,K):
    return [sum(comb(4,j-i)*comb(2,i)*P**(j-i)*K**i
                for i in range(max(0,j-4), min(2,j)+1)) for j in range(6)]
def baseline(P,K):
    E = elementary(P,K)
    return [sum(u*v for u,v in zip(row,E)) for row in G]

mins = None
positions = Counter()
pairs = triples = 0
for P in sp.primerange(7, 1001):
    if P % 4 != 3:
        continue
    for K in range(2,P+1):
        a,b,c = baseline(P,K)
        step = P**2*K**2
        # D(h) has linear term (544a-104b+4c)*step and leading term 2160*step^2.
        floor = (104*b-544*a-4*c) // (4320*step)
        candidates = set(max(0,min(P,h)) for h in (floor,floor+1))
        def disc(h):
            B = h*step
            return (b-52*B)**2 - 4*(a-B)*(c-136*B)
        D,h = min((disc(h),h) for h in candidates)
        positions["right" if h==P else "left" if h==0 else "interior"] += 1
        pairs += 1
        triples += P+1
        entry = (D,P,K,h,(a-h*step,b-52*h*step,c-136*h*step))
        if mins is None or entry < mins:
            mins = entry
print("finite sweep (pairs, triples, minimizers, least D):", pairs, triples, positions, mins)

# Exact positivity certificates on the unbounded parameter cone.
u,v = sp.symbols("u v")
P,K = u+v+2, u+2   # u=k-2, v=p-k
a,b,c = [sp.Poly(q,u,v) for q in baseline(P,K)]
Bmax = sp.Poly(P**3*K**2,u,v)
A,C1,C2 = a-Bmax,b-52*Bmax,c-136*Bmax
tests = {
    "gamma0 at h=p": A,
    "gamma1 at h=p": C1,
    "gamma2 at h=p": C2,
    "-D'(Bmax)": 104*b-544*a-4*c-4320*Bmax,
    "D(Bmax)": C1**2-4*A*C2,
    "-64 gamma(-1/8) at h=p": 8*C1-64*A-C2,
}
for name,f in tests.items():
    cs = f.coeffs()
    bad = [(m,z) for m,z in f.terms() if z<0]
    print(name, "terms",len(cs),"least coefficient",min(cs),"constant",f.TC(),
          "negative terms",bad[:8])
```
