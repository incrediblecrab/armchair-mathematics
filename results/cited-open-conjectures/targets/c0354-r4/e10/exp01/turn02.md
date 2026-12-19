```python
from math import comb
from fractions import Fraction
from hashlib import sha256
import numpy as np

def L(d, h):
    return sum(comb(d, j) for j in range(h+1))

N = 128
pref = [[(u & ((1 << j)-1)).bit_count() for j in range(8)] for u in range(N)]
H = [[max(x+y-j for j, (x,y) in enumerate(zip(P,Q))) for Q in pref] for P in pref]
rc = [int(f"{127-u:07b}"[::-1], 2) for u in range(N)]
V = [(u,a) for u in range(N) for a in range(3) if 2*a <= H[u][u]]
groups = {}
for i,(u,a) in enumerate(V):
    conflicts = sum(1 << j for j,(v,b) in enumerate(V) if a+b > H[u][v])
    groups.setdefault(conflicts, []).append(i)
parts = list(groups.values())
adj = [sum(1 << j for j,g in enumerate(parts) if i != j and not (z >> g[0]) & 1)
       for i,z in enumerate(groups)]

def bits(z):
    while z:
        b = z & -z
        yield b.bit_length()-1
        z ^= b

def cliques(R,P,X):
    if not P:
        if not X:
            yield R
        return
    pivot = max(bits(P|X), key=lambda i:(adj[i]&P).bit_count())
    for i in bits(P & ~adj[pivot]):
        b = 1 << i
        yield from cliques(R|b, P&adj[i], X&adj[i])
        P ^= b
        X |= b

records = []
for R in cliques(0,(1<<len(parts))-1,0):
    caps = [-1]*N
    for i in bits(R):
        for j in parts[i]:
            u,a = V[j]
            caps[u] = max(caps[u],a)
    records.append(b"".join(sum(1<<u for u,c in enumerate(caps) if c==a).to_bytes(16,"little")
                            for a in range(3)))
records.sort()
assert sha256(b"".join(records)).hexdigest() == "77b0e76e5b58443b4131d10630a7a08ce71838431e5c1fa1a0d8f17350de78c7"
m = len(records)
Pmask = np.empty((3,2,m), dtype=np.uint64)
Smask = np.empty_like(Pmask)
low = (1<<64)-1
for j,rec in enumerate(records):
    for a in range(3):
        z = int.from_bytes(rec[16*a:16*a+16],"little")
        rz = sum(1 << rc[u] for u in bits(z))
        Pmask[a,:,j] = (z & low, z >> 64)
        Smask[a,:,j] = (rz & low, rz >> 64)

params, splits, weights = [], [], []
def K(d,t):
    h,free = divmod(d-t,2)
    return (1<<free)*L(d-free,h)

def saturated_bound(p,q,a):
    k = 4-a
    d,e = p+2*a,q+2*k-1
    return sum(comb(d,i)*(L(e,k-1)+comb(e,k)*max(Fraction(i,d),Fraction(k,e)))
               for i in range(a+1))

for p in range(1,21):
    E,G = L(p+6,3), L(p+4,2)
    lo, rem = divmod(E-3*G,G)
    clip = lambda q: max(1,min(p,q))
    for q in sorted({1,p,clip(lo),clip(lo+int(rem!=0))}):
        n = p+q+7
        products = [K(d,p)*K(n-d,q) for d in range(p,n-q+1)]
        M = max(products)
        assert M == 2*max(E,G*(q+3))
        for pp,qq in ((p,q),(q,p)):
            for a in range(4):
                bound = saturated_bound(pp,qq,a)
                assert bound <= M, (pp,qq,a,bound,M)
        params.append((p,q))
        splits.append(products)
        weights.append([max(L(p,a)*L(q,b) for a in range(min(i,p)+1)
                            for b in range(min(j,q,2-a)+1))
                        for i in range(3) for j in range(3)])
W = np.ascontiguousarray(np.array(weights,dtype=np.int32).T)
assert int(W.max())*N < 2**31
print("Endpoints:",len(params),"ordered clique pairs:",m*m,
      "saturated orientation/layer comparisons:",8*len(params),flush=True)

if hasattr(np,"bitwise_count"):
    pc = np.bitwise_count
else:
    lut = np.array([i.bit_count() for i in range(256)],dtype=np.uint8)
    def pc(z):
        return lut[z.view(np.uint8).reshape(*z.shape,8)].sum(axis=-1,dtype=np.uint8)

best = np.full(len(params), -1, dtype=np.int32)
witness = [None]*len(params)
for start in range(0,m,24):
    end = min(start+24,m)
    counts = np.empty((end-start,m,9),dtype=np.int32)
    for i in range(3):
        for j in range(3):
            counts[:,:,3*i+j] = (
                pc(Pmask[i,0,start:end,None] & Smask[j,0,None,:]) +
                pc(Pmask[i,1,start:end,None] & Smask[j,1,None,:]))
    scores = counts.reshape(-1,9) @ W
    ix = scores.argmax(axis=0)
    vals = scores[ix,np.arange(len(params))]
    for z in np.flatnonzero(vals>best):
        di,j = divmod(int(ix[z]),m)
        best[z],witness[z] = vals[z],(start+di,j)

def has(mask,i,c,u):
    return (int(mask[i,u//64,c]) >> (u%64)) & 1

ties,strict_margins = [],[]
for z,((p,q),products,score,(ci,cj)) in enumerate(zip(params,splits,best,witness)):
    score = int(score)
    M = max(products)
    table = []
    for u in range(N):
        i = next((i for i in range(3) if has(Pmask,i,ci,u)),-1)
        j = next((j for j in range(3) if has(Smask,j,cj,u)),-1)
        if min(i,j)>=0:
            _,a,b = max((L(p,a)*L(q,b),a,b) for a in range(min(i,p)+1)
                        for b in range(min(j,q,2-a)+1))
            table.append((u,a,b))
    assert sum(L(p,a)*L(q,b) for _,a,b in table)==score
    for u,a,b in table:
        for v,c,d in table:
            assert a+c <= H[u][v] and b+d <= 7-u.bit_count()-v.bit_count()+H[u][v]
            assert max(0,p-a-c)+(u&v).bit_count() >= p
            assert max(0,q-b-d)+(127^(u|v)).bit_count() >= q
    print("p q unsaturated_max best_product margin:",p,q,score,M,M-score)
    if score>M:
        print("COUNTEREXAMPLE n,p,q:",p+q+7,p,q,"split scores d=p..p+7:",products)
        print("table (low bit = first middle coordinate, max prefix holes, max suffix ones):",table)
    elif score==M:
        ties.append((p,q,score))
    else:
        strict_margins.append((M-score,p,q,score,M))
print("Ties:",ties,"closest strict deficits:",sorted(strict_margins)[:8])
```
