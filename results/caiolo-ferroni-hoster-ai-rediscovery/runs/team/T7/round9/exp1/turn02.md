```python
from itertools import combinations, permutations
from collections import Counter
import numpy as np

U, V = (0,1,2,4), (2,3,5,6)
rows, cols = (0,1,4), (3,5,6)
coord = {2:0, 0:1, 1:2, 4:4, 3:8, 5:16, 6:32}
internal = list(combinations(U,2)) + list(combinations(V,2))

def seed(cross):
    edges = internal + list(cross)
    vec = [coord[a]^coord[b] for a,b in edges] + [7]
    single = {tuple(sorted(e)):1<<i for i,e in enumerate(edges)}
    def edge(a,b):
        return single[tuple(sorted((a,b)))]
    matches = []
    for c in cols:
        a,b = [v for v in cols if v!=c]
        matches.append(edge(2,c)|edge(a,b))
    # tab[S] indexes the literal binary span of S, for every ground subset.
    spans, index = [1], {1:0}
    tab = np.zeros(1,dtype=np.int32)
    for v in vec:
        trans = np.empty(len(spans),dtype=np.int32)
        for i in range(len(trans)):
            s = spans[i]
            if s>>v&1:
                trans[i] = i
                continue
            h = s
            rem = s
            while rem:
                bit = rem & -rem
                h |= 1<<((bit.bit_length()-1)^v)
                rem ^= bit
            if h not in index:
                index[h] = len(spans)
                spans.append(h)
            trans[i] = index[h]
        tab = np.concatenate((tab,trans[tab]))
    flats = np.array([sum(1<<j for j,v in enumerate(vec) if s>>v&1)
                      for s in spans], dtype=np.int32)
    ranks = np.array([s.bit_count().bit_length()-1 for s in spans],dtype=np.int32)[tab]
    return edge,matches,tab,flats,ranks,1<<(len(vec)-1)

# Short modular-intersection certificate for each minimal forcing mask.
cert = Counter()
for perm in permutations(cols):
    cross = tuple(zip(rows,perm))
    if (0,6) in cross: continue
    e,lines,tab,flats,r,du = seed(cross)
    cl = lambda f: int(flats[tab[f]])
    P = sum(e(a,b) for a,b in cross)
    Y = cl(sum(e(a,b) for a,b in combinations(V,2)))
    for k in range(3):
        F,G = [cl(P|f) for i,f in enumerate(lines) if i!=k]
        Z = F&G
        assert Z==cl(P|du)
        X = cl(Z|e(2,cols[k]))
        assert X&Y==lines[k]
        signature = tuple(tuple(int(r[m]) for m in (a,b,a&b,a|b))
                          for a,b in [(F,G),(X,Y)])
        assert all(i+j==h+l for i,j,h,l in signature)
        cert[signature] += 1
print("Forcing certificates (rF,rG,rMeet,rJoin) twice:",dict(cert),flush=True)

# Independently reconstruct the minimizing extension from ALL subset ranks.
e,lines,tab,flats,r,du = seed([(a,b) for a in (1,4) for b in cols])
cut = np.zeros(len(flats),dtype=bool)
def add(f):
    cut[:] |= (flats & f)==f
add(lines[1])
add(lines[2])
while True:
    old = int(cut.sum())
    members = flats[cut]
    meet = members[:,None]&members
    join = members[:,None]|members
    modular = r[meet]+r[join] == r[members][:,None]+r[members]
    for f in np.unique(meet[modular]): add(f)
    if int(cut.sum())==old: break
assert not cut[tab[lines[0]]]
rank = np.concatenate((r,r+(~cut[tab])))
n = (len(rank)-1).bit_length()
ids = np.arange(len(rank),dtype=np.int32)
closed = np.ones(len(ids),dtype=bool)
for j in range(n):
    b = 1<<j
    closed &= ((ids&b)!=0) | (rank[ids|b]>rank)
levels = [ids[closed & (rank==i)] for i in range(7)]
print("Minimizer: subset ranks evaluated / cut size / flat counts:",
      len(rank),int(cut.sum()),list(map(len,levels)),flush=True)

# Theorem 4.1, independent of the flag-h calculation. Group chains by their
# penultimate flat; a rank-d step contributes |mu|*(x+...+x^(d-1)).
inc, mu = {}, {}
H = [np.array([[1,0,0,0,0,0,0]],dtype=np.int64)]
for j in range(1,7):
    for i in range(j):
        inc[i,j] = ((levels[i][:,None] & levels[j])==levels[i][:,None]).astype(np.int64)
    for i in range(j):
        u = -inc[i,j]
        for k in range(i+1,j):
            u -= mu[i,k] @ inc[k,j]
        assert np.all(((-1)**(j-i))*u >= 0)
        mu[i,j] = u
    h = np.zeros((len(levels[j]),7),dtype=np.int64)
    h[:,0] = abs(mu[0,j][0])
    for i in range(j-1):
        w = abs(mu[i,j]).T @ H[i]
        for shift in range(1,j-i):
            h[:,shift:] += w[:,:-shift]
    H.append(h)
coeff = list(map(int,H[6][0]))
A = coeff[0]
B = coeff[1]-5*A
C = coeff[2]-10*A-3*B
assert coeff==[A,5*A+B,10*A+3*B+C,10*A+3*B+C,5*A+B,A,0]
print("Independent H* (ascending), gamma, discriminant:",
      coeff[:-1],(A,B,C),B*B-4*A*C)
```
