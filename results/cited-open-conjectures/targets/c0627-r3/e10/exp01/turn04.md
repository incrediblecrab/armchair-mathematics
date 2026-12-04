```python
from itertools import product, combinations_with_replacement
from collections import defaultdict, Counter
from math import comb, prod
import numpy as np

# Broaden the exceptional-core twists without changing any prefix multiplicity.
U = (0, 1, 2, 4, 6, 7)
P = np.array([[(u >> i) & 1 for i in range(3)] for u in U], dtype=np.int16)
m = (7, 4, 4, 4, 5, 1)
def sums(x):
    A = [{0}] + [set() for _ in x]
    for g in x:
        for i in range(len(x), 0, -1):
            A[i].update((v+g)%5 for v in A[i-1])
    return A

# Subtract the unique affine height function that makes the means at 0,1,2,4
# vanish. The singleton at 7 then has height -sum(fibre 6), with no choice.
H = {}
groups = {}
for n in (7,4,5):
    H[n] = []
    groups[n] = defaultdict(list)
    for x in combinations_with_replacement(range(5), n):
        if n != 5 and sum(x)%5:
            continue
        A = sums(x)
        if n >= 5 and 0 in A[5]:
            continue
        w = tuple(len(a)-1 for a in A)
        H[n].append(x)
        groups[n][w].append(x)
print("admissible shapes", {n:len(xs) for n,xs in H.items()})
print("width profiles", {n:{w:len(xs) for w,xs in gr.items()} for n,gr in groups.items()})

V3 = np.array(list(product(range(5), repeat=3)), dtype=np.int16)
planes = np.array([np.flatnonzero(V3 @ v % 5 == 0) for v in V3
                   if next((a for a in v if a), 0) == 1])
pats = np.array(list(product(*(range(n+1) for n in m))), dtype=np.int16)
s = pats.sum(axis=1)
ix = (s >= 6) & (s <= 12)
pats, s = pats[ix], s[ix]
keys = (s-6)*125 + ((pats @ P) % 5) @ np.array([25,5,1], dtype=np.int16)
scores = [{w:np.array(w,dtype=np.int8)[pats[:,i]] for w in groups[n]}
          for i,n in enumerate(m[:-1])]
hist, rem, remprof = Counter(), Counter(), Counter()
for ws in product(*(groups[n] for n in m[:-1])):
    score = sum(d[w] for d,w in zip(scores,ws))
    hit = np.bincount(keys[score>=4],minlength=875).reshape(7,125)>0
    full = np.flatnonzero(hit.all(axis=1))
    mult = prod(len(groups[n][w]) for n,w in zip(m,ws))
    if len(full):
        hist["full",int(full[0])+1] += mult
    elif hit[4,planes].all(axis=1).any():
        hist["kernel",5] += mult
    else:
        nf = sum(max(w)>0 for w in ws[1:4])
        rem[nf] += mult
        remprof[nf] += 1
tot = len(H[7])*len(H[4])**3*len(H[5])
assert sum(hist.values()) + sum(rem.values()) == tot
print("exceptional-prefix arbitrary heights: total",tot,"width certificates", sorted(hist.items()))
print("residual by nonflat four-fibres: labelled",sorted(rem.items()),"profiles",sorted(remprof.items()),flush=True)

# Exact unrestricted extension counts for the only original twist without a full layer.
V = np.array(list(product(range(5), repeat=4)),dtype=np.int16)
wt = np.array([125,25,5,1],dtype=np.int16)
sub = (((V[None,:,:]-V[:,None,:])%5)@wt).astype(np.intp)
add = (((V[None,:,:]+V[:,None,:])%5)@wt).astype(np.intp)
def table(B,limit):
    D = np.zeros((625,limit+1),dtype=np.int64)
    D[0,0] = 1
    for i,g in enumerate(B):
        n = min(i+1,limit)
        D[:,1:n+1] += D[sub[g],:n]
    assert list(D.sum(axis=0)) == [comb(len(B),k) for k in range(limit+1)]
    return D
M = (3,4,0,0,4,0,4,0,4,0,4,0,0,0,1,1)
a,d = 1,3
B = []
for i,c in enumerate(M):
    u,b = i%8,i//8
    h = (a+d*b if u==6 else b+1-d if u==7 else b)%5
    B += [int(np.array([u&1,(u>>1)&1,(u>>2)&1,h])@wt)]*c
D = table(B,20)
assert D[0,20] == D[0,5] == 0 and not (V[B].sum(axis=0)%5).any()
F = D[:,6:17].T.copy()
counts, best = [1]+[0]*11, ()
def dfs(P,M,C):
    global best
    l = len(P)+1
    counts[l] += len(C)
    if l > len(best):
        best = P+(int(C[0]),)
    assert l < 9  # the independently found kernel certificate rules out nine
    for i,g in enumerate(C):
        tail = C[i:]
        C2 = tail[M[1,add[g,tail]] == 0]
        if len(C2):
            dfs(P+(int(g),), M[:-1]+M[1:][:,add[g]], C2)
C = np.flatnonzero(F[0]==0)
if len(C):
    dfs((),F,C)
D2 = table(B+list(best),20)
assert D2[0,20] == 0
print("twist (d,a)=(3,1) exact avoiding multiset counts",counts)
print("one longest extension", V[list(best)].tolist(), "N20",int(D2[0,20]),
      "least N20 after any next term",int(D2[:,19].min()))
```
