```python
from itertools import product
import numpy as np

# Finite certificate: test all words of lengths 3, 4 and 5 at ONE anchor.
# If each word closes there, arbitrary longer words follow by concatenation.
C = range(4)
S = [(u,t,a,b) for u,t,a,b in product(C, repeat=4)
     if len({0,u,a}) == 3 and len({u,a,b}) == 3]
idx = {s:i for i,s in enumerate(S)}
anchor = idx[1,0,2,3]
letters = [(L,m) for L in (2,3) for m in range(1<<L)]
A = np.zeros((len(letters),len(S),len(S)), dtype=np.int64)

for k,(L,m) in enumerate(letters):
    for i,(u,t,a,b) in enumerate(S):
        for c,d in product(C,repeat=2):
            # Leave every hub and bridge triangle eligible for later insertion.
            if len({0,a,c}) != 3 or len({a,c,d}) != 3:
                continue
            for internal in product(C,repeat=L-1):
                p = (b,)+internal+(d,)
                # Lists of actual neighbor colors for departing a_i, b_i,
                # and the L-1 internal path vertices. No credit for any
                # center in a previous sector.
                ns = [[0,u,c,*p], [u,t,a,p[1]]]
                ns += [[a,p[j-1],p[j+1]] for j in range(1,L)]
                for j in range(L):
                    if not (m>>j)&1:
                        continue
                    corners = {a,p[j],p[j+1]}
                    if len(corners) != 3:
                        break
                    missing = 6-sum(corners)
                    ns[0].append(missing)
                    ns[1+j].append(missing)
                    if j+1 < L:
                        ns[2+j].append(missing)
                else:
                    if all(len(set(nbrs)) >= 3 for nbrs in ns):
                        A[k,i,idx[a,internal[-1],c,d]] += 1

# Count actual internal color assignments, not just reachable endpoints.
# Subtract walks avoiding inner color 3; closure already ensures inner
# colors 1 and 2, so the hub then sees all three without any hub marking.
B = A.copy()
B[:,:, [i for i,s in enumerate(S) if s[2] == 3]] = 0
e = np.eye(len(S), dtype=np.int64)[anchor]
def counts(M,n):
    left = e[None,:]
    right = e[:,None]
    for _ in range(n//2):
        left = np.einsum("pi,kij->pkj",left,M).reshape(-1,len(S))
    for _ in range(n-n//2):
        right = np.einsum("kij,jq->ikq",M,right).reshape(len(S),-1)
    return (left @ right).ravel()

print("anchor",S[anchor],"states",len(S),"letters",letters)
for n in (3,4,5):
    v = counts(A,n)-counts(B,n)
    assert len(v) == 12**n and np.all(v >= 0)
    q = int(v.argmin())
    word = [letters[(q//(12**j))%12] for j in reversed(range(n))]
    print("length",n,"words",len(v),"positive",np.count_nonzero(v),
          "min",int(v.min()),"max",int(v.max()),
          "first minimizing word",word,flush=True)
```
