```python
from itertools import combinations

# F16 = F2[t]/(t^4+t^3+1); bit j is the coefficient of t^j.
def mul(a,b):
    v = 0
    while b:
        if b & 1:
            v ^= a
        b >>= 1
        a <<= 1
        if a & 16:
            a ^= 0b11001
    return v

inv = {a:next(b for b in range(1,16) if mul(a,b)==1) for a in range(1,16)}
def red(v):
    return sum((c%2)<<j for j,c in enumerate(v))
C = [0] + list(map(red, [(1,0,0,0), (-2,-3,1,1), (1,1,0,0),
                          (-1,-6,1,2), (-1,1,1,0), (0,-6,1,2),
                          (-1,-2,1,1)]))
I = [i for i in range(15) if i%5]
J = I[3:]
print("indices after pinning 1,2,3:", J)
print("mod-2 chord weights:", [inv[a] for a in C[1:]])

# For every matching of equal real slopes within d, the modular row
# summing all normalized chords lies in the span of its matching rows.
rows = []
for d in range(15):
    row = dict.fromkeys(I,0)
    for i,j in combinations(I,2):
        if (i+j)%15 == d:
            w = inv[C[min(j-i,15+i-j)]]
            row[i] ^= w
            row[j] ^= w
    rows.append([row[i] for i in J])

basis = []
chosen = []
for d,v in enumerate(rows):
    for p,w in basis:
        a = v[p]
        v = [x^mul(a,y) for x,y in zip(v,w)]
    p = next((p for p,x in enumerate(v) if x),None)
    if p is None:
        continue
    chosen.append(d)
    w = [mul(x,inv[v[p]]) for x in v]
    basis.append((p,w))
    basis.sort()
print("rank of matching-independent rows:",len(basis),"selected classes:",chosen)
for d in chosen:
    print(d, "".join(format(x,"x") for x in rows[d]))
if len(chosen)==len(J):
    A = [rows[d][:] for d in chosen]
    det = 1
    for p in range(len(J)):
        k = next(k for k in range(p,len(J)) if A[k][p])
        A[k],A[p] = A[p],A[k]
        det = mul(det,A[p][p])
        for k in range(p+1,len(J)):
            t = mul(A[k][p],inv[A[p][p]])
            A[k] = [x^mul(t,y) for x,y in zip(A[k],A[p])]
    print("9-by-9 determinant (hex):",hex(det))
```
