```python
from itertools import product
from collections import Counter
import numpy as np

# Certify entire multiplicity orthants, not just individual large samples.
D = 8
def marker(l,r):
    p = Counter({(0,0,0,0):1})
    for u in range(l+1):
        p[1,0,0,u] += 1
    for v in range(r+1):
        p[0,1,v,0] += 1
    for u,v in product(range(l+1),range(r+1)):
        p[1,1,v,u] += 1
        p[1,1,1+v,1+u] += 1
    return p

P = [marker(1,0),marker(0,1),marker(1,1)]
assert max(map(lambda p: sum(p.values()),P))**(2*D) < 2**63
def extend(A,h):
    B = np.zeros(tuple(min(cap+1,n+d) for n,d,cap in zip(
        A.shape, (1,1,1+int(h!=0),1+int(h!=1)), (D,D,2*D,2*D))), dtype=A.dtype)
    for m,coef in P[h].items():
        ends = tuple(min(n,b-k) for n,b,k in zip(A.shape,B.shape,m))
        if min(ends)<=0: continue
        dest = tuple(slice(k,k+n) for k,n in zip(m,ends))
        src = tuple(slice(n) for n in ends)
        if A.dtype == np.bool_:
            B[dest] |= A[src]
        else:
            B[dest] += coef*A[src]
    return B

# Each C_q is a polynomial in a,b,c of total degree <= i+j:
# a nonconstant choice from a factor consumes at least one s or t.
# Its log-concavity determinant therefore has total degree <= 2(i+j).
pairs = [(i,j) for i in range(D+1) for j in range(D+1-i)]
tables = {(i,j):{} for i,j in pairs if i+min(i,j)>=2}
def census(A,abc,first):
    N = sum(abc)
    for (i,j),tbl in tables.items():
        if N>2*(i+j): continue
        K,Q = j+min(i,j), i+min(i,j)
        R = np.zeros((K+1,Q+1),dtype=object)
        if i<A.shape[0] and j<A.shape[1]:
            V = A[i,j,:K+1,:Q+1]
            R[:V.shape[0],:V.shape[1]] = V
        tbl[abc] = R[:,1:-1]**2-R[:,:-2]*R[:,2:]
    if N<2*D:
        for h in range(first,3):
            b = list(abc); b[h]+=1
            census(extend(A,h),tuple(b),h)
census(np.ones((1,1,1,1),dtype=np.int64),(0,0,0),0)

# Invert in the product binomial basis, on the full simplex needed by
# each determinant. Array entries and all intermediate differences are exact.
good,bad,neg,positive,coeffs,dets = [],[],0,0,0,0
example = None
for (i,j),tbl in tables.items():
    for h in range(3):
        keys = sorted(tbl,key=lambda a:-a[h])
        for r in range(1,2*(i+j)+1):
            for a in keys:
                if a[h]<r: break
                b = list(a); b[h]-=1
                tbl[a] -= tbl[tuple(b)]
    fail = None
    for a,V in tbl.items():
        coeffs += V.size
        positive += np.count_nonzero(V>0)
        mask = V<0
        neg += np.count_nonzero(mask)
        if np.any(mask) and fail is None:
            k,q0 = map(int,np.argwhere(mask)[0])
            fail = (i,j,k,q0+1,a,int(V[k,q0]))
    dets += V.size
    (good if fail is None else bad).append((i,j))
    if example is None and fail is not None: example = fail
print("determinants, Newton coefficients, positive, negative:",dets,coeffs,positive,neg)
print("pairs with a negative basis coefficient (not a counterexample):",bad,"first:",example)

# C_q itself has nonnegative binomial-basis coefficients of degree <= i+j,
# by the (P-1) expansion. Hence its positivity is unchanged if each power
# is capped at D, and checking [0,D]^3 settles support for ALL powers.
nrows = 0
def supports(A,abc,first):
    global nrows
    for i,j in pairs:
        if i>=A.shape[0] or j>=A.shape[1]: continue
        for k,row in enumerate(A[i,j]):
            v = np.flatnonzero(row)
            if v.size:
                nrows+=1
                if int(v[-1]-v[0]+1)!=v.size:
                    print("GAP",abc,i,j,k,v.tolist(),flush=True)
                    raise SystemExit
    for h in range(first,3):
        if abc[h]<D:
            b=list(abc); b[h]+=1
            supports(extend(A,h),tuple(b),h)
supports(np.ones((1,1,1,1),dtype=bool),(0,0,0),0)
print("interval support certified for all powers, i+j <=",D,"via",nrows,"nonempty capped rows")
```
