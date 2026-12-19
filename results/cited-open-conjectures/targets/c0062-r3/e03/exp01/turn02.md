```python
from math import comb

def mul1(a, s):
    for i in range(len(a)-1, s-1, -1):
        a[i] -= a[i-s]

def div1(a, s):
    for i in range(s, len(a)):
        a[i] += a[i-s]

def rows(N, k, targets, cap):
    M = [1] + [0]*cap
    for i in range(1, N):
        div1(M, 1)
        mul1(M, k*i+1)
    R = M[:]
    out = {}
    for r in range(1, max(targets)+1):
        old = M
        M = old[:]
        mul1(M, k*(N-r+1))
        mul1(M, k*(r-1)+1)
        div1(M, k*r)
        div1(M, k*(N-r)+1)
        R = [M[0]-old[0]] + [M[i]-old[i]+R[i-1] for i in range(1, cap+1)]
        if r in targets:
            out[r] = R
    return out

def B(p, h):
    return comb(p+h-1, h) if h >= 0 else 0

def test(m, k):
    n = 3*m+1
    p = n-3
    start = k*(m+2)
    contact = k*(m-1)
    cap = start+contact+k-1
    L = rows(n-1, k, {m}, cap)[m]
    div1(L, k)
    mul1(L, n*k)
    rr = rows(n, k, {m,m+1}, cap)
    D = [x+y for x,y in zip(rr[m], rr[m+1])]
    mul1(D, 1)
    G = [x-y for x,y in zip(L,D)]

    # The first three q-layers of q^(-m) L, after removing (1-t)^(-p).
    for h in range(k):
        predicted = (B(p, 2*k+h) + 2*B(p-1, k+h) + 4*B(p,h)
                     - (6-2*(m==2))*B(p,h-1) + B(p,h-2))
        assert L[start+h] == predicted, ("L", m,k,h,L[start+h],predicted)
        assert G[start+h] == B(p,h), ("control",m,k,h)

    # In the three-row principal tableaux, before excess m-1 the two long
    # row-ends are independent of the last cell. At excess m-1 the middle
    # row first has a rise whose predecessor lies over that cell.
    for h in range(contact+k):
        predicted = B(p,h-contact-1)  # zero for h <= contact
        diff = G[start+h]-L[start+h-2*k]
        assert diff == predicted, ("shift",m,k,h,diff,predicted)
    assert min(G[start:]) > 0, ("sign",m,k)
    return cap-start+1, (start+contact+1, G[start+contact+1], L[start+contact+1-2*k])

grid = [(m,k) for m in range(2,41) for k in (2,3,5,8,13)]
grid += [(60,7),(100,11),(150,3)]
count = 0
for m,k in grid:
    size, sample = test(m,k)
    count += size
    if (m,k) in ((2,2),(5,3),(12,5)):
        print("first shift discrepancy (m,k,d,G[d],L[d-2k]):",m,k,*sample)
print("passed:",len(grid),"pairs,",count,"shift comparisons,",
      sum(k for m,k in grid),"closed-form L and control comparisons")
```
