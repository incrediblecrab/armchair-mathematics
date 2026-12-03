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

def signed(m, k):
    n = 3*m+1
    cap = k*comb(n, 2)+m+2
    L = rows(n-1, k, {m}, cap)[m]
    div1(L, k)
    mul1(L, k*n)
    R = rows(n, k, {m,m+1}, cap)
    D = [a+b for a,b in zip(R[m], R[m+1])]
    mul1(D, 1)
    return [a-b for a,b in zip(L,D)]

def standard_tableau_sum(m, k):
    # Standardize (2.21) by breaking ties in increasing column order.
    # After rank i, the principal-alphabet gap has weight q^((n-i)*gap).
    # If compulsory it gives q^(n-i) after (q;q)_n normalization.
    # For new column j>1, equality to a box in column j-1 is possible
    # only if rank i itself is in column j-1. That optional gap contributes
    # 1-t^c*q^(n-i) instead of the constant 1-t^c.
    target = (2*m,m,1)
    n = sum(target)
    states = {((0,0,0), -1): [1]}
    for i in range(n):
        nxt = {}
        for (s,last), poly in states.items():
            for r in range(3):
                j = s[r]+1
                if j > target[r] or (r and j > s[r-1]):
                    continue
                shift = k*(n-i) if 0 <= last < r else 0
                width = 1
                if j > 1:
                    c = sum(x >= j-1 for x in s)-r
                    assert c >= 1
                    adjacent = last >= 0 and s[last] == j-1
                    assert not (adjacent and shift)
                    width = c + (k*(n-i) if adjacent else 0)
                ss = s[:r]+(j,)+s[r+1:]
                dest = nxt.setdefault((ss,r), [])
                size = shift+len(poly)+width-1
                if len(dest) < size:
                    dest.extend([0]*(size-len(dest)))
                tot = 0
                for d in range(len(poly)+width-1):
                    if d < len(poly):
                        tot += poly[d]
                    if d >= width:
                        tot -= poly[d-width]
                    dest[shift+d] += tot
        states = nxt
    size = max(map(len, states.values()))
    ans = [0]*size
    for v in states.values():
        for i,x in enumerate(v):
            ans[i] += x
    return ans

pairs = positions = 0
for m in range(2, 11):
    for k in (2,3,7):
        a = standard_tableau_sum(m,k)
        b = signed(m,k)
        assert a == b, (m,k,len(a),len(b),next((i for i,(x,y) in enumerate(zip(a,b)) if x!=y),None))
        start = k*(m+2)
        assert not any(a[:start]) and min(a[start:]) == 1 and a[start] == a[-1] == 1
        pairs += 1
        positions += len(a)
        if (m,k) in ((2,2),(6,3),(10,7)):
            print("m,k,support,gap(h=k),gap(h=2k):",m,k,(start,len(a)-1),a[start+k],a[start+2*k])
print("standard-tableau positive product equals signed M_r subtraction:",
      pairs,"complete coordinates,",positions,"integer coefficients including initial zeros")
```
