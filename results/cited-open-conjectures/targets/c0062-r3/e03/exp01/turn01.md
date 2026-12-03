```python
from math import comb

# Coefficient vectors in Z[t]/(t^(cap+1)); no modular integer arithmetic.
def mul1(a, s):
    for i in range(len(a)-1, s-1, -1):
        a[i] -= a[i-s]

def div1(a, s):
    for i in range(s, len(a)):
        a[i] += a[i-s]

def two_row(N, k, targets, cap):
    # M_0=f_N; M_r/M_(r-1) is the ratio of successive Gaussian*f*f terms.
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

def sides(m, k, cap):
    n = 3*m+1
    L = two_row(n-1, k, {m}, cap)[m]
    div1(L, k)
    mul1(L, k*n)  # [n]_q R_(2m,m)
    R = two_row(n, k, {m, m+1}, cap)
    D = [a+b for a,b in zip(R[m], R[m+1])]
    mul1(D, 1)
    return L, D

def B(p, j):
    return comb(p-1+j, j) if j >= 0 else 0

def check_layers(m, k, L, D):
    n = 3*m+1
    start = k*(m+2)
    for h in range(2*k):
        r = h-k
        # Minimum tableau, then the three ways to raise one row-end entry.
        # At m=2 the middle row's changed entry matches the leg to its left.
        predicted = B(n-3, h) + B(n-4, r) + B(n-4 if m>=3 else n-3, r)
        got = L[start+h]-D[start+h]
        if got != predicted:
            return (m,k,h,got,predicted)
    return None

count = interior = pairs = 0
neg = holes = outside = layer_errors = closer = 0
for m in range(2, 17):
    n = 3*m+1
    for k in (2,3,5,8,13):
        start = k*(m+2)
        U = k*comb(n,2)+m+2
        # All M_r have degree k*binom(N,2); the recurrence adds at most r.
        L,D = sides(m,k,U)
        G = [a-b for a,b in zip(L,D)]
        pairs += 1
        count += U-start+1
        interior += U-start-k+1
        err = check_layers(m,k,L,D)
        if err and not layer_errors:
            print("first layer mismatch (m,k,h,computed,predicted):",err)
        layer_errors += int(err is not None)
        outside += int(any(G[:start]) or G[U] != 1)
        holes += G[start:].count(0)
        for d in range(U+1):
            if G[d] < 0:
                if not neg:
                    print("NEGATIVE (lambda,mu,k,d,L,D,gap):",
                          (n,),(2*m,m,1),k,d,L[d],D[d],G[d])
                neg += 1
        # Is there a smaller positive relative gap than the h=0 control?
        closer += int(any(0 < G[d]*L[start] < G[start]*L[d]
                          for d in range(start+1,U+1) if L[d]>0))
print("full scan: pairs, degrees in predicted support, of which h>=k:",
      pairs,count,interior)
print("negative coefficients, holes, endpoint/support errors, layer mismatches,",
      "pairs with closer relative cancellation:",neg,holes,outside,layer_errors,closer)

for m,k in ((2,2),(5,3),(20,5),(50,5),(100,5),(100,11)):
    n = 3*m+1
    start = k*(m+2)
    L,D = sides(m,k,start+10*k)
    G = [a-b for a,b in zip(L,D)]
    print("m,k =",m,k,"; layer check =",check_layers(m,k,L,D),
          "; negatives for 0<=h<=10k =",sum(v<0 for v in G[start:]))
    print("  h=0: (L,D,gap) =", (L[start],D[start],G[start]))
    print("  h=k,2k,3k: gaps =",[G[start+j*k] for j in (1,2,3)])
```
