```python
from math import comb, factorial
from fractions import Fraction

# Test the same split certificate in the asymmetric regime. The first-row
# extension ratio f^(p+e1)/((n+1)f^p) is at most n/(n+j^2): the sorted
# first-row hooks majorize those obtained by setting every column height
# equal to n/j, and log(u/(u+1)) is concave. The latter product telescopes.
# Hence (n+j^2)Q_n(j) >= (n+1)j^2 h_j(n), without any finite exceptions.
m = 20
ns = range(513, 521)
ts = range(22, 30)
K = max(ts)-1
S = max(ns)+1
M = S+K-1
fac = [factorial(s) for s in range(M+1)]
sq, deriv = [], []
for s in range(M+1):
    b = [1]
    for p in range(1,s+1):
        b.append(b[-1]*(s-p+1)//p)
    sq.append([v*v for v in b])
    deriv.append([v*(v-(b[p-1] if p else 0)) for p,v in enumerate(b)])

# F_k(s) from Gessel's Toeplitz determinant. For T_k(z)=sum F_k(s)z^s/s!^2,
# the Jacobi identity reads T_{k+1}T_{k-1}=T_k(z T'_k)'-z(T'_k)^2.
# Coefficient extraction and triangular series division use only integers.
F = [[1]+[0]*M, [1]*(M+1)]
for k in range(1,K):
    old, cur = F[-2:]
    nxt = []
    for s in range(len(cur)-1):
        if s <= k+1:
            nxt.append(fac[s])
            continue
        w, v = sq[s], deriv[s]
        rhs = sum(v[p]*cur[p]*cur[s+1-p] for p in range(s+1))
        nxt.append(rhs-sum(w[p]*nxt[p]*old[s-p] for p in range(s)))
    F.append(nxt)

assert all(F[2][s] == comb(2*s,s)//(s+1) for s in range(S+1))
def h(s,k):
    return F[k][s]-F[k-1][s] if 1 <= k <= s else 0
def Q(s,k):
    return h(s+1,k)-h(s,k-1)

cur = {(): 1}
for s in range(1,K+1):
    nxt = {}
    for p,f in cur.items():
        for r in range(len(p)+1):
            if r==len(p):
                q = p+(1,)
            elif r==0 or p[r-1]>p[r]:
                q = p[:r]+(p[r]+1,)+p[r+1:]
            else:
                continue
            nxt[q] = nxt.get(q,0)+f
    row = [0]*(s+1)
    for p,f in nxt.items():
        row[p[0]] += f*f
    assert row == [h(s,j) for j in range(s+1)] and sum(row)==fac[s]
    cur = nxt

checks = 0
for n in ns:
    for j in range(1,K+1):
        assert (n+j*j)*Q(n,j) >= (n+1)*j*j*h(n,j)
        checks += 1

print("RSK cross-check through", K, "; exact large-row hook bounds:", checks)
print("t: count with a negative split, number of strictly positive full D, "
      "failing i's at n=513")
for t in ts:
    bad = positive = 0
    failing = None
    for n in ns:
        terms = [(i,h(m-1,i)*Q(n,t-i)-Q(m-1,i)*h(n,t-i))
                 for i in range(1,min(m-1,t-1)+1)]
        neg = [i for i,e in terms if e<0]
        A = sum(h(m-1,i)*h(n+1,t-i) for i in range(1,min(m-1,t-1)+1))
        B = sum(h(m,i)*h(n,t-i) for i in range(1,min(m,t-1)+1))
        assert A-B == sum(e for i,e in terms)
        if A<B:
            print("COUNTEREXAMPLE:",m,n,t,A,B)
        bad += bool(neg)
        positive += A>B
        if n==ns.start:
            failing = neg
    print(t,bad,positive,failing)

print("At n=513, floor(Q_n(j)/h_j(n)) for j=5,6,7:",
      [Q(513,j)//h(513,j) for j in (5,6,7)])
print("At m=20, exact upper edge ratio:", Fraction(Q(19,19),h(19,19)))
print("At m=20, t=26, j_min=7, hook lower bound at n=147 and n=513:",
      [Fraction((n+1)*49,n+49) for n in (147,513)])
```
