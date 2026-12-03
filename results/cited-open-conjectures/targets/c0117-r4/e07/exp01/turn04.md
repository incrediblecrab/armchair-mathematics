```python
from math import factorial, comb
import sympy as sp

N = 44
H = [[0] * (N + 3) for _ in range(N + 2)]
H[0][0] = 1
cur = {(): 1}
for s in range(1, N + 2):
    nxt = {}
    for p, f in cur.items():
        for r in range(len(p) + 1):
            if r == len(p):
                q = p + (1,)
            elif r == 0 or p[r-1] > p[r]:
                q = p[:r] + (p[r]+1,) + p[r+1:]
            else:
                continue
            nxt[q] = nxt.get(q, 0) + f
    for p, f in nxt.items():
        H[s][p[0]] += f*f
    assert sum(H[s]) == factorial(s)
    assert sum(H[s][:3]) == comb(2*s, s)//(s+1)
    cur = nxt
del cur, nxt

def Q(s,j):
    return H[s+1][j] - H[s][j-1]

def coeff(a,b,t):
    return sum(H[a][i]*H[b][t-i]
               for i in range(max(1,t-b), min(a,t-1)+1))

# On the first line with failing exact splits, t=2m-3, put k=m-2.
# Only (k+1,k) can be negative. Test whether (k,k+1) pays for it,
# using the same shifted growth bound and the exact two upper differences.
#
# For l=n-k >= 3, the needed adjacent width comparison follows by writing
# f^(k,lambda) = binom(n,k) f^lambda prod_c (k-c+1)/(k-c+1+lambda'_c).
# The hook correction increases when a tail box is deleted and k grows by 1.
# Branching over tail edges thus bounds l*h_k(n) by (k+1)^2*h_{k+1}(n).
# For l=2 we can evaluate the two shapes explicitly.
k = sp.symbols("k", integer=True, positive=True)
G2 = ((k+2)**2*(k-1)**2 + (k+1)**2*k**2)/4  # h_k(k+2), k>=2
assert sp.expand(G2 - G2.subs(k,k-1) - 2*k*(k*k-1)) == 0
edge_margin = sp.factor(k*(k+2)*(k+1)**2 - 2*G2)
assert sp.expand(edge_margin - (2*k*(k+1)*(k+2)-2)) == 0

tested = failed = pair_ties = adj_checks = 0
least_pair = least_D = least_cert = None
witness = None
for n in range(2,N+1):
    for k in range(1,n):
        assert (n-k)*H[n][k] <= (k+1)**2*H[n][k+1]
        adj_checks += 1
    for m in range(3,n+1):
        k, t = m-2, 2*m-3
        assert Q(k+1,k+1) == 2*k+1 and H[k+1][k] == k*k
        assert Q(k+1,k) == (1 if k==1 else 2*k*(k*k-1))
        E = [(i,t-i, H[m-1][i]*Q(n,t-i)-Q(m-1,i)*H[n][t-i])
             for i in range(max(1,t-n),min(m-1,t-1)+1)]
        assert E[-1][:2] == (k+1,k) and E[-2][:2] == (k,k+1)
        assert all(e >= 0 for i,j,e in E[:-2])
        pair = E[-1][2] + E[-2][2]
        cert = ((2 if k==1 else k*(k+2))*H[n][k+1] - 2*H[n][k])
        assert pair >= cert > 0
        A, B = coeff(m-1,n+1,t), coeff(m,n,t)
        assert sum(e for i,j,e in E) == A-B and A > B
        tested += 1
        failed += E[-1][2] < 0
        pair_ties += pair == 0
        least_pair = min(least_pair or (pair,m,n), (pair,m,n))
        least_cert = min(least_cert or (cert,m,n), (cert,m,n))
        least_D = min(least_D or (A-B,m,n), (A-B,m,n))
        if (m,n)==(4,4):
            witness = (E,cert,A,B)

print("Adjacent-width auxiliary checks:", adj_checks)
print("n=k+2: exact paired lower certificate =", edge_margin, "for k>=2")
print("t=2m-3: full coefficients, failing single splits, tied pairs:",
      tested, failed, pair_ties)
print("Minimum (value,m,n): certified pair margin, exact pair, full D:",
      least_cert, least_pair, least_D)
print("(4,4,5): all shifted splits, paired lower certificate, direct A,B:", witness)
```
