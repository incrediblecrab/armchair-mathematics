```python
from collections import defaultdict
from fractions import Fraction
from math import comb, factorial

P = [[1]]
tab = {(): 1}
checks = 0
equalities = []
for s in range(1, 33):
    nxt = defaultdict(int)
    for mu, f in tab.items():
        for j in range(len(mu)+1):
            if 0 < j < len(mu) and mu[j-1] == mu[j]:
                continue
            a = list(mu) + ([0] if j == len(mu) else [])
            a[j] += 1
            nxt[tuple(a)] += f
    row = [0]*(s+1)
    groups = defaultdict(int)
    for lam, f in nxt.items():
        row[lam[0]] += f*f
        if len(lam) > 1:
            mu = lam[:-1] + ((lam[-1]-1,) if lam[-1] > 1 else ())
            groups[mu] += f
    for mu, total in groups.items():
        rho = (mu[0]+1,) + mu[1:]
        assert total <= s*tab[mu]-nxt[rho] <= (s-1)*nxt[rho]
    for i in range(2, s+1):
        cap = (s-1)**2*row[i]
        assert row[i-1] <= cap
        if row[i-1] == cap:
            equalities.append((s,i))
        checks += 1
    assert sum(row) == factorial(s)
    P.append(row)
    tab = nxt
print("sharpened shape bound: checks, equalities, all at i=s:",
      checks, len(equalities), all(s==i for s,i in equalities))

def p(s,i):
    return P[s][i] if 0 <= i <= s else 0

def endpoints(m,n,d,i):
    a,b,c = p(m-1,i),p(m-1,i-1),p(m,i)
    ell = d-i
    return n*a+b-c, ell*a+(n-ell+1)*b-c

for m in range(2,33):
    s = m-1
    n = max(m,s*(1+(s-1)**2))
    for i in range(1,m+1):
        a,b,c = p(s,i),p(s,i-1),p(m,i)
        assert c <= s*a+m*b
        L,R = endpoints(m,n,i+max(1,2*m-2-i),i)
        assert L >= 0 and (a <= b or R >= 0)
print("sharpened high-degree cutoff verified at m=2..32")

m,n,d,i = 11,18,12,10
D = sum(p(m-1,j)*p(n+1,d-j)-p(m,j)*p(n,d-j) for j in range(m+1))
print("m=11,n=18,d=12, permutation (17,16,...,1,18): contribution, full D:",
      endpoints(m,n,d,i)[0],D)

def ln_unit(x):
    y = (x-1)/(x+1)
    partial = sum(2*y**(2*j+1)/(2*j+1) for j in range(28))
    return partial, partial + 2*y**57/(57*(1-y*y))
def ln_int(a):
    t = a.bit_length()-1
    l,h = ln_unit(Fraction(2))
    x,y = ln_unit(Fraction(a,1<<t))
    return t*l+x, t*h+y
m,K = 11,18
v = 1+(K-1)**2+factorial(m)
bounds = [Fraction(8*K,15)*(4*K*K*x+y) for x,y in zip(ln_int(2*K),ln_int(v))]
ceil = lambda x: -(-x.numerator//x.denominator)
assert ceil(bounds[0]) == ceil(bounds[1])
print("m=11 log cutoff; refined high-degree cutoff:",ceil(bounds[0]),(m-1)*(1+(m-2)**2))
J = (2*K)**(4*K*K)
for n in [43426,43427]:
    print("raw power test",n,(8*K*K-K)**n >= J*v*(8*(K-1)**2)**n)

def moments(k,N):
    h = [{(0,0):1},{(0,1):1}]
    for j in range(1,k-1):
        poly = defaultdict(int,h[-2])
        for (t,b),c in h[-1].items():
            poly[t+1,b] -= j*c
        h.append({e:c for e,c in poly.items() if c})
    dp = {0:{(0,0):1}}
    for a in range(k):
        layer = {}
        for mask,poly in dp.items():
            for j in range(k):
                if mask & (1<<j):
                    continue
                dest = layer.setdefault(mask | (1<<j),defaultdict(int))
                sign = (-1)**((mask >> (j+1)).bit_count())
                for (u,l),v in h[abs(a-j)].items():
                    for (t,b),c in poly.items():
                        dest[t+u,b+l] += sign*v*c
        dp = {m:{e:c for e,c in q.items() if c} for m,q in layer.items()}
    terms = dp[(1<<k)-1]
    T = max(t for t,b in terms)
    F = [[1]+[0]*k]
    for r in range(1,2*N+T+1):
        prev = F[-1]+[0]
        row = []
        for b in range(k+1):
            val,rem = divmod(2*r*((k-b)*prev[b+1]+b*prev[b-1]), r+b)
            assert rem == 0
            row.append(val)
        F.append(row)
    out = []
    for n in range(N+1):
        scale = [1]*(T+1)
        for t in range(T-1,-1,-1):
            scale[t] = (2*n+t+1)*scale[t+1]
        num = sum(c*F[2*n+t][b]*scale[t] for (t,b),c in terms.items())
        val,rem = divmod(num,scale[0]*comb(2*n,n))
        assert not rem
        out.append(val)
    assert all(out[s] == sum(P[s][:k+1]) for s in range(33))
    return out

V,W,U = [moments(k,469) for k in (10,9,8)]
# Keep the i=2 term separate. Only its multiplier needs the width-9 moment;
# all i>=3 use at most width 8. Prepending the maximum preserves the LIS.
for n in [221,222]:
    G = V[n+1]-V[n]
    R = (81+p(19,2))*W[n]+factorial(19)*U[n]
    print("d=11 revised certificate: n, floor(10^6 G/R), floor(10^6 Vnext/(81 V))",
          n,10**6*G//R,10**6*V[n+1]//(81*V[n]))
    if n==222:
        assert G >= R and V[n+1] >= 81*V[n]

H = lambda s: V[s-1]*V[s+1]-V[s]**2
B = lambda s: V[s-1]*W[s+1]+V[s+1]*W[s-1]
for s in (466,467):
    print("k=10: s, floor(H/B), floor(10^9 Hnext/(8100 H))",
          s,H(s)//B(s),10**9*H(s+1)//(8100*H(s)))
assert H(467) >= B(467) and H(468) >= 8100*H(467)
a = [v-w for v,w in zip(V,W)]
print("last negative width-10 p-Hankel center through 467:",
      max(s for s in range(1,468) if a[s-1]*a[s+1] < a[s]**2))
```
