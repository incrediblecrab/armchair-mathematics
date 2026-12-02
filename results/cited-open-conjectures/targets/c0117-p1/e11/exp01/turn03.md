```python
from math import comb, factorial
from fractions import Fraction
from collections import defaultdict

def moments(k, N):
    # Gessel's determinant, expanding each I_j via I_{j+1}=I_{j-1}-(j/z)I_j.
    h = [{(0,0): 1}, {(0,1): 1}]
    for j in range(1,k-1):
        a = defaultdict(int,h[-2])
        for (t,b),v in h[-1].items():
            a[t+1,b] -= j*v
        h.append({e:v for e,v in a.items() if v})
    dp = {0:{(0,0):1}}
    for a in range(k):
        layer = {}
        for mask, poly in dp.items():
            for j in range(k):
                if mask & (1<<j):
                    continue
                dest = layer.setdefault(mask | (1<<j),defaultdict(int))
                sign = (-1)**((mask >> (j+1)).bit_count())
                for (u,l),v in h[abs(a-j)].items():
                    for (t,b),c in poly.items():
                        dest[t+u,b+l] += sign*v*c
        dp = {mask:{e:c for e,c in poly.items() if c} for mask,poly in layer.items()}
    terms = dp[(1<<k)-1]
    T = max(t for t,b in terms)
    F = [[1]+[0]*k]
    for r in range(1,2*N+T+1):
        prev = F[-1]+[0]
        row = []
        for b in range(k+1):
            v,rem = divmod(2*r*((k-b)*prev[b+1]+b*prev[b-1]), r+b)
            assert rem == 0
            row.append(v)
        F.append(row)
    V = []
    for n in range(N+1):
        scale = [1]*(T+1)
        for t in range(T-1,-1,-1):
            scale[t] = (2*n+t+1)*scale[t+1]
        num = sum(c*F[2*n+t][b]*scale[t] for (t,b),c in terms.items())
        val,rem = divmod(num,scale[0]*comb(2*n,n))
        assert not rem
        V.append(val)
    return V

V,W = moments(10,469),moments(9,469)
print("d=11 compressed certificate, n, floor(10^6*(V[n+1]-V[n])/((81+19!)*W[n])), floor(10^6*V[n+1]/(81*V[n]))")
for n in [221,222]:
    print(n,10**6*(V[n+1]-V[n])//((81+factorial(19))*W[n]),10**6*V[n+1]//(81*V[n]))
assert V[223]-V[222] >= (81+factorial(19))*W[222] and V[223] >= 81*V[222]
H = lambda s: V[s-1]*V[s+1]-V[s]**2
B = lambda s: V[s-1]*W[s+1]+V[s+1]*W[s-1]
print("H propagation boundary, s, floor(H/B), floor(10^9 Hnext/(8100 H))")
for s in [466,467]:
    print(s,H(s)//B(s),10**9*H(s+1)//(8100*H(s)))
p = [v-w for v,w in zip(V,W)]
print("last negative p-Hankel center through 467:",max(s for s in range(1,468) if p[s-1]*p[s+1]<p[s]**2))

# Tight group bound: rho (first-row extension) is never in the bottom-deletion fiber.
rows = [[1]]
tab = {():1}
checked = equal = 0
for s in range(1,33):
    nxt = defaultdict(int)
    for mu,f in tab.items():
        for j in range(len(mu)+1):
            if 0<j<len(mu) and mu[j-1]==mu[j]:
                continue
            a = list(mu)+([0] if j==len(mu) else [])
            a[j] += 1
            nxt[tuple(a)] += f
    row = [0]*(s+1)
    groups = defaultdict(int)
    for lam,f in nxt.items():
        row[lam[0]] += f*f
        if len(lam)>1:
            mu = lam[:-1]+((lam[-1]-1,) if lam[-1]>1 else ())
            groups[mu] += f
    for mu,total in groups.items():
        rho = (mu[0]+1,)+mu[1:]
        assert total <= s*tab[mu]-nxt[rho] <= (s-1)*nxt[rho]
    for i in range(2,s+1):
        cap = (s-1)**2*row[i]
        assert row[i-1] <= cap
        equal += row[i-1]==cap
        checked += 1
    assert sum(row)==factorial(s)
    rows.append(row)
    tab = nxt
print("sharpened shape bound: checked, equalities",checked,equal)

coeff = lambda s,i: rows[s][i] if 0<=i<=s else 0
m,n,d,i = 11,18,12,10
D = sum(coeff(m-1,j)*coeff(n+1,d-j)-coeff(m,j)*coeff(n,d-j) for j in range(m+1))
print("realizable last bad endpoint, permutation (17,16,...,1,18): signed contribution and FULL D",
      n*coeff(10,i)+coeff(10,i-1)-coeff(11,i),D)

# Certify the log-based uniform cutoff's ceiling without floating-point arithmetic.
def ln_unit(x):
    y = (x-1)/(x+1)
    partial = sum(2*y**(2*j+1)/(2*j+1) for j in range(28))
    return partial, partial + 2*y**57/(57*(1-y*y))
def ln_int(a):
    t = a.bit_length()-1
    l,h = ln_unit(Fraction(2))
    x,y = ln_unit(Fraction(a,1<<t))
    return t*l+x,t*h+y
m,K=11,18
v = 1+(K-1)**2+factorial(m)
bounds = [Fraction(8*K,15)*(4*K*K*x+y) for x,y in zip(ln_int(2*K),ln_int(v))]
ceil = lambda x: -(-x.numerator//x.denominator)
assert ceil(bounds[0])==ceil(bounds[1])
print("m=11 uniform logarithmic ceiling, exact-power ceiling, refined high-degree cutoff",
      ceil(bounds[0]),43427,(m-1)*(1+(m-2)**2))
J=(2*K)**(4*K*K)
for n in [43426,43427]:
    print("power test",n,(8*K*K-K)**n >= J*v*(8*(K-1)**2)**n)
```
