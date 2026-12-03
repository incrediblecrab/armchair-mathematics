```python
from math import comb, factorial
from fractions import Fraction as Fr
from collections import Counter, defaultdict

# Recover the actual first-hit second moments, rather than estimating them
# by the secant or by projection. All arithmetic affecting signs is integral.
S, K = 320, 45
T = S + K + 1
C = [[comb(n,i)**2 for i in range(n+1)] for n in range(T+1)]
E = [[c - (comb(n,i)*comb(n,i-1) if i else 0)
      for i,c in enumerate(row)] for n,row in enumerate(C)]
F = [[1]+[0]*T, [1]*(T+1)]
for j in range(1,K):
    prev,cur = F[-2:]
    nxt = []
    for n in range(len(cur)-1):
        rhs = sum(e*cur[i]*cur[n+1-i] for i,e in enumerate(E[n]) if e)
        rhs -= sum(C[n][i]*prev[i]*nxt[n-i] for i in range(1,n+1) if prev[i])
        nxt.append(rhs)
    F.append(nxt)
h = [[0]+[F[j][s]-F[j-1][s] for j in range(1,K+1)] for s in range(S+3)]
assert all(F[2][s] == comb(2*s,s)//(s+1) for s in range(S+3))

# Independent tableau check of the recursion for Y below.
direct = {}
tab = {():1}
for s in range(19):
    nxt = defaultdict(int)
    for mu,f in tab.items():
        for i in range(len(mu)):
            if not i or mu[i-1]>mu[i]:
                nxt[mu[:i]+(mu[i]+1,)+mu[i+1:]] += f
        nxt[mu+(1,)] += f
    if s:
        for j in range(1,s+1):
            direct[s,j] = sum((nxt[(j+1,)+mu[1:]]-f)**2
                              for mu,f in tab.items() if mu[0]==j)
    tab = nxt

counts = defaultdict(Counter)
first = {}
extreme = {}
def test(name,z,s,k):
    counts[name][(z>0)-(z<0)] += 1
    if z<0 and name not in first:
        first[name]=(s,k)

for s in range(1,S+1):
    q = Y = 0  # lower-width first and second unnormalized moments of x
    for k in range(1,min(K,s)+1):
        H,L = h[s][k],h[s][k-1]
        Q = h[s+1][k]-L
        Q1 = h[s+2][k]-h[s+1][k-1]
        g = s*H+q-Q
        p = Q-2*q
        M = H*Q1-h[s+1][k]*Q
        base = ((s+1)*H+g-q)*L+(2*g-q)*q
        delta,rem = divmod(M+g*g-base,H)
        assert not rem
        Yupper = Y+delta
        if s<=18:
            assert Yupper==direct[s,k]
        boundary = base-H*Y
        assert M == boundary+(H*Yupper-g*g)
        assert H*Yupper>=g*g and 0<=Y<=p
        if k>=2:
            V = L*Y-q*q  # variance of lower-width x, times L^2
            budget = base*L-H*q*q
            assert L*boundary==budget-H*V
            test("actual DU boundary",boundary,s,k)
            test("lower conditional variance <= s",s*L*L-V,s,k)
            test("lower conditional variance <= 2s",2*s*L*L-V,s,k)
            test("budget covers variance s",budget-s*H*L*L,s,k)
            j=k-1
            u,r=divmod(s,j)
            lo=Fr(s-j,j)
            hi=Fr((s+1)*u*(u+j-r+1),(u+j+1)*(u+j-r))-1
            sec=base-H*((lo+hi)*q-lo*hi*L)
            proj=base-H*p
            if max(sec,proj)<0:
                test("actual boundary where both earlier bounds fail",boundary,s,k)
                test("budget covers variance s there",budget-s*H*L*L,s,k)
            for name,num,den,sign in (
                ("largest variance / s",V,s*L*L,1),
                ("smallest budget / variance (nonzero variance only)",budget,H*V,-1),
            ):
                if den and (name not in extreme or
                            sign*(num*extreme[name][1]-den*extreme[name][0])>0):
                    extreme[name]=(num,den,s,k)
            if (s,k) in ((4,3),(105,16),(170,18),(240,21),(320,24),(320,25)):
                # Compact, exact rational intervals of width 1/1000.
                print((s,k),"floor(1000 * (variance/s, budget/(H*L^2*s),"
                      " boundary/(H*L*s))) =",
                      (1000*V//(s*L*L),1000*budget//(s*H*L*L),
                       1000*boundary//(s*H*L)))
        q,Y=g,Yupper

print("2<=k<=min(s,%d), s<=%d" % (K,S))
for name,c in counts.items():
    print(name, "(negative,zero,positive)",tuple(c[i] for i in (-1,0,1)),
          "first negative",first.get(name))
for name,(a,b,s,k) in extreme.items():
    print(name, "at",(s,k),"floor(10^6 * ratio)",10**6*a//b)
```
