```python
from functools import cache
from fractions import Fraction as Q
from math import factorial, prod, comb

# Test an RSK branching representation for BOTH ratios in the hypothesis.
# Write s=k+a and nu for the shape strictly below the first row.
# R_k(nu) is the top-row hook correction; the tilted law of nu has
# weights (f^nu R_k(nu))^2. Given nu, take an ordinary Plancherel up-step.
@cache
def parts(a):
    if not a:
        return ((),)
    return tuple((j,)+t for j in range(1,a+1) for t in parts(a-j)
                 if not t or t[0] <= j)

@cache
def f(t):
    if not t:
        return 1
    return sum(f(t[:i]+((x-1,) if x>1 else ())+t[i+1:])
               for i,x in enumerate(t) if i+1==len(t) or x>t[i+1])

@cache
def contents(t):
    return tuple(j-i for i,x in enumerate(t) for j in range(x))

@cache
def edges(t):
    out = []
    for i,x in enumerate(t+(0,)):
        if not i or x<t[i-1]:
            mu = t[:i]+(x+1,)+t[i+1:]
            out.append((mu,x-i,Q(f(mu),(sum(t)+1)*f(t))))
    assert sum(p for _,_,p in out)==1
    assert sum(c*p for _,c,p in out)==0
    assert sum(c*c*p for _,c,p in out)==sum(t)
    return tuple(out)

@cache
def R(k,t):
    if t and t[0]>k:
        return Q(0)
    return prod((Q(k-c,k+1-c) for c in contents(t)),start=Q(1))

S = 28
A = [[0]*(S+2) for _ in range(S+1)]
for s in range(1,S+1):
    for t in parts(s):
        A[s][t[0]] += f(t)**2
    assert sum(A[s])==factorial(s)

checked = invalid_edges = upper_equalities = 0
for s in range(1,S):
    for k in range(1,s+1):
        a = s-k
        mass = E2 = EL = 0
        for nu in parts(a):
            if nu and nu[0]>k:
                continue
            weight = (f(nu)*R(k,nu))**2
            mass += weight
            for mu,c,p in edges(nu):
                h = Q(k-c,k+1-c)
                if h==0:
                    invalid_edges += 1
                    continue
                assert R(k,mu)==R(k,nu)*h
                H = prod((1-Q(1,(k-b)**2) for b in contents(mu)),start=Q(1))
                E2 += weight*p*h*h
                EL += weight*p*h*(s+1+k*H)
        assert mass*comb(s,a)**2==A[s][k]
        assert Q((s+1)**2,a+1)*E2/mass==Q(A[s+1][k],A[s][k])
        L = Q(A[s+1][k]-A[s][k-1],A[s][k])
        assert EL/mass==L
        assert L<=s+k-1
        upper_equalities += (L==s+k-1)
        checked += 1
print("Exact branching identities checked:",checked,
      "inadmissible up-edges killed by h=0:",invalid_edges,
      "equalities in L<=s+k-1:",upper_equalities)

# The branching formula predicts L(k+a,k)=2k+a-1-2a/k+o(1)
# and (a+1)A(s+1,k)/((s+1)^2 A(s,k))=1-2/k+o(1/a)
# whenever (a+1)^(3/4)/k tends to zero.
# Check the trends independently with Gessel/Toda, including a>k.
N = 151
T = 2*N-1
base = [factorial(n) for n in range(T+1)]
sq,df = [],[]
for n in range(T+1):
    b = [comb(n,i) for i in range(n+1)]
    sq.append([x*x for x in b])
    df.append([(b[i]-(b[i-1] if i else 0))**2 for i in range(n//2+1)])
prev,cur = [1]+[0]*T,[1]*(T+1)
rows = [[0]*(N+1) for _ in range(N+1)]
for s in range(1,N+1):
    rows[s][1]=1
for k in range(1,101):
    hi=T-k
    nxt=base[:k+2]+[0]*(hi-k-1)
    for n in range(k+2,hi+1):
        nxt[n]=(sum(c*cur[i]*cur[n+1-i] for i,c in enumerate(df[n]))
                -sum(sq[n][i]*prev[i]*nxt[n-i] for i in range(1,n+1)))
    for n in range(k+1,N+1):
        rows[n][k+1]=nxt[n]-cur[n]
    prev,cur=cur,nxt
assert all(rows[s][:s+1]==A[s][:s+1] for s in range(1,S+1))

def L(s,k):
    return Q(rows[s+1][k]-rows[s][k-1],rows[s][k])

print("Exact floors at scale 1000: (k,a, L minus prediction,"
      " a*(normalized growth minus prediction), column gap, size gap)")
for p,q in ((1,2),(1,1),(2,1)):
    for k in (8,16,32,48):
        a=k*p//q
        s=k+a
        u=Q((a+1)*rows[s+1][k],(s+1)**2*rows[s][k])
        vals=(L(s,k)-(2*k+a-1-Q(2*a,k)), a*(u-1+Q(2,k)),
              L(s,k+1)-L(s,k),L(s+1,k)-L(s,k))
        print(k,a,*(v*1000//1 for v in vals))
```
