```python
from math import prod
from collections import Counter
import sympy as S

def gaussian(n, j, q):
    if not 0 <= j <= n:
        return 0
    return prod(q**(n-i)-1 for i in range(j)) // prod(q**(i+1)-1 for i in range(j))

def relation_column_action(q, r, s, v):
    n = 2*r+2
    br = lambda j: (q**j-1)//(q-1)
    c = [br((h+1)//2) for h in range(n)]
    b = [br(r+1)-ch for ch in c]
    def T(w):
        return [(c[h]*w[h-1] if h else 0) +
                (b[h]*w[h+1] if h+1<n else 0) for h in range(n)]
    prev, cur = v, T(v)
    for h in range(1,s):
        numer = [a-b[h-1]*z for a,z in zip(T(cur),prev)]
        assert all(z%c[h+1] == 0 for z in numer)
        prev, cur = cur, [z//c[h+1] for z in numer]
    return cur

cases = Counter()
for q in (2,3,4,8,11,25):
    for r in range(1,21):
        n = 2*r+2
        for t in range(1,r+1):
            s = 2*t+1
            counts = relation_column_action(q,r,s,[int(h==s) for h in range(n)])
            assert [h for h,z in enumerate(counts) if z] == list(range(0,2*min(r,s)+1,2))
            if r < s:
                cases["all same-side vertices within two steps"] += 1
            else:
                cases["unequal common-neighbor counts"] += 1
                midpoints = gaussian(s,t+1,q)**2
                lower = gaussian(r-1,r-t,q)*gaussian(r,t+1,q)*q**((t+1)**2)
                assert counts[2] >= lower > midpoints == counts[2*s]
            if (q,r,t) == (2,6,1):
                L, seen = [[0]], {0}
                while True:
                    z = relation_column_action(q,r,s,[int(h in L[-1]) for h in range(n)])
                    block = [h for h in range(n) if z[h] and h not in seen]
                    if not block: break
                    L.append(block)
                    seen.update(block)
                print("replacement (q,r,t)=(2,6,1): layers",L)
                print("common-neighbor counts at parent h=2 and h=2s:",counts[2],counts[2*s],
                      "; constructive lower bound at h=2:",lower)
print("replacement checks:",dict(cases))

# Symbolic incidence recurrence, with p=sqrt(q), R=q**r, z=q**a.
p,R,z = S.symbols("p R z", positive=True)
q = p**2
K = (q*R-1)/(q-1)
theta = p*(R-1)/(q-1)
A = (q*R**2-1)/((R-1)*(q*R-1))
def E(z): return 1-A*(1-1/z)
def O(z): return theta/K-A/p*(1-1/z)
ce,co = (z-1)/(q-1),(q*z-1)/(q-1)
resid = [theta*E(z)-ce*O(z/q)-(K-ce)*O(z),
         theta*O(z)-co*E(z)-(K-co)*E(q*z)]
print("symbolic residuals in (7), even/odd:",[S.factor(v) for v in resid])
print("u_(2r), u_(2r+1):",S.factor(E(R)),S.factor(O(R)))

# Certify the sign change identifying theta_1: the point-count
# numerators are positive at a=r-1, negative at a=r.
m=(R-1)/(q-1)
m1=K
N=(q*R**2-1)/(q-1)
D=m*(1-m/N)
I=(R/z-1)/(q-1)
print("point-count cosine identity residuals:",
      [S.factor(E(z)-(I-m*m/N)/D), S.factor(O(z)-(I-m*m1/N)/(p*D))])
print("N - ([r]+q^r [r+1]):",S.factor(N-(m+R*m1)))

sub={p:S.sqrt(2),R:4}
u=[S.factor((E if i%2==0 else O)(p**(2*(i//2))).subs(sub)) for i in range(6)]
print("incidence (2,2,0), cosines:",u)
for j in (4,5):
    print(f"endpoint {j} vs interior 3, positive cross-difference:",
          S.expand(j*j*(1-u[3])-9*(1-u[j])).simplify())
```
