```python
from collections import Counter
from functools import lru_cache
from math import isqrt, prod
import sympy as s

x = s.symbols("x")

def sums(ds):
    a = [0]
    for d in ds:
        a += [i+d for i in a]
    return a

A = Counter(sums([3, 7, 11, 231]))
B = Counter(sums([21, 33, 77]))
def multiple(p):
    return A + B + Counter({p+i:c for i,c in B.items()})

def lags(w):
    return Counter({}) if not w else Counter({
        d: sum(a*w.get(i+d, 0) for i,a in w.items())
        for d in {j-i for i in w for j in w if j >= i}
    })

@lru_cache(None)
def options(need, budget):
    out = []
    for h in range(-isqrt(budget)-1, isqrt(budget)+2):
        l = need - 2*h
        cost = l*(l-1) + h*(h-1)
        if cost <= budget:
            out.append((l,h,budget-cost))
    return out

def prefix_search(F, cap=1500):
    D = max(F)
    assert D % 2 == 0 and F[0] == 2 and F[D] == 1
    target = lags(F)
    E = target[0] - sum(F.values()) - 2
    states = [({0:2}, {0:1}, E)]
    trace = []
    for k in range(1, D//2):
        nxt = []
        for L,H,b in states:
            need = target[D-k] - sum(c*H.get(k-i,0) for i,c in L.items() if i)
            for l,h,b1 in options(need,b):
                nxt.append((L | ({k:l} if l else {}), H | ({k:h} if h else {}), b1))
                if len(nxt) > cap:
                    return "cap", k, trace, []
        states = nxt
        assert states
        trace.append((len(states), sum(b > 0 for _,_,b in states)))
        if len(states) == 1 and states[0][2] == 0:
            L,H,_ = states[0]
            assert all((L.get(i,0),H.get(i,0)) == (F[i],F[D-i]) for i in range(k+1))
            # All remaining coefficients are binary; l+2h uniquely determines both.
            return "unique prefix", k, trace, []
    k = D//2
    solutions = []
    for L,H,b in states:
        need = target[D-k] - sum(c*H.get(k-i,0) for i,c in L.items() if i)
        mid,r = divmod(need,3)
        if r or mid*(mid-1) != b:
            continue
        W = Counter(L | {D-i:c for i,c in H.items()} | ({k:mid} if mid else {}))
        if sum(W.values()) == 32 and lags(W) == target:
            solutions.append(W)
    assert F in solutions
    other = [w for w in solutions if w != F]
    return ("hit" if other else "unique full"), k, trace, other

# For ALL p > 252, the supports of A+B and x^p B are disjoint.
# Their coefficient norms and the first 44 coefficients at either end
# are therefore independent of p (including zeros).
base = A+B
assert max(base) == 252 and max(B) == 131
generic = multiple(503)
assert all(generic[i] == base[i] and generic[634-i] == B[131-i] for i in range(44))
print("generic: left-block and right-block (sum, squared norm):",
      [(sum(t.values()),sum(c*c for c in t.values())) for t in (base,B)])
status,k,trace,_ = prefix_search(generic)
print("generic certificate:",status,k,
      "; changes (depth, #states, #with positive budget):",
      [(i,*t) for i,t in enumerate(trace,1) if i == 1 or t != trace[i-2]],flush=True)
assert status == "unique prefix" and k <= 43

summary = Counter()
pending = []
max_width = 0
for p in s.primerange(3,253):
    status,k,trace,others = prefix_search(multiple(p))
    summary[status] += 1
    max_width = max(max_width, max((t[0] for t in trace), default=0))
    if status in ("hit","cap"):
        pending.append(p)
        print("finite",p,status,"at",k,"alternative W:",[sorted(w.items()) for w in others],flush=True)
print("odd primes <=252:",dict(summary),"max completed layer width:",max_width,
      "unresolved or hit:",pending,flush=True)

@lru_cache(None)
def phi(n):
    return s.Poly(s.cyclotomic_poly(n,x,polys=True),x,domain=s.ZZ)

# For odd p, at any root of unity of order d | |p-121| other than -1,
# f has the same value as T. Neither T nor f vanishes at -1.
T = phi(462) + s.Poly.from_list([(-1)**i for i in range(121)],x,domain=s.ZZ)
assert T.degree() == 120 and T.eval(-1) != 0
# phi(d) >= sqrt(d/2), so no index beyond this bound can divide T.
orders = [d for d in range(1,2*120**2+1)
          if s.totient(d) <= 120 and T.rem(phi(d)).is_zero]
print("universal cyclotomic orders of T:",orders,flush=True)

for p in [2]+pending:
    f = phi(462)+phi(2*p)
    C = f.gcd(s.Poly(x**abs(phi(462).degree()-phi(2*p).degree())-1,x))
    R = f.exquo(C)
    unit,fac = R.factor_list()
    assert unit*prod(g**e for g,e in fac) == R
    print("direct finite check: p, cyclotomic orders, factor degrees/multiplicities:",
          p,[d for d in s.divisors(abs(phi(462).degree()-phi(2*p).degree())) if C.rem(phi(d)).is_zero],
          [(g.degree(),e) for g,e in fac],flush=True)
    if sum(e for g,e in fac) > 1:
        G = fac[0][0]
        print("counterexample: G, R/G, descending coefficients:",
              G.all_coeffs(), R.exquo(G).all_coeffs(),flush=True)
```
