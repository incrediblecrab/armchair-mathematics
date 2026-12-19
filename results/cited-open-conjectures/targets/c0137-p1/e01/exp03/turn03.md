```python
from collections import Counter, defaultdict
from functools import lru_cache
from math import isqrt
import sympy as s

def subset_sums(ds):
    a = [0]
    for d in ds:
        a += [i+d for i in a]
    return a

A = Counter(subset_sums((3, 7, 11, 231)))
B = Counter(subset_sums((21, 33, 77)))
base = A+B

def multiple(p):
    return base + Counter({p+i:c for i,c in B.items()})

def autocorr(w):
    t = Counter()
    for i,a in w.items():
        for j,b in w.items():
            if j >= i:
                t[j-i] += a*b
    return {i:c for i,c in t.items() if c}

@lru_cache(None)
def options(need, budget):
    out = []
    for h in range(-isqrt(budget)-1, isqrt(budget)+2):
        l = need-2*h
        cost = h*(h-1)+l*(l-1)
        if cost <= budget:
            out.append((l,h,budget-cost))
    return out

def search(p, cap=160):
    F = multiple(p)
    D = max(F)
    t = autocorr(F)
    assert D % 2 == 0 and F[0] == 2 and F[D] == 1 and sum(F.values()) == 32
    E = t[0]-32-2
    states = [({0:2}, {0:1}, E, 3)]
    trace = []
    for k in range(1, D//2):
        new = []
        for L,H,b,S in states:
            need = t.get(D-k,0)-sum(a*H.get(k-i,0) for i,a in L.items() if i)
            for l,h,b1 in options(need,b):
                S1 = S+l+h
                if not -(b1//2) <= 32-S1 <= D-2*k-1+b1//2:
                    continue
                new.append((L|{k:l} if l else L, H|{k:h} if h else H, b1, S1))
                if len(new) > cap:
                    return "width cap", k, E, trace, []
        states = new
        assert states
        trace.append((len(states),sum(b > 0 for _,_,b,_ in states)))
        if len(states) == 1 and states[0][2] == 0:
            L,H,_,_ = states[0]
            assert all((L.get(i,0),H.get(i,0)) == (F[i],F[D-i]) for i in range(k+1))
            # The next binary pair is unique from l+2h; the middle is unique from 3m.
            return "unique prefix", k, E, trace, []
    k = D//2
    solutions = []
    for L,H,b,S in states:
        m = 32-S
        if m*(m-1) != b:
            continue
        W = L | {D-i:c for i,c in H.items()} | ({k:m} if m else {})
        if autocorr(W) == t:
            solutions.append(W)
    assert dict(F) in solutions
    other = [w for w in solutions if w != F]
    return "hit" if other else "unique full", k, E, trace, other

status,k,E,tr,_ = search(503)
assert status == "unique prefix" and k <= 43
assert max(base) == 252 and max(B) == 131
assert 253+131-k > max(base) and k < 253 and 2*k < 253+131
print("ALL odd primes p>252: disjoint blocks base+x^p B; (mass,squared norm) =",
      [(sum(w.values()),sum(c*c for c in w.values())) for w in (base,B)])
print("generic defect, uniqueness depth, changes (depth,width,positive budgets):",
      E,k,[(i,*a) for i,a in enumerate(tr,1) if i == 1 or a != tr[i-2]],flush=True)

summary = defaultdict(list)
hits = {}
for p in s.primerange(3,253):
    status,k,E,_,other = search(p)
    summary[status].append((p,k,E))
    if other:
        hits[p] = other
for status,rows in summary.items():
    print(status, "(p,depth,initial defect):", rows,flush=True)

x = s.symbols("x")
def phi(d):
    return s.cyclotomic_poly(d,x,polys=True).set_domain(s.ZZ)

# For odd p, orders divide |p-121|, and away from -1 one may replace
# (1+x^p)/(1+x) by (1+x^121)/(1+x). Neither polynomial vanishes at -1.
T = phi(462) + s.Poly.from_list([(-1)**i for i in range(121)],x,domain=s.ZZ)
assert T.degree() == 120 and T.eval(-1) == 122
M = 2*T.degree()**2  # phi(d) >= sqrt(d/2)
tot = list(range(M+1))
for q in range(2,M+1):
    if tot[q] == q:
        for j in range(q,M+1,q):
            tot[j] -= tot[j]//q
ds = [d for d in range(1,M+1) if tot[d] <= 120]
orders = [d for d in ds if T.rem(phi(d)).is_zero]
print("T: number of possible orders, largest tested, exact cyclotomic orders:",
      len(ds),max(ds),orders,flush=True)

for p,others in hits.items():
    f = phi(462)+phi(2*p)
    C = f.gcd(s.Poly(x**abs(p-121)-1,x))
    R = f.exquo(C)
    for w in others:
        W = s.Poly.from_dict({(i,):a for i,a in w.items()},x,domain=s.ZZ)
        G = R.gcd(W)
        Q = R.exquo(G)
        print("hit p, C, gcd and cofactor degrees:",p,C.as_expr(),G.degree(),Q.degree())
        if min(G.degree(),Q.degree()) > 0:
            assert G*Q == R
            print("COUNTEREXAMPLE; G and Q descending coefficients:",
                  G.all_coeffs(),Q.all_coeffs(),flush=True)
```
