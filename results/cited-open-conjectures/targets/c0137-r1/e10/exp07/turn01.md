```python
from collections import Counter
from itertools import product
import sympy as sp

x = sp.Symbol("x")

def phi(k):
    return sp.cyclotomic_poly(k, x, polys=True)

def autocorrelation(h, D):
    out = Counter()
    for i, u in h.items():
        for k, v in h.items():
            out[D + i - k] += u * v
    return {j: w for j, w in out.items() if w}

def search(a, b, c, d):
    n, m = a*b, c*d
    assert a+b == c+d and all(sp.isprime(p) for p in (a,b,c,d))
    F = Counter()
    for triple in [(n,c,d), (m,a,b)]:
        for mask in product((0,1), repeat=3):
            F[sum(i*p for i,p in zip(mask,triple))] += 1
    D = max(F)
    target = autocorrelation(F, D)
    assert D % 2 == 1 and (F[0], F[D], sum(F.values()), target[D]) == (2,1,16,20)
    assert [j for j in F if j and F[j] == 2] == [a+b]

    A, B = phi(n), phi(m)
    S = A+B
    gap = abs(A.degree()-B.degree())
    scoeff = list(map(int, reversed(S.all_coeffs())))
    # Check the clearing identity directly: S(-x) prod(1+x^p) = (1+x)F.
    cleared = [v if i % 2 == 0 else -v for i,v in enumerate(scoeff)]
    for p in (a,b,c,d):
        tmp = cleared + [0]*p
        for i,v in enumerate(cleared):
            tmp[i+p] += v
        cleared = tmp
    assert cleared == [F[i]+F[i-1] for i in range(D+2)]

    # x^gap-1 is squarefree; test each of its cyclotomic factors exactly.
    orders = []
    R = S
    for t in sp.divisors(gap):
        folded = [0]*t
        for i,v in enumerate(scoeff):
            folded[i % t] += v
        f = sp.Poly.from_list(folded[::-1], x, domain=sp.ZZ)
        P = phi(t)
        if f.rem(P).is_zero:
            orders.append(t)
            R = R.exquo(P)
    print("pair", (n,m), "totients", (A.degree(),B.degree()), "gap", gap,
          "cyclotomic orders", orders, "deg R", R.degree(), "deg F", D, flush=True)

    # At depth j, u=h_j and v=h_{D-j}. The known inner convolution
    # leaves u+2v. Every integer coefficient outside {0,1} costs at
    # least 2 in sum(h_i^2-h_i); exactly 2 remains after h_0.
    choices = {}
    for u,v in product((-1,0,1,2), repeat=2):
        cost = int(u not in (0,1)) + int(v not in (0,1))
        if cost <= 1:
            choices.setdefault(u+2*v, []).append((u,v,cost))
    states = [({0:2}, {0:1}, 0, 5)]
    peak = 1
    last_multiple = 0
    for j in range(1, D//2+1):
        next_states = []
        for lo,hi,used,norm in states:
            rem = target.get(j,0) - sum(w*hi.get(j-i,0) for i,w in lo.items())
            for u,v,cost in choices.get(rem, ()):
                newnorm = norm+u*u+v*v
                if used+cost > 1 or newnorm > 20:
                    continue
                L, T = lo.copy(), hi.copy()
                if u: L[j] = u
                if v: T[j] = v
                next_states.append((L,T,used+cost,newnorm))
        states = next_states
        peak = max(peak,len(states))
        if len(states) > 1:
            last_multiple = j

    complete = identical = proper = 0
    for lo,hi,used,norm in states:
        H = {**lo, **{D-i:v for i,v in hi.items()}}
        if used != 1 or norm != 20 or sum(H.values()) != 16:
            continue
        if autocorrelation(H,D) != target:
            continue
        complete += 1
        if H == F:
            identical += 1
            continue
        Hneg = sp.Poly.from_dict({(i,):(-1)**i*v for i,v in H.items()}, x, domain=sp.ZZ)
        G = R.gcd(Hneg)
        Q = R.exquo(G)
        assert G*Q == R
        print("alternative H ascending terms", sorted(H.items()),
              "gcd degree", G.degree(), "quotient degree", Q.degree(), flush=True)
        if G.degree() > 0 and Q.degree() > 0:
            proper += 1
            print("COUNTEREXAMPLE", (n,m), "gcd and quotient (descending coefficients)",
                  list(map(int,G.all_coeffs())), list(map(int,Q.all_coeffs())), flush=True)
    assert identical == 1
    print("peak active prefixes", peak, "last depth with alternatives", last_multiple,
          "paired endpoint completions", len(states), "full HH*=FF* solutions", complete,
          "nontrivial solutions", complete-identical, "proper gcds", proper, flush=True)

for args in [(3,349,5,347), (3,353,7,349), (41,59,47,53)]:
    search(*args)
```
