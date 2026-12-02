```python
from fractions import Fraction
from functools import cache

S = 2**20  # All reported interval endpoints are multiples of n/S.

def challenger(b, h, r, kind):
    branching = [b + 1] + [b] * (h - 1)
    branching[0 if kind == "root" else h - 2] = r
    N = [1]
    for k in branching:
        N.append(N[-1] * k)
    # A target at depth j shares the source's first k edges in N[j]/N[k] cases.
    Q = [[(i+j)*N[j] - 2*sum(N[j]//N[k] for k in range(1, min(i,j)+1))
          for j in range(h+1)] for i in range(h+1)]
    return sum(N), Q

def complete_program(b, n):
    H, width, total = 0, 1, 1
    while total < n:
        width *= b+1 if H == 0 else b
        H += 1
        total += width
    program = [()]  # Leaf. Other entries list (multiplicity, child type).
    @cache
    def node(j, fill):
        if j == 1:
            children = [(fill, 0)] if fill else []
        else:
            d = b+1 if j == H else b
            cap = b**(j-1)
            q, rem = divmod(fill, cap)
            groups = [(q, cap), (int(rem != 0), rem), (d-q-int(rem != 0), 0)]
            children = [(m, node(j-1, k)) for m, k in groups if m]
        if not children:
            return 0
        program.append(tuple(children))
        return len(program)-1
    root = node(H, n-(total-width))
    sizes = []
    for children in program:
        sizes.append(1+sum(m*sizes[i] for m,i in children))
    assert sizes[root] == n and root == len(program)-1
    return program

def F(program, lam):
    # For sum(x)=1, x'Dx = 2 sum_e s_e(1-s_e), s_e the child-side mass.
    # Minimize lam*x'x - x'Dx. Each subtree cost at mass t is A*t*t-2*B*t+K,
    # excluding its incoming edge. F>0 iff lam>rho; F<0 iff lam<rho.
    one = lam**0
    base = one/lam
    values = []
    for children in program:
        P, U, R = base, 0, 0
        for m, idx in children:
            a, v, k = values[idx]
            w = m*one/(a+2)
            P += w
            U += w*(v+1)
            R += m*k-w*(v+1)**2
        a = one/P
        values.append((a, a*U, R+a*U*U))
    a, v, k = values[-1]
    return a-2*v+k

def complete_band(program, n, h):
    # Float only proposes endpoints. Both endpoints are checked over Q.
    lo, hi = 0, 2*h*S
    while hi-lo > 1:
        mid = (lo+hi)//2
        if F(program, n*mid/S) < 0:
            lo = mid
        else:
            hi = mid
    while F(program, Fraction(n*lo, S)) > 0:
        lo -= 1
    while F(program, Fraction(n*hi, S)) < 0:
        hi += 1
    return lo, hi

def challenger_band(Q, n):
    x = [1]*len(Q)
    for _ in range(100):
        y = [sum(a*v for a,v in zip(row,x)) for row in Q]
        # Collatz-Wielandt bounds with outward integer rounding.
        lo = min(S*v//(n*u) for u,v in zip(x,y))
        hi = max(-((-S*v)//(n*u)) for u,v in zip(x,y))
        if hi-lo <= 2:
            return lo, hi
        x = y
    raise ArithmeticError("depth quotient bounds did not converge")

records = {"root": [], "fringe": []}
unresolved = []
largest_n = 0
for b in range(2, 17):
    for h in range(3, 13):
        if (b,h) == (2,3):
            continue
        for kind in records:
            for deficiency in range(1,b):
                r = (b+1 if kind == "root" else b) - deficiency
                n, Q = challenger(b,h,r,kind)
                p = complete_program(b,n)
                cl,ch = complete_band(p,n,h)
                tl,th = challenger_band(Q,n)
                largest_n = max(largest_n,n)
                key = (b,h,r,n)
                if th < cl:
                    sep = Fraction(n*(th+cl), 2*S)
                    print("COUNTEREXAMPLE:", kind, key, "separator", sep,
                          "T upper", Fraction(n*th,S), "C lower", Fraction(n*cl,S),
                          flush=True)
                    raise SystemExit
                if ch >= tl:
                    unresolved.append((kind,key,(cl,ch),(tl,th)))
                records[kind].append((tl-ch,th-cl,key))
                if (b,h,deficiency) in [(2,4,1),(3,3,1),(16,12,1)]:
                    print("sample", kind, key, "C", (cl,ch), "T", (tl,th),
                          "units n/2^20", flush=True)

for kind, rows in records.items():
    print(kind, "tested", len(rows), "closest normalized gaps (units 2^-20)",
          sorted(rows)[:3])
print("largest n", largest_n, "unresolved", len(unresolved), unresolved[:4])
```
