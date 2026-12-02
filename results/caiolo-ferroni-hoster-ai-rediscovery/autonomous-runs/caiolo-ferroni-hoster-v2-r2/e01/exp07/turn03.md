```python
from math import factorial
from time import monotonic

start = monotonic()
limit = 640
C = [[1]]
for k in range(1, limit + 1):
    row = C[-1]
    C.append([1] + [u+v for u,v in zip(row, row[1:])] + [1])

def sign_at(g, p, b, e):
    # Evaluate at t = -p*2**(e-b). Use the reciprocal when |t| >= 1.
    # Rounding each Horner step to an integer causes total error <= degree
    # because the argument used for Horner has absolute value <= 1.
    d = len(g)-1
    if e < 0:
        shift = b-e
        v = g[-1]
        for i in range(d-1, -1, -1):
            v = g[i] - ((p*v) >> shift)
    else:
        den = p << e
        v = g[0]
        for i in range(1, d+1):
            v = g[i] - ((v << b)//den)
        if d % 2:
            v = -v
    if abs(v) > d:
        return 1 if v > 0 else -1
    # Ambiguous rounded result: evaluate exactly, clearing dyadic denominators.
    v = g[-1]
    shift = e-b
    if shift >= 0:
        x = -(p << shift)
        for a in reversed(g[:-1]):
            v = v*x + a
    else:
        for i,a in enumerate(reversed(g[:-1]), 1):
            v = -p*v + (a << (-shift*i))
    return (v > 0) - (v < 0)

def certify(n, g):
    d = len(g)-1
    lo = min(0, g[0].bit_length() - g[1].bit_length() - 2)
    hi = max(0, g[-2].bit_length() - g[-1].bit_length() + 2)
    for multiplier in (1, 2, 4, 8, 16):
        prev, changes, max_D = 1, 0, 0
        for e in range(lo, hi+1):
            denom = 16+e*e
            target = (multiplier*n+denom-1)//denom
            b = (target-1).bit_length()
            D = 1 << b
            max_D = max(max_D, D)
            for p in range(D, 2*D):
                s = sign_at(g, p, b, e)
                if s:
                    changes += s != prev
                    prev = s
        changes += prev != (-1)**d
        if changes == d:
            return lo, hi, max_D
    return None

T = [[], [1]]
c = [0,1]
total = largest_D = cases = 0
lowest = highest = 0
for n in range(2,limit+1):
    c = [0] + [c[j-1]+(n-1)*c[j] for j in range(1,n)] + [1]
    # A = sum_{j<n} c(n,j) T_j. T_j is symmetric about (j-1)/2
    # because every chain factor B_gap is symmetric about gap/2.
    a = [0]*n
    a[0] = c[1]
    for j in range(3,n):
        tj, w = T[j], c[j]
        for i in range(1,j//2):
            z = tj[i]*w
            a[i] += z
            a[j-1-i] += z
        if j%2:
            a[j//2] += tj[j//2]*w
    # (1-x) T_n = x A(x) - x^(n-1) A(1/x), hence
    # (1-x) H_n = A(x) - x^(n-1) A(1/x).
    h = []
    v = 0
    for i in range((n-1)//2+1):
        v += a[i]-a[n-1-i]
        h.append(v)
    T.append([v-a[i] for i,v in enumerate(h)])
    d = n-2
    m = d//2
    h = h[:m+1]
    assert h[0] == factorial(n-1)
    g = []
    for i in range(m+1):
        v = h[i]
        g.append(v)
        row = C[d-2*i]
        for j in range(1,m-i+1):
            h[i+j] -= v*row[j]
    if n == 8:
        assert g == [5040,147518,416724,85680]
    if n < 9:
        continue
    if n == 9:
        assert g == [40320,2055688,10985234,7418160]
        print("N=9: g(-1), 8^3*g(-1/8), g(0) =",
              sum(v*(-1)**i for i,v in enumerate(g)),
              sum(v*(-1)**i*8**(m-i) for i,v in enumerate(g)),g[0],flush=True)
    cert = certify(n,g) if min(g)>0 else None
    if cert is None:
        from sympy import Poly, Symbol, ZZ
        t = Symbol('t')
        print("First mesh miss N =",n,"g ascending =",g,flush=True)
        a = Poly.from_list(g[::-1],t,domain=ZZ).sqf_part()
        sd = a.degree()
        b = a.diff()
        seq = [a]
        while not b.is_zero:
            seq.append(b)
            r = a.prem(b)
            if b.LC()>0 or (a.degree()-b.degree()+1)%2==0:
                r = -r
            a,b = b,r.primitive()[1]
        def variations(vals):
            signs = [1 if v>0 else -1 for v in vals if v!=0]
            return sum(u!=v for u,v in zip(signs,signs[1:]))
        vm = variations(p.LC()*(-1)**p.degree() for p in seq)
        vz = variations(p.TC() for p in seq)
        print("Sturm (squarefree degree,V(-inf),V(0)) =", (sd,vm,vz),flush=True)
        if vm-vz != sd:
            break
    else:
        lo,hi,D = cert
        lowest,highest,largest_D = min(lowest,lo),max(highest,hi),max(largest_D,D)
    cases += 1
    total += m
    if n%64==0 or n==limit:
        print("through",n,"gamma degree",m,"mesh",cert,
              "seconds",round(monotonic()-start,1),flush=True)
    if monotonic()-start>235:
        break
print("certified N=9.."+str(8+cases),"cases",cases,"negative gamma roots",total,
      "enclosing grid (min exponent,max exponent,max density)",(lowest,highest,largest_D))
```
