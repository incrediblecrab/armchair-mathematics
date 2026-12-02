```python
from functools import cache
from itertools import combinations_with_replacement, accumulate
from math import comb, gcd, prod
from fractions import Fraction
from collections import defaultdict, Counter
from time import monotonic

def primitive(p):
    while p and not p[-1]:
        p.pop()
    if not p:
        return []
    g = gcd(*p)
    return [v // g for v in p] if g > 1 else p

def negrem(a, b):
    # Every scaling in the pseudo-division is positive.
    p = a[:]
    while len(p) >= len(b):
        u, v = p[-1], b[-1]
        g = gcd(u, v)
        s, t = abs(v) // g, (u if v > 0 else -u) // g
        k = len(p) - len(b)
        p = [s * z for z in p]
        for j, z in enumerate(b):
            p[k+j] -= t*z
        p = primitive(p)
    return [-z for z in p]

def variations(vals):
    signs = [z > 0 for z in vals if z]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm(g):
    a = primitive(list(g))
    b = primitive([i*a[i] for i in range(1, len(a))])
    chain = [a]
    while b:
        chain.append(b)
        if len(b) == 1:
            break
        a, b = b, negrem(a, b)
    if len(chain[-1]) != 1:
        import sympy as sp
        t = sp.Symbol("t")
        sf = sp.Poly.from_list(list(reversed(g)), t, domain=sp.ZZ).sqf_part()
        return sturm([int(z) for z in reversed(sf.all_coeffs())])
    return (len(chain[0])-1,
            variations(p[-1] * (-1)**(len(p)-1) for p in chain),
            variations(p[0] for p in chain),
            variations(p[-1] for p in chain))

def gamma(h):
    d = len(h)-1
    assert h == h[::-1]
    g = []
    for i in range(d//2 + 1):
        g.append(h[i] - sum(v*comb(d-2*j, i-j) for j, v in enumerate(g)))
    return g

def rank(t):
    c, a, b, e = t
    return 2*c+a+b+e

def finish(rows, r, augmented):
    # Q^{-1}: -sum_{k<r} (-1)^(r-k) [r-k+1]_x rows[k].
    # Multiplication by Z_{-x} cancels the last monomial in each bracket.
    size = r + int(augmented)
    diff = [0]*(size+1)
    for k in range(r):
        width = r-k+int(augmented)
        sign = (-1)**(r-k+1)
        for i, v in enumerate(rows[k]):
            diff[i] += sign*v
            diff[i+width] -= sign*v
    return list(accumulate(diff[:-1]))

def engine(q):
    @cache
    def G(n, k):
        if not 0 <= k <= n:
            return 0
        if k == 0 or k == n:
            return 1
        return G(n-1, k-1) + q**k * G(n-1, k)

    @cache
    def gl(h):
        return prod(q**h-q**i for i in range(h))

    @cache
    def disjoint(n, a, b, z):
        # Ordered trace spaces in T/D. The third meets A+B in a graph
        # of an isomorphism between h-subspaces of A and B.
        return (G(n,a)*G(n-a,b)*q**(a*b) *
                sum(G(a,h)*G(b,h)*gl(h)*G(n-a-b,z-h)*
                    q**((a+b-h)*(z-h))
                    for h in range(max(0,z-(n-a-b)), min(a,b,z)+1)))

    @cache
    def traces(c, cap):
        out = []
        for l in range(min(c,cap//2)+1):
            n, lim = c-l, cap-2*l
            for a in range(min(n,lim)+1):
                for b in range(min(n-a,lim-a)+1):
                    for z in range(min(n-max(a,b),lim-a-b)+1):
                        ways = G(c,l)*disjoint(n,*sorted((a,b,z)))
                        if ways:
                            out.append((l,n,a,b,z,lim-a-b-z,ways))
        return out

    @cache
    def lifts(e, codim):
        return tuple(G(e,j)*q**(codim*j) for j in range(e+1))

    @cache
    def child(l, a, b, z):
        return (l, *sorted((a,b,z)))

    def lower_counts(top, cap):
        c, e1, e2, e3 = top
        out = defaultdict(int)
        for l,n,a,b,z,room,v in traces(c,cap):
            A, B, C = lifts(e1,n-a), lifts(e2,n-b), lifts(e3,n-z)
            for i in range(min(e1,room)+1):
                vi = v*A[i]
                for j in range(min(e2,room-i)+1):
                    vij = vi*B[j]
                    for k in range(min(e3,room-i-j)+1):
                        out[child(l,a+i,b+j,z+k)] += vij*C[k]
        return out

    def rows(top, cap):
        ans = [[0]*(k+1) for k in range(cap+1)]
        for t, n in lower_counts(top,cap).items():
            row = ans[rank(t)]
            for j, v in enumerate(F(t)):
                row[j] += n*v
        assert ans[0] == [1]
        if cap >= 1:
            c, *es = top
            assert ans[1][0] == sum(G(c+e,1) for e in es)
        return ans

    @cache
    def F(t):
        k = rank(t)
        if not k:
            return (1,)
        p = finish(rows(t,k-1),k,True)
        assert p == p[::-1]
        return tuple(p)

    return rows

start = monotonic()
offsets = list(combinations_with_replacement(range(4),3))
signatures, byrank, nearest = Counter(), Counter(), {}
total = 0

def test(q, top, rows):
    global total
    R = min(16,rank(top))
    if R < 5:
        return
    a = rows(top,R-1)
    for r in range(5,R+1):
        h = finish(a,r,False)
        g = gamma(h)
        m = (r-1)//2
        assert len(g) == m+1 and all(v > 0 for v in g)
        deg, vm, v0, vp = sturm(g)
        signatures[(r,deg,vm,v0,vp)] += 1
        byrank[r] += 1
        total += 1
        if vm-v0 != deg:
            print("CANDIDATE q, (c,e1,e2,e3), r:",q,top,r,
                  "\nH ascending:",h,"\ngamma ascending:",g,
                  "\nsquare-free degree, variations:",(deg,vm,v0,vp),flush=True)
            raise SystemExit
        for i in range(1,m):
            num = g[i]**2 * i*(m-i)
            den = g[i-1]*g[i+1]*(i+1)*(m-i+1)
            if r not in nearest or num*nearest[r][1] < den*nearest[r][0]:
                nearest[r] = num, den, (q,top,r,i)
        if q == 2 and top == (3,0,0,0):
            expected = {5:Fraction(7219969,1306420),6:Fraction(3659569,1160064)}
            assert Fraction(g[1]**2,4*g[0]*g[2]) == expected[r]
        if q == 2 and top == (4,0,0,0) and r in (5,8):
            print("baseline",q,top,r,"H",h,"gamma",g,"Sturm",(deg,vm,v0,vp),flush=True)

for q in (2,3,4,8):
    rows = engine(q)
    if q == 2:
        for c in range(4,13):
            test(q,(c,0,0,0),rows)
        print("binary zero-offset baseline complete",total,round(monotonic()-start,2),flush=True)
    for c in range(2,13):
        for es in offsets:
            if q == 2 and c >= 4 and es == (0,0,0):
                continue
            test(q,(c,*es),rows)
    print("completed order",q,"cumulative tests",total,"seconds",round(monotonic()-start,2),flush=True)

print("Sturm signatures (r,square-free degree,V(-inf),V(0),V(+inf)): counts",sorted(signatures.items()))
print("tests by rank",sorted(byrank.items()))
for r,(num,den,where) in sorted(nearest.items()):
    print("minimum normalized adjacent-coefficient ratio",r,round(num/den,9),where,
          str(Fraction(num,den)) if r in (5,6) else "")
```
