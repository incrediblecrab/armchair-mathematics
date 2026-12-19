```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from math import factorial, gcd, lcm, prod
from sympy import divisors, totient, primerange

# Scan PSL_n(2) = GL_n(2), 3 <= n <= 16. Reconstruct the class
# tables for vector, extension-field and direct-sum stabilizers.
N = 16
target = Fraction(89, 325)

@cache
def parts(n, least=1):
    if n == 0:
        return ((),)
    return tuple((i,) + p for i in range(least, n+1)
                 for p in parts(n-i, i))

@cache
def orderGL(n, q):
    return prod(q**n - q**i for i in range(n))

def check(rows, size):
    assert all(v > 0 and size % c == 0 and c % m == 0
               for (m,c),v in rows.items())
    assert sum(v*(size//c) for (m,c),v in rows.items()) == size
    return rows

@cache
def local(qd, part):
    # Centralizer of a primary module, with residue field of size qd.
    b = Counter(part)
    k = sum((2*i+1)*v for i,v in enumerate(reversed(part)))
    k -= sum(v*(v+1)//2 for v in b.values())
    return qd**k * prod(qd**j-1 for v in b.values() for j in range(1,v+1))

@cache
def irreds(q, d):
    z = q**d-1
    ans = []
    for m in divisors(z):
        m = int(m)
        if any((q**i-1) % m == 0 for i in range(1,d)):
            continue
        num = int(totient(m))
        assert num % d == 0
        ans.append((m,num//d))
    return ans

# Coefficients count distinct classes, including indistinguishable
# (order,centralizer) rows with their full multiplicities.
def unit(n):
    return [Counter({(1,1):1})] + [Counter() for _ in range(n)]

def conv(A,B):
    n = len(A)-1
    out = [Counter() for _ in A]
    for i,ai in enumerate(A):
        if not ai:
            continue
        for j in range(n-i+1):
            if not B[j]:
                continue
            dst = out[i+j]
            for (m,c),a in ai.items():
                for (k,d),b in B[j].items():
                    dst[lcm(m,k),c*d] += a*b
    return out

def add_colors(A, B, count):
    while count:
        if count & 1:
            A = conv(A,B)
        count >>= 1
        if count:
            B = conv(B,B)
    return A

@cache
def linear(q,n,ext=1,no_one=False):
    # Parameterize classes over F_q. For ext>1, record instead the
    # centralizer after scalar extension to F_(q^ext). A degree-d
    # polynomial splits into gcd(d,ext) distinct factors there.
    A = unit(n)
    for d in range(1,n+1):
        split = gcd(d,ext)
        for m,num in irreds(q,d):
            if no_one and m == 1:
                continue
            B = unit(n)
            for k in range(1,n//d+1):
                for part in parts(k):
                    c = local(q**(ext*d//split),part)**split
                    unip = 1 << (part[-1]-1).bit_length()
                    B[k*d][m*unip,c] += 1
            A = add_colors(A,B,num)
    return A

def matching(G,H,S):
    # Exact capacitated augmenting paths. Processing in increasing
    # centralizer order is maximum-weight greedy in a transversal matroid.
    gs,hs = defaultdict(dict),defaultdict(dict)
    for (m,c),k in G.items():
        gs[m][c] = k
    for (m,c),k in H.items():
        hs[m][c] = k
    missing = 0
    for m,levels in gs.items():
        free = hs[m].copy()
        edges = {c:[h for h in free if c%h == 0] for c in levels}
        held = defaultdict(Counter)
        def path(c, limit, seen_g, seen_h):
            seen_g.add(c)
            for h in edges[c]:
                if h in seen_h:
                    continue
                seen_h.add(h)
                if free[h]:
                    f = min(limit,free[h])
                    free[h] -= f
                    held[h][c] += f
                    return f
                for old,used in list(held[h].items()):
                    if used and old not in seen_g:
                        f = path(old,min(limit,used),seen_g,seen_h)
                        if f:
                            held[h][old] -= f
                            held[h][c] += f
                            return f
            return 0
        for c,k in sorted(levels.items()):
            while k:
                f = path(c,k,set(),set())
                if not f:
                    break
                k -= f
            missing += k*(S//c)
    return Fraction(missing,S)

def vector_tables(n, rest):
    G,H = Counter(), Counter()
    for k in range(n+1):
        for part in parts(k):
            c1 = local(2,part)
            u = 1 << (part[-1]-1).bit_length() if part else 1
            # The centralizer is transitive on fixed vectors of each
            # given height. Orbits are grouped by shortest contributing block.
            heights = []
            larger = 0
            for s,b in sorted(Counter(part).items(),reverse=True):
                heights.append((2**b-1)*2**larger)
                larger += b
            assert sum(heights) == 2**len(part)-1
            for (m,c),a in rest[n-k].items():
                mg,cg = lcm(m,u),c*c1
                G[mg,cg] += a
                for length in heights:
                    assert cg%length == 0
                    H[mg,cg//length] += a
    return G,H

def extension(d,r):
    Q = 2**r
    inner = linear(Q,d)[d]
    stable = linear(2,d,r)[d]
    # The field-fixed elementary-divisor lists are precisely the
    # scalar extensions, without identifications. Other orbits have size r.
    H = Counter()
    for (m,c),a in inner.items():
        b = stable[m,c]
        assert a>=b and (a-b)%r==0
        if a>b:
            H[m,c] += (a-b)//r
        if b:
            H[m,r*c] += b
    assert stable.keys() <= inner.keys()
    # In each of the r-1 nonidentity field cosets, Shintani norm gives
    # the GL_d(2) classes. The semilinear element has order r*|norm|.
    for (m,c),a in linear(2,d)[d].items():
        H[r*m,r*c] += (r-1)*a
    return check(H,r*orderGL(d,Q))

def wreath(d,r):
    K = linear(2,d)[d]
    A = unit(r)
    for (m,c),num in K.items():
        for ell in range(1,r+1):
            B = unit(r)
            for b in range(1,r//ell+1):
                B[ell*b][ell*m,(ell*c)**b*factorial(b)] = 1
            A = add_colors(A,B,num)
    return check(A[r],orderGL(d,2)**r*factorial(r))

rest = linear(2,N,no_one=True)
summary = defaultdict(list)
for n in range(3,N+1):
    S = orderGL(n,2)
    G,H = vector_tables(n,rest)
    check(G,S)
    check(H,S//(2**n-1))
    lo = matching(G,H,S)
    # Independent actual class image: the fixed-vector set is empty
    # precisely when the polynomial X-1 has no elementary divisor.
    D = sum(k*(S//c) for (m,c),k in rest[n].items())
    exact = Fraction(D,S)
    assert exact >= lo
    summary["vector"].append((n,1,lo,exact))
    print("vector",n,"degree",2**n-1,"matching",lo,"exact",exact,
          "SURVIVOR RESOLVED" if lo<target<=exact else
          "VIOLATION" if exact<target else "excluded",flush=True)
    for r in map(int,primerange(2,n+1)):
        if n%r == 0:
            H = extension(n//r,r)
            summary["extension"].append((n,r,matching(G,H,S),None))
    for r in range(2,n//2+1):
        if n%r == 0:
            H = wreath(n//r,r)
            summary["wreath"].append((n,r,matching(G,H,S),None))

for name,rows in summary.items():
    print(name,"pairs",len(rows),"minimum matching (bound,n,r)",
          min((b,n,r) for n,r,b,e in rows),
          "excluded by matching",sum(b>=target for n,r,b,e in rows),
          "unresolved",[(n,r,str(b)) for n,r,b,e in rows if b<target and e is None])
```
