```python
from functools import cache
from math import comb
from collections import Counter
from time import monotonic

@cache
def gb(q,n,k):
    if not 0 <= k <= n:
        return 0
    k = min(k,n-k)
    if k == 0:
        return 1
    return gb(q,n,k-1)*(q**(n-k+1)-1)//(q**k-1)

def mul(p,h):
    v = [0]*(len(p)+len(h)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(h):
            v[i+j] += x*y
    return tuple(v)

def lin(degree,terms):
    v = [0]*(1+degree//2)
    for n,p in terms:
        for i,x in enumerate(p):
            v[i] += n*x
    return tuple(v)

@cache
def W(k):
    # Gamma coordinates of (-1)^k (1+x+...+x^k), center k/2.
    return tuple((-1)**(k+i)*comb(k-i,i) for i in range(k//2+1))

@cache
def J(q,a):
    if not a:
        return (1,)
    return lin(a,((-gb(q,a,i),JW(q,i,a-i)) for i in range(a)))

@cache
def JW(q,a,k):
    return mul(J(q,a),W(k))

@cache
def pgH(q,n):
    if not n:
        return (1,)
    return lin(n-1,((gb(q,n,i),JW(q,i,n-i-1)) for i in range(n)))

def family(q,m):
    Q = q**m
    @cache
    def span_count(d,a):
        if not d <= a <= m*d:
            return 0
        return gb(q,m*d,a)-sum(gb(Q,d,j)*span_count(j,a)
                                for j in range((a+m-1)//m,d))

    @cache
    def ordinary(c,a,ell):
        # q-spaces in K^c of dimension a and K-span dimension d > a-ell.
        if a < ell:
            return gb(q,m*c,a)
        return sum(gb(Q,c,d)*span_count(d,a)
                   for d in range(max(a-ell+1,(a+m-1)//m),min(a,c)+1))

    @cache
    def eliminated(c,ell,shift):
        s = c+ell
        return lin(s-shift,((ordinary(c,a,ell), JW(q,a,s-a-shift))
                            for a in range(min(m*c+1,s))))

    def solve(b,ell):
        # In WH=Z(-x), first solve the upper ideal of K-flats with
        # (m-1)c >= ell. Its top-column entries are pgH(Q,b-c).
        # The complementary lower ideal has ordinary PG lower intervals,
        # so the bottom row of its inverse W-block is J(q,a).
        # In the top term, (-x)^(r-a)-W_(r-a) = W_(r-a-1).
        r = b+ell
        start = (ell+m-2)//(m-1)
        terms = [(1,eliminated(b,ell,1))]
        for c in range(start,b):
            terms.append((-gb(Q,b,c),mul(eliminated(c,ell,0),pgH(Q,b-c))))
        return lin(r-1,terms)

    return solve

def full_column(q,m,b,ell):
    Q = q**m
    rank = {(a,c): min(a,c+ell) for c in range(b+1) for a in range(c,m*c+1)
            if a-c < ell or a == m*c}
    top = (m*b,b)
    r = rank[top]
    h = {}
    for F in sorted(rank,key=rank.get,reverse=True):
        if F == top:
            continue
        a,c = F
        s = rank[F]
        terms = [(1,W(r-s-1))]
        for (u,d),p in h.items():
            k = rank[u,d]-s
            if k <= 0 or d<c or u-a<d-c:
                continue
            n = gb(Q,b-c,d-c)*sum(
                gb(Q,d-c,j-c)*(-1)**(d-j)*Q**comb(d-j,2)*gb(q,m*j-a,u-a)
                for j in range(c,d+1))
            if n:
                terms.append((-n,mul(W(k),p)))
        h[F] = lin(r-s-1,terms)
    return h[0,0]

def variations(signs):
    signs = [z for z in signs if z]
    return sum((a>0)!=(b>0) for a,b in zip(signs,signs[1:]))

def sturm(g):
    g = list(g)
    while g and not g[-1]:
        g.pop()
    assert g and g[0] > 0
    d = len(g)-1
    if not d:
        return (0,0,0)
    # Positive dyadic change of variable for conditioning.
    s = (g[0].bit_length()-abs(g[-1]).bit_length())//d
    u = [x << (s*i-min(0,s*d)) for i,x in enumerate(g)]
    v = [i*u[i] for i in range(1,len(u))]

    # Integer balls enclose the genuine signed pseudo-remainder sequence,
    # up to positive scalings. A completed chain ending in a certified
    # nonzero constant proves square-freeness as well as both variations.
    for prec in (192,384,768,1536):
        def norm(p,e):
            shift = max(max(map(abs,p)),e,1).bit_length()-prec
            if shift > 0:
                return [z>>shift for z in p], ((e+(1<<shift)-1)>>shift)+1
            return [z<<(-shift) for z in p], e<<(-shift)
        A,ea = norm(u,0)
        B,eb = norm(v,0)
        if abs(A[-1])<=ea or abs(A[0])<=ea:
            continue
        left = [(-1)**d*A[-1]]
        right = [A[0]]
        while abs(B[-1])>eb and abs(B[0])>eb:
            n = len(B)-1
            left.append((-1)**n*B[-1])
            right.append(B[0])
            if not n:
                return 0,variations(left),variations(right)
            sg = 1 if B[-1]>0 else -1
            c = abs(B[-1])
            mb = max(map(abs,B))
            while len(A)>=len(B):
                k,z = len(A)-len(B),A[-1]*sg
                # Outward error bound for |lc(B)| A - sg(B) lc(A) y^k B.
                er = (c+mb)*ea + (abs(z)+max(map(abs,A)))*eb + 2*ea*eb
                p = [c*x for x in A[:-1]]
                for i,y in enumerate(B[:-1]):
                    p[k+i] -= z*y
                A,ea = norm(p,er)
            A,B,ea,eb = B,[-x for x in A],eb,ea
    # Handles repeated roots, vanishing intermediate signs, or unresolved balls.
    from sympy import Poly, symbols, QQ
    t = symbols("t")
    p = Poly.from_list(g[::-1],t,domain=QQ)
    sf = p.sqf_part()
    chain = sf.sturm()
    return (d-sf.degree(),
            variations([(-1)**f.degree()*f.LC() for f in chain]),
            variations([f.eval(0) for f in chain]))

for q,m,b,ell in ((2,2,3,2),(2,2,3,1),(2,4,4,3),(3,3,4,4),(5,8,4,8)):
    g = family(q,m)(b,ell)
    assert g == full_column(q,m,b,ell)
    if (q,m,b,ell)==(2,2,3,2):
        assert g == (31744,105120,21484)
    print("full-column check",(q,m,b,ell),"G",g,"Sturm",sturm(g),flush=True)

# Exercise the exact repeated-root path and also a genuine nonreal pair.
assert sturm((1,2,1)) == (1,1,0)
assert sturm((1,0,1))[1]-sturm((1,0,1))[2] == 0

def sweep():
    start = monotonic()
    totals,summary,ranks,at_switch = Counter(),Counter(),Counter(),Counter()
    for q in (2,3,5):
        for m in range(2,9):
            solve = family(q,m)
            ncase = 0
            for b in range(3,30):
                def distance(ell):
                    return min(abs(ell-(m-1)*c) for c in range(1,b))
                for ell in sorted(range(1,min((m-1)*b,31-b)),key=distance):
                    g = solve(b,ell)
                    gd,vm,vz = sturm(g)
                    deg = max(i for i,x in enumerate(g) if x)
                    if vm-vz != deg-gd:
                        print("DEFICIT",(q,m,b,ell),"G",g,
                              "(gcd degree,V(-inf),V(0))",(gd,vm,vz),flush=True)
                        return
                    summary[gd,vm-deg,vz,deg-(b+ell-1)//2] += 1
                    at_switch[min(distance(ell),2)] += 1
                    ranks[b+ell] += 1
                    ncase += 1
            totals[q,m] = ncase
            print("finished",q,m,ncase,"cumulative",sum(totals.values()),
                  "seconds",round(monotonic()-start,1),flush=True)
    print("ALL",sum(totals.values()),"Sturm (gcd deg,Vminus-deg,V0,deg-floor)",dict(summary))
    print("distance to nearest proper switch (2 means >=2)",dict(at_switch))
    print("tuples at each rank",sorted(ranks.items()))
sweep()
```
