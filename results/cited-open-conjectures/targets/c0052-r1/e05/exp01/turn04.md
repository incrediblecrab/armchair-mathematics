```python
from collections import Counter
from functools import cache
from math import comb, gcd, lcm
from time import monotonic
import sympy as S
from sympy.polys.domains import ZZ
from sympy.polys.euclidtools import dup_discriminant

s, w, t = S.symbols("s w t")

@cache
def cycle(n, j):
    if not 0 <= 2*j <= n:
        return 0
    return comb(n-j, j) + (comb(n-j-1, j-1) if j else 0)

def path(n, j):
    return comb(n-j, j) if 0 <= 2*j <= n else 0

@cache
def kernel(e, r):
    # Multivariate Lagrange inversion for X_i=1+u_i X_j X_k.
    # k_i splits of type i leave e_i+r-2k_i terminals of that type.
    ns = tuple(v+r for v in e)
    out = {}
    for i in range(min(r, ns[0]//2)+1):
        for j in range(max(0, r-i-ns[2]//2), min(r-i, ns[1]//2)+1):
            ks = (i, j, r-i-j)
            C = [cycle(n,k) for n,k in zip(ns,ks)]
            # k_i C(n_i,k_i)/n_i = binom(n_i-k_i-1,k_i-1).
            z = sum(e[h]*comb(ns[h]-ks[h]-1,ks[h]-1)*C[(h+1)%3]*C[(h+2)%3]
                    for h in range(3) if ks[h] and e[h])
            q, rem = divmod(z,r)
            assert rem == 0
            if q:
                out[tuple(n-2*k for n,k in zip(ns,ks))] = q
    v = sum(e)
    assert sum(out.values())*(v+r) == v*comb(v+2*r-1,r)
    return out

@cache
def F(alpha):
    if not alpha:
        return {(1,0,0):1}
    out = Counter()
    for e,v in F(alpha[:-1]).items():
        for k,b in kernel(e,alpha[-1]).items():
            out[k] += v*b
    return dict(out)

def H(alpha):
    N = sum(alpha)
    out = {}
    for (a,b,c),v in F(alpha).items():
        assert (a%2,b%2,c%2) == ((N+1)%2,N%2,N%2)
        out[a//2,b//2,c//2] = v
    assert all(out.get((a,c,b))==v and a+b+c==N//2 for (a,b,c),v in out.items())
    return out

@cache
def peel(e,r):
    if not r:
        return {e:1}
    if not any(e):
        return {}
    j = next(i for i,v in enumerate(e) if v)
    f = tuple(v-(i==j) for i,v in enumerate(e))
    g = tuple(v+(i!=j) for i,v in enumerate(f))
    out = Counter(peel(g,r-1))
    for k,v in peel(f,r).items():
        out[tuple(z+(i==j) for i,z in enumerate(k))] += v
    return dict(out)

ncheck = 0
for v in range(1,8):
    for a in range(v+1):
        for b in range(v-a+1):
            e = (a,b,v-a-b)
            for r in range(1,7):
                assert kernel(e,r) == peel(e,r)
                ncheck += 1
print("Lagrange kernels checked against forest substitution:",ncheck,flush=True)

@cache
def forests(n):
    if n==0:
        return ((),)
    return tuple((kids,)+rest for k in range(1,n+1)
                 for kids in forests(k-1) for rest in forests(n-k))

def direct(tree):
    cnt = [0,0,0]
    def visit(children,parity):
        cnt[2 if len(children)%2 else parity] += 1
        for child in children:
            visit(child,1-parity)
    visit(tree,0)
    return tuple(v//2 for v in cnt)

for r in range(1,81):
    # r H_(r) = [u^(r-1)] L_(r-1)(X,u) C_r(Y,u) C_r(Z,u).
    # L,C are the reversed matching polynomials of the path and cycle.
    a,b = (r-1)//2, r//2
    formula = {}
    for i in range(a+1):
        for j in range(b+1):
            k = r-1-i-j
            if 0 <= k <= b:
                q,rem = divmod(path(r-1,i)*cycle(r,j)*cycle(r,k),r)
                assert rem == 0
                formula[a-i,b-j,b-k] = q
    assert formula == H((r,))
    if r<=10:
        assert formula == Counter(map(direct,forests(r)))
print("Path/cycle coefficient formula: r=1..80; literal plane trees checked r=1..10",
      "tree count",sum(len(forests(r)) for r in range(1,11)),flush=True)

@cache
def pattern(a,b,c):
    out = []
    for j in range(0,b+c+1,2):
        v = sum((-1)**l*comb(c,l)*comb(b,j-l)
                for l in range(max(0,j-b),min(c,j)+1))
        if v:
            out.extend((i+j,i,comb(a,i)*v) for i in range(a+1))
    return out

def pencil(A):
    n = sum(next(iter(A)))
    m = [[0]*(k+1) for k in range(n+1)]
    for e,v in A.items():
        for k,i,q in pattern(*e):
            m[k][i] += q*v
    return [[(i,v) for i,v in enumerate(row) if v] for row in m]

def at(m,u):
    pw = [1]
    for j in range(len(m)-1):
        pw.append(pw[-1]*u)
    return [sum(c*pw[i] for i,c in row) for row in m]

def discriminant(m):
    n = len(m)-1
    d = n*(n-1)//2
    x = [i*i for i in range(d+1)]
    def val(i):
        return int(dup_discriminant([ZZ(a) for a in at(m,i)],ZZ))
    z = [val(i) for i in range(d+1)]
    ds = []
    for k in range(d+1):
        ds.append(z[0])
        nxt = []
        for j in range(len(z)-1):
            q,rem = divmod(z[j+1]-z[j],x[j+k+1]-x[j])
            assert not rem
            nxt.append(q)
        z = nxt
    p = [ds[-1]]
    for j in range(d-1,-1,-1):
        p = [a-x[j]*b for a,b in zip([0]+p,p+[0])]
        p[0] += ds[j]
    assert sum(q*(d+1)**(2*i) for i,q in enumerate(p)) == val(d+1)
    while len(p)>1 and not p[-1]:
        p.pop()
    g = gcd(*p)
    return [q//g for q in p] if g else p

def bernstein_positive(p):
    # v=w^2=x/(1-x). Certify the discriminant on the compactified axis.
    d = len(p)-1
    den = [comb(d,j) for j in range(d+1)]
    L = lcm(*den)
    stack = [([q*(L//b) for q,b in zip(p,den)],0)]
    leaves = 0
    maxdepth = 0
    while stack:
        b,k = stack.pop()
        if b[0]<=0 or b[-1]<=0 or k>12:
            return None
        if min(b)>=0:
            leaves += 1
            maxdepth = max(maxdepth,k)
            continue
        left,right = [],[]
        for j in range(d+1):
            left.append(b[0] << (d-j))
            right.append(b[-1] << (d-j))
            b = [v+z for v,z in zip(b,b[1:])]
        for z in (left,right[::-1]):
            g = gcd(*z)
            stack.append(([v//g for v in z],k+1))
    return leaves,maxdepth

def sturm(P):
    f = P.clear_denoms(convert=True)[1].sqf_part()
    degree = f.degree()
    g = f.diff()
    neg,pos = [],[]
    while not f.is_zero:
        lc = f.LC()
        neg.append(bool((lc*(-1)**f.degree())>0))
        pos.append(bool(lc>0))
        if g.is_zero:
            break
        h = f.prem(g)
        if not h.is_zero:
            if g.LC()>0 or (f.degree()-g.degree()+1)%2==0:
                h = -h
            h = h.primitive()[1]
        f,g = g,h
    def var(a): return sum(x!=y for x,y in zip(a,a[1:]))
    return int(degree),(var(neg),var(pos))

def test(alpha):
    m = pencil(H(alpha))
    p = discriminant(m)
    mesh = bernstein_positive(p)
    pts = [1]
    ncrit = 0
    if mesh is None:
        if any(p):
            D = S.Poly.from_dict({(2*i,):v for i,v in enumerate(p) if v},w)
        else:
            h = S.Poly.from_list(at(m,w),s,domain=S.QQ.frac_field(w))
            g = h.sqf_part().monic()
            dn,dd = S.cancel(g.discriminant()).as_numer_denom()
            den = S.prod(S.cancel(v).as_numer_denom()[1] for v in g.all_coeffs())
            D = S.Poly(dn*dd*den,w)
        D = D.sqf_part()
        eps = S.Rational(1,4)
        while True:
            rr = [iv for iv,_ in D.intervals(inf=0,eps=eps) if iv!=(0,0)]
            if (not rr or rr[0][0]>0) and all(a[1]<b[0] for a,b in zip(rr,rr[1:])):
                break
            eps /= 4
        if rr:
            pts = [rr[0][0]/2]+[(a[1]+b[0])/2 for a,b in zip(rr,rr[1:])]+[rr[-1][1]+1]
        ncrit = len(rr)
    total = 0
    for u in pts:
        P = S.Poly.from_list(at(m,u),s,domain=S.QQ)
        d,V = sturm(P)
        total += V[0]-V[1]
        if V[0]-V[1]<d:
            print("FAILED PENCIL",alpha,"w",u,"h",P.as_expr(),"sqfree degree",d,"Sturm",V,flush=True)
            return False,None
    return True,(total,ncrit,int(p[0]==0),mesh)

def comps(N):
    if not N:
        yield ()
    for r in range(1,N+1):
        for a in comps(N-r):
            yield a+(r,)

def follow(alpha):
    stats = Counter()
    for k in range(6):
        for suffix in comps(k):
            beta = alpha+suffix
            A = H(beta)
            for i in sorted({a for a,b,c in A}):
                P = S.Poly.from_dict({(b,):v for (a,b,c),v in A.items() if a==i},t)
                d,V = sturm(P)
                stats[P.degree(),d,V[0]-V[1]] += 1
                if not suffix or V[0]-V[1]<d:
                    print("ROW",beta,i,P.as_expr(),d,V,flush=True)
                if V[0]-V[1]<d:
                    return
    print("EXTENSION ROWS",sorted(stats.items()),flush=True)

def irregular(N):
    a = []
    while N>=7:
        r = 2 if len(a).bit_count()%2==0 else 5
        a.append(r)
        N -= r
    return tuple(a)+(N,)

def run():
    start = monotonic()
    for N in (18,20,24,28,32,36,40,44,48,52):
        shapes = [(N,), (N//2,N-N//2), (N-10,3,1,4,2), irregular(N),
                  (1,)*(N//2)+(N-N//2,)]
        results = []
        for a in shapes:
            if monotonic()-start>200:
                print("TIME BOUND",N,"completed at this N",results,flush=True)
                return
            ok,z = test(a)
            if not ok:
                follow(a)
                return
            results.append(z)
        print("N",N,"(Sturm roots, positive critical, critical at 0, (Bernstein leaves,depth))",
              results,"elapsed",round(monotonic()-start,1),flush=True)
run()
```
