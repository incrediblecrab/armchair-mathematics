```python
from pathlib import Path
from tempfile import mkdtemp

work = Path(mkdtemp(prefix="schett_pencils_"))
module = work / "experiment.py"
source = r'''
from collections import Counter
from functools import cache
from math import gcd
import sympy as S
from sympy.polys.euclidtools import dup_discriminant
from sympy.polys.domains import ZZ

s,w,t = S.symbols("s w t")
unit = ((1,0,0),(0,1,0),(0,0,1))

@cache
def block(a,b,c,r):
    # [u^r] X^a Y^b Z^c. Peel off one factor using X=x+uYZ, cyclically.
    e = (a,b,c)
    if not r:
        return {e:1}
    if not any(e):
        return {}
    j = next(i for i in range(3) if e[i])
    f = tuple(e[i]-(i==j) for i in range(3))
    g = tuple(f[i]+(i!=j) for i in range(3))
    ans = dict(block(*g,r-1))
    for k,v in block(*f,r).items():
        h = tuple(k[i]+(i==j) for i in range(3))
        ans[h] = ans.get(h,0)+v
    return ans

@cache
def F(alpha):
    if not alpha:
        return {(1,0,0):1}
    ans = Counter()
    for e,v in F(alpha[:-1]).items():
        for k,b in block(*e,alpha[-1]).items():
            ans[k] += v*b
    return dict(ans)

def H(alpha):
    N = sum(alpha)
    offsets = ((N+1)%2,N%2,N%2)
    ans = {}
    for e,v in F(alpha).items():
        assert all((k-o)%2==0 and k>=o for k,o in zip(e,offsets))
        k = tuple((a-o)//2 for a,o in zip(e,offsets))
        assert sum(k)==N//2
        ans[k] = v
    assert all(ans.get((i,k,j))==v for (i,j,k),v in ans.items())
    return ans

def comps(N):
    if not N:
        yield ()
    for r in range(1,N+1):
        for p in comps(N-r):
            yield p+(r,)

@cache
def line_basis(a,b,c,u):
    if a+b+c==0:
        return (1,)
    if a: k,L = u,line_basis(a-1,b,c,u)
    elif b: k,L = 1,line_basis(a,b-1,c,u)
    else: k,L = -1,line_basis(a,b,c-1,u)
    return tuple(i+k*j for i,j in zip((0,)+L,L+(0,)))

def line(A,u):
    n = sum(next(iter(A)))
    ans = [0]*(n+1)
    for (a,b,c),v in A.items():
        for j,k in enumerate(line_basis(a,b,c,u)):
            ans[j] += v*k
    return ans[::-1]

def disc_at(A,u):
    return int(dup_discriminant([ZZ(k) for k in line(A,u)],ZZ))

def discriminant(A):
    # disc_s h is even in w, of degree <= n(n-1); interpolate in v=w^2.
    n = sum(next(iter(A)))
    m = n*(n-1)//2
    xs = [i*i for i in range(m+1)]
    f = [disc_at(A,i) for i in range(m+1)]
    ds = []
    for k in range(m+1):
        ds.append(f[0])
        if k<m:
            f2 = []
            for j in range(len(f)-1):
                q,r = divmod(f[j+1]-f[j],xs[j+k+1]-xs[j])
                assert r==0
                f2.append(q)
            f = f2
    p = [ds[-1]]
    for j in range(m-1,-1,-1):
        p = [a-xs[j]*b for a,b in zip([0]+p,p+[0])]
        p[0] += ds[j]
    assert sum(c*(m+1)**(2*j) for j,c in enumerate(p))==disc_at(A,m+1)
    return p

def exceptional(A,p):
    if any(p):
        return S.Poly.from_dict({(2*i,):v for i,v in enumerate(p) if v},w,domain=ZZ)
    # A generically multiple pencil: separate its distinct factors over Q(w).
    expr = sum(v*(s+w)**a*(s+1)**b*(s-1)**c for (a,b,c),v in A.items())
    h = S.Poly(expr,s,domain=S.QQ.frac_field(w))
    g = h.sqf_part().monic()
    dnum,dden = S.cancel(g.discriminant()).as_numer_denom()
    den = S.prod(S.cancel(v).as_numer_denom()[1] for v in g.all_coeffs())
    return S.Poly(dnum*dden*den,w).clear_denoms(convert=True)[1]

def chambers(D):
    # Positive-root Descartes shortcut, otherwise exact isolating intervals.
    coeff = [v for v in D.all_coeffs() if v]
    if all(v*coeff[0]>0 for v in coeff):
        return [S.Integer(1)],0
    d = D.sqf_part()
    eps = S.Rational(1,4)
    while True:
        rr = [iv for iv,m in d.intervals(inf=0,eps=eps) if iv!=(0,0)]
        if (not rr or rr[0][0]>0) and all(a[1]<b[0] for a,b in zip(rr,rr[1:])):
            break
        eps /= 4
    if not rr:
        return [S.Integer(1)],0
    pts = [rr[0][0]/2]+[(a[1]+b[0])/2 for a,b in zip(rr,rr[1:])]+[rr[-1][1]+1]
    return pts,len(rr)

def sturm(P):
    g = P.sqf_part()
    if g.degree()==0:
        return 0,(0,0)
    seq = g.sturm()
    signs = [1 if f.LC()>0 else -1 for f in seq]
    def var(a): return sum(x!=y for x,y in zip(a,a[1:]))
    return g.degree(),(var([k*(-1)**f.degree() for k,f in zip(signs,seq)]),var(signs))

def rowcheck(alpha):
    A = H(alpha)
    result = []
    for i in sorted({k[0] for k in A}):
        P = S.Poly.from_dict({(b,):v for (a,b,c),v in A.items() if a==i},t,domain=ZZ)
        d,V = sturm(P)
        result.append((i,P,d,V))
    return result

def extensions(alpha,L=5):
    hist = Counter()
    for k in range(L+1):
        for suffix in comps(k):
            beta = alpha+suffix
            for i,P,d,V in rowcheck(beta):
                hist[P.degree(),d,V[0]-V[1]] += 1
                if not suffix or V[0]-V[1]<d:
                    print("ROW",beta,i,P.as_expr(),d,V,flush=True)
                if V[0]-V[1]<d:
                    print("ROW COUNTEREXAMPLE",flush=True)
                    return
    print("ROWS including all ordered suffixes of total <= ",L,
          " (degree,squarefree degree,real roots):",sorted(hist.items()),flush=True)

def search(lo=1,hi=12):
    for N in range(lo,hi+1):
        stat = Counter()
        known = {}
        for alpha in comps(N):
            stat["compositions"] += 1
            if alpha[-1]==1 and N>1:
                # The two singleton operators, restricted to the test line, are
                # h+2(s+w)h' and 2s h+2(s+1)(s-1)h'. They preserve hyperbolicity.
                stat["singleton"] += 1
                continue
            A = H(alpha)
            key = tuple(sorted(A.items()))
            if key in known:
                stat["identical"] += 1
                continue
            known[key] = alpha
            stat["direct"] += 1
            n = N//2
            if n==0:
                continue
            p = discriminant(A)
            D = exceptional(A,p)
            assert not D.is_zero
            pts,k = chambers(D)
            stat["positive_critical"] += k
            stat["critical_at_zero"] += int(D.eval(0)==0)
            stat["generic_multiple"] += int(not any(p))
            stat["chambers"] += len(pts)
            for u in pts:
                P = S.Poly.from_list(line(A,u),s,domain=S.QQ)
                d,V = sturm(P)
                if V[0]-V[1]!=d:
                    print("PENCIL FAILURE",alpha,"w =",u,"h =",P.as_expr(),
                          "squarefree degree =",d,"Sturm variations =",V,flush=True)
                    extensions(alpha)
                    return False
                stat["distinct_real_roots_counted"] += d
            if alpha==(2,3,2,5):
                prim = D.primitive()[1]
                print("EXAMPLE",alpha,"H(1,1,1)",sum(A.values()),
                      "primitive disc coefficients (descending, even powers only)",
                      prim.all_coeffs()[::2],"chamber samples",pts,
                      "h_1",line(A,1),"Sturm",sturm(S.Poly.from_list(line(A,1),s)),flush=True)
        print("N",N,dict(stat),flush=True)
    return True
'''
with module.open("x") as f:
    f.write(source)
print("MODULE",module,flush=True)
exec(compile(source,str(module),"exec"))
search()
```
