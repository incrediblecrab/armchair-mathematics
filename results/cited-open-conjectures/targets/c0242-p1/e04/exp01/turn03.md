```python
from collections import Counter
from functools import cache
from importlib.util import find_spec
from math import comb, factorial, gcd, prod
from time import monotonic
import sympy as s
from sympy.polys.euclidtools import dup_resultant

k, n, g = s.symbols("k n g")
one = s.Poly(1, k, n, domain=s.ZZ)
K, N = one*k, one*n
D = N-2*K
start = monotonic()

if find_spec("flint"):
    from flint import fmpz_poly
    def scalar_res(a, b):
        return int(fmpz_poly(a[::-1]).resultant(fmpz_poly(b[::-1])))
else:
    def scalar_res(a, b):
        return int(dup_resultant(list(map(s.ZZ,a)), list(map(s.ZZ,b)), s.ZZ))

@cache
def summand(w, l, u, i, e, side):
    f = (D-2*i)**e * (-1)**(i-l)
    for j in range(l,i):
        f *= N-K-j
    for j in range(i+1,u+1):
        f *= K+j
    return f*(i*(D-i) if side == 0 else (w-i)*(D-w-i))

def equations(A,e):
    w = A[-1]
    p = sum(summand(w,A[1],w,i,e,0) for i in A[1:])
    q = sum(summand(w,0,A[-2],i,e,1) for i in A[:-1])
    return p.primitive()[1], q.primitive()[1]

def rows(f):
    r = [[] for _ in range(f.degree(k)+1)]
    for (i,j),v in f.terms():
        a = r[-1-i]
        if not a:
            a.extend([0]*(j+1))
        a[-1-j] = int(v)
    assert len(r[0]) == 1
    return r

def val(a,t):
    v = 0
    for x in a:
        v = v*t+x
    return v

def divlinear(a,t):
    b = [a[0]]
    for x in a[1:-1]:
        b.append(x+t*b[-1])
    assert a[-1]+t*b[-1] == 0
    return b

def integer_roots(a,w,e):
    found = set()
    for t in range(-w-3,2*w+3):
        while len(a)>1 and val(a,t)==0:
            if t>2*w and t%2==e:
                found.add(t)
            a = divlinear(a,t)
    if len(a)==1:
        return found
    # All complex roots have modulus strictly less than B: beyond B the
    # lower terms divided by the leading term sum to less than sum 2^-i.
    b = max([0]+[(abs(c).bit_length()-abs(a[0]).bit_length()+i)//i
                  for i,c in enumerate(a[1:],1) if c])
    B = 1 << (b+1)
    for p in (31,43,59,73,101,127,163,211):
        ap = [c%p for c in a]
        if not any(ap):
            continue
        residues = [r for r in range(p) if val(ap,r)%p==0]
        if not residues:
            return found
        deriv = [(len(a)-1-i)*c%p for i,c in enumerate(ap[:-1])]
        ds = [val(deriv,r)%p for r in residues]
        if not all(ds):
            continue
        for r,d in zip(residues,ds):
            m, inv = p, pow(d,-1,p)
            while m<B:
                v = val(a,r)
                assert v%m==0
                r += m*((-(v//m)*inv)%p)
                m *= p
            if 2*w<r<B and r%2==e and val(a,r)==0:
                found.add(r)
        return found
    F = s.Poly.from_list(a, gens=n, domain=s.ZZ)
    return found | {int(z) for z in F.ground_roots()
                    if z.q==1 and z>2*w and int(z)%2==e}

def exact_projection(p,q,h,A):
    a,b = rows(p),rows(q)
    m,l = len(a)-1,len(b)-1
    bound = int(l*p.total_degree()+m*q.total_degree()-m*l)
    # At n=-s both original equations vanish at every k=-j with
    # A[1]+s <= j <= A[-2]. Distinct surviving k-roots give that much
    # nullity of the specialized Sylvester matrix, hence multiplicity in n.
    known = []
    for z in range(1,A[-2]-A[1]+1):
        js = range(A[1]+z,A[-2]+1)
        if h.total_degree():
            hz = h.eval(n,-z)
            count = sum(hz.eval(-j)!=0 for j in js)
        else:
            count = len(js)
        if count:
            known.append((z,count))
    d = bound-sum(c for z,c in known)
    assert d>=0
    def sample(t):
        R = scalar_res([val(x,t) for x in a],[val(x,t) for x in b])
        v,rem = divmod(R,prod((t+z)**c for z,c in known))
        assert not rem
        return v
    v = [sample(t) for t in range(d+1)]
    co = []
    for j in range(d+1):
        c,rem = divmod(v[0],factorial(j))
        assert not rem
        co.append(c)
        v = [y-x for x,y in zip(v,v[1:])]
    while co and co[-1]==0:
        co.pop()
    assert co
    f = [co[-1]]
    for j in reversed(range(len(co)-1)):
        f = [f[0]]+[y-j*x for x,y in zip(f,f[1:])]+[co[j]-j*f[-1]]
    assert val(f,d+1)==sample(d+1)
    content = gcd(*f)
    return [c//content for c in f], len(f)-1+bound-d

def search(A,e,C,unresolved,projections):
    w = A[-1]
    rev = tuple(w-i for i in reversed(A))
    Bs = [(A,False)] if A==rev else [(A,False),(rev,True)]
    P,Q = equations(A,e)
    h = P.gcd(Q)
    ts = set()
    if h.total_degree():
        for f,_ in h.factor_list()[1]:
            expr = f.as_expr()
            if f.degree(k)==0:
                ts |= integer_roots(list(map(int,s.Poly(expr,n).all_coeffs())),w,e)
                C["vertical factors"] += 1
                continue
            t = 2*k+2*w+1+g
            for B,right in Bs:
                shift = s.Poly(expr.subs({k:t-w-k if right else k,n:t},
                                         simultaneous=True),k,g)
                cs = shift.coeffs()
                if shift.TC() and (min(cs)>0 or max(cs)<0):
                    C["shared factors excluded by sign, oriented"] += 1
                else:
                    unresolved.append((B,e,str(shift.as_expr())))
    f,d = exact_projection(P.exquo(h),Q.exquo(h),h,A)
    ts |= integer_roots(f,w,e)
    C["resultants"] += 1
    C["oriented systems"] += len(Bs)
    C["max residual resultant degree"] = max(C["max residual resultant degree"],d)
    for t in sorted(ts):
        H = P.eval(n,t).gcd(Q.eval(n,t))
        C["projected n, oriented"] += len(Bs)
        projections.append((t,A,e,str(H.as_expr()) if H.degree()<=3 else H.degree()))
        roots = None if H.is_zero else [int(z) for z in H.ground_roots() if z.q==1]
        for B,right in Bs:
            hi = (t-1)//2-w
            bs = range(hi+1) if roots is None else [t-w-z if right else z for z in roots]
            for z in bs:
                if not 0<=z<=hi:
                    continue
                support = sorted({v for i in B for v in (z+i,t-z-i)})
                S = tuple(sum((-1)**(v-j)*comb(t-3,v-j) for v in support
                              if 0<=v-j<=t-3) for j in range(4))
                assert S==(0,0,0,0)
                label = "constant" if len(support)==t+1 else "COUNTEREXAMPLE"
                C[label] += 1
                print("CERTIFICATE",label,"n",t,"k",z,"A",B,"support",support,"S",S,flush=True)

for w,first in [(11,222),(12,1)]:
    C,unresolved,projections = Counter(),[],[]
    for mask in range(first,1<<(w-1)):
        if mask.bit_count()<2:
            continue
        A = (0,*(i for i in range(1,w) if mask>>(i-1)&1),w)
        if A>tuple(w-i for i in reversed(A)):
            continue
        if monotonic()-start>244:
            print("PARTIAL",w,"first",first,"next",mask,dict(C),
                  "projected",sorted(projections,reverse=True)[:12],
                  "unresolved",unresolved,flush=True)
            break
        for e in (0,1):
            search(A,e,C,unresolved,projections)
    else:
        previous = 768 if w==11 else 0
        assert previous+C["oriented systems"]==2*((1<<(w-1))-w)
        print("COMPLETE",w,"first mask this run",first,dict(C),
              "projected",sorted(projections,reverse=True)[:12],
              "unresolved",unresolved,"seconds",round(monotonic()-start,1),flush=True)
        continue
    break
```
