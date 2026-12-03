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

if find_spec("flint"):
    from flint import fmpz_poly
    def scalar_res(a,b):
        return int(fmpz_poly(a[::-1]).resultant(fmpz_poly(b[::-1])))
else:
    def scalar_res(a,b):
        return int(dup_resultant(list(map(s.ZZ,a)),list(map(s.ZZ,b)),s.ZZ))

@cache
def summand(w,l,u,i,e,side):
    f = (-1)**(i-l)*(D-2*i)**e
    for j in range(l,i):
        f *= N-K-j
    for j in range(i+1,u+1):
        f *= K+j
    return f*(i*(D-i) if side==0 else (w-i)*(D-w-i))

def rows(f):
    r = [[] for _ in range(f.degree(k)+1)]
    for (i,j),c in f.terms():
        if not r[-1-i]:
            r[-1-i] = [0]*(j+1)
        r[-1-i][-1-j] = int(c)
    assert len(r[0])==1
    return r

def val(cs,t):
    v = 0
    for c in cs:
        v = v*t+c
    return v

def roots(cs,w,e):
    found = set()
    for t in range(-w-3,2*w+3):
        while len(cs)>1 and val(cs,t)==0:
            b = [cs[0]]
            for c in cs[1:-1]:
                b.append(c+t*b[-1])
            assert cs[-1]+t*b[-1]==0
            cs = b
            if t>2*w and t%2==e:
                found.add(t)
    if len(cs)==1:
        return found
    # Fujiwara-type bound: at |n|>=B the absolute lower terms, divided
    # by the leading term, sum to strictly less than sum_{i>=1} 2^-i.
    b = max([0]+[(abs(c).bit_length()-abs(cs[0]).bit_length()+i)//i
                  for i,c in enumerate(cs[1:],1) if c])
    B = 1<<(b+1)
    for p in (31,43,59,73,101,127,163,211):
        cp = [c%p for c in cs]
        if not any(cp):
            continue
        rs = [r for r in range(p) if val(cp,r)%p==0]
        if not rs:
            return found
        deriv = [(len(cp)-1-i)*c%p for i,c in enumerate(cp[:-1])]
        ds = [val(deriv,r)%p for r in rs]
        if not all(ds):
            continue
        for r,d in zip(rs,ds):
            mod,inv = p,pow(d,-1,p)
            while mod<B:
                q,rem = divmod(val(cs,r),mod)
                assert rem==0
                r += mod*((-q*inv)%p)
                mod *= p
            if 2*w<r<B and r%2==e and val(cs,r)==0:
                found.add(r)
        return found
    F = s.Poly.from_list(cs,gens=n,domain=s.ZZ)
    return found | {int(z) for z in F.ground_roots()
                    if z.q==1 and z>2*w and int(z)%2==e}

def project(p,q,h,A):
    a,b = rows(p),rows(q)
    m,l = len(a)-1,len(b)-1
    bound = int(l*p.total_degree()+m*q.total_degree()-m*l)
    known = []
    for z in range(1,A[-2]-A[1]+1):
        js = range(A[1]+z,A[-2]+1)
        if h.total_degree():
            hz = h.eval(n,-z)
            c = sum(hz.eval(-j)!=0 for j in js)
        else:
            c = len(js)
        if c:
            known.append((z,c))
    d = bound-sum(c for z,c in known)
    assert d>=0
    def sample(t):
        R = scalar_res([val(x,t) for x in a],[val(x,t) for x in b])
        v,r = divmod(R,prod((t+z)**c for z,c in known))
        assert not r
        return v
    v = [sample(t) for t in range(d+1)]
    co = []
    for j in range(d+1):
        z,r = divmod(v[0],factorial(j))
        assert not r
        co.append(z)
        v = [y-x for x,y in zip(v,v[1:])]
    while co and co[-1]==0:
        co.pop()
    assert co
    f = [co[-1]]
    for j in reversed(range(len(co)-1)):
        f = [f[0]]+[y-j*x for x,y in zip(f,f[1:])]+[co[j]-j*f[-1]]
    assert val(f,d+1)==sample(d+1)
    content = gcd(*f)
    return [c//content for c in f],len(f)-1+bound-d

def suffix_changes(A):
    total,last,count = 0,0,0
    for i in reversed(A):
        total += (-1)**i
        if total:
            sg = 1 if total>0 else -1
            count += int(last!=0 and last!=sg)
            last = sg
    return count

def search(A,e,C,unresolved,proj):
    w = A[-1]
    rev = tuple(w-i for i in reversed(A))
    oriented = [(A,False)] if rev==A else [(A,False),(rev,True)]
    C["oriented systems"] += len(oriented)
    if e==0:
        # Turn 6: T_t strictly decreases. One or zero sign changes in
        # the nonzero suffix sums preclude simultaneous moments 0 and 2.
        keep = [(B,r) for B,r in oriented if suffix_changes(B)>1]
        C["even systems excluded by slope"] += len(oriented)-len(keep)
        oriented = keep
    if not oriented:
        return
    P = sum(summand(w,A[1],w,i,e,0) for i in A[1:]).primitive()[1]
    Q = sum(summand(w,0,A[-2],i,e,1) for i in A[:-1]).primitive()[1]
    h = P.gcd(Q)
    ts = set()
    if h.total_degree():
        for f,_ in h.factor_list()[1]:
            expr = f.as_expr()
            if f.degree(k)==0:
                ts |= roots(list(map(int,s.Poly(expr,n).all_coeffs())),w,e)
                C["vertical factors"] += 1
                continue
            t = 2*k+2*w+1+g
            for B,right in oriented:
                u = s.Poly(expr.subs({k:t-w-k if right else k,n:t},
                                     simultaneous=True),k,g)
                cs = u.coeffs()
                if u.TC() and (min(cs)>0 or max(cs)<0):
                    C["oriented shared factors excluded by sign"] += 1
                else:
                    unresolved.append((B,e,str(u.as_expr())))
    f,d = project(P.exquo(h),Q.exquo(h),h,A)
    ts |= roots(f,w,e)
    C["exact resultants"] += 1
    C["max resultant degree"] = max(C["max resultant degree"],d)
    for t in sorted(ts):
        H = P.eval(n,t).gcd(Q.eval(n,t))
        ks = None if H.is_zero else [int(z) for z in H.ground_roots() if z.q==1]
        C["projected n, oriented"] += len(oriented)
        for B,right in oriented:
            hi = (t-1)//2-w
            bs = range(hi+1) if ks is None else [t-w-z if right else z for z in ks]
            proj.append((t,B,e,tuple(bs) if len(bs)<10 else "vertical"))
            for z in bs:
                if not 0<=z<=hi:
                    continue
                support = sorted({v for i in B for v in (z+i,t-z-i)})
                S = tuple(sum((-1)**(v-j)*comb(t-3,v-j) for v in support
                              if 0<=v-j<=t-3) for j in range(4))
                assert S==(0,0,0,0)
                label = "constant" if len(support)==t+1 else "COUNTEREXAMPLE"
                C[label] += 1
                print("CERTIFICATE",label,"n",t,"k",z,"A",B,
                      "support",support,"S",S,flush=True)

start = monotonic()
for w in range(13,16):
    C,unresolved,proj = Counter(),[],[]
    for mask in range(1,1<<(w-1)):
        if mask.bit_count()<2:
            continue
        A = (0,*(i for i in range(1,w) if mask>>(i-1)&1),w)
        if A>tuple(w-i for i in reversed(A)):
            continue
        if monotonic()-start>240:
            print("PARTIAL width",w,"next representative mask",mask,dict(C),
                  "largest projections (n,A,e,k)",sorted(proj,reverse=True)[:8],
                  "unresolved",unresolved,flush=True)
            break
        for e in (0,1):
            search(A,e,C,unresolved,proj)
    else:
        assert C["oriented systems"]==2*((1<<(w-1))-w)
        print("COMPLETE dense width",w,dict(C),"largest projections (n,A,e,k)",
              sorted(proj,reverse=True)[:8],"unresolved",unresolved,
              "seconds",round(monotonic()-start,1),flush=True)
        continue
    break
```
