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
    def res(a,b):
        return int(fmpz_poly(a[::-1]).resultant(fmpz_poly(b[::-1])))
else:
    def res(a,b):
        return int(dup_resultant(list(map(s.ZZ,a)),list(map(s.ZZ,b)),s.ZZ))

@cache
def term(w,l,u,i,e,side):
    f = (-1)**(i-l)*(D-2*i)**e
    for j in range(l,i):
        f *= N-K-j
    for j in range(i+1,u+1):
        f *= K+j
    return f*(i*(D-i) if side==0 else (w-i)*(D-w-i))

def eq(A,e):
    w = A[-1]
    return (sum(term(w,A[1],w,i,e,0) for i in A[1:]).primitive()[1],
            sum(term(w,0,A[-2],i,e,1) for i in A[:-1]).primitive()[1])

def rows(p):
    a = [[] for _ in range(p.degree(k)+1)]
    for (i,j),c in p.terms():
        if not a[-1-i]:
            a[-1-i] = [0]*(j+1)
        a[-1-i][-1-j] = int(c)
    assert len(a[0])==1
    return a

def ev(a,t):
    v = 0
    for c in a:
        v = v*t+c
    return v

def projection(p,q,h,A):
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
        R = res([ev(v,t) for v in a],[ev(v,t) for v in b])
        v,r = divmod(R,prod((t+z)**c for z,c in known))
        assert not r
        return v
    v = [sample(t) for t in range(d+1)]
    co = []
    for j in range(d+1):
        a0,r = divmod(v[0],factorial(j))
        assert not r
        co.append(a0)
        v = [y-x for x,y in zip(v,v[1:])]
    while co and co[-1]==0:
        co.pop()
    assert co
    f = [co[-1]]
    for j in reversed(range(len(co)-1)):
        f = [f[0]]+[y-j*x for x,y in zip(f,f[1:])]+[co[j]-j*f[-1]]
    assert ev(f,d+1)==sample(d+1)
    c = gcd(*f)
    return [v//c for v in f], len(f)-1+bound-d

def roots(f,w,e):
    out = set()
    for t in range(-w-3,2*w+3):
        while len(f)>1 and ev(f,t)==0:
            b = [f[0]]
            for c in f[1:-1]:
                b.append(c+t*b[-1])
            assert f[-1]+t*b[-1]==0
            f = b
            if t>2*w and t%2==e:
                out.add(t)
    if len(f)==1:
        return out
    m = max([0]+[(abs(c).bit_length()-abs(f[0]).bit_length()+i)//i
                 for i,c in enumerate(f[1:],1) if c])
    B = 1<<(m+1)
    for p in (31,43,59,73,101,127,163,211):
        fp = [c%p for c in f]
        if not any(fp):
            continue
        rs = [r for r in range(p) if ev(fp,r)%p==0]
        if not rs:
            return out
        der = [(len(fp)-1-i)*c%p for i,c in enumerate(fp[:-1])]
        ds = [ev(der,r)%p for r in rs]
        if not all(ds):
            continue
        for r,v in zip(rs,ds):
            mod,inv = p,pow(v,-1,p)
            while mod<B:
                q,rem = divmod(ev(f,r),mod)
                assert not rem
                r += mod*((-q*inv)%p)
                mod *= p
            if 2*w<r<B and r%2==e and ev(f,r)==0:
                out.add(r)
        return out
    poly = s.Poly.from_list(f,gens=n,domain=s.ZZ)
    return out | {int(z) for z in poly.ground_roots()
                  if z.q==1 and z>2*w and int(z)%2==e}

def changes(A):
    total,last,count = 0,0,0
    for i in reversed(A):
        total += (-1)**i
        if total:
            sg = 1 if total>0 else -1
            count += int(last!=0 and last!=sg)
            last = sg
    return count

w, first = 14, 3833
C, projected, unresolved = Counter(), [], []
start = monotonic()
for mask in range(first,1<<(w-1)):
    if mask.bit_count()<2:
        continue
    A = (0,*(i for i in range(1,w) if (mask>>(i-1))&1),w)
    rev = tuple(w-i for i in reversed(A))
    if A>rev:
        continue
    for e in (0,1):
        both = [(A,False)] if A==rev else [(A,False),(rev,True)]
        C["oriented systems"] += len(both)
        active = [(B,r) for B,r in both if e==1 or changes(B)>1]
        C["even slope exclusions"] += len(both)-len(active)
        if not active:
            continue
        P,Q = eq(A,e)
        h = P.gcd(Q)
        ts = set()
        if h.total_degree():
            for fac,_ in h.factor_list()[1]:
                if fac.degree(k)==0:
                    ts |= roots(list(map(int,s.Poly(fac.as_expr(),n).all_coeffs())),w,e)
                    C["vertical factors"] += 1
                    continue
                t = 2*k+2*w+1+g
                for B,right in active:
                    shifted = s.Poly(fac.as_expr().subs(
                        {k:t-w-k if right else k,n:t},simultaneous=True),k,g)
                    cs = shifted.coeffs()
                    if shifted.TC() and (min(cs)>0 or max(cs)<0):
                        C["shared factors excluded by sign, oriented"] += 1
                    else:
                        unresolved.append((B,e,str(shifted.as_expr())))
        f,d = projection(P.exquo(h),Q.exquo(h),h,A)
        C["exact resultants"] += 1
        C["max resultant degree"] = max(C["max resultant degree"],d)
        for t in sorted(ts | roots(f,w,e)):
            H = P.eval(n,t).gcd(Q.eval(n,t))
            ks = None if H.is_zero else [int(z) for z in H.ground_roots() if z.q==1]
            for B,right in active:
                hi = (t-1)//2-w
                bs = range(hi+1) if ks is None else [t-w-z if right else z for z in ks]
                projected.append((t,B,e,tuple(bs) if len(bs)<10 else "vertical"))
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

assert 11712+C["oriented systems"]==2*((1<<(w-1))-w)
print("COMPLETE width 14, mask 3833 onward",dict(C),"projected (n,A,e,k)",projected,
      "unresolved",unresolved,"seconds",round(monotonic()-start,1),flush=True)
print("total distinct masks of size >=3 through width 14:",
      sum(2**(j-1)-1 for j in range(2,15)))

# Diagnose a projected root directly in the original normalized moments.
# At D=w, the squared centered coordinates of the two endpoints coincide:
# the two endpoint-subtracted equations are no longer independent there.
A,b,t = (0,2,3,8,9,11),117,245
P,Q = eq(A,1)
direct = tuple(s.Rational(sum((-1)**i*(t-2*b-2*i)**r*comb(t,b+i)
                              for i in A),comb(t,b)) for r in (1,3))
assert P.eval(n,t).eval(b)==Q.eval(n,t).eval(b)==0
assert t-2*b==A[-1] and direct[0]!=0 and direct[1]==A[-1]**2*direct[0]
print("rejected projected root n",t,"k",b,"A",A,"2(k+w)",2*(b+A[-1]),
      "original (P1,P3)",direct)
```
