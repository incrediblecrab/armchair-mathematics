```python
from pathlib import Path
import tempfile

src = r'''
from functools import lru_cache
from math import comb, gcd
from collections import defaultdict
from time import monotonic
import sympy as sp

def bc(n,k):
    return comb(n,k) if 0 <= k <= n else 0

@lru_cache(None)
def extensions(a,b,c,r):
    # Mark splits of x -> yz, y -> zx, z -> xy separately.
    # Multivariate Lagrange determinant: 1-XY-YZ-ZX-2XYZ,
    # where X=w_x/(1+w_x), and cyclically.
    out = []
    for h in range(r+1):
        for j in range(r-h+1):
            k = r-h-j
            A,B,C = a+r-h,b+r-j,c+r-k
            U,V,W = bc(A,h),bc(B,j),bc(C,k)
            if not U*V*W:
                continue
            u,v,w = bc(A-1,h-1),bc(B-1,j-1),bc(C-1,k-1)
            e = U*V*W-u*v*W-u*V*w-U*v*w-2*u*v*w
            if e:
                assert e > 0
                out.append(((a+r-2*h,b+r-2*j,c+r-2*k),e))
    assert sum(e for _,e in out)*(a+b+c+2*r) == (a+b+c)*comb(a+b+c+2*r,r)
    return out

@lru_cache(1024)
def F(p):
    if not p:
        return {(1,0,0):1}
    out = defaultdict(int)
    for abc,w in F(p[:-1]).items():
        for xyz,e in extensions(*abc,p[-1]):
            out[xyz] += w*e
    return dict(out)

def rows(p):
    n,b = divmod(sum(p),2)
    P = [[0]*(n-j+1) for j in range(n+1)]
    for (x,y,z),w in F(p).items():
        assert (x%2,y%2,z%2) == (1-b,b,b)
        P[x//2][y//2] += w
    assert all(r == r[::-1] for r in P)
    return P

def trim(a):
    a=list(a)
    while a and not a[-1]: a.pop()
    return tuple(a)

def prim(a):
    a=trim(a)
    if not a: return ()
    g=gcd(*a)
    return tuple(x//g for x in a)

def mul(a,b):
    v=[0]*(len(a)+len(b))
    for j,x in enumerate(a):
        for k,y in enumerate(b): v[j+k]+=x*y
    return trim(v)

def der(a):
    return tuple(k*a[k] for k in range(1,len(a)))

def rem(a,b):
    # Positive multiple of the rational Euclidean remainder.
    if b[-1]<0: b=tuple(-x for x in b)
    while a and len(a)>=len(b):
        k=len(a)-len(b)
        g=gcd(a[-1],b[-1])
        u,v=b[-1]//g,a[-1]//g
        a=[u*x for x in a]
        for j,x in enumerate(b): a[k+j]-=v*x
        a=trim(a)
    return prim(a)

def variations(a):
    a=[x>0 for x in a if x]
    return sum(x!=y for x,y in zip(a,a[1:]))

def taq(a,h):
    # Sturm-Tarski sum of sign(h(v)) over distinct roots of a in (0,1).
    if len(a)<=1: return 0
    assert a[0] and sum(a)
    u,v=a,rem(mul(der(a),h),a)
    left,right=[u[0]],[sum(u)]
    while v:
        left.append(v[0]); right.append(sum(v))
        u,v=v,tuple(-x for x in rem(u,v))
    return variations(left)-variations(right)

@lru_cache(None)
def basis(d,k):
    return mul(tuple(bc(k,a)*(-1)**(k-a) for a in range(k+1)),
               tuple(bc(d-k,a) for a in range(d-k+1)))

def angular(row):
    d=len(row)-1
    v=[0]*(d+1)
    for k,c in enumerate(row):
        for a,w in enumerate(basis(d,k)): v[a]+=c*w
    assert not any(v[1-d%2::2])
    return prim(v[d%2::2])  # K(s)=s^(d mod 2) v(s²), up to a positive constant

def curvature(K,e,b):
    # After removing the SAME factors as in f: 4[(1-s²)K''-(1+2b)sK'-bK].
    C=[0]*len(K)
    for h,w in enumerate(K):
        k=2*h+e
        C[h]-=4*(k+b)**2*w
        if h: C[h-1]+=4*k*(k-1)*w
    return tuple(C)

def comps(N):
    if not N:
        yield ()
    for k in range(N,0,-1):
        for tail in comps(N-k): yield (k,)+tail

v,t=sp.symbols('v t')
def poly(a,z=v):
    return sp.Poly.from_list(list(a[::-1]),z,domain=sp.QQ)

def failure(p,i,P,A,K,C):
    d=len(P[i])-1
    L=2*(d+1+sum(p)%2)
    aa,kk,cc=map(poly,(A,K,C))
    candidates=[(sp.S.Zero,sp.S.Zero)] if d%2 else []
    candidates.extend(ab for ab,m in aa.intervals(eps=sp.Rational(1,10**5))
                      if 0<ab[1] and ab[0]<1)
    for l,r in candidates:
        tests=[kk,cc,cc-L*kk]
        while l!=r and any(h.count_roots(l,r) for h in tests if not h.is_zero):
            if any(aa.gcd(h).count_roots(l,r) for h in tests):
                break
            l,r=aa.refine_root(l,r,steps=4)
        def sgn(h):
            if l==r: return sp.sign(h.eval(l))
            if aa.gcd(h).count_roots(l,r): return 0
            return sp.sign(h.eval((l+r)/2))
        sk,sc,sl=map(sgn,tests)
        if sk and sk*sc<=0: continue
        print("WITNESS",p,"i",i,"v=cos²(2theta) interval",(l,r),"L",L)
        print("Pprev,Pi ascending",P[i-1],P[i])
        print("A,K,C ascending",A,K,C)
        print("K,C,C-LK signs",sk,sc,sl)
        print("rem(C,A),rem(C-LK,A)",cc.rem(aa).as_expr(),(cc-L*kk).rem(aa).as_expr())
        succ=rows(p+(2,))[i]
        ss=poly(succ,t)
        chain=ss.sqf_part().sturm()
        print("successor ascending",succ,"squarefree degree",chain[0].degree(),
              "Sturm variations at -inf,0,+inf",
              (variations([h.LC()*(-1)**h.degree() for h in chain]),
               variations([h.eval(0) for h in chain]),variations([h.LC() for h in chain])))
        return True
    return False

def run(lo,hi,limit=220):
    start=monotonic()
    for N in range(lo,hi+1):
        pairs=anchors=equal=0
        for ip,p in enumerate(comps(N)):
            P=rows(p)
            Kprev=angular(P[0])
            for i in range(1,N//2):
                d=N//2-i
                A=angular(P[i]); K=Kprev
                C=curvature(K,(d+1)%2,N%2)
                m=len(A)-1
                q=taq(A,mul(K,C))
                central=d%2
                bad=q!=-m or (central and K[0]*C[0]>=0)
                if bad:
                    assert taq(A,(1,))==m
                    if failure(p,i,P,A,K,C): return
                    eq=m-taq(A,mul(mul(K,C),mul(K,C)))
                    assert q==-(m-eq)
                    equal+=2*eq+int(central and C[0]==0)
                pairs+=1; anchors+=2*m+central
                Kprev=A
            if ip%128==0 and monotonic()-start>limit:
                print("partial N",N,"compositions",ip+1,"pairs",pairs,"anchors",anchors,"equal",equal)
                return
        print("N",N,"compositions",2**(N-1),"pairs",pairs,"anchors",anchors,"equal",equal,flush=True)
'''
path = Path(tempfile.mkdtemp(prefix="angular-schett-")) / "experiment.py"
path.write_text(src)
print("module", path, flush=True)
exec(compile(src, str(path), "exec"))
assert rows((8,))[1] == [20,400,400,20]
run(1,15)
```
