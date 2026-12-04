```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import comb, gcd
from fractions import Fraction
import sympy as sp

# In the still-uncovered outer case F,L,F, fix k free-wing marks.
# Resolve them into s forced group-0 zeros and k-s group-1 copies forbidden
# to take length two. The latter contribute (1+Y)^(k-s), without a q-load.
# Test whether the resulting univariate shape polynomials have a common
# interlacer, rather than assuming a positive mixture preserves stability.
def edge(i,j):return tuple(sorted((i%9,j%9)))
def cross(e,f):
    a,b=e;c,d=f
    return a<c<b<d or c<a<d<b
seed=((0,3),(3,6),(0,6),(0,2),(3,5),(6,8))
wings=[edge(3*i+1,3*i+3) for i in range(3)]
walk={edge(3*i+2-l,3*i+5-r):(i,l,r)
      for i in range(3) for l in (0,1) for r in (0,1)}
D=sorted(set(walk)|set(wings))
def config(s,p,shift):
    N=[0]*3;L=[0]*3;B=[0]*3;W=[0]*3
    for e,v in zip(s,p):
        if e in wings:W[(wings.index(e)-shift)%3]+=v
        else:
            i,l,r=walk[e];i=(i-shift)%3
            N[i]+=v;L[i]+=l*v;B[i]+=r*v
    K=['F' if L[i]==N[i] and B[i-1]==N[i-1] else
       'L' if L[i] else 'R' if B[i-1] else 'N' for i in range(3)]
    return N,L,B,W,''.join(K)
subs=[s for n in range(3,7) for s in combinations(D,n)
      if not any(cross(e,f) for e,f in combinations(s,2)) and
      {walk[e][0] for e in s if e in walk}=={0,1,2}]
groups=Counter()
for s in subs:
    for sh in range(3):
        K=config(s,(1,)*len(s),sh)[4]
        if 'L' in K:
            groups['pin from absent neighbor' if 'N' in K[::2] else K]+=1
print("381 outer directions containing L, with newly pinned cases separated:",dict(sorted(groups.items())))

@lru_cache(None)
def C(n,k):return comb(n,k) if 0<=k<=n else 0
@lru_cache(maxsize=40000)
def unmarked(a,b,c,h0,h2):
    m=a+c-h0;n=h2;out=[0]*(a+b+1)
    if min(m,n)<0:return tuple(out)
    for i in range(min(a,m)+1):
        for j in range(min(b,n)+1):
            w=C(a,i)*C(b,j)*C(c,m-i)*C(c-m+i,n-j)
            if w:
                for v in range(i+j+1):out[a-i+v]+=w*C(i+j,v)
    return tuple(out)
def primitive(p):
    p=list(p)
    while p and not p[-1]:p.pop()
    return tuple(x//gcd(*p) for x in p) if p else ()
@lru_cache(maxsize=25000)
def shapes(a,b,c,L,k,h0,h2):
    ans=[]
    for s in range(max(0,k-L),min(k,a)+1):
        f=k-s
        v=[0]*(a+b-k+1)
        for z in range(f+1):
            row=unmarked(a-s,b-f,c,h0,h2-z)
            for i,n in enumerate(row):v[i]+=C(f,z)*n
        if any(v):ans.append((s,C(a,s)*C(L,f),tuple(v)))
    return tuple(ans)

T=sp.Symbol("T")
@lru_cache(maxsize=20000)
def roots(f):
    return sp.Poly.from_list(list(reversed(f)),gens=T).intervals(inf=None,sup=None,eps=sp.Rational(1,10**8))
@lru_cache(maxsize=5000)
def common(fs):
    # Send the negative projective half-line to [-1,0] via T=1+1/X.
    # This puts all shapes at the same degree, even with endpoint zeros.
    deg=max(len(f)-1 for f in fs); polys=[]
    for f in fs:
        g=[sum(v*C(i,j) for i,v in enumerate(f)) for j in range(deg+1)][::-1]
        polys.append(primitive(g))
    rr=[]
    for f in polys:
        iv=[ab for ab,m in roots(f) for _ in range(m)]
        if len(iv)!=deg:return "nonreal shape"
        rr.append(iv)
    # Exact separation, with a squarefree-product fallback for nearly equal
    # or coincident algebraic roots. Roots at common rational endpoints
    # do not require a fallback.
    unclear=False
    for i in range(deg-1):
        for v in rr:
            for w in rr:
                if v[i][0]>w[i+1][1]:return "no common interlacer"
                if v[i][1]>w[i+1][0]:unclear=True
    if not unclear:return "common interlacer"
    pp=[sp.Poly.from_list(list(reversed(f)),gens=T) for f in polys]
    union=sp.Poly(1,T)
    for f in pp:union=sp.lcm(union,f.sqf_part())
    iv=union.intervals()
    indices=[]
    for f in pp:
        r=[]
        for g,m in f.sqf_list()[1]:
            for ind,((lo,hi),_) in enumerate(iv):
                if (g.eval(lo)==0 or g.eval(hi)==0) if lo==hi else g.count_roots(lo,hi):
                    # Some isolating intervals can share rational endpoints.
                    # Refine any non-point interval touching a root of union.
                    if lo!=hi and (union.eval(lo)==0 or union.eval(hi)==0):
                        a,b=union.refine_root(lo,hi,eps=sp.Rational(1,10**12))
                        if not (g.eval(a)==0 if a==b else g.count_roots(a,b)):continue
                    r.extend([ind]*m)
        if len(r)!=deg:
            # Algebraic real roots have exact, decidable order in SymPy.
            rs=[sorted(f.all_roots()) for f in pp]
            return ("common interlacer" if all(max(v[i] for v in rs)<=min(v[i+1] for v in rs)
                    for i in range(deg-1)) else "no common interlacer")
        indices.append(sorted(r))
    return ("common interlacer" if all(max(v[i] for v in indices)<=min(v[i+1] for v in indices)
            for i in range(deg-1)) else "no common interlacer")

X=sp.symbols('a0 a1 a2 x0 x1 x2')
@lru_cache(None)
def pto(e):
    i,j=e
    if j-i in (1,8):return sp.Integer(1)
    if e in seed:return X[seed.index(e)]
    k,l=next(f for f in seed if cross(e,f))
    def P(a,b):return pto(edge(a,b))
    return sp.cancel((P(i,k)*P(j,l)+P(i,l)*P(j,k))/P(k,l))
rad=48;unit=[rad**i for i in range(6)]
@lru_cache(None)
def terms(e):
    n,d=sp.fraction(pto(e))
    assert d==sp.prod(v for v,f in zip(X,seed) if cross(e,f))
    return [(sum(x*y for x,y in zip(u,unit)),int(c)) for u,c in sp.Poly(n,*X).terms()]
def direct(s,p):
    assert 2*sum(p)+2<rad
    M={0:1}
    for e,m in zip(s,p):
        for _ in range(m):
            P=defaultdict(int)
            for x,y in M.items():
                for v,c in terms(e):P[x+v]+=y*c
            M=P
    return M

stats=Counter();seen=set();obs={};best=None
for s in subs:
    N0,L0,B0,W0,K=config(s,(1,)*len(s),0)
    if K!='FLF':continue
    for p in (tuple(1+(2*i+1)%3 for i in range(len(s))),):
        if sum(p)<9:p=(p[0]+9-sum(p),*p[1:])
        N,L,B,W,K=config(s,p,0)
        P=direct(s,p);roots0={u-u//unit[4]%rad*unit[4] for u in P}
        den=tuple(sum(v for e,v in zip(s,p) if cross(e,f)) for f in seed)
        stats['products']+=1
        for root in sorted(roots0):
            a=tuple(root//w%rad for w in unit)
            h0,h2=a[3],a[5];k=a[1]-N[1]-h0+h2
            ss=shapes(*N,L[1],k,h0,h2)
            assert ss
            F=[sum(w*f[i] for _,w,f in ss) for i in range(len(ss[0][2]))]
            assert W[1]==0
            row=[]
            for q in range(N[0]+N[1]+1):
                mul=C(W[0]+N[2]+N[0]-h0,a[0]-N[0]-h2+q)*C(W[2]+N[1]+N[2]-h2,a[2]-N[2]-q+h0)
                row.append(mul*(F[q] if q<len(F) else 0))
            assert row==[P.get(root+q*unit[4],0) for q in range(len(row))]
            stats['whole Ptolemy rows']+=1
            for i in range(1,len(row)-1):
                u,v,w=row[i-1:i+2]
                if not u*w:continue
                ctr=tuple((root+i*unit[4])//d%rad-z for d,z in zip(unit,den))
                if v*v<u*w:
                    print("PTOLEMY VIOLATION",seed,s,p,seed[4],ctr,(u,v,w),flush=True);raise SystemExit
                stats['Laurent triples']+=1
                if best is None or v*v*best[1]<best[0]*u*w:best=(v*v,u*w,s,p,ctr,(u,v,w))
            fs=tuple(sorted({primitive(f) for _,_,f in ss}))
            if len(fs)>1 and fs not in seen:
                seen.add(fs);res=common(fs);stats[res]+=1
                if res!='common interlacer' and res not in obs:
                    obs[res]=(s,p,h0,h2,k,ss,tuple(F))
print("Shape/common-interlacing experiment:",dict(stats))
print("First shape obstructions (not Laurent violations):",obs)
print("Minimum actual ratio",Fraction(*best[:2]),"support,powers,35-center,triple",best[2:])
```
