```python
from math import comb
from fractions import Fraction as Q
from functools import lru_cache
from collections import defaultdict

# Seek a composition-independent inflection bracket for the next unsolved
# anchor degree, d=3. In v=cos²(2theta) its noncentral anchor is rational;
# the preceding row K and its curvature C are quadratics in v.
def B(n,k):
    return comb(n,k) if 0 <= k <= n else 0

@lru_cache(32768)
def moves(a,b,c,r):
    out=[]
    for u in range(min(r,(10-b-c)//2)+1):
        S=b+c+2*u
        U,uu=B(a+r-u,u),B(a+r-u-1,u-1)
        if not U: continue
        for y in range((b+r)%2,S+1,2):
            z=S-y; j=(b+r-y)//2; k=(c+r-z)//2
            if min(j,k)<0: continue
            Y=b+r-j; Z=c+r-k
            V,v=B(Y,j),B(Y-1,j-1)
            W,w=B(Z,k),B(Z-1,k-1)
            e=(U*V-uu*v)*W-(uu*V+U*v+2*uu*v)*w
            if e: out.append(((a+r-2*u,y,z),e))
    return out

def ins(F,r):
    G=defaultdict(int)
    for abc,w in F.items():
        for xyz,e in moves(*abc,r): G[xyz]+=w*e
    return G

def data(F,N):
    b=N%2
    def row(d):
        return [F.get((N+1-2*(d+b),2*j+b,2*(d-j)+b),0) for j in range(d+1)]
    a,e,f,z=row(3)
    assert a==z and e==f and e>3*a
    v=Q(e-3*a,e+a)
    c,e,g,f,z=row(4)
    assert c==z and e==f
    k=(2*c-2*e+g,12*c-2*g,2*c+2*e+g)
    C=(8*k[1]-4*b*k[0],48*k[2]-4*(2+b)**2*k[1],-4*(4+b)**2*k[2])
    return v,k,C

def dot(a,x):
    m,h=x.numerator,x.denominator
    return a[0]*h*h+a[1]*m*h+a[2]*m*m

def run():
    # A grid point on the correct side of EVERY actual anchor and lying
    # inside the negative K lobe and positive C lobe is a uniform barrier.
    # Since K is convex and C concave, two such points suffice.
    den=240
    grid=[Q(k,den) for k in range(1,den)]
    good=[set(grid),set(grid)]
    ranges=[[Q(1),None,Q(0),None] for _ in range(2)]
    checks=[0,0]
    def check(p,F):
        N=sum(p); b=N%2
        if N<8: return
        v,K,C=data(F,N)
        assert dot(K,v)<0<dot(C,v),(p,v,K,C)
        checks[b]+=1
        g=good[b]
        if g:
            # Good points form an interval; convexity/concavity permit
            # trimming only its two ends.
            while g:
                x=min(g)
                if dot(K,x)<0<dot(C,x): break
                g.remove(x)
            while g:
                x=max(g)
                if dot(K,x)<0<dot(C,x): break
                g.remove(x)
        rg=ranges[b]
        if v<rg[0]: rg[:2]=[v,p]
        if v>rg[2]: rg[2:]=[v,p]

    def rec(p,F,N):
        check(p,F)
        for r in range(1,17-N):
            rec(p+(r,),ins(F,r),N+r)
    rec((),{(1,0,0):1},0)
    for N in (20,21,32,33,64,65,128,129,256,257):
        for p in [(N,), (1,)*N, (N//3,N//3,N-2*(N//3)),
                  (N//2,)+(1,)*(N-N//2), (1,)*(N//2)+(N-N//2,)]:
            F={(1,0,0):1}
            for r in p: F=ins(F,r)
            check(p,F)
    for b in (0,1):
        lo,lp,hi,hp=ranges[b]
        def easiest(ls):
            return min(ls,key=lambda x:(x.denominator,abs(x))) if ls else None
        print("beta",b,"pairs",checks[b],"anchor range",lo,hi,
              "extremizers",(sum(lp),lp[:8]),(sum(hp),hp[:8]),
              "quadratic-lobe common grid range",min(good[b]),max(good[b]),
              "possible rational barriers",easiest([x for x in good[b] if x<lo]),
              easiest([x for x in good[b] if x>hi]),flush=True)
run()
```
