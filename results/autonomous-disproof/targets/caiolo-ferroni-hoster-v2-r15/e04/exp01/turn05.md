```python
from collections import Counter, defaultdict
from functools import cache
from math import comb
import sympy as sp

# Independent check on actual nonbinary thickenings of AG(5,2) plus
# three coloops. Compute closures by generic determinant ranks, then
# invert the paper's reduced kernel, without flag counts or interpolation
# in the line multiplicities.
def bits(S):
    while S:
        b = S & -S
        yield b.bit_length()-1
        S -= b

@cache
def add(U,v):
    return U if U >> v & 1 else U | sum(1 << (x^v) for x in bits(U))

def span(vs):
    U=1
    for v in vs:
        U=add(U,v)
    return U

def dim(U):
    return U.bit_count().bit_length()-1

level={1}
dirs={1}
for j in range(5):
    level={add(U,v) for U in level for v in range(1,32) if not (U>>v)&1}
    dirs.update(level)

# Stabilize the ordered affine offsets 0 and 1. A coset v+D is
# classified by dim D, whether 1 lies in D, and whether it contains
# either marked offset. This is the stabilizer's complete orbit data.
aff=[(0,(0,False,False,False))]
for D in dirs:
    todo=(1<<32)-1
    while todo:
        v=(todo & -todo).bit_length()-1
        A=sum(1 << (v^w) for w in bits(D))
        key=(A.bit_count(),bool(D&2),bool(A&1),bool(A&2))
        aff.append((A,key))
        todo &= ~A

ground=tuple(range(32,64))+(64,128,256)
allvec=sum(1<<v for v in ground)
rep={}
old=[]
for A,key in aff:
    for c in range(8):
        pts=A | (c<<32)
        typ=key+(c,)
        rep.setdefault(typ,pts)
        old.append((pts,typ))
lower={}
for T,P in rep.items():
    lower[T]=Counter(S for Q,S in old if not Q&~P)
assert len(old)==sum((1,35,595,2825,5860,6138,3287,809,65,1))

def direct(L,M,m,n):
    states=defaultdict(list)
    for T,P in rep.items():
        vec=[ground[i] for i in bits(P)]
        F=span(vec)
        fmask=sum(1<<v for v in vec)

        # A minor with a single generic column u+s*v is a polynomial
        # in s. With distinct indeterminates the determinant monomials
        # for distinct endpoint choices cannot cancel. Two points from
        # one line span both endpoints deterministically.
        @cache
        def completions(a,b):
            spaces={F}
            for h,(u,v) in zip((a,b),(L,M)):
                if h==1:
                    spaces={add(W,p) for W in spaces for p in (u,v)}
                elif h==2:
                    spaces={add(add(W,u),v) for W in spaces}
            r=max(map(dim,spaces))
            common=(1<<512)-1
            for W in spaces:
                if dim(W)==r:
                    common &= W
            return r,common

        for a in range(m+1):
            for b in range(n+1):
                r,C=completions(min(a,2),min(b,2))
                # An old point is in the closure iff it is in every
                # maximum-rank completion. Check omitted new points too.
                if (C & allvec)!=fmask:
                    continue
                if a<m and completions(min(a+1,2),min(b,2))[0]==r:
                    continue
                if b<n and completions(min(a,2),min(b+1,2))[0]==r:
                    continue
                states[T].append((a,b,r))
        completions.cache_clear()

    flat=sorted((r,T,a,b) for T,ab in states.items() for a,b,r in ab)
    ix={s:i for i,s in enumerate(flat)}
    ranks=[s[0] for s in flat]
    assert ranks.count(0)==ranks.count(9)==1
    Z=[]
    mob=[]
    for i,(r,T,a,b) in enumerate(flat):
        z={}
        for S,h in lower[T].items():
            for c,d,q in states[S]:
                if c<=a and d<=b:
                    j=ix[q,S,c,d]
                    z[j]=h*comb(a,c)*comb(b,d)
        assert z.pop(i)==1 and all(ranks[j]<r for j in z)
        mu=Counter({i:1})
        for k,h in z.items():
            for j,u in mob[k].items():
                mu[j]-=h*u
        z[i]=1
        Z.append(z)
        mob.append({j:u for j,u in mu.items() if u})

    # Matrices have upper-flat types as rows, so convolution reverses
    # matrix order. Aggregate chi^rev(S,T)=sum_W mu(S,W)x^rk(S,W).
    rev=[]
    for i,z in enumerate(Z):
        coeff=defaultdict(Counter)
        for k,h in z.items():
            for j,u in mob[k].items():
                if j<i:
                    coeff[j][ranks[k]-ranks[j]]+=h*u
        rev.append(coeff)
    vals=[]
    for x in (0,2,3,4,5,6,7,8,9):
        H=[1]
        for i in range(1,len(flat)):
            v=0
            for j,c in rev[i].items():
                num=(-1)**(ranks[i]-ranks[j])*sum(u*x**e for e,u in c.items())
                q,rem=divmod(num,x-1)
                assert rem==0
                v+=q*H[j]
            H.append(v)
        vals.append((x,H[-1]))
    x=sp.Symbol("x")
    P=sp.Poly(sp.interpolate(vals,x),x)
    coeff=tuple(reversed(P.all_coeffs()))
    g=[]
    for i in range(5):
        g.append(coeff[i]-sum(g[j]*comb(8-2*j,i-j) for j in range(i)))
    assert P.as_expr()==sp.expand(sum(v*x**j*(1+x)**(8-2*j) for j,v in enumerate(g)))
    return sum(Z[-1].values()),len(flat),coeff,tuple(g)

B=(9765,1138266,12577437,21637502,3258976)
X=(19530,2155225,23031315,38590335,5679954)
pairs=[
    ("shared-affine",(32,128),(9765,961188,9406516,14673716,2030346)),
    ("shared-coloop",(33,64),(5040,755176,9151076,16471804,2531196)),
    ("skew",(33,128),(9765,928420,8915860,13668964,1857634))]
for label,M,W in pairs:
    m,n=2,3
    nf,nt,H,G=direct((32,64),M,m,n)
    pred=tuple(b+(m+n)*(v-b)+m*n*w for b,v,w in zip(B,X,W))
    assert G==pred,(label,G,pred)
    print(label,(m,n),"actual flats",nf,"flat orbits",nt,
          "direct reduced-kernel H*",H,"gamma",G,flush=True)
```
