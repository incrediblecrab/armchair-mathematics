```python
from collections import Counter
from functools import lru_cache
from itertools import accumulate
from math import factorial, prod, comb
from time import monotonic
import sympy as sp

start = monotonic()

@lru_cache(None)
def parts(n, h):
    if n == 0:
        return ((),)
    return tuple((a,)+p for a in range(min(n,h),0,-1) for p in parts(n-a,a))

def N(v):
    return sum(i*a for i,a in enumerate(v))

def cells(v):
    return [(a-j, 1+sum(k>=j for k in v[i+1:]), i, j)
            for i,a in enumerate(v) for j in range(1,a+1)]

def dom(v,w):
    return all(a>=b for a,b in zip(accumulate(v),accumulate(w)))

def rawterms(w,x):
    L=len(w)
    radix=L+1
    left=[0]
    for j in range(L-1):
        a,b,h=x[j+1],x[j],w[j]+1
        keep=a<=h<=b
        drop=a<h<=b+1
        if not (keep or drop):
            break
        left.append(left[-1]+(1 if keep and drop else radix if drop else 0))
    right=0
    for i in range(L-1,-1,-1):
        if i<len(left):
            forced,free=divmod(left[i]+right,radix)
            power=w[i]-i+forced
            assert power>=0
            yield (power,forced,free,(-1)**((i+forced)%2))
        if i:
            a,b,h=x[i],x[i-1],w[i]
            keep=a<=h<=b
            drop=a<h<=b+1
            if not (keep or drop):
                break
            right+=1 if keep and drop else radix if drop else 0

# Check an entire bivariate coefficient with *both* smaller coefficients
# off-diagonal. No t=q^(-d) evaluation and no interpolation here.
q,t=sp.symbols('q t')
R=lambda f: sp.Poly(f,q,t,domain=sp.ZZ)
one=R(1)
v=(6,4,3,3,1)
w=(5,5,3,2,2)
L=len(w)
padded=[p+(0,)*(L-len(p)) for p in parts(sum(v),v[0]) if len(p)<=L]
interval=[p for p in padded if dom(v,p) and dom(p,w)]
eig=lambda p: R(sum(q**a*t**(L-1-i) for i,a in enumerate(p)))
J={v:prod((R(1-q**a*t**l) for a,l,_,_ in cells(v)),start=one)}
for y in interval[1:]:
    rhs=R(0)
    for x,s in J.items():
        if dom(x,y):
            for e,h,f,sign in rawterms(y,x):
                rhs+=s*R(sign*q**e*t**(L-1-h-f))*(R(t-q)**f)
    J[y]=rhs.exquo(eig(v)-eig(y))
little=R((1-t)**2*(q-t)*(1-q*t)*(1+q*t))  # Haglund-Wilson (33)
rectangle=prod((R(1-q**a*t**l) for a,l,i,j in cells(v) if i<3 and j<=3),start=one)
assert J[w]==little**2*rectangle
print("Generic polynomial check:",v,w,"r=3,b=3; interval size",len(interval),
      "terms in expanded [s_lambda]J_nu:",len(J[w].terms()),flush=True)

# Full strict cones in degree 23 at d=2,3,4 (including all Schur lengths).
# GMP if installed; plain Python integers otherwise.
try:
    from gmpy2 import mpz as Z
except ImportError:
    Z=int
print("integer backend",Z.__module__,flush=True)

def digits(z,B):
    qbase=1<<B
    z=int(z)
    a=[]
    while z:
        c=z&(qbase-1)
        if c>=qbase//2:
            c-=qbase
        a.append(c)
        z=(z-c)>>B
    return a

class Search:
    def __init__(self,n):
        self.n=n
        self.W=parts(n,n)
        self.P=[p+(0,)*(n-len(p)) for p in self.W]
        self.ix={p:i for i,p in enumerate(self.W)}
        self.bits=(n+1).bit_length()+1
        b=self.bits
        mask=sum(1<<(j*b) for j in range(n))
        self.guard=mask<<(b-1)
        self.codes=[sum(a<<(j*b) for j,a in enumerate(accumulate(p))) for p in self.P]
        self.strict=[sum(1<<(j*b) for j in range(len(p)-1)) for p in self.W]
        self.raw={}
        self.gaps=[max(a-c for a,c in zip(p,p[1:]+(0,))) for p in self.W]
        self.hooks=[cells(p) for p in self.W]

    def rawrow(self,j):
        if j not in self.raw:
            w=self.W[j]
            L=len(w)
            base=self.guard-self.codes[j]
            g=self.guard
            r=[]
            for i in range(j):
                if (base+self.codes[i])&g==g:
                    a=tuple(rawterms(w,self.P[i][:L]))
                    if a:
                        r.append((i,a))
            self.raw[j]=r
        return self.raw[j]

    def test(self,d,timeout):
        n,W=self.n,self.W
        roots=[i for i,v in enumerate(W) if v[0]>=5 and len(v)>=4 and self.gaps[i]<=d]
        # Cover the full width/length range even when a run times out.
        import random
        random.Random(23000+d).shuffle(roots)
        # In alternant extraction, assign permutation values right to left.
        # At row i with w_i>0 there are <=w_i+1 admissible unused values;
        # hence <=prod_i(w_i+1)<=2^n nonvanishing signed monomials.
        # (13) bounds each monomial coefficient in l1 by n! times the
        # product of the l1 bounds for its individual normalized cell factors.
        norm=max(prod(d if j==1 else max(d,abs(d*l-a-1))
                      for a,l,_,j in self.hooks[i]) for i in roots)
        B=(factorial(n)*(1<<n)*norm).bit_length()+2
        Q=Z(1)<<B
        eig=[sum(Z(1)<<(B*(a+d*j)) for j,a in enumerate(p)) for p in self.P]
        D=max(d*(n+N(W[i]))+sum(comb(a,2) for a in W[i])-n for i in roots)
        signmask=(((Z(1)<<(B*(D+1)))-1)//(Q-1))<<(B-1)
        rows={}
        def row(j):
            if j not in rows:
                rr=[]
                for i,a in self.rawrow(j):
                    mp=Counter()
                    for power,h,f,sg in a:
                        mp[power+d*h,f]+=sg
                    k=tuple((f,B*e if sg>0 else ~(B*e),abs(sg))
                            for (e,f),sg in mp.items() if sg)
                    if k:
                        rr.append((i,k))
                rows[j]=rr
            return rows[j]
        stats,dist,lens=Counter(),Counter(),Counter()
        bywidth=Counter()
        best=None
        last=start
        for ri,root in enumerate(roots):
            if monotonic()>timeout:
                break
            v=W[root]; m=len(v)
            H=d*(n+N(v))
            h=[d*l-a for a,l,_,_ in self.hooks[root]]
            assert min(h)>0
            diag=prod((Q**k-1)//(Q-1) for k in h)<<(B*(H-sum(h)))
            guard=self.guard
            code=self.codes[root]+guard
            val=[None]*len(W)
            for j in range(root,len(W)):
                w=W[j]
                u=code-self.codes[j]
                if u&guard!=guard:
                    continue
                if j==root:
                    s=diag
                else:
                    rhs=Z(0)
                    for i,mp in row(j):
                        f=val[i]
                        if f is None:
                            continue
                        for a,k,mult in mp:
                            y=f[a] if mult==1 else mult*f[a]
                            if k<0:
                                rhs-=y<<~k
                            else:
                                rhs+=y<<k
                    den=eig[root]-eig[j]
                    assert den
                    low=int(den&-den).bit_length()-1
                    assert (rhs>>low)<<low==rhs
                    s,r=divmod(rhs>>low,den>>low)
                    assert not r
                f=[s]
                for _ in range(len(set(w))):
                    f.append(f[-1]-(f[-1]<<(B*(d+1))))
                val[j]=f
                if len(w)<=m or (u-self.strict[j])&guard!=guard:
                    continue
                if s<0 or s&signmask:
                    c=digits(s,B)
                    bad=next(y for y,k in enumerate(c) if k<0)
                    print("CANDIDATE for independent generic verification",v,w,d,bad-H,c[bad],flush=True)
                    raise SystemExit
                stats['strict']+=1
                stats['zero']+=not s
                di=N(w)-N(v)
                dist[di]+=1
                lens[len(w)]+=1
                if s and (not best or di>best[0]):
                    c=digits(s,B)
                    lo=next(y for y,k in enumerate(c) if k)
                    assert c[lo:]==c[lo:][::-1]
                    best=(di,v,w,d,lo-H,len(c)-1-H,c[lo],c[-1],sum(c))
            stats['roots']+=1
            bywidth[v[0]]+=1
            if monotonic()-last>35:
                print("progress",d,ri+1,len(roots),stats['strict'],flush=True)
                last=monotonic()
        print("n,d",n,d,"completed roots",stats['roots'],"of",len(roots),
              "strict",stats['strict'],"zeros",stats['zero'],
              "widths",sorted(bywidth.items()),"Schur length range",
              (min(lens),max(lens)) if lens else None,
              "deepest",best,"seconds",round(monotonic()-start,1),flush=True)

S=Search(23)
for d,stop in [(2,115),(3,194),(4,270)]:
    S.test(d,start+stop)
```
