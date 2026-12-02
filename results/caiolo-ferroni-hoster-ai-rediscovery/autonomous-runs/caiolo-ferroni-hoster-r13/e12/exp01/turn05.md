```python
from math import lcm, sqrt, log2, floor
from fractions import Fraction as Q
from collections import Counter
import numpy as np
import sympy as sp

SHIFT = 640
BASE = 1 << SHIFT
MASK = BASE-1

class Node:
    def __init__(self,parent=None,m=None,save=False):
        self.snap = {} if save else None
        self.t = -1
        if parent is None:
            self.rank,self.off,self.rows,self.aug = 0,[],[],[]
        else:
            self.rank = parent.rank+m-1
            self.off,self.aug = parent.off[:],parent.aug[:]
            self.rows = [row[:max(0,self.rank-k)] for k,row in zip(self.off,parent.snap[m])]
        self.off.append(self.rank)
        self.rows.append((1,))
        self.own = []
        self.aug.append(self.own)

    def at(self,t):
        while self.t<t:
            self.t+=1
            if self.t:
                self.rows=[tuple(a+b for a,b in zip((0,)+v,v+(0,))) if v else ()
                           for v in self.rows]
            if self.snap is not None:
                self.snap[self.t]=self.rows[:]
            rank=self.rank+self.t
            y=[0]*rank
            for k,aug,row in zip(self.off,self.aug,self.rows):
                for u,v in enumerate(row[:max(0,rank-k)]):
                    if v:
                        y[k+u]+=v*aug[u]
            h=[0]
            prev=0
            for v in y:
                new=v-h[-1]-(prev<<SHIFT)
                prev=h[-1]
                h.append(new)
            self.own.append(h[-1]+(prev<<SHIFT) if rank else 1)
            self.h=h
        assert t==self.t
        return self.h

def unpack(v,d):
    coeff=[]
    for _ in range(d+1):
        a=v&MASK
        if a>=BASE//2:
            a-=BASE
        coeff.append(a)
        v=(v-a)>>SHIFT
    assert v==0
    return tuple(coeff)

def weights(n,r):
    empty=Node(save=True)
    U=empty.at(n)[r]
    one={}
    for s in range(1,n-1):
        one[s]=Node(empty,s,True)
        one[s].at(n-s)
    H={}
    for b in range(2,n):
        for a in range(1,b):
            s,q=n-b,b-a
            H[a,b]=Node(one[s],q).at(a)[r]
    assert H[1,2]==U
    scale=n*lcm(*range(1,n+1))**2
    P={}
    d=(r-1)//2
    for (a,b),v in H.items():
        s,q,h=n-b,b-a,n-a
        num=n*b*h*v-n*q*h*H[1,b]-n*b*s*H[a,a+1]+q*s*h*U
        factor,rem=divmod(scale,n*b*h)
        assert not rem
        P[a,b]=unpack(num*factor,d)
    return scale,P,unpack(U,d)

def rough(p):
    z=np.roots([c/max(p) for c in p[::-1]])
    assert len(z)==len(p)-1 and all(v.real<0 and abs(v.imag)<1e-7*abs(v.real) for v in z)
    return sorted(-v.real for v in z)

def proposals(ps):
    roots=[rough(p) for p in ps]
    gaps=zip(map(max,zip(*(v[:-1] for v in roots))),map(min,zip(*(v[1:] for v in roots))))
    sep=[]
    for a,b in gaps:
        assert a<b
        mid=sqrt(a*b)
        step=Q(2)**(floor(log2(mid))-5)
        v=round(mid/float(step))*step
        sep.append(v if a<float(v)<b else Q(float(mid)))
    return tuple(sep)

def value(p,t):
    if t is None: return p[-1]
    a,b=t.numerator,t.denominator
    v,power=p[-1],1
    for c in p[-2::-1]:
        power*=b
        v=c*power-a*v
    return v

def worst(n,P,t,sg):
    val={key:sg*value(p,t) for key,p in P.items()}
    minima=[]
    for a in range(1,n-1):
        h=n-a
        dp,par=[0],[0]
        for u in range(1,h+1):
            v,j=min((dp[u-j]+val[a,a+j],j) for j in range(1,min(h-1,u)+1))
            dp.append(v)
            par.append(j)
        u,parts=h,[]
        while u:
            j=par[u]
            parts.append(j)
            u-=j
        minima.append((dp[h],a,parts))
    return min(minima)

def pencil(n,r,initial=None):
    D,P,U=weights(n,r)
    constraints=[U]
    sep=proposals(constraints) if initial is None else initial
    for _ in range(32):
        assert len(sep)==(r-1)//2-1 and all(x<y for x,y in zip((0,)+sep,sep))
        margins=[]
        for i,t in enumerate((Q(0),)+sep+(None,)):
            sg=1 if t is None else (-1)**i
            m,a,parts=worst(n,P,t,sg)
            if m<=0:
                constraints.append(tuple(sum(P[a,a+j][k] for j in parts) for k in range(len(U))))
                sep=proposals(constraints)
                break
            margins.append(Q(m,D*(1 if t is None else t.denominator**((r-1)//2))))
        else:
            print("pencil certificate",n,r,"separators",tuple(map(str,sep)),
                  "strict margins",all(v>0 for v in margins),
                  "exact endpoint minima",str(margins[0]),str(margins[-1]),flush=True)
            if n==8:
                print("n=8 exact signed minimum for G(-11/32):",margins[1],flush=True)
            return
    raise AssertionError("no common certificate obtained")

for n,r in [(8,5),(41,36),(41,37),(42,37)]:
    pencil(n,r,(Q(11,32),) if n==8 else None)

# Independent reconstruction on actual subsets, without using the augmented
# recurrence or flag linearity. For each interval compute mu, reverse and
# sign-twist chi, divide by x-1, then solve H*(-bar K)=I row by row.
def direct(s,designated,r):
    n=sum(s)
    groups=[]
    off=0
    for v in s:
        groups.append(((1<<v)-1)<<off)
        off+=v
    lines=[set(L) for L in designated]
    for i in range(len(s)):
        for j in range(i):
            if not any({i,j}<=L for L in lines):
                lines.append({i,j})
    assert all(len(L&K)<=1 for i,L in enumerate(lines) for K in lines[:i])
    line_masks=[sum(1<<j for j in L) for L in lines]
    E=(1<<n)-1
    def rk(y):
        pts=sum(1<<j for j,g in enumerate(groups) if y&g)
        if pts.bit_count()<=1: return pts.bit_count()
        return 2 if any(pts&L==pts for L in line_masks) else 3
    assert rk(E)==3
    rank=[min(r,x.bit_count()-3+rk(E^x)) for x in range(E+1)]
    flats=sorted((x for x in range(E+1) if all(rank[x|(1<<i)]>rank[x] for i in range(n) if not x>>i&1)),
                 key=lambda x:(rank[x],x))
    assert rank[flats[0]]==0 and flats[-1]==E
    def sub(v):
        z=v
        while True:
            yield z
            if not z: return
            z=(z-1)&v
    lower={}
    mob={}
    H={}
    for t in flats:
        lower[t]=[u for u in sub(t) if u in H]
        if not lower[t]:
            H[t]=(1,)
        else:
            R=rank[t]
            out=[0]*R
            for u in lower[t]:
                h=R-rank[u]
                k=[0]*(h+1)
                for w0 in sub(t^u):
                    w=w0|u
                    if w!=t and (u,w) in mob:
                        k[rank[w]-rank[u]]+=mob[u,w]
                mob[u,t]=-sum(k)
                k[-1]=mob[u,t]
                assert sum(k)==0
                sg=(-1)**h
                div=[0]*h
                acc=0
                for j in range(h,0,-1):
                    acc+=sg*k[j]
                    div[j-1]=acc
                assert -div[0]==sg*k[0]
                for i,c in enumerate(H[u]):
                    for j,v in enumerate(div):
                        out[i+j]+=c*v
            H[t]=tuple(out)
        mob[t,t]=1
    p=H[E]
    assert p==p[::-1]
    x=sp.Symbol("x")
    f=sp.Poly.from_list(list(p[::-1]),x,domain=sp.QQ)
    sq=f.sqf_part()
    seq=sq.sturm()
    def variations(at):
        signs=[]
        for v in seq:
            if at==0: u=v.eval(0)
            elif at<0: u=v.LC()*(-1)**v.degree()
            else: u=v.LC()
            if u: signs.append(1 if u>0 else -1)
        return sum(a!=b for a,b in zip(signs,signs[1:]))
    D,P,U=weights(n,r)
    c=Counter((s[j],sum(s[i] for i in L)) for L in lines for j in L)
    G=[]
    for k in range(len(U)):
        v,rem=divmod(sum(m*P[key][k] for key,m in c.items()),D)
        assert not rem
        G.append(v)
    assert sp.Poly(sum(v*x**k*(1+x)**(r-1-2*k) for k,v in enumerate(G)),x)==f.as_poly(domain=sp.ZZ)
    print("subset kernel",s,designated,"proper nonzero flat counts",
          tuple(sum(rank[t]==j for t in flats) for j in range(1,r)),
          "G",tuple(G),"H",p,"sqf degree",sq.degree(),"Sturm",tuple(variations(t) for t in [-1,0,1]),flush=True)

for s in [(3,2,2,1,1,1),(3,2,1,2,1,1)]:
    direct(s,[(0,1,2),(0,3,4),(1,3,5)],7)
```
