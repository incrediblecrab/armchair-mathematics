```python
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from collections import Counter
from math import comb, prod
from time import monotonic
import numpy as np
import sympy as sp

class Ambient:
    def __init__(self,q):
        self.q=q
        if q==4:
            def prod4(a,b):
                z=0
                while b:
                    if b&1: z^=a
                    b>>=1; a<<=1
                    if a&4: a^=7
                return z
            self.plus=np.array([[a^b for b in range(q)] for a in range(q)],np.uint8)
            self.times=np.array([[prod4(a,b) for b in range(q)] for a in range(q)],np.uint8)
        else:
            self.plus=np.array([[(a+b)%q for b in range(q)] for a in range(q)],np.uint8)
            self.times=np.array([[(a*b)%q for b in range(q)] for a in range(q)],np.uint8)
        self.cells={}; self.dims=[]
        for k in range(7):
            off=0
            for P in combinations(range(6),k):
                free=[(i,j) for i in range(k) for j in range(P[i]+1,6) if j not in P]
                size=q**len(free)
                self.cells[P]=(off,size,free)
                off+=size
            self.dims.append(off)
        self.edges=[None]
        self.points=np.empty((self.dims[1],6),np.uint8)
        for k in range(1,7):
            edge=np.empty((self.dims[k],(q**k-1)//(q-1)),np.int32)
            for P in combinations(range(6),k):
                off,n,free=self.cells[P]
                ix=np.arange(n,dtype=np.int32)
                a=[[0]*6 for _ in P]
                for i,p in enumerate(P): a[i][p]=1
                for l,(i,j) in enumerate(free): a[i][j]=((ix//q**l)%q).astype(np.uint8)
                if k==1:
                    for j in range(6): self.points[off:off+n,j]=a[0][j]
                cidx=0
                for t in range(k):
                    old=[i for i in range(k) if i!=t]
                    low=tuple(P[i] for i in old)
                    ofs,_,fr=self.cells[low]
                    for code in range(q**t):
                        c=[(code//q**i)%q if i<t else 0 for i in range(k)]
                        z=np.full(n,ofs,dtype=np.int32)
                        for l,(u,j) in enumerate(fr):
                            i=old[u]; v=a[i][j]
                            if c[i]: v=self.plus[v,self.times[c[i],a[t][j]]]
                            z+=np.asarray(v,dtype=np.int32)*q**l
                        edge[off:off+n,cidx]=z
                        cidx+=1
                assert cidx==edge.shape[1]
            self.edges.append(edge)
        assert np.all(self.edges[1]==0)
        assert prod((q**i-1)//(q-1) for i in range(1,7))*self.dims[1]<2**63

    def above(self,v,k):
        e=self.edges[k]
        out=np.empty(e.shape[0],np.int64)
        step=1+500000//e.shape[1]
        for lo in range(0,len(out),step):
            out[lo:lo+step]=np.sum(v[e[lo:lo+step]],axis=1,dtype=np.int64)
        return out

    def flags(self,sizes):
        q=self.q
        keep=np.ones(len(self.points),dtype=bool)
        for i,s in enumerate(sizes):
            x=self.points[:,2*i]; y=self.points[:,2*i+1]
            for j in range(s): keep &= (y!=self.times[j,x])
        active=[np.ones(1,dtype=bool),keep]
        for k in range(2,7):
            active.append(self.above(active[-1],k)>=2)
        r=max(k for k in range(7) if active[k].any())
        assert r>=1 and np.count_nonzero(active[r])==1
        f=[0]*(1<<(r-1)); f[0]=1
        def extend(i,mask,v):
            for k in range(i+1,r):
                v=self.above(v,k)
                den=(q**(k-i)-1)//(q-1)
                assert np.all(v%den==0)
                v//=den
                m=mask|(1<<(k-1))
                u=v*active[k]
                f[m]=int(u.sum())
                if k<r-1: extend(k,m,u)
        extend(0,0,np.ones(1,dtype=np.int64))
        return f,r,int(keep.sum())

def gamma(f,r,aug):
    b=f[:]
    for j in range(r-1):
        for m in range(1<<(r-1)):
            if m>>j&1: b[m]-=b[m^(1<<j)]
    g=[0]*((r if aug else r-1)//2+1)
    for S in range(1<<max(0,r-1 if aug else r-2)):
        if not S&(S<<1): g[S.bit_count()]+=b[(len(b)-1)^S]
    return g

def lift(f,r):
    b=[[0]*(1<<r) for _ in range(r+1)]
    for m in range(1<<r):
        R=[j+1 for j in range(r) if m>>j&1]
        for i in range(len(R)+1):
            ranks=set(R[:i])|{u-1 for u in R[i:]}
            s=sum(1<<(j-1) for j in ranks if 0<j<r)
            b[R[i-1] if i else 0][m]+=f[s]
    G=[gamma(a,r+1,False) for a in b]
    assert G[-1]==gamma(f,r,True)
    return G

def sturm(g):
    p=sp.Poly.from_list(g[::-1],sp.Symbol("t"),domain=sp.QQ)
    s=p.sqf_part().sturm() if p.degree() else [p]
    def var(a):
        u=[x>0 for x in a if x]
        return sum(x!=y for x,y in zip(u,u[1:]))
    return (p.degree(),p.gcd(p.diff()).degree(),
            var([z.LC()*(-1)**z.degree() for z in s]),var([z.TC() for z in s]))

def disc_poly(a):
    if len(a)<=2: return [1]
    A,B,C=a[:3]
    if len(a)==3:
        terms=[(1,(B,B)),(-4,(A,C))]
    else:
        D=a[3]
        terms=[(1,(B,B,C,C)),(-4,(A,C,C,C)),(-4,(B,B,B,D)),
               (-27,(A,A,D,D)),(18,(A,B,C,D))]
    out=[0]*(1+max(sum(len(y)-1 for y in fs) for _,fs in terms))
    for c,fs in terms:
        v=[c]
        for g in fs:
            w=[0]*(len(v)+len(g)-1)
            for i,x in enumerate(v):
                for j,y in enumerate(g): w[i+j]+=x*y
            v=w
        for i,x in enumerate(v): out[i]+=x
    return out

start=monotonic()
for q in (2,3,4):
    ambient=Ambient(q)
    ranks=Counter(); bad=[]; outside=0; best=None; best_s=None
    for s in combinations_with_replacement(range(q+1),3):
        f,r,p=ambient.flags(s)
        G=lift(f,r); d=r//2
        # The full set of points can have rank below six: use the unique
        # maximal spanned space, not the top of the ambient geometry.
        ranks[r]+=1; outside+=sum(s)>=q
        a=[[sum(comb(i,k)*q**(i-k)*G[i][j] for i in range(k,r+1))
            for k in range(r+1)] for j in range(d+1)]
        g=[row[0] for row in a]; J=G[-1]
        sj=sturm(J); sq=sturm(g)
        delta=disc_poly(a)
        cert=all(min(v)>=0 and v[0]>0 for v in a+[delta])
        if sj!=(d,0,d,0) or sq!=(d,0,d,0) or not cert:
            bad.append((s,r,sj,sq,cert))
            print("exception",q,bad[-1],J,g,flush=True)
        if d==3:
            score=Fraction(delta[0],g[1]**2*g[2]**2)
            if best is None or score<best: best,best_s=score,s
        if s==(q-1,)*3:
            print("q",q,"sizes",s,"actual rank",r,"points",p,"base full flags",f[-1],
                  "J",J,"Q=q",g,"Sturm",sj,sq,flush=True)
    print("q",q,"triples",sum(ranks.values()),"outside simplex",outside,"rank histogram",dict(ranks),
          "uncertified",bad,"minimum rank-six normalized discriminant at Q=q",str(best),best_s,
          "elapsed",round(monotonic()-start,1),flush=True)
    del ambient
```
