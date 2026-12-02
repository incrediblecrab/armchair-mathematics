```python
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import comb
from time import monotonic
import numpy as np
import sympy as sp

# Outside sum(s_i)<q, a subspace not contained in any one deleted
# hyperplane need not be spanned by surviving points. Test the actual
# cone even there, using the full ambient subspace lattice in small fields.
class Ambient:
    def __init__(self,q):
        self.q=q
        if q==4:
            def prod(a,b):
                z=0
                while b:
                    if b&1: z^=a
                    b>>=1; a<<=1
                    if a&4: a^=7
                return z
            self.plus=np.array([[a^b for b in range(q)] for a in range(q)],np.uint8)
            self.times=np.array([[prod(a,b) for b in range(q)] for a in range(q)],np.uint8)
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
                            if c[i]:
                                v=self.plus[v,self.times[c[i],a[t][j]]]
                            z+=np.asarray(v,dtype=np.int32)*q**l
                        edge[off:off+n,cidx]=z
                        cidx+=1
                assert cidx==edge.shape[1]
            self.edges.append(edge)
        assert np.all(self.edges[1]==0)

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
            # A k-space is spanned iff at least two distinct hyperplanes
            # in it are spanned. This uses no covering-number assumption.
            active.append(self.above(active[-1],k)>=2)
        assert active[6][0]
        f=[0]*32; f[0]=1
        def extend(i,mask,v):
            for k in range(i+1,6):
                v=self.above(v,k)
                den=(q**(k-i)-1)//(q-1)
                assert np.all(v%den==0)
                v//=den
                m=mask|(1<<(k-1))
                u=v*active[k]
                f[m]=int(u.sum())
                if k<5: extend(k,m,u)
        extend(0,0,np.ones(1,dtype=np.int64))
        return f

def gamma(f,r,aug):
    b=f[:]
    for j in range(r-1):
        for m in range(1<<(r-1)):
            if m>>j&1: b[m]-=b[m^(1<<j)]
    g=[0]*((r if aug else r-1)//2+1)
    for S in range(1<<(r-1 if aug else r-2)):
        if not S&(S<<1): g[S.bit_count()]+=b[(len(b)-1)^S]
    return g

def lift(f):
    b=[[0]*64 for k in range(7)]
    for m in range(64):
        R=[j+1 for j in range(6) if m>>j&1]
        for i in range(len(R)+1):
            ranks=set(R[:i])|{u-1 for u in R[i:]}
            s=sum(1<<(j-1) for j in ranks if 0<j<6)
            b[R[i-1] if i else 0][m]+=f[s]
    G=[gamma(a,7,False) for a in b]
    assert G[-1]==gamma(f,6,True)
    return G

def at(G,Q):
    return [sum(c*Q**i for i,c in enumerate(v)) for v in zip(*G)]

def disc(g):
    a,b,c,d=g
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

def sturm(g):
    p=sp.Poly.from_list(g[::-1],sp.Symbol("t"),domain=sp.QQ)
    s=p.sqf_part().sturm()
    def var(a):
        u=[x>0 for x in a if x]
        return sum(x!=y for x,y in zip(u,u[1:]))
    return (p.gcd(p.diff()).degree(),
            var([z.LC()*(-1)**z.degree() for z in s]),var([z.TC() for z in s]))

def diff_positive(v):
    assert v[0]>0
    while v:
        if v[0]<0: return False
        v=[b-a for a,b in zip(v,v[1:])]
    return True

start=monotonic()
for q in (2,3,4):
    ambient=Ambient(q)
    print("q",q,"ambient ranks",ambient.dims,flush=True)
    total=outside=bad=0; best=None; best_s=None
    for s in combinations_with_replacement(range(q),3):
        f=ambient.flags(s)
        G=lift(f)
        g=at(G,q); J=G[-1]
        sj=sturm(J); sq=sturm(g)
        if sj!=(0,3,0) or sq!=(0,3,0):
            print("root exception",q,s,"J",J,sj,"Q=q",g,sq,flush=True)
        sampled=[at(G,q+i) for i in range(25)]
        cert=(all(diff_positive([h[j] for h in sampled[:7]]) for j in range(4))
              and disc(g)>0 and diff_positive([disc(h) for h in sampled]))
        if not cert or sj!=(0,3,0) or sq!=(0,3,0):
            bad+=1
            print("not uniformly certified",q,s,flush=True)
        total+=1; outside+=sum(s)>=q
        delta=Fraction(disc(g),g[1]**2*g[2]**2)
        if best is None or delta<best: best,best_s=delta,s
        if s==(q-1,)*3:
            print("two surviving directions per plane",s,"points",f[1],
                  "base full flags",f[-1],"J",J,"Q=q",g,"Sturm",sj,sq,flush=True)
    print("q",q,"total",total,"outside simplex",outside,"uncertified",bad,
          "minimum finite normalized discriminant",str(best),"at",best_s,
          "elapsed",round(monotonic()-start,1),flush=True)
    del ambient
```
