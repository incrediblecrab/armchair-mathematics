```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="spread_chow_", dir="."))
print("WORK", work, flush=True)
src = r'''
import itertools as it
import math
from functools import lru_cache
from fractions import Fraction
import numpy as np
from scipy.sparse import csr_matrix

class Plane:
    def __init__(self,q):
        self.q=q
        Q=self.Q=q*q
        # u^2=u+1 in F4; u^2=-1 in F9. Encode a+bu by a+qb.
        self.add=add=[[((a%q+b%q)%q)+q*((a//q+b//q)%q) for b in range(Q)] for a in range(Q)]
        self.mul=mul=[]
        for x in range(Q):
            a,b=x%q,x//q
            row=[]
            for y in range(Q):
                c,d=y%q,y//q
                row.append((a*c+(1 if q==2 else 2)*b*d)%q+
                           q*((a*d+b*c+(b*d if q==2 else 0))%q))
            mul.append(row)
        self.inv=[0]+[mul[x].index(1) for x in range(1,Q)]
        self.prim=next(t for t in range(2,Q) if len({self.power(t,i) for i in range(Q-1)})==Q-1)
        self.P=[v for v in it.product(range(Q),repeat=3) if next((a for a in v if a),0)==1]
        self.idx={v:i for i,v in enumerate(self.P)}
        self.lines=[sum(1<<i for i,v in enumerate(self.P)
                        if add[add[mul[v[0]][w[0]]][mul[v[1]][w[1]]]][mul[v[2]][w[2]]]==0)
                    for w in self.P]
        assert len(set(self.lines))==len(self.P) and all(t.bit_count()==Q+1 for t in self.lines)
    def power(self,t,i):
        v=1
        for _ in range(i): v=self.mul[v][t]
        return v
    def norm(self,v):
        h=self.inv[next(a for a in v if a)]
        return tuple(self.mul[h][a] for a in v)
    def perm(self,fun):
        p=[self.idx[self.norm(fun(*v))] for v in self.P]
        assert len(set(p))==len(p)
        return p
    def gens(self):
        return [self.perm(fun) for fun in (
            lambda a,b,c:(b,c,a),lambda a,b,c:(b,a,c),
            lambda a,b,c:(self.add[a][b],b,c),
            lambda a,b,c:(self.mul[self.prim][a],b,c),
            lambda a,b,c:tuple(self.power(x,self.q) for x in (a,b,c)))]
    def spanning(self,m):
        return not any((m&l)==m for l in self.lines)

def binary_orbits(F):
    n=len(F.P)
    gens=[]
    for p in F.gens():
        gens.append([np.array([sum(1<<p[off+i] for i in range(7) if x>>i&1)
                               for x in range(128)],dtype=np.int32) for off in (0,7,14)])
    seen=np.zeros(1<<n,dtype=bool)
    for seed in range(1<<n):
        if seen[seed]: continue
        seen[seed]=True
        a=np.array([seed],dtype=np.int32)
        count=1
        while len(a):
            b=np.unique(np.concatenate([t[0][a&127]|t[1][a>>7&127]|t[2][a>>14] for t in gens]))
            a=b[~seen[b]]
            seen[a]=True
            count+=len(a)
        yield seed,count

def key(B,q):
    n,k,d=B.shape
    return B.reshape(n,k*d) @ (np.int64(q)**np.arange(k*d,dtype=np.int64))

@lru_cache(None)
def subspaces(q,n,k):
    blocks=[]
    for piv in it.combinations(range(n),k):
        free=[(i,j) for i,p in enumerate(piv) for j in range(p+1,n) if j not in piv]
        N=q**len(free)
        a=np.zeros((N,k,n),np.int8)
        a[:,np.arange(k),list(piv)]=1
        t=np.arange(N)
        for i,j in free:
            a[:,i,j]=t%q
            t=t//q
        blocks.append(a)
    a=np.concatenate(blocks)
    return a[np.argsort(key(a,q))]

def rref(B,q):
    B=B.copy()
    N,k,n=B.shape
    h=np.zeros(N,np.intp)
    rows=np.arange(k)
    for j in range(n):
        live=(rows[None,:]>=h[:,None]) & (B[:,:,j]!=0)
        s=np.flatnonzero(live.any(axis=1))
        if not len(s): continue
        i=h[s]; p=live[s].argmax(axis=1)
        B[s,i],B[s,p]=B[s,p].copy(),B[s,i].copy()
        v=B[s,i]*B[s,i,j,None]%q
        B[s]=(B[s]-B[s,:,j,None]*v[:,None,:])%q
        B[s,i]=v
        h[s]+=1
    assert np.all(h==k)
    return B

class Ambient:
    def __init__(self,F):
        self.F=F
        q=F.q
        self.rep={}; self.size={}; self.up={}; self.down={}
        keys={}; orbit={}; basis={}
        for k in range(1,6):
            B=basis[k]=subspaces(q,6,k)
            K=keys[k]=key(B,q)
            t=np.array(F.mul[F.prim],np.int8)[B[:,:,::2]+q*B[:,:,1::2]]
            C=np.empty_like(B); C[:,:,::2]=t%q; C[:,:,1::2]=t//q
            dest=key(rref(C,q),q)
            perm=np.searchsorted(K,dest)
            assert np.array_equal(K[perm],dest)
            ids=np.arange(len(B))
            low=ids.copy(); cur=ids
            for _ in range(q+1):
                cur=perm[cur]; low=np.minimum(low,cur)
            assert np.array_equal(cur,ids)
            R,orb,sz=np.unique(low,return_inverse=True,return_counts=True)
            self.rep[k]=R; orbit[k]=orb; self.size[k]=sz
        self.size[0]=np.array([1])
        self.labels=[]
        for row in basis[1][self.rep[1],0,:].tolist():
            self.labels.append(F.idx[F.norm([a+q*b for a,b in zip(row[::2],row[1::2])])])
        assert sorted(self.labels)==list(range(len(F.P)))
        for k in range(1,6):
            self.up[0,k]=csr_matrix(self.size[k][None,:].astype(np.int32))
            W=basis[k][self.rep[k]]
            for j in range(1,k):
                U=subspaces(q,k,j)
                mats=[]
                for lo in range(0,len(W),80):
                    prod=(U[None,:,:,:] @ W[lo:lo+80,None,:,:])%q
                    dest=key(prod.reshape(-1,j,6),q)
                    idx=np.searchsorted(keys[j],dest)
                    assert np.array_equal(keys[j][idx],dest)
                    mats.append(orbit[j][idx])
                cols=np.concatenate(mats).astype(np.int32)
                rows=np.repeat(np.arange(len(W),dtype=np.int32),len(U))
                M=csr_matrix((np.ones(len(cols),np.int32),(rows,cols)),shape=(len(W),len(self.rep[j])))
                if j==k-1: self.down[k]=M
                co=M.tocoo()
                val=co.data*self.size[k][co.row]
                den=self.size[j][co.col]
                assert np.all(val%den==0)
                self.up[j,k]=csr_matrix(((val//den).astype(np.int32),(co.col,co.row)),shape=M.shape[::-1])
    def flags(self,D):
        # A k-space is spanned by retained points iff it contains two distinct
        # spanned (k-1)-spaces. A flat is indexed by its unique ambient span.
        active={1:np.array([D>>i&1 for i in self.labels],dtype=np.int32)}
        for k in range(2,6):
            active[k]=(self.down[k]@active[k-1]>=2).astype(np.int32)
        # Each column counts chains on the specified subset of upper ranks.
        U={}
        for j in range(5,-1,-1):
            a=np.ones((len(self.size[j]),1<<(5-j)),np.int32)
            for k in range(j+1,6):
                b=1<<(k-j-1)
                a[:,b::2*b]=self.up[j,k]@U[k]
            U[j]=a*active[j][:,None] if j else a
        return U[0][0],[(i,a) for i,a in zip(self.labels,U[1]) if D>>i&1]

def stats(f):
    r=(len(f)).bit_length()
    h=list(map(int,f))
    for j in range(r-1):
        for m in range(1<<(r-1)):
            if m>>j&1: h[m]-=h[m^(1<<j)]
    assert min(h)>=0
    full=len(h)-1
    A=h[full]
    w={i:h[full^(1<<(i-1))] for i in range(1,r)}
    B={i:A+x for i,x in w.items()}
    bij={}; g2=0
    for i,j in it.combinations(w,2):
        u=h[full^(1<<(i-1))^(1<<(j-1))]
        bij[i,j]=A+w[i]+w[j]+u
        if j<=r-2 and j>=i+2: g2+=u
    g1=sum(w[i] for i in range(1,r-1))
    return A,B,bij,g1,g2,g1*g1-4*A*g2

class Summary:
    def __init__(self):
        self.minima={}; self.count=0; self.fail=0; self.pairfail=0; self.bad=[]
    def add(self,D,p,f):
        A,B,bb,g1,g2,disc=stats(f)
        assert min(A,g1,g2)>0
        self.count+=1
        if disc<0: self.fail+=1; self.bad.append((D,p,A,g1,g2,disc))
        self.pairfail+=any(B[i]*B[j]<A*b for (i,j),b in bb.items())
        vals={"disc":disc,"disc/A^2":Fraction(disc,A*A),"disc/g1^2":Fraction(disc,g1*g1)}
        vals.update({ij:Fraction(B[ij[0]]*B[ij[1]],A*v) for ij,v in bb.items()})
        for label,v in vals.items():
            if label not in self.minima or v<self.minima[label][0]:
                self.minima[label]=(v,D,p,(A,g1,g2))
    def show(self,name):
        print(name,"tested",self.count,"negative disc",self.fail,"failed any proper pair",self.pairfail)
        for k,(v,D,p,g) in self.minima.items():
            print(k,str(v),"Dmask",hex(D),"p",p,"gamma",g)
        if self.bad: print("NEGATIVE",self.bad[:3])

def binary():
    F=Plane(2); amb=Ambient(F)
    six=Summary(); five=Summary()
    bysize=[[0,0] for _ in range(22)]
    for D,n in binary_orbits(F):
        if not F.spanning(D): continue
        s=D.bit_count(); bysize[s][0]+=1; bysize[s][1]+=n
        f,marks=amb.flags(D)
        six.add(D,None,f)
        for p,a in marks: five.add(D,p,a)
    for k,(_,n) in enumerate(bysize):
        expected=0 if k<=1 else math.comb(21,k)-21*math.comb(5,k)
        assert n==expected,(k,n,expected)
    print("spanning orbit and subset counts by size",bysize)
    print("TOTAL",[sum(z) for z in zip(*bysize)])
    six.show("binary rank six"); five.show("binary point contractions (one per spread line, before stabilizer reduction)")
'''
(work/"spread.py").write_text(src)
exec(compile(src,str(work/"spread.py"),"exec"))
binary()
```
