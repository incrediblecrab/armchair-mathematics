```python
import itertools as it
import math
import time
from collections import Counter
from fractions import Fraction
from functools import lru_cache

import numpy as np
from scipy.sparse import csr_matrix

start = time.monotonic()
Q = 9
# a+bu is encoded as a+3b, with u^2=-1.
add = [[(x%3+y%3)%3 + 3*((x//3+y//3)%3) for y in range(Q)] for x in range(Q)]
mul = [[(x%3*(y%3)-x//3*(y//3))%3 + 3*((x%3*(y//3)+x//3*(y%3))%3)
        for y in range(Q)] for x in range(Q)]
inv = [0]+[mul[x].index(1) for x in range(1,Q)]
def power(x,n):
    a=1
    for _ in range(n): a=mul[x][a]
    return a
z=next(x for x in range(2,9) if len({power(x,k) for k in range(8)})==8)
P=[v for v in it.product(range(9),repeat=3) if next((x for x in v if x),0)==1]
index={v:i for i,v in enumerate(P)}
def norm(v):
    c=inv[next(x for x in v if x)]
    return tuple(mul[c][x] for x in v)
def perm(fun):
    a=[index[norm(fun(*v))] for v in P]
    assert len(set(a))==91
    return a
def bits(m):
    while m:
        t=m&-m
        yield t.bit_length()-1
        m^=t
lines=[sum(1<<i for i,(a,b,c) in enumerate(P)
           if add[add[mul[a][d]][mul[b][e]]][mul[c][f]]==0) for d,e,f in P]
assert len(set(lines))==91 and all(m.bit_count()==10 for m in lines)

def group(kind):
    frob=lambda a,b,c:tuple(power(x,3) for x in (a,b,c))
    if kind=="B":
        base=sum(1<<i for i,v in enumerate(P) if max(v)<3)
        fs=[lambda a,b,c:(b,c,a),lambda a,b,c:(b,a,c),
            lambda a,b,c:(add[a][b],b,c),lambda a,b,c:(mul[2][a],b,c),frob]
    else:
        base=sum(1<<i for i,(a,b,c) in enumerate(P) if mul[a][c]==mul[b][b])
        fs=[lambda a,b,c:(add[add[a][mul[2][b]]][c],add[b][c],c),
            lambda a,b,c:(mul[mul[z][z]][a],mul[z][b],c),lambda a,b,c:(c,b,a),frob]
    gen=np.array([perm(f) for f in fs],np.uint8)
    ident=np.arange(91,dtype=np.uint8)
    queue=[ident]; seen={ident.tobytes()}
    for h in queue:
        for v in gen[:,h]:
            k=v.tobytes()
            if k not in seen:
                seen.add(k); queue.append(v.copy())
    G=np.stack(queue)
    assert len(G)==(11232 if kind=="B" else 1440)
    bp=list(bits(base))
    assert np.all(np.sort(G[:,bp],axis=1)==bp)
    join=np.full((91,91),-1,dtype=np.int16)
    anchors=[]
    for i,m in enumerate(lines):
        a=list(bits(m)); join[np.ix_(a,a)]=i; anchors.append(a[:2])
    s,t=np.array(anchors).T
    return base,G,join[G[:,s],G[:,t]]

def constructions(kind):
    base,G,L=group(kind)
    cases={}; counts=[]
    rows=np.arange(len(G))
    for k in range(3):
        seen=set(); n=0
        for choice in it.combinations(range(91),k):
            if choice in seen: continue
            if k:
                ims=np.sort(L[:,choice],axis=1)
                orb={tuple(map(int,v)) for v in np.unique(ims,axis=0)}
                fixed=rows[np.all(ims==choice,axis=1)]
            else: orb={()}; fixed=rows
            assert len(orb)*len(fixed)==len(G) and seen.isdisjoint(orb)
            seen.update(orb); n+=1
            D=base
            for j in choice: D|=lines[j]
            def register(m,toggle,sub):
                if m in cases: return
                covered=set(); marks=[]
                for i in bits(m):
                    if i in covered: continue
                    op=set(map(int,G[sub,i]))
                    assert covered.isdisjoint(op)
                    covered.update(op); marks.append(i)
                assert covered==set(bits(m))
                cases[m]=(kind,choice,toggle,marks)
            register(D,None,fixed)
            used=set()
            for i in range(91):
                if i in used: continue
                imgs=G[fixed,i]; op=set(map(int,imgs))
                assert used.isdisjoint(op)
                used.update(op)
                sub=fixed[imgs==i]
                assert len(sub)*len(op)==len(fixed)
                register(D^(1<<i),i,sub)
            assert len(used)==91
        assert len(seen)==math.comb(91,k)
        counts.append(n)
    print(kind,"seed orbits by line count",counts,"D tested",len(cases),
          "contraction representatives",sum(len(v[-1]) for v in cases.values()),flush=True)
    return cases

def key(B):
    n,k,d=B.shape
    return B.reshape(n,k*d) @ (np.int64(3)**np.arange(k*d,dtype=np.int64))
@lru_cache(None)
def spaces(n,k):
    blocks=[]
    for piv in it.combinations(range(n),k):
        free=[(i,j) for i,p in enumerate(piv) for j in range(p+1,n) if j not in piv]
        N=3**len(free)
        a=np.zeros((N,k,n),np.int8)
        a[:,np.arange(k),list(piv)]=1
        t=np.arange(N)
        for i,j in free:
            a[:,i,j]=t%3; t=t//3
        blocks.append(a)
    a=np.concatenate(blocks)
    return a[np.argsort(key(a))]
def rref(B):
    B=B.copy()
    N,k,n=B.shape
    h=np.zeros(N,np.intp)
    for j in range(n):
        live=(np.arange(k)[None,:]>=h[:,None]) & (B[:,:,j]!=0)
        s=np.flatnonzero(live.any(axis=1))
        if not len(s): continue
        i=h[s]; p=live[s].argmax(axis=1)
        B[s,i],B[s,p]=B[s,p].copy(),B[s,i].copy()
        v=B[s,i]*B[s,i,j,None]%3
        B[s]=(B[s]-B[s,:,j,None]*v[:,None,:])%3
        B[s,i]=v; h[s]+=1
    assert np.all(h==k)
    return B

class Ambient:
    def __init__(self):
        self.size={0:np.array([1])}; self.up={}; self.down={}
        rep={}; keys={}; orbit={}; basis={}
        for k in range(1,6):
            B=basis[k]=spaces(6,k); K=keys[k]=key(B)
            t=np.array(mul[z],np.int8)[B[:,:,::2]+3*B[:,:,1::2]]
            C=np.empty_like(B); C[:,:,::2]=t%3; C[:,:,1::2]=t//3
            dest=key(rref(C)); p=np.searchsorted(K,dest)
            assert np.array_equal(K[p],dest)
            ids=np.arange(len(B)); low=ids.copy(); cur=ids
            for _ in range(4):
                cur=p[cur]; low=np.minimum(low,cur)
            assert np.array_equal(cur,ids)
            R,orb,sz=np.unique(low,return_inverse=True,return_counts=True)
            rep[k]=R; orbit[k]=orb.ravel(); self.size[k]=sz
        self.labels=[index[norm([a+3*b for a,b in zip(row[::2],row[1::2])])]
                     for row in basis[1][rep[1],0,:].tolist()]
        assert sorted(self.labels)==list(range(91))
        self.loc={p:i for i,p in enumerate(self.labels)}
        for k in range(1,6):
            self.up[0,k]=csr_matrix(self.size[k][None,:].astype(np.int32))
            W=basis[k][rep[k]]
            for j in range(1,k):
                U=spaces(k,j); mats=[]
                for lo in range(0,len(W),80):
                    prod=(U[None,:,:,:] @ W[lo:lo+80,None,:,:])%3
                    dest=key(prod.reshape(-1,j,6))
                    ix=np.searchsorted(keys[j],dest)
                    assert np.array_equal(keys[j][ix],dest)
                    mats.append(orbit[j][ix])
                cols=np.concatenate(mats).astype(np.int32)
                rows=np.repeat(np.arange(len(W),dtype=np.int32),len(U))
                M=csr_matrix((np.ones(len(cols),np.int32),(rows,cols)),shape=(len(W),len(rep[j])))
                if j==k-1: self.down[k]=M
                co=M.tocoo()
                val=co.data*self.size[k][co.row]; den=self.size[j][co.col]
                assert np.all(val%den==0)
                self.up[j,k]=csr_matrix(((val//den).astype(np.int32),(co.col,co.row)),shape=M.shape[::-1])
    def flags(self,D):
        active={1:np.array([D>>i&1 for i in self.labels],np.int32)}
        for k in range(2,6):
            active[k]=(self.down[k]@active[k-1]>=2).astype(np.int32)
        assert self.size[5]@active[5]>=2
        U={}
        for j in range(5,-1,-1):
            a=np.ones((len(self.size[j]),1<<(5-j)),np.int32)
            for k in range(j+1,6):
                b=1<<(k-j-1)
                a[:,b::2*b]=self.up[j,k]@U[k]
            U[j]=a*active[j][:,None] if j else a
        return U[0][0],U[1]

@lru_cache(maxsize=30000)
def stats(f):
    r=len(f).bit_length()
    h=list(f)
    for j in range(r-1):
        for m in range(1<<(r-1)):
            if m>>j&1: h[m]-=h[m^(1<<j)]
    assert min(h)>=0
    full=len(h)-1; A=h[full]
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
        self.minima={}; self.count=0; self.fails=Counter()
    def add(self,D,desc,p,f):
        A,B,bb,g1,g2,d=stats(tuple(map(int,f)))
        assert min(A,g1,g2)>0
        self.count+=1
        self.fails["nonpositive disc"]+=d<=0
        self.fails["negative disc"]+=d<0
        self.fails["non-strict pair"]+=any(B[i]*B[j]<=A*v for (i,j),v in bb.items())
        if d<0:
            print("CANDIDATE",hex(D),desc,p,"point coordinates",P[p] if p is not None else None,
                  "gamma",(A,g1,g2),"disc",d,flush=True)
        vals={"disc":d,"disc/A^2":Fraction(d,A*A),"disc/g1^2":Fraction(d,g1*g1)}
        vals.update({ij:Fraction(B[ij[0]]*B[ij[1]],A*v) for ij,v in bb.items()})
        for label,v in vals.items():
            if label not in self.minima or v<self.minima[label][0]:
                self.minima[label]=(v,(desc,p,hex(D)),(A,g1,g2),tuple(B.values()),tuple(bb.values()))
    def show(self,name):
        print(name,"tested",self.count,"diagnostics",dict(self.fails))
        for k,(v,w,g,B,bb) in self.minima.items():
            print(k,str(v),"witness",w,"gamma",g)
            if k=="disc": print("  B_i",B,"B_ij lex",bb)
        print(flush=True)

cases={kind:constructions(kind) for kind in ("B","C")}
amb=Ambient()
print("ambient scalar orbits",[len(amb.size[j]) for j in range(6)],
      "setup seconds",round(time.monotonic()-start,2),flush=True)
f,marked=amb.flags((1<<91)-1)
assert int(f[-1])==math.prod((3**j-1)//2 for j in range(1,7))
assert stats(tuple(map(int,f)))[0]==3**15
assert stats(tuple(map(int,marked[0])))[0]==3**10
for kind,cs in cases.items():
    six=Summary(); five=Summary()
    for D,(name,choice,toggle,marks) in cs.items():
        f,marked=amb.flags(D)
        desc=(name,choice,toggle)
        six.add(D,desc,None,f)
        for p in marks: five.add(D,desc,p,marked[amb.loc[p]])
    six.show(kind+" rank six")
    five.show(kind+" contracted rank five")
print("seconds",round(time.monotonic()-start,2))
```
