```python
import numpy as np, sympy as sp, itertools, math
from collections import defaultdict, Counter
from fractions import Fraction as Q
from functools import lru_cache

def cube(n, actions=False):
    x=np.arange(1<<n)
    B=(x[:,None]>>np.arange(n))&1
    w=B.sum(1)
    W=1-2*(w[x[:,None]&x[None,:]]%2)
    if not actions: return x,B,w,W
    perms=np.array([B[:,s]@(1<<np.arange(n)) for s in itertools.permutations(range(n))])
    return x,B,w,W,(perms[:,None,:]^x[None,:,None]).reshape(-1,len(x))

x4,B4,w4,W4,A4=cube(4,True)
x5,B5,w5,W5,A5=cube(5,True)
p4,p5=1<<x4,1<<x5

def five():
    tab=((np.arange(65536)[:,None]>>x4)&1)@W4
    groups=defaultdict(list)
    for c in np.flatnonzero(tab[:,-1]==0):
        groups[tuple(tab[c,w4==3])].append(int(c))
    seen4,seen5=set(),set()
    for c in range(65536):
        if c in seen4 or tab[c,-1]: continue
        orb=((c>>x4)&1)[A4]@p4
        seen4.update(orb); seen4.update(65535-orb)
        for t in groups[tuple(tab[c,w4==3])]:
            u=c|(t<<16)
            if u in seen5: continue
            orb=((u>>x5)&1)[A5]@p5
            seen5.update(orb); seen5.update(2**32-1-orb)
            yield u

def six():
    # A (5+1)-gate is cubic iff both slices are cubic and their cubic parts match.
    R=list(five())
    K=W5[:,w5==3]@(33**np.arange(10))
    keys=[int(((c>>x5)&1)@K) for c in R]
    target=np.unique(keys)
    groups=defaultdict(list)
    trans,stab={},[]
    L=len(A5); inv=np.argsort(A5,axis=1)
    def action(c,ac):
        return ((((int(c)>>A5[ac%L])&1)^((ac//L)[:,None]))@p5)
    for j,c in enumerate(R):
        orb=(((c>>x5)&1)[A5])@p5
        both=np.r_[orb,2**32-1-orb]
        vals,idx=np.unique(both,return_index=True)
        stab.append(np.flatnonzero(both==c))
        trans.update(zip(map(int,vals),map(int,(j<<13)+idx)))
        kk=((vals[:,None]>>x5)&1)@K
        for u,k in zip(vals[np.isin(kk,target)],kk[np.isin(kk,target)]):
            groups[int(k)].append(int(u))
    x,B,_,_=cube(6)
    spl=np.array([[x[B[:,i]==b] for b in (0,1)] for i in range(6)])
    for j,c in enumerate(R):
        pool=set(groups[keys[j]])
        while pool:
            t=pool.pop()
            orb=action(t,stab[j]); pool.difference_update(orb)
            t=int(orb.min())
            F=np.r_[(c>>x5)&1,(t>>x5)&1]
            sl=F[spl]@p5
            if (sl[:,0]==sl[:,1]).any(): continue
            trs=[[trans[int(y)] for y in row] for row in sl]
            if any(tr>>13<j for row in trs for tr in row): continue
            # The canonical pair minimizes (left slice class, right slice code)
            # among every split/orientation sending its left slice to the representative.
            keep=True
            for i,row in enumerate(trs):
                for b,tr in enumerate(row):
                    if tr>>13!=j: continue
                    ac=tr&8191
                    other=int(sl[i,1-b])
                    aligned=int(((((other>>inv[ac%L])&1)^(ac//L)))@p5)
                    if int(action(aligned,stab[j]).min())<t:
                        keep=False; break
                if not keep: break
            if keep: yield c|(t<<32)

G=list(six())
assert len(set(G))==len(G)
print("six-relevant cubic NPN classes:",len(G),flush=True)

m=sp.Symbol("m")
@lru_cache(None)
def roots(c):
    if not any(c): return None
    h=sp.Poly.from_list(list(reversed(c)),gens=m)
    out=[]
    for (a,b),_ in h.intervals(eps=sp.Rational(1,2**32)):
        a,b=Q(a),Q(b)
        if -1<a<=b<1: out.append((a,b))
        else: assert b<=-1 or a>=1
    return out

x,B,w,W=cube(6)
sig=1-2*B
layers=np.stack([w==j for j in range(4)],axis=1)
cols=np.concatenate([B*(w==j)[:,None] for j in (1,2,3)],axis=1)
stats=Counter()
best=Q(0); who=None; weighted=(0,None)
for code in G:
    bit=np.array([(code>>int(i))&1 for i in x])
    V=W@(1-2*bit)
    sup=list(map(int,x[V!=0]))
    assert max(w[sup])==3
    maximal=[s for s in sup if s and not any(s!=t and s&t==s for t in sup)]
    A=B[maximal]
    VV=W*V
    Cs=VV@layers
    Ts=(VV@cols).reshape(64,3,6)
    samples=[]; labels=[]
    for flip in range(64):
        for out in (1,-1):
            c=out*Cs[flip]; c[1]-=64
            rs=roots(tuple(map(int,c)))
            if rs==[]: continue
            T=Ts[flip]*out
            if rs is None:
                stats['identity']+=1
                U=Q(0)
                for u,v,z in sig@T.T:
                    u,v,z=map(int,(u,v,z))
                    U=max(U,Q(u-v+z,64),Q(u+v+z,64))
                    if z<0 and abs(v)<-2*z: U=max(U,(u-Q(v*v,4*z))/64)
                if U>best: best,who=U,(hex(code),flip,out,'identity')
                pts=np.linspace(-.99,.99,45)
            else:
                pts=[]
                u,v,z=[list(map(int,row)) for row in T]
                for a,b in rs:
                    stats['isolated']+=1
                    def bound(h,k):
                        i,j=h.as_integer_ratio(); l,n=k.as_integer_ratio()
                        den=2*j*n
                        return Q(sum(abs(den*e+(i*n+j*l)*f+2*i*l*g)
                                     for e,f,g in zip(u,v,z)),64*den)
                    U=max(bound(a,a),bound(a,b),bound(b,b))
                    if U>best: best,who=U,(hex(code),flip,out,str(a),str(b))
                    pts.append(float((a+b)/2))
            for p in pts:
                samples.append(abs(np.array([1.,p,p*p])@T)/64)
                labels.append((hex(code),flip,out,p))
    if not samples: continue
    g=np.array(samples)
    q=np.tile(A.mean(0),(len(g),1))
    ids=np.arange(len(g))
    # Approximate optimization is only a hit finder. Every lower estimate uses
    # an explicit primal r=g/q and the actual maximum mask cost.
    for it in range(75):
        v=g/q
        E=(g*v).sum(1)
        cost=(v*v)@A.T
        k=cost.argmax(1)
        mc=cost[np.arange(len(k)),k]
        primal=E/np.sqrt(np.maximum(mc,1.e-40))
        idx=int(primal.argmax())
        if primal[idx]>weighted[0]:
            weighted=float(primal[idx]),(labels[ids[idx]],v[idx].tolist(),maximal)
        active=(E>1+1.e-9)&(primal<1+1.e-8)
        if not active.any(): break
        ids,g,q,k=ids[active],g[active],q[active],k[active]
        step=2/(it+3)
        q=(1-step)*q+step*A[k]
print(stats)
print("exact upper bound on unweighted gain",best,"at",who,"square < 3:",best**2<3)
print("largest sampled weighted primal gain",weighted)
```
