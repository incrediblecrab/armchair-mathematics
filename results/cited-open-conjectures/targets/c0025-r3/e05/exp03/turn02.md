```python
from pathlib import Path
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup
from collections import Counter
from fractions import Fraction
from itertools import accumulate
import time

out = Path("suzuki-jmgahkm9")
A = np.load(out/"A.npy")
N = np.flatnonzero(A[0])
B = A[np.ix_(N,N)]
rng = np.random.default_rng(20261202)
helper = r'''
import numpy as np
from math import lcm
from sympy.combinatorics import Permutation, PermutationGroup

def chain(gs):
    P=PermutationGroup([Permutation(g.tolist()) for g in gs])
    beta=P.base
    T=[np.array([p.array_form for p in tr.values()],dtype=np.int16)
       for tr in P.basic_transversals]
    return np.array(beta),T

def make_simple(aut,order,rng):
    n=len(aut[0]); e=np.arange(n,dtype=np.int16)
    def word():
        p=e
        for j in rng.integers(len(aut),size=22): p=p[aut[j]]
        return p
    gens=[]
    for i in range(12):
        a,b=word(),word()
        gens.append(a[b[np.argsort(a)[np.argsort(b)]]].astype(np.int16))
        if i>=1:
            beta,T=chain(gens)
            if np.prod([len(t) for t in T],dtype=object)==order:
                return np.array(gens),beta,T
    raise RuntimeError("derived group not generated")

def cycles(x):
    n=len(x); seen=set(); cs=[]; loc=np.empty(n,dtype=np.int16)
    for i in range(n):
        if i in seen: continue
        a=[]; u=i
        while u not in seen:
            seen.add(u); a.append(u); u=int(x[u])
        cs.append(a); loc[a]=len(a)
    return cs,loc

def signature(x,A,cs,loc):
    # For each cycle record counts of adjacent pairs at every cyclic offset.
    from collections import Counter
    cc=Counter()
    for c in cs:
        v=np.array(c)
        cc[(len(c),tuple(A[v,np.roll(v,j)].sum().item() for j in range(1,len(c)//2+1)))]+=1
    return tuple(sorted(cc.items()))

class Engine:
    def __init__(self,beta,T):
        self.b=list(map(int,beta)); self.T=T; self.n=T[0].shape[1]
        self.e=np.arange(self.n,dtype=np.int16)
        self.inv=[np.argsort(t,axis=1).astype(np.int16) for t in T]
        self.labels=[None]*(len(T)+1)
        L=self.e.copy(); self.labels[-1]=L
        for i in reversed(range(len(T))):
            # Add the transversal to the orbits of the next stabilizer.
            parent=list(range(self.n))
            def root(u):
                while parent[u]!=u:
                    parent[u]=parent[parent[u]]; u=parent[u]
                return u
            for t in T[i]:
                for a,b in zip(L,L[t]):
                    a=root(a); b=root(b)
                    if a!=b: parent[a]=b
            L=np.array([root(z) for z in L],dtype=np.int16)
            self.labels[i]=L
    def conjugators(self,x,y,centralizer=False,return_gens=False):
        if np.array_equal(x,self.e):
            if not np.array_equal(y,self.e): return None
            if centralizer: return int(np.prod([len(t) for t in self.T],dtype=object))
            return self.e
        xc,xl=cycles(x); yc,yl=cycles(y)
        if sorted(map(len,xc))!=sorted(map(len,yc)): return None
        X=[]; Y=[]; src=[]; prior=np.array([],dtype=np.int16)
        for a in self.b:
            c=[a]
            while int(x[c[-1]])!=a: c.append(int(x[c[-1]]))
            c=np.array(c,dtype=np.int16)
            X.append(c)
            yy=[self.e]
            for j in range(1,len(c)): yy.append(y[yy[-1]])
            Y.append(np.array(yy).T)
            src.append(prior)
            prior=np.concatenate([prior,c])
        def solve(i,p,v,targets,first=True):
            if i==len(self.T):
                return p if np.array_equal(p[x],y[p]) else None
            a=self.b[i]; t=self.T[i]; ti=self.inv[i]; lab=self.labels[i+1]
            imgs=p[t[:,a]]
            ok=yl[imgs]==xl[a]
            if len(targets):
                old=v[targets]
                ok &= (lab[ti[:,old]]==lab[src[i]]).all(axis=1)
            new=Y[i][imgs]
            ids=np.arange(len(t))[:,None]
            ok &= (lab[ti[ids,v[new]]]==lab[X[i]]).all(axis=1)
            successes=[]
            for j in np.flatnonzero(ok):
                r=solve(i+1,p[t[j]],ti[j][v],np.concatenate([targets,new[j]]))
                if r is not None:
                    if first: return r
                    successes.append(r)
            return None if first else successes
        if not centralizer: return solve(0,self.e,self.e,np.array([],dtype=np.int16))
        fac=1; generators=[]
        for i in range(len(self.T)):
            hits=solve(i,self.e,self.e,src[i],False)
            assert hits
            fac*=len(hits)
            if return_gens: generators.extend(hits)
        return (fac,generators) if return_gens else fac
'''
(out/"groups.py").write_text(helper)
exec(helper)

for name,X,order in [("J2",B,604800),("G24",A,251596800)]:
    gs,beta,T=make_simple(np.load(out/(name+"aut.npy")),order,rng)
    print(name,"base",beta.tolist(),"orbit sizes",[len(t) for t in T],flush=True)
    np.save(out/(name+"gen.npy"),gs)
    np.savez(out/(name+"chain.npz"),b=beta,**{f"t{i}":t for i,t in enumerate(T)})
    E=Engine(beta,T)
    # Rare small classes are obtained as powers. Different invariant signatures
    # prove nonconjugacy; equal signatures are resolved in the actual simple group.
    reps=[E.e]; cens=[order]; mass=1; sigs={}; seen=Counter()
    start=time.monotonic()
    for trial in range(100000):
        p=E.e
        for t in T: p=p[t[rng.integers(len(t))]]
        cs,loc=cycles(p)
        ordp=lcm(*map(len,cs))
        w=E.e
        for k in range(1,ordp):
            w=w[p]
            # Test all powers initially; retain some inverse/Galois powers later.
            if k!=1 and ordp%k and (trial>100 or k!=ordp-1): continue
            if np.array_equal(w,E.e): continue
            cc,ll=cycles(w)
            # Cheap first-stage key. Avoid re-testing common signatures constantly.
            key=(tuple(sorted(Counter(ll.tolist()).items())),int(X[E.e,w].sum()))
            seen[key]+=1
            if seen[key]>6 and seen[key] & (seen[key]-1): continue
            sig=signature(w,X,cc,ll)
            if any(E.conjugators(w,reps[j]) is not None for j in sigs.get(sig,[])): continue
            c=E.conjugators(w,w,True); assert order%c==0
            sigs.setdefault(sig,[]).append(len(reps))
            reps.append(w.copy()); cens.append(c); mass+=order//c
            print(name,"class",len(reps),"ord",lcm(*map(len,cc)),"centralizer",c,
                  "fix",int((w==E.e).sum()),"unaccounted",order-mass,flush=True)
            assert mass<=order
        if mass==order or time.monotonic()-start>(55 if name=="J2" else 115): break
    np.savez(out/(name+"classes.npz"),p=np.array(reps),c=cens)
    if mass==order:
        zero=[(lcm(*map(len,cycles(p)[0])),c) for p,c in zip(reps,cens) if not np.any(p==E.e)]
        d=sum(order//c for _,c in zero)
        print(name,"all zero classes (order,centralizer)",sorted(zero),"D",d,
              "delta",Fraction(d,order),"margin",325*d-89*order,flush=True)

# The 1,365 long-root groups: conjugate one root involution, then find
# its two central partners. Test the 96-point incidence needed for Suz.
data=np.load(out/"G24classes.npz")
cand=[p for p,c in zip(data["p"],data["c"]) if c==61440 and np.array_equal(p[p],E.e)]
if cand:
    t=cand[0]; orb=[t]; idx={t.tobytes():0}
    invgs=np.argsort(gs,axis=1)
    for x in orb:
        for g,v in zip(gs,invgs):
            y=g[x[v]]; key=y.tobytes()
            if key not in idx: idx[key]=len(orb); orb.append(y)
    assert len(orb)==4095
    R=np.array(orb); np.save(out/"roots.npy",R)
    commuting=np.flatnonzero((R[:,t]==t[R]).all(axis=1))
    partners=[i for i in commuting if i!=0 and (t[R[i]]).tobytes() in idx and
              (R[commuting][:,R[i]]==R[i][R[commuting]]).all()]
    print("root: fixed points",int((t==E.e).sum()),"commuting roots",len(commuting),
          "central partners",partners,flush=True)
    if len(partners)==2:
        block=np.any(R[[0]+partners]==E.e,axis=0)
        blocks=[block]; lookup={block.tobytes():0}
        for z in blocks:
            for v in invgs:
                b=z[v]; key=b.tobytes()
                if key not in lookup: lookup[key]=len(blocks); blocks.append(b)
        F=np.array(blocks,dtype=np.int16)
        np.save(out/"blocks.npy",F)
        print("candidate far-vertex incidence:",F.shape,"block size",int(F[0].sum()),
              "intersection distribution",Counter((F@F[0]).tolist()),flush=True)
else:
    print("long-root involution not found in this run",flush=True)
```
