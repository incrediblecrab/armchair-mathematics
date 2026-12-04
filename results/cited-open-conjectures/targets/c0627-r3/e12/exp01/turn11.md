```python
from itertools import combinations, combinations_with_replacement, permutations, product, islice
from collections import Counter
from functools import lru_cache
from math import comb
import numpy as np

def space(a):
    w=3**np.arange(a)
    g=(np.arange(3**a)[:,None]//w%3).astype(np.int16)
    return w,g

def rref(X):
    X=np.array(X,dtype=int,ndmin=2)%3
    k=0; piv=[]
    for j in range(X.shape[1]):
        h=next((i for i in range(k,len(X)) if X[i,j]),None)
        if h is None: continue
        X[[k,h]]=X[[h,k]]
        X[k]=X[k]*X[k,j]%3
        t=X[:,j].copy(); t[k]=0
        X=(X-t[:,None]*X[k])%3
        piv.append(j); k+=1
        if k==len(X): break
    return X[:k],piv

def small_marks(a):
    w,g=space(a); Q=len(g); base=[0]+w.tolist()
    perms=list(permutations(range(a)))
    seen=set(); reps=[]
    def orbit(A):
        pts=g[A]; sites=sorted(set(A.tolist()))
        for o in sites:
            U=(pts-g[o])%3
            codes=U@w
            for bs in combinations([b for b in sites if b!=o],a):
                B=(g[list(bs)]-g[o])%3
                if len(rref(B)[1])<a: continue
                inv=np.empty(Q,int); inv[(g@B%3)@w]=np.arange(Q)
                C=g[inv[codes]]
                for s in perms:
                    seen.add(tuple(sorted((C[:,s]@w).tolist())))
    it=combinations_with_replacement(range(Q),7-a)
    tri=list(combinations(range(9),3))
    while batch:=list(islice(it,800)):
        b=np.array(batch)
        v=np.column_stack((np.broadcast_to(base,(len(b),len(base))),
                           b,((-1-g[b].sum(axis=1))%3)@w))
        ok=np.ones(len(v),bool)
        for i,j,k in tri:
            ok&=np.any((g[v[:,i]]+g[v[:,j]]+g[v[:,k]])%3!=0,axis=1)
        for A in v[ok]:
            if tuple(sorted(A.tolist())) not in seen:
                reps.append(A.copy()); orbit(A)
    return reps

def large_marks(a):
    t=7-a; w,g=space(t); q=len(g); pw,_=space(a)
    maps=[]
    for ent in product(range(3),repeat=t*t):
        M=np.array(ent,dtype=int).reshape(t,t)
        if len(rref(M)[1])==t:
            maps.extend(((g@M+b)%3)@w for b in g)
    seen=set(); reps=[]
    for seq in combinations_with_replacement(range(q),9):
        if seq in seen: continue
        U=g[list(seq)].T
        if np.any(U.sum(axis=1)%3): continue
        D=np.vstack((np.ones(9,dtype=int),U))
        R,pi=rref(D)
        if len(pi)!=t+1: continue
        seen.update(tuple(sorted(f[list(seq)])) for f in maps)
        words=np.array(list(product(range(3),repeat=len(D))))@D%3
        if np.any(((words==1).sum(axis=1)==3)&((words==2).sum(axis=1)==0)):
            continue
        free=sorted(set(range(9))-set(pi))
        K=np.zeros((len(free),9),int)
        K[:,free]=np.eye(len(free),dtype=int); K[:,pi]=-R[:,free].T%3
        E=[np.ones(9,dtype=int)]
        for row in K:
            if len(rref(E+[row])[1])>len(E): E.append(row)
        reps.append(np.array(E[1:]).T@pw)
    return reps

@lru_cache(None)
def quotient_forces(n,c,full):
    # Forbid every projected zero h from a complete deletion layer.
    # A zero h in the quotient then lifts using the two marked blocks.
    if any(h%3==0 and n>=h+2*c and
           (c==1 or (c<=3 and h>=9)) for h in full):
        return "quotient EGZ"
    # Olson in C3^c x C_q on every t-term deletion, at every length
    # residue target. The remaining unknowns are the projected counts N_h.
    allowed=[h for h in range(1,n+1) if h not in full]
    R=[]
    for q in (1,3,9):
        for t in range(2*c+q,n+1):
            for alpha in range(q):
                def coef(h):
                    return ((-1)**h*comb(n-h,t-h)%3
                            if h<=t and h%q==alpha else 0)
                R.append([coef(h) for h in allowed]+[coef(0)])
    if R and len(allowed) in rref(R)[1]: return "quotient Olson"
    return "unresolved"

marks={a:(small_marks(a) if a<=4 else large_marks(a)) for a in range(3,7)}
print("affine classes of indexed triple-free zero nines by affine rank",
      {a:len(v) for a,v in marks.items()},flush=True)
stats=Counter(); hard=Counter(); examples={}
for a,aa in marks.items():
    pw,g=space(a); Q=len(g)
    add=np.stack([((g+x)%3)@pw for x in g]).astype(np.int16)
    neg=((-g%3)@pw).astype(np.int16)
    for tag,A in enumerate(aa):
        one=np.zeros((10,Q),bool); one[0,0]=True
        for x in A: one[1:] |= one[:-1][:,add[neg[x]]]
        for s in (1,-1):
            other=one if s==1 else one[:,neg]
            # P[k,j%3] contains the unshifted sums of k terms, j of
            # them taken from the second nine. Translating that mark by
            # v shifts the whole cell by j*v, including when v is external.
            P=np.zeros((19,3,Q),bool)
            for i,j in product(range(10),repeat=2):
                U=np.flatnonzero(one[i]); V=np.flatnonzero(other[j])
                P[i+j,j%3,add[np.ix_(U,V)]]=True
            for external in (False,True):
                b=a+int(external)
                ranks=[r for r in (6,7) if b<r]
                if not ranks: continue
                if external:
                    # In H=<span(A),v>, the three j residues are
                    # three distinct cosets. The representative v=e_{a+1}
                    # suffices for every v outside the flat.
                    fullk=np.all(P,axis=(1,2))[:,None]
                    trip=np.array([P[3,0,0]])
                else:
                    # All Q translations in the flat, not just orbit reps.
                    fullk=np.stack([np.all(D[0][None,:] | D[1][add[neg]] |
                                            D[2][add],axis=1) for D in P])
                    trip=P[3,0,0] | P[3,1,neg] | P[3,2]
                for r in ranks:
                    n=2*r+3; c=r-b
                    for v in range(len(trip)):
                        if trip[v]:
                            stats[r,b,"triple in marks"]+=1; continue
                        full=tuple(h for h in range(3,n+1) if fullk[h-3,v])
                        status=quotient_forces(n,c,full)
                        stats[r,b,status]+=1
                        if status=="unresolved":
                            hard[r,a,external,s,full]+=1
                            examples.setdefault((r,a,external,s,full),
                                                (tag,Q if external else v,A.tolist()))
for r in (6,7):
    print("ambient rank",r,"span-deficient scalar-affine marked pairs",
          {(b,t):z for (rr,b,t),z in sorted(stats.items()) if rr==r},flush=True)
    hh=[(k,z) for k,z in hard.items() if k[0]==r]
    print("unresolved multiplicity",sum(z for k,z in hh),
          "distinct (affine rank,external,sign,full h) signatures",len(hh),
          "most frequent",[(k[1:],z,examples[k]) for k,z in
                           sorted(hh,key=lambda v:-v[1])[:8]],flush=True)
```
