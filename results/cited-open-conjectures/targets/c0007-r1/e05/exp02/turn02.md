```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[v] = "1"
import itertools as I, math, collections, time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from fractions import Fraction

# A primal shortcut: if the six-mask law is invariant under every permutation,
# matching unordered outsider-pair moments by actual populations of 21 integers
# suffices even for gap-sensitive cuts (shuffle the population and four roots).
# Restrict support for this test only, never for a claimed lower bound.
p = list(I.combinations(range(6),2))
def eb(i,j): return 1 << p.index(tuple(sorted((i,j))))
fives = [sum(eb(i,j) for i,j in I.combinations(s,2)) for s in I.combinations(range(6),5)]
paths = {sum(eb(i,j) for i,j in zip(s,s[1:])) for s in I.permutations(range(6))}
pm = sorted(paths)
def haspath(m): return any(m&t==t for t in pm)
def orbit(m):
    es = [ij for h,ij in enumerate(p) if m>>h&1]
    return {sum(eb(s[i],s[j]) for i,j in es) for s in I.permutations(range(6))}
p4 = list(I.combinations(range(4),2))
root_aut = {}
for r in range(64):
    def image(r,s):
        return sum(1<<p4.index(tuple(sorted((s[i],s[j])))) for h,(i,j) in enumerate(p4) if r>>h&1)
    iso = [(image(r,s),s) for s in I.permutations(range(4))]
    if r==min(x for x,_ in iso):
        root_aut[r]=[s for x,s in iso if x==r]
def flagperm(i,s):
    return sum(((i>>j)&1)<<s[j] for j in range(4))
klass={}
for r,aut in root_aut.items():
    for i in range(16):
        for j in range(i,16):
            klass[r,i,j] = (r,*min(tuple(sorted((flagperm(i,s),flagperm(j,s)))) for s in aut))
orbits=[]
visited=set()
for m in range(32768):
    if m in visited or not all(m&t for t in fives): continue
    o=orbit(m); visited.update(o)
    if haspath(m): continue
    cluster=not any(sum(bool(m&eb(i,j)) for i,j in I.combinations(s,2))==2
                    for s in I.combinations(range(6),3))
    c=collections.Counter()
    for u in o:
        r=sum(bool(u&eb(i,j))<<h for h,(i,j) in enumerate(p4))
        if r not in root_aut: continue
        i,j=sorted(sum(bool(u&eb(a,b))<<a for a in range(4)) for b in (4,5))
        c[klass[r,i,j]]+=1
    orbits.append((m,len(o),c,cluster))
print("unordered P6-free, red-K5-free orbits",len(orbits),"cluster orbits",sum(g[3] for g in orbits),flush=True)

def run(cluster_only,limit):
    G=[g for g in orbits if not cluster_only or g[3]]
    keys=sorted(set.union(*(set(c) for _,_,c,_ in G)))
    keyid={k:h+1 for h,k in enumerate(keys)}
    rr=[]; cc=[]; dd=[]; names=[]
    def column(name, vals):
        j=len(names); names.append(name)
        for k,v in vals.items():
            if v: rr.append(k);cc.append(j);dd.append(v)
    # Use integer orbit weights and population weights. Equations:
    # 210 * histogram pair mass = sum_X weight(X) * pair counts(X).
    for m,sz,c,_ in G:
        column(m,{0:sz,**{keyid[k]:210*n for k,n in c.items()}})
    for r,aut in root_aut.items():
        good={(i,j) for i in range(16) for j in range(i,16) if klass[r,i,j] in keyid}
        active=sorted({h for ij in good for h in ij})
        seen=set()
        perms=[[flagperm(i,s) for i in range(16)] for s in aut]
        def emit(s,x):
            canon=min(tuple(sorted((perm[i],a) for i,a in zip(s,x))) for perm in perms)
            if canon in seen:return
            seen.add(canon); c=collections.Counter()
            for h,(i,a) in enumerate(canon):
                if a>=2:c[keyid[klass[r,i,i]]]-=a*(a-1)//2
                for j,b in canon[h+1:]:c[keyid[klass[r,i,j]]]-=a*b
            column((r,canon),c)
        for h in range(1,min(limit,len(active))+1):
            for s in I.combinations(active,h):
                if any((i,j) not in good for i,j in I.combinations(s,2)): continue
                if tuple((i,1) for i in s)!=min(tuple(sorted((perm[i],1) for i in s)) for perm in perms): continue
                repeat=[i for i in range(h) if (s[i],s[i]) in good]
                if not repeat:continue
                for bars in I.combinations(range(21-h+len(repeat)-1),len(repeat)-1):
                    gaps=[b-a-1 for a,b in zip((-1,)+bars,bars+(21-h+len(repeat)-1,))]
                    x=[1]*h
                    for i,t in zip(repeat,gaps):x[i]+=t
                    assert sum(x)==21
                    emit(s,x)
        if len(names)>180000:
            print("column budget",len(names),flush=True);return
    A=coo_matrix((dd,(rr,cc)),shape=(1+len(keys),len(names))).tocsc()
    obj=np.zeros(len(names))
    for j,(m,sz,c,_) in enumerate(G): obj[j]=20*m.bit_count()*sz
    rhs=np.zeros(A.shape[0]);rhs[0]=1
    z=linprog(obj,A_eq=A,b_eq=rhs,bounds=(0,None),method="highs",options={"time_limit":36})
    print("cluster",cluster_only,"max support",limit,"matrix",A.shape,"status",z.message,flush=True)
    if not z.success:return
    nz=np.flatnonzero(z.x>1e-12)
    print("edges",z.fun,"support",len(nz),flush=True)
    # Recover the exact basic solution on its proposed support.
    from sympy.polys.matrices import DomainMatrix
    import sympy as sp
    aug=np.column_stack((A[:,nz].toarray(),rhs.astype(np.int64))).astype(np.int64)
    mat=DomainMatrix.from_Matrix(sp.Matrix(aug))
    red,den,piv=mat.rref_den()
    if tuple(piv)!=tuple(range(len(nz))):
        print("recovery failed: pivots",len(piv));return
    dm=red.to_Matrix()
    xx=[Fraction(int(dm[h,-1]),int(den)) for h in range(len(nz))]
    assert min(xx)>=0
    assert all(sum(int(aug[i,j])*xx[j] for j in range(len(nz)))==int(aug[i,-1]) for i in range(len(rhs)))
    opt=sum(int(obj[j])*v for j,v in zip(nz,xx))
    print("EXACT feasible edge objective",opt,"orbit histogram (representative, total probability)",
          [(names[j],str(v*G[j][1])) for j,v in zip(nz,xx) if j<len(G)],flush=True)
    if opt<=90:
        print("exact population-law certificate",
              [(names[j],str(v)) for j,v in zip(nz,xx) if j>=len(G)],flush=True)
        return True

if not run(True,4):
    if not run(False,2):
        run(False,3)
```
