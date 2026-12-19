```python
from itertools import combinations, permutations, product
from collections import Counter
from math import comb
import numpy as np
from scipy.sparse import coo_matrix, vstack, csr_matrix, hstack
from scipy.optimize import linprog

E=255
def sub(x,y): return x&y==x
def rf(s):
    v={0}
    for i in range(1,8):
        if s>>(i-1)&1: v|={u^i for u in v}
    return min(3,len(v).bit_length()-1+bool(s&128))
rk=[s.bit_count()+rf(E^s)-3 for s in range(256)]
fl=[s for s in range(256) if all(rk[s|1<<i]>rk[s] for i in range(8) if not s>>i&1)]
P,L,R,H=[[s for s in fl if rk[s]==i] for i in range(1,5)]
hs={f:[h for h in H if sub(f,h)] for f in L+R}
id={f:i for i,f in enumerate(fl)}
n=len(fl)
rows=[]; rhs=[]
def row(terms,b=0):
    d=Counter()
    for i,w in terms: d[i]+=w
    rows.append(d); rhs.append(b)
for p,b in combinations(fl,2):
    if not sub(p,b): continue
    gap=rk[b]-rk[p]
    gs=[g for g in fl if g!=p and g!=b and sub(p,g) and sub(g,b)]
    if gap==1:
        row([(id[p],1),(id[b],-1)])
    elif gap==2:
        row([(id[g],1) for g in gs]+[(id[p],1-len(gs)),(id[b],-1)])
    else:
        atoms=[g for g in gs if rk[g]==rk[p]+1]
        js=list(range(n,n+len(atoms))); n+=len(atoms)
        eq=[(j,1) for j in js]+[(id[p],1),(id[b],-1)]
        row(eq); row([(j,-w) for j,w in eq])
        for g in gs:
            row([(id[g],1),(id[p],-1)]+[(j,-1) for a,j in zip(atoms,js) if sub(a,g)])
cuts=0
for h in H: row([(id[h],1)],7); cuts+=1
for l,r in product(L,R):
    if rk[l|r]==5: row([(id[l],1),(id[r],1)],7); cuts+=1
for T in combinations(L,3):
    if all(not(x&y) for x,y in combinations(T,2)):
        row([(id[x],1) for x in T],7); cuts+=1
assert cuts==952
ii=[]; jj=[]; vv=[]
for i,d in enumerate(rows):
    for j,w in d.items():
        if w: ii.append(i); jj.append(j); vv.append(w)
A=coo_matrix((vv,(ii,jj)),shape=(len(rows),n),dtype=np.int64).tocsr()
b0=np.array(rhs,dtype=np.int64)
perms=[]
for x,y,z in permutations(range(1,8),3):
    if x^y==z: continue
    img=[(x if i&1 else 0)^(y if i&2 else 0)^(z if i&4 else 0) for i in range(1,8)]+[8]
    perms.append([sum(1<<(j-1) for i,j in enumerate(img) if f>>i&1) for f in range(256)])
B=lambda t:t*(t-1)//2
def qval(l,c,Y,b):
    e=35-sum(int(b[h]==4) for h in H)
    for r,y in Y.items():
        for k in range(3,y+1):
            e+=comb(k-1,2)*(k-7+sum(b[h]-k for h in hs[r]))
    for k in range(2,c+1):
        above=[r for r in Y if sub(l,r)]
        n0=k-8+sum(Y[r]-k for r in above)
        e-=(k-1)*(B(n0+2)-sum(B(b[h]-k-sum(Y[r]-k for r in above if sub(r,h))) for h in hs[l]))
    return e
print("all-interval matrix",A.shape,A.nnz,flush=True)
for c,l in product((4,3),(3,129)):
    through=[r for r in R if sub(l,r)]
    outside=[r for r in R if rk[l|r]==5]
    stab=[g for g in perms if g[l]==l]
    seeds=set()
    for k in range(3):
        for T in combinations(outside,k):
            if any(rk[r|s]!=5 for r,s in combinations(T,2)): continue
            if k==2 and any(all(rk[r|s]==5 for s in T) for r in through): continue
            for yy in product(range(3,min(4,7-c)+1),repeat=k):
                for up in ([0]+through if c==3 else [0]):
                    seeds.add(tuple(sorted([(r,c+int(r==up)) for r in through]+list(zip(T,yy)))))
    counts=Counter(); ex=None; smallest=None
    while seeds:
        S=min(seeds); O={tuple(sorted((g[r],y) for r,y in S)) for g in stab}
        assert O<=seeds
        seeds-=O; Y=dict(S)
        lo=np.zeros(n,dtype=np.int64); hi=np.full(n,8,dtype=np.int64)
        lo[id[E]]=8
        for f in [0]+P: hi[id[f]]=0
        for u in L: hi[id[u]]=4-c
        lo[id[l]]=hi[id[l]]=c
        for r in R:
            hi[id[r]]=Y.get(r,2)
            if r in Y: lo[id[r]]=Y[r]
        bh={h:max([0]+[v for r,v in S if sub(r,h)]) for h in H}
        for h in H: lo[id[h]]=bh[h]; hi[id[h]]=4
        # 4Q lower envelope. Away from the active stars,
        # -1[z_h=4] >= -z_h/4. On active stars z_h=3 or 4.
        coef=np.zeros(n,dtype=np.int64)
        intercept=4*qval(l,c,Y,bh)
        for h in H:
            t=bh[h]
            if t==4: continue
            if t==0: w=-1
            else:
                bh[h]=4
                w=4*qval(l,c,Y,bh)-4*qval(l,c,Y,{**bh,h:t})
                bh[h]=t
            intercept-=t*w
            coef[id[h]]=w
        M=vstack([A,csr_matrix(coef.reshape(1,-1))],format='csr')
        b=np.append(b0,-4-intercept)
        # Feasibility phase I. Rounding the nonnegative dual multipliers
        # DOWN leaves a nonnegative coefficient on unrestricted slack t.
        Md=hstack([M,csr_matrix(-np.ones((len(b),1)))],format='csr')
        res=linprog(np.r_[np.zeros(n),1.],A_ub=Md,b_ub=b,
                    bounds=list(zip(lo,hi))+[(0,None)],method='highs')
        assert res.success,res.message
        den=10**7
        lam=np.floor(np.maximum(0,-res.ineqlin.marginals)*den).astype(np.int64)
        if sum(lam)>den: lam[lam.argmax()]-=sum(lam)-den
        assert min(lam)>=0 and sum(lam)<=den
        w=M.T@lam
        cert=int(np.minimum(w*lo,w*hi).sum()-b@lam)
        if cert>0:
            status="exact infeasible"
            smallest=cert if smallest is None else min(smallest,cert)
        else:
            status="unresolved LP"
            if ex is None:
                ex=(S,[(h,round(res.x[id[h]],3)) for h in H if res.x[id[h]]>0])
        counts[status,0]+=1; counts[status,1]+=len(O)
    print("h=4 line",l,"c",c,{k:(counts[k,0],counts[k,1]) for k,_ in counts},
          "min positive phase-I certificate numerator / 10^7",smallest,"first unresolved",ex,flush=True)
```
