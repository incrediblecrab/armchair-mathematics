```python
from pathlib import Path
from tempfile import mkdtemp

work = Path(mkdtemp(prefix="lr8_defect_"))
src = r'''
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
import numpy as np
from pysat.solvers import Solver
from time import monotonic

@lru_cache(None)
def small(a,b,c):
    if any(x>y for x,y in zip(a,c)): return 0
    cells=[(i,j) for i in range(len(a)) for j in range(c[i]-1,a[i]-1,-1)]
    lookup={p:k for k,p in enumerate(cells)}
    steps=[(i,lookup.get((i-1,j),-1),lookup.get((i,j+1),-1)) for i,j in cells]
    w=[0]*len(cells); used=[0]*len(a)
    def rec(k):
        if k==len(w): return 1
        i,u,v=steps[k]; n=0
        for t in range(w[u]+1 if u>=0 else 0,(w[v] if v>=0 else i)+1):
            if used[t]>=b[t] or (t and used[t]>=used[t-1]): continue
            used[t]+=1; w[k]=t; n+=rec(k+1); used[t]-=1
            if n>=2: return 2
        return n
    return rec(0)

def hornmat():
    rows=[]; ks=[]
    for r in range(1,8):
        S=list(combinations(range(8),r))
        p={I:tuple(I[t]-t for t in reversed(range(r))) for I in S}
        ind={I:np.array([j in I for j in range(8)],dtype=np.int16) for I in S}
        by={}
        for K in S: by.setdefault(sum(p[K]),[]).append(K)
        for I,J in product(S,repeat=2):
            for K in by.get(sum(p[I])+sum(p[J]),()):
                if small(p[I],p[J],p[K])!=1: continue
                rows.append(np.r_[(ind[I]-ind[K]).cumsum()[:7],
                                  (ind[J]-ind[K]).cumsum()[:7]])
                ks.append(ind[K])
    H=np.array(rows,dtype=np.int16)
    assert len(H)==8499 and H.min()==0
    return H,np.array(ks,dtype=np.int16)

def cost(bits):
    s=r=0
    for b in bits:
        r=0 if b else r+1
        s+=r
    return s

# v is the vector of letters still missing after the preceding row.
# At cut i its sum is delta_i. Choosing the surviving multiplicities
# in v determines the entire next row, including its diagonal once
# mu is known. All tableau-dependent gap requirements are <=delta_i
# at gap i, on BOTH the lambda and mu sides.
@lru_cache(maxsize=180000)
def transitions(v,d):
    out=[]
    for keep in product(*(range(x+1) for x in v)):
        z=d-sum(keep)
        if z<0: continue
        row=tuple(a-b for a,b in zip(v,keep))
        w=keep+(z,)
        need=tuple(max(0,x-y) for x,y in zip(v,w[1:]))
        out.append((w,row,need))
    return out

def tableaux(ds,g,cap=4,ones=None):
    ans=[]
    def visit(i,v,prev,rows,lg,mg):
        if i==8:
            ans.append((rows,lg+mg)); return
        for w,row,bneed in transitions(v,ds[i]):
            if ones is not None and row[0]!=ones[i-1]: continue
            if any(x>y for x,y in zip(bneed,g[7:])): continue
            z=need=0
            for j,x in enumerate(row):
                z+=x-(prev[j-1] if j else 0)
                need=max(need,z)
            if need>g[i-1]: continue
            mg1=tuple(max(x,y) for x,y in zip(mg,bneed+(0,)*(7-len(bneed))))
            visit(i+1,w,row,rows+(row,),lg+(need,),mg1)
            if len(ans)==cap: return
    visit(1,(ds[0],),(),(),(),(0,)*7)
    return ans

def check(ds,H,K,deadline):
    ds=tuple(ds)+(0,)
    U=ds[:7]*2
    # In a top bin g_i>=delta_i, use a large representative for
    # boundary-only conditions. Counts and profiles are unchanged.
    big=3+sum(ds)
    diff=np.diff((0,)+ds).astype(np.int16)
    A=list(H); rhs=list(2-K@diff)
    # nu is a partition; its gap i is gl_i+gm_i+diff[i+1]-diff[i].
    for i in range(7):
        row=np.zeros(14,dtype=np.int16); row[i]=row[7+i]=1
        A.append(row); rhs.append(int(diff[i]-diff[i+1]))
    A=np.array(A,dtype=np.int16); rhs=np.array(rhs,dtype=np.int16)
    active=rhs>0; A=A[active]; rhs=rhs[active]
    # Remove identical left sides, keeping strongest lower bound.
    D={}
    for row,r in zip(A,rhs):
        key=tuple(map(int,row)); D[key]=max(D.get(key,0),int(r))
    D=sorted(D.items(),key=lambda kv:(sum(x!=0 for x in kv[0]),-kv[1]))
    A=np.array([k for k,r in D],dtype=np.int16)
    rhs=np.array([r for k,r in D],dtype=np.int16)
    stats=Counter()
    def val(i,k): return big if k==U[i] else k
    L=[]; n=0
    for u in U:
        L.append(tuple(range(n+1,n+1+u))); n+=u
    with Solver(name='g4') as sat:
        for vs in L:
            for a,b in zip(vs,vs[1:]): sat.add_clause([-b,a])
        sat.add_clause([-L[7][1]]) # other first mu gaps already excluded
        for bits in product(range(2),repeat=7):
            if sum(bits)<4 or cost(bits)>9:
                sat.add_clause([L[j][0] for j,b in enumerate(bits) if not b])
            if cost(bits)>9:
                sat.add_clause([L[j+7][0] for j,b in enumerate(bits) if not b])
        while sat.solve():
            if monotonic()>deadline: return "partial",dict(stats)
            model=set(sat.get_model())
            g=tuple(sum(x in model for x in vs) for vs in L)
            rep=np.array([val(i,k) for i,k in enumerate(g)],dtype=np.int16)
            viol=np.flatnonzero(A@rep<rhs)
            if len(viol):
                # Entire down-box violates this exact Horn/partition bound.
                h=int(viol[0]); coeff=A[h]; slack=int(rhs[h]-1-coeff@rep)
                clause=[]
                for i in sorted(range(14),key=lambda j:-int(coeff[j])):
                    c=int(coeff[i])
                    if not c: continue
                    k=g[i]
                    while k<U[i] and c*(val(i,k+1)-val(i,k))<=slack:
                        slack-=c*(val(i,k+1)-val(i,k)); k+=1
                    if k<U[i]: clause.append(L[i][k])
                sat.add_clause(clause); stats['horn/order boxes']+=1
                continue
            # The maximum representative can only reduce the wall costs.
            ng=rep[:7]+rep[7:]+np.diff(diff)
            cl,cm,cn=map(cost,(rep[:7],rep[7:],ng))
            if cn>9 or cl+cm+cn>13:
                # The wall pattern can improve only by switching a zero
                # lambda/mu gap, or increasing one of a zero nu gap's inputs.
                inds={i for i in range(14) if not rep[i] or not ng[i%7]}
                sat.add_clause([L[i][g[i]] for i in inds if g[i]<U[i]])
                stats['wall boxes']+=1; continue
            ws=tableaux(ds,g)
            if len(ws)==4:
                req=tuple(map(max,zip(*(t[1] for t in ws))))
                assert all(a<=b for a,b in zip(req,g))
                sat.add_clause([-L[i][x-1] for i,x in enumerate(req) if x])
                stats['four-tableau orthants']+=1; continue
            stats['exact base count '+str(len(ws))]+=1
            if len(ws)==3:
                rows=[sum(t[0],()) for t in ws]
                sums={tuple(x+y for x,y in zip(a,b)) for a in rows for b in rows}
                if len(sums)==6:
                    prof=Counter(tuple(i+2 for i,row in enumerate(t[0])
                                       for _ in range(row[0])) for t in ws)
                    for Q in combinations([i+2 for i in range(7) if g[i]],4):
                        i,j,k,l=Q
                        if any(p in prof and q in prof for p,q in
                               [((i,j),(k,l)),((i,k),(j,l)),((i,l),(j,k))]): continue
                        dw=tableaux(tuple(2*x for x in ds),tuple(2*x for x in g),1,
                                    tuple(int(i in Q) for i in range(2,9)))
                        if dw:
                            lam=tuple(sum(map(int,rep[i:7])) for i in range(8))
                            mu=tuple(sum(map(int,rep[7+i:])) for i in range(8))
                            nu=tuple(int(a+b-z) for a,b,z in zip(lam,mu,diff))
                            print("HIT",lam,mu,nu,ws,dw,flush=True)
                            return "hit",dict(stats)
            sat.add_clause([lit for i,k in enumerate(g) for lit in
                            (([-L[i][k-1]] if k else [])+
                             ([L[i][k]] if k<U[i] else []))])
    return "exhausted",dict(stats)
'''
(work/"engine.py").write_text(src)
print("Engine:", work/"engine.py", flush=True)
exec(src)
H,K=hornmat()
np.savez(work/"horn.npz",H=H,K=K)
start=monotonic()
for t in range(1,7):
    ds=[2]*7; ds[t]=4
    result,stats=check(ds,H,K,start+220)
    print("delta",ds,result,stats,"seconds",round(monotonic()-start,1),flush=True)
    if result!="exhausted": break
```
