```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from fractions import Fraction
from math import lcm
from time import monotonic
import numpy as np
from scipy.optimize import linprog

# Resolve the 184+192+192 low-bound cells from Turn 17. Necessary
# conditions: a specific reserved child is tight, its factored dimension
# is small enough, and every putative pure profile really is feasible.
# Treat d>=5 as an unbounded variable, not as the single value 5.
@lru_cache(None)
def lr(A,B,C,cap=2):
    if any(x>y for x,y in zip(A,C)) or sum(A)+sum(B)!=sum(C): return 0
    cells=[(i,j) for i in range(len(C)) for j in range(C[i]-1,A[i]-1,-1)]
    grid,used={},[0]*len(B)
    def rec(k):
        if k==len(cells): return 1
        i,j=cells[k]; ans=0
        for t in range(grid.get((i-1,j),-1)+1,min(i,grid.get((i,j+1),len(B)-1))+1):
            if used[t]>=B[t] or (t and used[t]>=used[t-1]): continue
            grid[i,j]=t; used[t]+=1
            ans+=rec(k+1)
            used[t]-=1; del grid[i,j]
            if cap and ans>=cap: return cap
        return ans
    return rec(0)

def horns(n):
    H=[]
    for r in range(1,n):
        S=list(combinations(range(n),r))
        P={I:tuple(x-i for i,x in reversed(list(enumerate(I)))) for I in S}
        b=defaultdict(list)
        for K in S: b[sum(P[K])].append(K)
        for I,J in product(S,repeat=2):
            for K in b[sum(P[I])+sum(P[J])]:
                if lr(P[I],P[J],P[K])==1: H.append((I,J,K))
    return H

H6,H8=horns(6),horns(8)
def pt(g): return tuple(sum(g[i:]) for i in range(len(g)+1))
def cost(p): return sum(t*(t-1)//2 for t in Counter(p).values())
def drop(p,i): return p[:i]+p[i+1:]
def bd(d): return min(4,max(1,d+1))

# Coordinates: 7+7+7 gaps (nu gap 2 here means the excess over mu
# gap 2), followed by an affine constant. Both leading pairs are flat.
eye=np.eye(22,dtype=np.int64); one=eye[-1]; zero=0*one
L=[sum(eye[i:7],start=zero) for i in range(8)]
U=[sum(eye[7+i:14],start=zero) for i in range(8)]
ng=list(eye[14:21]); ng[1]=ng[1]+eye[8]
N=[L[0]+U[1]-one-sum(ng[:i],start=zero) for i in range(8)]
delta=eye[7]+2*one
def form(B,H):
    return sum((B[0][i] for i in H[0]),start=zero)+sum(B[1][j] for j in H[1])-sum(B[2][k] for k in H[2])
def matrix(B,H): return np.stack([form(B,h) for h in H])
P=L,U,N
tr=sum(L)+sum(U)-sum(N)
F=np.vstack((tr,-tr,N[-1],L[0]-5*one,U[0]-5*one,N[0]-N[-1]-5*one,
             matrix(P,H8)-np.array([1 if len(h[0]) in (1,7) else 2 for h in H8])[:,None]*one))
Hbase=matrix((L[2:],U[2:],N[2:]),H6)
inc=np.array([[int(i in I) for i in range(6)] for I,J,K in H6],dtype=np.int64)
weyls=[(i,j,i+j-7) for i,j in product(range(8),repeat=2) if i+j>=7]
weyl=np.stack([N[k]-L[i]-U[j]-one for i,j,k in weyls])
E=[(i,j,i+j-6) for i in range(1,7) for j in range(7) if i+j>=6]
def par(e):
    i,j,k=e
    return i+1,j+int(j!=0),k+1 if k else (0 if j==0 else 1)
ties=[weyl[weyls.index(par(e))] for e in E]

# Only two addable rows and one possibly affected row occur in the
# Turn 17 residue. Recompute the actual three-or-less test separately
# for each choice of a SINGLE tight child facet and set of pure rows.
@lru_cache(None)
def scenarios(k0,d):
    ix=tuple(i for i,v in enumerate(k0) if v)
    ans=[]
    for n in range(3):
        if n==2 and d>=5: continue
        for S in combinations([i for i in ix if k0[i]>=2],n):
            k=tuple(d if i in S else t for i,t in enumerate(k0))
            A=pt(k)[1:]
            ys={}
            def put(y,exception=None):
                y=tuple(y)
                if y[0]<=k[0] and all(A[i]+y[i]>=A[i+1]+y[i+1] for i in range(5)):
                    ys.setdefault(y,set()).add(exception)
            if n==2:
                for t in range(d+1):
                    y=[0]*6; y[S[0]]=t; y[S[1]]=d-t; put(y)
            for s in S:
                y=[0]*6; y[s]=d; put(y)
                for t in range(6):
                    if t==s: continue
                    v=y.copy(); v[s]-=1; v[t]+=1; put(v)
                    for w in range(t,6):
                        if w==s: continue
                        z=v.copy(); z[s]-=1; z[w]+=1; put(z,t if t==w else None)
            for tied in ix:
                rec=[]
                for y,opts in ys.items():
                    if None not in opts and not any(i in ix and i!=tied for i in opts): continue
                    marks=sum(bool(y[p] and sum(y[:p]) and y[p]<=k[p]+y[p-1] and
                                   all(v-int(i==p)<=k[i] for i,v in enumerate(y))) for p in range(1,6))
                    credit=tuple(int(bool(y[i] and k[i] and all(v<=k[j]+int(j==i+1)
                                         for j,v in enumerate(y)))) for i in range(6))
                    rec.append((y,marks,credit))
                b=sum(m for y,m,cr in rec)
                if b<=3:
                    ans.append((S,tied,b,tuple(sum(cr[i] for y,m,cr in rec) for i in range(6)),
                                tuple(y for y,m,cr in rec if m)))
    return ans

pats=[(g,pt(g),cost(pt(g))) for g in product((0,1),repeat=7) if cost(pt(g))<=9]
uv=[(a,b) for a,b in product(pats,repeat=2)
    if a[0][0] and a[0][1] and not b[0][0] and b[0][1] and a[2]+b[2]<=13]
Y=np.array([a[0]+b[0] for a,b in uv],dtype=np.int64); Y[:,8]=0
free=Y.copy(); free[:,8]=1
uc=np.array([a[2]+b[2] for a,b in uv])
u7=[u[1][:1]+u[1][2:] for u,v in uv]; v7=[v[1][1:] for u,v in uv]
c7=np.array([cost(a)+cost(b) for a,b in zip(u7,v7)])
c6=np.array([[cost(drop(a,j))+cost(drop(b,k)) for a,b in zip(u7,v7)] for i,j,k in E])
diff=[np.vstack((weyl-row,row,-row)) for row in ties]
off=[a[:,8:21]@Y[:,1:].T for a in diff]
up=[(a[:,8:21]>0).astype(np.int16)@free[:,1:].T>0 for a in diff]
jobs=[]; cells=set()
for lg,_,lc in pats:
    if lg[0] or sum(lg)!=2: continue
    ids=np.flatnonzero(lc+uc<=13)
    for ks in product(*[(1,2) if x else (0,) for x in lg[1:]]):
        gg=(0,)+ks; l=pt(gg); ix=[i for i,v in enumerate(ks) if v]
        cc={}
        for s in ix:
            a=list(l[1:]); a[s+1]+=1; cc[s]=cost(a)
        for d in (3,4,5):
            for S,s,b,credits,profiles in scenarios(ks,d):
                for ei,(i,j,k) in enumerate(E):
                    if i!=s+1: continue
                    cb={t:np.clip(16-cc[t]-c7[ids],1,4) for t in ix if t not in S}
                    if s in cb: cb[s]=np.clip(11-cost(drop(l[1:],i))-c6[ei,ids],1,4)
                    unmet=[np.maximum(0,v-credits[t]) for t,v in cb.items()]
                    lb=b+(np.maximum(np.maximum.reduce(unmet),(sum(unmet)+1)//2) if unmet else 0)
                    low=np.flatnonzero(np.broadcast_to(lb,(len(ids),))<4)
                    if not len(low): continue
                    jj=ids[low]; a=diff[ei]
                    pos=np.any((a[:,:7]>0)&(np.array(gg)==2),axis=1)
                    if d==5: pos|=(a[:,7]>0)
                    c=a[:,:7]@gg+(d-2)*a[:,7]+a[:,-1]
                    ok=~np.any(~(pos[:,None]|up[ei][:,jj])&(c[:,None]+off[ei][:,jj]<0),axis=0)
                    for z in jj[ok]:
                        jobs.append((gg,d,int(z),ei,S,b,profiles))
                        cells.add((gg,d,int(z)))
print("Reconstructed low cells per d:",Counter(d for _,d,_ in cells),
      "individual facet/pure scenarios",len(jobs),flush=True)

# Find exact certificates after substituting fixed coordinates. First
# project the rows and keep only their strongest identical coefficient
# vectors. Then separate on demand. A feasible sample is not an exclusion.
proof=Counter(); result=Counter(); rem=Counter(); samples={}
def feasible(rows,z,cols):
    m0=rows[:,cols]; b0=-rows@z
    direct=(m0.max(axis=1)<=0)&(b0>0)
    if np.any(direct): proof[1]+=1; return None
    ids={0,1,2,3,4,5,len(F),len(F)+1}
    while True:
        use=sorted(ids); m=m0[use]; v=b0[use]
        sol=linprog([0]*len(cols)+[1],A_ub=-np.column_stack((m,np.ones(len(m)))),
                    b_ub=-v,bounds=(0,None),method="highs")
        assert sol.success
        if sol.x[-1]>1e-8:
            w=[Fraction(float(-x)).limit_denominator(10000) for x in sol.ineqlin.marginals]
            den=lcm(*(x.denominator for x in w))
            w=np.array([int(x*den) for x in w],dtype=np.int64)
            assert min(w)>=0 and max(w@m)<=0 and w@v>0
            proof[np.count_nonzero(w)]+=1
            return None
        y=[Fraction(float(x)).limit_denominator(10000) for x in sol.x[:-1]]
        den=lcm(*(x.denominator for x in y))
        y=np.array([int(x*den) for x in y],dtype=np.int64)
        assert min(y)>=0
        margins=m0@y-den*b0
        if min(margins)>=0:
            zz=z*den; zz[cols]+=y
            return zz,den
        new={int(i) for i in np.argsort(margins)[:8] if margins[i]<0}
        assert new-ids
        ids|=new

start=monotonic()
for it,(gg,d,uvix,ei,S,b,profiles) in enumerate(jobs):
    ug=uv[uvix][0][0]; vg=uv[uvix][1][0]
    z=np.array(gg+(d-2,)+ug[1:]+(0,0)+vg[2:]+(1,),dtype=np.int64)
    cols=[i for i in range(7) if gg[i]==2]+([7] if d==5 else [])+[7+i for i in range(1,7) if ug[i]]+[15]+[14+i for i in range(2,7) if vg[i]]
    ext=[ties[ei],-ties[ei]]
    for s in S:
        ext.append(eye[s+1]-delta)
        ext.extend(Hbase+inc[:,s,None]*delta)
    rows=np.vstack((F,*ext))
    point=feasible(rows,z,cols)
    if point is None: result[d,"infeasible"]+=1
    else:
        zz,den=point
        key=(d,b,len(S))
        rem[key]+=1; result[d,"rationally feasible"]+=1
        if key not in samples:
            l,u,n=tuple(tuple(int(t@zz) for t in side) for side in P)
            counts=[]
            if den==1:
                for y in profiles:
                    if d==5 and len(S)==1:
                        y=tuple(v+(u[0]-u[1]+2-d)*int(i==S[0]) for i,v in enumerate(y))
                    gam=tuple(a+t for a,t in zip(l[2:],y))
                    counts.append((y,lr(gam,u[2:],n[2:],None)))
            samples[key]=(E[ei],S,den,l,u,n,counts)
    if monotonic()-start>200: break
print("Exact chamber decisions:",sorted(result.items()),"completed",sum(result.values()),"/",len(jobs))
print("Verified integer Farkas certificates by size:",sorted(proof.items()))
print("Surviving scenarios and first exact examples:",sorted(rem.items()),sorted(samples.items()))
```
