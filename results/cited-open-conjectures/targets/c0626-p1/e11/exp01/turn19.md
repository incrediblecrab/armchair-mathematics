```python
from collections import Counter
from functools import lru_cache
from itertools import permutations, combinations
from math import comb
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, vstack

# Condition on actual singleton locations relative to the independent
# doubled core, not just on the sizes of its three parallel fibers.
# In augmented affine coordinates let E be the seven core columns.
# The fixed singleton(s) are either E*r (inside), or u, alpha*u+E*r
# with u independent of E. alpha=1 means the same outside fiber and
# alpha=-1 means opposite outside fibers. These exhaust all such pairs.
start=monotonic()
V=np.indices((3,)*7,dtype=np.int8).reshape(7,-1).T
pw=3**np.arange(6,-1,-1)
normlen=V.sum(1)
per=list(permutations(range(3)))
cap6=(16,16,16,16,16,16,15,12)

@lru_cache(None)
def layers(n):
    w=np.array([(n-i-j,i,j) for i in range(n+1) for j in range(n-i+1)],int)
    ls=[]
    for h in w:
        f=np.zeros((n+1,3),np.int32); f[0,0]=1
        for t,m in enumerate(h):
            for _ in range(m): f[1:]+=np.roll(f[:-1],t,axis=1)
        ls.append(f)
    return w,np.array(ls)

def templates():
    out=[]
    for alpha in (0,1,-1):
        for a in range(8):
            for b in range(8-a):
                r=np.array([0]*(7-a-b)+[1]*a+[2]*b,np.int8)
                if (a+2*b-(1-alpha))%3: continue
                if alpha==1 and (a>b or a+b==0): continue
                if alpha==0 and (a,b) in ((1,0),(0,2)): continue
                if alpha==-1 and (a,b)==(0,1): continue
                out.append((alpha,a,b))
    return out

def calc(key,level,limit):
    alpha,a,b=key
    r=np.array([0]*(7-a-b)+[1]*a+[2]*b,np.int8)
    free=int(alpha!=0); s=15-free
    w,L=layers(s)
    groups=[list(range(7))]
    nonempty=sorted([list(np.flatnonzero(r==i)) for i in range(3) if np.any(r==i)],key=len)
    if level==1 and len(nonempty)>1:
        groups=[nonempty[0],sorted(set(range(7))-set(nonempty[0]))]
    if level==2: groups=nonempty
    refined=all(len(set(r[I]))==1 for I in groups)
    h=np.stack([np.stack([(V[:,I]==t).sum(1) for t in range(3)],axis=1)
                for I in groups],axis=1)
    # Choose the representative of each histogram orbit under relabeling
    # the three colors. Variable masses count projective normals, not
    # independent labelings of the same direction.
    mult=Counter()
    for i in range(2187):
        z=int(V[i]@r)%3
        for t in range(3 if free else 1):
            marks=(t,(alpha*t+z)%3) if free else (z,)
            rep=min(tuple(int(v) for row in h[i] for v in row[list(pi)])+
                    tuple(pi.index(m) for m in marks) for pi in per)
            mult[rep]+=3**(1-free)
            if np.all(V[i]==V[i,0]) and (not free or t==V[i,0]):
                mult[rep]-=1
    assert sum(mult.values())==6558 and all(v%6==0 for v in mult.values())
    base=[x for x,v in mult.items() if v]
    mass=np.array([mult[x]//6 for x in base],np.int64)
    G=len(groups)
    bh=np.array([x[:3*G] for x in base],int).reshape(-1,G,3)
    marks=np.array([x[3*G:] for x in base],int)
    pp=bh.sum(1)
    fixed=np.stack([(marks==t).sum(1) for t in range(3)],axis=1)
    cols=[]; wi=[]
    for i in range(len(base)):
        ok=((2*(pp[i,1]-pp[i,2])+fixed[i,1]-fixed[i,2]+w[:,1]-w[:,2])%3==0)
        ok&=(w+fixed[i]<=np.array([cap6[v] for v in pp[i]])).all(1)
        # Stabilizer of fixed histogram and distinguished mark colors.
        for pi in per:
            if all(pi[j]==j for j in marks[i]) and np.array_equal(bh[i][:,pi],bh[i]):
                v=w[:,pi]
                ok&=(w[:,0]*256+w[:,1]*16+w[:,2]<=v[:,0]*256+v[:,1]*16+v[:,2])
        ix=np.flatnonzero(ok)
        if not len(ix): return "empty block",(i,len(base))
        cols.extend([i]*len(ix)); wi.extend(ix)
    cols=np.array(cols); wi=np.array(wi)
    # A representative core coloring with each prescribed block histogram.
    lam=np.zeros((len(base),7),np.int8)
    for i in range(len(base)):
        for u,I in enumerate(groups):
            lam[i,I]=np.repeat(np.arange(3),bh[i,u])
    mid=marks[:,-1]-(alpha*marks[:,0] if free else 0)
    tag=marks[:,0] if free else np.zeros(len(base),int)
    _,orb=np.unique(h.reshape(2187,-1),axis=0,return_inverse=True)
    norb=max(orb)+1
    sizes=np.bincount(orb)
    ph=V@lam.T%3
    # All core occupancies in an orbit are averaged, without pretending
    # their distribution is independent of the additional fixed marks.
    phase=np.zeros((norb,len(base),3),np.int32)
    for t in range(3): np.add.at(phase[:,:,t],orb,(ph==t).astype(np.int32))
    R=[]; Y=[]
    def add(x,y):
        R.append(np.asarray(x,np.int32)); Y.append(int(y))
    def cn(x,k):
        if not k: return np.ones_like(x)
        if k==1: return x
        if k==2: return x*(x-1)//2
        return x*(x-1)*(x-2)//6
    fixedgroups=[bh[:,j] for j in range(G)]+[
        np.eye(3,dtype=int)[marks[:,j]] for j in range(marks.shape[1])]
    fs=[len(I) for I in groups]+[1]*marks.shape[1]
    from itertools import combinations_with_replacement
    for t in (2,3):
        for j in range(1,t+1):
            for Is in combinations_with_replacement(range(len(fs)),t-j):
                ex=Counter(Is); count=comb(s,j); D=np.ones_like(pp)
                for f,m in ex.items():
                    count*=comb(fs[f],m)
                    D*=cn(fixedgroups[f],m)
                if count:
                    add((D[cols]*cn(w[wi],j)).sum(1),count*(3**(8-t)-1)//2)
    shiftids=[((V+u*r)%3)@pw for u in range(3)]
    nr0=len(R)
    for k in range(s//2+1):
        bad=np.zeros((3,2187),bool)
        for i in range(free+1):
            for j in (0,1):
                hit=np.isin(normlen+i+j+k,(3,15,27))
                bad[(i+alpha*j)%3,shiftids[j][hit]]=True
        if k==0:
            if bad[0,0]: return "fixed subset",key
            continue
        for e in range(3 if free else 1):
            for u in (range(1) if refined else range(3)):
                # For each a for which EVERY occupancy in its orbit is
                # forbidden after adding u*r, its Fourier sum vanishes.
                sel=np.flatnonzero(np.bincount(orb,weights=bad[e,shiftids[u]],
                                              minlength=norb)==sizes)
                off=(u*mid+e*tag)%3
                for z in sel:
                    P=phase[z]
                    d=[P[np.arange(len(base)),(t-off)%3] for t in range(3)]
                    n=int(sizes[z])*comb(s,k)
                    add(3*sum(d[t][cols]*L[wi,k,(-t)%3] for t in range(3))-n,-n)
    if len(R)*len(cols)>16000000: return "matrix limit",(len(R),len(cols))
    A=np.asarray(R,np.int32); y=np.asarray(Y,np.int64); del R
    scale=np.maximum(1,np.maximum(np.max(abs(A),axis=1),abs(y)))
    M=csr_matrix(A/scale[:,None])
    units=csr_matrix((np.ones(len(cols)),(cols,np.arange(len(cols)))),
                     shape=(len(base),len(cols)))
    mat=vstack([units,M],format="csr"); rhs=np.r_[mass,y/scale]
    res=linprog(np.zeros(len(cols)),A_eq=mat,b_eq=rhs,bounds=(0,None),method="highs",
                options={"time_limit":limit})
    info=(len(base),len(cols),len(y)-nr0)
    if res.success: return "open",info
    if res.status!=2: return "solver limit",info
    # Find separating multipliers; verify exactly over integer mass blocks.
    dual=linprog(rhs,A_ub=-mat.T,b_ub=np.zeros(len(cols)),
                 bounds=[(-5,5)]*len(base)+[(-1,1)]*len(y),method="highs",
                 options={"time_limit":limit+1})
    if not dual.success: return "dual limit",info
    den=10**11
    z=np.rint(dual.x[len(base):]*(den/scale)).astype(np.int64)
    assert sum(abs(int(v))*int(t) for v,t in zip(z,scale))<2**62
    low=np.full(len(base),2**62,np.int64)
    np.minimum.at(low,cols,z@A)
    gap=int(z@y)-sum(int(x)*int(v) for x,v in zip(low,mass))
    return ("exact exclusion" if gap<0 else "uncertified"),info+(gap,den)

cases=templates(); closed={}; status=Counter()
print("fixed types (alpha,#1,#2), by inside / same / opposite",
      {a:sum(k[0]==a for k in cases) for a in (0,1,-1)},flush=True)
for level in range(3):
    for key in cases:
        if key in closed: continue
        if monotonic()-start>252: break
        res,out=calc(key,level,3 if level==0 else 5)
        status[level,res]+=1
        if res in ("fixed subset","exact exclusion","empty block"):
            closed[key]=(res,out)
            print("excluded",key,"level",level,res,out,flush=True)
    print("stage",level,"counts",dict(status),"elapsed",round(monotonic()-start,1),flush=True)
    if monotonic()-start>252: break
print("unexcluded types by alpha (not lifts):",
      {a:[k[1:] for k in cases if k[0]==a and k not in closed] for a in (0,1,-1)},flush=True)
```
