```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import permutations, combinations
from math import comb, factorial
from time import monotonic
import numpy as np
from scipy.optimize import linprog

# Fix enough singleton columns to extend the doubled core to a full
# affine frame. This is necessary: the rank-six bound for seven doubles
# in turn 12 allows only twelve singles. Keep the actual labeled core
# characters, rather than only their weight enumerator. Once the frame
# spans, the multiplicity of each fixed coloring orbit is known exactly.
start=monotonic()
cores=[
 [],
 [[1,0,0,0,1,2,2]],
 [[1,0,1,1,1,1,1]],
 [[1,0,1,1,2,2,2]],
 [[1,1,1,1,1,2,2]],
 [[1,0,0,0,1,2,2],[0,1,0,1,0,2,2]],
 [[1,0,0,0,1,2,2],[0,1,0,2,1,0,2]],
]
V=np.indices((3,)*7,dtype=np.int8).reshape(7,-1).T
pw=3**np.arange(6,-1,-1)
perms=np.array(list(permutations(range(7))),np.int16)
# Permutation action reused on all seven actual cores.
action=np.empty((len(perms),2187),np.int16)
for j,pi in enumerate(perms): action[j]=V[:,pi]@pw
S3=list(permutations(range(3)))
def compositions(s):
    return [(s-i-j,i,j) for i in range(s+1) for j in range(s-i+1)]
@lru_cache(None)
def layers(w):
    f=np.zeros((sum(w)+1,3),np.int64); f[0,0]=1
    for t,b in enumerate(w):
        for _ in range(b): f[1:]+=np.roll(f[:-1],t,axis=1)
    return f
def ways(w):
    a,b,c=w
    return comb(a+b+c,a)*comb(b+c,b)
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0
cap6=(16,16,16,16,16,16,15,12)

def check(K,m):
    K=np.array(K,np.int8).reshape(-1,7); q=len(K); s=16-m
    U=np.indices((3,)*q,dtype=np.int8).reshape(q,3**q).T if q else np.zeros((1,0),np.int8)
    rel=U@K%3
    relid=rel@pw
    aut=np.all(np.isin(action[:,relid],relid),axis=1)
    rep=action[aut].min(axis=0)
    # Actions on occupancy cosets and on core colorings are different:
    # add K only to occupancies; colorings instead lie in K-perp.
    cos=rep[(((V[:,None,:]+rel[None,:,:])%3)@pw)].min(axis=1)
    colors=np.flatnonzero((rep==np.arange(2187)) & np.all(V@K.T%3==0,axis=1))
    frequency=np.bincount(rep,minlength=2187)
    ids={}; base=[]; sizes=[]
    for cid in colors:
        for h in compositions(m):
            # All six color permutations are affine maps on F3 and
            # preserve every occupied zero condition of total length 0 mod 3.
            key=min((int(rep[np.array(pi)[V[cid]]@pw]),
                     tuple(h[pi.index(t)] for t in range(3))) for pi in S3)
            if key not in ids:
                ids[key]=len(base); base.append(key); sizes.append(0)
            sizes[ids[key]]+=int(frequency[cid])*ways(h)
    basec=np.array([v for v,h in base]); hlist=[h for v,h in base]
    p=V[basec]
    hh=np.array(hlist,np.int16); bc=np.stack([(p==t).sum(1) for t in range(3)],axis=1)
    mass=np.array(sizes)*3**(1+q-m)
    mono=np.max(bc+hh,axis=1)==7+m
    mass[mono]-=3
    assert np.all(mass%6==0) and sum(mass)//6==1093
    mass//=6
    cols=[]; wrows=[]
    for i,(cid,h) in enumerate(base):
        if not mass[i]: continue
        stabilizer=[pi for pi in S3 if rep[np.array(pi)[V[cid]]@pw]==cid and
                    tuple(h[pi.index(t)] for t in range(3))==h]
        for w in compositions(s):
            if (2*(bc[i,1]-bc[i,2])+h[1]-h[2]+w[1]-w[2])%3: continue
            if any(w[t]+h[t]>cap6[bc[i,t]] for t in range(3)): continue
            if any(tuple(w[pi.index(t)] for t in range(3))<w for pi in stabilizer): continue
            cols.append(i); wrows.append(w)
    cols=np.array(cols,int); ws=np.array(wrows,np.int64)
    if not len(cols) or np.any((mass>0)&(np.bincount(cols,minlength=len(mass))==0)):
        return "excluded: a required fixed coloring has no extension",len(base),len(cols)
    # Block masses are imposed explicitly in the dual, via their exact
    # column minima. Avoid a dense block-indicator matrix in the primal.
    rows=[]; rhs=[]
    def add(a,b):
        a=np.asarray(a,np.int64)
        if not np.any(a) and not b: return
        rows.append(a); rhs.append(int(b))
    def cn(a,k):
        if k==0: return np.ones_like(a)
        if k==1: return a
        if k==2: return a*(a-1)//2
        return a*(a-1)*(a-2)//6
    # Monochromatic incidences through each orbit of fixed support pairs
    # and points, not merely the unconditioned third cap moment.
    for z in (2,3):
        for j in range(1,z+1):
            t=z-j
            for b in range(min(t,m)+1):
                a=t-b
                orb=defaultdict(list)
                for I in combinations(range(7),a):
                    ix=sum(int(pw[i]) for i in I)
                    orb[int(rep[ix])].append(I)
                for Is in orb.values():
                    mult=np.zeros((len(base),3),np.int64)
                    for color in range(3):
                        for I in Is:
                            mult[:,color]+=np.all(p[:,I]==color,axis=1) if I else 1
                        mult[:,color]*=cn(hh[:,color].astype(np.int64),b)
                    add((mult[cols]*cn(ws,j)).sum(1),
                        len(Is)*C(m,b)*C(s,j)*(3**(8-z)-1)//2)
    WF=np.stack([layers(w) for w in wrows])
    HF=np.stack([layers(h) for h in hlist])
    phase=(V@p.T)%3
    ones=(V==1).sum(1); twos=(V==2).sum(1)
    lengths=ones+2*twos
    # For every coset/orbit only one occupancy representative is needed
    # per geometric sum, but average its AUT orbit for the Fourier row.
    keep=np.unique(cos)
    groups={}
    for v in keep:
        inds=np.flatnonzero(rep==v)
        phasecnt=np.stack([(phase[inds]==t).sum(0) for t in range(3)],axis=1)
        groups[int(v)]=(len(inds),phasecnt)
    nzero=0
    for r in range(m+1):
        for k in range(s//2+1):
            l=lengths+r+k
            hit=np.isin(l,[3,15,27])
            for i,j,t in ((0,3,0),(0,4,1),(1,4,0)):
                if r+k==t: hit|=(ones==i)&(twos==j)
                if r+k==16-t: hit|=(ones==i)&(twos==7-i-j)
            for v in np.unique(cos[hit]):
                count,a=groups[int(v)]
                # k=0 can be tested directly in the fixed frame. A sum
                # vanishes iff r=0 (new fixed singletons are independent
                # modulo the core) and the augmented core vector is in K.
                if k==0:
                    if r==0 and v==cos[0]:
                        return "excluded: fixed frame has a forbidden subset",len(base),len(cols)
                    continue
                z=HF[:,r,:]
                d=np.stack([sum(a[:,u]*z[:,(t-u)%3] for u in range(3))
                            for t in range(3)],axis=1)
                N=count*C(m,r)*C(s,k)
                val=3*(d[cols]*WF[:,k,[0,2,1]]).sum(1)-N
                add(val,-N); nzero+=1
    if len(rows)*len(cols)>20000000:
        return "matrix limit",len(base),len(cols),len(rows)
    A=np.asarray(rows,np.int64); b=np.asarray(rhs,np.int64); del rows
    # Equality rows plus the prescribed histogram-orbit masses. Seek
    # multipliers with sum_i mass_i min_{j in i} w.A_j > w.b.
    from scipy.sparse import hstack,coo_matrix,csr_matrix
    active=np.unique(cols)
    group=np.searchsorted(active,cols)
    nz=len(active)
    B=coo_matrix((np.ones(len(cols)),(np.arange(len(cols)),group)),
                 shape=(len(cols),nz)).tocsr()
    sc=np.maximum(1,np.maximum(np.max(abs(A),axis=1),abs(b)))
    M=hstack([csr_matrix((-A/sc[:,None]).T),B],format="csr")
    result=linprog(np.r_[b/sc,-mass[active]],A_ub=M,b_ub=np.zeros(len(cols)),
                   bounds=[(-1,1)]*len(b)+[(None,None)]*nz,
                   method="highs",options={"time_limit":36})
    info=(len(active),len(cols),nzero)
    if not result.success: return ("solver limit",)+info
    if result.fun>=-1e-8: return ("relaxation open",)+info
    den=10**12
    w=np.rint(result.x[:len(b)]*(den/sc)).astype(np.int64)
    # Every individual dot product fits int64; use Python integers for
    # the final mass-weighted separation, so no overflow can certify a case.
    assert sum(abs(int(t))*int(u) for t,u in zip(w,sc))<2**62
    vals=w@A
    lower=np.full(nz,2**62,np.int64)
    np.minimum.at(lower,group,vals)
    gap=int(w@b)-sum(int(u)*int(v) for u,v in zip(lower,mass[active]))
    return (("exact exclusion" if gap<0 else "uncertified"),)+info+(gap,den)

for K in cores:
    for m in range(1,len(K)+2):
        ans=check(K,m)
        print("K",K,"independent marked singles",m,
              "(decision, coloring blocks, columns, forbidden rows, gap if excluded)",ans,
              "elapsed",round(monotonic()-start,1),flush=True)
        if ans[0].startswith(("exact exclusion","excluded:")): break
    if monotonic()-start>244: break
```
