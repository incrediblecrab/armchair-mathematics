```python
from collections import Counter
from functools import lru_cache
from itertools import permutations, combinations
from math import comb, gcd
import numpy as np
from scipy.optimize import linprog

# Audit the earlier 9-block pruning before using it again. In turn 14
# np.indices enumerated points in big-endian order but the group lookup
# used little-endian powers. Do NOT propagate that low-rank table.
def indexed(points):
    r=len(points[0])
    f=np.zeros((len(points)+1,)+(3,)*r,np.int64); f[(0,)*(r+1)]=1
    for g in points: f[1:]+=np.roll(f[:-1],tuple(g),axis=tuple(range(1,r+1)))
    return f[(slice(None),)+(0,)*r].tolist()

tet=[(0,0,0),(1,0,0),(0,1,0),(0,0,1)]
U=tet*2+[(1,1,1)]
counts=indexed(U)
print("local 9-block with four doubles and one single, N0,N3,N6,N9:",
      counts[::3],flush=True)
assert counts[::3]==[1,0,0,1]

# New rank-drop obstruction. ANY parallelogram in the doubled core
# gives four points +/-a,+/-b after translating its center to zero.
# Remove their eight terms and project along <a,b>, leaving a zero-total
# multiset A of length 22 in F3^5. A projected 9-zero can always be
# completed: for a prescribed coefficient in direction a (or b), the
# lengths available from its two opposite doubles are {0,2,4} if the
# coefficient is zero, else {1,2,3}. Six is reachable for all 3^2 tags.
def lengths(d):
    return {i+j for i in range(3) for j in range(3) if (i-j-d)%3==0}
for a in range(3):
    for b in range(3):
        assert 6 in {i+j for i in lengths(a) for j in lengths(b)}

# Without a 9-zero, every 19 terms of A have an 18-zero:
# D(C3^5 + C9)=1+10+8=19, applied to (x,1). Therefore EVERY indexed
# triple in A extends to a 4-zero by total zero. In particular its
# support is closed under -(x+y+z) for three distinct values. Full
# affine rank seven for T was independently forced on turn 12; hence
# the projected A spans F3^5 linearly. Start from any five independent
# projected points, NOT assuming they are doubled.
for r in (3,4,5):
    S={tuple(int(i==j) for i in range(r)) for j in range(r)}
    sizes=[len(S)]
    while len(S)<=22:
        extra={tuple((-a-b-c)%3 for a,b,c in zip(x,y,z))
               for x,y,z in combinations(S,3)}
        if not extra-S: break
        S|=extra; sizes.append(len(S))
    print("triple-completion closure from rank",r,":",sizes,flush=True)
    if r==5: assert len(S)>22

# Recompute the full core-orbit screen *without either suspect
# nine-block restriction*. Only cap, direct 15-avoidance, total zero,
# Fourier orthogonality, and the rank-six bounds of turn 12 are used.
# For each occupancy coset, a translate by an affine relation on the
# doubled core preserves the sum, though it may change the length.
V=np.indices((3,)*7,dtype=np.int8).reshape(7,-1).T
pw=3**np.arange(6,-1,-1)
perms=np.array(list(permutations(range(7))),np.int16)
act=np.array([V[:,pi]@pw for pi in perms],dtype=np.int16)
S3=list(permutations(range(3)))
W=[(a,b,16-a-b) for a in range(17) for b in range(17-a)]
cap6=(16,16,16,16,16,16,15,12)

@lru_cache(None)
def layers(w):
    f=np.zeros((17,3),np.int64); f[0,0]=1
    for t,b in enumerate(w):
        for _ in range(b): f[1:]+=np.roll(f[:-1],t,axis=1)
    return f

def check(K):
    q=len(K)
    us=np.indices((3,)*q,dtype=np.int8).reshape(q,3**q).T if q else np.zeros((1,0),np.int8)
    rel=us@K%3
    if np.any(np.count_nonzero(rel,axis=1)==4): return "parallelogram",None
    rid=rel@pw
    aut=np.all(np.isin(act[:,rid],rid),axis=1)
    rep=act[aut].min(0)
    cos=rep[(((V[:,None,:]+rel[None,:,:])%3)@pw)].min(1)
    colorids=np.flatnonzero((rep==np.arange(2187))&np.all(V@K.T%3==0,axis=1))
    freq=np.bincount(rep,minlength=2187)
    mass=Counter()
    for c in colorids:
        key=min(int(rep[np.asarray(pi)[V[c]]@pw]) for pi in S3)
        mass[key]+=int(freq[c])*3**(1+q)
    mass[0]-=3
    assert sum(mass.values())==6*1093 and all(t%6==0 for t in mass.values())
    cols=[]; ws=[]; groups=[]
    for c,m in mass.items():
        if not m: continue
        p=V[c]; sizes=np.bincount(p,minlength=3)
        stab=[pi for pi in S3 if rep[np.asarray(pi)[p]@pw]==c]
        for w in W:
            if (2*int(p.sum())+w[1]+2*w[2])%3: continue
            if any(w[k]>cap6[z] for k,z in enumerate(sizes)): continue
            if any(tuple(w[pi.index(k)] for k in range(3))<w for pi in stab): continue
            cols.append(c); ws.append(w); groups.append(m//6)
    cols=np.asarray(cols); ws=np.asarray(ws)
    A=[]; b=[]
    def add(v,y):
        A.append(np.broadcast_to(v,len(cols)).astype(np.int64)); b.append(int(y))
    for c,n in mass.items():
        if n: add(cols==c,n//6)
    # Pairs and triples containing free singles and fixed core points:
    # distinct cap support points impose t-1 independent differences.
    for t in (2,3):
        for j in range(1,t+1):
            orbits={}
            for I in combinations(range(7),t-j):
                ix=int(rep[sum(int(pw[z]) for z in I)])
                orbits.setdefault(ix,[]).append(I)
            for Is in orbits.values():
                val=np.zeros(len(cols),np.int64)
                for k in range(3):
                    coeff=sum(np.all(V[cols][:,I]==k,axis=1) if I else 1 for I in Is)
                    binoms=np.array([comb(int(z),j) if z>=j else 0 for z in ws[:,k]])
                    val+=coeff*binoms
                add(val,len(Is)*comb(16,j)*(3**(8-t)-1)//2)
    WF=np.stack([layers(tuple(w)) for w in ws])
    occ=V.astype(np.int16).sum(1)
    active=np.unique(cols)
    phase=V@V[active].T%3
    ix=np.searchsorted(active,cols)
    for k in range(9):
        for z in np.unique(cos[np.isin(occ+k,(3,15,27))]):
            members=np.flatnonzero(rep==z)
            if k==0:
                if z==cos[0]: return "fixed 15-zero or noncap",None
                continue
            D=np.stack([(phase[members]==a).sum(0) for a in range(3)],axis=1)
            N=len(members)*comb(16,k)
            add(3*(D[ix]*WF[:,k,[0,2,1]]).sum(1)-N,-N)
    A=np.asarray(A); b=np.asarray(b)
    sc=np.maximum(1,np.maximum(np.max(abs(A),axis=1),abs(b)))
    M=A/sc[:,None]; y=b/sc
    res=linprog(np.zeros(len(cols)),A_eq=M,b_eq=y,bounds=(0,None),method="highs")
    if res.success: return "open relaxation",(len(cols),len(b))
    res=linprog(y,A_ub=-M.T,b_ub=np.zeros(len(cols)),bounds=(-1,1),method="highs")
    if not res.success: return "undecided",res.message
    w=np.rint(res.x*(10**12/sc)).astype(np.int64)
    assert sum(abs(int(t))*int(a) for t,a in zip(w,sc))<2**62
    gap=int(w@b)-1093*int(np.min(w@A))
    return ("exact exclusion" if gap<0 else "uncertified"),gap

seen=set(); results=Counter()
def visit(K):
    q=len(K)
    us=np.indices((3,)*q,dtype=np.int8).reshape(q,3**q).T if q else np.zeros((1,0),np.int8)
    ids=us@K%3@pw
    key=tuple(sorted(map(int,ids)))
    if key in seen: return
    seen.update(map(tuple,np.sort(act[:,ids],axis=1)))
    status,detail=check(K); results[q,status]+=1
    print("core",K.tolist(),status,detail,flush=True)
visit(np.empty((0,7),np.int8))
for q in range(1,4):
    uv=np.indices((3,)*q,dtype=np.int8).reshape(q,-1).T[1:]
    for piv in combinations(range(6),q):
        free=[(i,j) for i in range(q) for j in range(piv[i]+1,6) if j not in piv]
        grid=np.indices((3,)*len(free),dtype=np.int8).reshape(len(free),-1).T if free else [()]
        for lo in range(0,len(grid),128):
            g=grid[lo:lo+128]; M=np.zeros((len(g),q,7),np.int8)
            for i,j in enumerate(piv): M[:,i,j]=1
            for t,(i,j) in enumerate(free): M[:,i,j]=g[:,t]
            M[:,:,-1]=-M[:,:,:-1].sum(2)%3
            for K in M[np.all(np.count_nonzero(uv@M%3,axis=2)>=4,axis=1)]: visit(K)
print("audited orbit decisions",dict(results),flush=True)
```
