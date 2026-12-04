```python
from itertools import combinations, combinations_with_replacement
from collections import Counter, defaultdict, deque
from functools import lru_cache
from math import gcd
import time, multiprocessing as mp
import numpy as np

start=time.monotonic()
def lr(a,b,c,cap=10,rows=False):
    if sum(a)+sum(b)!=sum(c) or any(x>y for x,y in zip(a,c)):
        return [] if rows else 0
    cells=[(i,j) for i in range(len(c)) for j in range(c[i]-1,a[i]-1,-1)]
    grid=[[0]*z for z in c]; used=[0]*len(b); n=0; out=[]
    def visit(k):
        nonlocal n
        if k==len(cells):
            n+=1
            if rows: out.append(tuple(tuple(row[l:]) for row,l in zip(grid,a)))
            return
        i,j=cells[k]; lo=grid[i-1][j]+1 if i else 1
        hi=grid[i][j+1] if j+1<c[i] else len(b)
        for t in range(lo-1,min(hi,i+1)):
            if used[t]>=b[t] or (t and used[t]>=used[t-1]): continue
            grid[i][j]=t+1; used[t]+=1
            visit(k+1); used[t]-=1
            if n==cap: return
    visit(0)
    return out if rows else n

H=[]
for r in range(1,8):
    S=list(combinations(range(1,9),r))
    P={i:tuple(x-j for j,x in reversed(list(enumerate(i,1)))) for i in S}
    L={i:tuple(8*sum(k<=j for k in i)-r*j for j in range(1,8)) for i in S}
    by=defaultdict(list)
    for i in S: by[sum(P[i])].append(i)
    for ix,i in enumerate(S):
        for j in S[ix:]:
            for k in by[sum(P[i])+sum(P[j])]:
                if lr(P[i],P[j],P[k],2)!=1: continue
                l=tuple(9-x for x in k[::-1])
                H.append(L[i]+L[j]+L[l])
                if i!=j: H.append(L[j]+L[i]+L[l])
H=np.array(H,dtype=np.int32)
assert H.shape==(8499,21)
B=[tuple(Counter((m>>j).bit_count() for j in range(8)).values()) for m in range(128)]
cost=[sum(z*(z-1)//2 for z in b) for b in B]
rev=[int(f'{m:07b}'[::-1],2) for m in range(128)]
pats=[p for p in combinations_with_replacement(range(128),3) if sum(cost[m] for m in p)==13
      and p<=tuple(sorted(rev[m] for m in p))]
assert len(pats)==10933

def pack(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")
def bits(x):
    while x:
        k=x&-x; yield k.bit_length()-1; x^=k
def maximal(fs):
    a=[]
    for f in sorted(set(fs),key=int.bit_count,reverse=True):
        if not any(f&g==f for g in a): a.append(f)
    return a
def triple(cols,x):
    xx=[0]*21
    for j,k in zip(cols,x): xx[j]=int(k)
    W=[tuple(sum(xx[7*i+j:7*i+7]) for j in range(8)) for i in range(3)]
    d,r=divmod(sum(map(sum,W)),8)
    a,c,b=sorted(W,key=sum,reverse=True)
    nu=tuple(d-v for v in c[::-1])
    assert not r and nu[-1]>=0
    return a,b,nu

def pilot(p,K):
    ts=time.monotonic()
    cols=np.array([7*k+j for k,m in enumerate(p) for j in range(7) if m>>j&1])
    d=len(cols); w=cols%7+1
    F=np.vstack((H[:,cols],np.eye(d,dtype=np.int32)))
    F=np.unique(F//np.gcd.reduce(abs(F),axis=1)[:,None],axis=0)
    ac=np.array([u+v for m in p for u,v in zip(B[m],B[m][1:])])
    assert (F@ac).min()>0
    # Small ray sums are only a way to PROPOSE generators. The
    # triangulation boundary check below decides whether they suffice.
    rng=np.random.default_rng(108)
    screen=np.unique(np.r_[np.argsort(F@ac)[:60],rng.choice(len(F),64,replace=False)])
    G=[]
    for k in range(2,K+1):
        pool=[]
        def consume(pool):
            if not pool: return
            X=np.zeros((len(pool),d),dtype=np.int32)
            ix=np.array(pool)
            np.add.at(X,(np.arange(len(X))[:,None],ix),1)
            X=X[X@w%8==0]
            X=X[np.all(X@F[screen].T>=0,axis=1)]
            for chunk in np.array_split(X,max(1,(len(X)+127)//128)):
                sl=chunk@F.T
                for x,s in zip(chunk,sl):
                    if s.min()<0: continue
                    v=x//gcd(*map(int,x))
                    v*=8//gcd(8,int(w@v))
                    if not np.array_equal(v,x): continue
                    tight=F[s==0]
                    if len(tight)>=d-1 and np.linalg.matrix_rank(tight)==d-1:
                        G.append(x.copy())
        for t in combinations_with_replacement(range(d),k):
            pool.append(t)
            if len(pool)==8192: consume(pool); pool=[]
        consume(pool)
    G=np.array(G,dtype=np.int64)
    if len(G)<d or np.linalg.matrix_rank(G)<d:
        print(p,"insufficient proposed rays",len(G),flush=True);return
    faces={}
    for i,z in enumerate(F@G.T==0):
        if np.count_nonzero(z)>=d-1:
            faces[pack(z)]=i
    allr=(1<<len(G))-1
    assert allr not in faces
    facets=maximal(faces)
    @lru_cache(None)
    def triang(f,dim):
        if f.bit_count()==dim: return [tuple(bits(f))]
        fs=maximal(a for g in facets if (a:=f&g)!=f and a.bit_count()>=dim-1)
        if not fs: return []
        v=max(bits(f),key=lambda j:sum((g>>j)&1 for g in fs))
        return [tuple(sorted((v,)+s)) for g in fs if not (g>>v)&1
                for s in triang(g,dim-1)]
    sims=sorted(set(triang(allr,d)))
    if not sims:
        print(p,"no full simplices",flush=True);return
    print(p,"proposed rays",len(G),"simplices",len(sims),flush=True)
    j=next(j for j in range(d) if w[j]%2)
    wn=(w*pow(int(w[j]),-1,8))%8
    Z=G.copy(); Z[:,j]=(G@wn)//8
    az=ac.copy(); az[j]=int(ac@wn)//8
    assert np.all(G@wn%8==0) and int(ac@wn)%8==0
    E=np.eye(d,dtype=np.int64)
    ridge={}; bad=0; dets=Counter()
    closed=set(map(tuple,G.tolist())); strict=set()
    for sim in sims:
        Y=Z[list(sim)]; X=G[list(sim)]
        det=abs(round(float(np.linalg.det(Y))))
        if not det or det>100000:
            print(p,"uncertified simplex determinant",det,flush=True);return
        T=np.rint(det*np.linalg.inv(Y)).astype(np.int64)
        assert np.max(abs(T))<10**9 and np.array_equal(Y@T,det*E)
        dets[det]+=1
        for k in range(d):
            f=sim[:k]+sim[k+1:]
            if f not in ridge: ridge[f]=(sim[k],T[:,k].copy())
            elif ridge[f] is not None:
                v,u=ridge[f]
                if int(Z[sim[k]]@u)>=0:
                    print(p,"same-sided simplices: proposal not certified",flush=True);return
                ridge[f]=None
            else:
                print(p,"nonmanifold proposal",flush=True);return
        # The determinant and inverse are only proposals until the
        # normal-form group order and exact matrix product both agree.
        if det==1: reps=[(0,)*d]
        else:
            generators=set(map(tuple,(T%det).tolist())); reps=[(0,)*d]; known=set(reps)
            for u in reps:
                for v in generators:
                    z=tuple((a+b)%det for a,b in zip(u,v))
                    if z not in known: known.add(z);reps.append(z)
            assert len(reps)==det
        C=np.array(reps,dtype=np.int64)
        assert not np.any(C@X%det)
        closed.update(map(tuple,(C@X//det).tolist()))
        # g-epsilon*ac, with symbolic generic secondary perturbation in
        # trace coordinates, chooses open rather than closed outer facets.
        s=az@T
        for k in np.flatnonzero(s==0):
            s[k]=next(z for z in T[:,k] if z)
        R=np.where((C==0)&(s>0),det,C)
        strict.update(map(tuple,(R@X//det).tolist()))
    for f,neighbor in ridge.items():
        if neighbor is None: continue
        m=sum(1<<j for j in f)
        if not any(m&g==m for g in facets): bad+=1
    if bad:
        print(p,"unmatched interior facets",bad,"NO completeness claim",flush=True);return
    # A full-dimensional union inside the LR cone cannot omit an open
    # region: a generic segment to it must cross an unmatched inner facet.
    # This proves the ray cutoff did not truncate the answer.
    closed.discard((0,)*d)
    A=F[[faces[f] for f in facets]].astype(np.int64)
    # Check the final strictness test with ALL original inequalities, not
    # only the supporting facet representatives used for acceleration.
    R=np.array(sorted(closed,key=lambda x:(sum(x),x)),dtype=np.int64)
    Cmin=[]; Vmin=[]
    for x in R:
        s=A@x
        if any(np.all(v<=s) for v in Vmin): continue
        Cmin.append(x);Vmin.append(s)
    Vmin=np.array(Vmin)
    dist=Counter(); excess=Counter(); weakest=None; low=[]
    for x in sorted(strict,key=lambda x:(sum(x),x)):
        s=A@x
        if np.any(np.all(Vmin<s,axis=1)): continue
        assert np.min(F@x)>0
        # Existence of ANY positive closed residual is equivalent to
        # existence of an indecomposable closed residual. The closed
        # ray-plus-parallelepiped enumeration supplies all of the latter.
        tr=triple(cols,x); n=lr(*tr)
        dist[n]+=1; excess[sum(x)-d]+=1
        if weakest is None or n<weakest[0]: weakest=(n,x,tr)
        if n<4: low.append((x,tr,n))
    print("COMPLETE BASIS",p,"closed Hilbert basis",len(Cmin),"determinants",sorted(dets.items()),
          "degree-one candidates",len(strict),"actual degree-one basis",sum(dist.values()),
          "coefficients (10 means >=10)",sorted(dist.items()),"excess range",(min(excess),max(excess)),
          "below four",low[:5],"seconds",round(time.monotonic()-ts,1),flush=True)
    print("weakest",weakest,"witnesses",lr(*weakest[2],4,True),flush=True)

fork=mp.get_context("fork")
for p,k,secs in [((69,77,91),6,45),((41,42,42),10,30),((21,42,42),10,35),
                 ((38,42,42),9,30),((35,78,107),9,46),((71,77,79),9,50)]:
    assert p in pats
    proc=fork.Process(target=pilot,args=(p,k));proc.start();proc.join(secs)
    if proc.is_alive():
        proc.terminate();proc.join();print(p,"time limit, not certified",flush=True)
    elif proc.exitcode: print(p,"incomplete, worker exit",proc.exitcode,flush=True)
print("elapsed",round(time.monotonic()-start,1))
```
