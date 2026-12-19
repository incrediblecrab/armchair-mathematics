```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"

import time, math
from collections import Counter
from itertools import combinations
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog

masks = """
1b5bdbbfbfd3f1 1b7acfbfb7d7f4 1bbdf3bfb7cff8 1bdadfbfafd7f0 1bdbf7e6ef73cc 1bfedfbfa7c7f0 1dbcbfe77fbbf0 1dfce75fdfeaf8 1f7cdfbfcfb3f0 1fbbeb9d7fabe8 1fd7dfafafd3f0 2bdbd7abff9bf0 357bf3bfafd7f8 3779d79fdfebf8 377bdfaf9f67d5 377bdfafafd3f0 3797dfa7bfdbf4 3dfe76dedf5ff0 3ed3dfbfafd3f0 3f995ebfbfdbf0 3fdb5ebfafd3f0 3fdbd7aa7d9ff0 5af6dfbfafd7f0 5af7f7e7afd73c 5b6ff37fafd7b8 5fc7bf3fafd3f0 66febb6f7fbbf0 66fff2eedfafb8 6fcf7eeedf63d1 72b7def6df4fd8 7677db7f77cbd8 767adeff6fd3f0 767bbb7f5fb3f0 767bbb7f779bf0 775b7afef71ff0 776b9fbfb7d3f0 777b1fbfb7d3f0 77b7addedf1ff0 7b8d76feffd3f0 7baf7e6f5fabf0 7baf7e775f9bf0 7cd57ef6ff9bf0 7ce7bf6f6fb3f0 7ce7bf776fb3e8 7cf67efe9f67f0 7cf67efee767cc 7cf73f776fb3e8 7d4d7ef6ffabe8 7d6e7efeaf57f0 7d6e7efeaf67e8 7d6f7eeed767d4
1bbdebdfb7cff8 1bbdf7d7dfdbf0 1bbdf7efd7e3f0 1bbdf7efe7e3f0 1bbeefd7dfdbf0 1bbefbcfefebb8 1bfed79fdfdbf0 1f79efdfd7e3f0 1f7cdfbf9fe3f0 1f7dcfdfd7e3f0 1fd7dfaf9fe3f0 357be7d7dfdbf8 377bdfaf57afd6 377bdfaf9fe3f0 3797df8fdfebf4 37b3efdfd7e3f0 3cd5dfcfefebf8 3cf7d79fdfdbf0 3cfabfcfefebb8 3cfe9f9fdfdbf0 3eb5dfbf9fe3f0 3fbd5ebf9fe3f0 5a7befd7dfdbf0 5a7bfbcfefebb8 5a7edfb7dfdbf0 5a7efb6fefebb8 5af6f3f7f7f33c 5af6f76fefebb8 5fc7bf3f9fe3f0 767abf7f5fe3f0 77587efeffe3f0 7763dfbfb7e3f0
""".split()
assert len(set(masks)) == len(masks) == 83
prior = set("""
1bdbf7e6ef73cc 1fbbeb9d7fabe8 2bdbd7abff9bf0 72b7def6df4fd8
1b5bdbbfbfd3f1 1b7acfbfb7d7f4 1bbdf3bfb7cff8 1bdadfbfafd7f0 1bfedfbfa7c7f0 1dbcbfe77fbbf0
""".split())

n = 11
pairs = list(combinations(range(n), 2))
idx = {e:k for k,e in enumerate(pairs)}
ii,jj = np.triu_indices(n)
off = ii != jj
d = len(ii)
I = np.eye(n,dtype=np.int64)
J = np.ones(n,dtype=np.int64)
ALL = (1<<n)-1

def part_ok(a):
    w = [0]*(1<<n)
    for s in range(1,1<<n):
        b = s & -s
        t = s ^ b
        w[s] = max(w[t],1+w[t & a[b.bit_length()-1]])
    return any((w[s]<=1 and w[s^ALL]<=3) or (w[s]<=2 and w[s^ALL]<=2)
               for s in range(1<<n))

# Enumerate unlabeled four-color partitions once. A label Gram has entries
# [same label]-1/4. Its residual inequality is precisely 5f-h>0 for
# a violation, even if every potentially harmful edge deletion is allowed.
joins = [[sum(1<<idx[u,i] for u in range(i) if s>>u&1)
          for s in range(1<<i)] for i in range(n)]
label_masks = []
def gen(i,B,m):
    if i == n:
        if len(B)==4: label_masks.append(m)
        return
    if len(B)+n-i<4: return
    for j,b in enumerate(B):
        gen(i+1,B[:j]+[b|1<<i]+B[j+1:],m|joins[i][b])
    if len(B)<4: gen(i+1,B+[1<<i],m)
gen(0,[],0)
assert len(label_masks)==145750
bitids = np.array([idx[int(i),int(j)] for i,j in zip(ii[off],jj[off])],np.uint64)

def data(h):
    h = int(h,16)
    A = np.zeros((n,n),np.int64)
    M = np.zeros_like(A)
    a = [0]*n
    for k,(i,j) in enumerate(pairs):
        if h>>k&1:
            A[i,j]=A[j,i]=1
            a[i] |= 1<<j
            a[j] |= 1<<i
    assert not part_ok(a)
    for i,j in pairs:
        if A[i,j]:
            a[i] ^= 1<<j
            a[j] ^= 1<<i
            # Any subtemplate missing this entire join now has a budget
            # partition. Only these provably mandatory joins are fixed to 1.
            M[i,j]=M[j,i]=int(part_ok(a))
            a[i] ^= 1<<j
            a[j] ^= 1<<i
    f = [(s & h).bit_count() for s in label_masks]
    m = min(f)
    ss = np.array([s for s,v in zip(label_masks,f) if v<=m+2],dtype=np.uint64)
    same = ((ss[:,None]>>bitids)&1).astype(np.int64)
    L = np.zeros((len(ss),d),np.int64)
    e = A[ii[off],jj[off]]
    L[:,off] = (1+4*e)*same-(1-e)
    return A,M,L

def primitive(R):
    return R//np.maximum(1,np.gcd.reduce(abs(R),axis=-1,keepdims=True))

def fit(A,M,W):
    rho=max(0.001,2*np.sqrt(np.mean(W**2)))
    Z=np.zeros((n,n)); U=Z.copy()
    p=rho/(rho+2*W)
    for _ in range(85):
        t=p*(Z-U)
        t1=t+p-1
        T=np.where(M,t1,np.where(A,np.minimum(t,np.maximum(t1,-0.5)),t))
        e,V=np.linalg.eigh(T+U)
        Z=(V*np.maximum(e,0))@V.T
        U+=T-Z
    q=256
    H=np.rint(q*V*np.sqrt(np.maximum(e,0))).astype(np.int64)
    K=H@H.T
    assert np.max(abs(K))+q*q < 700_000_000
    present=(K+q*q*A)**2
    r=np.where(M,present,np.maximum(present,K*K))
    return primitive(16*r[ii,jj]-9*q**4)

def constraints(A,path):
    P=[*I,*(J-4*I)]
    for i in range(n):
        for a,b in ((0,1),(1,8),(1,4)):
            P.append(primitive(16*(b-a)**2*A[i]-9*b*b*I[i]-9*b*(b-2*a)*J))
    m=len(P)
    for s,k,sgn in path:
        S=np.array([(s>>j)&1 for j in range(n)],dtype=np.int64)
        P.append(primitive(sgn*(64*S-k*J)))
    P=np.array(P)
    a,b=np.tril_indices(len(P))
    R=primitive(P[a][:,ii]*P[b][:,jj]+P[a][:,jj]*P[b][:,ii])
    C=8*((J-I)[:,ii]*A[:,jj]+(J-I)[:,jj]*A[:,ii])-9
    return np.vstack([R,C]), np.r_[(a<m)&(b<m),np.ones(n,bool)]

def certify(R,scale,strict,m):
    ix=np.flatnonzero(m>1e-12)
    if not len(ix): return None
    ys=[Fraction(round(float(m[i])*(1<<42)),(1<<42)*int(scale[i])) for i in ix]
    den=math.lcm(*(y.denominator for y in ys))
    z=np.array([v.numerator*(den//v.denominator) for v in ys],dtype=object)
    c=z@R[ix].astype(object)
    # All coefficients multiply nonnegative W entries; every one is
    # actually positive at a full-support point. This also handles a dual
    # that vanishes on an equality face but is nonzero off that face.
    if max(c)<=0 and (min(c)<0 or any(y and strict[i] for i,y in zip(ix,ys))):
        return len(ix),int(max(c)<0)
    return None

def solve(A,M,L,path,inherit,rounds):
    P,ps=constraints(A,path)
    pf=P/np.max(abs(P),axis=1)[:,None]
    lf=L/5.
    used=np.zeros(len(P),bool); used[-n:]=True
    ul=np.zeros(len(L),bool)
    ul[np.argsort(lf.sum(1),kind="stable")[:8]]=True
    G=list(inherit)
    if not G: G.append(fit(A,M,np.ones((n,n))/n**2))
    squares=[]
    for it in range(rounds):
        R=np.vstack([P[used],L[ul],*G,*squares])
        st=np.r_[ps[used],np.ones(ul.sum()+len(G),bool),np.zeros(len(squares),bool)]
        sc=np.max(abs(R),axis=1)
        res=linprog(np.r_[np.zeros(d),-1.],A_ub=np.c_[-R/sc[:,None],st.astype(float)],
                    b_ub=np.zeros(len(R)),A_eq=[np.r_[np.ones(d),0]],b_eq=[1.],
                    bounds=[(0,None)]*d+[(None,None)],method="highs-ds")
        if not res.success: raise RuntimeError(res.message)
        v=np.maximum(res.x[:-1],0)
        t=res.x[-1]
        W=np.zeros((n,n)); W[ii,jj]=W[jj,ii]=v/(1+off.astype(int))
        if t<1e-8:
            c=certify(R,sc,st,np.maximum(-res.ineqlin.marginals,0))
            if c is not None: return True,G,W,c
        pv=pf@v-t*ps
        ids=np.flatnonzero((~used)&(pv<1e-9))
        used[ids[np.argsort(pv[ids],kind="stable")[:60]]]=True
        lv=lf@v-t
        ids=np.flatnonzero((~ul)&(lv<1e-9))
        ul[ids[np.argsort(lv[ids],kind="stable")[:10]]]=True
        e,U=np.linalg.eigh(W)
        for k in np.flatnonzero(e < -1e-6)[:5]:
            a=np.rint(192*U[:,k]).astype(np.int64)
            squares.append(primitive(a[ii]*a[jj]))
        g=fit(A,M,W)
        if not any(np.array_equal(g,r) for r in G): G.append(g)
    return False,G,W,None

sets=np.array([[(s>>j)&1 for j in range(n)] for s in range(1,ALL)
               if s.bit_count()<=4],dtype=np.int64)
sm=sets@(1<<np.arange(n))
sz=sets.sum(1)
def split_point(W,path):
    x=W.sum(1)
    means=sets@x
    vari=np.einsum("ij,ij->i",sets@W,sets)-means**2
    lo=np.zeros(len(sets),int)
    hi=np.minimum(64,16*sz)
    for s,k,sgn in path:
        if sgn==1: lo[sm==s]=np.maximum(lo[sm==s],k)
        else: hi[sm==s]=np.minimum(hi[sm==s],k)
    val=(np.maximum(vari,0)+0.00015*((hi-lo)/64)**2)/sz**0.85
    val[hi-lo<2]=-1
    i=int(val.argmax())
    assert val[i]>=0
    return int(sm[i]),int(np.clip(np.rint(64*means[i]),lo[i]+1,hi[i]-1))

start=time.monotonic()
done=set(prior)
results=[]
todo=[h for h in masks if h not in done]
# Interleave twin-free and twin-bearing cases so both populations are tested.
free=[h for h in todo if masks.index(h)<51]
tw=[h for h in todo if masks.index(h)>=51]
todo=[y for i in range(max(len(free),len(tw))) for xs in (free,tw) for y in xs[i:i+1]]
for h in todo:
    if time.monotonic()-start>258: break
    A,M,L=data(h)
    stack=[((),[])]
    visited=leaves=0
    cuts=[]
    while stack and visited<31 and time.monotonic()-start<261:
        path,grams=stack.pop()
        ok,G,W,c=solve(A,M,L,path,grams,17 if not path else 15)
        visited+=1
        if ok:
            leaves+=1
        else:
            s,k=split_point(W,path)
            cuts.append((s,k))
            for sign in (-1,1): stack.append((path+((s,k,sign),),G))
    if not stack: done.add(h)
    results.append((h,int(M.sum()//2),visited,leaves,len(stack)))
    print("tree mask,mandatory joins,nodes,exact leaves,pending:",
          *results[-1],"cuts" if not stack else "",cuts if not stack else "",
          "elapsed",round(time.monotonic()-start,1),flush=True)
print("cumulative certified",sum(h in done for h in masks[:51]),"/51 free;",
      sum(h in done for h in masks[51:]),"/32 twin-bearing")
print("still open", " ".join(h for h in masks if h not in done))
```
