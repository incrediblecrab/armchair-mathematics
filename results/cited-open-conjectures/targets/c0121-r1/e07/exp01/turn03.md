```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from itertools import permutations, product
from math import comb, prod
from random import Random
from time import monotonic
import numpy as np

# Independent coefficient-filtered Ptolemy multiplication. Fix just the four
# wing exponents; retain EVERY Laurent coefficient at those wing exponents.
T=((0,3),(3,6),(6,9),(0,9),(0,6),(0,2),(3,5),(6,8),(9,11))
U=tuple(256**i for i in range(10))
def digit(k,i): return ((k+128*sum(U[:i+1]))//U[i])%256-128
def arc(a,b): return tuple(sorted((a%12,b%12)))
def cross(a,b): return a[0]<b[0]<a[1]<b[1] or b[0]<a[0]<b[1]<a[1]
def conv(A,B):
    C=defaultdict(int)
    for k,v in A.items():
        for l,w in B.items(): C[k+l]+=v*w
    return dict(C)
@cache
def P(t):
    a,b=t
    if b-a in (1,11): return {0:1}
    if t in T: return {U[T.index(t)]:1}
    e=next(e for e in T if cross(e,t)); c,d=e
    A=Counter(conv(P(arc(a,c)),P(arc(b,d))))
    A.update(conv(P(arc(a,d)),P(arc(b,c))))
    return {k-U[T.index(e)]:v for k,v in A.items()}

def target(d,m):
    return ((1,4),(4,7),(7,10),(1,10),((1,7),(4,10))[d])+tuple(
        arc(3*i+2,3*i+4) if (m>>i)&1 else arc(3*i+1,3*i+3) for i in range(4))

def divide_binomial(A,i):
    # Exact long division by 1+x_i, verified by multiplication.
    byline=defaultdict(dict)
    for k,v in A.items():
        q=digit(k,i); byline[k-q*U[i]][q]=v
    B={}
    for o,line in byline.items():
        prev=0
        for q in range(min(line),max(line)+1):
            prev=line.get(q,0)-prev
            assert prev>=0
            if prev: B[o+q*U[i]]=prev
        assert prev==0
    assert conv(B,{0:1,U[i]:1})==A
    return B

@cache
def reduced(t):
    groups=defaultdict(dict)
    for k,v in P(t).items():
        w=tuple(digit(k,i) for i in range(5,9))
        assert all(abs(s)<=1 for s in w)
        b=k-sum(s*u for s,u in zip(w,U[5:9]))
        groups[w][b]=v
    out=[]
    for w,A in groups.items():
        for i,s in enumerate(w):
            if s==-1: A=divide_binomial(A,i)
        # One extra bit per positive wing contribution: total extracted
        # power of (1+x_i) is -w_i plus the positive contribution count.
        mask=sum(1<<i for i,s in enumerate(w) if s==1)
        out.append((w,tuple((k+mask*U[5],v) for k,v in A.items())))
    return tuple(out)

@cache
def bounds(t):
    W=[w for w,A in reduced(t)]
    return tuple(map(min,zip(*W))),tuple(map(max,zip(*W)))

def filtered(factors,W):
    assert all(sum(bounds(t)[1][i]>0 for t in factors)<=1 for i in range(4))
    # Greedy ordering affects memory use only. The suffix pruning below
    # discards a partial product only if independent exponent bounds exclude W.
    totalL=tuple(sum(bounds(t)[0][i] for t in factors) for i in range(4))
    totalH=tuple(sum(bounds(t)[1][i] for t in factors) for i in range(4))
    L=H=(0,)*4
    rem=list(factors)
    F={(0,)*4:{0:1}}
    while rem:
        opts=[]
        for t in sorted(set(rem)):
            l,h=bounds(t)
            NL=tuple(x+y for x,y in zip(L,l))
            NH=tuple(x+y for x,y in zip(H,h))
            lb=tuple(max(a,w-b+y) for a,w,b,y in zip(NL,W,totalH,NH))
            ub=tuple(min(b,w-a+x) for b,w,a,x in zip(NH,W,totalL,NL))
            opts.append((prod(b-a+1 for a,b in zip(lb,ub)),len(reduced(t)),t,NL,NH,lb,ub))
        _,_,t,L,H,lb,ub=min(opts)
        rem.remove(t)
        G={}
        for w,A in F.items():
            for dw,B in reduced(t):
                v=tuple(a+b for a,b in zip(w,dw))
                if not all(a<=s<=b for a,s,b in zip(lb,v,ub)): continue
                C=G.setdefault(v,{})
                for k,coef in A.items():
                    for l,mult in B:
                        p=k+l; C[p]=C.get(p,0)+coef*mult
        F=G
    assert set(F)=={W}
    blocks=[]
    for key,v in F[W].items():
        mask=(key+128*sum(U[:5]))//U[5]
        assert 0<=mask<16
        o=tuple(digit(key,i) for i in range(5))
        n=tuple(-w+((mask>>i)&1) for i,w in enumerate(W))
        assert min(n)>=0
        blocks.append((o,n,v))
    Z={o[4] for o,n,v in blocks}
    assert len(Z)==1
    return Z.pop(),blocks

def tensor(blocks):
    lo=tuple(min(o[i] for o,n,v in blocks) for i in range(4))
    hi=tuple(max(o[i]+n[i] for o,n,v in blocks) for i in range(4))
    A=np.zeros(tuple(b-a+1 for a,b in zip(lo,hi)),dtype=object)
    bins={}
    for o,n,v in blocks:
        if n not in bins:
            Pn=np.array(1,dtype=object)
            for s in n: Pn=np.multiply.outer(Pn,np.array([comb(s,t) for t in range(s+1)],dtype=object))
            bins[n]=Pn
        sl=tuple(slice(o[i]-lo[i],o[i]-lo[i]+n[i]+1) for i in range(4))
        A[sl]+=v*bins[n]
    return lo,A

def describe(moved,lo,j,ir,z,W):
    other=np.unravel_index(ir,moved.shape[:-1])
    fixed=list(map(int,other)); fixed.insert(j,0)
    fixed=[None if i==j else v+lo[i] for i,v in enumerate(fixed)]
    r=moved.reshape(-1,moved.shape[-1])[ir]
    ix=np.flatnonzero(r)
    return tuple(fixed)+(z,)+W,lo[j]+int(ix[0]),tuple(map(int,r[ix[0]:ix[-1]+1]))

def analyze(A,lo,z,W,case):
    global best
    for j in range(4):
        moved=np.moveaxis(A,j,-1); rows=moved.reshape(-1,moved.shape[-1])
        lengths=np.count_nonzero(rows,axis=1)
        stats["nonempty full rows"]+=int(np.count_nonzero(lengths))
        stats["nonsingleton"]+=int(np.count_nonzero(lengths>=2))
        stats["longest"]=max(stats["longest"],int(lengths.max()))
        if rows.shape[1]<3: continue
        up=rows[:,1:]>rows[:,:-1]; down=rows[:,1:]<rows[:,:-1]
        bad=np.flatnonzero(np.any(np.maximum.accumulate(down,axis=1)&up,axis=1))
        if len(bad):
            return ("nonunimodal",case,j,describe(moved,lo,j,int(bad[0]),z,W))
        C=rows[:,1:-1]**2; D=rows[:,:-2]*rows[:,2:]
        good=D!=0; stats["positive-neighbor triples"]+=int(np.count_nonzero(good))
        bad=np.flatnonzero(C<D)
        if len(bad):
            ir,it=np.unravel_index(int(bad[0]),C.shape)
            return ("midpoint deficit",case,j,lo[j]+int(it)+1,describe(moved,lo,j,int(ir),z,W))
        if not np.any(good): continue
        # Float only proposes a minimizer. An exact cross-product comparison
        # certifies that none is smaller; correct the proposal if necessary.
        vf=np.full(C.shape,np.inf)
        np.divide(C.astype(float),D.astype(float),out=vf,where=good)
        ix=int(vf.argmin())
        while True:
            n=int(C.flat[ix]); d=int(D.flat[ix]); ratio=Fraction(n,d)
            better=np.flatnonzero(C*ratio.denominator<D*ratio.numerator)
            if not len(better): break
            ix=int(better[0])
        if best is None or ratio<best[0]:
            ir,it=np.unravel_index(ix,C.shape)
            best=(ratio,case,j,lo[j]+int(it)+1,describe(moved,lo,j,int(ir),z,W))

def sampleW(factors,rng):
    W=[0]*4
    for t in factors:
        A=P(t); k=rng.choices(list(A),weights=list(A.values()),k=1)[0]
        for i in range(4): W[i]+=digit(k,5+i)
    return tuple(W)

rng=Random(912032)
start=monotonic()
stats=Counter(); best=None
jobs=[(1,8,(8,4,8),(-6,-16,-5,-6))]
routes=list(permutations((1,2,4,8),3))
for cycle in range(3):
    dm=list(product(range(2),range(16))); rng.shuffle(dm)
    for i,(d,m) in enumerate(dm): jobs.append((d,m,routes[(i+7*cycle)%24],None))
clusters=set()
for d,m,r,W in jobs:
    if monotonic()-start>225: break
    powers=(1,r[0],1,r[1],r[2],1,1,1,1)
    factors=[t for t,n in zip(target(d,m),powers) for _ in range(n)]
    if W is None: W=sampleW(factors,rng)
    z,blocks=filtered(factors,W)
    lo,A=tensor(blocks)
    if stats["wing fibers"]==0:
        row=A[6-lo[0],:,-1-lo[2],-6-lo[3]]
        ix=np.flatnonzero(row); q0=lo[1]+int(ix[0])
        assert z==-5 and q0==-13 and len(ix)==20
        assert Fraction(row[-3-lo[1]]**2,row[-4-lo[1]]*row[-2-lo[1]])==Fraction(823937964120524000,662724946104838609)
        print("independent Ptolemy row",q0,tuple(row[ix[0]:ix[-1]+1]),flush=True)
    stats["wing fibers"]+=1; clusters.add((d,m))
    stats["nonzero coefficients"]+=int(np.count_nonzero(A))
    fail=analyze(A,lo,z,W,(d,m,r))
    if fail:
        print("FAIL",fail,flush=True)
        break
print("wing fibers tested in",len(clusters),"target clusters:",dict(stats))
print("smallest certified ratio and full row",best)
```
