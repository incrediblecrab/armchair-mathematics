```python
from itertools import combinations, product
from collections import Counter
import numpy as np
import time

# Test unbounded slices in a different coordinate system from the width test.
# t_i is the excess of the first i parts of lambda+mu over those of nu.
# Fix only t, NOT any of the three partition widths. Increasing input gaps
# at fixed t adds a boundary (A,B,A+B), whose coefficient is exactly one.
n = 7
start = time.monotonic()

def part(g):
    return tuple(sum(g[i:]) for i in range(len(g)+1))

def cost(g):
    c = run = 0
    for x in g:
        run = 0 if x else run+1
        c += run
    return c

def lr(a,b,v,cap=None,words=False):
    if any(x>y for x,y in zip(a,v)) or sum(a)+sum(b)!=sum(v):
        return [] if words else 0
    cells=[(i,j) for i in range(len(v)) for j in range(v[i]-1,a[i]-1,-1)]
    ix={x:k for k,x in enumerate(cells)}
    nb=[(ix.get((i-1,j),-1),ix.get((i,j+1),-1),i) for i,j in cells]
    u,w,out=[0]*len(b),[0]*len(cells),[]
    cnt=0
    def rec(k):
        nonlocal cnt
        if k==len(w):
            cnt+=1
            if words: out.append(tuple(x+1 for x in w))
            return
        t,r,i=nb[k]
        for x in range(w[t]+1 if t>=0 else 0,
                       1+min(i,len(b)-1,w[r] if r>=0 else len(b)-1)):
            if u[x]==b[x] or (x and u[x]==u[x-1]): continue
            u[x]+=1
            w[k]=x
            rec(k+1)
            u[x]-=1
            if cap is not None and cnt>=cap: return
    rec(0)
    return out if words else cnt

def horn_rows():
    slopes, km = [], []
    for r in range(1,n):
        S=list(combinations(range(n),r))
        p={I:tuple(x-j for j,x in reversed(list(enumerate(I)))) for I in S}
        idx={}
        for K in S: idx.setdefault(sum(p[K]),[]).append(K)
        pref={I:np.cumsum([int(i in I) for i in range(n)])[:-1] for I in S}
        for I,J in product(S,repeat=2):
            for K in idx.get(sum(p[I])+sum(p[J]),[]):
                if lr(p[I],p[J],p[K],2)!=1: continue
                slopes.append(np.r_[pref[I]-pref[K],pref[J]-pref[K]])
                km.append([int(j in K) for j in range(n)])
    return np.array(slopes,dtype=np.int16),np.array(km,dtype=np.int16)

H,K=horn_rows()
assert len(H)==2042 and H.min()==0
arms=sorted((g for g in product((0,1),repeat=6) if cost(g)<=5))
support=[(a,b) for i,a in enumerate(arms) for b in arms[i:] if cost(a)+cost(b)<=5]

def flows(t):
    # f[i,j], i<j, is the number of i-letters in row j (zero-based).
    # All f are enumerated by allocating the t_i units crossing each cut.
    f=np.zeros((7,7),dtype=np.int16)
    rem=list(t)
    def row(i):
        if i==6:
            yield f.copy()
            return
        def put(j,left):
            if j==7:
                if not left: yield from row(i+1)
                return
            hi=min([left]+rem[i:j])
            for x in range(left if j==6 else 0,hi+1):
                f[i,j]=x
                for l in range(i,j): rem[l]-=x
                yield from put(j+1,left-x)
                for l in range(i,j): rem[l]+=x
            f[i,j]=0
        yield from put(i+1,rem[i])
    return np.array(list(row(0)),dtype=np.int16)

def threshold_masks(F):
    # Once nu is a partition, column strictness and ballotness are exactly
    # the twelve separate gap lower bounds below. Ballotness at j=i+1
    # also implies nonnegative diagonal entries by downward induction.
    P=np.cumsum(F,axis=1)
    S=np.cumsum(F[:,:,::-1],axis=2)[:,:,::-1]
    M=np.zeros((len(F),12),dtype=np.int16)
    for i in range(6):
        for k in range(i+1):
            M[:,i]=np.maximum(M[:,i],P[:,k,i+1]-(P[:,k-1,i] if k else 0))
        for j in range(i+1,7):
            M[:,6+i]=np.maximum(M[:,6+i],S[:,i,j]-(S[:,i+1,j+1] if j<6 else 0))
    def bits(v):
        return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")
    masks=[[bits(col<=s) for s in range(int(col.max())+1)] for col in M.T]
    return masks,(1<<len(F))-1

def triple(x,delta):
    a,b=part(x[:6]),part(x[6:])
    return a,b,tuple(int(i+j+k) for i,j,k in zip(a,b,delta))

stats=Counter()
mins={}
survivor=None
samples=0
for tup in product((1,2),repeat=6):
    if tup>tup[::-1]: continue
    t=np.array((0,)+tup+(0,),dtype=np.int16)
    delta=t[:-1]-t[1:]
    dg=delta[:-1]-delta[1:]
    const=-(K@delta)
    # Strict Horn means H*x + const >= 1. Slopes are nonnegative.
    F=flows(tup)
    assert np.all(F.sum(axis=(1,2))>0)
    for i in range(6):
        assert np.all(F[:,:i+1,i+1:].sum(axis=(1,2))==tup[i])
    masks,allbits=threshold_masks(F)
    # Past B every slope, gap threshold and zero/nonzero test has stabilized.
    B=max(1-int(const.min()),1-int(dg.min()),max(map(len,masks)),2)
    assert B<=30
    def cnt(x):
        e=allbits
        for v,L in zip(x,masks): e &= L[min(v,len(L)-1)]
        return e.bit_count()
    for a,b in support:
        if tup==tup[::-1] and (a,b)>tuple(sorted((a[::-1],b[::-1]))): continue
        x0=a+b
        free=tuple(i for i,v in enumerate(x0) if v)
        upper=np.array([B*v for v in x0],dtype=np.int16)
        vmax=upper[:6]+upper[6:]+dg
        basecost=cost(a)+cost(b)
        if min(vmax)<0 or 15-basecost-cost(vmax)<10: continue
        if (H@upper+const).min()<1: continue
        stats["support boxes with strict d>=10 lifts"]+=1
        seen=set()
        def visit(x):
            global samples,survivor
            if x in seen or survivor is not None: return
            seen.add(x)
            X=np.asarray(x,dtype=np.int16)
            v=X[:6]+X[6:]+dg
            def raise_one(options):
                for i in options:
                    if x[i]<B:
                        visit(x[:i]+(x[i]+1,)+x[i+1:])
            if v.min()<0:
                j=int(np.argmin(v))
                raise_one(i for i in (j,6+j) if x0[i])
                return
            k=cnt(x)
            if k>=4:
                stats["certified orthant leaves"]+=1
                if k<mins.get("seed",(10**9,))[0]:
                    tr=triple(x,delta)
                    assert lr(*tr)==k
                    mins["seed"]=(k,tr,tup,x)
                if samples<100 and (len(seen)==1 or k==4):
                    assert lr(*triple(x,delta),4)==4
                    samples+=1
                return
            h=H@X+const
            bad=np.flatnonzero(h<1)
            if len(bad):
                useful=[i for i in free if x[i]<B]
                if not useful: return
                S=H[bad][:,useful]
                choices=S[int(np.argmin(np.count_nonzero(S,axis=1)))]
                raise_one(i for i,z in zip(useful,choices) if z)
                return
            d=15-basecost-cost(v)
            if d<10:
                raise_one(i for i in free if v[i%6]==0)
                return
            tr=triple(x,delta)
            assert lr(*tr)==k
            survivor=(k,d,tr,tup,x)
        visit(x0)
        stats["distinct nodes across boxes"]+=len(seen)
        if survivor is not None: break
    stats["deficit vectors modulo reversal"]+=1
    if survivor is not None: break
print("all tested rank-seven root-deficit coordinates in {1,2}, input widths unbounded")
print(dict(stats),"direct tableau spot-checks",samples)
print("smallest seed encountered:",mins.get("seed"))
if mins:
    print("first four LR reading words:",lr(*mins["seed"][1],4,True))
print("uncovered strict boundary of dimension >=10:",survivor)
if survivor is not None and survivor[0]==3:
    tr=survivor[2]
    for m in range(2,7):
        z=lr(*(tuple(m*x for x in p) for p in tr))
        print("stretch",m,z,flush=True)
        if z not in (2*m+1,(m+1)*(m+2)//2): break
print("seconds",round(time.monotonic()-start,2))
```
