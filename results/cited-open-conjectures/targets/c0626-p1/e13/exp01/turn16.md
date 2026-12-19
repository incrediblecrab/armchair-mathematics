```python
from itertools import product, combinations, combinations_with_replacement
from functools import lru_cache
from collections import Counter
import numpy as np

# Joint scalar test for all 2,724 remaining transverse profiles, not just
# printed examples. Work up to sign, WITHOUT assuming the scalar total is
# nonzero. A row is selected minus unselected, exactly as in the split test.
p3=3**np.arange(3)
Y=np.arange(27,dtype=np.int16)[:,None]//p3%3
p4=3**np.arange(4)
Q=np.arange(81,dtype=np.int16)[:,None]//p4%3
add=((Q[:,None]+Q[None,:])%3)@p4
sub=((Q[:,None]-Q[None,:])%3)@p4
holes=(13,26,31,37,39,40,62,74,78,80)
for h in (holes,(36,72)):
    forms=Q[np.all(Q@Q[list(h)].T%3!=0,axis=1)]
    span={0}; basis=[]
    for a in forms:
        if int(a@p4) not in span:
            basis.append(int(a@p4))
            span={int(((Q[x]+j*a)%3)@p4) for x in span for j in range(3)}
    assert len(basis)==4
    print("basis nonvanishing everywhere on holes:",basis,flush=True)

# Enumerate one of each complementary pair of indexed halves (omit index
# 17). Small lookup tables find their transverse sums without a large DP.
ix=np.array(list(combinations(range(17),9)))
masks=(1<<ix).sum(axis=1)
sel=((masks[:,None]>>np.arange(18))&1).astype(np.int8)
signed=2*sel-1
binary=((np.arange(512)[:,None]>>np.arange(9))&1).astype(np.int8)
lo=masks&511; hi=masks>>9
@lru_cache(None)
def fit(h,ns):
    if not ns: return bool(h)
    n=ns[0]
    if n>len(h): return False
    if len(ns)==1: return True
    hs=set(h)
    for a in combinations(h,n):
        dif=sub[list(a),a[0]]
        er=tuple(x for x in h if all(int(z) in hs for z in add[x,dif]))
        if fit(er,ns[1:]): return True
    return False

@lru_cache(None)
def forbidden(shape):
    # Rebuild the previous necessary Minkowski test for this shape.
    start=0; key=np.zeros(len(ix),dtype=int); ws=[]
    for n in shape:
        if n==1: break
        j=sel[:,start:start+n].sum(axis=1)
        key=key*4+np.minimum(j,n-j)
        start+=n; ws.append(n)
    forbid=[]
    for k in np.unique(key):
        x=int(k); ns=[]
        for n in reversed(ws):
            s=x%4; x//=4
            if s:
                a,b=divmod(n,s)
                ns.extend([a]*(s-b)+[a+1]*b)
        if not fit(holes,tuple(sorted(ns,reverse=True))): forbid.append(k)
    return np.isin(key,forbid)

rng=np.random.default_rng(8149)
@lru_cache(None)
def signs(real):
    # Bx prescribes +/-1 on genuine rows and arbitrary field elements on
    # auxiliary basis rows. Fix its first genuine value to +1 up to sign.
    return np.array(list(product((1,),*[(1,2)]*(real-1),
                                *[(0,1,2)]*(14-real))),dtype=np.int8)

def scalar(y,fixed,rows):
    free=np.setdiff1d(np.arange(18),fixed)
    e=signed[rows][:,free]
    e=e[rng.permutation(len(e))]
    pool=np.vstack((e[:60],np.eye(14,dtype=np.int8)))%3
    # Pick independent ORIGINAL rows; keep auxiliary unit rows if needed.
    red={}; picked=[]
    for j,u in enumerate(pool):
        a=u.copy()
        for i,z in sorted(red.items()):
            if a[i]: a=(a-a[i]*z)%3
        nz=np.flatnonzero(a)
        if len(nz):
            i=int(nz[0]); red[i]=(a*a[i])%3
            picked.append(j)
            if len(picked)==14: break
    real=sum(i<min(len(e),60) for i in picked)
    B=pool[picked]
    aug=np.column_stack((B,np.eye(14,dtype=np.int8)))
    for i in range(14):
        j=i+int(np.flatnonzero(aug[i:,i])[0])
        aug[[i,j]]=aug[[j,i]]
        z=(aug[i]*aug[i,i])%3
        aug=(aug-aug[:,i,None]*z)%3; aug[i]=z
    inv=aug[:,14:]
    assert np.array_equal(B@inv%3,np.eye(14))
    # Screen most sign assignments on a few additional genuine rows
    # before recovering scalar labelings. All arithmetic fits int8.
    es=e@inv%3
    R=signs(real)
    for j in range(0,len(e),10):
        R=R[np.all(R@es[j:j+10].T%3!=0,axis=1)]
        if len(R)<=32:
            R=R[np.all(R@es[j+10:].T%3!=0,axis=1)]
            break
    X=np.zeros((len(R),18),dtype=np.int8)
    X[:,free]=R@inv.T%3
    af=(Q[:,0,None]+Q[:,1:]@y.T)%3
    distances=np.count_nonzero(X[:,None,:]!=af,axis=2).min(axis=1)
    return tuple(sorted(Counter(map(int,distances)).items())),int(np.sum(X.sum(axis=1)%3==0))

# Enumerate the relevant support and multiplicity orbits, with an affine
# frame fixed. Construct coordinates from the orbit itself (no transcription).
frame=[0,1,3,9]
order=np.array(frame+[i for i in range(27) if i not in frame])
lab=np.argsort(order)
mats=Y[np.array(list(product(range(1,27),repeat=3)))]
lin=((Y[None,:,:]@mats)%3)@p3
lin=lin[np.all(np.sort(lin,axis=1)==np.arange(27),axis=1)]
ay=((Y[:,None]+Y[None,:])%3)@p3
aff=np.concatenate([lab[ay[t,lin[:,order]]].astype(np.uint8) for t in range(27)])
bits=1<<np.arange(27,dtype=np.uint32)
pre=np.bitwise_or.reduce(bits[np.argsort(aff,axis=1)[:,:4]],axis=1)
seen=np.zeros(1<<23,dtype=bool)
expected={18:10,17:40,16:325,15:1751,14:598}
# 15 occupied cells: 3 twos, or one four, or a three and a two.
# 14 occupied cells: 4 twos, or a four and a two, or one five.
stats=Counter(); zero=Counter(); labeled=Counter(); remaining=[]
for k in (18,17,16,15,14):
    extra=np.array([np.bincount(a,minlength=k) if a else np.zeros(k,dtype=int)
                    for a in combinations_with_replacement(range(k),18-k)],dtype=np.int8)
    if k==14:
        extra=extra[(extra.max(axis=1)!=2)]
    keys=8**np.arange(k,dtype=np.int64)
    num=0
    for tail in combinations(range(4,27),k-4):
        tmask=sum(1<<(i-4) for i in tail)
        if seen[tmask]: continue
        mask=15+(tmask<<4)
        idx=np.array((0,1,2,3)+tail)
        can=np.flatnonzero((pre&mask)==pre)
        im=aff[can][:,idx]
        scores=np.bitwise_or.reduce(bits[im],axis=1)
        seen[scores>>4]=True
        stab=im[scores==mask]
        induced=np.unique(np.searchsorted(idx,stab),axis=0)
        points=Y[order[idx]]
        ex=extra[np.all((points.sum(axis=0)+extra@points)%3==0,axis=1)]
        if not len(ex): continue
        values=ex@keys
        keep=np.ones(len(ex),dtype=bool)
        eq=np.zeros(len(ex),dtype=np.int32)
        for g in induced:
            vs=ex[:,g]@keys
            keep &= vs>=values; eq+=vs==values
        for a,s in zip(ex[keep],eq[keep]):
            m=a+1; perm=np.argsort(-m,kind="stable")
            shape=tuple(map(int,m[perm]))
            y=np.repeat(points[perm],shape,axis=0)
            assert not np.any(y.sum(axis=0)%3)
            yl=((binary@y[:9])%3)@p3
            yr=((-binary@y[9:])%3)@p3
            rows=np.flatnonzero(yl[lo]==yr[hi])
            if forbidden(shape)[rows].any(): continue
            fixed=np.r_[0,np.cumsum(shape[:-1])][perm<4]
            result,nzero=scalar(y,fixed,rows)
            stats[k,result]+=1; zero[k]+=nzero
            labeled[k]+=len(aff)//len(stab)*(len(induced)//int(s))
            num+=1
            if any(d>2 for d,n in result):
                remaining.append((tuple(map(int,order[idx])),tuple(map(int,m)),result))
    print("support",k,"profiles",num,"scalar distance tables",
          [(h,n) for (j,h),n in stats.items() if j==k],
          "scalar solutions of total zero",zero[k],"labeled profiles",labeled[k],flush=True)
    assert num==expected[k],(k,num,expected[k])
assert sum(stats.values())==2724 and sum(labeled.values())==654557178
print("profiles not excluded by the affine-distance cap bound:",len(remaining),remaining[:5])
```
