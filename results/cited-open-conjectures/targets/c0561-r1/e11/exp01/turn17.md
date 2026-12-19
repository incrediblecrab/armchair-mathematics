```python
from math import comb
from functools import lru_cache
from collections import Counter
from time import monotonic
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow

# Algebraic reduction, with no symmetry assumption:
# Suppose k is the only occupied rank in {7,8,9}, and Y=G_k. On the full
# k-layer use the polynomials x_B for members B of size <=6, and the
# polynomials prod_{i notin B}(1-x_i) for members B of size >=10.
# They vanish on Y. Within each tail they are independent: at successive
# layers j, the new rank-j members give disjoint unit pivots on which
# every smaller member's monomial is zero. Independence propagates to
# the next layer by the full-column-rank up operator, with the column
# for a rank-b member rescaled by j+1-b. Beyond the middle propagate
# directly from layer 6 to k by the inclusion matrix (k<=10).
# The two tails have disjoint support by Sperner. Thus
# rank(degree<=6 on Y) <= 8008 - |G outside Y|.
# Under graded lex, standard monomials of Y belong to Sh(Y) (the missing
# trace polynomial has leading monomial x_S), and are standard also for
# the full layer. Average *all* coordinate permutations. At degree 7 the
# full-layer inclusion probability is exactly 3432/11440; no higher
# degree is standard for VC<=7. This proves Delta<=0 in this whole class.
# Check the integer rank certificates: eigenvalues of W_{j,k} W_{j,k}^T
# on harmonic level t and their multiplicities. Also compute exact full
# layer trace masks independently for all four equality examples.
def spectral(j,k):
    return [(comb(k-t,j-t)*comb(16-j-t,k-j),
             comb(16,t)-(comb(16,t-1) if t else 0)) for t in range(j+1)]
for k in (7,8,9):
    dims=[]
    for j in (6,7):
        spec=spectral(j,k)
        assert all(e>0 for e,m in spec)
        assert sum(e*m for e,m in spec)==comb(16,j)*comb(16-j,k-j)
        dims.append(sum(m for e,m in spec))
    assert dims==[8008,11440] and 10*(dims[1]-dims[0])==3*11440
    print('center',k,'degree <=6,<=7 dimensions',dims,
          'smallest Gram eigenvalues',[min(e for e,m in spectral(j,k)) for j in (6,7)])
for k in (6,7,9,10):
    H=[]
    for j in (6,7,8):
        trace=sum(1<<t for t in range(1<<j) if 0<=k-t.bit_count()<=16-j)
        H.append(comb(16,j) if trace==(1<<(1<<j))-1 else 0)
    print('layer',k,'size,h6,h7,h8,Delta',comb(16,k),*H,10*(comb(16,k)-8008)-3*H[1])

# Independent, unconditional close-out for order 15: the two remaining
# long endpoint ranges need no 16-point size theorem and no nine-point
# certificate. Exact size pruning plus shifted-universe certificates;
# use trace masks on the actual family if a leaf is not excluded.
def run():
    start=monotonic();pw=[1]
    for _ in range(15):
        u=2*pw[-1];pw.append(u^(19 if u&16 else 0))
    assert pw[-1]==1 and len(set(pw[:-1]))==15
    lg={a:i for i,a in enumerate(pw[:-1])}
    pm=np.array([[b if not x else b^pw[(e+(1<<f)*lg[x])%15] for x in range(16)]
                 for f in range(4) for e in range(15) for b in range(16)],dtype=np.int32)
    tab=[]
    for off in (0,8):
        v=np.zeros((256,960),dtype=np.uint16)
        for t in range(1,256):v[t]=v[t&(t-1)]|(1<<pm[:,off+(t&-t).bit_length()-1])
        tab.append(v)
    def img(s):return tab[0][s&255]|tab[1][s>>8]
    oid=np.full(65536,-1,dtype=np.int32);reps=[];w=[]
    for s in range(65536):
        if oid[s]<0:
            o=np.unique(img(s)[:240]);oid[o]=len(w);reps.append(s);w.append(len(o))
    n=len(w);rk=np.array([s.bit_count() for s in reps]);w=np.array(w,dtype=np.int32)
    def sub(s):
        a=[0]
        while s:
            b=s&-s;s-=b;a += [t|b for t in a]
        return np.array(a,dtype=np.int32)
    def bits(x):
        while x:
            b=x&-x;yield b.bit_length()-1;x^=b
    def mask(it):return sum(1<<int(i) for i in it)
    def vec(x):
        return np.unpackbits(np.frombuffer(x.to_bytes((n+7)//8,'little'),
                                          dtype=np.uint8),bitorder='little')[:n]
    R=[mask(np.flatnonzero(rk==k)) for k in range(17)]
    comp=[];rr=[];cc=[];dd=[]
    def edge(i,j,v):
        rr.append(i);cc.append(j);dd.append(v)
    for i,s in enumerate(reps):
        comp.append(mask(np.unique(np.r_[oid[sub(s)],oid[s|sub(65535^s)]])))
        edge(2*n,i,w[i]);edge(n+i,2*n+1,w[i]);edge(n+i,i,65537)
        for j in set(oid[[s|(1<<d) for d in range(16) if not s>>d&1]]):
            edge(i,n+int(j),65537)
    gr=csr_matrix((np.array(dd,dtype=np.int32),(rr,cc)),shape=(2*n+2,2*n+2))
    def loc(i,j):
        a=gr.indptr[i];return a+np.searchsorted(gr.indices[a:gr.indptr[i+1]],j)
    src=[loc(2*n,i) for i in range(n)];dst=[loc(n+i,2*n+1) for i in range(n)]
    @lru_cache(maxsize=60000)
    def width(V):
        a=vec(V)*w;gr.data[src]=a;gr.data[dst]=a
        return int(a.sum()-maximum_flow(gr,2*n,2*n+1).flow_value)
    pop=np.array([i.bit_count() for i in range(65536)])
    seven=np.flatnonzero(rk==7); small=pop<=6;top=pop==7
    @lru_cache(maxsize=30000)
    def upper(V):
        z=vec(V)[oid].copy()
        for d in range(16):
            p=z.reshape(-1,2,1<<d);lo=p[:,0].copy()
            p[:,0]|=p[:,1];p[:,1]&=lo
        cnt=np.bincount(oid[top&(z!=0)],minlength=n)[seven]
        return 10*(int(z[small].sum())-8008)+int(np.maximum(0,10*cnt-3*w[seven]).sum())
    faces={}
    for i in bits(R[7]|R[8]):
        a=sub(reps[i]);b=sub(65535^reps[i])
        hits=np.zeros((len(a),n),dtype=np.uint8)
        hits[np.arange(len(a))[:,None],oid[a[:,None]|b]]=1
        faces[i]=[int.from_bytes(v.tobytes(),'little') for v in
                  np.packbits(hits,axis=1,bitorder='little')]
    fr=np.array([oid[img(s)[::240]] for s in reps])
    for lo,hi in ((5,8),(6,9),(6,10)):
        univ=sum(R[lo:hi+1]);D={};labeled=0
        for i in bits(R[lo]):
            for j in bits(R[hi]&~comp[i]):
                P=(1<<i)|(1<<j);V=(univ&~(comp[i]|comp[j]))|P
                if width(V)<=8008:continue
                labeled+=1
                if (i,j)==min(zip(fr[i],fr[j])):D[V,P]=(i,j)
        stats=Counter();peak=-10**9
        def visit(V,P):
            nonlocal peak
            stats['nodes']+=1
            if sum(bool(V&R[j]) for j in (7,8,9))<=1:
                stats['one-center']+=1;return
            if width(V)<=8008:
                stats['width']+=1;return
            u=upper(V)
            if u<=0:
                stats['shift']+=1;peak=max(peak,u);return
            if V==P:
                assert all(comp[i]&P==1<<i for i in bits(P))
                h=[sum(int(w[i]) for i in bits(R[j]) if all(t&P for t in faces[i]))
                   for j in (7,8)]
                size=int(w@vec(P));d=10*(size-8008)-3*h[0]
                if not h[1] and d>0:
                    print('POSITIVE',size,h,d,[hex(reps[i]) for i in bits(P)],flush=True)
                    raise ArithmeticError
                stats['exact trace']+=1;return
            i=max(bits(V&~P),key=lambda j:(int(w[j])*(comp[j]&V).bit_count(),-j))
            visit(V&~(1<<i),P)
            visit((V&~comp[i])|(1<<i),P|(1<<i))
        for V,P in D:visit(V,P)
        print('order 15 exact endpoints',lo,hi,'width-surviving pairs before/after quotient',
              labeled,len(D),'complete',dict(stats),'worst accepted shifted bound',
              peak if stats['shift'] else None,flush=True)
    print('seconds',round(monotonic()-start,2))
run()
```
