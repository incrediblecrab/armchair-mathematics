```python
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

D, N, ALL = 11, 2048, 2047
slist = np.arange(N)
pop = np.array([s.bit_count() for s in range(N)], dtype=np.int16)
revcomp = np.array([int(f"{ALL ^ s:011b}"[::-1], 2) for s in range(N)])
H = np.zeros((N,N), dtype=np.int8)
for j in range(1,12):
    z = pop[slist & ((1<<j)-1)]
    np.maximum(H, z[:,None]+z-j, out=H)
diag = H.diagonal()
layers = [(a,b) for a in range(5) for b in range(5-a)]
top = [None]+[(r,(1<<(2*r+e))-1,5-r) for r in range(6) for e in range(2)]

@cache
def L(n,r):
    return sum(comb(n,k) for k in range(r+1))
@cache
def K(n,t):
    if t <= 0: return 1<<n
    if t > n: return 0
    r,e = divmod(n-t,2)
    return (1<<e)*L(t+2*r,r)
@cache
def product(n,p,q):
    p,q = max(0,p),max(0,q)
    if n<p+q: return 0
    if not p or not q: return K(n,p+q)
    return max(K(m,p)*K(n-m,q) for m in range(p,n-q+1))

@cache
def side(lim):
    # y[a,s] records that the intersection side allows a omissions and s.
    # The omission side uses the identical graph after reverse-complement.
    vals = [(a,int(s)) for a in range(lim+1) for s in slist[diag>=2*a]]
    a,s = np.asarray(vals).T
    bad = H[s[:,None],s] < a[:,None]+a
    signatures = {}
    ix, rep = {}, []
    for i,packed in enumerate(np.packbits(bad,axis=1)):
        key=packed.tobytes()
        if key not in signatures:
            signatures[key]=len(rep)
            rep.append(i)
        ix[vals[i]]=signatures[key]
    adj = bad[np.ix_(rep,rep)]
    assert not adj.diagonal().any()
    return vals,ix,adj

def run(p,q,tidx,rounds=10):
    start=monotonic()
    t=top[tidx]
    extra=0 if t is None else comb(p,t[0])*comb(q,t[2])
    if t and not extra: return
    bench=product(p+q+D,p,q)
    sides=[side(min(v,4)) for v in (p,q)]
    ny,nz=[len(g) for _,_,g in sides]
    xlookup, types, xy, xz, wg = {}, {}, [], [], []
    for a,b in layers:
        if a>p or b>q: continue
        for s in slist[diag>=np.maximum(2*a,2*pop+2*b-11)]:
            s=int(s)
            if t:
                u,v,w=t
                if H[s,v]<max(a+u,s.bit_count()+v.bit_count()+b+w-11):
                    continue
            y=sides[0][1][a,s]
            z=sides[1][1][b,int(revcomp[s])]
            key=(y,z)
            if key not in xlookup:
                xlookup[key]=len(xy)
                xy.append(y);xz.append(z);wg.append(0)
            i=xlookup[key]
            types[a,s,b]=i
            wg[i]+=comb(p,a)*comb(q,b)
    nx=len(xy); xy=np.array(xy);xz=np.array(xz)
    obj=np.r_[wg,np.zeros(ny+nz,dtype=np.int64)].astype(np.int64)
    rows=[];cols=[];coeff=[];rhs=[]
    simple=set()
    def row(terms,cap):
        i=len(rhs);rhs.append(int(cap))
        for c,v in terms:
            rows.append(i);cols.append(int(c));coeff.append(int(v))
    def impl(i,j):
        if i!=j and (i,j) not in simple:
            simple.add((i,j))
            row([(i,1),(j,-1)],0)
    cuts=set()
    def clash(ids):
        key=tuple(sorted(set(map(int,ids))))
        if len(key)<2 or key in cuts: return False
        cuts.add(key);row([(i,1) for i in key],1)
        return True
    for i in range(nx):
        impl(i,nx+xy[i]);impl(i,nx+ny+xz[i])
    for h,(vals,index,adj) in enumerate(sides):
        off=nx+(ny if h else 0)
        lim=min((p,q)[h],4)
        for a,s in vals:
            i=off+index[a,s]
            # Increasing under left shifts and addition; when lowering a,
            # deleting the earliest one still improves every prefix minus a.
            m=(s>>1)&~s
            while m:
                bit=m&-m;m-=bit
                impl(i,off+index[a,s^(3*bit)])
            if not (s&1024): impl(i,off+index[a,s|1024])
            if a: impl(i,off+index[a-1,s^(s&-s)])
            # At any given partner level b, the greatest conflicting path
            # is the complement of s plus its first a+b-1 missing points.
            for b in range(lim+1):
                if not a+b: continue
                m=s
                for _ in range(a+b-1):
                    m &= m-1
                u=ALL^m
                if (b,u) in index:
                    j=off+index[b,u]
                    assert adj[i-off,j-off]
                    clash((i,j))
    for (a,s,b),i in types.items():
        better=[]
        m=(s>>1)&~s
        while m:
            bit=m&-m;m-=bit
            better.append((a,s^(3*bit),b))
        if a:
            better.append((a-1,s,b))
            if s: better.append((a-1,s^(s&-s),b))
        if b:
            better.append((a,s,b-1))
            if s!=ALL: better.append((a,s|(1<<( (ALL^s).bit_length()-1)),b-1))
        for v in better:
            if v in types: impl(i,types[v])

    # Moment cuts generalizing the layer cap. For offsets h,k and virtual
    # outer block sizes P,Q, take a-h omissions and b-k inclusions there.
    # Any admitted pair then has intersection >=P+2h and common
    # omissions >=Q+2k. On fixing middle bits f to pattern z, subtract
    # the fixed ones/zeros from the two requirements. Use a smaller-slack
    # product bound only at d<=7; d=9 is NOT used as an unaudited input.
    tv=list(types); a,s,b=np.asarray(tv,dtype=np.int64).T
    ti=np.array([types[v] for v in tv],dtype=np.int64)
    specs=[(0,0)]+[(1<<i,z<<i) for i in range(11) for z in range(2)]
    for h,k in layers:
        for P,Q in set([(0,0),(p,q),(p,0),(0,q),(max(0,p-h),max(0,q-k))]):
            cf=np.array([comb(P,int(x-h))*comb(Q,int(y-k)) if x>=h and y>=k else 0
                         for x,y in layers],dtype=np.int64)
            if not cf.any(): continue
            bylayer=dict(zip(layers,cf))
            c=np.array([bylayer[x,y] for x,_,y in tv])
            for f,z in specs:
                nn=P+Q+11-f.bit_count()
                pp=max(0,P+2*h-z.bit_count())
                qq=max(0,Q+2*k-(f^z).bit_count())
                if min(pp,qq)>=2 and nn-pp-qq>7: continue
                take=(c!=0)&((s&f)==z)
                val=product(nn,pp,qq)
                if c[take].sum()<=val: continue
                cnt=Counter()
                for i,w in zip(ti[take],c[take]): cnt[int(i)]+=int(w)
                row(cnt.items(),val)

    graphs=[(0,sides[0][2][np.ix_(xy,xy)]|sides[1][2][np.ix_(xz,xz)]),
            (nx,sides[0][2]),(nx+ny,sides[1][2])]
    print("case",p,q,tidx,"B",bench,"groups x,y,z",nx,ny,nz,
          "initial inequalities",len(rhs),flush=True)
    rng=np.random.default_rng(20261203)
    best=sum(wg)+extra
    for it in range(rounds):
        mat=coo_matrix((np.array(coeff,dtype=np.int64),(rows,cols)),
                       shape=(len(rhs),len(obj))).tocsr()
        bb=np.array(rhs,dtype=np.int64)
        res=linprog(-obj,A_ub=mat,b_ub=bb,bounds=(0,1),method="highs",
                    options={"time_limit":min(35.,max(2.,110.-(monotonic()-start)))})
        if not res.success:
            print("LP stopped",res.message,flush=True)
            break
        # Independently valid integer upper bound; no reliance on a floating
        # feasibility tolerance, optimality status or the primal solution.
        den=10**6
        lam=np.maximum(0,np.rint(-den*res.ineqlin.marginals)).astype(np.int64)
        residual=den*obj-mat.T@lam
        ub=(int(bb@lam)+int(np.maximum(0,residual).sum()))//den+extra
        best=min(best,ub)
        print("iteration",it,"exact upper",ub,"grid dual nonzeros",np.count_nonzero(lam),
              "elapsed",round(monotonic()-start,1),flush=True)
        if best<=bench or monotonic()-start>110: break
        old=len(cuts)
        for off,g in graphs:
            sol=res.x[off:off+len(g)]
            ids=np.flatnonzero(sol>1e-6)
            if len(ids)<2: continue
            adj=g[np.ix_(ids,ids)]
            frac=sol[ids]
            degree=adj.sum(axis=1)
            for trial in range(4):
                score=frac if trial==0 else frac*rng.uniform(.8,1.2,len(ids))
                order=np.lexsort((rng.random(len(ids)), -degree, -score))
                ii=ids[order];vals=frac[order]
                pack=np.packbits(adj[np.ix_(order,order)],axis=1,bitorder="little")
                bitrows=[int.from_bytes(r.tobytes(),"little") for r in pack]
                # Each seed generates an actual pairwise-incompatible class.
                for k,poss in enumerate(bitrows):
                    inds=[k];v=vals[k]
                    while poss:
                        e=poss&-poss;j=e.bit_length()-1
                        inds.append(j);v+=vals[j]
                        poss &= bitrows[j]
                    if v>1.00001:
                        sel=ii[inds]
                        assert g[np.ix_(sel,sel)].sum()==len(sel)*(len(sel)-1)
                        clash(off+sel)
        print("new conflict classes",len(cuts)-old,flush=True)
        if len(cuts)==old: break
    print("certified upper vs B",p,q,tidx,best,bench,flush=True)

run(2,2,0)
run(3,3,5)
```
