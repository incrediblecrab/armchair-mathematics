```python
# Seek a smaller, exportable certificate for the SAME pair inequality.
# No reported b/t bound, component cut, or floating-point infeasibility is used.
import itertools as it, math, time, base64, zlib
import numpy as np
from scipy import sparse as sp
from scipy.optimize import linprog

start=time.monotonic()
C=math.comb
ranks=[252,224,189,144,84]
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b
def images(n,dtype):
    pp=list(it.permutations(range(n)))
    return dtype(1)<<np.array([[sum(1<<p[j] for j in bits(a)) for p in pp]
                                for a in range(1<<n)],dtype=dtype)
im=images(6,np.uint64)
comp=[sum(1<<b for b in range(64) if a&b in (a,b)) for a in range(64)]
front={0:np.zeros(720,dtype=np.uint64)}
reps=[]
while front:
    reps.extend(front)
    new={}
    for g,v in front.items():
        free=(1<<64)-1
        for a in bits(g): free&=~comp[a]
        for a in bits(free):
            h=int((v|im[a]).min())
            if h not in new: new[h]=np.bitwise_or.reduce(im[list(bits(h))],axis=0)
    front=new
ng=len(reps)
assert ng==16353
G=((np.array(reps,dtype=np.uint64)[:,None]>>np.arange(64,dtype=np.uint64))&1).astype(bool)
sz=G.sum(axis=1); dn=G.copy(); up=G.copy()
sl=[]
for j in range(6):
    lo=np.array([v for v in range(64) if not v>>j&1]); hi=lo+(1<<j)
    dn[:,lo]|=dn[:,hi];up[:,hi]|=up[:,lo]
    sl.append((lo,hi))
im5=images(5,np.uint32)
cache={0:0}
def canon(g):
    if g not in cache: cache[g]=int(np.bitwise_or.reduce(im5[list(bits(g))],axis=0).min())
    return cache[g]
spl=np.empty((ng,6,2),dtype=np.int64)
for j in range(6):
    for z,col in enumerate(sl[j]):
        masks=G[:,col].astype(np.int64)@(1<<np.arange(32))
        for g in np.unique(masks): canon(int(g))
        spl[:,j,z]=[cache[int(g)] for g in masks]
five,inv=np.unique(spl,return_inverse=True)
spl=inv.reshape(spl.shape)
pairs=np.unique(spl.reshape(-1,2),axis=0)
assert len(five)==210 and len(pairs)==17323
rec=[]
for S in range(64):
    s=S.bit_count()
    if s>4: continue
    sh=np.ones(ng,bool)
    for t in range(64):
        if t&S==t: sh&=G[:,[a for a in range(64) if a&S==t]].any(axis=1)
    ids=np.flatnonzero(sh)
    if s==4:
        assert not len(ids)
        continue
    a=np.minimum(3,(~dn[ids][:,[v for v in range(64) if not v&S]]).sum(axis=1))
    b=np.minimum(3,(~up[ids][:,[v for v in range(64) if v&S==S]]).sum(axis=1))
    rec.append((s,ids,a,b))
def ci(s,i,k,a,b): return (((s*2+i)*4+k)*4+a)*4+b
nc=512
wk=[(i,s,t) for i in range(2) for s in range(5) for t in range(4) if s+t<=4]
wi={q:nc+j for j,q in enumerate(wk)}
zi={s:nc+len(wk)+s-1 for s in range(1,5)}
p0=nc+len(wk)+4

def csr(rows,nv):
    return sp.coo_matrix(([v for a in rows for j,v in a],
               ([i for i,a in enumerate(rows) for j,v in a],[j for a in rows for j,v in a])),
               shape=(len(rows),nv),dtype=np.int32).tocsr()
order=[]
for s,i,k,a,b in it.product(range(4),range(2),range(4),range(4),range(4)):
    j=ci(s,i,k,a,b)
    if a<3: order.append([(ci(s,i,k,a+1,b),1),(j,-1)])
    if b<3: order.append([(ci(s,i,k,a,b+1),1),(j,-1)])
for s in zi:
    for i in range(2): order.append([(zi[s],1),(wi[i,s,4-s],-1)])
eq=[]; rb=[]
for i in range(2):
    for j,d in enumerate(ranks):
        eq.append([(wi[i,s,j-s],C(6,s)*C(3,j-s)) for s in range(j+1) if j-s<=3])
        rb.append(C(9,j)*d)
eq.append([(zi[s],C(6,s)*C(3,4-s)) for s in zi]);rb.append(42*C(9,4))
rb=np.array(rb,dtype=np.int64)

ar=np.arange(ng)
local=[]
for i,k in it.product(range(2),range(4)):
    r=np.concatenate([ix for s,ix,a,b in rec])
    c=np.concatenate([ci(s,i,k,a,b) for s,ix,a,b in rec])
    local.append(sp.coo_matrix((-np.ones(len(r),dtype=np.int32),(r,c)),
                              shape=(ng,p0)).tocsr())

perm3=[[sum(1<<p[j] for j in bits(a)) for a in range(8)] for p in it.permutations(range(3))]
pm=[[sum(1<<v[a] for a in bits(h)) for h in range(256)] for v in perm3]
pat=np.array([l+256*u for l,u in it.product(range(256),repeat=2)
              if all(l+256*u<=v[l]+256*v[u] for v in pm)])
sh3=np.array([[len({v&t for v in bits(h)})==2**t.bit_count() for t in range(8)] for h in range(256)])
outer=[]
for s in range(4):
    ts=[t for t in range(8) if t.bit_count()==4-s]
    hL,hU=sh3[pat%256],sh3[pat//256]
    pp=[];qq=[]
    for mask in range(1<<len(ts)):
        act=[ts[j] for j in bits(mask)]
        ix=np.flatnonzero((hL[:,act]&hU[:,act]).all(axis=1))
        pp.append(ix);qq.append(np.full(len(ix),sum(1<<t for t in act)))
    ix=np.concatenate(pp);Q=np.concatenate(qq)
    P=((pat[ix,None]>>np.arange(16))&1).astype(bool)
    # A and B have an independent longest-chain interpretation.
    # An empty-trace chain can have one extra hole if its bottom
    # excludes the largest empty-trace mask. Dually at the top.
    A=np.zeros_like(P,dtype=np.int16);B=A.copy()
    for t in ts:
        marked=((Q>>t)&1).astype(np.int16)
        for v in range(8):
            if (v|t)==7: A[:,v]|=marked
            if (v&t)==v: B[:,v]|=marked
    for v in range(16):
        for w in range(v):
            if v&w==w: A[:,v]=np.maximum(A[:,v],(1+A[:,w])*P[:,w])
    for v in reversed(range(16)):
        for w in range(v+1,16):
            if v&w==v: B[:,v]=np.maximum(B[:,v],(1+B[:,w])*P[:,w])
    ok=((A+P<=2**(6-s))&(B+P<=2**(6-s))).all(axis=1)
    ix,Q,P,A,B=ix[ok],Q[ok],P[ok],np.minimum(3,A[ok]),np.minimum(3,B[ok])
    n=len(ix); r=[];c=[];d=[]
    for v in range(16):
        jj=np.flatnonzero(P[:,v]);r.append(jj)
        c.append(ci(s,v>>3,(v&7).bit_count(),A[jj,v],B[jj,v]));d.append(np.ones(len(jj),int))
    for i,hs in enumerate((hL,hU)):
        for t in range(min(3,4-s)+1):
            count=hs[ix][:,[v for v in range(8) if v.bit_count()==t]].sum(axis=1)
            jj=np.flatnonzero(count);r.append(jj);c.append(np.full(len(jj),wi[i,s,t]));d.append(-count[jj])
    if s:
        count=np.array([int(x).bit_count() for x in Q]);jj=np.flatnonzero(count)
        r.append(jj);c.append(np.full(len(jj),zi[s]));d.append(count[jj])
    outer.append(sp.coo_matrix((np.concatenate(d),(np.concatenate(r),np.concatenate(c))),
                                shape=(n,p0),dtype=np.int32).tocsr())

fiveclasses=[]
for g in map(int,five):
    H=list(bits(g))
    rk=[a.bit_count() for a in H]
    lo=min(rk,default=-1);hi=max(rk,default=-1)
    full=(lo if H and lo==hi and len(H)==C(5,lo) else -1)
    vc=max((s.bit_count() for s in range(32) if len({a&s for a in H})==2**s.bit_count()),default=-1)
    fiveclasses.append((full,len(H),lo,hi,vc))

for level in range(3):
    keys=[(x[0],) if level==0 else (x[0],x[1]) if level==1 else x[1:] for x in fiveclasses]
    cl=np.unique(np.array(keys),axis=0,return_inverse=True)[1]
    nf=int(max(cl))+1;nv=p0+16*nf
    pcl=np.unique(cl[pairs],axis=0); ss=cl[spl]
    def ph(i,k,z,v):return p0+((i*4+k)*2+z)*nf+v
    groups=[]; mats=[]; rhs=[]
    def add(M,b):
        off=sum(n for o,n in groups);n=M.shape[0]
        groups.append((off,n));mats.append(M);rhs.append(np.broadcast_to(b,(n,)))
    for i,k in it.product(range(2),range(4)):
        c=np.concatenate([ph(i,k,z,ss[:,j,z])-p0 for j,z in it.product(range(6),range(2))])
        pot=sp.coo_matrix((-np.ones(len(c),np.int32),(np.tile(ar,12),c)),shape=(ng,nv-p0))
        add(sp.hstack((local[i*4+k],pot),format="csr"),-252*sz)
    for M in outer: add(sp.hstack((M,sp.csr_matrix((M.shape[0],nv-p0))),format="csr"),0)
    for h in range(5):
        rows=[[(ph(i,h-z,z,v[i]),C(3,h-z)) for z in range(2) if 0<=h-z<=3
                for i in range(2)] for v in pcl]
        add(csr(rows,nv),0)
    M=sp.vstack(mats,format="csr");b=np.concatenate(rhs).astype(np.int64)
    F=csr(order,nv); E=csr(eq,nv)
    rng=np.random.default_rng(42)
    active=set()
    for k,(o,n) in enumerate(groups):
        active.update(o+rng.choice(n,min(80,n),replace=False))
        if k<8: active.update(o+np.flatnonzero(sz>=19))
        if k>=12: active.update(range(o,o+n))
    # Minimize L1 distance from the base ballot weights: this chooses
    # a simpler feasible certificate rather than arbitrary LP bounds.
    center=np.zeros(nv)
    for s in range(4): center[s*128:(s+1)*128]=(252,210,151.2,63)[s]
    for (i,s,t),j in wi.items():center[j]=ranks[s+t]
    I=sp.eye(nv,format="csr")
    absrows=sp.vstack((sp.hstack((I,-I)),sp.hstack((-I,-I))),format="csr")
    obj=np.r_[np.zeros(nv),np.ones(nv)]
    bounds=[(-1000,1000)]*nc+[(0,10000)]*(p0-nc)+[(-200,200)]*(nv-p0)+[(0,None)]*nv
    print("basis",level,"five classes",nf,"rows",M.shape[0],flush=True)
    for step in range(100):
        ix=np.array(sorted(active)); K=sp.vstack((F,M[ix]),format="csr")
        rem=275-time.monotonic()+start
        if rem<2: break
        sol=linprog(obj,A_ub=sp.vstack((sp.hstack((K,sp.csr_matrix(K.shape))),absrows)),
                    b_ub=np.r_[np.zeros(F.shape[0]),b[ix],center,-center],
                    A_eq=sp.hstack((E,sp.csr_matrix(E.shape))),b_eq=rb,
                    bounds=bounds,method="highs-ds",options={"time_limit":min(45,rem)})
        if not sol.success:
            print("restricted solver:",sol.message,flush=True);break
        x=sol.x[:nv];bad=M@x-b
        if step%5==0:print("step",step,"max residual",round(bad.max(),4),flush=True)
        if bad.max()<1e-7:
            # Round, serialize, DECODE, and replay using integer arithmetic.
            # Accept a certificate only if its total error is strictly <1.
            for den in (5040,10080,1000000):
                enc=base64.b85encode(zlib.compress(np.rint(x*den).astype("<i8").tobytes(),9)).decode()
                y=np.frombuffer(zlib.decompress(base64.b85decode(enc)),dtype="<i8")
                assert len(y)==nv and min(y[nc:p0])>=0
                if max(F@y)>0:continue
                rr=M@y-b*den
                R=[max(0,int(rr[o:o+n].max())) for o,n in groups]
                e=E@y-rb*den
                base=sum(C(3,k)*R[4*i+k] for i,k in it.product(range(2),range(4)))
                out=sum(C(6,s)*R[8+s] for s in range(4))
                # C(9,5)/C(9,6) * C(4,h) * 4/C(4,h) = 6.
                pot=6*sum(R[12:])
                rank=sum(max(0,int(v)) for v in e[:-1])+max(0,-int(e[-1]))
                err=base+out+pot+rank
                if err>=den:continue
                print("EXACT",dict(level=level,den=den,vars=nv,group_maxima=R,
                       eq_errors=e.tolist(),error_parts=[base,out,pot,rank],
                       global_violation_at_most=f"{err}/{den}",encoded_length=len(enc)),flush=True)
                print("CERT_B85",enc)
                raise SystemExit
            print("rounding did not certify",flush=True);break
        for o,n in groups[:12]:
            viol=bad[o:o+n];add=np.flatnonzero(viol>1e-7)
            if len(add)>90:
                add=np.r_[add[np.argpartition(viol[add],-65)[-65:]],rng.choice(add,25,replace=False)]
            active.update(o+add)
    if time.monotonic()-start>273:break
```
