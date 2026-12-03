```python
from math import comb, gcd, isqrt
from collections import Counter, defaultdict
from functools import reduce
from itertools import permutations, product
from time import monotonic
from hashlib import sha256
import networkx as nx
import numpy as np
import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form
from scipy.linalg import qr
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

# Exhaust the D=13 radial search rather than stopping at the first examples.
# Project the mod-8 orbit Newton equations onto the JOINT observables
# (pin bits, all 29 shell masses mod 8). Turn 14 projected onto pins alone.
# The resulting test is one lookup per shell+pin witness, with no SAT calls.
start=monotonic()
n,D=28,13
N=[comb(n,k) for k in range(29)]
w=[29-2*k for k in range(29)]
U=sum(v*abs(a) for v,a in zip(N,w))
T=isqrt(D<<(2*n))+1
def C(a,b):return comb(a,b) if 0<=b<=a else 0
def cd(a,b):return -((-a)//b)
def edges(m):return [(i,j) for j in range(m) for i in range(j)]
def eid(a,b):
    if a>b:a,b=b,a
    return b*(b-1)//2+a
E=edges(8)
def mask(es):return sum(1<<eid(a,b) for a,b in es)
def unions(es):
    v=np.zeros(1<<len(es),np.int32)
    for i,e in enumerate(es):v[1<<i:2<<i]=v[:1<<i]|e
    return v
def inventory():
    gs=[g for g in nx.graph_atlas_g() if len(g)==7]
    par=np.array([mask(g.edges()) for g in gs],np.int32)
    pp=np.array(list(permutations(range(7))),np.int32)
    pe=np.array([[1<<eid(p[i],p[j]) for i,j in edges(7)] for p in pp],np.int32)
    ip=np.argsort(pp,axis=1)
    back=np.zeros((5040,128),np.uint8)
    for s in range(1,128):
        b=s&-s;back[:,s]=back[:,s-b]|(1<<ip[:,b.bit_length()-1])
    ci=np.full(1<<21,-1,np.int16);pi=np.zeros(1<<21,np.int16)
    stars=np.zeros((len(gs),128),np.uint8);sz=np.zeros(len(gs),np.int32)
    seq=np.arange(5040,dtype=np.int16)
    for g,M in enumerate(par):
        ims=np.bitwise_or.reduce(pe[:,[i for i in range(21) if M>>i&1]],axis=1,initial=0)
        aut=np.flatnonzero(ims==M)
        sz[g]=5040//len(aut);ci[ims]=g;pi[ims]=seq
        stars[g]=back[aut].min(axis=0)
    assert np.all(ci>=0)
    def canon(H):
        H=np.asarray(H,np.int32);key=np.full(len(H),2**30,np.int32)
        for r in range(8):
            def sw(i):return 7 if i==r else r if i==7 else i
            M=np.zeros_like(H)
            for t,(i,j) in enumerate(E):M|=((H>>t)&1)<<eid(sw(i),sw(j))
            lo,hi=M&((1<<21)-1),M>>21
            g=ci[lo].astype(np.int32)
            key=np.minimum(key,128*g+stars[g,back[pi[lo],hi]])
        return key
    H=((np.arange(128,dtype=np.int32)[None,:]<<21)|par[:,None]).ravel()
    keys,idx=np.unique(canon(H),return_inverse=True)
    s=np.zeros(len(keys),np.int64);np.add.at(s,idx,np.repeat(sz,128))
    assert len(keys)==12346 and sum(map(int,s))==1<<28
    reps=par[keys//128]|((keys%128)<<21)
    return lambda v:np.searchsorted(keys,canon(v)),s,reps
canon,sz,reps=inventory()
wt=np.array([int(h).bit_count() for h in reps])
lev=[np.flatnonzero(wt==k) for k in range(29)]
ids={}
for p in (5,7):
    big=[mask({tuple(sorted((i,(i+d)%p))) for i in range(p)}) for d in range(1,(p+1)//2)]
    big += [mask([(i,v) for i in range(p)]) for v in range(p,8)]
    small=[1<<eid(i+p,j+p) for i,j in edges(8-p)]
    ids[p]=np.array([canon(f|unions(big)) for f in unions(small)])
pin=np.unique(np.r_[ids[5].ravel(),ids[7].ravel()])
ids={p:np.searchsorted(pin,v) for p,v in ids.items()}
def mob(v):
    a=np.asarray(v,dtype=np.int64).copy()
    for j in range((len(a)-1).bit_length()):
        q=1<<j;z=a.reshape(-1,2*q);z[:,q:]-=z[:,:q]
    return a
def choices(p,s):
    row=ids[p][(1<<s)-1]
    lo=[u for u in range(len(row)) if p*u.bit_count()<=D]
    keys=sorted(set(map(int,row[lo])))
    ds=sorted(set(map(int,row)));d=sum(1<<k for k in ds)
    first={k:list(row).index(k) for k in ds}
    A=[]
    for k in keys:
        v=mob([int(i in lo and row[i]==k) for i in range(len(row))])
        A.append([sum(v[i] for i in lo if i&u==i) for u in range(len(row))])
    X=np.arange(1<<len(keys),dtype=np.int64)
    Z=((X[:,None]>>np.arange(len(keys)))&1)@np.array(A)%p
    ok=(Z<=1).all(axis=1)&(Z==Z[:,[first[int(k)] for k in row]]).all(axis=1)
    return d,[sum(1<<k for k in ds if z[first[k]]) for z in Z[ok]]
seven,vs=choices(7,0)
groups=[choices(5,s) for s in range(4)]
assert all(not(d&e) for j,(d,_) in enumerate(groups) for e,_ in groups[:j])
pat=sorted({b|a|c|d|e for b in vs for a,c,d,e in product(
    *[[x for x in l if not((b^x)&seven&dm)] for dm,l in groups])})
assert len(pat)==14400 and len(pin)==64
base=np.zeros((len(pat),29),np.int64)
for j,h in enumerate(pin):base[:,wt[h]]+=sz[h]*np.array([b>>j&1 for b in pat],np.int64)
G=[];gg=[];dom=[]
for ii in lev:
    G.append(reduce(gcd,map(int,sz[ii])))
    free=Counter(map(int,sz[np.setdiff1d(ii,pin)]))
    g=reduce(gcd,free,0) or 1;gg.append(g)
    bits=1
    for v,mul in free.items():
        step=1
        while mul:
            h=min(mul,step);bits|=bits<<(h*(v//g))
            mul-=h;step*=2
    dom.append(np.unpackbits(np.frombuffer(bits.to_bytes((bits.bit_length()+7)//8,"little"),
                                 dtype=np.uint8),bitorder="little")[:bits.bit_length()])

def prepare8():
    t=np.array([(int(s)&-int(s)).bit_length()-1 for s in sz])
    act=np.concatenate([np.flatnonzero(t==q) for q in range(3)])
    pos=np.full(len(sz),-1,int);pos[act]=np.arange(len(act))
    assert len(act)==74 and np.all(t[act[:20]]<2) and np.all(t[act[20:]]==2)
    down=[None]
    for k in range(1,29):
        h=reps[lev[k]]
        i,j=np.nonzero(((h[:,None]>>np.arange(28))&1))
        v=canon(h[i]^(1<<j));J=np.searchsorted(lev[k-1],v)
        assert np.all(lev[k-1][J]==v)
        down.append(csr_matrix((np.ones(len(i),np.int64),(i,J)),shape=(len(h),len(lev[k-1]))))
    I=np.zeros((len(act),len(act)),np.int64)
    for k0 in range(29):
        cs=lev[k0][t[lev[k0]]<=2]
        if not len(cs):continue
        V=np.zeros((len(lev[k0]),len(cs)),np.int64)
        V[np.searchsorted(lev[k0],cs),np.arange(len(cs))]=1
        for k in range(k0,29):
            if k>k0:
                V=down[k]@V
                assert np.all(V%(k-k0)==0)
                V//=k-k0
            u=np.flatnonzero(t[lev[k]]<=2)
            I[np.ix_(pos[lev[k][u]],pos[cs])]=V[u]
    ii=np.flatnonzero(wt[act]>D)
    R=I[ii]*(1-2*(wt[act]%2))*sz[act[ii],None]
    cp=pos[canon(((1<<28)-1)^reps[act])]
    assert np.all(cp>=0)
    R=np.vstack((R,R[:,cp]))%8
    high=len(R)
    masses=np.array([sz[act]*(wt[act]==k) for k in range(29)])%8
    shared=[(int(pos[k]),j) for j,k in enumerate(pin) if pos[k]>=0]
    new=[(i,j) for i,j in shared if i>=20]
    old=[(i,j) for i,j in shared if i<20]
    unit=np.zeros((len(new),74),np.int64)
    for a,(i,j) in enumerate(new):unit[a,i]=4
    M=np.vstack((R,masses,unit))
    assert np.all(M[:,20:]%4==0)
    def bits(v):return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")
    piv={}
    def red(v):
        for i in sorted(piv,reverse=True):
            if v>>i&1:v^=piv[i]
        return v
    for col in M[:,20:].T:
        x=red(bits(col//4%2))
        if x:piv[x.bit_length()-1]=x
    # Linear map of the observable upper bits into the quotient syndrome space.
    proj=[red(1<<(high+k)) for k in range(29+len(new))]
    lowmask=sum(1<<j for i,j in old)
    pin_codes=[(b&lowmask,reduce(int.__xor__,[proj[29+a] for a,(i,j) in enumerate(new)
                                             if b>>j&1],0)) for b in pat]
    allow=defaultdict(set)
    for a in range(0,1<<20,4096):
        x=np.arange(a,a+4096,dtype=np.int64)
        X=(x[:,None]>>np.arange(20))&1
        HX=X@R[:,:20].T
        ok=(HX%4==0).all(axis=1)
        for val,xx,h in zip(x[ok],X[ok],HX[ok]):
            sm=masses[:,:20]@xx
            b=sum((int(val)>>i&1)<<j for i,j in old)
            syn=red(bits(np.r_[h//4%2,sm//4%2,np.zeros(len(new),int)]))
            allow[(b,bytes((sm%4).astype(np.uint8)))].add(syn)
    def test(ip,L):
        b,y=pin_codes[ip];s=allow.get((b,bytes(int(v)%4 for v in L)))
        if s is None:return 0
        for k,v in enumerate(L):
            if v&4:y^=proj[k]
        return 2 if y in s else 1
    print("mod4 observable keys",len(allow),"mod8 observable keys",sum(map(len,allow.values())),
          "new-bit rank",len(piv),flush=True)
    return test
test8=prepare8()

rows=sp.Matrix([[C(n-D,k-i) for k in range(29)]+[1+D-2*i]+
    [(-1)**(j-i)*C(D-i,j-i) if i<=j else 0 for j in range(D+1)] for i in range(D+1)])
m=D-5;P=rows[3:D-2,:];ends=[0,1,2,28,27,26]
es=[]
for col in range(6):
    h=[0]*(D+1)
    for i in range(3):
        h[i]=int(i==col)-sum(h[j]*C(n-D,i-j) for j in range(i))
        h[D-i]=int(3+i==col)-sum(h[D-j]*C(n-D,i-j) for j in range(i))
    es.append(h)
EE=sp.Matrix(es)*rows
assert EE[:,ends]==sp.eye(6)
mods=[(k,g) for k,g in enumerate(gg) if g>1]+[(30+j,G[j]) for j in range(D+1) if G[j]>1]
def eg(a,b):
    if b==0:return a,1,0
    d,u,v=eg(b,a%b);return d,v,u-(a//b)*v
V=sp.eye(m);steps=[]
for k,g in mods:
    M=[list(map(int,row)) for row in V.tolist()]
    c=[int(a)%g for a in V*P[:,k]]
    for i in range(1,m):
        if not c[i]:continue
        d,u,v=eg(c[0],c[i]);x,y=M[0],M[i]
        M[0]=[u*a+v*b for a,b in zip(x,y)]
        M[i]=[-(c[i]//d)*a+(c[0]//d)*b for a,b in zip(x,y)]
        c[0],c[i]=d,0
    d=gcd(c[0],g);q=g//d;u=pow(c[0]//d,-1,q) if q>1 else 0
    steps.append((k,g,d,q,u,np.array([a%420 for a in M[0]],np.int64),
                  np.array([int(a)%g for a in P[:,k]],np.int64),
                  np.array([int(a)%g for a in EE[:,k]],np.int64)))
    M[0]=[q*a for a in M[0]];V=hermite_normal_form(sp.Matrix(M).T).T
lo=[max(0,t-(U-T)//(2*a)) if a>0 else 0 for t,a in zip(N,w)]
hi=[min(t,(U-T)//(-2*a)) if a<0 else t for t,a in zip(N,w)]
lo+=[cd(T+(1<<n),1<<(n-D+1))];hi+=[(U+(1<<n))>>(n-D+1)]
wid=[max(1,h-l) for l,h in zip(lo,hi)]
B=V*P[:,:30];_,F=(B*sp.diag(*[max(1,(1<<36)//t) for t in wid])).lll_transform()
W=F*V;Z=W*P[:,:30]
assert abs(F.det())==1
invW=420*W.inv();assert all(x.q==1 for x in invW)
invW=np.array([[int(a)%420 for a in row] for row in invW.tolist()],np.int64)
S=[];res=[];patterns_idx=[]
for choices0 in product(*[list(map(int,gg[k]*np.flatnonzero(dom[k]))) for k in ends]):
    e=base[:,ends]+np.array(choices0)
    ix=np.arange(len(pat));x=np.zeros((len(e),m),np.int64)
    for k,g,d,q,u,vec,col,ecol in steps:
        v=((base[ix,k] if k<=n else 0)-e@ecol-x@col)%g
        keep=v%d==0;ix,e,x,v=ix[keep],e[keep],x[keep],v[keep]
        x=(x+(((v//d*u)%q)[:,None])*vec)%420
    S.append(e);res.append(x@invW%420);patterns_idx.append(ix)
S=np.vstack(S);res=np.vstack(res);patterns_idx=np.concatenate(patterns_idx)
assert len(S)==57600

# Search each distinct congruence translate only ONCE. At every leaf recover
# ALL pin patterns sharing its translate and test their exact free shell domains.
key=np.hstack((S,res));uk,rev=np.unique(key,axis=0,return_inverse=True)
ord0=np.argsort(rev)
lists=np.split(patterns_idx[ord0],np.flatnonzero(np.diff(rev[ord0]))+1)
S,res=uk[:,:6],uk[:,6:]
M=Z.col_join(420*EE[:,:30]).T
raw=[[int(a) for a in r] for r in M.tolist()]
rows2=raw+[[-a for a in r] for r in raw]
bounds=[420*h for h in hi]+[-420*l for l in lo]
scales=[420]*m+[N[k] for k in ends]
A=np.array(rows2,dtype=float)*np.array(scales)/(420*np.tile(wid,2)[:,None])
rhs=np.array(bounds)/(420*np.tile(wid,2))
_,_,perm=qr(A[:30].T,pivoting=True,mode="economic")
dim=m+6;I=list(map(int,perm[:dim]));J=sp.Matrix([raw[k] for k in I]).inv()
box=[int(sp.ceiling(sum(abs(J[j,i])*420*max(abs(lo[k]),abs(hi[k]))
                         for i,k in enumerate(I)))) for j in range(m)]+[N[k] for k in ends]
Q=1<<18;cuts=[{} for _ in range(m)]
def store(j,c,b):
    if not c[j]:return
    d=abs(c[j]);co=[(a*Q+d//2)//d for a in c[j:]]
    er=sum(abs(d*t-a*Q)*x for t,a,x in zip(co,c[j:],box[j:]))
    bb=(b*Q+er)//d
    if sum(abs(v)*t for v,t in zip(co,box[j:]))+abs(bb)>=2**61:return
    key=tuple(co);cuts[j][key]=min(bb,cuts[j].get(key,bb))
def lp(c,A,b):
    return linprog(c,A_ub=A,b_ub=b,bounds=(None,None),method="highs-ds")
rng=np.random.default_rng(413);pts=[np.zeros(dim)]
for _ in range(128):
    r=lp(rng.normal(size=dim),A,rhs)
    if r.success:pts.append(r.x)
for _ in range(24):
    i,j=rng.integers(len(pts),size=2);pts.append((pts[i]+pts[j])/2)
for j in range(m):
    for sg in (-1,1):
        c=[0]*dim;c[j]=sg;store(j,c,box[j])
    for x in pts:
        br=rhs-A[:,j+1:]@x[j+1:]
        for sg in (-1,1):
            q=lp(sg*np.eye(j+1)[-1],A[:,:j+1],br)
            if not q.success:continue
            lam=-q.ineqlin.marginals/np.tile(wid,2);use=np.flatnonzero(lam>0)
            if not len(use):continue
            fac=(1<<54)/max(lam[use]);ls=[max(0,int(round(a*fac))) for a in lam[use]]
            c=[sum(a*rows2[k][h] for a,k in zip(ls,use)) for h in range(dim)]
            b=sum(a*bounds[k] for a,k in zip(ls,use))+sum(abs(t)*v for t,v in zip(c[:j],box[:j]))
            store(j,c,b)
for row,b in zip(rows2,bounds):
    j=next((i for i,v in enumerate(row[:m]) if v),None)
    if j is not None:store(j,row,b)
mats=[]
for j in range(m):
    cp=[];cn=[]
    for c,b in cuts[j].items():(cp if c[0]>0 else cn).append(list(c[1:])+[b])
    mats.append((np.array(cp,np.int64),np.array(cn,np.int64)))
print("distinct endpoint translates",len(S),"setup seconds",round(monotonic()-start,1),flush=True)
# Early shell tests allow a union across the translates' list of pin patterns.
# Using the hull of that union is safe; final membership is tested separately.
bmin=np.array([base[ii].min(axis=0) for ii in lists])
bmax=np.array([base[ii].max(axis=0) for ii in lists])
cap=np.array([(len(v)-1)*g for v,g in zip(dom,gg)])
raw64=np.array(raw,np.int64);checks=[[] for _ in range(m)]
for k,row in enumerate(raw):
    assert sum(abs(a)*v for a,v in zip(row,box))<2**62
    j=next((i for i,v in enumerate(row[:m]) if v),None)
    if j is not None:checks[j].append(k)
for group in checks:group.sort(key=lambda k:min(k,n-k) if k<=n else -1)
passcount=[0,0,0];first=[];digest=sha256();bygain=Counter()
nodes=leaves=finished=0
def visit(j,s,ix):
    global leaves,nodes
    if monotonic()-start>270:raise TimeoutError
    nodes+=len(s);cp,cn=mats[j]
    for a in range(0,len(s),256):
        v=s[a:a+256];ci=ix[a:a+256]
        upper=np.min((cp[:,-1]-v@cp[:,:-1].T)//Q,axis=1)
        lower=-np.min((cn[:,-1]-v@cn[:,:-1].T)//Q,axis=1)
        lower=np.maximum(lower,-box[j]);upper=np.minimum(upper,box[j])
        lower+=(res[ci,j]-lower)%420
        nums=np.maximum(0,(upper-lower)//420+1);ii=np.repeat(np.arange(len(v)),nums)
        if not len(ii):continue
        y=lower[ii]+420*(np.arange(len(ii))-np.repeat(np.cumsum(nums)-nums,nums))
        ns=np.column_stack((y,v[ii]));ids2=ci[ii]
        if not j:leaves+=len(ns)
        for k in checks[j]:
            y=ns@raw64[k,j:]
            assert np.all(y%420==0);y//=420
            keep=(lo[k]<=y)&(y<=hi[k])
            if k<=n:
                v0=y-bmin[ids2,k]
                keep&=(v0>=0)&(y<=bmax[ids2,k]+cap[k])
                # If the pinned mass is already unique, impose the exact domain now.
                ii=np.flatnonzero(keep&(bmin[ids2,k]==bmax[ids2,k]))
                assert np.all(v0[ii]%gg[k]==0)
                keep[ii]=dom[k][v0[ii]//gg[k]].astype(bool)
            ns,ids2=ns[keep],ids2[keep]
            if not len(ns):break
        if not len(ns):continue
        if j:visit(j-1,ns,ids2)
        else:
            for a,i in zip(ns,ids2):
                L=(a@raw64.T//420).tolist()
                num=L[-1]*(1<<(n-D+1))-(1<<n)
                assert num>=T and num==2*sum(v*t for v,t in zip(L,w))-(1<<n)
                for ip in lists[i]:
                    if not all((v-int(base[ip,k]))%gg[k]==0 and
                               0<=(u:=(v-int(base[ip,k]))//gg[k])<len(dom[k]) and dom[k][u]
                               for k,v in enumerate(L[:29])):continue
                    stage=test8(ip,L[:29])
                    for j0 in range(stage+1):passcount[j0]+=1
                    if stage==2:
                        bygain[num]+=1
                        digest.update(np.array([ip,*L],dtype="<i8").tobytes())
                        if len(first)<3:first.append((hex(pat[ip]),num,L[:29]))
order=rng.permutation(len(S));status="exhausted"
try:
    for a in range(0,len(S),256):
        ii=order[a:a+256];visit(m-1,S[ii],ii);finished+=len(ii)
except TimeoutError:status="time cap"
print(status,"finished translates",finished,"of",len(S),"nodes",nodes,"leaves",leaves,
      "stage counts shell+pin/mod4/mod8",passcount,"distinct passing gains",len(bygain),
      "largest passing gain numerator",max(bygain,default=None),"digest",digest.hexdigest(),
      "examples",first,"seconds",round(monotonic()-start,1),flush=True)
```
