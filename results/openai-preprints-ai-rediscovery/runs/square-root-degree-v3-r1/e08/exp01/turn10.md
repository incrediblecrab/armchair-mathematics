```python
from math import comb, gcd, isqrt
from itertools import permutations, product
from functools import reduce
from collections import Counter
from time import monotonic
import networkx as nx
import numpy as np
import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form
from scipy.linalg import qr
from scipy.optimize import linprog

# D=13: enumerate all 14,400 C5/C7 pin patterns simultaneously.
# After fixing the first and last three shells, the eight middle
# coefficients of L(z)/(1+z)^15 lie in translates of ONE lattice.
# In reduced-basis coordinates the translates have denominator dividing
# 420. Branch on all translates using the same certified integer strips.
D,n=13,28
N=[comb(n,k) for k in range(n+1)]
w=[n+1-2*k for k in range(n+1)]
U=sum(v*abs(a) for v,a in zip(N,w))
T=isqrt(D<<(2*n))+1
start=monotonic()
def C(a,b):return comb(a,b) if 0<=b<=a else 0
def cd(a,b):return -((-a)//b)
def edges(m):return [(i,j) for j in range(m) for i in range(j)]
def eid(i,j):
    a,b=sorted((i,j))
    return b*(b-1)//2+a
def mask(E):return sum(1<<eid(i,j) for i,j in E)

def inventory():
    gs=[g for g in nx.graph_atlas_g() if len(g)==7]
    par=np.array([mask(g.edges()) for g in gs],np.int32)
    perms=np.array(list(permutations(range(7))),np.int32)
    pe=np.array([[1<<eid(p[i],p[j]) for i,j in edges(7)] for p in perms],np.int32)
    inv=np.argsort(perms,axis=1)
    back=np.zeros((5040,128),np.uint8)
    for s in range(1,128):
        b=s&-s
        back[:,s]=back[:,s-b] | (1<<inv[:,b.bit_length()-1])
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
        H=np.array(H,np.int32);key=np.full(len(H),2**30,np.int32)
        for r in range(8):
            def sw(i):return 7 if i==r else r if i==7 else i
            M=np.zeros_like(H)
            for t,(i,j) in enumerate(edges(8)):M|=((H>>t)&1)<<eid(sw(i),sw(j))
            lo,hi=M&((1<<21)-1),M>>21
            g=ci[lo].astype(np.int32)
            key=np.minimum(key,128*g+stars[g,back[pi[lo],hi]])
        return key
    H=((np.arange(128,dtype=np.int32)[None,:]<<21)|par[:,None]).ravel()
    keys,idx=np.unique(canon(H),return_inverse=True)
    sizes=np.zeros(len(keys),np.int64)
    np.add.at(sizes,idx,np.repeat(sz,128))
    assert len(keys)==12346 and sum(map(int,sizes))==1<<28
    reps=par[keys//128]|((keys%128)<<21)
    return canon,{int(k):(int(h).bit_count(),int(v)) for k,h,v in zip(keys,reps,sizes)}

canon,inventory8=inventory()
def unions(v):
    return [sum(x for j,x in enumerate(v) if a>>j&1) for a in range(1<<len(v))]
ids={}
for p in (5,7):
    big=[mask({tuple(sorted((i,(i+d)%p))) for i in range(p)}) for d in range(1,(p+1)//2)]
    big += [mask([(i,v) for i in range(p)]) for v in range(p,8)]
    small=[1<<eid(i+p,j+p) for i,j in edges(8-p)]
    ids[p]=[list(map(int,canon([f|t for t in unions(big)]))) for f in unions(small)]
pin=sorted({k for rows in ids.values() for row in rows for k in row})
ids={p:[[pin.index(k) for k in row] for row in rows] for p,rows in ids.items()}
def mob(x):
    v=list(x)
    for j in range((len(x)-1).bit_length()):
        for i in range(len(x)):
            if i>>j&1:v[i]-=v[i^(1<<j)]
    return v
def patterns(p):
    rows=ids[p]
    def local(s):
        row=rows[(1<<s)-1];lo=[i for i in range(len(row)) if p*i.bit_count()<=D]
        keys=sorted({row[i] for i in lo});d=sum(1<<k for k in set(row));out=[]
        for flags in product(range(2),repeat=len(keys)):
            dic=dict(zip(keys,flags))
            a=mob([dic[row[i]] if i in lo else 0 for i in range(len(row))])
            v=[sum(a[t] for t in lo if t&i==t)%p for i in range(len(row))]
            if max(v)>1:continue
            val=sum(1<<k for k in set(row) if v[row.index(k)])
            if all(val>>k&1==b for k,b in zip(row,v)):out.append((d,val))
        return out
    opt=[local(s) for s in range(len(rows).bit_length())]
    assert all(not any(p*t.bit_count()<=D<p*t.bit_count()+s for t in range(len(rows[0])))
               for s in range(len(opt)))  # for D=13 specifically
    def rec(s,d,val):
        if s==len(opt):
            yield d,val;return
        for e,y in opt[s]:
            if not ((val^y)&d&e):yield from rec(s+1,d|e,val|y)
    return list(rec(0,0,0))
p5,p7=patterns(5),patterns(7)
pat=sorted({a|b for d,a in p5 for e,b in p7 if not ((a^b)&d&e)})
assert len(pat)==14400 and len(pin)==64
base=np.zeros((len(pat),n+1),np.int64)
for j,key in enumerate(pin):
    k,s=inventory8[key]
    base[:,k]+=s*np.array([a>>j&1 for a in pat],np.int64)
free=[Counter() for _ in N];hist=[Counter() for _ in N]
for key,(k,s) in inventory8.items():
    hist[k][s]+=1
    if key not in pin:free[k][s]+=1
G=[reduce(gcd,h.keys()) for h in hist]
gg=[reduce(gcd,h.keys(),0) or 1 for h in free]
dom=[]
for k,c in enumerate(free):
    bits=1
    for v,mul in c.items():
        step=1
        while mul:
            h=min(mul,step);bits|=bits<<(h*(v//gg[k]))
            mul-=h;step*=2
    dom.append(np.unpackbits(np.frombuffer(bits.to_bytes((bits.bit_length()+7)//8,"little"),
                                 dtype=np.uint8),bitorder="little")[:bits.bit_length()])

rows=sp.Matrix([[C(n-D,k-i) for k in range(n+1)]+[1+D-2*i]+
      [(-1)**(j-i)*C(D-i,j-i) if i<=j else 0 for j in range(D+1)]
      for i in range(D+1)])
m=D-5
P=rows[3:D-2,:]
ends=[0,1,2,28,27,26]
E=[]
for col in range(6):
    h=[0]*(D+1)
    for i in range(3):
        h[i]=int(i==col)-sum(h[j]*C(n-D,i-j) for j in range(i))
        h[D-i]=int(3+i==col)-sum(h[D-j]*C(n-D,i-j) for j in range(i))
    E.append(h)
E=sp.Matrix(E)*rows
assert E[:,ends]==sp.eye(6)
mods=[(k,g) for k,g in enumerate(gg) if g>1]+[(n+2+j,G[j]) for j in range(D+1) if G[j]>1]
def eg(a,b):
    if b==0:return a,1,0
    d,u,v=eg(b,a%b)
    return d,v,u-(a//b)*v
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
    d=gcd(c[0],g);q=g//d
    u=pow(c[0]//d,-1,q) if q>1 else 0
    steps.append((k,g,d,q,u,np.array([a%420 for a in M[0]],np.int64),
                  np.array([int(a)%g for a in P[:,k]],np.int64),
                  np.array([int(a)%g for a in E[:,k]],np.int64)))
    M[0]=[q*a for a in M[0]]
    V=hermite_normal_form(sp.Matrix(M).T).T

lo=[max(0,t-(U-T)//(2*a)) if a>0 else 0 for t,a in zip(N,w)]
hi=[min(t,(U-T)//(-2*a)) if a<0 else t for t,a in zip(N,w)]
lo+=[cd(T+(1<<n),1<<(n-D+1))];hi+=[(U+(1<<n))>>(n-D+1)]
wid=[max(1,h-l) for l,h in zip(lo,hi)]
B=V*P[:,:30]
_,F=(B*sp.diag(*[max(1,(1<<36)//t) for t in wid])).lll_transform()
W=F*V;Z=W*P[:,:30]
assert abs(F.det())==1
invW=420*W.inv()
assert all(x.q==1 for x in invW)
invW=np.array([[int(a)%420 for a in row] for row in invW.tolist()],np.int64)

S=[];res=[];patterns_idx=[]
for choices in product(*[list(map(int,gg[k]*np.flatnonzero(dom[k]))) for k in ends]):
    e=base[:,ends]+np.array(choices)
    ix=np.arange(len(pat));x=np.zeros((len(e),m),np.int64)
    for k,g,d,q,u,vec,col,ecol in steps:
        v=((base[ix,k] if k<=n else 0)-e@ecol-x@col)%g
        keep=v%d==0
        ix,e,x,v=ix[keep],e[keep],x[keep],v[keep]
        x=(x+(((v//d*u)%q)[:,None])*vec)%420
    S.append(e);res.append(x@invW%420);patterns_idx.append(ix)
S=np.vstack(S);res=np.vstack(res);patterns_idx=np.concatenate(patterns_idx)
print("D",D,"cases",len(S),"kernel index",W.det(),"seconds",round(monotonic()-start,1),flush=True)

# Common integer variables y=420*(middle h)*W^{-1}, followed by six exact
# endpoint counts. Every branch requires y_j equal its own residue mod 420.
# A shell column is exactly (y.Z+420*ends.E)/420.
M=Z.col_join(420*E[:,:30]).T
raw=[[int(a) for a in r] for r in M.tolist()]
rows2=raw+[[ -a for a in r] for r in raw]
bounds=[420*h for h in hi]+[-420*l for l in lo]
scales=[420]*m+[N[k] for k in ends]
A=np.array(rows2,dtype=float)*np.array(scales)/(420*np.tile(wid,2)[:,None])
rhs=np.array(bounds)/(420*np.tile(wid,2))
_,_,perm=qr(A[:30].T,pivoting=True,mode="economic")
dim=m+6;I=list(map(int,perm[:dim]))
J=sp.Matrix([raw[k] for k in I]).inv()
box=[int(sp.ceiling(sum(abs(J[j,i])*420*max(abs(lo[k]),abs(hi[k]))
                         for i,k in enumerate(I)))) for j in range(m)]+[N[k] for k in ends]
Q=1<<18
cuts=[{} for _ in range(m)]
def store(j,c,b):
    if c[j]==0:return
    d=abs(c[j]);co=[(a*Q+d//2)//d for a in c[j:]]
    er=sum(abs(d*t-a*Q)*x for t,a,x in zip(co,c[j:],box[j:]))
    bb=(b*Q+er)//d
    if sum(abs(v)*t for v,t in zip(co,box[j:]))+abs(bb)>=2**61:return
    key=tuple(co)
    cuts[j][key]=min(bb,cuts[j].get(key,bb))
def lp(c,A,b):
    return linprog(c,A_ub=A,b_ub=b,bounds=(None,None),method="highs-ds")
rng=np.random.default_rng(413)
pts=[np.zeros(dim)]
for _ in range(128):
    r=lp(rng.normal(size=dim),A,rhs)
    if r.success:pts.append(r.x)
for _ in range(24):
    i,j=rng.integers(len(pts),size=2)
    pts.append((pts[i]+pts[j])/2)
for j in range(m):
    for sg in (-1,1):
        c=[0]*dim;c[j]=sg;store(j,c,box[j])
    for x in pts:
        br=rhs-A[:,j+1:]@x[j+1:]
        for sg in (-1,1):
            q=lp(sg*np.eye(j+1)[-1],A[:,:j+1],br)
            if not q.success:continue
            lam=-q.ineqlin.marginals/np.tile(wid,2)
            use=np.flatnonzero(lam>0)
            if not len(use):continue
            fac=(1<<54)/max(lam[use])
            ls=[max(0,int(round(a*fac))) for a in lam[use]]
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
print("box",box,"strips",list(map(len,cuts)),"seconds",round(monotonic()-start,1),flush=True)

checks=[[] for _ in range(m)]
raw64=np.array(raw,np.int64)
for k,row in enumerate(raw):
    assert sum(abs(a)*v for a,v in zip(row,box))<2**62
    j=next((i for i,v in enumerate(row[:m]) if v),None)
    if j is not None:checks[j].append(k)
for group in checks:group.sort(key=lambda k:min(k,n-k) if k<=n else -1)
nodes=[0]*m;leaves=finished=0;examples=[]
def visit(j,s,ix):
    global leaves
    if monotonic()-start>267:raise TimeoutError
    nodes[j]+=len(s)
    cp,cn=mats[j]
    # Keep temporary storage bounded irrespective of the branching factors.
    for a in range(0,len(s),128):
        v=s[a:a+128];ci=ix[a:a+128]
        upper=np.min((cp[:,-1]-v@cp[:,:-1].T)//Q,axis=1)
        lower=-np.min((cn[:,-1]-v@cn[:,:-1].T)//Q,axis=1)
        lower=np.maximum(lower,-box[j]);upper=np.minimum(upper,box[j])
        r=res[ci,j];lower+=(r-lower)%420
        nums=np.maximum(0,(upper-lower)//420+1)
        ii=np.repeat(np.arange(len(v)),nums)
        if not len(ii):continue
        y=lower[ii]+420*(np.arange(len(ii))-np.repeat(np.cumsum(nums)-nums,nums))
        ns=np.column_stack((y,v[ii]));ids2=ci[ii]
        if not j:leaves+=len(ns)
        for k in checks[j]:
            y=ns@raw64[k,j:]
            assert np.all(y%420==0)
            y//=420
            keep=(lo[k]<=y)&(y<=hi[k])
            if k<=n:
                v0=y-base[patterns_idx[ids2],k]
                assert np.all(v0%gg[k]==0)
                v0//=gg[k]
                keep&=(v0>=0)&(v0<len(dom[k]))
                ii=np.flatnonzero(keep)
                keep[ii]=dom[k][v0[ii]].astype(bool)
            ns,ids2=ns[keep],ids2[keep]
            if not len(ns):break
        if not len(ns):continue
        if j:visit(j-1,ns,ids2)
        else:
            for a,i in zip(ns,ids2):
                L=(a@raw64.T//420).tolist()
                ip=int(patterns_idx[i])
                assert all(0<=v<=N[k] and (v-int(base[ip,k]))%gg[k]==0
                           and 0<=(v-int(base[ip,k]))//gg[k]<len(dom[k])
                           and dom[k][(v-int(base[ip,k]))//gg[k]]
                           for k,v in enumerate(L[:29]))
                num=2*sum(v*t for v,t in zip(L,w))-(1<<n)
                assert num>=T and num==L[-1]*(1<<(n-D+1))-(1<<n)
                examples.append((ip,hex(pat[ip]),num,L[:29]))
                if len(examples)==3:raise StopIteration
status="exhausted"
order=rng.permutation(len(S))
try:
    for a in range(0,len(S),256):
        ii=order[a:a+256]
        visit(m-1,S[ii],ii);finished+=len(ii)
except TimeoutError:status="time cap"
except StopIteration:status="three shell+pin witnesses"
print(status,"complete cases",finished,"nodes",nodes,"leaves",leaves,
      "samples",examples,"seconds",round(monotonic()-start,1),flush=True)
```
