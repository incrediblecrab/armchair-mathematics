```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter
from functools import lru_cache
from math import lcm
import ctypes, pathlib, tempfile, subprocess, shutil, random, time
import numpy as np

# Projective computation: neither x0 != 0 nor separation by x1^5 is required.
E = [1]
for _ in range(14):
    a = 2*E[-1]
    E.append(a ^ (19 if a & 16 else 0))
lg = {v:i for i,v in enumerate(E)}
M = np.array([[E[(lg[a]+lg[b])%15] if a*b else 0 for b in range(16)]
              for a in range(16)],dtype=np.uint8)
iv = np.array([0]+[E[-lg[i]%15] for i in range(1,16)],dtype=np.uint8)
rng = np.random.default_rng(95276)

def rr(A):
    A=A.copy()
    p=[]
    for j in range(A.shape[1]):
        k=len(p)
        z=np.flatnonzero(A[k:,j])
        if not len(z): continue
        i=k+z[0]
        A[[k,i]]=A[[i,k]]
        A[k]=M[iv[A[k,j]],A[k]]
        c=A[:,j].copy()
        c[k]=0
        A ^= M[c[:,None],A[k]]
        p.append(j)
        if len(p)==len(A): break
    return A,p

def eye(n): return np.eye(n,dtype=np.uint8)
def inv(A):
    n=len(A)
    R,p=rr(np.column_stack((A,eye(n))))
    return R[:,n:] if p==list(range(n)) else None
def mm(A,B):
    return np.bitwise_xor.reduce(M[A[:,:,None],B[None,:,:]],axis=1)
def lin(cs, mats):
    return np.bitwise_xor.reduce(M[np.array(cs,dtype=np.uint8)[:,None,None],mats],axis=0)

def mons(d):
    return [tuple(t.count(i) for i in range(5))
            for t in combinations_with_replacement(range(5),d)]
def wt(a): return sum(i*v for i,v in enumerate(a))%5
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def blocks(d):
    l=mons(d)
    return [[a for a in l if wt(a)==w] for w in range(5)]
unit=mons(1)
b4,b8,b9=map(blocks,(4,8,9))
F=[[(lambda t:tuple(t.count(k) for k in range(5)))((i,i,(w-2*i)%5))
    for i in range(5)] for w in range(1,5)]

def prep(d,b):
    small=mons(d-3)
    ans=[]
    for w in range(5):
        ix={a:i for i,a in enumerate(b[w])}
        rows=[]; edit=[]
        for j in range(4):
            for a in small:
                if (wt(a)+j+1)%5!=w: continue
                row=np.zeros(len(ix),dtype=np.uint8)
                for i,u in enumerate(F[j]):
                    c=ix[add(a,u)]
                    row[c]=1
                    if i==2*(j+1)%5: edit.append((len(rows),c,j))
                rows.append(row)
        ans.append((np.array(rows),np.array(edit).T,ix))
    return ans
prep8,prep9=prep(8,b8),prep(9,b9)
def normals(pre,b,lam):
    ns=[]; bs=[]
    for w,(base,(i,j,k),ix) in enumerate(pre):
        A=base.copy()
        A[i,j]=lam[k]
        R,p=rr(A)
        q=sorted(set(range(A.shape[1]))-set(p))
        if len(q)!=(17 if w==0 else 16): return None
        N=np.zeros((A.shape[1],len(q)),dtype=np.uint8)
        N[q]=eye(len(q))
        N[p]=R[:len(p),q]
        ns.append(N); bs.append([b[w][a] for a in q])
    return ns,bs

def trim(a):
    while len(a) and not a[-1]: a=a[:-1]
    return a
def rem(a,b):
    a=trim(a.copy())
    while len(a)>=len(b):
        a[-len(b):] ^= M[M[a[-1],iv[b[-1]]],b]
        a=trim(a)
    return a
def gcd(a,b):
    while len(b): a,b=b,rem(a,b)
    return M[iv[a[-1]],a]
def facpat(g):
    der=g[1:].copy()
    der[1::2]=0
    if len(gcd(g,trim(der)))!=1: return None
    t=np.array([0,1],dtype=np.uint8)
    q=t; pat=[]
    for k in range(1,len(g)):
        for _ in range(4):
            if not len(q): break
            v=np.zeros(2*len(q)-1,dtype=np.uint8)
            v[::2]=M[q,q]
            q=rem(v,g)
        v=np.zeros(max(2,len(q)),dtype=np.uint8)
        v[:len(q)]^=q
        v[:2]^=t
        a=len(gcd(g,trim(v)))-1-sum(d for d in pat if k%d==0)
        assert a>=0 and a%k==0
        pat += [k]*(a//k)
        if sum(pat)==len(g)-1: return pat
    raise AssertionError
def krylov(U):
    n=len(U)
    for _ in range(6):
        v=rng.integers(0,16,(1,n),dtype=np.uint8)
        K=[]
        for i in range(n):
            K.append(v[0])
            v=mm(v,U)
        Ki=inv(np.array(K))
        if Ki is not None: return Ki,np.r_[mm(v,Ki)[0],np.uint8(1)]
    return None

starts=[0,17,33,49,65,81]
sl=[slice(a,b) for a,b in zip(starts,starts[1:])]
def host(par):
    lam=np.array(par,dtype=np.uint8)
    A=normals(prep8,b8,lam); B=normals(prep9,b9,lam)
    if A is None or B is None: return "Hilbert screen",None
    ns,bs=A; n9,_=B
    D=np.zeros((5,81,81),dtype=np.uint8)
    for i,e in enumerate(unit):
        for w in range(5):
            u=(w+i)%5
            ids=[prep9[u][2][add(a,e)] for a in bs[w]]
            D[i,sl[w],sl[u]]=n9[u][ids]
    for _ in range(45):
        ell=rng.integers(0,16,5,dtype=np.uint8)
        J=inv(lin(ell,D))
        if J is not None: break
    else: return "no rational unit linear form",None
    X=[mm(d,J) for d in D]
    # H=Norm_C5(ell) is a homogeneous invariant unit of degree five.
    H=eye(81)
    for j in range(1,5):
        H=mm(H,lin([M[v,E[(3*i*j)%15]] for i,v in enumerate(ell)],X))
    Hi=inv(H)
    assert Hi is not None
    # Invariant quintics separate geometric orbits (the linear-system
    # search below can still miss a separating F16-linear combination).
    mats=[]
    for a in blocks(5)[0]:
        P=eye(81)
        for i,e in enumerate(a):
            for _ in range(e): P=mm(P,X[i])
        mats.append(mm(P,Hi))
    mats=np.array(mats)
    for w in range(5):
        assert not np.any(mats[:,sl[w],:starts[w]])
        assert not np.any(mats[:,sl[w],starts[w+1]:])
    for attempt in range(18):
        cs=rng.integers(0,16,len(mats),dtype=np.uint8)
        U=lin(cs,mats)
        C=krylov(U[sl[0],sl[0]])
        if C is None: continue
        Ki,f=C
        if facpat(f) is None: continue
        # T/H has 17 distinct orbit values. The one fixed point is e0;
        # every other fiber contains at least 5 points, exhausting 81.
        val=M[cs[0],iv[E[5*lg[int(ell[0])]%15]]]
        g=np.zeros(17,dtype=np.uint8)
        for j in range(16,-1,-1):
            g[j]=f[j+1]^(M[val,g[j+1]] if j<16 else 0)
        assert f[0]==M[val,g[0]]
        pat=facpat(g)
        assert pat and sum(pat)==16
        Ks=[Ki]
        for w in range(1,5):
            C=krylov(U[sl[w],sl[w]])
            if C is None: break
            assert np.array_equal(C[1],g)
            Ks.append(C[0])
        if len(Ks)==5: break
    else: return "no squarefree separating invariant found",None
    # Multiply all quartics by the same weight-zero quartic Q. Coprimality
    # below certifies that Q does not erase any of the sixteen orbit rows.
    for _ in range(30):
        q=rng.integers(0,16,len(b4[0]),dtype=np.uint8)
        pol=[]
        for w in range(5):
            rows=np.array([[ns[w][prep8[w][2][add(a,b)]] for a in b4[w]]
                           for b in b4[0]])
            v=mm(lin(q,rows),Ks[w])
            if w==0: v=v[:,:16]^M[v[:,16,None],g[:16]]
            h=g
            for row in v:
                h=gcd(h,trim(row))
                if len(h)==1: break
            if len(h)>1: break
            pol.append(v)
        if len(pol)==5: return "certified",(tuple(pat),g,np.array(pol))
    return "no quartic unit found",None

# Rank arithmetic for splitting fields of binary degree <=64.
tmp=tempfile.TemporaryDirectory()
root=pathlib.Path(tmp.name)
cc=root/"rank.cpp"; so=root/"rank.so"
cc.write_text(r'''
#include <cstdint>
#include <cstring>
#if defined(__PCLMUL__)
#include <wmmintrin.h>
#endif
using u=uint64_t;using d=__uint128_t;
inline d cl(u a,u b){
#if defined(__PCLMUL__)
auto v=_mm_clmulepi64_si128(_mm_set_epi64x(0,a),_mm_set_epi64x(0,b),0);
d r;memcpy(&r,&v,16);return r;
#else
d r=0;while(b){r^=d(a)<<__builtin_ctzll(b);b&=b-1;}return r;
#endif
}
extern "C" void ranks(int n,unsigned tail,const u*data,const uint16_t*m,int cnt,uint8_t*out){
u mask=n==64?~u(0):((u(1)<<n)-1);
auto mul=[&](u a,u b){d v=cl(a,b);while(v>>n)v=(u(v)&mask)^cl(u(v>>n),tail);return u(v);};
for(int z=0;z<cnt;z++)for(int w=0;w<5;w++){
u p[7][7]={};int r=0;
for(int j=0;j<14&&r<7;j++){
u c[7];int at=0;for(int i=0;i<16;i++)if(m[z]>>i&1)c[at++]=data[(w*16+i)*14+j];
for(int k=0;k<7;k++)if(c[k]){
if(!p[k][k]){memcpy(p[k]+k,c+k,(7-k)*8);r++;break;}
for(int h=k+1;h<7;h++)c[h]=mul(c[h],p[k][k])^mul(c[k],p[k][h]);}}
*out++=r;}}
''')
subprocess.run([shutil.which("c++"),"-O3","-march=native","-shared","-fPIC",
                str(cc),"-o",str(so)],check=True)
lib=ctypes.CDLL(str(so)); lib.ranks.restype=None
class GF:
    def __init__(self,n):
        self.n=n; self.mask=(1<<n)-1
        self.r=random.Random(9261+n)
        for t in range(3,1<<min(18,n),2):
            if t.bit_count() not in (2,4): continue
            self.t=t; self.mod=(1<<n)^t; x=2
            for k in range(1,n+1):
                x=self.mul(x,x)
                if k<n and n%k==0:
                    a,b=self.mod,x^2
                    while b:
                        while a.bit_length()>=b.bit_length(): a^=b<<(a.bit_length()-b.bit_length())
                        a,b=b,a
                    if a!=1: break
            else:
                if x==2: break
        else: raise ValueError(n)
        while True:
            x=self.power(self.r.randint(1,self.mask),self.mask//15)
            if self.mul(self.mul(x,x),self.mul(x,x))^x^1==0: break
        self.emb=[0]*16
        v=1
        for c in E: self.emb[c]=v; v=self.mul(v,x)
        assert len(set(self.emb))==16
    def mul(self,a,b):
        if not a or not b: return 0
        v=0
        while b:
            k=(b&-b).bit_length()-1
            v^=a<<k; b&=b-1
        while v>>self.n:
            h,v=v>>self.n,v&self.mask
            t=self.t
            while t:
                v^=h<<((t&-t).bit_length()-1); t&=t-1
        return v
    def power(self,a,n):
        v=1
        while n:
            if n&1: v=self.mul(v,a)
            a=self.mul(a,a); n>>=1
        return v
field=lru_cache(None)(GF)
def div(f,g,K):
    f=list(trim(f.copy())); q=[0]*max(0,len(f)-len(g)+1)
    assert g[-1]==1
    while len(f)>=len(g):
        i=len(f)-len(g); c=q[i]=f.pop()
        for j,b in enumerate(g[:-1]): f[i+j]^=K.mul(b,c)
        while f and not f[-1]: f.pop()
    return q,f
def roots(g,K):
    powers=[]; p=np.zeros(16,dtype=np.uint8); p[1]=1
    for _ in range(K.n):
        powers.append(p)
        c=np.zeros(31,dtype=np.uint8); c[::2]=M[p,p]
        p=np.zeros(16,dtype=np.uint8)
        v=rem(c,g); p[:len(v)]=v
    assert np.array_equal(p,powers[0])
    factors=[[K.emb[c] for c in g]]
    for _ in range(128):
        if len(factors)==16: break
        a=K.r.randint(1,K.mask); tr=[0]*16
        for p in powers:
            tab=[K.mul(a,e) for e in K.emb]
            tr=[x^tab[y] for x,y in zip(tr,p)]
            a=K.mul(a,a)
        nxt=[]
        for h in factors:
            if len(h)==2: nxt.append(h); continue
            u,v=h,list(trim(tr.copy()))
            while v:
                b=K.power(v[-1],K.mask-1)
                v=[K.mul(x,b) for x in v]
                u,v=v,div(u,v,K)[1]
            if len(u) in (1,len(h)): nxt.append(h)
            else:
                q,r=div(h,u,K); assert not r
                nxt.extend((u,q))
        factors=nxt
    assert len(factors)==16
    return sorted(h[0] for h in factors)

def search(pat,g,B):
    K=field(4*lcm(*pat)); rs=roots(g,K)
    perm=[rs.index(K.power(r,16)) for r in rs]
    tab=np.empty((5,16,14),dtype=np.uint64)
    for i,r in enumerate(rs):
        a=1; v=[]
        for j in range(17):
            v.append([K.mul(a,e) for e in K.emb])
            a=K.mul(a,r)
        chk=0
        for j,c in enumerate(g): chk^=v[j][c]
        assert not chk
        for w,b in enumerate(B):
            for k,f in enumerate(b):
                a=0
                for j,c in enumerate(f): a^=v[j][c]
                tab[w,i,k]=a
    seen=set(); masks=[]; mult=[]
    for s in combinations(range(16),7):
        a=sum(1<<j for j in s)
        if a in seen: continue
        masks.append(a); k=0
        while a not in seen:
            seen.add(a); k+=1
            a=sum(1<<perm[j] for j in range(16) if a>>j&1)
        mult.append(k)
    m=np.array(masks,dtype=np.uint16)
    out=np.empty((len(m),5),dtype=np.uint8)
    ptr=lambda x:ctypes.c_void_p(x.ctypes.data)
    lib.ranks(K.n,K.t,ptr(tab),ptr(m),len(m),ptr(out))
    sums=out.sum(axis=1); hist=Counter()
    for a,b in zip(sums,mult): hist[int(a)]+=b
    assert sum(hist.values())==11440
    i=int(sums.argmin())
    return hist,(masks[i],out[i].tolist(),K.mod,K.emb[2],rs)

def canon(p):
    C=[]
    for _ in range(4):
        for k in (1,2,3,4):
            C.append(tuple(p[k*i%5-1] for i in range(1,5)))
        p=tuple(int(M[v,v]) for v in p)
    return min(C)

# Prioritize exceptional parameters, not generic ones. Include the
# whole F4 subfamily and all choices using only {1,a}.
pars={canon(p) for p in product((1,6,7),repeat=4)}
for a in range(1,16):
    pars.update(canon(p) for p in product((1,a),repeat=4))
for a,b in product(range(1,16),repeat=2):
    if b in (6,7): pars.add(canon((1,a,b,1)))
stats=Counter(); pats=Counter(); agg=Counter(); small=[]
start=time.monotonic()
for par in sorted(pars,key=lambda p:(not set(p)<={1,6,7},p)):
    if par==(1,1,1,1): continue  # already certified directly
    if time.monotonic()-start>235: break
    status,data=host(par); stats[status]+=1
    if data is None: continue
    pat,g,B=data
    deg=lcm(*pat); pats[deg]+=1
    if deg>16: continue
    h,best=search(pat,g,B)
    agg.update(h); small.append(par)
    print("lambda",par,"orbit degrees",pat,"h histogram",dict(sorted(h.items())),
          flush=True)
    if min(h)<=30:
        print("HIT: chosen root mask, block ranks, binary modulus, embedded t, roots:",
              best,flush=True)
        break
print("parameters targeted excluding all-one:",len(pars)-1,"screens:",dict(stats),
      "splitting degrees:",dict(sorted(pats.items())),"full subset searches:",len(small),
      "aggregate:",dict(sorted(agg.items())),"seconds:",round(time.monotonic()-start,1))
tmp.cleanup()
```
