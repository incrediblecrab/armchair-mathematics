```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter
from functools import lru_cache
from math import lcm
import ctypes, pathlib, random, shutil, subprocess, tempfile, time
import numpy as np

# Exhaust the F4-valued subfamily first, including its non-split hosts.
# Then test all parameter tuples taking at most two distinct F16 values.
E=[1]
for _ in range(14):
    x=E[-1]<<1
    E.append(x^(19 if x&16 else 0))
L={x:i for i,x in enumerate(E)}
M=np.array([[E[(L[a]+L[b])%15] if a*b else 0 for b in range(16)]
            for a in range(16)],dtype=np.uint8)
iv=np.array([0]+[E[-L[x]%15] for x in range(1,16)],dtype=np.uint8)
rng=np.random.default_rng(62580)
def rr(A):
    A=A.copy(); p=[]
    for j in range(A.shape[1]):
        k=len(p); z=np.flatnonzero(A[k:,j])
        if not len(z): continue
        i=k+z[0]; A[[i,k]]=A[[k,i]]
        A[k]=M[iv[A[k,j]],A[k]]
        c=A[:,j].copy(); c[k]=0
        A^=M[c[:,None],A[k]]
        p.append(j)
        if len(p)==len(A): break
    return A,p
eye=lambda n:np.eye(n,dtype=np.uint8)
def inv(A):
    n=len(A); R,p=rr(np.column_stack((A,eye(n))))
    return R[:,n:] if p==list(range(n)) else None
def mm(A,B): return np.bitwise_xor.reduce(M[A[:,:,None],B[None,:,:]],axis=1)
def lin(c,A): return np.bitwise_xor.reduce(M[np.array(c,dtype=np.uint8)[:,None,None],A],axis=0)
def mon(t): return tuple(t.count(i) for i in range(5))
def mons(d): return [mon(t) for t in combinations_with_replacement(range(5),d)]
def wt(a): return sum(i*v for i,v in enumerate(a))%5
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def blocks(d):
    m=mons(d); return [[a for a in m if wt(a)==w] for w in range(5)]
unit=mons(1); b4,b5,b8,b9=map(blocks,(4,5,8,9))
F=[[mon((i,i,(w-2*i)%5)) for i in range(5)] for w in range(1,5)]
def prep(d,b):
    small=mons(d-3); out=[]
    for w in range(5):
        ix={a:i for i,a in enumerate(b[w])}; rows=[]; edit=[]
        for j in range(4):
            for a in small:
                if (wt(a)+j+1)%5!=w: continue
                row=np.zeros(len(ix),dtype=np.uint8)
                for i,u in enumerate(F[j]):
                    c=ix[add(a,u)]; row[c]=1
                    if i==2*(j+1)%5: edit.append((len(rows),c,j))
                rows.append(row)
        out.append((np.array(rows),np.array(edit).T,ix))
    return out
p8,p9=prep(8,b8),prep(9,b9)
def normals(pre,b,lam):
    ns=[]; bs=[]
    for w,(base,(i,j,k),ix) in enumerate(pre):
        A=base.copy(); A[i,j]=lam[k]
        R,p=rr(A); q=sorted(set(range(A.shape[1]))-set(p))
        if len(q)!=(17 if w==0 else 16): return None
        N=np.zeros((A.shape[1],len(q)),dtype=np.uint8)
        N[q]=eye(len(q)); N[p]=R[:len(p),q]
        ns.append(N); bs.append([b[w][a] for a in q])
    return ns,bs
def trim(a):
    while len(a) and not a[-1]: a=a[:-1]
    return a
def rem(a,b):
    a=trim(a.copy())
    while len(a)>=len(b):
        a[-len(b):]^=M[M[a[-1],iv[b[-1]]],b]; a=trim(a)
    return a
def gcd(a,b):
    while len(b): a,b=b,rem(a,b)
    return M[iv[a[-1]],a]
def pattern(f):
    d=f[1:].copy(); d[1::2]=0
    if len(gcd(f,trim(d)))!=1: return None
    t=np.array([0,1],dtype=np.uint8); q=t; pat=[]
    for k in range(1,len(f)):
        for _ in range(4):
            if not len(q): break
            v=np.zeros(2*len(q)-1,dtype=np.uint8); v[::2]=M[q,q]; q=rem(v,f)
        v=np.zeros(max(2,len(q)),dtype=np.uint8); v[:len(q)]^=q; v[:2]^=t
        n=len(gcd(f,trim(v)))-1-sum(d for d in pat if k%d==0)
        assert n>=0 and n%k==0
        pat += [k]*(n//k)
        if sum(pat)==len(f)-1: return tuple(pat)
    raise AssertionError
def kry(U):
    n=len(U)
    for _ in range(8):
        v=rng.integers(0,16,(1,n),dtype=np.uint8); rows=[]
        for i in range(n): rows.append(v[0]); v=mm(v,U)
        J=inv(np.array(rows))
        if J is not None: return J,np.r_[mm(v,J)[0],np.uint8(1)]
    return None

starts=[0,17,33,49,65,81]; sl=[slice(a,b) for a,b in zip(starts,starts[1:])]
def host(par):
    lam=np.array(par,dtype=np.uint8); A=normals(p8,b8,lam); B=normals(p9,b9,lam)
    # A finite intersection of four cubics in P4 must be a CI with the
    # expected multigraded Hilbert series, reduced or not.
    if A is None or B is None: return "not finite",None
    ns,bs=A; n9,_=B
    D=np.zeros((5,81,81),dtype=np.uint8)
    for i,e in enumerate(unit):
        for w in range(5):
            u=(w+i)%5
            D[i,sl[w],sl[u]]=n9[u][[p9[u][2][add(a,e)] for a in bs[w]]]
    for _ in range(80):
        ell=rng.integers(0,16,5,dtype=np.uint8); J=inv(lin(ell,D))
        if J is not None: break
    else: return "no unit chart",None
    X=[mm(d,J) for d in D]  # multiplication by x_i/ell on the affine algebra
    def frobrank():
        v=np.zeros((1,81),dtype=np.uint8)
        for i,e in enumerate(unit):
            a=tuple(8*z for z in e); w=wt(a); c=int(ell[i])
            if c: v[0,sl[w]]^=M[E[8*L[c]%15],ns[w][p8[w][2][a]]]
        X2=[mm(x,x) for x in X]
        @lru_cache(None)
        def row(a):
            if not any(a): return v
            i=next(i for i,c in enumerate(a) if c)
            b=list(a); b[i]-=1
            return mm(row(tuple(b)),X2[i])
        return len(rr(np.concatenate([row(a) for group in bs for a in group]))[1])
    H=eye(81)
    for j in range(1,5):
        H=mm(H,lin([M[c,E[3*i*j%15]] for i,c in enumerate(ell)],X))
    Hi=inv(H); assert Hi is not None
    def mat(a):
        P=eye(81)
        for i,c in enumerate(a):
            for _ in range(c): P=mm(P,X[i])
        return mm(P,Hi)
    mats=np.array([mat(a) for a in b5[0]])
    for attempt in range(35):
        cs=rng.integers(0,16,len(mats),dtype=np.uint8); U=lin(cs,mats)
        C=kry(U[sl[0],sl[0]])
        if C is None or pattern(C[1]) is None:
            if attempt==2:
                r=frobrank()
                if r<81: return "nonreduced: Frobenius rank "+str(r),None
            continue
        Ki,f=C; val=M[cs[0],iv[E[5*L[int(ell[0])]%15]]]
        g=np.zeros(17,dtype=np.uint8)
        for j in range(16,-1,-1): g[j]=f[j+1]^(M[val,g[j+1]] if j<16 else 0)
        assert f[0]==M[val,g[0]]
        pat=pattern(g); assert pat and sum(pat)==16
        Ks=[Ki]
        for w in range(1,5):
            C=kry(U[sl[w],sl[w]])
            if C is None: break
            assert np.array_equal(C[1],g)
            Ks.append(C[0])
        if len(Ks)==5: break
    else: return "not separated; Frobenius rank "+str(frobrank()),None
    for _ in range(36):
        q=rng.integers(0,16,len(b4[0]),dtype=np.uint8); pol=[]
        for w in range(5):
            rows=np.array([[ns[w][p8[w][2][add(a,b)]] for a in b4[w]] for b in b4[0]])
            v=mm(lin(q,rows),Ks[w])
            if w==0: v=v[:,:16]^M[v[:,16,None],g[:16]]
            h=g
            for row in v:
                h=gcd(h,trim(row))
                if len(h)==1: break
            if len(h)>1: break
            pol.append(v)
        if len(pol)==5: return "certified",(pat,g,np.array(pol))
    return "no quartic unit",None

# Exact ranks over GF(2^n), up to n=560. Only the binary irreducible
# modulus and the embedded copy of F16 vary between splitting fields.
tmp=tempfile.TemporaryDirectory(); path=pathlib.Path(tmp.name)
cc=path/"r.cpp"; libpath=path/"r.so"
cc.write_text(r'''
#include <array>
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
template<int N> struct Run{
using W=std::array<u,N>;int n;u t,last;
W mul(const W&a,const W&b){
if constexpr(N==1){
d v=cl(a[0],b[0]);while(v>>n)v=(u(v)&last)^cl(u(v>>n),t);return {u(v)};
}else{
u z[2*N+2]={};
for(int i=0;i<N;i++)for(int j=0;j<N;j++){
d v=cl(a[i],b[j]);z[i+j]^=u(v);z[i+j+1]^=u(v>>64);}
u v[N+2]={};for(int i=0;i<N;i++)v[i]=z[i];v[N-1]&=last;
int k=n/64,s=n%64;
for(int j=0;j<N;j++){u h=s?((z[k+j]>>s)|(z[k+j+1]<<(64-s))):z[k+j];
d p=cl(h,t);v[j]^=u(p);v[j+1]^=u(p>>64);}
u h=s?((v[k]>>s)|(v[k+1]<<(64-s))):v[k];d p=cl(h,t);
v[0]^=u(p);v[1]^=u(p>>64);v[N-1]&=last;W r;
for(int i=0;i<N;i++)r[i]=v[i];return r;}}
void run(const u*tab,const uint16_t*m,int cnt,uint8_t*out){
for(int z=0;z<cnt;z++){int ix[7],b=0;
for(int i=0;i<16;i++)if(m[z]>>i&1)ix[b++]=i;
for(int w=0;w<5;w++){
W p[7][7]={},c[7],zero{};int r=0;
for(int j=0;j<14&&r<7;j++){
for(int i=0;i<7;i++)memcpy(c[i].data(),tab+((w*16+ix[i])*14+j)*N,8*N);
for(int i=0;i<7;i++)if(c[i]!=zero){
if(p[i][i]==zero){for(int k=i;k<7;k++)p[i][k]=c[k];r++;break;}
for(int k=i+1;k<7;k++){auto a=mul(c[k],p[i][i]),b=mul(c[i],p[i][k]);
for(int h=0;h<N;h++)c[k][h]=a[h]^b[h];}}}
*out++=r;}}}};
extern "C" void ranks(int n,unsigned t,const u*tab,const uint16_t*m,int cnt,uint8_t*out){
u last=n%64?((u(1)<<(n%64))-1):~u(0);
#define CASE(N) case N:Run<N>{n,t,last}.run(tab,m,cnt,out);break;
switch((n+63)/64){CASE(1) CASE(2) CASE(3) CASE(4) CASE(5) CASE(6) CASE(7) CASE(8) CASE(9)}}
''')
subprocess.run([shutil.which("c++"),"-std=c++17","-O3","-march=native","-shared","-fPIC",
                str(cc),"-o",str(libpath)],check=True)
lib=ctypes.CDLL(str(libpath)); lib.ranks.restype=None
spread=[sum(((a>>j)&1)<<(2*j) for j in range(8)).to_bytes(2,"little") for a in range(256)]
def binarygcd(a,b):
    while b:
        while a.bit_length()>=b.bit_length(): a^=b<<(a.bit_length()-b.bit_length())
        a,b=b,a
    return a
@lru_cache(None)
class GF:
    def __init__(self,n):
        self.n=n; self.mask=(1<<n)-1; self.r=random.Random(9261+n)
        for t in range(3,1<<min(n,20),2):
            if t.bit_count() not in (2,4): continue
            self.t=t; self.mod=(1<<n)|t; self.bits=[j for j in range(t.bit_length()) if t>>j&1]
            x=2
            for k in range(1,n+1):
                x=self.sq(x)
                if k<n and (k<=10 or n%k==0) and binarygcd(x^2,self.mod)!=1: break
            else:
                if x==2: break
        else: raise ValueError(("modulus",n))
        while True:
            x=self.power(self.r.randint(1,self.mask),self.mask//15)
            if self.sq(self.sq(x))^x^1==0: break
        self.emb=[0]*16; v=1
        for c in E: self.emb[c]=v; v=self.mul(v,x)
        assert len(set(self.emb))==16
    def red(self,v):
        while v>>self.n:
            h,v=v>>self.n,v&self.mask
            for i in self.bits: v^=h<<i
        return v
    def sq(self,a):
        return self.red(int.from_bytes(b"".join(spread[x] for x in a.to_bytes((a.bit_length()+7)//8,"little")),"little"))
    def mul(self,a,b):
        if not a or not b: return 0
        if a==1: return b
        if b==1: return a
        if a.bit_length()<b.bit_length(): a,b=b,a
        u=[0,a,a<<1,a^(a<<1)]; u += [x^(a<<2) for x in u]; u += [x^(a<<3) for x in u]
        v=0
        for x in b.to_bytes((b.bit_length()+7)//8,"big"): v=(v<<8)^(u[x>>4]<<4)^u[x&15]
        return self.red(v)
    def power(self,a,e):
        v=1
        while e:
            if e&1: v=self.mul(v,a)
            e>>=1
            if e: a=self.sq(a)
        return v
    def inv(self,a):
        assert a
        u,v,x,y=a,self.mod,1,0
        while u!=1:
            j=u.bit_length()-v.bit_length()
            if j<0: u,v,x,y,j=v,u,y,x,-j
            u^=v<<j; x^=y<<j
        return self.red(x)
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
        powers.append(p); c=np.zeros(31,dtype=np.uint8); c[::2]=M[p,p]
        p=np.zeros(16,dtype=np.uint8); v=rem(c,g); p[:len(v)]=v
    assert np.array_equal(p,powers[0])
    factors=[[K.emb[c] for c in g]]
    for _ in range(128):
        if len(factors)==16: break
        a=K.r.randint(1,K.mask); tr=[0]*16
        for p in powers:
            tab=[0,a]
            for i in (2,4,8):
                b=K.mul(a,K.emb[i]); tab += [v^b for v in tab]
            tr=[x^tab[y] for x,y in zip(tr,p)]; a=K.sq(a)
        nxt=[]
        for h in factors:
            if len(h)==2: nxt.append(h); continue
            u,v=h,list(trim(tr.copy()))
            while v:
                b=K.inv(v[-1]); v=[K.mul(x,b) for x in v]
                u,v=v,div(u,v,K)[1]
            if len(u) in (1,len(h)): nxt.append(h)
            else:
                q,r=div(h,u,K); assert not r
                nxt.extend((u,q))
        factors=nxt
    assert len(factors)==16
    return sorted(h[0] for h in factors)
choices=[sum(1<<j for j in s) for s in combinations(range(16),7)]
def search(pat,g,B):
    K=GF(4*lcm(*pat)); rs=roots(g,K); N=(K.n+63)//64
    perm=[rs.index(K.power(r,16)) for r in rs]
    tab=np.empty((5,16,14,N),dtype=np.uint64)
    for i,r in enumerate(rs):
        a=1; v=[]
        for j in range(17):
            v.append([K.mul(a,e) for e in K.emb]); a=K.mul(a,r)
        chk=0
        for j,c in enumerate(g): chk^=v[j][c]
        assert not chk
        for w,b in enumerate(B):
            for k,f in enumerate(b):
                a=0
                for j,c in enumerate(f): a^=v[j][c]
                for h in range(N): tab[w,i,k,h]=(a>>(64*h))&((1<<64)-1)
    seen=set(); masks=[]; mult=[]
    for a in choices:
        if a in seen: continue
        masks.append(a); k=0
        while a not in seen:
            seen.add(a); k+=1
            a=sum(1<<perm[j] for j in range(16) if a>>j&1)
        assert a==masks[-1]
        mult.append(k)
    m=np.array(masks,dtype=np.uint16); out=np.empty((len(m),5),dtype=np.uint8)
    ptr=lambda x:ctypes.c_void_p(x.ctypes.data)
    lib.ranks(K.n,K.t,ptr(tab),ptr(m),len(m),ptr(out))
    sums=out.sum(axis=1); hist=Counter()
    for a,b in zip(sums,mult): hist[int(a)]+=b
    assert sum(hist.values())==11440
    i=int(sums.argmin())
    return hist,(masks[i],out[i].tolist(),K.mod,K.emb[2],rs)
def orbit(p):
    C=set()
    for _ in range(4):
        for k in (1,2,3,4): C.add(tuple(p[k*i%5-1] for i in range(1,5)))
        p=tuple(int(M[v,v]) for v in p)
    return C
F4={1,6,7}; small={min(orbit(p)) for p in product(F4,repeat=4)}
two={min(orbit(p)) for a,b in combinations(range(1,16),2) for p in product((a,b),repeat=4)}
pars=sorted(small)+sorted(two-small)
print("F4 classes, two-value classes, union:",len(small),len(two),len(pars),flush=True)
stats=Counter(); weighted=Counter(); agg=Counter(); agg4=Counter(); start=time.monotonic(); done=0
for par in pars:
    if time.monotonic()-start>242: break
    n=len(orbit(par))
    if par==(1,1,1,1):
        status="certified"; h=Counter({34:244,35:11196}); pat=(1,)*16
    else:
        status,data=host(par)
        if data:
            pat,g,B=data
            h,best=search(pat,g,B)
            if min(h)<=30:
                print("HIT: parameter, orbit polynomial, mask, ranks, modulus, embedded t, roots:",
                      par,g.tolist(),best,flush=True)
                break
    done+=1; stats[status]+=1; weighted[status]+=n
    if status=="certified":
        agg.update(h)
        if par in small: agg4.update(h)
    if par in small or (status=="certified" and min(h)<35) or done%20==0:
        print("class",par,"size",n,status,
              (pat,dict(sorted(h.items()))) if status=="certified" else "",flush=True)
    if done==len(small):
        print("F4 COMPLETE. classes:",dict(stats),"raw parameters:",dict(weighted),
              "seven-subset histogram on representatives:",dict(sorted(agg4.items())),flush=True)
print("all completed classes:",done,"of",len(pars),"status:",dict(stats),"in parameter tuples:",
      dict(weighted),"subset histogram on representatives:",dict(sorted(agg.items())),
      "seconds:",round(time.monotonic()-start,1),flush=True)
tmp.cleanup()
```
