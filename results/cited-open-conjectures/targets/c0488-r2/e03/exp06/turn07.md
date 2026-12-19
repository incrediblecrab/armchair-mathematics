```python
from itertools import product, combinations_with_replacement
from collections import Counter
from functools import lru_cache
from math import gcd, lcm
import ctypes, pathlib, random, shutil, subprocess, tempfile, time
import numpy as np

# Broaden the search to three- and four-value parameters. A seven-orbit
# union is encoded by a degree-seven divisor of the orbit polynomial.
# The quartic rank on that union is the rank of polynomial reduction
# modulo the divisor; actual point coordinates are not needed.
tmp = tempfile.TemporaryDirectory()
root = pathlib.Path(tmp.name)
cc, so = root/"orbit.cpp", root/"orbit.so"
cc.write_text(r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstring>
#include <vector>
#if defined(__PCLMUL__)
#include <wmmintrin.h>
#endif
using U=uint64_t; using D=__uint128_t; using B=uint8_t;
extern "C" int elim(B*a,int m,int n,const B*mt,int*p){
    B mul[16][256];assert(n<=256);int k=0;
    for(int j=0;j<n&&k<m;j++){
        int i=k;while(i<m&&!a[i*n+j])i++;if(i==m)continue;
        if(i!=k)for(int h=j;h<n;h++)std::swap(a[i*n+h],a[k*n+h]);
        B *v=a+k*n,c=v[j],iv=1;while(mt[c*16+iv]!=1)iv++;
        for(int h=j;h<n;h++)v[h]=mt[iv*16+v[h]];
        for(int f=1;f<16;f++)for(int h=j;h<n;h++)mul[f][h]=mt[f*16+v[h]];
        for(int t=0;t<m;t++)if(t!=k){
            B *u=a+t*n,f=u[j];if(f)for(int h=j;h<n;h++)u[h]^=mul[f][h];
        }
        p[k++]=j;
    }return k;
}
inline D cl(U a,U b){
#if defined(__PCLMUL__)
    auto v=_mm_clmulepi64_si128(_mm_set_epi64x(0,a),_mm_set_epi64x(0,b),0);
    D r;memcpy(&r,&v,16);return r;
#else
    D r=0;while(b){r^=D(a)<<__builtin_ctzll(b);b&=b-1;}return r;
#endif
}
struct Field{
    int n;U tail,mask;
    U mul(U a,U b)const{
        D v=cl(a,b);while(v>>n)v=(U(v)&mask)^cl(U(v>>n),tail);return U(v);
    }
    int bits(D a)const{
        if(U h=U(a>>64))return 128-__builtin_clzll(h);
        return a?64-__builtin_clzll(U(a)):0;
    }
    U inv(U a)const{
        assert(a);D u=a,v=(D(1)<<n)|tail,x=1,y=0;
        while(u!=1){
            int j=bits(u)-bits(v);
            if(j<0){std::swap(u,v);std::swap(x,y);j=-j;}
            u^=v<<j;x^=y<<j;
        }
        while(x>>n)x=(U(x)&mask)^cl(U(x>>n),tail);
        return U(x);
    }
};
struct P{int d=-1; U a[34]={};};
void trim(P&f){while(f.d>=0&&!f.a[f.d])--f.d;}
P mono(P f,const Field&K){
    if(f.d>=0&&f.a[f.d]!=1){U c=K.inv(f.a[f.d]);for(int i=0;i<=f.d;i++)f.a[i]=K.mul(f.a[i],c);}
    return f;
}
P rem(P f,const P&g,const Field&K,P*q=nullptr){
    assert(g.d>=0&&g.a[g.d]==1);
    while(f.d>=g.d){
        int j=f.d-g.d;U c=f.a[f.d];if(q){q->a[j]=c;q->d=std::max(q->d,j);}
        f.a[f.d--]=0;
        for(int i=0;i<g.d;i++)if(g.a[i])f.a[i+j]^=K.mul(g.a[i],c);
        trim(f);
    }return f;
}
P pgcd(P a,P b,const Field&K){
    while(b.d>=0){b=mono(b,K);P c=rem(a,b,K);a=b;b=c;}return mono(a,K);
}
P sqmod(const P&a,const P&m,const Field&K){
    P v;if(a.d<0)return v;v.d=2*a.d;
    for(int i=0;i<=a.d;i++)v.a[2*i]=K.mul(a.a[i],a.a[i]);
    return rem(v,m,K);
}
U state=0x9e3779b97f4a7c15ull;
U rnd(){state^=state<<13;state^=state>>7;state^=state<<17;return state;}
void equaldeg(P f,int d,const Field&K,std::vector<P>&out){
    if(f.d==d){out.push_back(f);return;}
    for(;;){
        P a,tr;a.d=f.d-1;for(int j=0;j<=a.d;j++)a.a[j]=rnd()&K.mask;trim(a);
        tr.d=f.d-1;
        for(int j=0;j<K.n*d;j++){
            for(int i=0;i<=a.d;i++)tr.a[i]^=a.a[i];
            a=sqmod(a,f,K);
        }
        trim(tr);P h=pgcd(f,tr,K);
        if(h.d>0&&h.d<f.d){
            P q;P r=rem(f,h,K,&q);assert(r.d<0);
            equaldeg(h,d,K,out);equaldeg(q,d,K,out);return;
        }
    }
}
std::vector<P> factor(P f,const Field&K){
    std::vector<P> ans;P t;t.d=1;t.a[1]=1;P a=t;
    for(int j=1;2*j<=f.d;j++){
        for(int k=0;k<K.n;k++)a=sqmod(a,f,K);
        P b=a;b.d=std::max(1,b.d);b.a[1]^=1;trim(b);
        P h=pgcd(f,b,K);
        if(h.d>0){
            equaldeg(h,j,K,ans);P q;P r=rem(f,h,K,&q);assert(r.d<0);f=q;
            if(f.d>0)a=rem(a,f,K);
        }
    }
    if(f.d>0)ans.push_back(f);
    return ans;
}
int rank7(const U a[7][14],const Field&K){
    U p[7][7]={};int r=0;
    for(int j=0;j<14;j++){
        U c[7];for(int i=0;i<7;i++)c[i]=a[i][j];
        for(int i=0;i<7;i++)if(c[i]){
            if(!p[i][i]){
                if(++r==7)return r;
                for(int h=i;h<7;h++)p[i][h]=c[h];break;
            }
            for(int h=i+1;h<7;h++)
                c[h]=K.mul(c[h],p[i][i])^K.mul(p[i][h],c[i]);
        }
    }return r;
}
extern "C" int probe(int n,U tail,const U*emb,const B*g,const B*b,
                     int*pat,int*hist,U*hit){
    Field K{n,tail,n==64?~U(0):((U(1)<<n)-1)};
    P f;f.d=16;for(int i=0;i<=16;i++)f.a[i]=emb[g[i]];
    auto fs=factor(f,K);int l=fs.size(),off[17]={},perm[16]={};
    U rows[5][16][14]={};
    for(int j=0;j<l;j++){
        const P&h=fs[j];pat[j]=h.d;off[j+1]=off[j]+h.d;
        P h16=h;for(int i=0;i<h.d;i++)
            for(int k=0;k<4;k++)h16.a[i]=K.mul(h16.a[i],h16.a[i]);
        int v=0;while(v<l&&(fs[v].d!=h.d||memcmp(fs[v].a,h16.a,8*(h.d+1))))v++;
        assert(v<l);perm[j]=v;
        if(h.d>7)continue;
        for(int w=0;w<5;w++)for(int c=0;c<14;c++){
            P a;a.d=16;for(int k=0;k<17;k++)a.a[k]=emb[b[(w*14+c)*17+k]];
            trim(a);a=rem(a,h,K);
            for(int k=0;k<h.d;k++)rows[w][off[j]+k][c]=a.a[k];
        }
    }
    assert(off[l]==16);std::vector<B> len(1<<l),seen(1<<l);
    for(int m=1;m<(1<<l);m++){
        len[m]=len[m&(m-1)]+pat[__builtin_ctz(unsigned(m))];
        if(len[m]!=7||seen[m])continue;
        int a=m,mult=0;
        do{
            seen[a]=1;int next=0;
            for(int v=a;v;v&=v-1)next|=1<<perm[__builtin_ctz(unsigned(v))];
            a=next;mult++;
        }while(a!=m);
        int h=0;
        for(int w=0;w<5;w++){
            U mat[7][14];int ix=0;
            for(int v=m;v;v&=v-1){int j=__builtin_ctz(unsigned(v));
                for(int k=off[j];k<off[j+1];k++)memcpy(mat[ix++],rows[w][k],14*8);}
            h+=rank7(mat,K);
        }
        hist[h]+=mult;
        if(h<=30){
            P q;q.d=0;q.a[0]=1;
            for(int v=m;v;v&=v-1){const P&u=fs[__builtin_ctz(unsigned(v))];
                P z;z.d=q.d+u.d;
                for(int i=0;i<=q.d;i++)for(int j=0;j<=u.d;j++)
                    z.a[i+j]^=K.mul(q.a[i],u.a[j]);
                q=z;}
            memcpy(hit,q.a,8*8);return -1;
        }
    }return l;
}
''')
subprocess.run([shutil.which("c++"),"-O3","-std=c++17","-march=native","-shared","-fPIC",
                str(cc),"-o",str(so)],check=True)
lib=ctypes.CDLL(str(so))
ptr=lambda a:ctypes.c_void_p(a.ctypes.data)
U64=ctypes.c_uint64
lib.probe.argtypes=[ctypes.c_int,U64]+[ctypes.c_void_p]*6

E=[1]
for _ in range(14):
    c=E[-1]*2;E.append(c^(19 if c&16 else 0))
lg={c:i for i,c in enumerate(E)}
M=np.array([[E[(lg[a]+lg[b])%15] if a*b else 0 for b in range(16)] for a in range(16)],dtype=np.uint8)
iv=np.array([0]+[E[-lg[x]%15] for x in range(1,16)],dtype=np.uint8)
def rref(A):
    A=np.ascontiguousarray(A).copy()
    p=np.zeros(min(A.shape),dtype=np.int32)
    k=lib.elim(ptr(A),*A.shape,ptr(M),ptr(p))
    return A,p[:k]
def mm(A,B):return np.bitwise_xor.reduce(M[A[:,:,None],B[None,:,:]],axis=1)
def trim(a):
    while len(a) and not a[-1]:a=a[:-1]
    return a
def pgcd(a,b):
    b=trim(b)
    while len(b):
        a=a.copy()
        while len(a)>=len(b):
            a[-len(b):]^=M[M[a[-1],iv[b[-1]]],b];a=trim(a)
        a,b=b,a
    return a
def mon(t):return tuple(t.count(i) for i in range(1,5))
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def wt(a):return sum(i*v for i,v in enumerate(a,1))%5
allm=sorted((a for a in product(range(10),repeat=4) if sum(a)<=9),key=lambda a:(-sum(a),a))
cols=[[a for a in allm if wt(a)==w] for w in range(5)]
ix=[{a:i for i,a in enumerate(C)} for C in cols]
Fs=[[mon((i,i,(w-2*i)%5)) for i in range(5)] for w in range(1,5)]
base=[];edit=[]
for w in range(5):
    rows=[];ch=[]
    for j in range(4):
        for a in allm:
            if sum(a)>6 or (wt(a)+j+1)%5!=w:continue
            row=np.zeros(len(cols[w]),dtype=np.uint8)
            for i,b in enumerate(Fs[j]):
                c=ix[w][add(a,b)];row[c]=1
                if i==2*(j+1)%5:ch.append((len(rows),c,j))
            rows.append(row)
    base.append(np.array(rows));edit.append(np.array(ch).T)
units=[mon((i,)) for i in range(1,5)]
mons=list(combinations_with_replacement(range(5),4))
def host(par):
    lam=np.array(par,dtype=np.uint8);N=[];basis=[]
    for w in range(5):
        A=base[w].copy();i,j,k=edit[w];A[i,j]=lam[k]
        R,p=rref(A);q=np.setdiff1d(np.arange(A.shape[1]),p,assume_unique=True)
        b=[cols[w][c] for c in q]
        if len(b)!=(17 if w==0 else 16) or any(sum(a)==9 for a in b):
            return "chart/Hilbert screen",None
        V=np.zeros((A.shape[1],len(q)),dtype=np.uint8)
        V[q]=np.eye(len(q),dtype=np.uint8);V[p]=R[:len(p),q]
        N.append(V);basis.append(b)
    for j,e in enumerate(units,1):
        T=np.eye(17,dtype=np.uint8);w=0
        for _ in range(5):
            u=(w+j)%5;T=mm(T,N[u][[ix[u][add(a,e)] for a in basis[w]]]);w=u
        v=N[0][ix[0][(0,0,0,0)]][None,:];K=[]
        for _ in range(17):K.append(v[0]);v=mm(v,T)
        R,p=rref(np.column_stack((K,np.eye(17,dtype=np.uint8))))
        if list(p[:17])!=list(range(17)):continue
        Ki=R[:,17:];f=np.r_[mm(v,Ki)[0],np.uint8(1)]
        assert f[0]==0
        df=f[1:].copy();df[1::2]=0
        if len(pgcd(f,df))!=1:return "nonreduced",None
        g=np.ascontiguousarray(f[1:])
        B=[]
        for w in range(5):
            k=(-w*pow(j,-1,5))%5
            ids=[ix[0][add(mon(t),tuple(k*v for v in e))] for t in mons if sum(t)%5==w]
            B.append(mm(N[0][ids],Ki))
        return "certified",(j,g,np.ascontiguousarray(B,dtype=np.uint8))
    return "no separating coordinate fifth power",None

def bgcd(a,b):
    while b:
        while a.bit_length()>=b.bit_length():a^=b<<(a.bit_length()-b.bit_length())
        a,b=b,a
    return a
@lru_cache(None)
def field(d):
    n=4*d;mask=(1<<n)-1
    def mul(a,b):
        v=0
        while b:v^=a<<((b&-b).bit_length()-1);b&=b-1
        while v>>n:
            h,v=v>>n,v&mask
            for i in bits:v^=h<<i
        return v
    def power(a,e):
        v=1
        while e:
            if e&1:v=mul(v,a)
            a=mul(a,a);e>>=1
        return v
    for tail in range(3,1<<min(16,n),2):
        if tail.bit_count() not in (2,4):continue
        bits=[i for i in range(tail.bit_length()) if tail>>i&1]
        mod=(1<<n)|tail;x=2
        for z in range(1,n+1):
            x=mul(x,x)
            if z<n and n%z==0 and bgcd(mod,x^2)!=1:break
        else:
            if x==2:break
    else:raise ValueError(n)
    rng=random.Random(3107+n)
    while True:
        t=power(rng.randint(1,mask),mask//15)
        if power(t,4)^t^1==0:break
    emb=np.zeros(16,dtype=np.uint64);a=1
    for c in E:emb[c]=a;a=mul(a,t)
    assert len(set(map(int,emb)))==16
    return n,tail,emb
def probe(d,g,B):
    n,tail,emb=field(d)
    pat=np.zeros(16,dtype=np.int32);hist=np.zeros(36,dtype=np.int32);hit=np.zeros(8,dtype=np.uint64)
    r=lib.probe(n,tail,ptr(emb),ptr(g),ptr(B),ptr(pat),ptr(hist),ptr(hit))
    if r<0:return None,hist,(n,tail,int(emb[2]),hit.tolist())
    return tuple(sorted(map(int,pat[:r]))),hist,None
@lru_cache(None)
def stable(pat,d):
    f=[1]+[0]*7
    for v in pat:
        a=gcd(v,d);k=v//a
        for _ in range(a):
            for i in range(7,k-1,-1):f[i]+=f[i-k]
    return f[7]
def orbit(p):
    C=set()
    for _ in range(4):
        for k in (1,2,3,4):C.add(tuple(p[k*i%5-1] for i in range(1,5)))
        p=tuple(int(M[v,v]) for v in p)
    return C
def remaining(p):return len(set(p))>=3 and not set(p)<={1,6,7}
sizes={}
for p in product(range(1,16),repeat=4):
    if remaining(p) and p not in sizes:
        o=orbit(p)
        for q in o:sizes[q]=min(o)
classes=list(Counter(sizes.values()).items())
random.Random(7731).shuffle(classes)
classes.sort(key=lambda t:t[1]==16)
print("new classes, raw parameters:",len(classes),len(sizes),flush=True)
start=time.monotonic();stats=Counter();raw=Counter();full=Counter();partial=Counter()
nh=nf=0;degcounts=Counter();tested=0
for par,multiplicity in [((1,6,6,7),0)]+classes:
    if time.monotonic()-start>242:break
    status,dat=host(par)
    if multiplicity:
        tested+=1;stats[status]+=1;raw[status]+=multiplicity
    if dat is None:continue
    j,g,B=dat;pat,h,hit=probe(1,g,B)
    if hit:
        print("HIT: lambda, coordinate j, g, field and divisor, histogram:",par,j,g.tolist(),hit,h.tolist());break
    assert h.sum()==stable(pat,1)
    D=lcm(*pat)
    if D<=16:
        if D>1:_,h,hit=probe(D,g,B)
    else:
        exact={1:h}
        for d in range(2,17):
            if D%d:continue
            old=sum((a for k,a in exact.items() if d%k==0),np.zeros(36,dtype=np.int32))
            if stable(pat,d)==old.sum():
                exact[d]=np.zeros(36,dtype=np.int32);continue
            _,v,hit=probe(d,g,B)
            if hit:h=v;break
            assert v.sum()==stable(pat,d) and np.all(v>=old)
            exact[d]=v-old
        if not hit:h=sum(exact.values())
    if hit:
        print("HIT: lambda, coordinate j, g, field and divisor, histogram:",par,j,g.tolist(),hit,h.tolist());break
    H=Counter({i:int(v) for i,v in enumerate(h) if v})
    if not multiplicity:
        assert H=={35:11440}
        print("independent modular-divisor crosscheck:",par,pat,dict(H),flush=True);continue
    nh+=1;degcounts[D]+=1
    if h.sum()==11440:full.update(H);nf+=1
    else:partial.update(H)
    if (H and min(H)<34) or nh%250==0:
        print("progress:",tested,nh,nf,"latest",par,pat,dict(H),flush=True)
print("new classes processed:",tested,"of",len(classes),"screens:",dict(stats),"raw:",dict(raw),
      "certified hosts:",nh,"full 11440-subset searches:",nf,"full histogram:",dict(sorted(full.items())),
      "additional subsets of field degree <=16 on remaining certified hosts:",dict(sorted(partial.items())),
      "seconds:",round(time.monotonic()-start,1),flush=True)
tmp.cleanup()
```
