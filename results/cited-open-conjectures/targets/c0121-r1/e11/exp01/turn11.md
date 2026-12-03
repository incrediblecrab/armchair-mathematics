```python
from functools import cache, lru_cache
from collections import defaultdict
from itertools import product
from math import comb, gcd
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import ctypes as C
import subprocess
import numpy as np

# Keep the same monomials and recorded seed. The alternating vertex grading
# makes seven directions singleton: only 27, 47, (8,13), and z have degree 0.
# Reuse the z split, but now fix the ACTUAL z exponent and vary 27, 47, or
# (8,13). A normalization on the opposite half is common to the entire line.
L0=((0,2),(2,4),(2,7),(4,6),(4,7))
R0=((0,6),(1,6),(2,4),(2,6),(4,6))
DIR=((2,4),(1,))
W=128; Z=1<<W; MASK=Z-1; U={0:1}
def dec(k):
    t=[]
    for _ in range(5):
        d=(k+64)%128-64;t.append(d);k=(k-d)//128
    assert not k
    return tuple(t)
def mul(f,g):
    h=defaultdict(int)
    for k,x in f.items():
        for l,y in g.items():h[k+l]+=x*y
    return dict(h)
@lru_cache(maxsize=131072)
def digits(x):
    v=[]
    while x:v.append(x&MASK);x>>=W
    return tuple(v)
def ev(f):return sum(sum(digits(x)) for x in f.values())
def low(x):return ((x&-x).bit_length()-1)//W
class Half:
    def __init__(self,T,right):
        D={e:1<<(7*i) for i,e in enumerate(T)}
        @cache
        def arc(i,j):
            if (i,j)==(0,7):return {0:Z}
            if j==i+1:return U
            if (i,j) in D:return {D[i,j]:1}
            c,d=next((c,d) for c,d in T if i<c<j<d or c<i<d<j)
            w,x,y,z=sorted((c,d,i,j));f=mul(arc(w,x),arc(y,z))
            for k,v in mul(arc(w,z),arc(x,y)).items():f[k]=f.get(k,0)+v
            return {k-D[c,d]:v for k,v in f.items()}
        A=[arc(0,i) for i in (1,3,5)];B=[arc(i,7) for i in (1,3,5)]
        self.f=B+A if right else A+B
        self.local=mul(arc(3,5),arc(5,7)) if right else U
        self.e=list(map(ev,self.f))
        assert 12*max(abs(v) for f in self.f for k in f for v in dec(k))+max(abs(v) for k in self.local for v in dec(k))<64
        @lru_cache(maxsize=128)
        def poly(p):
            if not any(p):return self.local
            i=max((j for j in range(6) if p[j]),key=lambda j:(len(self.f[j]),p[j]))
            t=list(p);t[i]-=1
            return mul(poly(tuple(t)),self.f[i])
        self.poly=poly
    def get(self,d,s):return self.poly(s+tuple(x-y for x,y in zip(d,s)))
L,R=Half(L0,False),Half(R0,True)

def states(H,d,ss):
    rows={}
    for i,s in enumerate(ss):
        for k,x in H.get(d,s).items():rows.setdefault(k,[]).append((i,x))
    return rows
def dense(row,t):
    v=[0]*t
    for j,x in row:v[j]=x
    return tuple(v)
def transport(rows,t,adj):
    out={}
    for k,row in rows.items():
        v=[0]*t
        for i,x in row:
            for j,m in adj[i]:v[j]+=m*x
        out[k]=tuple(v)
    return out
@lru_cache(maxsize=65536)
def content(x):return gcd(*digits(x))
def profiles(rows,t):
    cl={}
    for k,it in rows.items():
        h=W*min(low(x) for _,x in it);g=0
        for _,x in it:
            g=gcd(g,content(x))
            if g==1:break
        v=dense(((j,(x>>h)//g) for j,x in it),t)
        if v in cl:cl[v][0]+=1
        else:cl[v]=[1,k]
    return cl
def arrays(vs,t):
    p=max((x.bit_length()+W-1)//W for v in vs for x in v)
    a=np.zeros((len(vs),t,p),np.uint64); masks=[];mass=0
    for i,v in enumerate(vs):
        m=z=0
        for j,x in enumerate(v):
            if x:
                m|=1<<j;ds=digits(x);z+=sum(ds);a[i,j,:len(ds)]=ds
        masks.append(m);mass=max(mass,z)
    return a,np.array(masks,np.uint64),mass

src=r'''
#include <cstdint>
#include <vector>
#include <algorithm>
#include <cassert>
using u=uint64_t;using w=__uint128_t;
static bool lessrat(w a,w b,w c,w d){
    if(((a|b|c|d)>>64)==0)return a*d<c*b;
    bool rev=false;
    for(;;){
        w p=a/b,q=c/d;if(p!=q)return rev?p>q:p<q;
        a%=b;c%=d;if(!a||!c)return rev?(!c&&a):(!a&&c);
        std::swap(a,b);std::swap(c,d);rev=!rev;
    }
}
// Line data consist of row IDs, increasing coordinate values, and line
// offsets. A gap is tested even if BOTH immediate neighbors of a zero vanish.
extern "C" void scan(int n,int m,int t,int p,int q,int lines,int bits,
const u* L,const u* R,const u* lm,const u* rm,const u* cnt,
const int* ids,const int* coord,const int* off,const int* direction,u*out){
    int width=p+q-1;assert(width<32);
    std::vector<u> tab((size_t)n*width);
    std::vector<uint32_t> supp(n);
    bool packed=bits*width<=128;
    std::vector<w>X,Y;
    if(packed){
        auto fill=[&](std::vector<w>&v,const u*a,int count,int deg){
            v.resize((size_t)count*t);
            for(size_t h=0;h<v.size();h++)
                for(int j=deg-1;j>=0;j--)v[h]=(v[h]<<bits)+a[h*deg+j];
        };
        fill(X,L,n,p);fill(Y,R,m,q);
    }
    w bn=0,bd=0;
    for(int r=0;r<m;r++){
        for(int i=0;i<n;i++){
            u mask=lm[i]&rm[r];uint32_t flag=0;auto v=&tab[(size_t)i*width];
            if(packed){
                w x=0;
                while(mask){int k=__builtin_ctzll(mask);mask&=mask-1;x+=X[(size_t)i*t+k]*Y[(size_t)r*t+k];}
                int j=0;while(x){v[j]=u(x&(((w)1<<bits)-1));if(v[j])flag|=1u<<j;x>>=bits;++j;}
            }else if(mask){
                std::fill_n(v,width,0);
                while(mask){
                    int k=__builtin_ctzll(mask);mask&=mask-1;
                    auto f=L+((size_t)i*t+k)*p,g=R+((size_t)r*t+k)*q;
                    for(int a=0;a<p;a++)if(f[a])for(int b=0;b<q;b++)v[a+b]+=f[a]*g[b];
                }
                for(int j=0;j<width;j++)if(v[j])flag|=1u<<j;
            }
            supp[i]=flag;
        }
        for(int line=0;line<lines;line++){
            int d=direction[line];
            int last[32],previous[32];uint32_t seen=0,two=0;
            for(int pos=off[line];pos<off[line+1];pos++){
                int i=ids[pos];uint32_t b=supp[i];seen|=0;
                while(b){
                    int j=__builtin_ctz(b);uint32_t bit=1u<<j;b&=b-1;
                    if(!(seen&bit)){seen|=bit;out[2*d]+=cnt[r];}
                    else{
                        if(coord[last[j]]+1!=coord[pos]){
                            out[6]=2;out[7]=r;out[8]=line;out[9]=pos;out[10]=j;return;
                        }
                        if(two&bit){
                            u left=tab[(size_t)ids[previous[j]]*width+j];
                            u mid=tab[(size_t)ids[last[j]]*width+j],right=tab[(size_t)i*width+j];
                            w num=(w)mid*mid,den=(w)left*right;
                            out[2*d+1]+=cnt[r];
                            if(num<den||!bd||lessrat(num,den,bn,bd)){
                                out[6]=num<den?3:1;out[7]=r;out[8]=line;out[9]=last[j];out[10]=j;
                                if(num<den)return;bn=num;bd=den;
                            }
                        }
                        two|=bit;previous[j]=last[j];
                    }
                    last[j]=pos;
                }
            }
        }
    }
}
'''
tmp=TemporaryDirectory();so=Path(tmp.name)/"other.so"
subprocess.run(["g++","-x","c++","-shared","-fPIC","-O3","-o",str(so),"-"],input=src,text=True,check=True)
native=C.CDLL(str(so)).scan
native.argtypes=[C.c_int]*7+[C.c_void_p]*10;native.restype=None
def axisbatch(free,opposite,t,dirs):
    keys=list(free);vs=list(free.values());cl=profiles(opposite,t);cs=list(cl)
    a,am,ma=arrays(vs,t);b,bm,mb=arrays(cs,t)
    count=np.array([cl[x][0] for x in cs],np.uint64)
    ads=[];coords=[];off=[0];ds=[]
    for j in dirs:
        lines=defaultdict(list)
        for i,k in enumerate(keys):
            h=dec(k)[j];lines[k-h*(1<<(j*7))].append((h,i))
        for line in lines.values():
            for h,i in sorted(line):ads.append(i);coords.append(h)
            off.append(len(ads));ds.append((2,4,1).index(j))
    ids,coord,offset,direc=(np.array(x,np.int32) for x in (ads,coords,off,ds))
    o=np.zeros(11,np.uint64);bits=(ma*mb).bit_length()
    assert bits<=64 and t<=64 and a.shape[2]+b.shape[2]-1<32
    assert len(ads)*len(cs)*max(count.tolist())*32 < 2**64
    native(len(vs),len(cs),t,a.shape[2],b.shape[2],len(ds),bits,
           *(x.ctypes.data for x in (a,b,am,bm,count,ids,coord,offset,direc,o)))
    wit=None
    if o[6]:
        flag,r,line,pos,h=map(int,o[6:])
        u=cs[r];k0=keys[ads[pos]];l=cl[u][1];j=(2,4,1)[ds[line]]
        raw=dense(opposite[l],t)
        normshift=min(low(x) for x in raw if x)
        actualh=h+normshift
        coeff={}
        for pos1 in range(off[line],off[line+1]):
            k=keys[ads[pos1]]
            x=sum(f*g for f,g in zip(free[k],raw))
            y=(x>>(actualh*W))&MASK
            if y:coeff[coords[pos1]]=y
        lo,hi=min(coeff),max(coeff);v=tuple(coeff.get(k,0) for k in range(lo,hi+1))
        if flag!=1:raise ArithmeticError(("full row failure",j,dec(k0),dec(l),actualh,lo,v))
        i=coords[pos]-lo
        wit=(Fraction(v[i]**2,v[i-1]*v[i+1]),j,dec(k0),dec(l),actualh,lo,v,i)
    return list(map(int,o[:6])),wit

def run(c):
    ip,iq,a,b=c
    E=((0,0,1),(1,1,1),(2,2,2))+tuple((i,j,w) for i,j,w in ((ip,1-ip,a),(1+iq,2-iq,b)) if w)
    dl=tuple(sum(w for l,r,w in E if l==i) for i in range(3));dr=tuple(sum(w for l,r,w in E if r==i) for i in range(3))
    mass=ev(R.local)
    for i,j,w in E:mass*=(L.e[i]*R.e[j]+L.e[i+3]*R.e[j+3])**w
    assert mass<Z
    A=defaultdict(list)
    for xs in product(*(range(w+1) for i,j,w in E)):
        s=[0]*3;t=[0]*3;m=1
        for (i,j,w),x in zip(E,xs):s[i]+=x;t[j]+=x;m*=comb(w,x)
        A[sum(s)].append((tuple(s),tuple(t),m))
    total=[0]*6;best=None;seen=[[set() for _ in dirs] for dirs in DIR]
    for S,ar in sorted(A.items()):
        ss=sorted({s for s,t,m in ar});ts=sorted({t for s,t,m in ar})
        si={s:i for i,s in enumerate(ss)};tj={t:j for j,t in enumerate(ts)}
        fl=states(L,dl,ss);gr=states(R,dr,ts)
        for side,fr,op,t,adj0 in ((0,fl,gr,len(ts),[(si[s],tj[t0],m) for s,t0,m in ar]),
                                   (1,gr,fl,len(ss),[(tj[t0],si[s],m) for s,t0,m in ar])):
            # Verify S is fixed even after removing the free coordinate.
            for sets,j in zip(seen[side],DIR[side]):
                unit=1<<(7*j)
                fixed={k-dec(k)[j]*unit for k in fr}
                assert sets.isdisjoint(fixed);sets.update(fixed)
            adj=defaultdict(list)
            for i,j,m in adj0:adj[i].append((j,m))
            ct,w=axisbatch(transport(fr,t,adj),op,t,DIR[side])
            total=[a0+b0 for a0,b0 in zip(total,ct)]
            if w and (best is None or w[0]<best[0]):
                rat,j,k,l,h,lo,v,i=w
                best=(rat,side,j,k,l,h-4-a-b,lo,v,i)
    return total,best

cases=[(i,j,a,b) for a,b in product(range(5),repeat=2) for i in range(2 if a else 1) for j in range(2 if b else 1)]
cases.sort(key=lambda c:(sum(c[2:]),c))
start=monotonic();total=[0]*6;done=0;best=None
for c in cases:
    t=monotonic();ct,w=run(c)
    total=[v+x for v,x in zip(total,ct)];done+=1
    if w and (best is None or w[0]<best[0]):
        best=(w[0],c,w[1:]);print("New smallest other-axis ratio:",best,flush=True)
    print(c,"27 / 47 / (8,13) nonempty rows and interior triples",ct,"min",str(w[0]) if w else "-",round(monotonic()-t,2),flush=True)
    if monotonic()-start>240:break
print("TOTAL",done,total,"minimum",best,flush=True)
tmp.cleanup()
```
