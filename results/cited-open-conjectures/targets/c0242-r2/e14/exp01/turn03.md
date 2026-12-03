```python
from pathlib import Path
from tempfile import mkdtemp
from time import monotonic
import ctypes as C
import subprocess
import numpy as np
from sympy import primerange

work = Path(mkdtemp(prefix="sieve8199-"))
src = work / "sieve.cpp"
lib = work / "sieve.so"
src.write_text(r'''
#include <algorithm>
#include <cstdint>
#include <vector>
#include <cmath>
using namespace std;
struct P {int x,y;};
inline int red(int a,int p){return a>=p?a-p:a;}
inline P add(P a,P b,int p){return {red(a.x+b.x,p),red(a.y+b.y,p)};}
inline P neg(P a,int p){return {a.x?p-a.x:0,a.y?p-a.y:0};}
int pow3(int n){int a=1;while(n--)a*=3;return a;}
vector<P> sums(const vector<P>& w,int a,int b,int p){
    vector<P> v(1,{0,0});
    for(int k=a;k<b;k++){
        int m=v.size();v.resize(3*m);
        for(int i=0;i<m;i++){
            P t=v[i];v[i]=add(t,neg(w[k],p),p);
            v[m+i]=t;v[2*m+i]=add(t,w[k],p);
        }
    }
    return v;
}
struct Part {
    vector<P> lo,hi;
    Part(const vector<P>& w,int a,int b,int p){
        int m=b-a<=8?b:a+(b-a)/2;
        lo=sums(w,a,m,p);hi=sums(w,m,b,p);
    }
    inline P at(int code,int p)const{
        if(hi.size()==1)return lo[code];
        int n=(int)lo.size();return add(lo[code%n],hi[code/n],p);
    }
};
uint32_t mix(uint32_t x){return (x^(x>>13))*2654435761u;}
struct Table{
    vector<int> head,link,keys;
    bool dense=false;unsigned mask=0;
    void init(const Part& b,int p){
        int m=b.lo.size()*b.hi.size();dense=(int64_t)p*p<3LL*m;
        unsigned s=1;
        if(!dense)while(s<(unsigned)m)s*=2;
        mask=s-1;head.assign(dense?p*p:s,-1);link.resize(m);
        if(!dense)keys.resize(m);
        int i=0;
        for(P h:b.hi)for(P l:b.lo){
            P t=neg(add(h,l,p),p);int key=t.x*p+t.y;
            unsigned slot=dense?(unsigned)key:(mix(key)&mask);
            link[i]=head[slot];head[slot]=i;
            if(!dense)keys[i]=key;
            i++;
        }
    }
};
struct Stage{
    int p,r,g,h;
    vector<P> w;
    vector<Part> parts;
    Table tab;
    P fixed;
};
struct Full{};
struct Engine{
    int n,old,cap,outn=0;
    vector<Stage> s;
    vector<int> code;
    const int8_t* parent;
    int8_t* out;
    uint64_t* counts;
    Engine(int n_,int o,int nr,const int* cuts,const int* hs,int c,int8_t* dest,uint64_t* ns)
      :n(n_),old(o),cap(c),s(nr),code(2*nr),out(dest),counts(ns){
        for(int i=0;i<nr;i++){
            Stage& t=s[i]; t.r=cuts[i];t.p=n-t.r;t.g=t.r-(i?s[i-1].r:old);t.h=hs[i];
            int p=t.p,r=t.r;vector<int> inv(r+2,1);t.w.resize(r+1);
            for(int j=2;j<=r;j++)inv[j]=p-(p/j)*inv[p%j]%p;
            int a=1;
            for(int k=0;k<=r;k++){
                int x=(r-2*k)%p;
                t.w[k]={a,int((int64_t)a*x*x%p)};
                if(k<r)a=(p-a)*(r-k)%p*inv[k+1]%p;
            }
            int start=old+1;
            for(int j=0;j<=i;j++){
                int end=s[j].r+1,mid=end-s[j].h;
                t.parts.emplace_back(t.w,start,mid,p);
                t.parts.emplace_back(t.w,mid,end,p);start=end;
            }
            t.tab.init(t.parts.back(),p);
        }
    }
    static int sign(int code,int len){
        while(len--){int d=code%3-1;if(d)return d;code/=3;}return 0;
    }
    void emit(){
        if(outn==cap)throw Full{};
        int8_t* d=out+(size_t)outn*(s.back().r+1);
        copy(parent,parent+old+1,d);int k=old+1;
        for(int j=0;j<(int)s.size();j++)for(int q=0;q<2;q++){
            int id=code[2*j+q],len=q?s[j].h:s[j].g-s[j].h;
            while(len--){d[k++]=id%3-1;id/=3;}
        }
        outn++;
    }
    void visit(int i,bool nz){
        Stage& t=s[i];int p=t.p;
        P v=t.fixed;
        for(int j=0;j<2*i;j++)v=add(v,t.parts[j].at(code[j],p),p);
        const Part& left=t.parts[2*i]; const Table& tb=t.tab;
        int li=0;
        for(P high:left.hi){
            P vh=add(v,high,p);
            for(P low:left.lo){
                P u=add(vh,low,p);int key=u.x*p+u.y;
                int a=li++,b=tb.head[tb.dense?(unsigned)key:mix(key)&tb.mask];
                if(b<0)continue;
                int sg=nz?1:sign(a,t.g-t.h);
                if(sg<0)continue;
                code[2*i]=a;
                for(;b>=0;b=tb.link[b]){
                    if(!tb.dense && tb.keys[b]!=key)continue;
                    int z=sg?sg:sign(b,t.h);
                    if(z<0)continue;
                    code[2*i+1]=b;counts[i]++;
                    if(i+1==(int)s.size())emit();else visit(i+1,z!=0);
                }
            }
        }
    }
    void run(const int8_t* in,int N){
        for(int j=0;j<N;j++){
            parent=in+(size_t)j*(old+1);
            for(auto& t:s){
                int64_t x=0,y=0;
                for(int k=0;k<=old;k++){x+=parent[k]*t.w[k].x;y+=parent[k]*t.w[k].y;}
                t.fixed={int((x%t.p+t.p)%t.p),int((y%t.p+t.p)%t.p)};
            }
            visit(0,any_of(parent,parent+old+1,[](int d){return d!=0;}));
        }
    }
};
extern "C" int batch(int n,int old,int nr,const int* cuts,const int* hs,
    const int8_t* in,int N,int cap,int8_t* out,uint64_t* counts){
    Engine e(n,old,nr,cuts,hs,cap,out,counts);
    try{e.run(in,N);}catch(const Full&){return -1;}
    return e.outn;
}
''')
subprocess.run(["c++","-O3","-std=c++17","-shared","-fPIC",str(src),"-o",str(lib)],check=True)
batch = C.CDLL(str(lib)).batch
batch.argtypes = [C.c_int]*3+[C.c_void_p]*3+[C.c_int]*2+[C.c_void_p]*2
batch.restype = C.c_int
print("solver directory",work,flush=True)

n=8199
cuts=[n-int(p) for p in reversed(list(primerange(n//2+1,n+1)))]
# Replay 52..206 as a cross-check against the independent NumPy implementation.
old=52
front=np.repeat(np.array([[0],[1]],dtype=np.int8),old+1,axis=1)
start=monotonic()
peaks=[]
checkpoint=work/"checkpoint.npz"
while old<cuts[-1]:
    if monotonic()-start>235:
        break
    i=cuts.index(old)+1
    end=i
    N=len(front)
    while True:
        hs=[]
        est=float(N)
        prev=old
        for r in cuts[i:end+1]:
            g=r-prev
            h=min(range(min(16,g)+1),key=lambda h: 3**h+est*3**(g-h))
            hs.append(h)
            est=max(2.,est*3**g/(n-r)**2)
            prev=r
        if est>12 and end+1<len(cuts):
            end+=1
            continue
        rs=np.asarray(cuts[i:end+1],np.int32)
        hh=np.asarray(hs,np.int32)
        cnt=np.zeros(len(rs),np.uint64)
        out=np.empty((4096,int(rs[-1])+1),np.int8)
        got=batch(n,old,len(rs),rs.ctypes.data,hh.ctypes.data,front.ctypes.data,
                  N,len(out),out.ctypes.data,cnt.ctypes.data)
        if got>=0:
            break
        assert end+1<len(cuts)
        end+=1
    assert got>=2
    front=out[:got].copy()
    assert np.any(np.all(front==0,axis=1)) and np.any(np.all(front==1,axis=1))
    for r,c in zip(rs,cnt):
        r,c=int(r),int(c)
        if r in (76,82,182,188,206):
            assert c=={76:6421,82:2,182:711,188:2,206:2}[r]
        if c>=100_000 or 2576<=r<=2642 or r>=4072:
            print("cut",r,"survivors",c,flush=True)
        peaks.append((c,r))
    old=int(rs[-1])
    if max(cnt)>=100_000 or old==cuts[-1] or monotonic()-start>220:
        np.savez_compressed(checkpoint,front=front,peaks=np.asarray(peaks,dtype=np.int64))
        print("checkpoint",old,"parents",got,"elapsed",round(monotonic()-start,1),flush=True)

np.savez_compressed(checkpoint,front=front,peaks=np.asarray(peaks,dtype=np.int64))
print("last cut",old,"parents",len(front),"top 6 cut counts",sorted(peaks,reverse=True)[:6],flush=True)
if len(front)<=40:
    for d in front:
        print("prefix initial",int(d[0]),"changes",[(i,int(d[i])) for i in np.flatnonzero(d[1:]!=d[:-1])+1])
if old==cuts[-1]:
    from itertools import product
    from collections import Counter
    m=n//2
    w=[1]
    for k in range(m):
        w.append((-w[-1]*(n-k))//(k+1))
    v=[x*(n-2*k)**2 for k,x in enumerate(w)]
    def parts(a,b):
        return [(sum(j*x for j,x in zip(t,w[a:b])),
                 sum(j*x for j,x in zip(t,v[a:b])),t)
                for t in product((-1,0,1),repeat=b-a)]
    l=parts(old+1,old+6)
    rr=parts(old+6,m+1)
    results=Counter()
    for di,d in enumerate(front):
        u=sum(int(x)*y for x,y in zip(d,w))
        z=sum(int(x)*y for x,y in zip(d,v))
        nz=bool(np.any(d))
        for a,b,tl in l:
            for c,e,tr in rr:
                if not nz and next((x for x in tl+tr if x),0)<0:
                    continue
                E0,E2=u+a+c,z+b+e
                results[E0==0,E2==0]+=1
                if E0==E2==0:
                    print("joint-zero prefix index",di,"tail",tl+tr,"nonzero d",nz or any(tl+tr),flush=True)
    print("all exact final moment outcomes",sorted(results.items()),flush=True)
```
