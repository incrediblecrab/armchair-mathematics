```python
from collections import Counter, defaultdict
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
import struct
import subprocess

ranges = {
    1: "61-64,169-170,199,215-224,391-394,419-428,797-799,815-819,925-934,1057-1058",
    0: "61-63,169,215-223,391-393,419-427,797-798,815-819,925-933,1057,1105-1107,1261-1269,1447-1449,1687-1695,1759,1787-1789,2011-2013,2227-2233,2429-2437,2585-2595,2651-2655,2737,2827-2829,2831-2835,2947-2949,3061-3067,3347-3355,3425-3427,3661-3663,3881-3889,4007-4012",
}
cases = []
for mode, text in ranges.items():
    for part in text.split(","):
        a, b = map(int, (part + "-" + part).split("-")[:2])
        cases.extend((mode, t) for t in range(a, b + 1))
assert Counter(m for m,t in cases) == {1:51, 0:154}

src = r'''
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
struct W {int b,h;};
struct Row {int p,r; vector<W> w;};
vector<Row> rows;
int mode, t, cap;
const int maxright=4782969, maxprobe=17000000, maxstates=350000;
int pw[41];
int advance1(int s,int z,int w,int p) {
    s+=z*w;
    if(s<0)s+=p;
    if(s>=p)s-=p;
    if(s>=p)s-=p;
    return s;
}
template<class F> void visit(const Row& u,const Row *v,int j,int end,
                             int b,int h,int e,int f,int code,F& fn){
    if(j==end){fn(b,h,e,f,code);return;}
    W a=u.w[j], c=v?v->w[j]:W{0,0};
    for(int i=0;i<3;i++){
        int z=i+mode-1;
        visit(u,v,j+1,end,advance1(b,z,a.b,u.p),advance1(h,z,a.h,u.p),
              v?advance1(e,z,c.b,v->p):0,v?advance1(f,z,c.h,v->p):0,
              code*3+i,fn);
    }
}
struct Tab {
    vector<int> head,link,key,extra;
    unsigned mask;
    unsigned slot(unsigned k) const {
        unsigned z=k*2654435761u;
        return (z^(z>>16))&mask;
    }
    void build(const Row& u,const Row *v,int a,int end){
        int count=pw[end-a], size=1;
        while(size<count)size*=2;
        mask=size-1;
        head.assign(size,-1);
        link.resize(count); key.resize(count);
        if(v)extra.resize(count);
        auto store=[&](int b,int h,int e,int f,int id){
            int k=b*u.p+h;
            unsigned s=slot(k);
            link[id]=head[s]; head[s]=id; key[id]=k;
            if(v)extra[id]=e*v->p+f;
        };
        visit(u,v,a,end,0,0,0,0,0,store);
    }
};
void unpack(int code,int d,signed char *dst){
    for(int i=d-1;i>=0;i--){dst[i]=code%3+mode-1; code/=3;}
}
W base(const Row& u,const signed char *a,int len){
    long long b=0,h=0;
    for(int j=0;j<len;j++){
        b+=a[j]*u.w[t+j].b; h+=a[j]*u.w[t+j].h;
    }
    // The full local rows sum to zero. For mode 1 the omitted
    // tail has a=0, equivalently x=1 there, not x=0.
    if(mode)for(int j=cap+1;j<=u.r;j++){b+=u.w[j].b;h+=u.w[j].h;}
    return {(int)((b%u.p+u.p)%u.p),(int)((h%u.p+u.p)%u.p)};
}
int negkey(int b,int h,int p){return (b?p-b:0)*p+(h?p-h:0);}
int solve(int &bp,int &width,int &oldcount,int &depth){
    cap=mode?4092:4098;
    vector<signed char> A{1};
    if(mode)A.push_back(2);
    int len=1;
    for(size_t j=0;j<rows.size();j++){
        const Row &u=rows[j];
        if(u.r<t)continue;
        int old=t+len, end=min(cap,u.r)+1, d=end-old;
        if(d<0 || d>40)abort();
        int count=A.size()/len, l=-1;
        long long best=1LL<<60;
        for(int i=0;i<=d;i++){
            long long lc=1LL*count*pw[i], rc=pw[d-i];
            if(lc<=maxprobe && rc<=maxright && max(lc,rc)<best){
                best=max(lc,rc);l=i;
            }
        }
        bp=u.p;width=d;oldcount=count;
        if(l<0)return -1;
        const Row *v=nullptr;
        int end2=end;
        long double expected=(long double)count*pw[l]*pw[d-l]/(u.p*u.p);
        if(expected>3000 && end<=cap && j+1<rows.size()){
            int ne=min(cap,rows[j+1].r)+1;
            if(ne-end<=13){v=&rows[j+1];end2=ne;}
        }
        Tab R,S;
        R.build(u,v,old+l,end);
        if(v)S.build(*v,nullptr,end,end2);
        int newlen=end2-t;
        vector<signed char> out;
        bool firsthit=false;
        try{
            for(int i=0;i<count;i++){
                const signed char *a=A.data()+i*len;
                W b=base(u,a,len), e=v?base(*v,a,len):W{0,0};
                auto probe=[&](int b0,int h0,int e0,int f0,int left){
                    int k=negkey(b0,h0,u.p);
                    for(int id=R.head[R.slot(k)];id>=0;id=R.link[id]){
                        if(R.key[id]!=k)continue;
                        firsthit=true;
                        auto save=[&](int tail){
                            size_t pos=out.size();
                            if(pos>=(size_t)maxstates*newlen)throw 1;
                            out.resize(pos+newlen);
                            signed char *dst=out.data()+pos;
                            copy(a,a+len,dst);
                            unpack(left,l,dst+len);
                            unpack(id,d-l,dst+len+l);
                            if(v)unpack(tail,end2-end,dst+end-t);
                        };
                        if(!v){save(0);continue;}
                        int z=R.extra[id],p=v->p;
                        int k2=negkey(advance1(e0,1,z/p,p),
                                      advance1(f0,1,z%p,p),p);
                        for(int q=S.head[S.slot(k2)];q>=0;q=S.link[q])
                            if(S.key[q]==k2)save(q);
                    }
                };
                visit(u,v,old,old+l,b.b,b.h,e.b,e.h,0,probe);
            }
        }catch(int){return -2;}
        ++depth;
        if(out.empty()){
            if(v && firsthit){++depth;return v->p;}
            return u.p;
        }
        if(v){++depth;++j;}
        A.swap(out);len=newlen;
        if(end2==cap+1)break;
    }
    oldcount=A.size()/len;
    return -3; // Full or near-full vectors require an integer test.
}
int main(){
    pw[0]=1;
    for(int i=1;i<=40;i++)pw[i]=(int)min(1000000000LL,3LL*pw[i-1]);
    for(int p=8191;p>4103;p--){
        bool pr=true;for(int f=2;f*f<=p;f++)if(p%f==0){pr=false;break;}
        if(!pr)continue;
        int r=8207-p;
        Row u{p,r,vector<W>(r+1)};
        vector<int> inv(r+1);
        inv[1]=1;
        for(int k=2;k<=r;k++)inv[k]=p-(p/k)*inv[p%k]%p;
        int b=1,s=0,z=0;
        for(int k=0;k<=r;k++){
            if(k)b=(p-(long long)b*(r+1-k)%p*inv[k]%p)%p;
            int h=(long long)b*k%p*(r-k)%p*inv[r]%p*inv[r-1]%p;
            u.w[k]={b,h};s+=b;z+=h;
        }
        if(s%p || z%p)abort();
        rows.push_back(std::move(u));
    }
    auto start=chrono::steady_clock::now();
    while(scanf("%d%d",&mode,&t)==2){
        int bp=0,width=0,oldcount=0,depth=0,ret=-4;
        if(chrono::duration<double>(chrono::steady_clock::now()-start).count()<235)
            ret=solve(bp,width,oldcount,depth);
        printf("%d %d %d %d %d %d %d\n",mode,t,ret,bp,width,oldcount,depth);
        fflush(stdout);
    }
}
'''
compiler = shutil.which("g++") or shutil.which("clang++")
assert compiler, "no native compiler"
with TemporaryDirectory() as tmp:
    exe = str(Path(tmp) / "join")
    subprocess.run([compiler, "-O3", "-std=c++17", "-x", "c++", "-", "-o", exe],
                   input=src, text=True, check=True)
    # Controls previously excluded at their very first useful prime.
    inputs = [(0,28),(1,56)] + cases
    r = subprocess.run([exe], input="".join(f"{m} {t}\n" for m,t in inputs),
                       text=True, capture_output=True, timeout=270, check=True)
records = [tuple(map(int,s.split())) for s in r.stdout.splitlines()]
assert [x[:2] for x in records] == inputs
print("controls", records[:2])
assert records[0][2] == 8179 and records[1][2] == 8151-4 or records[0][2] == 8179
for mode in (1,0):
    rec = [x for x in records[2:] if x[0]==mode]
    print("mode",mode,"cases",len(rec),"excluded by join number",
          sorted(Counter(depth for _,_,ret,_,_,_,depth in rec if ret>0).items()))
    print("digest (t, result) little-endian uint16,int16",
          sha256(b"".join(struct.pack("<Hh",t,ret) for _,t,ret,*_ in rec)).hexdigest())
    pending = defaultdict(list)
    for _,t,ret,p,d,num,depth in rec:
        if ret<0:
            pending[ret,p].append((t,d,num))
    print("unresolved",sum(map(len,pending.values())),
          "grouped by (reason, prime), entries (t, new digits, prior states):",
          dict(pending),flush=True)
```
