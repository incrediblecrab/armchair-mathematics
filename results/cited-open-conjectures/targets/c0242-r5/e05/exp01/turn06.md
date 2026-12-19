```python
from array import array
from collections import Counter
from hashlib import sha256
from pathlib import Path
from shutil import which
from subprocess import run
from tempfile import TemporaryDirectory
from time import monotonic
from sympy import primerange

N, H, LAST = 8201, 4100, 4098
B = [1]
for k in range(H):
    B.append(-B[-1]*(N-k)//(k+1))
C = [b*(N-2*k)**2 for k,b in enumerate(B)]
stages = [(N-p,p) for p in reversed(list(primerange(H+1,N-10)))]
stages.append((LAST,8209))

# Independent full replay. Read both coefficient rows from exact Python integers;
# splitting a join only determines its enumeration order.
src = r'''
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
struct Row {int e,p; vector<int> b,c;};
struct Join {
    const int *b,*c;
    int p,h,w,cut,bits;
    bool direct;
    vector<int> head,link,keys;
    uint64_t count=0;
};
vector<Row> rows;
vector<Join> stages;
vector<int> a(4101);
int t;
int mod(int x,int p){int z=x%p;return z<0?z+p:z;}
int key(int x,int y,int p){return mod(x,p)*p+mod(y,p);}
unsigned slot(int k,const Join &s){
    return s.direct?unsigned(k):(uint32_t(k)*2654435761u)>>(32-s.bits);
}
void build(Join &s,int j,int x,int y,int id){
    if(j==s.w){
        int k=key(x,y,s.p);
        unsigned u=slot(k,s);
        if(!s.direct)s.keys[id]=k;
        s.link[id]=s.head[u];s.head[u]=id;return;
    }
    for(int z=-1;z<=1;++z)build(s,j+1,x+z*s.b[j],y+z*s.c[j],3*id+z+1);
}
void init(Join &s){
    int R=1;
    for(int j=s.cut;j<s.w;++j)R*=3;
    s.direct=s.p*s.p<4*R;
    s.bits=1;
    while((1<<s.bits)<R+R/2)++s.bits;
    s.head.assign(s.direct?s.p*s.p:(1<<s.bits),-1);
    s.link.resize(R);
    if(!s.direct)s.keys.resize(R);
    build(s,s.cut,0,0,0);
}
void visit(int i);
void leftside(int i,int j,int x,int y){
    Join &s=stages[i];
    if(j<s.cut){
        for(int z=-1;z<=1;++z){
            a[j]=z;leftside(i,j+1,x+z*s.b[j],y+z*s.c[j]);
        }
        return;
    }
    int k=key(-x,-y,s.p);
    for(int id=s.head[slot(k,s)];id>=0;id=s.link[id]){
        if(!s.direct && s.keys[id]!=k)continue;
        int code=id;
        for(int l=s.w-1;l>=s.cut;--l){a[l]=code%3-1;code/=3;}
        if((s.count++ & ((1u<<20)-1))==0){
            int u=0,v=0;
            for(int l=0;l<s.w;++l){u+=a[l]*s.b[l];v+=a[l]*s.c[l];}
            if(a[0]!=1 || u%s.p || v%s.p)throw runtime_error("invalid match");
        }
        visit(i+1);
    }
}
void visit(int i){
    if(i==int(stages.size()))throw runtime_error("surviving prefix");
    Join &s=stages[i];
    if(s.head.empty())init(s);
    int x=0,y=0;
    for(int j=0;j<s.h;++j){x+=a[j]*s.b[j];y+=a[j]*s.c[j];}
    leftside(i,s.h,x,y);
}
void test(){
    stages.clear();
    int h=1;
    double estimate=0;
    for(const Row &r:rows){
        if(r.e<t)continue;
        Join s{};
        s.b=r.b.data()+t;s.c=r.c.data()+t;s.p=r.p;s.h=h;s.w=r.e-t+1;
        int d=s.w-h;
        int right=min({t==2563?15:14,d,max(0,int(round((d+estimate)/2)))});
        s.cut=s.w-right;
        estimate=max(0.0,estimate+d-2*log(double(s.p))/log(3.0));
        h=s.w;
        stages.push_back(std::move(s));
        if(stages.size()==6)break;
    }
    a[0]=1;visit(0);
    cout<<t;
    for(const auto &s:stages){cout<<" "<<s.p<<" "<<s.count;if(!s.count)break;}
    cout<<"\n";
}
int main(int argc,char **argv){
    static_assert(sizeof(int)==4);
    ifstream f(argv[1],ios::binary);
    int nrows;
    f.read((char*)&nrows,4);
    for(int i=0;i<nrows;++i){
        Row r;f.read((char*)&r.e,4);f.read((char*)&r.p,4);
        r.b.resize(r.e+1);r.c.resize(r.e+1);
        f.read((char*)r.b.data(),4*r.b.size());
        f.read((char*)r.c.data(),4*r.c.size());
        rows.push_back(std::move(r));
    }
    if(!f)return 2;
    try{while(cin>>t)test();}
    catch(const exception &e){cerr<<"t="<<t<<": "<<e.what()<<"\n";return 3;}
}
'''
hard = [209,210,211,413,414,415,919,920,921,1255,1256,1257,
        1681,1682,1683,2221,2423,2424,2425,2563,2579,2580,2581,2582,2583,
        2821,2822,2823,3055,3341,3342,3343,3875,3876,3877]
start = monotonic()
depth = bytearray(H+1)
with TemporaryDirectory() as tmp:
    exe = str(Path(tmp)/"join")
    inp = str(Path(tmp)/"rows")
    assert array("i").itemsize == 4
    with open(inp,"wb") as f:
        array("i",[len(stages)]).tofile(f)
        for e,p in stages:
            array("i",[e,p]).tofile(f)
            array("i",(b%p for b in B[:e+1])).tofile(f)
            array("i",(c%p for c in C[:e+1])).tofile(f)
    cc = which("g++") or which("clang++") or which("c++")
    run([cc,"-O3","-std=c++17","-x","c++","-","-o",exe],
        input=src,text=True,check=True)
    for ts in ([2563], [t for t in range(11,LAST+1) if t!=2563]):
        q = run([exe,inp],input="\n".join(map(str,ts))+"\n",text=True,
                capture_output=True,timeout=max(1,280-(monotonic()-start)))
        if q.returncode:
            raise RuntimeError((q.returncode,q.stderr,q.stdout[-300:]))
        seen = []
        for line in q.stdout.splitlines():
            t,*data = map(int,line.split())
            ps,counts = data[::2],data[1::2]
            assert counts[-1]==0 and all(counts[:-1])
            assert ps==[p for e,p in stages if e>=t][:len(counts)]
            depth[t]=len(counts)
            seen.append(t)
            if t==2563:
                assert counts==[1,59279204,111755,21,0]
                print("Independent t=2563 trace:",list(zip(ps,counts)),flush=True)
        assert seen==ts
partial = depth.copy()
for t in hard:
    partial[t]=255
assert sha256(partial).hexdigest()=="fb48afe596450166bcb86155805249ce355e5ac8f131f7de5e0e638252a4b163"
assert all(depth[11:LAST+1]) and depth.count(0)==13
print("First-empty depth histogram:",sorted(Counter(depth[11:LAST+1]).items()))
print("Depth >=4:",[(t,d) for t,d in enumerate(depth) if d>=4])
print("Depth-byte SHA256 for t=0..4100:",sha256(depth).hexdigest())
print("Seconds:",round(monotonic()-start,2))
```
