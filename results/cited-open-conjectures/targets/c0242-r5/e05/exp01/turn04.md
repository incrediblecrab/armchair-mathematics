```python
from collections import Counter
from hashlib import sha256
from pathlib import Path
from shutil import which
from subprocess import run, TimeoutExpired
from tempfile import TemporaryDirectory
from time import monotonic

# Replay directly from n. No previously enumerated prefixes are inputs.
src = r'''
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;

constexpr int n=8201, last=4098;
struct Row { int p,e; vector<int> b,c; };
struct Join {
    const int *b,*c;
    int p,h,w,cut,bits;
    vector<int> head,key,link;
    uint64_t hits=0;
};
vector<Row> rows;
vector<Join> joins;
vector<int8_t> a(last+1);
int first;
int mod(int x,int p){int r=x%p;return r<0?r+p:r;}
bool prime(int p){
    for(int k=2;k*k<=p;++k) if(p%k==0)return false;
    return p>=2;
}
void addrow(int p,int e){
    int r=n%p;
    Row row{p,e,vector<int>(e+1),vector<int>(e+1)};
    vector<int> inv(e+1);
    inv[1]=row.b[0]=1;
    for(int k=2;k<=e;++k)inv[k]=p-(p/k)*inv[p%k]%p;
    for(int k=0;k<=e;++k){
        int x=(n-2*k)%p;
        row.c[k]=int(int64_t(row.b[k])*x*x%p);
        if(k<e)row.b[k]=int((p-int64_t(row.b[k])*(r-k)%p)*inv[k+1]%p);
    }
    rows.push_back(std::move(row));
}
uint32_t bucket(int k,int bits){return (uint32_t(k)*2654435761u)>>(32-bits);}
void build(Join &s,int j,int x,int y,int id){
    if(j==s.w){
        int key=mod(x,s.p)*s.p+mod(y,s.p);
        unsigned u=bucket(key,s.bits);
        s.key[id]=key;s.link[id]=s.head[u];s.head[u]=id;
        return;
    }
    for(int v=-1;v<=1;++v) build(s,j+1,x+v*s.b[j],y+v*s.c[j],3*id+v+1);
}
void advance(int i);
void probe(int i,int j,int x,int y){
    Join &s=joins[i];
    if(j<s.cut){
        for(int v=-1;v<=1;++v){
            a[j]=v;
            probe(i,j+1,x+v*s.b[j],y+v*s.c[j]);
        }
        return;
    }
    int key=mod(-x,s.p)*s.p+mod(-y,s.p);
    for(int id=s.head[bucket(key,s.bits)];id>=0;id=s.link[id]){
        if(s.key[id]!=key)continue;
        int code=id;
        for(int l=s.w-1;l>=s.cut;--l){a[l]=code%3-1;code/=3;}
        if((s.hits++ & ((1u<<20)-1))==0){
            int u=0,v=0;
            for(int l=0;l<s.w;++l){u+=a[l]*s.b[l];v+=a[l]*s.c[l];}
            if(a[0]!=1 || u%s.p || v%s.p)throw runtime_error("invalid decoded match");
        }
        advance(i+1);
    }
}
void advance(int i){
    if(i==int(joins.size()))throw runtime_error("nonempty final join");
    Join &s=joins[i];
    if(s.head.empty()){
        int R=1;
        for(int j=s.cut;j<s.w;++j)R*=3;
        s.bits=1;
        while((1<<s.bits)<R+R/2)++s.bits;
        s.head.assign(1<<s.bits,-1);s.key.resize(R);s.link.resize(R);
        build(s,s.cut,0,0,0);
    }
    int x=0,y=0;
    for(int j=0;j<s.h;++j){x+=a[j]*s.b[j];y+=a[j]*s.c[j];}
    probe(i,s.h,x,y);
}
void solve(int t){
    joins.clear();
    int h=1;
    double logm=0;
    for(auto &row:rows){
        if(row.e<t)continue;
        Join s{};
        s.b=row.b.data()+t;s.c=row.c.data()+t;s.p=row.p;s.h=h;s.w=row.e-t+1;
        int d=s.w-h;
        int right=min({14,d,max(0,int(round((d+logm)/2)))});
        s.cut=s.w-right;
        // This estimate only selects a split. Neither side discards assignments.
        logm=max(0.0,logm+d-2*log(double(s.p))/log(3.0));
        h=s.w;
        joins.push_back(std::move(s));
        if(joins.size()==6)break;
    }
    a[0]=1;
    advance(0);
    cout<<t;
    for(auto &s:joins){cout<<" "<<s.p<<" "<<s.hits;if(!s.hits)break;}
    cout<<"\n";
}
int main(){
    for(int p=n-11;p>4100;--p)if(prime(p))addrow(p,n-p);
    addrow(8209,last);
    int t;while(cin>>t)solve(t);
}
'''

hard = [
    209,210,211,413,414,415,919,920,921,1255,1256,1257,
    1681,1682,1683,2221,2423,2424,2425,2563,2579,2580,2581,2582,2583,
    2821,2822,2823,3055,3341,3342,3343,3875,3876,3877
]
depth = bytearray(4101)
start = monotonic()
with TemporaryDirectory() as tmp:
    exe = str(Path(tmp)/"verify")
    cc = which("g++") or which("clang++") or which("c++")
    run([cc,"-O3","-std=c++17","-x","c++","-","-o",exe],
        input=src,text=True,check=True)
    def batch(ts,limit):
        result=run([exe],input="\n".join(map(str,ts))+"\n",text=True,
                   capture_output=True,timeout=limit,check=True)
        seen=[]
        for line in result.stdout.splitlines():
            t,*data=map(int,line.split())
            ps,counts=data[::2],data[1::2]
            assert len(ps)==len(counts) and counts[-1]==0 and all(counts[:-1])
            seen.append(t)
            depth[t]=len(ps)
            if t==2563:
                print("Last outstanding branch:",t,list(zip(ps,counts)),flush=True)
        assert seen==ts

    batch([2563],190)
    print("Seconds for last branch:",round(monotonic()-start,2),flush=True)
    batch([t for t in range(11,4099) if t!=2563],max(1,280-(monotonic()-start)))
    partial=depth.copy()
    for t in hard:
        partial[t]=255
    assert sha256(partial).hexdigest()=="fb48afe596450166bcb86155805249ce355e5ac8f131f7de5e0e638252a4b163"
    assert all(depth[11:4099]) and sum(depth[:11])+sum(depth[4099:])==0
    print("First-empty depth histogram:",sorted(Counter(depth[11:4099]).items()))
    print("Depth >=4 indices:",[(t,d) for t,d in enumerate(depth) if d>=4])
    print("SHA256, one byte per index 0..4100:",sha256(depth).hexdigest())
    print("Total seconds:",round(monotonic()-start,2))
```
