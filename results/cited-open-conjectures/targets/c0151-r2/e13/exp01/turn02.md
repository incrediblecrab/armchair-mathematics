```python
import os
import shutil
import subprocess
import tempfile
from pathlib import Path
from hashlib import sha256
from itertools import combinations

work = Path(tempfile.mkdtemp(prefix="ew12-replacement-"))
print("artifact directory:", work, flush=True)

# Generate saturated parents exhaustively, then actual one-edge deletions.
# If G is saturated and v has minimum degree, saturating G-v can add
# edges only inside N(v): every other nonedge retains its K5 blocker.
# Thus from a smaller saturated parent H it suffices to select U=N(v)
# and delete edges inside H[U] until U is K4-free. Every deleted edge
# must be essential, since restoring it cannot make a K5 inside H.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <unordered_map>
#include <vector>
using namespace std;
using G=array<int,12>;
using W=uint64_t;
int pc(int s){return __builtin_popcount((unsigned)s);}
int first(int s){return __builtin_ctz((unsigned)s);}
int bit(int i){return 1<<i;}
bool edge(const G&g,int s){
    while(s){int i=first(s);s&=s-1;if(s&g[i])return true;}return false;
}
bool tri(const G&g,int s){
    while(s){int i=first(s);s&=s-1;if(edge(g,s&g[i]))return true;}return false;
}
bool four(const G&g,int s,array<int,4>* witness=nullptr){
    while(s){int i=first(s);s&=s-1;int t=s&g[i];
        while(t){int j=first(t);t&=t-1;int u=t&g[j];
            while(u){int k=first(u);u&=u-1;int v=u&g[k];if(v){
                if(witness)*witness={i,j,k,first(v)};
                return true;
            }}
        }
    }return false;
}
bool sat(const G&g,int n){
    for(int i=0;i<n;++i)for(int j=0;j<i;++j)
        if(!(g[i]&bit(j))&&!tri(g,g[i]&g[j]))return false;
    return true;
}
bool split(const G&g,int n,int i,int a,int b,bool sym){
    if(i==n)return true;
    int x=g[i]&a,y=g[i]&b;
    if((sym?!edge(g,x):!x) && split(g,n,i+1,a|bit(i),b,sym))return true;
    if((!sym||i) && (sym?!edge(g,y):!tri(g,y)) &&
       split(g,n,i+1,a,b|bit(i),sym))return true;
    return false;
}
bool hard(const G&g,int n){return !split(g,n,0,0,0,false)&&!split(g,n,0,0,0,true);}

W mix(W x){
    x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;
    x*=0x94d049bb133111ebULL;return x^(x>>31);
}
struct Rec{G g;array<W,12> c;};
struct DB{
    int n; vector<Rec> all; unordered_map<W,vector<int>> buckets;
    explicit DB(int n):n(n){}
    bool same(const Rec&a,const Rec&b,int used,int mapped,G&f)const{
        int v=-1,opts=0,count=n+1;
        for(int i=0;i<n;++i)if(!(used&bit(i))){
            int want=0,t=a.g[i]&used;
            while(t){int j=first(t);t&=t-1;want|=bit(f[j]);}
            int mask=0;
            for(int j=0;j<n;++j)if(!(mapped&bit(j))&&a.c[i]==b.c[j]&&
                 (b.g[j]&mapped)==want)mask|=bit(j);
            int k=pc(mask);if(!k)return false;
            if(k<count){v=i;opts=mask;count=k;}
        }
        if(v<0)return true;
        while(opts){int j=first(opts);opts&=opts-1;f[v]=j;
            if(same(a,b,used|bit(v),mapped|bit(j),f))return true;
        }return false;
    }
    bool insert(const G&g){
        Rec r{g,{}};
        for(int i=0;i<n;++i)r.c[i]=mix(pc(g[i])+1);
        for(int k=0;k<3;++k){
            auto d=r.c;
            for(int i=0;i<n;++i){
                W z=0;int t=g[i];while(t){int j=first(t);t&=t-1;z+=d[j];}
                r.c[i]=mix(z+17*d[i]);
            }
        }
        W h=0;for(int i=0;i<n;++i)h+=r.c[i];
        auto &bucket=buckets[h];
        for(int j:bucket){G f{};if(same(r,all[j],0,0,f))return false;}
        bucket.push_back((int)all.size());all.push_back(r);return true;
    }
};
void destroy(G&g,int n,int u,int d,G&locked,DB&out){
    array<int,4> q{};
    if(!four(g,u,&q)){if(sat(g,n))out.insert(g);return;}
    G old=locked;
    // Branch on the first deleted edge of this K4, so the branches are disjoint.
    for(int a=0;a<4;++a)for(int b=0;b<a;++b){
        int i=q[a],j=q[b];
        if(locked[i]&bit(j))continue;
        if(pc(g[i])>d&&pc(g[j])>d){
            g[i]^=bit(j);g[j]^=bit(i);
            destroy(g,n,u,d,locked,out);
            g[i]^=bit(j);g[j]^=bit(i);
        }
        locked[i]|=bit(j);locked[j]|=bit(i);
    }
    locked=old;
}
void extend(const G&h,int n,DB&out){
    int v=n-1;
    for(int u=0;u<bit(v);++u){
        int d=pc(u);if(d>3*n/4)continue;
        bool ok=true;
        for(int i=0;i<v&&ok;++i)
            ok=pc(h[i])+!!(u&bit(i))>=d &&
               ((u&bit(i))||tri(h,h[i]&u));
        if(!ok)continue;
        G g=h,locked{};g[v]=u;
        for(int i=0;i<v;++i)if(u&bit(i))g[i]|=bit(v);
        destroy(g,n,u,d,locked,out);
    }
}
void save(ofstream&out,const G&g,int n){
    for(int i=0;i<n;++i)out<<g[i]<<(i+1==n?'\n':' ');
}
int main(){
    DB db(4);G k4{};for(int i=0;i<4;++i)k4[i]=15^bit(i);db.insert(k4);
    for(int n=5;n<=12;++n){
        DB next(n);for(const Rec&r:db.all)extend(r.g,n,next);db=move(next);
        int h=0;for(const Rec&r:db.all)h+=hard(r.g,n);
        cout<<n<<" saturated "<<db.all.size()<<" hard "<<h<<endl;
        if(n==9||n==10||n==11)assert(h==(n==9?1:n==10?6:83));
    }
    DB del(12);ofstream so("hard-saturated.rows"),de("hard-one-deletion.rows");
    long long attempts=0,passed=0;
    for(const Rec&r:db.all)if(hard(r.g,12)){
        save(so,r.g,12);
        for(int i=0;i<12;++i)for(int j=0;j<i;++j)if(r.g[i]&bit(j)){
            ++attempts;G g=r.g;g[i]^=bit(j);g[j]^=bit(i);
            if(!hard(g,12))continue;
            ++passed;if(del.insert(g))save(de,g,12);
        }
    }
    cout<<"one-edge deletions tested "<<attempts<<" hard "<<passed
        <<" nonisomorphic hard "<<del.all.size()<<endl;
}
'''
compiler = shutil.which("g++") or shutil.which("clang++")
if not compiler:
    raise RuntimeError("No C++ compiler for the exact enumerator")
subprocess.run([compiler, "-O3", "-std=c++17", "-x", "c++", "-", "-o", str(work/"gen")],
               input=src, text=True, check=True)
subprocess.run([str(work/"gen")], cwd=work, check=True, timeout=265)

for fname in ("hard-saturated.rows", "hard-one-deletion.rows"):
    raw = (work/fname).read_bytes()
    masks = []
    for line in raw.splitlines():
        g = list(map(int, line.split()))
        masks.append(sum(((g[i] >> j) & 1) << k
                         for k, (i, j) in enumerate(combinations(range(12), 2))))
    from collections import Counter
    print(fname, "sha256", sha256(raw).hexdigest(),
          "edge histogram", sorted(Counter(m.bit_count() for m in masks).items()),
          "first masks", [hex(m) for m in masks[:5]], flush=True)
```
