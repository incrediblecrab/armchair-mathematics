```python
from pathlib import Path
import subprocess
import tempfile
import time
from collections import Counter
import struct

work = Path(tempfile.mkdtemp(prefix="portlaw15-16-", dir=".")).resolve()
print("Census directory:", work, flush=True)
src = r'''
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_set>
#include <vector>
#if __has_include(<boost/graph/boyer_myrvold_planar_test.hpp>)
#include <boost/graph/adjacency_list.hpp>
#include <boost/graph/boyer_myrvold_planar_test.hpp>
#define BOOST_PLANAR 1
#endif
using namespace std;
using M=unsigned;
int pc(M a){return __builtin_popcount(a);}
int ix(M a){return __builtin_ctz(a);}
M bit(int i){return 1u<<i;}
struct G {uint16_t a[16]{};};
static_assert(sizeof(G)==32);
void edge(G&g,int i,int j){g.a[i]|=bit(j);g.a[j]|=bit(i);}
struct Key {
    uint64_t l,h;
    bool operator==(const Key&b)const{return l==b.l&&h==b.h;}
    bool operator<(const Key&b)const{return h!=b.h?h<b.h:l<b.l;}
};
struct Hash {
    size_t operator()(Key a)const{
        uint64_t x=a.l+0x9e3779b97f4a7c15ull*(a.h+1);
        x=(x^(x>>30))*0xbf58476d1ce4e5b9ull;
        x=(x^(x>>27))*0x94d049bb133111ebull;
        return x^(x>>31);
    }
};
struct Part {M c[16]; int k;};
void refine(const G&g,Part&p,M first){
    M queue[17]={first};int end=1;
    for(int q=0;q<end;q++){
        M t=queue[q];
        for(int i=0;i<p.k;i++){
            M c=p.c[i];
            if(!(c&(c-1)))continue;
            M groups[4]={};
            for(M b=c;b;b&=b-1)groups[pc(g.a[ix(b)]&t)]|=b&-b;
            M s[4];int k=0,large=0;
            for(M v:groups)if(v){
                s[k]=v;if(k&&pc(v)>pc(s[large]))large=k;k++;
            }
            if(k==1)continue;
            move_backward(p.c+i+1,p.c+p.k,p.c+p.k+k-1);
            for(int j=0;j<k;j++){
                p.c[i+j]=s[j];if(j!=large)queue[end++]=s[j];
            }
            p.k+=k-1;i+=k-1;
        }
    }
}
void canon_rec(const G&g,Part p,M splitter,Key&best){
    refine(g,p,splitter);
    int target=-1,size=17;
    for(int i=0;i<p.k;i++){
        int s=pc(p.c[i]);
        if(s>1&&s<size){target=i;size=s;}
    }
    if(target<0){
        int pos[16];for(int i=0;i<p.k;i++)pos[ix(p.c[i])]=i;
        Key a{0,0};
        for(int i=0;i<p.k;i++){
            const int v=ix(p.c[i]);
            for(M z=g.a[v]&(bit(v)-1);z;z&=z-1){
                int j=pos[ix(z)],u=max(i,j);
                int k=u*(u-1)/2+min(i,j);
                (k<64?a.l:a.h)|=uint64_t(1)<<(k%64);
            }
        }
        if(a<best)best=a;
        return;
    }
    M cell=p.c[target],tried=0;
    for(M b=cell;b;b&=b-1){
        M v=b&-b;bool twin=false;
        for(M r=tried;r;r&=r-1){
            M w=r&-r;
            if(!((g.a[ix(v)]^g.a[ix(w)])&~(v|w))){twin=true;break;}
        }
        if(twin)continue;
        tried|=v;Part f=p;
        move_backward(f.c+target+1,f.c+f.k,f.c+f.k+1);
        f.k++;f.c[target]=v;f.c[target+1]=cell^v;
        canon_rec(g,f,v,best);
    }
}
Key canon(const G&g,int n){
    Part p{};p.k=1;p.c[0]=bit(n)-1;Key best{~uint64_t(0),~uint64_t(0)};
    canon_rec(g,p,p.c[0],best);return best;
}
bool planar(G g,int n){
    // Removing leaves and suppressing degree-two vertices (merging any
    // parallel edges) preserves and reflects planarity.
    M live=bit(n)-1;
    for(bool change=true;change;){
        change=false;
        for(M s=live;s;s&=s-1){
            int v=ix(s); M a=g.a[v];
            if(pc(a)>2)continue;
            for(M r=a;r;r&=r-1)g.a[ix(r)]&=~bit(v);
            if(pc(a)==2)edge(g,ix(a),ix(a&(a-1)));
            live^=bit(v);change=true;
        }
    }
    if(pc(live)<=4)return true;
#ifdef BOOST_PLANAR
    using BG=boost::adjacency_list<boost::vecS,boost::vecS,boost::undirectedS>;
    BG h(n);
    for(M s=live;s;s&=s-1){
        int v=ix(s);
        for(M a=g.a[v]&(bit(v)-1);a;a&=a-1)boost::add_edge(ix(a),v,h);
    }
    return boost::boyer_myrvold_planarity_test(h);
#else
    // The reduced nonempty graph is connected and cubic. Enumerate
    // rotations, fixing the first rotation up to global reversal.
    int d=pc(live),vs[16],idx[16],nb[16][3],rev[48];
    int k=0;for(M s=live;s;s&=s-1){idx[ix(s)]=k;vs[k++]=ix(s);}
    for(int i=0;i<d;i++){
        int j=0;for(M a=g.a[vs[i]];a;a&=a-1)nb[i][j++]=idx[ix(a)];
    }
    for(int i=0;i<d;i++)for(int j=0;j<3;j++){
        int u=nb[i][j],z=0;while(nb[u][z]!=i)z++;rev[3*i+j]=3*u+z;
    }
    for(M rot=0;rot<bit(d);rot+=2){
        uint64_t darts=(uint64_t(1)<<(3*d))-1;int faces=0;
        while(darts){
            int e=__builtin_ctzll(darts),start=e;faces++;
            do{
                darts^=uint64_t(1)<<e;int a=rev[e],u=a/3;
                e=3*u+(a%3+1+int((rot>>u)&1))%3;
            }while(e!=start);
        }
        if(faces==2+d/2)return true;
    }
    return false;
#endif
}
vector<G> level[17];
unordered_set<Key,Hash> seen;
int n;
void put(const G&g,bool known_planar){
    if(!seen.insert(canon(g,n)).second)return;
    if(known_planar||planar(g,n))level[n].push_back(g);
}
pair<M,M> profile(const G&g,int k){
    M ports=0,leaves=0;
    for(int i=0;i<k;i++){
        int d=pc(g.a[i]);if(d<3)ports|=bit(i);if(d==1)leaves|=bit(i);
    }
    return {ports,leaves};
}
void save(int k){
    ofstream f("level"+to_string(k)+".bin",ios::binary);
    f.write(reinterpret_cast<const char*>(level[k].data()),level[k].size()*sizeof(G));
    if(!f)exit(4);
}
void generate(int k){
    n=k;seen.clear();
    for(const G&g:level[k-1]){
        auto [p,l]=profile(g,k-1);
        for(M a=p;a;a&=a-1){
            int v=ix(a);G h=g;edge(h,v,k-1);put(h,true);
        }
        if(pc(l)<=2){
            for(M a=p;a;a&=a-1){
                int v=ix(a);
                for(M b=(a&(a-1))&~g.a[v];b;b&=b-1){
                    int w=ix(b);
                    if(l&~(bit(v)|bit(w)))continue;
                    G h=g;edge(h,k-1,v);edge(h,k-1,w);put(h,false);
                }
            }
        }
        if(l==0 && pc(p)==3 && k%2==0){
            bool ok=true;
            for(M a=p;a;a&=a-1)if(g.a[ix(a)]&p)ok=false;
            if(ok){
                G h=g;for(M a=p;a;a&=a-1)edge(h,k-1,ix(a));put(h,false);
            }
        }
    }
    // A cut vertex of degree two in a leafless graph splits it into
    // two connected pieces. All leaves in either piece must be its endpoint.
    for(int i=2;i<=k-1-i;i++){
        int j=k-1-i;
        for(size_t x=0;x<level[i].size();x++){
            const G&g=level[i][x];auto [p,l]=profile(g,i);
            if(pc(l)>1||!p)continue;
            if(l)p=l;
            for(size_t y=(i==j?x:0);y<level[j].size();y++){
                const G&h=level[j][y];auto [q,m]=profile(h,j);
                if(pc(m)>1||!q)continue;
                if(m)q=m;
                G f=g;for(int z=0;z<j;z++)f.a[i+z]=h.a[z]<<i;
                for(M a=p;a;a&=a-1)for(M b=q;b;b&=b-1){
                    G t=f;edge(t,k-1,ix(a));edge(t,k-1,i+ix(b));put(t,true);
                }
            }
        }
    }
}
int main(int argc,char**argv){
    int stop=atoi(argv[1]);
    level[1].push_back(G{});save(1);
    int known[]={0,0,0,0,0,0,0,0,0,0,0,1915,6379,21311,75345};
    size_t small=1;
    for(int k=2;k<=stop;k++){
        generate(k);save(k);size_t count=level[k].size();if(k<=10)small+=count;
        cout<<"n="<<k<<" planar classes="<<count<<" before planarity="<<seen.size()<<endl;
        if((k==10&&small!=981)||(k>=11&&k<=14&&count!=size_t(known[k])))return 3;
    }
}
'''
(work/"enum.cpp").write_text(src)
start=time.monotonic()
subprocess.run(["c++","-std=c++17","-O3","-mpopcnt","enum.cpp","-o","enum"],
               cwd=work,check=True)
try:
    proc=subprocess.run(["./enum","16"],cwd=work,timeout=max(5,275-(time.monotonic()-start)),
                        capture_output=True,text=True)
    print(proc.stdout,proc.stderr,"Enumeration exit:",proc.returncode,flush=True)
except subprocess.TimeoutExpired as e:
    print("Time slice ended:", e.stdout.decode() if isinstance(e.stdout,bytes) else e.stdout)
for n in (15,16):
    f=work/f"level{n}.bin"
    if f.exists():
        hist=Counter()
        with f.open("rb") as inp:
            while block:=inp.read(32*4096):
                for a in struct.iter_unpack("=16H",block):
                    hist[sum(x.bit_count()<3 for x in a[:n])]+=1
        print("Order",n,"counts by number of ports:",sorted(hist.items()),flush=True)
```
