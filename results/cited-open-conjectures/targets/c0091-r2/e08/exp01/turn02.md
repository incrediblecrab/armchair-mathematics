```python
from pathlib import Path
import subprocess, time, importlib.util
w = Path("threeport-yans158t").resolve()
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint32_t; using L=uint64_t;
const int N=18;
int pc(U x){return __builtin_popcount(x);}
int lo(U x){return __builtin_ctz(x);}
L mix(L x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}
struct G{
    array<U,N> a{};
    array<L,N> c{};
    array<U,N> eq{};
    void edge(int x,int y){a[x]^=1u<<y;a[y]^=1u<<x;}
    L fingerprint(int n){
        // Rooted distance-layer sizes and numbers of edges within each layer.
        L h=0;
        for(int i=0;i<n;++i){
            U layer=1u<<i, seen=layer; L t=1;
            while(layer){
                U next=0;int e=0;
                for(U k=layer;k;k&=k-1){
                    U ns=a[lo(k)];next|=ns;e+=pc(ns&layer);
                }
                t=t*673+pc(layer)*31+e;
                layer=next&~seen;seen|=layer;
            }
            c[i]=t;h+=mix(t);
        }
        return h;
    }
    void classes(int n){
        for(int i=0;i<n;++i){
            eq[i]=0;for(int j=0;j<n;++j)if(c[i]==c[j])eq[i]|=1u<<j;
        }
    }
};
bool search(const G&A,const G&B,array<U,N>&can,U rem){
    if(!rem)return true;
    int x=-1,k=99;
    for(U q=rem;q;q&=q-1){
        int i=lo(q),p=pc(can[i]);
        if(p<k){k=p;x=i;if(k<=1)break;}
    }
    rem^=1u<<x;
    for(U opts=can[x];opts;opts&=opts-1){
        int y=lo(opts);U all=~(1u<<y);
        array<U,N> nxt;bool ok=true;
        for(U q=rem;q;q&=q-1){
            int i=lo(q);U ns=(A.a[x]>>i&1)?B.a[y]:~B.a[y];
            if(!(nxt[i]=can[i]&all&ns)){ok=false;break;}
        }
        if(ok&&search(A,B,nxt,rem))return true;
    }
    return false;
}
bool iso(const G&A,const G&B,int n,int pin=-1,int to=-1){
    array<U,N> can;
    for(int i=0;i<n;++i){
        int j=0;while(j<n&&A.c[i]!=B.c[j])++j;
        if(j==n)return false;
        can[i]=B.eq[j];
    }
    if(pin>=0){can[pin]&=(1u<<to);if(!can[pin])return false;}
    return search(A,B,can,(1u<<n)-1);
}
int main(int argc,char**argv){
    int first=argc>1?atoi(argv[1]):4,last=argc>2?atoi(argv[2]):18;
    vector<G> prev;
    if(first==4){
        G g;for(int i=0;i<4;i++)for(int j=0;j<i;j++)g.edge(i,j);
        g.fingerprint(4);g.classes(4);prev.push_back(g);
    }else{
        ifstream f("g"+to_string(first)+".txt");assert(f);
        int ign;while(f>>ign){
            G g;for(int j=0;j<first;j++)f>>g.a[j];
            g.fingerprint(first);g.classes(first);prev.push_back(g);
        }
    }
    for(int n=first;n<=last;n+=2){
        if(n!=first){
            unordered_map<L,vector<int>> buckets;vector<G> cur;
            for(const G&p:prev){
                vector<pair<int,int>> es;
                for(int i=0;i<n-2;++i)for(U z=p.a[i]&((1u<<i)-1);z;z&=z-1)
                    es.push_back({i,lo(z)});
                for(int i=0;i<(int)es.size();i++)for(int j=0;j<i;j++){
                    int a=es[i].first,b=es[i].second,c=es[j].first,d=es[j].second;
                    for(auto t:{array<int,4>{a,b,c,d},{a,c,b,d},{a,d,b,c}}){
                        if(t[0]==t[1]||t[2]==t[3])continue;
                        G g=p;g.edge(a,b);g.edge(c,d);g.edge(n-2,n-1);
                        for(int k=0;k<4;k++)g.edge(n-2+k/2,t[k]);
                        L h=g.fingerprint(n);
                        auto &bucket=buckets[h];bool fresh=true;
                        for(int id:bucket)if(iso(g,cur[id],n)){fresh=false;break;}
                        if(fresh){g.classes(n);bucket.push_back(cur.size());cur.push_back(g);}
                    }
                }
            }
            prev.swap(cur);
        }
        ofstream f("g"+to_string(n)+".txt");long long shores=0,allorbs=0;
        for(const G&g:prev){
            U reps=0,seen=0;
            for(int i=0;i<n;i++)if(!(seen>>i&1)){
                allorbs++;seen|=1u<<i;
                for(U z=g.eq[i]&~seen;z;z&=z-1)
                    if(iso(g,g,n,i,lo(z)))seen|=1u<<lo(z);
                U allowed=((1u<<n)-1)^(1u<<i),reached=0,fr=allowed&-allowed;
                while(fr){reached|=fr;U adj=0;
                    for(;fr;fr&=fr-1)adj|=g.a[lo(fr)];
                    fr=adj&allowed&~reached;
                }
                if(reached==allowed)reps|=1u<<i;
            }
            shores+=pc(reps);f<<reps;for(int i=0;i<n;i++)f<<' '<<g.a[i];f<<'\n';
        }
        cout<<"order "<<n<<" parents "<<prev.size()<<" vertex orbits "<<allorbs
            <<" connected shores "<<shores<<endl;
    }
}
'''
(w/"parents.cpp").write_text(src)
subprocess.run(["g++","-std=c++17","-O3","-mpopcnt","parents.cpp","-o","parents"],cwd=w,check=True)
t=time.monotonic()
try:
    r=subprocess.run(["./parents","4","18"],cwd=w,capture_output=True,text=True,timeout=275)
    print(r.stdout,r.stderr,"exit",r.returncode)
except subprocess.TimeoutExpired as e:
    print("timeout; completed levels:",e.stdout)
print("seconds",round(time.monotonic()-t,2))
```
