```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import networkx as nx

# Independently generate the missing Delta(R)<=5 catalog. Every connected
# graph has a noncut vertex minimizing (degree, sum of neighbor degrees)
# among its noncut vertices. Delete such a vertex and reconstruct it.
# Hashes select isomorphism buckets only; every merge needs a bijection.
cpp = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
using A=array<uint16_t,15>;
using U=uint64_t;
int pc(int z){return __builtin_popcount(unsigned(z));}
int ix(int z){return __builtin_ctz(unsigned(z));}
int reach(const A& a,int S){
    if(!S)return 0;
    int seen=S&-S,q=seen;
    while(q){int m=0;for(;q;q&=q-1)m|=a[ix(q)];q=m&S&~seen;seen|=q;}
    return seen;
}
bool arm(const A& a,int i,int U,int length){
    int q=a[i]&U;
    if(length==1)return q!=0;
    for(;q;q&=q-1)if(arm(a,ix(q),U&~a[i],length-1))return true;
    return false;
}
bool bad(const A& a,int n,int M,bool pendant=false){
    // Is the new vertex x on a P6? Its distance to the closer endpoint
    // is 0, 1 or 2. If g is pendant at x, also forbid g-x-i-j-k-l.
    int U=((1<<n)-1)^M;
    for(int z=M;z;z&=z-1){
        int b=ix(z);
        if(arm(a,b,U,pendant?3:4))return true;
        int other=M&~(a[b]|(1<<b)),rest=U&~a[b];
        for(int w=other;w;w&=w-1)if(arm(a,ix(w),rest,3))return true;
        for(int f=a[b]&U;f;f&=f-1){
            int t=ix(f);
            for(int w=other&~a[t];w;w&=w-1)
                if(arm(a,ix(w),rest&~(a[t]|(1<<t)),2))return true;
        }
    }
    return false;
}
A add(A a,int n,int M){
    a[n]=M;for(int z=M;z;z&=z-1)a[ix(z)]|=1<<n;
    return a;
}
U mix(U x){
    x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;
    x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);
}
using Labels=array<U,15>;
U key(const A& a,int n,Labels& c){
    Labels t{};for(int i=0;i<n;i++)c[i]=mix(1+pc(a[i]));
    for(int k=0;k<3;k++){
        for(int i=0;i<n;i++){
            U v=c[i]*0x9e3779b97f4a7c15ULL;
            for(int z=a[i];z;z&=z-1)v+=c[ix(z)];
            t[i]=mix(v);
        }
        c=t;
    }
    U h=0;for(int i=0;i<n;i++)h+=c[i];return h;
}
bool match(const A& a,const A& b,int n,array<int,15> opts,int unm,int free){
    if(!unm)return true;
    int u=-1,best=99;
    for(int z=unm;z;z&=z-1){
        int i=ix(z),num=pc(opts[i]&free);
        if(!num)return false;
        if(num<best){best=num;u=i;}
    }
    unm^=1<<u;
    for(int z=opts[u]&free;z;z&=z-1){
        int v=ix(z);
        auto p=opts;
        for(int q=unm;q;q&=q-1){
            int i=ix(q);p[i]&=(a[u]&(1<<i))?b[v]:~b[v];
        }
        if(match(a,b,n,p,unm,free^(1<<v)))return true;
    }
    return false;
}
bool iso(const A& a,const A& b,int n,const Labels& c){
    Labels e{};key(b,n,e);
    array<int,15> opts{};
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)
        if(c[i]==e[j]&&pc(a[i])==pc(b[j]))opts[i]|=1<<j;
    int all=(1<<n)-1;return match(a,b,n,opts,all,all);
}
bool two(const A& a,int n,int R){
    int N[15],w[15][15],t[15][15],f[15][15];
    for(int i=0;i<n;i++)N[i]=a[i]|1<<i;
    for(int i=0;i<n;i++)for(int j=i;j<n;j++){
        int z=(N[i]|N[j])&R;if(z==R)return true;w[i][j]=w[j][i]=z;
    }
    for(;;){
        for(int i=0;i<n;i++)for(int j=i;j<n;j++){
            int bad=R^w[i][j];for(int z=bad;z;z&=z-1)bad|=a[ix(z)];
            t[i][j]=t[j][i]=R&~bad;
        }
        for(int i=0;i<n;i++)for(int j=0;j<n;j++){
            int v=0;for(int z=N[i];z;z&=z-1)v|=t[ix(z)][j];f[i][j]=v;
        }
        bool ch=false;
        for(int i=0;i<n;i++)for(int j=i;j<n;j++){
            int v=w[i][j];for(int z=N[j];z;z&=z-1)v|=f[i][ix(z)];
            if(v==R)return true;
            ch|=v!=w[i][j];w[i][j]=w[j][i]=v;
        }
        if(!ch)return false;
    }
}
int main(){
    using Clock=chrono::steady_clock;auto begin=Clock::now();
    vector<A>level(1,A{});
    for(int n=1;n<13;n++){
        vector<A> next;unordered_multimap<U,int> table;
        int full=(1<<n)-1;
        vector<vector<int>> masks(6);
        for(int m=1;m<=full;m++)if(pc(m)<=5)masks[pc(m)].push_back(m);
        long long processed=0,eligible=0,pathfree=0,resist=0,entrances=0;
        for(const A& a:level){
            if((processed++&1023)==0 &&
               chrono::duration<double>(Clock::now()-begin).count()>255){
                cout<<"PARTIAL target n="<<n+1<<" parents processed "<<processed-1<<"/"<<level.size()
                    <<" distinct children so far "<<next.size()<<" resistant so far "<<resist<<endl;
                return 0;
            }
            int avail=0,nc=0,d[13],s[13]{},degclass[6]{},twin[13]{};
            for(int i=0;i<n;i++){
                d[i]=pc(a[i]);degclass[d[i]]|=1<<i;
                if(d[i]<5)avail|=1<<i;
                int u=full^(1<<i);if(reach(a,u)==u)nc|=1<<i;
                for(int j=0;j<i;j++)
                    if(!((a[i]^a[j])&~((1<<i)|(1<<j))))twin[i]|=1<<j;
            }
            for(int i=0;i<n;i++)for(int z=a[i];z;z&=z-1)s[i]+=d[ix(z)];
            for(int k=1;k<=5;k++){
                // If k>=2, deleting any old noncut vertex still leaves
                // x attached to an old vertex. At k=1 except its neighbor.
                if(k>=2){
                    int small=0;for(int j=0;j<k-1;j++)small|=degclass[j];
                    if(small&nc)break;
                }
                int req=k>=2?(degclass[k-1]&nc):0;
                for(int m:masks[k]){
                    if((m&~avail)||(req&~m))continue;
                    bool ok=true;int score=k;
                    for(int z=m;z;z&=z-1){
                        int i=ix(z);if(twin[i]&~m){ok=false;break;}score+=d[i];
                    }
                    if(!ok)continue;
                    int competitors=nc&((degclass[k]&~m)|(degclass[k-1]&m));
                    if(k==1)competitors&=~m;
                    for(int z=competitors;z;z&=z-1){
                        int i=ix(z);
                        if(s[i]+pc(m&a[i])+((m>>i&1)?k:0)<score){ok=false;break;}
                    }
                    if(!ok)continue;
                    eligible++;
                    if(bad(a,n,m))continue;
                    pathfree++;
                    A b=add(a,n,m);Labels c{};U h=key(b,n+1,c);
                    auto [lo,hi]=table.equal_range(h);bool old=false;
                    for(auto it=lo;it!=hi&&!old;it++)old=iso(b,next[it->second],n+1,c);
                    if(old)continue;
                    table.emplace(h,int(next.size()));next.push_back(b);
                    if(n!=12||two(b,13,8191))continue;
                    resist++;vector<int> compat,hard;
                    for(int t=1;t<=8191;t++)if(pc(t)<=8&&!bad(b,13,t,true)){
                        compat.push_back(t);
                        auto z=add(add(b,13,t),14,1<<13);
                        if(!two(z,15,8191))hard.push_back(t);
                    }
                    entrances+=hard.size();
                    if(!hard.empty()){
                        cout<<"RES R";for(int i=0;i<13;i++)cout<<" "<<b[i];
                        cout<<"; resistant entrance types";for(int t:hard)cout<<" "<<t;cout<<endl;
                    }
                    cout<<"resistant #"<<resist<<" compatible nonempty types "<<compat.size()
                        <<" fixed-g resistant types "<<hard.size()<<endl;
                }
            }
        }
        cout<<"DONE n="<<n+1<<" connected iso classes "<<next.size()<<" eligible augmentations "
            <<eligible<<" P6-free augmentations "<<pathfree<<" resistant13 "<<resist
            <<" resistant entrances "<<entrances<<" cumulative seconds "
            <<chrono::duration<double>(Clock::now()-begin).count()<<endl;
        level=move(next);
    }
}
'''
def atlas_count(n):
    path = nx.path_graph(6)
    return sum(1 for g in nx.graph_atlas_g() if len(g)==n and nx.is_connected(g)
               and max(dict(g.degree()).values()) <= 5
               and not nx.algorithms.isomorphism.GraphMatcher(g,path).subgraph_is_isomorphic())
expected={n:atlas_count(n) for n in range(2,8)}
print("Independent atlas checkpoints:",expected,flush=True)
with TemporaryDirectory() as td:
    src=Path(td)/"low.cpp"; exe=Path(td)/"low"
    src.write_text(cpp)
    subprocess.run(["g++","-O3","-march=native","-std=c++17",str(src),"-o",str(exe)],check=True)
    p=subprocess.Popen([str(exe)],stdout=subprocess.PIPE,text=True)
    for line in p.stdout:
        print(line,end="",flush=True)
        if line.startswith("DONE n="):
            s=line.split()
            n=int(s[1][2:])
            if n in expected: assert int(s[5])==expected[n],(line,expected[n])
    assert p.wait()==0
```
