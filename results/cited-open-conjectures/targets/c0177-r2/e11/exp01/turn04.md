```python
from pathlib import Path
from tempfile import mkdtemp
from subprocess import run
from time import monotonic
from itertools import combinations
import networkx as nx

# Every cap in the hypothesis has a simple cubic completion by a perfect
# matching of its ports. Check all possible induced graphs on those ports.
pp = list(combinations(range(4), 2))
matchings = [[(0,t), tuple(v for v in (1,2,3) if v != t)] for t in (1,2,3)]
impossible = []
for m in range(64):
    es = {e for k,e in enumerate(pp) if m >> k & 1}
    h = nx.empty_graph(4)
    h.add_edges_from(es)
    if max(dict(h.degree()).values()) <= 2 and not any(es.isdisjoint(p) for p in matchings):
        impossible.append(es)
assert len(impossible) == 4 and all(len(es)==3 and len(set.union(*(set(e) for e in es)))==3
                                    for es in impossible)
print("Only noncompletable patterns are triangles on three degree-two ports;",
      "these disconnect the cap. A complete order-18 cubic base census suffices.", flush=True)

tmp = Path(mkdtemp(prefix="q18census_",dir=".")).resolve()
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using P=pair<int,int>;
using Ed=vector<P>;
using C=array<int,18>;
int pc(int x){return __builtin_popcount((unsigned)x);}
struct G{
    int n;
    int a[18][3]{}, deg[18]{}, adj[18]{};
    G(int n,const Ed& es):n(n){
        for(auto [i,j]:es){
            assert(i>=0 && j>=0 && i<n && j<n && deg[i]<3);
            a[i][deg[i]++]=j;
            assert(deg[j]<3);
            a[j][deg[j]++]=i;
            adj[i]|=1<<j; adj[j]|=1<<i;
        }
        for(int i=0;i<n;++i)assert(deg[i]==3);
    }
    int classify(){
        int loops=0, doubles=0;
        for(int i=0;i<n;++i){
            if(adj[i]&(1<<i))++loops;
            else if(pc(adj[i])==2)++doubles;
        }
        if(!loops && !doubles)return 0;
        if(!loops && doubles==2)return 1;
        if(loops==1 && !doubles)return 2;
        return -1;
    }
    int rank(const C& sig,C& col){
        C ix{};
        iota(ix.begin(),ix.begin()+n,0);
        sort(ix.begin(),ix.begin()+n,[&](int i,int j){return sig[i]<sig[j];});
        int t=0;
        for(int k=0;k<n;++k){
            t+=k && sig[ix[k]]!=sig[ix[k-1]];
            col[ix[k]]=t;
        }
        return t+1;
    }
    string leaf(const C& col){
        string key(3*n,'\0');
        for(int i=0;i<n;++i){
            int s[3]={col[a[i][0]],col[a[i][1]],col[a[i][2]]};
            sort(s,s+3);
            for(int j=0;j<3;++j)key[3*col[i]+j]=(char)s[j];
        }
        return key;
    }
    string canon(C col,int nc){
        while(nc<n){
            C s{};
            for(int i=0;i<n;++i){
                int x=col[a[i][0]], y=col[a[i][1]], z=col[a[i][2]];
                if(x>y)swap(x,y);
                if(y>z)swap(y,z);
                if(x>y)swap(x,y);
                s[i]=(col[i]<<15)+(x<<10)+(y<<5)+z;
            }
            int q=rank(s,col);
            if(q==nc)break;
            nc=q;
        }
        if(nc==n)return leaf(col);
        C cnt{};
        for(int i=0;i<n;++i)++cnt[col[i]];
        int c=-1;
        for(int j=0;j<nc;++j)if(cnt[j]>1 && (c<0 || cnt[j]<cnt[c]))c=j;
        assert(c>=0);
        string best;
        for(int i=0;i<n;++i)if(col[i]==c){
            C d=col; d[i]=nc;
            string k=canon(d,nc+1);
            if(best.empty() || k<best)best=move(k);
        }
        return best;
    }
    string canon(){
        C b{},s{},col{};
        for(int i=0;i<n;++i){
            b[i]=adj[i]|(1<<i);
            s[i]=((adj[i]>>i)&1)*8+pc(adj[i]);
        }
        for(int r=2;r<=4;++r){
            C old=b;
            for(int i=0;i<n;++i){
                b[i]=old[i]|old[a[i][0]]|old[a[i][1]]|old[a[i][2]];
                s[i]=s[i]*19+pc(b[i]);
            }
        }
        int nc=rank(s,col);
        return canon(col,nc);
    }
};
Ed decode(const string& s){
    Ed e;
    for(int i=0;i<(int)s.size()/3;++i){
        int l=0;
        for(int j=0;j<3;++j){
            int t=(unsigned char)s[3*i+j];
            if(t>i || (t==i && ++l==1))e.emplace_back(i,t);
        }
    }
    return e;
}
int main(int argc,char**argv){
    string dir=argv[1];
    array<set<string>,3> db;
    Ed k4={{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    db[0].insert(G(4,k4).canon());
    auto start=chrono::steady_clock::now();
    for(int n=4;n<18;n+=2){
        array<set<string>,3> next;
        auto put=[&](Ed& e,int type){
            G h(n+2,e);
            assert(h.classify()==type);
            next[type].insert(h.canon());
        };
        for(int typ=0;typ<3;++typ)for(const auto& key:db[typ]){
            Ed e=decode(key);
            G h(n,e);
            assert(h.classify()==typ);
            vector<int> tri;
            for(int i=0;i<n;++i)for(int j=i+1;j<n;++j)if(h.adj[i]&(1<<j))
                for(int k=j+1;k<n;++k)if((h.adj[i]&h.adj[j])&(1<<k))
                    tri.push_back((1<<i)|(1<<j)|(1<<k));
            // In a triangle-free simple target, smooth any nonbridge edge.
            // No parallel edge can arise and the two new edges are disjoint.
            if(!typ)for(int a=0;a<(int)e.size();++a)for(int b=a+1;b<(int)e.size();++b){
                auto [i,j]=e[a];auto [k,l]=e[b];
                int x=(1<<i)|(1<<j), y=(1<<k)|(1<<l);
                if(x&y)continue;
                bool ok=true;
                for(auto t:tri)if((t&x)!=x && (t&y)!=y){ok=false;break;}
                if(!ok)continue;
                Ed f=e;
                f[a]={i,n};f[b]={k,n+1};
                f.insert(f.end(),{{j,n},{l,n+1},{n,n+1}});
                put(f,0);
            }
            // Contracting any triangle in a simple target other than K4
            // leaves a simple graph or one double edge.
            if(typ!=2)for(int v=0;v<n;++v){
                if(typ==1 && pc(h.adj[v])!=2)continue;
                Ed f; int p[3]={v,n,n+1}, k=0;
                for(auto [i,j]:e){
                    if(i==v)f.emplace_back(p[k++],j);
                    else if(j==v)f.emplace_back(i,p[k++]);
                    else f.emplace_back(i,j);
                }
                assert(k==3);
                f.insert(f.end(),{{v,n},{n,n+1},{n+1,v}});
                put(f,0);
            }
            if(n+2==18)continue;
            // Each auxiliary graph has exactly one defect. Removing a
            // double-edge pair and reconnecting its two external ends leaves
            // at most one defect. Removing a loop with its neighbour and
            // reconnecting the neighbour's two remaining ends does likewise.
            for(int a=0;a<(int)e.size();++a){
                auto [i,j]=e[a];
                if(typ==1 && (i==j || count(e.begin(),e.end(),e[a])!=2))continue;
                if(typ==2 && i!=j)continue;
                if(a && e[a-1]==e[a])continue;
                Ed f=e; f[a]={i,n};
                f.insert(f.end(),{{j,n+1},{n,n+1},{n,n+1}});
                put(f,1);
                if(typ!=2){
                    Ed g=e;g[a]={i,n};
                    g.insert(g.end(),{{j,n},{n,n+1},{n+1,n+1}});
                    put(g,2);
                }
            }
        }
        db=move(next);
        cout<<n+2<<" vertices: simple="<<db[0].size()<<" one_double="<<db[1].size()
            <<" one_loop="<<db[2].size()<<" cumulative_seconds="
            <<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
        ofstream out(dir+"/cubic"+to_string(n+2)+".bin",ios::binary);
        for(const auto& s:db[0])out.write(s.data(),s.size());
        assert(out.good());
    }
}
'''
(tmp/"gen.cpp").write_text(src)
run(["g++","-std=c++17","-O3","-mpopcnt",str(tmp/"gen.cpp"),"-o",str(tmp/"gen")],check=True)
res = run([str(tmp/"gen"),str(tmp)], timeout=255, capture_output=True, text=True)
print(res.stdout, res.stderr, flush=True)
res.check_returncode()
known = (2,5,19,85,509,4060,41301)
for n,count in zip(range(6,19,2),known):
    buf = (tmp/f"cubic{n}.bin").read_bytes()
    assert len(buf)==3*n*count
    for z in {0,count//3,count-1}:
        s=buf[3*n*z:3*n*(z+1)]
        h=nx.empty_graph(n)
        h.add_edges_from((i,v) for i in range(n) for v in s[3*i:3*i+3])
        assert nx.is_connected(h) and all(d==3 for _,d in h.degree())
        assert all(set(s[3*i:3*i+3]) == set(h[i]) for i in range(n))
from hashlib import sha256
print("census file",tmp/"cubic18.bin","sha256",sha256(buf).hexdigest(),
      "canonical records",len(buf)//54,flush=True)
```
