```python
# Self-contained: regenerate the seeds, then extend the actual ordered
# pseudoline arrangements, not just their unoriented incidence tables.
import os, shutil, subprocess, tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <unordered_map>
#include <vector>
using namespace std;
using V=vector<int>;
using Rows=vector<V>;
struct A {Rows d,o;};
struct E {int v,j;};
using G=unordered_map<int,vector<E>>;
int pc(int x){return __builtin_popcount((unsigned)x);}
int ix(int x){return __builtin_ctz((unsigned)x);}
int mask(const V& z){int s=0;for(int i:z)s|=1<<i;return s;}

G graph(const A& a,bool blue){
    G g;
    int below=0;
    for(const V& z:a.d)for(int i:z){
        int u=1<<i, s=below; below|=u;
        const V& o=a.o[i];
        for(int j=0;;++j){
            if(!blue || i<6){
                g[s].push_back({u,j}); g[s^u].push_back({u,j});
            }
            if(j==(int)o.size())break;
            int v=o[j],t=s^(v^u);
            if(!blue || !(v>>6) || (pc(v&63)==1 && pc(v>>6)<5)){
                for(int w:{s,s^u,t,t^u}){
                    auto &edges=g[w];
                    if(none_of(edges.begin(),edges.end(),[&](E e){return e.v==v;}))
                        edges.push_back({v,-1});
                }
            }
            s=t;
        }
    }
    return g;
}

template<class F> void extend(const A& a,const G& g,int group,bool par,int slot,
                              int anchor,const F& emit){
    int n=a.o.size(),u=1<<n,start=0,end=0;
    for(int k=0;k<(int)a.d.size();++k){
        if(k<group)start|=mask(a.d[k]);
        if(k>=group+int(par))end|=mask(a.d[k]);
    }
    if(par)for(int j=0;j<slot;++j){int x=1<<a.d[group][j];start|=x;end|=x;}
    if(anchor&~(start^end))return;
    array<E,20> path;
    auto dfs=[&](auto&& self,int s,bool hit,int len)->void{
        if(s==end){
            if(!hit)return;
            A b=a;
            if(par)b.d[group].insert(b.d[group].begin()+slot,n);
            else b.d.insert(b.d.begin()+group,V{n});
            b.o.emplace_back();
            for(int j=0;j<len;++j){
                auto [v,k]=path[j];
                b.o.back().push_back(v|u);
                if(k>=0){
                    V& l=b.o[ix(v)];l.insert(l.begin()+k,v|u);
                }else for(int w=v;w;w&=w-1){
                    V& l=b.o[ix(w)];auto p=find(l.begin(),l.end(),v);
                    assert(p!=l.end()); *p=v|u;
                }
            }
            emit(b);return;
        }
        auto it=g.find(s);if(it==g.end())return;
        int rem=s^end;
        for(auto e:it->second){
            if((e.v&~rem) || (!hit && (e.v&anchor) && e.v!=anchor))continue;
            path[len]=e;self(self,s^e.v,hit||e.v==anchor,len+1);
        }
    };
    dfs(dfs,start,!anchor,0);
}

V canon(const A& a){
    V best;
    for(int mir:{0,1}){
        Rows d=a.d,o=a.o;
        if(mir){reverse(d.begin(),d.end());for(V& z:d)reverse(z.begin(),z.end());}
        int k=d.size();
        for(int j=0;j<2*k;++j){
            V t;array<int,6> perm{};int n=0;
            for(const V& z:d){t.push_back(z.size());for(int i:z)perm[i]=1<<n++;}
            t.push_back(0);
            for(const V& z:d)for(int i:z){
                for(int v:o[i]){
                    int m=0;for(int w=v;w;w&=w-1)m|=perm[ix(w)];
                    t.push_back(m);
                }
                t.push_back(0);
            }
            if(best.empty()||t<best)best=move(t);
            V z=d.front();d.erase(d.begin());reverse(z.begin(),z.end());
            d.push_back(z);for(int i:z)reverse(o[i].begin(),o[i].end());
        }
    }
    return best;
}

long long raw=0;map<V,A> seeds;
void seed(const A& a){
    int n=a.o.size(),k=a.d.size();
    if(n==6){
        ++raw;set<int> vs;for(auto& r:a.o)vs.insert(r.begin(),r.end());
        if(vs.size()>=6)seeds.emplace(canon(a),a);
        return;
    }
    auto g=graph(a,false);
    extend(a,g,k,false,0,0,seed);
    extend(a,g,k-1,true,a.d.back().size(),0,seed);
}

using C=array<long long,13>;
C nodes{},finished{},allunsafe{};
int lo,hi,sidx;
auto epoch=chrono::steady_clock::now();
double sec(){return chrono::duration<double>(chrono::steady_clock::now()-epoch).count();}
struct Timeout{};
long long ticks=0;
void scan(const A& a){
    if(((++ticks)&8191)==0 && sec()>228)throw Timeout{};
    int b=a.o.size()-6;
    ++nodes[b];
    // Uncovered vertices are precisely the old-red vertex masks still lacking a blue.
    uint64_t missing=0;int unsafe=0,need=0;
    for(int r=0;r<6;++r){
        int nr=0;
        for(int v:a.o[r]){
            if(!(v>>6)){missing|=uint64_t(1)<<v;++nr;}
            if(pc(v>>6)>=2)unsafe|=1<<r;
        }
        need=max(need,nr);
    }
    if(!missing){
        if(b>=lo && b<=hi){
            ++finished[b];
            if(unsafe==63){
                ++allunsafe[b];
                if(allunsafe[b]<=3){
                    cout<<"SURVIVOR seed "<<sidx<<" b "<<b<<" directions";
                    for(auto& d:a.d){cout<<" [";for(int x:d)cout<<x<<",";cout<<"]";}
                    cout<<" row masks";for(auto& row:a.o){cout<<" [";for(int x:row)cout<<x<<",";cout<<"]";}
                    cout<<endl;
                }
            }
        }
        return;
    }
    int outstanding=__builtin_popcountll(missing);
    if(b+outstanding<lo || b+max(need,(outstanding+2)/3)>hi)return;
    // At a red line not yet unsafe, at least two blues must be free of
    // red-red vertices on that line. Budget also accounts for outstanding ones.
    int maxb=min(hi,b+outstanding);
    for(int r=0;r<6;++r)if(!(unsafe>>r&1)){
        int singles=0,remain=0;
        for(int v:a.o[r]){
            if(!(v>>6))++remain;
            else if(pc(v&63)==1)++singles;
        }
        if(singles+maxb-b-remain<2 || maxb==b)return;
    }
    int anchor=0;
    for(uint64_t w=missing;w;w&=w-1){
        int v=__builtin_ctzll(w);if(pc(v)>pc(anchor))anchor=v;
    }
    auto g=graph(a,true);
    int k=a.d.size();
    for(int i=0;i<=k;++i){
        extend(a,g,i,false,0,anchor,scan);
        if(i<k && a.d[i][0]>=6 && a.d[i].size()<4)
            for(int j=0;j<=(int)a.d[i].size();++j)extend(a,g,i,true,j,anchor,scan);
    }
}
void counts(const char* label,const C& c){
    cout<<label;for(auto x:c)cout<<" "<<x;cout<<endl;
}
int main(int argc,char** argv){
    seed({{{0}},{{}}});
    cout<<"marked red seeds "<<raw<<", retained orbits "<<seeds.size()<<endl;
    assert(raw==14352 && seeds.size()==786);
    vector<pair<int,A>> work;
    for(auto& kv:seeds){
        set<int> vs;for(auto& r:kv.second.o)vs.insert(r.begin(),r.end());
        work.push_back({vs.size(),kv.second});
    }
    stable_sort(work.begin(),work.end(),[](auto& x,auto& y){return x.first<y.first;});
    int first=argc>1?atoi(argv[1]):0, last=argc>2?atoi(argv[2]):work.size();
    int skipped=0;
    for(sidx=first;sidx<last;++sidx){
        auto& [nv,a]=work[sidx];lo=6;hi=min(12,nv);
        for(auto& row:a.o)lo=max(lo,2+(int)row.size());
        if(lo>hi){++skipped;continue;}
        C n0=nodes,f0=finished,u0=allunsafe;
        try{scan(a);}catch(Timeout&){
            nodes=n0;finished=f0;allunsafe=u0;
            cout<<"timeout; incomplete seed excluded from totals"<<endl;break;
        }
        if((sidx+1)%100==0 || sidx+1==last || work[sidx+1].first!=nv)
            cout<<"prefix "<<sidx+1<<" finite vertices "<<nv<<" calls "<<ticks<<" seconds "<<sec()<<endl;
    }
    cout<<"completed indices ["<<first<<","<<sidx<<") including "<<skipped<<" impossible by size"<<endl;
    counts("visited by number of blues",nodes);
    counts("completed after necessary-condition pruning",finished);
    counts("all unsafe",allunsafe);
}
'''
# The histogram of the first run sums to 786.
assert sum([6,18,36,68,124,126,164,125,76,43]) == 786
with tempfile.TemporaryDirectory() as d:
    p=Path(d)/"om.cpp"
    p.write_text(src)
    exe=str(Path(d)/"om")
    cc=shutil.which("g++") or shutil.which("clang++")
    assert cc, "C++ compiler unavailable"
    subprocess.run([cc,"-std=c++17","-O3",str(p),"-o",exe],check=True)
    subprocess.run([exe],check=True)
```
