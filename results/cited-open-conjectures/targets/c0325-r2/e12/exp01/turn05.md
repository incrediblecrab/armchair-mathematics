```python
# Full b <= 15 run. No pruning based on any red having to become unsafe.
# Grow the two halves of each new blue outward from its required red vertex.
from fractions import Fraction as F
from pathlib import Path
import tempfile, shutil, subprocess

def wiring(lines):
    order = sorted(range(len(lines)), key=lambda i: (-lines[i][0], lines[i][1]))
    dirs, rows = [], []
    for i in order:
        if not dirs or lines[i][0] != lines[dirs[-1][0]][0]:
            dirs.append([])
        dirs[-1].append(i)
    for i, (m,c) in enumerate(lines):
        at = {}
        for j, (n,d) in enumerate(lines):
            if m != n:
                x = F(d-c,m-n)
                at[x] = at.get(x,1<<i) | (1<<j)
        rows.append([at[x] for x in sorted(at)])
    return [dirs,rows]

def lit(z):
    return str(z) if isinstance(z,int) else "{"+",".join(map(lit,z))+"}"

lines = [(F(1,3),F(-i,3)) for i in (2,1,0,-1,-2)]+[(0,0)]
fixture = lines+[(F(2,7),0)]+[(F(1,4),F(-i,4)) for i in (1,-1,2,-2)]

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using V=vector<int>;
using Rows=vector<V>;
struct A{Rows d,o;};
int pc(int x){return __builtin_popcount((unsigned)x);}
int ix(int x){return __builtin_ctz((unsigned)x);}
int mask(const V& v){int x=0;for(int i:v)x|=1<<i;return x;}
struct Edge{int f,j,next;};
struct Step{int f,j;};
struct G{
    V head,touched;
    vector<Edge> e;
    void reset(int n){
        for(int s:touched)head[s]=-1;
        touched.clear();e.clear();
        if((int)head.size()<(1<<n))head.resize(1<<n,-1);
    }
    void add(int s,int f,int j){
        if(head[s]<0)touched.push_back(s);
        e.push_back({f,j,head[s]});head[s]=e.size()-1;
    }
};
array<G,22> gs;
G& build(const A& a,bool blue,int anchor,int& outside){
    int n=a.o.size(),lower=0;G& g=gs[n];g.reset(n);
    outside=-1;
    for(const V& d:a.d)for(int i:d){
        int u=1<<i,s=lower;lower|=u;
        for(int j=0;;++j){
            if(!blue || i<6){g.add(s,u,j);g.add(s^u,u,j);}
            if(j==(int)a.o[i].size())break;
            int v=a.o[i][j];
            if(v==anchor)outside=s&~v;
            if(!blue || !(v>>6) || pc(v&63)==1){
                // The chamber below the incoming ray and its antipode at
                // the vertex. Taking all incident wires lists every sector once.
                g.add(s,v,-1);g.add(s^v,v,-1);
            }
            s^=v^u;
        }
    }
    return g;
}

template<class Emit> void rays(const G& g,int s,int end,Step* path,int k,Emit& emit){
    if(s==end){emit(k);return;}
    int rem=s^end;
    for(int p=g.head[s];p>=0;p=g.e[p].next){
        auto [v,j,next]=g.e[p];
        if(v&~rem)continue;
        path[k]={v,j};rays(g,s^v,end,path,k+1,emit);
    }
}

A added(const A& a,int dir,int slot,const Step* path,int nstep){
    int n=a.o.size(),u=1<<n;
    A z=a;z.o.emplace_back();
    if(slot<0)z.d.insert(z.d.begin()+dir,V{n});
    else z.d[dir].insert(z.d[dir].begin()+slot,n);
    for(int j=0;j<nstep;++j){
        auto [v,k]=path[j];z.o[n].push_back(v|u);
        if(k>=0){
            auto& row=z.o[ix(v)];row.insert(row.begin()+k,v|u);
        }else for(int w=v;w;w&=w-1){
            auto& row=z.o[ix(w)];auto q=find(row.begin(),row.end(),v);
            assert(q!=row.end());*q=v|u;
        }
    }
    return z;
}
V key(const A& a,int rx,int ry){
    Rows d=a.d;
    if(rx!=ry)reverse(d.begin(),d.end());
    if(ry)for(auto& z:d)reverse(z.begin(),z.end());
    V k;array<int,22> img{};int n=0;
    for(auto& z:d){
        k.push_back(z.size());for(int i:z)img[i]=1<<n++;
    }
    k.push_back(0);
    for(auto& z:d)for(int i:z){
        k.push_back(i<6?1:2);
        auto& row=a.o[i];
        for(int j=0;j<(int)row.size();++j){
            int f=row[rx?row.size()-1-j:j],t=0;
            for(int w=f;w;w&=w-1)t|=img[ix(w)];
            k.push_back(t);
        }
        k.push_back(0);
    }
    return k;
}
map<V,A> seeds;int raw=0,eligible=0;
void reds(const A& a){
    int n=a.o.size(),k=a.d.size();
    if(n==6){
        ++raw;uint64_t vs=0;
        for(auto& r:a.o)for(int v:r)vs|=uint64_t(1)<<v;
        if(__builtin_popcountll(vs)<6)return;
        ++eligible;V t=key(a,0,0);
        for(int m=1;m<4;++m)t=min(t,key(a,m&1,m>>1));
        seeds.emplace(move(t),a);return;
    }
    int dummy;auto& g=build(a,false,0,dummy);
    Step p[22];int full=(1<<n)-1;
    auto newdir=[&](int len){reds(added(a,k,-1,p,len));};
    auto olddir=[&](int len){reds(added(a,k-1,a.d.back().size(),p,len));};
    rays(g,full,0,p,0,newdir);
    rays(g,full,mask(a.d.back()),p,0,olddir);
}
using C=array<long long,16>;
struct Counts{C nodes{};array<array<long long,7>,16> leaves{};};
Counts totals;
int low=6,hits=0;
V fixturekey;
void search(const A& a){
    int n=a.o.size(),b=n-6;
    ++totals.nodes[b];
    uint64_t missing=0;int unsafe=0;
    for(int i=0;i<6;++i)for(int v:a.o[i]){
        if(!(v>>6))missing|=uint64_t(1)<<v;
        else if(pc(v>>6)>=2)unsafe|=1<<i;
    }
    if(!missing){
        if(b>=low){
            ++totals.leaves[b][pc(unsafe)];
            if(low==5 && b==5 && key(a,0,0)==fixturekey)++hits;
            if(unsafe==63 && totals.leaves[b][6]==1){
                cout<<"SURVIVOR directions ";
                for(auto& d:a.d){cout<<"[";for(int i:d)cout<<i<<",";cout<<"]";}
                cout<<" rows ";
                for(auto& r:a.o){cout<<"[";for(int v:r)cout<<v<<",";cout<<"]";}
                cout<<endl;
            }
        }
        return;
    }
    if(b+__builtin_popcountll(missing)<low)return;
    int anchor=0;
    for(auto w=missing;w;w&=w-1){
        int v=__builtin_ctzll(w);if(pc(v)>pc(anchor))anchor=v;
    }
    int outside;
    auto& g=build(a,true,anchor,outside);assert(outside>=0);
    Step L[22],R[22],P[22];
    auto trydir=[&](int dir,int slot,int start,int end){
        if(anchor&~(start^end))return;
        int s=outside|(anchor&start);
        if((s^start)&~(start^end))return;
        bool sector=false;
        for(int p=g.head[s];p>=0;p=g.e[p].next)if(g.e[p].f==anchor){sector=true;break;}
        if(!sector)return;
        auto leftok=[&](int l){
            auto rightok=[&](int r){
                reverse_copy(L,L+l,P);P[l]={anchor,-1};copy(R,R+r,P+l+1);
                search(added(a,dir,slot,P,l+1+r));
            };
            rays(g,s^anchor,end,R,0,rightok);
        };
        rays(g,s,start,L,0,leftok);
    };
    int full=(1<<n)-1,below=0,k=a.d.size();
    for(int d=0;d<=k;++d){
        trydir(d,-1,below,full^below);
        if(d==k)break;
        int block=mask(a.d[d]);
        if(a.d[d][0]>=6 && a.d[d].size()<4){
            int prefix=0;
            for(int j=0;;++j){
                trydir(d,j,below|prefix,(full^(below|block))|prefix);
                if(j==(int)a.d[d].size())break;
                prefix|=1<<a.d[d][j];
            }
        }
        below|=block;
    }
}
int main(){
    A f=FIXTURE;fixturekey=key(f,0,0);
    low=5;search(RED_FIXTURE);
    cout<<"full extension search recovered specified (6,5) control "<<hits<<" time(s)"<<endl;
    assert(hits==1);
    low=6;totals={};reds({{{0}},{{}}});
    cout<<"marked red types "<<raw<<" eligible "<<eligible<<" axis representatives "<<seeds.size()<<endl;
    assert(raw==14352 && eligible==14336 && seeds.size()==3660);
    int done=0;auto epoch=chrono::steady_clock::now();
    for(auto& kv:seeds){
        search(kv.second);
        if(++done%500==0)cout<<"completed "<<done<<" seconds "
            <<chrono::duration<double>(chrono::steady_clock::now()-epoch).count()<<endl;
    }
    cout<<"completed "<<done<<" seeds; visits b=0,...,15:";
    for(auto x:totals.nodes)cout<<" "<<x;cout<<endl;
    for(int b=6;b<=15;++b){
        cout<<"b="<<b<<" terminals by unsafe-red count 0,...,6:";
        for(auto x:totals.leaves[b])cout<<" "<<x;cout<<endl;
    }
}
'''
src = src.replace("RED_FIXTURE",lit(wiring(lines))).replace("FIXTURE",lit(wiring(fixture)))
with tempfile.TemporaryDirectory() as d:
    p=Path(d)/"rays.cpp"
    p.write_text(src)
    exe=str(Path(d)/"rays")
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3",str(p),"-o",exe],check=True)
    subprocess.run([exe],check=True)
```
