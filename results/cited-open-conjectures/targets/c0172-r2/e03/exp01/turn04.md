```python
import pathlib, subprocess, tempfile, time

source = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;
using V=vector<int>;
using R=vector<V>;
using F=vector<array<int,3>>;
U bit(int i){return U(1)<<i;}
int pc(U x){return __builtin_popcountll(x);}
int lo(U x){return __builtin_ctzll(x);}
bool single(U x){return x && !(x&(x-1));}
int idx(const V& a,int x){int i=find(a.begin(),a.end(),x)-a.begin();assert(i<(int)a.size());return i;}
using Clock=chrono::steady_clock;
auto start=Clock::now();
double sec(){return chrono::duration<double>(Clock::now()-start).count();}

string canon(const R& r,int root=-1){
    const int n=r.size(); V d(n);
    for(int u=0;u<n;u++)d[u]=r[u].size();
    int du=root<0?*min_element(d.begin(),d.end()):d[root],dv=n;
    for(int u=0;u<n;u++)if(d[u]==du&&(root<0||root==u))
        for(int v:r[u])dv=min(dv,d[v]);
    string best;
    for(int u=0;u<n;u++)if(d[u]==du&&(root<0||root==u))for(int v:r[u])if(d[v]==dv)
        for(int s:{1,-1}){
            int id[32],q[32],par[32];fill(id,id+n,-1);q[0]=u;par[0]=v;id[u]=0;
            string k;k.reserve(7*n);
            int end=1;
            for(int j=0;j<end;j++){
                int x=q[j],a=idx(r[x],par[j]);k.push_back(d[x]);
                for(int l=0;l<d[x];l++){
                    int y=r[x][a];if(id[y]<0){q[end]=y;par[end]=x;id[y]=end++;}
                    k.push_back(id[y]);a+=s;if(a<0)a+=d[x];if(a==d[x])a=0;
                }
            }
            assert(end==n);if(best.empty()||k<best)best=move(k);
        }
    return best;
}
vector<R> grow(const vector<R>& S){
    unordered_map<string,R> found;
    for(auto& r:S){
        int w=r.size();
        for(int u=0;u<w;u++){
            auto& row=r[u];int d=row.size();
            for(int i=0;i<d;i++)for(int j=i+1;j<d;j++){
                int a=row[i],b=row[j],dmin=min(j-i+2,d-(j-i)+2);
                bool ok=true;
                for(int v=0;v<w;v++)if(v!=u&&(int)r[v].size()+(v==a||v==b)<dmin){ok=false;break;}
                if(!ok)continue;
                R t=r;t[u]={a,w,b};
                t[u].insert(t[u].end(),row.begin()+j+1,row.end());
                t[u].insert(t[u].end(),row.begin(),row.begin()+i);
                t.emplace_back(row.begin()+i,row.begin()+j+1);t.back().push_back(u);
                for(int l=i+1;l<j;l++)t[row[l]][idx(r[row[l]],u)]=w;
                t[a].insert(t[a].begin()+idx(r[a],u),w);
                t[b].insert(t[b].begin()+idx(r[b],u)+1,w);
                auto key=canon(t);found.try_emplace(move(key),move(t));
            }
        }
    }
    vector<R> out;out.reserve(found.size());for(auto& p:found)out.push_back(move(p.second));
    return out;
}
struct Bool {
    vector<pair<U,U>> cls;
    U face;
    bool solve(U yes,U no,U& model){
        for(;;){
            bool changed=false;U shortest=0;
            for(auto [p,n]:cls){
                if((p&yes)||(n&no))continue;
                U av=(p|n)&~(yes|no);if(!av)return false;
                if(single(av)){if(av&p)yes|=av;else no|=av;changed=true;}
                else if(!shortest||pc(av)<pc(shortest))shortest=av;
            }
            if(changed)continue;
            if(!shortest){model=yes;return true;}
            U z=bit(lo(shortest));
            if(z&face)return solve(yes,no|z,model)||solve(yes|z,no,model);
            return solve(yes|z,no,model)||solve(yes,no|z,model);
        }
    }
};
struct Paint {
    int n;U all,ineq[32]={};vector<U> rows;int weight[32]={},color[32];
    void clique(U a){for(U b=a;b;b&=b-1){int v=lo(b);ineq[v]|=a^bit(v);}}
    bool dfs(array<U,4> d){
        for(;;){
            auto old=d;
            for(int k=0;k<4;k++){
                U fixed=d[k]&~(d[k^1]|d[k^2]|d[k^3]);
                for(;fixed;fixed&=fixed-1)d[k]&=~ineq[lo(fixed)];
            }
            if((d[0]|d[1]|d[2]|d[3])!=all)return false;
            for(U row:rows)for(int a=0;a<3;a++)for(int b=a+1;b<4;b++){
                U z=row&(d[a]|d[b]);if(!z)return false;
                if(single(z))for(int k=0;k<4;k++)if(k!=a&&k!=b)d[k]&=~z;
            }
            if(d==old)break;
        }
        int best=-1,score=-1000;
        for(int v=0;v<n;v++){
            int t=0;for(U y:d)t+=bool(y&bit(v));
            assert(t);if(t>1&&weight[v]-100*t>score){best=v;score=weight[v]-100*t;}
        }
        if(best<0){
            for(int v=0;v<n;v++){int k=0;while(!(d[k]&bit(v)))k++;color[v]=k;}
            return true;
        }
        U z=bit(best);
        for(int k=0;k<4;k++)if(z&d[k]){
            bool same=false;for(int l=0;l<k;l++)if(d[l]==d[k])same=true;
            if(same)continue;
            auto next=d;for(int j=0;j<4;j++)if(j!=k)next[j]&=~z;
            if(dfs(next))return true;
        }
        return false;
    }
    bool run(const vector<U>& N,const vector<U>& triangles,U pass,U rainbow){
        n=N.size();all=bit(n)-1;rows.clear();fill(ineq,ineq+n,0);fill(weight,weight+n,0);
        for(U t=rainbow;t;t&=t-1)clique(triangles[lo(t)]);
        for(U t=pass;t;t&=t-1){
            U row=N[lo(t)];
            if(pc(row)<=3)clique(row);
            else {rows.push_back(row);for(U b=row;b;b&=b-1)weight[lo(b)]++;}
        }
        for(int v=0;v<n;v++)weight[v]+=2*pc(ineq[v]);
        return dfs({all,all,all,all});
    }
};
void printarray(const V& r){cout<<"[";for(int j=0;j<(int)r.size();j++)cout<<(j?",":"")<<r[j];cout<<"]";}
void printrot(const R& r){cout<<"[";for(int j=0;j<(int)r.size();j++){if(j)cout<<",";printarray(r[j]);}cout<<"]";}

int covers(const R& r,const F& f,const V& outer){
    int n=r.size(),h=f.size();assert(n+h<63 && n<32);
    vector<U> N(n),tri(h),inc(n);U H=bit(h)-1,VV=bit(n)-1;
    for(int v=0;v<n;v++)for(int w:r[v])N[v]|=bit(w);
    for(int i=0;i<h;i++)for(int v:f[i]){tri[i]|=bit(v);inc[v]|=bit(i);}
    Bool mark;mark.face=H;
    for(int v=0;v<n;v++){
        U z=bit(h+v);mark.cls.emplace_back(z|inc[v],0);
        for(U b=inc[v];b;b&=b-1)mark.cls.emplace_back(0,z|bit(lo(b)));
    }
    int steps=0;U model;Paint p;
    while(mark.solve(0,0,model)){
        U m=model&H,untouched=model>>h;
        array<pair<U,U>,4> tries={{{VV,H},{untouched,H},{VV,m},{untouched,m}}};
        bool valid=false;
        for(int j=(steps!=0);j<4;j++){
            bool dup=false;for(int l=(steps!=0);l<j;l++)if(tries[l]==tries[j])dup=true;
            if(!dup&&p.run(N,tri,tries[j].first,tries[j].second)){valid=true;break;}
        }
        if(!valid){
            cout<<"CANDIDATE rotation=";printrot(r);cout<<" outer=";printarray(outer);
            cout<<" marked=[";int t=0;for(int i=0;i<h;i++)if(m&bit(i)){
                if(t++)cout<<",";printarray(V(f[i].begin(),f[i].end()));
            }cout<<"]"<<endl;exit(0);
        }
        auto seen=[&](U a){U z=0;for(;a;a&=a-1)z|=bit(p.color[lo(a)]);return z;};
        U block=0,expanded[64]={};int color[64],num=n;
        for(int v=0;v<n;v++){
            expanded[v]=N[v];color[v]=p.color[v];
            if(pc(seen(N[v]))<min(3,pc(N[v])))block|=bit(h+v);
        }
        for(int i=0;i<h;i++){
            U s=seen(tri[i]);if(pc(s)<3)block|=bit(i);
            if(m&bit(i)){
                assert(pc(s)==3);int g=num++;color[g]=lo(15^s);expanded[g]=tri[i];
                for(int v:f[i])expanded[v]|=bit(g);
            }
        }
        for(int v=0;v<num;v++){
            U colors=0;for(U b=expanded[v];b;b&=b-1)colors|=bit(color[lo(b)]);
            assert(pc(colors)>=min(3,pc(expanded[v])));
        }
        assert(!(block&model));mark.cls.emplace_back(block,0);steps++;
    }
    return steps;
}
int main(){
    vector<R> S={{{1,2,3},{0,3,2},{0,1,3},{0,2,1}}};
    int counts[]={0,0,0,0,1,1,2,5,14,50,233,1249,7595,49566};
    for(int n=3;n<=12;n++){
        assert((int)S.size()==counts[n+1]);
        map<int,long long> hist;long long masks=0,nd=0,total=0;
        long long pairdisks=0,pairuniv=0;int maxp=0;
        for(auto& rot:S){
            if(sec()>272){cout<<"PARTIAL core "<<n<<" disks "<<nd<<" markings "<<masks<<endl;return 0;}
            F fs;
            for(int v=0;v<=n;v++){
                auto& row=rot[v];
                for(int j=0;j<(int)row.size();j++){
                    int u=row[j],w=row[(j+1)%row.size()];
                    assert(rot[u][(idx(rot[u],w)+1)%rot[u].size()]==v);
                    if(v<min(u,w))fs.push_back({v,min(u,w),max(u,w)});
                }
            }
            assert(fs.size()==2*n-2);sort(fs.begin(),fs.end());set<string> roots;
            for(int x=0;x<=n;x++)if(roots.insert(canon(rot,x)).second){
                auto lab=[&](int v){return v-(v>x);};
                R r(n);V outer;F f;
                for(int v=0;v<=n;v++)if(v!=x)for(int w:rot[v])if(w!=x)r[lab(v)].push_back(lab(w));
                for(int v:rot[x])outer.push_back(lab(v));
                for(auto [a,b,c]:fs)if(a!=x&&b!=x&&c!=x)f.push_back({lab(a),lab(b),lab(c)});
                assert(f.size()==2*n-2-outer.size());
                int s=covers(r,f,outer);nd++;masks+=bit(f.size());hist[s]++;total+=s;
                bool pair=false;for(int j=0;j<(int)outer.size();j++)
                    if(r[outer[j]].size()==3&&r[outer[(j+1)%outer.size()]].size()==3)pair=true;
                if(pair){pairdisks++;pairuniv+=(s==1);maxp=max(maxp,s);}
            }
        }
        cout<<"COMPLETE core "<<n<<" spheres "<<S.size()<<" disks "<<nd<<" markings "<<masks
            <<" universal "<<hist[1]<<" witnesses "<<total<<" max "<<hist.rbegin()->first
            <<" adj3-disks "<<pairdisks<<" adj3-universal "<<pairuniv<<" adj3-max "<<maxp
            <<" seconds "<<sec()<<endl;
        if(n<12)S=grow(S);
    }
}
'''
with tempfile.TemporaryDirectory(prefix="guard-native-",dir=".") as d:
    p=pathlib.Path(d).resolve()
    (p/"exact.cpp").write_text(source,encoding="ascii")
    subprocess.run(["g++","-std=c++17","-O3",str(p/"exact.cpp"),"-o",str(p/"exact")],check=True)
    subprocess.run([str(p/"exact")],check=True,timeout=281)
```
