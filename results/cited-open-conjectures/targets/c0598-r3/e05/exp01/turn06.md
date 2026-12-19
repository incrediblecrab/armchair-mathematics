```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

# At order 22 and Delta=8 the only still-open exterior has m=13, q=0.
# Split on whether R has a fold. In the fold branch K=R-u is connected
# and still two-cop-resistant, even if an access vertex breaks the fold.
# Generate ALL inverse folds, then compute access afresh (not inherited).
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;
using A=vector<int>;
int bit(int i){return 1<<i;}
int pc(int s){return __builtin_popcount(s);}
#define EACH(i,S) for(int z##i=(S);z##i;z##i&=z##i-1) for(int i=__builtin_ctz(z##i),o##i=1;o##i;o##i=0)
A add(A a,int s){int n=a.size();EACH(i,s)a[i]|=bit(n);a.push_back(s);return a;}
bool path(const A&a,int u,int f,int l){
    if(l==1)return a[u]&~f;
    EACH(i,a[u]&~f)if(path(a,i,f|a[u]|bit(u),l-1))return true;
    return false;
}
bool bad(const A&a,int u){
    if(path(a,u,bit(u),5))return true;
    EACH(b,a[u]){
        if(path(a,u,a[b]|bit(b),4))return true;
        EACH(c,a[b]&~(a[u]|bit(u)))
            if(path(a,u,a[c]|bit(c)|a[b]|bit(b),3))return true;
    }
    return false;
}
using Cells=vector<vector<int>>;
A canon(const A&a,Cells p){
    int n=a.size();
    for(;;){
        int col[24]={};
        for(int i=0;i<int(p.size());i++)for(int j:p[i])col[j]=i+1;
        Cells r;
        for(auto& c:p){
            if(c.size()==1){r.push_back(c);continue;}
            map<vector<int>,vector<int>> bins;
            for(int i:c){vector<int> t;EACH(j,a[i])t.push_back(col[j]);
                sort(t.begin(),t.end());bins[t].push_back(i);}
            for(auto& kv:bins)r.push_back(kv.second);
        }
        if(r.size()==p.size())break;
        p=move(r);
    }
    int at=-1;
    for(int i=0;i<int(p.size());i++)if(p[i].size()>1 &&
        (at<0 || p[i].size()<p[at].size()))at=i;
    if(at<0){A out(n);for(int i=0;i<n;i++)for(int j=0;j<n;j++)
        if(a[p[i][0]]&bit(p[j][0]))out[i]|=bit(j);return out;}
    int tried=0;A best;
    for(int t:p[at]){
        bool twin=false;EACH(j,tried)if(!((a[t]^a[j])&~(bit(t)|bit(j))))twin=true;
        if(twin)continue;tried|=bit(t);
        Cells r=p;auto& c=r[at];c.erase(find(c.begin(),c.end(),t));r.insert(r.begin()+at,{t});
        A s=canon(a,move(r));if(best.empty()||s<best)best=move(s);
    }return best;
}
A key(const A&a){vector<int> p(a.size());iota(p.begin(),p.end(),0);return canon(a,{p});}
int degree(const A&a){int d=0;for(int s:a)d=max(d,pc(s));return d;}
bool tough(const A&a,int m){
    int n=a.size(),F=bit(m)-1,T[24][24],U[24][24],V[24][24];A N=a;
    for(int i=0;i<n;i++)N[i]|=bit(i);
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(!(T[i][j]=F&~(N[i]|N[j])))return false;
    for(;;){
        for(int i=0;i<n;i++)for(int j=i;j<n;j++){int s=T[i][j],w=s;
            EACH(b,s)w|=a[b];U[i][j]=U[j][i]=w&F;}
        for(int i=0;i<n;i++)for(int j=0;j<n;j++){int s=F;
            EACH(b,N[i])s&=U[b][j];V[i][j]=s;}
        bool ch=false;
        for(int i=0;i<n;i++)for(int j=i;j<n;j++){int s=T[i][j];
            EACH(b,N[j])s&=V[i][b];if(!s)return false;
            ch|=s!=T[i][j];T[i][j]=T[j][i]=s;}
        if(!ch)return true;
    }
}
vector<A> seeds={
{162,261,522,148,296,529,896,73,82,100},
{354,1541,2314,596,1320,2577,3081,3840,149,170,210,228},
{674,2309,1546,2196,808,3089,3968,1353,1234,85,484,106},
{674,2309,1546,2196,808,3089,3968,329,1234,85,356,106},
{1442,2821,3210,1812,2472,3601,3968,597,91,234,109,118},
{682,2437,3594,1301,2472,3601,3968,1107,602,357,236,118}};
set<A> grow(const set<A>& old,int cap){
    set<A> out;
    for(auto& a:old){
        int n=a.size(),avail=0;for(int i=0;i<n;i++)if(pc(a[i])<cap)avail|=bit(i);
        set<int> all;
        for(int j=0;j<n;j++){int s=(a[j]|bit(j))&avail;
            for(int q=s;q;q=(q-1)&s)if(pc(q)<=cap)all.insert(q);}
        for(int s:all){A b=add(a,s);if(!bad(b,n))out.insert(key(b));}
    }return out;
}
struct Rel{int deg[2]={100,100};};
struct Audit{
    const A&a;int m,cap,d,q;vector<int> ms,load,pre;
    vector<vector<Rel>> rel;vector<pair<int,int>> weak;
    long long pass[10][5]={};vector<int> first[10][5];
    Audit(const A&base):a(base),m(a.size()),cap(21-m){
        ms.push_back(0);
        for(int s=1;s<bit(m);s++){
            if(pc(s)>=cap)continue;
            A b=add(a,s);
            if(degree(b)>cap||bad(b,m)||path(b,m,bit(m),4))continue;
            A h=add(b,bit(m));if(tough(h,m)){
                // Without this P4, each component outside N[x] is dominated
                // by one neighbor of x: park x and walk a second cop there.
                if(!path(b,m,bit(m),3)){cerr<<"missing mandatory P4";exit(2);}
                ms.push_back(s);
            }
        }
        if(ms.size()==1)return;
        int k=ms.size();rel.assign(k,vector<Rel>(k));
        for(int i=0;i<k;i++)for(int j=i;j<k;j++)for(int e:{0,1}){
            A b=add(add(a,ms[i]),ms[j]|(e<<m));A h=add(b,3<<m);
            int D=degree(h);if(D>cap||bad(b,m+1)||bad(h,m+2))continue;
            if((i||j)&&!tough(h,m))continue;
            rel[i][j].deg[e]=rel[j][i].deg[e]=D;
        }
        for(int i=0;i<m;i++)for(int j=0;j<m;j++)if(i!=j&&!(a[i]&~(a[j]|bit(j))))
            weak.emplace_back(i,j);
        load.resize(m);for(int i=0;i<m;i++)load[i]=pc(a[i]);
        for(d=cap;d>=max(5,degree(a));d--)for(q=0;q<=cap-d;q++)if(q!=1)dfs(0);
    }
    void dfs(int lo){
        if(int(pre.size())==d){
            int z=count(pre.begin(),pre.end(),0);if(z==d)return;
            for(int i=0;i<d;i++){
                int k=pre[i];
                // Every positive x is complete to the connected set consisting
                // of v, zero-trace neighbors, and their exterior components.
                // With a zero-trace neighbor at least two exterior vertices
                // are in that set, by the ordered witnesses against v.
                if(k && 1+pc(ms[k])+z+(z?2:0)>d)return;
                bool ok=false;for(int j=0;j<d;j++)if(i!=j && bool(k)==bool(pre[j]) &&
                    rel[k][pre[j]].deg[0]<=d)ok=true;
                if(!ok)return;
            }
            for(auto [i,j]:weak){bool ok=false;for(int k:pre)
                if((ms[k]&bit(i))&&!(ms[k]&bit(j)))ok=true;if(!ok)return;}
            if(!pass[d][q]++)for(int k:pre)first[d][q].push_back(ms[k]);return;
        }
        for(int k=lo;k<int(ms.size());k++){
            int s=ms[k];if((!q&&!s)||pc(s)+1>d)continue;
            bool ok=true;EACH(i,s)if(load[i]>=d)ok=false;
            for(int t:pre)if(min(rel[t][k].deg[0],rel[t][k].deg[1])>d ||
                (bool(k)!=bool(t) && rel[t][k].deg[1]>d))ok=false;
            if(!ok)continue;
            EACH(i,s)load[i]++;pre.push_back(k);dfs(k);pre.pop_back();EACH(i,s)load[i]--;
        }
    }
};
int main(){
    cout.setf(ios::unitbuf);set<A> level{key(seeds[0])};
    for(int m=11;m<=13;m++){
        level=grow(level,8);
        if(m==12)for(int j=1;j<int(seeds.size());j++)level.insert(key(seeds[j]));
        cout<<"INVENTORY m="<<m<<" count="<<level.size()
            <<(m==13?" reducible only":" all resistant, max degree <=8")<<"\n";
    }
    int id=0,access=0;long long agg[10][5]={},live=0;
    for(auto& a:level){
        Audit h(a);if(h.ms.size()>1)access++;
        for(int d=5;d<=8;d++)for(int q=0;q<=8-d;q++)if(h.pass[d][q]){
            agg[d][q]+=h.pass[d][q];live++;
            if(live<=12){cout<<"OPEN id="<<id<<" d="<<d<<" q="<<q<<" multisets="<<h.pass[d][q]<<" rows";
                for(int s:a)cout<<" "<<s;cout<<" first";for(int s:h.first[d][q])cout<<" "<<s;cout<<"\n";}
        }
        id++;
    }
    cout<<"DONE reducible-m13 records="<<id<<" with_access="<<access<<" live_branches="<<live<<"\n";
    for(int d=5;d<=8;d++)for(int q=0;q<=8-d;q++)if(q!=1)
        cout<<"DONE d="<<d<<" m=13 q="<<q<<" open_multisets="<<agg[d][q]<<"\n";
}
'''
with TemporaryDirectory() as td:
    exe = str(Path(td)/"folds")
    subprocess.run(["g++","-x","c++","-std=c++17","-O3","-o",exe,"-"],
                   input=src,text=True,check=True)
    subprocess.run([exe],check=True,timeout=265)
```
