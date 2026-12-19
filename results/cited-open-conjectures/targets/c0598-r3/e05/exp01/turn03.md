```python
from itertools import permutations
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import networkx as nx

# R is a two-cop-resistant component outside N[v]. Fold vertices INSIDE R
# for a kernel inventory only: if R folds onto K, R contains K induced.
# We do NOT assume the access vertex or its trace survives these folds.
# Recover the original residuals later by arbitrary induced extensions.
# In an irreducible K, choose a maximum-degree a, put Y=K-N[a].
# Every vertex other than a needs a third-vertex witness against a:
# Y has no isolates and every neighbor of a must meet Y. Parking a
# requires a hole in Y. For |K|<=12 and Delta(K)>=4, |Y|<=7.
ys = []
for H in nx.graph_atlas_g():
    h = len(H)
    if 4 <= h <= 7 and min(dict(H.degree()).values()) and not nx.is_chordal(H):
        rows = [sum(1 << j for j in H[i]) for i in range(h)]
        aut = [p for p in permutations(range(h))
               if all({p[j] for j in H[i]} == set(H[p[i]]) for i in range(h))]
        ys.append((h, rows, aut))
data = [str(len(ys))]
for h, rows, aut in ys:
    data.append(" ".join(map(str, [h, *rows, len(aut)])))
    data.extend(" ".join(map(str, p)) for p in aut)
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <tuple>
#include <vector>
using namespace std;
using A=array<int,16>;
int bit(int i){return 1<<i;}
int pc(int s){return __builtin_popcount(s);}
#define EACH(i,S) for(int z##i=(S);z##i;z##i&=z##i-1) for(int i=__builtin_ctz(z##i),once##i=1;once##i;once##i=0)
bool path(const A& a,int u,int forbidden,int left){
    if(left==1)return (a[u]&~forbidden)!=0;
    EACH(i,a[u]&~forbidden)if(path(a,i,forbidden|a[u]|bit(u),left-1))return true;
    return false;
}
bool bad(const A& a,int u){
    if(path(a,u,bit(u),5))return true;
    EACH(b,a[u]){
        if(path(a,u,bit(b)|a[b],4))return true;
        EACH(c,a[b]&~(a[u]|bit(u)))if(path(a,u,bit(b)|a[b]|bit(c)|a[c],3))return true;
    }
    return false;
}
int spread(const A&a,int s){int q=s;EACH(i,s)q|=a[i];return q;}
bool one(const A&a,int n,int Y){
    int T[16],U[16];for(int i=0;i<n;i++)T[i]=Y&~(a[i]|bit(i));
    for(;;){
        for(int i=0;i<n;i++)U[i]=spread(a,T[i]);
        bool ch=false;
        for(int i=0;i<n;i++){
            int t=T[i];EACH(j,a[i]|bit(i))t&=U[j];
            if(!t)return false;
            ch|=t!=T[i];T[i]=t;
        }
        if(!ch)return true;
    }
}
bool two(const A&a,int n){
    int T[16][16],U[16][16],V[16][16],N[16],F=bit(n)-1;
    for(int i=0;i<n;i++)N[i]=a[i]|bit(i);
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)
        if(!(T[i][j]=F&~(N[i]|N[j])))return false;
    for(;;){
        for(int i=0;i<n;i++)for(int j=i;j<n;j++)U[i][j]=U[j][i]=spread(a,T[i][j]);
        for(int i=0;i<n;i++)for(int j=0;j<n;j++){
            int s=F;EACH(k,N[i])s&=U[k][j];V[i][j]=s;
        }
        bool ch=false;
        for(int i=0;i<n;i++)for(int j=i;j<n;j++){
            int s=T[i][j];EACH(k,N[j])s&=V[i][k];
            if(!s)return false;
            ch|=s!=T[i][j];T[i][j]=T[j][i]=s;
        }
        if(!ch)return true;
    }
}
struct YGraph{int h; A a{};vector<vector<int>> maps;};
vector<YGraph> ys;
int m,d,h,F,root,branch;
A a,trace;
vector<int> masks;
long long visits,leaves,tough,completed;
auto start=chrono::steady_clock::now();
bool timeout=false;
bool timeup(){return chrono::duration<double>(chrono::steady_clock::now()-start).count()>240;}
void add(int n,int s){EACH(i,s)a[i]|=bit(n);a[n]=s;}
void undo(int n){EACH(i,a[n])a[i]^=bit(n);a[n]=0;}
bool valid(int n){
    int full=bit(n)-1;
    for(int i=0;i<n;i++){
        int deg=pc(a[i]);
        if(deg>d)return false;
        if(n==m || deg==d){
            // A saturated vertex cannot acquire a missing witness later.
            for(int j=0;j<n;j++)if(i!=j && !(a[i]&~(a[j]|bit(j))))return false;
        }
    }
    for(int i=h+1;i<n;i++)for(int j=i+1;j<n && trace[j]==trace[i];j++){
        int diff=(a[i]^a[j])&full&~(bit(i)|bit(j));
        if(diff && (a[i]&(diff&-diff)))return false;
    }
    return true;
}
void dfs(int n,int lo){
    if(timeout)return;
    if((++visits&8191)==0 && timeup()){timeout=true;return;}
    if(n==m){
        leaves++;
        // Every possible parked vertex must leave a losing one-roamer game.
        for(int i=0;i<m;i++)if(!one(a,m,(bit(m)-1)&~(a[i]|bit(i))))return;
        if(two(a,m)){
            tough++;cout<<"KERNEL m="<<m<<" D="<<d<<" Yid="<<branch<<" rows";
            for(int i=0;i<m;i++)cout<<" "<<a[i];cout<<"\n";
        }
        return;
    }
    int avail=0;
    for(int j=h+1;j<n;j++)if(pc(a[j])<d)avail|=bit(j);
    for(int k=lo;k<(int)masks.size();k++){
        int s=masks[k];bool ok=true;
        EACH(i,s)if(pc(a[i])>=d)ok=false;
        if(!ok)continue;
        if(n==h+1){
            for(auto& f:ys[branch].maps)if(f[s]<s){ok=false;break;}
            if(!ok)continue;
        }
        trace[n]=s;
        for(int b=avail;;b=(b-1)&avail){
            if(1+pc(s)+pc(b)<=d){
                add(n,s|bit(root)|b);
                if(valid(n+1)&&!bad(a,n))dfs(n+1,k);
                undo(n);
            }
            if(!b||timeout)break;
        }
        if(timeout)return;
    }
}
int main(){
    cout.setf(ios::unitbuf);
    int ny;cin>>ny;ys.resize(ny);
    for(auto& y:ys){
        cin>>y.h;for(int i=0;i<y.h;i++)cin>>y.a[i];
        int z;cin>>z;while(z--){
            int p[8];for(int j=0;j<y.h;j++)cin>>p[j];
            vector<int> f(bit(y.h));
            for(int s=1;s<bit(y.h);s++)f[s]=f[s&(s-1)]|bit(p[__builtin_ctz(s)]);
            y.maps.push_back(move(f));
        }
    }
    for(m=8;m<=12;m++)for(d=3;d<=m-5;d++){
        h=m-1-d;if(h>7){
            cout<<"SEPARATE m="<<m<<" D="<<d<<" covered by turn-2 degree-3 kernel generation\n";
            continue;
        }
        visits=leaves=tough=completed=0;
        for(branch=0;branch<ny;branch++){
            auto& y=ys[branch];if(y.h!=h)continue;
            a=y.a;F=bit(h)-1;root=h;
            bool ok=true;for(int i=0;i<h;i++)if(pc(a[i])>d||bad(a,i))ok=false;
            if(ok){
                masks.clear();
                for(int s=1;s<=F;s++){
                    if(pc(s)>=d)continue;
                    add(h+1,s|bit(root));
                    // Robber domain Y is already complete and fixed. If one
                    // free cop wins on this domain, future cop vertices cannot
                    // undo the win. Other components cannot be entered past a.
                    if(!bad(a,h+1)&&!bad(a,root)&&one(a,h+2,F))masks.push_back(s);
                    undo(h+1);
                }
                dfs(h+1,0);
            }
            if(timeout){
                cout<<"PARTIAL m="<<m<<" D="<<d<<" completed Yids < "<<branch
                    <<"; Yid "<<branch<<" incomplete; visits="<<visits<<" leaves="<<leaves
                    <<" tough_presentations="<<tough<<"\n";return 0;
            }
            completed++;
        }
        cout<<"DONE m="<<m<<" D="<<d<<" Ybranches="<<completed<<" prefixes="<<visits
            <<" irreducible_leaves="<<leaves<<" tough_presentations="<<tough<<"\n";
    }
    cout<<"END kernel search\n";
}
'''
with TemporaryDirectory() as td:
    exe = str(Path(td) / "kernels")
    subprocess.run(["g++", "-O3", "-std=c++17", "-x", "c++", "-", "-o", exe],
                   input=src, text=True, check=True)
    subprocess.run([exe], input="\n".join(data), text=True, check=True, timeout=260)
```
