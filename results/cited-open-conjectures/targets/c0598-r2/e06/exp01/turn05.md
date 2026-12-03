```python
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import networkx as nx

# Rebuild the missing degree-six residual catalog. Fix h of degree six
# in R. Its six nonneighbors S must have a component on which a lone
# cop loses. No outer-degree-eight exclusion is used.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using A=array<int,16>;
using Clock=chrono::steady_clock;
int wt(int x){return __builtin_popcount((unsigned)x);}
int ix(int x){return __builtin_ctz((unsigned)x);}
void edge(A& a,int i,int j){a[i]|=1<<j;a[j]|=1<<i;}
int comp(const A& a,int mask,int bit){
    int seen=bit,q=bit;
    while(q){int z=0;for(;q;q&=q-1)z|=a[ix(q)];q=z&mask&~seen;seen|=q;}
    return seen;
}
bool one(const A& a,int n,int B){
    int w[16],t[16],v[16];
    for(int i=0;i<n;i++)w[i]=(a[i]|1<<i)&B;
    for(;;){
        for(int i=0;i<n;i++){
            if(w[i]==B)return true;
            int bad=B^w[i];
            for(int z=B^w[i];z;z&=z-1)bad|=a[ix(z)];
            t[i]=B&~bad;
        }
        bool ch=false;
        for(int i=0;i<n;i++){
            int u=w[i]|t[i];for(int z=a[i];z;z&=z-1)u|=t[ix(z)];
            ch|=u!=w[i];v[i]=u;
        }
        if(!ch)return false;
        copy(v,v+n,w);
    }
}
bool two(const A& l,const A& h,int n,int R){
    int N[16],w[16][16],t[16][16],f[16][16];
    for(int i=0;i<n;i++)N[i]=l[i]|1<<i;
    for(int i=0;i<n;i++)for(int j=i;j<n;j++){
        int z=(N[i]|N[j])&R;if(z==R)return true;w[i][j]=w[j][i]=z;
    }
    for(;;){
        for(int i=0;i<n;i++)for(int j=i;j<n;j++){
            int bad=R^w[i][j];
            for(int z=bad;z;z&=z-1)bad|=h[ix(z)];
            t[i][j]=t[j][i]=R&~bad;
        }
        for(int i=0;i<n;i++)for(int j=0;j<n;j++){
            int v=0;for(int z=N[i];z;z&=z-1)v|=t[ix(z)][j];
            f[i][j]=v;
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
bool path(const A& a,int* p,int k,int avail){
    if(k==6)return true;
    int v=p[k-1];
    for(int z=a[v]&avail;z;z&=z-1){
        p[k]=ix(z);
        if(path(a,p,k+1,avail&~a[v]))return true;
    }
    return false;
}
bool path6(const A& a,int n,int* p){
    for(int i=0;i<n;i++){p[0]=i;if(path(a,p,1,((1<<n)-1)^(1<<i)))return true;}
    return false;
}
struct Case{
    A s{};int hard=0,opt[64][64]{},m[6],p[6];vector<int>T,cc;
    vector<array<int,64>> actions;
    Clock::time_point end;bool timeout=false;
    long long ticks=0,orbits=0,nodes=0,rootwins=0,leaves=0,attach=0,ctypes=0;
    int num;
    bool stop(){
        if((++ticks&2047)==0 && Clock::now()>end)timeout=true;
        return timeout;
    }
    bool canon(int n){
        for(const auto& act:actions){
            int a[6];for(int i=0;i<n;i++)a[i]=act[m[i]];
            sort(a,a+n);
            if(lexicographical_compare(a,a+n,m,m+n))return false;
        }
        return true;
    }
    void outer(const A& a){
        // g-x followed by any induced four-vertex path in R forbids
        // attachment to its first vertex and to none of the next three.
        set<pair<int,int>> pat;
        for(int i=0;i<13;i++)for(int zz=a[i];zz;zz&=zz-1){
            int j=ix(zz);
            for(int z=a[j]&~a[i]&~(1<<i);z;z&=z-1){
                int k=ix(z);
                for(int q=a[k]&~(a[j]|a[i]|(1<<i)|(1<<j));q;q&=q-1)
                    pat.insert({1<<i,(1<<j)|(1<<k)|(q&-q)});
            }
        }
        vector<int> types;
        for(int t=1;t<8192;t++){
            if(wt(t)>7)continue; // size eight independently exhausted in turn 4
            bool ok=true;
            for(auto [b,u]:pat)if((t&b)&&!(t&u)){ok=false;break;}
            if(!ok)continue;
            A b=a;for(int z=t;z;z&=z-1)edge(b,13,ix(z));
            edge(b,13,14);
            if(path6(b,15,p))continue;
            // Keep g set aside; the two mobile cops can ignore g.
            b[13]&=~(1<<14);b[14]=0;
            if(!two(b,b,14,8191))types.push_back(t);
        }
        if(types.empty())return;
        attach++;ctypes+=types.size();
        if(attach<=12){
            cout<<"RES "<<num<<" R";
            for(int i=0;i<13;i++)cout<<" "<<a[i];
            cout<<" types";for(int t:types)cout<<" "<<t;cout<<endl;
        }
    }
    void complete(A l,A h,bool root){
        if(stop())return;
        nodes++;
        for(int i=0;i<13;i++){
            int d=wt(l[i]);if(d>6)return;
            if(d==6)for(int z=h[i]^l[i];z;z&=z-1){
                int j=ix(z);h[j]&=~(1<<i);h[i]&=~(1<<j);
            }
        }
        if(two(l,h,13,8191)){rootwins+=root;return;}
        int u=-1,v=-1;
        if(path6(l,13,p)){
            for(int i=0;i<6;i++)for(int j=i+2;j<6;j++)
                if(h[p[i]]&(1<<p[j])){u=p[i];v=p[j];}
            if(u<0)return;
        }else{
            int best=-1;
            for(int i=7;i<13;i++)for(int z=(h[i]^l[i])&~((1<<(i+1))-1);z;z&=z-1){
                int j=ix(z),score=wt(m[i-7]^m[j-7])+wt(l[i])+wt(l[j]);
                if(score>best){best=score;u=i;v=j;}
            }
            if(u<0){leaves++;outer(l);return;}
        }
        A present=l;edge(present,u,v);complete(present,h,false);
        h[u]&=~(1<<v);h[v]&=~(1<<u);complete(l,h,false);
    }
    void sets(int k,int st,A l,A h,int cov){
        if(stop())return;
        if(k==6){
            for(int c:cc)if(!(c&cov))return;
            orbits++;complete(l,h,true);return;
        }
        for(int ti=st;ti<(int)T.size();ti++){
            int t=T[ti];m[k]=t;A a=l,b=h;
            int v=7+k;edge(a,6,v);edge(b,6,v);
            bool ok=true;
            for(int z=t;z;z&=z-1){
                int i=ix(z);if(wt(a[i])>=6){ok=false;break;}
                edge(a,i,v);edge(b,i,v);
            }
            if(!ok)continue;
            for(int j=0;j<k;j++){
                int o=opt[m[j]][t];if(!o){ok=false;break;}
                if(o&2)edge(b,j+7,v);
                if(o==2){
                    edge(a,j+7,v);
                    if(wt(a[j+7])>6){ok=false;break;}
                }
            }
            if(!ok||wt(a[v])>6||!canon(k+1))continue;
            if(k>=2 && (path6(a,v+1,p))){
                // A lower-graph path is permanent iff all its chords
                // are missing even in the upper graph.
                bool chord=false;
                for(int i=0;i<6;i++)for(int j=i+2;j<6;j++)
                    chord|=(b[p[i]]>>p[j])&1;
                if(!chord)continue;
            }
            if(k>=2 && one(a,v+1,hard))continue;
            sets(k+1,ti,a,b,cov|t);
            if(timeout)return;
        }
    }
    void run(double sec){
        for(int z=63;z;){
            int c=comp(s,63,z&-z);cc.push_back(c);z&=~c;
            if(!one(s,6,c))hard=c;
        }
        if(!hard)return;
        for(int t=0;t<64;t++){
            if(wt(t)>5)continue;
            A a=s;edge(a,6,7);for(int z=t;z;z&=z-1)edge(a,7,ix(z));
            if(!one(a,8,hard)&&!path6(a,8,p))T.push_back(t);
        }
        for(int t:T)for(int u:T)if(t<=u){
            A a=s;edge(a,6,7);edge(a,6,8);
            for(int z=t;z;z&=z-1)edge(a,7,ix(z));
            for(int z=u;z;z&=z-1)edge(a,8,ix(z));
            int o=0;
            for(int e=0;e<2;e++){
                if(e)edge(a,7,8);
                bool ok=true;for(int i=0;i<9;i++)ok&=wt(a[i])<=6;
                if(ok&&!path6(a,9,p)&&!one(a,9,hard))o|=1<<e;
            }
            opt[t][u]=opt[u][t]=o;
        }
        array<int,6> perm={0,1,2,3,4,5};
        do{
            array<int,64>a{};for(int t=1;t<64;t++)a[t]=a[t&(t-1)]|1<<perm[ix(t)];
            bool ok=true;for(int i=0;i<6;i++)ok&=a[s[i]]==s[perm[i]];
            if(ok&&a[1]+a[2]+a[4]+a[8]+a[16]+a[32]==63)actions.push_back(a);
        }while(next_permutation(perm.begin(),perm.end()));
        end=Clock::now()+chrono::milliseconds((int)(sec*1000));
        sets(0,0,s,s,0);
        cout<<"CASE "<<num<<(timeout?" PARTIAL":" DONE")<<" S";
        for(int i=0;i<6;i++)cout<<" "<<s[i];
        cout<<" types "<<T.size()<<" orbits "<<orbits<<" rootwins "<<rootwins
            <<" nodes "<<nodes<<" resistant-leaves "<<leaves<<" attachable "<<attach
            <<" resistant-types-total "<<ctypes<<endl;
    }
};
int main(){
    int n;cin>>n;
    for(int i=0;i<n;i++){
        Case C;C.num=i;for(int j=0;j<6;j++)cin>>C.s[j];
        double sec;cin>>sec;C.run(sec);
    }
}
'''
seeds = []
for G in nx.graph_atlas_g():
    if len(G) != 6:
        continue
    if nx.is_isomorphic(G, nx.path_graph(6)):
        continue
    seeds.append(tuple(sum(1 << j for j in G[i]) for i in range(6)))
cycle = next(s for s in seeds if all(z.bit_count() == 2 for z in s)
             and nx.is_connected(nx.Graph([(i, j) for i, j in combinations(range(6), 2) if s[i] >> j & 1])))
seeds.remove(cycle)
seeds.insert(0,cycle)
with TemporaryDirectory() as td:
    path = Path(td)/"enumerate.cpp"
    exe = Path(td)/"enumerate"
    path.write_text(src)
    subprocess.run(["g++", "-O3", "-march=native", "-std=c++17", str(path), "-o", str(exe)],check=True)
    data = [str(len(seeds))]
    for i,s in enumerate(seeds):
        data.append(" ".join(map(str,(*s, 65 if i == 0 else 3.3))))
    subprocess.run([str(exe)],input="\n".join(data)+"\n",text=True,check=True)
```
