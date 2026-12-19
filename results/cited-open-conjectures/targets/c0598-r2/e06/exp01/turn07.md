```python
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
from importlib.util import find_spec
from ctypes.util import find_library
import subprocess
import networkx as nx

print("Local canonical-labelling libraries:",
      {x: bool(find_spec(x)) for x in ("igraph","pynauty","rdkit")},
      {x: find_library(x) for x in ("nauty","bliss")}, flush=True)

# Enumerate internal maximum degrees 7 and 8 without assuming that
# the degree-eight outer search discharged them.
cpp = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <iostream>
#include <vector>
using namespace std;
using A=array<int,13>;
int ix(int z){return __builtin_ctz((unsigned)z);}
int pc(int z){return __builtin_popcount((unsigned)z);}
void edge(A& a,int i,int j){a[i]|=1<<j;a[j]|=1<<i;}
int comp(const A& a,int mask,int bit){
    int seen=bit,q=bit;
    while(q){int z=0;for(;q;q&=q-1)z|=a[ix(q)];q=z&mask&~seen;seen|=q;}
    return seen;
}
bool one(const A& a,int n,int B){
    int w[13],t[13];
    for(int i=0;i<n;i++)w[i]=(a[i]|1<<i)&B;
    for(;;){
        for(int i=0;i<n;i++){
            if(w[i]==B)return true;
            int bad=B^w[i];for(int z=bad;z;z&=z-1)bad|=a[ix(z)];
            t[i]=B&~bad;
        }
        bool ch=false;
        for(int i=0;i<n;i++){
            int u=w[i]|t[i];for(int z=a[i];z;z&=z-1)u|=t[ix(z)];
            ch|=u!=w[i];w[i]=u;
        }
        if(!ch)return false;
    }
}
bool two(const A& l,const A& h){
    int N[13],w[13][13],t[13][13],f[13][13];
    for(int i=0;i<13;i++)N[i]=l[i]|1<<i;
    for(int i=0;i<13;i++)for(int j=i;j<13;j++){
        int z=N[i]|N[j];if(z==8191)return true;w[i][j]=w[j][i]=z;
    }
    for(;;){
        for(int i=0;i<13;i++)for(int j=i;j<13;j++){
            int bad=8191^w[i][j];
            for(int z=bad;z;z&=z-1)bad|=h[ix(z)];
            t[i][j]=t[j][i]=8191&~bad;
        }
        for(int i=0;i<13;i++)for(int j=0;j<13;j++){
            int v=0;for(int z=N[i];z;z&=z-1)v|=t[ix(z)][j];
            f[i][j]=v;
        }
        bool ch=false;
        for(int i=0;i<13;i++)for(int j=i;j<13;j++){
            int v=w[i][j];for(int z=N[j];z;z&=z-1)v|=f[i][ix(z)];
            if(v==8191)return true;
            ch|=v!=w[i][j];w[i][j]=w[j][i]=v;
        }
        if(!ch)return false;
    }
}
bool path(const A& a,int* p,int k,int avail){
    if(k==6)return true;
    int i=p[k-1];
    for(int z=a[i]&avail;z;z&=z-1){
        p[k]=ix(z);if(path(a,p,k+1,avail&~a[i]))return true;
    }
    return false;
}
bool p6(const A& a,int n,int* p){
    for(int i=0;i<n;i++){p[0]=i;if(path(a,p,1,((1<<n)-1)^(1<<i)))return true;}
    return false;
}
struct Search{
    using Clock=chrono::steady_clock;
    int d,n,B=0,m[8],p[6],opts[32][32]{};A s{};
    vector<int>T,cc;
    vector<array<int,32>> actions;
    long long ticks=0,orbits=0,nodes=0,wins=0,leaves=0;
    Clock::time_point end;bool timeout=false;
    bool stop(){
        if((++ticks&4095)==0&&Clock::now()>end)timeout=true;
        return timeout;
    }
    bool canon(int k){
        for(auto& u:actions){
            int a[8];for(int i=0;i<k;i++)a[i]=u[m[i]];
            sort(a,a+k);
            if(lexicographical_compare(a,a+k,m,m+k))return false;
        }
        return true;
    }
    void complete(A l,A h,bool root){
        if(stop())return;
        nodes++;
        for(int i=0;i<13;i++){
            int v=pc(l[i]);if(v>d)return;
            if(v==d)for(int z=h[i]^l[i];z;z&=z-1){
                int j=ix(z);h[j]&=~(1<<i);h[i]&=~(1<<j);
            }
        }
        if(two(l,h)){wins+=root;return;}
        int u=-1,v=-1;
        if(p6(l,13,p)){
            for(int i=0;i<6;i++)for(int j=i+2;j<6;j++)
                if(h[p[i]]&(1<<p[j])){u=p[i];v=p[j];}
            if(u<0)return;
        }else{
            int best=-1;
            for(int i=n+1;i<13;i++)for(int z=(h[i]^l[i])&~((1<<(i+1))-1);z;z&=z-1){
                int j=ix(z),score=pc(m[i-n-1]^m[j-n-1])+pc(l[i])+pc(l[j]);
                if(score>best){best=score;u=i;v=j;}
            }
            if(u<0){
                leaves++;
                if(leaves<=8){cout<<"RES d="<<d;for(int a:l)cout<<" "<<a;cout<<endl;}
                return;
            }
        }
        A present=l;edge(present,u,v);complete(present,h,false);
        h[u]&=~(1<<v);h[v]&=~(1<<u);complete(l,h,false);
    }
    void sets(int k,int st,A l,A h,int cov){
        if(stop())return;
        if(k==d){
            for(int c:cc)if(!(c&cov))return;
            orbits++;complete(l,h,true);return;
        }
        for(int ti=st;ti<(int)T.size();ti++){
            int t=T[ti];m[k]=t;if(!canon(k+1))continue;
            A a=l,b=h;int v=n+1+k;edge(a,n,v);edge(b,n,v);
            bool ok=true;
            for(int z=t;z;z&=z-1){
                int i=ix(z);if(pc(a[i])>=d){ok=false;break;}
                edge(a,i,v);edge(b,i,v);
            }
            if(!ok)continue;
            for(int j=0;j<k;j++){
                int o=opts[m[j]][t];if(!o){ok=false;break;}
                if(o&2)edge(b,j+n+1,v);
                if(o==2){
                    edge(a,j+n+1,v);if(pc(a[j+n+1])>d){ok=false;break;}
                }
            }
            if(!ok||pc(a[v])>d)continue;
            if(k>=2&&one(a,v+1,B))continue;
            sets(k+1,ti,a,b,cov|t);
            if(timeout)return;
        }
    }
    void run(){
        int full=(1<<n)-1;
        for(int z=full;z;){
            int c=comp(s,full,z&-z);cc.push_back(c);z&=~c;
            if(!one(s,n,c)){if(B)abort();B=c;}
        }
        if(!B)return;
        for(int t=0;t<=full;t++){
            A a=s;edge(a,n,n+1);
            for(int z=t;z;z&=z-1)edge(a,n+1,ix(z));
            if(!one(a,n+2,B)&&!p6(a,n+2,p))T.push_back(t);
        }
        for(int t:T)for(int u:T)if(t<=u){
            A a=s;edge(a,n,n+1);edge(a,n,n+2);
            for(int z=t;z;z&=z-1)edge(a,n+1,ix(z));
            for(int z=u;z;z&=z-1)edge(a,n+2,ix(z));
            int o=0;
            for(int e=0;e<2;e++){
                if(e)edge(a,n+1,n+2);
                bool ok=true;for(int z:a)ok&=pc(z)<=d;
                if(ok&&!p6(a,n+3,p)&&!one(a,n+3,B))o|=1<<e;
            }
            opts[t][u]=opts[u][t]=o;
        }
        vector<int> perm(n);for(int i=0;i<n;i++)perm[i]=i;
        do{
            array<int,32>a{};for(int t=1;t<=full;t++)a[t]=a[t&(t-1)]|1<<perm[ix(t)];
            bool ok=true;for(int i=0;i<n;i++)ok&=a[s[i]]==s[perm[i]];
            if(ok)actions.push_back(a);
        }while(next_permutation(perm.begin(),perm.end()));
        end=Clock::now()+chrono::seconds(34);
        sets(0,0,s,s,0);
        cout<<(timeout?"PARTIAL":"DONE")<<" d="<<d<<" S";for(int i=0;i<n;i++)cout<<" "<<s[i];
        cout<<" types "<<T.size()<<" orbits "<<orbits<<" root-wins "<<wins
            <<" nodes "<<nodes<<" resistant leaves "<<leaves<<endl;
    }
};
int main(){
    int n;while(cin>>n){Search c;c.n=n;c.d=12-n;for(int i=0;i<n;i++)cin>>c.s[i];c.run();}
}
'''
rows=[]
for G in nx.graph_atlas_g():
    n=len(G)
    if n in (4,5):
        rows.append(" ".join(map(str,[n]+[sum(1<<j for j in G[i]) for i in range(n)])))
with TemporaryDirectory() as td:
    path=Path(td)/"test.cpp";exe=Path(td)/"test"
    path.write_text(cpp)
    subprocess.run(["g++","-O3","-march=native","-std=c++17",str(path),"-o",str(exe)],check=True)
    subprocess.run([str(exe)],input="\n".join(rows)+"\n",text=True,check=True)
```
