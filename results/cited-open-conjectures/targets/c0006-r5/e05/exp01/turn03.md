```python
import shutil
import subprocess
import tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using A=array<int,8>;
const int INF=1000000;
int bc[8];
int bit(int x){return __builtin_ctz((unsigned)x);}
bool permitted(const A &x,const A &y,int m){
    // For left support A, the worst right support includes precisely
    // those types whose blue degree into A exceeds m.
    int sz[256]={};
    for(int u=1;u<256;++u)sz[u]=sz[u&(u-1)]+x[bit(u)];
    for(int u=1;u<256;++u)if(sz[u]>m){
        int score=0;
        for(int b=0;b<8;++b)
            score+=y[b]*max(0,sz[u&bc[b]]-m);
        if(score>m*(sz[u]-m))return false;
    }
    return true;
}
void run(int m){
    A mult,step;
    int states=1,n=0;
    for(int a=0;a<8;++a){
        mult[a]=(a==0||a==3||a==6)?1:m;
        step[a]=states;states*=mult[a]+1;n+=mult[a];
    }
    int slack=5*m*m+5*m+2-(3*m+3)*(3*m+2)/2;
    vector<int> F(states,INF),G(states,INF),prev(states,-1);
    vector<array<signed char,8>> cost(states);
    vector<unsigned char> pass(states);
    vector<int> depths(states);
    int ok=0;
    for(int id=0;id<states;++id){
        A x,y;
        int p=0;
        for(int a=0;a<8;++a){
            x[a]=id/step[a]%(mult[a]+1);
            y[a]=mult[a]-x[a];p+=x[a];
        }
        depths[id]=p;
        if(!permitted(x,y,m))continue;
        pass[id]=1;++ok;
        int dleft[8]={},dright[8]={};
        for(int a=0;a<8;++a)for(int b=0;b<8;++b)if(bc[a]>>b&1){
            dleft[a]+=x[b];dright[a]+=y[b];
        }
        for(int a=0;a<8;++a)if(y[a]){
            // Put vertex v of type a at position p+1. Row(v,s) can
            // be used only for s<=min(m,p,n-1-p). Col(v,s) only for
            // s<=min(m,p,n-p). These are the global peeling slots.
            int rc=min({m,p,n-1-p}),cc=min({m,p,n-p});
            int rowAvail=0,colLater=0;
            for(int b=0;b<8;++b)if(bc[a]>>b&1){
                // If no earlier vertex is blue to b, every edge from v
                // to a later b is removed by the first column round.
                if(dleft[b])rowAvail+=y[b]-(b==a);
                // If an earlier b has no blue neighbour beyond v, then
                // (b,v) cannot survive the first row round unless it
                // was already removed by the first column round.
                if(dright[b]-1>0)colLater+=x[b];
            }
            int ca=min(dleft[a],1+colLater);
            cost[id][a]=max(0,rc-rowAvail)+max(0,cc-ca);
        }else cost[id][a]=-1;
    }
    F[0]=0;
    for(int id=0;id<states;++id)if(F[id]<INF&&pass[id]){
        for(int a=0;a<8;++a)if(cost[id][a]>=0){
            int to=id+step[a],v=F[id]+cost[id][a];
            if(pass[to]&&F[to]>v){F[to]=v;prev[to]=a;}
        }
    }
    G.back()=0;
    for(int id=states-2;id>=0;--id)if(pass[id]){
        for(int a=0;a<8;++a)if(cost[id][a]>=0)
            G[id]=min(G[id],cost[id][a]+G[id+step[a]]);
    }
    int corridor=0,trans=0;
    vector<int> levels(n+1);
    for(int id=0;id<states;++id)if(F[id]+G[id]<=slack){
        ++corridor;++levels[depths[id]];
        for(int a=0;a<8;++a)if(cost[id][a]>=0 &&
              F[id]+cost[id][a]+G[id+step[a]]<=slack)++trans;
    }
    cout<<"m "<<m<<" states "<<states<<" cut-admissible "<<ok
        <<" minimum unavoidable slot losses "<<F.back()<<" slack "<<slack
        <<" feasible states/transitions "<<corridor<<"/"<<trans<<"\n";
    cout<<"corridor sizes by prefix length:";
    for(int z:levels)cout<<" "<<z;
    cout<<"\n";
    if(F.back()<INF){
        string w;
        for(int id=states-1;id;){int a=prev[id];w+=char('0'+a);id-=step[a];}
        reverse(w.begin(),w.end());cout<<"minimum-loss-bound order "<<w<<"\n";
    }
    cout<<flush;
}
int main(){
    for(int a=0;a<8;++a)for(int b=0;b<8;++b)
        if((a-b+8)%8<3||(a-b+8)%8>5)bc[a]|=1<<b;
    for(int m:{6,7,8})run(m);
}
'''
with tempfile.TemporaryDirectory() as d:
    exe = str(Path(d)/"cuts")
    cc = shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-x","c++","-","-std=c++17","-O3","-o",exe],
                   input=src,text=True,check=True)
    subprocess.run([exe],check=True)
```
