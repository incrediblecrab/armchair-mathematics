```python
import itertools as it
import subprocess, tempfile
from pathlib import Path
import numpy as np

# Boundary in cyclic order (5,1,6,4). One side has inner vertices 2,3:
# their boundary neighborhoods are (a,b,c) and (a,c,d), respectively.
# The other side is the same patch rotated through one boundary position.
# Tighten both missing boundary pairs to get a common four-terminal metric.
cpp=r'''
#include <iostream>
#include <vector>
#include <array>
#include <algorithm>
#include <cstdint>
using namespace std;
using U=uint64_t;
struct Metric {array<int,6> t; int rot; vector<U> need; int uni=0,both=0;};
int k,L,P,W,N,full;
vector<int> pals;
vector<Metric> met;
int id[4][4];
int enc(array<int,6> a){int r=0;for(int x:a)r=r*P+x;return r;}
bool tri(int x,int y,int z){return 2*max({x,y,z})<=x+y+z && x+y+z<=L;}
int J(int a,int b){return k-__builtin_popcount((unsigned)(a&b));}
int rotmask(int x){return ((x>>1)|((x&1)<<3))&15;}
long long orbits=0, used=0, eligible=0;
vector<int> metricid;
vector<U> coverage(array<int,4> p){
    // For each pair of spoke triples, store possible middle labels as bits.
    int n=P*P*P;
    vector<unsigned> vals(n*n);
    vector<array<int,8>> left(pals.size()),right(pals.size());
    for(int i=0;i<(int)pals.size();i++){
        int v=pals[i];
        for(int s=0;s<8;s++){
            left[i][s]=(J(p[0],v)+(s&1))+P*((J(p[1],v)+(s>>1&1))+P*(J(p[2],v)+(s>>2&1)));
            right[i][s]=n*((J(p[0],v)+(s&1))+P*((J(p[2],v)+(s>>1&1))+P*(J(p[3],v)+(s>>2&1))));
        }
    }
    for(int i=0;i<(int)pals.size();i++)for(int j=0;j<(int)pals.size();j++){
        unsigned h=3u<<J(pals[i],pals[j]);
        for(int a:left[i])for(int b:right[j]) vals[a+b]|=h;
    }
    vector<U> bits(W);
    for(int h=0;h<P;h++)for(int i=0;i<n*n;i++)
        if(vals[i]>>h&1){int z=h*n*n+i;bits[z/64]|=U(1)<<(z%64);}
    return bits;
}
bool covers(const vector<U>& can,const vector<U>& need){
    for(int i=0;i<W;i++) if(need[i]&~can[i])return false;
    return true;
}
void orbit(array<int,4> p){
    orbits++;
    array<int,6> j{};int f=0;
    for(int i=0;i<4;i++)for(int h=i+1;h<4;h++)j[f++]=J(p[i],p[h]);
    vector<int> target;
    for(int s=0;s<64;s++){
        auto t=j;for(int i=0;i<6;i++)t[i]+=(s>>i)&1;
        int idx=metricid[enc(t)]; if(idx>=0)target.push_back(idx);
    }
    if(target.empty())return;
    eligible+=target.size();used++;
    auto can=coverage(p);
    vector<int> good;
    for(int i:target)if(covers(can,met[i].need)){met[i].uni++;good.push_back(i);}
    if(good.empty())return;
    array<int,4> rotated{p[1],p[2],p[3],p[0]};
    auto can2=coverage(rotated);
    for(int i:good)if(covers(can2,met[met[i].rot].need))met[i].both++;
}
void grow(int v,array<int,4> p,vector<int> cells){
    if(v==4){orbit(p);return;}
    // One representative of every stabilizer orbit of the next k-set.
    auto choose=[&](auto&& self,int i,int left,int val)->void{
        if(i==(int)cells.size()){
            if(left)return;
            vector<int> next;
            for(int c:cells){if(c&val)next.push_back(c&val);if(c&~val)next.push_back(c&~val);}
            p[v]=val;grow(v+1,p,next);return;
        }
        int z=cells[i],take=0;
        for(int t=0;;t++){
            self(self,i+1,left-t,val|take);
            if(t==left||!z)break;
            int bit=z&-z;take|=bit;z^=bit;
        }
    };
    choose(choose,0,k,0);
}
struct Len{int e,o;};
Len join(Len a,Len b){return {min(a.e+b.e,a.o+b.o),min(a.e+b.o,a.o+b.e)};}
int main(int argc,char** argv){
    k=atoi(argv[1]);L=2*k+3;P=k+2;
    int pow6=1;for(int i=0;i<6;i++)pow6*=P;
    N=pow6*P;W=(N+63)/64; full=(1<<(2*k+1))-1;
    for(int x=0;x<=full;x++)if(__builtin_popcount((unsigned)x)==k)pals.push_back(x);
    int q=0;for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)id[i][j]=id[j][i]=q++;
    metricid.assign(pow6,-1);
    for(int z=0;z<pow6;z++){
        array<int,6> t{};int r=z;for(int i=5;i>=0;i--){t[i]=r%P;r/=P;}
        bool ok=true;
        for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)for(int l=j+1;l<4;l++)
            ok &= tri(t[id[i][j]],t[id[j][l]],t[id[i][l]]);
        if(ok){metricid[z]=met.size();met.push_back({t,0,vector<U>(W)});}
    }
    for(auto &m:met){
        array<int,6> t{};
        for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)t[id[i][j]]=m.t[id[(i+1)%4][(j+1)%4]];
        m.rot=metricid[enc(t)];
    }
    long long allowed=0,side=0;
    for(int z=0;z<N;z++){
        int e[7],r=z;for(int &x:e){x=r%P;r/=P;}
        if(!tri(e[0],e[3],e[6])||!tri(e[2],e[4],e[6]))continue;
        // Every excursion with internal vertices off the boundary uses
        // just one inner vertex or the middle edge. Its even/odd minima
        // bound the two terminal distances independently.
        int li[4]={0,1,2,-1},ri[4]={3,-1,4,5};
        auto len=[&](int i)->Len{return {2*e[i],L-2*e[i]};};
        array<int,6> lo{},hi{};bool nonempty=true;
        for(int i=0;i<4;i++)for(int j=i+1;j<4;j++){
            Len u{2*L,2*L};
            auto upd=[&](Len v){u={min(u.e,v.e),min(u.o,v.o)};};
            if(li[i]>=0&&li[j]>=0)upd(join(len(li[i]),len(li[j])));
            if(ri[i]>=0&&ri[j]>=0)upd(join(len(ri[i]),len(ri[j])));
            if(li[i]>=0&&ri[j]>=0)upd(join(join(len(li[i]),len(6)),len(ri[j])));
            if(ri[i]>=0&&li[j]>=0)upd(join(join(len(ri[i]),len(6)),len(li[j])));
            int h=id[i][j];lo[h]=max(0,(L-u.o)/2);hi[h]=min(P-1,u.e/2);
            nonempty &= lo[h]<=hi[h];
        }
        if(!nonempty)continue;
        side++;
        auto fill=[&](auto&& self,int i,int code)->void{
            if(i==6){
                int h=metricid[code];
                if(h>=0){met[h].need[z/64]|=U(1)<<(z%64);allowed++;}
                return;
            }
            for(int v=lo[i];v<=hi[i];v++)self(self,i+1,code*P+v);
        };
        fill(fill,0,0);
    }
    cout<<"k="<<k<<" metrics="<<met.size()<<" viable side labels="<<side
        <<" metric/side pairs="<<allowed<<endl;
    grow(0,{0,0,0,0},{full});
    int no1=0,no2=0,mn=1000000,mx=0;
    for(auto &m:met){
        no1+=!m.uni;no2+=!m.both;mn=min(mn,m.both);mx=max(mx,m.both);
        if(!m.both && no2<=8){cout<<"no common universal orbit t=";for(int x:m.t)cout<<x<<",";cout<<" first-side universal="<<m.uni<<endl;}
    }
    cout<<"orbits="<<orbits<<" used="<<used<<" metric/palette pairs="<<eligible
        <<" no universal for one side="<<no1<<" no universal for both="<<no2
        <<" common universal orbit range=["<<mn<<","<<mx<<"]"<<endl;
}
'''
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/"patch.cpp").write_text(cpp)
    subprocess.run(["g++","-O3","-std=c++17",str(p/"patch.cpp"),"-o",str(p/"patch")],check=True)
    for k in (2,3,4):
        try:
            subprocess.run([str(p/"patch"),str(k)],check=True,timeout={2:15,3:55,4:210}[k])
        except subprocess.TimeoutExpired:
            print("timed out k",k,flush=True)
```
