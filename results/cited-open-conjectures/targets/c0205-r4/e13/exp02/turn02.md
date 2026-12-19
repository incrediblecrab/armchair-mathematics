```python
from pathlib import Path
import pickle, shutil, subprocess
w = Path("/tmp/fourlight-_sm75g4c")
with (w/"forest.pkl").open("rb") as f:
    cases, shapes = pickle.load(f)
with (w/"input").open("w") as f:
    for (p,q,l,h), fs in cases.items():
        for i,(E,lo,hi) in enumerate(fs):
            print(p,h,i,file=f)
            for (u,v),a,b in zip(E,lo,hi):
                print(u,v,a,b,file=f)

src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using namespace std;
constexpr int N=15,F=32767;
int pc[32768],p,q,h,id,P,Q,u[14],v[14],lo[14],hi[14],d[15],idx[15][15];
int pred[15],succ[15],nb[512],db[512],dr[512],dc[512],mr[512],mc[512];
struct Cut {uint16_t x,y;};
using Dom=array<vector<Cut>,14>;
vector<int> inc[15];
bool ac(Dom &a) {
    // At a head the X's pack disjointly, avoiding all its internal predecessors.
    // At a tail the Y's pack disjointly, avoiding all its internal successors.
    for(;;){
        bool change=false;
        for(int z=0;z<N;z++){
            auto &I=inc[z]; if(I.empty())continue;
            int side=z<p?P:Q,other=F^side;
            int cap[3]={pc[side]-1-max(0,4-d[z]),pc[other],14-max(0,4-d[z])};
            int mn[14][3]={},s[3]={};
            for(int i:I){
                if(a[i].empty())return false;
                fill(mn[i],mn[i]+3,16);
                for(auto c:a[i]){
                    int b=z<p?c.x:c.y;
                    mn[i][0]=min(mn[i][0],pc[b&side]);
                    mn[i][1]=min(mn[i][1],pc[b&other]);
                    mn[i][2]=min(mn[i][2],pc[b]);
                }
                for(int t=0;t<3;t++)s[t]+=mn[i][t];
            }
            for(int t=0;t<3;t++)if(s[t]>cap[t])return false;
            for(int i:I){
                auto &D=a[i];
                auto it=remove_if(D.begin(),D.end(),[&](Cut c){
                    int b=z<p?c.x:c.y;
                    return pc[b&side]>cap[0]-s[0]+mn[i][0] ||
                           pc[b&other]>cap[1]-s[1]+mn[i][1] ||
                           pc[b]>cap[2]-s[2]+mn[i][2];});
                change|=it!=D.end();D.erase(it,D.end());if(D.empty())return false;
            }
            if(I.size()<2)continue;
            for(int j:I){
                // Bit-parallel subset zeta transform: bit b represents shore b.
                uint64_t t[512]={};
                for(auto c:a[j]){
                    int b=z<p?c.x:c.y;t[b>>6]|=1ULL<<(b&63);
                }
                for(auto &b:t){
                    b|=(b&0x5555555555555555ULL)<<1;
                    b|=(b&0x3333333333333333ULL)<<2;
                    b|=(b&0x0f0f0f0f0f0f0f0fULL)<<4;
                    b|=(b&0x00ff00ff00ff00ffULL)<<8;
                    b|=(b&0x0000ffff0000ffffULL)<<16;
                    b|=b<<32;
                }
                for(int k=1;k<512;k*=2)
                    for(int b=0;b<512;b+=2*k)
                        for(int t0=0;t0<k;t0++)t[b+k+t0]|=t[b+t0];
                for(int i:I)if(i!=j){
                    auto &D=a[i];
                    auto it=remove_if(D.begin(),D.end(),[&](Cut c){
                        int b=F^(z<p?c.x:c.y);return !(t[b>>6]>>(b&63)&1);
                    });
                    change|=it!=D.end();D.erase(it,D.end());if(D.empty())return false;
                }
            }
        }
        if(!change)return true;
    }
}
int main(){
    for(int i=1;i<=F;i++)pc[i]=pc[i&(i-1)]+1;
    ofstream bin("domains",ios::binary);
    map<array<int,3>,array<long long,4>> stats;
    auto put=[&](int a){uint32_t t=a;bin.write((char*)&t,4);};
    while(cin>>p>>h>>id){
        q=15-p;P=(1<<p)-1;Q=F^P;
        fill(d,d+15,0);fill(pred,pred+15,0);fill(succ,succ+15,0);
        for(auto &I:inc)I.clear();
        for(int i=0;i<h;i++){
            cin>>u[i]>>v[i]>>lo[i]>>hi[i];int z=u[i],t=v[i];
            inc[z].push_back(i);inc[t].push_back(i);d[z]++;d[t]++;
            pred[t]|=1<<z;succ[z]|=1<<t;idx[z][t]=i;
        }
        nb[0]=db[0]=dr[0]=dc[0]=mr[0]=mc[0]=0;
        for(int b=1;b<(1<<q);b++){
            int r=b&(b-1),t=p+__builtin_ctz(b);
            nb[b]=nb[r]|succ[t];db[b]=db[r]|(nb[r]&succ[t]);
            dr[b]=dr[r]+max(0,4-d[t]);mr[b]=max(mr[r],max(0,4-d[t]));
        }
        for(int b=1;b<(1<<p);b++){
            int r=b&(b-1),t=__builtin_ctz(b);
            dc[b]=dc[r]+max(0,4-d[t]);mc[b]=max(mc[r],max(0,4-d[t]));
        }
        Dom a;
        for(int s=0;s<=F;s++)if(pc[s]==2){
            int rem=F^s;
            for(int x=(rem-1)&rem;x;x=(x-1)&rem){
                int y=rem^x,b=x>>p,c=y&P;
                int hit=nb[b]&c;
                if(pc[hit]!=1 || (hit&db[b]))continue;
                int t=__builtin_ctz(hit),z=__builtin_ctz(pred[t]&x),i=idx[z][t];
                if(pc[x]<lo[i]||pc[x]>hi[i])continue;
                int W=x&P,Z=y>>p;
                int qa=q-pc[Z],pa=p-pc[W];
                if(mr[b]>qa-1||mc[c]>pa-1||dr[b]>3*qa||dc[c]>3*pa)continue;
                int rd=pc[W]*max(0,4-(p-pc[c])),cd=pc[Z]*max(0,4-(q-pc[b]));
                // Deficits on W or Z require light arcs, no one arc can serve both.
                if(rd+cd>4)continue;
                if(W&&Z){
                    int lw=3-pc[s&P],lz=3-pc[s&Q];
                    if(rd>lw||cd>lz||qa<lw||pa<lz)continue;
                }
                a[i].push_back({(uint16_t)x,(uint16_t)y});
            }
        }
        for(int mode=0;mode<2;mode++){
            Dom D=a;
            if(mode==0)for(int i=0;i<h;i++){
                auto &C=D[i];C.erase(remove_if(C.begin(),C.end(),[&](Cut c){
                    return (c.x&P)&&(c.y&Q);}),C.end());
            }
            auto &st=stats[{p,h,mode}];st[0]++;
            bool nonempty=true;for(int i=0;i<h;i++)nonempty&=!D[i].empty();
            if(!nonempty)continue;
            st[1]++;
            if(!ac(D))continue;
            st[2]++;
            put(p);put(h);put(id);put(mode);
            for(int i=0;i<h;i++){
                put(D[i].size());st[3]+=D[i].size();
                bin.write((char*)D[i].data(),D[i].size()*sizeof(Cut));
            }
        }
    }
    for(auto &kv:stats){
        for(int t:kv.first)cout<<t<<" ";
        cout<<":";
        for(auto t:kv.second)cout<<" "<<t;
        cout<<"\n";
    }
}
'''
(w/"sieve.cpp").write_text(src)
cc = shutil.which("g++") or shutil.which("clang++")
assert cc, "no C++ compiler found"
subprocess.run([cc,"-std=c++17","-O3","sieve.cpp","-o","sieve"],cwd=w,check=True)
with (w/"input").open() as f:
    print("p h mode(0=pure,1=unrestricted): input nonempty AC-survivors retained-cut-options")
    subprocess.run(["./sieve"],cwd=w,stdin=f,check=True)
print("domain bytes", (w/"domains").stat().st_size)
```
