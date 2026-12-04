```python
from pathlib import Path
import subprocess
w = Path("/tmp/egz11_953w_rjj")
subprocess.run(["./catalog", "5", "6"], cwd=w, check=True, timeout=180)

(w / "pairs.hpp").write_text(r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
constexpr int N=2187;
int pw[]={1,3,9,27,81,243,729,2187};
uint16_t plusv[N][N], minusv[N];
uint8_t weight[N];
void initgroup(){
    for(int x=0;x<N;x++){
        int y=x;
        for(int j=0;j<7;j++,y/=3){
            minusv[x]+=(3-y%3)%3*pw[j];
            weight[x]+=y%3;
        }
    }
    for(int y=0;y<N;y++)plusv[0][y]=y;
    for(int x=1;x<N;x++)for(int y=0;y<N;y++)
        plusv[x][y]=3*plusv[x/3][y/3]+(x%3+y%3)%3;
}
struct Pairs{
    int rank,L,id; bool affine_hyperplane=true;
    vector<int> h;
    uint8_t good[N]{}, paired[N]{};
    array<vector<int>,7> holes;
    Pairs(const vector<int>& rows,const vector<int>& keep,int idx):
        rank(keep.size()),L(pw[rank]),id(idx){
        for(int i=0;i<rank;i++)h.push_back(pw[i]);
        for(int z:rows){
            int a=0;
            for(int i=0;i<rank;i++)a+=pw[i]*((z/pw[keep[i]])%3);
            h.push_back(minusv[a]);
        }
        assert(h.size()==11);
        for(int x:h){
            paired[x]=1;
            if(weight[x]%3!=1)affine_hyperplane=false;
        }
        vector<unsigned> m(L),out(L);
        for(int x=0;x<L;x++)m[x]=1u<<weight[x];
        for(size_t i=rank;i<h.size();i++){
            int a=h[i],b=minusv[a];
            for(int x=0;x<L;x++)
                out[x]=m[x] | (m[plusv[x][b]]<<1) | (m[plusv[x][a]]<<2);
            m.swap(out);
        }
        for(int x=0;x<N;x++)for(int j=0;j<=6;j++){
            if(x<L && (m[minusv[x]] & (3u<<(14-j))))continue;
            good[x]|=1u<<j;
            if(x<L)holes[j].push_back(x);
        }
        assert(good[0]&1);
    }
};
template<class F> void foreachpairs(int r,F&& f){
    int d=11-r;
    ifstream in("d"+to_string(d)+".txt");
    assert(in);
    int id=0;
    for(vector<int>b(d);in>>b[0];id++){
        for(int i=1;i<d;i++)in>>b[i];
        vector<int> keep;
        int skip=7-r;
        for(int i=0;i<7;i++){
            bool empty=true;
            for(int z:b)if(z/pw[i]%3)empty=false;
            if(skip && empty)skip--;else keep.push_back(i);
        }
        if(!skip){Pairs h(b,keep,id);f(h);}
    }
}
''')
(w / "prof.cpp").write_text(r'''
#include "pairs.hpp"
#include <queue>
int main(){
    initgroup();
    for(int r:{7,6,5}){
        int total=0,aff=0, viable=0,maxcore=0;
        map<int,int> candhist;
        array<vector<int>,7> lens;
        foreachpairs(r,[&](const Pairs&p){
            total++;aff+=p.affine_hyperplane;
            for(int j=1;j<=6;j++)lens[j].push_back(p.holes[j].size());
            vector<int>a;
            for(int x:p.holes[1])if(x && !p.paired[minusv[x]])a.push_back(x);
            candhist[a.size()]++;
            if(r!=7 || a.size()<6)return;
            vector<vector<int>> adj(a.size());
            for(int i=0;i<(int)a.size();i++)for(int j=0;j<i;j++){
                int z=plusv[a[i]][a[j]];
                if(z && !p.paired[minusv[z]] && (p.good[z]&4)){
                    adj[i].push_back(j);adj[j].push_back(i);
                }
            }
            vector<int>d;queue<int>q;
            for(int i=0;i<(int)a.size();i++){
                d.push_back(adj[i].size());
                if(d[i]<5)q.push(i);
            }
            int left=a.size();
            while(!q.empty()){
                int i=q.front();q.pop();left--;
                for(int j:adj[i])if(--d[j]==4)q.push(j);
            }
            maxcore=max(maxcore,left);
            if(left){
                viable++;
                if(viable<=12)cout<<"rank7 core "<<p.id<<" candidates "<<a.size()
                                    <<" left "<<left<<" hyper "<<p.affine_hyperplane<<"\n";
            }
        });
        cout<<"rank "<<r<<" classes "<<total<<" hyper "<<aff
            <<" rank7_nonempty_5cores "<<viable<<" maxcore "<<maxcore<<"\n";
        cout<<"in-span candidate histogram:";
        for(auto [k,v]:candhist)cout<<" "<<k<<":"<<v;
        cout<<"\n";
        for(int j=1;j<=6;j++){
            auto &a=lens[j];sort(a.begin(),a.end());
            cout<<" A"<<j<<" min/median/max "<<a.front()<<"/"<<a[a.size()/2]<<"/"<<a.back()
                <<" empty "<<count(a.begin(),a.end(),0)<<"\n";
        }
    }
}
''')
subprocess.run(["g++", "-O3", "-std=c++17", "prof.cpp", "-o", "prof"], cwd=w, check=True)
subprocess.run(["./prof"], cwd=w, check=True, timeout=90)
```
