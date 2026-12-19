```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

source = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdlib>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using A=array<int,24>;
using Clause=vector<pair<int,int>>;
using Clock=chrono::steady_clock;
const auto t0=Clock::now();
double elapsed(){return chrono::duration<double>(Clock::now()-t0).count();}

struct Test{
    int q,r,D,C,n[6],nodes=0,budget=0;
    set<Clause> unique;
    vector<Clause> clauses;
    Test(int Q,int i,int j,int k):q(Q),r(1+i+j+k),D(4*(Q-1)-r),
        C(r*Q-4*(Q-1)),n{1,i,j,k,1,1}{}
    int center(int a){a%=q;if(a<0)a+=q;return a<=q/2?a:a-q;}
    // For each signed group, lo[s] bounds its maximum deficit below;
    // lo[12+s] bounds its minimum below. Sum of deficits is at least
    // max(max-bound,min-bound) + (multiplicity-1)*min-bound.
    void add(const array<int,6>& d,int flip){
        Clause c;
        for(int h=0;h<6;h++) if(d[h] && (h!=flip || n[h]>1))
            c.emplace_back(2*h+(d[h]<0),q-abs(d[h]));
        if(flip>=0){
            int s=2*flip+(d[flip]>0);
            c.emplace_back(s+(n[flip]>1?12:0),abs(d[flip]));
        }
        sort(c.begin(),c.end());
        if(unique.insert(c).second)clauses.push_back(c);
    }
    void xy(int x,int y,bool whole){
        array<int,6>d={center((n[1]+n[2]-1)*x+(n[2]+n[3]-1)*y),
            center(-x),center(-x-y),center(-y),center(x),center(y)};
        int L=0;for(int h=0;h<6;h++)L+=abs(d[h])*n[h];
        if(L>C)return;
        auto inspect=[&](int W){
            if(W%2)add(d,-1);
            else for(int h=0;h<6;h++)if(d[h] && W+q-2*abs(d[h])<=C)add(d,h);
        };
        inspect(L);
        if(whole) for(int h=0;h<6;h++)if(d[h]){
            int W=L+n[h]*(q-2*abs(d[h])),old=d[h];
            if(W>C)continue;
            d[h]+=d[h]>0?-q:q;
            inspect(W);
            d[h]=old;
        }
    }
    int dfs(A lo,A hi){
        if(++nodes>budget)return -1;
        while(true){
            int used=0;
            for(int s=0;s<12;s++){
                lo[s]=max(lo[s],lo[s+12]);
                hi[s+12]=min(hi[s+12],hi[s]);
                if(lo[s]>hi[s] || lo[s+12]>hi[s+12])return 0;
                used+=lo[s]+(n[s/2]-1)*lo[s+12];
            }
            if(used>D)return 0;
            int best=99,price=-1;Clause branch;
            bool forced=false;
            for(const auto& c:clauses){
                bool hit=false;
                for(auto [s,v]:c)if(lo[s]>=v){hit=true;break;}
                if(hit)continue;
                int cnt=0,mincost=D+1;Clause opts;
                for(auto [s,v]:c){
                    if(hi[s]<v)continue;
                    int extra=s<12?v-lo[s]:(n[(s-12)/2]-1)*(v-lo[s])+max(0,v-lo[s-12]);
                    if(extra+used<=D){
                        cnt++;opts.emplace_back(s,v);mincost=min(mincost,extra);
                    }
                }
                if(!cnt)return 0;
                if(cnt==1){
                    auto [s,v]=opts[0];lo[s]=v;forced=true;break;
                }
                if(cnt<best || (cnt==best && mincost>price)){
                    best=cnt;price=mincost;branch=opts;
                }
            }
            if(forced)continue;
            if(branch.empty())return 1;
            for(auto [s,v]:branch){
                A l=lo;l[s]=v;
                int z=dfs(l,hi);if(z)return z;
                hi[s]=v-1;
                if(s<12)hi[s+12]=min(hi[s+12],hi[s]);
            }
            return 0;
        }
    }
    int solve(int b){
        A lo{},hi;hi.fill(q-1);nodes=0;budget=b;
        return dfs(lo,hi);
    }
    int run(){
        int slope[][2]={{1,0},{0,1},{1,-1},{1,1},
            {n[2]+n[3]-1,1-n[1]-n[2]},{1,2},{2,1},{1,-2},{2,-1}};
        for(int stage=0;stage<3;stage++){
            if(stage<2){
                int last=stage?min(12,q/2):2;
                for(int s=0;s<(stage?9:5);s++)for(int t=1;t<=last;t++)
                    for(int e:{-1,1})xy(e*t*slope[s][0],e*t*slope[s][1],stage!=0);
            }else{
                for(int x=-q/2;x<=q/2;x++)for(int y=-q/2;y<=q/2;y++)
                    xy(x,y,true);
            }
            int z=solve(stage==2?25000:stage?1500:100);
            if(!z)return stage+1;
            if(stage==1 && q>27)return 0;
        }
        return 0;
    }
};
int main(){
    for(int q:{27,81}){
        vector<int> ranks;
        if(q==27){for(int r=7;r<=4*(q-1);r+=2)if(r%3)ranks.push_back(r);}
        else ranks={11,17,31,53,79,107,161,215,269,319};
        for(int r:ranks){
            int hist[4]={};vector<array<int,3>> left;
            for(int i=1;i<r-2;i++)for(int j=1;j<r-1-i;j++){
                int k=r-1-i-j;if(i>k)continue;
                if(q>27 && r>=31 && !((i==1 && (j==1 || k==1)) ||
                   (abs(i-j)<=2 && abs(j-k)<=2)))continue;
                Test T(q,i,j,k);
                int s=T.run();hist[s]++;
                if(!s && left.size()<8)left.push_back({i,j,k});
                if(elapsed()>242){
                    cout<<"partial ";goto finished;
                }
            }
            finished:
            cout<<"q="<<q<<" r="<<r<<" open="<<hist[0]<<" closed by stage="
                <<hist[1]<<","<<hist[2]<<","<<hist[3]<<" open examples:";
            for(auto v:left)cout<<" ("<<v[0]<<","<<v[1]<<","<<v[2]<<")";
            cout<<" sec="<<(int)elapsed()<<endl;
            if(elapsed()>242)return 0;
        }
    }
}
'''
with TemporaryDirectory() as td:
    p = Path(td)
    (p / "cover.cpp").write_text(source)
    subprocess.run(["c++", "-std=c++17", "-O3", str(p / "cover.cpp"), "-o", str(p / "cover")], check=True)
    subprocess.run([str(p / "cover")], check=True, timeout=272)
```
