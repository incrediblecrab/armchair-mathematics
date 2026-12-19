```python
import shutil
import subprocess
import tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
using A=array<int,3>;
using U=uint32_t;
using Clock=chrono::steady_clock;
struct Hash{
    size_t operator()(const A& t) const noexcept {
        return (uint64_t(t[0])*1000003+t[1])*1000033+t[2];
    }
};
struct DFA{
    int m,ell,n;
    A total;
    vector<int> w;
    vector<vector<int>> row;
    vector<U> bad[2],future[2];
    vector<A> trans;
    unordered_map<A,int,Hash> canon;
    long long nodes=0,accepted=0,clpr=0,appr=0;
    Clock::time_point deadline;
    bool stop=false;
    DFA(int m,A sizes,int secs):m(m),ell(2*m+2),total(sizes){
        n=sizes[0]+sizes[1]+sizes[2]; w.resize(n);
        row.assign(n+1,vector<int>(n));trans.resize(2);
        deadline=Clock::now()+chrono::seconds(secs);
        for(int s=0;s<2;++s){
            int q=total[1-s]+total[2];
            if(q!=ell-1)continue;
            int lim=1<<q;bad[s].resize(lim);future[s].resize(q+1);
            for(int k=0;k<=q;++k)future[s][k]=(lim-1)^((1<<k)-1);
            for(int g=0;g<=q;++g){
                int r=g+1,mask=0;
                for(int sum:{ell+1,ell+2}){
                    int z=sum-r;
                    if(z>=1&&z<=ell&&z!=r)mask|=1<<(z-1-(z>r));
                }
                for(int h=0;h<lim;++h)if(!(h&mask))bad[s][h]|=1u<<g;
            }
        }
    }
    int visit(int p,A count,U gaps0,U gaps1,U red0,U red1){
        if((++nodes&65535)==0&&Clock::now()>deadline)stop=true;
        if(stop)return 0;
        U gaps[]={gaps0,gaps1},reds[]={red0,red1};
        for(int s=0;s<2;++s)if(!bad[s].empty()){
            int k=p-count[s];
            U can=reds[s]|(count[1-s]<total[1-s]?future[s][k]:0u);
            U illegal=bad[s][can];
            if((illegal&gaps[s]) ||
               (count[s]<total[s] && !((~illegal)&(((1u<<(ell))-1)&(~0u<<k))))){
                ++clpr;return 0;
            }
        }
        if(p==n){++accepted;return 1;}
        A children{};
        for(int a=0;a<3;++a)if(count[a]<total[a]){
            // Exact left-start inward DP for the new right endpoint.
            int col=1;
            bool fail=false;
            for(int i=p-1;i>=0;--i){
                row[p+1][i]=row[p][i];
                if(a+w[i]==1)continue;
                int L=1+col,R=1+max(1,row[p][i]);
                if(L>=ell){fail=true;break;}
                row[p+1][i]=max(row[p][i],L);
                col=max(col,R);
            }
            if(fail){++appr;continue;}
            row[p+1][p]=0;w[p]=a;
            U g0=gaps0,g1=gaps1,r0=red0,r1=red1;
            if(a==0){g0|=1u<<(p-count[0]);r1|=1u<<(p-count[1]);}
            if(a==1){g1|=1u<<(p-count[1]);r0|=1u<<(p-count[0]);}
            ++count[a];children[a]=visit(p+1,count,g0,g1,r0,r1);--count[a];
            if(stop)return 0;
        }
        if(children==A{})return 0;
        auto [it,ins]=canon.emplace(children,int(trans.size()));
        if(ins)trans.push_back(children);
        return it->second;
    }
};
int main(){
    for(int m:{6,7,8}){
        auto t=Clock::now();
        DFA d(m,{m,m,m+1},m==6?35:m==7?100:122);
        int root=d.visit(0,A{},0,0,0,0);
        cout<<"m "<<m<<" projection (X,Y,Z) = ("<<m<<","<<m<<","<<m+1
            <<"), only XY red; "<<(d.stop?"INCOMPLETE":"COMPLETE")
            <<" prefix visits "<<d.nodes<<" rejected by clique "<<d.clpr
            <<" by inward DP "<<d.appr<<" accepted words "<<d.accepted
            <<" minimized DFA states "<<d.trans.size()<<" root "<<root
            <<" time "<<chrono::duration<double>(Clock::now()-t).count()<<endl;
        if(!d.stop){
            vector<uint64_t> cnt(d.trans.size());cnt[1]=1;
            for(int i=2;i<int(cnt.size());++i)for(int z:d.trans[i])cnt[i]+=cnt[z];
            if(cnt[root]!=uint64_t(d.accepted))return 2;
            cout<<"accepted words by first symbol";
            for(int z:d.trans[root])cout<<" "<<cnt[z];
            cout<<endl;
        }
    }
}
'''
with tempfile.TemporaryDirectory() as d:
    exe = str(Path(d)/"proj")
    cc = shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-x","c++","-","-std=c++17","-O3","-o",exe],
                   input=src,text=True,check=True)
    subprocess.run([exe],check=True)
```
