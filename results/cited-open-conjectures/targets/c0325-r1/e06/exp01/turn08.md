```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil

# Exact allowable-sequence search, independent of the preceding SAT encoding.
# Put G+p at infinity, start the sweep immediately after direction p, and
# label the remaining wires 0,...,N-1 in their initial order. A block can
# reverse only if its labels are increasing: no pair may cross twice.
src = r'''
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using Clock=chrono::steady_clock;
using Word=array<int,13>;
struct Move{int anchor; vector<pair<int,int>> spans;};
int a,b,m,n,red,all,limit;
uint64_t nodes,hits,leaves,anchorMoves,ordinaryMoves;
vector<uint64_t> memo(1<<20,UINT64_MAX);
vector<Move> path;
bool timeoutFlag;
Clock::time_point deadline;

bool finalWord(const Word&w){
    // End relative to start is a reversal of p-classes, preserving order
    // inside each class. Each class must be a monochromatic initial interval.
    int hi=n;
    for(int i=0;i<n;){
        int j=i+1;
        while(j<n && w[j-1]<w[j])++j;
        if(w[i]!=hi-(j-i))return false;
        for(int k=i;k<j;k++)
            if(w[k]!=w[i]+k-i || (((red>>w[k])^(red>>w[i]))&1))return false;
        hi=w[i];i=j;
    }
    return true;
}
bool dfs(const Word&,int,int);
bool anchor(const Word&w,int h,int unsafe,int pos,bool bad,int newUnsafe,
            vector<pair<int,int>>& spans){
    if(timeoutFlag)return false;
    if(pos==n){
        if(!bad)return false;
        Word v=w;
        for(auto [i,j]:spans)reverse(v.begin()+i,v.begin()+j);
        ++anchorMoves;
        path.push_back({1,spans});
        if(dfs(v,h-1,unsafe|newUnsafe))return true;
        path.pop_back();
        return false;
    }
    int rr=0,bb=0;
    for(int j=pos;j<n && (j==pos||w[j-1]<w[j]);++j){
        int bit=1<<w[j];
        if(red&bit)rr|=bit;else bb|=bit;
        if(rr && popcount((unsigned)bb)>1)break;
        if(rr && !bb)continue;
        if(j>pos)spans.emplace_back(pos,j+1);
        // At g every finite red must share its crossing with exactly one
        // blue. A blue meeting a finite red there also meets g, hence is
        // unsafe. A blue-only multiple crossing witnesses unsafety of g.
        if(anchor(w,h,unsafe,j+1,bad||(!rr&&j>pos),newUnsafe|(rr?bb:0),spans))
            return true;
        if(j>pos)spans.pop_back();
    }
    return false;
}
bool dfs(const Word&w,int h,int unsafe){
    if(timeoutFlag)return false;
    uint64_t key=0;
    for(int i=0;i<n;i++)key=(key<<4)|w[i];
    key=(key<<(n+3))|((uint64_t)unsafe<<3)|h;
    uint64_t u=key^(key>>30);u*=UINT64_C(0xbf58476d1ce4e5b9);
    u^=u>>27;u*=UINT64_C(0x94d049bb133111eb);u^=u>>31;
    size_t slot=u&(memo.size()-1);
    // Exact equality only. Replacement on collision can cost time, never
    // creates a false exclusion. All moves increase the inversion count.
    if(memo[slot]==key){++hits;return false;}
    if((++nodes&4095)==0 && Clock::now()>deadline){timeoutFlag=true;return false;}
    memo[slot]=key;
    int count[13]={},total=0;
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)
        if(w[i]<w[j] && (((red>>w[i])^(red>>w[j]))&1)){
            count[w[i]]++;count[w[j]]++;total++;
        }
    for(int i=0;i<n;i++){
        if((red>>i)&1){
            if(count[i]<h+(((unsafe>>i)&1)?0:2))return false;
        }else if(!((unsafe>>i)&1) && count[i]<(h?1:2))return false;
    }
    if(!total){
        ++leaves;return h==0 && unsafe==all && finalWord(w);
    }
    if(h){
        vector<pair<int,int>> spans;
        if(anchor(w,h,unsafe,0,false,0,spans))return true;
    }
    if(total==h*(a-m))return false;
    for(int i=0;i<n;i++){
        int rr=0,bb=0;
        for(int j=i;j<n && (j==i||w[j-1]<w[j]);j++){
            int bit=1<<w[j];
            if(red&bit)rr|=bit;else bb|=bit;
            int cr=popcount((unsigned)rr),cb=popcount((unsigned)bb);
            if(cr>1 && cb>1)break;
            if(!cr || !cb)continue;
            int newUnsafe=unsafe|(cr>1?bb:0)|(cb>1?rr:0);
            bool enough=true;
            for(int k=i;k<=j;k++)if((red>>w[k])&1)
                if(count[w[k]]-cb<h+(((newUnsafe>>w[k])&1)?0:2)){enough=false;break;}
            if(!enough)continue;
            Word v=w;reverse(v.begin()+i,v.begin()+j+1);
            ++ordinaryMoves;path.push_back({0,{{i,j+1}}});
            if(dfs(v,h,newUnsafe))return true;
            path.pop_back();
            if(timeoutFlag)return false;
        }
    }
    return false;
}
int main(int argc,char**argv){
    a=atoi(argv[1]);b=atoi(argv[2]);m=atoi(argv[3]);
    int ms=atoi(argv[4]),wall=atoi(argv[5]); n=a+b-m;all=(1<<n)-1;
    auto stop=Clock::now()+chrono::milliseconds(wall);
    int possible=0,done=0,unknown=0,sat=0;
    uint64_t nn=0,hh=0,ll=0,am=0,om=0;
    vector<int> unfinished;
    Word w{};for(int i=0;i<n;i++)w[i]=i;
    for(int mask=0;mask<=all;mask++){
        if(popcount((unsigned)mask)!=a-m)continue;
        int rev=0;for(int i=0;i<n;i++)rev=(rev<<1)|((mask>>i)&1);
        if(mask>rev)continue; // reversing vertical order preserves all switches
        ++possible;
        if(Clock::now()>=stop){unfinished.push_back(mask);continue;}
        red=mask;deadline=min(stop,Clock::now()+chrono::milliseconds(ms));
        nodes=hits=leaves=anchorMoves=ordinaryMoves=0;timeoutFlag=false;
        fill(memo.begin(),memo.end(),UINT64_MAX);path.clear();
        bool found=dfs(w,m,0);
        nn+=nodes;hh+=hits;ll+=leaves;am+=anchorMoves;om+=ordinaryMoves;
        if(found){
            ++sat;
            cout<<"SAT redmask "<<red<<" layers:";
            for(const auto& move:path){
                cout<<" "<<(move.anchor?"G":"L")<<"[";
                for(auto [l,r]:move.spans)cout<<l<<":"<<r<<",";
                cout<<"]";
            }
            cout<<endl;break;
        }
        if(timeoutFlag){++unknown;unfinished.push_back(mask);}else ++done;
    }
    cout<<"a,b,m "<<a<<","<<b<<","<<m<<" initial reversal-orbits "<<possible
        <<" UNSAT "<<done<<" SAT "<<sat<<" interrupted "<<unknown
        <<" not started "<<(unfinished.size()-unknown)<<" visited/cache/pruned-to-end "
        <<nn<<"/"<<hh<<"/"<<ll<<" transitions anchor/ordinary "<<am<<"/"<<om<<endl;
    if(!unfinished.empty()){cout<<"remaining masks:";for(int v:unfinished)cout<<" "<<v;cout<<endl;}
}
'''
with TemporaryDirectory() as d:
    p=Path(d)/"wiring.cpp"; exe=Path(d)/"wiring"
    p.write_text(src)
    cc=shutil.which("g++") or shutil.which("clang++")
    if not cc: raise RuntimeError("C++20 compiler unavailable")
    subprocess.run([cc,"-std=c++20","-O3",str(p),"-o",str(exe)],check=True)
    for a,b,m,ms,wall in [(9,8,6,900,18000),(8,9,6,900,18000),
                           (9,8,5,700,105000),(8,9,5,800,105000)]:
        subprocess.run([str(exe),*map(str,(a,b,m,ms,wall))],check=True)
```
