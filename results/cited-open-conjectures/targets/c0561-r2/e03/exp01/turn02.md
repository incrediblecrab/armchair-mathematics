```python
from pathlib import Path
from tempfile import mkdtemp
import shutil
import subprocess

out = Path(mkdtemp(prefix="sperner10-tree-"))
cpp = out / "search.cpp"
cpp.write_text(r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <queue>
#include <vector>
using namespace std;

using Clock = chrono::steady_clock;
using Bits = uint32_t;
const int N=1024, P=252;
int rankof[N], probes[P], fixedmask[N], fixedcount;
unsigned char tr[N][P];
Bits fixedtr[P];
vector<int> above[N], base;
Clock::time_point deadline;
ofstream cert;
bool expired=false;
long long visits=0, matched=0, cutW=0, cutTrace=0, coverCuts=0, frontier=0;
map<int,long long> frontierWidth, rootChoices, levelVisits;
vector<int> pathcode, bestpath;
int bestopen=-1;

int interval(int i,int r) {
    int a=0;
    for(int j=0;j<r;j++) a|=1<<((i+j)%10);
    return a;
}
bool cmp(int a,int b) { return (a&b)==a || (a&b)==b; }

struct Partition {
    bool live[N]={};
    int L[N],R[N],dist[N];
    vector<pair<int,int>> ends;
    explicit Partition(const vector<int>& v) {
        fill(L,L+N,-1); fill(R,R+N,-1);
        for(int a:v) live[a]=true;
        // A proper-subset matching partitions this induced poset into chains.
        for(int a:v) for(int b:above[a])
            if(live[b] && R[b]<0) {L[a]=b; R[b]=a; break;}
        for(;;) {
            queue<int> q;
            fill(dist,dist+N,-1);
            for(int a:v) if(L[a]<0) {dist[a]=0; q.push(a);}
            bool reach=false;
            while(!q.empty()) {
                int a=q.front(); q.pop();
                for(int b:above[a]) if(live[b]) {
                    int c=R[b];
                    if(c<0) reach=true;
                    else if(dist[c]<0) {dist[c]=dist[a]+1; q.push(c);}
                }
            }
            if(!reach) break;
            int k=0;
            for(int a:v) if(L[a]<0 && augment(a)) ++k;
            assert(k>0);
        }
        int covered=0;
        for(int a:v) if(R[a]<0) {
            int b=a; ++covered;
            while(L[b]>=0) {b=L[b]; ++covered;}
            ends.emplace_back(a,b);
        }
        assert(covered==(int)v.size());
    }
    bool augment(int a) {
        for(int b:above[a]) if(live[b]) {
            int c=R[b];
            if(c<0 || (dist[c]==dist[a]+1 && augment(c))) {
                L[a]=b; R[b]=a; return true;
            }
        }
        dist[a]=-1; return false;
    }
};

struct Branch {int t,lost,central;};
// Prefix tree tags: W=chain-width leaf; X=frontier; S=split, with
// children in displayed order; C=branch cut by the parent's chain cover.
// Every non-realized trace choice occurs once at S, even if already cut.
bool search(const vector<int>& v,int d,int limit) {
    ++visits; ++levelVisits[d];
    if(expired || Clock::now()>=deadline) {
        expired=true; cert<<"X\n"; ++frontier; return false;
    }
    Partition part(v); ++matched;
    int w=fixedcount+part.ends.size();
    if(w<211) {++cutW; cert<<"W "<<w<<"\n"; return true;}
    if(d==limit) {
        ++frontier; ++frontierWidth[w]; cert<<"X\n";
        if(w>bestopen) {bestopen=w; bestpath=pathcode;}
        return false;
    }
    array<Bits,P> present;
    copy(fixedtr,fixedtr+P,present.begin());
    unsigned short middle[P][32]={}, trapped[P][32]={};
    for(int a:v) for(int p=0;p<P;p++) {
        int t=tr[a][p];
        present[p]|=(Bits(1)<<t);
        if(rankof[a]==5) ++middle[p][t];
    }
    // A chain disappears in its entirety if its two endpoints have
    // the same trace and that trace is declared missing.
    for(auto ab:part.ends) for(int p=0;p<P;p++)
        if(tr[ab.first][p]==tr[ab.second][p])
            ++trapped[p][tr[ab.first][p]];
    int best=-1;
    array<int,5> bestscore={100,100,100,10000000,10000000};
    vector<Branch> branches;
    for(int p=0;p<P;p++) {
        if(present[p]!=~Bits(0)) continue;
        vector<Branch> bs;
        int valid=0, minmid=100, minloss=100, cost=0, chaincost=0;
        for(int t=0;t<32;t++) if(!(fixedtr[p]&(Bits(1)<<t))) {
            int l=trapped[p][t], m=middle[p][t];
            bs.push_back({t,l,m});
            if(w-l>=211) {
                ++valid; minmid=min(minmid,m); minloss=min(minloss,l);
                cost+=1024>>min(10,m);
                chaincost+=1024>>min(10,l);
            }
        }
        // Only the choice of pivot is heuristic. No central-rank
        // count is ever used to certify a branch as infeasible.
        array<int,5> score={valid,-minmid,-minloss,cost,chaincost};
        if(score<bestscore) {bestscore=score; best=p; branches=move(bs);}
    }
    if(best<0) {
        // The entire surviving pool has VCdim <= 4. Recover a maximum
        // antichain by alternating reachability in the matching graph.
        bool zl[N]={},zr[N]={}; queue<int> q;
        for(int a:v) if(part.L[a]<0){q.push(a); zl[a]=true;}
        while(!q.empty()) {
            int a=q.front();q.pop();
            for(int b:above[a]) if(part.live[b] && b!=part.L[a] && !zr[b]){
                zr[b]=true;
                int c=part.R[b];
                if(c>=0 && !zl[c]) {zl[c]=true;q.push(c);}
            }
        }
        vector<int> f=base;
        for(int a:v) if(zl[a]&&!zr[a]) f.push_back(a);
        assert((int)f.size()==w); f.resize(211);
        for(int i=0;i<211;i++) for(int j=0;j<i;j++) assert(!cmp(f[i],f[j]));
        cout<<"WITNESS"; for(int a:f)cout<<" "<<a; cout<<"\nTRACE_BITMAPS";
        for(int p=0;p<P;p++) {
            Bits mask=0; for(int a:f) mask|=Bits(1)<<tr[a][p];
            assert(mask!=~Bits(0)); cout<<" "<<probes[p]<<":"<<mask;
        }
        cout<<endl; exit(0);
    }
    sort(branches.begin(),branches.end(),[](Branch a,Branch b){
        if(a.central!=b.central) return a.central>b.central;
        if(a.lost!=b.lost) return a.lost>b.lost;
        return a.t<b.t;
    });
    if(!d) {
        cout<<"root probe "<<probes[best]<<" width "<<w<<" alternatives "
            <<branches.size()<<"\n";
    }
    bool all=true;
    if(bestscore[0]==0) ++cutTrace;
    cert<<"S "<<probes[best]<<" "<<branches.size()<<"\n";
    for(auto b:branches) {
        cert<<b.t<<" ";
        if(w-b.lost<211) {cert<<"C "<<w-b.lost<<"\n"; ++coverCuts; continue;}
        vector<int> remaining;
        for(int a:v) if(tr[a][best]!=b.t) remaining.push_back(a);
        assert(remaining.size()<v.size());
        pathcode.push_back(32*probes[best]+b.t);
        bool closed=search(remaining,d+1,limit);
        pathcode.pop_back();
        if(!closed) all=false;
        if(!d) ++rootChoices[closed?1:0];
    }
    return all;
}

int main(int argc,char** argv){
    int h=atoi(argv[1]), depth=atoi(argv[2]), sec=atoi(argv[3]);
    cert.open(argv[4]); cert<<"H "<<h<<"\n";
    int np=0;
    for(int a=0;a<N;a++){rankof[a]=__builtin_popcount((unsigned)a); if(rankof[a]==5)probes[np++]=a;}
    assert(np==P);
    for(int a=0;a<N;a++) for(int p=0;p<P;p++){
        int t=0,j=0;
        for(int i=0;i<10;i++)if(probes[p]&(1<<i)){if(a&(1<<i))t|=1<<j;++j;}
        tr[a][p]=t;
    }
    for(int i=0;i<9;i++)base.push_back(interval(i,i<h?4:5));
    fixedcount=base.size();
    for(int a:base)for(int p=0;p<P;p++)fixedtr[p]|=Bits(1)<<tr[a][p];
    vector<int> v;
    for(int a=0;a<N;a++){
        bool ok=true; for(int b:base)if(cmp(a,b))ok=false;
        if(ok)v.push_back(a);
    }
    for(int a:v){
        for(int b:v)if(a!=b && (a&b)==a)above[a].push_back(b);
        sort(above[a].begin(),above[a].end(),[](int b,int c){
            return rankof[b]!=rankof[c]?rankof[b]<rankof[c]:b<c;
        });
    }
    deadline=Clock::now()+chrono::seconds(sec);
    bool closed=search(v,0,depth); cert.close();
    cout<<"h="<<h<<" depth="<<depth<<" result="<<(closed?"UNSAT":"OPEN")
        <<" expired="<<expired<<" matchings="<<matched<<" width_leaves="<<cutW
        <<" entire_pivot_cuts="<<cutTrace<<" individual_chain_cuts="<<coverCuts
        <<" unresolved_leaves="<<frontier<<"\nvisits by depth:";
    for(auto x:levelVisits)cout<<" "<<x.first<<":"<<x.second;
    cout<<"\ncompleted frontier width histogram:";
    for(auto x:frontierWidth)cout<<" "<<x.first<<":"<<x.second;
    cout<<"\nfully excluded root alternatives="<<rootChoices[1]
        <<"; largest frontier width="<<bestopen<<"; path (probe:packed_missing_trace)";
    for(int x:bestpath)cout<<" "<<x/32<<":"<<x%32;
    cout<<endl;
}
''')
compiler = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
assert compiler, "No C++ compiler for accelerated exact branching"
exe = out / "search"
subprocess.run([compiler, "-O3", "-std=c++17", str(cpp), "-o", str(exe)], check=True)
print("Reproducible search and replay trees:", out, flush=True)
for h in (3, 2, 1, 0):
    cert = out / f"h{h}.tree"
    subprocess.run([str(exe), str(h), "4", "55", str(cert)], check=True)
    print("tree bytes", cert.stat().st_size, flush=True)
```
