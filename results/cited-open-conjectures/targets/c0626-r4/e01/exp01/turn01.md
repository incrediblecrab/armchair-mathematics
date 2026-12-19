```python
import os, shutil, subprocess, tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
struct Mark { int v,a; };
struct State { int v,a,l; };
int r,n,T;
bool ok[10][4][256], found, timed;
vector<Mark> marks, path, nearpath;
vector<unsigned long long> nodes;
chrono::steady_clock::time_point starttime;
int pc(int x){return __builtin_popcount((unsigned)x);}
void dfs(const vector<int>& cand,const vector<State>& subs,int cuts){
    int p=path.size();
    ++nodes[p];
    if(p==n-1 && nearpath.empty()) nearpath=path;
    if(p==n){found=true; return;}
    if((nodes[p]&65535)==0 &&
       chrono::duration<double>(chrono::steady_clock::now()-starttime).count()>110){
        timed=true;return;
    }
    for(int i=0;i<(int)cand.size();i++){
        auto g=marks[cand[i]];
        // Within each indistinguishable coordinate block, use the lowest bits first.
        int rises=(g.v>>1)&~g.v;
        if(rises&~cuts)continue;
        if(!p && ((pc(g.v)%2==0 && g.v!=0) || g.a>1))continue;
        path.push_back(g);
        if(p+1==n){++nodes[n];found=true;return;}
        vector<State> plus;
        plus.reserve(subs.size());
        for(auto s:subs)plus.push_back({s.v^g.v,(s.a+g.a)&3,s.l+1});
        vector<int> nc;
        for(int j=i;j<(int)cand.size();j++){
            auto z=marks[cand[j]]; bool keep=true;
            for(auto s:plus)if(!ok[s.l+1][(s.a+z.a)&3][s.v^z.v]){
                keep=false;break;
            }
            if(keep)nc.push_back(cand[j]);
        }
        if(!nc.empty()){
            vector<State> ns=subs;
            ns.insert(ns.end(),plus.begin(),plus.end());
            dfs(nc,ns,cuts|(g.v^(g.v>>1)));
            if(found||timed)return;
        }else if(p+1==n-1 && nearpath.empty())nearpath=path;
        path.pop_back();
    }
}
void show(const char* label,const vector<Mark>& a){
    printf("%s",label);for(auto g:a)printf(" (%d,%d)",g.v,g.a);puts("");
}
int main(){
    for(r=8;r>=7;--r){
        n=15-r+(r==7?0:0);T=12; // seven marks for r=8, eight for r=7
        marks.clear();path.clear();nearpath.clear();nodes.assign(n+1,0);
        timed=found=false;starttime=chrono::steady_clock::now();
        for(int l=0;l<=n;l++)for(int a=0;a<4;a++)for(int v=0;v<(1<<r);v++){
            int w=pc(v),b=T-l-w;
            ok[l][a][v]=!(b>=0 && !(b&1) && b/2<=r-w && ((-a-b/2)&3)<=w);
        }
        vector<int> cand;
        for(int par=0;par<2;par++)for(int a=0;a<4;a++)for(int v=0;v<(1<<r);v++)
            if((pc(v)&1)==par && ok[1][a][v]){
                cand.push_back(marks.size());marks.push_back({v,a});
            }
        dfs(cand,{{0,0,0}},0);
        printf("r=%d required_length=%d status=%s nodes_with_extensions_by_depth:",
               r,2*r+n,found?"WITNESS":timed?"PARTIAL":"EXHAUSTED");
        for(auto x:nodes)printf(" %llu",x);
        puts("");
        if(found)show("witness v,a:",path);
        if(!nearpath.empty())show("one-short v,a:",nearpath);
        fflush(stdout);
    }
}
'''
cc = shutil.which("g++") or shutil.which("clang++")
if cc:
    with tempfile.TemporaryDirectory() as d:
        p = Path(d)
        (p/"s.cpp").write_text(src)
        subprocess.run([cc,"-std=c++17","-O3",str(p/"s.cpp"),"-o",str(p/"s")],check=True)
        subprocess.run([str(p/"s")],check=True,timeout=245)
else:
    from itertools import combinations_with_replacement
    for r,n in [(8,7),(7,8)]:
        # Exhaust the two-binary-vector slice, allowing every height on both vectors.
        # Row permutations classify a pair by its two weights and overlap.
        def extend(P):
            if len(P)==n: return P
            lo=P[-1] if P else 0
            for j in range(lo,8):
                if all(ok[l+1][(a+j%4)%4][v^V[j//4]]
                       for l,a,v in sums[len(P)]):
                    prev=sums[len(P)]
                    sums[len(P)+1]=prev+[(l+1,(a+j%4)%4,v^V[j//4]) for l,a,v in prev]
                    ans=extend(P+(j,))
                    if ans:return ans
        ok=[[[not ((b:=12-l-(w:=v.bit_count()))>=0 and b%2==0
                   and b//2<=r-w and (-a-b//2)%4<=w) for v in range(1<<r)]
             for a in range(4)] for l in range(n+1)]
        tested=0
        for w,z in combinations_with_replacement(range(r+1),2):
            for t in range(max(0,w+z-r),w+1):
                V=((1<<w)-1,(1<<t)-1 | (((1<<(z-t))-1)<<w))
                sums={0:[(0,0,0)]}
                ans=extend(())
                tested+=1
                if ans:break
            if ans:break
        print("two-vector slice:",r,tested,"witness",None if not ans else
              [(V[j//4],j%4) for j in ans])
```
