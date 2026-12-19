```python
import itertools as it
import shutil
import subprocess
import tempfile
from pathlib import Path
import numpy as np

# Every full word restricts to an ordering of the red clique on labels
# 0,3,5. Starting from that anchor, insert remaining copies of each label
# in left-to-right order. A gap ruled out by a red path stays ruled out
# in every refinement of that gap.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <numeric>
#include <vector>
using namespace std;
using U = uint32_t;
using W = array<int,21>;
using M = array<U,8>;
const int wt[8]={2,3,2,3,2,3,2,3};
long long nodes=0, checks=0, leaves=0;
bool expired=false,hit=false;
chrono::steady_clock::time_point deadline;

bool bad(const W& w,int n) {
    ++checks;
    M pos{};
    for(int i=0;i<n;++i) pos[w[i]] |= 1u<<i;
    U e[21],l[21],r[21],red[8];
    for(int x=0;x<8;++x)
        red[x]=~(pos[(x+1)%8]|pos[(x+7)%8]|pos[(x+4)%8]) & ((1u<<n)-1);
    for(int i=0;i<n;++i)
        l[i]=r[i]=e[i]=red[w[i]] & (~0u<<(i+1));
    // At k=2, both orientations have precisely the red endpoint pairs.
    // l[i] and r[i] hold possible right extremes with left extreme i.
    for(int k=3;k<=9;++k){
        U tail=r[n-k+1],any=0;
        for(int i=n-k;i>=0;--i){
            U od=l[i],orr=r[i];
            l[i]=e[i]&tail;
            r[i]=e[i]&((od | (0u-od))<<1);
            tail |= orr;
            any |= l[i]|r[i];
        }
        if(!any) return false;
    }
    return true;
}
W add(const W& w,int n,int p,int x){
    W v=w;
    for(int i=n;i>p;--i) v[i]=v[i-1];
    v[p]=x;
    return v;
}
U refine(U mask,int p){
    U low=(1u<<p)-1;
    return (mask&low)|((mask&~low)<<1)|(mask&(1u<<p));
}
void dfs(const W& w,int n,array<int,8> left,M dom){
    if(hit||expired)return;
    ++nodes;
    if((nodes&2047)==0 && chrono::steady_clock::now()>=deadline){
        expired=true;return;
    }
    if(n==20){
        ++leaves;hit=true;
        printf("CANDIDATE ");
        for(int i=0;i<n;++i)printf("%d",w[i]);
        puts("");fflush(stdout);return;
    }
    array<int,8> seq;
    iota(seq.begin(),seq.end(),0);
    sort(seq.begin(),seq.end(),[&](int x,int y){
        int a=left[x]?__builtin_popcount(dom[x]):100;
        int b=left[y]?__builtin_popcount(dom[y]):100;
        return a<b;
    });
    int pick=-1,small=100;
    for(int x:seq){
        if(!left[x])break;
        U good=0;
        for(U d=dom[x];d;d&=d-1){
            int p=__builtin_ctz(d);
            if(!bad(add(w,n,p,x),n+1))good |= 1u<<p;
        }
        if(!good)return;
        dom[x]=good;
        int sz=__builtin_popcount(good);
        if(sz<small || (sz==small && left[x]>left[pick])){
            pick=x;small=sz;
        }
    }
    --left[pick];
    for(U d=dom[pick];d && !expired && !hit;d&=d-1){
        int p=__builtin_ctz(d);
        M next=dom;
        for(int x=0;x<8;++x)if(left[x])next[x]=refine(dom[x],p);
        next[pick] &= (~0u<<(p+1));
        dfs(add(w,n,p,pick),n+1,left,next);
    }
}
int main(){
    deadline=chrono::steady_clock::now()+chrono::seconds(245);
    vector<int>a={0,0,3,3,3,5,5,5};
    vector<pair<vector<int>,int>> anchors;
    do{
        vector<vector<int>> orb={a,a,a,a};
        for(int h=0;h<4;++h){
            if(h&1)reverse(orb[h].begin(),orb[h].end());
            if(h&2)for(int &x:orb[h])x=(8-x)%8;
        }
        sort(orb.begin(),orb.end());
        if(a==orb.front()){
            int m=unique(orb.begin(),orb.end())-orb.begin();
            anchors.push_back({a,m});
        }
    }while(next_permutation(a.begin(),a.end()));
    int total=0,done=0,covered=0;
    for(auto &entry:anchors)total+=entry.second;
    printf("anchor orbits %d, anchor orders %d\n",(int)anchors.size(),total);
    // Interleave clustered and nonclustered anchors if the budget expires.
    for(int t=0;t<(int)anchors.size();++t){
        auto &entry=anchors[(t%2)?anchors.size()-1-t/2:t/2];
        W w{};copy(entry.first.begin(),entry.first.end(),w.begin());
        array<int,8> left;copy(wt,wt+8,left.begin());
        for(int x:entry.first)--left[x];
        M dom;dom.fill((1u<<9)-1);
        dfs(w,8,left,dom);
        if(expired||hit)break;
        ++done;covered+=entry.second;
        if(done%20==0){
            printf("completed %d orbits, %d orders, %lld nodes\n",done,covered,nodes);
            fflush(stdout);
        }
    }
    printf("completed %d/%d orbits, %d/%d anchor orders; nodes %lld, exact gap checks %lld, full avoiding words found %lld, timed out %d\n",
           done,(int)anchors.size(),covered,total,nodes,checks,leaves,(int)expired);
}
'''
compiler = next((p for x in ("c++","g++","clang++") if (p:=shutil.which(x))),None)
if compiler:
    with tempfile.TemporaryDirectory() as td:
        p = Path(td)/"test.cpp"
        p.write_text(src)
        exe = str(Path(td)/"test")
        subprocess.run([compiler,"-O3","-std=c++17",str(p),"-o",exe],check=True)
        ans = subprocess.run([exe],capture_output=True,text=True,check=True)
        print(ans.stdout,flush=True)
        for line in ans.stdout.splitlines():
            if line.startswith("CANDIDATE "):
                w = list(map(int,line.split()[1]))
                p9 = [0,8,1,7,2,6,3,5,4]
                def blue(x,y): return (x-y)%8 in (1,4,7)
                def count(p):
                    return sum(all(not blue(s[i],s[j]) for i,j in zip(p,p[1:]))
                               for s in it.combinations(w,9))
                c = count(p9),count([8-i for i in p9])
                tri = sum(all(blue(x,y) for x,y in it.combinations(s,2))
                          for s in it.combinations(w,3))
                print("Independent subset certificate (direct,reflected,blue triangles):",*c,tri)
                assert [w.count(i) for i in range(8)]==[2,3]*4 and (*c,tri)==(0,0,0)
else:
    # Numpy fallback: exact projection obstruction on all five-label
    # subwords with weights 2,3,3,2,2, without a run limit.
    w = np.array(sorted(set(it.permutations((0,0,3,3,3,5,5,5)))),dtype=np.uint8)
    for x in (2,6):
        result = []
        n = w.shape[1]+2
        for i,j in it.combinations(range(n),2):
            for chunk in np.array_split(w,max(1,(len(w)+4095)//4096)):
                v = np.full((len(chunk),n),x,dtype=np.uint8)
                v[:,[k for k in range(n) if k not in (i,j)]]=chunk
                L=np.ones_like(v)
                R=L.copy()
                ok=np.ones(len(v),dtype=bool)
                for g in range(1,n):
                    z=(v[:,:-g]-v[:,g:])%8
                    e=(z!=1)&(z!=4)&(z!=7)
                    l,r=L[:,:-1],R[:,1:]
                    L,R=np.maximum(l,e*(1+r)),np.maximum(r,e*(1+l))
                    ok &= (L[:,-1]<9)&(R[:,0]<9)
                result.append(v[ok])
        w=np.concatenate(result)
        print("Unrestricted avoiding projection orders after adding label",x,":",len(w),flush=True)
```
