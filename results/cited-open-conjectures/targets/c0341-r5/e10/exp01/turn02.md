```python
from pathlib import Path
import pickle, shutil, subprocess, sys
w = Path("/tmp/six9_115ssm4m")
sys.path.insert(0,str(w))
from cores import incidence
gs = pickle.loads((w/"cores.pkl").read_bytes())

def automorphisms(g):
    m = sum(map(len,g))//2
    perms = set()
    for fs in (g,tuple(f[::-1] for f in g)):
        owner = {d:i for i,f in enumerate(fs) for d in f}
        word = {d:f[j:]+f[:j] for f in fs for j,d in enumerate(f)}
        for start in fs[0]:
            seen, names, queue, parts = {0},{},[start],[]
            for head in queue:
                part = []
                for d in word[head]:
                    if d not in names:
                        t = len(names)//2+1
                        names[d],names[-d] = t,-t
                        h = owner[-d]
                        if h not in seen:
                            seen.add(h)
                            queue.append(-d)
                    part.append(names[d])
                parts.append(tuple(part))
            if tuple(parts)==g:
                perms.add(tuple(abs(names[d])-1 for d in range(1,m+1)))
    assert tuple(range(m)) in perms
    return sorted(perms)

with (w/"inc.txt").open("w") as out:
    print(len(gs),file=out)
    for g in gs:
        o,n = incidence(g)
        face = {d:i for i,f in enumerate(g) for d in f}
        m = len(face)//2
        ps = automorphisms(g)
        print(m,len(ps),file=out)
        for e in range(1,m+1):
            print(face[e],face[-e],o[e],o[-e],file=out)
        for p in ps:
            print(*p,file=out)

code = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
using P = array<int,15>;
int idx,m,np,U[15],V[15],X[15],Y[15],deg[7],D[7],L[15];
vector<P> perms;
vector<int> cuts;
ofstream out("disks.bin",ios::binary);
long long complete,orbits,simple,valid;
long long by[16],byrim[5];

void visit(){
    ++complete;
    for(const P &p:perms){
        for(int e=0;e<m;e++){
            if(L[e]<L[p[e]]) break;
            if(L[e]>L[p[e]]) return;
        }
    }
    ++orbits;
    for(int e=0;e<m;e++) if(L[e]==1)
        for(int j=0;j<e;j++) if(L[j]==1 && X[e]==X[j] && Y[e]==Y[j]) return;
    ++simple;
    for(int mask:cuts){
        int sum=0;
        for(int z=mask;z && sum<9;z&=z-1) sum+=L[__builtin_ctz(z)];
        if(sum<9) return;
    }
    ++valid; ++by[m]; ++byrim[deg[0]];
    unsigned char rec[17]={};
    rec[0]=idx&255; rec[1]=idx>>8;
    for(int e=0;e<m;e++) rec[2+e]=L[e];
    out.write(reinterpret_cast<char*>(rec),17);
}
void solve(){
    int f=-1,best=100000;
    array<int,7> free{};
    for(int e=0;e<m;e++) if(!L[e]){free[U[e]]++; free[V[e]]++;}
    for(int i=0;i<7;i++){
        if(D[i]<0 || (!free[i] && D[i])) return;
        if(!free[i])continue;
        int cost=1;
        for(int j=1;j<free[i];j++)cost=cost*(D[i]+j)/j;
        if(cost<best){f=i;best=cost;}
    }
    if(f<0){visit();return;}
    int e=-1,cap=100;
    for(int j=0;j<m;j++)if(!L[j] && (U[j]==f||V[j]==f)){
        int t=U[j]+V[j]-f;
        if(D[t]<cap){e=j;cap=D[t];}
    }
    int t=U[e]+V[e]-f, hi=min(D[f],D[t]),lo=0;
    if(free[f]==1)lo=D[f];
    if(free[t]==1)lo=max(lo,D[t]);
    for(int z=lo;z<=hi;z++){
        D[f]-=z; D[t]-=z; L[e]=z+1;
        solve();
        D[f]+=z; D[t]+=z; L[e]=0;
    }
}
int main(){
    ifstream in("inc.txt");
    int n; in>>n; assert(in && out);
    for(idx=0;idx<n;idx++){
        in>>m>>np; fill(deg,deg+7,0);
        for(int e=0;e<m;e++){
            in>>U[e]>>V[e]>>X[e]>>Y[e];
            assert(U[e]!=V[e] && X[e]!=Y[e]);
            if(X[e]>Y[e])swap(X[e],Y[e]);
            deg[U[e]]++;deg[V[e]]++;
        }
        perms.resize(np);
        for(auto &p:perms)for(int e=0;e<m;e++)in>>p[e];
        assert(in);
        for(int i=0;i<7;i++)D[i]=(i?9:4)-deg[i];
        cuts.clear();
        // Shores exclude the exterior; singleton inner shores already have length nine.
        for(int s=2;s<128;s+=2)if(__builtin_popcount(s)==3||__builtin_popcount(s)==5){
            int mask=0;
            for(int e=0;e<m;e++)if(((s>>U[e])^(s>>V[e]))&1)mask|=1<<e;
            cuts.push_back(mask);
        }
        solve();
    }
    out.close(); assert(out);
    cout<<"raw positive solutions "<<complete<<", length orbits "<<orbits
        <<", simple "<<simple<<", simple and odd-girth nine "<<valid<<"\n";
    for(int i=7;i<=15;i++)cout<<"core edges "<<i<<": "<<by[i]<<"\n";
    for(int i=2;i<=4;i++)cout<<"core rim length "<<i<<": "<<byrim[i]<<"\n";
}
'''
(w/"lengths.cpp").write_text(code)
cc = shutil.which("g++") or shutil.which("clang++")
assert cc, "no C++ compiler"
subprocess.run([cc,"-std=c++17","-O2","lengths.cpp","-o","lengths"],cwd=w,check=True)
subprocess.run([str(w/"lengths")],cwd=w,check=True)
print("stored bytes",(w/"disks.bin").stat().st_size)
```
