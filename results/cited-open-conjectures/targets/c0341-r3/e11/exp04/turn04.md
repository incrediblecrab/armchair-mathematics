```python
import itertools as it
import shutil
import subprocess
import tempfile
from collections import defaultdict
from pathlib import Path
import networkx as nx

G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
L = (2,4,1,1,5,5,5,1,1,5,1,1,5,5,1,2,4,5,1,5,1,1,1,5,1,5,1,1,1,1)
eid = {e:i for i,e in enumerate(E)}
def edge(u,v):
    return eid[tuple(sorted((u,v)))]
B = [(v,a,b) for v in range(12) for a,b in it.combinations(sorted(G[v]),2) if G.has_edge(a,b)]
cycles = []
def search(p,d):
    for u in G[p[-1]]:
        h = d+L[edge(p[-1],u)]
        if u==p[0] and len(p)>=3 and p[1]<p[-1] and h<=7 and h%2:
            assert h==7
            cycles.append(tuple(p))
        elif u>p[0] and u not in p and h<7:
            search(p+[u],h)
for v in G:
    search([v],0)
cycles.sort()
assert len(cycles)==len(set(cycles))==34
C = [sum(1<<edge(c[i-1],v) for i,v in enumerate(c)) for c in cycles]
cross = []
for v,a,b in B:
    z=0
    for j,c in enumerate(cycles):
        if v in c:
            i=c.index(v)
            if len({a,b}&{c[i-1],c[(i+1)%len(c)]})==1:
                z|=1<<j
    cross.append(z)
full=(1<<len(C))-1
groups=defaultdict(lambda:[0]*5)
def census(v,r,f):
    groups[f][r]+=1
    if r<4:
        for j in range(v*5,60):
            census(j//5+1,r+1,f&~cross[j])
census(0,0,full)
items=sorted(groups.items(),key=lambda z:(next(i for i,c in enumerate(z[1]) if c),z[0]))
print("distinct residual cycle families:",len(items),
      "by split count:",[sum(c[r]>0 for _,c in items) for r in range(5)],flush=True)

# Count the complete labeled minimal-transversal enumeration, rather than
# merely visiting one representative of each coloring-support certificate.
# Components with disjoint original-path universes multiply. In a component,
# paths with identical incidence on its cycles are interchangeable, but a
# minimal transversal can use only one; retain their exact multiplicities.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;
using V=uint32_t;
using H=array<U,31>;
int nc;
V cycles[40],opts[40];
U adj[40],columns[30],cov[30];
int mult[30],ng;
H out;
unordered_map<U,H> memo;
int lo(U a){return __builtin_ctzll(a);}
int lv(V a){return __builtin_ctz(a);}
void branch(U unhit,U once,V avail,V sel,int d,U ways){
    if(!unhit){out[d]+=ways; return;}
    V best=0; int size=31;
    for(U t=unhit;t;t&=t-1){
        V a=avail&opts[lo(t)];
        int k=__builtin_popcount(a);
        if(k==0)return;
        if(k<size){size=k; best=a;}
    }
    // Disjoint branches according to the first chosen option of this cycle.
    while(best){
        V bit=best&-best; best^=bit; avail^=bit;
        int i=lv(bit); U c=cov[i], n1=(once&~c)|(unhit&c);
        bool ok=true;
        for(V t=sel;t;t&=t-1)
            if(!(cov[lv(t)]&n1)){ok=false;break;}
        if(ok)branch(unhit&~c,n1,avail,sel|bit,d+1,ways*mult[i]);
    }
}
H connected(U f){
    auto it=memo.find(f);
    if(it!=memo.end())return it->second;
    ng=0; fill(opts,opts+nc,0);
    for(int e=0;e<30;e++){
        U z=columns[e]&f;
        if(!z)continue;
        int j=0;
        while(j<ng && cov[j]!=z)j++;
        if(j==ng){
            ng++; cov[j]=z; mult[j]=0;
            for(U t=z;t;t&=t-1)opts[lo(t)]|=V(1)<<j;
        }
        mult[j]++;
    }
    out.fill(0);
    branch(f,0,(V(1)<<ng)-1,0,0,1);
    memo.emplace(f,out);
    return out;
}
H solve(U f){
    H h{}; h[0]=1;
    while(f){
        U todo=f&-f,p=todo;
        while(todo){
            int i=lo(todo); todo&=todo-1;
            U fresh=adj[i]&f&~p;
            todo|=fresh; p|=fresh;
        }
        f^=p;
        H b=connected(p), z{};
        for(int i=0;i<=30;i++)if(h[i])
            for(int j=0;j+i<=30;j++)if(b[j])
                z[i+j]+=h[i]*b[j];
        h=z;
    }
    return h;
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    cin>>nc;
    for(int i=0;i<nc;i++){
        cin>>cycles[i];
        for(int e=0;e<30;e++)if(cycles[i]&(V(1)<<e))columns[e]|=U(1)<<i;
    }
    for(int i=0;i<nc;i++)for(int j=0;j<nc;j++)
        if(cycles[i]&cycles[j])adj[i]|=U(1)<<j;
    int tests;cin>>tests;
    while(tests--){
        U f; cin>>f; H h=solve(f);
        for(int j=0;j<=30;j++){U expected;cin>>expected;assert(h[j]==expected);}
    }
    cout<<"Independent census agrees with all four prior sample histograms."<<endl;
    int q;cin>>q;
    H sum[5]{},mind[5]{};
    U seen[5]{};
    auto start=chrono::steady_clock::now();
    int k=0;
    for(;k<q;k++){
        if((k%64)==0 && chrono::duration<double>(chrono::steady_clock::now()-start).count()>240)break;
        U f; cin>>f; H h=solve(f);
        int d=0;while(d<=30 && !h[d])d++;assert(d<=30);
        for(int r=0;r<=4;r++){
            U w;cin>>w;
            seen[r]+=w;mind[r][d]+=w;
            for(int j=d;j<=30;j++)sum[r][j]+=w*h[j];
        }
    }
    cout<<"processed residual families "<<k<<"/"<<q<<", distinct connected factors "<<memo.size()<<endl;
    for(int r=0;r<=4;r++){
        U n=0; for(U v:sum[r])n+=v;
        cout<<"splits "<<r<<" configurations "<<seen[r]<<" labeled minimal repairs "<<n
            <<" | (stretch count:repairs)";
        for(int j=0;j<=30;j++)if(sum[r][j])cout<<" "<<j<<":"<<sum[r][j];
        cout<<" | (minimum stretches:configurations)";
        for(int j=0;j<=30;j++)if(mind[r][j])cout<<" "<<j<<":"<<mind[r][j];
        cout<<endl;
    }
}
'''
checks=[
    ([(11,4,10)],{7:3,8:226,9:1315,10:2654,11:2748,12:1000,13:247,14:15}),
    ([(1,0,8),(2,1,8)],{6:1,7:67,8:557,9:1031,10:634,11:152}),
    ([(3,2,9),(5,4,6),(7,8,9)],{5:4,6:68,7:244,8:272,9:336,10:304,11:96,12:80}),
    ([(4,3,10),(6,1,2),(7,0,11),(11,0,5)],{4:3,5:60,6:96,7:80,8:12}),
]
lines=[str(len(C))," ".join(map(str,C)),str(len(checks))]
for blocks,h in checks:
    f=full
    for b in blocks:
        f &= ~cross[B.index(b)]
    lines.append(" ".join(map(str,[f]+[h.get(i,0) for i in range(31)])))
lines.append(str(len(items)))
lines.extend(" ".join(map(str,[f,*c])) for f,c in items)
compiler=shutil.which("g++") or shutil.which("clang++")
if compiler:
    with tempfile.TemporaryDirectory() as td:
        path=Path(td)
        (path/"count.cpp").write_text(src)
        subprocess.run([compiler,"-std=c++17","-O3","-mpopcnt",str(path/"count.cpp"),"-o",str(path/"count")],check=True)
        subprocess.run([str(path/"count")],input="\n".join(lines)+"\n",text=True,check=True)
else:
    print("Native enumeration unavailable; only the distinct-residual census was run.")
```
