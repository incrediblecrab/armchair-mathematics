```python
# Remove the orbit-numbering ambiguity: enumerate every rotation-maximal
# 60-edge seed, not just independently rediscovered examples of weight 66.
import itertools, os, shutil, subprocess, tempfile, time
from pathlib import Path
import networkx as nx

def edge(u,v): return (min(u,v),max(u,v))
B=nx.icosahedral_graph()
be=sorted(edge(a,b) for a,b in B.edges())
mid={e:12+i for i,e in enumerate(be)}
me=set()
for (a,b),c in mid.items(): me.update((edge(a,c),edge(b,c)))
for a,b,c in itertools.combinations(range(12),3):
    if (a,b) in mid and (a,c) in mid and (b,c) in mid:
        x,y,z=mid[a,b],mid[a,c],mid[b,c]
        me.update((edge(x,y),edge(y,z),edge(x,z)))
me=sorted(me)
t=(1,5,4,10,7,0,11,2,6,3,9,8)
def lift(t): return tuple(t)+tuple(mid[edge(t[a],t[b])] for a,b in be)
def image(f,e): return edge(f[e[0]],f[e[1]])
r=lift(t)
oo=sorted({tuple(sorted((e,image(r,e),image(r,image(r,e))))) for e in me})
oid={e:i for i,o in enumerate(oo) for e in o}
adj=[[] for _ in range(42)]
for e in me:
    a,b=e
    adj[a].append((b,1<<oid[e])); adj[b].append((a,1<<oid[e]))
bad=set()
def dfs(a,v,seen,length,m):
    for b,f in adj[v]:
        if b==a:
            if length in (2,4,6): bad.add(m|f)
        elif length<6 and b>a and not seen>>b&1:
            dfs(a,b,seen|1<<b,length+1,m|f)
for v in range(42): dfs(v,v,1<<v,0,0)
pats=[]
for m in sorted(bad,key=lambda x:(x.bit_count(),x)):
    if not any((p&m)==p for p in pats): pats.append(m)
sym=set()
for f in nx.isomorphism.GraphMatcher(B,B).isomorphisms_iter():
    h=lift(tuple(f[i] for i in range(12)))
    ims=[{oid[image(h,e)] for e in o} for o in oo]
    if all(len(x)==1 for x in ims): sym.add(tuple(next(iter(x)) for x in ims))
assert len(pats)==514 and len(sym)==4 and (0x555617196d).bit_count()==20
folder=Path(tempfile.mkdtemp(prefix="mesh3-",dir=".")).resolve()
data=folder/"data"
data.write_text("\n".join([" ".join(map(str,pats))]+[" ".join(map(str,s)) for s in sorted(sym)]+
                          [" ".join(str(x) for e in o for x in e) for o in oo])+"\n")
cc=shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
print("workspace",str(folder),"compiler",bool(cc),flush=True)
src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;
const U ALL=(1ULL<<40)-1;
const int goal=20;
int pc(U x){return __builtin_popcountll(x);}
int lo(U x){return __builtin_ctzll(x);}
vector<U> incident[40]; U trans[4][4][1024]; int ep[40][3][2];
U nbr[42], seenE[42],seenO[42];
long long sols,reps,hist[61]={},orig_hist[61]={};
ofstream out;
void inspect(U s){
    ++sols;
    for(int k=1;k<4;k++){
        U z=0;
        for(int j=0;j<4;j++) z|=trans[k][j][(s>>(10*j))&1023];
        if(z<s) return;
    }
    ++reps;
    fill(nbr,nbr+42,0);
    for(U q=s;q;q&=q-1)for(auto &e:ep[lo(q)]){
        nbr[e[0]]|=1ULL<<e[1];nbr[e[1]]|=1ULL<<e[0];
    }
    // Compute length-exact walk reachability through length 7 in the
    // seed, including both parities. Only representatives of the three
    // rotated endpoint pairs need be examined for this seed diagnostic.
    U reach[42][8]; int eff=0;
    for(int v=0;v<42;v++){
        reach[v][0]=1ULL<<v;
        for(int l=1;l<8;l++){
            U z=0;
            for(U q=reach[v][l-1];q;q&=q-1) z|=nbr[lo(q)];
            reach[v][l]=z;
        }
    }
    for(U q=ALL^s;q;q&=q-1){
        auto &e=ep[lo(q)][0];
        U v=1ULL<<e[1];
        bool any=false;
        for(int l=2;l<=5;l++){
            // 7-l is the longest forbidden opposite-parity return.
            bool illegal=(reach[e[0]][7-l]&v)!=0;
            bool implied=(reach[e[0]][l]&v)!=0;
            if(!illegal && !implied) any=true;
        }
        eff+=any;
    }
    hist[eff]++;
    out<<hex<<s<<dec<<" "<<eff<<"\n";
}
void solve(U pos,U av,int need){
    if(need==0){
        if(av) return; // still addable: cannot be maximal
        for(U q=ALL^pos;q;q&=q-1){
            int i=lo(q); bool blocked=false;
            for(U f:incident[i]) if(!(f&~pos)){blocked=true; break;}
            if(!blocked)return;
        }
        inspect(pos);return;
    }
    while(pc(av)>=need){
        U b=av&-av; av^=b;
        int i=lo(b);U next=av;
        for(U f:incident[i]){
            U rem=f&~pos;
            if(!(rem&(rem-1)))next&=~rem;
        }
        solve(pos|b,next,need-1);
    }
}
int main(int argc,char**argv){
    ifstream in(argv[1]);out.open(argv[2]);
    for(int k=0;k<514;k++){
        U f;in>>f;
        for(U q=f;q;q&=q-1)incident[lo(q)].push_back(f^(q&-q));
    }
    for(int k=0;k<4;k++){
        int perm[40];for(auto &i:perm)in>>i;
        for(int j=0;j<4;j++)for(int x=1;x<1024;x++)
            trans[k][j][x]=trans[k][j][x&(x-1)]|(1ULL<<perm[10*j+lo(x)]);
    }
    for(auto &o:ep)for(auto &e:o)in>>e[0]>>e[1];
    if(!in)return 2;
    solve(0,ALL,goal);
    cout<<"maximal 20-orbit masks "<<sols<<"; symmetry representatives "<<reps<<"\n";
    for(int i=0;i<=20;i++)if(hist[i])cout<<"non-implied missing edge orbits "<<i<<" reps "<<hist[i]<<"\n";
}
'''
(folder/"enum.cpp").write_text(src)
if cc:
    subprocess.run([cc,"-std=c++17","-O3","-march=native",str(folder/"enum.cpp"),"-o",str(folder/"enum")],check=True)
    begun=time.monotonic()
    try:
        p=subprocess.run([str(folder/"enum"),str(data),str(folder/"seeds")],timeout=260)
        print("return",p.returncode,"seconds",round(time.monotonic()-begun,1),flush=True)
        if p.returncode==0:
            samples={}
            for line in (folder/"seeds").read_text().splitlines():
                m,h=line.split()
                samples.setdefault(int(h),m)
            print("one representative per nonempty bin",sorted(samples.items()))
    except subprocess.TimeoutExpired:
        print("enumeration time cap; completed file bytes",(folder/"seeds").stat().st_size)
```
