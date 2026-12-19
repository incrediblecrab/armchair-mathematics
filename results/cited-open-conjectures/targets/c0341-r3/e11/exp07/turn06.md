```python
import itertools as it
import math, os, shutil, subprocess, tempfile
from pathlib import Path
import networkx as nx

# Sweep the most unit-rich strata with no coefficient symmetry. An actual
# seven-mask law simultaneously excludes every choice of b and c on that row.
E=[]
for j,i in it.product(range(2),range(5)):
    a,b,s=5*j+(i-1)%5,5*j+i,10+i
    E.extend(((a,s),(s,b),(a,b)))
G=nx.Graph(E)
eid={tuple(sorted(e)):i for i,e in enumerate(E)}
cycles=[]
def dfs(path):
    u=path[-1]
    for v in G[u]:
        if v==path[0] and len(path)>=3 and path[1]<u:
            if G.subgraph(path).number_of_edges()==len(path):
                cycles.append([eid[tuple(sorted(e))] for e in zip(path,path[1:]+path[:1])])
        elif v>path[0] and v not in path and len(path)<7: dfs(path+[v])
for v in G: dfs([v])
tri=[t for t in it.product(range(1,5),repeat=3) if 2*max(t)<=sum(t)<=9]
# Give each canonical edge a position in column-by-column traversal.
order=[5*j+i for i,j in it.product(range(5),range(2))]
pos={3*t+k:3*d+k for d,t in enumerate(order) for k in range(3)}
def init(x):
    if isinstance(x,(tuple,list)):return '{'+','.join(map(init,x))+'}'
    return str(x)
src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
const int E[30][2]=EDGES, order[10]=ORDER, tri[42][3]=TRI;
vector<vector<int>> cycles=CYCLES;
array<int,30> p{},saved{};
int M[35],A[15],savedA[15],indexM[128],nb[15][4],ed[15][4];
U compat[5][35],groupMask[3],full=(U(1)<<35)-1;
struct Rule{vector<int> before;vector<U> allowed;};
vector<Rule> rule[10];
long long visited,eligible,failures,steps;
bool cutoff;
chrono::steady_clock::time_point start;
double sec(){return chrono::duration<double>(chrono::steady_clock::now()-start).count();}
bool oddok(const vector<int>& t){
    int s=0,d=9;
    for(int q:t){s+=min(2*q,9-2*q);d=min(d,abs(9-4*q));}
    return s+(s%2?0:d)>=9;
}
void setup(){
    int n=0,deg[15]={};
    for(int i=0;i<128;i++)if(__builtin_popcount(i)==3){indexM[i]=n;M[n++]=i;}
    for(int e=0;e<30;e++)for(int k=0;k<2;k++){
        int u=E[e][k],v=E[e][1-k],j=deg[u]++;nb[u][j]=v;ed[u][j]=e;
    }
    for(int q=1;q<=4;q++)for(int i=0;i<35;i++)for(int j=0;j<35;j++){
        int r=__builtin_popcount(M[i]&M[j]);
        if(r>=max(0,3-q)&&r<=4-q)compat[q][i]|=U(1)<<j;
    }
    for(int h=0;h<42;h++){
        int d=2-count(tri[h],tri[h]+3,4);
        groupMask[d]|=U(1)<<h;
    }
    for(auto c:cycles){
        int depth=*max_element(c.begin(),c.end())/3;
        Rule r;vector<int> local;
        for(int e:c)if(e/3<depth)r.before.push_back(e);else local.push_back(e%3);
        if(r.before.empty())continue; // the ten triangles are already enforced
        int m=1<<(2*r.before.size());
        for(int mask=0;mask<m;mask++){
            U ok=0;vector<int> t;
            for(unsigned j=0;j<r.before.size();j++)t.push_back(1+((mask>>(2*j))&3));
            for(int h=0;h<42;h++){
                t.resize(r.before.size());
                for(int j:local)t.push_back(tri[h][j]);
                if(oddok(t))ok|=U(1)<<h;
            }
            r.allowed.push_back(ok);
        }
        rule[depth].push_back(r);
    }
}
bool color(array<U,15> D,unsigned todo){
    while(todo){
        int u=__builtin_ctz(todo);todo&=todo-1;
        int i=__builtin_ctzll(D[u]);
        for(int k=0;k<4;k++){
            int v=nb[u][k];U d=D[v]&compat[p[ed[u][k]]][i];
            if(!d)return false;
            if(d!=D[v]){D[v]=d;if(!(d&(d-1)))todo|=1u<<v;}
        }
    }
    int w=-1,m=36;
    for(int v=0;v<15;v++)if(D[v]&(D[v]-1)){
        int s=__builtin_popcountll(D[v]);if(s<m){m=s;w=v;}
    }
    if(w<0){
        for(int i=0;i<15;i++)A[i]=M[__builtin_ctzll(D[i])];
        for(int e=0;e<30;e++){
            int r=__builtin_popcount(A[E[e][0]]&A[E[e][1]]);
            if(r<max(0,3-p[e])||r>4-p[e])abort();
        }
        return true;
    }
    for(U s=D[w];s;s&=s-1){D[w]=s&-s;if(color(D,1u<<w))return true;}
    return false;
}
void walk(int d,int rem,U prefix){
    if(cutoff)return;
    if((++steps&32767)==0 && sec()>232){cutoff=true;return;}
    if(d==10){
        if(rem)abort();eligible++;
        array<U,15>D;D.fill(full);
        D[10]=U(1)<<indexM[7];D[4]=U(1)<<indexM[56];
        D[0]=(U(1)<<indexM[56])|(U(1)<<indexM[88]);
        if(!color(D,(1u<<10)|(1u<<4))){
            if(++failures<=3){cout<<"UNSCALED FAIL ";for(int x:p)cout<<x;cout<<endl;}
        }else if(eligible==1){saved=p;copy(A,A+15,savedA);}
        return;
    }
    U allow=(U(1)<<42)-1;
    for(auto &r:rule[d]){
        unsigned idx=0;
        for(unsigned j=0;j<r.before.size();j++)idx|=((prefix>>(2*r.before[j]))&3)<<(2*j);
        if(!(allow&=r.allowed[idx]))return;
    }
    for(int k=max(0,rem-2*(9-d));k<=min(2,rem);k++){
        for(U z=allow&groupMask[k];z;z&=z-1){
            int h=__builtin_ctzll(z);U pr=prefix;
            for(int j=0;j<3;j++){
                p[3*order[d]+j]=tri[h][j];pr|=U(tri[h][j]-1)<<(6*d+2*j);
            }
            walk(d+1,rem-k,pr);if(cutoff)return;
        }
    }
}
int main(){
    setup();p[0]=p[1]=4;p[2]=1;start=chrono::steady_clock::now();
    for(int d=0;d<=7;d++){
        eligible=failures=steps=0;walk(1,d,15);
        cout<<(cutoff?"PARTIAL":"EXHAUSTIVE")<<" units "<<20-d<<" eligible "<<eligible
            <<" exact (7:3) failures "<<failures<<" nodes "<<steps<<" elapsed "<<sec()<<endl;
        if(!cutoff&&eligible&&!failures){
            cout<<"example ";for(int x:saved)cout<<x;cout<<" triples";for(int x:savedA)cout<<" "<<x;cout<<endl;
        }
        if(cutoff)break;
    }
}
'''.replace('EDGES',init(E)).replace('ORDER',init(order)).replace('TRI',init(tri)).replace(
    'CYCLES',init([[pos[e] for e in c] for c in cycles]))
from collections import Counter
cnt=Counter(t.count(4) for t in tri)
poly=[1]
for _ in range(9):
    tmp=[0]*(len(poly)+2)
    for i,x in enumerate(poly):
        for k,m in cnt.items():tmp[i+2-k]+=x*m
    poly=tmp
print("triangle-only profile counts, units 20 down to 13:",poly[:8],flush=True)
cc=shutil.which("g++") or shutil.which("clang++")
if cc:
    with tempfile.TemporaryDirectory() as td:
        s=Path(td)/'s.cpp';exe=Path(td)/'s'
        s.write_text(src)
        subprocess.run([cc,'-O3','-std=c++17',str(s),'-o',str(exe)],check=True)
        subprocess.run([str(exe)],check=True,timeout=255)
else:
    # Exact highest stratum fallback without a compiler.
    from pysat.solvers import Solver
    M=[x for x in range(128) if x.bit_count()==3]
    TT=[t for t in tri if t.count(4)==2]
    n=passed=0
    for ts in it.product(TT,repeat=9):
        p=(4,4,1)+sum(ts,())
        if any((lambda z,dl:z+(1-z%2)*dl<9)(
            sum(min(2*p[e],9-2*p[e]) for e in c),min(abs(9-4*p[e]) for e in c))
            for c in cycles):continue
        n+=1
        with Solver(name='g3') as sol:
            for v in range(15):sol.add_clause([35*v+j+1 for j in range(35)])
            for (u,v),q in zip(E,p):
                for i,x in enumerate(M):
                    sol.add_clause([-(35*u+i+1)]+[35*v+j+1 for j,y in enumerate(M)
                        if max(0,3-q)<=(x&y).bit_count()<=4-q])
            # Select exactly one triple per terminal.
            for v in range(15):
                for i,j in it.combinations(range(35),2):
                    sol.add_clause([-(35*v+i+1),-(35*v+j+1)])
            passed+=sol.solve()
    print("20 units eligible, colored",n,passed)
```
