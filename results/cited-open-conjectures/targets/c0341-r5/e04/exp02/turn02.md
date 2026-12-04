```python
from pathlib import Path
from itertools import combinations
from collections import Counter
import shutil, subprocess
from prism_chord_exp import faces,places,cross,sets,base,pair

# First relaxation: charge one unit to a face for a boundary repair
# and two for an interior repair. Across the five faces these charges
# sum to 2C. Constraints wholly inside a face can be imposed locally.
P=[p for ps in places.values() for p in ps]
P.sort()
pi={p:i for i,p in enumerate(P)}
pe={p:e for e,ps in places.items() for p in ps}
conf=[set() for p in P]
for p,r in cross:
    conf[pi[p]].add(pi[r]); conf[pi[r]].add(pi[p])
for ps in places.values():
    for p,r in combinations(ps,2):
        conf[pi[p]].add(pi[r]); conf[pi[r]].add(pi[p])
cover=[[i for i,p in enumerate(P) if set(pe[p])<=set(s)] for s in sets[6]]
print('clause lengths',Counter(map(len,cover)),flush=True)

tables=[]
for fi,f in enumerate(faces):
    fp=[p for p in P if p[0]==fi]
    # The boundary can be repaired even on free edges, so ignore
    # odd cells containing vertex 16. All other odd cells demand q.
    table={}
    def generate(m,cells,j):
        cost=sum(max(0,(9-len(c))//2) for c in cells if len(c)%2 and all(f[v]!=16 for v in c))
        table[m]=cost
        for t in range(j,len(fp)):
            _,a,b=fp[t]
            for k,c in enumerate(cells):
                if a in c and b in c:
                    s,u=sorted((c.index(a),c.index(b)))
                    generate(m|1<<t,cells[:k]+cells[k+1:]+[c[s:u+1],c[u:]+c[:s+1]],t+1)
                    break
    generate(0,[list(range(len(f)))],0)
    # A conditional lower bound remains valid for every supergraph:
    # each q on a later chord is irrelevant to the previously present cycles.
    for m in sorted(table):
        sub=m
        while sub:
            bit=sub&-sub; sub-=bit
            table[m]=max(table[m],table[m^bit])
    tables.append(table)
    print('face',fi,'states by half-cost lower bound',sorted(Counter(table.values()).items()),flush=True)
rows=[str(len(P))+' '+str(len(cover))]
for i,p in enumerate(P):
    rows.append(' '.join(map(str,(p[0],sum(1 for r in P[:i] if r[0]==p[0]),len(conf[i]),*sorted(conf[i])))))
for row in cover: rows.append(' '.join(map(str,(len(row),*row))))
for t in tables:
    rows.append(str(len(t)))
    rows.extend(f'{m} {v}' for m,v in t.items())
Path('prismrelax.in').write_text('\n'.join(rows)+'\n')
cpp=r'''
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <algorithm>
#include <vector>
#include <unordered_map>
#include <array>
using namespace std;
using B=unsigned __int128;
int N,K,F[128],L[128],st[5],limit;
B incompatible[128],clauses[300];
unordered_map<int,int> tbl[5];
long long nodes,leaves,dead,nmincost[25];
double until;
bool timeout=false;
int pop(B x){return __builtin_popcountll((unsigned long long)x)+__builtin_popcountll((unsigned long long)(x>>64));}
int low(B x){return (unsigned long long)x?__builtin_ctzll((unsigned long long)x):64+__builtin_ctzll((unsigned long long)(x>>64));}
void dfs(B used,B avail,int cost,const vector<int>& unsat){
    if(timeout)return;
    if((++nodes&65535)==0 && double(clock())/CLOCKS_PER_SEC>=until){timeout=true;return;}
    if(unsat.empty()){
        B essential=0;
        for(int i=0;i<K;i++){B y=clauses[i]&used;if(y && !(y&(y-1)))essential|=y;}
        if(essential!=used)return;
        if(leaves<5){printf("leaf costLB2=%d placements",cost);for(B y=used;y;y&=y-1)printf(" %d",low(y));puts("");fflush(stdout);}
        leaves++;nmincost[cost]++;return;
    }
    int zmin=999;B best=0;
    for(int i:unsat){
        B y=clauses[i]&avail;int z=pop(y);
        if(!z){dead++;return;}
        if(z<zmin){best=y;zmin=z;}
    }
    for(B y=best;y&&!timeout;y&=y-1){
        int j=low(y),f=F[j],o=st[f],m=o|(1<<L[j]);B bit=B(1)<<j;
        avail^=bit;
        int ncost=cost+tbl[f].at(m)-tbl[f].at(o);
        if(ncost>limit)continue;
        vector<int> left;left.reserve(unsat.size());
        for(int k:unsat)if(!(clauses[k]&bit))left.push_back(k);
        st[f]=m;dfs(used|bit,avail&~incompatible[j],ncost,left);st[f]=o;
    }
}
int main(int argc,char**argv){
    scanf("%d%d",&N,&K);
    for(int j=0;j<N;j++){int n;scanf("%d%d%d",&F[j],&L[j],&n);while(n--){int x;scanf("%d",&x);incompatible[j]|=B(1)<<x;}}
    vector<int> unsat;
    for(int j=0;j<K;j++){int n;scanf("%d",&n);while(n--){int x;scanf("%d",&x);clauses[j]|=B(1)<<x;}unsat.push_back(j);}
    for(int f=0;f<5;f++){int n;scanf("%d",&n);while(n--){int m,c;scanf("%d%d",&m,&c);tbl[f][m]=c;}}
    limit=atoi(argv[1]);until=double(clock())/CLOCKS_PER_SEC+atoi(argv[2]);
    dfs(0,(B(1)<<N)-1,0,unsat);
    printf("limit %d exhaustive %d nodes %lld no-options %lld minimal-leaves %lld histogram",limit,!timeout,nodes,dead,leaves);
    for(int c=0;c<=limit;c++)if(nmincost[c])printf(" %d:%lld",c,nmincost[c]);
    puts("");
}
'''
Path('prismrelax.cpp').write_text(cpp)
cc=shutil.which('g++') or shutil.which('clang++')
if cc:
    subprocess.run([cc,'-O3','-std=c++17','prismrelax.cpp','-o','prismrelax'],check=True)
    for b,t in [(16,15),(20,30),(24,75)]:
        with open('prismrelax.in') as stream:
            subprocess.run(['./prismrelax',str(b),str(t)],stdin=stream,check=True)
else:
    print('no native compiler')
```
