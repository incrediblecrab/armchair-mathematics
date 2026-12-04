```python
from itertools import combinations
from collections import Counter
import subprocess, shutil, tempfile
from pathlib import Path

def edge(u,v): return tuple(sorted((u,v)))
paths={}
n=6
for (u,v),d in zip([(0,1),(0,2),(0,3),(1,2),(1,4),(2,5),(3,4),(3,5),(4,5)],(3,3,3,3,2,2,1,1,2)):
    paths[u,v]=[u,*range(n,n+d-1),v]
    paths[v,u]=paths[u,v][::-1]
    n+=d-1
faces=[sum((paths[u,v][:-1] for u,v in zip(f,f[1:]+f[:1])),[]) for f in [(0,1,2),(3,4,5),(0,1,4,3),(0,2,5,3),(1,2,5,4)]]
base={edge(u,v) for f in faces for u,v in zip(f,f[1:]+f[:1]) if 16 not in (u,v)}
P=[]; es=[]; tables=[]
for fi,f in enumerate(faces):
    fp=[(a,b) for a,b in combinations(range(len(f)),2) if 16 not in (f[a],f[b]) and edge(f[a],f[b]) not in base]
    P.extend((fi,k,a,b) for k,(a,b) in enumerate(fp))
    es.extend(edge(f[a],f[b]) for a,b in fp)
    tab={}
    def generate(m,cells,j):
        tab[m]=sum(max(0,(9-len(c))//2) for c in cells if len(c)%2 and all(f[v]!=16 for v in c))
        for t in range(j,len(fp)):
            a,b=fp[t]
            for k,c in enumerate(cells):
                if a in c and b in c:
                    s,u=sorted((c.index(a),c.index(b)))
                    generate(m|1<<t,cells[:k]+cells[k+1:]+[c[s:u+1],c[u:]+c[:s+1]],t+1)
                    break
    generate(0,[list(range(len(f)))],0)
    for m in sorted(tab):
        s=m
        while s:
            b=s&-s; s-=b
            tab[m]=max(tab[m],tab[m^b])
    tables.append(tab)
rows=[]
for i,(fi,k,a,b) in enumerate(P):
    inc=[j for j,(fj,h,c,d) in enumerate(P) if i!=j and (es[i]==es[j] or fi==fj and (a<c<b<d or c<a<d<b))]
    rows.append(' '.join(map(str,[fi,k,*es[i],len(inc),*inc])))
sets=[set(s) for s in combinations(range(16),6) if not any(edge(*e) in base for e in combinations(s,2))]
cov0={frozenset(i for i,e in enumerate(es) if set(e)<=s) for s in sets}
cov=sorted((r for r in cov0 if not any(s<r for s in cov0)),key=lambda r:(len(r),sorted(r)))
print('placements',len(P),'irredundant clauses',len(cov),'sizes',sorted(Counter(map(len,cov)).items()),'face states',[len(t) for t in tables],flush=True)
rows[:0]=[f'{len(P)} {len(cov)}']
rows+=[' '.join(map(str,[len(r),*sorted(r)])) for r in cov]
for t in tables:
    rows.append(str(len(t)))
    rows.extend(f'{m} {v}' for m,v in t.items())
rows.append(str(len(base)))
rows.extend(f'{u} {v}' for u,v in sorted(base))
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
int N,K,F[128],L[128],U[128],V[128],st[5],limit;
B inc[128],cl[300]; vector<int> hit[128];
struct Quad{unsigned long long w[5]{};};
Quad cov[128];
unordered_map<int,int> tbl[5];
long long nodes,leaves,dead,hist[32],rnodes,feas,totalcalls;
double until; bool timeout=false,win=false;
int pop(B x){return __builtin_popcountll((unsigned long long)x)+__builtin_popcountll((unsigned long long)(x>>64));}
int low(B x){return (unsigned long long)x?__builtin_ctzll((unsigned long long)x):64+__builtin_ctzll((unsigned long long)(x>>64));}
vector<pair<int,int>> base;
struct Cycle{unsigned long long mask;int need;};
vector<Cycle> cycles;
vector<pair<int,int>> E;
vector<pair<int,int>> adj[16];
void walk(int root,int v,int seen,unsigned long long mask,int d,int first){
  for(auto [u,e]:adj[v]){
    if(u==root && d>=2 && !(d%2) && first<v)cycles.push_back({mask|(1ull<<e),(8-d)/2});
    if(d<6 && u>root && !(seen>>u&1))walk(root,u,seen|(1<<u),mask|(1ull<<e),d+1,d==0?u:first);
  }
}
int q[64];
bool repair(vector<Cycle> const& cs,int bud){
  rnodes++;
  if(cs.empty())return true;
  unsigned long long taken=0,bl=0;int lb=0,need=0;
  for(auto c:cs){
    if(c.need>bud)return false;
    if(!(taken&c.mask)){taken|=c.mask;lb+=c.need;if(lb>bud)return false;}
    if(!bl || c.need>need){bl=c.mask;need=c.need;}
  }
  if(!bud)return false;
  for(auto y=bl;y;y&=y-1){
    int e=__builtin_ctzll(y);
    if(q[e]==3)continue;
    vector<Cycle> rem;rem.reserve(cs.size());
    for(auto c:cs){c.need-=int(c.mask>>e&1);if(c.need)rem.push_back(c);}
    q[e]++;
    if(repair(rem,bud-1))return true;
    q[e]--;
  }
  return false;
}
bool check(B used,int budget){
  E=base;
  for(B z=used;z;z&=z-1){int i=low(z);E.emplace_back(U[i],V[i]);}
  for(auto &v:adj)v.clear();
  for(int i=0;i<int(E.size());i++){auto [u,v]=E[i];adj[u].emplace_back(v,i);adj[v].emplace_back(u,i);}
  cycles.clear(); for(int r=0;r<16;r++)walk(r,r,1<<r,0,0,-1);
  sort(cycles.begin(),cycles.end(),[](auto a,auto b){return a.need!=b.need?a.need>b.need:a.mask<b.mask;});
  fill(q,q+64,0);totalcalls++;
  return repair(cycles,budget);
}
bool doRepair;
void dfs(B used,B avail,int cost,Quad once,const vector<int>& unsat){
    if(timeout||win)return;
    if((++nodes&65535)==0 && double(clock())/CLOCKS_PER_SEC>=until){timeout=true;return;}
    if(unsat.empty()){
        leaves++;hist[cost]++;
        if(doRepair && check(used,limit/2)){
            printf("WITNESS chords");for(B z=used;z;z&=z-1){int j=low(z);printf(" (%d,%d,face%d)",U[j],V[j],F[j]);}
            printf(" repairs");for(int i=0;i<int(E.size());i++)if(q[i])printf(" (%d,%d):%d",E[i].first,E[i].second,q[i]);
            puts("");win=true;
        }
        return;
    }
    int zmin=999;B best=0;
    for(int i:unsat){B y=cl[i]&avail;int z=pop(y);if(!z){dead++;return;}if(z<zmin){best=y;zmin=z;}}
    for(B y=best;y&&!timeout&&!win;y&=y-1){
        int j=low(y),f=F[j],o=st[f],m=o|(1<<L[j]);B bit=B(1)<<j;
        avail^=bit;
        int ncost=cost+tbl[f].at(m)-tbl[f].at(o);
        if(ncost>limit)continue;
        Quad nq=once;
        for(int t=0;t<5;t++)nq.w[t]&=~cov[j].w[t];
        bool ok=true;
        for(B z=used;z;z&=z-1){
            auto &cv=cov[low(z)];unsigned long long h=0;
            for(int t=0;t<5;t++)h|=cv.w[t]&nq.w[t];
            if(!h){ok=false;break;}
        }
        if(!ok)continue;
        vector<int> left;left.reserve(unsat.size());
        for(int k:unsat){if(!(cl[k]&bit))left.push_back(k);else nq.w[k/64]|=1ull<<(k%64);}
        st[f]=m;dfs(used|bit,avail&~inc[j],ncost,nq,left);st[f]=o;
    }
}
int main(int argc,char**argv){
    scanf("%d%d",&N,&K);
    for(int j=0;j<N;j++){int n;scanf("%d%d%d%d%d",&F[j],&L[j],&U[j],&V[j],&n);while(n--){int x;scanf("%d",&x);inc[j]|=B(1)<<x;}}
    vector<int> unsat;
    for(int j=0;j<K;j++){int n;scanf("%d",&n);while(n--){int x;scanf("%d",&x);cl[j]|=B(1)<<x;cov[x].w[j/64]|=1ull<<(j%64);}unsat.push_back(j);}
    for(int f=0;f<5;f++){int n;scanf("%d",&n);while(n--){int m,c;scanf("%d%d",&m,&c);tbl[f][m]=c;}}
    int h;scanf("%d",&h);while(h--){int u,v;scanf("%d%d",&u,&v);base.emplace_back(u,v);}
    limit=atoi(argv[1]);until=double(clock())/CLOCKS_PER_SEC+atoi(argv[2]);doRepair=atoi(argv[3]);
    dfs(0,(B(1)<<N)-1,0,{},unsat);
    printf("limit %d exhaustive %d nodes %lld no-options %lld minimal-leaves %lld repair-nodes %lld hist",limit,!timeout&&!win,nodes,dead,leaves,rnodes);
    for(int c=0;c<=limit;c++)if(hist[c])printf(" %d:%lld",c,hist[c]);
    puts("");
}
'''
with tempfile.TemporaryDirectory() as d:
    p=Path(d)
    (p/'test.cpp').write_text(cpp)
    cc=shutil.which('g++') or shutil.which('clang++')
    if cc:
        subprocess.run([cc,'-O3','-std=c++17',str(p/'test.cpp'),'-o',str(p/'test')],check=True)
        for budget,sec,rep in [(16,15,0),(24,68,0),(24,100,1)]:
            try:
                subprocess.run([str(p/'test'),str(budget),str(sec),str(rep)],input='\n'.join(rows)+'\n',text=True,timeout=sec+15,check=True)
            except subprocess.TimeoutExpired:
                print('wall timeout',budget,rep,flush=True)
    else:
        print('no native compiler')
```
