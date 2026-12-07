```python
import itertools as it, shutil, subprocess, tempfile
from pathlib import Path
from collections import defaultdict

cpp = r'''
#include <cstdio>
#include <vector>
#include <array>
#include <algorithm>
#include <climits>
using namespace std;
using Vec=array<int,10>;
struct Cut {Vec l{},h{}; int p;};
int n,m,pos,neg,sz[10],cnt[10],k[10],inc[10][10],a,b,c[10],h[10],hi[10],base[10],ordr[10];
vector<Cut> local,top;
vector<Vec> forms; vector<vector<Cut>> groups;
vector<pair<int,int>> adj[10];
vector<int> slack;
int W[10][13],J[10][13];
long long midpass,zero,linesets; int best,example[20],exv;
int C2(int x){return x*(x-1)/2;} int C3(int x){return x*(x-1)*(x-2)/6;}
int dot(const Vec &x,const int *y,int N){int v=0; for(int i=0;i<N;i++)v+=x[i]*y[i];return v;}
void planes(int d,int v,int q){
 if(d==m-2){
   if(v>0 && q<=0){
    if(q<0)midpass++;else zero++;
    if(q<best){best=q;exv=v;copy(c,c+n,example);copy(h,h+m,example+n);}
   }return;
 }
 int j=ordr[d],lim=a-3-base[j];
 for(auto [i,t]:adj[j])lim=min(lim,slack[i]/t);
 for(int x=0;x<=lim;x++){
   h[j]=base[j]+x; planes(d+1,v+W[j][h[j]],q+J[j][h[j]]);
   if(x<lim)for(auto [i,t]:adj[j])slack[i]-=t;
 }
 for(auto [i,t]:adj[j])slack[i]+=lim*t;
 h[j]=base[j];
}
void linecase(){
 fill(base,base+m,0);base[pos]=b+1;base[neg]=b-1;
 for(const Cut &t:local){
   int val=dot(t.l,c,n);
   if((t.p==pos || t.p==neg) && val>base[t.p])return;
   base[t.p]=max(base[t.p],val);if(base[t.p]>a-3)return;
 }
 for(int i=0;i<(int)forms.size();i++){
   int u=a-dot(forms[i],base,m),s=INT_MAX;
   for(auto &t:groups[i]){s=min(s,u-dot(t.l,c,n));if(s<0)return;}
   slack[i]=s;
 }
 linesets++;
 int v=a*a*a,q=C3(a-1);
 for(int l=0;l<n;l++){
   int x=c[l];
   v-=sz[l]*(3*a*x*x+2*(k[l]-1)*x*x*x);
   q+=sz[l]*((1-a)*C2(x)-2*(k[l]-1)*C3(x+1));
 }
 for(int j=0;j<m;j++){
   int w=0,y=0;
   for(int l=0;l<n;l++){w+=3*sz[l]*inc[l][j]*c[l]*c[l];y+=sz[l]*inc[l][j]*C2(c[l]);}
   for(int z=base[j];z<=a-3;z++){
    W[j][z]=w*z-cnt[j]*z*z*z;J[j][z]=y*z-cnt[j]*C3(z);
   }
 }
 copy(base,base+m,h);
 planes(0,v+W[pos][h[pos]]+W[neg][h[neg]],q+J[pos][h[pos]]+J[neg][h[neg]]);
}
void lin(int i){if(i==n){linecase();return;}for(c[i]=0;c[i]<=hi[i];c[i]++)lin(i+1);}
int main(){
 int nl,ng;scanf("%d%d%d%d%d%d",&n,&m,&pos,&neg,&nl,&ng);
 for(int i=0;i<n;i++){scanf("%d",&sz[i]);for(int j=0;j<m;j++){scanf("%d",&inc[i][j]);k[i]+=inc[i][j];}}
 for(int j=0;j<m;j++)scanf("%d",&cnt[j]);
 for(int i=0;i<nl;i++){Cut t{};scanf("%d",&t.p);for(int l=0;l<n;l++)scanf("%d",&t.l[l]);local.push_back(t);}
 for(int i=0;i<ng;i++){
   Vec f{};for(int j=0;j<m;j++){scanf("%d",&f[j]);if(f[j])adj[j].push_back({i,f[j]});}
   forms.push_back(f);int s;scanf("%d",&s);groups.emplace_back();
   for(int z=0;z<s;z++){Cut t{};for(int l=0;l<n;l++)scanf("%d",&t.l[l]);groups.back().push_back(t);}
 }
 slack.resize(ng);int id=0;for(int j=0;j<m;j++)if(j!=pos && j!=neg)ordr[id++]=j;
 sort(ordr,ordr+id,[](int x,int y){return cnt[x]>cnt[y];});
 for(a=6;a<=12;a++)for(b=2;b<=a-4 && 2*(b+1)<=a;b++){
   fill(hi,hi+n,a-3);
   for(auto &t:local)for(int l=0;l<n;l++)if(t.l[l]>0)
     hi[l]=min(hi[l],(t.p==pos?b+1:t.p==neg?b-1:a-3)/t.l[l]);
   linesets=midpass=zero=0;best=1;lin(0);
   printf("a,b=%d,%d line rows=%lld positive-V Q<0:%lld Q=0:%lld",a,b,linesets,midpass,zero);
   if(best<=0){printf(" ex V,Q=%d,%d coords",exv,best);for(int i=0;i<n+m;i++)printf(" %d",example[i]);}puts("");fflush(stdout);
 }
}
'''
def model(S):
    P=[1<<i for i in range(8)]; L=[x+y for x,y in it.combinations(P,2)]
    legs=[3,12,48,192]; quad=[x+y for x,y in it.combinations(legs,2) if x+y!=240]
    H=sorted(quad+[sum(t) for t in it.combinations(P,3) if all(sum(t)&h!=sum(t) for h in quad)])
    T={sum(1<<(2*i+j) for i,j in zip(S,t)):1-2*(sum(t)%2) for t in it.product(range(2),repeat=3)}
    perms=[[1<<(2*pi[i]+(j^f[i])) for i in range(4) for j in range(2)]
           for pi in it.permutations(range(4)) if set(pi[2:])=={2,3} and set(map(pi.__getitem__,S))==set(S)
           for f in it.product(range(2),repeat=4) if sum(f[i] for i in S)%2==0]
    def orb(F):
        pool=set(F); O=[]
        while pool:
            v=min(pool);q=sorted({sum(g[i] for i in range(8) if v>>i&1) for g in perms});O.append(q);pool-=set(q)
        return O
    lo,ho=orb(L),orb(H); n,m=len(lo),len(ho)
    li={f:i for i,o in enumerate(lo) for f in o}; hj={f:j for j,o in enumerate(ho) for f in o}
    plus,minus=[next(hj[x] for x in T if T[x]==v) for v in (1,-1)]
    local=set(); top=defaultdict(set)
    def cuts(A,B):
        opts=[x for x in L+H if x!=A and x!=B and A&x==A and x&B==x]
        def rec(i,used,sel):
            if sel:
                u=[0]*n;v=[0]*m
                for f in sel:
                    if f in li:u[li[f]]+=1
                    else:v[hj[f]]+=1
                if A in li:u[li[A]]-=len(sel)-1
                if B==255:top[tuple(v)].add(tuple(u))
                else:local.add((hj[B],tuple(u)))
            for j in range(i,len(opts)):
                f=opts[j];s=f^A
                if not s&used:rec(j+1,used|s,sel+(f,))
        rec(0,0,())
    for B in [o[0] for o in ho]+[255]:
        for A in [0]+P+(L if B==255 else []):
            if A&B==A:cuts(A,B)
    def maximal(U):
        return [t for t in U if not any(s!=t and all(x>=y for x,y in zip(s,t)) for s in U)]
    top={v:maximal(U) for v,U in top.items()}
    local=[(j,t) for j in range(m) for t in maximal({u for i,u in local if i==j})]
    rows=[[n,m,plus,minus,len(local),len(top)]]
    for o in lo:rows.append([len(o)]+[sum(o[0]&h==o[0] for h in oo) for oo in ho])
    rows.append(list(map(len,ho)))
    rows.extend([j,*u] for j,u in local)
    for v,U in top.items():rows.extend([[*v,len(U)],*U])
    return '\n'.join(' '.join(map(str,row)) for row in rows)
with tempfile.TemporaryDirectory() as d:
    src=Path(d)/'search.cpp'; exe=Path(d)/'search';src.write_text(cpp)
    subprocess.run([shutil.which('g++') or 'clang++','-std=c++17','-O3',str(src),'-o',str(exe)],check=True)
    for S in [(0,1,2),(0,2,3)]:
        print('symmetric disjoint-packing screen',S,flush=True)
        subprocess.run([str(exe)],input=model(S),text=True,check=True,timeout=110)
```
