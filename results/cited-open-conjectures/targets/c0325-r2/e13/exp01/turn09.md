```python
from itertools import permutations, combinations
from functools import lru_cache
from collections import Counter
import os, tempfile, subprocess, time

rows={8:"""
22111/4333 22211/44333 22211/5333 22211/54 3221/4433
22111/44 22211/44333 3221/4433
22111/53 22211/4433 22211/44333 2222/4433 32111/433333 3221/43333 521/33
2221/44 221111/44333 22211/44333 32111/433333 32111/4433 3221/4433 3311/43333 5111/333 5111/4
31111/5 22211/44333
3211/433 22211/44333 22211/5333 22211/54 3221/4433 3311/43333
4111/333 3221/4433
4111/4 3221/4433
511/ 221111/63 22211/44333 22211/5333 22211/54 3221/4433
511/3 221111/63 22211/33333333 22211/433333 22211/4433 22211/44333 22211/533 22211/5333 22211/54 2222/4433 311111/6 32111/433333 32111/4433 32111/533 3221/43333 3221/443 3221/4433 3311/43333 521/33
52/ 221111/4333333 221111/44333 221111/5333 221111/54 221111/63 22211/44333 22211/5333 22211/54 311111/6 32111/433333 32111/4433 32111/533 3221/4433 3311/43333 5111/333
""",9:"""
31111/5 22221/54333 22221/55
511/3 22221/5333333 22221/54333 22221/55 32211/4433333 32211/44433 32211/533333 32211/5433
52/ 321111/444333
"""}

@lru_cache(None)
def action(d):
    n=sum(d); off=0; dirs=[]
    for k in d:
        dirs.append(((1<<k)-1)<<off); off+=k
    G=[]
    def visit(t,used,p):
        if t==len(d):
            g=[0]*(1<<n)
            for x in range(1,len(g)):
                v=x&-x; g[x]=g[x-v]|(1<<p[v.bit_length()-1])
            G.append((p,g)); return
        for j,k in enumerate(d):
            if k==d[t] and j not in used:
                for q in permutations(i for i in range(n) if dirs[j]>>i&1):
                    visit(t+1,used|{j},p+q)
    visit(0,set(),())
    return dirs,G

@lru_cache(None)
def skeletons(name,m):
    left,right=name.split("/")
    d=tuple(map(int,left)); n=sum(d); dirs,G=action(d)
    states=[()]
    for k in map(int,right):
        pool=[sum(1<<i for i in c) for c in combinations(range(n),k)]
        pool=[u for u in pool if all((u&v).bit_count()<=1 for v in dirs)]
        seen=set(); new=[]
        for es in states:
            for u in pool:
                if any((u&v).bit_count()>1 for v in es): continue
                q=tuple(sorted(es+(u,)))
                if q not in seen:
                    new.append(q); seen.update(tuple(sorted(g[v] for v in q)) for p,g in G)
        states=new
    out=[]
    for es in states:
        doubles=[(1<<i)|(1<<j) for i,j in combinations(range(n),2)
                 if not any((v>>i&1) and (v>>j&1) for v in (*dirs,*es))]
        edges=tuple(sorted(es+tuple(doubles),key=lambda v:(-v.bit_count(),v)))
        if min(m-sum(v>>i&1 for v in edges) for i in range(n))<2: continue
        autos=[(p,tuple(edges.index(g[v]) for v in edges)) for p,g in G
               if tuple(sorted(g[v] for v in es))==es]
        out.append((n,dirs,edges,autos))
    return out

src=r'''
#include <bits/stdc++.h>
using namespace std;
using P=vector<int>;using U=unsigned long long;
int pc(int x){return __builtin_popcount(x);}
int lb(int x){return __builtin_ctz(x);}
struct Aut{P l,e;};
struct S{int n;P d,e,w,cap,occ,hits;vector<Aut> g;};
S A[2];unordered_set<string> seen;unordered_map<U,int> bestG;
long long raw,orbits,pap,weak;
void readS(int c){
 S &s=A[c];s=S();int d,e,g;cin>>s.n>>d>>e>>g;
 s.d.resize(d);s.e.resize(e);for(int &x:s.d)cin>>x;for(int &x:s.e)cin>>x;
 s.w.assign(e,-1);s.occ.assign(s.n,0);s.hits.assign(s.n,0);
 for(int j=0;j<g;j++){Aut a;a.l.resize(s.n);a.e.resize(e);
 for(int &x:a.l)cin>>x;for(int &x:a.e)cin>>x;s.g.push_back(a);}
}
string canonical(){
 const int c=A[0].g.size()>A[1].g.size();const S &r=A[c],&b=A[1-c];
 string best;
 for(auto &g:r.g){
  int w[32]={},ord[16]={},used=0,n=0;U id=0;
  for(int i=0;i<(int)r.e.size();i++)w[g.e[i]]=r.w[i];
  for(int i=0;i<(int)r.e.size();i++){int j=w[i];if(!(used>>j&1)){
    used|=1<<j;ord[n++]=j;id=(id<<4)|j;}}
  assert(n==b.n);
  auto it=bestG.find(id);int k=0;
  if(it==bestG.end()){
   U smallest=~0ull;
   for(int t=0;t<(int)b.g.size();t++){
    U v=0;for(int i=0;i<n;i++)v=(v<<4)|b.g[t].l[ord[i]];
    if(v<smallest){smallest=v;k=t;}
   }
   bestG[id]=k;
  }else k=it->second;
  const auto &h=b.g[k];
  string key(r.e.size()+b.e.size(),' ');
  for(int i=0;i<(int)r.e.size();i++)key[i]=char(65+h.l[w[i]]);
  for(int i=0;i<(int)b.e.size();i++)key[r.e.size()+h.e[i]]=char(65+g.l[b.w[i]]);
  if(best.empty()||key<best)best=key;
 }
 return best;
}
bool pappus(const P& v,int L[][24]){
 for(int x=0;x<(int)v.size();x++)if(pc(v[x])>=3)
 for(int y=0;y<x;y++)if(pc(v[y])>=3){
  int U=v[x]&~v[y],V=v[y]&~v[x];
  for(int ai=U;ai;ai&=ai-1){int a=lb(ai);
  for(int bi=ai&(ai-1);bi;bi&=bi-1){int b=lb(bi);
  for(int ci=bi&(bi-1);ci;ci&=ci-1){int c=lb(ci);
  for(int di=V;di;di&=di-1){int d=lb(di);
  for(int ei=V^(1<<d);ei;ei&=ei-1){int e=lb(ei);
  int m=v[L[a][e]]&v[L[b][d]];if(!m)continue;
  for(int fi=V^(1<<d)^(1<<e);fi;fi&=fi-1){int f=lb(fi);
   int t=v[L[a][f]]&v[L[c][d]],u=v[L[b][f]]&v[L[c][e]];
   if(t&&u&&m!=t&&!(v[L[lb(m)][lb(t)]]&u))return false;
  }}}}}}
 }
 return true;
}
bool signs(const P& v,int n,int L[][24]){
 static int id[24][24][24],sg[24][24][24];int nv=0;
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++){
  if(v[L[i][j]]>>k&1)continue;
  int p[3]={i,j,k};
  do{int a=p[0],b=p[1],c=p[2];
   id[a][b][c]=nv;sg[a][b][c]=(a>b)^(a>c)^(b>c);
  }while(next_permutation(p,p+3));nv++;
 }
 constexpr int W=12;assert(nv<64*W-1);
 using Row=array<U,W>;vector<Row> basis(nv+1,Row{});
 int full=(1<<n)-1;
 for(int X:v)if(pc(X)>=3){
  int z0=lb(full^X);
  for(int pp=X;pp;pp&=pp-1){
   int p=lb(pp),J=X^(1<<p),j=lb(J);
   for(int ii=J&(J-1);ii;ii&=ii-1){int i=lb(ii);
    for(int zz=(full^X)&~(1<<z0);zz;zz&=zz-1){int z=lb(zz);
     Row u{};int a[]={id[p][i][z],id[p][j][z],id[p][i][z0],id[p][j][z0]};
     for(int t:a)u[t/64]^=1ull<<(t%64);
     if(sg[p][i][z]^sg[p][j][z]^sg[p][i][z0]^sg[p][j][z0])u[nv/64]^=1ull<<(nv%64);
     for(int k=0;k<=nv/64;k++)while(u[k]){
      int t=k*64+__builtin_ctzll(u[k]);if(t==nv)return false;
      if(!basis[t][k]){basis[t]=u;goto done;}
      for(int l=k;l<=nv/64;l++)u[l]^=basis[t][l];
     }
     done:;
    }
   }
  }
 }
 return true;
}
void check(){
 raw++;if(!seen.insert(canonical()).second)return;
 orbits++;const S &r=A[0],&b=A[1];
 int a=r.n,n=a+b.n+1,H=1<<(n-1);P v;
 for(int u:r.d)v.push_back(u|H);for(int t:b.d)v.push_back((t<<a)|H);
 for(int i=0;i<(int)r.e.size();i++)v.push_back(r.e[i]|(1<<(a+r.w[i])));
 for(int i=0;i<(int)b.e.size();i++)v.push_back((b.e[i]<<a)|(1<<b.w[i]));
 for(int i=0;i<a;i++)for(int j=0;j<b.n;j++)if(!(r.occ[i]>>j&1))
    v.push_back((1<<i)|(1<<(a+j)));
 int L[24][24];memset(L,-1,sizeof(L));
 for(int i=0;i<(int)v.size();i++)for(int x=v[i];x;x&=x-1)
 for(int y=x&(x-1);y;y&=y-1){int p=lb(x),q=lb(y);assert(L[p][q]<0);L[p][q]=L[q][p]=i;}
 for(int i=0;i<n;i++)for(int j=0;j<i;j++)assert(L[i][j]>=0);
 if(!pappus(v,L))return;pap++;
 if(!signs(v,n,L))return;weak++;
 cout<<"V";for(int u:v)cout<<" "<<u;cout<<"\n";
}
void dfs(int left,const array<P,2>&G){
 if(!left){check();return;}
 int best=100,c=-1,t=-1,jmask=0;
 for(int s=0;s<2;s++){
  S &r=A[s],&b=A[1-s];int opts[32]={},supports[24]={},unused=0;
  for(int j=0;j<b.n;j++)if(!b.hits[j])unused|=1<<j;
  int rem=count(r.w.begin(),r.w.end(),-1);
  if(rem<pc(unused))return;
  for(int i=0;i<(int)r.e.size();i++)if(r.w[i]<0){
   int u=r.e[i];
   for(int j=0;j<b.n;j++)if(!(b.occ[j]&u)&&b.cap[j]>=pc(u)
                           &&(rem!=pc(unused)||(unused>>j&1))){
     opts[i]|=1<<j;supports[j]|=1<<i;
   }
   int val=pc(opts[i]);if(!val)return;
   if(val<best){best=val;c=s;t=i;jmask=opts[i];}
  }
  for(int jj=unused;jj;jj&=jj-1){int j=lb(jj);
   if(!supports[j])return;
   if(pc(supports[j])==1){best=1;c=s;t=lb(supports[j]);jmask=1<<j;}
  }
 }
 S &r=A[c],&b=A[1-c];int u=r.e[t];array<P,2> next;
 for(int g:G[c])if(r.g[g].e[t]==t)next[c].push_back(g);
 for(int jj=jmask;jj;){
  int j=lb(jj);next[1-c].clear();
  for(int g:G[1-c]){int k=b.g[g].l[j];jj&=~(1<<k);if(k==j)next[1-c].push_back(g);}
  r.w[t]=j;b.hits[j]++;b.cap[j]-=pc(u);b.occ[j]^=u;
  for(int ii=u;ii;ii&=ii-1)r.occ[lb(ii)]^=1<<j;
  dfs(left-1,next);
  for(int ii=u;ii;ii&=ii-1)r.occ[lb(ii)]^=1<<j;
  r.w[t]=-1;b.hits[j]--;b.cap[j]+=pc(u);b.occ[j]^=u;
 }
}
int main(){ios::sync_with_stdio(false);cin.tie(nullptr);string name;while(cin>>name){
 readS(0);readS(1);array<P,2> G;for(int s=0;s<2;s++){
  auto &r=A[s];r.cap.assign(r.n,A[1-s].n);
  for(int u:r.e)for(int ii=u;ii;ii&=ii-1)r.cap[lb(ii)]--;
  for(int i=0;i<(int)r.g.size();i++)G[s].push_back(i);
 }
 raw=orbits=pap=weak=0;seen.clear();bestG.clear();
 dfs(A[0].e.size()+A[1].e.size(),G);
 cout<<name<<" "<<raw<<" "<<orbits<<" "<<pap<<" "<<weak<<endl;
}}
'''
start=time.monotonic()
with tempfile.TemporaryDirectory() as tmp:
    cc=tmp+"/a.cpp"; exe=tmp+"/a"
    with open(cc,"w") as f: f.write(src)
    subprocess.run(["g++","-std=c++17","-O3","-o",exe,cc],check=True)
    for b in (8,9):
        profiles=[(w[0],q) for line in rows[b].strip().splitlines() if (w:=line.split()) for q in w[1:]]
        assert len(set(profiles))=={8:66,9:10}[b]
        tot=Counter(); survivors=[]
        for p,q in profiles:
            data=[]
            for i,r in enumerate(skeletons(p,b)):
                for j,s in enumerate(skeletons(q,7)):
                    data.append(f"{p}_{q}_{i}_{j}")
                    for n,d,e,G in (r,s):
                        data.append(" ".join(map(str,(n,len(d),len(e),len(G),*d,*e))))
                        data.extend(" ".join(map(str,(*a,*g))) for a,g in G)
            proc=subprocess.run([exe],input="\n".join(data),text=True,capture_output=True,check=True)
            subtotal=Counter()
            for ln in proc.stdout.splitlines():
                w=ln.split()
                if w[0]=="V":
                    survivors.append((p,q,tuple(map(int,w[1:]))))
                else:
                    ns=list(map(int,w[1:]))
                    subtotal.update(dict(zip(("leaves","orbits","Pappus","parity"),ns)))
                    subtotal["nonempty"]+=bool(ns[0])
            tot.update(subtotal)
            if subtotal["parity"] or subtotal["orbits"]>10000:
                print("profile",b,p,q,dict(subtotal),flush=True)
        assert tot["nonempty"]=={8:133,9:33}[b]
        print("b",b,"totals",dict(tot),"elapsed",round(time.monotonic()-start,1),flush=True)
        for p,q,V in survivors[:60]:
            print("surv",b,p,q,*V,flush=True)
```
