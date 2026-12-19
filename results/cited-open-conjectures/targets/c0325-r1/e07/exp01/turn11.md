```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import comb
from pathlib import Path
import tempfile, subprocess
import numpy as np

# For (1,9,9), lift the averaged test from profiles to a specified subset
# S of one actual skeleton. Sample y vertices of the opposite color.
# Split its off-p k-secants by whether their owner is in S. The SAME split
# must work for S and its complement, for every y and both choices of p.
gen=r'''
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdint>
#include <unordered_map>
#include <vector>
using namespace std;
using V=vector<int>;using U=uint64_t;
int pc(int s){return __builtin_popcount((unsigned)s);}
int lo(int s){return __builtin_ctz((unsigned)s);}
U mix(U a){a^=a>>30;a*=0xbf58476d1ce4e5b9ull;a^=a>>27;a*=0x94d049bb133111ebull;return a^(a>>31);}
struct Space{
 int n;V big;int cl[10][10]{};U c[10]{},key=0;
 Space(int N,V B,bool mark):n(N),big(move(B)){
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)cl[i][j]=(1<<i)|(1<<j);
  for(int l:big)for(int a=l;a;a&=a-1)for(int b=l;b;b&=b-1)if(lo(a)!=lo(b))cl[lo(a)][lo(b)]=l;
  if(mark)c[n-1]=1;
  for(int t=0;t<3;t++){U d[10]{};
   for(int l:big){U v=pc(l);for(int a=l;a;a&=a-1)v+=mix(c[lo(a)]+1);
    for(int a=l;a;a&=a-1)d[lo(a)]+=mix(v);}
   for(int i=0;i<n;i++)c[i]=mix(c[i]+71)+mix(d[i]);}
  for(int i=0;i<n;i++)key+=mix(c[i]);
 }
 bool iso(const Space&o)const{
  int dom[10]{},ix[10],f[10];
  for(int i=0;i<n;i++){ix[i]=i;for(int j=0;j<n;j++)if(c[i]==o.c[j])dom[i]|=1<<j;if(!dom[i])return false;}
  sort(ix,ix+n,[&](int a,int b){return pc(dom[a])<pc(dom[b]);});
  auto rec=[&](auto&&self,int k,int used)->bool{
   if(k==n)return true;int x=ix[k];
   for(int a=dom[x]&~used;a;a&=a-1){int y=lo(a);bool ok=true;
    for(int j=0;j<k&&ok;j++){int u=ix[j],v=f[u],l=cl[x][u],r=o.cl[y][v];
     if(pc(l)!=pc(r)){ok=false;break;}
     for(int h=0;h<j;h++)if(((l>>ix[h])&1)!=((r>>f[ix[h]])&1)){ok=false;break;}}
    if(ok){f[x]=y;if(self(self,k+1,used|(1<<y)))return true;}
   }return false;
  };return rec(rec,0,0);
 }
};
using Tab=unordered_map<U,vector<Space>>;
bool add(Tab&t,Space s){auto& b=t[s.key];for(auto&o:b)if(s.iso(o))return false;b.push_back(move(s));return true;}
int main(){
 vector<Space> cur{Space(2,{},false)};
 for(int n=2;n<=9;n++){
  Tab next;
  for(auto&s:cur){
   V L;int high=0;bool ok=true;
   for(int i=0;i<n;i++)for(int j=0;j<i;j++){
    int l=s.cl[i][j];if(lo(l)==j&&lo(l&(l-1))==i)L.push_back(l);}
   if(n==9){if(L.size()<9)continue;
    for(int i=0;i<n;i++){int d=0;for(int l:L)d+=(l>>i)&1;if(d>8)ok=false;if(d==8)high|=1<<i;}
    if(!ok)continue;}
   Tab marked;V g;
   auto rec=[&](auto&&self,int from,int used)->void{
    if(n<9||(!(high&~used)&&L.size()-g.size()>=9)){
     V v;for(int l:s.big)if(find(g.begin(),g.end(),l)==g.end())v.push_back(l);
     for(int l:g)v.push_back(l|(1<<n));
     if(n<9)add(next,Space(n+1,v,false));
     else if(add(marked,Space(n+1,v,true))){
      printf("%d",(int)g.size());for(int l:g)printf(" %d",l);
      for(int l:L)if(find(g.begin(),g.end(),l)==g.end())printf(" %d",l);puts("");
     }
    }
    for(int j=from;j<(int)L.size();j++)if(!(used&L[j])){g.push_back(L[j]);self(self,j+1,used|L[j]);g.pop_back();}
   };rec(rec,0,0);
  }
  cur.clear();for(auto&kv:next)for(auto&s:kv.second)cur.push_back(move(s));
 }
}
'''
check=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <vector>
using namespace std;
using V=vector<int>;using A=array<int,10>;
int pc(int x){return __builtin_popcount((unsigned)x);}
int C[11][11]{},n=9,m=9;
int score(int t,int f){
 if(t<2)return 0;
 if(f==0)return 3-t;
 if(f==1)return t==2?4:t==3?3:-4*max(t-4,0);
 if(f==2)return t==2?2:t==3?3:15-4*t;
 return 3*t*t;
}
struct Query{int y,z,f,den,rhs,kmax;A base{},inc{};};
bool check(V g,V l,A p,A q){
 V ks;int maxoff=0,maxp=0,allk=0,num=0;
 for(int k=1;k<=m;k++){if(q[k]){ks.push_back(k);maxoff=k;allk+=k*q[k];num+=q[k];}if(p[k])maxp=k;}
 int deg[10]{};
 for(int h:l)for(int i=0;i<n;i++)deg[i]+=(h>>i)&1;
 vector<Query> queries;
 for(int y=m;y>=0;y--)for(int z=1;z>=0;z--)for(int f=0;f<4;f++){
  Query t{};t.y=y;t.z=z;t.f=f;t.den=C[m][y];
  for(int k=0;k<=m;k++){
   for(int j=0;j<=min(k,y);j++){if(y-j>m-k)continue;
    int a=C[k][j]*C[m-k][y-j];
    t.base[k]+=a*score(j,f);
    t.inc[k]+=a*(score(j+1,f)-score(j,f));}
   // k ordinary red-blue lines have already been counted at this owner.
   t.inc[k]-=k*(y?C[m-1][y-1]:0)*score(2,f);
  }
  queries.push_back(t);
 }
 vector<A> split;
 A h{};
 auto gen=[&](auto&&self,int i)->void{
  if(i==(int)ks.size()){split.push_back(h);return;}
  int k=ks[i];for(h[k]=0;h[k]<=q[k];h[k]++)self(self,i+1);
 };gen(gen,0);
 struct Split{int tot,weight;V delta;};
 vector<Split> H;
 V whole(queries.size());
 for(int j=0;j<(int)queries.size();j++)for(int k:ks)whole[j]+=q[k]*queries[j].inc[k];
 for(auto&h:split){
  Split t{};t.delta.resize(queries.size());
  for(int k:ks){t.tot+=h[k];t.weight+=k*h[k];}
  for(int j=0;j<(int)queries.size();j++)for(int k:ks)t.delta[j]+=h[k]*queries[j].inc[k];
  H.push_back(move(t));
 }
 int full=(1<<n)-1;
 vector<int> subsets;
 for(int s=1;s<full;s++)if(pc(s)<=n/2)subsets.push_back(s);
 sort(subsets.begin(),subsets.end(),[&](int s,int t){
  auto quality=[&](int h){int mx=0;for(int a:g)mx=max(mx,pc(a&h));for(int a:l)mx=max(mx,pc(a&h));return mx*10-pc(h);};
  return quality(s)>quality(t);
 });
 for(int s:subsets){
  int x=pc(s),cap[2]{},mz[2]{},ml[2]{};
  vector<int> req[2];V tests[2];
  for(int u=0;u<2;u++){
   int S=u?(full^s):s,X=pc(S);A gl{},ll{};
   for(int a:g){int v=pc(a&S);gl[v]++;mz[u]=max(mz[u],v);}
   for(int a:l){int v=pc(a&S);ll[v]++;ml[u]=max(ml[u],v);}
   for(int i=0;i<n;i++)if(S>>i&1)cap[u]+=m-deg[i];
   for(int j=0;j<(int)queries.size();j++){
    auto&t=queries[j];int y=t.y,z=t.z,f=t.f,den=t.den,N=X+y+z;
    int lim=f==0?N-1:f==1?N-3:f==2?N-4:2*N/3;
    int mx=max({2,mz[u]+z,ml[u]+(y!=0),min(maxp,y)+z,min(maxoff,y)+1});
    if(lim<mx)continue;
    int need=f==0?3:f==1?4*N:f==2?16:4*N*N;
    int sampleOwner=y?C[m-1][y-1]:0;
    int sc=cap[u]*sampleOwner*score(2,f);
    for(int k=0;k<=n;k++){
     sc+=den*gl[k]*score(k+z,f);
     sc+=ll[k]*(sampleOwner*score(k+1,f)+(den-sampleOwner)*score(k,f));
     sc+=q[k]*t.base[k];
     for(int v=0;v<=min(k,y);v++)if(y-v<=m-k)
      sc+=p[k]*C[k][v]*C[m-k][y-v]*score(v+z,f);
    }
    tests[u].push_back(j);req[u].push_back(need*den-sc);
   }
  }
  bool ok=false;
  for(auto&t:H){
   if(t.tot<x||num-t.tot<n-x||t.weight>cap[0]||allk-t.weight>cap[1])continue;
   ok=true;
   for(int u=0;u<2&&ok;u++)for(int h=0;h<(int)tests[u].size();h++){
    int j=tests[u][h];
    if((u?whole[j]-t.delta[j]:t.delta[j])<req[u][h]){ok=false;break;}
   }
   if(ok)break;
  }
  if(!ok)return false;
 }
 return true;
}
int main(){
 for(int i=0;i<=10;i++){C[i][0]=C[i][i]=1;for(int j=1;j<i;j++)C[i][j]=C[i-1][j]+C[i-1][j-1];}
 int id,G,L;
 while(scanf("%d%d%d",&id,&G,&L)==3){
  V g(G),l(L);A p{},q{};
  for(int&x:g)if(scanf("%d",&x)!=1)return 2;
  for(int&x:l)if(scanf("%d",&x)!=1)return 2;
  for(int k=1;k<=9;k++)if(scanf("%d",&p[k])!=1)return 2;
  for(int k=1;k<=9;k++)if(scanf("%d",&q[k])!=1)return 2;
  printf("%d %d\n",id,(int)check(g,l,p,q));
 }
}
'''
def C(n,k):return comb(n,k) if 0<=k<=n else 0
@lru_cache(None)
def draws(k,x):
    return [(v,C(k,v)*C(9-k,x-v)) for v in range(max(0,x+k-9),min(k,x)+1)]
@lru_cache(None)
def term(k,l,x,y,z,f):
    def val(t):
        if t<2:return 0
        if f==0:return 3-t
        if f==1:return 4 if t==2 else 3 if t==3 else -4*max(t-4,0)
        if f==2:return 2 if t==2 else 3 if t==3 else 15-4*t
        return 3*t*t
    return sum(a*b*val(i+j+z) for i,a in draws(k,x) for j,b in draws(l,y))
def co(x,y,z,f):
    o=term(1,1,x,y,0,f)
    return np.array([term(k,0,x,y,z,f) for k in range(1,10)]+
                     [term(k,1,x,y,0,f)-k*o for k in range(1,10)]),o
@lru_cache(None)
def pack(caps,ls):
    if sum(c for c,t in caps)<sum(ls) or sum(t for c,t in caps)>len(ls):return False
    if not ls:return True
    k=ls[0]
    if k==2:return all(not t or c>=2 for c,t in caps) and len(ls)<=sum(c//2 for c,t in caps)
    return any(pack(tuple(sorted(caps[:i]+caps[i+1:]+((c-k,0),))),ls[1:])
               for i,(c,t) in enumerate(caps) if c>=k and (not i or caps[i-1]!=(c,t)))
def build(d,name,src):
    p=Path(d)/name
    p.with_suffix('.cpp').write_text(src)
    subprocess.run(['g++','-O3','-std=c++17',str(p.with_suffix('.cpp')),'-o',str(p)],check=True)
    return str(p)

with tempfile.TemporaryDirectory() as d:
    gs=build(d,'gen',gen);ck=build(d,'check',check)
    db=defaultdict(list); sk=[]
    for r in subprocess.check_output([gs],text=True).splitlines():
        ng,*v=map(int,r.split());g=v[:ng];l=v[ng:];used=sum(g)
        g+= [1<<i for i in range(9) if not used>>i&1]
        shape=tuple(sum(h.bit_count()==k for h in hs) for hs in (g,l) for k in range(1,10))
        caps=tuple(sorted((9-sum(h>>i&1 for h in l),1) for i in range(9)))
        db[shape].append((len(sk),caps));sk.append((tuple(g),tuple(l)))
    assert len(sk)==41206
    P=sorted(db); T=np.array(P);k=np.arange(1,10)
    u=T[:,9:]@k;pa=((T[:,:9]>0)*k).max(axis=1);qa=((T[:,9:]>0)*k).max(axis=1)
    I,J=np.nonzero(np.triu((u[:,None]+u<=81)&((pa[:,None]>1)|(pa>1))&
                           (pa[:,None]<7)&(pa<7)))
    stages=[]
    for f in range(4):
        for x,y,z in sorted(((x,y,z) for x in range(10) for y in range(10)
                             for z in range(2) if x+y+z>=3),key=sum,reverse=True):
            N=x+y+z;lim=(N-1,N-3,N-4,2*N//3)[f]
            if lim<2:continue
            ea=(np.minimum(pa,x)+z<=lim)&(np.minimum(qa,x)+min(y,1)<=lim)
            eb=(np.minimum(pa,y)+z<=lim)&(np.minimum(qa,y)+min(x,1)<=lim)
            a,o=co(x,y,z,f);b,_=co(y,x,z,f)
            rhs=(3,4*N,16,4*N*N)[f]*C(9,x)*C(9,y)-81*o
            keep=~(ea[I]&eb[J])|((T@a)[I]+(T@b)[J]>=rhs)
            I,J=I[keep],J[keep]
        sizes=[tuple(k for k in range(9,1,-1) for _ in range(q[9+k-1])) for q in P]
        jobs=[]
        for i,j in zip(I,J):
            A=[s for s,ds in db[P[i]] if pack(ds,sizes[j])]
            B=[s for s,ds in db[P[j]] if pack(ds,sizes[i])]
            jobs.extend(((s,int(j)),(v,int(i))) for s in A for v in B if i!=j or s<=v)
        stages.append(len(jobs))
    print("9,9, p-groups <7: packed skeleton pairs after M,H,S,L",stages,flush=True)
    assert stages[1]==7139
    todo=sorted({t for pair in jobs for t in pair})
    print("one-sided skeleton/opposite-profile queries",len(todo),flush=True)
    text=[]
    for j,(s,i) in enumerate(todo):
        g,l=sk[s]
        text.append(' '.join(map(str,(j,len(g),len(l))+g+l+P[i])))
    out=subprocess.check_output([ck],input='\n'.join(text)+'\n',text=True)
    good=set()
    for r in out.splitlines():
        i,v=map(int,r.split())
        if v:good.add(todo[i])
    rem=[j for j in jobs if all(t in good for t in j)]
    by=Counter()
    for (s,j),(v,i) in rem:
        by[max(int(pa[i]),int(pa[j])),max(int(qa[i]),int(qa[j]))]+=1
    print("pass all exact subset/complement split tests: one-sided",len(good),
          "joint skeleton pairs",len(rem),"distinct joint profiles",len({(j,i) for (_,j),(_,i) in rem}),
          "by largest (p-group,off-p monochrome secant)",sorted(by.items()),flush=True)
```
