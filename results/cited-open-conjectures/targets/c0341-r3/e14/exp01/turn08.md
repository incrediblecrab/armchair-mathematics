```python
import itertools as it, subprocess, tempfile, shutil, time
from pathlib import Path
from collections import Counter
import networkx as nx

G=nx.icosahedral_graph()
E=sorted(tuple(sorted(e)) for e in G.edges())
ix={e:i for i,e in enumerate(E)}
U=(1<<30)-1
def bits(s):
    while s:
        v=s&-s
        yield v.bit_length()-1
        s^=v
aut=[[1<<ix[tuple(sorted((a[u],a[v])))] for u,v in E]
     for a in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
inc=[sum(1<<i for i,e in enumerate(E) if v in e) for v in G]
L=[0]; strata={}
for d in range(1,7):
    new=[]; seen=set()
    for s in L:
        for i in bits(U^s):
            t=s|1<<i
            if t in seen: continue
            I=list(bits(t))
            orb={sum(a[j] for j in I) for a in aut}
            seen.update(orb)
            if all((m&t).bit_count()<=2 for m in inc) and nx.is_bipartite(nx.Graph([E[j] for j in I])):
                new.append(min(orb))
    L=sorted(new)
    if d>=5:
        strata[d]=[s for s in L if not nx.is_connected(nx.Graph([E[j] for j in bits(s)]))]
assert [len(strata[d]) for d in (5,6)]==[863,2583]
C=set()
def visit(P):
    for w in G[P[-1]]:
        if w<=P[0] or w in P or any(G.has_edge(w,u) for u in P[1:-1]): continue
        Q=P+[w]
        if len(Q)>=3 and G.has_edge(w,Q[0]):
            C.add(tuple(sorted(ix[tuple(sorted(e))] for e in zip(Q,Q[1:]+Q[:1]))))
        elif len(Q)<7: visit(Q)
for v in G: visit([v])
pats=set()
for I in C:
    for n in (3,5,7):
        for cuts in it.combinations(range(1,n),len(I)-1):
            lens=[v-u for u,v in zip((0,)+cuts,cuts+(n,))]
            a=[{1:4,2:1,3:3,4:2,5:2}[t] for t in lens]
            pats.add((sum(1<<i for i in I),sum(1<<i for i,l in zip(I,a) if l==4),
                      tuple(3*i+l-1 for i,l in zip(I,a) if l!=4)))
lines=[str(len(pats))]
for cm,f,t in sorted(pats): lines.append(" ".join(map(str,(cm,f,len(t),*t))))
for d in (6,5):
    for s in strata[d]:
        safe=U^s if d==6 else 0
        if d==5:
            for i in bits(U^s):
                H=nx.Graph([E[j] for j in bits(s|1<<i)])
                ds=[z for v,z in H.degree()]
                if max(ds)>2 or (nx.is_connected(H) and ds.count(1)==2):
                    safe|=1<<i
        lines.append(f"{s} {safe}")
src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <unordered_map>
#include <vector>
using namespace std;
using ll=long long;
using Key=array<int,4>;
int pc(int x){return __builtin_popcount((unsigned)x);}
int low(int x){return __builtin_ctz((unsigned)x);}
struct Hash{
 size_t operator()(const Key&k) const{
   uint64_t v=k[0]+3245431;
   for(int i=1;i<=3;i++){v^=k[i]+0x9e3779b9+(v<<6)+(v>>2);v*=0x9e3779b185ebca87ULL;}
   return v^(v>>31);
 }
};
struct Pat{int cm,f; vector<int> t;};
vector<Pat> pats;
struct DD{
 int n; vector<Key> row;
 unordered_map<Key,int,Hash> un;
 unordered_map<uint64_t,int> cache;
 vector<ll> pow3,sz;
 DD(int n):n(n),row({{n,0,0,0}}),pow3(n+1,1){
   for(int i=1;i<=n;i++)pow3[i]=3*pow3[i-1];
 }
 int mk(int k,int a,int b,int c){
   if(a==b&&a==c)return a;
   int sign=a&1; Key q{k,a^sign,b^sign,c^sign};
   auto z=un.find(q);if(z!=un.end())return (z->second<<1)^sign;
   if(row.size()>1800000)throw runtime_error("node cap");
   int id=row.size();un.emplace(q,id);row.push_back(q);return (id<<1)^sign;
 }
 int meet(int a,int b){
   if(a>b)swap(a,b);
   if(a==0||a==(b^1))return 0;
   if(a==1||a==b)return b;
   uint64_t key=((uint64_t)a<<32)|(unsigned)b;
   auto z=cache.find(key);if(z!=cache.end())return z->second;
   auto A=row[a>>1], B=row[b>>1];int k=min(A[0],B[0]),r[3];
   for(int j=0;j<3;j++)r[j]=meet(A[0]==k?(A[j+1]^(a&1)):a,B[0]==k?(B[j+1]^(b&1)):b);
   int w=mk(k,r[0],r[1],r[2]);
   if(cache.size()>1100000)cache.clear();
   cache.emplace(key,w);return w;
 }
 ll suffix(int a){
   int id=a>>1,k=row[id][0];
   if(id==0)return a;
   ll &f=sz[id];
   if(f<0){f=0;for(int j=1;j<=3;j++){int v=row[id][j];f+=pow3[row[v>>1][0]-k-1]*suffix(v);}}
   return a&1?pow3[n-k]-f:f;
 }
 ll total(int a){
   sz.resize(row.size(),-1);
   return pow3[row[a>>1][0]]*suffix(a);
 }
};
using Terms=set<vector<int>>;
array<ll,5> solve(int s,int safe){
 const int U=(1<<30)-1; bool five=pc(s)==5; int n=30-pc(s);
 Terms empty,one[30];map<pair<int,int>,Terms>two;
 for(auto &p:pats){
   if((p.cm&s)&~p.f)continue;
   int x=p.f&~s,sz=pc(x);
   if(sz==0)empty.insert(p.t);
   if(sz==1)one[low(x)].insert(p.t);
   if(sz==2&&five){int i=low(x);two[{i,low(x^(1<<i))}].insert(p.t);}
 }
 int link[30]={},pos[30]={};vector<int>order;
 auto addlink=[&](int extra,const vector<int>&t){
   int a=extra;for(int x:t)a|=1<<(x/3);
   for(int m=a;m;m&=m-1)link[low(m)]|=a^(1<<low(m));
 };
 for(auto&t:empty)addlink(0,t);
 for(int i=0;i<30;i++)for(auto&t:one[i])addlink(1<<i,t);
 int picked=0;
 for(int k=0;k<n;k++){
   array<int,4>best={99,99,99,99};int w=-1;
   for(int m=U&~(s|picked);m;m&=m-1){
     int i=low(m),z=picked|(1<<i),front=0;
     for(int q=z;q;q&=q-1)front+=bool(link[low(q)]&~z);
     array<int,4> score={front,-pc(link[i]&picked),pc(link[i]),i};
     if(score<best){best=score;w=i;}
   }
   order.push_back(w);pos[w]=k;picked|=1<<w;
 }
 DD D(n);
 auto cube=[&](const vector<int>&t){
   vector<int> keys;for(int x:t)keys.push_back(3*pos[x/3]+x%3);
   sort(keys.rbegin(),keys.rend());int a=1;
   for(int x:keys){int r[3]={};r[x%3]=a;a=D.mk(x/3,r[0],r[1],r[2]);}
   return a;
 };
 auto sortdeep=[&](vector<int>&q){
   stable_sort(q.begin(),q.end(),[&](int a,int b){return D.row[a>>1][0]>D.row[b>>1][0];});
 };
 auto avoids=[&](const Terms&ts){
   vector<int>q;
   for(auto&t:ts)q.push_back(cube(t)^1);
   sortdeep(q);int a=1;
   for(int x:q)a=D.meet(a,x);
   return a;
 };
 int elig=avoids(empty),single[30]={};
 ll N=D.total(elig);
 for(int i:order)single[i]=D.meet(cube({3*i+2}),avoids(one[i]));
 vector<int> q;
 for(int i:order)if((safe>>i)&1)q.push_back(single[i]^1);
 sortdeep(q);int left=elig;
 for(int t:q)left=D.meet(left,t);
 int absolute=left;
 q.clear();for(int i:order)if(!((safe>>i)&1))q.push_back(single[i]^1);
 sortdeep(q);for(int t:q)absolute=D.meet(absolute,t);
 ll A=D.total(absolute);
 if(five){
   vector<array<int,3>> pairs;
   for(int i:order)if(!((safe>>i)&1))for(int j:order)if(i<j&&!((safe>>j)&1)){
     int both=D.meet(single[i],single[j]);
     if(both)pairs.push_back({-D.row[both>>1][0],i,j});
   }
   sort(pairs.begin(),pairs.end());
   for(auto q:pairs){
     int i=q[1],j=q[2],bad=D.meet(left,D.meet(single[i],single[j]));
     if(!bad)continue;
     bad=D.meet(bad,avoids(two[{i,j}]));
     left=D.meet(left,bad^1);
   }
 }
 ll leftN=D.total(left);
 assert(0<A&&A<=leftN&&leftN<=N);
 return {N,A,N-leftN,N-A,(ll)D.row.size()};
}
int main(){
 int np;cin>>np;
 for(int i=0;i<np;i++){Pat p;int n;cin>>p.cm>>p.f>>n;p.t.resize(n);for(int&x:p.t)cin>>x;pats.push_back(p);}
 int s,safe;while(cin>>s>>safe){
   try{auto r=solve(s,safe);cout<<s;for(ll x:r)cout<<" "<<x;cout<<endl;}
   catch(const runtime_error&){cout<<s<<" CAP"<<endl;}
 }
}
'''
cc=shutil.which("g++") or shutil.which("clang++")
assert cc,"C++ compiler unavailable"
with tempfile.TemporaryDirectory(prefix="paired_dd_") as td:
    path=Path(td)
    (path/"dd.cpp").write_text(src)
    subprocess.run([cc,"-std=c++17","-O3",str(path/"dd.cpp"),"-o",str(path/"dd")],check=True)
    (path/"in").write_text("\n".join(lines)+"\n")
    start=time.monotonic()
    with (path/"in").open() as fi,(path/"out").open("w") as fo:
        proc=subprocess.Popen([str(path/"dd")],stdin=fi,stdout=fo)
        try: proc.wait(timeout=245)
        except subprocess.TimeoutExpired:
            proc.kill(); proc.wait()
        assert proc.returncode in (0,-9)
    out={}
    for line in (path/"out").read_text().splitlines():
        q=line.split()
        if len(q)>=2: out[int(q[0])]=None if q[1]=="CAP" else tuple(map(int,q[1:]))
    expected={1740:(71795144,11529172,60265972,60265972),
              1862:(89170943,7911227,81259716,81259716),
              1866:(350209975,36284253,313925722,313925722),
              620:(1052638223,111735389,746205461,940902834),
              678:(695849929,27327280,592146075,668522649)}
    for s,v in expected.items():
        if out.get(s) is not None: assert out[s][:4]==v,(s,out[s],v)
    print("native counting seconds",round(time.monotonic()-start,1),"patterns",len(pats))
    for d in (6,5):
        good=[s for s in strata[d] if out.get(s) is not None]
        if not good: continue
        print(d,"completed",len(good),"node cap",sum(s in out and out[s] is None for s in strata[d]),
              "not reached",sum(s not in out for s in strata[d]),
              "sum eligible,absolute blockers,certified lower,upper",
              tuple(sum(out[s][i] for s in good) for i in range(4)),
              "largest node count",max(out[s][4] for s in good))
        for s in (min(good,key=lambda x:out[x][2]/out[x][0]),max(good,key=lambda x:out[x][2]/out[x][0])):
            print("extreme certified fraction",s,out[s])
```
