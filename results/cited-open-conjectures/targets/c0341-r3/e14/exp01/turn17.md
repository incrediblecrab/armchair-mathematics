```python
import itertools as it, shutil, subprocess, tempfile, time
from pathlib import Path
from collections import Counter
from fractions import Fraction
import networkx as nx

G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
ix = {e:i for i,e in enumerate(E)}
U = (1<<30)-1
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

aut = [[1<<ix[tuple(sorted((a[u],a[v])))] for u,v in E]
       for a in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
inc = [sum(1<<i for i,e in enumerate(E) if v in e) for v in G]
L = [0]; strata = {}
for d in range(1,7):
    new = []; seen = set(); sizes = {}
    for s in L:
        for i in bits(U^s):
            t = s | 1<<i
            if t in seen: continue
            I = list(bits(t))
            orb = {sum(a[j] for j in I) for a in aut}
            seen.update(orb)
            if any((m&t).bit_count()>2 for m in inc): continue
            H = nx.Graph([E[j] for j in I])
            if not nx.is_bipartite(H): continue
            r = min(orb); new.append(r)
            if d>=5 and not nx.is_connected(H): sizes[r] = len(orb)
    L = sorted(new)
    if d>=5: strata[d] = sizes
assert [len(strata[d]) for d in (5,6)]==[863,2583]
assert len(aut)==120 and nx.check_planarity(G)[0]

# Audit all destinations without relying on any connected even-cycle stratum.
for d in (6,5):
    dest = Counter()
    for s in strata[d]:
        H = nx.Graph([E[j] for j in bits(s)])
        for i in bits(U^s):
            K = H.copy()
            K.add_edge(*E[i])
            if not nx.is_bipartite(K): tag = "ineligible odd unit cycle"
            elif max(dict(K.degree()).values())>2: tag = "branching"
            elif not nx.is_connected(K): tag = "disconnected degree <=2"
            elif sum(z==1 for _,z in K.degree())==2: tag = "path"
            else: raise AssertionError(("uncertified connected cycle",d,s,i))
            dest[tag] += 1
    print("single-promotion skeleton incidences",d,dict(dest),flush=True)

# Audit the reduction to induced cycles and the impossibility of rescuing
# an ineligible single by promoting additional threes.
for L0 in (3,5,7):
    for a in range(1,L0):
        for q in (1,2,3,4):
            b = L0-a
            h,k = 2*q,9-2*q
            lengths = (a+h,b+k) if (a+h)%2 else (a+k,b+h)
            assert all(z%2 for z in lengths) and min(lengths)<=7
C = set()
def visit(P):
    for w in G[P[-1]]:
        if w<=P[0] or w in P or any(G.has_edge(w,u) for u in P[1:-1]): continue
        Q = P+[w]
        if len(Q)>=3 and G.has_edge(w,Q[0]):
            C.add(tuple(sorted(ix[tuple(sorted(e))] for e in zip(Q,Q[1:]+Q[:1]))))
        elif len(Q)<7: visit(Q)
for v in G: visit([v])
pats = set()
for I in C:
    for total in (3,5,7):
        for cut in it.combinations(range(1,total),len(I)-1):
            lens = [v-u for u,v in zip((0,)+cut,cut+(total,))]
            assert max(lens)<=5
            a = [{1:4,2:1,3:3,4:2,5:2}[t] for t in lens]
            pats.add((sum(1<<i for i in I),sum(1<<i for i,l in zip(I,a) if l==4),
                      tuple(3*i+l-1 for i,l in zip(I,a) if l!=4)))
assert len(pats)==872
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <unordered_map>
#include <vector>
using namespace std;
using ll=long long;
using Key=array<int,4>;
int low(int v){return __builtin_ctz((unsigned)v);}
int pc(int v){return __builtin_popcount((unsigned)v);}
struct Hash{
 size_t operator()(const Key&k) const{
   uint64_t v=k[0]+3245431;
   for(int i=1;i<=3;i++){v^=k[i]+0x9e3779b9+(v<<6)+(v>>2);v*=0x9e3779b185ebca87ULL;}
   return v^(v>>31);
 }
};
struct Pat{int cm,f;vector<int> t;};
vector<Pat> pats;
struct DD{
 int n;vector<Key> row;unordered_map<Key,int,Hash> un;
 unordered_map<uint64_t,int> cache;vector<ll> pow3,sz;
 DD(int n):n(n),row({{n,0,0,0}}),pow3(n+1,1){
   for(int i=1;i<=n;i++)pow3[i]=3*pow3[i-1];
 }
 int mk(int k,int a,int b,int c){
   if(a==b&&a==c)return a;
   int sign=a&1;Key q{k,a^sign,b^sign,c^sign};
   auto z=un.find(q);if(z!=un.end())return (z->second<<1)^sign;
   int id=row.size();un.emplace(q,id);row.push_back(q);return (id<<1)^sign;
 }
 int meet(int a,int b){
   if(a>b)swap(a,b);
   if(a==0||a==(b^1))return 0;
   if(a==1||a==b)return b;
   uint64_t key=((uint64_t)a<<32)|(unsigned)b;
   auto z=cache.find(key);if(z!=cache.end())return z->second;
   auto A=row[a>>1],B=row[b>>1];int k=min(A[0],B[0]),r[3];
   for(int j=0;j<3;j++)r[j]=meet(A[0]==k?(A[j+1]^(a&1)):a,B[0]==k?(B[j+1]^(b&1)):b);
   int w=mk(k,r[0],r[1],r[2]);cache.emplace(key,w);return w;
 }
 ll suffix(int a){
   int id=a>>1,k=row[id][0];if(id==0)return a;
   ll &f=sz[id];
   if(f<0){f=0;for(int j=1;j<=3;j++){int v=row[id][j];f+=pow3[row[v>>1][0]-k-1]*suffix(v);}}
   return a&1?pow3[n-k]-f:f;
 }
 ll total(int a){sz.resize(row.size(),-1);return pow3[row[a>>1][0]]*suffix(a);}
};
pair<ll,ll> count(int s){
 const int U=(1<<30)-1,n=30-pc(s);set<vector<int>> base,one[30];
 for(auto &p:pats){
   if((p.cm&s)&~p.f)continue;
   int x=p.f&~s;
   if(!x)base.insert(p.t);
   else if(pc(x)==1)one[low(x)].insert(p.t);
 }
 int link[30]={},pos[30]={};vector<int>order;
 auto addlink=[&](int extra,const vector<int>&t){
   int a=extra;for(int x:t)a|=1<<(x/3);
   for(int m=a;m;m&=m-1)link[low(m)]|=a^(1<<low(m));
 };
 for(auto&t:base)addlink(0,t);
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
 auto avoids=[&](const set<vector<int>>&ts){
   vector<int>q;for(auto&t:ts)q.push_back(cube(t)^1);
   sortdeep(q);int a=1;for(int x:q)a=D.meet(a,x);return a;
 };
 int elig=avoids(base);ll N=D.total(elig);
 vector<int> q;
 for(int i:order)q.push_back(D.meet(cube({3*i+2}),avoids(one[i]))^1);
 sortdeep(q);int blocked=elig;for(int t:q)blocked=D.meet(blocked,t);
 ll A=D.total(blocked);assert(0<A&&A<N);return {N,A};
}
int main(){
 int np;cin>>np;
 for(int i=0;i<np;i++){Pat p;int n;cin>>p.cm>>p.f>>n;p.t.resize(n);for(int&x:p.t)cin>>x;pats.push_back(p);}
 int s;while(cin>>s){auto r=count(s);cout<<s<<" "<<r.first<<" "<<r.second<<"\n";}
}
'''
lines = [str(len(pats))]
for cm,f,t in sorted(pats): lines.append(" ".join(map(str,(cm,f,len(t),*t))))
for d in (6,5): lines.extend(map(str,sorted(strata[d])))
with tempfile.TemporaryDirectory(prefix="paired_census_") as td:
    path = Path(td); (path/"c.cpp").write_text(src)
    cc = shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-std=c++17","-O3",str(path/"c.cpp"),"-o",str(path/"c")],check=True)
    proc = subprocess.run([str(path/"c")],input="\n".join(lines)+"\n",capture_output=True,
                          check=True,text=True,timeout=255)
out = {s:(n,b) for s,n,b in (map(int,line.split()) for line in proc.stdout.splitlines())}
for d,(N,B) in [(5,(879229556651,68851477770)),(6,(320398053150,32195783172))]:
    S = strata[d]
    assert (sum(out[s][0] for s in S),sum(out[s][1] for s in S))==(N,B)
    n = sum(S[s]*out[s][0] for s in S)
    b = sum(S[s]*out[s][1] for s in S)
    frac = lambda s: 1-Fraction(out[s][1],out[s][0])
    lo = min(S,key=frac); hi = max(S,key=frac)
    print("unit edges",d,"labeled skeletons",sum(S.values()),
          "fully labeled (eligible,inherited,direct)",(n,n-b,b),
          "representative (eligible,inherited,direct)",(N,N-B,B),
          "extreme inherited proportions",(lo,str(frac(lo))),(hi,str(frac(hi))),flush=True)
print("exact SAT pivot coloring counts checking direct cases",
      {5:31253+94776+61703,6:77907+82132+141605})
```
