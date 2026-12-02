```python
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from shutil import which
from fractions import Fraction
import json

# Build the cyclic rows of the marks table from permutations, without GAP.
# Exhaustiveness test: for each H, form <H,x> for every double coset HxH,
# modulo conjugation by N(H). This also identifies precisely the maximal H.
cpp = r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using V=vector<int>;
struct Sub { V h, s; bool maximal=false; };
struct Scan {
 int d, n, cap, stamp=0;
 vector<string> p;
 V base, lut, inv, gen, seen, cyclic;
 vector<V> cg;
 vector<Sub> classes;
 map<V,int> classid;
 int mul(int a,int b) const {
   int k=0;
   for(int v:base) k=k*d+(unsigned char)p[a][(unsigned char)p[b][v]];
   return lut[k];
 }
 int conj(int a,int b) const {return mul(mul(a,b),inv[a]);}
 V span(const V& h,const V& s,int bound) {
   V q=h; ++stamp; for(int a:q) seen[a]=stamp;
   for(size_t i=0;i<q.size();++i) for(int b:s) {
     int a=mul(b,q[i]);
     if(seen[a]!=stamp){
       if((int)q.size()==bound) return {};
       seen[a]=stamp; q.push_back(a);
     }
   }
   sort(q.begin(),q.end()); return q;
 }
 int add(const V& h,const V& s) {
   auto found=classid.find(h);
   if(found!=classid.end()) return found->second;
   int id=classes.size(); classes.push_back({h,s}); classid[h]=id;
   vector<V> q{h};
   for(size_t i=0;i<q.size();++i) for(const V& c:cg) {
     V k; for(int a:q[i]) k.push_back(c[a]); sort(k.begin(),k.end());
     if(classid.emplace(k,id).second) q.push_back(move(k));
   }
   return id;
 }
 void go(string name,int expected,vector<string> gs){
   d=gs[0].size(); string e(d,0); iota(e.begin(),e.end(),0);
   unordered_map<string,int> ids; p={e}; ids[e]=0;
   for(size_t i=0;i<p.size();++i) for(const string& s:gs){
     string t(d,0);
     for(int j=0;j<d;++j)t[j]=s[(unsigned char)p[i][j]];
     if(ids.emplace(t,p.size()).second) p.push_back(t);
     if((int)p.size()>expected){cout<<name<<" invalid generators\n";return;}
   }
   n=p.size(); assert(n==expected); for(auto& s:gs)gen.push_back(ids.at(s));
   V rest(n); iota(rest.begin(),rest.end(),0); int cells=1;
   while(rest.size()>1){
     int b=-1,small=n+1;
     for(int j=0;j<d;++j){
       int c=count_if(rest.begin(),rest.end(),[&](int a){return p[a][j]==j;});
       if(c<small){small=c;b=j;}
     }
     assert(small<(int)rest.size()); base.push_back(b); cells*=d;
     rest.erase(remove_if(rest.begin(),rest.end(),[&](int a){return p[a][b]!=b;}),rest.end());
   }
   assert(cells<40000000); lut.assign(cells,-1); inv.resize(n);
   for(int i=0;i<n;++i){
     int k=0; for(int b:base)k=k*d+(unsigned char)p[i][b];
     assert(lut[k]<0); lut[k]=i;
     string t(d,0); for(int j=0;j<d;++j)t[(unsigned char)p[i][j]]=j;
     inv[i]=ids.at(t);
   }
   for(int s:gen){V c(n);for(int i=0;i<n;++i)c[i]=conj(s,i);cg.push_back(move(c));}
   // Every proper coset action of a nonabelian simple G embeds G in A_index.
   long long f=1;
   for(int i=2;;++i){f=f*i%(2*n);if(!f&&n%i==0){cap=n/i;break;}}
   seen.resize(n); cyclic.resize(n); V mass;
   for(int x=0;x<n;++x){
     V h{0}; for(int y=x;y;y=mul(x,y))h.push_back(y);
     sort(h.begin(),h.end()); cyclic[x]=add(h,x?V{x}:V{});
   }
   mass.resize(classes.size()); for(int j:cyclic)++mass[j];
   assert(accumulate(mass.begin(),mass.end(),0)==n);
   for(size_t i=1;i<classes.size();++i){
     V h=classes[i].h,s=classes[i].s, ng,ns=s, extra;
     vector<bool> in(n,false), visited(n,false);
     for(int a:h) in[a]=visited[a]=true;
     for(int a=0;a<n;++a)
       if(all_of(s.begin(),s.end(),[&](int b){return in[conj(a,b)];}))ng.push_back(a);
     V cur=h;
     for(int a:ng)if(!binary_search(cur.begin(),cur.end(),a)){
       ns.push_back(a);extra.push_back(a);cur=span(h,ns,ng.size());
     }
     assert(cur==ng); bool maximal=true;
     for(int x=1;x<n;++x)if(!visited[x]){
       V orb{x};visited[x]=true;
       auto put=[&](int y){if(!visited[y]){visited[y]=true;orb.push_back(y);}};
       for(size_t j=0;j<orb.size();++j){
         int a=orb[j];
         for(int b:s){put(mul(a,b));put(mul(b,a));}
         for(int b:extra)put(conj(b,a));
       }
       V news=s;news.push_back(x);V k=span(h,news,cap);
       if(!k.empty()){assert(k.size()>h.size());maximal=false;add(k,news);}
     }
     classes[i].maximal=maximal;
   }
   vector<pair<int,int>> actions;
   for(auto& C:classes)if(C.maximal){
     V hits(mass.size()); for(int x:C.h)++hits[cyclic[x]];
     int D=0, degree=n/C.h.size(); long long check=0;
     for(size_t j=0;j<mass.size();++j){
       assert((long long)degree*hits[j]%mass[j]==0);
       int mark=(long long)degree*hits[j]/mass[j];
       check+=(long long)mark*mass[j];if(!mark)D+=mass[j];
     }
     assert(check==n); actions.push_back({degree,D});
     if(325LL*D<89LL*n){
       cout<<"HIT "<<name<<" D="<<D<<" order="<<n<<" gens=";
       for(int a:C.s){cout<<"[";for(unsigned char v:p[a])cout<<(int)v<<",";cout<<"]";}
       cout<<" zero cyclic (order,normalizer,count):";
       for(size_t j=0;j<mass.size();++j)if(!hits[j]){
         int o=classes[j].h.size(),phi=0;
         for(int a=1;a<=o;++a)phi+=gcd(a,o)==1;
         cout<<" ("<<o<<","<<(long long)n*phi/mass[j]<<","<<mass[j]<<")";
       }
       cout<<" comparison "<<325LL*D<<" < "<<89LL*n<<"\n";
     }
   }
   sort(actions.begin(),actions.end());
   cout<<name<<" order="<<n<<" subgroup_classes="<<classes.size()+1<<" degree:D";
   for(auto a:actions)cout<<" "<<a.first<<":"<<a.second;
   cout<<endl;
 }
};
int main(){
 string name;int size,n,k;
 while(cin>>name>>size>>n>>k){
   vector<string> g(k,string(n,0));for(auto& a:g)for(char& x:a){int y;cin>>y;x=y;}
   Scan obj;obj.go(name,size,g);
 }
}
'''
def field(p, coeff):
    e=len(coeff); q=p**e
    poly=[tuple((v//p**i)%p for i in range(e)) for v in range(q)]
    def val(a): return sum(t%p*p**i for i,t in enumerate(a))
    def add(x,y): return val([a+b for a,b in zip(poly[x],poly[y])])
    def neg(x): return val([-a for a in poly[x]])
    def mul(x,y):
        t=[0]*(2*e-1)
        for i,a in enumerate(poly[x]):
            for j,b in enumerate(poly[y]): t[i+j]+=a*b
        for i in range(len(t)-1,e-1,-1):
            for j,c in enumerate(coeff): t[i-e+j]-=t[i]*c
        return val(t[:e])
    iv=[0]+[next(y for y in range(1,q) if mul(x,y)==1) for x in range(1,q)]
    return q,add,neg,mul,iv
groups=[]
def register(name,size,gs):
    d=len(gs[0]); assert all(sorted(g)==list(range(d)) for g in gs)
    groups.append((name,size,gs))
def psl2(p,f):
    q,A,N,M,I=field(p,f)
    gs=[[A(x,p**j) for x in range(q)]+[q] for j in range(len(f))]
    gs.append([q]+[N(I[x]) for x in range(1,q)]+[0])
    from math import gcd
    register(f"L2({q})",q*(q*q-1)//gcd(2,q-1),gs)
for p,f in [(5,[0]),(7,[0]),(2,[1,1,0]),(3,[1,0]),(11,[0]),(13,[0]),
            (17,[0]),(19,[0]),(2,[1,1,0,0]),(23,[0]),(5,[2,0]),(3,[1,2,0])]:
    psl2(p,f)
def cycle(d,*cycles):
    g=list(range(d))
    for c in cycles:
        for x,y in zip(c,c[1:]+c[:1]):g[x-1]=y-1
    return g
register("A7",2520,[cycle(7,[1,2,i]) for i in range(3,8)])
register("M11",7920,[cycle(11,list(range(1,12))),cycle(11,[3,7,11,8],[4,10,5,6])])

def geometry(name,q,A,M,I,predicate,fn,size):
    vs=[v for v in product(range(q),repeat=3)
        if any(v) and next(x for x in v if x)==1 and predicate(v)]
    ix={v:i for i,v in enumerate(vs)}
    def norm(v):
        a=I[next(x for x in v if x)]
        return tuple(M(a,x) for x in v)
    register(name,size,[[ix[norm(f(v))] for v in vs] for f in fn])
q,A,N,M,I=field(3,[0])
def trans(i,j):
    return lambda v:tuple(A(x,v[j]) if k==i else x for k,x in enumerate(v))
geometry("L3(3)",q,A,M,I,lambda v:True,
         [trans(i,j) for i in range(3) for j in range(3) if i!=j],5616)
q,A,N,M,I=field(3,[1,0])
def bar(x): return M(x,M(x,x))
def herm(v):
    x,y,z=v
    return A(A(M(x,bar(z)),M(y,bar(y))),M(z,bar(x)))==0
def uni(a,b):
    return lambda v:(A(v[0],A(M(N(bar(a)),v[1]),M(b,v[2]))),A(v[1],M(a,v[2])),v[2])
def w(v):return (v[2],N(v[1]),v[0])
us=[uni(a,next(b for b in range(q) if A(b,bar(b))==N(M(a,bar(a))))) for a in (1,3)]
geometry("U3(3)",q,A,M,I,herm,us+[uni(0,3),w],6048)
groups.sort(key=lambda t:t[1])
with TemporaryDirectory() as td:
    src=Path(td)/"marks.cpp"; exe=Path(td)/"marks";src.write_text(cpp)
    run([which("g++") or "c++","-std=c++17","-O3","-o",str(exe),str(src)],check=True)
    for name,size,gs in groups:
        data=f"{name} {size} {len(gs[0])} {len(gs)}\n"+" ".join(str(x) for g in gs for x in g)
        print(run([str(exe)],input=data,text=True,capture_output=True,check=True).stdout.strip(),flush=True)
```
