```python
from tempfile import TemporaryDirectory
from pathlib import Path
from subprocess import run, Popen, PIPE
from shutil import which
from fractions import Fraction
from math import prod
from collections import defaultdict
import time

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <memory>
#include <random>
#include <set>
#include <string>
#include <vector>
using namespace std;
using P=vector<int>;
using U=uint64_t;
using Z=__uint128_t;
string dec(Z x){return x<10?string(1,'0'+int(x)):dec(x/10)+char('0'+int(x%10));}
Z gu(int m){Z z=Z(1)<<(m*(m-1)/2);for(int i=1;i<=m;i++)z*= (1<<i)-(i%2?-1:1);return z;}
Z gg(int m){Z z=Z(1)<<(m*(m-1)); z*=(1<<m)-(m%2?-1:1);for(int i=1;i<m;i++)z*=(1<<(2*i))-1;return z;}
int bit(int x){return __builtin_ctz(unsigned(x));}
int high(int x){return 31-__builtin_clz(unsigned(x));}
struct Basis{
 array<int,12> p{},mask{};
 pair<int,int> red(int x) const {
   int a=0;while(x && p[high(x)]){int k=high(x);x^=p[k];a^=mask[k];}return {x,a};
 }
 bool add(int x,int a=0){auto [r,b]=red(x);if(!r)return false;p[high(r)]=r;mask[high(r)]=a^b;return true;}
};
U mix(U x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}
struct Space{
 int m=0,d=0,n=0;
 P V,J,F,q,sw;mt19937 rng;
 void init(int mm){
  m=mm;d=2*m;n=1<<d;rng.seed(84031+m);
  for(int x=0;x<n;x++){
   int a=x&((n-1)/3),b=(x>>1)&((n-1)/3);
   V.push_back(x);J.push_back(b|((a^b)<<1));F.push_back(x^b);
   q.push_back(__builtin_parity(unsigned(a|b)));sw.push_back((a<<1)|b);
  }
 }
 int B(int x,int y)const{return __builtin_parity(unsigned(sw[x]&y));}
 int parity(const P& h)const{Basis p;int k=0;for(int e=1;e<n;e*=2)k+=p.add(e^h[e]);return k%2;}
 P tab(const P& c)const{P h(n);for(int i=0;i<d;i++){int e=1<<i;for(int j=0;j<e;j++)h[e+j]=h[j]^c[i];}return h;}
 P draw(bool anti){
  P v=V,c;
  while(int(c.size())<d){
   P ns;for(int x:v)if(q[x])ns.push_back(x);
   int x=ns[rng()%ns.size()], y=J[x];c.push_back(x);c.push_back(anti?x^y:y);
   P w;for(int z:v)if(!B(x,z)&&!B(y,z))w.push_back(z);swap(v,w);
  }return tab(c);
 }
} space[7];
int dot(int mask,const P& c){int x=0;for(;mask;mask&=mask-1)x^=c[bit(mask)];return x;}
struct Stage{int v,b,rel;P gen;};
struct Elem{
 Space& s;P h;bool field;string name;vector<U> col;
 pair<U,U> sig={0,0};vector<Stage> stages;P basis,coords;
 Elem(int m,P hh,bool f,string nm):s(space[m]),h(move(hh)),field(f),name(nm),col(s.n){
  for(int v=0;v<s.n;v++){
   U c=s.q[v];int x=v;
   for(int k=1;k<=s.d+1;k++){
    x=h[x];int t=(x==v)+2*s.B(v,x);
    if(f)t+=4*(x==s.J[v])+8*(x==(s.J[v]^v))+16*s.B(s.J[v],x);
    c=c*37+t+1;
   }
   col[v]=c;U a=mix(c);sig.first+=a;sig.second+=a*a;
  }
 }
 void plan(){
  if(!stages.empty())return;
  P starts;for(int e=1;e<s.n;e*=2)starts.push_back(e);
  mt19937 gen(9481);for(int j=0;j<48;j++)starts.push_back(1+gen()%(s.n-1));
  Basis p;
  while(int(basis.size())<s.d){
   int best=-1;Stage chosen{};Basis saved;
   for(int v:starts){
    if(!p.red(v).first)continue;
    int x=v,b=basis.size(),r;
    Basis t=p;P g;
    for(;;){
     auto z=t.red(x);if(!z.first){r=z.second;break;}
     t.add(x,1<<(b+g.size()));g.push_back(x);
     if(field){int y=s.J[x];bool ok=t.add(y,1<<(b+g.size()));assert(ok);g.push_back(y);}
     x=h[x];
    }
    P cb=basis;cb.insert(cb.end(),g.begin(),g.end());Basis bp;int gr=0;
    for(int y:cb){int row=0;for(int j=0;j<int(cb.size());j++)row|=s.B(y,cb[j])<<j;gr+=bp.add(row);}
    int score=100*int(g.size())+gr;
    if(score>best){best=score;chosen={v,b,r,g};saved=t;}
    if(int(cb.size())==s.d)break;
   }
   assert(best>=0);stages.push_back(chosen);
   basis.insert(basis.end(),chosen.gen.begin(),chosen.gen.end());p=saved;
  }
  for(int e=1;e<s.n;e*=2){auto z=p.red(e);assert(z.first==0);coords.push_back(z.second);}
 }
};
struct Choice{int w,rem;P xs;};
struct Level{int mask;vector<Choice> ch;};
struct Search{
 Elem &a,&b;Space& s;vector<Level> lv;
 Search(Elem& x,Elem& y):a(x),b(y),s(x.s){
  a.plan();
  for(auto& st:a.stages){
   Level l;int pm=(1<<st.b)-1;l.mask=st.rel&pm;
   for(int w:s.V)if(a.col[st.v]==b.col[w]){
    int h=w;P xs;bool ok=true;
    for(int i=0;i<int(st.gen.size());i++){
     int z=h;
     if(a.field && (i%2))z=s.J[h];
     if(!a.field || (i%2))h=b.h[h];
     if(s.q[z]!=s.q[st.gen[i]]){ok=false;break;}
     for(int j=0;j<i;j++)if(s.B(z,xs[j])!=s.B(st.gen[i],st.gen[j])){ok=false;break;}
     if(!ok)break;
     xs.push_back(z);
    }
    if(!ok)continue;
    h^=dot(st.rel>>st.b,xs);
    if(!l.mask && h)continue;
    l.ch.push_back({w,h,move(xs)});
   }
   lv.push_back(move(l));
  }
 }
 bool allowed(int k,const Choice& c,const P& fixed,int rem) const{
  if(rem!=c.rem)return false;
  auto& st=a.stages[k];
  for(int i=0;i<int(c.xs.size());i++)for(int j=0;j<st.b;j++)
    if(s.B(c.xs[i],fixed[j])!=s.B(st.gen[i],a.basis[j]))return false;
  return true;
 }
 bool put(const Choice& c,Basis& p)const{for(int z:c.xs)if(!p.add(z))return false;return true;}
 bool ext(int k,P& fixed,const Basis& p,P& ans){
  if(k==int(lv.size())){
   P cols;for(int mask:a.coords)cols.push_back(dot(mask,fixed));
   ans=s.tab(cols);
   for(int v:s.V)assert(s.q[ans[v]]==s.q[v] && ans[a.h[v]]==b.h[ans[v]]
       && (!a.field || ans[s.J[v]]==s.J[ans[v]]));
   return true;
  }
  int need=dot(lv[k].mask,fixed);
  for(auto& c:lv[k].ch)if(allowed(k,c,fixed,need)){
   Basis t=p;if(!put(c,t))continue;
   fixed.insert(fixed.end(),c.xs.begin(),c.xs.end());
   if(ext(k+1,fixed,t,ans))return true;
   fixed.resize(a.stages[k].b);
  }return false;
 }
 pair<Z,bool> central(){
  Z z=1;bool odd=false;P fixed;Basis p;
  for(int k=0;k<int(lv.size());k++){
   auto& st=a.stages[k];int need=dot(lv[k].mask,fixed);
   P orbit={st.v};vector<char> seen(s.n);seen[st.v]=1;
   vector<P> gens;
   for(auto& c:lv[k].ch)if(!seen[c.w]&&allowed(k,c,fixed,need)){
    Basis t=p;if(!put(c,t))continue;
    P f=fixed,ans;f.insert(f.end(),c.xs.begin(),c.xs.end());
    if(!ext(k+1,f,t,ans))continue;
    odd|=s.parity(ans);gens.push_back(move(ans));
    for(size_t j=0;j<orbit.size();j++)for(auto& gen:gens){
     int u=gen[orbit[j]];if(!seen[u]){orbit.push_back(u);seen[u]=1;}
    }
   }
   z*=orbit.size();
   for(int v:st.gen){fixed.push_back(v);p.add(v);}
  }return {z,odd};
 }
};
pair<Z,bool> central(Elem& a){
 auto& s=a.s;if(a.h==s.V)return a.field?make_pair(gu(s.m),false):make_pair(2*gg(s.m),true);
 if(a.h[1]==2 || a.h[1]==3){
  bool ok=true;for(int x:s.V)if(a.h[x]!=(s.J[x]^(a.h[1]==3?x:0))){ok=false;break;}
  if(ok)return {gu(s.m),false};
 }
 return Search(a,a).central();
}
bool equiv(Elem& a,Elem& b,bool allowOdd){
 if(a.sig!=b.sig)return false;
 Search z(a,b);P f,ans;Basis p;
 return z.ext(0,f,p,ans) && (allowOdd || !a.s.parity(ans));
}
using Ref=shared_ptr<Elem>;
vector<Ref> cats[2][7];
string alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789";
int letters[2]={0,0};
void cat(int m,int anti){
 auto& s=space[m];auto& l=cats[anti][m];Z left=gu(m);
 map<pair<U,U>,vector<Ref>> buckets;
 auto add=[&](P h,string nm){
  auto a=make_shared<Elem>(m,move(h),true,nm);
  auto& bucket=buckets[a->sig];for(auto& b:bucket)if(equiv(*a,*b,true))return;
  auto [c,odd]=central(*a);assert(!odd && !(gu(m)%c) && left>=gu(m)/c);left-=gu(m)/c;
  if(nm.empty()){
   a->name=alphabet.at(letters[anti]++);
   cout<<"B "<<m<<" "<<anti<<" "<<a->name;
   for(int i=0;i<s.d;i+=anti?1:2)cout<<" "<<a->h[1<<i];cout<<endl;
  }
  bucket.push_back(a);l.push_back(a);
 };
 set<string> tried;
 for(int i=1;i<=m/2;i++)for(auto& a:cats[anti][i])for(auto& b:cats[anti][m-i]){
  string nm=a->name+b->name;sort(nm.begin(),nm.end());
  if(!tried.insert(nm).second)continue;
  int n=a->s.n;P h(s.n);for(int v:s.V)h[v]=a->h[v%n]+n*b->h[v/n];add(move(h),nm);
 }
 if(left)add(anti?s.F:s.V,"");
 int trials=0;
 while(left && trials<200000){
  add(s.draw(anti),"");trials++;
  if(trials%10000==0)cout<<"progress "<<m<<" "<<anti<<" "<<dec(left)<<" "<<trials<<endl;
 }
 assert(!left);cout<<"CAT "<<m<<" "<<anti<<" "<<l.size()<<" "<<trials<<endl;
}
void fuse(int m){
 map<pair<U,U>,vector<pair<Ref,bool>>> buckets;
 for(int anti=0;anti<=(m%2==0);anti++)for(auto& u:cats[anti][m]){
  auto a=make_shared<Elem>(m,u->h,false,u->name);
  auto& bucket=buckets[a->sig];bool hit=false;
  for(auto& [b,odd]:bucket)if(equiv(*a,*b,odd)){hit=true;break;}
  if(hit)continue;
  auto [c,odd]=central(*a);if(odd)c/=2;bucket.push_back({a,odd});
  int ord=1;
  for(int e=1;e<a->s.n;e*=2){int t=1,x=a->h[e];while(x!=e){x=a->h[x];t++;}ord=lcm(ord,t);}
  cout<<"R "<<m<<" "<<(anti?"~":"")<<a->name<<" "<<ord<<" "<<dec(c)<<endl;
 }
 cout<<"END "<<m<<endl;
}
int main(){for(int m=1;m<=6;m++){
 space[m].init(m);cat(m,0);cat(m,1);if(m>=3)fuse(m);
}}
'''
with TemporaryDirectory() as td:
    import subprocess
    cpp = Path(td)/"test.cpp"
    cpp.write_text(src)
    exe = str(Path(td)/"test")
    run([which("g++") or "clang++", "-std=c++17", "-O2", str(cpp), "-o", exe], check=True)
    t = time.monotonic()
    p = Popen([exe], stdout=PIPE, text=True)
    rows = defaultdict(list)
    for line in p.stdout:
        w = line.split()
        if w[0] == "R":
            _, m, name, order, c = w
            rows[int(m)].append((name, int(order), int(c)))
        elif w[0] == "END":
            m = int(w[1])
            s = sum(Fraction(1,c) for _,_,c in rows[m])
            g = 2**(m*(m-1))*(2**m-(-1)**m)*prod(4**i-1 for i in range(1,m))
            print("FUSED",m,len(rows[m]),"S",s,"delta",1-s,"D",(1-s)*g,
                  "gap",(236-325*s)*g,"seconds",round(time.monotonic()-t,1), flush=True)
            groups = defaultdict(list)
            for name,o,c in rows[m]:
                groups[o,c].append(name)
            print("order/centralizer: representatives", " ".join(
                f"{o}/{c}:{','.join(names)}" for (o,c),names in sorted(groups.items())), flush=True)
        else:
            print(line.rstrip(),flush=True)
    assert p.wait() == 0
```
