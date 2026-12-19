```python
import os, shutil, subprocess, tempfile
from pathlib import Path

# Self-contained: no files from the regression run are needed.
source = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <memory>
#include <numeric>
#include <tuple>
#include <vector>
#include <cstdlib>
using namespace std;
using U=uint32_t;
using W=uint64_t;
using C=array<int,4>;
constexpr int CAP=26;
int lo(U x){return __builtin_ctz(x);}
int pop(U x){return __builtin_popcount(x);}
U bit(int i){return U(1)<<i;}
struct H {
 int n=0;
 array<U,CAP> a{};
 vector<U> valid{0}, history;
 vector<pair<C,int>> req;
};
bool pathdfs(const H& g,int v,U free,int left){
 if(!left)return true;
 U select=g.a[v]&free;
 for(U t=select;t;t&=t-1)
   if(pathdfs(g,lo(t),free&~g.a[v],left-1))return true;
 return false;
}
bool haspath(const H& g){
 for(int i=0;i<g.n;i++)
   if(pathdfs(g,i,(bit(g.n)-1)^bit(i),6))return true;
 return false;
}
struct Col{
 int n,blocks;
 vector<W> data;
 W* row(int j){return data.data()+j*blocks;}
 Col(const vector<U>& v,int n):n(n),blocks((v.size()+63)/64),data(n*blocks){
   for(size_t i=0;i<v.size();i++)
     for(U t=v[i];t;t&=t-1)row(lo(t))[i/64]|=W(1)<<(i%64);
 }
};
shared_ptr<H> extend(const H& g,U m){
 auto p=make_shared<H>();
 auto& h=*p;
 int last=g.n;
 h.n=last+1;h.a=g.a;h.req=g.req;h.history=g.history;
 h.a[last]=m;
 for(U t=m;t;t&=t-1)h.a[lo(t)]|=bit(last);
 vector<U> raw=g.valid;
 for(U x:g.valid)raw.push_back(x|bit(last));
 if(last<5){h.valid=move(raw);return p;}
 Col col(raw,h.n);
 vector<W> live(col.blocks,~W(0));
 // A new obstruction must use the prospective vertex AND vertex 'last'.
 // On deleting the prospective vertex the other six form one or two
 // anticomplete paths. It must see exactly one endpoint per component.
 for(U cc=31;cc<bit(last);){
   U s=cc|bit(last), low=cc&-cc, next=cc+low;
   cc=next|(((cc^next)>>2)/low);
   int ds=0;U inner=0;bool ok=true;
   for(U t=s;t;t&=t-1){
     int v=lo(t),deg=pop(h.a[v]&s);
     if(deg>2){ok=false;break;}
     ds+=deg;
     if(deg==2)inner|=bit(v);
   }
   if(!ok||(ds!=8&&ds!=10))continue;
   array<int,2> x{},y{};int ng=0;
   for(U rem=s;rem;){
     if(ng==2){ok=false;break;}
     U front=rem&-rem,comp=front;
     while(front){
       U adj=0;
       for(U t=front;t;t&=t-1)adj|=h.a[lo(t)];
       front=adj&rem&~comp;comp|=front;
     }
     rem^=comp;
     U ends=comp&~inner;
     if(!ends){ok=false;break;}
     x[ng]=lo(ends);ends&=ends-1;
     y[ng]=ends?lo(ends):-1;
     ng++;
   }
   if(!ok)continue;
   array<const W*,6> interior{};
   int ni=0;
   for(U t=inner;t;t&=t-1)interior[ni++]=col.row(lo(t));
   const W *a=col.row(x[0]), *b=y[0]<0?nullptr:col.row(y[0]);
   const W *c=ng==1?nullptr:col.row(x[1]);
   const W *d=(ng==1||y[1]<0)?nullptr:col.row(y[1]);
   for(int j=0;j<col.blocks;j++){
     W bad=live[j]&(a[j]^(b?b[j]:0));
     if(c)bad&=c[j]^(d?d[j]:0);
     if(!bad)continue;
     for(int i=0;i<ni;i++)bad&=~interior[i][j];
     live[j]&=~bad;
   }
 }
 h.valid.clear();
 for(size_t i=0;i<raw.size();i++)
   if((live[i/64]>>(i%64))&1)h.valid.push_back(raw[i]);
 return p;
}
shared_ptr<H> seed(int mask){
 array<U,10> a{};
 auto edge=[&](int i,int j){a[i]|=bit(j);a[j]|=bit(i);};
 for(int i=0;i<5;i++)edge(i,i+1);
 for(int i=0;i<4;i++){edge(i,6+i);edge(5,6+i);}
 int b=0;
 for(int i=6;i<10;i++)for(int j=i+1;j<10;j++,b++)if(mask&(1<<b))edge(i,j);
 auto g=make_shared<H>();
 for(int i=0;i<10;i++){
   U m=a[i]&(bit(i)-1);
   if(!binary_search(g->valid.begin(),g->valid.end(),m)){
     H whole;whole.n=10;copy(a.begin(),a.end(),whole.a.begin());
     if(!haspath(whole))abort();
     return {};
   }
   g=extend(*g,m);
 }
 if(haspath(*g))abort();
 g->req.push_back({{0,1,2,3},5});
 for(int i=0;i<4;i++){
   C c{0,1,2,3};c[i]=4;sort(c.begin(),c.end());
   g->req.push_back({c,6+i});
 }
 return g;
}
struct Layout{
 int n; vector<C> q;vector<int> lookup;
 int key(C c)const{return ((c[0]*n+c[1])*n+c[2])*n+c[3];}
 int id(C c)const{return lookup[key(c)];}
 Layout(int n):n(n),lookup(n*n*n*n){
   for(int a=0;a<n;a++)for(int b=a;b<n;b++)
   for(int c=b;c<n;c++)for(int d=c;d<n;d++){
     C t{a,b,c,d};int i=q.size();q.push_back(t);
     do{lookup[key(t)]=i;}while(next_permutation(t.begin(),t.end()));
   }
 }
 template<class F> void product(U a,U b,U c,U d,F f)const{
   for(;a;a&=a-1){
     int ka=lo(a)*n;
     for(U tb=b;tb;tb&=tb-1){
       int kb=(ka+lo(tb))*n;
       for(U tc=c;tc;tc&=tc-1){
         const int* ptr=&lookup[(kb+lo(tc))*n];
         for(U td=d;td;td&=td-1)f(ptr[lo(td)]);
       }
     }
   }
 }
};
map<int,unique_ptr<Layout>> layouts;
Layout& layout(int n){
 auto& l=layouts[n];if(!l)l=make_unique<Layout>(n);return *l;
}
struct Game{
 const H& h;int n;U full;Layout& l;int nc;Col col;
 vector<W> avoid;
 vector<U> N,dom,S0,possible;
 array<array<U,256>,4> lut{};
 Game(const H& h):h(h),n(h.n),full(bit(n)-1),l(layout(n)),nc(l.q.size()),
   col(h.valid,n),avoid(size_t(n)*n*col.blocks),N(n),dom(n),S0(nc),possible(nc){
   for(int i=0;i<n;i++)N[i]=h.a[i]|bit(i);
   for(int i=0;i<n;i++)for(int j=0;j<n;j++){
     if(!(N[i]&~N[j]))dom[i]|=bit(j);
     W* p=&avoid[(i*n+j)*col.blocks];
     for(int w=0;w<col.blocks;w++)p[w]=~(col.row(i)[w]|col.row(j)[w]);
   }
   for(int k=0;k*8<n;k++)for(int m=1;m<(1<<min(8,n-k*8));m++)
     lut[k][m]=lut[k][m&(m-1)]|N[8*k+lo(m)];
   for(int j=0;j<nc;j++){
     C c=l.q[j];
     S0[j]=full&~(N[c[0]]|N[c[1]]|N[c[2]]|N[c[3]]);
     possible[j]=full&~(dom[c[0]]|dom[c[1]]|dom[c[2]]|dom[c[3]]);
   }
 }
 U cover(U s)const{
   return lut[0][s&255]|lut[1][(s>>8)&255]|lut[2][(s>>16)&255]|lut[3][s>>24];
 }
 int fresh(C d,int r,int mode,vector<U>* values=nullptr){
   const W* a=&avoid[(d[0]*n+d[1])*col.blocks];
   const W* b=&avoid[(d[2]*n+d[3])*col.blocks];
   const W* c=col.row(r);int cnt=0;
   for(int j=0;j<col.blocks;j++){
     W x=a[j]&b[j]&c[j];
     if(!x)continue;
     if(mode==0)return 1;
     cnt+=__builtin_popcountll(x);
     if(values)for(;x;x&=x-1)values->push_back(h.valid[64*j+__builtin_ctzll(x)]);
   }
   return cnt;
 }
 pair<vector<U>,int> solve(bool allow){
   vector<U> s=S0,seen(nc);
   vector<int> active(nc),stamp(nc,-1);
   iota(active.begin(),active.end(),0);
   vector<pair<int,U>> bad;
   int rounds=0;
   while(!active.empty()){
     bad.clear();
     for(int j:active){
       U t=possible[j]&~(cover(s[j])|seen[j]),gone=0;
       seen[j]|=t;
       for(;t;t&=t-1){
         int r=lo(t);
         if(!allow||!fresh(l.q[j],r,0))gone|=bit(r);
       }
       if(gone)bad.push_back({j,gone});
     }
     active.clear();
     for(auto [j,rs]:bad){
       C d=l.q[j];
       for(;rs;rs&=rs-1){
         int r=lo(rs);U ban=N[r],rb=bit(r);
         l.product(N[d[0]]&~ban,N[d[1]]&~ban,N[d[2]]&~ban,N[d[3]]&~ban,
                   [&](int i){
           if(s[i]&rb){
             s[i]^=rb;
             if(stamp[i]!=rounds){stamp[i]=rounds;active.push_back(i);}
           }
         });
       }
     }
     if(!active.empty())rounds++;
   }
   return {move(s),rounds};
 }
};
struct Task{shared_ptr<H> parent; C d{};U mask=0;bool root=true;};
struct Stats{int P=0;long long B=0,L=0,Uc=0,Wc=0,defer=0;int maxn=0,maxrnd=0; vector<U> deferred;};
void process(int m,Task task,vector<Task>& stack,Stats& st){
 auto h=task.parent;
 if(!task.root){
   if(h->n>=CAP){
     st.defer++;
     if(st.deferred.empty()){st.deferred=h->history;st.deferred.push_back(task.mask);}
     return;
   }
   int x=h->n;h=extend(*h,task.mask);
   h->history.push_back(task.mask);h->req.push_back({task.d,x});
 }
 Game g(*h);auto [s,rnd]=g.solve(true);
 st.maxn=max(st.maxn,h->n);st.maxrnd=max(st.maxrnd,rnd);
 for(auto [c,r]:h->req)if(!(s[g.l.id(c)]&bit(r))){st.L++;return;}
 tuple<int,int,int,int> best{INT32_MAX,0,0,0};
 vector<int> stamp(g.nc,-1);
 for(auto [c,r]:h->req){
   int ci=g.l.id(c);
   // All requirements have distinct robber vertices, including appended ones.
   g.l.product(g.N[c[0]],g.N[c[1]],g.N[c[2]],g.N[c[3]],[&](int j){
     if(stamp[j]==r)return;
     stamp[j]=r;
     if(s[j]&g.N[r])return;
     int count=g.fresh(g.l.q[j],r,1);
     if(count==0)abort();
     best=min(best,make_tuple(count,r,j,ci));
   });
 }
 auto [cnt,r,j,ci]=best;
 if(cnt!=INT32_MAX){
   vector<U> opts;C d=g.l.q[j];
   g.fresh(d,r,1,&opts);
   for(auto it=opts.rbegin();it!=opts.rend();it++)stack.push_back({h,d,*it,false});
   st.B++;return;
 }
 auto [exact,er]=g.solve(false);
 if(find(exact.begin(),exact.end(),U(0))!=exact.end()){st.Uc++;return;}
 if(haspath(*h))abort();
 st.Wc++;
 cout<<"WITNESS "<<m<<" open neighborhoods:";
 for(int i=0;i<h->n;i++)cout<<" "<<h->a[i];
 long long states=0;for(U x:exact)states+=pop(x);
 cout<<" exact states/configurations/rounds "<<states<<" "<<g.nc<<" "<<er<<endl;
}
int main(){
 using clock=chrono::steady_clock;
 auto started=clock::now();
 auto elapsed=[&](){return chrono::duration<double>(clock::now()-started).count();};
 array<Stats,64> stats{};
 array<vector<Task>,64> jobs;
 for(int m=0;m<64;m++){
   auto h=seed(m);
   if(!h)stats[m].P=1;
   else jobs[m].push_back({h});
 }
 long long visits=0;
 for(bool any=true;any&&elapsed()<249;){
   any=false;
   for(int m=0;m<64&&elapsed()<249;m++)if(!jobs[m].empty()){
     any=true;
     Task t=move(jobs[m].back());jobs[m].pop_back();
     process(m,t,jobs[m],stats[m]);visits++;
     if(visits%25000==0)cout<<"progress "<<visits<<" seconds "<<elapsed()<<endl;
   }
 }
 cout<<"invalid:";
 for(int m=0;m<64;m++)if(stats[m].P)cout<<" "<<m;
 cout<<"\nmask branch contradiction maxOrder maxStrictRounds stalled capPending workPending verifiedWitnesses\n";
 for(int m=0;m<64;m++){
   auto& s=stats[m];if(s.P)continue;
   cout<<m<<" "<<s.B<<" "<<s.L<<" "<<s.maxn<<" "<<s.maxrnd<<" "
       <<s.Uc<<" "<<s.defer<<" "<<jobs[m].size()<<" "<<s.Wc<<"\n";
   if(!jobs[m].empty()||s.defer){
     vector<U> hist=s.deferred;
     if(!jobs[m].empty()){
       const auto&t=jobs[m].back();
       hist=t.parent->history;if(!t.root)hist.push_back(t.mask);
     }
     cout<<"example pending history for "<<m<<":";
     for(U v:hist)cout<<" "<<v;
     cout<<"\n";
   }
 }
 cout<<"elapsed "<<elapsed()<<endl;
}
'''
compiler = shutil.which('g++') or shutil.which('clang++')
if compiler is None:
    print('No C++ compiler; use self-contained Python on next run.')
else:
    with tempfile.TemporaryDirectory() as td:
        file = Path(td)/'seed.cc'
        exe = Path(td)/'search'
        file.write_text(source)
        subprocess.run([compiler,'-std=c++17','-O3','-DNDEBUG',str(file),'-o',str(exe)],
                       check=True)
        subprocess.run([str(exe)],check=True)
```
