```python
import base64, zlib, tempfile, subprocess
from pathlib import Path

src = r'''
#include <bits/stdc++.h>
using namespace std;
using V=unsigned; using F=uint64_t;
int pc(V x){return __builtin_popcount(x);}
int ix(V x){return __builtin_ctz(x);}
V bit(int x){return 1u<<x;}
#define EACH(i,x) for(V h##i=(x);h##i;h##i&=h##i-1)if(int i=ix(h##i);true)
#define FACES(i,x) for(F h##i=(x);h##i;h##i&=h##i-1)if(int i=__builtin_ctzll(h##i);true)
struct T{
 int n=0; unsigned char d[20]{},r[20][20]{};
 int pos(int a,int b)const{for(int j=0;j<d[a];++j)if(r[a][j]==b)return j;abort();}
 void ins(int a,int j,int b){memmove(r[a]+j+1,r[a]+j,d[a]-j);r[a][j]=b;++d[a];}
 T split(int v,int i,int j)const{
  T t=*this;int z=t.n++,k=d[v],a=r[v][i],b=r[v][j];
  t.ins(a,pos(a,v)+1,z);t.ins(b,pos(b,v),z);
  for(int l=(j+1)%k;l!=i;l=(l+1)%k){int w=r[v][l];t.r[w][pos(w,v)]=z;}
  t.d[v]=0;for(int l=i;l<=j;++l)t.r[v][t.d[v]++]=r[v][l];t.r[v][t.d[v]++]=z;
  for(int l=j;;l=(l+1)%k){t.r[z][t.d[z]++]=r[v][l];if(l==i)break;}
  t.r[z][t.d[z]++]=v;return t;
 }
 string canon()const{
  unsigned char best[150],tmp[150];int len=7*n-12;
  memset(best,255,len);int maxd=*max_element(d,d+n),keybest=-1;
  for(int a=0;a<n;++a)if(d[a]==maxd)for(int j=0;j<d[a];++j)for(int s:{1,-1}){
   int k=d[a],key=(d[r[a][j]]*32+d[r[a][(j+s+k)%k]])*32+d[r[a][(j-s+k)%k]];
   if(key<keybest)continue;if(key>keybest){keybest=key;memset(best,255,len);}
   int lab[20],inv[20],start[20];fill(lab,lab+n,-1);lab[a]=0;inv[0]=a;start[0]=j;
   int m=1,used=0,cmp=0;
   for(int x=0;x<m;++x){
    int v=inv[x],p=start[x],from=used;tmp[used++]=d[v];
    for(int q=0;q<d[v];++q){
     int w=r[v][p];if(lab[w]<0){lab[w]=m;inv[m]=w;start[m++]=pos(w,v);}
     tmp[used++]=lab[w];p+=s;if(p==d[v])p=0;else if(p<0)p=d[v]-1;
    }
    if(!cmp)cmp=memcmp(tmp+from,best+from,used-from);
    if(cmp>0)break;
   }
   if(cmp<0){assert(used==len);memcpy(best,tmp,len);}
  }
  return string((char*)best,len);
 }
 T()=default;
 T(const string&s,int k):n(k){
  int p=0;for(int v=0;v<n;++v){d[v]=s[p++];memcpy(r[v],s.data()+p,d[v]);p+=d[v];}
  assert(p==(int)s.size());
 }
 void check()const{
  V a[20]{};int ed=0;
  for(int v=0;v<n;++v){
   assert(d[v]>=4);ed+=d[v];
   for(int j=0;j<d[v];++j){int w=r[v][j],t=r[v][(j+1)%d[v]];
    assert(w!=v && w<n && !(a[v]&bit(w)));a[v]|=bit(w);
    assert(r[w][(pos(w,t)+1)%d[w]]==v);
   }
  }
  assert(ed==6*n-12);for(int v=0;v<n;++v)EACH(w,a[v])assert(pc(a[v]&a[w])==2);
 }
};
vector<string> parents(int N){
 T t;t.n=6;
 for(int i=0;i<4;++i){
  t.d[i]=4;t.r[i][0]=(i+1)%4;t.r[i][1]=4;t.r[i][2]=(i+3)%4;t.r[i][3]=5;
  t.r[4][i]=i;t.r[5][i]=3-i;
 }
 t.d[4]=t.d[5]=4;t.check();vector<string> p={t.canon()};
 for(int n=6;n<N;++n){
  unordered_set<string> q;q.reserve(5*p.size());
  for(auto&s:p){
   T a(s,n);
   for(int v=0;v<n;++v)for(int i=0;i<a.d[v];++i)
    for(int j=i+2;j<a.d[v]&&j-i<=a.d[v]-2;++j)q.insert(a.split(v,i,j).canon());
  }
  p.clear();p.reserve(q.size());for(auto&s:q)p.push_back(s);
 }
 sort(p.begin(),p.end());return p;
}
struct Stats{long long cores=0,univ=0,leaves=0,mins=0,nodes=0,strong=0,weak=0,worst=0;} st;
struct Core{
 int n,nf=0;V all,adj[20]{},face[34]{},cc[4]{}; F inc[20]{},af;
 int ord[20],col[20];vector<V> ds;vector<pair<V,F>> clauses;
 Core(const T&t,int del):n(t.n-1),all(bit(n)-1){
  auto idx=[del](int v){return v-(v>del);};
  for(int v=0;v<t.n;++v)if(v!=del){
   int a=idx(v);
   for(int j=0;j<t.d[v];++j){
    int b=t.r[v][j],c=t.r[v][(j+1)%t.d[v]];
    if(b!=del)adj[a]|=bit(idx(b));
    if(v<b&&v<c&&b!=del&&c!=del){
     face[nf]=bit(a)|bit(idx(b))|bit(idx(c));EACH(w,face[nf])inc[w]|=F(1)<<nf;++nf;
    }
   }
  }
  assert(nf==2*t.n-4-t.d[del]);af=(F(1)<<nf)-1;
 }
 V defects()const{
  V d=0;for(int i=0;i<n;++i){V a=adj[i];
   if(!!(cc[0]&a)+!!(cc[1]&a)+!!(cc[2]&a)+!!(cc[3]&a)<3)d|=bit(i);
  }return d;
 }
 void order(const V* e){
  V used=0;for(int j=0;j<n;++j){
   int best=-1,v=-1;EACH(i,all^used){
    int s=32*pc(e[i]&used)+pc(e[i]);if(s>best)best=s,v=i;
   }ord[j]=v;used|=bit(v);
  }
 }
 bool proper(int j,int used){
  if(j==n){
   ++st.leaves;V d=defects();if(!d){ds.assign(1,0);return true;}
   for(V e:ds)if((e&d)==e)return false;
   ds.erase(remove_if(ds.begin(),ds.end(),[&](V e){return (e&d)==d;}),ds.end());
   ds.push_back(d);return false;
  }
  int v=ord[j];V b=bit(v);
  for(int k=0;k<min(4,used+1);++k)if(!(adj[v]&cc[k])){
   cc[k]|=b;bool ok=proper(j+1,max(used,k+1));cc[k]^=b;if(ok)return true;
  }return false;
 }
 V eq[20],last[20][20],pen[20][20];int nl[20],np[20];
 int seen(V a)const{return !!(cc[0]&a)+2*!!(cc[1]&a)+4*!!(cc[2]&a)+8*!!(cc[3]&a);}
 bool color(int j,int used){
  if(j==n)return true;int v=ord[j];V b=bit(v);
  V allow=(bit(min(4,used+1))-1)&~seen(eq[v]);if(!allow)return false;
  for(int l=0;l<nl[j];++l){V s=seen(last[j][l]);if(pc(s)<2)return false;if(pc(s)==2)allow&=~s;}
  for(int l=0;l<np[j];++l){V s=seen(pen[j][l]);if(pc(s)==1)allow&=~s;}
  V pref=allow&~seen(adj[v]);
  for(V g:{pref,allow^pref})EACH(k,g){
   cc[k]|=b;col[v]=k;if(color(j+1,max(used,k+1)))return true;cc[k]^=b;
  }return false;
 }
 bool solve(V u,F m){
  memset(eq,0,sizeof(eq));memset(cc,0,sizeof(cc));memset(nl,0,sizeof(nl));memset(np,0,sizeof(np));
  auto clique=[&](V a){EACH(w,a)eq[w]|=a^bit(w);};
  FACES(i,m)clique(face[i]);EACH(v,u)if(pc(adj[v])==3)clique(adj[v]);
  order(eq);
  EACH(v,u)if(pc(adj[v])>3){
   V a=adj[v];int j=n-1;while(!(a&bit(ord[j])))--j;last[j][nl[j]++]=a;
   do{--j;}while(!(a&bit(ord[j])));pen[j][np[j]++]=a;
  }
  return color(0,0);
 }
 int parent,deleted; const string *record;
 void search(V u,V exclude,F m){
  ++st.nodes;
  EACH(v,all^u)if(!(inc[v]&m))u|=bit(v);
  if(u&exclude)return;
  V branch=0;
  for(auto [d,r]:clauses)if(!(d&u)&&!(r&m)){
   V b=d&~exclude;if(!b)return;
   if(!branch||pc(b)<pc(branch))branch=b;
  }
  if(!branch){
   if(solve(all,m))++st.strong;
   else{
    ++st.weak;
    if(!solve(u,m)){
     printf("UNSAT %d %d %d %u %llu\nRECORD ",n+1,parent,deleted,u,(unsigned long long)m);
     for(unsigned char b:*record)printf("%02x",b);
     printf("\nADJ");for(int i=0;i<n;++i)printf(" %u",adj[i]);
     printf("\nMARK");FACES(i,m)printf(" %u",face[i]);puts("");fflush(stdout);exit(99);
    }
   }
   V d=defects();F r=0;
   for(int i=0;i<nf;++i)if(pc(seen(face[i]))!=3)r|=F(1)<<i;
   assert(!(d&u)&&!(r&m));
   int nb[20];for(int i=0;i<n;++i)nb[i]=seen(adj[i]);
   FACES(i,m){
    int missing=15^seen(face[i]);assert(pc(missing)==1);EACH(v,face[i])nb[v]|=missing;
   }
   for(int i=0;i<n;++i)assert(pc(nb[i])>=3);
   clauses.emplace_back(d,r);branch=d&~exclude;
  }
  EACH(v,branch){search(u|bit(v),exclude,m&~inc[v]);exclude|=bit(v);}
 }
 void run(const string&s,int p,int v){
  parent=p;deleted=v;record=&s;++st.cores;order(adj);
  if(proper(0,0)){++st.univ;++st.mins;return;}
  assert(!ds.empty());st.mins+=ds.size();for(V d:ds)clauses.emplace_back(d,0);
  long long before=st.strong+st.weak;search(0,0,af);st.worst=max(st.worst,st.strong+st.weak-before);
 }
};
int main(int argc,char**argv){
 int n=atoi(argv[1]),lo=atoi(argv[2]),hi=atoi(argv[3]),seconds=atoi(argv[4]);
 auto t0=chrono::steady_clock::now();
 auto elapsed=[&](){return chrono::duration<double>(chrono::steady_clock::now()-t0).count();};
 auto p=parents(n);printf("generated %zu order %d in %.2fs\n",p.size(),n,elapsed());fflush(stdout);
 int j=lo;
 for(;j<hi&&j<(int)p.size();++j){
  if(elapsed()>seconds)break;T t(p[j],n);t.check();
  for(int v=0;v<n;++v){Core c(t,v);c.run(p[j],j,v);}
 }
 printf("order=%d sorted interval=[%d,%d) total=%zu cores=%lld universal-proper=%lld proper-leaves=%lld minimal-D=%lld master-nodes=%lld strong=%lld weak=%lld worst-learned=%lld seconds=%.3f\n",
 n,lo,j,p.size(),st.cores,st.univ,st.leaves,st.mins,st.nodes,st.strong,st.weak,st.worst,elapsed());
}
'''
print("PORTABLE_SOURCE",base64.b64encode(zlib.compress(src.encode(),9)).decode(),flush=True)
with tempfile.TemporaryDirectory() as d:
    p=Path(d)
    (p/"a.cc").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3","-march=native","a.cc","-o","a"],cwd=p,check=True)
    subprocess.run(["./a","16","0","30926","242"],cwd=p,check=True,timeout=264)
```
