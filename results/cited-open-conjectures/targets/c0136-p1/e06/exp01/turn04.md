```python
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run, TimeoutExpired
from time import monotonic
from math import comb

# Standalone: no files from earlier runs are required. Store T_(2g)*I as
# packed GMP limbs. Rank partitions in decreasing order of their smallest part.
src = r'''
#include <gmpxx.h>
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
using Z=mpz_class;
const int W=70,G=24;
int ct[72][73],dr[71][71][71],gen;
unsigned long C[69][69];
Z T[25],df[72],one[25],sc[25][25],mc[72][72],acc[71][25];
struct P{int n=0,a[72];};
int rk(const P& p){
 int w=0,t=0;for(int i=0;i<p.n;++i){int b=p.a[i];w+=b;t+=ct[w][b+1];}return t;
}
void ins(P& p,int v){
 int i=p.n++;while(i&&p.a[i-1]<v){p.a[i]=p.a[i-1];--i;}p.a[i]=v;
}
template<class F> void en(int w,int lo,P& x,F& f){
 if(!w){P p;p.n=x.n;reverse_copy(x.a,x.a+x.n,p.a);f(p);return;}
 x.a[x.n++]=w;en(0,w,x,f);--x.n;
 for(int b=w/2;b>=lo;--b){x.a[x.n++]=b;en(w-b,b,x,f);--x.n;}
}
struct Tab{
 vector<uint32_t> idx;vector<mp_limb_t> data;
 void init(int n){idx.reserve(n);data.reserve(size_t(n)*5);}
 void put(const Z& v){
  size_t n=mpz_size(v.get_mpz_t()),pos=data.size();
  if(!n||n>31||pos>=(1u<<27))throw runtime_error("packing bounds");
  idx.push_back((uint32_t(pos)<<5)|n);
  auto a=mpz_limbs_read(v.get_mpz_t());data.insert(data.end(),a,a+n);
 }
 mpz_srcptr at(int i,__mpz_struct& z)const{
  uint32_t t=idx.at(i);return mpz_roinit_n(&z,data.data()+(t>>5),t&31);
 }
 Z get(int i)const{__mpz_struct z;return Z(at(i,z));}
} F[25],A[25];
void init(){
 for(int j=1;j<=72;++j)ct[0][j]=1;
 for(int j=W;j>=1;--j)for(int w=1;w<=W;++w)
  ct[w][j]=ct[w][j+1]+(w>=j?ct[w-j][j]:0);
 for(int b=1;b<=W;++b)for(int w=0;w<=W;++w)
  for(int k=1;w+b*k<=W;++k)dr[b][w][k]=dr[b][w][k-1]+ct[w+b*k][b+1];
 for(int m=0;m<=68;++m){C[m][0]=C[m][m]=1;for(int k=1;k<m;++k)C[m][k]=C[m-1][k-1]+C[m-1][k];}
 df[0]=1;for(int d=1;d<=71;++d)df[d]=df[d-1]*(2*d+1);
 for(int d=2;d<=70;++d)for(int j=2;j+d-1<=70;++j)mc[d][j]=df[j+d-1]/df[j-1];
 Z b=1;
 for(int g=0;g<=G;++g){
  T[g]=1;
  for(int p:{2,3,5,7,11,13,17,19,23,29,31,37,41,43,47})
   for(int k=p-1;k<=2*g;k*=p)for(int i=0;i<2*g/k;++i)T[g]*=p;
  if(g)b*=24*g;one[g]=T[g]/b;
  for(int h=0;h<=g;++h)sc[g][h]=T[g]/(T[h]*T[g-h]);
 }
}
Z val(int,int,int,const P&);
Z str(int h,int zeros,const P& p){
 Z v=0;
 for(int i=0,j;i<p.n;i=j){
  int b=p.a[i];for(j=i+1;j<p.n&&p.a[j]==b;++j){}
  P q=p;if(b==1)--q.n;else --q.a[j-1];
  v+=(j-i)*val(h,zeros-1,b==1,q);
 }return v;
}
Z val(int h,int zeros,int ones,const P& p){
 if(h==1&&!p.n&&!zeros&&ones){Z z=1;for(int j=1;j<ones;++j)z*=j;return z;}
 if(ones){Z z=val(h,zeros,0,p);for(int j=0;j<ones;++j)z*=2*h-2+p.n+zeros+j;return z;}
 if(zeros==2)return str(h,2,p);
 return (zeros?A[h]:F[h]).get(rk(p));
}
struct Group{int b,m,av;};
struct Split{
 int d,ng=0,take[70];Group gr[70];Z u,v,tmp;
 Split(int deg,const P& p):d(deg){
  for(int i=0,j;i<p.n;i=j){
   for(j=i+1;j<p.n&&p.a[j]==p.a[i];++j){}
   gr[ng++]={p.a[i],j-i,j-i-(i==0)};
  }
 }
 mpz_srcptr side(int h,int r,int id,int n,bool left,__mpz_struct& view,Z& z){
  if(!r)return A[h].at(id,view);
  if(r==1){
   if(h==1&&!n){z=1;return z.get_mpz_t();}
   mpz_mul_ui(z.get_mpz_t(),F[h].at(id,view),2*h-2+n);return z.get_mpz_t();
  }
  P p;for(int i=0;i<ng;++i){int m=left?take[i]:gr[i].m-take[i];while(m--)p.a[p.n++]=gr[i].b;}
  ins(p,r-1);return F[h].at(rk(p),view);
 }
 void leaf(int wl,int il,int ir,int nl,int nr,unsigned long ways){
  for(int r=(3-(wl+2)%3)%3;r<=d-2;r+=3){
   int h=(wl+2+r)/3;__mpz_struct a,b;
   auto x=side(h,r,il,nl,true,a,u);
   auto y=side(gen-h,d-2-r,ir,nr,false,b,v);
   if(ways!=1){mpz_mul_ui(tmp.get_mpz_t(),x,ways);x=tmp.get_mpz_t();}
   mpz_addmul(acc[r][h].get_mpz_t(),x,y);
  }
 }
 void visit(int i,int wl,int wr,int il,int ir,int nl,int nr,unsigned long ways){
  auto [b,m,av]=gr[i];bool last=i+1==ng;
  int start=0,step=1;
  if(last&&d==2){if(!(b%3)){if((wl+2)%3)return;}else{while((wl+b*start+2)%3)++start;step=3;}}
  for(int k=start;k<=av;k+=step){
   take[i]=k;int l=wl+b*k,li=il+dr[b][wl][k],ri=ir+dr[b][wr][m-k];
   unsigned long c=ways*C[av][k];
   if(last)leaf(l,li,ri,nl+k,nr+m-k,c);else visit(i+1,l,wr+b*(m-k),li,ri,nl+k,nr+m-k,c);
  }
 }
};
Z calc(const P& p){
 int g=gen;if(p.n==1)return one[g];
 P rest=p;int a=rest.a[--rest.n],d=a+1;Z x=0;
 for(int i=0,j;i<rest.n;i=j){
  int b=rest.a[i];for(j=i+1;j<rest.n&&rest.a[j]==b;++j){}
  P q=rest;q.a[i]+=a;for(int k=i;k&&q.a[k]>q.a[k-1];--k)swap(q.a[k],q.a[k-1]);
  x+=(j-i)*mc[d][b+1]*F[g].get(rk(q));
 }
 x*=2;Z ns=0;
 for(int r=0;2*r<=d-2;++r){
  int s=d-2-r;P q=rest;if(r>=2)ins(q,r-1);if(s>=2)ins(q,s-1);
  ns+=(r==s?1:2)*df[r]*df[s]*val(g-1,(r==0)+(s==0),(r==1)+(s==1),q);
 }
 x+=(T[g]/T[g-1])*ns;
 for(int r=0;r<=d-2;++r)for(int h=1;h<g;++h)acc[r][h]=0;
 Split sp(d,rest);sp.visit(0,0,0,0,0,0,0,1);
 for(int r=0;r<=d-2;++r)for(int h=1;h<g;++h)if(acc[r][h]!=0)
  x+=2*df[r]*df[d-2-r]*sc[g][h]*acc[r][h];
 Z div=2*df[d];
 if(!mpz_divisible_p(x.get_mpz_t(),div.get_mpz_t()))throw runtime_error("inexact DVV");
 mpz_divexact(x.get_mpz_t(),x.get_mpz_t(),div.get_mpz_t());return x;
}
int main(){
 init();auto begin=chrono::steady_clock::now();P empty;
 Z B=1;for(int p:{5,7,11,13,17,19,23,29,31,37,41,43,47})for(int j=0;j<48/(p-1);++j)B*=p;
 for(int g=1;g<=G;++g){
  gen=g;int w=3*g-3,n=0,bad=0;F[g].init(ct[w][1]);Z gcd=T[g],L=1;int h5[20]={},h7[20]={};
  auto f=[&](const P& p){
   if(rk(p)!=n)throw runtime_error("rank mismatch");
   Z x=calc(p);F[g].put(x);++n;
   mpz_gcd(gcd.get_mpz_t(),gcd.get_mpz_t(),x.get_mpz_t());
   if(g==G){
    Z a,den,tmp;mpz_gcd(a.get_mpz_t(),T[g].get_mpz_t(),x.get_mpz_t());den=T[g]/a;
    mpz_remove(den.get_mpz_t(),den.get_mpz_t(),Z(2).get_mpz_t());
    mpz_remove(den.get_mpz_t(),den.get_mpz_t(),Z(3).get_mpz_t());
    ++h5[mpz_remove(tmp.get_mpz_t(),den.get_mpz_t(),Z(5).get_mpz_t())];
    ++h7[mpz_remove(tmp.get_mpz_t(),den.get_mpz_t(),Z(7).get_mpz_t())];
    if(!mpz_divisible_p(B.get_mpz_t(),den.get_mpz_t())&&!bad++){
     cout<<"EXCESS";for(int i=0;i<p.n;++i)cout<<" "<<p.a[i]+1;cout<<": "<<x/a<<"/"<<T[g]/a<<endl;
    }
    mpz_lcm(L.get_mpz_t(),L.get_mpz_t(),den.get_mpz_t());
    if(n%250000==0)cout<<"top progress "<<n<<" L="<<L<<endl;
   }
  };
  if(g>=2){en(w,1,empty,f);if(n!=ct[w][1])throw runtime_error("incomplete");}
  if(g<G){
   A[g].init(ct[w+1][1]);auto f0=[&](const P& p){A[g].put(str(g,1,p));};en(w+1,1,empty,f0);
  }
  cout<<"g="<<g<<" n="<<n<<" D="<<T[g]/gcd<<" elapsed="<<chrono::duration<double>(chrono::steady_clock::now()-begin).count()<<endl;
  if(g==G){cout<<"L="<<L<<" B="<<B<<" excess="<<bad<<endl;
   cout<<"hist5";for(int j:h5)cout<<" "<<j;cout<<endl;
   cout<<"hist7";for(int j:h7)cout<<" "<<j;cout<<endl;}
 }
}
'''
with TemporaryDirectory(prefix="lxscan-") as tmp:
    start = monotonic()
    work = Path(tmp)
    (work / "s.cpp").write_text(src)
    build = run(["c++", "-std=c++17", "-O3", "s.cpp", "-lgmpxx", "-lgmp", "-o", "s"],
                cwd=work, capture_output=True, text=True)
    if build.returncode:
        print(build.stderr)
    else:
        try:
            r = run(["./s"], cwd=work, capture_output=True, timeout=max(1,282-(monotonic()-start)))
            print(r.stdout.decode(), r.stderr.decode(), "exit:",r.returncode, sep="\n")
        except TimeoutExpired as e:
            print((e.stdout or b"").decode(), (e.stderr or b"").decode(), "time slice ended", sep="\n")
```
