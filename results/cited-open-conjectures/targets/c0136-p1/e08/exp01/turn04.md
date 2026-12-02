```python
from pathlib import Path
from tempfile import mkdtemp
import os, subprocess, time

work = Path(mkdtemp(prefix="dvv25-rank-"))
print("work", work, flush=True)
src = r'''
#include <gmpxx.h>
#include <omp.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <fcntl.h>
#include <unistd.h>
#include <algorithm>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
using Z=mpz_class;
using V=vector<int>;
using U=unsigned __int128;
using Clock=chrono::steady_clock;
void ck(bool b,const char*s){if(!b){fprintf(stderr,"ERROR: %s\n",s);abort();}}
const int primes[]={2,3,5,7,11,13,17,19,23,29,31,37,41,43,47};
int Q[76][78],J[76][76][76];
U C[76][76];
Z T[26],H[26],F[76],M[74][74],A[26][26],one[26];
void init(){
  for(int x=0;x<78;x++)Q[0][x]=1;
  for(int x=75;x;x--)for(int w=1;w<=75;w++)
    Q[w][x]=Q[w][x+1]+(w>=x?Q[w-x][x]:0);
  for(int x=1;x<=74;x++)for(int w=0;w<=74;w++)
    for(int k=1;w+k*x<=74;k++)J[x][w][k]=J[x][w][k-1]+Q[w+k*x][x+1];
  C[0][0]=1;
  for(int n=1;n<76;n++){
    C[n][0]=C[n][n]=1;
    for(int j=1;j<n;j++)C[n][j]=C[n-1][j-1]+C[n-1][j];
  }
  F[0]=1;
  for(int d=1;d<=75;d++)F[d]=F[d-1]*(2*d+1);
  for(int a=1;a<73;a++)for(int x=1;a+x<=72;x++)
    M[a][x]=F[a+x+1]/F[x];
  for(int g=0;g<=25;g++){
    T[g]=1;
    for(int p:primes)for(int q=2*g/(p-1);q;q/=p)
      for(int j=0;j<q;j++)T[g]*=p;
    if(g)H[g]=T[g]/T[g-1];
    Z d;mpz_fac_ui(d.get_mpz_t(),g);
    for(int j=0;j<g;j++)d*=24;
    ck(mpz_divisible_p(T[g].get_mpz_t(),d.get_mpz_t()),"one-point scale");
    one[g]=T[g]/d;
    for(int h=0;h<=g;h++){
      d=T[h]*T[g-h];
      ck(mpz_divisible_p(T[g].get_mpz_t(),d.get_mpz_t()),"split scale");
      A[g][h]=T[g]/d;
    }
  }
}
int rankv(const V& v){
  int w=0,i=0;
  for(auto j=v.rbegin();j!=v.rend();++j){w+=*j;i+=Q[w][*j+1];}
  return i;
}
V unpack(int w,int i){
  V v;
  for(int a=1;w;){
    while(i<Q[w][a+1])++a;
    i-=Q[w][a+1];v.push_back(a);w-=a;
  }
  ck(i==0,"unrank");return v;
}
struct Tab{
  int n=0;size_t bytes=0,base=0;
  int64_t* hdr=nullptr;
  uint32_t* off=nullptr;
  mp_limb_t* data=nullptr;
  void open_(int g,int z){
    if(hdr)return;
    n=Q[3*g-3+z][1];
    string path=(z?"z":"b")+to_string(g)+".dat";
    int fd=open(path.c_str(),O_RDWR|O_CREAT,0600);ck(fd>=0,"open");
    base=(24+4ull*(n+1)+7)&~size_t(7);
    bytes=base+size_t(n)*(7+g)*8;
    struct stat st;ck(!fstat(fd,&st),"stat");bool fresh=!st.st_size;
    if(fresh)ck(!ftruncate(fd,bytes),"truncate");
    else ck(size_t(st.st_size)==bytes,"file size");
    hdr=(int64_t*)mmap(nullptr,bytes,PROT_READ|PROT_WRITE,MAP_SHARED,fd,0);
    ck(hdr!=MAP_FAILED,"mmap");close(fd);
    off=(uint32_t*)((char*)hdr+24);data=(mp_limb_t*)((char*)hdr+base);
    if(fresh){hdr[0]=250042;hdr[1]=n;hdr[2]=0;off[0]=0;}
    ck(hdr[0]==250042 && hdr[1]==n && hdr[2]>=0 && hdr[2]<=n,"header");
  }
  __mpz_struct get(int i)const{
    return {0,int(off[i+1]-off[i]),data+off[i]};
  }
  void put(int i,const Z& z){
    size_t cnt=mpz_size(z.get_mpz_t()),beg=off[i],end=beg+cnt;
    ck(i==hdr[2] && z>0 && end<=UINT32_MAX && base+8*end<=bytes,"append");
    memcpy(data+beg,mpz_limbs_read(z.get_mpz_t()),8*cnt);
    off[i+1]=end;hdr[2]=i+1;
  }
};
Tab tab[26][2];
Z val(int g,int z,const V& sorted){
  int i=rankv(sorted);
  ck(tab[g][z].hdr && i<tab[g][z].hdr[2],"missing dependency");
  auto x=tab[g][z].get(i);return Z(&x);
}
Z eval(int g,const V& v,int z,int u);
Z strval(int g,const V& v,int after){
  Z t=0;
  for(int i=0,j;i<(int)v.size();i=j){
    int x=v[i];j=i+1;while(j<(int)v.size()&&v[j]==x)++j;
    V b=v;if(x==1)b.erase(b.begin()+i);else --b[i];
    t+=(j-i)*eval(g,b,after,int(x==1));
  }
  return t;
}
Z eval(int g,const V& v,int z,int u){
  if(g==1 && v.empty() && !z){
    ck(u>0,"unstable genus one");Z x=1;
    for(int j=1;j<u;j++)x*=j;
    return x;
  }
  Z x=z==2?strval(g,v,1):val(g,z,v);
  int n=v.size()+z;
  for(int j=0;j<u;j++)x*=2*g-2+n+j;
  return x;
}
struct Split{
  int g,r,s,ng,xs[74],cs[74],nn;
  Z sum[26],tmp,big;
  template<class N,bool zz>
  inline void leaf(int wl,int il,int nl,int wr,int ir,N m){
    int h=(wl+r+2)/3,hr=g-h;
    if constexpr(!zz){
      if(r>=2)il+=Q[wl+r-1][r];
      if(s>=2)ir+=Q[wr+s-1][s];
      if(r==1 && nl)m*=2*h-2+nl;
      if(s==1)m*=2*hr-2+nn-nl;
    }
    auto l=tab[h][zz?1:int(r==0)].get(il);
    auto b=tab[hr][zz?1:int(s==0)].get(ir);
    auto dest=sum[h].get_mpz_t();
    if(m==1)mpz_addmul(dest,&l,&b);
    else{
      if constexpr(sizeof(N)>sizeof(unsigned long)){
        if(m>~0ul){
          mpz_import(big.get_mpz_t(),1,1,sizeof(m),0,0,&m);
          mpz_mul(tmp.get_mpz_t(),&l,big.get_mpz_t());
        }else mpz_mul_ui(tmp.get_mpz_t(),&l,(unsigned long)m);
      }else mpz_mul_ui(tmp.get_mpz_t(),&l,m);
      mpz_addmul(dest,tmp.get_mpz_t(),&b);
    }
  }
  template<class N,bool zz>
  void walk(int j,int wl,int il,int nl,int wr,int ir,N m){
    int x=xs[j],c=cs[j],k0=0,dk=1;
    const bool last=j+1==ng;
    if(last){
      int t=(wl+r+2)%3,u=x%3;
      if(!u){if(t)return;}
      else{k0=((3-t)*u)%3;dk=3;}
    }
    auto jl=J[x][wl],jr=J[x][wr];
    for(int k=k0;k<=c;k+=dk){
      int l=c-k;N m2=(k==0||k==c)?m:m*N(C[c][k]);
      if(last)leaf<N,zz>(wl+k*x,il+jl[k],nl+k,wr+l*x,ir+jr[l],m2);
      else walk<N,zz>(j+1,wl+k*x,il+jl[k],nl+k,wr+l*x,ir+jr[l],m2);
    }
  }
  Z run(int G,const V& R,int rd,int sd){
    g=G;r=rd;s=sd;nn=R.size();int pin=R.back();ng=0;
    for(int i=nn-2;i>=0;i--){
      int x=R[i];
      if(!ng||x!=xs[ng-1]){xs[ng]=x;cs[ng++]=1;}else ++cs[ng-1];
    }
    for(int h=1;h<g;h++)sum[h]=0;
    if(!ng){
      if((r+2)%3==0)leaf<unsigned long,false>(0,0,0,pin,0,1);
    }else if(!r&&!s){
      if(nn<=66)walk<unsigned long,true>(0,0,0,0,pin,0,1);
      else walk<U,true>(0,0,0,0,pin,0,1);
    }else{
      ck(nn<=36,"multiplicity bound");
      walk<unsigned long,false>(0,0,0,0,pin,0,1);
    }
    Z out=0;
    for(int h=1;h<g;h++)if(sum[h]!=0)
      mpz_addmul(out.get_mpz_t(),sum[h].get_mpz_t(),A[g][h].get_mpz_t());
    return out;
  }
};
thread_local Split split;
Z row(int g,const V& v){
  if(v.size()==1)return one[g];
  int a=v.front(); V R(v.begin()+1,v.end());
  Z t=0;
  for(int i=0,j;i<(int)R.size();i=j){
    int x=R[i];j=i+1;while(j<(int)R.size() && R[j]==x)++j;
    V b=R;b[i]+=a;sort(b.begin()+i,b.end());
    t+=(j-i)*M[a][x]*val(g,0,b);
  }
  for(int r=0;r<=a-1-r;r++){
    int s=a-1-r;V b;
    if(r>=2)b.push_back(r-1);if(s>=2)b.push_back(s-1);
    b.insert(b.end(),R.begin(),R.end());
    Z term=eval(g-1,b,(r==0)+(s==0),(r==1)+(s==1))*H[g];
    if(r==s){ck(mpz_even_p(term.get_mpz_t()),"handle parity");term/=2;}
    term+=split.run(g,R,r,s);
    if(r!=s)term+=split.run(g,R,s,r);
    t+=F[r]*F[s]*term;
  }
  ck(mpz_divisible_p(t.get_mpz_t(),F[a+1].get_mpz_t()),"inexact DVV");
  mpz_divexact(t.get_mpz_t(),t.get_mpz_t(),F[a+1].get_mpz_t());return t;
}
void audit(int g){
  const auto& b=tab[g][0];
  Z S=T[g];while(S%2==0)S/=2;while(S%3==0)S/=3;
  Z d=S;long c5=0,c7=0;int hit=-1;
  int k5=2*g/4,k7=2*g/6;
  unsigned long f5=1,f7=1;
  for(int m=k5/5;m;m/=5)for(int i=0;i<m;i++)f5*=5;
  for(int m=k7/7;m;m/=7)for(int i=0;i<m;i++)f7*=7;
  for(int i=0;i<b.hdr[2];i++){
    auto x=b.get(i);
    if(!mpz_divisible_p(&x,d.get_mpz_t()))mpz_gcd(d.get_mpz_t(),d.get_mpz_t(),&x);
    auto m=mpz_fdiv_ui(&x,35*f5*f7);
    c5+=(m%f5==0 && m%(5*f5)!=0);
    c7+=(m%f7==0 && m%(7*f7)!=0);
    if(hit<0 && (m%f5 || m%f7))hit=i;
  }
  Z L=S/d;
  printf("AUDIT g=%d rows=%lld strippedLCM=%s residualGCD=%s at5=%ld at7=%ld hit=%d\n",
         g,(long long)b.hdr[2],L.get_str().c_str(),d.get_str().c_str(),c5,c7,hit);
  if(hit>=0){
    V v=unpack(3*g-3,hit);auto x=b.get(hit);mpq_class y(Z(&x),T[g]);y.canonicalize();
    printf("EXCESS degrees:");for(int a:v)printf(" %d",a+1);
    printf(" reduced=%s\n",y.get_str().c_str());
  }
  if(g==25){
    for(int p:primes)if(p>=5){
      int s=(p-1)/2,k=25/s;V v(k,s-1);v.push_back(72-k*(s-1));sort(v.begin(),v.end());
      int i=rankv(v);
      if(i>=b.hdr[2])continue;
      auto x=b.get(i);Z y(&x);
      for(int j=0;j<k;j++)y*=p;
      mpq_class u(y,T[25]);u.canonicalize();
      unsigned long den=mpz_fdiv_ui(u.get_den_mpz_t(),p),num=mpz_fdiv_ui(u.get_num_mpz_t(),p);
      int residue=-1;for(int j=0;den && j<p;j++)if(j*den%p==num)residue=j;
      printf(" W p=%d rank=%d scaled_residue=%d\n",p,i,residue);
    }
  }
  fflush(stdout);
}
int main(int argc,char**argv){
  static_assert(sizeof(mp_limb_t)==8 && sizeof(unsigned long)==8);
  init();double budget=stod(argv[1]);auto t0=Clock::now();
  auto sec=[&](){return chrono::duration<double>(Clock::now()-t0).count();};
  omp_set_num_threads(min(2,omp_get_num_procs()));omp_set_dynamic(0);
  printf("workers=%d\n",omp_get_max_threads());fflush(stdout);
  for(int g=1;g<=25;g++)for(int z=0;z<=int(g<25);z++){
    int w=3*g-3+z;auto& b=tab[g][z];b.open_(g,z);int pos=0,first=b.hdr[2];
    auto batch=[&](int count){
      int end=pos+count;
      for(int st=max(pos,int(b.hdr[2]));st<end;){
        int ed=min(st+1024,end);vector<Z> out(ed-st);
        #pragma omp parallel for schedule(dynamic,32) if(ed-st>=160)
        for(int i=st;i<ed;i++){
          V v=unpack(w,i);
          if((i&4095)==0)ck(rankv(v)==i,"rank roundtrip");
          out[i-st]=z?strval(g,v,0):(g==1?Z(1):row(g,v));
        }
        for(int i=st;i<ed;i++)b.put(i,out[i-st]);
        if(g==2&&!z && ed==b.n)ck(240*out.back()==7*T[2],"genus-two check");
        st=ed;
        if(sec()>budget){
          printf("PAUSED g=%d zero=%d completed=%lld/%d seconds=%.2f\n",g,z,(long long)b.hdr[2],b.n,sec());
          if(g==25)audit(g);fflush(stdout);exit(0);
        }
      }
      pos=end;
    };
    if(z||!w)batch(b.n);
    else for(int a=w;a>=1;a--)for(int m=1;a*m<=w;m++)
      if(int cnt=Q[w-a*m][a+1])batch(cnt);
    ck(pos==b.n && b.hdr[2]==pos,"incomplete table");
    if(!z && g>=21)audit(g);
    if(g>=20 && b.hdr[2]>first){
      printf("done g=%d zero=%d seconds=%.2f\n",g,z,sec());fflush(stdout);
    }
  }
}
'''
(work/"run.cc").write_text(src)
t0 = time.monotonic()
subprocess.run(["g++","-O3","-march=native","-std=c++17","-fopenmp",
                "run.cc","-lgmpxx","-lgmp","-o","run"],cwd=work,check=True)
subprocess.run(["./run",str(max(1,282-(time.monotonic()-t0)))],
               cwd=work,check=True,env={**os.environ,"OMP_WAIT_POLICY":"PASSIVE"})
```
