```python
from pathlib import Path
from tempfile import mkdtemp
import subprocess

w = Path("/tmp/dvv25-7t_qjul6")
if not (w/"marker").is_file() or (w/"marker").read_text() != "genus 25 DVV\n":
    w = Path(mkdtemp(prefix="dvv25-"))
print("work", w, flush=True)
src = r'''
#include <gmpxx.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <fcntl.h>
#include <unistd.h>
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using Z=mpz_class;
using V=vector<int>;
using U=unsigned __int128;
using Clock=chrono::steady_clock;
void need(bool x,const char* s){if(!x)throw runtime_error(s);}
int P[76][76],jump_[76][76][76];
U bin_[76][76];
Z T[26],ratio_[26][26],df[76],merge_[74][74];
void init(){
  for(int j=0;j<=75;j++)P[0][j]=1;
  for(int j=1;j<=75;j++)for(int w=1;w<=75;w++)
    P[w][j]=P[w][j-1]+(w>=j?P[w-j][j]:0);
  for(int x=1;x<=74;x++)for(int w=0;w<=74;w++)
    for(int k=1;w+k*x<=74;k++)
      jump_[x][w][k]=jump_[x][w][k-1]+P[w+k*x][x-1];
  bin_[0][0]=1;
  for(int n=1;n<76;n++){
    bin_[n][0]=bin_[n][n]=1;
    for(int k=1;k<n;k++)bin_[n][k]=bin_[n-1][k-1]+bin_[n-1][k];
  }
  for(int g=0;g<=25;g++){
    T[g]=1;
    for(int p: {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47})
      for(int q=2*g/(p-1);q;q/=p)for(int k=0;k<q;k++)T[g]*=p;
    for(int h=0;h<=g;h++){
      Z d=T[h]*T[g-h];
      need(mpz_divisible_p(T[g].get_mpz_t(),d.get_mpz_t()),"genus ratio");
      ratio_[g][h]=T[g]/d;
    }
  }
  df[0]=1;
  for(int i=1;i<=75;i++)df[i]=df[i-1]*(2*i+1);
  for(int a=1;a<73;a++)for(int x=1;a+x<=72;x++)
    merge_[a][x]=df[a+x+1]/df[x];
}
int rank_(const V& v){
  int w=0,i=0;
  for(int x:v){w+=x;i+=P[w][x-1];}
  return i;
}
V unrank_(int w,int i){
  V v;
  int b=w;
  while(w){
    while(b>1 && i<P[w][b-1])--b;
    i-=P[w][b-1]; v.push_back(b);w-=b;b=min(b,w);
  }
  need(i==0,"unrank");
  reverse(v.begin(),v.end()); return v;
}
// File layout: (magic, number of rows, next rank) as 64-bit words;
// descending-rank offsets as uint32s, then little-endian GMP limbs.
struct Table{
  int fd=-1,n=0;
  size_t bytes=0,base=0;
  int64_t* hdr=nullptr;
  uint32_t* off=nullptr;
  mp_limb_t* limbs=nullptr;
  void open_(int g,bool zero){
    if(hdr)return;
    int w=3*g-3+int(zero); n=P[w][w];
    string name=(zero?"zero":"base")+to_string(g)+".bin";
    fd=open(name.c_str(),O_RDWR|O_CREAT,0600);need(fd>=0,"open table");
    base=(24+4ull*(n+1)+7)&~size_t(7);
    bytes=base+size_t(n)*(5+g)*sizeof(mp_limb_t);
    struct stat st;need(fstat(fd,&st)==0,"stat");
    bool fresh=!st.st_size;
    if(fresh)need(ftruncate(fd,bytes)==0,"size table");
    else need(size_t(st.st_size)==bytes,"table size");
    hdr=(int64_t*)mmap(nullptr,bytes,PROT_READ|PROT_WRITE,MAP_SHARED,fd,0);
    need(hdr!=MAP_FAILED,"map table");
    off=(uint32_t*)((char*)hdr+24);
    limbs=(mp_limb_t*)((char*)hdr+base);
    if(fresh){hdr[0]=250031;hdr[1]=n;hdr[2]=n-1;off[n]=0;}
    need(hdr[0]==250031 && hdr[1]==n && hdr[2]>=-1 && hdr[2]<n,"header");
  }
  __mpz_struct view(int i)const{
    uint32_t end=off[i],beg=off[i+1];
    return {0,int(end-beg),limbs+beg};
  }
  void put(int i,const Z& z){
    need(i==hdr[2] && z>0,"row order or nonpositive value");
    size_t cnt=mpz_size(z.get_mpz_t()),beg=off[i+1],end=beg+cnt;
    need(base+end*sizeof(mp_limb_t)<=bytes && end<=UINT32_MAX,"limb capacity");
    memcpy(limbs+beg,mpz_limbs_read(z.get_mpz_t()),cnt*sizeof(mp_limb_t));
    off[i]=end;hdr[2]=i-1;
  }
};
Table base_[26],zero_[26];
Z copyval(const Table& tab,int i){
  need(tab.hdr && i>=0 && i<tab.n && i>tab.hdr[2],"missing dependency");
  auto a=tab.view(i);return Z(&a);
}
Z eval_(int g,V v,int z,int u);
Z string_(int g,const V& v,int zeros_after){
  Z ans=0;
  for(int i=0,j;i<(int)v.size();i=j){
    int x=v[i];j=i+1;while(j<(int)v.size()&&v[j]==x)++j;
    V a=v;
    if(x==1)a.erase(a.begin()+i);else --a[i];
    ans+=(j-i)*eval_(g,a,zeros_after,x==1);
  }
  return ans;
}
Z eval_(int g,V v,int z,int u){
  sort(v.begin(),v.end());
  if(g==1 && v.empty() && z==0){
    need(u>=1,"unstable empty genus one");
    Z x=1;for(int j=1;j<u;j++)x*=j;return x;
  }
  int n=v.size()+z;
  Z x;
  if(z==2)x=string_(g,v,1);
  else x=copyval(z?zero_[g]:base_[g],rank_(v));
  for(int j=0;j<u;j++)x*=2*g-2+n+j;
  return x;
}
struct Split{
  int g,r,s,pin,ng=0;
  int xs[74],cs[74];
  Z acc[26],tmp,big;
  void leaf(int wl,int il,int nl,int wr,int ir,int nr,U m){
    int hl=(wl+(r==0?2:3))/3;
    int hr=g-hl;
    wr+=pin;ir+=P[wr][pin-1];++nr;
    auto& A=r==0?zero_[hl]:base_[hl];
    auto& B=s==0?zero_[hr]:base_[hr];
    if(r==1)m*=nl==0?1:2*hl-2+nl;
    if(s==1)m*=2*hr-2+nr;
    auto l=A.view(il), b=B.view(ir);
    auto dest=acc[hl].get_mpz_t();
    if(m==1)mpz_addmul(dest,&l,&b);
    else{
      if(m<=~0ul)mpz_mul_ui(tmp.get_mpz_t(),&l,(unsigned long)m);
      else{
        mpz_import(big.get_mpz_t(),1,1,sizeof(m),0,0,&m);
        mpz_mul(tmp.get_mpz_t(),&l,big.get_mpz_t());
      }
      mpz_addmul(dest,tmp.get_mpz_t(),&b);
    }
  }
  void walk(int j,int wl,int il,int nl,int wr,int ir,int nr,U m){
    if(j==ng){
      if((wl+(r==0?2:3))%3==0)leaf(wl,il,nl,wr,ir,nr,m);
      return;
    }
    int x=xs[j],c=cs[j];
    for(int k=0;k<=c;k++){
      int l=c-k;
      walk(j+1,wl+k*x,il+jump_[x][wl][k],nl+k,
           wr+l*x,ir+jump_[x][wr][l],nr+l,
           (k==0||k==c)?m:m*bin_[c][k]);
    }
  }
  Z run(int G,const V& R,int Rdeg,int Sdeg){
    g=G;r=Rdeg;s=Sdeg;pin=R.back();ng=0;
    for(int i=0;i+1<(int)R.size();i++){
      if(!ng||xs[ng-1]!=R[i]){xs[ng]=R[i];cs[ng++]=1;}else ++cs[ng-1];
    }
    for(int h=1;h<g;h++)acc[h]=0;
    int wl=max(0,r-1),wr=max(0,s-1);
    walk(0,wl,wl?P[wl][wl]-1:0,0,wr,wr?P[wr][wr]-1:0,0,1);
    Z total=0;
    for(int h=1;h<g;h++)if(acc[h]!=0)
      total+=ratio_[g][h]*acc[h];
    return total;
  }
} split_;
Z row(int g,const V& v){
  if(v.size()==1){
    Z d;mpz_fac_ui(d.get_mpz_t(),g);
    for(int j=0;j<g;j++)d*=24;
    need(mpz_divisible_p(T[g].get_mpz_t(),d.get_mpz_t()),"one-point");
    return T[g]/d;
  }
  int a=v.front(); V R(v.begin()+1,v.end());
  Z ans=0;
  for(int i=0,j;i<(int)R.size();i=j){
    int x=R[i];j=i+1;while(j<(int)R.size() && R[j]==x)++j;
    V b=R;b[i]+=a;sort(b.begin(),b.end());
    ans+=(j-i)*merge_[a][x]*copyval(base_[g],rank_(b));
  }
  for(int r=0;r<=a-1-r;r++){
    int s=a-1-r,z=(r==0)+(s==0),u=(r==1)+(s==1);
    V b=R;if(r>=2)b.push_back(r-1);if(s>=2)b.push_back(s-1);
    Z t=eval_(g-1,b,z,u)*(T[g]/T[g-1]);
    if(r==s){need(mpz_even_p(t.get_mpz_t()),"handle parity");t/=2;}
    t+=split_.run(g,R,r,s);
    if(r!=s)t+=split_.run(g,R,s,r);
    ans+=df[r]*df[s]*t;
  }
  need(mpz_divisible_p(ans.get_mpz_t(),df[a+1].get_mpz_t()),"DVV nonexact");
  mpz_divexact(ans.get_mpz_t(),ans.get_mpz_t(),df[a+1].get_mpz_t());
  return ans;
}
int main(int argc,char**argv){
 try{
  static_assert(sizeof(mp_limb_t)==8 && sizeof(unsigned long)==8);
  init();
  int stop=stoi(argv[1]);double budget=stod(argv[2]);
  auto t0=Clock::now();
  auto sec=[&](){return chrono::duration<double>(Clock::now()-t0).count();};
  for(int g=1;g<=stop;g++)for(int z=0;z<=int(g<25);z++){
    auto& tab=z?zero_[g]:base_[g];tab.open_(g,z);
    int first=tab.hdr[2];
    for(int i=first;i>=0;i--){
      V v=unrank_(3*g-3+z,i);
      if((i&4095)==0)need(rank_(v)==i,"rank roundtrip");
      Z x=z?string_(g,v,0):(g==1?Z(1):row(g,v));
      tab.put(i,x);
      if(g==2 && !z && i==0)need(240*x==7*T[2],"genus-two check");
      if((i&1023)==0 && sec()>budget){
        printf("paused g=%d zero=%d next=%lld rows=%d seconds=%.2f\n",
               g,z,(long long)tab.hdr[2],tab.n,sec());return 0;
      }
    }
    if(first>=0){
      printf("finished g=%d zero=%d rows=%d used_MiB=%.2f seconds=%.2f\n",
             g,z,tab.n,(tab.base+8.*tab.off[0])/(1<<20),sec());fflush(stdout);
    }
  }
 }catch(const exception& e){fprintf(stderr,"ERROR: %s\n",e.what());return 1;}
}
'''
(w/"scan.cc").write_text(src)
b = subprocess.run(["g++","-std=c++17","-O3","-DNDEBUG","scan.cc",
                    "-lgmpxx","-lgmp","-o","scan"],cwd=w,capture_output=True,text=True)
print("compile",b.returncode,b.stderr[:3000],flush=True)
if b.returncode == 0:
    b = subprocess.run(["./scan","22","225"],cwd=w,capture_output=True,text=True,timeout=255)
    print(b.stdout[-4500:],b.stderr[:3000],"status",b.returncode,flush=True)
```
