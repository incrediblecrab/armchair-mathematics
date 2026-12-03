```python
from pathlib import Path
from tempfile import TemporaryDirectory
from fractions import Fraction
import subprocess, time, base64, zlib, itertools

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using U=unsigned long long; using I=long long; using W=__uint128_t;
using Poly=array<I,37>; using Table=unordered_map<U,Poly>;
int N,L,A[9],B[9],choose_[42][10],digit[10][32];
Table schur(string w) {
 if(w.empty()){Table t;t[0][0]=1;return t;}
 Table tail=schur(w.substr(1)),out;int m=w.size()+1,l=0;
 for(char c:w)l+=c-'0';
 for(auto& [key,p]:tail){
  int a[9],bad=0;U v=key;
  for(int j=m-2;j>=0;j--){a[j]=v%32;v/=32;}
  for(int j=1;j<m-1;j++)if(a[j]==a[j-1])bad|=1<<j;
  for(int mask=0;mask<1<<(m-1);mask++){
   if(mask&~(mask<<1)&bad)continue;
   int q=__builtin_popcount((unsigned)mask),h=l-q+m-1,sg=1,i=0;U b=0;
   for(int j=0;j<m-1;j++){
    int u=a[j]+((mask>>j)&1)+m-2-j;
    if(u==h){sg=0;break;}
    if(u<h && i==j){b=32*b+h-(m-1-i);i++;}
    if(u>h)sg=-sg;
    b=32*b+u-(m-1-i);i++;
   }
   if(!sg)continue;
   if(i<m)b=32*b+h;
   auto& f=out[b];
   for(int j=0;j<=(m-1)*(m-2)/2;j++)f[q+j]+=sg*p[j];
  }
 }
 return out;
}
struct V{U p=0,q=0;};
struct T{array<unsigned char,9>a{};V v;};
struct H{int i;U b;};
vector<V> acc[9];vector<H> hits[9];
U nt,nf,nz,bq,bp,checkbits;
inline void add(V&u,V v){u.p+=v.p;u.q+=v.q;checkbits|=u.p|u.q;}
T term(U b,V v,int m){T z;z.v=v;for(int j=m-1;j>=0;j--){z.a[j]=b%32;b/=32;}return z;}
void leaf(V v){
 if(!v.q)return;
 nt++;nf+=(v.q>v.p);nz+=(v.q==v.p);
 if(!bq || (bp && W(v.q)*bp>W(bq)*v.p)){
  bq=v.q;bp=v.p;copy(A,A+N,B);
 }
}
template<int M,int J> inline void emit(const T&e,int rem,int ix,U b){
 constexpr int t=M-1-J;int a=e.a[J+1];
 if constexpr(t==1){
  int x=a+rem;ix+=x;V& z=acc[M-1][ix];
  if(!(z.p|z.q))hits[M-1].push_back({ix,32*b+x});
  add(z,e.v);
 }else{
  int lo=max(0,rem-(a-e.a[M-1])),hi=min(rem,int(e.a[J])-a);
  for(int h=lo;h<=hi;h++)emit<M,J+1>(e,rem-h,ix+digit[t][a+h],32*b+a+h);
 }
}
template<int M> void solve(int S,int cap,const vector<T>& terms){
 int hi=-1,lo=(S+M-1)/M;
 for(auto&e:terms)if(e.v.q)hi=max(hi,int(e.a[0]));
 hi=min(hi,cap);if(hi<lo)return;
 if constexpr(M==2){
  V by[32]{},run;
  for(auto&e:terms)add(by[e.a[0]],e.v);
  for(int r=L;r>=lo;r--){add(run,by[r]);if(r<=hi){A[N-2]=r;A[N-1]=S-r;leaf(run);}}
 }else{
  vector<T> child;
  for(int r=hi;r>=lo;r--){
   A[N-M]=r;
   for(auto&e:terms)if(e.a[0]>=r && e.a[M-1]<=r)emit<M,0>(e,int(e.a[0])-r,0,0);
   auto& hh=hits[M-1];child.clear();child.reserve(hh.size());
   for(auto h:hh){V& z=acc[M-1][h.i];child.push_back(term(h.b,z,M-1));z={};}
   hh.clear();solve<M-1>(S-r,r,child);
  }
 }
}
int main(int argc,char**argv){
 string w=argv[1];N=w.size()+1;int S=0,D=N*(N-1)/2;
 for(int j=0;j<N-1;j++){L+=w[j]-'0';S+=(j+1)*(w[j]-'0');}
 for(int i=0;i<42;i++){choose_[i][0]=1;for(int j=1;j<=9&&j<=i;j++)choose_[i][j]=choose_[i-1][j-1]+choose_[i-1][j];}
 for(int t=1;t<=9;t++)for(int x=0;x<=L;x++)digit[t][x]=choose_[x+t-1][t];
 auto tab=schur(w);U dm=0;int neg=0;
 for(auto& [b,p]:tab)for(int k=0;k<=D;k++)if(p[k]<0){dm|=1ULL<<k;neg++;}
 printf("S %s %d %llu\n",w.c_str(),neg,dm);fflush(stdout);
 if(!dm)return 0;
 for(int m=2;m<N;m++)acc[m].resize(choose_[L+m][m]);
 for(int k=atoi(argv[2]);k<=min(D,atoi(argv[3]));k++)if((dm>>k)&1){
  vector<T> top;
  for(auto&[b,p]:tab)if(I c=p[k])top.push_back(term(b,c>0?V{U(c),0}:V{0,U(-c)},N));
  nt=nf=nz=bq=bp=checkbits=0;auto begin=chrono::steady_clock::now();
  if(N==8)solve<8>(S,L,top);else solve<9>(S,L,top);
  if(checkbits>>63){fprintf(stderr,"integer safety threshold\n");return 2;}
  printf("K %s %d %llu %llu %llu %llu %llu ",w.c_str(),k,nt,nf,nz,bq,bp);
  for(int j=0;j<N;j++)printf("%s%d",j?",":"",B[j]);
  printf(" %.3f\n",chrono::duration<double>(chrono::steady_clock::now()-begin).count());fflush(stdout);
 }
}
'''
print("Reusable standalone source (zlib/base85):",base64.b85encode(zlib.compress(src.encode(),9)).decode(),flush=True)
rows=[]
with TemporaryDirectory() as td:
    d=Path(td)
    (d/"t.cpp").write_text(src)
    subprocess.run(["g++","-O3","-std=c++17","t.cpp","-o","t"],cwd=d,check=True)
    words=["".join(g) for g in itertools.product("23",repeat=7)]
    words=[w for w in words if w<=w[::-1]]
    words+=["22222222"]+["2"*j+c+"2"*(7-j) for j in range(4) for c in "34"]
    deadline=time.monotonic()+253
    for w in words:
        if time.monotonic()>=deadline: break
        try:
            r=subprocess.run([str(d/"t"),w,"0","36"],capture_output=True,check=True,
                             timeout=deadline-time.monotonic())
            data=r.stdout
        except subprocess.TimeoutExpired as e:
            data=e.stdout or b""
        ls=[s.split() for s in data.decode().splitlines()]
        ks=[s for s in ls if s[0]=="K"]
        rows+=ks
        if ks:
            best=max(ks,key=lambda s:Fraction(int(s[6]),int(s[7])) if int(s[7]) else float("inf"))
            print(w,"degrees",len(ks),"/",int(ls[0][3]).bit_count(),
                  "last",ks[-1][2],"targets",sum(int(s[3]) for s in ks),
                  "worst",best[2:],"fail",sum(int(s[4]) for s in ks),flush=True)
    for n in [8,9]:
        ks=[s for s in rows if len(s[1])==n-1]
        if ks:
            def mult(s): return 1+(s[1]!=s[1][::-1])
            print("rank",n,"including complement partners, degrees",sum(map(mult,ks)),
                  "targets/fail/tie",[sum(mult(s)*int(s[i]) for s in ks) for i in [3,4,5]],
                  "worst",max(ks,key=lambda s:Fraction(int(s[6]),int(s[7])) if int(s[7]) else float("inf")))
```
