```python
from pathlib import Path
import subprocess, time
d = Path("/tmp/hl_gap_8xp1l5ns")
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
using Wide=__uint128_t;
struct V { U p=0,n=0; };
struct Term { array<unsigned char,9> a{}; V v; };
struct Hit { int ix; U shape; };
int digit[10][32],alpha[9],best[9],n,L;
U nt,nfail,nzero,bn,bp,high;
vector<V> acc[9];
vector<Hit> hits[9];
inline void plusv(V& a,V b){
 a.p+=b.p;a.n+=b.n;high|=a.p|a.n;
}
void leaf(V z){
 if(!z.n)return;
 ++nt;nfail+=(z.n>z.p);nzero+=(z.n==z.p);
 if(!bn || (bp && (!z.p || Wide(z.n)*bp>Wide(bn)*z.p))){
  bn=z.n;bp=z.p;copy(alpha,alpha+n,best);
 }
}
Term term(U key,V v,int m){
 Term e;e.v=v;
 for(int j=m-1;j>=0;--j){e.a[j]=key&31;key>>=5;}
 return e;
}
// nu_j = mu_{j+1} + delta_j. The unassigned deltas must sum to rem;
// their total capacity after this digit telescopes to mu_{j+1}-mu_last.
template<int M,int J> inline void emit(const Term& e,int rem,int ix,U key){
 constexpr int t=M-1-J;
 int b=e.a[J+1];
 if constexpr(t==1){
  int v=b+rem;
  int i=ix+v;
  V &z=acc[M-1][i];
  if(!(z.p|z.n)) hits[M-1].push_back({i,(key<<5)|U(v)});
  plusv(z,e.v);
 }else{
  int lo=max(0,rem-(b-e.a[M-1])),hi=min(rem,int(e.a[J])-b);
  for(int h=lo;h<=hi;h++)
   emit<M,J+1>(e,rem-h,ix+digit[t][b+h],(key<<5)|U(b+h));
 }
}
template<int M> void solve(int S,int cap,const vector<Term>& terms){
 int hi=-1;
 for(const auto& e:terms)if(e.v.n)hi=max(hi,int(e.a[0]));
 hi=min(hi,cap);
 int lo=(S+M-1)/M;
 if(hi<lo)return;
 if constexpr(M==2){
  V by[32]{},run;
  for(const auto& e:terms)plusv(by[e.a[0]],e.v);
  for(int r=L;r>=lo;--r){
   plusv(run,by[r]);
   if(r<=hi){alpha[n-2]=r;alpha[n-1]=S-r;leaf(run);}
  }
 }else{
  for(int r=hi;r>=lo;--r){
   alpha[n-M]=r;
   for(const auto& e:terms)if(e.a[0]>=r && e.a[M-1]<=r)
    emit<M,0>(e,int(e.a[0])-r,0,0);
   auto &hh=hits[M-1];
   vector<Term> child;child.reserve(hh.size());
   for(auto h:hh){
    auto &v=acc[M-1][h.ix];
    child.push_back(term(h.shape,v,M-1));v={};
   }
   hh.clear();
   solve<M-1>(S-r,r,child);
  }
 }
}
int main(int argc,char**argv){
 string w=argv[1],s;U skip=strtoull(argv[2],nullptr,10),dm=0;
 int rows=0,neg,nd,mn;ifstream su("summary.txt");
 while(su>>s>>rows>>neg>>nd>>mn>>dm)if(s==w)break;
 if(s!=w || !dm)return 2;
 n=w.size()+1;int S=0;L=0;
 for(int j=0;j<n-1;j++){L+=w[j]-'0';S+=(j+1)*(w[j]-'0');}
 int C[40][10]{};
 for(int i=0;i<40;i++){C[i][0]=1;for(int j=1;j<=9 && j<=i;j++)C[i][j]=C[i-1][j-1]+C[i-1][j];}
 for(int t=1;t<=9;t++)for(int x=0;x<=L;x++)digit[t][x]=C[x+t-1][t];
 for(int m=2;m<n;m++)acc[m].resize(C[L+m][m]);
 vector<Term> top[37];ifstream f(w+".bin",ios::binary);
 for(int i=0;i<rows;i++){
  U key;f.read((char*)&key,8);
  for(int k=0;k<=36;k++)if((dm>>k)&1){
   int64_t c;f.read((char*)&c,8);
   if(c && !((skip>>k)&1))top[k].push_back(term(key,c<0?V{0,U(-c)}:V{U(c),0},n));
  }
 }
 if(!f || f.peek()!=EOF)return 3;
 for(int k=0;k<=36;k++)if(!top[k].empty()){
  auto t=chrono::steady_clock::now();nt=nfail=nzero=bn=bp=high=0;
  if(n==8)solve<8>(S,L,top[k]);else solve<9>(S,L,top[k]);
  if(high>>63){fprintf(stderr,"63-bit safety threshold exceeded\n");return 4;}
  printf("%s %d %llu %llu %llu %llu %llu ",w.c_str(),k,(unsigned long long)nt,
   (unsigned long long)nfail,(unsigned long long)nzero,(unsigned long long)bn,(unsigned long long)bp);
  for(int i=0;i<n;i++)printf("%s%d",i?",":"",best[i]);
  printf(" %.3f\n",chrono::duration<double>(chrono::steady_clock::now()-t).count());fflush(stdout);
 }
}
'''
(d/"kostka.cpp").write_text(src)
subprocess.run(["g++","-O3","-std=c++17","kostka.cpp","-o","kostka"],cwd=d,check=True)
rows=[r.split() for r in (d/"summary.txt").read_text().splitlines()]
words=[r[0] for r in rows if int(r[2]) and len(r[0])==7]
end=time.monotonic()+225
for w in words+["22222222"]:
    out=d/(w+".out")
    old=out.read_text().splitlines() if out.exists() else []
    skip=sum(1<<int(line.split()[1]) for line in old)
    if time.monotonic()>=end: break
    try:
        with out.open("a") as f:
            subprocess.run([str(d/"kostka"),w,str(skip)],cwd=d,stdout=f,
                           check=True,timeout=end-time.monotonic())
    except subprocess.TimeoutExpired:
        break
from fractions import Fraction
for n in (8,9):
    lines=[x.split() for p in d.glob("*.out") if len(p.stem)==n-1 for x in p.read_text().splitlines()]
    if lines:
        print(n,"completed degrees",len(lines),"targets",sum(int(x[2]) for x in lines),
              "negative",sum(int(x[3]) for x in lines),"zero",sum(int(x[4]) for x in lines))
        print("largest Q/P:",max(lines,key=lambda x:Fraction(int(x[5]),int(x[6])) if int(x[6]) else float("inf")))
        print("slowest degree:",max(lines,key=lambda x:float(x[-1])))
```
