```python
# A stronger seven-point test can exclude all normalized (J,P) branches at once.
# For a seven-point slice C let t count shattered triples S with neither S nor
# its complement in C. Test 105 D7(C) >= 21 t by exhaustive slice pairing.
# In a square of seven-point slices, every triple shattered in all four has
# both omissions in BOTH middle slices (use the full trace above and empty
# trace below). Thus the two middle surpluses pay the entire (2/5) loss.
import subprocess, tempfile, shutil
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;
int pc(U x){return __builtin_popcountll(x);}
U bit(int x){return U(1)<<x;}
U up[64], compa[64], ranks[7];
int permu[720][64], np;
struct Sig { U v[5]{}; };
Sig tab[8][256], singleSig[64];
int grp[64], shiftv[64], id3[64], id2[64];
U ends[5]{};
Sig sig(U f){
 Sig a;
 for(int k=0;k<8;++k,f>>=8){
  const auto &b=tab[k][f&255];
  for(int j=0;j<5;++j)a.v[j]|=b.v[j];
 }
 return a;
}
U filled(U x,int j){
 x &= x>>1;
 if(j>=1)x &= x>>2;
 if(j>=2)x &= x>>4;
 return x&ends[j];
}
int E(U f){
 if(!f)return 0;
 auto a=sig(f);
 return 195+160*pc(filled(a.v[0],0))+112*pc(filled(a.v[1],1))
   +42*(pc(filled(a.v[2],2))+pc(filled(a.v[3],3))+pc(filled(a.v[4],4)))-210*pc(f);
}
int eL(U f,int e){return e+21*pc(f&(ranks[3]|ranks[4]));}
int eH(U f,int e){return e+21*pc(f&(ranks[2]|ranks[3]));}
struct Rep {U f; int e;};
vector<Rep> reps;
unordered_set<U> seen;
vector<U> bucket[4001];
long long generated=0, small=0;
void collect(U f){
 ++generated;
 int e=E(f), l=eL(f,e), h=eH(f,e);
 if(h<2500 && h>=-1500)bucket[h+1500].push_back(f);
 if(h < -1500){puts("ERROR bucket underflow");exit(2);}
 if(l>=735)return;
 ++small;
 if(seen.count(f))return;
 reps.push_back({f,l});
 for(int i=0;i<np;++i){
  U z=0;
  for(U a=f;a;a&=a-1) z|=bit(permu[i][__builtin_ctzll(a)]);
  seen.insert(z);
 }
}
void gen(U f,U avail){
 collect(f);
 while(avail){
  int i=__builtin_ctzll(avail);avail&=avail-1;
  gen(f|bit(i),avail&~compa[i]);
 }
}
U occ(U f,bool high,int group){
 U mask=(group==1?(high?ranks[2]:ranks[4]):ranks[3])&f, res=0;
 for(;mask;mask&=mask-1){
  int x=__builtin_ctzll(mask);
  if((group==1&&!high)||(group!=1&&high))x^=63;
  if(grp[x]==group)res|=bit(shiftv[x]);
 }
 return res;
}
int main(){
 int num[7]{};
 for(int s=0;s<64;++s){
  int k=pc(s);ranks[k]|=bit(s);
  for(int a=0;a<64;++a){
   if((a&s)==s)up[s]|=bit(a);
   if((a&s)==s||(a&s)==a)compa[s]|=bit(a);
  }
  if(k<1||k>3)continue;
  int i=num[k]++,g=(k==3?2+i/8:k-1),d=(k==3?(i%8)*8:i*(1<<k));
  grp[s]=g;shiftv[s]=d;ends[g]|=bit(d);
  for(int x=0;x<64;++x){
   int t=0,j=0;
   for(int a=0;a<6;++a)if(s&(1<<a)){t|=((x>>a)&1)<<j;++j;}
   singleSig[x].v[g]|=bit(d+t);
  }
 }
 for(int i=0;i<8;++i)for(int b=1;b<256;++b)for(int j=0;j<5;++j)
  tab[i][b].v[j]=tab[i][b&(b-1)].v[j]|singleSig[8*i+__builtin_ctz(b)].v[j];
 array<int,6> p={0,1,2,3,4,5};
 do{
  for(int x=0;x<64;++x)for(int j=0;j<6;++j)if(x&(1<<j))permu[np][x]|=1<<p[j];
  ++np;
 }while(next_permutation(p.begin(),p.end()));
 gen(0,~U(0));
 sort(reps.begin(),reps.end(),[](auto a,auto b){return a.e<b.e;});
 printf("six-antichains=%lld eL<735 labeled=%lld reps=%zu min=%d\n",generated,small,reps.size(),reps[0].e);
 fflush(stdout);
 if(1470-reps[0].e>2500){puts("ERROR bucket cutoff");return 2;}
 long long scans=0,exact=0,zeros=0;
 int best=999999,done=0;
 auto start=chrono::steady_clock::now();
 for(auto r:reps){
  U f=r.f, invalid=0;
  for(U a=f;a;a&=a-1)invalid|=up[__builtin_ctzll(a)];
  auto l=sig(f);U sl[5],ol[5]{};
  for(int j=0;j<5;++j){sl[j]=filled(l.v[j],j);if(j)ol[j]=occ(f,false,j);}
  for(int eh=r.e;eh<1470-r.e;++eh){
   auto &v=bucket[eh+1500];
   scans+=v.size();
   for(U h:v){
    if(invalid&h)continue;
    ++exact;
    auto b=sig(h);
    int h0=bool(f|h),h1=bool(f)&&bool(h),h2=0,h3=0,t=0;
    for(int j=0;j<5;++j){
     U u=filled(l.v[j]|b.v[j],j),c=sl[j]&filled(b.v[j],j);
     if(!j){h1+=pc(u);h2+=pc(c);}
     else if(j==1){h2+=pc(u);h3+=pc(c);t+=pc(c&~(ol[j]|occ(h,true,j)));}
     else {h3+=pc(u);t+=pc(u&~(ol[j]|occ(h,true,j)));}
    }
    int d=105*h0+90*h1+70*h2+42*h3-105*(pc(f)+pc(h));
    best=min(best,d-21*t);zeros+=(d==21*t);
    if(d<21*t){
     printf("stronger inequality FAIL L=%llu H=%llu size=%d h=%d,%d,%d,%d t=%d 105D7=%d\n",
      (unsigned long long)f,(unsigned long long)h,pc(f)+pc(h),h0,h1,h2,h3,t,d);
     return 0;
    }
   }
  }
  ++done;
  if(done%25==0 && chrono::duration<double>(chrono::steady_clock::now()-start).count()>240)break;
 }
 printf("done=%d/%zu oriented pair scans=%lld compatible exact=%lld min_tested=%d zeros_tested=%lld\n",
  done,reps.size(),scans,exact,best,zeros);
}
'''
with tempfile.TemporaryDirectory() as d:
    p = Path(d)
    (p/"check.cpp").write_text(src)
    cc = shutil.which("g++") or shutil.which("clang++")
    if not cc:
        print("No C++ compiler")
    else:
        subprocess.run([cc,"-std=c++17","-O3","-march=native",str(p/"check.cpp"),"-o",str(p/"check")],check=True)
        subprocess.run([str(p/"check")],check=True,timeout=275)
```
