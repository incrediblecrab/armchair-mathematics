```python
from pathlib import Path
from tempfile import TemporaryDirectory
from math import comb, gcd
import shutil, subprocess, time

# Screen every affine class, not just random or structured representatives.
# The explicit cover tested is homogeneous: y_O=|O|w_O/a(O), where a(O)
# is a largest packing of rotations of its representative. A positive
# screening result certifies that very cover, without writing all its rows.
source = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using U=uint32_t; using L=uint64_t;
constexpr U G=0x7fffffffu;
U rot(U m,int t){return ((m<<t)&G)|(m>>(31-t));}
int pc(U m){return __builtin_popcount(m);}
int ix(U b){return __builtin_ctz(b);}
U bit(int i){return 1u<<i;}
U adj[31],cache[32768],perm[31][4][256];
int inv[31];
L tail5[32];
struct Shape{int i,j,k;U factor;};
std::vector<Shape> shapes[5];
U findpack(U c,int k){
 if(!k)return 0;
 while(pc(c)>=k){
  U b=c&-c;c^=b;
  U s=findpack(c&adj[ix(b)],k-1);
  if(s!=~0u)return s|b;
 }
 return ~0u;
}
U packing(U m){
 U f=0;
 for(U z=m;z;z&=z-1)f|=rot(m,(31-ix(z))%31);
 U &v=cache[(f>>1)&32767];
 if(v)return v;
 U c=G^f;
 for(int i=0;i<31;++i)adj[i]=rot(c,i);
 for(int k=std::min({pc(c),31/pc(m)-1,6});k>=0;--k){
  U s=findpack(c,k);
  if(s!=~0u){
   v=s|1;
   U used=0;
   for(U z=v;z;z&=z-1){
    U r=rot(m,ix(z));if(used&r)std::abort();used|=r;
   }
   return v;
  }
 }
 std::abort();
}
void addshape(int h,int i,int j,int k){
 U t=1|bit(i)|bit(j)|bit(k);
 for(U z=t&~1u;z;z&=z-1)if(rot(t,31-ix(z))<t)return;
 U fac=h==4?420/pc(packing(t)):0;
 shapes[h].push_back({i,j,k,fac});
}
void init(){
 addshape(1,0,0,0);
 for(int i=1;i<31;++i){
  addshape(2,i,0,0);
  for(int j=i+1;j<31;++j){
   addshape(3,i,j,0);
   for(int k=j+1;k<31;++k)addshape(4,i,j,k);
  }
 }
 if(shapes[2].size()!=15||shapes[3].size()!=145||shapes[4].size()!=1015)std::abort();
 for(int n=0;n<=31;++n){
  L choose=1,small=1;
  for(int j=1;j<=4&&j<=n;++j){choose=choose*(n-j+1)/j;small+=choose;}
  tail5[n]=(1ull<<n)-small;
 }
 for(int a=1;a<31;++a){
  for(int b=1;b<31;++b)if(a*b%31==1)inv[a]=b;
  for(int j=0;j<4;++j)for(int v=1;v<256;++v){
   int i=8*j+ix(v);
   perm[a][j][v]=perm[a][j][v&(v-1)]|(i<31?bit(a*i%31):0);
  }
 }
}
struct Stat{L counts[3]={},worst=0;U worstD=0,firstMiss=0;};
Stat stats[32];
void screen(U D){
 int d=pc(D);
 L lim=1ull<<d;
 U r[31];
 for(int i=0;i<31;++i)r[i]=rot(D,i);
 U eligible[1176];int used=0;
 L tail=0,weightedTail=0;
 for(int h=1;h<=4;++h)for(auto p:shapes[h]){
  U c=D&r[p.i]&r[p.j]&r[p.k];
  int s=pc(c);
  if(s>=4){
   eligible[used++]=c;
   if(h==4){
    tail+=tail5[s];
    weightedTail+=tail5[s]*p.factor;
   }
  }
 }
 // H=-T has M(H)=-C_T. The h<=4 contribution is therefore exact,
 // including all rotations, with the empty hole counted separately.
 L upper=1+31*(L(used)+tail);
 int category=0;
 L scaled=420*upper;
 if(upper>lim){
  // For |H|>=5 distribute its cost 1/a(M) over its binom(|M|,4)
  // four-witness subsets T. Each charge is <=1/a(T):
  // equality when |M|=4; when |M|=5, a(M)>=2 by |M-M|<=21;
  // for |M|>=6 there are >=15 subsets, whereas a(T)<=7.
  L small=0;
  for(int i=0;i<used;++i)small+=420/pc(packing(eligible[i]));
  scaled=420+31*(small+weightedTail);
  category=scaled<=420*lim?1:2;
 }
 auto &st=stats[d];
 ++st.counts[category];
 if(category==2&&!st.firstMiss)st.firstMiss=D;
 if(st.worst<scaled){st.worst=scaled;st.worstD=D;}
}
U mul(U a,U m){
 return perm[a][0][m&255]|perm[a][1][(m>>8)&255]|
        perm[a][2][(m>>16)&255]|perm[a][3][m>>24];
}
int main(int argc,char**argv){
 if(argc!=2)return 1;
 int k=std::atoi(argv[1]);if(k<2||k>15)return 2;
 init();
 // Normalize two ordered distinct elements of A to 0,1. Visit codes in
 // increasing order; mark only normalized images. No probabilistic hashing.
 std::vector<L> seen(1u<<23,0);
 U v=(1u<<(k-2))-1;
 while(v<(1u<<29)){
  U A=(v<<2)|3;
  if(!(seen[v>>6]&(1ull<<(v&63)))){
   U images[31];for(int i=1;i<31;++i)images[i]=mul(i,A);
   for(U za=A;za;za&=za-1){
    int a=ix(za);
    for(U z=A^bit(a);z;z&=z-1){
     int u=inv[(31+ix(z)-a)%31];
     U m=rot(images[u],(31-a*u%31)%31);
     if((m&3)!=3||m<A)std::abort();
     U id=m>>2;seen[id>>6]|=1ull<<(id&63);
    }
   }
   screen(A);
   if(k>=4)screen(G^A);
  }
  if(!v)break;
  U lo=v&-v,hi=v+lo;
  v=hi|(((v^hi)>>2)/lo);
 }
 for(int d:{k,31-k}){
  auto &s=stats[d];if(!s.worstD)continue;
  printf("%d %llu %llu %llu %llu %u %u\n",d,
         (unsigned long long)s.counts[0],(unsigned long long)s.counts[1],
         (unsigned long long)s.counts[2],(unsigned long long)s.worst,
         s.worstD,s.firstMiss);
 }
}
'''
def class_count(k):
    # Nonidentity translations fix no proper nonempty set. A nonidentity
    # multiplier has one fixed point and cycles of length ord_31(a).
    s=comb(31,k)
    for a in range(2,31):
        t=next(t for t in range(1,31) if pow(a,t,31)==1)
        s+=31*sum(comb(30//t,(k-e)//t) for e in (0,1)
                  if k>=e and (k-e)%t==0)
    assert s%930==0
    return s//930

with TemporaryDirectory(prefix="screen31_") as tmp:
    root=Path(tmp)
    (root/"s.cpp").write_text(source)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",
                    "-march=native",str(root/"s.cpp"),"-o",str(root/"s")],check=True)
    start=time.monotonic()
    print("d | singleton-certified | homogeneous-certified additional | need exact DP | "
          "max screen bound times 420 | D attaining max | first unscreened D",flush=True)
    for k in range(2,16):
        remain=255-(time.monotonic()-start)
        if remain<2:break
        try:
            out=subprocess.check_output([str(root/"s"),str(k)],text=True,timeout=remain)
        except subprocess.TimeoutExpired:
            print("time limit at k",k,flush=True)
            break
        for line in out.splitlines():
            d,n0,n1,n2,cost,D,miss=map(int,line.split())
            assert n0+n1+n2==class_count(k)
            print(line,"elapsed",round(time.monotonic()-start,1),flush=True)
```
