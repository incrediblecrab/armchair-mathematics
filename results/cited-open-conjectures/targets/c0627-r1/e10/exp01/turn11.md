```python
from math import comb
from collections import defaultdict
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil

# Count actual M, not just (S,B). The deficit from 4B+3 on S is three:
# 1+1+1, 2+1, or 3. The last pattern needs B_d>0 to keep d occupied.
assignments = matrices = 0
for t in range(7, 17):
    v = 33-2*t
    n = m = 0
    for o in range(max(0,t+v-19), min(t,v)+1):
        a = comb(25,19)*comb(19,t)*comb(t,o)*comb(19-t,v-o)
        n += a
        m += a*(comb(19,3) + 19*18 + t+v-o)
    assert n == comb(25,19)*comb(19,t)*comb(19,v)
    assignments += n
    matrices += m
    print("t, labeled (S,B), labeled M:", t,n,m)
dp = {(0,0): 1}
for _ in range(19):
    nxt = defaultdict(int)
    for (length,b),z in dp.items():
        for m in range(1,16):
            if length+m <= 186 and b+m//4 <= 33:
                nxt[length+m,b+m//4] += z
    dp = nxt
assert matrices == comb(25,19)*dp[186,33]
print("total assignments and cap matrices:",assignments,matrices,flush=True)

# For an explicit t=10 matrix, compute the full *indexed* coefficient,
# not a single-witness bound. Also compute its entire even-profile
# subtotal, which is unchanged by ANY cellwise +8 twist in six dimensions.
Vmask = 32029121
V = [i for i in range(25) if Vmask >> i & 1]
d = 19
assert d in V and len(V)==13
U = {d, *[i for i in V if i!=d][:3], *[i for i in range(25) if i not in V][:6]}
S = U.union(V)
M = [4*(2*(i in U)+(i in V))+3*(i in S)-3*(i==d) for i in range(25)]
assert len(U)==10 and len(S)==19 and sum(M)==186 and sum(m//4 for m in M)==33
print("explicit M rows:",[M[i:i+5] for i in range(0,25,5)],flush=True)

src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdint>
#include <vector>
using namespace std;
using W=uint64_t;using D=__uint128_t;
struct Count { W a=0,b=0,c=0; };
void add(Count &x,const Count &y,unsigned w){
 D a=D(y.a)*w+x.a;
 D b=D(y.b)*w+x.b+(a>>64);
 D c=D(y.c)*w+x.c+(b>>64);
 x={W(a),W(b),W(c)};
}
int main(){
 int M[25],A[]={0,6,5,3,7},B[16][16]={},v[]={-1,1,1,1,-2};
 for(int &m:M)if(scanf("%d",&m)!=1)return 2;
 for(int i=0;i<16;i++){B[i][0]=B[i][i]=1;for(int j=1;j<i;j++)B[i][j]=B[i-1][j]+B[i-1][j-1];}
 for(int mode=0;mode<3;mode++){
  int step=mode==2?2:1, n=16/step, bits=mode==2?3:4, N=n*n*n,L=96/step;
  Count answer{},rowOnly{};
  for(int t=0;t<n;t++){
   vector<Count> a((L+1)*N);
   vector<unsigned char> live(L+1);
   live[0]=1;a[0].a=1;
   int cum=0;
   for(int i=0;i<5;i++){
    for(int j=0;j<5;j++){
     int m=M[5*i+j], hmax=m/step;
     if(!hmax)continue;
     int twist=mode==1?((i*j+i+2*j+1)&7):0;
     vector<unsigned short> src((hmax+1)*N);
     for(int h=1;h<=hmax;h++)for(int x=0;x<N;x++){
      int y=0;
      for(int k=0;k<3;k++){
       int z=((A[j]>>k)&1)+8*((twist>>k)&1);
       y|=(((x>>(bits*k))-h*z)&(n-1))<<(bits*k);
      }
      src[h*N+x]=y;
     }
     for(int l=L;l>=1;l--)for(int h=1;h<=min(l,hmax);h++){
      if(!live[l-h])continue;
      live[l]=1;
      Count *out=&a[l*N],*in=&a[(l-h)*N];
      const unsigned short *ix=&src[h*N];int w=B[m][h*step];
      for(int x=0;x<N;x++)add(out[x],in[ix[x]],w);
     }
    }
    cum+=v[i];
    for(int l=0;l<=L;l++)if(live[l]&&((l-t*cum)&(n-1))){
     live[l]=0;fill(a.begin()+l*N,a.begin()+(l+1)*N,Count{});
    }
   }
   add(answer,a[L*N],1);
   for(int x=0;x<N;x++)add(rowOnly,a[L*N+x],1);
  }
  printf("%d %016llx%016llx%016llx %016llx%016llx%016llx\n",mode,
   (unsigned long long)answer.c,(unsigned long long)answer.b,(unsigned long long)answer.a,
   (unsigned long long)rowOnly.c,(unsigned long long)rowOnly.b,(unsigned long long)rowOnly.a);
 }
}
'''
def row_check(step):
    n,L = 16//step,96//step
    ans=0
    for t in range(n):
        p=[1]+[0]*L
        cum=0
        for i,z in enumerate((-1,1,1,1,-2)):
            for m in M[5*i:5*i+5]:
                p=[sum(p[l-h]*comb(m,step*h) for h in range(min(l,m//step)+1)) for l in range(L+1)]
            cum+=z
            p=[a if (l-t*cum)%n==0 else 0 for l,a in enumerate(p)]
        ans+=p[L]
    return ans
with TemporaryDirectory() as tmp:
    f=Path(tmp)/"indexed.cpp";exe=Path(tmp)/"indexed"
    f.write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",str(f),"-o",str(exe)],check=True)
    s=subprocess.check_output([str(exe)],input=" ".join(map(str,M)),text=True)
row_totals={step:row_check(step) for step in (1,2)}
out=[]
for line in s.splitlines():
    mode,x,rc=line.split()
    mode=int(mode); x=int(x,16);rc=int(rc,16)
    assert 0 < x <= rc == row_totals[2 if mode==2 else 1] <= comb(186,96) < 2**192
    out.append(x)
    print(("N96 untwisted","N96 mixed right +8 twists","even indexed subtotal, all twists")[mode],x)
assert out[2]<=min(out[:2])
```
