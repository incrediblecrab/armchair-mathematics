```python
import os, shutil, subprocess, tempfile
from collections import Counter

# A strict fold in a nonuniversal graph needs h outside E, k in E,
# and an attainable distance pair h -> k. Test the LEAST closed E
# containing {0,1,k}; no enumeration of the larger choices of D is needed.
src = r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
using namespace std;
using U = uint64_t;
U bit(int x){return U(1)<<x;}
U closeE(U e,const U *r){
    U todo=e;
    while(todo){
        int h=__builtin_ctzll(todo);
        U add=r[h]&~e;
        todo=(todo&(todo-1))|add;
        e|=add;
    }
    return e;
}
int main(int argc,char **argv){
  int B=atoi(argv[1]);
  for(int b=1;b<=B;b++){
    long long intervals=0, orbits=0, forces_univ=0, equal_only=0, exceptions=0;
    for(int n=b;n<=3*b;n++){
      int A=min(b-1,n-b), M=min(n,2*b);
      intervals+=A+1;
      for(int i=0;i<=b;i++)for(int j=0;j<=b;j++)if(i!=j)
      for(int t=max(0,i+j-n);t<=min(i,j);t++){
        U layer[32][64]={};
        int delta=i+j-2*t;
        for(int p=0;p<=n-delta;p++)for(int q=0;q<=delta;q++){
          int h=p+q,k=p+delta-q;
          if(h>M||k>M)continue;
          int lo=i+h-2*(min(p,t)+min(q,i-t));
          int hi=i+h-2*(max(0,p-(n-i-j+t))+max(0,q-(j-t)));
          for(int w=lo;w<=min(b,hi);w+=2)layer[w][h]|=bit(k);
        }
        U rows[64]={};
        for(int a=b;a>=0;a--){
          for(int h=0;h<=M;h++)rows[h]|=layer[a][h];
          if(a>A || a>min(i,j))continue;
          if(n<=6){
            U direct[64]={};
            int u=(1<<i)-1,v=(1<<t)-1+(((1<<(j-t))-1)<<i);
            for(int z=0;z<(1<<n);z++){
              int w=__builtin_popcount(z);
              if(a<=w&&w<=b)
                direct[__builtin_popcount(u^z)]|=bit(__builtin_popcount(v^z));
            }
            for(int h=0;h<=M;h++)assert(rows[h]==direct[h]);
          }
          orbits++;
          U base=closeE(3,rows), required=bit(a+b+1)-1;
          if((base&required)==required){forces_univ++;continue;}
          bool found=false;
          for(int k=0;k<=M&&!found;k++){
            U e=closeE(base|bit(k),rows);
            if((e&required)==required)continue;
            for(int h=0;h<=M;h++)if(!(e&bit(h))&&(rows[h]&bit(k))){
              if(exceptions<2)
                printf("EXCEPTION n=%d a=%d b=%d i=%d j=%d t=%d E=%llu h=%d k=%d\n",
                       n,a,b,i,j,t,(unsigned long long)e,h,k);
              found=true;break;
            }
          }
          if(found)exceptions++;else equal_only++;
        }
      }
    }
    printf("b=%d intervals=%lld orbits=%lld inclusion_forces_universal=%lld nonuniv_equal_only=%lld nonuniv_strict=%lld\n",
           b,intervals,orbits,forces_univ,equal_only,exceptions);
    fflush(stdout);
  }
}
'''
cc = next((shutil.which(x) for x in ('g++','clang++','c++') if shutil.which(x)),None)
if cc:
    with tempfile.TemporaryDirectory() as tmp:
        exe=os.path.join(tmp,'foldscan')
        subprocess.run([cc,'-x','c++','-std=c++17','-O3','-o',exe,'-'],
                       input=src,text=True,check=True)
        subprocess.run([exe,'22'],check=True)
else:
    def close(e,rows):
        todo=e
        while todo:
            z=todo&-todo
            new=rows[z.bit_length()-1]&~e
            todo=(todo^z)|new
            e|=new
        return e
    for b in range(1,9):
        counts=Counter()
        for n in range(b,3*b+1):
            M=min(2*b,n)
            for i in range(b+1):
                for j in range(b+1):
                    if i==j: continue
                    for t in range(max(0,i+j-n),min(i,j)+1):
                        L=[[0]*(M+1) for _ in range(b+1)]
                        d=i+j-2*t
                        for p in range(n-d+1):
                            for q in range(d+1):
                                h,k=p+q,p+d-q
                                if max(h,k)>M: continue
                                lo=i+h-2*(min(p,t)+min(q,i-t))
                                hi=i+h-2*(max(0,p-n+i+j-t)+max(0,q-j+t))
                                for w in range(lo,min(b,hi)+1,2): L[w][h]|=1<<k
                        R=[0]*(M+1)
                        for a in range(b,-1,-1):
                            R=[x|y for x,y in zip(R,L[a])]
                            if a>min(b-1,n-b,i,j): continue
                            req=(1<<(a+b+1))-1
                            base=close(3,R)
                            if base&req==req:
                                counts['inclusion_forces_universal']+=1
                                continue
                            exc=False
                            for k in range(M+1):
                                e=close(base|1<<k,R)
                                if e&req!=req and any(not(e>>h&1) and r>>k&1
                                                     for h,r in enumerate(R)):
                                    exc=True;break
                            counts['nonuniv_strict' if exc else 'nonuniv_equal_only']+=1
        print('b',b,dict(counts),flush=True)
```
