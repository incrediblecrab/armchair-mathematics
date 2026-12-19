```python
import base64, collections, ctypes, itertools, json, math, subprocess, tempfile, time, zlib
from pathlib import Path

cpp = r'''
#include <algorithm>
#include <cstdint>
using namespace std;
using U=uint32_t;
U bit(int i){return U(1)<<i;}
int pc(U x){return __builtin_popcount(x);}
extern "C" bool prop(int n,int d,U *r,U *b){
 U full=bit(n)-1;
 for(;;){
  U nr[31]={},nb[31]={};int deficit=0;
  for(int i=0;i<n;++i){
   if((r[i]&b[i])||pc(b[i])>d)return false;
   deficit+=max(0,pc(r[i])-(30-d));
   if(pc(b[i])==d)nr[i]|=full&~(b[i]|bit(i));
  }
  if(deficit>31*d-506)return false;
  unsigned char il[31][31]={},ir[31][31]={},ol[31][31]={},orr[31][31]={};
  for(int s=2;s<n;++s)for(int i=0,j=s;j<n;++i,++j){
   il[i][j]=max<int>(il[i+1][j],(r[i+1]&bit(j))?1+ir[i+1][j]:0);
   ir[i][j]=max<int>(ir[i][j-1],(r[i]&bit(j-1))?1+il[i][j-1]:0);
  }
  for(int s=n-1;s>=1;--s)for(int i=0,j=s;j<n;++i,++j){
   if(j+1<n)ol[i][j]=max<int>(ol[i][j+1],(r[i]&bit(j+1))?1+orr[i][j+1]:0);
   if(i)orr[i][j]=max<int>(orr[i-1][j],(r[j]&bit(i-1))?1+ol[i-1][j]:0);
   if(max(il[i][j]+ol[i][j],ir[i][j]+orr[i][j])>=8){
    if(r[i]&bit(j))return false;
    nb[i]|=bit(j);nb[j]|=bit(i);
   }
   U in=(bit(j)-1)&~(bit(i+1)-1),out=full&~(in|bit(i)|bit(j));
   U cm=b[i]&b[j],f=0;
   if((cm&in)&&(cm&out))return false;
   if(cm&in)f|=out;
   if(cm&out)f|=in;
   nr[i]|=f&b[j];nr[j]|=f&b[i];
  }
  bool more=false;
  for(int i=0;i<n;++i){
   U x=nr[i]&~r[i];
   if(x||(nb[i]&~b[i]))more=true;
   for(;x;x&=x-1)r[__builtin_ctz(x)]|=bit(i);
   r[i]|=nr[i];b[i]|=nb[i];
  }
  if(!more)return true;
 }
}
extern "C" bool test(const char*w,int d,int t,const int*cnt,int side,U*r,U*b){
 int z[31],n=0,h=0;
 for(int g=0;g<=d+1;++g){
  for(int j=0;j<cnt[g];++j)z[n++]=-2;
  if(g<=d){if(g==t){h=n;z[n++]=-1;}else z[n++]=(g<t?d-t+g:g-t-1);}
 }
 for(int i=0;i<n;++i)r[i]=b[i]=0;
 for(int i=0;i<n;++i)for(int j=i+1;j<n;++j){
  int x=min(z[i],z[j]),y=max(z[i],z[j]);U*p=nullptr;
  if(x==-1)p=b;
  else if(x==-2&&y==-1)p=r;
  else if(x>=0&&(w[x]!='A'||w[y]!='B'))p=r;
  else if(x==-2&&y>=0&&side>=0){
   int o=z[i]==-2?i:j,v=i+j-o;
   if(((v-h+n)%n<(o-h+n)%n)!=(side==0))p=r;
  }
  if(p){p[i]|=bit(j);p[j]|=bit(i);}
 }
 return prop(n,d,r,b);
}
'''
py = r'''
import collections,ctypes,itertools,subprocess,tempfile,time
from pathlib import Path
tmp=tempfile.TemporaryDirectory()
p=Path(tmp.name)
(p/'c.cc').write_text(cpp)
subprocess.run(['c++','-std=c++17','-O3','-fPIC','-shared',str(p/'c.cc'),'-o',str(p/'c.so')],check=True)
lib=ctypes.CDLL(str(p/'c.so'))
I=ctypes.c_int;U=ctypes.c_uint32;P=ctypes.POINTER
lib.test.argtypes=[ctypes.c_char_p,I,I,P(I),I,P(U),P(U)]
lib.test.restype=ctypes.c_bool
lib.prop.argtypes=[I,I,P(U),P(U)]
lib.prop.restype=ctypes.c_bool
def words(a,b):
 d=a+b
 for comb in itertools.combinations(range(d),a):
  z=['B']*d
  for i in comb:z[i]='A'
  f=k=0
  for c in z:
   if c=='A':f+=1
   elif f:f-=1;k+=1
  if k==min(a,b):yield ''.join(z)
def branches():
 for a,b in [(8,9),(9,8),(9,9)]:
  d=a+b
  W=list(words(a,b));M=(1<<len(W))-1
  A=[sum(1<<j for j,w in enumerate(W) if w[i]=='A') for i in range(d)]
  red=[[M&~(A[min(i,j)]&~A[max(i,j)]) for j in range(d)] for i in range(d)]
  for t in range((10 if d==17 else 9)+1):
   o=list(range(d-t,d))+list(range(d-t))
   E=[[red[i][j] for j in o] for i in o]
   L=R=[[M]*d for i in o]
   for h in range(2,11):
    l=[[0]*d for i in o];r=[[0]*d for i in o]
    for s in range(h-1,d):
     for i in range(d-s):
      j=i+s
      l[i][j]=l[i][j-1]|(E[i][j]&R[i+1][j])
      r[i][j]=r[i+1][j]|(E[i][j]&L[i][j-1])
    L,R=l,r
   m=M
   for i in range(d):m&=~(L[i][-1]|R[0][i])
   while m:
    u=m&-m;m-=u;w=W[u.bit_length()-1]
    if d==18 and t==9 and w>w[::-1].translate(str.maketrans('AB','BA')):continue
    yield w,t
def ctor(w,t):
 d=len(w);m=30-d;enc=w.encode()
 r=(U*31)();b=(U*31)()
 def test(c,side=-1,edges=False):
  ok=lib.test(enc,d,t,(I*(d+2))(*c),side,r,b)
  if edges and ok:
   n=d+1+sum(c)
   return list(r)[:n],list(b)[:n]
  return ok
 return test
'''
exec(py)

# Search the down-set of gap multiplicity vectors. Outsiders have NO
# prescribed side in a multi-outsider test. Singletons test both sides.
# At each node use projection to compute a separate upper bound for
# every unassigned gap before choosing its multiplicity.
def probe(w,t,budget):
    d=len(w); m=30-d; test=ctor(w,t); c=[0]*(d+2)
    calls=nodes=full=0
    def feasible():
        nonlocal calls
        calls+=1
        if calls>=budget:raise OverflowError
        return test(c)
    gaps=[]
    for g in range(d+2):
        c[g]=1
        if (d==18 or g>t or t<10) and (test(c,0) or test(c,1)):gaps.append(g)
        c[g]=0
    def visit(gs,left):
        nonlocal nodes,full
        nodes+=1
        if not left:
            full+=1
            return
        cs=[]
        for g in gs:
            lo=0;hi=1+min(left,10-t-sum(c[:t+1]) if d==17 and g<=t else left)
            while hi-lo>1:
                k=(hi+lo)//2;c[g]=k
                if feasible():lo=k
                else:hi=k
            c[g]=0
            if lo:cs.append((lo,g))
        pre=sum(z for z,g in cs if g<=t)
        post=sum(z for z,g in cs if g>t)
        total=post+(min(pre,10-t-sum(c[:t+1])) if d==17 else pre)
        if total<left:return
        z,g=max(cs)
        other=[j for _,j in cs if j!=g]
        for k in range(z,max(-1,left-sum(k0 for k0,j in cs if j!=g)-1),-1):
            c[g]=k
            visit(other,left-k)
        c[g]=0
    exhausted=True
    try:visit(gaps,m)
    except OverflowError:exhausted=False
    return len(gaps),exhausted,calls,nodes,full

B=list(branches())
print("representatives",len(B),flush=True)
rng=__import__('random').Random(104)
for a,b in [(8,9),(9,8),(9,9)]:
    sample=rng.sample([x for x in B if x[0].count('A')==a and x[0].count('B')==b],8)
    for w,t in sample:
        start=time.monotonic()
        print(w,t,probe(w,t,24000),"sec",round(time.monotonic()-start,2),flush=True)
# Portable source for future sandbox runs, which start with an empty /tmp.
print("HELPER",base64.b85encode(zlib.compress(json.dumps([cpp,py]).encode(),9)).decode())
```
