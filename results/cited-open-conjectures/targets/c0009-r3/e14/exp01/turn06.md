```python
from pathlib import Path
from tempfile import TemporaryDirectory
from itertools import combinations
from collections import Counter
import ctypes, subprocess, time, zlib, base64, json, random
from pysat.solvers import Glucose4
from pysat.card import CardEnc,EncType

cpp=r'''
#include <algorithm>
#include <cstdint>
using namespace std;
using U=uint32_t;
U B(int i){return U(1)<<i;}
int pc(U x){return __builtin_popcount(x);}
extern "C" bool test(const char*w,int d,int t,const int*types,int m,U*r,U*b){
 int n=d+1+m,z[31],h=0,p=0; U full=B(n)-1;
 for(int g=0;g<=d+1;++g){
  for(int j=0;j<m;++j)if(types[j]/2==g)z[p++]=d+1+j;
  if(g<=d){if(g==t){h=p;z[p++]=d;}else z[p++]=(g<t?d-t+g:g-t-1);}
 }
 for(int i=0;i<n;++i)r[i]=b[i]=0;
 for(int i=0;i<n;++i)for(int j=i+1;j<n;++j){
  int x=min(z[i],z[j]),y=max(z[i],z[j]); U *v=nullptr;
  if(y==d)v=b;
  else if(x==d)v=r;
  else if(y<d&&(w[x]!='A'||w[y]!='B'))v=r;
  else if(x<d&&y>d){
   int a=z[i]==x?i:j,o=i+j-a;
   if(((a-h+n)%n<(o-h+n)%n)!=(types[y-d-1]%2==0))v=r;
  }
  if(v){v[i]|=B(j);v[j]|=B(i);}
 }
 for(;;){
  U nr[31]={},nb[31]={};int def=0;
  for(int i=0;i<n;++i){
   if((r[i]&b[i])||pc(b[i])>d)return false;
   def+=max(0,pc(r[i])+d-30);
   if(pc(b[i])==d)nr[i]|=full&~(b[i]|B(i));
  }
  if(def>31*d-506)return false;
  unsigned char il[31][31]={},ir[31][31]={},ol[31][31]={},orr[31][31]={};
  for(int s=2;s<n;++s)for(int i=0,j=s;j<n;++i,++j){
   il[i][j]=max<int>(il[i+1][j],(r[i+1]&B(j))?1+ir[i+1][j]:0);
   ir[i][j]=max<int>(ir[i][j-1],(r[i]&B(j-1))?1+il[i][j-1]:0);
  }
  for(int s=n-1;s>=1;--s)for(int i=0,j=s;j<n;++i,++j){
   if(j+1<n)ol[i][j]=max<int>(ol[i][j+1],(r[i]&B(j+1))?1+orr[i][j+1]:0);
   if(i)orr[i][j]=max<int>(orr[i-1][j],(r[j]&B(i-1))?1+ol[i-1][j]:0);
   if(max(il[i][j]+ol[i][j],ir[i][j]+orr[i][j])>=8){
    if(r[i]&B(j))return false;
    nb[i]|=B(j);nb[j]|=B(i);
   }
   U in=(B(j)-1)&~(B(i+1)-1),out=full&~(in|B(i)|B(j));
   U cm=b[i]&b[j],f=0;
   if((cm&in)&&(cm&out))return false;
   if(cm&in)f|=out;
   if(cm&out)f|=in;
   nr[i]|=f&b[j];nr[j]|=f&b[i];
  }
  bool change=false;
  for(int i=0;i<n;++i){
   U x=nr[i]&~r[i];
   if(x||(nb[i]&~b[i]))change=true;
   for(;x;x&=x-1)r[__builtin_ctz(x)]|=B(i);
   r[i]|=nr[i];b[i]|=nb[i];
  }
  if(!change)return true;
 }
}
'''
py=r'''
import ctypes, subprocess,tempfile,itertools
from pathlib import Path
tmp=tempfile.TemporaryDirectory()
p=Path(tmp.name)
(p/'c.cc').write_text(cpp)
subprocess.run(['c++','-std=c++17','-O3','-fPIC','-shared',str(p/'c.cc'),'-o',str(p/'c.so')],check=True)
lib=ctypes.CDLL(str(p/'c.so'));I=ctypes.c_int;U=ctypes.c_uint32;P=ctypes.POINTER
lib.test.argtypes=[ctypes.c_char_p,I,I,P(I),I,P(U),P(U)]
lib.test.restype=ctypes.c_bool
def ctor(w,t):
 d=len(w);enc=w.encode();r=(U*31)();b=(U*31)()
 def test(ts=(),edges=False):
  ok=lib.test(enc,d,t,(I*len(ts))(*ts),len(ts),r,b)
  if edges and ok:
   n=d+1+len(ts);return list(r)[:n],list(b)[:n]
  return ok
 return test
def branches():
 for a,b in [(8,9),(9,8),(9,9)]:
  d=a+b;W=[]
  for aa in itertools.combinations(range(d),a):
   w=['B']*d
   for i in aa:w[i]='A'
   f=k=0
   for c in w:
    if c=='A':f+=1
    elif f:f-=1;k+=1
   if k==min(a,b):W.append(''.join(w))
  assert len(W)==4862
  M=(1<<len(W))-1
  A=[sum(1<<j for j,w in enumerate(W) if w[i]=='A') for i in range(d)]
  for t in range(11 if d==17 else 10):
   o=list(range(d-t,d))+list(range(d-t))
   e=[[M&~(A[min(i,j)]&~A[max(i,j)]) for j in o] for i in o]
   L=R=[[M]*d for i in o]
   for h in range(2,11):
    l=[[0]*d for i in o];r=[[0]*d for i in o]
    for s in range(h-1,d):
     for i in range(d-s):
      j=i+s
      l[i][j]=l[i][j-1]|(e[i][j]&R[i+1][j])
      r[i][j]=r[i+1][j]|(e[i][j]&L[i][j-1])
    L,R=l,r
   m=M
   for i in range(d):m&=~(L[i][-1]|R[0][i])
   while m:
    u=m&-m;m-=u;w=W[u.bit_length()-1]
    if d==18 and t==9 and w>w[::-1].translate(str.maketrans('AB','BA')):continue
    yield w,t
def caps(w,t,test):
 d=len(w);m=30-d;cap={}
 for x in range(2*(d+2)):
  lim=min(m,10-t) if d==17 and x//2<=t else m
  if not lim or not test([x]):continue
  lo=1;hi=lim+1
  while hi-lo>1:
   k=(hi+lo)//2
   if test([x]*k):lo=k
   else:hi=k
  cap[x]=lo
 return cap
'''
exec(py)
# Necessary relaxation on multiplicities. A failed projection excludes
# every supermultiset *if its retained types have distinct gaps*.
# If both directions occur in one gap, keep the multiplicities but drop
# one direction from the test, so no interleaving is silently excluded.
def run(w,t,limit=800):
    d=len(w);m=30-d;test=ctor(w,t);cap=caps(w,t,test)
    v={};n=0;f=[]
    for x,k in cap.items():
        for j in range(1,k+1):
            n+=1;v[x,j]=n
            if j>1:f.append([-n,n-1])
    if n<m:return 'U',0,0
    def card(lits,k,lower):
        nonlocal n
        if not lower and len(lits)<=k:return
        ff=(CardEnc.atleast if lower else CardEnc.atmost)(lits=lits,bound=k,top_id=n,encoding=EncType.totalizer)
        n=max(n,ff.nv);f.extend(ff.clauses)
    card(list(v.values()),m,True)
    card(list(v.values()),m,False)
    if d==17: card([i for (x,k),i in v.items() if x//2<=t],10-t,False)
    for x,y in combinations(cap,2):
        if not test([x,y]) and (x//2!=y//2 or not test([y,x])):
            f.append([-v[x,1],-v[y,1]])
    with Glucose4(bootstrap_with=f) as s:
        for iteration in range(limit):
            if not s.solve():return 'U',iteration,len(cap)
            M=set(s.get_model());z=Counter(x for (x,j),i in v.items() if i in M)
            projections=[]
            for prefer in (0,1):
                u=[x for x in z if x^1 not in z or x%2==prefer]
                projections.append(sorted(x for x in u for _ in range(z[x])))
            blocked=False
            for ts in projections:
                if test(ts):continue
                for j in range(len(ts)-1,-1,-1):
                    q=ts[:j]+ts[j+1:]
                    if not test(q):ts=q
                s.add_clause([-v[x,j] for x,j in sorted(Counter(ts).items())])
                blocked=True;break
            if not blocked:
                return ('ORDER' if len(projections[0])<m else 'COLOR'),iteration,len(cap)
        return 'LIMIT',limit,len(cap)

B=list(branches());assert len(B)==1257
rng=random.Random(3104);start=time.monotonic()
for a,b in [(8,9),(9,8),(9,9)]:
    group=[(w,t) for w,t in B if w.count('A')==a and w.count('B')==b]
    hist=Counter();its=Counter();mx=0
    for w,t in rng.sample(group,60):
        typ,it,k=run(w,t);hist[typ]+=1;its[typ]+=it;mx=max(mx,it)
    print(a,b,'projection outcomes',dict(hist),'iterations',dict(its),'max',mx,'elapsed',round(time.monotonic()-start,1),flush=True)
blob=base64.b85encode(zlib.compress(json.dumps([cpp,py]).encode(),9)).decode()
print("TYPED_HELPER",blob)
```
