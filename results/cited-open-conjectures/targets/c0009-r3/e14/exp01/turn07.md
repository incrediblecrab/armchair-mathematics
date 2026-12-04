```python
import base64, json, zlib, random, time
from itertools import combinations
from pysat.solvers import Glucose4, Minisat22
from pysat.card import CardEnc, EncType

# Give each physical vertex a core identity or a feasible outsider type.
# Mixed edge variables transfer singleton implications without first
# guessing the physical positions of the other core vertices.
cpp=r'''
#include <algorithm>
#include <cstdint>
using namespace std;
using U=uint32_t;
U B(int i){return U(1)<<i;}
extern "C" bool test(const char*w,int d,int t,const int*ts,int m,U*r,U*b){
 int n=d+1+m,z[31],h=0,p=0;U full=B(n)-1;
 for(int g=0;g<=d+1;++g){
  for(int j=0;j<m;++j)if(ts[j]/2==g)z[p++]=d+1+j;
  if(g<=d){if(g==t){h=p;z[p++]=d;}else z[p++]=g<t?d-t+g:g-t-1;}
 }
 for(int i=0;i<n;++i)r[i]=b[i]=0;
 for(int i=0;i<n;++i)for(int j=i+1;j<n;++j){
  int x=min(z[i],z[j]),y=max(z[i],z[j]);U*v=nullptr;
  if(y==d)v=b;else if(x==d)v=r;
  else if(y<d&&(w[x]!='A'||w[y]!='B'))v=r;
  else if(x<d&&y>d){
   int a=z[i]==x?i:j,o=i+j-a;
   if(((a-h+n)%n<(o-h+n)%n)!=(ts[y-d-1]%2==0))v=r;
  }
  if(v){v[i]|=B(j);v[j]|=B(i);}
 }
 for(;;){
  U nr[31]={},nb[31]={};int def=0;
  for(int i=0;i<n;++i){
   int deg=__builtin_popcount(b[i]);
   if((r[i]&b[i])||deg>d)return false;
   def+=max(0,__builtin_popcount(r[i])+d-30);
   if(deg==d)nr[i]|=full&~(b[i]|B(i));
  }
  if(def>31*d-506)return false;
  int L[31][31]={},R[31][31]={},A[31][31]={},C[31][31]={};
  for(int s=2;s<n;++s)for(int i=0,j=s;j<n;++i,++j){
   L[i][j]=max(L[i+1][j],(r[i+1]&B(j))?1+R[i+1][j]:0);
   R[i][j]=max(R[i][j-1],(r[i]&B(j-1))?1+L[i][j-1]:0);
  }
  for(int s=n-1;s>=1;--s)for(int i=0,j=s;j<n;++i,++j){
   if(j+1<n)A[i][j]=max(A[i][j+1],(r[i]&B(j+1))?1+C[i][j+1]:0);
   if(i)C[i][j]=max(C[i-1][j],(r[j]&B(i-1))?1+A[i-1][j]:0);
   if(max(L[i][j]+A[i][j],R[i][j]+C[i][j])>=8){
    if(r[i]&B(j))return false;
    nb[i]|=B(j);nb[j]|=B(i);
   }
   U in=(B(j)-1)&~(B(i+1)-1),out=full&~(in|B(i)|B(j)),cm=b[i]&b[j],f=0;
   if((cm&in)&&(cm&out))return false;
   if(cm&in)f|=out;
   if(cm&out)f|=in;
   nr[i]|=f&b[j];nr[j]|=f&b[i];
  }
  bool more=false;
  for(int i=0;i<n;++i){
   U x=nr[i]&~r[i];if(x||(nb[i]&~b[i]))more=true;
   for(;x;x&=x-1)r[__builtin_ctz(x)]|=B(i);
   r[i]|=nr[i];b[i]|=nb[i];
  }
  if(!more)return true;
 }
}
'''
py=r'''
import ctypes,tempfile,subprocess
from pathlib import Path
from itertools import combinations
from pysat.card import CardEnc, EncType
tmp=tempfile.TemporaryDirectory()
p=Path(tmp.name)
(p/'c.cc').write_text(cpp)
subprocess.run(['c++','-std=c++17','-O3','-fPIC','-shared',str(p/'c.cc'),'-o',str(p/'c.so')],check=True)
lib=ctypes.CDLL(str(p/'c.so'))
I=ctypes.c_int;U=ctypes.c_uint32;P=ctypes.POINTER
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
  for aa in combinations(range(d),a):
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
class CNF:
 def __init__(self):self.n=0;self.f=[]
 def new(self):
  self.n+=1;return self.n
 def add(self,*l):self.f.append(list(l))
 def card(self,l,k,lower=False):
  if (lower and k<=0) or (not lower and len(l)<=k):return
  if (lower and k>len(l)) or (not lower and k<0):self.add();return
  if not lower and k==1 and len(l)<=18:
   for a,b in combinations(l,2):self.add(-a,-b)
   return
  ff=(CardEnc.atleast if lower else CardEnc.atmost)(lits=l,bound=k,top_id=self.n,encoding=EncType.seqcounter)
  self.n=max(self.n,ff.nv);self.f.extend(ff.clauses)
def graph(q,n):
 E=[[0]*n for _ in range(n)]
 for i,j in combinations(range(n),2):E[i][j]=E[j][i]=q.new()
 for i,j in combinations(range(n),2):
  c=q.new()
  for k in range(n):
   if k not in (i,j):q.add(-E[i][k],-E[j][k],c if i<k<j else -c)
 L=R=None
 for h in range(2,11):
  l={};r={}
  for s in range(h-1,n):
   for i in range(n-s):
    j=i+s
    for D,P,prev,inner in ((l,R,(i,j-1),(i+1,j)),(r,L,(i+1,j),(i,j-1))):
     v=[] if h==10 else [q.new()]
     q.add(E[i][j],*([-P[inner]] if h>2 else []),*v)
     if v:
      D[i,j]=v[0]
      if prev in D:q.add(-D[prev],*v)
  L,R=l,r
 return E
def sign(rb,i,j):
 return ((rb[1][i]>>j)&1)-((rb[0][i]>>j)&1)
def extend(q,E,w,t):
 d=len(w);m=30-d;n=31;k=d+1;test=ctor(w,t);rb=test((),True)
 cap={};out={}
 for x in range(2*(k+1)):
  g=x//2;lim=min(m,10-t) if d==17 and g<=t else m
  z=test([x],True) if lim else False
  if not z:continue
  out[x]=z;lo=1;hi=lim+1
  while hi-lo>1:
   j=(hi+lo)//2
   if test([x]*j):lo=j
   else:hi=j
  cap[x]=lo
 def mx(a,b):
  bef=sum(c for x,c in cap.items() if a<=x//2<b and x//2<=t)
  aft=sum(c for x,c in cap.items() if a<=x//2<b and x//2>t)
  return min(m,aft+(min(bef,10-t) if d==17 else bef))
 if mx(0,k+1)<m:
  q.add();return len(cap)
 # Locations available to each named core vertex. pos(C_j) = j + #earlier outsiders.
 slots=[[p for p in range(j,j+m+1) if m-mx(j+1,k+1)<=p-j<=mx(0,j+1)] for j in range(k)]
 C=[{p:q.new() for p in ps} for ps in slots]
 V=[{} for _ in range(n)]
 for x in cap:
  g=x//2
  for p in range(g,g+m):
   if p-g<=mx(0,g+1)-1 and m-1-(p-g)<=mx(g,k+1)-1:
    V[p][x]=q.new()
 for j in range(k):
  q.add(*C[j].values());q.card(list(C[j].values()),1)
  if j:
   for p,u in C[j].items():q.add(-u,*[v for h,v in C[j-1].items() if h<p])
 for p in range(n):
  opts=list(V[p].values())+[s[p] for s in C if p in s]
  q.add(*opts);q.card(opts,1)
  for x,u in V[p].items():
   g=x//2
   if g:q.add(-u,*[v for h,v in C[g-1].items() if h<p])
   if g<k:q.add(-u,*[v for h,v in C[g].items() if h>p])
 use={}
 for x,z in cap.items():
  l=[v[x] for v in V if x in v];q.card(l,z)
  use[x]=q.new()
  for u in l:q.add(-u,use[x])
  q.add(-use[x],*l)
 for x,y in combinations(cap,2):
  if not test([x,y]) and (x//2!=y//2 or not test([y,x])):q.add(-use[x],-use[y])
 # Y[j,p] is the color from named core vertex j to physical p.
 Y=[[q.new() for _ in range(n)] for _ in range(k)]
 for j in range(k):
  for p,u in C[j].items():
   for h in range(n):
    if p!=h:
     q.add(-u,-Y[j][h],E[p][h]);q.add(-u,Y[j][h],-E[p][h])
 for i,j in combinations(range(k),2):
  s=sign(rb,i,j);e=q.new()
  if s:q.add(s*e)
  for a,h in [(i,j),(j,i)]:
   for p,u in C[a].items():
    q.add(-u,-e,Y[h][p]);q.add(-u,e,-Y[h][p])
  if not s:
   for x,z in out.items():
    g=x//2;sx=sign(z,i+(i>=g),j+(j>=g))
    if sx:q.add(-use[x],sx*e)
 for p,opts in enumerate(V):
  for x,u in opts.items():
   g=x//2
   for j in range(k):
    s=sign(out[x],g,j+(j>=g))
    if s:q.add(-u,s*Y[j][p])
 return len(cap)
'''
exec(py)
B=list(branches());assert len(B)==1257
q=CNF();E=graph(q,31);bn=q.n;bc=len(q.f)
rng=random.Random(3104)
for a,b in [(8,9),(9,8),(9,9)]:
 group=[u for u in B if u[0].count('A')==a and u[0].count('B')==b]
 for w,t in rng.sample(group,8):
  q.n=bn;del q.f[bc:];start=time.monotonic()
  typ=extend(q,E,w,t)
  with Glucose4(bootstrap_with=q.f,with_proof=True) as s:
   s.conf_budget(30000);ans=s.solve_limited()
   print(w,t,'types',typ,'answer',ans,'conflicts',s.accum_stats()['conflicts'],
         'sec',round(time.monotonic()-start,3),flush=True)
   if ans is True:
    model=set(s.get_model())
    print('BLUE',[(i,j) for i,j in combinations(range(31),2) if E[i][j] in model],flush=True)
    raise SystemExit
print('PORTABLE',base64.b85encode(zlib.compress(json.dumps([cpp,py]).encode(),9)).decode())
```
