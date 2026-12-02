```python
import base64, zlib, tempfile, subprocess, sys
from pathlib import Path

program = r'''
import math, ctypes, subprocess, tempfile, time, sys, json
from pathlib import Path
from collections import Counter
from functools import cache
import numpy as np
import sympy as sp

cpp=r"""
#include <algorithm>
#include <vector>
#include <cstdint>
#include <cstring>
#include <gmp.h>
#ifdef __PCLMUL__
#include <wmmintrin.h>
#endif
using U=uint64_t;
extern "C" int kernel(int n,const U* f,U* out){
 int w=(n+63)/64; U mask=~U(0)>>(63-(n-1)%64);
 std::vector<U> mat(size_t(2*w)*n),cur(w);cur[0]=1;
 std::vector<U*> row(n);
 for(int j=0;j<n;j++){
  U* v=row[j]=mat.data()+size_t(j)*2*w;
  v[j/64]=U(1)<<(j%64);
  std::copy(cur.begin(),cur.end(),v+w);
  v[w+j/64]^=U(1)<<(j%64);
  for(int z=0;z<2;z++){
   bool top=(cur.back()>>((n-1)%64))&1;
   U c=0;
   for(int i=0;i<w;i++){U a=cur[i];cur[i]=(a<<1)|c;c=a>>63;}
   if(top)for(int i=0;i<w;i++)cur[i]^=f[i];
   cur.back()&=mask;
  }
 }
 int r=0;
 for(int k=n-1;k>=0;k--){
  int l=w+k/64;U bit=U(1)<<(k%64);int j=r;
  while(j<n&&!(row[j][l]&bit))j++;
  if(j==n)continue;
  std::swap(row[r],row[j]);const U* u=row[r++];
  for(j=r;j<n;j++)if(row[j][l]&bit){
   U* v=row[j];for(int i=0;i<=l;i++)v[i]^=u[i];
  }
 }
 for(int j=r;j<n;j++)std::memcpy(out+size_t(j-r)*w,row[j],8*w);
 return n-r;
}
extern "C" void clmul(int n,const U* a,int m,const U* b,U* c){
 for(int i=0;i<n;i++)for(int j=0;j<m;j++){
#ifdef __PCLMUL__
  __m128i x=_mm_clmulepi64_si128(_mm_cvtsi64_si128(a[i]),_mm_cvtsi64_si128(b[j]),0);
  U z[2];_mm_storeu_si128((__m128i*)z,x);
  c[i+j]^=z[0];c[i+j+1]^=z[1];
#else
  U t=b[j];while(t){int k=__builtin_ctzll(t);c[i+j]^=a[i]<<k;if(k)c[i+j+1]^=a[i]>>(64-k);t&=t-1;}
#endif
 }
}
extern "C" void conv(int n,const unsigned* a,int m,const unsigned* b,unsigned* c){
 std::vector<U> v(std::max(std::max(n,m),n+m));mpz_t A,B;mpz_inits(A,B,NULL);
 for(int i=0;i<n;i++)v[i]=a[i];mpz_import(A,n,-1,8,0,0,v.data());
 for(int i=0;i<m;i++)v[i]=b[i];mpz_import(B,m,-1,8,0,0,v.data());
 mpz_mul(A,A,B);size_t l;mpz_export(v.data(),&l,-1,8,0,0,A);
 for(int i=0;i<n+m-1;i++)c[i]=i<(int)l?v[i]:0;
 mpz_clears(A,B,NULL);
}
"""
start=time.monotonic()
tmp=tempfile.TemporaryDirectory()
root=Path(tmp.name)
(root/"k.cpp").write_text(cpp)
subprocess.run(["g++","-O3","-march=native","-shared","-fPIC",str(root/"k.cpp"),"-lgmp","-o",str(root/"k.so")],check=True)
lib=ctypes.CDLL(str(root/"k.so"))
vp=ctypes.c_void_p
lib.conv.argtypes=[ctypes.c_int,vp,ctypes.c_int,vp,vp]
lib.kernel.argtypes=[ctypes.c_int,ctypes.c_char_p,vp]
lib.clmul.argtypes=[ctypes.c_int,ctypes.c_char_p,ctypes.c_int,ctypes.c_char_p,vp]
def d2(a):return a.bit_length()-1
def quo(a,b,quot=False):
 db=d2(b);q=0
 while (k:=d2(a)-db)>=0:
  a^=b<<k
  if quot:q|=1<<k
 if quot:
  assert not a
  return q
 return a
def gc(a,b):
 while b:a,b=b,quo(a,b)
 return a
def inv(a,b):
 a=quo(a,b);u,v=1,0
 while a!=1:
  k=d2(a)-d2(b)
  if k<0:a,b=b,a;u,v=v,u;k=-k
  a^=b<<k;u^=v<<k
 return u
def times(a,b):
 if not a or not b:return 0
 n=(d2(a)//64)+1;m=(d2(b)//64)+1
 c=ctypes.create_string_buffer(8*(n+m))
 lib.clmul(n,a.to_bytes(8*n,"little"),m,b.to_bytes(8*m,"little"),c)
 return int.from_bytes(c.raw,"little")
def bits(a):
 return int.from_bytes(np.packbits(np.asarray(a&1,dtype=np.uint8),bitorder="little").tobytes(),"little")
def arr(a,n=None):
 if n is None:n=a.bit_length()
 assert a.bit_length()<=n
 return np.unpackbits(np.frombuffer(a.to_bytes((n+7)//8,"little"),dtype=np.uint8),bitorder="little")[:n].astype(np.uint32)
def primaries(f):
 n=d2(f);w=(n+63)//64
 z=np.empty((n,w),dtype=np.uint64)
 k=lib.kernel(n,((1<<n)^f).to_bytes(8*w,"little"),z.ctypes.data)
 groups=[f]
 for row in z[:k]:
  b=int.from_bytes(row.tobytes(),"little");out=[]
  for g in groups:
   a=gc(g,b)
   if a not in (1,g):out.extend([a,quo(g,a,True)])
   else:out.append(g)
  groups=out
  if len(groups)==k:break
 assert len(groups)==k
 return groups
def irreducible_rad(g):
 while True:
  der=(g&int("10"*((g.bit_length()+1)//2),2))>>1
  if der:return quo(g,gc(g,der),True)
  g=bits(arr(g)[::2])
def conv(a,b):
 if min(len(a),len(b))<20:return np.convolve(a,b)
 c=np.empty(len(a)+len(b)-1,dtype=np.uint32)
 lib.conv(len(a),a.ctypes.data,len(b),b.ctypes.data,c.ctypes.data)
 return c
def hensel(P,groups,K):
 if len(groups)==1:return [(P,groups[0])]
 G=[[],[]];ab=[1,1]
 for g in sorted(groups,key=d2,reverse=True):
  j=int(d2(ab[0])>d2(ab[1]));ab[j]=times(ab[j],g);G[j].append(g)
 a,b=ab;I=inv(b,a);A,B=arr(a),arr(b)
 for k in range(1,K):
  e=bits((P-conv(A,B))>>k)
  if not e:continue
  t=quo(times(quo(e,a),I),a);v=quo(e^times(b,t),a,True)
  A+=arr(t,len(A))<<k;B+=arr(v,len(B))<<k
 assert not np.any((P-conv(A,B))&((1<<K)-1))
 return hensel(A,G[0],K)+hensel(B,G[1],K)
def trace(h):
 d=len(h)//2;a=np.zeros(d+1,dtype=np.uint32);b=a.copy();T=a.copy()
 a[0]=2;b[1]=1;T[0]=h[d]&0xffffffff
 for k in range(1,d+1):
  c=h[d+k]
  if c:T[:k+1]+=np.uint32(c&0xffffffff)*b[:k+1]
  if k<d:
   a[1:k+2]=b[:k+1]-a[1:k+2];a[0]=(-int(a[0]))&0xffffffff
   a,b=b,a
 return T
def traceval(h,k,den=1):
 d=len(h)//2;a,b,scale=0,0,1
 for j in range(d,0,-1):
  a,b=h[d+j]*scale+k*a-den*den*b,a
  scale*=den
 return h[d]*scale+k*a-2*den*den*b
def inner(h):
 for b in (1,8,32,128):
  last=None
  for k in range(-2*b,2*b+1):
   v=traceval(h,k,b)
   if v==0 and abs(k)<2*b:return(k,k,b)
   if v:
    if last and (v>0)!=last[1]:return(last[0],k,b)
    last=(k,v>0)
def evalmod(A,k,M):
 if k==0:return int(A[0])%M
 if k==2 or k==-2:
  A=A[:M.bit_length()]
 z=0
 for v in A[::-1]:z=(k*z+int(v))%M
 return z
def local_irred(A,g):
 f=irreducible_rad(g)
 if f==g:return True
 a=(A&3).copy();b=arr(f);d=len(b)-1
 for j in reversed(range(len(A)-d)):
  c=int(a[j+d])%4
  if c:a[j:j+d+1]-=c*b
 return bool(np.any(a[:d]&3))
def tracecert(h):
 T=trace(h);groups=primaries(bits(T));n=len(groups)
 if n==1 and local_irred(T,groups[0]):return True,(1,0)
 points=(2,-2,0,1,-1)
 vals=[abs(traceval(h,k)) for k in points]
 if 0 in vals:return False,("zero",vals)
 for K in (8,16):
  M=1<<K
  lifted=hensel(T,groups,K)
  if not all(local_irred(A,g) for A,g in lifted):
   return False,("ramified",[(d2(g),d2(irreducible_rad(g))) for A,g in lifted if not local_irred(A,g)])
  if n>22:return False,("many",n)
  target=[{int(sign*d)%M for d in sp.divisors(v) for sign in (-1,1)} for v in vals]
  # Test one factor of each complementary pair, omitting the last primary.
  deg=[0];cols=[[1] for k in points]
  for A,g in lifted[:-1]:
   deg+= [d+d2(g) for d in deg]
   for L,k in zip(cols,points):
    v=evalmod(A,k,M);L.extend([(x*v)%M for x in L])
  cand=[deg[j] for j in range(1,len(deg)) if all(C[j] in S for C,S in zip(cols,target))]
  if not cand:return True,(n,K)
 return False,("signatures",n,sorted(set(cand))[:12])
@cache
def ds(n):return tuple(map(int,sp.divisors(n)))
@cache
def mu(n):return int(sp.mobius(n))
def cyclo(n,D=None):
 if n==1:return [-1,1]
 full=int(sp.totient(n));D=full if D is None else min(D,full)
 a=[1]+[0]*D
 for d in ds(n):
  m=mu(n//d)
  if m==1:
   for j in range(D,d-1,-1):a[j]-=a[j-d]
  if m==-1:
   for j in range(d,D+1):a[j]+=a[j-d]
 return a
def divide(a,b):
 if len(a)<len(b):return None
 q=[0]*(len(a)-len(b)+1);v=a[:];bs=[(i,c) for i,c in enumerate(b) if c]
 for k in reversed(range(len(q))):
  q[k]=t=v[k+len(b)-1]
  if t:
   for j,c in bs:v[j+k]-=t*c
 return None if any(v) else q
@cache
def at2(n):return ((1<<n)-1)//math.prod(at2(d) for d in ds(n) if d<n)
def strip(h):
 D=len(h)-1;v=0;removed=[]
 for c in h[::-1]:v=2*v+c
 assert v
 for n in range(1,6*D+1):
  if ph[n]>=len(h) or v%at2(n):continue
  f=cyclo(n)
  while (q:=divide(h,f)) is not None:h=q;v//=at2(n);removed.append(n)
 return h,removed
def noncyc(h):
 D=len(h)-1
 for n in poss[D]:
  if cyclo(n,min(D,32))==h[:33] and cyclo(n)==h:return False
 return True
def lifts(h,P):
 sums=[0];pending=set(P);w={}
 for n in range(1,max(P)*30+1):
  v=-(n*h[n] if n<len(h) else 0)-sum(h[j]*sums[n-j] for j in range(1,min(n,len(h))))
  sums.append(v)
  if any(n%p==0 for p in pending):
   e,rem=divmod(sum(mu(d)*sums[n//d] for d in ds(n)),n);assert not rem
   for p in tuple(pending):
    if n%p==0 and n//p<len(h) and e%p:
     w[p]=(n//p,(-p*e)%(p*p));pending.remove(p)
  if not pending:break
 return w,sorted(pending)
fac=[[] for _ in range(30001)]
for p in sp.primerange(2,30001):
 for j in range(p,30001,p):fac[j].append(p)
cases=[u for u in range(3,30001,2) if len(fac[u])>=4 and math.prod(fac[u])==u]
Dmax=max(math.prod(p-1 for p in fac[u])//2 for u in cases)
# n <= 2*Dmax^2 and the primorial bound give n/phi(n)<6 here.
a=b=1
for p in sp.primerange(2,100):
 if a*p>2*Dmax**2:break
 a*=p;b*=p-1
assert a<6*b
ph=list(range(6*Dmax+1))
for p in range(2,len(ph)):
 if ph[p]==p:
  for j in range(p,len(ph),p):ph[j]-=ph[j]//p
poss=[[] for j in range(Dmax+1)]
for n in range(1,len(ph)):
 if ph[n]<=Dmax:poss[ph[n]].append(n)
def run(i):
 u=cases[i];h=cyclo(u)[::2];rem=[]
 ok,cert=tracecert(h)
 if not ok:
  h,rem=strip(h)
  if not rem:return "base unresolved",cert,rem,{},None
  if len(h)==1:return "constant",None,rem,{},None
  ok,cert=tracecert(h)
  if not ok:return "base unresolved",cert,rem,{},None
 assert len(h)%2 and h==h[::-1]
 w=inner(h)
 if w is None:return "quadratic unresolved",cert,rem,{},None
 if not noncyc(h):return "constant",cert,rem,{},w
 lift,pending=lifts(h,[2]+fac[u])
 return "ok" if not pending else "lift unresolved",cert,rem,lift,w
if __name__=="__main__":
 print("kernel cross-check:",run(0),flush=True)
 begin=int(sys.argv[1]);stats=Counter();fails=[];removed=[];maxj=0;cnt=0
 for i in range(begin,len(cases)):
  status,cert,rem,w,I=run(i);stats[status]+=1
  if status not in ("ok","constant"):fails.append((i,cases[i],status,cert))
  if rem:removed.append((cases[i],rem))
  if w:cnt+=len(w);maxj=max(maxj,max(v[0] for v in w.values()))
  if i==begin or rem or (i-begin+1)%10==0 or status not in ("ok","constant"):
   print(i,cases[i],status,cert,"removed",rem,"elapsed",round(time.monotonic()-start,1),flush=True)
  if time.monotonic()-start>242:break
 print("BATCH",begin,i,"statuses",dict(stats),"lifts excluded",cnt,"max index",maxj,
       "removed",removed,"unresolved",fails,flush=True)
'''
print("REUSABLE_KERNEL", base64.b85encode(zlib.compress(program.encode(),9)).decode(), flush=True)
with tempfile.TemporaryDirectory() as td:
    path=Path(td)/"scan.py"
    path.write_text(program)
    subprocess.run([sys.executable,str(path),"179"],check=True)
```
