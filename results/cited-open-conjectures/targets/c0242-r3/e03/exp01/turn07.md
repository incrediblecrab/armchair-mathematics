```python
from pathlib import Path
src = r'''
from math import isqrt, log2
from time import monotonic
from tempfile import TemporaryDirectory
from pathlib import Path
from subprocess import run
import ctypes as ct
import numpy as np
import sympy as sp

class Limit(Exception): pass

def table(V,p):
    x=y=np.zeros(1,np.int32)
    for a,b in V:
        x=np.concatenate((x,(x+a)%p,(x-a)%p))
        y=np.concatenate((y,(y+b)%p,(y-b)%p))
    return x,y

def mitm(V,O):
    m=len(O[0]); p,a=V[-2]; _,b=V[-1]
    g=m//2; w=list(zip(a,b))
    x,y=table(w[:g],p); keys=x*p+y
    order=np.argsort(keys); keys=keys[order]
    x,y=table(w[g:],p)
    ans=[]
    for o in O:
        t=sum(v*c for v,c in zip(o,a))%p
        u=sum(v*c for v,c in zip(o,b))%p
        want=((t-x)%p)*p+(u-y)%p
        lo=keys.searchsorted(want); ct0=keys.searchsorted(want,'right')-lo
        ix=np.flatnonzero(ct0); c=ct0[ix]; N=int(c.sum())
        if N>900000: raise Limit("raw matching cap")
        rr=np.repeat(ix,c)
        ll=order[np.repeat(lo[ix],c)+np.arange(N)-np.repeat(c.cumsum()-c,c)]
        X=np.empty((N,m),np.int8)
        for start,end,codes in [(0,g,ll),(g,m,rr)]:
            for i in range(start,end):
                X[:,i]=np.array([0,1,-1],np.int8)[codes%3];codes//=3
        for p0,v in V[:-2]:
            target=sum(c*y for c,y in zip(o,v))%p0
            X=X[(X@np.array(v,np.int32))%p0==target]
        assert len(X) and (X==o).all(1).any()
        ans.append((len(X),(X!=o).any(0)))
    return ans

cpp=r"""
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <vector>
using I=int64_t;
struct S {
 int m; I Q,E,lim,nodes=0,hits=0;
 const I *B,*o,*U,*Z,*e,*w,*cut;
 I* diff; std::vector<I> z,t,x;
 bool go(int i,I R){
  if(++nodes>lim) return false;
  if(i<0){
   std::copy(o,o+m,x.begin());
   for(int j=0;j<m;j++) if(z[j]) for(int k=0;k<m;k++) x[k]+=z[j]*B[j*m+k];
   for(I a:x) if(a < -1 || a>1) return true;
   hits++;
   for(int k=0;k<m;k++) diff[k]|=(x[k]!=o[k]);
   return true;
  }
  I a=-t[i],v0=a/Q-(a%Q<0);
  for(int s:{-1,1}){
   I v=s<0?std::min(v0,Z[i]):std::max(v0+1,-Z[i]);
   for(;v>=-Z[i]&&v<=Z[i];v+=s){
    I b=std::max<I>(0,std::llabs(t[i]+Q*v)-e[i]);
    if(b>cut[i]) break;
    I cost=b*b*w[i]/(Q*Q);
    if(cost>R) break;
    z[i]=v;
    if(v) for(int j=0;j<i;j++) t[j]+=v*U[i*m+j];
    if(!go(i-1,R-cost)) return false;
    if(v) for(int j=0;j<i;j++) t[j]-=v*U[i*m+j];
   }
  }
  return true;
 }
};
extern "C" int en(int m,I Q,I E,I lim,const I* B,const I* o,const I* U,
 const I* Z,const I* eps,const I* w,const I* cut,const I* t,I* diff,I* stats){
 S s{m,Q,E,lim,0,0,B,o,U,Z,eps,w,cut,diff,std::vector<I>(m),
     std::vector<I>(t,t+m),std::vector<I>(m)};
 bool ok=s.go(m-1,m*E); stats[0]=s.nodes;stats[1]=s.hits;return ok;
}
"""
td=TemporaryDirectory(); path=Path(td.name)
(path/"kernel.cpp").write_text(cpp)
run(["c++","-O3","-shared","-fPIC","-std=c++17",str(path/"kernel.cpp"),"-o",str(path/"k.so")],check=True)
lib=ct.CDLL(str(path/"k.so")).en
ptr=np.ctypeslib.ndpointer(np.int64,flags="C_CONTIGUOUS")
lib.argtypes=[ct.c_int]+[ct.c_int64]*3+[ptr]*10
lib.restype=ct.c_int

def lattice(V,O,limit):
    m=len(O[0]); B=[[int(i==j) for j in range(m)] for i in range(m)]; det=1
    for p,w in V:
        a=[sum(x*y for x,y in zip(row,w))%p for row in B]
        active=[i for i in range(m) if a[i]]
        if not active: continue
        i=min(active,key=lambda i:sum(x*x for x in B[i]))
        t=pow(a[i],-1,p)
        for j in active:
            if j!=i:
                c=(a[j]*t+p//2)%p-p//2
                B[j]=[x-c*y for x,y in zip(B[j],B[i])]
        B[i]=[p*x for x in B[i]];det*=p
    A=sp.Matrix(B).lll(delta=sp.Rational(99,100))
    assert abs(int(A.det(method="domain-ge")))==det
    B=[[int(x) for x in row] for row in A.tolist()]
    assert all(not sum(x*y for x,y in zip(row,v))%p for row in B for p,v in V)
    inv,den=A.to_DM().inv_den()
    inv=[[int(x) for x in row] for row in inv.to_Matrix().tolist()]
    Z=[2*sum(abs(r[i]) for r in inv)//abs(int(den)) for i in range(m)]
    A=B+O; N=len(A); G=[[sum(x*y for x,y in zip(u,v)) for v in A] for u in A]
    d=[1]; U=[[0]*m for row in A]
    for k in range(m):
        pv=G[k][k]; assert pv>0
        for i in range(k+1,N): U[i][k]=G[i][k]
        for i in range(k+1,N):
            for j in range(k+1,i+1):
                G[i][j]=(G[i][j]*pv-G[i][k]*G[j][k])//d[-1]
        d.append(pv)
    Q,E=1<<18,1<<15
    U=[[(2*Q*t+d[j+1])//(2*d[j+1]) for j,t in enumerate(row)] for row in U]
    w=[E*d[i+1]//d[i] for i in range(m)]
    if not min(w): raise Limit("Gram precision")
    eps=[(2+sum(Z[i+1:]))//2 for i in range(m)]
    cut=[isqrt(((m*E+1)*Q*Q-1)//v) for v in w]
    assert all(c*c*v<2**63 for c,v in zip(cut,w))
    assert all(max(abs(u[i]) for u in U[m:])+Q*Z[i]+
               sum(Z[j]*abs(U[j][i]) for j in range(i+1,m))<2**62 for i in range(m))
    assert all(1+sum(Z[j]*abs(B[j][i]) for j in range(m))<2**62 for i in range(m))
    def arr(x):return np.ascontiguousarray(x,dtype=np.int64)
    B,U0,Z,eps,w,cut=map(arr,(B,U[:m],Z,eps,w,cut))
    results=[]
    for i,o in enumerate(O):
        diff=np.zeros(m,np.int64); stats=np.zeros(2,np.int64)
        if not lib(m,Q,E,limit,B,arr(o),U0,Z,eps,w,cut,arr(U[m+i]),diff,stats):
            raise Limit("enumeration cap")
        assert stats[1]>=1
        results.append((int(stats[1]),diff!=0))
    return results

def weights(n,ps,I,sym=False):
    j=n%2 if sym else 1-n%2
    V=[]
    for p in ps:
        r,h=divmod(n,p)
        # Compute only the distance to the nearer end of each Lucas block.
        ts=[min(k%p,h-k%p) for k in I if k%p<=h]
        b=[1]
        for u in range(max(ts,default=0)):
            b.append(-b[-1]*(h-u)*pow(u+1,-1,p)%p)
        w=[]
        for k in I:
            i,u=divmod(k,p)
            if u>h: w.append(0);continue
            t=min(u,h-u)
            v=b[t]*(1-2*((u-t)%2))
            if i==1:v*=-r
            if sym and 2*k<n:v*=2
            w.append(v*pow(2*k-n,j,p)%p)
        V.extend([(p,w),(p,[a*pow(2*k-n,2,p)%p for a,k in zip(w,I)])])
    return V

def solve(n,H,C,stop,verbose=False):
    # Prefix-only batches now use the center equality established by the previous joins
    # as a stopping target. Ignore it *inside* the last batch: this is a relaxation.
    start=H; events=large=0; maxm=0
    primes=list(reversed(list(map(int,sp.primerange(n//2+1,n+1)))))
    while H<C and monotonic()<stop:
        ps=[p for p in primes if 0<n-p-H<=52]
        options=[]
        for i,p in enumerate(ps):
            m=n-p-H; count=i+1
            if m<=24:
                if count==1 and m>=20: continue
                cost=3**((m+1)//2)/450000 + .0007
            else:
                surplus=sum(2*log2(v) for v in ps[:count])-1.64*m
                if surplus < -3: continue
                cost=(m/32)**4 * 2**(max(0,2.1*m-sum(2*log2(v) for v in ps[:count]))/5)
            options.append((cost/m,m,ps[:count]))
        advanced=False; reasons=[]
        for _,m,batch in sorted(options):
            if monotonic()>stop: break
            I=list(range(H+1,H+m+1))
            V=weights(n,batch,I)
            O=[[0]*m]
            if n not in (8194,8246): O.append([1]*m)
            if n%2==0: O.append([1-2*(k%2) for k in I])
            try:
                ans=mitm(V,O) if m<=24 else lattice(V,O,15000000)
            except Limit as e:
                reasons.append((m,str(e)));continue
            diff=np.flatnonzero(np.logical_or.reduce([d for _,d in ans]))
            k=int(diff[0]) if len(diff) else m
            if not k:
                reasons.append((m,"nonunique first coordinate"));continue
            H+=k;events+=1; maxm=max(maxm,m)
            if m>24: large+=1
            if verbose and (m>24 or events%40==0):
                print(" progress",n,H,"batch",batch,"trits",m,"forced",k,flush=True)
            advanced=True;break
        if not advanced:
            print(" obstruction",n,"n-H",n-H,"prime distances",[n-H-p for p in ps],
                  "tried",reasons,flush=True)
            break
    print("prefix result",n,"from",start,"through",H,"center starts",C,
          "D forced globally zero",H>=C,"iterations",events,"lattice batches",large,"max trits",maxm,flush=True)
    return H
'''
f=Path("vzg_center_experiment_7.py")
if not f.exists():
    with f.open("x") as stream: stream.write(src)
else:
    assert f.read_text()==src
import vzg_center_experiment_7 as exp
from time import monotonic
end=monotonic()+253
for n in (8226,8227,8228,8194,8229,8196,8206,8207,8246):
    if monotonic()>end: break
    exp.solve(n,n-7753,3907,min(end,monotonic()+58),verbose=(n==8226))
```
