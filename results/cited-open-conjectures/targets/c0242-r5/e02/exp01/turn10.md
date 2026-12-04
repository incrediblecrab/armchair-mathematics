```python
from math import comb, gcd, isqrt, log2
from itertools import product
from time import monotonic
from tempfile import TemporaryDirectory
from pathlib import Path
import ctypes as ct
import shutil
import subprocess
import numpy as np
from sympy import primerange

# Accelerate the same ternary coset test. Gram-Schmidt data are computed
# exactly; the native search uses outward integer bounds on those data.
src = r"""
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <vector>
using I=int64_t;
using V=std::vector<I>;
const I Q=65536, S=1024, K=1024, CAP=20000;
static I root(I x) {
  I r=std::sqrt((double)x);
  while ((r+1)*(r+1)<=x) ++r;
  while (r*r>x) --r;
  return r;
}
static I fl(I x) { return x>=0?x/Q:-((-x+Q-1)/Q); }
struct Search {
  int m; const I *B,*c,*mu,*star,*nf,*l1; I limit,nodes=0;
  V z,hs,ps;
  int walk(int k,I budget,I asum,I error) {
    if (++nodes>limit) return -1;
    if (k<0) {
      for (int j=0;j<m;++j) {
        __int128 v=c[j];
        for(int i=0;i<m;++i) v-=(__int128)z[i]*B[i*m+j];
        if(v < -1 || v > 1) return 0;
      }
      return 1;
    }
    I *h=&hs[(k+1)*m], *p=&ps[(k+1)*m];
    I E=1+asum, R=root(budget*Q*Q/nf[k])+E;
    I low=-fl(R-h[k]), high=fl(h[k]+R), near=fl(h[k]+Q/2);
    for(I off=0;off<=std::max(high-near,near-low);++off) {
      for(int sign=1;sign>=(off?-1:1);sign-=2) {
        I t=near+off*sign;
        if(t<low || t>high) continue;
        if(asum+std::abs(t)>CAP) return -1;
        I a=h[k]-Q*t, L=std::max<I>(0,std::abs(a)-E);
        I left=budget-L*L*nf[k]/(Q*Q);
        if(left<0) continue;
        I err=error+m*std::abs(a)+E*(m+l1[k]);
        I *pp=&ps[k*m], sum=0;
        for(int j=0;j<m;++j) {
          pp[j]=p[j]+a*star[k*m+j];
          sum+=std::abs(pp[j]);
        }
        // For the true orthogonal projection P of any box solution:
        // ||P||^2 = <P,x> <= ||P||_1. The left side below is rounded
        // down and the right side up, in units of 1/(Q*S).
        if ((m*K-left)*(Q*S/K)>sum+err) continue;
        I *hh=&hs[k*m];
        for(int j=0;j<k;++j) hh[j]=h[j]-t*mu[k*m+j];
        z[k]=t;
        int result=walk(k-1,left,asum+std::abs(t),err);
        if(result) return result;
      }
    }
    return 0;
  }
};
extern "C" int run(int m,const I* B,const I* c,const I* mu,const I* beta,
                    const I* star,const I* nf,const I* l1,I limit,I* nodes) {
  Search s{m,B,c,mu,star,nf,l1,limit,0,V(m),V((m+1)*m),V((m+1)*m)};
  std::copy(beta,beta+m,s.hs.begin()+m*m);
  int ret=s.walk(m-1,m*K,0,0);
  *nodes=s.nodes;
  return ret;
}
"""
Q,S,K,CAP = 65536,1024,1024,20000
cc = shutil.which("c++") or shutil.which("g++")
if cc is None:
    print("NO_COMPILER: no new exclusions")
    raise SystemExit
tmp = TemporaryDirectory()
path = Path(tmp.name)
(path/"enum.cc").write_text(src)
subprocess.run([cc,"-std=c++17","-O3","-shared","-fPIC",str(path/"enum.cc"),
                "-o",str(path/"enum.so")],check=True)
run = ct.CDLL(str(path/"enum.so")).run
ptr = ct.POINTER(ct.c_int64)
run.argtypes = [ct.c_int]+[ptr]*7+[ct.c_int64,ptr]
run.restype = ct.c_int

def kernel(n,a,b,ps):
    m=b-a
    T=np.eye(m,dtype=np.int64)
    index=1
    for p in ps:
        t=n-p
        if not a<=t<b:
            continue
        l=t-a
        v=np.array([(-1)**(j&1)*comb(t,j)%p for j in range(a,t+1)],dtype=np.int64)
        w=v*((n-2*np.arange(a,t+1,dtype=np.int64))**2%p)%p
        if l==0:
            return None
        D=int(v[-2]*w[-1]-v[-1]*w[-2])%p
        assert m*n**2 < 2**62 and n**3 < 2**62
        if D:
            if l==1:
                return None
            assert np.array_equal(T[l-1:l+1],np.eye(m,dtype=np.int64)[l-1:l+1])
            A=T[:l-1,:l+1]
            u=-(A@v)%p
            h=-(A@w)%p
            x=((u*w[-1]-h*v[-1])%p)*pow(D,-1,p)%p
            y=((h*v[-2]-u*w[-2])%p)*pow(D,-1,p)%p
            T[:l-1,l-1]=np.where(2*x>p,x-p,x)
            T[:l-1,l]=np.where(2*y>p,y-p,y)
            T[l-1,l-1]=T[l,l]=p
            index*=p*p
        else:
            assert np.all((w*v[-1]-v*w[-1])%p==0)
            assert np.array_equal(T[l],np.eye(m,dtype=np.int64)[l])
            x=(-(T[:l,:l+1]@v)%p)*pow(int(v[-1]),-1,p)%p
            T[:l,l]=np.where(2*x>p,x-p,x)
            T[l,l]=p
            index*=p
    return T,index

def lll(T):
    A=T[::-1,::-1].copy().astype(object)
    m=len(A)
    diag=np.array(A.diagonal(),dtype=float)
    mu=np.array(A,dtype=float)/diag
    d=diag**2
    k=1
    while k<m:
        for j in range(k-1,-1,-1):
            z=round(float(mu[k,j]))
            if z:
                A[k]-=z*A[j]
                mu[k,:j]-=z*mu[j,:j]
                mu[k,j]-=z
        u=mu[k,k-1]
        h=d[k]+u*u*d[k-1]
        if h>=0.985*d[k-1]:
            k+=1
        else:
            f=u*d[k-1]/h
            d[k],d[k-1]=d[k]*d[k-1]/h,h
            mu[[k,k-1],:k-1]=mu[[k-1,k],:k-1]
            right=mu[k+1:,k].copy()
            mu[k+1:,k]=mu[k+1:,k-1]-u*right
            mu[k+1:,k-1]=right+f*mu[k+1:,k]
            mu[k,k-1]=f
            A[[k,k-1]]=A[[k-1,k]]
            k=max(1,k-1)
    return [[int(v) for v in row] for row in A]

def dot(u,v):
    return sum(a*b for a,b in zip(u,v))

def exact_gs(B):
    m=len(B)
    G=[[dot(B[i],B[j]) for j in range(i+1)] for i in range(m)]
    U=[r[:] for r in B]
    d=[]
    prev=1
    for k in range(m):
        p=G[k][k]
        assert p>0
        d.append(p)
        for i in range(k+1,m):
            z=G[i][k]
            for j in range(k+1,i+1):
                G[i][j]=(p*G[i][j]-z*G[j][k])//prev
            U[i]=[(p*x-z*y)//prev for x,y in zip(U[i],U[k])]
        prev=p
    return U,d

def nearest(a,b):
    return (2*a+b)//(2*b)

def check(n,a,b,ps,first,cap):
    ker=kernel(n,a,b,ps)
    if ker is None:
        return 0,0
    T,index=ker
    B=lll(T[1:,1:])
    U,d=exact_gs(B)
    assert d[-1]==index**2
    m=len(B)
    mu=[[nearest(Q*dot(row,U[j]),d[j]) if j<i else 0 for j in range(m)]
        for i,row in enumerate(B)]
    prev=[1]+d[:-1]
    star=[[nearest(S*x,p) for x in u] for u,p in zip(U,prev)]
    nf=[K*h//p for h,p in zip(d,prev)]
    l1=[sum(map(abs,r)) for r in star]
    if min(nf)==0:
        return -1,0
    # Certify native intermediate ranges, including the projection bounds.
    E=1+CAP
    R=isqrt(m*K*Q*Q//min(nf))+E
    assert (1+isqrt(m*K*Q*Q))**2 < 2**62
    assert m*R*max(l1)+m*(m*R+E*(m+max(l1))) < 2**62
    assert CAP*max(1,max(abs(x) for r in mu for x in r))+2*Q < 2**62
    def arr(x):
        return np.ascontiguousarray(x,dtype=np.int64)
    base,M,stars,norms,ones=map(arr,(B,mu,star,nf,l1))
    seen=0
    for e in first:
        c=[1-e*int(v) for v in T[0,:0:-1]]
        for k in reversed(range(m)):
            z=nearest(dot(c,U[k]),d[k])
            if z:
                c=[x-z*v for x,v in zip(c,B[k])]
        beta=[nearest(Q*dot(c,u),p) for u,p in zip(U,d)]
        assert all(abs(v)<=Q//2+1 for v in beta)
        arrays=(base,arr(c),M,arr(beta),stars,norms,ones)
        count=ct.c_int64()
        if seen>=cap:
            return -1,seen
        status=run(m,*(x.ctypes.data_as(ptr) for x in arrays),cap-seen,ct.byref(count))
        seen+=count.value
        if status:
            return status,seen
    return 0,seen

tested=yes=no=0
for n in (24,36,52,68):
    ps=list(reversed(list(map(int,primerange(n//2+1,n+1)))))
    for a in range(0,n//2-8,2):
        b=a+7
        C=[((-1)**(j&1)*comb(n,j),n-2*j) for j in range(a,b)]
        for first in ((1,),(2,),(1,2)):
            truth=any(all(sum(e*c*z**k for e,(c,z) in zip(x,C))%p==0
                          for p in ps if a<=n-p<b for k in (0,2))
                      for x in product(first,*([(0,1,2)]*(b-a-1))))
            st,_=check(n,a,b,ps,first,200000)
            assert st==int(truth),(n,a,first,st,truth)
            tested+=1
            yes+=truth
            no+=not truth
print("exact_native_oracles",tested,"admitted",yes,"rejected",no,flush=True)

n=8194
ps=list(reversed(list(map(int,primerange(n//2+1,n+1)))))
runs=[(202,208),(802,805),(912,913),(1092,1094),(1248,1250),(1674,1681),
      (1774,1775),(1998,2001),(2214,2221),(2572,2582)]
pending={i for a,b in runs for i in range(a,b+1)}
assert len(pending)==52
onlytwo={805,2001,2221}  # r not in the surviving parent-root set
def options(a):
    s=0
    opts=[]
    for p in ps:
        t=n-p
        if t<a:
            continue
        if t-a>110:
            break
        s+=2*log2(p)
        l=t-a+1
        if l>=12:
            opts.append((s/l-0.017*l,l))
    return sorted(opts,reverse=True)

opts={a:options(a) for a in pending}
deadline=monotonic()+240
for option,cap in ((0,300000),(0,3000000),(1,1200000),(0,16000000)):
    excluded=[]
    cut=match=nodes=0
    for a in sorted(pending,key=lambda r:opts[r][option],reverse=True):
        if monotonic()>deadline-5:
            break
        length=opts[a][option][1]
        st,num=check(n,a,a+length,ps,(2,) if a in onlytwo else (1,2),cap)
        nodes+=num
        if st==0:
            pending.remove(a)
            excluded.append((a,length,num))
        elif st<0:
            cut+=1
        else:
            match+=1
    print("n",n,"window_rank",option+1,"node_cap",cap,
          "exhausted_(pair,length,nodes)",excluded,"cutoffs",cut,
          "local_matches_only",match,"exact_search_nodes",nodes,
          "remaining_pairs",len(pending),flush=True)
    if not pending or monotonic()>deadline-5:
        break
print("remaining_first_child_pairs",sorted(pending),flush=True)
tmp.cleanup()
```
