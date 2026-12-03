```python
from math import comb, isqrt, log
from time import monotonic
from tempfile import TemporaryDirectory
from pathlib import Path
import subprocess, ctypes
import numpy as np

# Use several consecutive prime cuts together. A ternary block of width w
# is a lattice vector of squared norm <= w. LLL only chooses coordinates;
# all exclusions below use integer arithmetic.
n, h = 8195, 4097
cuts = [r for r in range(5,h+1)
        if all((n-r)%i for i in range(2,isqrt(n-r)+1))]
tmp = TemporaryDirectory()
src = Path(tmp.name)/"reduce.cpp"
lib = Path(tmp.name)/"reduce.so"
src.write_text(r'''
#include <vector>
#include <cmath>
#include <algorithm>
extern "C" int reduce(long long *a,int n) {
  std::vector<long double> m(n*n), b(n);
  auto M=[&](int i,int j)->long double&{return m[i*n+j];};
  auto A=[&](int i,int j)->long long&{return a[i*n+j];};
  for(int i=0;i<n;++i){
    long long t=A(i,n-1-i);
    b[i]=(long double)t*t;
    for(int j=0;j<i;++j) M(i,j)=(long double)A(i,n-1-j)/A(j,n-1-j);
  }
  int k=1, steps=0;
  while(k<n && ++steps<500000){
    for(int j=k-1;j>=0;--j){
      if(!std::isfinite(M(k,j)) || fabsl(M(k,j))>1.e12L) return -1;
      long long t=llroundl(M(k,j));
      if(!t)continue;
      for(int l=0;l<n;++l){
        __int128 x=(__int128)A(k,l)-(__int128)t*A(j,l);
        if(x>1000000000000LL || x< -1000000000000LL)return -2;
        A(k,l)=(long long)x;
      }
      for(int l=0;l<j;++l)M(k,l)-=t*M(j,l);
      M(k,j)-=t;
    }
    long double u=M(k,k-1), f=b[k]+u*u*b[k-1];
    if(f>=.99L*b[k-1]) {++k;continue;}
    long double v=b[k-1]/f;
    M(k,k-1)=u*v;
    b[k]*=v;b[k-1]=f;
    for(int j=0;j<k-1;++j)std::swap(M(k,j),M(k-1,j));
    for(int i=k+1;i<n;++i){
      long double t=M(i,k);
      M(i,k)=M(i,k-1)-u*t;
      M(i,k-1)=t+M(k,k-1)*M(i,k);
    }
    for(int l=0;l<n;++l)std::swap(A(k,l),A(k-1,l));
    k=std::max(1,k-1);
  }
  return k==n?steps:-3;
}
''')
subprocess.run(["g++","-O3","-shared","-fPIC",str(src),"-o",str(lib)],check=True)
red = ctypes.CDLL(str(lib)).reduce
red.argtypes = [ctypes.c_void_p,ctypes.c_int]
red.restype = ctypes.c_int

def test(a, ends, cap):
    w = ends[-1]+1-a
    H = np.eye(w,dtype=np.int64)
    tests, det = [],1
    for r in ends:
        p = n-r
        v = 1
        cs = []
        for j in range(r-a+1):
            k = r-j
            cs.append((v,v*(k*(n-k)%p)%p))
            v = -v*(r-j)*pow(j+1,-1,p)%p
        # r is even, so the last signed coefficient really is +1.
        assert r%2==0
        C = np.array(cs[::-1],dtype=np.int64)
        t = r-a-1
        assert t>=0 and C[-1].tolist()==[1,0] and C[-2,1]%p
        sums = H[:t,:t] @ C[:t] % p
        H[:t,t] = -sums[:,1]*pow(int(C[-2,1]),-1,p)%p
        H[:t,t+1] = (-sums[:,0]-H[:t,t]*C[-2,0])%p
        H[t,t]=H[t+1,t+1]=p
        tests.append((p,C))
        det *= p*p
    Q = H[::-1].copy()
    steps = red(Q.ctypes.data,w)
    if steps<0:
        return "reduction limit",0
    # Certify membership even if the reduction lost numerical precision.
    for p,C in tests:
        assert not np.any(((Q[:,:len(C)]%p) @ C)%p)
    assert w*int(np.max(np.abs(Q)))**2 < (1<<62)
    G = (Q @ Q.T).tolist()
    rows = Q.tolist()
    D = [1]
    # Fraction-free Gram-Schmidt: mu[i,j]=G[i][j]/D[j+1].
    for j in range(w):
        piv = G[j][j]
        assert piv>0
        for i in range(j+1,w):
            Gi, g = G[i], G[i][j]
            for k in range(j+1,i+1):
                Gi[k] = (piv*Gi[k]-g*G[k][j])//D[j]
        D.append(piv)
    assert D[-1]==det**2
    z = [0]*w
    nodes = leaves = 0
    def search(j,R,nonzero):
        nonlocal nodes,leaves
        nodes+=1
        if nodes>cap:
            raise TimeoutError
        if j<0:
            leaves+=1
            if nonzero:
                x = [sum(t*row[k] for t,row in zip(z,rows) if t) for k in range(w)]
                if max(map(abs,x))<=1:
                    assert any(x)
                    return True
            return False
        d,e = D[j],D[j+1]
        C = sum(z[i]*G[i][j] for i in range(j+1,w) if z[i]) if nonzero else 0
        s = isqrt(R*d)
        lo,hi = -((s+C)//e),(s-C)//e
        if not nonzero:
            lo=max(0,lo)
        for t in range(lo,hi+1):
            z[j]=t
            if search(j-1,(R*d-(t*e+C)**2)//e,nonzero or t!=0):
                return True
        return False
    try:
        hit = search(w-1,w*D[-1],False)
    except TimeoutError:
        return "node cap",nodes
    return ("nonzero modular word" if hit else "only zero"),nodes

a = 203  # Previous run certified d[0:203] = 0, both orientations.
start = monotonic()
done, rejected = [], []
while a<=h and monotonic()-start<225:
    # A short final block can instead be checked against the exact two rows.
    if h+1-a<=16:
        from itertools import product
        coeff = [((-1)**k*comb(n,k),k*(n-k)) for k in range(a,h+1)]
        def half(cs):
            for ds in product((0,1,-1),repeat=len(cs)):
                yield (sum(d*b for d,(b,c) in zip(ds,cs)),
                       sum(d*b*c for d,(b,c) in zip(ds,cs))),ds
        cut=len(coeff)//2
        left={}
        for xy,ds in half(coeff[:cut]):
            left.setdefault(xy,[]).append(ds)
        hits=[dd+ds for (x,y),ds in half(coeff[cut:])
              for dd in left.get((-x,-y),[])]
        print("EXACT TAIL",a,"through",h,"relations:",hits,flush=True)
        a=h+1
        break
    rs = [r for r in cuts if a+1<=r<a+101]
    opts=[]
    for j,r in enumerate(rs):
        w=r+1-a
        # Heuristic ranks attempts, never excludes a candidate.
        vol = 1.419*w-2*sum(log(n-t) for t in rs[:j+1])
        opts.append((max(0,vol+9)+0.23*w,j))
    for _,j in sorted(opts):
        if monotonic()-start>=225:
            break
        r=rs[j]
        verdict,nodes=test(a,rs[:j+1],65000)
        if verdict=="only zero":
            done.append((a,r,j+1,nodes))
            if len(done)<=4 or (a//250!=r//250) or r-a>=48:
                print("forced zero block (start,last,primes,nodes):",done[-1],flush=True)
            a=r+1
            break
        rejected.append((a,r,verdict,nodes))
    else:
        break
print("first undecided index:",a,"completed blocks:",len(done),
      "exact enumeration nodes on accepted blocks:",sum(t[3] for t in done),
      "largest accepted width:",max((r-a0+1 for a0,r,m,s in done),default=0))
print("failed attempts:",len(rejected),"first:",rejected[:8],"last:",rejected[-5:])
print("last accepted:",done[-8:])
tmp.cleanup()
```
