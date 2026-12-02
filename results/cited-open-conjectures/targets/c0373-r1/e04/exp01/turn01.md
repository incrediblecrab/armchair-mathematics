```python
import ctypes, itertools, math, os, pathlib, shutil, subprocess, sys, tempfile, time
import numpy as np
from sympy import prevprime

work = pathlib.Path(tempfile.mkdtemp(prefix="lis700_", dir=".")).resolve()
print("work directory:", work, flush=True)
src = r"""
#include <stdint.h>
#include <vector>
#include <algorithm>
using U = uint32_t;
using W = uint64_t;
using V = std::vector<U>;

// Coefficient of a convolution, given pointers to its two ends.
// p < 2^26 and length <= 701 guarantee no uint64 overflow.
static inline W dot(const U* a, const U* b, int len) {
    W s=0;
    for(int i=0;i<len;i++) s+=W(a[i])*b[-i];
    return s;
}
extern "C" void rows(int N, U p, U* out) {
    V fac(N+2,1),inv(N+2,1),ifac(N+2,1),g(N+1),prev(N+1),s(N+1),b(N+1);
    for(int i=2;i<=N+1;i++) {
        inv[i]=p-W(p/i)*inv[p%i]%p;
        fac[i]=W(fac[i-1])*i%p;
        ifac[i]=W(ifac[i-1])*inv[i]%p;
    }
    for(int j=0;j<=N;j++) g[j]=W(ifac[j])*ifac[j]%p;
    prev[0]=1;
    // s_1 = (I_1(2x)/x)/I_0(2x), with z=x^2.
    for(int j=0;j<N;j++)
        s[j]=(W(ifac[j])*ifac[j+1]%p+p-dot(g.data()+1,s.data()+(j?j-1:0),j)%p)%p;
    std::vector<V> Q(N+1);
    for(int k=1;k<=N;k++) {
        int d=N-k;
        Q[k].resize(d+1);
        for(int j=0;j<=d;j++)
            Q[k][j]=dot(s.data(),s.data()+j,j+1)%p;
        // b = s_k/(1-z^k s_k^2); z s_{k+1}=k b-s_{k-1}.
        for(int j=0;j<=d;j++)
            b[j]=(s[j]+(j<k?0:dot(Q[k].data(),b.data()+j-k,j-k+1)))%p;
        for(int j=0;j<d;j++)
            prev[j]=(W(k)*b[j+1]+p-prev[j+1])%p;
        prev.swap(s);
    }
    V t(N+1),D=ifac;
    // D_k is Gessel's determinant. Start with D_N=D_{N+1}=exp(z)
    // to precision N. t changes from 1-D_k/D_{k+1} to 1-D_{k-1}/D_k.
    for(int k=N;k>=1;k--) {
        for(int n=N;n>=k;n--) {
            int m=n-2*k;
            U cross=m<=0?0:dot(Q[k].data(),t.data()+n-k,m)%p;
            t[n]=(t[n]+Q[k][n-k]+p-cross)%p;
        }
        for(int n=N;n>=k;n--) {
            U diff=dot(t.data()+k,D.data()+n-k,n-k+1)%p;
            D[n]=(D[n]+p-diff)%p;
            out[n*(N+1)+k]=W(diff)*fac[n]%p*fac[n]%p;
        }
    }
}
"""
(work/"core.cpp").write_text(src)
cc = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
assert cc, "no C++ compiler"
subprocess.run([cc,"-std=c++11","-O3","-march=native","-shared","-fPIC",
                str(work/"core.cpp"),"-o",str(work/"core.so")], check=True)

helper = '''
import ctypes, math, pathlib
import numpy as np
from sympy import prevprime
root=pathlib.Path(__file__).resolve().parent
lib=ctypes.CDLL(str(root/"core.so"))
lib.rows.argtypes=[ctypes.c_int,ctypes.c_uint32,np.ctypeslib.ndpointer(np.uint32,flags="C_CONTIGUOUS")]
lib.rows.restype=None
def rows(N,p):
    a=np.zeros((N+1,N+1),np.uint32)
    lib.rows(N,p,a)
    facts=[1]
    for n in range(1,N+1): facts.append(facts[-1]*n%p)
    assert np.all(a.sum(axis=1,dtype=np.uint64)[1:]%p==facts[1:])
    assert np.all(a[1:,1]==1) and np.all(a.diagonal()[1:]==1)
    return a
def primes():
    M,p=1,2**26
    target=math.factorial(700)
    while M<=target:
        p=int(prevprime(p))
        yield p
        M*=p
def packed(a):
    return np.concatenate([a[n,1:n+1] for n in range(401,701)])
def residue(p):
    path=root/("p%d.npy"%p)
    if not path.exists():
        np.save(path,packed(rows(700,p)),allow_pickle=False)
'''
(work/"liscore.py").write_text(helper)
sys.path.insert(0,str(work))
import liscore as lc

def lis(a):
    import bisect
    tails=[]
    for v in a:
        j=bisect.bisect_left(tails,v)
        if j==len(tails): tails.append(v)
        else: tails[j]=v
    return len(tails)

ps=list(lc.primes())
small=lc.rows(12,ps[0])
for n in range(1,9):
    expected=[0]*(n+1)
    for a in itertools.permutations(range(n)): expected[lis(a)]+=1
    assert list(small[n,:n+1])==expected
assert list(small[10,1:11])==[1,16795,569794,1604098,1100902,296326,38281,2521,81,1]
print("direct permutation check passed; CRT primes needed:",len(ps),flush=True)
start=time.monotonic()
for i,p in enumerate(ps,1):
    lc.residue(p)
    if i==1: print("seconds per first full triangle:",round(time.monotonic()-start,3),flush=True)
    if time.monotonic()-start>75: break
print("complete prime triangles:",i,"of",len(ps),"elapsed:",round(time.monotonic()-start,2))
```
