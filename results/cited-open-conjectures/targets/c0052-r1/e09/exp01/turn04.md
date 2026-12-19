```python
import ctypes, os, subprocess, tempfile, time
from collections import Counter
from functools import lru_cache
from math import comb, gcd

# All proposed meshes are certified using exact signs. The native evaluator
# truncates fixed-point Horner with absolute error <= degree, and uses an
# exact homogeneous evaluation whenever that bound cannot decide the sign.
K = 60
D = 1 << K
native = r'''
#include <gmpxx.h>
#include <vector>
#include <sstream>
struct Poly {
    std::vector<mpz_class> a;
    mpz_class w,v;
    Poly(const char *s) {
        std::istringstream in(s);
        mpz_class z;
        while(in >> z) a.push_back(z << 64);
    }
    int sign(unsigned long m) {
        int d=(int)a.size()-1;
        if(!m) return mpz_sgn(a[0].get_mpz_t());
        w=a[d];
        if(m==(1UL<<60)) {
            for(int i=d-1;i>=0;--i) w=a[i]-w;
            return mpz_sgn(w.get_mpz_t());
        }
        for(int i=d-1;i>=0;--i) {
            mpz_mul_ui(v.get_mpz_t(),w.get_mpz_t(),m);
            mpz_tdiv_q_2exp(v.get_mpz_t(),v.get_mpz_t(),60);
            mpz_sub(w.get_mpz_t(),a[i].get_mpz_t(),v.get_mpz_t());
        }
        if(mpz_cmpabs_ui(w.get_mpz_t(),d)>0) return mpz_sgn(w.get_mpz_t());
        w=a[d];
        for(int i=d-1;i>=0;--i) {
            mpz_mul_ui(w.get_mpz_t(),w.get_mpz_t(),m);
            mpz_mul_2exp(v.get_mpz_t(),a[i].get_mpz_t(),60*(d-i));
            mpz_sub(w.get_mpz_t(),v.get_mpz_t(),w.get_mpz_t());
        }
        return mpz_sgn(w.get_mpz_t());
    }
};
extern "C" void* makepoly(const char*s){return new Poly(s);}
extern "C" int signpoly(void*p,unsigned long m){return ((Poly*)p)->sign(m);}
extern "C" void freepoly(void*p){delete (Poly*)p;}
'''
tmp = tempfile.TemporaryDirectory()
lib = None
try:
    path = os.path.join(tmp.name, "sign.so")
    cp = subprocess.run(["g++","-x","c++","-","-O3","-shared","-fPIC",
                         "-o",path,"-lgmpxx","-lgmp"],input=native,
                        text=True,capture_output=True,check=True)
    lib = ctypes.CDLL(path)
    lib.makepoly.argtypes = [ctypes.c_char_p]
    lib.makepoly.restype = ctypes.c_void_p
    lib.signpoly.argtypes = [ctypes.c_void_p,ctypes.c_ulong]
    lib.signpoly.restype = ctypes.c_int
    lib.freepoly.argtypes = [ctypes.c_void_p]
    lib.freepoly.restype = None
except (OSError,subprocess.CalledProcessError) as err:
    print("Using exact Python evaluator:",str(err),flush=True)

class Sign:
    def __init__(self,a):
        self.a=a
        if lib:
            self.ptr=lib.makepoly(" ".join(map(str,a)).encode())
        else:
            self.scaled=[c<<64 for c in a]
    def __call__(self,m):
        if lib: return lib.signpoly(self.ptr,m)
        a=self.scaled; v=a[-1]
        for c in reversed(a[:-1]): v=c+((-m*v)>>K)
        if abs(v)<=len(a):
            v=a[-1]
            for j,c in enumerate(reversed(a[:-1]),1): v=(c<<(K*j))-m*v
        return (v>0)-(v<0)
    def close(self):
        if lib: lib.freepoly(self.ptr)

def primitive(a):
    while a and not a[-1]: a.pop()
    if not a: return []
    g=gcd(*a)
    return [v//g for v in a] if g>1 else a

def negative_remainder(c,p):
    c=primitive(c[:]); p=primitive(p[:])
    while len(c)>=len(p):
        a,b=c[-1],p[-1]; g=gcd(a,b)
        u=abs(b)//g; v=a//g*(1 if b>0 else -1); k=len(c)-len(p)
        c=[x*u for x in c]
        for j,x in enumerate(p): c[k+j]-=v*x
        c=primitive(c)
    return [-x for x in c]

def lower(p,b):
    d=len(p)-1; out=[0]*(d+1)
    for j,v in enumerate(p):
        h,k=b+2*j,b+2*(d-j)
        if h>=2: out[j-1]+=h*(h-1)//2*v
        out[j]+=(h*k+h+k)*v
        if k>=2: out[j+1]+=k*(k-1)//2*v
    return out

def large_rows(r,k):
    A=[comb(r-1-j,j) for j in range((r-1)//2+1)]
    B=[r*comb(r-j,j)//(r-j) for j in range(r//2+1)]
    F={}
    for j,u in enumerate(A):
        for h in range(max(0,r-1-j-r//2),min(r//2,r-1-j)+1):
            l=r-1-j-h
            q,rem=divmod(u*B[h]*B[l],r)
            assert rem==0
            F[r-1-2*j,r-2*h,r-2*l]=q
    for _ in range(k):
        G={}
        for (x,y,z),v in F.items():
            for e,h in (((x-1,y+1,z+1),x),((x+1,y-1,z+1),y),
                        ((x+1,y+1,z-1),z)):
                if h: G[e]=G.get(e,0)+h*v
        F=G
    N=r+k
    P=[[0]*(N//2-i+1) for i in range(N//2+1)]
    for (x,y,z),v in F.items():
        assert (x+y+z,x%2,y%2,z%2)==(N+1,(N+1)%2,N%2,N%2)
        P[x//2][y//2]+=v
    assert all(p==p[::-1] for p in P)
    return P

def certify(p,rs):
    # Positive residues for R/P, R=P_{i+1} or -rem(C_lower,P).
    d=len(p)-1; h=d//2
    if any(len(r)!=d for r in rs): return ("remainder degree drop",list(map(len,rs)),d)
    if d%2:
        a=[p[0]]
        for x in p[1:-1]: a.append(x-a[-1])
        assert a[-1]==p[-1]
    else: a=p
    A=Sign(primitive(a[:]))
    tests=[]
    for r in rs:
        tests.append(Sign(r))
        if r!=r[::-1]: tests.append(Sign(r[::-1]))
    @lru_cache(None)
    def anchor(x): return A(x)
    @lru_cache(None)
    def mark(x):
        signs={R(x) for R in tests}
        return next(iter(signs)) if len(signs)==1 else 0
    try:
        # Removing 1+t prevents the prescribed central root from swallowing
        # the last sign change on the half-interval.
        if anchor(0)!=1 or anchor(D)!=(-1)**h: return ("anchor endpoint",)
        if d%2 and tests and mark(D)!=(-1)**h: return ("central residue",mark(D),h)
        M=2*d+8
        while True:
            brackets=[]; last=None
            for j in range(M+1):
                x=D*j**4//M**4
                s=anchor(x)
                if s==0:
                    if last is None or x!=last[0]: brackets.append((x,x))
                    last=None
                else:
                    if last is not None and last[1]!=s: brackets.append((last[0],x))
                    last=(x,s)
            if len(brackets)==h: break
            if M>32*d+64: return ("anchor count",len(brackets),h)
            M*=2
        for j,(l,u) in enumerate(brackets):
            target=(-1)**j
            if l!=u: assert (anchor(l),anchor(u))==(target,-target)
            while tests and (mark(l)!=target or mark(u)!=target):
                if u-l<=1: return ("unresolved bracket",j,l,u,mark(l),mark(u),target)
                m=(l+u)//2; s=anchor(m)
                if s==0: l=u=m
                elif s==target: l=m
                else: u=m
        # At both endpoints of each full-line anchor bracket every R has the
        # derivative sign. Reversed R evaluates the reciprocal brackets.
        # The d-1 complementary gaps therefore exhaust deg R and give gcd=1.
        return None
    finally:
        A.close()
        for f in tests: f.close()
        mark.cache_clear(); anchor.cache_clear()

start=time.monotonic()
cases=[(130,0),(124,6),(212,0),(200,12),(591,0),(585,6),(613,0),(601,12)]
assert large_rows(8,0)[:3]==[[1,64,200,64,1],[20,400,400,20],[30,192,30]]
total=Counter()
for r,k in cases:
    P=large_rows(r,k); S=Counter(); unresolved=[]
    for i,p in enumerate(P):
        if not any(p):
            S["zero_anchors"]+=1; continue
        d=len(p)-1
        assert p[0]>0
        if not d:
            S["constant_anchors"]+=1; continue
        rs=[]; adj=i+1<len(P) and any(P[i+1]); low=i>0 and any(P[i-1])
        if adj: rs.append(primitive(P[i+1][:]))
        if low: rs.append(negative_remainder(lower(P[i-1],(r+k)%2),p))
        status=certify(p,rs)
        if status:
            unresolved.append((i,status))
            if len(unresolved)<=3: print("needs Sturm fallback",r,k,i,status,flush=True)
        else:
            S["anchors"]+=1; S["anchor_roots"]+=d
            if adj: S["adjacent"]+=1; S["adj_positive"]+=d
            if low: S["lower"]+=1; S["lower_negative"]+=d
    total.update(S)
    print((r,k),dict(S),"unresolved",len(unresolved),
          [i for i,_ in unresolved][:20],"elapsed",round(time.monotonic()-start,1),flush=True)
print("totals",dict(total))
tmp.cleanup()
```
