```python
from ctypes import CDLL, POINTER, c_int, c_uint32
from itertools import combinations
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

p = 29
remaining = [
    (3, (3,3,3,3,3,3,10), (2,2,2,2,2,2,15)),
    (5, (5,5,5,10), (4,4,4,13)),
    (5, (5,5,5,11), (4,4,4,12)),
    (5, (5,5,6,10), (4,4,4,12)),
]

# For each residual budget at least one d=k section must have more than
# one off-axis point (more than two for k=5). Its axial mean is then in A,
# and the centered A has a multiplicative stabilizer of order dividing k-1.
# For k=3 this forces order 2; for k=5 it forces order 4. Since |A|-1
# equals that order, one COMMON affine normalization gives A={0} union H.
def axis(k):
    return (0,) + tuple(x for x in range(1,p) if pow(x,k-1,p)==1)

src = r"""
#include <algorithm>
#include <cstdint>
using U=uint32_t;
struct Cand {int id; U need;};
constexpr int P=29,N=P*(P-1);
static unsigned char sl[N][N];
static U base[N], H=U(1)<<P;
static int iv[P], k, limit, best, chosen[N], witness[N];
static Cand levels[N+1][N];

extern "C" void init() {
    for(int a=1;a<P;++a)
        for(int b=1;b<P;++b) if(a*b%P==1) iv[a]=b;
    for(int i=0;i<N;++i) for(int j=0;j<i;++j){
        int dy=(i/P-j/P+P)%P, dx=(i%P-j%P+P)%P;
        sl[i][j]=sl[j][i]=dy ? dx*iv[dy]%P : P;
    }
}

static void visit(int m,int n,U used) {
    for(int s=0;s<n && m+n-s>best;++s){
        int i=levels[m][s].id;
        chosen[m]=i;
        U next=used|levels[m][s].need;
        if(m+1>best){
            best=m+1;
            std::copy(chosen,chosen+best,witness);
        }
        if(m+n-s<=best) break;
        unsigned char count[P+1]={};
        U full=0;
        for(int t=0;t<m;++t){
            int h=sl[i][chosen[t]];
            U bit=U(1)<<h;
            if(1+(++count[h])+int(bool(base[i]&bit))>=k) full|=bit;
        }
        int nn=0;
        for(int t=s+1;t<n;++t){
            Cand c=levels[m][t];
            U bit=U(1)<<sl[i][c.id];
            if(full&bit) continue;
            c.need|=bit;
            if(__builtin_popcount(next|c.need)<=limit) levels[m+1][nn++]=c;
        }
        if(m+1+nn>best) visit(m+1,nn,next);
    }
}

extern "C" int cap(int K,int d,U A,int *out) {
    k=K; limit=d+1; best=1; chosen[0]=witness[0]=0;
    for(int i=0;i<N;++i){
        U b=0;
        for(U a=A;a;a&=a-1)
            b|=U(1)<<((i%P-__builtin_ctz(a)+P)*iv[1+i/P]%P);
        base[i]=b;
    }
    U used=base[0]|H;
    int n=0;
    for(int i=1;i<N;++i){
        U need=base[i]|(U(1)<<sl[0][i]);
        if(__builtin_popcount(used|need)<=limit) levels[1][n++]={i,need};
    }
    std::sort(levels[1],levels[1]+n,[used](Cand a,Cand b){
        int x=__builtin_popcount(used|a.need),y=__builtin_popcount(used|b.need);
        return x==y ? a.id<b.id : x<y;
    });
    visit(1,n,used);
    std::copy(witness,witness+best,out);
    return best;
}
"""

def check(A, ids, d):
    off = [(i%p, 1+i//p) for i in ids]
    T = [(a,0) for a in A] + off
    assert len(set(T)) == len(T) and (0,1) in off
    slopes, lines = set(), {}
    for i,j in combinations(range(len(T)),2):
        x,y = T[i]
        u,v = T[j]
        if y == v:
            key = (p,y)
        else:
            h = (u-x)*pow((v-y)%p,-1,p)%p
            slopes.add(h)
            key = (h,(x-h*y)%p)
        lines.setdefault(key,set()).update((i,j))
    assert len(slopes)<=d and max(map(len,lines.values()))==len(A)
    return off, sorted(slopes)

with TemporaryDirectory() as tmp:
    path = str(Path(tmp)/"tail.so")
    run(["c++","-std=c++17","-O3","-shared","-fPIC","-x","c++","-","-o",path],
        input=src,text=True,check=True)
    lib=CDLL(path)
    lib.init()
    lib.cap.argtypes=[c_int,c_int,c_uint32,POINTER(c_int)]
    lib.cap.restype=c_int
    caps={}
    for k,d in [(3,3),(5,5),(5,6),(3,10),(5,10),(5,11)]:
        A=axis(k)
        assert len(A)==k
        out=(c_int*(p*(p-1)))()
        c=lib.cap(k,d,sum(1<<a for a in A),out)
        off,slopes=check(A,list(out[:c]),d)
        caps[k,d]=c
        print("common axis",A,"d",d,"exact capacity",c,
              "attained by",off,"nonaxial slopes",slopes,flush=True)
    for k,D,ns in remaining:
        bounds=tuple(min(n,caps[k,d]) for n,d in zip(ns,D))
        print("k",k,"D",D,"off-axis bounds",bounds,"sum",sum(bounds),
              "required",p-k,"survives",sum(bounds)>=p-k,flush=True)
```
