```python
from pathlib import Path
import tempfile, shutil, subprocess, sys, time
from itertools import combinations
from collections import Counter

work = Path(tempfile.mkdtemp(prefix="fourflats-", dir=".")).resolve()
print("work:", work, flush=True)

common = r'''
from itertools import combinations
from collections import Counter
from functools import cache
from pathlib import Path
import ctypes, json, time
import sympy as sp

def rem(a,b):
    while a and a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length()-b.bit_length())
    return a

def mul(a,b):
    z=0
    while b:
        if b&1: z ^= a
        a <<= 1
        b >>= 1
    return z

def direct(blocks):
    cols=[]
    for p,k in blocks:
        f=1
        for _ in range(k): f=mul(f,p)
        off=len(cols)
        cols.extend(rem(2<<i,f)<<off for i in range(f.bit_length()-1))
    return tuple(cols)

def classes(m):
    B=[]
    for d in range(1,m+1):
        for p in range(1<<d,2<<d):
            if all(rem(p,b) for e in range(1,d//2+1) for b in range(1<<e,2<<e)):
                B.extend((p,k,d*k) for k in range(1,m//d+1))
    def visit(left,start):
        if left==0: yield ()
        for i in range(start,len(B)):
            p,k,w=B[i]
            if w<=left:
                for rest in visit(left-w,i): yield ((p,k),)+rest
    return list(visit(m,0))

def image(v,T):
    w=0
    while v:
        b=v&-v
        w ^= T[b.bit_length()-1]
        v ^= b
    return w

def spaces(n):
    for k in range(n+1):
        for P in combinations(range(n),k):
            free=[(i,j) for i,p in enumerate(P) for j in range(p) if j not in P]
            for z in range(1<<len(free)):
                B=[1<<p for p in P]
                for a,(i,j) in enumerate(free): B[i] |= ((z>>a)&1)<<j
                yield B

def inside(v,B):
    for w in reversed(B):
        if v>>(w.bit_length()-1)&1: v ^= w
    return v==0
'''
(work/"common4.py").write_text(common)
sys.path.insert(0,str(work))
from common4 import *
starts=[tuple((7,k) for k in ks) for ks in [(3,),(2,1),(1,1,1)]]
for blocks in starts:
    T=direct(blocks)
    c=Counter(len(B) for B in spaces(6) if all(inside(image(v,T),B) for v in B))
    print("blocks",blocks,"invariant spaces by dimension",tuple(c[i] for i in range(7)),flush=True)
print("class census",[(m,len(classes(m))) for m in (5,6)],flush=True)

cpp=r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <string>
#include <unordered_map>
#include <vector>
using U=uint32_t;
using std::string;
static int hi(U x){return 31-__builtin_clz(x);}
static int par(U x){return __builtin_parity(x);}
struct List{
    int s=0; U v[12]{};
    void put(U x){assert(s<12);v[s++]=x;}
};
struct Quad{int n=0; List a[4];};
struct Elim{
    U piv[25]{},lab[25]{}; int r=0;
    bool add(U v,U &w){
        while(v){
            int p=hi(v);
            if(!piv[p]){piv[p]=v;lab[p]=w;++r;return true;}
            v^=piv[p];w^=lab[p];
        }
        return false;
    }
    U read(U v) const {
        U w=0;
        while(v){int p=hi(v);assert(piv[p]);v^=piv[p];w^=lab[p];}
        return w;
    }
};
static List independent(const List& b){
    Elim e;List c;
    for(int j=0;j<b.s;++j){U w=0;if(e.add(b.v[j],w))c.put(b.v[j]);}
    return c;
}
static U compress(U x,U mask){
    U y=0,b=1;
    while(mask){U t=mask&-mask;if(x&t)y|=b;mask^=t;b<<=1;}
    return y;
}
static void pack(Quad &x){
    Elim e;
    for(auto &a:x.a)for(int j=0;j<a.s;++j){U w=0;e.add(a.v[j],w);}
    if(e.r==x.n)return;
    U mask=0;for(int p=0;p<x.n;++p)if(e.piv[p])mask|=1u<<p;
    for(auto &a:x.a)for(int j=0;j<a.s;++j)a.v[j]=compress(a.v[j],mask);
    x.n=e.r;
}
static List nullrows(const Elim &e,int n){
    List b;
    for(int j=0;j<n;++j)if(!e.piv[j]){
        U u=1u<<j;
        for(int p=0;p<n;++p)if(par(e.piv[p]&u))u|=1u<<p;
        b.put(u);
    }
    return b;
}
struct Mat{U v[12]{};};
static U ev(const Mat &a,U u){
    U w=0;
    while(u){int j=__builtin_ctz(u);u&=u-1;w^=a.v[j];}
    return w;
}
static Mat sq(const Mat&a,int n){
    Mat b;for(int i=0;i<n;++i)b.v[i]=ev(a,a.v[i]);return b;
}
static Mat pow16(Mat a,int n){for(int k=0;k<4;++k)a=sq(a,n);return a;}
static Mat proj(const List&a,const List&b,int n){
    Elim e;Mat p;
    for(int i=0;i<a.s;++i){U w=a.v[i];e.add(a.v[i],w);}
    for(int i=0;i<b.s;++i){U w=0;e.add(b.v[i],w);}
    assert(e.r==n);
    for(int i=0;i<n;++i)p.v[i]=e.read(1u<<i);
    return p;
}
static List push(const List&b,const Mat&a){
    List t;for(int i=0;i<b.s;++i)t.put(ev(a,b.v[i]));return independent(t);
}
static U modp(U a,U b){while(a && hi(a)>=hi(b))a^=b<<(hi(a)-hi(b));return a;}
static const std::vector<U> irr=[](){
    std::vector<U> a;
    for(U p=4;p<128;++p){
        bool ok=true;
        for(U b=2;hi(b)<=hi(p)/2;++b)if(!modp(p,b)){ok=false;break;}
        if(ok)a.push_back(p);
    }
    return a;
}();

// The two complementary pairs give projections P,Q. Z=(P+Q)^2 is
// central; N=P+Q+Z swaps P-halves and N^2=Z(Z+1).
static void regular(const Quad&x,string&key){
    const int n=x.n;
    Mat P=proj(x.a[0],x.a[2],n),Q=proj(x.a[1],x.a[3],n),S,N;
    for(int i=0;i<n;++i)S.v[i]=P.v[i]^Q.v[i];
    Mat Z=sq(S,n);
    for(int i=0;i<n;++i)N.v[i]=S.v[i]^Z.v[i];
    Mat Z16=pow16(Z,n);
    for(int c=0;c<=1;++c)for(int h:{0,2}){
        Elim e;List b;
        for(int j=0;j<x.a[h].s;++j){
            U v=x.a[h].v[j],w=v;
            if(!e.add(ev(Z16,v)^(c?v:0u),w))b.put(w);
        }
        // Graded Jordan-chain lengths on the c-primary part.
        key.push_back(b.s);
        while(b.s){b=push(b,N);key.push_back(b.s);}
    }
    // On the invertible part N identifies the halves, so elementary
    // divisors of Z on just one half classify this entire summand.
    List g=push(x.a[0],pow16(N,n));key.push_back(g.s);
    assert(g.s<=n/2);
    for(U p:irr){
        if(hi(p)>g.s)break;
        Mat A;
        for(int i=0;i<n;++i){
            U w=0;
            for(int j=hi(p);j>=0;--j)w=ev(Z,w)^((p>>j&1)?1u<<i:0u);
            A.v[i]=w;
        }
        List b=g;
        for(;;){
            List t=push(b,A);key.push_back(t.s);
            if(t.s==b.s)break;
            b=t;
        }
    }
}
static string signature(Quad x){
    string key;key.reserve(90);
    for(;;){
        int total=0;key.push_back(x.n);
        for(auto &a:x.a){key.push_back(a.s);total+=a.s;}
        if(!x.n)return key;
        if(total==2*x.n){regular(x,key);return key;}
        assert(total<2*x.n);
        // R = kernel of the sum of the four inclusions. The next four
        // spaces are kernels of its four coordinate projections.
        Elim e;List R;int k=0;
        for(auto &a:x.a)for(int j=0;j<a.s;++j){
            U w=1u<<k++;
            if(!e.add(a.v[j],w))R.put(w);
        }
        key.push_back(x.n-e.r);
        Quad y;y.n=R.s; k=0;
        for(int h=0;h<4;++h){
            Elim rows;
            for(int j=0;j<x.a[h].s;++j,++k){
                U row=0,w=0;
                for(int l=0;l<R.s;++l)row|=((R.v[l]>>k)&1u)<<l;
                rows.add(row,w);
            }
            key.push_back(x.a[h].s-rows.r);
            y.a[h]=nullrows(rows,y.n);
        }
        // Recover X from Y by taking the sum of R/Y_i modulo diagonal
        // R, restoring the recorded private leaf and empty summands.
        assert(y.n<x.n);x=y;
    }
}
static std::unordered_map<string,int> lookup;
static std::vector<Quad> reps;
static int intern(Quad x){
    pack(x);auto entry=lookup.emplace(signature(x),int(reps.size()));
    if(entry.second)reps.push_back(x);
    return entry.first->second;
}
extern "C" int root(int m,const int *t){
    Quad x;x.n=2*m;
    for(int i=0;i<m;++i){
        U b=1u<<i;
        x.a[0].put(b);x.a[1].put(b<<m);x.a[2].put(b^(b<<m));
        x.a[3].put(b^(U(t[i])<<m));
    }
    return intern(x);
}
extern "C" int dim4(int id){return reps.at(id).n;}
extern "C" int deck(int id,int*out){
    Quad x=reps.at(id);int k=0;
    for(U h=1;h<(1u<<x.n);++h){
        Quad y;y.n=x.n-1;int p=hi(h);U low=(1u<<p)-1;
        for(int i=0;i<4;++i){
            List &a=x.a[i]; U u=0;
            for(int j=0;j<a.s;++j)if(par(a.v[j]&h)){u=a.v[j];break;}
            for(int j=0;j<a.s;++j)if(a.v[j]!=u){
                U v=a.v[j]^(par(a.v[j]&h)?u:0);
                y.a[i].put((v&low)|((v>>(p+1))<<p));
            }
        }
        // Count *every* ambient hyperplane, then use its actual span.
        out[k++]=intern(y);
    }
    return k;
}
'''
(work/"engine.cpp").write_text(cpp)
cc=shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
if cc is None:
    print("No native C++ compiler; only invariant-space and class censuses ran.",flush=True)
else:
    subprocess.run([cc,"-O3","-std=c++17","-fPIC","-shared",str(work/"engine.cpp"),
                    "-o",str(work/"engine.so")],check=True)
    driver=r'''
from common4 import *
here=Path(__file__).resolve().parent
lib=ctypes.CDLL(str(here/"engine.so"))
I=ctypes.c_int
lib.root.argtypes=[I,ctypes.POINTER(I)]
lib.deck.argtypes=[I,ctypes.POINTER(I)]
lib.dim4.argtypes=[I]

def root(T): return lib.root(len(T),(I*len(T))(*T))

@cache
def deck(i):
    n=lib.dim4(i); a=(I*((1<<n)-1))()
    assert lib.deck(i,a)==len(a)
    return Counter(a)

@cache
def calc(i):
    n=lib.dim4(i)
    if n==0: return ((1,1),),(1,)
    rows=[[0]*(j+2) for j in range(n)]
    for child,num in deck(i).items():
        sub,_=calc(child)
        for j,row in enumerate(sub):
            for k,v in enumerate(row): rows[j][k]+=num*v
    F=[0]*(n+1); H=[0]*n
    for j,row in enumerate(rows):
        gap=n-j; mult=(1<<gap)-1
        assert all(v%mult==0 for v in row)
        row[:]=[v//mult for v in row]
        sign=1 if gap%2 else -1
        for k,v in enumerate(row[:-1]):
            for b in range(gap): H[k+b]+=sign*v
            for b in range(gap+1): F[k+b]+=sign*v
    assert H==H[::-1] and F==F[::-1]
    return tuple(map(tuple,rows))+(tuple(F)+(1,),),tuple(H)

def gamma(H):
    from math import comb
    h=list(H);d=len(h)-1;g=[]
    for i in range(d//2+1):
        a=h[i];g.append(a)
        for j in range(d-2*i+1): h[i+j]-=a*comb(d-2*i,j)
    assert not any(h)
    return tuple(g)

t=sp.Symbol("t")
def sturm(g):
    P=sp.Poly.from_list(list(reversed(g)),t,domain=sp.QQ)
    Q=P.sqf_part()
    chain=Q.sturm()
    def variations(a):
        s=[sp.sign(v) for v in a if v!=0]
        return sum(x!=y for x,y in zip(s,s[1:]))
    return (P.degree(),Q.degree(),
            variations([p.LC()*(-1)**p.degree() for p in chain]),
            variations([p.eval(0) for p in chain]))

def explicit(T):
    m=len(T);n=2*m
    E=sorted({w for v in range(1,1<<m)
              for w in (v,v<<m,v^(v<<m),v^(image(v,T)<<m))})
    flats={}
    for B in spaces(n):
        mask=sum(1<<j for j,v in enumerate(E) if inside(v,B))
        if mask not in flats or flats[mask]>len(B): flats[mask]=len(B)
    L=sorted(flats,key=lambda f:flats[f])
    H={}
    for s in reversed(L):
        if s==L[-1]: H[s]=(1,);continue
        mu={s:1};r=n-flats[s];h=[0]*r
        for v in L:
            if s==v or s&~v:continue
            d=flats[v]-flats[s]
            z=[0]*(d+1)
            for w,a in mu.items():
                if not w&~v:z[flats[w]-flats[s]]+=a
            z[d]=mu[v]=-sum(z)
            partial=0
            for k in range(d):
                partial+=z[k];b=(-1)**(d+1)*partial
                for j,a in enumerate(H[v]):h[k+j]+=b*a
        H[s]=tuple(h)
    return H[0]

def run(seconds=230):
    start=time.monotonic()
    for b in classes(2):
        T=direct(b)
        assert calc(root(T))[1]==explicit(T)
    print("definition-level interval inversion agrees for all six m=2 controls",flush=True)
    starts=[tuple((7,k) for k in ks) for ks in [(3,),(2,1),(1,1,1)]]
    jobs=starts+classes(5)+[b for b in classes(6) if b not in starts
                             and tuple(reversed(b)) not in starts]
    jobs=list(dict.fromkeys(tuple(sorted(b)) for b in jobs))
    assert len(jobs)==240
    save=here/"results.jsonl"
    done={}
    if save.exists():
        for line in save.read_text().splitlines():
            b,g,st=json.loads(line)
            done[tuple(map(tuple,b))]=(tuple(g),tuple(st))
    for b in jobs:
        if b in done:continue
        T=direct(b)
        rows,H=calc(root(T));g=gamma(H);st=sturm(g)
        done[b]=(g,st)
        with save.open("a") as f: print(json.dumps([b,g,st]),file=f)
        if b in [tuple(sorted(k)) for k in starts]:
            print("m=6 primary",b,"flats",tuple(row[-1] for row in rows),
                  "gamma ascending",g,"(deg,sqf,Vminus,Vzero)",st,flush=True)
        if st[2]-st[3]!=st[1]:
            print("DEFICIT",b,"H ascending",H,"gamma",g,"Sturm",st,flush=True)
            return
        if len(done)%25==0:print("completed",len(done),"elapsed",round(time.monotonic()-start,1),flush=True)
        if time.monotonic()-start>seconds:break
    for m in (5,6):
        group=[(b,g,st) for b,(g,st) in done.items() if len(direct(b))==m]
        print("m",m,"completed",len(group),"singular",sum(any(p==2 for p,k in b) for b,g,st in group),
              "distinct gamma",len({g for b,g,st in group}),
              "exact Sturm histogram",dict(Counter(st for b,g,st in group)),flush=True)
    print("remaining",len(jobs)-len(done),"work",here,flush=True)
'''
    (work/"sweep4.py").write_text(driver)
    import sweep4
    sweep4.run()
```
