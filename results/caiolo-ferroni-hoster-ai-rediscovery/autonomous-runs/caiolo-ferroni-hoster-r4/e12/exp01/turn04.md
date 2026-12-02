```python
from pathlib import Path
from tempfile import TemporaryDirectory
from collections import Counter
from functools import cache
from fractions import Fraction
from math import comb, prod
import ctypes, shutil, subprocess, time
import sympy as sp

# Self-contained: do not depend on files surviving between sandbox runs.
cpp = r'''
#include <cassert>
#include <cstdint>
#include <string>
#include <unordered_map>
#include <vector>
using U=uint32_t;
using std::string;
int hi(U v){return 31-__builtin_clz(v);}
int par(U v){return __builtin_parity(v);}
struct B{
    int n=0; U a[12]{};
    void put(U x){assert(n<12);a[n++]=x;}
};
struct Q{int n=0; B a[4];};
struct E{
    U v[25]{},w[25]{};int n=0;
    bool add(U x,U &y){
        while(x){
            int p=hi(x);
            if(!v[p]){v[p]=x;w[p]=y;++n;return true;}
            x^=v[p];y^=w[p];
        }
        return false;
    }
    U read(U x) const{
        U y=0;
        while(x){int p=hi(x);assert(v[p]);x^=v[p];y^=w[p];}
        return y;
    }
};
B kernel(const E&e,int n){
    B b;
    for(int j=0;j<n;++j)if(!e.v[j]){
        U u=1u<<j;
        for(int p=0;p<n;++p)if(par(u&e.v[p]))u|=1u<<p;
        b.put(u);
    }
    return b;
}
void pack(Q& x){
    E e;
    for(auto &a:x.a)for(int j=0;j<a.n;++j){U w=0;e.add(a.a[j],w);}
    if(e.n==x.n)return;
    for(auto &a:x.a)for(int j=0;j<a.n;++j){
        U u=a.a[j],v=0;int k=0;
        for(int p=0;p<x.n;++p)if(e.v[p])v|=((u>>p)&1)<<k++;
        a.a[j]=v;
    }
    x.n=e.n;
}
struct M{U v[12]{};};
U ev(const M&m,U v){
    U u=0;
    while(v){int j=__builtin_ctz(v);v&=v-1;u^=m.v[j];}
    return u;
}
M square(const M&m,int n){
    M a;for(int i=0;i<n;++i)a.v[i]=ev(m,m.v[i]);return a;
}
M power16(M a,int n){for(int i=0;i<4;++i)a=square(a,n);return a;}
M projection(const B&a,const B&b,int n){
    E e;M m;
    for(int j=0;j<a.n;++j){U w=a.a[j];e.add(a.a[j],w);}
    for(int j=0;j<b.n;++j){U w=0;e.add(b.a[j],w);}
    assert(e.n==n);
    for(int j=0;j<n;++j)m.v[j]=e.read(1u<<j);
    return m;
}
B push(const B&b,const M&m){
    E e;B c;
    for(int j=0;j<b.n;++j){U v=ev(m,b.a[j]),w=0;if(e.add(v,w))c.put(v);}
    return c;
}
U remainder(U a,U b){while(a && hi(a)>=hi(b))a^=b<<(hi(a)-hi(b));return a;}
const std::vector<U> irreducible=[](){
    std::vector<U> a;
    for(U p=4;p<128;++p){
        bool irr=true;
        for(U b=2;hi(b)<=hi(p)/2;++b)if(!remainder(p,b)){irr=false;break;}
        if(irr)a.push_back(p);
    }
    return a;
}();
void regular(const Q&x,string& s){
    int n=x.n;
    M P=projection(x.a[0],x.a[2],n),Qp=projection(x.a[1],x.a[3],n),S,N;
    for(int j=0;j<n;++j)S.v[j]=P.v[j]^Qp.v[j];
    M Z=square(S,n),Z16=power16(Z,n);
    for(int j=0;j<n;++j)N.v[j]=S.v[j]^Z.v[j];
    for(int c=0;c<=1;++c)for(int l:{0,2}){
        E e;B b;
        for(int j=0;j<x.a[l].n;++j){
            U v=x.a[l].a[j],w=v;
            if(!e.add(ev(Z16,v)^(c?v:0u),w))b.put(w);
        }
        s.push_back(b.n);
        while(b.n){b=push(b,N);s.push_back(b.n);}
    }
    B g=push(x.a[0],power16(N,n));s.push_back(g.n);
    for(U p:irreducible){
        if(hi(p)>g.n)break;
        M A;
        for(int j=0;j<n;++j){
            U w=0;
            for(int k=hi(p);k>=0;--k)w=ev(Z,w)^((p>>k&1)?1u<<j:0u);
            A.v[j]=w;
        }
        B b=g;
        for(;;){B t=push(b,A);s.push_back(t.n);if(t.n==b.n)break;b=t;}
    }
}
string signature(Q x){
    string s;s.reserve(100);
    while(true){
        int total=0;s.push_back(x.n);
        for(auto &a:x.a){s.push_back(a.n);total+=a.n;}
        if(!x.n)return s;
        if(total==2*x.n){regular(x,s);return s;}
        assert(total<2*x.n);
        E e;B R;int k=0;
        for(auto &a:x.a)for(int j=0;j<a.n;++j){
            U w=1u<<k++;if(!e.add(a.a[j],w))R.put(w);
        }
        s.push_back(x.n-e.n);
        Q y;y.n=R.n;k=0;
        for(int i=0;i<4;++i){
            E f;
            for(int j=0;j<x.a[i].n;++j,++k){
                U row=0,w=0;
                for(int l=0;l<R.n;++l)row|=((R.a[l]>>k)&1u)<<l;
                f.add(row,w);
            }
            s.push_back(x.a[i].n-f.n);
            y.a[i]=kernel(f,y.n);
        }
        assert(y.n<x.n);x=y;
    }
}
std::vector<Q> reps;
std::unordered_map<string,int> ids;
int intern(Q x){
    pack(x);
    auto a=ids.emplace(signature(x),int(reps.size()));
    if(a.second)reps.push_back(x);
    return a.first->second;
}
extern "C" int root(int m,const int*t){
    Q x;x.n=2*m;
    for(int i=0;i<m;++i){
        U b=1u<<i;
        x.a[0].put(b);x.a[1].put(b<<m);x.a[2].put(b^(b<<m));x.a[3].put(b^(U(t[i])<<m));
    }
    return intern(x);
}
extern "C" int rank4(int i){return reps.at(i).n;}
extern "C" int size4(){return reps.size();}
extern "C" void deck(int i,int*out){
    Q x=reps.at(i);
    for(U h=1;h<(1u<<x.n);++h){
        int p=hi(h);U low=(1u<<p)-1;
        Q y;y.n=x.n-1;
        for(int j=0;j<4;++j){
            const B&a=x.a[j];U u=0;
            for(int k=0;k<a.n;++k)if(par(h&a.a[k])){u=a.a[k];break;}
            for(int k=0;k<a.n;++k)if(a.a[k]!=u){
                U v=a.a[k]^(par(h&a.a[k])?u:0);
                y.a[j].put((v&low)|((v>>(p+1))<<p));
            }
        }
        out[h-1]=intern(y);
    }
}
'''
def rem(a,b):
    while a and a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length()-b.bit_length())
    return a

def mul(a,b):
    c=0
    while b:
        if b&1: c^=a
        a<<=1; b>>=1
    return c

def classes(m):
    items=[]
    for d in range(1,m+1):
        for p in range(1<<d,2<<d):
            if all(rem(p,b) for b in range(2,2<<(d//2))):
                items.extend((p,k,k*d) for k in range(1,m//d+1))
    def visit(n,i):
        if not n: yield ()
        for j in range(i,len(items)):
            p,k,d=items[j]
            if d<=n:
                for t in visit(n-d,j): yield ((p,k),)+t
    return list(visit(m,0))

def matrix(blocks):
    t=[]
    for p,k in blocks:
        f=1
        for _ in range(k): f=mul(f,p)
        off=len(t)
        t.extend(rem(2<<i,f)<<off for i in range(f.bit_length()-1))
    return t

def gamma(H):
    h=list(H);d=len(h)-1;g=[]
    for i in range(d//2+1):
        c=h[i];g.append(c)
        for j in range(d-2*i+1):h[i+j]-=c*comb(d-2*i,j)
    assert not any(h)
    return tuple(g)

t=sp.Symbol("t")
@cache
def sturm(g):
    P=sp.Poly.from_list(g[::-1],t,domain=sp.QQ)
    Q=P.sqf_part()
    chain=Q.sturm()
    def V(seq):
        v=[sp.sign(a) for a in seq if a]
        return sum(a!=b for a,b in zip(v,v[1:]))
    return P.degree(),Q.degree(),V([p.LC()*(-1)**p.degree() for p in chain]),V([p.eval(0) for p in chain])

def separators(polys):
    d=len(next(iter(polys)))-1
    grid=sorted({Fraction(-a,b) for a in range(1,65) for b in range(1,65)})
    def ev(g,x):
        a,b=x.numerator,x.denominator
        return sum(c*a**i*b**(d-i) for i,c in enumerate(g))
    paths=[(0,())]+[None]*(d-1)
    for x in grid:
        s=1 if ev(next(iter(polys)),x)>0 else -1
        if not all(s*ev(g,x)>0 for g in polys): continue
        for k in range(d-1,0,-1):
            if s!=(-1)**(d-k) or paths[k-1] is None:continue
            cost,p=paths[k-1]
            candidate=(cost+abs(x.numerator)+x.denominator,p+(x,))
            if paths[k] is None or candidate<paths[k]:paths[k]=candidate
    if paths[-1] is None:return "no common grid separators"
    xs=paths[-1][1]
    margins=[min(g[-1] for g in polys)]
    margins.extend(min((-1)**(d-k)*ev(g,x) for g in polys) for k,x in enumerate(xs,1))
    margins.append(min(g[0] for g in polys))
    return tuple(map(str,xs)),margins

with TemporaryDirectory(prefix="chow4-",dir=".") as tmp:
    path=Path(tmp).resolve()
    (path/"types.cpp").write_text(cpp)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17","-fPIC","-shared",
                    str(path/"types.cpp"),"-o",str(path/"types.so")],check=True)
    lib=ctypes.CDLL(str(path/"types.so"))
    I=ctypes.c_int
    lib.root.argtypes=[I,ctypes.POINTER(I)]
    lib.deck.argtypes=[I,ctypes.POINTER(I)]
    roots={}
    for m in (1,5,6):
        for b in classes(m):
            T=matrix(b)
            roots[b]=lib.root(m,(I*m)(*T))
    assert Counter(len(matrix(b)) for b in roots)=={1:2,5:74,6:166}
    D=[];r=[]
    while len(D)<lib.size4():
        i=len(D);n=lib.rank4(i);r.append(n)
        buf=(I*((1<<n)-1))()
        lib.deck(i,buf)
        D.append(tuple(Counter(buf).items()))
    N=len(r);order=sorted(range(N),key=r.__getitem__)
    print("restriction types by rank",sorted(Counter(r).items()),flush=True)
    assert r.count(0)==1

    # Literal incidence inversion, evaluated at a radix X.  Z_a[s,j] is
    # a^(rj-rs) times the number of type-s flats in j.  Aggregating over
    # lower endpoints respects convolution.  K = Z_{-X}^{-1} Z_{-1}.
    # The reduced off-diagonal matrix is B=(K-I)/(X-1); H*=I+B+...+B^12.
    bits=96;X=1<<bits
    assert (1<<11)*prod((1<<j)-1 for j in range(1,13))<X
    v=[int(n==0) for n in r];h=v.copy()
    for length in range(1,13):
        rows=[None]*N
        w=[0]*N
        for i in order:
            n=r[i]
            if n<length-1:rows[i]=();continue
            base=length-1
            A=[0]*(n-base)
            for child,num in D[i]:
                for j,u in enumerate(rows[child]):A[j]+=num*u
            for j,val in enumerate(A):
                A[j],remainder=divmod(val,(1<<(n-base-j))-1)
                assert remainder==0
            # z Z_{-X} = v; z Z_{-1} = v K. A holds the proper-flat
            # sums of z by rank, including flats in nonspanning sections.
            z=v[i]
            signed=0
            for j,u in enumerate(A):
                gap=n-base-j
                a=-u if gap&1 else u
                signed+=a
                z-=a<<(bits*gap)
            rows[i]=A+[z]
            w[i],remainder=divmod(z+signed-v[i],X-1)
            assert remainder==0
            h[i]+=w[i]
        v=w

    def decode(i):
        a=h[i];H=[]
        for _ in range(r[i]):
            a,c=divmod(a,X);H.append(c)
        assert not a and H==H[::-1]
        return tuple(H)

    assert all(decode(i)==(2,2) for b,i in roots.items() if len(matrix(b))==1)
    for m in (5,6):
        group={b:gamma(decode(i)) for b,i in roots.items() if r[i]==2*m}
        hist=Counter(sturm(g) for g in group.values())
        print("literal defining inversion m",m,"classes",len(group),"singular",
              sum(any(p==2 for p,k in b) for b in group),"distinct gamma",len(set(group.values())),
              "Sturm histogram",dict(hist),"shared sign certificate",separators(set(group.values())),flush=True)
        for b,g in group.items():
            _,sd,a,c=sturm(g)
            if a-c!=sd:print("DEFICIT",b,"H",decode(roots[b]),"direct H Sturm",sturm(decode(roots[b])),flush=True)
    for ks in [(3,),(1,2),(1,1,1)]:
        H=decode(roots[tuple((7,k) for k in ks)])
        print("p blocks",ks,"H ascending through degree 5",H[:6],
              "direct H (degree,square-free degree,V(-inf),V(0))",sturm(H),flush=True)
```
