```python
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run, PIPE
from time import monotonic
from sympy import primerange

# With zero ends through n-E and zero center [C,n-C], advance whichever
# of the endpoint and middle prime joins introduces fewer Boolean variables.
# The kernel distinguishes exactly one completion from at least two without
# storing a 2^(v/2)-entry table. It joins one interval of the last residue
# at a time; the other three residues are matched exactly, not hashed away.
cpp = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;
const U ones=0x0001000100010001ULL,H=ones<<15;
int p;
U bias;
U addm(U a,U b){
    U s=a+b;
    return s-(((s+bias)&H)>>15)*p;
}
vector<U> sub(const vector<U>& a,int lo,int hi){
    vector<U> v(1ULL<<(hi-lo));
    for(int i=lo;i<hi;++i){
        size_t m=1ULL<<(i-lo);
        for(size_t j=0;j<m;++j) v[m+j]=addm(v[j],a[i]);
    }
    return v;
}
struct Half{
    vector<U> low,high;
    vector<int> off;
    Half(const vector<U>& a,int lo,int hi){
        int mid=(lo+hi+1)/2;
        low=sub(a,lo,mid); high=sub(a,mid,hi);
        sort(low.begin(),low.end());
        off.resize(p+1);
        for(int i=0,j=0;i<=p;++i){
            while(j<(int)low.size() && int(low[j]>>48)<i) ++j;
            off[i]=j;
        }
    }
    template<class F> bool visit(int l,int r,F f){
        for(U h:high){
            int d=h>>48, start=l-d;
            if(start<0) start+=p;
            int stop=start+r-l;
            for(int j=off[start];j<off[min(stop,p)];++j)
                if(f(addm(h,low[j]))) return true;
            if(stop>p)
                for(int j=0;j<off[stop-p];++j)
                    if(f(addm(h,low[j]))) return true;
        }
        return false;
    }
};
U hash64(U x){
    x^=x>>30; x*=0xbf58476d1ce4e5b9ULL;
    x^=x>>27; x*=0x94d049bb133111ebULL;
    return x^(x>>31);
}
int main(){
    int n;
    cin>>p>>n;
    bias=ones*(32768-p);
    int m=n/2;
    vector<U>a(n);
    for(int i=0;i<n;++i){
        for(int t=0;t<4;++t){
            int c;cin>>c;
            if(i>=m && c) c=p-c;
            a[i]|=U(c)<<(16*t);
        }
    }
    Half L(a,0,m),R(a,m,n);
    int width=max(1,min(p,int((1ULL<<16)*p/(1ULL<<(n-m)))));
    vector<U> buf,tab;
    for(int l=0;l<p;l+=width){
        int r=min(p,l+width);
        buf.clear();
        R.visit(l,r,[&](U x){buf.push_back(x);return false;});
        size_t cap=4;
        while(cap<2*buf.size()) cap*=2;
        tab.assign(cap,~U(0));
        bool extra=false,zero=false;
        for(U x:buf){
            if(x==0){if(zero)extra=true; zero=true;}
            size_t i=hash64(x)&(cap-1);
            while(tab[i]!=~U(0) && tab[i]!=x) i=(i+1)&(cap-1);
            tab[i]=x;
        }
        if(extra){cout<<2;return 0;}
        zero=false;
        bool found=L.visit(l,r,[&](U x){
            size_t i=hash64(x)&(cap-1);
            while(tab[i]!=~U(0) && tab[i]!=x) i=(i+1)&(cap-1);
            if(tab[i]!=x)return false;
            if(x || zero) return true;
            zero=true;return false;
        });
        if(found){cout<<2;return 0;}
    }
    cout<<1;
}
'''

ps = {a: list(reversed(list(primerange(6350//a, 8150//a+1)))) for a in (1,2)}

def options(n,E,C):
    for a,P in ps.items():
        for p in P:
            q = a*p
            g = 2*max(0,E-q) + (2*max(0,C-p) if a==2 else 0)
            if not g: continue
            yield g,p,a
            if g>58: break

def extend(E,C,p,a):
    return min(E,a*p), min(C,p) if a==2 else C

def cols(n,E,C,p,a):
    h=n-a*p
    b=[(-1)**i*comb(h-3,i)%p for i in range(h-2)]
    out=[]
    for j in range(a+1):
        for i in range(h+1):
            k=j*p+i
            if n-E<k<E and not C<=k<=n-C:
                out.append([((-1)**j*comb(a,j)*b[i-t])%p
                            if 0<=i-t<len(b) else 0 for t in range(4)])
    return out

E,C=8146,4073
hard=[]
while E>6521 or C>3299:
    g,p,a=min(options(8256,E,C))
    if g>=40: hard.append((E,C,g,p,a))
    E,C=extend(E,C,p,a)
print("optimistic bottlenecks (old E,C; fresh; p,a)",hard,flush=True)

with TemporaryDirectory() as d:
    src=Path(d)/"join.cpp"
    exe=Path(d)/"join"
    src.write_text(cpp)
    run(["g++","-O3","-std=c++17",str(src),"-o",str(exe)],check=True)
    def test(p,v):
        inp=f"{p} {len(v)}\n"+"".join(" ".join(map(str,row))+"\n" for row in v)
        return int(run([str(exe)],input=inp,text=True,stdout=PIPE,check=True).stdout)
    # Independent exhaustive controls, including duplicate residue zero.
    from itertools import product
    from random import Random
    rng=Random(8256)
    for p in (5,19,8237):
        for m in (4,8,11):
            v=[[rng.randrange(p) for _ in range(4)] for _ in range(m)]
            count=sum(all(sum(c[t]*x for c,x in zip(v,bits))%p==0 for t in range(4))
                      for bits in product(range(2),repeat=m))
            assert test(p,v)==min(count,2)
            v[-1]=[0]*4
            assert test(p,v)==2
    start=monotonic()
    for n in range(8256,8262):
        E,C=8146,4073
        failed=set()
        trace=[]
        while (E>6521 or C>3299) and monotonic()-start<245:
            choices=sorted(x for x in options(n,E,C) if (E,C,x[1],x[2]) not in failed)
            if not choices or choices[0][0]>52: break
            g,p,a=choices[0]
            v=cols(n,E,C,p,a)
            assert len(v)==g
            t=monotonic()
            count=test(p,v)
            if g>=40 or count!=1:
                print(n,"join",E,C,p,a,g,"solutions capped at 2",count,
                      "seconds",round(monotonic()-t,2),flush=True)
            if count!=1:
                failed.add((E,C,p,a))
            else:
                E,C=extend(E,C,p,a)
                trace.append((p,a))
        print("frontier",n,"E,C",E,C,"zero center",(C,n-C),
              "successful joins",trace,"next",sorted(options(n,E,C))[:4],flush=True)
        if monotonic()-start>=245: break
```
