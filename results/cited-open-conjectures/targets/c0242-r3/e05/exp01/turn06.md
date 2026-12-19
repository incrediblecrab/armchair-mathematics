```python
from math import comb
from collections import defaultdict
from functools import lru_cache
from pathlib import Path
from subprocess import run, PIPE, TimeoutExpired
from tempfile import TemporaryDirectory
from time import monotonic
from sympy import primerange

# Return the actual Boolean completions, including multiplicities at identical
# residues. A nonunique modular join is a branch, not a reason to stop the sieve.
cpp = r'''
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using U=uint64_t;
const U one=0x0001000100010001ULL,H=one<<15,empty=~U(0);
int p;
U bias;
inline U add(U x,U y){U s=x+y;return s-(((s+bias)&H)>>15)*p;}
U input(bool neg){
    U x=0;
    for(int t=0;t<4;t++){int c;cin>>c;if(neg && c)c=p-c;x|=U(c)<<(16*t);}
    return x;
}
vector<U> sub(const vector<U>& a,int lo,int hi){
    vector<U> b(1u<<(hi-lo));
    for(int i=lo;i<hi;i++){unsigned m=1u<<(i-lo);
        for(unsigned j=0;j<m;j++)b[m+j]=add(b[j],a[i]);}
    return b;
}
struct Half{
    vector<U> low,high;
    vector<unsigned> id,off;
    int bits;
    Half(const vector<U>& a,int lo,int hi,U constant){
        bits=(hi-lo+1)/2;
        low=sub(a,lo,lo+bits);high=sub(a,lo+bits,hi);
        for(auto& h:high)h=add(h,constant);
        id.resize(low.size());iota(id.begin(),id.end(),0);
        sort(id.begin(),id.end(),[&](unsigned i,unsigned j){return low[i]<low[j];});
        vector<U> sorted;
        for(auto i:id)sorted.push_back(low[i]);
        low.swap(sorted);off.resize(p+1);
        for(unsigned i=0,j=0;i<=unsigned(p);i++){
            while(j<low.size() && (low[j]>>48)<i)j++;
            off[i]=j;
        }
    }
    template<class F> void visit(int l,int r,F f){
        for(unsigned h=0;h<high.size();h++){
            U v=high[h];int i=l-int(v>>48);if(i<0)i+=p;
            int stop=i+r-l;
            for(unsigned j=off[i];j<off[min(stop,p)];j++)
                f(add(v,low[j]),(h<<bits)|id[j]);
            if(stop>p)for(unsigned j=0;j<off[stop-p];j++)
                f(add(v,low[j]),(h<<bits)|id[j]);
        }
    }
};
inline U hashkey(U x){x^=x>>29;x*=0xbf58476d1ce4e5b9ULL;return x^(x>>31);}
int main(){
    int n,limit;cin>>p>>n>>limit;bias=one*(32768-p);
    U constant=input(false);
    int m=n/2;vector<U>a(n);
    for(int i=0;i<n;i++)a[i]=input(i>=m);
    Half L(a,0,m,constant),R(a,m,n,0);
    int width=max(1,min(p,int((1ULL<<16)*p/(1ULL<<(n-m)))));
    vector<U> vk,table,ans;vector<unsigned> vi,ids;
    for(int l=0;l<p;l+=width){
        int r=min(p,l+width);vk.clear();vi.clear();
        R.visit(l,r,[&](U x,unsigned i){vk.push_back(x);vi.push_back(i);});
        size_t cap=4;while(cap<2*vk.size())cap*=2;
        table.assign(cap,empty);ids.resize(cap);
        for(size_t j=0;j<vk.size();j++){
            size_t i=hashkey(vk[j])&(cap-1);
            while(table[i]!=empty)i=(i+1)&(cap-1);
            table[i]=vk[j];ids[i]=vi[j];
        }
        L.visit(l,r,[&](U x,unsigned j){
            size_t i=hashkey(x)&(cap-1);
            while(table[i]!=empty){
                if(table[i]==x){
                    ans.push_back(U(j)|(U(ids[i])<<m));
                    if(int(ans.size())>limit){cout<<"CAP";exit(0);}
                }
                i=(i+1)&(cap-1);
            }
        });
    }
    for(U x:ans)cout<<x<<' ';
}
'''

@lru_cache(None)
def binrow(n,p,a):
    h=n-a*p
    b=[1]
    for i in range(h-3):
        b.append(-b[-1]*(h-3-i)*pow(i+1,-1,p)%p)
    return b

def terms(n,p,a,k):
    j,i=divmod(k,p)
    b=binrow(n,p,a)
    c=(-1)**j*comb(a,j) if j<=a else 0
    return tuple(c*b[i-t]%p if 0<=i-t<len(b) else 0 for t in range(4))

def active(E,C,k,n):
    return n-E<k<E and not C<=k<=n-C

def fresh(E,C,p,a):
    return 2*(max(0,E-a*p)+(max(0,C-p) if a==2 else 0))

def advance(E,C,p,a):
    return min(E,a*p), min(C,p) if a==2 else C

def ones(z):
    while z:
        b=z&-z
        yield b.bit_length()-1
        z^=b

def residue(n,p,a,z):
    s=[0]*4
    for k in ones(z):
        for t,x in enumerate(terms(n,p,a,k)): s[t]+=x
    return tuple(x%p for x in s)

def solve(exe,p,cols,rhs,remaining,limit=12000):
    inp=f"{p} {len(cols)} {limit}\n"+" ".join(map(str,rhs))+"\n"
    inp+="".join(" ".join(map(str,row))+"\n" for row in cols)
    text=run([str(exe)],input=inp,text=True,stdout=PIPE,check=True,
             timeout=max(0.1,remaining)).stdout
    return None if text=="CAP" else list(map(int,text.split()))

P=[(p,a) for a in (1,2) for p in reversed(list(primerange(6350//a,8147//a+1)))]
def experiment(n,exe,deadline,stopE,stopC):
    E,C=7993,4001 if n in (8258,8259) else 4049
    ss=[0]
    last=(E,C)
    failed=set()
    while (E>stopE or C>stopC) and monotonic()<deadline:
        opts=[]
        for a in (1,2):
            for p,b in P:
                if a!=b: continue
                g=fresh(E,C,p,a)
                if not g or (E,C,p,a) in failed: continue
                if g>60: break
                groups=defaultdict(list)
                for z in ss: groups[residue(n,p,a,z)].append(z)
                opts.append(((1<<(g//2))*len(groups),g,p,a,groups))
                break
        if not opts: break
        cost,g,p,a,groups=min(opts,key=lambda x:(x[0],x[1]))
        E1,C1=advance(E,C,p,a)
        ks=[k for k in range(n+1) if active(E,C,k,n) and not active(E1,C1,k,n)]
        assert len(ks)==g
        cols=[terms(n,p,a,k) for k in ks]
        out=[]
        st=monotonic()
        for v,zs in groups.items():
            masks=solve(exe,p,cols,v,deadline-monotonic())
            if masks is None or len(out)+len(masks)*len(zs)>40000:
                out=None
                break
            for m in masks:
                extra=sum(1<<ks[j] for j in ones(m))
                out.extend(extra|z for z in zs)
        if out is None:
            failed.add((E,C,p,a))
            print(n,"cap",E,C,p,a,g,flush=True)
            continue
        raw=len(out)
        assert 0 in out
        # Include every other prime whose support has just become completely
        # assigned; these checks cost no new Boolean variables.
        for q,b in P:
            if len(out)==1: break
            if (q,b)!=(p,a) and fresh(E,C,q,b) and not fresh(E1,C1,q,b):
                out=[z for z in out if not any(residue(n,q,b,z))]
        if g>=40 or len(ss)!=1 or len(out)!=1:
            print(n,"p,a,g",p,a,g,"old,rhs,raw,filtered",len(ss),len(groups),raw,
                  len(out),"sec",round(monotonic()-st,2),flush=True)
        E,C,ss=E1,C1,out
        if ss==[0]: last=(E,C)
        if g>=50: print("checkpoint",n,"last unique",last,flush=True)
    print("frontier",n,E,C,"states",len(ss),"last unique",last,
          "forced center",[C,n-C] if ss==[0] else [last[1],n-last[1]],flush=True)

with TemporaryDirectory() as d:
    src=Path(d)/"join.cpp";exe=Path(d)/"join"
    src.write_text(cpp)
    run(["g++","-O3","-std=c++17",str(src),"-o",str(exe)],check=True)
    from random import Random
    rng=Random(4027)
    for p in (5,19,4027):
        A=[[rng.randrange(p) for t in range(4)] for i in range(10)]
        A[-1]=[0]*4
        v=tuple(-sum(A[i][t] for i in (0,3))%p for t in range(4))
        direct=[z for z in range(1<<len(A)) if all(
            (v[t]+sum(A[i][t] for i in ones(z)))%p==0 for t in range(4))]
        assert sorted(solve(exe,p,A,v,10))==direct
    deadline=monotonic()+253
    for n in range(8256,8262):
        try:
            experiment(n,exe,deadline,7817,3967)
        except TimeoutExpired:
            print(n,"time limit: retain preceding unique checkpoint",flush=True)
            break
```
