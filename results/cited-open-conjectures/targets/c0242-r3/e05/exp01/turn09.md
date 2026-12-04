```python
from collections import defaultdict
from functools import lru_cache
from math import comb
from pathlib import Path
from random import Random
from subprocess import run, PIPE, TimeoutExpired
from tempfile import TemporaryDirectory
from time import monotonic
from sympy import primerange

# Join all old right-hand sides in one pass. Each output carries both its
# right-hand-side index and its entire new-layer mask.
cpp = r'''
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using U=uint64_t;
const U one=0x0001000100010001ULL, H=one<<15, unused=~U(0);
int p;
U bias;
inline U add(U x,U y){U s=x+y;return s-(((s+bias)&H)>>15)*p;}
U input(bool neg){
    U u=0;
    for(int t=0;t<4;t++){int c;cin>>c;if(neg&&c)c=p-c;u|=U(c)<<(16*t);}
    return u;
}
vector<U> sub(const vector<U>& a,int lo,int hi){
    vector<U> b(1ULL<<(hi-lo));
    for(int i=lo;i<hi;i++){
        size_t m=1ULL<<(i-lo);
        for(size_t j=0;j<m;j++)b[m+j]=add(b[j],a[i]);
    }
    return b;
}
struct Half{
    vector<U> low,high;
    vector<unsigned> id,off;
    int bits;
    Half(const vector<U>& a,int lo,int hi,const vector<U>& shifts,int shiftbits){
        bits=min(hi-lo,(hi-lo+shiftbits+1)/2);
        low=sub(a,lo,lo+bits);
        auto h=sub(a,lo+bits,hi);
        for(auto s:shifts)for(auto x:h)high.push_back(add(x,s));
        id.resize(low.size());iota(id.begin(),id.end(),0);
        sort(id.begin(),id.end(),[&](unsigned i,unsigned j){return low[i]<low[j];});
        vector<U> sorted;
        for(auto i:id)sorted.push_back(low[i]);
        low.swap(sorted);off.resize(p+1);
        for(unsigned i=0,j=0;i<=unsigned(p);i++){
            while(j<low.size()&&(low[j]>>48)<i)j++;
            off[i]=j;
        }
    }
    template<class F> void visit(int l,int r,F f){
        for(size_t h=0;h<high.size();h++){
            U v=high[h],base=U(h)<<bits;
            int start=l-int(v>>48);if(start<0)start+=p;
            int stop=start+r-l;
            for(unsigned j=off[start];j<off[min(stop,p)];j++)f(add(v,low[j]),base|id[j]);
            if(stop>p)for(unsigned j=0;j<off[stop-p];j++)f(add(v,low[j]),base|id[j]);
        }
    }
};
inline U hashkey(U x){x^=x>>29;x*=0xbf58476d1ce4e5b9ULL;return x^(x>>31);}
int main(){
    int n,ns,limit;cin>>p>>n>>ns>>limit;bias=one*(32768-p);
    int h=0;while((1u<<h)<unsigned(ns))h++;
    int m=max(0,(n-h)/2);
    vector<U> shifts(ns),a(n);
    for(auto& x:shifts)x=input(false);
    for(int i=0;i<n;i++)a[i]=input(i>=m);
    Half L(a,0,m,shifts,h),R(a,m,n,{0},0);
    int width=max(1,min(p,int((1ULL<<15)*p/(1ULL<<(n-m)))));
    vector<U> vk,vi,table,ids;
    vector<pair<unsigned,U>> ans;
    for(int l=0;l<p;l+=width){
        int r=min(p,l+width);vk.clear();vi.clear();
        R.visit(l,r,[&](U x,U i){vk.push_back(x);vi.push_back(i);});
        size_t cap=4;while(cap<2*vk.size())cap*=2;
        table.assign(cap,unused);ids.resize(cap);
        for(size_t j=0;j<vk.size();j++){
            size_t i=hashkey(vk[j])&(cap-1);while(table[i]!=unused)i=(i+1)&(cap-1);
            table[i]=vk[j];ids[i]=vi[j];
        }
        L.visit(l,r,[&](U x,U j){
            size_t i=hashkey(x)&(cap-1);
            while(table[i]!=unused){
                if(table[i]==x){
                    ans.emplace_back(j>>m,(j&((U(1)<<m)-1))|(ids[i]<<m));
                    if(int(ans.size())>limit){cout<<"CAP";exit(0);}
                }
                i=(i+1)&(cap-1);
            }
        });
    }
    for(auto [i,z]:ans)cout<<i<<' '<<z<<'\n';
}
'''

def ones(z):
    while z:
        b=z&-z
        yield b.bit_length()-1
        z^=b

def join(exe,p,A,shifts,deadline):
    inp=f"{p} {len(A)} {len(shifts)} 50000\n"
    inp+="".join(" ".join(map(str,row))+"\n" for row in [*shifts,*A])
    s=run([str(exe)],input=inp,text=True,stdout=PIPE,check=True,
          timeout=max(.01,deadline-monotonic())).stdout
    return None if s=="CAP" else [tuple(map(int,line.split())) for line in s.splitlines()]

@lru_cache(None)
def binrow(n,p,a):
    r=n-a*p-3
    assert 0<=r<p-3
    b=[1]
    for i in range(r):
        b.append(-b[-1]*(r-i)*pow(i+1,-1,p)%p)
    return b

def column(n,p,a,k):
    j,i=divmod(k,p)
    b=binrow(n,p,a)
    c=(-1)**j*comb(a,j) if j<=a else 0
    return tuple(c*b[i-t]%p if 0<=i-t<len(b) else 0 for t in range(4))

def residue(n,p,a,z):
    s=[0]*4
    for k in ones(z):
        for t,x in enumerate(column(n,p,a,k)): s[t]+=x
    return tuple(x%p for x in s)

def active(n,E,C,k):
    return n-E<k<E and not C<=k<=n-C

def fresh(E,C,p,a):
    return 2*(max(0,E-a*p)+(max(0,C-p) if a==2 else 0))

P={a:list(reversed(list(primerange(6350//a,8147//a+1)))) for a in (1,2)}

def experiment(n,E,C,exe,deadline):
    ss=[0]
    last=(E,C)
    failed=set()
    steps=0
    while C>3299 or E>6598:
        opts=[]
        for a in (1,2):
            for p in P[a]:
                g=fresh(E,C,p,a)
                if not g or (E,C,p,a) in failed: continue
                if g>60: break
                groups=defaultdict(list)
                for z in ss: groups[residue(n,p,a,z)].append(z)
                opts.append(((1<<(g//2))*len(groups),g,p,a,groups))
                break
        if not opts:
            print(n,"blocked",E,C,len(ss),"last unique",last,flush=True)
            return
        _,g,p,a,groups=min(opts,key=lambda x:(x[0],x[1]))
        E1,C1=min(E,a*p),min(C,p) if a==2 else C
        ks=[k for k in range(n+1) if active(n,E,C,k) and not active(n,E1,C1,k)]
        assert len(ks)==g
        A=[column(n,p,a,k) for k in ks]
        shifts=list(groups)
        try:
            matches=join(exe,p,A,shifts,deadline)
        except TimeoutExpired:
            print(n,"timeout before",p,a,"last unique",last,flush=True)
            return
        if matches is None:
            failed.add((E,C,p,a))
            print(n,"completion cap",p,a,flush=True)
            continue
        out=[]
        for i,m in matches:
            extra=sum(1<<ks[j] for j in ones(m))
            out.extend(extra|z for z in groups[shifts[i]])
        assert 0 in out
        raw=len(out)
        for b in (1,2):
            for q in P[b]:
                if len(out)==1: break
                if (q,b)!=(p,a) and fresh(E,C,q,b) and not fresh(E1,C1,q,b):
                    out=[z for z in out if not any(residue(n,q,b,z))]
        if g>=40 or len(ss)!=1 or len(out)!=1:
            print(n,"prime",p,"a",a,"fresh",g,"old / extensions / retained",
                  len(ss),raw,len(out),flush=True)
        E,C,ss=E1,C1,out
        steps+=1
        if ss==[0]:
            last=E,C
            if steps%30==0: print(n,"unique frontier",last,flush=True)
    print(n,"final E,C",E,C,"states",len(ss),"steps",steps,
          "zero intervals",(0,n-E),(C,n-C),(E,n) if ss==[0] else None,flush=True)
    assert ss==[0]

with TemporaryDirectory() as d:
    src=Path(d)/"join.cpp"; exe=Path(d)/"join"
    src.write_text(cpp)
    run(["g++","-O3","-std=c++17",str(src),"-o",str(exe)],check=True)
    rng=Random(8261)
    for p,g,ns in [(5,11,7),(19,12,16),(4027,8,33),(7,0,9),(31,3,33)]:
        A=[[rng.randrange(p) for t in range(4)] for i in range(g)]
        if g: A[-1]=[0]*4
        vals=[tuple(-sum(A[i][t] for i in ones(z))%p for t in range(4)) for z in range(1<<g)]
        shifts=[rng.choice(vals) for _ in range(ns)]
        expected=sorted((i,z) for i,v in enumerate(shifts) for z,x in enumerate(vals) if x==v)
        assert sorted(join(exe,p,A,shifts,monotonic()+8))==expected
    deadline=monotonic()+255
    experiment(8260,7793,3907,exe,deadline)
    if monotonic()<deadline: experiment(8261,7993,4049,exe,deadline)
```
