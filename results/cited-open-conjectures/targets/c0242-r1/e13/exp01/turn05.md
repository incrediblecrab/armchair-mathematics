```python
from fractions import Fraction
from math import comb
from pathlib import Path
from subprocess import run, TimeoutExpired
from tempfile import TemporaryDirectory
from time import monotonic
from sympy import primerange

deadline = monotonic() + 278

cpp = r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;
using I=uint32_t;
const U REP=0x0001000100010001ULL, TOP=REP<<15, EMPTY=~U(0);
int p;
U bias;
inline U add4(U a,U b) {
    U z=a+b;
    return z-(((z+bias)&TOP)>>15)*p;
}
U neg4(U a) {
    U z=0;
    for(int s=0;s<4;s++) {
        int v=(a>>(16*s))&65535;
        if(v) z|=U(p-v)<<(16*s);
    }
    return z;
}
vector<U> table(const vector<U>& c,int lo,int hi,bool neg) {
    vector<U> t(size_t(1)<<(hi-lo));
    for(int j=lo;j<hi;j++) {
        size_t b=size_t(1)<<(j-lo);
        U v=neg?neg4(c[j]):c[j];
        for(size_t i=0;i<b;i++) t[b+i]=add4(t[i],v);
    }
    return t;
}
struct Hash {
    vector<U> key;
    vector<I> id;
    size_t mask;
    int shift;
    explicit Hash(size_t count) {
        size_t m=2; int lg=1;
        while(m<count+count/2+2) {m*=2;lg++;}
        mask=m-1;shift=64-lg;
        key.assign(m,EMPTY);id.resize(m);
    }
    inline size_t slot(U x) const {
        return ((x^(x>>27))*0x9e3779b97f4a7c15ULL)>>shift;
    }
    inline void insert(U z,I m) {
        size_t i=slot(z);
        while(key[i]!=EMPTY) i=(i+1)&mask;
        key[i]=z;id[i]=m;
    }
    inline void query(U z,size_t g,I rm,int l) const {
        size_t i=slot(z);
        while(key[i]!=EMPTY) {
            if(key[i]==z) cout<<g<<" "<<(U(id[i])|(U(rm)<<l))<<"\n";
            i=(i+1)&mask;
        }
    }
};
struct E { U z; I m; };
struct Group {
    vector<int> at;
    vector<E> e;
    Group(const vector<U>& t,int shift):at(p+1),e(t.size()) {
        for(U z:t) ++at[(z&65535)+1];
        for(int j=0;j<p;j++) at[j+1]+=at[j];
        auto pos=at;
        for(I j=0;j<t.size();j++) e[pos[t[j]&65535]++]={t[j],j<<shift};
    }
};
template<class F> void pairs(const Group& a,const Group& b,int residue,F f) {
    for(int u=0,v=residue;u<p;u++) {
        for(int i=a.at[u];i<a.at[u+1];i++) {
            E x=a.e[i];
            for(int j=b.at[v];j<b.at[v+1];j++) {
                E y=b.e[j];
                f(add4(x.z,y.z),x.m|y.m);
            }
        }
        if(--v<0) v=p-1;
    }
}
int main() {
    ios::sync_with_stdio(false);cin.tie(nullptr);
    int d,ng;
    cin>>p>>d>>ng;
    assert(p<16384 && 0<=d && d<=60 && ng>0);
    bias=U(32768-p)*REP;
    vector<U> c(d),off(ng);
    for(U& v:c) cin>>v;
    for(U& v:off) cin>>v;
    assert(cin);
    int l=d/2;
    if(d<=38) {
        if(ng>100 && d>=24) l=min(21,l+2);
        auto left=table(c,0,l,false),right=table(c,l,d,true);
        Hash H(left.size());
        for(I i=0;i<left.size();i++) H.insert(left[i],i);
        for(int g=0;g<ng;g++) for(I j=0;j<right.size();j++)
            H.query(add4(off[g],right[j]),g,j,l);
    } else {
        int h=l/2,b=(d-l)/2;
        Group X(table(c,0,h,false),0),Y(table(c,h,l,false),h);
        Group V(table(c,l,l+b,true),0),W(table(c,l+b,d,true),b);
        size_t mx=0;
        for(int k=0;k<p;k++) {
            size_t count=0;
            for(int u=0,v=k;u<p;u++) {
                count+=size_t(X.at[u+1]-X.at[u])*(Y.at[v+1]-Y.at[v]);
                if(--v<0) v=p-1;
            }
            mx=max(mx,count);
        }
        Hash H(mx);
        for(int k=0;k<p;k++) {
            fill(H.key.begin(),H.key.end(),EMPTY);
            pairs(X,Y,k,[&](U z,I i){H.insert(z,i);});
            for(int g=0;g<ng;g++) {
                int t=k-int(off[g]&65535);
                if(t<0) t+=p;
                if(off[g]==0)
                    pairs(V,W,t,[&](U z,I j){H.query(z,g,j,l);});
                else
                    pairs(V,W,t,[&](U z,I j){H.query(add4(z,off[g]),g,j,l);});
            }
        }
    }
}
'''

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def span(a,b):
    return ((1 << (b-a+1))-1) << a

def schedule(n):
    K = span(0,n-8147) | span(8147,n) | span(4111,n-4111)
    todo = {}
    for q in primerange(3001,8147):
        p = int(q)
        a,r = divmod(n-3,p)
        if p not in (4129,4127,4111) and a in (1,2) and r+3<p:
            todo[p] = sum(span(j*p,j*p+r+3) for j in range(a+1))
    while todo:
        p = min(todo,key=lambda q: ((todo[q] & ~K).bit_count(),-q))
        A = todo.pop(p)
        yield p,A,K
        K |= A

def constraints(n):
    out = []
    for h,p in ((8,1033),(2,4133)):
        for s in range(n-h*p+1):
            idx = [s+j*p for j in range(h+1)]
            T = sum(1<<k for k in idx)
            choices = []
            for w in range(1<<(h+1)):
                if sum((-1)**j*comb(h,j) for j in bits(w)) % p == 0:
                    choices.append(sum(1<<idx[j] for j in bits(w)))
            out.append((T,choices))
    return out

def join(exe,n,p,A,K,pp,tests):
    fresh = list(bits(A & ~K))
    if not fresh and pp == [0]:
        return 1,[0]
    a,r = divmod(n-3,p)
    c = [1]
    for j in range(1,r+1):
        c.append(-c[-1]*(r-j+1)*pow(j,-1,p) % p)
    cols = {}
    def col(k):
        if k not in cols:
            h,t = divmod(k,p)
            f = (-1)**h*comb(a,h)
            cols[k] = tuple(f*c[t-s] % p if 0<=t-s<=r else 0 for s in range(4))
        return cols[k]
    def pack(v):
        return sum((z%p) << (16*s) for s,z in enumerate(v))
    offsets = []
    for parent in pp:
        v = [0]*4
        for k in bits(parent & A):
            for s,z in enumerate(col(k)):
                v[s] -= z
        offsets.append(pack(v))
    data = [p,len(fresh),len(pp),*(pack(col(k)) for k in fresh),*offsets]
    result = run([exe],input=" ".join(map(str,data)),capture_output=True,text=True,
                 check=True,timeout=max(0.01,deadline-monotonic()))
    projections = [(T & (K|A),{y & (K|A) for y in choices}) for T,choices in tests]
    raw,out = 0,[]
    for row in result.stdout.splitlines():
        g,m = map(int,row.split())
        assert 0<=g<len(pp) and m < (1<<len(fresh))
        x = pp[g] | sum(1<<fresh[j] for j in bits(m))
        sums = [0]*4
        for k in bits(x & A):
            for s,z in enumerate(col(k)):
                sums[s] += z
        assert all(z%p==0 for z in sums)
        raw += 1
        if all((x&T) in good for T,good in projections):
            out.append(x)
    assert len(set(out))==len(out)
    return raw,out

def audit_extensions(n,pp):
    row = [1]
    for k in range(n):
        row.append(-row[-1]*(n-k)//(k+1))
    hits = 0
    for x in pp:
        if not x:
            continue
        idx = list(bits(x))
        M = [sum(row[k]*(n-2*k)**j for k in idx) for j in range(4)]
        if M == [0]*4:
            print("COUNTEREXAMPLE",n,"support",idx,"integer M",M,flush=True)
            hits += 1
    print(n,"integer certificates among nonconstant zero extensions",hits,flush=True)

def sieve(exe,n,start,after):
    # Turn 3 had one zero parent immediately before 3889 on 8266,
    # and one zero survivor immediately after 7759 on 8267.
    pp = [0]
    tests = constraints(n)
    live = False
    closed_stage = False
    portable = None
    C = span(3137,n-3137)
    N = n if n%2 else n-1
    q = Fraction(3136,N-3136+1)
    B = q/(1-q*q)+2*q*(1+q*q)/((N-6272)*(1-q*q)**2)
    assert B<1
    print(n,"odd prefix",N,"B",B,flush=True)
    for p,A,K in schedule(n):
        if not live:
            if p!=start:
                continue
            live=True
            if after:
                portable=(p,[[]])
                continue
        d = (A & ~K).bit_count()
        if d>60 or monotonic()>=deadline:
            print(n,"not run",p,"free",d,"last portable state",portable,flush=True)
            return
        prev=len(pp)
        try:
            raw,out=join(exe,n,p,A,K,pp,tests)
        except TimeoutExpired:
            print(n,"unfinished",p,"last portable (after prime, supports)",portable,flush=True)
            return
        spaced=len(out)
        if not closed_stage:
            assert 0 in out
        if p==3137:
            closed_stage=True
            assert C & ~(K|A)==0
        closed=0
        if closed_stage:
            remaining = [x for x in out if (x&C) not in (0,C)]
            closed=len(out)-len(remaining)
            if closed:
                print(n,p,"constant-block branches",closed,
                      "all-assigned-bits-zero branches",sum(x==0 for x in out),flush=True)
            out=remaining
        pp=out
        if len(pp)<=8 and sum(x.bit_count() for x in pp)<=384:
            portable=(p,[list(bits(x)) for x in pp])
        if d>=42 or raw!=1 or prev!=1 or closed_stage or p==7759:
            print(n,p,"free",d,"parents",prev,"mod",raw,"spaced",spaced,
                  "closed",closed,"remain",len(pp),flush=True)
        if not pp:
            print(n,"EXHAUSTED; no nonconstant profile with deficit >= 4",flush=True)
            return
        if p==3121:
            audit_extensions(n,pp)
    print(n,"schedule exhausted with unresolved partial branches",len(pp),flush=True)

with TemporaryDirectory(prefix="finite-difference-",dir=".") as tmp:
    exe = str((Path(tmp)/"join").resolve())
    run(["g++","-std=c++17","-O3","-march=native","-x","c++","-","-o",exe],
        input=cpp,text=True,check=True)
    sieve(exe,8266,3889,False)
    if monotonic()<deadline:
        sieve(exe,8267,7759,True)
```
