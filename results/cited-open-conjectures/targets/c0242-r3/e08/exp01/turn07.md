```python
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import subprocess
import numpy as np
from sympy import primerange

n = 8276
def interval(a,b):
    return ((1 << (b-a+1))-1) << a

Z = (interval(0,487) | interval(3907,4369) | interval(7789,n)
     | (1<<2069) | (1<<6207))
P = set(map(int,primerange(3299,3907))) | set(map(int,primerange(6599,7789)))
def scope(p):
    a,r = divmod(n-3,p)
    return sum(interval(j*p,j*p+r+3) for j in range(a+1))
U = {p:scope(p) for p in P}
tables = {}

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m -= b

def blocks(m):
    out=[]
    for k in bits(m):
        if out and k==out[-1][1]+1:
            out[-1]=(out[-1][0],k)
        else:
            out.append((k,k))
    return out

def columns(p,ks):
    a,r=divmod(n-3,p)
    c=[1]
    for i in range(1,r+1):
        c.append(-c[-1]*(r-i+1)*pow(i,-1,p)%p)
    cols={}
    for k in ks:
        j,i=divmod(k,p)
        f=(-1)**j*comb(a,j)
        cols[k]=tuple(f*c[i-t]%p if 0<=i-t<=r else 0 for t in range(4))
    return cols

def pack(v):
    return sum(x<<(16*i) for i,x in enumerate(v))
def scatter(m,K):
    return sum(1<<K[i] for i in bits(m))

# A signature x and its reversal share both a bucket and a canonical hash key.
# Store every mask, including repeated signatures; visit each half-mask once.
cpp = r'''
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U=uint64_t;
struct E{U v;int m,g;};
struct N{U v;int m,next;};
const U one=0x0001000100010001ULL,hi=32768*one;
int p,nb;U bias;
U add(U x,U y){U s=x+y;return s-(((s+bias)&hi)>>15)*p;}
U rev(U x){return (x<<48)|((x&0xffff0000ULL)<<16)|
                          ((x>>16)&0xffff0000ULL)|(x>>48);}
U hashv(U x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;
             x*=0x94d049bb133111ebULL;return x^(x>>31);}
vector<E> groups(const vector<U>& c,int l,int r){
    vector<U> sums(1u<<(r-l));
    for(int j=l;j<r;j++){
        int h=1<<(j-l);
        for(int i=0;i<h;i++)sums[h+i]=add(sums[i],c[j]);
    }
    vector<E> g;g.reserve(sums.size());
    for(int m=0;m<int(sums.size());m++){
        U x=sums[m];g.push_back({x,m<<l,int(((x&65535)+(x>>48))%nb)});
    }
    sort(g.begin(),g.end(),[](E a,E b){return a.g<b.g;});return g;
}
int main(){
    ios::sync_with_stdio(false);int h;cin>>p>>h;
    if(h>30)return 2;
    nb=h<=19?1:p;bias=(32768-p)*one;
    vector<U> c(h);for(U& x:c)cin>>x;
    int cut=min(h/2,11);
    auto A=groups(c,0,cut),B=groups(c,cut,h);
    vector<int> at(nb+1);for(auto d:B)++at[d.g+1];
    for(int i=1;i<=nb;i++)at[i]+=at[i-1];
    size_t sz=16;while(sz<(U(1)<<h)*2/nb)sz*=2;
    vector<int> heads(sz);vector<N> nodes;U seen=0;
    for(int b=0;b<nb;b++){
        fill(heads.begin(),heads.end(),-1);nodes.clear();
        for(const auto& a:A){
            int j=b-a.g;if(j<0)j+=nb;
            for(int t=at[j];t<at[j+1];t++){
                U x=add(a.v,B[t].v),y=rev(x);int m=a.m|B[t].m;
                int s=hashv(min(x,y))&(sz-1);
                for(int k=heads[s];k>=0;k=nodes[k].next)if(nodes[k].v==y)
                    cout<<m<<' '<<nodes[k].m<<'\n'<<nodes[k].m<<' '<<m<<'\n';
                if(x==y)cout<<m<<' '<<m<<'\n';
                int k=nodes.size();nodes.push_back({x,m,heads[s]});heads[s]=k;
            }
        }
        seen+=nodes.size();
    }
    return seen==(U(1)<<h)?0:3;
}
'''

def reflected(p,ks,C,exe,limit):
    K=[k for k in ks if 2*k<n]
    J=[n-k for k in K]
    assert set(K+J)==set(ks)
    assert all(C[j]==tuple(-x%p for x in reversed(C[k])) for k,j in zip(K,J))
    data=f"{p} {len(K)}\n"+" ".join(str(pack(C[k])) for k in K)
    o=subprocess.run([str(exe)],input=data,text=True,capture_output=True,
                     check=True,timeout=limit).stdout
    sol=set()
    for line in o.splitlines():
        l,r=map(int,line.split())
        sol.add(scatter(l,K)|scatter(r,J))
    assert len(sol)==len(o.splitlines())
    return sol

rep=sum(1<<(16*j) for j in range(4))
hi=np.uint64(32768*rep)
def conditioned(p,f,C,q):
    overlap=f&U[q]
    proj={m&overlap for m in tables[q]}
    targets={}
    for m in proj:
        vals=[C[k] for k in bits(m)]
        v=tuple(-sum(col[t] for col in vals)%p for t in range(4))
        targets.setdefault(pack(v),[]).append(m)
    K=list(bits(f&~overlap))
    h=len(K)//2
    bias=np.uint64((32768-p)*rep)
    def add(x,y):
        s=x+y
        return s-(((s+bias)&hi)>>np.uint64(15))*np.uint64(p)
    def sums(vs):
        v=np.empty(1<<len(vs),dtype=np.uint64)
        v[0]=0
        for i,col in enumerate(vs):
            d=1<<i
            v[d:2*d]=add(v[:d],np.uint64(pack(col)))
        return v
    L=sums([C[k] for k in K[:h]])
    order=L.argsort()
    L=L[order]
    R=sums([tuple(-x%p for x in C[k]) for k in K[h:]])
    sol=set()
    for tgt,ms in targets.items():
        rr=add(R,np.uint64(tgt))
        lo=L.searchsorted(rr)
        ok=np.flatnonzero((lo<len(L)) & (L[np.minimum(lo,len(L)-1)]==rr))
        for j in ok:
            for l in order[lo[j]:L.searchsorted(rr[j],side="right")]:
                ext=scatter(int(l)|(int(j)<<h),K)
                sol.update(ext|m for m in ms)
    return sol

def propagate():
    global Z
    changed=True
    while changed:
        changed=False
        for p in list(tables):
            old=tables[p]
            s={m for m in old if not m&Z}
            for q,v in tables.items():
                ov=U[p]&U[q]&~Z
                if p!=q and ov:
                    projections={m&ov for m in v}
                    s={m for m in s if m&ov in projections}
            assert 0 in s
            occupied=0
            for m in s: occupied|=m
            fresh=U[p]&~(Z|occupied)
            changed|=bool(fresh) or len(s)!=len(old)
            Z|=fresh
            if len(s)==1: del tables[p]
            else: tables[p]=s

start=monotonic()
history=[]
with TemporaryDirectory() as td:
    src,exe=Path(td)/"pairs.cpp",Path(td)/"pairs"
    src.write_text(cpp)
    subprocess.run(["c++","-O3","-std=c++17",str(src),"-o",str(exe)],check=True)
    while P and monotonic()-start<225:
        opts=[]
        for p in P:
            f=U[p]&~Z
            u=f.bit_count()
            opts.append((u,-p,0))
            for q,s in tables.items():
                ov=f&U[q]
                if not ov: continue
                e=(f&~ov).bit_count()
                if e<=38:
                    score=e+2*(len({m&ov for m in s})-1).bit_length()+3
                    if score<=52: opts.append((score,-p,q))
        score,mp,q=min(opts) if history else (60,-7759,0)
        if score>60:
            print("frontier:",sorted(opts)[:8])
            break
        p=-mp
        f=U[p]&~Z
        if not f:
            P.remove(p)
            continue
        ks=list(bits(f))
        C=columns(p,ks)
        try:
            s=(conditioned(p,f,C,q) if q else
               reflected(p,ks,C,exe,max(1,260-(monotonic()-start))))
        except subprocess.TimeoutExpired:
            print("unfinished prime:",p,"free layers:",len(ks),flush=True)
            break
        assert 0 in s
        assert all(all(sum(C[k][t] for k in bits(m))%p==0 for t in range(4)) for m in s)
        tables[p]=s
        P.remove(p)
        before=Z.bit_count()
        propagate()
        rec=(p,len(ks),q,len(s),Z.bit_count()-before)
        history.append(rec)
        if len(ks)>=42 or len(s)>1 or q:
            print("prime, free, conditioning prime, lifts, new zeros:",rec,flush=True)
print("completed joins:",len(history))
print("certified zero blocks:",blocks(Z))
print("remaining local tables:",[(p,len(s)) for p,s in tables.items()])
print("next unconditional joins:",sorted(((U[p]&~Z).bit_count(),p) for p in P if U[p]&~Z)[:10])
```
