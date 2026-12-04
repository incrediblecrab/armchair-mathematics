```python
from ctypes import CDLL, CFUNCTYPE, POINTER, c_int, c_uint64
from itertools import product
from math import comb
from collections import defaultdict, Counter
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from time import monotonic
from sympy import primerange

n,m = 8282,8279
labs = [(a,h,b,c) for a,h,b,c in product(range(2),range(2),(-1,0,1),range(2))
        if all((a ^ (h*i))+b in (0,1) for i in range(2))]
def base(k,L):
    a,h,b,c=L
    if 3*k<n: return a ^ (h*(k&1))
    if 3*(n-k)<n: return (a ^ (h*((k-8273)&1)))+b
    return c
def band(a,b): return ((1<<(b-a+1))-1)<<a
def domain(p):
    a,r=divmod(m,p)
    return sum(band(p*j,p*j+r+3) for j in range(a+1)) if r+4<=p else (1<<(n+1))-1
def inds(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b
def bands(x):
    ans=[]
    for i in inds(x):
        if ans and ans[-1][1]+1==i: ans[-1][1]=i
        else: ans.append([i,i])
    return ans
def pack(v): return sum(t<<(16*i) for i,t in enumerate(v))
def neg(v,p): return tuple(-t%p for t in v)

src=r'''
#include <algorithm>
#include <cstdint>
#include <vector>
using U=uint64_t;
using V=std::vector<U>;
constexpr U rep=0x0001000100010001ULL;
inline U add(U x,U y,int p){
    U z=x+y;
    return z-(((z+(32768-p)*rep)&(rep<<15))>>15)*p;
}
V sub(const U* w,int n,int p){
    V v(1<<n);
    for(int i=0;i<n;++i) for(int j=0;j<(1<<i);++j)
        v[(1<<i)+j]=add(v[j],w[i],p);
    return v;
}
struct E {U s; int i;};
struct Bucket{
    std::vector<E> v;
    std::vector<int> off;
    Bucket(const V& sums,int P):v(sums.size()),off(P+1,0){
        for(U s:sums) ++off[1+(P==1?0:int(s&65535))];
        for(int i=1;i<=P;++i) off[i]+=off[i-1];
        auto at=off;
        for(int i=0;i<(int)sums.size();++i)
            v[at[P==1?0:int(sums[i]&65535)]++]={sums[i],i};
    }
};
inline U hashkey(U x){x^=x>>29; x*=0x9e3779b97f4a7c15ULL; return x^(x>>32);}
struct Node {U s; int word,next;};
extern "C" void solve(int p,int w,const U* weights,int nt,const U* targets,
                      void (*emit)(int,U)){
    int l=w/2,r=w-l,P=l<=20?1:p;
    int b=P==1?l:std::min(l,16),d=P==1?r:std::min(r,16);
    int a=l-b,c=r-d;
    auto A=sub(weights,a,p),C=sub(weights+l,c,p);
    Bucket B(sub(weights+a,b,p),P),D(sub(weights+l+c,d,p),P);
    size_t siz=8;
    while(siz<2*((U(1)<<l)/P+1)) siz*=2;
    std::vector<int> head(siz,-1);
    std::vector<Node> nodes;
    for(int g=0;g<P;++g){
        std::fill(head.begin(),head.end(),-1); nodes.clear();
        for(int i=0;i<(int)A.size();++i){
            int h=P==1?0:g-int(A[i]&65535); if(h<0) h+=p;
            for(int j=B.off[h];j<B.off[h+1];++j){
                auto e=B.v[j]; U s=add(A[i],e.s,p);
                int ix=hashkey(s)&(siz-1), prev=head[ix];
                head[ix]=nodes.size(); nodes.push_back({s,i|(e.i<<a),prev});
            }
        }
        if(nodes.empty()) continue;
        for(int t=0;t<nt;++t) for(int i=0;i<(int)C.size();++i){
            U z=add(targets[t],C[i],p);
            int h=P==1?0:g-int(z&65535); if(h<0) h+=p;
            for(int j=D.off[h];j<D.off[h+1];++j){
                auto e=D.v[j]; U s=add(z,e.s,p);
                for(int ix=head[hashkey(s)&(siz-1)];ix!=-1;ix=nodes[ix].next)
                    if(nodes[ix].s==s)
                        emit(t,U(nodes[ix].word)|(U(i)<<l)|(U(e.i)<<(l+c)));
            }
        }
    }
}
'''
CALL=CFUNCTYPE(None,c_int,c_uint64)
def join(p,dm,known,states):
    a,r=divmod(m,p)
    row=[0]*(n+4)
    binom=1
    for i in range(r+1):
        for j in range(a+1):
            row[p*j+i]=(-1)**(a-j+r-i)*comb(a,j)*binom%p
        if i<r: binom=binom*(r-i)*pow(i+1,-1,p)%p
    new=list(inds(dm&~known))
    w=len(new)
    assert w<=62 and new==[n-k for k in new[::-1]]
    cols=[tuple(row[k-u] for u in range(4)) for k in new]
    total=tuple(sum(v[u] for v in cols)%p for u in range(4))
    assert total==neg(total[::-1],p)
    old=list(inds(dm&known))
    baset={}
    template={}
    for L in labs:
        occ=[k for k in old if base(k,L)]
        baset[L]=tuple(-sum(row[k-u] for k in occ) for u in range(4))
        template[L]=sum(base(k,L)<<i for i,k in enumerate(new))
    groups=defaultdict(list)
    for L,de in states:
        v=list(baset[L])
        for k in de:
            sign=2*base(k,L)-1
            for u in range(4): v[u]+=sign*row[k-u]
        orig=tuple(x%p for x in v)
        orbit=[]
        for rev in (0,1):
            t=neg(orig[::-1],p) if rev else orig
            orbit.extend([(t,rev,0),(tuple((s-x)%p for s,x in zip(total,t)),rev,1)])
        t,rev,inv=min(orbit)
        groups[t].append((L,de,rev,inv))
    targets=list(groups)
    ww=[pack(v if i<w//2 else neg(v,p)) for i,v in enumerate(cols)]
    found=[[] for _ in targets]
    callback=CALL(lambda t,z:found[t].append(z))
    solver(p,w,(c_uint64*w)(*ww),len(targets),
           (c_uint64*len(targets))(*(pack(t) for t in targets)),callback)
    after=[]
    for t,words in zip(targets,found):
        for z in words:
            zr=int(f'{z:0{w}b}'[::-1],2) if w else 0
            for L,de,rev,inv in groups[t]:
                word=(zr if rev else z)^(((1<<w)-1)*inv)
                flips=word^template[L]
                after.append((L,de|frozenset(new[i] for i in inds(flips))))
                # Check raw columns on all nontrivial returned assignments,
                # independently of the packed representation / orbit convention.
                if (flips or de) and len(after)<=24:
                    for u in range(4):
                        s=-baset[L][u]+sum((1-2*base(k,L))*row[k-u] for k in de)
                        assert (s+sum(cols[i][u] for i in inds(word)))%p==0
    return after,len(targets)

known=band(0,289)|band(4001,4281)|band(7993,8282)
states=[(L,frozenset()) for L in labs]
ps={int(p):domain(int(p)) for p in primerange(2900,8237) if p<4127 or p>4140}
ps={p:d for p,d in ps.items() if d&~known}
start=monotonic()
with TemporaryDirectory() as tmp:
    path=Path(tmp)
    (path/'j.cc').write_text(src)
    run(['c++','-std=c++17','-O3','-shared','-fPIC',str(path/'j.cc'),'-o',str(path/'j.so')],check=True)
    lib=CDLL(str(path/'j.so'))
    solver=lib.solve
    solver.argtypes=[c_int,c_int,POINTER(c_uint64),c_int,POINTER(c_uint64),CALL]
    solver.restype=None
    steps=0
    while ps:
        p=min(ps,key=lambda q:((ps[q]&~known).bit_count(),-q))
        dm=ps[p]
        w=(dm&~known).bit_count()
        if (p==6917 or monotonic()-start>175) and all(not d for _,d in states):
            print("stopping before",p,w,flush=True)
            break
        if w>=52 or (len(states)>1000 and w>=30):
            print("starting",p,w,"parents",len(states),flush=True)
        before=len(states)
        states,nt=join(p,dm,known,states)
        known|=ps.pop(p)
        steps+=1
        if w>=36 or before!=len(states) or steps%25==0:
            print("step",steps,p,w,"targets",nt,"states",len(states),"off-base",
                  sum(bool(d) for _,d in states),"seconds",round(monotonic()-start,1),flush=True)
        if all(not d for _,d in states) and (before>1000 or w>=52):
            print("clean checkpoint:",bands(known),flush=True)
print("domain:",bands(known),"per-label:",sorted(Counter(L for L,_ in states).items()))
print("non-base examples:",[(L,sorted(d)) for L,d in states if d][:8])
```
