```python
from collections import Counter, defaultdict
from ctypes import CFUNCTYPE, POINTER, c_int, c_uint64, CDLL
from itertools import product
from math import comb
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
from time import monotonic
from sympy import primerange

# Exact four-row MITM. Bucket the first residue to keep memory bounded.
src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <vector>
using U=uint64_t;
using V=std::vector<U>;
static constexpr U rep=0x0001000100010001ULL, flag=rep<<15;
static U add(U x,U y,int p){
    U z=x+y;
    return z-(((z+(32768-p)*rep)&flag)>>15)*p;
}
static V subsets(const U* w,int n,int p){
    V v(1<<n);
    for(int i=0;i<n;++i)
        for(int j=0;j<(1<<i);++j) v[(1<<i)+j]=add(v[j],w[i],p);
    return v;
}
struct E {U s; int i;};
struct Buckets {
    std::vector<E> v;
    std::vector<int> off;
    Buckets(const V& sums,int P):v(sums.size()),off(P+1,0){
        for(U s:sums) ++off[1+(P==1?0:int(s&65535))];
        for(int i=1;i<=P;++i) off[i]+=off[i-1];
        auto at=off;
        for(int i=0;i<(int)sums.size();++i)
            v[at[P==1?0:int(sums[i]&65535)]++]={sums[i],i};
    }
};
static U hashkey(U x){
    x^=x>>29; x*=0x9e3779b97f4a7c15ULL; return x^(x>>32);
}
struct Node {U s; int word,next;};
extern "C" void solve(int p,int w,const U* weights,int nt,const U* targets,
                      void (*emit)(int,U)){
    int l=w/2,r=w-l,P=l<=17?1:p;
    int b=P==1?l:std::min(l,15), d=P==1?r:std::min(r,15);
    int a=l-b,c=r-d;
    auto A=subsets(weights,a,p),C=subsets(weights+l,c,p);
    Buckets B(subsets(weights+a,b,p),P),D(subsets(weights+l+c,d,p),P);
    size_t siz=8;
    while(siz<2*((U(1)<<l)/P+1)) siz*=2;
    std::vector<int> head(siz,-1);
    std::vector<Node> nodes;
    for(int g=0;g<P;++g){
        std::fill(head.begin(),head.end(),-1);
        nodes.clear();
        for(int i=0;i<(int)A.size();++i){
            int h=P==1?0:g-int(A[i]&65535);
            if(h<0) h+=p;
            for(int j=B.off[h];j<B.off[h+1];++j){
                auto e=B.v[j]; U s=add(A[i],e.s,p);
                int ix=hashkey(s)&(siz-1), prev=head[ix];
                head[ix]=nodes.size();
                nodes.push_back({s,i|(e.i<<a),prev});
            }
        }
        if(nodes.empty()) continue;
        for(int t=0;t<nt;++t) for(int i=0;i<(int)C.size();++i){
            U z=add(targets[t],C[i],p);
            int h=P==1?0:g-int(z&65535);
            if(h<0) h+=p;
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

n, m = 8282, 8279
labs = [(a,h,b,c) for a,h,b,c in product(range(2),range(2),(-1,0,1),range(2))
        if all((a ^ (h*i))+b in (0,1) for i in range(2))]
def base(k,lab):
    a,h,b,c = lab
    if 3*k<n: return a ^ (h*(k%2))
    if 3*(n-k)<n: return (a ^ (h*((k-8273)%2))) + b
    return c

def band(start,size): return ((1<<size)-1)<<start
def domain(p):
    a,r = divmod(m,p)
    v = 0
    for j in range(a+1): v |= band(j*p,r+4)
    return v
def indices(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length()-1
        mask ^= low
def pack(v):
    return sum(x << (16*u) for u,x in enumerate(v))
def reflect_word(word,w):
    return int(format(word,'0%db'%w)[::-1],2) if w else 0

def advance(p,dm,states,known):
    a,r = divmod(m,p)
    coeff = [1]
    for i in range(r):
        coeff.append(coeff[-1]*(r-i)*pow(i+1,-1,p)%p)
    row = [0]*(n+4)
    for j in range(a+1):
        for i in range(r+1):
            row[j*p+i] = (-1)**(a-j+r-i)*comb(a,j)*coeff[i]%p
    def col(k): return tuple(row[k-u] for u in range(4))
    old = list(indices(dm&known))
    new = list(indices(dm&~known))
    w = len(new)
    assert new == [n-k for k in reversed(new)]
    cols = list(map(col,new))
    total = tuple(sum(v[u] for v in cols)%p for u in range(4))
    assert total == tuple(-x%p for x in total[::-1])
    targets = defaultdict(list)
    bt = {}
    for lab,delta in states:
        if lab not in bt:
            occ = [k for k in old if base(k,lab)]
            bt[lab] = tuple(-sum(row[k-u] for k in occ) for u in range(4))
        v = list(bt[lab])
        for k in delta:
            sign = 2*base(k,lab)-1
            for u in range(4): v[u] += sign*row[k-u]
        orig = tuple(x%p for x in v)
        orbit = []
        for refl,flip in product(range(2),repeat=2):
            t = tuple(-x%p for x in orig[::-1]) if refl else orig
            if flip: t = tuple((s-x)%p for s,x in zip(total,t))
            orbit.append((t,refl,flip))
        canon,refl,flip = min(orbit)
        targets[canon].append((lab,delta,refl,flip))
    ts = list(targets)
    weights = [pack(v if j<w//2 else tuple(-x%p for x in v))
               for j,v in enumerate(cols)]
    found = [[] for _ in ts]
    cb = CALLBACK(lambda t,z: found[t].append(z))
    solver(p,w,(c_uint64*w)(*weights),len(ts),
           (c_uint64*len(ts))(*(pack(t) for t in ts)),cb)
    after = []
    for t,words in zip(ts,found):
        for z in words:
            for lab,delta,refl,flip in targets[t]:
                word = reflect_word(z,w) if refl else z
                if flip: word ^= (1<<w)-1
                dev = frozenset(k for j,k in enumerate(new) if (word>>j)&1 != base(k,lab))
                after.append((lab,delta|dev))
    return after,len(ts)

known = band(0,137)|band(4073,137)|band(8146,137)
states = [(lab,frozenset()) for lab in labs]
ps = {int(p):domain(int(p)) for p in primerange(2900,8237)
      if p<4127 or 4140<p}
# Rows wholly inside the checkpoint need not be imposed again. Ignoring
# any redundant row can only enlarge the search, never invalidate exclusion.
ps = {p:d for p,d in ps.items() if d & ~known}
CALLBACK = CFUNCTYPE(None,c_int,c_uint64)
start = monotonic()
with TemporaryDirectory() as tmp:
    path = Path(tmp)
    (path/'rows.cc').write_text(src)
    run(['c++','-std=c++17','-O3','-shared','-fPIC',str(path/'rows.cc'),
         '-o',str(path/'rows.so')],check=True)
    lib = CDLL(str(path/'rows.so'))
    solver = lib.solve
    solver.argtypes = [c_int,c_int,POINTER(c_uint64),c_int,POINTER(c_uint64),CALLBACK]
    solver.restype = None
    steps = 0
    while ps:
        p = min(ps,key=lambda q:((ps[q]&~known).bit_count(),-q))
        dm = ps[p]
        w = (dm&~known).bit_count()
        if w>50 or (monotonic()-start>210 and all(not d for _,d in states)):
            print("next prime",p,"width",w,flush=True)
            break
        before = len(states)
        states,nt = advance(p,dm,states,known)
        known |= ps.pop(p)
        steps += 1
        if w>=36 or len(states)!=before or steps%20==0:
            print("step",steps,"p",p,"w",w,"target orbits",nt,"states",len(states),
                  "off-base",sum(bool(d) for _,d in states),"s",round(monotonic()-start,1),
                  flush=True)
runs = []
for k in indices(known):
    if runs and runs[-1][1]+1==k: runs[-1][1]=k
    else: runs.append([k,k])
print("domain",runs,"counts",sorted(Counter(l for l,_ in states).items()))
print("deviations",[(l,sorted(d)) for l,d in states if d][:16])
```
