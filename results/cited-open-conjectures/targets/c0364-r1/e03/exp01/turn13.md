```python
import ctypes as C, ctypes.util as U, subprocess, tempfile, shutil, time
from pathlib import Path
from itertools import combinations
from functools import reduce, lru_cache
from collections import Counter
from math import gcd

@lru_cache(None)
def LR(la,mu,nu):
    n=len(la)
    if sum(la)+sum(mu)!=sum(nu) or any(x>y for x,y in zip(la,nu)): return 0
    @lru_cache(None)
    def row(i,u,prev):
        if i==n: return int(u==mu)
        w=nu[i]-la[i]; gap=la[i-1]-la[i] if i else w
        cnt=[0]*n
        def letters(j,left,upper):
            if j>i:
                return 0 if left else row(i+1,tuple(a+b for a,b in zip(u,cnt)),tuple(cnt))
            hi=min(left,mu[j]-u[j],upper-(w-left))
            if j: hi=min(hi,u[j-1]-u[j])
            ans=0
            for cnt[j] in range(left if j==i else 0,hi+1):
                ans+=letters(j+1,left-cnt[j],upper+prev[j])
            cnt[j]=0
            return ans
        return letters(0,w,gap)
    return row(0,(0,)*n,(0,)*n)

@lru_cache(None)
def horn(n):
    rows=[]
    for r in range(1,n):
        ss=list(combinations(range(n),r))
        ps={t:tuple(a-i for i,a in reversed(list(enumerate(t)))) for t in ss}
        for a in ss:
            for b in ss:
                for c in ss:
                    if LR(ps[a],ps[b],ps[c])==1:
                        rows.append(tuple(n*sum(i<h for i in q)-r*h
                                          for q in (a,b,tuple(n-1-i for i in c)) for h in range(1,n)))
    return rows

P,I=C.c_void_p,C.c_int
lib=C.CDLL(U.find_library("isl"))
def bind(n,r,*a):
    f=getattr(lib,"isl_"+n); f.restype=r; f.argtypes=list(a); return f
ctx=bind("ctx_alloc",P)()
br=bind("basic_set_read_from_str",P,P,C.c_char_p)
red=bind("basic_set_remove_redundancies",P,P)
im=bind("basic_set_inequalities_matrix",P,P,I,I,I,I,I)
nr=bind("mat_rows",I,P); nc=bind("mat_cols",I,P)
ve=bind("mat_get_element_val",P,P,I,I); vs=bind("val_to_str",P,P)
vf=bind("val_free",P,P); mf=bind("mat_free",P,P); bf=bind("basic_set_free",P,P)
free=C.CDLL(None).free; free.argtypes=[P]; free.restype=None
def iv(v):
    assert v
    s=vs(v); assert s
    try: return int(C.string_at(s))
    finally: free(s); vf(v)
def prim(r):
    g=reduce(gcd,r,0) or 1
    return tuple(x//g for x in r)
def facets(n,T):
    ix=[(n-1)*j+i-1 for j,s in enumerate(T) for i in s]; k=len(ix)
    H={prim(tuple(r[i] for i in ix)) for r in horn(n)}
    assert (0,)*k not in H
    H.update(tuple(int(i==j) for j in range(k)) for i in range(k))
    def ex(r): return '('+' + '.join('%d*x%d'%(a,i) for i,a in enumerate(r) if a)+')'
    text='{ rat: ['+','.join('x%d'%i for i in range(k))+'] : '+' and '.join(ex(r)+'>=0' for r in sorted(H))+' }'
    b=red(br(ctx,text.encode())); assert b
    m=im(b,0,1,2,3,4); assert m and nc(m)==k+1
    A=sorted(set(prim(tuple(iv(ve(m,i,j+1)) for j in range(k))) for i in range(nr(m))))
    mf(m); bf(b); return A

# Truncated dual Hilbert basis algorithm. Homogenizing coordinate t=0
# gives the boundary semigroup; t=1 gives the interior module. A pair
# of opposite signs is completed unless its sum already has a reducer
# on that side. No sum of degree t>=2 can contribute to degree 0 or 1.
cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <unordered_set>
#include <vector>
using namespace std;
using K=array<int,17>;
struct Hash {
    size_t operator()(const K& x)const {
        uint64_t h=1469598103934665603ULL;
        for(int a:x) h=(h^uint32_t(a))*1099511628211ULL;
        return h;
    }
};
struct V { K x{}; vector<int> h; int degree=0; uint64_t mask=0; };
int n,k,m; K weight{},y{};
vector<V> B;
int dot(const K&a,const K&b){
    long long t=0;
    for(int i=0;i<=k;i++) t+=1LL*a[i]*b[i];
    assert(t>=-100000000 && t<=100000000);
    return int(t);
}
void mask(V& a){
    a.mask=0;
    for(size_t j=0;j<a.h.size() && j<64;j++)
        if(a.h[j]!=0) a.mask|=1ULL<<j;
}
void initial(int i,int left,int t){
    if(i<=k){
        for(int a=0;a<=left;a++){ y[i]=a; initial(i+1,left-a,t); }
        return;
    }
    if(left) return;
    V v; v.x[0]=t; v.degree=t; v.h.push_back(t);
    for(int j=1;j<=k;j++){
        v.x[j]=t+y[j]; v.h.push_back(y[j]); v.degree+=v.x[j];
    }
    if(dot(weight,v.x)%n) return;
    for(auto& u:B){
        if(u.x[0]) break;
        bool ok=true;
        for(int j=1;j<=k;j++) if(u.x[j]>y[j]){ok=false;break;}
        if(ok) return;
    }
    mask(v); B.push_back(std::move(v));
}
bool le(const V&a,const V&b,int sg){
    if(a.degree>b.degree || (a.mask & ~b.mask) || sg*a.h.back()>sg*b.h.back()) return false;
    for(size_t j=0;j+1<a.h.size();j++) if(a.h[j]>b.h[j]) return false;
    return true;
}
void cut(const K&r){
    vector<int> pos,neg,zero;
    auto reg=[&](size_t i){
        int a=B[i].h.back();
        (a>0?pos:a<0?neg:zero).push_back(int(i));
    };
    for(size_t i=0;i<B.size();i++){
        B[i].h.push_back(dot(B[i].x,r)); mask(B[i]); reg(i);
    }
    unordered_set<K,Hash> seen;
    auto reduced=[&](const V&v,const vector<int>&ids,int sg){
        for(int j:ids) if(le(B[j],v,sg)) return true;
        return false;
    };
    for(size_t i=0;i<B.size();i++){
        int a=B[i].h.back(); if(!a) continue;
        // Indices, not references: the completion may grow the pools.
        size_t lim=a>0?neg.size():pos.size();
        for(size_t h=0;h<lim;h++){
            int j=a>0?neg[h]:pos[h]; if(size_t(j)>=i) break;
            if(B[i].x[0]+B[j].x[0]>1) continue;
            V z;
            for(int u=0;u<=k;u++) z.x[u]=B[i].x[u]+B[j].x[u];
            if(seen.size()>220000) seen.clear();
            if(!seen.insert(z.x).second) continue;
            z.degree=B[i].degree+B[j].degree; assert(z.degree<1000000);
            z.h.resize(B[i].h.size());
            for(size_t u=0;u<z.h.size();u++) z.h[u]=B[i].h[u]+B[j].h[u];
            int b=z.h.back(),sg=b<0?-1:1;
            mask(z);
            if(reduced(z,zero,sg) || (b && reduced(z,b>0?pos:neg,sg))) continue;
            B.push_back(std::move(z)); reg(B.size()-1);
        }
    }
    vector<int> ix=zero; ix.insert(ix.end(),pos.begin(),pos.end());
    sort(ix.begin(),ix.end(),[](int a,int b){return B[a].degree<B[b].degree;});
    vector<V> out;
    for(int i:ix){
        bool erase=false;
        for(auto& u:out) if(le(u,B[i],1)){erase=true;break;}
        if(!erase) out.push_back(std::move(B[i]));
    }
    B.swap(out);
}
int main(){
    cin>>n>>k>>m; assert(0<k && k<=16);
    for(int i=1;i<=k;i++) cin>>weight[i];
    vector<K> A(m);
    for(auto&r:A) for(int j=0;j<=k;j++) cin>>r[j];
    for(int s=1;s<=n;s++) initial(1,s,0);
    for(int s=0;s<n;s++) initial(1,s,1);
    while(!A.empty()){
        long long best=numeric_limits<long long>::max(); int q=-1;
        for(size_t j=0;j<A.size();j++){
            long long p[2]={},m[2]={};
            for(auto& u:B){
                int a=dot(u.x,A[j]); if(a>0) p[u.x[0]]++; if(a<0) m[u.x[0]]++;
            }
            long long cost=p[0]*(m[0]+m[1])+p[1]*m[0];
            if(cost<best){best=cost;q=int(j);}
        }
        cut(A[q]); A.erase(A.begin()+q);
        if(A.size()%10==0) cerr<<"remaining "<<A.size()<<" basis "<<B.size()<<"\n";
    }
    int z=0;
    for(auto& u:B){
        if(!u.x[0]){z++;continue;}
        for(int j=1;j<=k;j++) cout<<u.x[j]<<(j==k?'\n':' ');
    }
    cerr<<"degree zero basis "<<z<<"\n";
}
'''
def triple(n,T,x):
    it=iter(x)
    a,b,c=[tuple(sum(v for h,v in hv if i<h) for i in range(n))
           for hv in [[(h,next(it)) for h in s] for s in T]]
    t,r=divmod(sum(a+b+c),n); assert not r
    return a,b,tuple(t-z for z in reversed(c))

start=time.monotonic()
cases=[(4,("123","123","123")),(5,("123","1234","1234")),
       (5,("124","1234","1234")),(5,("1234","1234","1234"))]
with tempfile.TemporaryDirectory() as tmp:
    src=Path(tmp)/"dual.cpp"; exe=Path(tmp)/"dual"; src.write_text(cpp)
    cc=shutil.which("g++") or shutil.which("clang++")
    assert cc,"no local C++ compiler"
    subprocess.run([cc,"-std=c++17","-O3",str(src),"-o",str(exe)],check=True)
    for n,code in cases:
        T=tuple(tuple(map(int,s)) for s in code); h=sum(T,()); k=len(h)
        A=facets(n,T); g=reduce(gcd,h,n)
        cuts=[]
        for r in A:
            if min(r)>=0: continue
            step=reduce(gcd,[n*v for v in r]+[h[i]*r[j]-h[j]*r[i] for j in range(k) for i in range(j)],0)//g
            assert step>0
            cuts.append((-step,)+r)
        data='\n'.join(' '.join(map(str,row)) for row in [(n,k,len(cuts)),h]+cuts)+'\n'
        try:
            t=time.monotonic()
            run=subprocess.run([str(exe)],input=data,text=True,capture_output=True,
                               timeout=min(93,max(1,278-(t-start))),check=True)
        except subprocess.TimeoutExpired as e:
            print(n,code,"unfinished",str(e.stderr)[-230:],flush=True); continue
        X=[tuple(map(int,line.split())) for line in run.stdout.splitlines()]
        assert X and len(X)==len(set(X))
        w=[tuple(sum(a*b for a,b in zip(r,x)) for r in A) for x in X]
        assert all(min(y)>0 for y in w)
        assert not any(i!=j and all(a<=b for a,b in zip(y,z))
                       for i,y in enumerate(w) for j,z in enumerate(w))
        freq=Counter(LR(*triple(n,T,x)) for x in X)
        if n==4: assert freq=={4:21},freq
        f=min(freq); x=next(x for x in X if LR(*triple(n,T,x))==f)
        print(n,code,"complete",len(X),"generator histogram",sorted(freq.items()),
              "minimum at",x,triple(n,T,x),"seconds",round(time.monotonic()-t,2),
              run.stderr.splitlines()[-1],flush=True)
        for x in X:
            if LR(*triple(n,T,x))<=3:
                abc=triple(n,T,x)
                print("CANDIDATE",abc,"F(1),F(2)",LR(*abc),LR(*(tuple(2*i for i in a) for a in abc)),flush=True)
```
