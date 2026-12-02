```python
import subprocess, tempfile, shutil, time
from pathlib import Path
from itertools import permutations
from functools import lru_cache
from collections import Counter

# Compute a generating set once in the normalized *hive* lattice.
# Saturation makes its boundary projection surjective on integral feasible
# boundaries. A wall face then inherits exactly the generators on that face.
cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <unordered_set>
#include <vector>
using namespace std;
using K=array<int,26>;
struct Hash {
    size_t operator()(const K& x)const {
        uint64_t h=1469598103934665603ULL;
        for(int a:x) h=(h^uint32_t(a))*1099511628211ULL;
        return h;
    }
};
struct V { K x{}; vector<int> h; int deg=0; uint64_t mask=0; };
int k;
vector<V> B;
int dot(const K&a,const K&b){
    long long t=0; for(int i=0;i<k;i++) t+=1LL*a[i]*b[i];
    assert(t>=-100000000 && t<=100000000); return int(t);
}
void mask(V& a){
    a.mask=0;
    for(size_t j=0;j<a.h.size() && j<64;j++) if(a.h[j]!=0) a.mask|=1ULL<<j;
}
bool le(const V&a,const V&b,int sg){
    if(a.deg>b.deg || (a.mask & ~b.mask) || sg*a.h.back()>sg*b.h.back()) return false;
    for(size_t j=0;j+1<a.h.size();j++) if(a.h[j]>b.h[j]) return false;
    return true;
}
void cut(const K&r){
    vector<int> pos,neg,zero;
    auto reg=[&](size_t i){
        int a=B[i].h.back(); (a>0?pos:a<0?neg:zero).push_back(int(i));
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
        size_t lim=a>0?neg.size():pos.size();
        for(size_t t=0;t<lim;t++){
            int j=a>0?neg[t]:pos[t]; if(size_t(j)>=i) break;
            V z;
            for(int u=0;u<k;u++) z.x[u]=B[i].x[u]+B[j].x[u];
            if(seen.size()>120000) seen.clear();
            if(!seen.insert(z.x).second) continue;
            z.deg=B[i].deg+B[j].deg; assert(z.deg<1000000);
            z.h.resize(B[i].h.size());
            for(size_t u=0;u<z.h.size();u++) z.h[u]=B[i].h[u]+B[j].h[u];
            int b=z.h.back(),sg=b<0?-1:1; mask(z);
            if(reduced(z,zero,sg) || (b && reduced(z,b>0?pos:neg,sg))) continue;
            B.push_back(std::move(z)); reg(B.size()-1);
        }
    }
    vector<int> ix=zero; ix.insert(ix.end(),pos.begin(),pos.end());
    sort(ix.begin(),ix.end(),[](int a,int b){return B[a].deg<B[b].deg;});
    vector<V> out;
    for(int i:ix){
        bool erase=false;
        for(auto& u:out) if(le(u,B[i],1)){erase=true;break;}
        if(!erase) out.push_back(std::move(B[i]));
    }
    B.swap(out);
}
int main(){
    int m; cin>>k>>m; assert(0<k && k<=26);
    vector<K> A(m);
    for(auto&r:A) for(int j=0;j<k;j++) cin>>r[j];
    for(int i=0;i<k;i++){
        V v; v.x[i]=1; v.deg=1;
        v.h=vector<int>(v.x.begin(),v.x.begin()+k);
        mask(v); B.push_back(std::move(v));
    }
    while(!A.empty()){
        long long best=numeric_limits<long long>::max(); int q=-1;
        for(size_t t=0;t<A.size();t++){
            long long p=0,m=0;
            for(auto& u:B){int a=dot(u.x,A[t]); p+=a>0; m+=a<0;}
            if(p*m<best){best=p*m;q=int(t);}
        }
        cut(A[q]); A.erase(A.begin()+q);
        if(A.size()%5==0) cerr<<"remaining "<<A.size()<<" Hilbert elements "<<B.size()<<"\n";
    }
    for(auto&v:B) for(int j=0;j<k;j++) cout<<v.x[j]<<(j==k-1?'\n':' ');
}
'''
def hive(n):
    cells=[(i,j) for i in range(n) for j in range(i+1) if (i,j)!=(n-1,n-1)]
    N=n-1+len(cells)
    eye=[tuple(int(i==j) for i in range(N)) for j in range(N)]
    zr=(0,)*N
    t=dict(zip(cells,eye[n-1:])); L=eye[:n-1]
    def v(i,j): return t.get((i,j),zr)
    def sm(ss): return tuple(map(sum,zip(zr,*ss)))
    def diff(a,b): return tuple(s-t for s,t in zip(a,b))
    la=[sm(L[i:]) for i in range(n)]
    mu=[sm(v(i,j) for i in range(n)) for j in range(n)]
    nu=[sm([la[i]]+[v(i,j) for j in range(n)]) for i in range(n)]
    G=L+[diff(mu[i],mu[i+1]) for i in range(n-1)]+[diff(nu[i],nu[i+1]) for i in reversed(range(n-1))]
    cuts=[]
    for i in range(1,n):
        for j in range(i+1):
            cuts.append(diff(sm([L[i-1]]+[v(i-1,a) for a in range(j)]),
                             sm(v(i,a) for a in range(j+1))))
        for j in range(1,i+1):
            cuts.append(diff(sm(v(a,j-1) for a in range(i)),sm(v(a,j) for a in range(i+1))))
    return N,G,list(dict.fromkeys(r for r in cuts if min(r)<0))

def rebuild(n,x):
    a,b,c=[tuple(sum(x[s*(n-1)+i:(s+1)*(n-1)]) for i in range(n)) for s in range(3)]
    t,r=divmod(sum(a+b+c),n); assert not r
    return a,b,tuple(t-z for z in reversed(c))
@lru_cache(None)
def LR(la,mu,nu):
    n=len(la)
    if sum(la)+sum(mu)!=sum(nu) or any(x>y for x,y in zip(la,nu)): return 0
    @lru_cache(None)
    def row(i,u,prev):
        if i==n: return int(u==mu)
        w=nu[i]-la[i]; gap=la[i-1]-la[i] if i else w; cnt=[0]*n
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
def orbit(n,x):
    a=[x[j*(n-1):(j+1)*(n-1)] for j in range(3)]
    return {sum(p,()) for z in (a,[s[::-1] for s in a]) for p in permutations(z)}

with tempfile.TemporaryDirectory() as tmp:
    src=Path(tmp)/"h.cpp"; exe=Path(tmp)/"h"; src.write_text(cpp)
    cc=shutil.which("g++") or shutil.which("clang++"); assert cc
    subprocess.run([cc,"-std=c++17","-O3",str(src),"-o",str(exe)],check=True)
    for n in (4,5,6):
        N,G,A=hive(n)
        data='\n'.join(' '.join(map(str,row)) for row in [(N,len(A))]+A)+'\n'
        start=time.monotonic()
        try:
            run=subprocess.run([str(exe)],input=data,text=True,capture_output=True,timeout=195,check=True)
        except subprocess.TimeoutExpired as e:
            print(n,"hive enumeration unfinished",str(e.stderr)[-450:],flush=True); break
        H=[tuple(map(int,l.split())) for l in run.stdout.splitlines()]
        Y=sorted({tuple(sum(a*b for a,b in zip(r,x)) for r in G) for x in H},key=lambda x:(sum(x),x))
        B=[]
        for x in Y:
            assert min(x)>=0 and LR(*rebuild(n,x))>0
            for b in B:
                y=tuple(z-v for z,v in zip(x,b))
                if min(y)>=0 and LR(*rebuild(n,y))>0: break
            else: B.append(x)
        SS=set(B); codes=[]
        for x in B:
            orb=orbit(n,x); assert orb<=SS
            if x!=min(orb): continue
            assert max(x)<10
            codes.append('/'.join(''.join(map(str,x[t*(n-1):(t+1)*(n-1)])) for t in range(3)))
        print("rank",n,"hive Hilbert basis",len(H),"distinct projections",len(Y),
              "boundary Hilbert basis",len(B),"symmetric orbit representatives",codes,
              "seconds",round(time.monotonic()-start,2),flush=True)
        assert n not in (4,5) or len(B)=={4:18,5:42}[n]
```
