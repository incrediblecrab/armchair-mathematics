```python
import subprocess, tempfile
from pathlib import Path
from collections import Counter
from math import lcm, gcd
import numpy as np

# Generate *all* six-input cubic NPN classes by cofactor matching.
src = r'''
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using U=uint64_t;
using namespace std;
struct Group {
 int n,N; U full,c[6]{},sw[5]{};
 Group(int n):n(n),N(1<<n),full(N==64?~U(0):(U(1)<<N)-1) {
   for(int x=0;x<N;x++)for(int i=0;i<n;i++)if(x>>i&1)c[i]|=U(1)<<x;
   for(int i=0;i+1<n;i++)sw[i]=c[i]&~c[i+1];
 }
 vector<U> orbit(U g) const {
   vector<U> a{g}; unordered_set<U> seen{g};
   auto add=[&](U x){if(seen.insert(x).second)a.push_back(x);};
   for(size_t k=0;k<a.size();k++){
     U t=a[k],lo=full^c[0];
     add(t^full);add(((t&lo)<<1)|((t>>1)&lo));
     for(int i=0;i+1<n;i++){int j=1<<i;U z=(t^(t>>j))&sw[i];add(t^z^(z<<j));}
   }
   return a;
 }
 string key(U m) const {
   int a[64];
   for(int x=0;x<N;x++)a[x]=(m>>x)&1;
   for(int k=1;k<N;k*=2)for(int x=0;x<N;x++)if(!(x&k)){
     int u=a[x],v=a[x+k];a[x]=u+v;a[x+k]=u-v;
   }
   string s;for(int x=0;x<N;x++)if(__builtin_popcount(x)==3)s+=char(a[x]);
   return s;
 }
};
int main(){
 vector<U> G{0,1};
 for(int n=1;n<6;n++){
   Group A(n),B(n+1); unordered_map<string,vector<U>> bins;
   for(U g:G)for(U h:A.orbit(g))bins[A.key(h)].push_back(h);
   unordered_set<U> cand;
   for(U g:G)for(U h:bins[A.key(g)])cand.insert(g|(h<<(1<<n)));
   G.clear();
   while(!cand.empty()){
     auto a=B.orbit(*cand.begin());
     G.push_back(*min_element(a.begin(),a.end()));
     for(U h:a)cand.erase(h);
   }
   cerr<<"n="<<n+1<<" classes="<<G.size()<<"\n";
 }
 sort(G.begin(),G.end());for(U g:G)cout<<g<<"\n";
}
'''
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/'cat.cpp').write_text(src)
    subprocess.run(['c++','-O3','-std=c++17',str(p/'cat.cpp'),'-o',str(p/'cat')],check=True)
    cat=subprocess.run([str(p/'cat')],capture_output=True,check=True,text=True)
    print(cat.stderr,flush=True)
    G=list(map(int,cat.stdout.split()))

def supports(m):
    a=[(m>>i)&1 for i in range(64)]
    for k in [1,2,4,8,16,32]:
        for x in range(64):
            if x&k: continue
            u,v=a[x],a[x+k]
            a[x],a[x+k]=u+v,u-v
    S=[s for s in range(1,64) if a[s]]
    return tuple(s for s in S if not any(t!=s and t&s==s for t in S))

G=[(m,supports(m)) for m in G]
G=[(m,S) for m,S in G if all(any(s>>i&1 for s in S) for i in range(6))]
print("essential six-input classes",len(G),flush=True)

# Exact common-degree test using ceiling bounds for irrational square roots.
# Exact distribution certificates for arbitrarily and independently weighted inputs.
for D,W in [(4,[0,10,16,10]),(8,[0,5,10,14,16,14,10,5])]:
    A=np.indices((D-1,)*6,dtype=np.int64).reshape(6,-1).T+1
    B=np.array([(D-a,a) for a in range(1,D)],dtype=np.int64)
    W=np.array(W,dtype=np.int64); den=D**5
    scale=100000
    from math import isqrt
    upper=np.array([isqrt(int(x)*scale**2-1)+1 if x else 0 for x in W])
    lower=np.array([isqrt(int(x)*scale**2) for x in W])
    counts=Counter(); ex={}; numermax=0
    for m,S in G:
        Q=np.array([(m>>x)&1 for x in range(64)],dtype=np.int64).reshape((2,)*6,order='F')
        for i in range(6): Q=np.moveaxis(np.tensordot(B,Q,axes=(1,i)),0,i)
        q=Q.reshape(-1)
        ix=np.flatnonzero((q%den==0)&(q>0)&(q<D*den))
        if not len(ix): continue
        di=[]
        for i in range(6):
            h=np.take(Q,1,axis=i)-np.take(Q,0,axis=i)
            di.append(np.broadcast_to(np.expand_dims(abs(h),i),Q.shape).reshape(-1)[ix])
        di=np.array(di).T; t=A[ix]; j=q[ix]//den
        X=W[t]*di**2; V=W[j]*den**2
        degree=max(s.bit_count() for s in S)
        # Compare *unsquared* integer bounds so int64 cannot overflow.
        minrhs=np.array([isqrt(int(x)*degree*scale**2)*den for x in W])
        maxrhs=np.array([(isqrt(int(x)*degree*scale**2)+1)*den for x in W])
        common_up=(upper[t]*di).sum(axis=1)<=minrhs[j]
        common_lo=(lower[t]*di).sum(axis=1)>maxrhs[j]
        counts['assignments']+=len(ix); counts['common upper']+=int(common_up.sum())
        counts['common strict failure']+=int(common_lo.sum())
        if np.any(common_lo) and 'common' not in ex:
            z=np.flatnonzero(common_lo)[0]; ex['common']=(hex(m),tuple(t[z]),int(j[z]),tuple(di[z]),S)
        M=np.array([[(s>>i)&1 for i in range(6)] for s in S],dtype=np.int64)
        live=np.arange(len(ix))
        def check(u,k):
            global live
            L=lcm(*(int(x) for x in u if x))
            coeff=k*L//np.maximum(u,1)*(u!=0)
            assert int(coeff.sum())*int(X.max())<2**63 and L*int(V.max())<2**63
            ok=X[live]@coeff<=V[live]*L
            if np.any(u==0): ok &= ~np.any(X[live][:,u==0],axis=1)
            live=live[~ok]
        check(M.sum(axis=0),len(S))
        counts['uniform']+=len(ix)-len(live)
        for h in range(len(S)):
            if not len(live): break
            check(M[h],1)
            for k in range(h):
                if not len(live): break
                for a,b in [(1,1),(2,1),(1,2),(3,1),(1,3)]:
                    if not len(live): break
                    check(a*M[h]+b*M[k],a+b)
        counts['remaining after pairs']+=len(live)
        if len(live) and 'pair' not in ex:
            z=live[0]; ex['pair']=(hex(m),tuple(t[z]),int(j[z]),tuple(di[z]),S)
        if len(live):
            # A rigorous lower bound on the best weight-dependent ratio:
            # at weights X_i/u_i^2, clear denominators in the square root.
            u=M.sum(axis=0)
            L=lcm(*map(int,u)); v=L//u
            for z in live:
                T=sum(int(x)*int(vv) for x,vv in zip(X[z],v))
                Z=max(sum(int(X[z,i])*int(v[i])**2 for i in range(6) if s>>i&1) for s in S)
                if T*T>int(V[z])*Z:
                    counts['proven independent failure']+=1
                    if 'lower' not in ex:
                        ex['lower']=(hex(m),tuple(t[z]),int(j[z]),tuple(di[z]),S)
    print("grid",D,dict(counts),{k:str(v) for k,v in ex.items()},flush=True)
```
