```python
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
import subprocess, tempfile
from pathlib import Path
from collections import Counter
from fractions import Fraction
from math import lcm
import numpy as np

# Regenerate six-bit cubic NPN classes in this fresh process.
src = r'''
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;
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
 }
 sort(G.begin(),G.end());for(U g:G)cout<<g<<"\n";
}
'''
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/"cat.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17",str(p/"cat.cpp"),"-o",str(p/"cat")],check=True)
    G=list(map(int,subprocess.check_output([str(p/"cat")]).split()))
assert len(G)==578

def supports(m):
    a=[(m>>i)&1 for i in range(64)]
    for k in (1,2,4,8,16,32):
        for x in range(64):
            if x&k: continue
            u,v=a[x],a[x+k]
            a[x],a[x+k]=u+v,u-v
    S=[s for s in range(1,64) if a[s]]
    return tuple(s for s in S if not any(t!=s and t&s==s for t in S))

# An integer distribution c on maximal monomials gives inclusion probabilities
# U_i/k. Certify sum_i k X_i/U_i <= V. Handle near equality exactly rather
# than allowing numerical tolerances. The floating optimizer only suggests c.
def upper(X,V,M,c):
    U=c@M
    k=c.sum(axis=1)
    valid=(k>0)&np.all((U>0)|(X==0),axis=1)
    den=np.maximum(U,1)
    num=k[:,None]*X
    up=((num+den-1)//den).sum(axis=1)
    ok=valid&(up<=V)
    near=np.flatnonzero(valid&~ok&(up<=V+6))
    for z in near:
        u=[int(h) for h in U[z]]
        L=lcm(*(h for h in u if h))
        ok[z]=int(k[z])*sum(int(x)*(L//h) for x,h in zip(X[z],u) if h)<=L*int(V[z])
    return ok

W=np.array([0,5,10,14,16,14,10,5],dtype=np.int64)
A=np.indices((7,)*6,dtype=np.int64).reshape(6,-1).T+1
B=np.array([(8-a,a) for a in range(1,8)],dtype=np.int64)
den=8**5
stats=Counter()
examples={}
essential=0
for m in G:
    S=supports(m)
    if not all(any(s>>i&1 for s in S) for i in range(6)): continue
    essential+=1
    M=np.array([[(s>>i)&1 for i in range(6)] for s in S],dtype=np.int64)
    Q=np.array([(m>>x)&1 for x in range(64)],dtype=np.int64).reshape((2,)*6,order='F')
    for i in range(6):
        Q=np.moveaxis(np.tensordot(B,Q,axes=(1,i)),0,i)
    q=Q.reshape(-1)
    ix=np.flatnonzero((q%den==0)&(q>0)&(q<8*den))
    if not len(ix): continue
    di=[]
    for i in range(6):
        h=np.take(Q,1,axis=i)-np.take(Q,0,axis=i)
        di.append(np.broadcast_to(np.expand_dims(abs(h),i),Q.shape).reshape(-1)[ix])
    di=np.array(di).T; t=A[ix]; j=q[ix]//den
    X=W[t]*di**2; V=W[j]*den**2
    stats["assignments"]+=len(ix)

    # Every active coordinate lies in a supported monomial. If all active
    # potentials equal the output potential and sum |partial| <= 1, use
    # max_i w_i <= max_S sum_{i in S} w_i. This catches exact selector ties.
    easy=np.all((X==0)|(W[t]==W[j,None]),axis=1)&(di.sum(axis=1)<=den)
    stats["selector bound"]+=int(easy.sum())
    r=np.flatnonzero(~easy)
    if not len(r): continue
    ok=upper(X[r],V[r],M,np.ones((len(r),len(S)),dtype=np.int64))
    stats["uniform after selector"]+=int(ok.sum())
    r=r[~ok]
    if not len(r): continue

    data=np.column_stack([X[r],V[r]])
    data//=np.gcd.reduce(data,axis=1)[:,None]
    data,first,mult=np.unique(data,axis=0,return_index=True,return_counts=True)
    orig=r[first]
    XX=data[:,:6]; VV=data[:,6]
    y=np.ones((len(data),len(S)))/len(S)
    MF=M.astype(float)
    # Choose monomials of large negative directional derivative. No claim
    # of convergence is needed: classify only with exact primal/dual checks.
    for step in range(257):
        if step in (0,1,2,4,8,16,32,64,128,256):
            c=np.rint(y*(1<<18)).astype(np.int64)
            assert int(XX.max())*(2**18+len(S))+2**19 < 2**63//6
            ok=upper(XX,VV,M,c)
            stats["adaptive exact upper"]+=int(mult[ok].sum())
            if np.all(ok):
                XX=XX[:0]
                break
            XX,VV,orig,mult,y=(z[~ok] for z in (XX,VV,orig,mult,y))
        if step<256:
            u=np.maximum(y@MF,1e-100)
            grad=(XX/u**2)@MF.T
            y*=np.sqrt(grad)
            y/=y.sum(axis=1)[:,None]
    for x,v,z,k,yy in zip(XX,VV,orig,mult,y):
        c=np.rint(yy*(1<<24)).astype(np.int64)
        u=list(map(int,c@M))
        T=Z=0
        if all(h or not a for a,h in zip(x,u)):
            L=lcm(*(h for h in u if h))
            inv=[L//h if h else 0 for h in u]
            T=sum(int(a)*b for a,b in zip(x,inv))
            Z=max(sum(int(a)*b*b for i,(a,b) in enumerate(zip(x,inv)) if s>>i&1) for s in S)
        # Dual witness w_i = X_i (L/U_i)^2. In these weights the squared
        # numerator is exactly T^2 and the weighted cost times V is V Z.
        tag="exact lower" if T*T>int(v)*Z else "unresolved"
        stats[tag]+=int(k)
        ratio=Fraction(T*T,int(v)*Z) if Z else Fraction(0)
        if tag not in examples or ratio>examples[tag][0]:
            examples[tag]=(ratio,hex(m),tuple(map(int,t[z])),int(j[z]),tuple(map(int,di[z])),S,u)
assert essential==322 and stats["assignments"]==1340556
assert sum(stats.values())==2*stats["assignments"]
print("Essential six-bit cubics, eighth grid, independent input weights:",dict(stats))
print("Strongest residual examples:",examples)
```
