```python
from functools import lru_cache
from fractions import Fraction
from itertools import combinations
from collections import defaultdict, Counter
from math import gcd, isqrt, lcm
import numpy as np
import os, shutil, tempfile, subprocess

P = 65537

@lru_cache(None)
def comp(t,n=4):
    if n==1:
        return ((t,),)
    return tuple((i,)+u for i in range(t+1) for u in comp(t-i,n-1))

def bump(x,j,s):
    return x[:j]+(x[j]+s,)+x[j+1:]

def stack(p,b,K):
    def ok(k,v):
        return all(x or y<=z for x,y,z in zip(k,v,p))
    C=[(k,v) for k in comp(K) for v in comp(b) if ok(k,v)]
    ci={c:i for i,c in enumerate(C)}
    H,aout=[],[]
    for s in range(1,K+1):
        for h in range(b+1):
            for a in comp(K-s):
                for u in comp(b-h):
                    if ok(a,u):
                        H.append(tuple(ci[bump(a,j,s),bump(u,j,h)] for j in range(4)))
                        aout.append(a)
    return len(C),H,aout

@lru_cache(None)
def rat(x,M):
    if not x:
        return Fraction(0)
    lim=isqrt(M//2)
    a,b,d,e=M,x,0,1
    while b>lim:
        k=a//b
        a,b,d,e=b,a-k*b,e,d-k*e
    if not e or abs(e)>lim or gcd(b,e)!=1 or (b-x*e)%M:
        raise ArithmeticError
    return Fraction(b,e)

def numerators(X,M):
    Z=np.empty(X.shape,dtype=object)
    ds=[]
    for j in range(X.shape[1]):
        v=[rat(int(t),M) for t in X[:,j]]
        d=lcm(*(x.denominator for x in v))
        ds.append(d)
        Z[:,j]=[x.numerator*(d//x.denominator) for x in v]
    return Z,np.asarray(ds,dtype=object)

def classical_and_pairing(n,H,a):
    E,fw={},[]
    for i,js in enumerate(H):
        z=dict.fromkeys(js,1)
        used,co=[],[]
        while z:
            c=min(z)
            t=z[c]
            if c not in E:
                it=pow(t,-1,P)
                E[c]={d:x*it%P for d,x in z.items()}
                fw.append((i,c,it,np.array(used,dtype=int),np.array(co,dtype=np.int64)))
                break
            used.append(c)
            co.append(t)
            for d,x in E[c].items():
                y=(z.get(d,0)-t*x)%P
                if y: z[d]=y
                else: z.pop(d,None)
    up=[]
    for c in sorted(E,reverse=True):
        J=[d for d in E[c] if d!=c]
        if J:
            up.append((c,np.array(J),np.array([E[c][d] for d in J],dtype=np.int64)))
    def back(Y):
        for c,J,w in up:
            Y[c]=(Y[c]-w@Y[J])%P
        return Y
    H=np.asarray(H)
    a=np.asarray(a)
    def apply(Z):
        return sum(Z[H[:,j]] for j in range(4))
    F=sorted(set(range(n))-E.keys())
    V=np.zeros((n,len(F)),dtype=np.int64)
    V[F,np.arange(len(F))]=1
    Z,ds=numerators(back(V),P)
    assert np.array_equal(Z[F],np.diag(ds)) and not np.any(apply(Z))
    terms=[Z[H[:,j]] for j in range(4)]
    rhs=-np.concatenate([sum(a[:,j,None]*terms[j] for j in range(4))]+terms,axis=1)
    X=np.zeros((n,rhs.shape[1]),dtype=object)
    M=1
    for _ in range(6):
        res=rhs-apply(X)
        if np.any(res%M):
            return len(E),len(F),"nonzero symbolic pairing"
        rr=np.asarray((res//M)%P,dtype=np.int64)
        Y=np.zeros(X.shape,dtype=np.int64)
        for i,c,it,J,w in fw:
            Y[c]=it*((rr[i]-w@Y[J])%P)%P
        X+=M*back(Y).astype(object)
        M*=P
        try:
            W,d=numerators(X,M)
        except ArithmeticError:
            continue
        if np.array_equal(apply(W),rhs*d):
            return len(E),len(F),"zero symbolic pairing"
    raise ArithmeticError("first-order certificate incomplete")

src=r'''
#include <iostream>
#include <vector>
#include <array>
#include <algorithm>
#include <utility>
using namespace std;
constexpr int P=65537;
int main() {
    ios::sync_with_stdio(false);
    int n,m,R,ns; cin>>n>>m>>R>>ns;
    vector<array<int,8>> H(m);
    for(auto &row:H) for(int &x:row) cin>>x;
    vector<int> inv(P); inv[1]=1;
    for(int i=2;i<P;++i) inv[i]=P-(long long)(P/i)*inv[P%i]%P;
    for(int sample=0;sample<ns;++sample) {
        array<int,4> r; for(int &x:r) cin>>x;
        vector<vector<pair<int,int>>> E(n);
        vector<char> taken(n);
        vector<int> z(n),rows,cols;
        int det=1;
        for(int i=0;i<m;++i) {
            fill(z.begin(),z.end(),0);
            const auto &v=H[i];
            for(int j=0;j<4;++j) z[v[j]]=1+r[j]+11*v[4+j];
            for(int c=*min_element(v.begin(),v.begin()+4);c<n;++c) {
                int t=z[c]; if(!t) continue;
                if(!taken[c]) {
                    taken[c]=1; rows.push_back(i); cols.push_back(c);
                    det=(long long)det*t%P;
                    if((int)rows.size()==R+1) {
                        cout<<"JUMP "<<sample<<" "<<det<<"\n";
                        for(int x:rows) cout<<x<<" "; cout<<"\n";
                        for(int x:cols) cout<<x<<" "; cout<<"\n";
                        return 0;
                    }
                    for(int d=c+1;d<n;++d) if(z[d])
                        E[c].emplace_back(d,(long long)z[d]*inv[t]%P);
                    break;
                }
                for(auto dw:E[c]) {
                    int &x=z[dw.first];
                    x-=(long long)t*dw.second%P; if(x<0) x+=P;
                }
            }
        }
        cout<<rows.size()<<"\n";
    }
}
'''
with tempfile.TemporaryDirectory() as d:
    exe=os.path.join(d,'rank')
    cc=next(shutil.which(x) for x in ('c++','g++','clang++') if shutil.which(x))
    subprocess.run([cc,'-O3','-std=c++11','-x','c++','-','-o',exe],input=src,text=True,check=True)
    total=0
    for b in (2,3):
        groups=defaultdict(list)
        for r in combinations(range(11),4):
            groups[tuple(min(t,b) for t in r)].append(r)
        for p,rs in sorted(groups.items()):
            if p in ((0,1,b,b),(b,b,b,b)):
                continue  # These two profiles already have exact and screening results.
            for K in (4,5):
                n,H,a=stack(p,b,K)
                R,d,pairing=classical_and_pairing(n,H,a)
                words=[(n,len(H),R,len(rs)),*(j+k for j,k in zip(H,a)),*rs]
                text='\n'.join(' '.join(map(str,row)) for row in words)
                out=subprocess.run([exe],input=text,text=True,capture_output=True,check=True).stdout.splitlines()
                jump=next((i for i,line in enumerate(out) if line.startswith("JUMP")),None)
                if jump is not None:
                    _,i,det=out[jump].split()
                    print("JUMP r,b,K,R",rs[int(i)],b,K,R,"det mod 65537",det,
                          "zero-based rows",out[jump+1],"columns",out[jump+2],flush=True)
                    raise SystemExit
                ranks=Counter(map(int,out))
                assert sum(ranks.values())==len(rs)
                total+=len(rs)
                print("b,K,profile",b,K,p,"exact R,nullity",R,d,
                      "q=1 modular histogram",dict(ranks),pairing,flush=True)
    print("New residue blocks",total,"including previously screened",total+520)
```
