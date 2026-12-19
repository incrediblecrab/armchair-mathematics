```python
from collections import Counter, defaultdict
from functools import reduce
from itertools import combinations
from math import gcd
from pathlib import Path
from tempfile import TemporaryDirectory, mkdtemp
from time import monotonic
import json
import subprocess
import sympy as sp

start = monotonic()
checkpoint = Path.cwd() / "nicol-quartics-dts949es" / "traces.json"
if checkpoint.is_file():
    records = json.loads(checkpoint.read_text())
else:
    # Rebuild if this run has a fresh filesystem.
    N = 341*35//8
    phi = list(range(N+1))
    for p in range(2,N+1):
        if phi[p] == p:
            for i in range(p,N+1,p):
                phi[i] -= phi[i]//p
    x = sp.Symbol("x")
    P = {n:tuple(map(int,reversed(sp.cyclotomic_poly(n,x,polys=True).all_coeffs())))
         for n in range(1,N+1) if phi[n] <= 341}
    groups = defaultdict(list)
    for n in P:
        if n>1:
            groups[phi[n]].append(n)
    def ev(c):
        v=0
        for a in reversed(c):
            v=257*v+a
        return v
    V={n:ev(c) for n,c in P.items()}
    orders=sorted(P,key=lambda n:len(P[n]))
    sparse={n:[(i,a) for i,a in enumerate(c[:-1]) if a] for n,c in P.items()}
    C=[[2],[0,1]]
    for j in range(2,172):
        z=[0]+C[-1]
        for i,b in enumerate(C[-2]):
            z[i]-=b
        C.append(z)
    records=[]
    for d,ns in sorted(groups.items()):
        for n,m in combinations(ns,2):
            s=[a+b for a,b in zip(P[n],P[m])]
            c=reduce(gcd,s)
            s=[a//c for a in s]
            u=(V[n]+V[m])//c
            cyc=[]
            for h in orders:
                k=len(P[h])-1
                if k>=len(s):
                    break
                e=0
                while k<len(s) and u%V[h]==0:
                    w=s[:]
                    q=[0]*(len(w)-k)
                    for i in reversed(range(len(q))):
                        a=q[i]=w[k+i]
                        if a:
                            for j,b in sparse[h]:
                                w[i+j]-=a*b
                    if any(w[:k]):
                        break
                    s=q
                    u//=V[h]
                    e+=1
                if e:
                    cyc.append((h,e))
            assert s==s[::-1] and u==ev(s)
            k=len(s)//2
            t=[s[k]]+[0]*k
            for j in range(1,k+1):
                for i,b in enumerate(C[j]):
                    t[i]+=s[k+j]*b
            records.append([d,n,m,c,cyc,t,""])
    checkpoint=Path(mkdtemp(prefix="nicol-quartics-",dir="."))/"traces.json"
    checkpoint.write_text(json.dumps(records,separators=(",",":")))

def canonical(t):
    return min(tuple(t),tuple((-1 if (len(t)-1-i)%2 else 1)*a for i,a in enumerate(t)))
uses=defaultdict(list)
for d,n,m,c,cyc,t,reason in records:
    if len(t)>1:
        uses[canonical(t)].append((n,m))
T=sorted(uses,key=lambda t:(len(t),t))
assert len(records)==3398 and len(T)==2046

# For each good prime compute exact distinct-degree factorization. A rational
# factor degree must be a subset sum for EVERY prime used in its certificate.
src=r'''
#include <algorithm>
#include <bitset>
#include <cassert>
#include <chrono>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using P=vector<int>;
using Mask=bitset<172>;
int p,invp[160];
void trim(P& a){while(!a.empty()&&!a.back())a.pop_back();}
void monic(P& a){
    if(a.empty()||a.back()==1)return;
    int u=invp[a.back()];
    for(int& v:a)v=v*u%p;
}
P rempoly(P a,const P& b){
    int k=(int)b.size()-1;
    assert(k>=0&&b.back()==1);
    if((int)a.size()<=k)return a;
    if(!k)return {};
    for(int i=(int)a.size()-1;i>=k;--i){
        int u=a[i]%p;
        if(u){u=p-u;for(int j=0;j<k;++j)a[i-k+j]+=u*b[j];}
    }
    a.resize(k);for(int& v:a)v%=p;
    trim(a);return a;
}
P gcdpoly(P a,P b){
    while(!b.empty()){
        if(b.size()==1)return {1};
        monic(b);P r=rempoly(move(a),b);a=move(b);b=move(r);
    }
    monic(a);return a;
}
P exactquot(P a,const P& b){
    int k=(int)b.size()-1;
    P q(a.size()-k);
    for(int i=(int)q.size()-1;i>=0;--i){
        int u=q[i]=a[i+k]%p;
        if(u)for(int j=0;j<k;++j)a[i+j]+=(p-u)*b[j];
    }
    for(int j=0;j<k;++j)assert(a[j]%p==0);
    return q;
}
P degrees(P f){
    int n=(int)f.size()-1;
    if(!f.back())return {};
    monic(f);
    P der(n);
    for(int j=1;j<=n;++j)der[j-1]=j*f[j]%p;
    trim(der);
    if(gcdpoly(f,der).size()!=1)return {};
    // Row j is x^(p*j) mod f; matrix application is Frobenius over F_p.
    P matrix(n*n),row{1};
    for(int j=0;j<n;++j){
        copy(row.begin(),row.end(),matrix.begin()+j*n);
        if(j+1<n){
            P w(p+row.size());
            copy(row.begin(),row.end(),w.begin()+p);
            row=rempoly(move(w),f);
        }
    }
    P h(n),remaining=f,ds;
    h[1]=1;
    for(int k=1;2*k<=(int)remaining.size()-1;++k){
        P v(n);
        for(int j=0;j<n;++j)if(h[j]){
            const int* r=matrix.data()+j*n;
            for(int i=0;i<n;++i)v[i]+=h[j]*r[i];
        }
        for(int& a:v)a%=p;
        h=v;v[1]=(v[1]+p-1)%p;trim(v);
        P g=gcdpoly(remaining,move(v));
        int d=(int)g.size()-1;
        if(d){
            assert(d%k==0);
            ds.insert(ds.end(),d/k,k);
            remaining=exactquot(move(remaining),g);
        }
    }
    if(remaining.size()>1)ds.push_back((int)remaining.size()-1);
    int s=0;for(int d:ds)s+=d;assert(s==n);
    return ds;
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    auto start=chrono::steady_clock::now();
    int count;cin>>count;
    for(int id=0;id<count;++id){
        if(chrono::duration<double>(chrono::steady_clock::now()-start).count()>217)break;
        int n;cin>>n;vector<string> coeff(n+1);for(auto& s:coeff)cin>>s;
        Mask possible;for(int i=1;i<=n/2;++i)possible.set(i);
        cout<<id;
        for(int prime:{3,5,7,2,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97}){
            if(possible.none())break;
            p=prime;invp[1]=1;
            for(int i=2;i<p;++i)invp[i]=p-(p/i)*invp[p%i]%p;
            P f;for(auto& s:coeff){
                int a=0;
                for(char ch:s)if(ch!='-')a=(10*a+ch-'0')%p;
                f.push_back(s[0]=='-'?(p-a)%p:a);
            }
            P ds=degrees(move(f));if(ds.empty())continue;
            Mask m;m.set(0);for(int d:ds)m|=m<<d;
            if((m&possible)!=possible){
                possible&=m;
                cout<<" "<<p<<":";
                for(size_t j=0;j<ds.size();++j){if(j)cout<<",";cout<<ds[j];}
            }
        }
        cout<<"\n";
    }
}
'''
with TemporaryDirectory(prefix="nicol-ddf-") as tmp:
    cpp=Path(tmp)/"sieve.cpp"
    exe=Path(tmp)/"sieve"
    cpp.write_text(src)
    subprocess.run(["g++","-O3","-std=c++17",str(cpp),"-o",str(exe)],check=True)
    data=str(len(T))+"\n"+"\n".join(str(len(t)-1)+" "+" ".join(map(str,t)) for t in T)
    run=subprocess.run([str(exe)],input=data,text=True,capture_output=True,timeout=235)
    if run.returncode:
        raise RuntimeError(run.stderr)

certs={}
unresolved=[]
counts=Counter()
for line in run.stdout.splitlines():
    idx,*items=line.split()
    idx=int(idx)
    t=T[idx];n=len(t)-1
    mask=(1<<(n//2+1))-2
    cert=[]
    for s in items:
        p,ds=s.split(":")
        ds=list(map(int,ds.split(",")))
        assert sum(ds)==n
        bits=1
        for d in ds:
            bits |= bits<<d
        mask &= bits
        cert.append((int(p),ds))
    certs[idx]=cert
    if mask:
        unresolved.append((idx,n,[d for d in range(1,n//2+1) if mask>>d&1],uses[t][0]))
    else:
        counts["certified traces"]+=1
        counts["certified pairs"]+=len(uses[t])
counts["processed traces"]=len(certs)
counts["undecided processed traces"]=len(unresolved)
counts["not yet processed"]=len(T)-len(certs)
out=checkpoint.with_name("modular-certificates.json")
out.write_text(json.dumps(certs,separators=(",",":")))
print("Exact irreducibility sieve:",dict(counts))
print("Unresolved by half-degree interval:",
      sorted(Counter(10*(n//10) for _,n,_,_ in unresolved).items()))
print("First 18 unresolved (trace id, degree, surviving degrees, representative pair):",
      unresolved[:18])
print("Last processed ID:",max(certs,default=-1),"certificate file:",out.resolve(),
      "trace file:",checkpoint.resolve(),"seconds:",round(monotonic()-start,2))
```
