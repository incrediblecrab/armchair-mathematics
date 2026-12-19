```python
from itertools import combinations, permutations
from collections import Counter
from fractions import Fraction
from math import gcd, lcm
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, time
import numpy as np
from scipy.optimize import linprog

# Enumerate the vertices of the full 13-dimensional relaxation, without
# restricting to exceptional faces. Traverse its edge graph modulo Aut(K_2,2,2).
E = [e for e in combinations(range(6), 2) if e[0]//2 != e[1]//2]
J = {e:i for i,e in enumerate(E)}
I = np.eye(14, dtype=int)  # homogeneous coordinates (p[12], t, g); q=t/g
A = [I[12], I[13]-7*I[12]]
for i in range(12):
    A.extend((I[i]-2*I[12], I[13]-I[12]-I[i]))
for n in (3,4):
    for C in permutations(range(6),n):
        if C[0]!=min(C) or C[1]>C[-1]: continue
        es=[tuple(sorted(e)) for e in zip(C,C[1:]+C[:1])]
        if not all(e in J for e in es) or sum(set(e)<=set(C) for e in E)!=n: continue
        for f in range(1,n+1,2):
            for neg in combinations(es,f):
                r=(f-1)*I[13]
                for e in es: r=r+(-1 if e in neg else 1)*I[J[e]]
                A.append(r)
A=np.array(A)
acts=np.array([[J[tuple(sorted((p[u],p[v])))] for u,v in E]
               for p in permutations(range(6))
               if all(tuple(sorted((p[u],p[v]))) in J for u,v in E)])
assert A.shape==(82,14) and acts.shape==(48,12)

src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using Z=long long;
using Bits=__uint128_t;
using V=array<Z,14>;
using D=array<Z,13>;
struct Ray { D d; Bits face; };
V A[82]; int perms[48][12];
int pc(Bits b){return __builtin_popcountll((unsigned long long)b)+
                       __builtin_popcountll((unsigned long long)(b>>64));}
template<size_t N> void prim(array<Z,N>& v){
    Z h=0; for(Z x:v)h=gcd(h,x); assert(h>0); for(Z& x:v)x/=h;
}
Z eval(const V& a,const D& d){
    Z s=0;for(int i=0;i<13;i++)s+=a[i]*d[i];return s;
}
V canon(const V& v){
    V u=v;
    for(auto& p:perms){
        int i=0;while(i<12 && v[p[i]]==u[i])i++;
        if(i<12 && v[p[i]]<u[i])for(;i<12;i++)u[i]=v[p[i]];
    }
    return u;
}
vector<Ray> tangent(const vector<int>& tight){
    int m=tight.size(); long double a[13][96]={};
    for(int i=0;i<13;i++){
        for(int j=0;j<m;j++)a[i][j]=A[tight[j]][i];
        a[i][m+i]=1;
    }
    int nr=0; vector<int> basis; long double det=1; Bits mask=0;
    for(int j=0;j<m && nr<13;j++){
        int k=nr;
        for(int i=nr+1;i<13;i++)if(fabsl(a[i][j])>fabsl(a[k][j]))k=i;
        if(fabsl(a[k][j])<1e-10L)continue;
        if(k!=nr)for(int l=j;l<m+13;l++)swap(a[k][l],a[nr][l]);
        long double pivot=a[nr][j];det*=fabsl(pivot);
        for(int l=j;l<m+13;l++)a[nr][l]/=pivot;
        for(int i=0;i<13;i++)if(i!=nr){
            long double b=a[i][j];
            if(b)for(int l=j;l<m+13;l++)a[i][l]-=b*a[nr][l];
        }
        basis.push_back(tight[j]);mask|=Bits(1)<<tight[j];nr++;
    }
    assert(nr==13);
    vector<Ray> rays;
    for(int j=0;j<13;j++){
        D d;for(int i=0;i<13;i++)d[i]=llroundl(det*a[j][m+i]);
        // Never trust a floating-point inverse: check all 169 entries over Z.
        for(int l=0;l<13;l++)assert(eval(A[basis[l]],d)==(l==j?llroundl(det):0));
        assert(eval(A[basis[j]],d)>0);prim(d);
        rays.push_back({d,mask^(Bits(1)<<basis[j])});
    }
    for(int h:tight){
        Bits bit=Bits(1)<<h;if(mask&bit)continue;
        vector<int> pos,neg;vector<Z> s;vector<Ray> out;
        for(int j=0;j<(int)rays.size();j++){
            Z v=eval(A[h],rays[j].d);s.push_back(v);
            if(v>0)pos.push_back(j);
            if(v<0)neg.push_back(j);
            else {out.push_back(rays[j]);if(!v)out.back().face|=bit;}
        }
        assert(!pos.empty());
        for(int j:neg)for(int k:pos){
            Bits common=rays[j].face&rays[k].face;
            if(pc(common)<11)continue;
            // A 2-face contains precisely two extreme rays. Every facet
            // of the current cone is represented in the incidence masks.
            bool edge=true;
            for(int l=0;l<(int)rays.size();l++)
                if(l!=j && l!=k && (rays[l].face&common)==common){edge=false;break;}
            if(!edge)continue;
            D d;for(int i=0;i<13;i++)d[i]=s[k]*rays[j].d[i]-s[j]*rays[k].d[i];
            prim(d);out.push_back({d,common|bit});
        }
        rays.swap(out);
    }
    return rays;
}
int main(){
    for(V& a:A)for(Z& x:a)cin>>x;
    for(auto& p:perms)for(int& x:p)cin>>x;
    V v0={};v0[13]=1;
    vector<V> queue={v0};set<V> seen={v0};
    auto start=chrono::steady_clock::now();size_t done=0;int maxdeg=0;
    for(;done<queue.size();done++){
        if(done%100==0 && chrono::duration<double>(chrono::steady_clock::now()-start).count()>195)break;
        V v=queue[done];Z sl[82];vector<int> tight;
        for(int i=0;i<82;i++){
            sl[i]=inner_product(v.begin(),v.end(),A[i].begin(),0LL);
            assert(sl[i]>=0);if(!sl[i])tight.push_back(i);
        }
        auto rays=tangent(tight);maxdeg=max(maxdeg,(int)rays.size());
        for(auto& ray:rays){
            Z n=0,d=0;
            for(int i=0;i<82;i++){
                Z h=-eval(A[i],ray.d);if(h<=0)continue;
                assert(sl[i]>0);
                if(!d || sl[i]*d<n*h){n=sl[i];d=h;}
            }
            assert(d>0);V w;
            for(int i=0;i<13;i++)w[i]=v[i]*d+n*ray.d[i];
            w[13]=v[13]*d;prim(w);w=canon(w);
            if(seen.insert(w).second)queue.push_back(w);
        }
    }
    cout<<done<<" "<<queue.size()<<" "<<maxdeg<<"\n";
    for(auto& v:queue){for(auto x:v)cout<<x<<" ";cout<<"\n";}
}
'''
start=time.monotonic()
with TemporaryDirectory() as td:
    path=Path(td)
    (path/"enum.cpp").write_text(src)
    subprocess.run(["g++","-std=c++17","-O3",str(path/"enum.cpp"),"-o",str(path/"enum")],check=True)
    data=" ".join(map(str,np.r_[A.ravel(),acts.ravel()]))
    out=subprocess.run([str(path/"enum")],input=data,text=True,capture_output=True,timeout=235)
    if out.returncode: raise RuntimeError(out.stderr[-2000:])
    header,body=out.stdout.split("\n",1)
    done,total,maxdeg=map(int,header.split())
    V=np.fromstring(body,dtype=np.int64,sep=" ").reshape(-1,14)
assert len(V)==total
print("processed orbits",done,"discovered",total,"complete",done==total,
      "max vertex degree",maxdeg,"elapsed",round(time.monotonic()-start,1),flush=True)

T=np.array([[(s>>i)&1 for s in range(64)] for i in range(6)],int)
D=np.array([T[i]^T[j] for i,j in E])
eq=np.vstack((np.ones(64,int),T))
H=np.vstack((D,-D))
counts=Counter(); labels=Counter(); certs=Counter(); failed=[]; tested=0
for v in V:
    t,g=map(int,v[12:]); q=Fraction(t,g)
    counts[q]+=1
    labels[q]+=48//int(np.count_nonzero(np.all(v[:12][acts]==v[:12],axis=1)))
    if time.monotonic()-start>282: continue
    assert min(A@v)>=0
    p=v[:12]; rhs=np.array([2*g-4*t]+[g-3*t]*6); ub=np.r_[2*p,4*t-2*p]
    r=linprog(np.zeros(64),A_ub=H,b_ub=ub,A_eq=eq,b_eq=rhs,method="highs")
    tested+=1
    if not r.success:
        failed.append(tuple(map(int,v))); continue
    nz=[(j,Fraction(float(r.x[j])).limit_denominator(100000)) for j in np.flatnonzero(r.x)]
    m=lcm(*(x.denominator for j,x in nz))
    Z=np.zeros(64,dtype=object)
    for j,x in nz: Z[j]=int(m*x)
    assert min(Z)>=0 and all(eq@Z==m*rhs) and all(H@Z<=m*ub)
    certs[m]+=1
print("orbit counts by q",{str(q):counts[q] for q in sorted(counts)})
print("labeled counts by q",{str(q):labels[q] for q in sorted(labels)})
print("LPs tested",tested,"exact certificate multipliers",dict(sorted(certs.items())),
      "unresolved",len(failed),"first",failed[:1])
```
