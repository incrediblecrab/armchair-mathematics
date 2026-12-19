```python
import os
for v in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS",
          "VECLIB_MAXIMUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[v] = "1"

import base64, hashlib, shutil, struct, subprocess, tempfile, time, zlib
from collections import Counter, defaultdict
from ctypes.util import find_library
from functools import cache
from math import gcd, prod
from pathlib import Path
import numpy as np
from sympy import divisors, Poly, ZZ, symbols

start = time.monotonic()
N = 2016
phi = list(range(N+1))
ps = [[] for _ in phi]
for p in range(2,N+1):
    if not ps[p]:
        for j in range(p,N+1,p):
            ps[j].append(p)
            phi[j] -= phi[j]//p

@cache
def series(t,d,s=1):
    terms = [(t,s)]
    for p in ps[t]:
        terms += [(k//p,-e) for k,e in terms]
    a = [1]+[0]*d
    for k,e in terms:
        if e == 1:
            for j in range(d,k-1,-1):
                a[j] -= a[j-k]
        else:
            for j in range(k,d+1):
                a[j] += a[j-k]
    return tuple(a)

@cache
def cy(t):
    return (-1,1) if t==1 else series(t,phi[t])

I = [t for t in range(2,N+1) if phi[t]<=336]
H = {}
for t in I:
    r = prod(p for p in ps[t] if p!=2)
    H[t] = sum(map(abs,series(r,r-phi[r],-1))) if r>1 else (2 if t==2 else 1)

def ok(t,c):
    return (2**max(0,phi[t]-174*(1<<(len(ps[t])-1))) <= c**20 and
            2**max(0,phi[t]-134) <= (c*H[t])**20)

ordinary = [t for t in I if ok(t,1)]
pairs = {(t,u) for t in ordinary for u in ordinary if phi[t]>max(8,phi[u])}
for t in I:
    if phi[t]<=8:
        continue
    for p in ps[t]:
        u=t
        while u%p==0:
            u//=p
            if u>1 and phi[u]<phi[t] and ok(t,p) and ok(u,p):
                pairs.add((t,u))
assert len(pairs)==63491
active=sorted({t for tu in pairs for t in tu})
ix={t:i for i,t in enumerate(active)}
ij=np.array([(ix[t],ix[u]) for t,u in sorted(pairs)],dtype=np.int32)
C=np.zeros((len(active),337),dtype=np.float64)
for j,t in enumerate(active):
    C[j,:phi[t]+1]=cy(t)
for p in (2,3):
    radix=p**np.arange(8,dtype=np.int64)
    digits=np.arange(p**8)[:,None]//radix%p
    neg=((-digits%p)@radix).astype(np.uint16)
    mods=digits[digits[:,0]==1]
    keep=np.zeros(len(ij),dtype=bool)
    l,r=ij.T
    assert (p-1)*np.abs(C).sum(axis=1).max()<2**52
    for j in range(0,len(mods),32):
        m=mods[j:j+32]
        k=len(m)
        P=np.zeros((337,k,8),dtype=np.int16)
        P[0,:,0]=1
        for d in range(336):
            a=-P[d,:,7:8]*m
            a[:,1:]+=P[d,:,:-1]
            P[d+1]=a%p
        w=(C@P.reshape(337,8*k).astype(np.float64)).astype(np.int64)
        R=((w.reshape(len(active),k,8)%p)@radix).astype(np.uint16)
        T=neg[R]
        for j0 in range(0,len(ij),8192):
            sl=slice(j0,j0+8192)
            keep[sl]|=(R[l[sl]]==T[r[sl]]).any(axis=1)
    ij=ij[keep]
surv=[(active[i],active[j]) for i,j in ij]
assert hashlib.sha256("".join(f"{t},{u}\n" for t,u in surv).encode()).hexdigest()=="9f1c2c40553f47e8d1d85777f881704f4cd02fad27204b4f71e5e6a75c45a4ce"

@cache
def divs(n):
    return tuple(map(int,divisors(n)))

@cache
def eval2(F):
    return sum(a<<i for i,a in enumerate(F))

@cache
def terms(F):
    return tuple((j,a) for j,a in enumerate(F[:-1]) if a)

def quo(A,F):
    d=len(F)-1
    if len(A)<=d:
        return None
    r=list(A)
    for k in range(len(r)-d-1,-1,-1):
        a=r[k+d]
        if a:
            for j,b in terms(F):
                r[k+j]-=a*b
    return tuple(r[d:]) if not any(r[:d]) else None

bases=defaultdict(list)
orders=Counter()
removed_count=0
for t,u in surv:
    A=list(cy(t))
    for j,a in enumerate(cy(u)):
        A[j]+=a
    A=tuple(A)
    y=eval2(A)
    for k in divs(phi[t]-phi[u]):
        F=cy(k)
        v=eval2(F)
        while y%v==0:
            Q=quo(A,F)
            if Q is None:
                break
            A,y=Q,y//v
            removed_count+=1
            orders[k]+=1
    assert A[0]==2 and A[-1]==1
    stride=gcd(*(i for i,a in enumerate(A) if a))
    B=A[::stride]
    if len(B)%2:
        B=min(B,tuple(-a if j%2 else a for j,a in enumerate(B)))
    bases[B].append((t,u))

# If B is irreducible and B(0)=2, B(x^s) is irreducible for EVERY s:
# the ideal of a root beta in the full ring of integers has norm 2,
# hence is prime of valuation one, and X^s-beta is Eisenstein there.
assert removed_count==9090
polys=list(bases)
print("Cyclotomic factors stripped:",removed_count,
      "distinct bases up to compression and sign:",len(polys),flush=True)
print("Native tools:",{s:shutil.which(s) for s in ("c++","gp","Singular")},
      "libraries:",{s:find_library(s) for s in ("flint","pari","ntl")},flush=True)

# Compute exact irreducibility certificates: a rational factor of degree j
# must occur as a subset sum of modular factor degrees at EVERY good prime.
src=r'''
#include <algorithm>
#include <bitset>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using P=vector<int>;
using Mask=bitset<340>;
int p,invv[256];
int red(int a){a%=p;return a<0?a+p:a;}
void trim(P& a){while(!a.empty()&&!a.back())a.pop_back();}
P remq(P a,const P& b,P *q=nullptr){
    int m=int(b.size())-1, d=int(a.size())-1-m;
    if(d<0)return a;
    if(q)q->assign(d+1,0);
    int inv=invv[b.back()];
    for(int k=d;k>=0;k--){
        int c=red(a[m+k])*inv%p;
        if(q)(*q)[k]=c;
        if(c)for(int j=0;j<m;j++)a[k+j]-=c*b[j];
    }
    a.resize(m);
    for(int &v:a)v=red(v);
    trim(a);return a;
}
P pgcd(P a,P b){
    while(!b.empty()){
        if(b.size()==1)return P{1};
        P r=remq(a,b);a.swap(b);b.swap(r);
    }
    if(!a.empty()){int c=invv[a.back()];for(int&v:a)v=v*c%p;}
    return a;
}
Mask refine(const P& raw,Mask want,int lim){
    int n=int(raw.size())-1;
    P f=raw,der(n);
    for(int&v:f)v=red(v);
    for(int i=1;i<=n;i++)der[i-1]=i*f[i]%p;
    trim(der);
    if(pgcd(f,der).size()!=1)return want;
    // Row j is X^(pj) modulo f. Use only bounded integer arithmetic:
    // unreduced dot products are at most 336*(p-1)^2.
    vector<P> row(n,P(n,0));
    row[0][0]=1;
    for(int j=1;j<n;j++){
        P a(n+p,0);
        copy(row[j-1].begin(),row[j-1].end(),a.begin()+p);
        P b=remq(a,f);
        copy(b.begin(),b.end(),row[j].begin());
    }
    P u(n,0),v(n),left=f; u[1]=1;
    Mask poss;poss.set(0);
    for(int k=1;k<=lim && 2*k<=int(left.size())-1;k++){
        fill(v.begin(),v.end(),0);
        for(int j=0;j<n;j++)if(u[j]){
            int c=u[j];
            for(int i=0;i<n;i++)v[i]+=c*row[j][i];
        }
        for(int i=0;i<n;i++)u[i]=v[i]%p;
        P a=u;a[1]=red(a[1]-1);trim(a);
        P g=pgcd(left,a);
        int d=int(g.size())-1;
        if(d){
            if(d%k)abort();
            for(int j=0;j<d/k;j++)poss|=poss<<k;
            if((poss&want)==want)return want;
            P q;
            if(!remq(left,g,&q).empty())abort();
            left.swap(q);
        }
    }
    // Either left is irreducible or all its factors are too large for lim.
    if(left.size()>1)poss|=poss<<(left.size()-1);
    return want&poss;
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    int n;
    while(cin>>n){
        P f(n+1);for(int&v:f)cin>>v;
        Mask want;for(int j=1;j<=n/2;j++)want.set(j);
        int last=0;
        for(int pp:{2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97}){
            if(want.none())break;
            p=pp;last=p;invv[1]=1;
            for(int i=2;i<p;i++)invv[i]=p-(p/i)*invv[p%i]%p;
            int lim=n/2;while(lim && !want[lim])lim--;
            want=refine(f,want,lim);
        }
        cout<<(want.none()?last:-1)<<'\n';
    }
}
'''
compiler=shutil.which("c++")
assert compiler
data="".join(f"{len(B)-1} "+" ".join(map(str,B))+"\n" for B in polys)
with tempfile.TemporaryDirectory() as tmp:
    exe=str(Path(tmp)/"degreecheck")
    subprocess.run([compiler,"-std=c++17","-O3","-x","c++","-","-o",exe],
                   input=src,text=True,check=True)
    # Both reducible controls must retain a possible proper degree.
    ctl=subprocess.check_output([exe],input="4 2 0 3 0 1\n3 2 3 3 1\n2 2 0 1\n",
                                text=True).split()
    assert ctl[:2]==["-1","-1"] and int(ctl[2])>0,ctl
    proofs=list(map(int,subprocess.check_output([exe],input=data,text=True).split()))
assert len(proofs)==len(polys)
todo=[B for B,p in zip(polys,proofs) if p==-1]
print("Modular full-irreducibility certificates by last prime:",sorted(Counter(proofs).items()),
      "unresolved bases:",len(todo),"elapsed seconds:",round(time.monotonic()-start),flush=True)

x=symbols("x")
done=0
todo.sort(key=lambda B:len(B))
for B in todo:
    if time.monotonic()-start>235:
        break
    F=Poly.from_list(list(reversed(B)),x,domain=ZZ)
    content,fac=F.factor_list()
    if content!=1 or fac!=[(F,1)]:
        print("EXACT SPLIT OF STRIPPED BASE",bases[B][0],B,fac,flush=True)
        break
    done+=1
rest=todo[done:]
print("Additional full rational factorizations:",done,
      "remaining bases:",len(rest),"remaining represented pairs:",sum(len(bases[B]) for B in rest))
if rest:
    packed=b"".join(struct.pack("<HHH",*bases[B][0],len(bases[B])) for B in rest)
    print("Remaining (t,u,represented-pair count), zlib/base85 packed little-endian uint16 triples:",
          base64.b85encode(zlib.compress(packed,9)).decode())
```
