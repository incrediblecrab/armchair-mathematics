```python
import math
import shutil
import subprocess
import tempfile
import time
from collections import Counter
from functools import cache
from itertools import product
from pathlib import Path

import numpy as np

# Regenerate the Cauchy extraction and test it in this same run.
# The chamber checker uses signed, two's-complement 256-bit integers.
# A numerator-specific absolute bound is checked in Python before each call.
cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U = unsigned __int128;
struct Z { U lo, hi; };
Z small(int64_t x) { return {U(x), x<0 ? ~U(0) : U(0)}; }
Z operator+(Z a,Z b) {
    U c=a.lo+b.lo;
    return {c,a.hi+b.hi+U(c<a.lo)};
}
Z operator-(Z a,Z b) {
    return {a.lo-b.lo,a.hi-b.hi-U(a.lo<b.lo)};
}
int signclass(Z a) { return a.hi>>127 ? 2 : (a.lo || a.hi ? 0 : 1); }
struct Term { int i,j; int64_t a; };
int main() {
    ios::sync_with_stdio(false); cin.tie(nullptr);
    int r,N,M,nmu,lq,lt,nt;
    while(cin>>r>>N>>M>>nmu>>lq>>lt>>nt) {
        vector<Term> terms(nt);
        for(auto &t:terms) cin>>t.i>>t.j>>t.a;
        array<long long,3> finite{},newton{};
        array<vector<Z>,15> samples;
        int lowbad=0,highbad=0,fk=-1,fd=-1;
        int nk=-1,nh=-1,ns=-1,na=-1,nb=-1;
        for(int k=1;k<=M+15;k++) {
            vector<Z> v(N*k+M+1,Z{0,0});
            for(auto t:terms) {
                int d=t.i*k+t.j;
                v[d]=v[d]+small(t.a);
            }
            for(int p=0;p<15;p++) {
                Z acc{0,0};
                for(auto &x:v) { acc=acc+x; x=acc; }
                assert(!v.empty() && signclass(v.back())==1);
                v.pop_back();
            }
            if(k<=M) {
                int L=0,H=int(v.size())-1;
                while(L<=H && signclass(v[L])==1) L++;
                while(H>=L && signclass(v[H])==1) H--;
                assert(L<=H);
                lowbad+=(L!=k*lq+lt);
                highbad+=(H!=k*N+nmu || v[H].lo!=1 || v[H].hi!=0);
                for(int d=L;d<=H;d++) {
                    int c=signclass(v[d]);
                    finite[c]++;
                    if(c==2 && fk<0) { fk=k; fd=d; }
                }
            } else {
                assert(v.size()<=size_t((N+1)*k));
                v.resize((N+1)*k,Z{0,0});
                samples[k-M-1]=move(v);
            }
        }
        auto note=[&](Z x,int kind,int h,int s,int a,int b) {
            int c=signclass(x);
            newton[c]++;
            if(c==2 && nk<0) { nk=kind;nh=h;ns=s;na=a;nb=b; }
        };
        for(int h=0;h<=N;h++) {
            for(int s=0;s<M;s++) {
                Z line[15];
                for(int z=0;z<15;z++) line[z]=samples[z][h*(M+1+z)+s];
                for(int a=0;a<15;a++) {
                    note(line[0],0,h,s,a,0);
                    for(int z=0;z<14-a;z++) line[z]=line[z+1]-line[z];
                }
            }
            Z grid[15][15];
            for(int x=0;x<15;x++) for(int y=0;x+y<15;y++)
                grid[x][y]=samples[x+y][h*(M+1+x+y)+M+x];
            for(int b=0;b<15;b++) {
                Z line[15];
                for(int x=0;x+b<15;x++) line[x]=grid[x][0];
                for(int a=0;a+b<15;a++) {
                    note(line[0],1,h,-1,a,b);
                    for(int x=0;x+a+b<14;x++) line[x]=line[x+1]-line[x];
                }
                for(int x=0;x+b<14;x++) for(int y=0;x+y+b<14;y++)
                    grid[x][y]=grid[x][y+1]-grid[x][y];
            }
        }
        assert(newton[0]+newton[1]+newton[2]==(N+1LL)*(15*M+120));
        cout<<r;
        for(auto x:finite) cout<<" "<<x;
        for(auto x:newton) cout<<" "<<x;
        cout<<" "<<lowbad<<" "<<highbad<<" "<<fk<<" "<<fd
            <<" "<<nk<<" "<<nh<<" "<<ns<<" "<<na<<" "<<nb<<"\n";
    }
}
'''

n, Umax, D = 15, 7, 105
bits = 160
base = 1 << bits
focus, control = (6,4,3,2), (5,5,5)
assert 176*2**15*math.factorial(15)**3 < base//2

@cache
def parts(s, cap):
    if not s:
        return ((),)
    return tuple((a,)+p for a in range(min(s,cap),0,-1)
                 for p in parts(s-a,a))

@cache
def strips(mu):
    mult = Counter(mu)
    col = [sum(a>=c for a in mu) for c in range(1,mu[0]+1)]
    ans = []
    for z in product(*(range(b,a+1) for a,b in zip(mu,mu[1:]+(0,)))):
        nu = tuple(a for a in z if a)
        if nu == mu:
            continue
        diff = [h-sum(a>=c for a in nu) for c,h in enumerate(col,1)]+[0]
        ends = tuple(mult[c] for c in range(1,len(diff)) if diff[c-1] and not diff[c])
        ans.append((nu,sum(nu),ends))
    return ans

def phi(v, ends):
    for m in ends:
        v = v-(v << (bits*m))
    return v

def zeros():
    return np.zeros((Umax+1,D+1),dtype=object)

def factor(v,a,b,inv=False):
    if a==0:
        assert b and not inv
        v -= v << (bits*b)
        return
    while a<len(v):
        term = v[:-a] << (bits*b) if b else v[:-a].copy()
        if not inv:
            v[a:] -= term
            return
        v[a:] += term
        a,b = 2*a,2*b

def extract(mu,T):
    T=T.copy()
    nm=sum(i*a for i,a in enumerate(mu))
    for r in range(8):
        m=n-2*r
        E=T[r]
        for j in range(r+1,8):
            w=E.copy()
            e=j-r
            for h in range(e):
                factor(w,m-e+1+h,0)
                factor(w,h,1)
                factor(w,h+1,0,True)
                factor(w,m-e+h,1,True)
            T[j]-=w
        N=sum(a*(a-1)//2 for a in (n-r,r))
        w=E[:N+1].copy()
        for row,a in enumerate((n-r,r)):
            for c in range(1,a+1):
                factor(w,a-c+1,int(row==0 and c<=r))
        terms=[]
        for i,z in enumerate(w):
            j=0
            while z:
                b=z & (base-1)
                if b>=base//2: b-=base
                if b: terms.append((i,j,b))
                z=(z-b)>>bits
                j+=1
            assert j<=n+r+nm+1
        assert bool(terms)==(mu[0]<=n-r)
        if terms:
            assert terms[-1][0]==N
            yield r,N,nm,terms

def series(targets):
    need={()}
    def visit(mu):
        if mu not in need:
            need.add(mu)
            for nu,_,_ in strips(mu): visit(nu)
    for mu in targets: visit(mu)
    uses=Counter(nu for mu in need if mu for nu,_,_ in strips(mu))
    one=zeros()
    one[0,0]=1
    memo={(): (one,one)}
    for mu in sorted(need-{()},key=lambda p:(sum(p),p)):
        s=sum(mu)
        V,W=zeros(),zeros()
        for nu,m,ends in strips(mu):
            T,H=memo[nu]
            V[:,m:]+=phi(T[:,:D+1-m],ends)
            if s-m<=Umax: W[s-m:]+=phi(H[:m-s],ends)
            uses[nu]-=1
            if not uses[nu]: del memo[nu]
        T=V+W
        h=s
        while h<=D:
            T[:,h:]+=T[:,:-h].copy()
            h*=2
        if s<n: memo[mu]=(T,T-W)
        else: yield mu,T

def specialize(terms,k):
    v=[0]*(1+max(i*k+j for i,j,b in terms))
    for i,j,b in terms: v[i*k+j]+=b
    for _ in range(15):
        for d in range(1,len(v)): v[d]+=v[d-1]
        assert v.pop()==0
    return v

stats={}
issues=[]
def check(mu,T,exe):
    data=[]
    entries={}
    for r,N,nm,terms in extract(mu,T):
        M=max(j for i,j,b in terms)
        lo,lt,_=terms[0]
        assert max(abs(b) for _,_,b in terms)<2**63
        # Absolute bound after 15 prefix sums, and then <=14 differences.
        bound=(sum(abs(b) for _,_,b in terms)*
               math.comb(N*(M+15)+M+14,14))<<14
        assert bound<2**255
        data.append(f"{r} {N} {M} {nm} {lo} {lt} {len(terms)}\n")
        data.extend(f"{i} {j} {b}\n" for i,j,b in terms)
        entries[r]=(N,M,terms)
    res=subprocess.run([exe],input="".join(data),text=True,
                       stdout=subprocess.PIPE,check=True)
    lines=res.stdout.splitlines()
    assert len(lines)==len(entries)
    for line in lines:
        r,*v=map(int,line.split())
        assert len(v)==15
        N,M,terms=entries[r]
        stats[mu,r]=(N,M,*v[:8])
        if v[8]>=0 or v[10]>=0:
            issues.append((mu,r,v[8:]))
            if len(issues)<=6: print("inspect",issues[-1],flush=True)
        if r==5 and mu in (control,focus):
            print("source (10,5), target",mu,"N,M",N,M,
                  "finite (+,0 interior,-); Newton (+,0,-); support exceptions",v[:8],
                  "negative raw terms",sum(b<0 for i,j,b in terms),flush=True)
            lo=terms[0][0]
            print("lowest q coefficient",lo,[(j,b) for i,j,b in terms if i==lo])
            for k in (1,2,7,30,M):
                w=specialize(terms,k)
                L=next(d for d,b in enumerate(w) if b)
                H=max(d for d,b in enumerate(w) if b)
                mid=(L+H)//2
                print("k, support, first four, middle d and coefficient:",
                      k,(L,H),w[L:L+4],mid,w[mid],flush=True)
                if mu==control and k==30: assert w[1605]==7649649455461

def summary(name,selected):
    rows=[v for (mu,r),v in stats.items() if selected(mu,r)]
    if not rows: return
    totals=tuple(map(sum,zip(*(v[2:] for v in rows))))
    print(name,": entries",len(rows),"M range", (min(v[1] for v in rows),max(v[1] for v in rows)),
          "finite (+,0 interior,-), Newton (+,0,-), low/high exceptions:",totals,flush=True)
    return totals

clock=time.monotonic()
targets=parts(15,15)
assert len(targets)==176
with tempfile.TemporaryDirectory(prefix="degree15-",dir=".") as scratch:
    tmp=Path(scratch).resolve()
    src=tmp/"check.cpp"
    src.write_text(cpp)
    exe=str(tmp/"check")
    compiler=next((x for x in ("c++","g++","clang++") if shutil.which(x)),None)
    assert compiler,"No C++ compiler; use exact NumPy limb arithmetic in the next run."
    subprocess.run([compiler,"-O3","-std=c++17",str(src),"-o",exe],check=True)
    batches=[[focus,control]]+[[mu for mu in targets if mu[0]==a and mu not in (focus,control)]
                              for a in range(1,16)]
    for b,batch in enumerate(batches):
        for mu,T in series(batch):
            check(mu,T,exe)
        print("batch",b,"nonzero entries",len(stats),"elapsed",round(time.monotonic()-clock,1),
              flush=True)
assert len(stats)==sum(mu[0]<=15-r for mu in targets for r in range(8))
old=summary("three-variable (10,5)",lambda mu,r:r==5 and len(mu)<=3)
assert old[:6]==(292410,0,0,326343,159177,0)
summary("whole block",lambda mu,r:True)
summary("strictly two rows -> at least four parts",lambda mu,r:r>0 and len(mu)>=4)
for r0 in range(8):
    summary(str((15-r0,r0)),lambda mu,r:r==r0)
print("zero entries:",8*176-len(stats),"entries with an actual or Newton negative:",len(issues),
      "first ten:",issues[:10],flush=True)
```
