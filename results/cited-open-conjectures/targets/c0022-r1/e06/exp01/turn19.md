```python
from bisect import bisect_left, bisect_right
from collections import Counter
from functools import lru_cache
from math import isqrt
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
import subprocess
import numpy as np
import sympy as sp

# Close the permutation-character screen from turn 18. Each tuple gives
# (degree, upper bound on rank, upper bound on nonmetric diameter, lower
# bound on nontrivial constituent dimension). Taking the bounds separately
# only enlarges the search. No assumption of existence of H is made.
profiles = {
    "M11": (7920, [(132,8,5,10),(165,8,5,10),(220,12,7,10)]),
    "M12": (95040, [(264,10,7,11),(396,10,7,16),(440,12,9,11),
                     (495,11,8,11),(660,12,9,11)]),
    "M22": (443520, [(385,8,5,21),(462,8,5,21),(616,12,7,21),
                     (770,12,7,21),(1232,8,6,21),(1386,12,7,21),
                     (1540,12,9,21)]),
    "J2": (604800, [(560,10,7,21),(840,7,5,63),(1008,11,8,14),(1050,12,9,36)])
}

# Native integer enumeration is optional. Only candidate arrays and counts
# cross the process boundary; the spectral certificates below use QQ.
native = r"""
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
int n,H,R,D,d,k,b[13],c[13],a[13],s[13];
long long local;
vector<int> cost;
unordered_map<int,vector<int>> cache;
const vector<int>& divs(int v){
    auto p=cache.find(v);
    if(p!=cache.end()) return p->second;
    vector<int> out;
    for(int h=1;h*h<=v;++h) if(v%h==0){
        out.push_back(h); if(h*h!=v)out.push_back(v/h);
    }
    sort(out.begin(),out.end());
    return cache.emplace(v,move(out)).first->second;
}
bool intersections(){
    int prev[13][13]={},cur[13][13]={},rem[13][13]={},next[13][13]={};
    for(int j=0;j<=d;++j){
        prev[j][j]=1; cur[j][j]=a[j];
        if(j)cur[j][j-1]=c[j];
        if(j<d)cur[j][j+1]=b[j];
        for(int l=0;l<=d;++l){
            rem[j][l]=s[l]-cur[j][l]-prev[j][l];
            if(rem[j][l]<0)return false;
        }
    }
    for(int i=1;i<d;++i){
        for(int j=0;j<=d;++j)for(int l=0;l<=d;++l){
            long long z=1LL*(a[j]-a[i])*cur[j][l]-1LL*b[i-1]*prev[j][l];
            if(j)z+=1LL*c[j]*cur[j-1][l];
            if(j<d)z+=1LL*b[j]*cur[j+1][l];
            if(z<0 || z>1LL*c[i+1]*rem[j][l] || z%c[i+1])return false;
            next[j][l]=z/c[i+1]; rem[j][l]-=next[j][l];
        }
        for(int j=0;j<=d;++j)for(int l=0;l<=d;++l){
            prev[j][l]=cur[j][l];cur[j][l]=next[j][l];
        }
    }
    for(int j=0;j<=d;++j)for(int l=0;l<=d;++l)if(rem[j][l])return false;
    return true;
}
void visit(int i,int used,int spent){
    if(spent+max(d-i,cost[n-used])>R)return;
    if(i==d){
        a[i]=k-c[i];b[i]=0;
        if(used!=n || a[i]>=s[i] || (a[i]*s[i])%2)return;
        ++local;
        if(!intersections())return;
        cout<<d;
        for(int j=0;j<d;++j)cout<<" "<<b[j];
        for(int j=1;j<=d;++j)cout<<" "<<c[j];
        cout<<"\n";
        return;
    }
    int j=i+1,rest=0;
    for(int t=max(j+1,d-j+1);t<=d;++t)rest+=s[d-t];
    int lower=s[min(i,d-j)];
    int upper=min((n-used-rest)/(1+max(0,d-2*j)),(R-spent-(d-j))*H);
    if(j==d)lower=upper=n-used;
    if(lower<=0||lower>upper)return;
    for(int bi=max({1,c[min(i,d-i)],k-c[i]-s[i]+1});
        bi<=min(b[i-1],k-c[i]);++bi){
        b[i]=bi;a[i]=k-bi-c[i];
        if((s[i]*a[i])%2)continue;
        int mass=s[i]*bi;
        int low=max({c[i],(mass+upper-1)/upper,(i==1?2*a[1]-k+3:1)});
        int high=min({s[i],mass/lower,b[min(i,d-j)]});
        if(low>high)continue;
        const auto& ds=divs(mass);
        for(auto it=lower_bound(ds.begin(),ds.end(),low);it!=ds.end()&&*it<=high;++it){
            int cj=*it,nj=mass/cj,ns=spent+cost[nj],left=n-used-nj;
            if(left<0||ns+max(cost[left],d-j)>R||(n*nj)%2)continue;
            c[j]=cj;s[j]=nj;
            int c2=c[2],mix=a[i]+a[i-1]-a[1];
            if(mix<0)continue;
            int diag=c[i]*b[i-1]+a[i]*a[i]+bi*cj-a[1]*a[i]-k;
            if(diag<0||diag>c2*(s[i]-1-a[i])||diag%c2)continue;
            int v=b[i-1]*bi;
            if(v>c2*nj||v%c2)continue;
            v=cj*c[i];if(v>c2*s[i-1]||v%c2)continue;
            v=c[i]*mix;if(v>c2*(s[i-1]-c[i])||v%c2)continue;
            v=b[i-1]*mix;if(v>c2*(s[i]-b[i-1])||v%c2)continue;
            visit(j,used+nj,ns);
        }
    }
}
int main(int argc,char** argv){
    n=atoi(argv[1]);H=atoi(argv[2]);R=atoi(argv[3]);D=atoi(argv[4]);
    cost.assign(n+1,n+1);cost[0]=0;
    const auto& ds=divs(H);
    for(int v=1;v<=n;++v)for(int t:ds){
        if(t>v)break;cost[v]=min(cost[v],1+cost[v-t]);
    }
    for(d=5;d<=D;++d)for(k=2;k<=(n-2)/(d-1);++k){
        if((n*k)%2)continue;
        b[0]=s[1]=k;s[0]=c[1]=1;a[0]=c[0]=0;
        visit(1,1+k,1+cost[k]);
    }
    cout<<"TOTAL "<<local<<"\n";
}
"""

def matrix(b,c):
    k=b[0]
    B=b+(0,); C=(0,)+c
    A=tuple(k-i-j for i,j in zip(B,C))
    return np.diag(A)+np.diag(b,1)+np.diag(c,-1)

def shell_sizes(b,c):
    s=[1]
    for v,w in zip(b,c):
        q,rem=divmod(s[-1]*v,w)
        assert not rem and q>0
        s.append(q)
    return s

def all_intersections(b,c):
    T=matrix(b,c)
    sizes=shell_sizes(b,c)
    prev,cur=np.eye(len(T),dtype=np.int64),T
    rem=np.array(sizes)[None,:]-prev-cur
    if (rem<0).any(): return False
    for i in range(1,len(b)):
        v=T@cur-T[i,i]*cur-b[i-1]*prev
        if (v<0).any() or (v>c[i]*rem).any() or (v%c[i]).any(): return False
        prev,cur=cur,v//c[i]
        rem-=cur
    return not rem.any()

@lru_cache(maxsize=40000)
def divs(v):
    low=[j for j in range(1,isqrt(v)+1) if v%j==0]
    return tuple(low+[v//j for j in reversed(low) if j*j!=v])

def portable(n,H,R,D):
    # Independent Python version of the same search if no compiler exists.
    ds=divs(H); cost=[0]
    for i in range(1,n+1): cost.append(1+min(cost[i-j] for j in ds if j<=i))
    found=[]; local=0
    for d in range(5,D+1):
        for k in range(2,(n-2)//(d-1)+1):
            if k*n%2: continue
            def rec(b,c,a,s,used,spent):
                nonlocal local
                i=len(b)
                if spent+max(d-i,cost[n-used])>R: return
                if i==d:
                    ai=k-c[i]
                    if used!=n or ai>=s[i] or ai*s[i]%2: return
                    local+=1
                    if all_intersections(b,c[1:]): found.append((b,c[1:]))
                    return
                j=i+1
                rest=sum(s[d-t] for t in range(max(j+1,d-j+1),d+1))
                lo=s[min(i,d-j)]
                hi=min((n-used-rest)//(1+max(0,d-2*j)),(R-spent-(d-j))*H)
                if j==d: lo=hi=n-used
                if lo<=0 or lo>hi: return
                for bi in range(max(1,c[min(i,d-i)],k-c[i]-s[i]+1),min(b[-1],k-c[i])+1):
                    ai=k-c[i]-bi
                    if ai*s[i]%2: continue
                    a1=ai if i==1 else a[1]
                    m=s[i]*bi
                    lower=max(c[i],(m+hi-1)//hi,2*a1-k+3 if i==1 else 1)
                    upper=min(s[i],m//lo,(b+(bi,))[min(i,d-j)])
                    if lower>upper: continue
                    vs=divs(m)
                    for cj in vs[bisect_left(vs,lower):bisect_right(vs,upper)]:
                        nj=m//cj; left=n-used-nj; ns=spent+cost[nj]
                        if left<0 or ns+max(cost[left],d-j)>R or n*nj%2: continue
                        c2=cj if i==1 else c[2]
                        mix=ai+a[-1]-a1
                        vals=[(c[i]*b[-1]+ai*ai+bi*cj-a1*ai-k,s[i]-1-ai),
                              (b[-1]*bi,nj),(cj*c[i],s[i-1]),
                              (c[i]*mix,s[i-1]-c[i]),(b[-1]*mix,s[i]-b[-1])]
                        if any(v<0 or v>c2*cap or v%c2 for v,cap in vals): continue
                        rec(b+(bi,),c+(cj,),a+(ai,),s+(nj,),used+nj,ns)
            rec((k,),(0,1),(0,),(1,k),1+k,1+cost[k])
    return local,found

def modular_trace(T,n):
    # In characteristic p, tr(A^(jp))=tr(A^j)^p=tr(A^j).
    # In a DR graph, tr(A^j)=n*(T^j)[0,0]. This is only a rejection
    # test: every survivor still gets a characteristic-zero calculation.
    for p in (13,17,19,23):
        if not n%p: continue
        m=p
        base=T%p; V=np.eye(len(T),dtype=np.int64)
        while m:
            if m&1: V=V@base%p
            base=base@base%p; m//=2
        a=b=np.eye(len(T),dtype=np.int64)[0]
        for j in range(len(T)):
            a=a@T%p; b=b@V%p
            if a[0]!=b[0]: return False
    return True

x=sp.Symbol("x")
X=sp.Poly(x,x,domain=sp.QQ)
one=sp.Poly(1,x,domain=sp.QQ)
def certify(b,c,n):
    d,k=len(b),b[0]
    B=b+(0,); C=(0,)+c
    a=[k-i-j for i,j in zip(B,C)]
    def continuant(s):
        p,q=one,X-a[s]
        for i in range(s+1,d+1): p,q=q,(X-a[i])*q-B[i-1]*C[i]*p
        return q
    chi,tail=continuant(0),continuant(1)
    fcts=chi.factor_list()[1]
    weights=[]
    for f,m in fcts:
        assert m==1
        den,num=chi.diff().rem(f),(n*tail).rem(f)
        mult=num.LC()/den.LC()
        if not(mult.is_Integer and mult>0 and num==mult*den): return None
        weights.append((f,int(mult)))
    assert sum(f.degree()*m for f,m in weights)==n
    iso=chi.intervals(eps=sp.Rational(1,10**9))
    assert len(iso)==d+1 and all(m==1 for _,m in iso)
    lo,hi=iso[-2][0]
    f,=[v for v,_ in fcts if (v.eval(lo)==0 if lo==hi else v.count_roots(lo,hi))]
    u=[one,X.mul_ground(sp.Rational(1,k))]
    for j in range(1,d):
        u.append(((X-a[j])*u[-1]-C[j]*u[-2]).mul_ground(sp.Rational(1,B[j])))
    def delta(i,j):
        p=(i*i*(one-u[j])-j*j*(one-u[i])).rem(f)
        if p.is_zero: return 0,sp.S.Zero
        if p.degree()==0 or lo==hi:
            v=p.eval(lo)
            return int(sp.sign(v)),v
        l,h=lo,hi
        while True:
            low=high=0
            for z in p.all_coeffs():
                v=(low*l,low*h,high*l,high*h)
                low,high=min(v)+z,max(v)+z
            if low>0 or high<0: return int(sp.sign(low)),p.as_expr()
            l,h=f.refine_root(l,h,eps=(h-l)/8)
    return (min(m for v,m in weights if v.eval(k)!=0),f.as_expr(),(lo,hi),
            [(i,delta(i,d-1),delta(i,d)) for i in range(d//2+1,d-1)],delta(d-1,d))

with TemporaryDirectory() as tmp:
    cc=shutil.which("c++") or shutil.which("g++")
    if cc:
        src=Path(tmp)/"sieve.cc"; exe=Path(tmp)/"sieve"
        src.write_text(native,encoding="ascii")
        subprocess.run([cc,"-std=c++17","-O2",str(src),"-o",str(exe)],check=True)
    def enumerate_case(n,H,R,D):
        if not cc: return portable(n,H,R,D)
        text=subprocess.check_output([str(exe),*map(str,(n,H,R,D))],text=True)
        rows=text.splitlines()
        assert rows[-1].startswith("TOTAL ")
        found=[]
        for row in rows[:-1]:
            d,*v=map(int,row.split())
            b,c=tuple(v[:d]),tuple(v[d:])
            assert len(c)==d and sum(shell_sizes(b,c))==n and all_intersections(b,c)
            found.append((b,c))
        return int(rows[-1].split()[1]),found

    for n,H,R,D,key in [
        (64,720,7,6,((6,5,4,3,2,1),(1,2,3,4,5,6))),
        (532,330,12,5,((45,44,36,9,1),(1,9,36,44,45)))]:
        cnt,found=enumerate_case(n,H,R,D)
        assert key in found and modular_trace(matrix(*key),n)
        cert=certify(*key,n)
        assert cert and cert[-1][0]==(-1 if n==64 else 1)
        if n==64 and cc: assert (cnt,set(found))==(lambda z:(z[0],set(z[1])))(portable(n,H,R,D))
        print("Positive control",n,"same-index comparisons and endpoint:",cert[-2:],flush=True)

    for name,(order,pp) in profiles.items():
        total=Counter(); sign=Counter(); ends=Counter()
        for n,R,D,mindim in pp:
            assert order%n==0
            local,found=enumerate_case(n,order//n,R,D)
            C=Counter(local=local,all_intersections=len(found))
            for b,c in found:
                if not modular_trace(matrix(b,c),n): continue
                C["trace_congruences"]+=1
                cert=certify(b,c,n)
                if cert is None: continue
                C["integral_multiplicities"]+=1
                m,f,box,comparisons,end=cert
                # No nontrivial homomorphism of a sporadic simple group to
                # C2: it cannot interchange the two sides of a connected
                # bipartite graph, hence cannot act transitively on it.
                bip=all(bi+ci==b[0] for bi,ci in zip(b+(0,),(0,)+c))
                if bip: C["bipartite_impossible"]+=1
                if m<mindim: C["undersized_eigenspace"]+=1
                if not bip and m>=mindim: C["not_excluded_by_these_tests"]+=1
                sign.update((s[0],t[0]) for _,s,t in comparisons)
                ends[end[0]]+=1
                print("Arithmetic survivor",name,n,b,c,"min multiplicity",m,
                      "bipartite?",bip,"theta1 factor/interval",f,box,
                      "D sign and polynomial/value at theta1:",comparisons,end,flush=True)
            total.update(C)
            print(name,n,dict(C),flush=True)
        print("COMPLETE",name,"degree profiles",len(pp),"totals",dict(total),
              "interior sign pairs",dict(sign),"endpoint signs",dict(ends),flush=True)
```
