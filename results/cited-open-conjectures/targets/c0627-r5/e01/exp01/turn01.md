```python
import os, shutil, subprocess, tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
using namespace std;
using V=array<int,12>; // A1,B1,A2,B2,...,A6,B6
int q, target;
long long nodes, closed, repeats;
set<V> seen;
chrono::steady_clock::time_point deadline;

V canonical(V c) {
    auto sortpairs=[](V a) {
        for(auto bounds: {make_pair(0,2),make_pair(2,5)})
            for(int i=bounds.first;i<bounds.second;i++)
                for(int j=i+1;j<bounds.second;j++)
                    if(make_pair(a[2*j],a[2*j+1])<make_pair(a[2*i],a[2*i+1])) {
                        swap(a[2*i],a[2*j]); swap(a[2*i+1],a[2*j+1]);
                    }
        return a;
    };
    V a=sortpairs(c);
    for(int i=0;i<6;i++) swap(c[2*i],c[2*i+1]);
    return min(a,sortpairs(c));
}
bool witness(const V& c,V& w) {
    int a=0,b=0;
    for(int i=0;i<6;i++) {a+=c[2*i]; b+=c[2*i+1];}
    int yl=max(0,5*q-a), yh=min(5*q,b);
    for(int s=0;s<=yh-yl;s++) {
        int Y=(yl+yh)/2+((s%2)?(s+1)/2:-s/2);
        // d6 == -3Y (mod q); the capacity range has width less than 2q.
        int r=(q-(3*Y)%q)%q;
        for(int d6: {r,r-q}) {
            if(d6 < -c[11] || d6>c[10]) continue;
            int base[6], opt[5], n=0, sum=d6;
            bool ok=true;
            for(int i=0;i<5;i++) {
                int h=((-(Y+(i<2?d6:0)))%q+2*q)%q;
                bool high=h<=c[2*i], low=h-q>=-c[2*i+1];
                if(!high && !low) {ok=false; break;}
                base[i]=high?h:h-q;
                if(high && low) opt[n++]=i;
                sum+=base[i];
            }
            if(!ok) continue;
            int diff=sum-(5*q-2*Y);
            if(diff<0 || diff>q*n || diff%q) continue;
            base[5]=d6;
            for(int mask=0;mask<(1<<n);mask++) {
                if(__builtin_popcount((unsigned)mask)!=diff/q) continue;
                int d[6],L[6],U[6], sl=0,su=0;
                copy(base,base+6,d);
                for(int j=0;j<n;j++) if(mask>>j&1) d[opt[j]]-=q;
                for(int i=0;i<6;i++){
                    L[i]=max(0,-d[i]); U[i]=min(c[2*i+1],c[2*i]-d[i]);
                    sl+=L[i]; su+=U[i];
                }
                if(Y<sl || Y>su) continue;
                int rem=Y-sl;
                for(int i=0;i<6;i++) {
                    int z=min(rem,U[i]-L[i]); rem-=z;
                    w[2*i+1]=L[i]+z; w[2*i]=w[2*i+1]+d[i];
                }
                int len=accumulate(w.begin(),w.end(),0);
                if(len!=5*q || rem) throw logic_error("length");
                for(int i=0;i<12;i++)
                    if(w[i]<0 || w[i]>c[i]) throw logic_error("capacity");
                for(int j=0;j<5;j++){
                    int t=0;
                    for(int i=0;i<6;i++){
                        bool bit=i==5?j<2:i==j;
                        t+=w[2*i+!bit];
                    }
                    if(t%q) throw logic_error("coordinate");
                }
                return true;
            }
        }
    }
    return false;
}
V bad;
bool cover(V c) {
    c=canonical(c);
    if(!seen.insert(c).second) {repeats++; return true;}
    if((++nodes%128)==0 && chrono::steady_clock::now()>deadline)
        throw runtime_error("time limit");
    int budget=accumulate(c.begin(),c.end(),0)-target;
    V w{};
    // Any threshold-size descendant reduces each coordinate by at most budget.
    int shrink=min(budget,q-1);
    for(;;) {
        V t=c;
        for(int& v:t) v=max(0,v-shrink);
        if(witness(t,w)) break;
        if(!shrink) {bad=c; return false;}
        shrink/=2;
    }
    bool leaf=true;
    // To exclude w, a descendant must reduce some c[i] below w[i].
    for(int i=0;i<12;i++) if(w[i] && c[i]-w[i]+1<=budget) {
        leaf=false; V t=c; t[i]=w[i]-1;
        if(!cover(t)) return false;
    }
    closed+=leaf;
    return true;
}
int main(){
    for(q=8;q<=256;q*=2) {
        target=10*q-5; seen.clear(); nodes=closed=repeats=0;
        V c; c.fill(q-1);
        deadline=chrono::steady_clock::now()+chrono::seconds(24);
        try {
            bool all=cover(c);
            cout<<"q="<<q<<" "<<(all?"ALL threshold capacities have witnesses":"ZERO-FREE BOX")
                <<" nodes="<<nodes<<" closed="<<closed<<" memo_hits="<<repeats<<endl;
            if(!all) {
                int excess=accumulate(bad.begin(),bad.end(),0)-target;
                for(int &x:bad){int z=min(x,excess); x-=z; excess-=z;}
                cout<<"threshold capacities:"; for(int x:bad)cout<<" "<<x; cout<<endl;
                break;
            }
        } catch(const runtime_error& e) {
            cout<<"q="<<q<<" incomplete, "<<nodes<<" nodes: "<<e.what()<<endl;
        }
    }
}
'''
compiler = shutil.which("g++") or shutil.which("clang++")
if compiler:
    with tempfile.TemporaryDirectory() as td:
        p = Path(td)
        (p/"search.cpp").write_text(src)
        subprocess.run([compiler, "-std=c++17", "-O3", str(p/"search.cpp"), "-o", str(p/"search")], check=True)
        subprocess.run([str(p/"search")], check=True, timeout=220)
else:
    import itertools, numpy as np
    # Exhaustive q=8 fallback: bit i = the ith canonical capacity vector.
    q=8
    def compositions(n,k):
        if k==1:
            if n<q: yield (n,)
            return
        for d in range(min(n,q-1)+1):
            for tail in compositions(n-d,k-1): yield (d,)+tail
    def canon(c):
        def f(t):
            p=list(zip(t[::2],t[1::2]))
            return tuple(x for pair in sorted(p[:2])+sorted(p[2:5])+p[5:] for x in pair)
        return min(f(c),f(tuple(c[i^1] for i in range(12))))
    caps=np.array(sorted({canon(tuple(7-v for v in ds)) for ds in compositions(9,12)}))
    total=len(caps)
    bs=np.array(list(itertools.product(range(6),repeat=5)),dtype=int)
    def get(c):
        A,B=c[::2],c[1::2]
        for Y in range(max(0,40-sum(A)),min(40,sum(B))+1):
            d6=8*(bs.sum(axis=1)-5)-3*Y
            ds=np.column_stack((8*bs-Y,d6))
            ds[:,:2]-=d6[:,None]
            L=np.maximum(0,-ds); U=np.minimum(B,A-ds)
            hits=np.flatnonzero((L<=U).all(axis=1)&(L.sum(axis=1)<=Y)&(Y<=U.sum(axis=1)))
            if len(hits):
                i=hits[0]; y=L[i].copy(); left=Y-sum(y)
                for j in range(6):
                    z=min(left,U[i,j]-y[j]); y[j]+=z; left-=z
                return np.column_stack((ds[i]+y,y)).ravel()
    n=0
    while len(caps):
        w=get(caps[0])
        if w is None:
            print("q=8 zero-free capacities:",caps[0]); break
        n+=1; caps=caps[~(caps>=w).all(axis=1)]
    else:
        print("q=8 ALL",total,"symmetry classes covered by",n,"witnesses")
```
