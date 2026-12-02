```python
# Eliminate y exactly before the final SAT query: a witness exists iff the
# true successor of some primitive x is not a neighbor. Represent all first
# occurrences in a rank-prefix block by a BDD, not a sampled list. At each
# binary split only the last word of the first child and first of the second
# child form a new consecutive pair. Export every displayed-distance >1 pair.
import os, shutil, subprocess, tempfile
from collections import Counter
from math import gcd
from pysat.solvers import Minisat22
import numpy as np

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;
struct Big {};
struct Node {int v,l,h;};
struct S {U first=0,last=0,count=0,bad=0;};
struct BDD {
    int n;
    vector<Node> a;
    unordered_map<U,int> unique, it, ac;
    unordered_map<U,S> sc;
    BDD(int nn):n(nn),a{{nn,0,0},{nn,1,1}} {}
    static U key(int v,int h,int l){return (U(v)<<42)|(U(h)<<21)|U(l);}
    int mk(int v,int h,int l){
        if(h==l)return h;
        U k=key(v,h,l);
        auto p=unique.find(k);
        if(p!=unique.end())return p->second;
        if(a.size()>180000 || it.size()+ac.size()>750000)throw Big();
        int id=a.size(); a.push_back({v,l,h});unique.emplace(k,id);return id;
    }
    int child(int id,int v,int b)const{
        return a[id].v!=v?id:(b?a[id].h:a[id].l);
    }
    // A selector is a word bit index, -1 (zero), or -2 (one).
    int br(int v,int h,int l){
        if(v<0)return v==-2?h:l;
        if(h==l)return h;
        int j=min(a[h].v,a[l].v);
        if(j>=v)return mk(v,child(h,v,1),child(l,v,0));
        U k=key(v,h,l);
        auto p=it.find(k);if(p!=it.end())return p->second;
        int hi=br(v,child(h,j,1),child(l,j,1));
        int lo=br(v,child(h,j,0),child(l,j,0));
        int z=mk(j,hi,lo);it.emplace(k,z);return z;
    }
    int intersect(int u,int v){
        if(u==0||v==0)return 0;
        if(u==1||u==v)return v;
        if(v==1)return u;
        if(u>v)swap(u,v);
        U k=(U(u)<<21)|U(v);
        auto p=ac.find(k);if(p!=ac.end())return p->second;
        int j=min(a[u].v,a[v].v);
        int hi=intersect(child(u,j,1),child(v,j,1));
        int lo=intersect(child(u,j,0),child(v,j,0));
        int z=mk(j,hi,lo);ac.emplace(k,z);return z;
    }
    int canonical(int L,U r){
        U prefix=r^(r>>1);
        vector<int>A(n);
        for(int j=0;j<n;j++)
            A[j]= j<L ? -1-int((prefix>>(L-1-j))&1) : j;
        A[n-1]=-2; // a nonconstant minimum ends in 1; impose it below
        int root=mk(n-1,1,0);
        for(int k=1;k<n && root;k++){
            vector<int>B=A;
            bool tie=true;
            for(int j=0;j<L;j++){
                int t=(j+k)%n;
                if(B[t]<0 && B[t]!=A[j]){tie=false;break;}
                B[t]=A[j];
            }
            int tail=1;
            if(tie){
                // Under equality of the two L-prefixes, compare remaining
                // bits in both possible incoming prefix parities.
                int s0=1,s1=1;
                for(int j=n-1;j>=L;j--){
                    int f=B[j],g=B[(j+k)%n];
                    int z0=br(f,br(g,s1,0),br(g,1,s0));
                    int z1=br(f,br(g,s0,1),br(g,0,s1));
                    s0=z0;s1=z1;
                }
                tail=(r&1)?s1:s0;
            }
            for(int j=L-1;j>=0;j--){
                int b=A[(j+k)%n];
                int good=1-int((r>>(L-1-j))&1);
                tail=A[j]==-2 ? br(b,tail,good) : br(b,good,tail);
            }
            root=intersect(root,tail);
        }
        return root;
    }
    S summary(int z,int j,int parity){
        if(!z)return {};
        if(j==n)return {0,0,1,0};
        U k=(U(z)<<8)|(j<<1)|parity;
        auto p=sc.find(k);if(p!=sc.end())return p->second;
        U bit=U(1)<<(n-1-j);
        S l=summary(child(z,j,parity),j+1,0);
        S h=summary(child(z,j,1-parity),j+1,1);
        if(parity){l.first|=bit;l.last|=bit;}
        else{h.first|=bit;h.last|=bit;}
        S s={l.count?l.first:h.first,h.count?h.last:l.last,l.count+h.count,
             l.bad+h.bad+U(l.count && h.count && __builtin_popcountll(l.last^h.first)>1)};
        sc.emplace(k,s);return s;
    }
    void emit(int z,int j,int p,U pre){
        if(!summary(z,j,p).bad)return;
        U bit=U(1)<<(n-1-j);
        int left=child(z,j,p),right=child(z,j,1-p);
        U lp=pre|(p?bit:0),rp=pre|(p?0:bit);
        S l=summary(left,j+1,0),h=summary(right,j+1,1);
        if(l.bad)emit(left,j+1,0,lp);
        if(l.count && h.count && __builtin_popcountll((lp|l.last)^(rp|h.first))>1)
            cout<<"PAIR "<<(lp|l.last)<<" "<<(rp|h.first)<<"\n";
        if(h.bad)emit(right,j+1,1,rp);
    }
};
int n,L0;
U countw=0,prevw=0,blocks=0,splitblocks=0,bads=0;
void block(int L,U r){
    U g=r^(r>>1);
    // This rejection uses only a first difference inside the fixed prefix.
    for(int k=1;k<L;k++){
        U mask=(U(1)<<(L-k))-1, diff=((g>>k)^g)&mask;
        if(diff){
            int pos=63-__builtin_clzll(diff);
            if((r>>(pos+k))&1)return;
        }
    }
    try{
        BDD b(n);
        int z=b.canonical(L,r);
        S s=b.summary(z,L,r&1);
        if(s.count){
            U pre=g<<(n-L),first=pre|s.first;
            if(countw && __builtin_popcountll(prevw^first)>1){
                cout<<"PAIR "<<prevw<<" "<<first<<"\n";bads++;
            }
            b.emit(z,L,r&1,pre);
            prevw=pre|s.last;countw+=s.count;bads+=s.bad;
        }
        blocks++;
    }catch(Big&){
        if(L>=n-1)throw runtime_error("BDD bound at singleton suffix");
        splitblocks++;block(L+1,2*r);block(L+1,2*r+1);
    }
}
int main(int argc,char**argv){
    n=atoi(argv[1]);L0=atoi(argv[2]);
    int sec=atoi(argv[3]);
    U start=argc>4?strtoull(argv[4],nullptr,10):0, r=start;
    auto t=chrono::steady_clock::now();
    for(;r<(U(1)<<(L0-1));r++){
        block(L0,r);
        if(chrono::duration<double>(chrono::steady_clock::now()-t).count()>sec){r++;break;}
    }
    cout<<"END "<<start<<" "<<r<<" "<<(U(1)<<(L0-1))<<" "<<countw<<" "
        <<bads<<" "<<blocks<<" "<<splitblocks<<" "<<prevw<<"\n";
}
'''

def rank(z):
    t = 0
    while z:
        t ^= z
        z >>= 1
    return t

def rots(z,n):
    m = (1<<n)-1
    return [((z<<k)&m) | (z>>(n-k)) for k in range(n)]

def C(n,t):
    if t == 0: return (1<<n)-2
    if t == 1<<n: return 0
    z = f'{t^(t>>1):0{n}b}'
    forbid = [z[:j]+str(1-int(z[j])) for j,b in enumerate(f'{t:0{n}b}') if b=='1']
    M = np.zeros((n,n),dtype=object)
    for i in range(n):
        for b in '01':
            s=z[:i]+b
            if not any(s.endswith(f) for f in forbid):
                j=next(j for j in reversed(range(n)) if s.endswith(z[:j]))
                M[i,j]+=1
    return int(np.trace(np.linalg.matrix_power(M,n)))-int(rank((1<<n)-1)>=t)

def cert(n,x,y):
    u,v=rank(x),rank(y)
    cnt=C(n,u+1)
    lo,hi=u+1,v
    while lo<hi:
        mid=(lo+hi)//2
        if C(n,mid+1)<cnt: hi=mid
        else:lo=mid+1
    assert lo==v
    mins=tuple(min(map(rank,rots(a,n))) for a in (x,y))
    near=[min(map(rank,rots(x^(1<<i),n))) for i in range(n)]
    d=min((x^b).bit_count() for b in rots(y,n))
    assert mins==(u,v) and cnt==C(n,v)>C(n,v+1) and d>1 and not any(u<t<=v for t in near)
    print("CERT",n,f'{x:0{n}b}',f'{y:0{n}b}',"minima",mins,"w",lo,
          "C",cnt,C(n,v),C(n,v+1),"period",len(set(rots(x,n))),"distance",d,
          "neighbor-minima-LSB-first",near,flush=True)

def residual(n,pairs,primitive):
    # Exact disjunction of the remaining possible consecutive pairs.
    # Require primitivity and at least two differences for every relative rotation.
    with Minisat22() as s:
        x=list(range(1,n+1)); y=list(range(n+1,2*n+1)); top=2*n
        sel=[]
        for a,b in pairs:
            top+=1; q=top;sel.append(q)
            for lits,val in ((x,a),(y,b)):
                for j,lit in enumerate(reversed(lits)):
                    s.add_clause([-q,lit if val>>j&1 else -lit])
        s.add_clause(sel)
        def dif(a,b):
            nonlocal top
            top+=1; d=top
            for cl in ([-a,-b,-d],[a,b,-d],[a,-b,d],[-a,b,d]):
                s.add_clause(cl)
            return d
        if primitive:
            for k in range(1,n):
                if n%k==0:
                    s.add_clause([dif(x[i],x[(i+k)%n]) for i in range(n)])
        for k in range(n):
            ds=[dif(x[i],y[(i+k)%n]) for i in range(n)]
            for j in range(n):
                s.add_clause(ds[:j]+ds[j+1:])
        if not s.solve():return False
        m=set(s.get_model())
        a,b=pairs[next(i for i,q in enumerate(sel) if q in m)]
        cert(n,a,b)
        return True

def run(exe,n,L,seconds):
    res=subprocess.run([exe,str(n),str(L),str(seconds)],capture_output=True,
                       text=True,check=True,timeout=seconds+15)
    lines=res.stdout.splitlines()
    start,stop,total,num,bad,blocks,splits,last=map(int,lines[-1].split()[1:])
    pairs=[tuple(map(int,line.split()[1:])) for line in lines[:-1]]
    assert len(pairs)==bad and len(set(pairs))==bad
    hist=Counter()
    for a,b in pairs:
        assert rank(a)<rank(b) and all(rank(z)>=rank(a) for z in rots(a,n))
        assert all(rank(z)>=rank(b) for z in rots(b,n))
        hist[(len(set(rots(a,n))),min((a^z).bit_count() for z in rots(b,n)))]+=1
    if n<=15:
        brute=[t^(t>>1) for t in range(1,1<<(n-1))
               if min(map(rank,rots(t^(t>>1),n)))==t]
        assert num==len(brute) and pairs==[(a,b) for a,b in zip(brute,brute[1:]) if (a^b).bit_count()>1]
    complete=(start==0 and stop==total)
    if complete:
        assert num==sum(1<<gcd(k,n) for k in range(n))//n-2
    print("BDD",n,"prefix-bits",L,"rank-blocks",start,stop,"of",total,
          "first-occurrences",num,"last-rank",rank(last),"displayed-bad",bad,
          "hist(period,rot-distance)",dict(sorted(hist.items())),
          "nonrejected-blocks",blocks,"extra-splits",splits,flush=True)
    if n==9:
        assert residual(n,pairs,False)
    hit=residual(n,pairs,True)
    print("SAT-RESIDUAL",n,"SAT" if hit else "UNSAT",
          "scope","all" if complete else f"internal to ranks below {stop<<(n-L)}",flush=True)
    return hit

with tempfile.TemporaryDirectory() as td:
    cc=next((p for p in (shutil.which("c++"),shutil.which("g++"),shutil.which("clang++")) if p),None)
    if cc is None:
        print("No C++ compiler available for BDD elimination")
    else:
        exe=os.path.join(td,"check")
        subprocess.run([cc,"-O3","-std=c++17","-x","c++","-","-o",exe],
                       input=src,text=True,check=True)
        for n,L,sec in [(9,4,3),(15,6,6),(38,14,54),(39,14,54),(40,15,54),(41,15,54)]:
            if run(exe,n,L,sec):break
```
