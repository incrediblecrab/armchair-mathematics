```python
from itertools import product, permutations, combinations
from collections import Counter, defaultdict
from functools import reduce
from math import gcd
from tempfile import TemporaryDirectory
from pathlib import Path
from subprocess import run, PIPE, TimeoutExpired
from time import monotonic
import shutil

# Finish the height-two box search. In particular, do not stop at private
# size six. Both private blocks must span rank three in this enumeration.
def prim(v):
    g=gcd(*v)
    if next(x for x in v if x)<0: g=-g
    return tuple(x//g for x in v)
def cross(u,v):
    a,b,c=u; x,y,z=v
    return (b*z-c*y,c*x-a*z,a*y-b*x)
def dot(u,v): return sum(x*y for x,y in zip(u,v))
def bits(m):
    while m:
        v=m&-m; yield v.bit_length()-1; m^=v
def image(m,g): return sum(1<<g[i] for i in bits(m))

P=sorted({prim(v) for v in product(range(-2,3),repeat=3) if any(v)})
n=len(P); E=(1<<n)-1
G={tuple(P.index(prim(tuple(s[j]*v[perm[j]] for j in range(3)))) for v in P)
   for perm in permutations(range(3)) for s in product((-1,1),repeat=3)}
F=defaultdict(int)
for i,j in combinations(range(n),2):
    F[prim(cross(P[i],P[j]))]|=(1<<i)|(1<<j)
L=[[0]*n for _ in P]; C=set()
for v,f in F.items():
    base=sum(1<<i for i in range(n) if dot(v,P[i])>0)
    for i in bits(f):
        w=cross(v,P[i]); side=sum(1<<j for j in bits(f) if dot(w,P[j])>0)
        for t in (side,f^side^(1<<i)):
            for s in (base|t,base|t|(1<<i)): C.update((s,E^s))
    for i,j in combinations(bits(f),2): L[i][j]=L[j][i]=f
assert len(C)==2*(1+sum(f.bit_count()-1 for f in F.values()))
reps=[i for i in range(n) if min(g[i] for g in G)==i]
print("ambient planes/chambers/singleton orbits",n,len(C),len(reps),flush=True)

src=r'''
#include <iostream>
#include <vector>
#include <array>
#include <unordered_set>
#include <algorithm>
#include <cstdint>
using namespace std;
using U=uint64_t;
U L[64][64],par[64],rich[64],good[64],E,H,nodes;
int n,h,a;
bool p[66];
vector<array<int,64>> group;
vector<U> req;
unordered_set<U> seen;
U low(U x){return x&-x;}
int ix(U x){return __builtin_ctzll(x);}
int sz(U x){return __builtin_popcountll(x);}
U bit(int i){return U(1)<<i;}
U im(U x,const array<int,64>&g){
    U y=0;for(;x;x-=low(x)) y|=bit(g[ix(x)]);return y;
}
bool canonical(U R){
    for(auto &g:group){
        U y=im(R,g),d=y^R;
        if(d && (low(d)&y))return false;
    }
    return true;
}
bool spans(U x){
    if(sz(x)<3)return false;
    int i=ix(x),j=ix(x-low(x));return (x&~L[i][j])!=0;
}
void blue(U R,U B,U X){
    if(sz(B)+sz(X)<a)return;
    bool covered=true;
    for(U f:req) if(!(f&B)){
        covered=false;if(!(f&X))return;
    }
    if(covered && sz(B)>=a && p[sz(B)+1] && spans(B)){
        U m=R|B,key=m;
        for(auto &g:group)key=min(key,im(m,g));
        if(seen.insert(key).second)cout<<R<<" "<<B<<"\n";
    }
    while(X && sz(B)+sz(X)>=a){
        U u=low(X);X^=u;
        blue(R,B|u,X&good[ix(u)]);
    }
}
void red(U R,U X,U T){
    ++nodes;
    int k=sz(R);
    if(k>24 || sz(T)<max(4,k) || k+sz(X)<4)return;
    // In ascending-index lex order a noncanonical prefix cannot extend
    // to a canonical sorted color class.
    if(!canonical(R))return;
    U must=0;
    for(;;){
        U old=T;
        for(U f:req){
            U v=f&T;if(!v)return;
            if(v==low(v))must|=v;
        }
        for(U f:req){
            U v=f&must;if(v && (v!=low(v)))return;
            if(v)T&=~(f^v);
        }
        if(T==old)break;
        if(sz(T)<max(4,k))return;
    }
    if(!spans(T))return;
    for(U m=must;m;m-=low(m))X&=~par[ix(m)];
    for(U m=must;m;m-=low(m))for(U z=m-low(m);z;z-=low(z)){
        U f=L[ix(m)][ix(z)];
        if(!(f&(H|R|X)))return;
    }
    if(k>=4 && p[k+1] && spans(R)){
        a=k;
        for(U z=T;z;z-=low(z)){
            int i=ix(z);U g=par[i];
            for(U m=R;m;m-=low(m)){
                U f=L[i][ix(m)];
                if(sz(f&R)==1)g|=f;
            }
            good[i]=T&g&~bit(i);
        }
        U Y=T&~must;
        for(U m=must;m;m-=low(m))Y&=good[ix(m)];
        blue(R,must,Y);
    }
    while(X){
        U u=low(X);X^=u;int i=ix(u);
        size_t old=req.size();
        for(U m=R;m;m-=low(m)){
            U f=L[i][ix(m)];
            if(!(f&H))req.push_back(f);
        }
        red(R|u,X&rich[i],T&~par[i]);
        req.resize(old);
    }
}
int main(){
    int ng;cin>>n>>h>>ng;E=bit(n)-1;H=bit(h);
    for(int i=0;i<n;i++)for(int j=0;j<n;j++){
        cin>>L[i][j];
        if(sz(L[i][j])>=3)rich[i]|=bit(j);
    }
    for(int i=0;i<n;i++)par[i]=L[h][i];
    for(int k=0;k<ng;k++){
        array<int,64> row{};for(int i=0;i<n;i++)cin>>row[i];
        group.push_back(row);
    }
    for(int i=2;i<66;i++){
        p[i]=true;for(int j=2;j*j<=i;j++)if(i%j==0)p[i]=false;
    }
    red(0,E^H,E^H);
    cout<<"END "<<nodes<<" "<<seen.size()<<endl;
}
'''

def islat(m):
    xs=tuple(m)
    filters={sum(1<<i for i,v in enumerate(xs) if u&v==u) for u in xs}
    return all((f&g) in filters for f,g in combinations(filters,2))

start=monotonic()
tot=defaultdict(Counter)
with TemporaryDirectory(prefix="prime_box_") as tmp:
    cpp=Path(tmp)/"s.cpp"; exe=Path(tmp)/"s"
    cpp.write_text(src)
    run([shutil.which("g++") or "clang++","-std=c++17","-O3","-mpopcnt",
         str(cpp),"-o",str(exe)],check=True)
    for h in reps:
        if monotonic()-start>235: break
        H=1<<h; stab=[g for g in G if g[h]==h]
        A=[s for s in C if s&H]; W=[s for s in A if s^H in C]
        inp="\n".join(["%d %d %d"%(n,h,len(stab))]
                      +[" ".join(map(str,row)) for row in L]
                      +[" ".join(map(str,g)) for g in stab])
        try:
            out=run([str(exe)],input=inp,text=True,stdout=PIPE,check=True,
                    timeout=min(42,max(5,245-(monotonic()-start)))).stdout.splitlines()
        except TimeoutExpired:
            print("native search incomplete at h",P[h],flush=True);continue
        tail=out.pop().split()
        assert tail[0]=="END" and int(tail[2])==len(out)
        hist=Counter()
        for line in out:
            R,B=map(int,line.split()); S=R|B
            a,b=R.bit_count(),B.bit_count(); d=a+b
            # Recheck the defining conditions on the entire restricted lattice.
            assert not (R&B or S&H)
            assert all(not L[h][i]&B for i in bits(R))
            assert all((f&(S|H)).bit_count()<2 or
                       1 in ((f&R).bit_count(),(f&B).bit_count(),int(bool(f&H)))
                       for f in F.values())
            aff={x&S for x in A}; wall={x&S for x in W}
            assert len(aff)==(a+1)*(b+1)
            assert wall=={x for x in aff if (S^x) in aff}
            Q=[1+min(i,a,b,d-i) for i in range(d+1)]
            ok=match=0
            for s in wall:
                masks={s^x for x in aff}; u=[0]*(d+1)
                for x in masks: u[x.bit_count()]+=1
                if u!=Q: continue
                match+=1
                ok+=islat(masks|{H|(S^x) for x in masks})
            mult=(len(G)//len(stab))*len({image(S,g) for g in stab})
            z=tot[a,b]
            for key,value in (("orbits",1),("labeled",mult),("orbit_U",match),
                              ("orbit_lattice",ok),("labeled_U",mult*match),
                              ("labeled_lattice",mult*ok)):
                z[key]+=value
            hist[a,b]+=1
            if not ok:
                print("NEGATIVE singleton/red/blue",P[h],[P[i] for i in bits(R)],
                      [P[i] for i in bits(B)],"U matches",match,flush=True)
                import sympy as sp
                t=sp.symbols("t"); fac={(1,0),(1,1)}
                for s in aff:
                    u=[0]*(d+1)
                    for x in aff:u[(s^x).bit_count()]+=1
                    for v in (u,u[::-1],Q):
                        fac.update(tuple(f.monic().all_coeffs()) for f,e in
                                   sp.Poly.from_list(v,t).factor_list()[1])
                M=sum(len(c)-1 for c in fac)-1
                print("M,k",M,M+2,flush=True);raise SystemExit
        print("EXHAUSTED h",P[h],"nodes",tail[1],"orbits",dict(hist),
              "elapsed",round(monotonic()-start,1),flush=True)
print("totals",[(k,dict(v)) for k,v in sorted(tot.items())],flush=True)
```
