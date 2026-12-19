```python
from collections import Counter, defaultdict
from functools import cache
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run
from shutil import which
import numpy as np

# Unmatched class, all physical facets, without bounding lambda or nu.
# Fix only p,q and d_i=nu_i-lambda_i. For a row-count array T satisfying
# content and the lattice word tests, column strictness is an orthant in
# the seven lambda gaps g. In particular the count is monotone on g-boxes.
# In a verified margin-one puzzle, the j-th slice adds just s_j(T,g)>=1.
# Its kth projected set is the union, over k distinct ordered arrays, of
# intersections of their orthants and these k linear inequalities. Summing
# slice counts gives the ordinary orthant count: each accepted array occurs
# in exactly one slice. Evaluate that combined projection by box subdivision.

V = [(i,j) for i in range(9) for j in range(i,9)]
ix = {v:k for k,v in enumerate(V)}
op = defaultdict(list)
def edge(a,b):
    return tuple(sorted((a,b)))
def tri(a,b,c):
    for u,v,w in ((a,b,c),(b,c,a),(c,a,b)):
        op[edge(u,v)].append(w)
for i in range(8):
    for j in range(i,8):
        tri((i,j),(i,j+1),(i+1,j+1))
        if j>i:
            tri((i,j),(i+1,j+1),(i+1,j))
E = sorted(e for e,ws in op.items() if len(ws)==2)
idx = {e:i for i,e in enumerate(E)}
sl = np.zeros((84,45),dtype=int)
for k,(a,b) in enumerate(E):
    c,d = op[a,b]
    for v,z in ((a,1),(b,1),(c,-1),(d,-1)):
        sl[k,ix[v]] += z
allowed = ((0,0,0),(1,1,1),(0,1,2),(1,2,0),(2,0,1))
@cache
def strips(word):
    L=len(word)
    i=8-L
    res=[]
    def walk(s,left,d,top,mask):
        j=i+s
        a,b,c=(i,j),(i,j+1),(i+1,j+1)
        for bot,r,dl in allowed:
            if bot!=word[s] or dl!=d:
                continue
            m=mask
            for z,u,v in ((bot,a,b),(r,b,c),(d,a,c)):
                if z==2:
                    if edge(u,v) not in idx:
                        break
                    m |= 1<<idx[edge(u,v)]
            else:
                if s==L-1:
                    if r<2:
                        res.append((top,r,left,m))
                else:
                    for dn,t,rr in allowed:
                        if rr==r:
                            walk(s+1,left,dn,top+(t,),m)
    for d in (0,1):
        walk(0,d,d,(),0)
    return res
@cache
def puzzles(word):
    if not word:
        return [(0,0,0)]
    return [((J<<1)|r,(K<<1)|d,m|s)
            for top,r,d,m in strips(word) for J,K,s in puzzles(top)]
paths=[[(0,i) for i in range(9)],[(i,8) for i in range(9)],[(i,i) for i in range(9)]]
B=np.zeros((3,256,45),dtype=int)
for a,path in enumerate(paths):
    for m in range(1,256):
        b=m&-m
        t=b.bit_length()-1
        B[a,m]=B[a,m^b]
        B[a,m,ix[path[t+1]]]+=1
        B[a,m,ix[path[t]]]-=1
F=[]
for I in range(1,255):
    sols=defaultdict(list)
    for J,K,s in puzzles(tuple((I>>i)&1 for i in range(8))):
        sols[J,K].append(s)
    for (J,K),ss in sols.items():
        lhs=B[0,I]+B[1,J]-B[2,K]
        for s in ss:
            assert np.array_equal(lhs,sl[[k for k in range(84) if s>>k&1]].sum(axis=0))
        if len(ss)==1:
            w=[(I&((1<<t)-1)).bit_count()-(K&((1<<t)-1)).bit_count() for t in range(1,8)]
            assert min(w)>=0
            F.append((I,J,K,*w))
assert len(F)==8499
print("Verified all 8499 rigid margins in the working orientation.",flush=True)

# For fixed size S=|mu| each strict boundary has positive d_i (the
# complementary rank-seven Weyl facets). Also every subset of d has sum
# strictly less than the corresponding prefix sum of mu, by (I,[r],I).
# Capping g at S+2 preserves all distinctions margin<1, =1, >1:
# the constant term mu_J-d_K is >=-S and all gap coefficients are
# nonnegative integers. It preserves column tests as d_i<=S. Thus the
# boxes below represent all integral gap sizes, rather than a bounded sample.
cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using A=array<int,7>;
struct Fac {int I,J,K; A w;};
vector<Fac> fs;
int p,q,S,d[8],cst[8500];
long long nd,eligible,boxes,threeBoxes,nonStrict,facetChecks;
bool found=false,timeout_=false;
chrono::steady_clock::time_point started;
A witness;
int witnessFacet=-1;

int fillrows(const A& g,int r,int n1,int n2,int n3,int above1,int above2,int cap){
    if(r==8) return n1==p+q && n2==q && n3==q;
    int a=d[r], gap=r?g[r-1]:S;
    if(a>gap+above1+above2) return 0;
    int out=0;
    for(int z=max(0,a-gap-above1); z<=min({q-n3,n2-n3,a}); ++z){
        for(int y=max({0,a-z-gap,a-z-(p+q-n1)}); y<=min({a-z,q-n2,n1-n2}); ++y){
            int x=a-z-y;
            out+=fillrows(g,r+1,n1+x,n2+y,n3+z,x,y,cap-out);
            if(out>=cap) return cap;
        }
    }
    return out;
}
int count4(const A& g){return fillrows(g,0,0,0,0,0,0,4);}
int margin(int k,const A& g){
    int v=cst[k];
    for(int i=0;i<7;i++)v+=fs[k].w[i]*g[i];
    return v;
}
int minmargin(const A& g){
    int v=100000;
    for(int k=0;k<(int)fs.size();k++){
        v=min(v,margin(k,g));
        if(v<1) break;
    }
    return v;
}
// At fixed target margin, maximize every gap absent from that form.
// This can only improve other Horn margins and preserves the count
// throughout a box certified to have count exactly three.
bool onfacet(int k,int i,int rem,A& x,const A& lo,const A& hi){
    if(rem<0)return false;
    if(i==7)return rem==0 && minmargin(x)>=1;
    int w=fs[k].w[i];
    if(!w){
        x[i]=hi[i];
        return onfacet(k,i+1,rem,x,lo,hi);
    }
    for(int v=0;v<=min(hi[i]-lo[i],rem/w);v++){
        x[i]=lo[i]+v;
        if(onfacet(k,i+1,rem-w*v,x,lo,hi))return true;
    }
    return false;
}
void solve(A lo,A hi,bool knownStrictTop=false){
    boxes++;
    int L=count4(lo);
    if(L==4)return;
    int U=count4(hi);
    if(U<3)return;
    if(L==3 && U==3){
        threeBoxes++;
        if(!knownStrictTop && minmargin(hi)<1){nonStrict++;return;}
        for(int k=0;k<(int)fs.size();k++){
            int b=margin(k,lo);
            if(b>1 || margin(k,hi)<1)continue;
            facetChecks++;
            A x=hi;
            if(onfacet(k,0,1-b,x,lo,hi)){
                found=true; witness=x;witnessFacet=k;return;
            }
        }
        return;
    }
    int j=-1,best=0;
    for(int i=0;i<7;i++){
        int w=min(hi[i],d[i+1])-lo[i];
        if(w>best){best=w;j=i;}
    }
    assert(j>=0);
    A l=lo,h=hi;
    h[j]=lo[j]+best/2;l[j]=h[j]+1;
    solve(l,hi,knownStrictTop);
    if(!found)solve(lo,h,false);
}
void composition(int i,int rem){
    if(found||timeout_)return;
    if(i<7){
        for(int x=1;x<=rem-(7-i);x++){
            d[i]=x;composition(i+1,rem-x);
            if(found||timeout_)break;
        }
        return;
    }
    d[7]=rem;
    nd++;
    if(nd%128==0 && chrono::steady_clock::now()-started>chrono::seconds(238)){
        timeout_=true;return;
    }
    array<int,8> v;
    copy(d,d+8,v.begin());sort(v.rbegin(),v.rend());
    if(v[0]>=p+q || v[0]+v[1]>=p+2*q)return;
    eligible++;
    A lo,hi;
    for(int j=0;j<7;j++){lo[j]=max(1,1+d[j+1]-d[j]);hi[j]=S+2;}
    // Usually this single orthant already projects four hives.
    if(count4(lo)==4){boxes++;return;}
    if(count4(hi)<3){boxes++;return;}
    int ds[256]={},mu[256]={};
    for(int m=1;m<256;m++){
        int t=__builtin_ctz(m);
        ds[m]=ds[m&(m-1)]+d[t];
        mu[m]=mu[m&(m-1)]+(t==0?p+q:t<3?q:0);
    }
    for(int k=0;k<(int)fs.size();k++)cst[k]=mu[fs[k].J]-ds[fs[k].K];
    solve(lo,hi,false);
}
int main(){
    int nf; cin>>nf; fs.resize(nf);
    for(auto &f:fs){cin>>f.I>>f.J>>f.K;for(int &v:f.w)cin>>v;}
    started=chrono::steady_clock::now();
    for(S=8;S<=17;S++)for(q=1;3*q<S;q++){
        p=S-3*q;
        nd=eligible=boxes=threeBoxes=nonStrict=facetChecks=0;
        composition(0,S);
        cout<<(timeout_?"PARTIAL ":found?"SURVIVOR ":"COMPLETE ")
            <<p<<" "<<q<<" "<<nd<<" "<<eligible<<" "<<boxes<<" "<<threeBoxes
            <<" "<<nonStrict<<" "<<facetChecks<<endl;
        if(found){
            cout<<"d";for(int v:d)cout<<" "<<v;
            cout<<" g";for(int v:witness)cout<<" "<<v;
            auto f=fs[witnessFacet];
            cout<<" facet "<<f.I<<" "<<f.J<<" "<<f.K<<endl;
        }
        if(found||timeout_)return 0;
    }
}
'''
compiler=which("c++") or which("g++") or which("clang++")
assert compiler, "A C++ compiler is needed for the orthant evaluator"
with TemporaryDirectory(prefix="lr_margin_projection_") as tmp:
    src=Path(tmp)/"project.cpp"
    exe=Path(tmp)/"project"
    src.write_text(cpp)
    run([compiler,"-std=c++17","-O3",str(src),"-o",str(exe)],check=True)
    data=str(len(F))+"\n"+"\n".join(" ".join(map(str,f)) for f in F)+"\n"
    proc=run([str(exe)],input=data,text=True,capture_output=True,check=True)
    print("Status p q positive-d-vectors necessary-strict-vectors boxes "
          "constant-three-boxes rejected-by-Horn-at-top target-facet-intersections")
    print(proc.stdout,end="")
    done=[list(map(int,l.split()[1:])) for l in proc.stdout.splitlines() if l.startswith("COMPLETE ")]
    print("Completed parameter families:",len(done),
          "totals (d, eligible, boxes, three-boxes, nonstrict, facet tests):",
          [sum(r[i] for r in done) for i in range(2,8)])
```
