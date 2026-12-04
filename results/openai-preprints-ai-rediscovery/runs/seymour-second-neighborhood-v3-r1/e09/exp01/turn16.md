```python
# Allow each layer its own incoming/outgoing threshold when projecting
# Z/6 onto Z/m. Count exactly when some such thresholds give a transfer,
# including the intersection of the mod-2 and mod-3 tests.
import itertools as it
import math
import pathlib
import shutil
import subprocess
import tempfile
import numpy as np

def neg(a,n):
    return sum(1 << (-g % n) for g in range(n) if a >> g & 1)

def add(a,b,n):
    v=0
    for g in range(n):
        if b >> g & 1:
            v |= ((a << g) | (a >> (n-g))) & ((1<<n)-1)
    return v

ds=[d for d in range(64) if not d & neg(d,6)]
sm=[[add(a,b,6) for b in range(64)] for a in range(64)]
ori=np.array([[int(not a & neg(b,6)) for b in range(64)] for a in range(64)],dtype=np.int64)
pc=int.bit_count

# Verify the trivial-group quotient too. For m=2 and m=3 the four-layer
# quotient exclusions were computed in turns 14 and 15.
def trivial_quotients():
    from collections import Counter
    cnt=Counter()
    ep=list(it.combinations(range(4),2))
    ys=sorted((max(v),v) for v in it.product(range(5),repeat=4) if math.gcd(*v)==1)
    for code in it.product(range(3),repeat=6):
        A=np.zeros((4,4),dtype=np.int64)
        for (i,j),v in zip(ep,code):
            if v==1:A[i,j]=1
            if v==2:A[j,i]=1
        Q=2*A-((A+A@A)>0)
        for norm,y in ys:
            if max(np.array(y)@Q)<=0:
                cnt[norm]+=1
                break
        else:raise AssertionError((code,Q))
    print("All 729 trivial-group quotients have checked left duals:",dict(cnt),flush=True)
trivial_quotients()

# Fiber size h=6/m. For vertex thresholds 1<=s_i<=h, put residue r in
# J_ij iff its A_ij fiber has at least max(s_i,h+1-s_j) elements.
# Opposite thresholds sum to >=h+1, so J is oriented (including i=j).
# At a middle layer j the incoming and outgoing thresholds sum to >=h+1;
# consequently two quotient arcs fill their ENTIRE endpoint fiber in Z/6,
# by the pigeonhole principle, regardless of relative offsets.
#
# For all possible sets L of two-step quotient residues test
#    2|a|-|a union (a+(D_i union D_j)) union lift(L)|
#      <= scale * (2|J|-|J union L|).
# A diagonal L cannot contain zero. This condition is monotone as the
# threshold drops, since J grows while the left side does not change.
# Store the LARGEST passing threshold b. In a realized graph the cell
# constraint is exactly the two unary bounds s_i<=b, s_j>=h+1-b.
# Thus the threshold choices form a Cartesian product of integer intervals.
def table(m,scale):
    h=6//m
    fibers=[sum(1<<g for g in range(6) if g%m==r) for r in range(m)]
    lifts=[sum(v for k,v in enumerate(fibers) if L>>k&1) for L in range(1<<m)]
    def largest(a,r,diag):
        for t in range(h,0,-1):
            J=sum(1<<k for k,v in enumerate(fibers) if pc(v&a)>=t)
            if all(2*pc(a)-pc(r|lifts[L])<=scale*(2*pc(J)-pc(J|L))
                   for L in range(1<<m) if not(diag and L&1)):
                return t
        return 0
    # r depends on internal masks only through their union in a cross cell.
    cache={}
    off=np.empty((9,9,64),dtype=np.int8)
    for i,d in enumerate(ds):
        for j,e in enumerate(ds):
            for a in range(64):
                k=a,a|sm[a][d|e]
                if k not in cache:cache[k]=largest(*k,False)
                off[i,j,a]=cache[k]
    diag=[largest(d,d|sm[d][d],True) for d in ds]
    return (h,off,diag)

# Euler count: 1[I nonempty] = |I| - #{adjacent pairs in I} for each
# feasible integer interval I. This can be multiplied across layers AND
# independent projection tests, giving the exact intersection count.
# Once the vertex events are fixed all six unordered mask pairs separate.
def event_matrix(tables):
    states=[]
    for i,d in enumerate(ds):
        choices=[]
        for h,_,diag in tables:
            choices.append([(u,v) for u in range(1,h+1) for v in (u,u+1)
                            if v<=h and max(v,h+1-u)<=diag[i]])
        states.extend((i,ev,(-1)**sum(v-u for u,v in ev)) for ev in it.product(*choices))
    n=len(states)
    N=np.zeros((n,n),dtype=np.int64)
    by=[[k for k,s in enumerate(states) if s[0]==i] for i in range(9)]
    # Only a few distinct threshold profiles occur. Cache the exact
    # number of oriented pairs satisfying thresholds in both directions.
    for i in range(9):
        for j in range(i,9):
            counts={}
            for p in by[i]:
                for q in by[j]:
                    f=tuple(max(v,h+1-w) for (u,v),(w,z),(h,_,_)
                            in zip(states[p][1],states[q][1],tables))
                    b=tuple(max(z,h+1-u) for (u,v),(w,z),(h,_,_)
                            in zip(states[p][1],states[q][1],tables))
                    if (f,b) not in counts:
                        a1=np.ones(64,dtype=np.bool_)
                        a2=a1.copy()
                        for k,(_,off,_) in enumerate(tables):
                            a1 &= off[i,j]>=f[k]
                            a2 &= off[j,i]>=b[k]
                        counts[f,b]=int(a1.astype(np.int64)@ori@a2.astype(np.int64))
                    N[p,q]=N[q,p]=counts[f,b]
    # States with identical pair-count rows are interchangeable in the
    # labeled four-vertex sum; their signed multiplicities add.
    rows,inverse=np.unique(N,axis=0,return_inverse=True)
    inverse=inverse.reshape(-1)
    first=[next(k for k in range(n) if inverse[k]==t) for t in range(len(rows))]
    sign=[sum(states[k][2] for k in range(n) if inverse[k]==t) for t in range(len(rows))]
    keep=[j for j,s in enumerate(sign) if s]
    first=[first[j] for j in keep]
    return N[np.ix_(first,first)], [sign[j] for j in keep]

src=r"""
#include <algorithm>
#include <cassert>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using Z=__int128_t;
int main(){
    int n;while(cin>>n){
        vector<int>w(n);for(int &x:w)cin>>x;
        vector<vector<int>> p(n,vector<int>(n));for(auto &r:p)for(int &x:r)cin>>x;
        Z total=0;
        for(int a=0;a<n;a++)for(int b=a;b<n;b++)if(p[a][b])
        for(int c=b;c<n;c++)if(p[a][c]&&p[b][c]){
            Z pre=Z(p[a][b])*p[a][c]*p[b][c]*w[a]*w[b]*w[c];
            for(int d=c;d<n;d++){
                int ab=a==b,bc=b==c,cd=c==d;
                int k=ab&&bc&&cd?1:(ab&&bc)||(bc&&cd)?4:ab&&cd?6:ab||bc||cd?12:24;
                total+=pre*p[a][d]*p[b][d]*p[c][d]*w[d]*k;
            }
        }
        assert(total>=0);
        string s;do{s+=char('0'+int(total%10));total/=10;}while(total);
        reverse(s.begin(),s.end());cout<<s<<"\n";
    }
}
"""
with tempfile.TemporaryDirectory() as td:
    exe=str(pathlib.Path(td)/"thresholds")
    cc=shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    assert cc
    subprocess.run([cc,"-std=c++17","-O3","-x","c++","-","-o",exe],
                   text=True,input=src,check=True)
    tables={}
    def count(*specs):
        tt=[]
        for spec in specs:
            if spec not in tables:tables[spec]=table(*spec)
            tt.append(tables[spec])
        N,sgn=event_matrix(tt)
        data=[str(len(sgn))," ".join(map(str,sgn))]+[" ".join(map(str,r)) for r in N]
        val=int(subprocess.check_output([exe],text=True,input="\n".join(data)))
        assert 0<=val<=729**6*9**4
        print("Tests (quotient order, scale):",specs," states:",len(sgn)," excluded:",val,flush=True)
        return val
    a=count((2,1))
    b=count((3,1))
    c=count((1,1))
    assert a>=380658182200366780161 and b==543471960980314217
    ab=count((2,1),(3,1))
    ac=count((2,1),(1,1))
    bc=count((3,1),(1,1))
    assert 0<=ab<=min(a,b) and 0<=ac<=min(a,c) and 0<=bc<=min(b,c)
    print("Exact union, adaptive mod 2 or mod 3, unit scale:",a+b-ab)
    print("Exact union, adaptive mod 2 or trivial quotient, unit scale:",a+c-ac)
    print("Certified union lower bound, all three:",a+b+c-ab-ac-bc+max(0,ab+ac-a,ab+bc-b,ac+bc-c))
    for m in (1,2,3):
        val=count((m,2))
        if m==3:assert val==96978346234641
```
