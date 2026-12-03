```python
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
from pathlib import Path
import tempfile, subprocess, ctypes as ct
from math import comb

E=255
def sub(x,y):return x&y==x
def pts(g):return tuple(1<<i for i in range(8) if g>>i&1)
def masks(k):return [sum(c) for c in combinations(pts(E),k)]
Q=[(17<<i)|(17<<j) for i,j in combinations(range(4),2) if (i,j)!=(0,2)]
L=masks(2);H=sorted(Q+[h for h in masks(3) if not any(sub(h,q) for q in Q)])
G=L+H;fl=[0,*pts(E),*G,E];X=85
inc={l:[h for h in H if sub(l,h)] for l in L};ed={h:[l for l in L if sub(l,h)] for h in H}
autos=[]
for pi in permutations(range(4)):
    if {pi[0],pi[2]}!={0,2}:continue
    for flip in product(range(2),repeat=4):
        im=[1<<(pi[i%4]+4*((i//4)^flip[i%4])) for i in range(8)]
        autos.append(tuple(sum(im[i] for i in range(8) if s>>i&1) for s in range(256)))

# Split the still-open heights by a pair of line heights with sum >=10.
# Do not assume that a residual class is nef. Propagate the original
# interval rows on integer heights first.
rows=[]
for u in fl:
    for g in fl:
        if u==g or not sub(u,g):continue
        ss=[s for s in G if u!=s!=g and sub(u,s) and sub(s,g)]
        def grow(pos,used,a):
            rows.append((g,u,a))
            for i in range(pos,len(ss)):
                s=ss[i]
                if not ((s^u)&used):grow(i+1,used|(s^u),a+(s,))
        grow(0,0,())

cpp=r'''
#include <algorithm>
#include <vector>
#include <array>
#include <cstdio>
using namespace std;
struct R{int g,u,n,s[8];};vector<R>rs;
extern "C" void init(const int *v,int n){
 while(n--){R r{};r.g=*v++;r.u=*v++;r.n=*v++;for(int i=0;i<r.n;i++)r.s[i]=*v++;rs.push_back(r);}}
extern "C" int prop(int*a,int*b){
 bool ch=true;
 while(ch){ch=false;for(auto&r:rs){int n=r.n,g=r.g,u=r.u;
 if(!n){if(a[u]>b[g]||a[u]>b[u]||a[g]>b[g])return 0;if(a[g]<a[u])a[g]=a[u],ch=true;
 if(b[u]>b[g])b[u]=b[g],ch=true;continue;}
 int s=0;for(int i=0;i<n;i++)s+=a[r.s[i]];
 int z=b[g]+(n-1)*b[u]-s;if(z<0)return 0;
 if(a[g]<b[g]-z)a[g]=b[g]-z,ch=true;
 if(n>1&&a[u]<b[u]-z/(n-1))a[u]=b[u]-z/(n-1),ch=true;
 for(int i=0;i<n;i++){int j=r.s[i];if(b[j]>a[j]+z)b[j]=a[j]+z,ch=true;}
 }}return 1;}
'''
with tempfile.TemporaryDirectory() as td:
    d=Path(td);(d/"p.cc").write_text(cpp)
    subprocess.run(["c++","-shared","-fPIC","-O3",str(d/"p.cc"),"-o",str(d/"p.so")],check=True)
    lib=ct.CDLL(str(d/"p.so"));ip=ct.POINTER(ct.c_int);arr=ct.c_int*256
    lib.prop.argtypes=(ip,ip);lib.init.argtypes=(ip,ct.c_int)
    data=[v for g,u,ss in rows for v in (g,u,len(ss),*ss)]
    lib.init((ct.c_int*len(data))(*data),len(rows))
    reps=sorted({min((f[l],f[k]) for f in autos) for l in L for k in L
                 if not l&k and not set(inc[l]).intersection(inc[k])})
    repT=sorted({min(f[h] for f in autos) for h in H})
    cts=Counter();examples={};euler=defaultdict(set)
    # Binary residual at budget 0 or 1 has a closed-form Euler value.
    # Since h0 is NOT assumed nef, verify the identities on symbolic
    # local terms using actual interval implications before using them.
    for t in (6,7,8,9):
        for A,B in reps:
            stab=[f for f in autos if f[A]==A and f[B]==B]
            for u in range(2,t+1):
                for v in range(2,u+1):
                    s=12-u-v
                    if not 0<=s<=2:continue
                    for T in {min(f[h] for f in stab) for h in H}:
                        a,b=arr(),arr();a[E]=b[E]=12
                        for g in G:b[g]=t
                        a[A]=b[A]=u;a[B]=b[B]=v;a[T]=b[T]=t
                        if not lib.prop(a,b):
                            cts[t,s,"infeasible"]+=1;continue
                        base={g:u*sub(A,g)+v*sub(B,g) for g in G}
                        mx=max(b[g]-base[g] for g in G)
                        if mx>s or min(a[g]-base[g] for g in G)<0:
                            cts[t,s,"not box"]+=1
                            examples.setdefault((t,s,"not box"),(A,B,T,u,v,mx))
                            continue
                        # Price P exactly by assigning each plane cube
                        # to its marked line if it contains one.
                        # k blocks have k planes, not k-1. Since
                        # C3(x+e)=C3(x)+e*C2(x)+x*C2(e)+C3(e),
                        # the blocks contribute -C3(x)+(1-12+x)C2(x)
                        # minus x*sum C2(e) and the residual plane cubes.
                        # At s<=1 these latter terms vanish, as do terms
                        # from unmarked lines. At s=2 a positive residual
                        # two-line meets only residual-two planes if
                        # packing/star constraints force them; check
                        # the implication with exact propagation.
                        pbase=165+sum(-comb(x,3)+(x-11)*comb(x,2) for x in (u,v))
                        if s<2:
                            cts[t,s,"fixed P"]+=1;euler[t,s].add(pbase)
                            # At s=0 all 69 heights are forced. Check V
                            # directly instead of discarding negative P.
                            if s==0:
                                assert all(a[g]==b[g] for g in G)
                                V=1728-sum(a[h]**3 for h in H)
                                for l in L:
                                    x=a[l];m=len(inc[l])-1
                                    V+=m*x**3-3*x*x*(12+m*x-sum(a[h] for h in inc[l]))
                                assert V==0
                            else:assert pbase==0
                            continue
                        forced2={g for g in G if a[g]-base[g]==2}
                        maybe2={g for g in G if b[g]-base[g]==2}
                        # Positive P contributions from lines need not be
                        # assumed. For a selected b_l=2, recompute its
                        # minimum Euler contribution using the incident
                        # plane lower bounds AFTER conditioning on it.
                        contrib={}
                        for l in L:
                            if l not in maybe2 or l in (A,B):continue
                            aa,bb=arr(*a),arr(*b);aa[l]=2
                            if not lib.prop(aa,bb):continue
                            contrib[l]=1-(12+2*(len(inc[l])-1)-sum(aa[h] for h in inc[l]))
                        low=pbase-sum(base[h] for h in maybe2 if h in H)
                        low+=sum(n for l,n in contrib.items() if n<0 or l in forced2)
                        if low>=0:
                            cts[t,s,"P bound"]+=1;continue
                        # Project exactly onto the optional height-two
                        # events on which P can depend. Repeated height
                        # propagation includes all remaining integer flats.
                        relevant={l for l in contrib if contrib[l]!=0}|{h for h in H if base[h] and h in maybe2}
                        nodes=0;hits=[]
                        def branch(a,b):
                            nonlocal_dummy=None
                            global nodes
                            nodes+=1
                            if not lib.prop(a,b):return
                            p=pbase
                            for h in H:
                                if base[h] and b[h]-base[h]>=2:p-=base[h]
                            for l in contrib:
                                if b[l]<2:continue
                                n=contrib[l]
                                if n<0 or a[l]>=2:p+=n
                            if p>=0:return
                            opt=[g for g in relevant if a[g]-base[g]<2<=b[g]-base[g]]
                            if not opt:
                                hits.append((p,tuple(sorted(g for g in relevant if a[g]-base[g]==2))))
                                return
                            g=max(opt,key=lambda z:(base[z] if z in H else abs(contrib[z]),z))
                            aa=arr(*a);aa[g]=base[g]+2;branch(aa,arr(*b))
                            bb=arr(*b);bb[g]=base[g]+1;branch(arr(*a),bb)
                        branch(a,b)
                        if hits:
                            cts[t,s,"projected negative"]+=1
                            examples.setdefault((t,s,"projected negative"),(A,B,T,u,v,len(hits),hits[:2]))
                        else:cts[t,s,"projection excluded"]+=1
    print("ordered skew pair orbits",len(reps),"tall plane orbits",repT)
    for t in (6,7,8,9):
        for s in (0,1,2):
            print("t",t,"residual budget",s,{k:n for (tt,ss,k),n in cts.items() if (tt,ss)==(t,s)},
                  "P values" if s<2 else "","" if s==2 else sorted(euler[t,s]))
    print("unresolved examples",examples)
```
