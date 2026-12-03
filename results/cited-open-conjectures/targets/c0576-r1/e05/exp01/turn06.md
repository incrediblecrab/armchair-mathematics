```python
from itertools import combinations, permutations, product
from fractions import Fraction as F
from collections import Counter
from math import comb
from scipy.optimize import linprog
import numpy as np
import ctypes as ct, tempfile, subprocess
from pathlib import Path

E=255
def sub(x,y): return x&y==x
def pts(g): return [1<<i for i in range(8) if g>>i&1]
def masks(k): return [sum(c) for c in combinations(pts(E),k)]
def name(g): return ''.join(str(i+1) for i in range(8) if g>>i&1) or "empty"
legs=[17<<i for i in range(4)]
X=legs[0]|legs[2]
Q=[i|j for i,j in combinations(legs,2) if i|j!=X]
L=masks(2)
H=sorted(Q+[h for h in masks(3) if not any(sub(h,q) for q in Q)])
T=51
inside=[l for l in L if sub(l,T)]
inc={l:[h for h in H if sub(l,h)] for l in L}
edges={h:[l for l in L if sub(l,h)] for h in H}
stab=[]
for pi in permutations(range(4)):
    if {pi[0],pi[2]}!={0,2}: continue
    for flip in product(range(2),repeat=4):
        im=[1<<(pi[i%4]+4*((i//4)^flip[i%4])) for i in range(8)]
        f=[sum(im[i] for i in range(8) if g>>i&1) for g in range(256)]
        if f[T]==T: stab.append(f)
seen=set(); patterns=[]
for o in [0]+[l for l in L if not l&T]:
    for ys in product([0]+pts(E^T),repeat=T.bit_count()):
        ss=[p|y for p,y in zip(pts(T),ys) if y]+([o] if o else [])
        val=sum(1<<L.index(l) for l in ss)
        if val in seen:continue
        patterns.append(tuple(ss))
        seen.update(sum(1<<L.index(f[l]) for l in ss) for f in stab)
blocks={l:[h for h in inc[l] if h!=T] for l in inside}
rest=[h for h in H if h!=T and (h&T) not in inside]
def vp(b,c):
    v=1728-sum(x**3 for x in c.values())
    p=165-sum(comb(x,3) for x in c.values())
    for l,x in b.items():
        m=len(inc[l])-1; d=12+m*x-sum(c[h] for h in inc[l])
        v+=m*x**3-3*d*x*x
        p+=(1-d)*comb(x,2)+m*comb(x,3)
    return v,p

# Independently recover the previous eight positive leaves, starting
# with the four-cycle pattern in the first printed leaf. Keep exactly
# the same outside pattern orbit representatives, not relabeled copies.
cpp=r'''
#include <algorithm>
extern "C" int check(const int *g, const int *b){
 for(int i=0;i<28;i++){
   int m=-1,s=0;
   for(int j=28;j<69;j++)if((g[i]&g[j])==g[i]){m++;s+=b[j];}
   if(s>12+m*b[i])return 0;
 }
 for(int j=28;j<69;j++)for(int p=1;p<256;p*=2)if(p&g[j]){
   int s=0;for(int i=0;i<28;i++)if((g[i]&g[j])==g[i]&&(p&g[i]))s+=b[i];
   if(s>b[j])return 0;
 }
 for(int k=0;k<=8;k++){
   int u=k?(1<<(k-1)):0,dp[256]={};
   for(int j=0;j<69;j++)if(b[j]&&(g[j]&u)==u){
     int s=g[j]^u,r=255^g[j];
     for(int a=r;;a=(a-1)&r){int v=dp[a]+b[j]; if(v>12)return 0;
       dp[a|s]=std::max(dp[a|s],v);if(!a)break;}
   }
 }
 return 1;
}
'''
rows={}
with tempfile.TemporaryDirectory() as td:
    path=Path(td); (path/"p.cc").write_text(cpp)
    subprocess.run(["c++","-shared","-fPIC","-O3",str(path/"p.cc"),"-o",str(path/"p.so")],check=True)
    lib=ct.CDLL(str(path/"p.so")); arr=ct.c_int*69
    lib.check.argtypes=(ct.POINTER(ct.c_int),ct.POINTER(ct.c_int))
    gs=arr(*(L+H))
    for cyc in combinations(inside,4):
        if any(sum(bool(l&p) for l in cyc)!=2 for p in pts(T)):continue
        for ss in patterns:
            b={l:4 if l in cyc else 2 if l in ss else 0 for l in L}
            forced={h for h in H if any(sub(l,h) for l in ss)}
            if any(sum(sub(l,h) for l in ss)>=2 for h in rest):continue
            if any(len(forced.intersection(hs))>1 for hs in blocks.values()):continue
            base={h:(10 if h==T else b.get(h&T,0)) for h in H}
            for h in forced: base[h]+=2
            optional=[l for l in inside if not forced.intersection(blocks[l])]
            for bits in range(1<<len(optional)):
                use=[l for i,l in enumerate(optional) if bits>>i&1]
                # With no outside ones the site within an unforced block
                # does not affect either number.
                c=base.copy()
                for l in use: c[blocks[l][0]]+=2
                v,p=vp(b,c)
                if v<=0 or p>=0:continue
                for hs in product(*(blocks[l] for l in use)):
                    c=base.copy()
                    for h in hs: c[h]+=2
                    key=tuple(b[l] for l in L)+tuple(c[h] for h in H)
                    if lib.check(gs,arr(*key)):
                        assert vp(b,c)==(v,p)
                        rows[key]=(b,c,v,p)
print("independently recovered positive leaves",len(rows),"spectrum",
      dict(Counter((v,p) for b,c,v,p in rows.values())),flush=True)

# For each surviving height vector, search for an interval obstruction.
# linprog is used only to propose the dual; all inequalities certifying
# an exclusion below are checked using Fraction, including point loads.
flats=[0]+pts(E)+L+H+[E]
bad=0
for k,(b,c,v,p) in enumerate(rows.values(),1):
    h={0:0,E:12,**{q:0 for q in pts(E)},**b,**c}
    cert=None
    for u,g in [(u,E) for u in [0]+pts(E)]+[(0,g) for g in H]:
        qs=pts(g^u)
        ss=[s for s in flats if u!=s!=g and sub(u,s) and sub(s,g) and h[s]>h[u]]
        if not ss:continue
        A=np.array([[int(bool(q&s)) for s in ss] for q in qs])
        rhs=[h[s]-h[u] for s in ss]
        lp=linprog(-np.array(rhs),A_ub=A,b_ub=np.ones(len(qs)),bounds=(0,None),method="highs")
        assert lp.success
        y=[F(float(z)).limit_denominator(10000) for z in lp.x]
        loads=[sum(y[i] for i,s in enumerate(ss) if q&s) for q in qs]
        obj=sum(a*z for a,z in zip(rhs,y))
        if min(y)>=0 and max(loads)<=1 and obj>h[g]-h[u]:
            cert=(name(u),name(g),[(name(s),str(z)) for s,z in zip(ss,y) if z],
                  list(map(str,loads)),str(obj),h[g]-h[u])
            break
    if cert:
        bad+=1
        print("leaf",k,"V,P",(v,p),"exact dual (U,G,flat multipliers,loads,demand,budget)",cert)
    else:
        print("REQUIRES FULL WITNESS CHECK",k,"b",{name(s):x for s,x in b.items() if x},
              "c",{name(s):x for s,x in c.items() if x})
print("exactly rejected",bad,"of 8 previous relaxed leaves; entire height 10 excluded iff count is 8")
```
