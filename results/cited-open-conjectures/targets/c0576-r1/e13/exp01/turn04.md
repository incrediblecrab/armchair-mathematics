```python
import itertools as it
from collections import Counter
import numpy as np

# First unbounded single-line obstruction: b_e=a-3. Fix e=01.
g=3; e=3
pts=lambda m:[i for i in range(8) if m>>i&1]
E=[m for m in range(256) if m.bit_count()==2]
H=[m for m in range(256) if m.bit_count()==4 and np.bitwise_xor.reduce(pts(m))==0]
I=[h for h in H if h&e==e]
J=[h for h in H if h not in I]
low=[f for f in E if f!=e and any(h&f==f for h in I)]
sk=[f for f in E if not any(h&f==f for h in I)]
assert (len(I),len(J),len(low),len(sk))==(3,11,15,12)
# Each I-plane has height b_e by the gap. Its stars and opposite
# pairs force all 15 low edges to zero. A J-plane has height <=g:
# use [p,E] if it meets e at p; otherwise use disjoint empty packing.
inc={f:[i for i,h in enumerate(J) if h&f==f] for f in low+sk}
adj=[[] for _ in J]
for f in low:
    i,j=inc[f]; adj[max(i,j)].append(min(i,j))  # delta_f>=0
sym=[]
for x,y,z in it.permutations(range(1,8),3):
    if x^y==z: continue
    for t in range(8):
        p=[t^(x if u&1 else 0)^(y if u&2 else 0)^(z if u&4 else 0) for u in range(8)]
        im=lambda m:sum(1<<p[u] for u in pts(m))
        if im(e)==e:
            sym.append(tuple(J.index(im(h)) for h in J))
assert len(sym)==48
def plane_profiles(pre=()):
    i=len(pre)
    if i==len(J):
        if all(pre<=tuple(pre[j] for j in v) for v in sym): yield pre
    else:
        for t in range(1+min([g]+[g-pre[j] for j in adj[i]])):
            yield from plane_profiles(pre+(t,))
def c2(t): return t*(t-1)//2
def c3(t): return t*(t-1)*(t-2)//6
def score(B,C,b):
    a=b+g
    delta={f:a+2*B[f]-sum(C[h] for h in H if h&f==f) for f in E}
    assert min(delta.values())>=0
    V=a**3-sum(v**3 for v in C.values())+sum(
        2*u**3-3*delta[f]*u*u for f,u in B.items())
    P=c3(a-1)-sum(c3(v) for v in C.values())+sum(
        (1-delta[f])*c2(u)+2*c3(u) for f,u in B.items())
    return V,P

# Necessary at every interval: disjoint collections of lower demands
# fit in its budget. Precompute all nontrivial disjoint collections.
flats=[0]+[1<<p for p in range(8)]+E+H+[255]
packs=[]
for u in flats:
    for v in flats:
        if u==v or u&v!=u: continue
        mid=[f for f in E+H if f!=u and f!=v and f&u==u and f&v==f]
        def extend(cand,tup,used):
            for j,f in enumerate(cand):
                if (f^u)&used: continue
                new=tup+(f,)
                if len(new)>=2: packs.append((u,v,new))
                extend(cand[j+1:],new,used|(f^u))
        extend(mid,(),0)

def pack_pass(B,C,b):
    ht={f:0 for f in flats}; ht.update(B); ht.update(C); ht[255]=b+g
    return all(sum(ht[f] for f in ff)<=ht[v]+(len(ff)-1)*ht[u] for u,v,ff in packs)

# For fixed planes and fixed edges of height >=2, minimize every
# remaining edge subject to delta>=0. This preserves P, weakens all
# upper constraints on edges except their own delta, and maximizes V:
# its line summand has derivative -6*x*delta on the feasible interval.
# At most one skew edge can be >=2: two intersecting ones obey a
# common plane-star cut; two disjoint ones pack together with e.
profiles=branches=0; surv=Counter(); examples=[]
for c in plane_profiles():
    profiles+=1
    for f0,u0 in [(None,0)]+[(f,u) for f in sk for u in (2,3)
                               if min(c[i] for i in inc[f])>=u]:
        branches+=1
        # At b>=6 all minimum small heights are zero (sum c_i<=9).
        # Test b=1..5 separately, then the whole ray using exact affine
        # scores and affine packing inequalities, not a height cutoff.
        for b in range(max(1,max(c)),7):
            a=b+g
            C=dict(zip(J,c)); C.update(dict.fromkeys(I,b))
            B=dict.fromkeys(E,0); B[e]=b
            ok=True
            for f in sk:
                v=max(0,(sum(c[i] for i in inc[f])-a+1)//2)
                if f==f0:
                    if v>u0: ok=False; break
                    v=u0
                elif v>1: ok=False; break
                B[f]=v
            if not ok: continue
            if any(B[f]>min(C[h] for h in H if h&f==f) for f in sk): continue
            V,P=score(B,C,b)
            if b<6:
                if V>=1 and P<=-1:
                    surv["finite signs"]+=1
                    if pack_pass(B,C,b):
                        surv["finite after packs"]+=1
                        if len(examples)<8: examples.append((b,c,f0,u0,V,P))
                continue
            def values(bv):
                B[e]=bv
                for h in I: C[h]=bv
                return score(B,C,bv)
            V1,P1=values(7)
            assert values(8)==(2*V1-V,2*P1-P)
            lo,hi=0,None # t=b-6
            def impose(A,D): # A+tD>=0
                global lo,hi
                if D>0: lo=max(lo,-(A//D))
                elif D<0: hi=A//(-D) if hi is None else min(hi,A//(-D))
                elif A<0: hi=-1
            impose(V-1,V1-V); impose(-1-P,P-P1)
            if hi is not None and hi<lo: continue
            surv["ray signs"]+=1
            ht={f:0 for f in flats}; ht.update(B); ht.update(C)
            ht[e]=6; ht[255]=9
            for h in I: ht[h]=6
            rising={e,255,*I}
            for u,v,ff in packs:
                A=ht[v]+(len(ff)-1)*ht[u]-sum(ht[f] for f in ff)
                D=int(v in rising)+(len(ff)-1)*int(u in rising)-sum(f in rising for f in ff)
                impose(A,D)
                if hi is not None and hi<lo: break
            if hi is None or lo<=hi:
                surv["rays after packs"]+=1
                if len(examples)<8: examples.append(("ray",6+lo,None if hi is None else 6+hi,c,f0,u0,V,P,V1-V,P1-P))
print("planes in exterior-profile order:",J)
print("profiles mod edge stabilizer, marked branches, disjoint interval cuts:",profiles,branches,len(packs))
print("positive-volume negative-score branches:",dict(surv))
print("survivors (edge and plane labels are bitmasks):",examples)
```
