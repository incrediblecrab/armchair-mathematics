```python
from pathlib import Path
import sys
work=Path("/home/runner/work/_temp/w/lookup_c2_9412l63s")
sys.path.insert(0,str(work))
import c2
src=r'''
from c2 import *
from itertools import product
from collections import Counter

def window(h,a,b):
    return h[0]+4*a,h[1]+4*b

def length(x):
    A,B=x
    return sum(abs(1+t//4) for t in (2*A-5,2*B-5,A-B,A+B-5))

def ab(p,u,v):
    s,t,swap=p
    return (s*v,t*u) if swap else (s*u,t*v)

P=list(product((1,-1),(1,-1),(False,True)))
# Coordinates: v=smaller absolute value, d=difference of absolute values.
# Overlaps at v=0 or d=0 are harmless unions.
def point(h,p,v,d):
    return window(h,*ab(p,v+d,v))

def chart(h,p,V,D,cap):
    w=point(h,p,V,D)
    gaps=(V==cap,D==cap)
    # Certify rank functions on the entire tails via a supporting subset
    # having simultaneously maximal slope in all the free coordinates.
    a,b=trans(w)
    av,bv=ab(p,1,1)
    ad,bd=ab(p,1,0)
    for row,R in zip(rows(h),ranks(w)):
        rr=[(i*a+j*b+c,i*av+j*bv,i*ad+j*bd)
            for n,c in row for i,j in [N[n]]]
        m=[max(z[t] for z in rr) for t in (1,2)]
        assert any(z[0]==R and all(not free or z[t+1]==m[t]
                                   for t,free in enumerate(gaps)) for z in rr),(h,p,V,D,row)
    # Direction support slopes for subset sums of size 1/3 and 2.
    norm=lambda n: 1 if n<4 else 2
    table={}
    for g in H:
        C=bounds(w,g)
        B=tuple(c-(V+D if n<4 else 2*V+D) for n,c in enumerate(C[:8]))
        # For zero-normal constraints only j=2 and j=4 occur.
        constant=tuple(min(R-c for row,R in zip(rows(g),ranks(w))
                           if len(row)==j for n,c in row if n==8)
                       for j in (6,1))
        assert C[-1]==min(constant)
        table[g]=(B,constant[0]-2*V-D,constant[1])
    L=length(w)
    # Test linear length on this cone by checking signs, including at ties.
    A,B=w
    t0=[1+t//4 for t in (2*A-5,2*B-5,A-B,A+B-5)]
    vv=(2*av,2*bv,av-bv,av+bv); dd=(2*ad,2*bd,ad-bd,ad+bd)
    for base,a,b in zip(t0,vv,dd):
        slopes=[base]+[e for e,on in zip((a,b),gaps) if on]
        assert min(slopes)>=0 or max(slopes)<=0
    return (L-8*V-6*D if False else L-6*(V+D)-2*V,
            tuple(table[g] for g in H))

@lru_cache(None)
def charts(h,p,cap=2):
    entries={(V,D):chart(h,p,V,D,cap) for V,D in product(range(cap+1),repeat=2)}
    # Rectangles with identical affine formula; merge adjacent cells exactly.
    parts=[]
    for V in range(cap+1):
        for D in range(cap+1):
            if (V,D) not in entries: continue
            val=entries[V,D]
            b=D
            while b<cap and entries.get((V,b+1))==val: b+=1
            a=V
            while a<cap and all(entries.get((a+1,j))==val for j in range(D,b+1)): a+=1
            for i,j in product(range(V,a+1),range(D,b+1)): del entries[i,j]
            parts.append((V,a if a<cap else None,D,b if b<cap else None,val))
    return parts
'''
# Norm length for translations is 2u+2v+|u-v|+|u+v|=4u+2v.
src=src.replace("L-8*V-6*D if False else L-6*(V+D)-2*V","L-4*(V+D)-2*V")
(work/"charts.py").write_text(src)
from charts import *
for w in [(1,2),(-3,6),(20,19),(-14,17)]:
    det=sum(len(c2.krange(w,w,f)) for f in range(4))
    assert det==length(w)
stats=Counter()
patterns=Counter()
for h,p in product(H,P):
    ch=charts(h,p)
    stats[len(ch)]+=1
    for v,V,d,D,(l,tab) in ch:
        patterns[(V is None,D is None)]+=1
        for g,(B,C2,C4) in zip(H,tab):
            assert all(i in (0,1,2,3,4,5,6,7) for i in range(len(B)))
print("Charts per top residue and orientation:",stats,"dimensions:",patterns)
print("Sample charts:",[(v,V,d,D,l) for v,V,d,D,(l,_) in charts(H[0],P[0])])
import ctypes as C, ctypes.util
isl=C.CDLL(ctypes.util.find_library("isl"))
print("ISL",[(name,hasattr(isl,"isl_"+name)) for name in
             ("set_read_from_str","set_coalesce","set_make_disjoint","set_project_out",
              "set_apply","set_lexmin","set_dim_min","pw_aff_min","pw_aff_max",
              "pw_aff_add","pw_aff_sub","pw_aff_floor","pw_aff_eq_set",
              "set_count_basic_set","set_n_basic_set","set_sample_point","set_detect_equalities")])
```
