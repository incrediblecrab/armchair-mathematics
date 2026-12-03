```python
from pathlib import Path
import tempfile
ws = Path(tempfile.mkdtemp(prefix="nodal35_", dir=".")).resolve()
print("workspace", ws, flush=True)
src = r'''
from math import isqrt
from functools import lru_cache
from collections import defaultdict, Counter

Q, A, B, W, V = 2**64, 2**20, 128, 2**120, 2**48
def ceildiv(a,b): return -(-a//b)
def csqrt(a): return isqrt(a) + (isqrt(a)**2 != a)

def comet_count(n,k,a):
    # Positive x=a/Q. Leaf pivots are positive; continuant variations
    # give the negative inertia of the remaining symmetric tridiagonal.
    l = n-2*k
    u,v,sg,neg = 0,1,1,0
    a2,q2 = a*a,Q*Q
    for i in range(l):
        s = k if i==0 or i==l-1 else 0
        u,v = v,(a2-s*q2)*v-a2*q2*u
        if v:
            t = 1 if v>0 else -1
            neg += (sg!=t)
            sg=t
    return neg

def comet_bracket(n,k,rank):
    lo,hi=0,8*Q
    while hi-lo>1:
        m=(lo+hi)//2
        if comet_count(n,k,m)>=rank: lo=m
        else: hi=m
    return lo,hi

def gaps(n):
    out=[]
    for k in range((n-2)//2+1):
        a,b=comet_bracket(n,k,1)
        c,d=comet_bracket(n,k,2)
        out.append((a-d,b-c))
    return out

@lru_cache(None)
def broom(d,b):
    # Radius bracket in units 1/A. Only use the Schur sign for x>=2.
    def above(a):
        u,v=0,1
        for _ in range(d): u,v=v,a*v-A*A*u
        return (a*a-b*A*A)*v < a*A*A*u
    lo,hi=2*A,7*A
    if not above(lo): return 0,lo
    while hi-lo>1:
        m=(lo+hi)//2
        if above(m): lo=m
        else: hi=m
    return lo,hi

@lru_cache(None)
def phi(t): return 2*A+csqrt((t*t+4)*A*A)

@lru_cache(None)
def bucket(h,d,s):
    b=h-d-1
    lo=broom(d,b-s)[0]
    hi=min(broom(d,b)[1],csqrt((h-1)*A*A))
    # Keep t of the s off-path child edges not incident to w, and reparent
    # all other such children at w. Original Perron Rayleigh quotient
    # cannot decrease. Remaining forest at w has <=t edges off its path.
    for t in range(1,s+1):
        c=(b-t+(d>0))*A
        v=phi(t)
        f=t+(d>=2)
        z=ceildiv(c+v+csqrt((c-v)**2+4*f*A*A),2)
        hi=min(hi,csqrt(z*A))
    return lo,hi

@lru_cache(None)
def pathceil(d,x):
    if not d: return A
    u,v=0,1
    for i in range(d): u,v=v,x*v-A*A*u
    return ceildiv(v,A**(d-1))

def screen(n,U):
    # j bins min(r1,r2). hi encloses both radii AND x=min(r1,r2)+U/Q.
    assert U*A < Q
    step=A//B
    st=defaultdict(list)
    for h in range(6,n-5):
        h2=n-h
        for d in range(h):
            b=h-d-1
            for s in range(b+1):
                lb,ub=bucket(h,d,s)
                end=min(ub,csqrt((min(h,h2)-1)*A*A)+1)//step
                for j in range(max(2*B,(lb-1)//step-1),end+1):
                    L=max(j*step,lb)
                    H=(j+1)*step+1
                    if L>H or ub<j*step: continue
                    # Lemmas 6.3, 4.4, 6.4. All mass bounds rounded down.
                    hub=W*L*(L-A)//(2*A*((h-1)*A-L))
                    e=L*L-A*phi(s)
                    if e>0:
                        hub=max(hub,W*e*e//(2*e*e+2*(s+(d>=2))*A**4))
                    p=pathceil(d,min(H,ub))
                    mass=hub*A*A//(p*p)
                    # R_i(x) >= 1/H_real + mass_real*L_real²/(U_real*H_real²).
                    R=V*A//H + V*mass*L*L*Q//(W*H*H*U)
                    if R*A>=V*H: continue
                    st[h,j].append(((h,d,s),R,lb,ub))
    pairs=set()
    for (h,j),ls in list(st.items()):
        h2=n-h
        if h2<h: continue
        for k,r,l,u in ls:
            for k2,r2,l2,u2 in st.get((h2,j),()):
                if h==h2 and k2<k: continue
                if max(l-u2,l2-u)*Q>=U*A: continue
                if r*r2<V*V: pairs.add((k,k2))
    return sorted(pairs)
'''
(ws/"prune.py").write_text(src)
import sys, pickle
sys.path.insert(0,str(ws))
import prune
from collections import Counter
data={}
for n in range(35,42):
    gs=prune.gaps(n)
    k=min(range(len(gs)),key=lambda i:gs[i][1])
    assert gs[k][1]<min(a for i,(a,b) in enumerate(gs) if i!=k)
    pairs=prune.screen(n,gs[k][1])
    limbs=sorted({x for p in pairs for x in p})
    data[n]=(gs,pairs)
    print(n,"winning k",k,"2^64 gap bracket",gs[k],
          "bucket pairs",len(pairs),"distinct buckets",len(limbs),
          "limb orders",sorted({h for h,d,s in limbs}),
          "buckets by misplaced count",sorted(Counter(s for h,d,s in limbs).items()),
          flush=True)
with (ws/"screen.pkl").open("wb") as f: pickle.dump(data,f)
```
