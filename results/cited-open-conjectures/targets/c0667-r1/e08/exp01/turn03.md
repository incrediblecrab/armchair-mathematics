```python
from pathlib import Path
import sys
work = Path("/home/runner/work/_temp/w/edge-gap-iji1mp5c")
sys.path.insert(0, str(work))
src = r'''
from screen import *

Q = 1 << 36

@lru_cache(None)
def loaded_upper(loads):
    # Positive definiteness of xI-A after eliminating all pendant leaves.
    # x=a/Q. Multiply the spine Schur matrix by a*Q.
    def pd(a):
        u,v = 0,1
        aa,qq=a*a,Q*Q
        for k in loads:
            u,v=v,(aa-k*qq)*v-aa*qq*u
            if v<=0: return False
        return True
    l,h=2*Q,8*Q
    assert pd(h)
    while h-l>1:
        t=(l+h)//2
        if pd(t): h=t
        else: l=t
    return h*(S//Q)

@lru_cache(None)
def concentration(D,m,t):
    # Keep a parent-closed prefix of t misplaced vertices, move the
    # remaining ones to w using the ORIGINAL Perron vector. This leaves
    # a skeleton consisting of the path and m-t mandatory neighbors of w.
    # Every remaining component of order j attaches at a skeleton vertex
    # other than w. For x²>t its load is <=j/x (paper's Lemma 4.3).
    # All possible load matrices are dominated by convex combinations of
    # (t/x)e_i e_i^T. Thus putting t leaves at a single allowed vertex
    # gives an upper bound after maximizing over such vertices.
    v=[m-t]+[0]*D
    vals=[]
    for j in range(1,D+1):
        v[j]=t
        vals.append(loaded_upper(tuple(v)))
        v[j]=0
    if m>t:
        vals.append(loaded_upper((t,m-t-1)+(0,)*D))
    assert vals
    hi=max(vals)
    assert hi*hi>t*S*S
    return hi

@lru_cache(None)
def improved(q):
    h,D,b=q
    l,H=bucket(q)[:2]
    m=h-D-1
    for t in range(1,b+1):
        H=min(H,concentration(D,m,t))
    return l,H

def checkpair(A,B,n,bound):
    u=U(n)
    la,ha=bound(A)
    lb,hb=bound(B)
    ht=min(ha,hb)+u
    if la>ha or lb>hb or max(la,lb)>=ht: return False
    l=max(la,lb)-u
    a=mass(A,max(la,l),min(ha,ht))
    b=mass(B,max(lb,l),min(hb,ht))
    c=4*S**3//(2*S+u)**2
    base=S*S//ht
    return (base+a*c//u)*(base+b*c//u)<S*S

def load(name):
    with Path(__file__).with_name(name+".pkl").open("rb") as f: return pickle.load(f)

def store(name,obj):
    with Path(__file__).with_name(name+".pkl").open("xb") as f: pickle.dump(obj,f)

if __name__=="__main__":
    coarse_data=load("coarse")
    out={}
    for n,rows in coarse_data.items():
        keep=out[n]=[(a,b) for a,b in rows if checkpair(a,b,n,improved)]
        pos=[(a,b) for a,b in keep if a[2] or b[2]]
        print(n,len(keep),len(pos),"defect profiles",
              sorted(set(tuple(sorted((a[2],b[2]))) for a,b in pos)),flush=True)
    store("improved",out)
'''
p = work/"refine.py"
with p.open("x") as f:
    f.write(src)
exec(compile(src,str(p),"exec"),{"__name__":"__main__","__file__":str(p)})
```
