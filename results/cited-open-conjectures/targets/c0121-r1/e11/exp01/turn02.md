```python
from pathlib import Path
import sys
work = Path("a11-connectors-t3yh0j0f").resolve()
sys.path.insert(0,str(work))
from calc import *
src = r'''
from calc import *
from math import gcd
from time import monotonic

def masks(H,d,A,side,shift):
    states=defaultdict(int)
    for i,rec in enumerate(A):
        states[rec[side]] |= 1<<i
    out=defaultdict(int)
    for s,mask in states.items():
        for k in H.poly(d,s,False):
            out[k+shift] |= mask
    return out

@lru_cache(maxsize=16384)
def content(x):
    g=0
    while x and g!=1:
        g=gcd(g,x&MASK)
        x >>= BITS
    return g

def classes(H,d,states,right,mask):
    # A row signature records every endpoint-total allocation, not just one.
    out={}
    for S in sorted(set(map(sum,states))):
        ss=sorted(s for s in states if sum(s)==S)
        D={}
        for i,s in enumerate(ss):
            for k,x in H.poly(d,s,right).items():
                if mask is not None and k not in mask: continue
                D.setdefault(k,[]).append((i,x))
        cls={}
        for k,items in D.items():
            h=min((x&-x).bit_length()-1 for _,x in items)//BITS
            g=0
            for _,x in items:
                g=gcd(g,content(x))
                if g==1: break
            sig=(0 if mask is None else mask[k],
                 tuple((i,(x>>(h*BITS))//g) for i,x in items))
            if sig in cls: cls[sig][0]+=1
            else: cls[sig]=[1,k]
        out[S]=(ss,cls)
    return out

def setup(L,R,p,q,a,b,target):
    E=edges(p,q,a,b)
    bound(L,R,E,True)
    dl,dr,A=alloc(E)
    ml=mr=None
    if target:
        el,er,C=alloc(edges(p,q,a,b,False))
        ml=masks(L,el,C,0,key(BL)); mr=masks(R,er,C,1,key(BR))
    FL=classes(L,dl,{s for s,t,m in A},False,ml)
    GR=classes(R,dr,{t for s,t,m in A},True,mr)
    return A,FL,GR

def scan(L,R,p,q,a,b,target=True):
    A,FL,GR=setup(L,R,p,q,a,b,target)
    rows=interior=pairs=0
    best=None
    for S,(ss,fc) in FL.items():
        ts,gc=GR[S]
        if not fc or not gc: continue
        ind={s:i for i,s in enumerate(ss)}
        jnd={t:j for j,t in enumerate(ts)}
        adj=[[] for s in ss]
        for s,t,m in A:
            if sum(s)==S: adj[ind[s]].append((jnd[t],m))
        gs=defaultdict(list)
        for (tm,r),(n,l) in gc.items(): gs[tm].append((r,n,l))
        for (sm,f),(n,k) in fc.items():
            tr=[0]*len(ts)
            for i,x in f:
                for j,m in adj[i]: tr[j]+=m*x
            for tm,rg in gs.items():
                if target and not (sm&tm): continue
                for r,nn,l in rg:
                    x=sum(tr[j]*y for j,y in r)
                    if not x:
                        assert not target
                        continue
                    pairs+=1
                    h,v,lc,um=check(x)
                    if not lc or not um:
                        F,G,A=tables(L,R,edges(p,q,a,b))
                        h,v,lc,um=check(row(F,G,A,k,l))
                        raise AssertionError(("FULL ROW FAILURE",p,q,a,b,unpack(k),unpack(l),h-4-a-b,v,lc,um))
                    rows+=n*nn
                    interior+=max(0,len(v)-2)*n*nn
                    for i in range(1,len(v)-1):
                        num,den=v[i]**2,v[i-1]*v[i+1]
                        if best is None or num*best[1]<den*best[0]:
                            best=(num,den,k,l,i)
    witness=None
    if best:
        num,den,k,l,i=best
        F,G,A=tables(L,R,edges(p,q,a,b))
        h,v,_,_=check(row(F,G,A,k,l))
        assert Fraction(num,den)==Fraction(v[i]**2,v[i-1]*v[i+1])
        witness=(Fraction(num,den),unpack(k),unpack(l),h-4-a-b,i,v)
    return rows,interior,pairs,witness
'''
(work/"scan.py").write_text(src)
from scan import *
from time import monotonic
L,R=Half(L0,False),Half(R0,True)
print("Half factor off-z sizes:",[len(f) for f in L.factors],[len(f) for f in R.factors],flush=True)
cases=list(dict.fromkeys((p if a else PS[0],q if b else QS[0],a,b)
                           for a,b in sorted(product(range(5),repeat=2),key=lambda ab:(sum(ab),ab))
                           for p,q in product(PS,QS)))
import pickle
db={}
start=monotonic()
for case in cases:
    t=monotonic()
    res=scan(L,R,*case)
    db[case]=res
    (work/"target.pkl").write_bytes(pickle.dumps(db))
    print("translated",case,"rows,triples,signature pairs,min =",res[:3],res[3][0],"seconds",round(monotonic()-t,2),flush=True)
    if monotonic()-start>175 or sum(case[-2:])>=5: break
print("Tightest translated witness so far:",min(((v[3][0],k,v[3][1:]) for k,v in db.items())),flush=True)
```
