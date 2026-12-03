```python
from pathlib import Path
from tempfile import mkdtemp
import time

work = Path(mkdtemp(prefix="g35_88_", dir=".")).resolve()
module = r'''
from functools import lru_cache
from math import gcd
from itertools import product

P = 65537
res = (0, 0, 1, 2, 1)
zero = (0, 0)

def tuples(a, b, j=0):
    if j == len(res):
        if a == b == 0:
            yield ()
        return
    for x in range(a+1):
        for y in range((res[j]-x)%3, b+1, 3):
            for tail in tuples(a-x, b-y, j+1):
                yield ((x,y),) + tail

def key(label):
    d,B = label
    return (sum(B[-1]), B[-1], sum(d), d, B)

def colsort(B):
    if B[0] == B[1]:
        return B, 0
    if B[0] < B[1]:
        return B, 1
    return (B[1], B[0])+B[2:], -1

def canon(label, eps):
    d,B = label
    B,s = colsort(B)
    if not s:
        return None, 0
    A = (d,B)
    T,t = colsort(tuple((y,x) for x,y in B))
    F = ((d[1],d[0]), T)
    if A == F:
        return (A,s) if eps*t == 1 else (None,0)
    return (A,s) if key(A)<key(F) else (F,s*eps*t)

@lru_cache(None)
def matrix(eps):
    assert eps in (-1,1)
    raw = [(zero,B) for B in tuples(8,8)]
    cr = {a:canon(a,eps) for a in raw}
    rows = sorted({b for b,s in cr.values() if s}, key=key)
    idx = {a:i for i,a in enumerate(rows)}
    slots = set()
    for k in (3,6,9,12):
        for x in range(max(k-8,0),min(8,k)+1):
            d = (x,k-x)
            for B in tuples(8-x,8-k+x):
                a,s = canon((d,B),eps)
                if s:
                    slots.add(a)
    slots = sorted(slots,key=key)
    C,L = [],[]
    for d,B in slots:
        c,l = {},{}
        for j,(x,y) in enumerate(B):
            T = B[:j]+((x+d[0],y+d[1]),)+B[j+1:]
            a,s = cr[(zero,T)]
            if s:
                i = idx[a]
                c[i] = c.get(i,0)+s
                l[i] = l.get(i,0)+s*(x+y)
        C.append({i:z for i,z in c.items() if z})
        L.append({i:z for i,z in l.items() if z})
    return rows,slots,C,L

def lin(c,l,q):
    v=c.copy()
    if q:
        for i,z in l.items():
            v[i]=v.get(i,0)+q*z
    return {i:z for i,z in v.items() if z}

def addmul(v,b,s,p):
    for i,x in b.items():
        z = v.get(i,0)+s*x
        if p:
            z %= p
        if z:
            v[i]=z
        else:
            v.pop(i,None)

def insert_mod(v,E,p=P):
    v={i:z%p for i,z in v.items() if z%p}
    while v:
        i=min(v)
        z=v[i]
        if i not in E:
            inv=pow(z,-1,p)
            E[i]={j:x*inv%p for j,x in v.items()}
            return i,z
        addmul(v,E[i],-z,p)
    return None

def primitive(v):
    g=0
    for z in v.values():
        g=gcd(g,z)
        if g==1:
            return v
    return {i:z//g for i,z in v.items()} if g>1 else v

def insert_Q(v,E):
    v=v.copy()
    while v:
        i=min(v)
        z=v[i]
        if i not in E:
            E[i]=primitive(v)
            return i
        b=E[i]
        a=b[i]
        g=gcd(z,a)
        f=a//g
        if f!=1:
            v={j:f*x for j,x in v.items()}
        addmul(v,b,-(z//g),0)
        v=primitive(v)
    return None

def screen(eps, q, p=P):
    rows,slots,C,L=matrix(eps)
    E={}
    piv=[]
    det=1
    for j,(c,l) in enumerate(zip(C,L)):
        v=lin(c,l,q)
        if p:
            h=insert_mod(v,E,p)
            if h is not None:
                i,z=h
                piv.append((i,j))
                det=det*z%p
        else:
            i=insert_Q(v,E)
            if i is not None:
                piv.append((i,j))
    return piv,det
'''
(work/"sector.py").write_text(module)
print("WORK", work, flush=True)
exec(compile(module, "sector.py", "exec"))
from collections import Counter
import json
for eps in (1,-1):
    rows,slots,C,L=matrix(eps)
    print("eps",eps,"rows",len(rows),"slots",len(slots),
          "rows by level",sorted(Counter((sum(B[-1])-1)//3 for d,B in rows).items()),
          "slots by order",sorted(Counter(sum(d) for d,B in slots).items()),flush=True)
    t=time.monotonic()
    piv,_=screen(eps,0,0)
    r=len(piv)
    print("exact classical rank",r,"harmonic dim",len(rows)-r,
          "seconds",round(time.monotonic()-t,2),flush=True)
    for q in (0,1,2,3):
        t=time.monotonic()
        piv,det=screen(eps,q)
        print("q",q,"modular rank",len(piv),"pivot minor",det,
              "seconds",round(time.monotonic()-t,2),flush=True)
        if len(piv)>r:
            small=piv[:r+1]
            E={}
            m=1
            for i,j in small:
                h,z=insert_mod(lin(C[j],L[j],q),E)
                assert h==i
                m=m*z%P
            cert={"eps":eps,"q":q,"p":P,"classical_rank":r,"minor":m,
                  "rows":[i for i,j in small],"columns":[j for i,j in small]}
            (work/f"witness_{eps}_{q}.json").write_text(json.dumps(cert))
            print("WITNESS order",r+1,"minor",m,flush=True)
```
