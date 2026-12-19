```python
from pathlib import Path
import sys
work=Path("/home/runner/work/_temp/w/g35_88_v9dgfkum")
sys.path.insert(0,str(work))
from sector import *
from collections import Counter

proj=r'''
from sector import *
from fractions import Fraction
from functools import reduce

gap=(519,549,581,582,609,610,631,636)
def level(label):
    return (sum(label[1][-1])-1)//3

def reduce_cert(v,E,n):
    # Indices >= n are source coordinates; perform the very same operations on them.
    v=v.copy()
    while v:
        i=min(v)
        if i>=n or i not in E:
            break
        a,b=v[i],E[i][i]
        g=gcd(a,b)
        if b//g!=1:
            v={j:(b//g)*x for j,x in v.items()}
        addmul(v,E[i],-(a//g),0)
        v=primitive(v)
    return v

def basis_cert(C,js,n,truncate=False,wanted=()):
    E,rels,piv={}, {}, []
    for j in js:
        v={i:x for i,x in C[j].items() if not truncate or i<n}
        v[n+j]=1
        v=reduce_cert(v,E,n)
        i=min(v)
        if i<n:
            E[i]=v
            piv.append((i,j))
        elif j in wanted:
            rels[j]={i-n:x for i,x in v.items()}
    return E,rels,piv

def mv(C,v):
    out={}
    for j,z in v.items():
        addmul(out,C[j],z,0)
    return out

def remainder(v,E,n):
    # Just output coordinates, no provenance. Eliminate all pivot coordinates.
    v=v.copy()
    for i in sorted(E):
        if i not in v:
            continue
        a,b=v[i],E[i][i]
        g=gcd(a,b)
        if b//g != 1:
            v={j:(b//g)*x for j,x in v.items()}
        addmul(v,{j:z for j,z in E[i].items() if j<n},-(a//g),0)
        v=primitive(v)
    return v
'''
(work/"proj.py").write_text(proj)
exec(proj)
for eps in (1,-1):
    rows,S,C,L=matrix(eps)
    n=len(rows)
    n0=sum(level(a)==0 for a in rows)
    j0=[j for j,s in enumerate(S) if level(s)==0]
    jhi=[j for j,s in enumerate(S) if level(s)>0]
    E0,rels,p0=basis_cert(C,j0,n0,True,gap)
    Ehi,_,ph=basis_cert(C,jhi,n)
    E,_,pf=basis_cert(C,range(len(S)),n)
    print("eps",eps,"level-zero slots",len(j0),"rank",len(p0),
          "higher slots",len(jhi),"rank",len(ph),"extra full pivots",
          len(pf)-len(p0)-len(ph),"gap matched",sorted(rels),flush=True)
    for j,k in rels.items():
        spill=mv(C,k)
        assert all(i>=n0 for i in spill)
        rem=remainder(spill,Ehi,n)
        # When removable by higher slots, produce an actual full classical relation.
        v=spill.copy()
        v.update({n+h:z for h,z in k.items()})
        w=reduce_cert(v,Ehi,n)
        lift={i-n:z for i,z in w.items() if i>=n}
        if rem:
            print("gap",j,"spill support",len(spill),"higher-image residual",
                  len(rem),"first residual level",min(level(rows[i]) for i in rem))
        else:
            assert not mv(C,lift)
            v1=mv(L,lift)
            ob=remainder(v1,E,n)
            print("gap",j,"spill",len(spill),"higher residual 0; full relation support",
                  len(lift),"first-order raw",len(v1),"mod full C",len(ob))
    E3={}
    for j,s in enumerate(S):
        if sum(s[0])==3:
            insert_Q(C[j],E3)
    print("order 3 rank",len(E3),"remaining target",n-len(E3),flush=True)
```
